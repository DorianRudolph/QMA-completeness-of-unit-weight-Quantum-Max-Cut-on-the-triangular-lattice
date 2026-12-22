import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import QMC.Routing.InducedLattice
import QMC.Preconditions.CMPGlobal
import QMC.Preconditions.MediatorReduce
import QMC.Preconditions.SignedToPosTri
import QMC.Preconditions.SubdivideGrid
import QMC.Preconditions.GridToSignedTri

/-!
# Bounded-Radius `ℤ²` `≤ 6`-Local Pauli `{I, X, Z}` → Positive Triangular-Lattice Heisenberg

Bridges any bounded-radius, bounded-degree `≤ 6`-local `{I, X, Z}` Pauli Hamiltonian on `ℤ²`
unconditionally through:
1. 3 rounds of `MediatorReduce.pauliXZHam_split_round_rich` (`6 → 4 → 3 → 2`),
2. 1 round of `MediatorReduce.pauliXZHam2_to_realXZHam_rich` (`2 → 1-term-per-edge RealXZHam`),
3. `CMPGlobal.cmp_global_heisenberg_simulation` (`RealXZHam` → `4N`-qubit `GridSignedHeis R_0`),
4. `GridToSignedTri.gridSignedHeis_to_posTri R_0` (`GridSignedHeis R_0` → strictly positive
   rational triangular-lattice Heisenberg Hamiltonian!),

preserving **FIXED CONSTANT** `ℤ²` radius `R_0` (depending ONLY on the input `(R₀, D₀)`),
linear vertex/edge blowup, and explicit fixed-degree polynomial weights!
-/

namespace QMC.Preconditions.GridPauliToHeis

open Matrix BigOperators Finset QMC.Spin QMC.Routing QMC.Reduction
open QMC.Preconditions.BDL QMC.Preconditions.Tensor QMC.Preconditions.CMP
open QMC.Preconditions.CMPGlobal QMC.Preconditions.Mediator
open QMC.Preconditions.SingletDimer QMC.Preconditions.SignedToPosTri
open QMC.Preconditions.SubdivideGrid QMC.Preconditions.GridToSignedTri

noncomputable section

/-! ### 1. Grid-Embedded `PauliXZHam` & Coordinate-Preserving Mediator Lifting -/

/-- Rank of mediator `i : Fin M` among all `j : Fin M` sharing the same anchor `medAnchor j = medAnchor i`:
    equals the number of `j : Fin M` with `j.val < i.val` and `medAnchor j = medAnchor i`. -/
def medRank {N M : ℕ} (medAnchor : Fin M → Fin N) (i : Fin M) : ℕ :=
  ((List.finRange M).filter fun j => decide (j.val < i.val ∧ medAnchor j = medAnchor i)).length

lemma medRank_lt_countP {N M : ℕ} (medAnchor : Fin M → Fin N) (i : Fin M) :
    medRank medAnchor i < (List.finRange M).countP (fun j => decide (medAnchor j = medAnchor i)) := by
  unfold medRank
  rw [List.countP_eq_length_filter]
  have hsub : ((List.finRange M).filter fun j => decide (j.val < i.val ∧ medAnchor j = medAnchor i)) ⊆
      ((List.finRange M).filter fun j => decide (medAnchor j = medAnchor i)) := by
    intro j hj
    rw [List.mem_filter] at hj ⊢
    exact ⟨hj.1, decide_eq_true (of_decide_eq_true hj.2).2⟩
  have hnd : ((List.finRange M).filter fun j => decide (j.val < i.val ∧ medAnchor j = medAnchor i)).Nodup :=
    (List.nodup_finRange M).filter _
  have hi_mem : i ∈ (List.finRange M).filter fun j => decide (medAnchor j = medAnchor i) :=
    List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true rfl⟩
  have hi_not : i ∉ (List.finRange M).filter fun j => decide (j.val < i.val ∧ medAnchor j = medAnchor i) := by
    intro h; have := (of_decide_eq_true (List.mem_filter.mp h).2).1; omega
  -- Use `Finset.card_lt_card` on `toFinset`!
  classical
  have hcard1 : ((List.finRange M).filter fun j => decide (j.val < i.val ∧ medAnchor j = medAnchor i)).toFinset.card =
      ((List.finRange M).filter fun j => decide (j.val < i.val ∧ medAnchor j = medAnchor i)).length :=
    List.toFinset_card_of_nodup hnd
  have hcard2 : ((List.finRange M).filter fun j => decide (medAnchor j = medAnchor i)).toFinset.card =
      ((List.finRange M).filter fun j => decide (medAnchor j = medAnchor i)).length :=
    List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)
  rw [← hcard1, ← hcard2]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro j hj; exact List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hj))
  · intro heq
    have : i ∈ ((List.finRange M).filter fun j => decide (j.val < i.val ∧ medAnchor j = medAnchor i)).toFinset := by
      rw [heq]; exact List.mem_toFinset.mpr hi_mem
    exact hi_not (List.mem_toFinset.mp this)

lemma medRank_inj_same_anchor {N M : ℕ} (medAnchor : Fin M → Fin N) {i j : Fin M}
    (ha : medAnchor i = medAnchor j) (hr : medRank medAnchor i = medRank medAnchor j) : i = j := by
  by_contra hne
  have hlt_or : i.val < j.val ∨ j.val < i.val := by
    have : i.val ≠ j.val := fun h => hne (Fin.ext h); omega
  have hstrict : ∀ a b : Fin M, a.val < b.val → medAnchor a = medAnchor b →
      medRank medAnchor a < medRank medAnchor b := by
    intro a b hab hma
    unfold medRank
    classical
    have hndA := (List.nodup_finRange M).filter (fun k => decide (k.val < a.val ∧ medAnchor k = medAnchor a))
    have hndB := (List.nodup_finRange M).filter (fun k => decide (k.val < b.val ∧ medAnchor k = medAnchor b))
    rw [← List.toFinset_card_of_nodup hndA, ← List.toFinset_card_of_nodup hndB]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro k hk
      have hkm := List.mem_filter.mp (List.mem_toFinset.mp hk)
      have ⟨hk1, hk2⟩ := of_decide_eq_true hkm.2
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hkm.1, decide_eq_true ⟨by omega, hk2.trans hma⟩⟩)
    · intro heq
      have haB : a ∈ ((List.finRange M).filter fun k => decide (k.val < b.val ∧ medAnchor k = medAnchor b)).toFinset :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true ⟨hab, hma⟩⟩)
      rw [← heq] at haB
      have := (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp haB)).2).1
      omega
  rcases hlt_or with h1 | h2
  · exact absurd hr (ne_of_lt (hstrict i j h1 ha))
  · exact absurd hr.symm (ne_of_lt (hstrict j i h2 ha.symm))

/-- Lift an injective `ℤ²` embedding `pos : Fin N → Point` to `Fin (N + M) → Point` by scaling by
    `K := D + 1` and placing mediator `i` at `(K * x_a + medRank i + 1, K * y_a)`! -/
def liftGridPos {N M : ℕ} (pos : Fin N → Point) (medAnchor : Fin M → Fin N) (D : ℕ) :
    Fin (N + M) → Point := fun u =>
  let K : ℤ := (D : ℤ) + 1
  if hu : u.val < N then
    let p := pos ⟨u.val, hu⟩
    (K * p.1, K * p.2)
  else
    let i : Fin M := ⟨u.val - N, by omega⟩
    let p := pos (medAnchor i)
    (K * p.1 + (medRank medAnchor i : ℤ) + 1, K * p.2)

lemma liftGridPos_orig {N M : ℕ} (pos : Fin N → Point) (medAnchor : Fin M → Fin N) (D : ℕ) (q : Fin N) :
    liftGridPos pos medAnchor D (origEmb N M q) = (((D : ℤ) + 1) * (pos q).1, ((D : ℤ) + 1) * (pos q).2) := by
  unfold liftGridPos
  have hq : (origEmb N M q).val < N := q.isLt
  simp only [hq, ↓reduceDIte]
  have heq : (⟨(origEmb N M q).val, hq⟩ : Fin N) = q := Fin.ext rfl
  rw [heq]

lemma liftGridPos_med {N M : ℕ} (pos : Fin N → Point) (medAnchor : Fin M → Fin N) (D : ℕ) (i : Fin M) :
    liftGridPos pos medAnchor D (medIdx N M i) =
      (((D : ℤ) + 1) * (pos (medAnchor i)).1 + (medRank medAnchor i : ℤ) + 1,
       ((D : ℤ) + 1) * (pos (medAnchor i)).2) := by
  unfold liftGridPos
  have hnot : ¬((medIdx N M i).val < N) := by simp [medIdx_val]
  simp only [hnot, ↓reduceDIte]
  have heq : (⟨(medIdx N M i).val - N, by simp [medIdx_val]⟩ : Fin M) = i := Fin.ext (by simp [medIdx_val])
  rw [heq]

lemma liftGridPos_inj {N M : ℕ} {pos : Fin N → Point} (hpos : Function.Injective pos)
    {medAnchor : Fin M → Fin N} {D : ℕ}
    (hD : ∀ q : Fin N, (List.finRange M).countP (fun i => decide (medAnchor i = q)) ≤ D) :
    Function.Injective (liftGridPos pos medAnchor D) := by
  intro u v huv
  set K : ℤ := (D : ℤ) + 1
  have hK : 0 < K := by dsimp only [K]; omega
  by_cases hu : u.val < N <;> by_cases hv : v.val < N
  · have hu' : u = origEmb N M ⟨u.val, hu⟩ := Fin.ext rfl
    have hv' : v = origEmb N M ⟨v.val, hv⟩ := Fin.ext rfl
    rw [hu', hv', liftGridPos_orig, liftGridPos_orig] at huv
    have h1 : K * (pos ⟨u.val, hu⟩).1 = K * (pos ⟨v.val, hv⟩).1 := congrArg Prod.fst huv
    have h2 : K * (pos ⟨u.val, hu⟩).2 = K * (pos ⟨v.val, hv⟩).2 := congrArg Prod.snd huv
    have hx : (pos ⟨u.val, hu⟩).1 = (pos ⟨v.val, hv⟩).1 := mul_left_cancel₀ (ne_of_gt hK) h1
    have hy : (pos ⟨u.val, hu⟩).2 = (pos ⟨v.val, hv⟩).2 := mul_left_cancel₀ (ne_of_gt hK) h2
    have hp : (⟨u.val, hu⟩ : Fin N) = ⟨v.val, hv⟩ := hpos (Prod.ext hx hy)
    exact Fin.ext (congrArg (@Fin.val N) hp)
  · have hu' : u = origEmb N M ⟨u.val, hu⟩ := Fin.ext rfl
    let j : Fin M := ⟨v.val - N, by omega⟩
    have hv' : v = medIdx N M j := Fin.ext (by simp [medIdx_val, j]; omega)
    rw [hu', hv', liftGridPos_orig, liftGridPos_med] at huv
    have h1 : K * (pos ⟨u.val, hu⟩).1 = K * (pos (medAnchor j)).1 + (medRank medAnchor j : ℤ) + 1 :=
      congrArg Prod.fst huv
    have hr_lt : medRank medAnchor j < D := lt_of_lt_of_le (medRank_lt_countP medAnchor j) (hD (medAnchor j))
    have hmod := congrArg (· % K) h1
    have hL : (K * (pos ⟨u.val, hu⟩).1) % K = 0 := Int.mul_emod_right K _
    have hR : (K * (pos (medAnchor j)).1 + (medRank medAnchor j : ℤ) + 1) % K =
        (medRank medAnchor j : ℤ) + 1 := by
      have : K * (pos (medAnchor j)).1 + (medRank medAnchor j : ℤ) + 1 =
          ((medRank medAnchor j : ℤ) + 1) + K * (pos (medAnchor j)).1 := by ring
      rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by dsimp only [K]; omega)]
    rw [hL, hR] at hmod; omega
  · let i : Fin M := ⟨u.val - N, by omega⟩
    have hu' : u = medIdx N M i := Fin.ext (by simp [medIdx_val, i]; omega)
    have hv' : v = origEmb N M ⟨v.val, hv⟩ := Fin.ext rfl
    rw [hu', hv', liftGridPos_med, liftGridPos_orig] at huv
    have h1 : K * (pos (medAnchor i)).1 + (medRank medAnchor i : ℤ) + 1 = K * (pos ⟨v.val, hv⟩).1 :=
      congrArg Prod.fst huv
    have hr_lt : medRank medAnchor i < D := lt_of_lt_of_le (medRank_lt_countP medAnchor i) (hD (medAnchor i))
    have hmod := congrArg (· % K) h1
    have hR : (K * (pos ⟨v.val, hv⟩).1) % K = 0 := Int.mul_emod_right K _
    have hL : (K * (pos (medAnchor i)).1 + (medRank medAnchor i : ℤ) + 1) % K =
        (medRank medAnchor i : ℤ) + 1 := by
      have : K * (pos (medAnchor i)).1 + (medRank medAnchor i : ℤ) + 1 =
          ((medRank medAnchor i : ℤ) + 1) + K * (pos (medAnchor i)).1 := by ring
      rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by dsimp only [K]; omega)]
    rw [hL, hR] at hmod; omega
  · let i : Fin M := ⟨u.val - N, by omega⟩
    let j : Fin M := ⟨v.val - N, by omega⟩
    have hu' : u = medIdx N M i := Fin.ext (by simp [medIdx_val, i]; omega)
    have hv' : v = medIdx N M j := Fin.ext (by simp [medIdx_val, j]; omega)
    rw [hu', hv', liftGridPos_med, liftGridPos_med] at huv
    have h1 : K * (pos (medAnchor i)).1 + (medRank medAnchor i : ℤ) + 1 =
        K * (pos (medAnchor j)).1 + (medRank medAnchor j : ℤ) + 1 := congrArg Prod.fst huv
    have h2 : K * (pos (medAnchor i)).2 = K * (pos (medAnchor j)).2 := congrArg Prod.snd huv
    have hri : medRank medAnchor i < D := lt_of_lt_of_le (medRank_lt_countP medAnchor i) (hD (medAnchor i))
    have hrj : medRank medAnchor j < D := lt_of_lt_of_le (medRank_lt_countP medAnchor j) (hD (medAnchor j))
    have hmod := congrArg (· % K) h1
    have hL : (K * (pos (medAnchor i)).1 + (medRank medAnchor i : ℤ) + 1) % K =
        (medRank medAnchor i : ℤ) + 1 := by
      have : K * (pos (medAnchor i)).1 + (medRank medAnchor i : ℤ) + 1 =
          ((medRank medAnchor i : ℤ) + 1) + K * (pos (medAnchor i)).1 := by ring
      rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by dsimp only [K]; omega)]
    have hR : (K * (pos (medAnchor j)).1 + (medRank medAnchor j : ℤ) + 1) % K =
        (medRank medAnchor j : ℤ) + 1 := by
      have : K * (pos (medAnchor j)).1 + (medRank medAnchor j : ℤ) + 1 =
          ((medRank medAnchor j : ℤ) + 1) + K * (pos (medAnchor j)).1 := by ring
      rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by dsimp only [K]; omega)]
    rw [hL, hR] at hmod
    have hrank_eq : medRank medAnchor i = medRank medAnchor j := by omega
    have hx : (pos (medAnchor i)).1 = (pos (medAnchor j)).1 := by
      have h1' : K * (pos (medAnchor i)).1 = K * (pos (medAnchor j)).1 := by
        have hrr : (medRank medAnchor i : ℤ) = (medRank medAnchor j : ℤ) := by exact_mod_cast hrank_eq
        linarith
      exact mul_left_cancel₀ (ne_of_gt hK) h1'
    have hy : (pos (medAnchor i)).2 = (pos (medAnchor j)).2 := mul_left_cancel₀ (ne_of_gt hK) h2
    have hanch : medAnchor i = medAnchor j := hpos (Prod.ext hx hy)
    have hij : i = j := medRank_inj_same_anchor medAnchor hanch hrank_eq
    exact Fin.ext (by have := congrArg Fin.val hij; dsimp only [i, j] at this; omega)

/-- Term-diameter bound on `ℤ²` for a `PauliXZHam N`. -/
def HasTermRadius {N : ℕ} (H : PauliXZHam N) (pos : Fin N → Point) (R : ℕ) : Prop :=
  ∀ t ∈ H, ∀ u ∈ t.ops.map Prod.fst, ∀ v ∈ t.ops.map Prod.fst,
    |(pos u).1 - (pos v).1| ≤ (R : ℤ) ∧ |(pos u).2 - (pos v).2| ≤ (R : ℤ)

/-- **One Coordinate-Preserving Mediator Splitting Round** (`6→4`, `4→3`, or `3→2`):
    lifts `(N, H, pos, R, D)` to `(N + M, H', pos', (D + 1) * R + D, max (6 * D) 6)`! -/
theorem gridPauli_split_step {N : ℕ} (H : PauliXZHam N) (pos : Fin N → Point) (R D : ℕ)
    (hpos : Function.Injective pos) (hrad : HasTermRadius H pos R)
    (hdeg : ∀ q : Fin N, pauliTermDeg H q ≤ D)
    (thresh : ℕ) (split3to2 : Bool)
    (hbound : ∀ t ∈ H, if split3to2 then t.ops.length ≤ 3 else t.ops.length ≤ 2 * thresh - 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (H' : PauliXZHam (N + M)) (pos' : Fin (N + M) → Point),
      M ≤ H.length ∧
      H'.length ≤ 10 * H.length ∧
      (∀ t ∈ H', t.ops.length ≤ if split3to2 then 2 else thresh) ∧
      Function.Injective pos' ∧
      HasTermRadius H' pos' ((D + 1) * R + D) ∧
      (∀ q' : Fin (N + M), pauliTermDeg H' q' ≤ max (6 * D) 6) ∧
      pauliHamNorm H' ≤ (10 ^ 13 : ℝ) * (pauliHamNorm H + (H.length : ℝ) + 1 / ε + 1) ^ 9 ∧
      |QMC.Reduction.groundEnergy (pauliXZHamMat H') - QMC.Reduction.groundEnergy (pauliXZHamMat H)| ≤ ε := by
  obtain ⟨M, H', medAnchor, parent, hM, hL, hloc, hpar, hanch_deg, hsupp, hdeg_o, hdeg_m, hnorm, herr⟩ :=
    pauliXZHam_split_round_rich H thresh split3to2 hbound hε
  let pos' := liftGridPos pos medAnchor D
  have hD_anch : ∀ q : Fin N, (List.finRange M).countP (fun i => decide (medAnchor i = q)) ≤ D :=
    fun q => le_trans (hanch_deg q) (hdeg q)
  have hinj' : Function.Injective pos' := liftGridPos_inj hpos hD_anch
  have hrad' : HasTermRadius H' pos' ((D + 1) * R + D) := by
    intro t' ht' u hu v hv
    set K : ℤ := (D : ℤ) + 1
    have hK_nn : 0 ≤ K := by dsimp only [K]; omega
    rcases hsupp t' ht' with ⟨t0, ht0, hsub⟩ | ⟨i, hsub⟩
    · obtain ⟨q1, hq1, rfl⟩ := hsub u hu
      obtain ⟨q2, hq2, rfl⟩ := hsub v hv
      have ⟨hx, hy⟩ := hrad t0 ht0 q1 hq1 q2 hq2
      dsimp only [pos']; rw [liftGridPos_orig, liftGridPos_orig]
      have hdx : K * (pos q1).1 - K * (pos q2).1 = K * ((pos q1).1 - (pos q2).1) := by ring
      have hdy : K * (pos q1).2 - K * (pos q2).2 = K * ((pos q1).2 - (pos q2).2) := by ring
      rw [hdx, hdy, abs_mul, abs_mul, abs_of_nonneg hK_nn]
      have hcastR : (((D + 1) * R + D : ℕ) : ℤ) = K * (R : ℤ) + (D : ℤ) := by
        dsimp only [K]; push_cast; ring
      rw [hcastR]
      constructor
      · have h1 := mul_le_mul_of_nonneg_left hx hK_nn; linarith
      · have h2 := mul_le_mul_of_nonneg_left hy hK_nn; linarith
    · have ⟨hpar_mem, hanch_mem⟩ := hpar i
      have hri : (medRank medAnchor i : ℤ) + 1 ≤ (D : ℤ) := by
        have hlt := lt_of_lt_of_le (medRank_lt_countP medAnchor i) (hD_anch (medAnchor i)); omega
      have hri_nn : 0 ≤ (medRank medAnchor i : ℤ) + 1 := by omega
      -- Every `u` in `t'` is either `medIdx i` (offset `(r+1, 0)` from `K • pos (medAnchor i)`)
      -- or `origEmb q` with `q ∈ parent i` (offset `(0, 0)` from `K • pos q`).
      have hrep : ∀ w ∈ t'.ops.map Prod.fst,
          ∃ q ∈ (parent i).ops.map Prod.fst, ∃ dx : ℤ, 0 ≤ dx ∧ dx ≤ (D : ℤ) ∧
            pos' w = (K * (pos q).1 + dx, K * (pos q).2) := fun w hw => by
        rcases hsub w hw with rfl | ⟨q, hq, rfl⟩
        · refine ⟨medAnchor i, hanch_mem, (medRank medAnchor i : ℤ) + 1, hri_nn, hri, ?_⟩
          dsimp only [pos']; rw [liftGridPos_med]; ext <;> dsimp only [K] <;> ring
        · refine ⟨q, hq, 0, le_refl 0, by omega, ?_⟩
          dsimp only [pos']; rw [liftGridPos_orig]; ext <;> dsimp only [K] <;> ring
      obtain ⟨q1, hq1, dx1, hdx1_0, hdx1_D, hpu⟩ := hrep u hu
      obtain ⟨q2, hq2, dx2, hdx2_0, hdx2_D, hpv⟩ := hrep v hv
      have ⟨hx, hy⟩ := hrad (parent i) hpar_mem q1 hq1 q2 hq2
      rw [hpu, hpv]
      have hdx : (K * (pos q1).1 + dx1) - (K * (pos q2).1 + dx2) =
          K * ((pos q1).1 - (pos q2).1) + (dx1 - dx2) := by ring
      have hdy : K * (pos q1).2 - K * (pos q2).2 = K * ((pos q1).2 - (pos q2).2) := by ring
      rw [hdx, hdy]
      have hx1 : |K * ((pos q1).1 - (pos q2).1)| ≤ K * (R : ℤ) := by
        rw [abs_mul, abs_of_nonneg hK_nn]; exact mul_le_mul_of_nonneg_left hx hK_nn
      have hx2 : |dx1 - dx2| ≤ (D : ℤ) := by rw [abs_le]; constructor <;> omega
      have htri := abs_add_le (K * ((pos q1).1 - (pos q2).1)) (dx1 - dx2)
      have hy1 : |K * ((pos q1).2 - (pos q2).2)| ≤ K * (R : ℤ) := by
        rw [abs_mul, abs_of_nonneg hK_nn]; exact mul_le_mul_of_nonneg_left hy hK_nn
      have hcastR : (((D + 1) * R + D : ℕ) : ℤ) = K * (R : ℤ) + (D : ℤ) := by
        dsimp only [K]; push_cast; ring
      rw [hcastR]
      constructor
      · linarith
      · linarith
  have hdeg' : ∀ q' : Fin (N + M), pauliTermDeg H' q' ≤ max (6 * D) 6 := fun q' => by
    by_cases hq : q'.val < N
    · have heq : q' = origEmb N M ⟨q'.val, hq⟩ := Fin.ext rfl
      rw [heq]
      exact le_trans (hdeg_o ⟨q'.val, hq⟩) (le_trans (Nat.mul_le_mul_left 6 (hdeg ⟨q'.val, hq⟩)) (le_max_left _ _))
    · let i : Fin M := ⟨q'.val - N, by omega⟩
      have heq : q' = medIdx N M i := Fin.ext (by simp [medIdx_val, i]; omega)
      rw [heq]
      exact le_trans (hdeg_m i) (le_max_right _ _)
  exact ⟨M, H', pos', hM, hL, hloc, hinj', hrad', hdeg', hnorm, herr⟩

/-- **Round 4 Coordinate-Preserving Lift** (`2`-local `PauliXZHam` → grid-embedded `RealXZHam`). -/
theorem gridPauli2_to_gridRealXZ {N : ℕ} (H : PauliXZHam N) (pos : Fin N → Point) (R D : ℕ)
    (hpos : Function.Injective pos) (hrad : HasTermRadius H pos R)
    (hdeg : ∀ q : Fin N, pauliTermDeg H q ≤ D)
    (h2 : ∀ t ∈ H, t.ops.length ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (H_real : RealXZHam (N + M)) (pos' : Fin (N + M) → Point),
      M ≤ H.length ∧
      H_real.twoLocal.length ≤ 2 * H.length ∧
      Function.Injective pos' ∧
      (∀ e ∈ H_real.twoLocal,
        |(pos' e.u).1 - (pos' e.v).1| ≤ (((D + 1) * R + D : ℕ) : ℤ) ∧
        |(pos' e.u).2 - (pos' e.v).2| ≤ (((D + 1) * R + D : ℕ) : ℤ)) ∧
      realXZHamNorm H_real ≤ (10 ^ 13 : ℝ) * (pauliHamNorm H + (H.length : ℝ) + 1 / ε + 1) ^ 9 ∧
      |QMC.Reduction.groundEnergy H_real.toMatrix - QMC.Reduction.groundEnergy (pauliXZHamMat H)| ≤ ε := by
  obtain ⟨M, H_real, medAnchor, parent, hM, htwoL, hpar, hanch_deg, htwo_supp, hnorm, herr⟩ :=
    pauliXZHam2_to_realXZHam_rich H h2 hε
  let pos' := liftGridPos pos medAnchor D
  have hD_anch : ∀ q : Fin N, (List.finRange M).countP (fun i => decide (medAnchor i = q)) ≤ D :=
    fun q => le_trans (hanch_deg q) (hdeg q)
  have hinj' : Function.Injective pos' := liftGridPos_inj hpos hD_anch
  have hrad' : ∀ e ∈ H_real.twoLocal,
      |(pos' e.u).1 - (pos' e.v).1| ≤ (((D + 1) * R + D : ℕ) : ℤ) ∧
      |(pos' e.u).2 - (pos' e.v).2| ≤ (((D + 1) * R + D : ℕ) : ℤ) := by
    intro e he
    set K : ℤ := (D : ℤ) + 1
    have hK_nn : 0 ≤ K := by dsimp only [K]; omega
    obtain ⟨i, hv_eq, q, hq_mem, hu_eq⟩ := htwo_supp e he
    have ⟨hpar_mem, hanch_mem⟩ := hpar i
    have ⟨hx, hy⟩ := hrad (parent i) hpar_mem q hq_mem (medAnchor i) hanch_mem
    have hri : (medRank medAnchor i : ℤ) + 1 ≤ (D : ℤ) := by
      have hlt := lt_of_lt_of_le (medRank_lt_countP medAnchor i) (hD_anch (medAnchor i)); omega
    have hri_nn : 0 ≤ (medRank medAnchor i : ℤ) + 1 := by omega
    rw [hu_eq, hv_eq]; dsimp only [pos']; rw [liftGridPos_orig, liftGridPos_med]
    have hdx : K * (pos q).1 - (K * (pos (medAnchor i)).1 + (medRank medAnchor i : ℤ) + 1) =
        K * ((pos q).1 - (pos (medAnchor i)).1) + (-((medRank medAnchor i : ℤ) + 1)) := by ring
    have hdy : K * (pos q).2 - K * (pos (medAnchor i)).2 =
        K * ((pos q).2 - (pos (medAnchor i)).2) := by ring
    rw [hdx, hdy]
    have hx1 : |K * ((pos q).1 - (pos (medAnchor i)).1)| ≤ K * (R : ℤ) := by
      rw [abs_mul, abs_of_nonneg hK_nn]; exact mul_le_mul_of_nonneg_left hx hK_nn
    have hx2 : |-((medRank medAnchor i : ℤ) + 1)| ≤ (D : ℤ) := by rw [abs_neg, abs_of_nonneg hri_nn]; exact hri
    have htri := abs_add_le (K * ((pos q).1 - (pos (medAnchor i)).1)) (-((medRank medAnchor i : ℤ) + 1))
    have hy1 : |K * ((pos q).2 - (pos (medAnchor i)).2)| ≤ K * (R : ℤ) := by
      rw [abs_mul, abs_of_nonneg hK_nn]; exact mul_le_mul_of_nonneg_left hy hK_nn
    have hcastR : (((D + 1) * R + D : ℕ) : ℤ) = K * (R : ℤ) + (D : ℤ) := by
      dsimp only [K]; push_cast; ring
    rw [hcastR]
    constructor
    · linarith
    · linarith
  exact ⟨M, H_real, pos', hM, htwoL, hinj', hrad', hnorm, herr⟩

/-! ### 2. Linear Bound on `cmpPertNorm` & Grid-Embedded `CMPGlobal` → `GridSignedHeis` -/

private lemma cmp2LocalScale_ge_third (p₁ p₂ : PauliXZ) (sgn : Bool) :
    (1 / 3 : ℝ) ≤ cmp2LocalScale p₁ p₂ sgn := by
  have hsq3 : Real.sqrt 3 ≤ 3 := by
    have h1 : Real.sqrt 3 ≤ Real.sqrt 9 := Real.sqrt_le_sqrt (by norm_num)
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  cases p₁ <;> cases p₂ <;> cases sgn <;> simp only [cmp2LocalScale]
  · norm_num
  · norm_num
  · exact one_div_le_one_div_of_le hsq3_pos hsq3
  · exact one_div_le_one_div_of_le hsq3_pos hsq3
  · exact one_div_le_one_div_of_le hsq3_pos hsq3
  · exact one_div_le_one_div_of_le hsq3_pos hsq3
  · norm_num
  · norm_num

private lemma cmp2LocalAlpha_sum_le (p₁ p₂ : PauliXZ) (sgn : Bool) :
    ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha p₁ p₂ sgn i j| ≤ 50 := by
  cases p₁ <;> cases p₂ <;> cases sgn <;>
    simp only [Fin.sum_univ_four, cmp2LocalAlpha, Fin.isValue, Fin.reduceEq, and_self, and_false,
      false_and, ↓reduceIte, abs_zero, abs_one, abs_neg] <;> norm_num

private lemma cmp2LocalSideEffect_bounds (p₁ p₂ : PauliXZ) (sgn : Bool) :
    let se := cmp2LocalSideEffect p₁ p₂ sgn
    |se.1| ≤ 40 ∧ |se.2.1| ≤ 40 ∧ |se.2.2.1| ≤ 40 ∧ |se.2.2.2.1| ≤ 40 ∧ |se.2.2.2.2| ≤ 502 := by
  have hsq3 : 1 ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hinv_le : 1 / (2 * Real.sqrt 3) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hinv_nn : 0 ≤ 1 / (2 * Real.sqrt 3) := by positivity
  have hinv_abs : |1 / (2 * Real.sqrt 3)| ≤ 40 := by rw [abs_of_nonneg hinv_nn]; linarith
  cases p₁ <;> cases p₂ <;> cases sgn <;>
    simp only [cmp2LocalSideEffect, abs_zero, abs_neg] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    first | exact hinv_abs | norm_num

private lemma termAmp_sq_le {N : ℕ} (t : TwoLocalXZTerm N) :
    (termAmp t) ^ 2 ≤ 3 * |t.coeff| := by
  unfold termAmp
  have hs := cmp2LocalScale_ge_third t.p₁ t.p₂ (decide (0 ≤ t.coeff))
  have hs_pos : 0 < cmp2LocalScale t.p₁ t.p₂ (decide (0 ≤ t.coeff)) := by linarith
  rw [Real.sq_sqrt (div_nonneg (abs_nonneg _) hs_pos.le)]
  rw [div_le_iff₀ hs_pos]
  have := mul_le_mul_of_nonneg_left hs (abs_nonneg t.coeff)
  linarith

private lemma termAmp_abs_le {N : ℕ} (t : TwoLocalXZTerm N) :
    |termAmp t| ≤ 3 * |t.coeff| + 1 := by
  have hnn : 0 ≤ termAmp t := Real.sqrt_nonneg _
  rw [abs_of_nonneg hnn]
  have hsq := termAmp_sq_le t
  have h1 : (termAmp t - 1) ^ 2 ≥ 0 := sq_nonneg _
  nlinarith

/-- Universal linear upper bound on `cmpPertNorm H` in terms of `realXZHamNorm H`! -/
theorem cmpPertNorm_le_linear_realXZHamNorm {N : ℕ} (H : RealXZHam N) :
    cmpPertNorm H ≤ (10 ^ 5 : ℝ) * (realXZHamNorm H + 1) := by
  have hsq3_ge1 : 1 ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsq3_le2 : Real.sqrt 3 ≤ 2 := by
    have h1 : Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsq3_pos : 0 < Real.sqrt 3 := by linarith
  set Tsum : ℝ := (H.twoLocal.map fun t => |t.coeff|).sum
  have hTsum_nn : 0 ≤ Tsum := by
    dsimp only [Tsum]; induction H.twoLocal with
    | nil => simp
    | cons a tl ih => simp only [List.map_cons, List.sum_cons]; linarith [abs_nonneg a.coeff]
  -- Bound `∑ b, |netOneLocalX H b|` and `∑ b, |netOneLocalZ H b|`:
  have hsum_netX : ∑ b : Fin N, |netOneLocalX H b| ≤
      (∑ b : Fin N, |H.oneLocalX b|) + 240 * Tsum := by
    have hpt : ∀ b : Fin N, |netOneLocalX H b| ≤ |H.oneLocalX b| +
        (H.twoLocal.map fun t =>
          (termAmp t) ^ 2 *
            ((if t.u = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1| else 0) +
             (if t.v = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1| else 0))).sum := by
      intro b; unfold netOneLocalX
      have h1 := abs_sub (H.oneLocalX b)
        (H.twoLocal.map fun t => (termAmp t) ^ 2 *
          ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) +
           (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0))).sum
      have h2 : ∀ l : List (TwoLocalXZTerm N),
          |(l.map fun t => (termAmp t) ^ 2 *
            ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) +
             (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0))).sum| ≤
          (l.map fun t => (termAmp t) ^ 2 *
            ((if t.u = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1| else 0) +
             (if t.v = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1| else 0))).sum := by
        intro l; induction l with
        | nil => simp
        | cons t tl ih =>
            simp only [List.map_cons, List.sum_cons]
            have ha := abs_add_le
              ((termAmp t) ^ 2 *
                ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) +
                 (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0)))
              (tl.map fun t => (termAmp t) ^ 2 *
                ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) +
                 (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0))).sum
            have hb : |(termAmp t) ^ 2 *
                ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) +
                 (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0))| ≤
                (termAmp t) ^ 2 *
                ((if t.u = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1| else 0) +
                 (if t.v = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1| else 0)) := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have htri := abs_add_le (if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0)
                (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0)
              have hu : |if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0| =
                  if t.u = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1| else 0 := by split_ifs <;> simp
              have hv : |if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0| =
                  if t.v = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1| else 0 := by split_ifs <;> simp
              linarith
            linarith
      linarith [h2 H.twoLocal]
    have hswap : ∀ l : List (TwoLocalXZTerm N),
        ∑ b : Fin N, (l.map fun t => (termAmp t) ^ 2 *
          ((if t.u = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1| else 0) +
           (if t.v = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1| else 0))).sum ≤
        240 * (l.map fun t => |t.coeff|).sum := by
      intro l; induction l with
      | nil => simp
      | cons t tl ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          have h1 : ∑ b : Fin N, (termAmp t) ^ 2 *
              ((if t.u = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1| else 0) +
               (if t.v = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1| else 0)) =
              (termAmp t) ^ 2 * (|(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1| +
                |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1|) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            simp
          have hb := cmp2LocalSideEffect_bounds t.p₁ t.p₂ (decide (0 ≤ t.coeff))
          have hts := termAmp_sq_le t
          have hterm : (termAmp t) ^ 2 * (|(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1| +
              |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1|) ≤ 240 * |t.coeff| := by
            have h80 : |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1| +
                |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1| ≤ 80 := by linarith [hb.1, hb.2.2.1]
            have hmul := mul_le_mul hts h80 (by positivity) (by positivity)
            linarith
          rw [h1]; linarith
    calc ∑ b : Fin N, |netOneLocalX H b|
        ≤ ∑ b : Fin N, (|H.oneLocalX b| + (H.twoLocal.map fun t => (termAmp t) ^ 2 *
          ((if t.u = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1| else 0) +
           (if t.v = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1| else 0))).sum) :=
            Finset.sum_le_sum fun b _ => hpt b
      _ = (∑ b : Fin N, |H.oneLocalX b|) + _ := Finset.sum_add_distrib
      _ ≤ (∑ b : Fin N, |H.oneLocalX b|) + 240 * Tsum := by linarith [hswap H.twoLocal]
  have hsum_netZ : ∑ b : Fin N, |netOneLocalZ H b| ≤
      (∑ b : Fin N, |H.oneLocalZ b|) + 240 * Tsum := by
    have hpt : ∀ b : Fin N, |netOneLocalZ H b| ≤ |H.oneLocalZ b| +
        (H.twoLocal.map fun t =>
          (termAmp t) ^ 2 *
            ((if t.u = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1| else 0) +
             (if t.v = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1| else 0))).sum := by
      intro b; unfold netOneLocalZ
      have h1 := abs_sub (H.oneLocalZ b)
        (H.twoLocal.map fun t => (termAmp t) ^ 2 *
          ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) +
           (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0))).sum
      have h2 : ∀ l : List (TwoLocalXZTerm N),
          |(l.map fun t => (termAmp t) ^ 2 *
            ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) +
             (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0))).sum| ≤
          (l.map fun t => (termAmp t) ^ 2 *
            ((if t.u = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1| else 0) +
             (if t.v = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1| else 0))).sum := by
        intro l; induction l with
        | nil => simp
        | cons t tl ih =>
            simp only [List.map_cons, List.sum_cons]
            have ha := abs_add_le
              ((termAmp t) ^ 2 *
                ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) +
                 (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0)))
              (tl.map fun t => (termAmp t) ^ 2 *
                ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) +
                 (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0))).sum
            have hb : |(termAmp t) ^ 2 *
                ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) +
                 (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0))| ≤
                (termAmp t) ^ 2 *
                ((if t.u = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1| else 0) +
                 (if t.v = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1| else 0)) := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have htri := abs_add_le (if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0)
                (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0)
              have hu : |if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0| =
                  if t.u = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1| else 0 := by split_ifs <;> simp
              have hv : |if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0| =
                  if t.v = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1| else 0 := by split_ifs <;> simp
              linarith
            linarith
      linarith [h2 H.twoLocal]
    have hswap : ∀ l : List (TwoLocalXZTerm N),
        ∑ b : Fin N, (l.map fun t => (termAmp t) ^ 2 *
          ((if t.u = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1| else 0) +
           (if t.v = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1| else 0))).sum ≤
        240 * (l.map fun t => |t.coeff|).sum := by
      intro l; induction l with
      | nil => simp
      | cons t tl ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
          have h1 : ∑ b : Fin N, (termAmp t) ^ 2 *
              ((if t.u = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1| else 0) +
               (if t.v = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1| else 0)) =
              (termAmp t) ^ 2 * (|(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1| +
                |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1|) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            simp
          have hb := cmp2LocalSideEffect_bounds t.p₁ t.p₂ (decide (0 ≤ t.coeff))
          have hts := termAmp_sq_le t
          have hterm : (termAmp t) ^ 2 * (|(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1| +
              |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1|) ≤ 240 * |t.coeff| := by
            have h80 : |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1| +
                |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1| ≤ 80 := by linarith [hb.2.1, hb.2.2.2.1]
            have hmul := mul_le_mul hts h80 (by positivity) (by positivity)
            linarith
          rw [h1]; linarith
    calc ∑ b : Fin N, |netOneLocalZ H b|
        ≤ ∑ b : Fin N, (|H.oneLocalZ b| + (H.twoLocal.map fun t => (termAmp t) ^ 2 *
          ((if t.u = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1| else 0) +
           (if t.v = b then |(cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1| else 0))).sum) :=
            Finset.sum_le_sum fun b _ => hpt b
      _ = (∑ b : Fin N, |H.oneLocalZ b|) + _ := Finset.sum_add_distrib
      _ ≤ (∑ b : Fin N, |H.oneLocalZ b|) + 240 * Tsum := by linarith [hswap H.twoLocal]
  -- Bound `|netConstShift H|`:
  have hconst_net : |netConstShift H| ≤
      |H.constShift| + 1506 * Tsum +
      (∑ b : Fin N, |netOneLocalZ H b|) + (∑ b : Fin N, |netOneLocalX H b|) := by
    unfold netConstShift
    have h1 := abs_sub
      (H.constShift - (H.twoLocal.map fun t => (termAmp t) ^ 2 * (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.2).sum)
      (∑ b : Fin N, (netOneLocalZ H b - Real.sqrt 3 * netOneLocalX H b) / 2)
    have h2 := abs_sub H.constShift (H.twoLocal.map fun t => (termAmp t) ^ 2 * (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.2).sum
    have hlist : |(H.twoLocal.map fun t => (termAmp t) ^ 2 * (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.2).sum| ≤
        1506 * Tsum := by
      have hgen : ∀ l : List (TwoLocalXZTerm N),
          |(l.map fun t => (termAmp t) ^ 2 * (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.2).sum| ≤
          1506 * (l.map fun t => |t.coeff|).sum := by
        intro l; induction l with
        | nil => simp
        | cons t tl ih =>
            simp only [List.map_cons, List.sum_cons]
            have ha := abs_add_le
              ((termAmp t) ^ 2 * (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.2)
              (tl.map fun t => (termAmp t) ^ 2 * (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.2).sum
            have hb := (cmp2LocalSideEffect_bounds t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.2
            have hts := termAmp_sq_le t
            have hterm : |(termAmp t) ^ 2 * (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.2| ≤
                1506 * |t.coeff| := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
              have := mul_le_mul hts hb (abs_nonneg _) (by positivity)
              linarith
            linarith
      exact hgen H.twoLocal
    have hfin : |∑ b : Fin N, (netOneLocalZ H b - Real.sqrt 3 * netOneLocalX H b) / 2| ≤
        (∑ b : Fin N, |netOneLocalZ H b|) + (∑ b : Fin N, |netOneLocalX H b|) := by
      calc |∑ b : Fin N, (netOneLocalZ H b - Real.sqrt 3 * netOneLocalX H b) / 2|
          ≤ ∑ b : Fin N, |(netOneLocalZ H b - Real.sqrt 3 * netOneLocalX H b) / 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b : Fin N, (|netOneLocalZ H b| + |netOneLocalX H b|) := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h3 := abs_sub (netOneLocalZ H b) (Real.sqrt 3 * netOneLocalX H b)
            rw [abs_mul, abs_of_pos hsq3_pos] at h3
            have h4 : Real.sqrt 3 * |netOneLocalX H b| ≤ 2 * |netOneLocalX H b| :=
              mul_le_mul_of_nonneg_right hsq3_le2 (abs_nonneg _)
            linarith [abs_nonneg (netOneLocalZ H b)]
        _ = (∑ b : Fin N, |netOneLocalZ H b|) + (∑ b : Fin N, |netOneLocalX H b|) := Finset.sum_add_distrib
    linarith
  -- Bound the `Fin N` sum in `cmpPertNorm H`:
  have h1loc_bd :
      ∑ b : Fin N, (|H.oneLocalX b| + |H.oneLocalZ b| +
        3 * |netOneLocalX H b / Real.sqrt 3| + 3 * |(netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2|) ≤
      (∑ b : Fin N, (|H.oneLocalX b| + |H.oneLocalZ b|)) +
      5 * (∑ b : Fin N, |netOneLocalX H b|) + 2 * (∑ b : Fin N, |netOneLocalZ H b|) := by
    have hpt : ∀ b : Fin N,
        |H.oneLocalX b| + |H.oneLocalZ b| +
          3 * |netOneLocalX H b / Real.sqrt 3| + 3 * |(netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2| ≤
        (|H.oneLocalX b| + |H.oneLocalZ b|) + 5 * |netOneLocalX H b| + 2 * |netOneLocalZ H b| := fun b => by
      have hdiv : |netOneLocalX H b / Real.sqrt 3| ≤ |netOneLocalX H b| := by
        rw [abs_div, abs_of_pos hsq3_pos]
        exact div_le_self (abs_nonneg _) hsq3_ge1
      have hsub : |(netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2| ≤
          (|netOneLocalX H b| + |netOneLocalZ H b|) / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := abs_sub (netOneLocalX H b / Real.sqrt 3) (netOneLocalZ H b)
        linarith
      linarith [abs_nonneg (netOneLocalX H b), abs_nonneg (netOneLocalZ H b)]
    calc ∑ b : Fin N, _ ≤ ∑ b : Fin N, ((|H.oneLocalX b| + |H.oneLocalZ b|) + 5 * |netOneLocalX H b| + 2 * |netOneLocalZ H b|) :=
          Finset.sum_le_sum fun b _ => hpt b
      _ = (∑ b : Fin N, (|H.oneLocalX b| + |H.oneLocalZ b|)) +
          5 * (∑ b : Fin N, |netOneLocalX H b|) + 2 * (∑ b : Fin N, |netOneLocalZ H b|) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Bound the `twoLocal` sum in `cmpPertNorm H`:
  have h2loc_bd :
      (H.twoLocal.map fun t => |t.coeff| + 3 * |termAmp t| *
        ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|).sum ≤
      451 * Tsum + 150 * (H.twoLocal.length : ℝ) := by
    have hgen : ∀ l : List (TwoLocalXZTerm N),
        (l.map fun t => |t.coeff| + 3 * |termAmp t| *
          ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|).sum ≤
        451 * (l.map fun t => |t.coeff|).sum + 150 * (l.length : ℝ) := by
      intro l; induction l with
      | nil => simp
      | cons t tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 := termAmp_abs_le t
          have h2 := cmp2LocalAlpha_sum_le t.p₁ t.p₂ (decide (0 ≤ t.coeff))
          have h3 : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j| :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          have hmul : 3 * |termAmp t| * (∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|) ≤
              3 * (3 * |t.coeff| + 1) * 50 := by
            have := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3)) h2 h3 (by positivity)
            linarith
          linarith
    exact hgen H.twoLocal
  have hone_split : ∑ b : Fin N, (|H.oneLocalX b| + |H.oneLocalZ b|) =
      (∑ b : Fin N, |H.oneLocalX b|) + (∑ b : Fin N, |H.oneLocalZ b|) := Finset.sum_add_distrib
  have honeX_nn : 0 ≤ ∑ b : Fin N, |H.oneLocalX b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have honeZ_nn : 0 ≤ ∑ b : Fin N, |H.oneLocalZ b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold cmpPertNorm realXZHamNorm
  linarith [abs_nonneg H.constShift, Nat.cast_nonneg (α := ℝ) H.twoLocal.length]

/-- 2×2 tile offset for the 4 physical qubits `(b, 0..3)` of logical qubit `b`. -/
def cmpTileOffset : Fin 4 → Point
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (1, 1)

/-- Embed the `4 * N` physical qubits of `CMPGlobal` into `ℤ²` via `pos(b) ↦ 2 • pos(b) + offset(j)`. -/
def cmpGridPos {N : ℕ} (pos : Fin N → Point) : Fin (4 * N) → Point := fun q =>
  let b : Fin N := ⟨q.val / 4, by omega⟩
  let j : Fin 4 := ⟨q.val % 4, by omega⟩
  (2 * (pos b).1 + (cmpTileOffset j).1, 2 * (pos b).2 + (cmpTileOffset j).2)

lemma cmpGridPos_blockEmb {N : ℕ} (pos : Fin N → Point) (b : Fin N) (j : Fin 4) :
    cmpGridPos pos (blockEmb 4 N b j) =
      (2 * (pos b).1 + (cmpTileOffset j).1, 2 * (pos b).2 + (cmpTileOffset j).2) := by
  unfold cmpGridPos
  dsimp only
  have hb : (⟨(blockEmb 4 N b j).val / 4, by omega⟩ : Fin N) = b :=
    Fin.ext (by change (4 * b.val + j.val) / 4 = b.val; omega)
  have hj : (⟨(blockEmb 4 N b j).val % 4, by omega⟩ : Fin 4) = j :=
    Fin.ext (by change (4 * b.val + j.val) % 4 = j.val; omega)
  have hp : (⟨(blockEmb 4 N b j).val / 4, by omega⟩, ⟨(blockEmb 4 N b j).val % 4, by omega⟩) =
      ((b, j) : Fin N × Fin 4) := Prod.ext hb hj
  exact congrArg (fun x : Fin N × Fin 4 =>
    (2 * (pos x.1).1 + (cmpTileOffset x.2).1, 2 * (pos x.1).2 + (cmpTileOffset x.2).2)) hp

lemma cmpGridPos_inj {N : ℕ} {pos : Fin N → Point} (hpos : Function.Injective pos) :
    Function.Injective (cmpGridPos pos) := by
  intro u v huv
  set bu : Fin N := ⟨u.val / 4, by omega⟩
  set ju : Fin 4 := ⟨u.val % 4, by omega⟩
  set bv : Fin N := ⟨v.val / 4, by omega⟩
  set jv : Fin 4 := ⟨v.val % 4, by omega⟩
  have h1 : 2 * (pos bu).1 + (cmpTileOffset ju).1 = 2 * (pos bv).1 + (cmpTileOffset jv).1 :=
    congrArg Prod.fst huv
  have h2 : 2 * (pos bu).2 + (cmpTileOffset ju).2 = 2 * (pos bv).2 + (cmpTileOffset jv).2 :=
    congrArg Prod.snd huv
  have ho_bounds : ∀ j : Fin 4, 0 ≤ (cmpTileOffset j).1 ∧ (cmpTileOffset j).1 ≤ 1 ∧
      0 ≤ (cmpTileOffset j).2 ∧ (cmpTileOffset j).2 ≤ 1 := fun j => by
    fin_cases j <;> simp [cmpTileOffset]
  have ⟨hx_u0, hx_u1, hy_u0, hy_u1⟩ := ho_bounds ju
  have ⟨hx_v0, hx_v1, hy_v0, hy_v1⟩ := ho_bounds jv
  have hbx : (pos bu).1 = (pos bv).1 ∧ (cmpTileOffset ju).1 = (cmpTileOffset jv).1 := by
    constructor <;> omega
  have hby : (pos bu).2 = (pos bv).2 ∧ (cmpTileOffset ju).2 = (cmpTileOffset jv).2 := by
    constructor <;> omega
  have hb_eq : bu = bv := hpos (Prod.ext hbx.1 hby.1)
  have hj_eq : ju = jv := by
    have hpe : cmpTileOffset ju = cmpTileOffset jv := Prod.ext hbx.2 hby.2
    have h_off_inj : Function.Injective cmpTileOffset := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp [cmpTileOffset] at hab ⊢
    exact h_off_inj hpe
  apply Fin.ext
  have hbval : u.val / 4 = v.val / 4 := congrArg Fin.val hb_eq
  have hjval : u.val % 4 = v.val % 4 := congrArg Fin.val hj_eq
  omega

/-- Exact identity `embedOp (blockEmb 4 N b) (heisenberg 4 i j) = heisenberg (4 * N) (blockEmb 4 N b i) (blockEmb 4 N b j)`. -/
private lemma embedOp_blockEmb_heisenberg (N : ℕ) (b : Fin N) (i j : Fin 4) :
    embedOp (blockEmb 4 N b) (heisenberg 4 i j) =
      heisenberg (4 * N) (blockEmb 4 N b i) (blockEmb 4 N b j) := by
  unfold heisenberg
  rw [embedOp_add, embedOp_add, embedOp_mul, embedOp_mul, embedOp_mul,
      embedOp_blockEmb_σX, embedOp_blockEmb_σX, embedOp_blockEmb_σY, embedOp_blockEmb_σY,
      embedOp_blockEmb_σZ, embedOp_blockEmb_σZ]

/-- **Grid-Embedded `CMPGlobal` → `GridSignedHeis (2 * R + 1)`**:
    Converts ANY grid-embedded `RealXZHam N` (edge radius `≤ R`) into an explicit simple
    `GridSignedHeis (2 * R + 1)` on `4 * N` qubits with `≤ 6 * N + 16 * |twoLocal|` edges,
    explicit polynomial `totNorm`, and ground-energy error `≤ ε`! -/
theorem gridRealXZ_to_gridSignedHeis {N : ℕ} (H : RealXZHam N) (pos : Fin N → Point) (R : ℕ)
    (hpos : Function.Injective pos)
    (hrad : ∀ e ∈ H.twoLocal,
      |(pos e.u).1 - (pos e.v).1| ≤ (R : ℤ) ∧ |(pos e.u).2 - (pos e.v).2| ≤ (R : ℤ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : GridSignedHeis (2 * R + 1),
      G.N = 4 * N ∧
      G.ham.edges.length ≤ 6 * N + 16 * H.twoLocal.length ∧
      G.ham.totNorm ≤ (10 ^ 40 : ℝ) * (realXZHamNorm H + (N : ℝ) + 1 / ε + ε + 1) ^ 9 ∧
      |QMC.Reduction.groundEnergy G.ham.toMatrix - QMC.Reduction.groundEnergy H.toMatrix| ≤ ε := by
  let Λ : ℝ := cmpPertNorm H
  let s : ℝ := (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε + 16 * Λ + 2 * ε + 2
  let Δ : ℝ := s ^ 2
  have hΛ_pos : 0 < Λ := cmpPertNorm_pos H
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hsqrtΔ : Real.sqrt Δ = s := Real.sqrt_sq hs_pos.le
  have hΔ_nn : 0 ≤ Δ := sq_nonneg s
  -- Build raw edge list for `Δ • cmpGlobalH0 N + √Δ • cmpGlobalVm H + cmpGlobalVe H`:
  let h0Edges : List (SignedHeisEdge (4 * N)) :=
    (List.finRange N).flatMap fun b =>
      [ ⟨blockEmb 4 N b 0, blockEmb 4 N b 1, fun h => by have := (blockEmb 4 N b).injective h; simp at this, Δ⟩,
        ⟨blockEmb 4 N b 0, blockEmb 4 N b 2, fun h => by have := (blockEmb 4 N b).injective h; simp at this, Δ⟩,
        ⟨blockEmb 4 N b 0, blockEmb 4 N b 3, fun h => by have := (blockEmb 4 N b).injective h; simp at this, Δ⟩,
        ⟨blockEmb 4 N b 1, blockEmb 4 N b 2, fun h => by have := (blockEmb 4 N b).injective h; simp at this, Δ⟩,
        ⟨blockEmb 4 N b 1, blockEmb 4 N b 3, fun h => by have := (blockEmb 4 N b).injective h; simp at this, Δ⟩,
        ⟨blockEmb 4 N b 2, blockEmb 4 N b 3, fun h => by have := (blockEmb 4 N b).injective h; simp at this, Δ⟩ ]
  let veEdges : List (SignedHeisEdge (4 * N)) :=
    (List.finRange N).flatMap fun b =>
      [ ⟨blockEmb 4 N b 0, blockEmb 4 N b 3, fun h => by have := (blockEmb 4 N b).injective h; simp at this,
          netOneLocalX H b / Real.sqrt 3⟩,
        ⟨blockEmb 4 N b 0, blockEmb 4 N b 2, fun h => by have := (blockEmb 4 N b).injective h; simp at this,
          (netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2⟩ ]
  -- Actually combine `h0Edges` and `veEdges` per block so raw length is `≤ 6 * N + 16 * |twoLocal|`!
  let intraEdges : List (SignedHeisEdge (4 * N)) :=
    (List.finRange N).flatMap fun b =>
      [ ⟨blockEmb 4 N b 0, blockEmb 4 N b 1, fun h => by have := (blockEmb 4 N b).injective h; simp at this, Δ⟩,
        ⟨blockEmb 4 N b 0, blockEmb 4 N b 2, fun h => by have := (blockEmb 4 N b).injective h; simp at this,
          Δ + (netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2⟩,
        ⟨blockEmb 4 N b 0, blockEmb 4 N b 3, fun h => by have := (blockEmb 4 N b).injective h; simp at this,
          Δ + netOneLocalX H b / Real.sqrt 3⟩,
        ⟨blockEmb 4 N b 1, blockEmb 4 N b 2, fun h => by have := (blockEmb 4 N b).injective h; simp at this, Δ⟩,
        ⟨blockEmb 4 N b 1, blockEmb 4 N b 3, fun h => by have := (blockEmb 4 N b).injective h; simp at this, Δ⟩,
        ⟨blockEmb 4 N b 2, blockEmb 4 N b 3, fun h => by have := (blockEmb 4 N b).injective h; simp at this, Δ⟩ ]
  let interEdges : List (SignedHeisEdge (4 * N)) :=
    H.twoLocal.flatMap fun t =>
      (List.finRange 4).flatMap fun i =>
        (List.finRange 4).map fun j =>
          ⟨blockEmb 4 N t.u i, blockEmb 4 N t.v j,
           fun h => blockEmb_disjoint 4 N (ne_of_lt t.huv) i j h,
           Real.sqrt Δ * termAmp t * cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j⟩
  let rawHam : SignedHeisHam (4 * N) :=
    { const := 6 * (N : ℝ) * Δ + netConstShift H
      edges := intraEdges ++ interEdges }
  let simpleHam : SignedHeisHam (4 * N) := mergeSimpleHam rawHam
  -- Prove `rawHam.toMatrix = Δ • cmpGlobalH0 N + √Δ • cmpGlobalVm H + cmpGlobalVe H`!
  have hraw_mat : rawHam.toMatrix =
      (Δ : ℂ) • cmpGlobalH0 N + ((Real.sqrt Δ : ℝ) : ℂ) • cmpGlobalVm H + cmpGlobalVe H := by
    have hel_app : ∀ l₁ l₂ : List (SignedHeisEdge (4 * N)),
        edgeListMat (l₁ ++ l₂) = edgeListMat l₁ + edgeListMat l₂ := fun l₁ l₂ => by
      simp [edgeListMat, List.map_append, List.sum_append]
    have hel_flatMap : ∀ {α : Type} (l : List α) (f : α → List (SignedHeisEdge (4 * N))),
        edgeListMat (l.flatMap f) = (l.map fun a => edgeListMat (f a)).sum := by
      intro α l f; induction l with
      | nil => simp [edgeListMat]
      | cons a tl ih => rw [List.flatMap_cons, hel_app, ih, List.map_cons, List.sum_cons]
    have hel_finRange : ∀ {k : ℕ} (f : Fin k → Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ),
        ((List.finRange k).map f).sum = ∑ i : Fin k, f i := by
      intro k f; rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp); intro i hi _; simp [List.getElem_ofFn]
    have hintra : edgeListMat intraEdges + ((6 * (N : ℝ) * Δ : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ) =
        (Δ : ℂ) • cmpGlobalH0 N +
        ∑ b : Fin N,
          (((netOneLocalX H b / Real.sqrt 3 : ℝ) : ℂ) • heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 3) +
           (((netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2 : ℝ) : ℂ) • heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 2)) := by
      dsimp only [intraEdges]
      rw [hel_flatMap (l := List.finRange N), hel_finRange]
      have h6N : ((6 * (N : ℝ) * Δ : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ) =
          ∑ _b : Fin N, ((6 * Δ : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        congr 1; push_cast; ring
      rw [h6N, ← Finset.sum_add_distrib]
      unfold cmpGlobalH0; rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hcmpH0 : (cmpH0 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℂ) =
          heisenberg 4 0 1 + heisenberg 4 0 2 + heisenberg 4 0 3 +
          heisenberg 4 1 2 + heisenberg 4 1 3 + heisenberg 4 2 3 +
          (6 : ℂ) • (1 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℂ) := rfl
      rw [hcmpH0]
      simp only [embedOp_add, embedOp_smul, embedOp_one, embedOp_blockEmb_heisenberg,
        edgeListMat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Complex.ofReal_add, add_smul, smul_add, smul_smul]
      have h6D : ((6 * Δ : ℝ) : ℂ) = (Δ : ℂ) * 6 := by push_cast; ring
      rw [h6D]; abel
    have hinter : edgeListMat interEdges = ((Real.sqrt Δ : ℝ) : ℂ) • cmpGlobalVm H := by
      dsimp only [interEdges]; rw [hel_flatMap (l := H.twoLocal)]
      unfold cmpGlobalVm
      have hlist_smul : ∀ (l : List (TwoLocalXZTerm N)),
          (l.map fun t => edgeListMat
            ((List.finRange 4).flatMap fun i => (List.finRange 4).map fun j =>
              ⟨blockEmb 4 N t.u i, blockEmb 4 N t.v j,
               fun h => blockEmb_disjoint 4 N (ne_of_lt t.huv) i j h,
               Real.sqrt Δ * termAmp t * cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j⟩)).sum =
          ((Real.sqrt Δ : ℝ) : ℂ) • (l.map termVm).sum := by
        intro l; induction l with
        | nil => simp
        | cons t tl ih =>
            simp only [List.map_cons, List.sum_cons, smul_add, ih]
            apply congrArg (· + ((Real.sqrt Δ : ℝ) : ℂ) • (tl.map termVm).sum)
            rw [hel_flatMap (l := List.finRange 4), hel_finRange]
            unfold termVm; rw [smul_smul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hinner : edgeListMat ((List.finRange 4).map fun j =>
                ⟨blockEmb 4 N t.u i, blockEmb 4 N t.v j,
                 fun h => blockEmb_disjoint 4 N (ne_of_lt t.huv) i j h,
                 Real.sqrt Δ * termAmp t * cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j⟩) =
                (((Real.sqrt Δ : ℝ) : ℂ) * (termAmp t : ℂ)) • ∑ j : Fin 4,
                  (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
                    heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j) := by
              unfold edgeListMat
              rw [List.map_map, hel_finRange, Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [Function.comp_def, smul_smul, Complex.ofReal_mul]
            exact hinner
      exact hlist_smul H.twoLocal
    change ((6 * (N : ℝ) * Δ + netConstShift H : ℝ) : ℂ) •
        (1 : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ) +
        edgeListMat (intraEdges ++ interEdges) = _
    rw [hel_app, Complex.ofReal_add, add_smul, hinter]
    unfold cmpGlobalVe
    have := hintra
    -- Rearrange the 4 summands cleanly:
    calc ((6 * (N : ℝ) * Δ : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ) +
          (netConstShift H : ℂ) • 1 + (edgeListMat intraEdges + ((Real.sqrt Δ : ℝ) : ℂ) • cmpGlobalVm H)
        = (edgeListMat intraEdges + ((6 * (N : ℝ) * Δ : ℝ) : ℂ) • 1) +
          ((Real.sqrt Δ : ℝ) : ℂ) • cmpGlobalVm H + (netConstShift H : ℂ) • 1 := by abel
      _ = ((Δ : ℂ) • cmpGlobalH0 N + ∑ b : Fin N, _) + ((Real.sqrt Δ : ℝ) : ℂ) • cmpGlobalVm H +
          (netConstShift H : ℂ) • 1 := by rw [hintra]
      _ = (Δ : ℂ) • cmpGlobalH0 N + ((Real.sqrt Δ : ℝ) : ℂ) • cmpGlobalVm H +
          ((netConstShift H : ℂ) • 1 + ∑ b : Fin N, _) := by abel
  -- Check `simpleHam` properties from `mergeEdgesList_props`:
  have ⟨hnd_m, hlt_m, hmem_m, hlen_m, hnorm_m⟩ := mergeEdgesList_props rawHam.edges
  have hraw_len : rawHam.edges.length = 6 * N + 16 * H.twoLocal.length := by
    dsimp only [rawHam, intraEdges, interEdges]
    rw [List.length_append]
    have h1 : ∀ (k : ℕ) (f : Fin k → List (SignedHeisEdge (4 * N))),
        (∀ i, (f i).length = 6) → ((List.finRange k).flatMap f).length = 6 * k := by
      intro k f hf
      have hg : ∀ l : List (Fin k), (l.flatMap f).length = 6 * l.length := by
        intro l; induction l with
        | nil => simp
        | cons a tl ih => simp [List.flatMap_cons, hf a, ih]; omega
      simpa using hg (List.finRange k)
    have h2 : ∀ l : List (TwoLocalXZTerm N),
        (l.flatMap fun t => (List.finRange 4).flatMap fun i => (List.finRange 4).map fun j =>
          (⟨blockEmb 4 N t.u i, blockEmb 4 N t.v j,
            fun h => blockEmb_disjoint 4 N (ne_of_lt t.huv) i j h,
            Real.sqrt Δ * termAmp t * cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j⟩ : SignedHeisEdge (4 * N))).length =
        16 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih => simp [List.flatMap_cons, ih]; omega
    rw [h1 N _ (fun _ => rfl), h2 H.twoLocal]
  have hraw_rad : ∀ e ∈ rawHam.edges,
      |(cmpGridPos pos e.u).1 - (cmpGridPos pos e.v).1| ≤ ((2 * R + 1 : ℕ) : ℤ) ∧
      |(cmpGridPos pos e.u).2 - (cmpGridPos pos e.v).2| ≤ ((2 * R + 1 : ℕ) : ℤ) := by
    intro e he
    have ho : ∀ j : Fin 4, 0 ≤ (cmpTileOffset j).1 ∧ (cmpTileOffset j).1 ≤ 1 ∧
        0 ≤ (cmpTileOffset j).2 ∧ (cmpTileOffset j).2 ≤ 1 := fun j => by
      fin_cases j <;> simp [cmpTileOffset]
    rcases List.mem_append.mp he with h1 | h2
    · rcases List.mem_flatMap.mp h1 with ⟨b, _, hb⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [cmpGridPos_blockEmb, cmpTileOffset] <;>
        constructor <;> (rw [abs_le]; constructor <;> omega)
    · rcases List.mem_flatMap.mp h2 with ⟨t, ht, h3⟩
      rcases List.mem_flatMap.mp h3 with ⟨i, _, h4⟩
      rcases List.mem_map.mp h4 with ⟨j, _, rfl⟩
      simp only [cmpGridPos_blockEmb]
      have ⟨hx, hy⟩ := hrad t ht
      have ⟨hi1, hi2, hi3, hi4⟩ := ho i
      have ⟨hj1, hj2, hj3, hj4⟩ := ho j
      constructor <;> (rw [abs_le] at hx hy ⊢; constructor <;> omega)
  let G : GridSignedHeis (2 * R + 1) := {
    N := 4 * N
    pos := cmpGridPos pos
    pos_inj := cmpGridPos_inj hpos
    ham := simpleHam
    edges_nodup := hnd_m.sublist ((List.filter_sublist).map _)
    edges_lt := fun e he => hlt_m e (List.mem_filter.mp he).1
    edges_nonzero := fun e he => of_decide_eq_true (List.mem_filter.mp he).2
    edges_rad := fun e he => by
      obtain ⟨e₀, he₀, hor⟩ := hmem_m e (List.mem_filter.mp he).1
      have ⟨hx, hy⟩ := hraw_rad e₀ he₀
      rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact ⟨hx, hy⟩
      · exact ⟨by rw [h1, h2, abs_sub_comm]; exact hx, by rw [h1, h2, abs_sub_comm]; exact hy⟩
  }
  -- Bound `G.ham.totNorm`:
  have hG_norm : G.ham.totNorm ≤ (10 ^ 40 : ℝ) * (realXZHamNorm H + (N : ℝ) + 1 / ε + ε + 1) ^ 9 := by
    obtain ⟨B, hB_def⟩ : ∃ x : ℝ, x = realXZHamNorm H + (N : ℝ) + 1 / ε + ε + 1 := ⟨_, rfl⟩
    rw [← hB_def]
    have hRnorm_nn : 0 ≤ realXZHamNorm H := by
      unfold realXZHamNorm
      have h1 : 0 ≤ ∑ b : Fin N, (|H.oneLocalX b| + |H.oneLocalZ b|) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have h2 : 0 ≤ (H.twoLocal.map fun t => |t.coeff|).sum := by
        induction H.twoLocal with
        | nil => simp
        | cons a tl ih => simp only [List.map_cons, List.sum_cons]; linarith [abs_nonneg a.coeff]
      linarith [abs_nonneg H.constShift, Nat.cast_nonneg (α := ℝ) H.twoLocal.length]
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
    have hinv_pos : (0 : ℝ) < 1 / ε := by positivity
    have hB1 : 1 ≤ B := by linarith only [hB_def, hRnorm_nn, hN_nn, hinv_pos, hε]
    have hB_pow : ∀ k l : ℕ, k ≤ l → B ^ k ≤ B ^ l := fun k l hkl => pow_le_pow_right₀ hB1 hkl
    have hΛ_le : Λ ≤ (10 ^ 5 : ℝ) * B := by
      have h1 := cmpPertNorm_le_linear_realXZHamNorm H
      have h2 : realXZHamNorm H + 1 ≤ B := by linarith only [hB_def, hN_nn, hinv_pos, hε]
      dsimp only [Λ]; linarith only [h1, h2]
    have hinv_le : 1 / ε ≤ B := by linarith only [hB_def, hRnorm_nn, hN_nn, hε]
    have heps_le : ε ≤ B := by linarith only [hB_def, hRnorm_nn, hN_nn, hinv_pos]
    have hN_le : (N : ℝ) ≤ B := by linarith only [hB_def, hRnorm_nn, hinv_pos, hε]
    have hs_le : s ≤ (10 ^ 18 : ℝ) * B ^ 4 := by
      have hΛ2 : Λ ^ 2 ≤ (10 ^ 10 : ℝ) * B ^ 2 := by
        have h1 := pow_le_pow_left₀ hΛ_pos.le hΛ_le 2
        have h2 : ((10 ^ 5 : ℝ) * B) ^ 2 = (10 ^ 10 : ℝ) * B ^ 2 := by ring
        linarith only [h1, h2]
      have hΛ3 : Λ ^ 3 ≤ (10 ^ 15 : ℝ) * B ^ 3 := by
        have h1 := pow_le_pow_left₀ hΛ_pos.le hΛ_le 3
        have h2 : ((10 ^ 5 : ℝ) * B) ^ 3 = (10 ^ 15 : ℝ) * B ^ 3 := by ring
        linarith only [h1, h2]
      have hB2_3 : B ^ 2 ≤ B ^ 3 := hB_pow 2 3 (by omega)
      have hB1_4 : B ≤ B ^ 4 := by simpa using hB_pow 1 4 (by omega)
      have h1_4 : 1 ≤ B ^ 4 := by simpa using hB_pow 0 4 (by omega)
      have hnum : 75 * Λ ^ 2 + 624 * Λ ^ 3 ≤ (7 * 10 ^ 17 : ℝ) * B ^ 3 := by
        have h1 : 75 * Λ ^ 2 ≤ (75 * 10 ^ 10 : ℝ) * B ^ 3 := by
          have := mul_le_mul_of_nonneg_left (le_trans hΛ2 (mul_le_mul_of_nonneg_left hB2_3 (by positivity))) (by norm_num : (0 : ℝ) ≤ 75)
          linarith only [this]
        have h2 : 624 * Λ ^ 3 ≤ (624 * 10 ^ 15 : ℝ) * B ^ 3 := by
          have := mul_le_mul_of_nonneg_left hΛ3 (by norm_num : (0 : ℝ) ≤ 624)
          linarith only [this]
        have hc : (75 * 10 ^ 10 : ℝ) + (624 * 10 ^ 15 : ℝ) ≤ (7 * 10 ^ 17 : ℝ) := by norm_num
        have hmul := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ B ^ 3)
        rw [add_mul] at hmul
        exact le_trans (add_le_add h1 h2) hmul
      have hdiv : (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε ≤ (7 * 10 ^ 17 : ℝ) * B ^ 4 := by
        rw [show (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε = (75 * Λ ^ 2 + 624 * Λ ^ 3) * (1 / ε) by ring]
        have h1 := mul_le_mul hnum hinv_le (by positivity) (by positivity)
        have h2 : (7 * 10 ^ 17 : ℝ) * B ^ 3 * B = (7 * 10 ^ 17 : ℝ) * B ^ 4 := by ring
        linarith only [h1, h2]
      dsimp only [s]
      have h16 : 16 * Λ ≤ (16 * 10 ^ 5 : ℝ) * B ^ 4 := by linarith only [hΛ_le, hB1_4]
      have h2e : 2 * ε ≤ 2 * B ^ 4 := by linarith only [heps_le, hB1_4]
      have hc : (7 * 10 ^ 17 : ℝ) + (16 * 10 ^ 5 : ℝ) + 2 + 2 ≤ (10 ^ 18 : ℝ) := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ B ^ 4)
      rw [add_mul, add_mul, add_mul] at hmul
      exact le_trans (add_le_add (add_le_add (add_le_add hdiv h16) h2e) (by linarith only [h1_4])) hmul
    have hΔ_le : Δ ≤ (10 ^ 36 : ℝ) * B ^ 8 := by
      have h1 : s ^ 2 ≤ ((10 ^ 18 : ℝ) * B ^ 4) ^ 2 := pow_le_pow_left₀ hs_pos.le hs_le 2
      have h2 : ((10 ^ 18 : ℝ) * B ^ 4) ^ 2 = (10 ^ 36 : ℝ) * B ^ 8 := by ring
      change s ^ 2 ≤ _; linarith only [h1, h2]
    -- Relate `simpleHam.totNorm ≤ rawHam.totNorm`:
    have hsimp_le : simpleHam.totNorm ≤ rawHam.totNorm := by
      unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm simpleHam mergeSimpleHam
      dsimp only
      have hf := filter_edgeNorm_le' (mergeEdgesList rawHam.edges) (fun e => decide (e.w ≠ 0))
      linarith only [hf, hnorm_m]
    -- Bound `rawHam.totNorm`:
    have hraw_tot : rawHam.totNorm ≤ (24 * (N : ℝ) * Δ) + 2 * Λ + s * Λ := by
      change |6 * (N : ℝ) * Δ + netConstShift H| +
        ((intraEdges ++ interEdges).map fun e => 3 * |e.w|).sum ≤ _
      rw [List.map_append, List.sum_append]
      have hconst_bd : |6 * (N : ℝ) * Δ + netConstShift H| ≤ 6 * (N : ℝ) * Δ + |netConstShift H| := by
        have h1 := abs_add_le (6 * (N : ℝ) * Δ) (netConstShift H)
        have hnn : 0 ≤ 6 * (N : ℝ) * Δ := by positivity
        rw [abs_of_nonneg hnn] at h1
        exact h1
      have hconst_Λ : |netConstShift H| ≤ Λ := by
        dsimp only [Λ]; unfold cmpPertNorm
        have h1 : 0 ≤ ∑ b : Fin N, (|H.oneLocalX b| + |H.oneLocalZ b| +
            3 * |netOneLocalX H b / Real.sqrt 3| + 3 * |(netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2|) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have h2 : 0 ≤ (H.twoLocal.map fun t => |t.coeff| + 3 * |termAmp t| *
            ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|).sum := by
          induction H.twoLocal with
          | nil => simp
          | cons t tl ih =>
              simp only [List.map_cons, List.sum_cons]
              have hs0 : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j| :=
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
              linarith [abs_nonneg t.coeff, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg (termAmp t))) hs0]
        linarith [abs_nonneg H.constShift]
      have hintra_bd : (intraEdges.map fun e => 3 * |e.w|).sum ≤ 18 * (N : ℝ) * Δ + Λ := by
        dsimp only [intraEdges]
        have hflat : ∀ (l : List (Fin N)) (f : Fin N → List (SignedHeisEdge (4 * N))),
            ((l.flatMap f).map fun e => 3 * |e.w|).sum = (l.map fun b => ((f b).map fun e => 3 * |e.w|).sum).sum := by
          intro l f; induction l with
          | nil => simp
          | cons a tl ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
        rw [hflat]
        have hfin : ∀ f : Fin N → ℝ, ((List.finRange N).map f).sum = ∑ b : Fin N, f b := fun f => by
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem (by simp); intro i hi _; simp [List.getElem_ofFn]
        rw [hfin]
        have hterm : ∀ b : Fin N,
            ((([⟨blockEmb 4 N b 0, blockEmb 4 N b 1, fun h => by have := (blockEmb 4 N b).injective h; simp at this, Δ⟩,
                ⟨blockEmb 4 N b 0, blockEmb 4 N b 2, fun h => by have := (blockEmb 4 N b).injective h; simp at this,
                  Δ + (netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2⟩,
                ⟨blockEmb 4 N b 0, blockEmb 4 N b 3, fun h => by have := (blockEmb 4 N b).injective h; simp at this,
                  Δ + netOneLocalX H b / Real.sqrt 3⟩,
                ⟨blockEmb 4 N b 1, blockEmb 4 N b 2, fun h => by have := (blockEmb 4 N b).injective h; simp at this, Δ⟩,
                ⟨blockEmb 4 N b 1, blockEmb 4 N b 3, fun h => by have := (blockEmb 4 N b).injective h; simp at this, Δ⟩,
                ⟨blockEmb 4 N b 2, blockEmb 4 N b 3, fun h => by have := (blockEmb 4 N b).injective h; simp at this, Δ⟩] :
                List (SignedHeisEdge (4 * N))).map fun e => 3 * |e.w|)).sum ≤
            18 * Δ + (3 * |netOneLocalX H b / Real.sqrt 3| + 3 * |(netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2|) := by
          intro b
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_of_nonneg hΔ_nn]
          have h1 := abs_add_le Δ ((netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2)
          have h2 := abs_add_le Δ (netOneLocalX H b / Real.sqrt 3)
          rw [abs_of_nonneg hΔ_nn] at h1 h2
          linarith
        have hsum_le := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hterm b
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
        have hve_Λ : ∑ b : Fin N, (3 * |netOneLocalX H b / Real.sqrt 3| + 3 * |(netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2|) ≤ Λ := by
          dsimp only [Λ]; unfold cmpPertNorm
          have h1 : ∑ b : Fin N, (3 * |netOneLocalX H b / Real.sqrt 3| + 3 * |(netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2|) ≤
              ∑ b : Fin N, (|H.oneLocalX b| + |H.oneLocalZ b| +
                3 * |netOneLocalX H b / Real.sqrt 3| + 3 * |(netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2|) :=
            Finset.sum_le_sum fun b _ => by linarith [abs_nonneg (H.oneLocalX b), abs_nonneg (H.oneLocalZ b)]
          have h2 : 0 ≤ (H.twoLocal.map fun t => |t.coeff| + 3 * |termAmp t| *
              ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|).sum := by
            induction H.twoLocal with
            | nil => simp
            | cons t tl ih =>
                simp only [List.map_cons, List.sum_cons]
                have hs0 : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j| :=
                  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
                linarith [abs_nonneg t.coeff, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg (termAmp t))) hs0]
          linarith [abs_nonneg (netConstShift H), abs_nonneg H.constShift]
        linarith
      have hinter_bd : (interEdges.map fun e => 3 * |e.w|).sum ≤ s * Λ := by
        dsimp only [interEdges]
        have hlist : ∀ l : List (TwoLocalXZTerm N),
            ((l.flatMap fun t => (List.finRange 4).flatMap fun i => (List.finRange 4).map fun j =>
              (⟨blockEmb 4 N t.u i, blockEmb 4 N t.v j,
                fun h => blockEmb_disjoint 4 N (ne_of_lt t.huv) i j h,
                Real.sqrt Δ * termAmp t * cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j⟩ : SignedHeisEdge (4 * N))).map
              fun e => 3 * |e.w|).sum =
            s * (l.map fun t => 3 * |termAmp t| *
              ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|).sum := by
          intro l; induction l with
          | nil => simp
          | cons t tl ih =>
              rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, mul_add]
              apply congrArg (· + s * _)
              have hf4 : ∀ (f : Fin 4 → List (SignedHeisEdge (4 * N))),
                  (((List.finRange 4).flatMap f).map fun e => 3 * |e.w|).sum =
                  ∑ i : Fin 4, ((f i).map fun e => 3 * |e.w|).sum := fun f => by
                rw [show List.finRange 4 = [0, 1, 2, 3] by decide, Fin.sum_univ_four]
                simp [List.flatMap_cons, List.map_append, List.sum_append, add_assoc]
              rw [hf4, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [show List.finRange 4 = [0, 1, 2, 3] by decide, Fin.sum_univ_four]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                abs_mul, hsqrtΔ, abs_of_pos hs_pos]
              ring
        rw [hlist H.twoLocal]
        have hvm_Λ : (H.twoLocal.map fun t => 3 * |termAmp t| *
            ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|).sum ≤ Λ := by
          dsimp only [Λ]; unfold cmpPertNorm
          have h1 : (H.twoLocal.map fun t => 3 * |termAmp t| *
              ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|).sum ≤
              (H.twoLocal.map fun t => |t.coeff| + 3 * |termAmp t| *
                ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|).sum := by
            induction H.twoLocal with
            | nil => simp
            | cons t tl ih => simp only [List.map_cons, List.sum_cons]; linarith [abs_nonneg t.coeff]
          have h2 : 0 ≤ ∑ b : Fin N, (|H.oneLocalX b| + |H.oneLocalZ b| +
              3 * |netOneLocalX H b / Real.sqrt 3| + 3 * |(netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2|) :=
            Finset.sum_nonneg fun _ _ => by positivity
          linarith [abs_nonneg (netConstShift H), abs_nonneg H.constShift]
        exact mul_le_mul_of_nonneg_left hvm_Λ hs_pos.le
      linarith
    have hB1_9 : B ≤ B ^ 9 := by simpa using hB_pow 1 9 (by omega)
    have hB5_9 : B ^ 5 ≤ B ^ 9 := hB_pow 5 9 (by omega)
    have hND_B : 24 * (N : ℝ) * Δ ≤ (24 * 10 ^ 36 : ℝ) * B ^ 9 := by
      have h1 := mul_le_mul hN_le hΔ_le hΔ_nn (by linarith)
      have h2 : B * ((10 ^ 36 : ℝ) * B ^ 8) = (10 ^ 36 : ℝ) * B ^ 9 := by ring
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 24)
      calc 24 * (N : ℝ) * Δ = 24 * ((N : ℝ) * Δ) := by ring
        _ ≤ 24 * ((10 ^ 36 : ℝ) * B ^ 9) := h3
        _ = (24 * 10 ^ 36 : ℝ) * B ^ 9 := by ring
    have hsΛ_B : s * Λ ≤ (10 ^ 23 : ℝ) * B ^ 9 := by
      have h1 := mul_le_mul hs_le hΛ_le hΛ_pos.le (by positivity)
      have h2 : (10 ^ 18 : ℝ) * B ^ 4 * ((10 ^ 5 : ℝ) * B) = (10 ^ 23 : ℝ) * B ^ 5 := by ring
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left hB5_9 (by positivity : (0 : ℝ) ≤ (10 ^ 23 : ℝ))
      exact le_trans h1 h3
    have h2Λ_B : 2 * Λ ≤ (2 * 10 ^ 5 : ℝ) * B ^ 9 := by
      have h1 := mul_le_mul_of_nonneg_left hΛ_le (by norm_num : (0 : ℝ) ≤ 2)
      have h2 := mul_le_mul_of_nonneg_left hB1_9 (by positivity : (0 : ℝ) ≤ (2 * 10 ^ 5 : ℝ))
      calc 2 * Λ ≤ 2 * ((10 ^ 5 : ℝ) * B) := h1
        _ = (2 * 10 ^ 5 : ℝ) * B := by ring
        _ ≤ (2 * 10 ^ 5 : ℝ) * B ^ 9 := h2
    have htot_coef : (24 * 10 ^ 36 : ℝ) * B ^ 9 + (2 * 10 ^ 5 : ℝ) * B ^ 9 + (10 ^ 23 : ℝ) * B ^ 9 ≤
        (10 ^ 40 : ℝ) * B ^ 9 := by
      have hnn : 0 ≤ B ^ 9 := by positivity
      have hc : (24 * 10 ^ 36 : ℝ) + (2 * 10 ^ 5 : ℝ) + (10 ^ 23 : ℝ) ≤ (10 ^ 40 : ℝ) := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hc hnn
      rw [add_mul, add_mul] at hmul
      exact hmul
    change simpleHam.totNorm ≤ _
    exact le_trans hsimp_le (le_trans hraw_tot (le_trans (add_le_add (add_le_add hND_B h2Λ_B) hsΛ_B) htot_coef))
  have hG_err : |QMC.Reduction.groundEnergy G.ham.toMatrix - QMC.Reduction.groundEnergy H.toMatrix| ≤ ε := by
    have hmat_eq : G.ham.toMatrix =
        (Δ : ℂ) • cmpGlobalH0 N + ((Real.sqrt Δ : ℝ) : ℂ) • cmpGlobalVm H + cmpGlobalVe H := by
      change (mergeSimpleHam rawHam).toMatrix = _
      rw [mergeSimpleHam_toMatrix, hraw_mat]
    rw [hmat_eq]
    exact cmp_global_heisenberg_simulation H hε
  refine ⟨G, rfl, ?_, hG_norm, hG_err⟩
  change ((mergeEdgesList rawHam.edges).filter fun e => decide (e.w ≠ 0)).length ≤ 6 * N + 16 * H.twoLocal.length
  exact le_trans (List.length_filter_le _ _) (le_trans hlen_m (by omega))

/-! ### 3. Master Theorem: Bounded-Radius `≤ 6`-Local `PauliXZHam` → Positive Triangular Heisenberg -/

/-- Exact radius progression through the 4 mediator rounds + `CMPGlobal`. -/
def pauli6GridRadius (R₀ D₀ : ℕ) : ℕ :=
  let D1 := max (6 * D₀) 6
  let R1 := (D₀ + 1) * R₀ + D₀
  let D2 := max (6 * D1) 6
  let R2 := (D1 + 1) * R1 + D1
  let D3 := max (6 * D2) 6
  let R3 := (D2 + 1) * R2 + D2
  let R4 := (D3 + 1) * R3 + D3
  2 * R4 + 1

theorem gridPauli6_to_posTri (R₀ D₀ : ℕ) :
    ∃ (C_N C_E : ℕ) (C_W : ℝ) (D_W : ℕ), 0 < C_W ∧
      ∀ {N : ℕ} (H : PauliXZHam N) (pos : Fin N → Point),
        (∀ t ∈ H, t.ops.length ≤ 6) →
        Function.Injective pos →
        HasTermRadius H pos R₀ →
        (∀ q : Fin N, pauliTermDeg H q ≤ D₀) →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ (sites : List Point) (_hnd : sites.Nodup)
            (weights : List (Fin sites.length × Fin sites.length × ℚ))
            (C_shift : ℝ),
            sites.length ≤ C_N * (N + H.length + 1) ∧
            weights.length ≤ C_E * (N + H.length + 1) ∧
            (∀ e ∈ weights, 0 < e.2.2) ∧
            (∀ e ∈ weights, (e.2.2 : ℝ) ≤
              C_W * (pauliHamNorm H + (N : ℝ) + (H.length : ℝ) + 1 / ε + ε + 1) ^ D_W) ∧
            (∀ e ∈ weights, triAdj sites[e.1.val] sites[e.2.1.val]) ∧
            |QMC.Reduction.groundEnergy ((weights.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg sites.length e.1 e.2.1).sum) +
              C_shift - QMC.Reduction.groundEnergy (pauliXZHamMat H)| ≤ ε := by
  let R_fin := pauli6GridRadius R₀ D₀
  obtain ⟨CN_tri, CE_tri, CW_tri, DW_tri, hCW_tri, htri⟩ := gridSignedHeis_to_posTri R_fin
  -- Keep stage constants completely opaque via `obtain` so `linarith`/`whnf` never expand `((10^13)^9)^9^9`!
  obtain ⟨c13, hc13⟩ : ∃ c : ℝ, c = (10 ^ 13 : ℝ) := ⟨_, rfl⟩
  obtain ⟨c40, hc40⟩ : ∃ c : ℝ, c = (10 ^ 40 : ℝ) := ⟨_, rfl⟩
  have hc13_nn : 0 ≤ c13 := by rw [hc13]; positivity
  have hc40_nn : 0 ≤ c40 := by rw [hc40]; positivity
  obtain ⟨A1, hA1_eq⟩ : ∃ x : ℝ, x = c13 * 6 ^ 9 + 17 := ⟨_, rfl⟩
  obtain ⟨A2, hA2_eq⟩ : ∃ x : ℝ, x = c13 * (A1 + 17) ^ 9 + 107 := ⟨_, rfl⟩
  obtain ⟨A3, hA3_eq⟩ : ∃ x : ℝ, x = c13 * (A2 + 107) ^ 9 + 1007 := ⟨_, rfl⟩
  obtain ⟨A4, hA4_eq⟩ : ∃ x : ℝ, x = c13 * (A3 + 1007) ^ 9 + 1118 := ⟨_, rfl⟩
  obtain ⟨A5, hA5_eq⟩ : ∃ x : ℝ, x = c40 * (A4 + 1118) ^ 9 + 160000 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A1 := by
    rw [hA1_eq]
    have h0 : 0 ≤ c13 * 6 ^ 9 := by positivity
    linarith only [h0]
  have hA2 : 1 ≤ A2 := by
    rw [hA2_eq]
    have h0 : 0 ≤ c13 * (A1 + 17) ^ 9 := by positivity
    linarith only [h0]
  have hA3 : 1 ≤ A3 := by
    rw [hA3_eq]
    have h0 : 0 ≤ c13 * (A2 + 107) ^ 9 := by positivity
    linarith only [h0]
  have hA4 : 1 ≤ A4 := by
    rw [hA4_eq]
    have h0 : 0 ≤ c13 * (A3 + 1007) ^ 9 := by positivity
    linarith only [h0]
  have hA5 : 1 ≤ A5 := by
    rw [hA5_eq]
    have h0 : 0 ≤ c40 * (A4 + 1118) ^ 9 := by positivity
    linarith only [h0]
  let C_W : ℝ := CW_tri * A5 ^ DW_tri
  let D_W : ℕ := 59049 * DW_tri
  let C_N : ℕ := 4444 + CN_tri * 40000
  let C_E : ℕ := CE_tri * 40000
  have hCW_pos : 0 < C_W := mul_pos hCW_tri (pow_pos (by linarith only [hA5]) DW_tri)
  refine ⟨C_N, C_E, C_W, D_W, hCW_pos, ?_⟩
  intro N H pos h6 hpos hrad hdeg ε hε
  have hε6 : 0 < ε / 6 := by positivity
  -- Round 1 (`6 → 4`):
  obtain ⟨M1, H1, pos1, hM1, hL1, h4, hpos1, hrad1, hdeg1, hnorm1, herr1⟩ :=
    gridPauli_split_step H pos R₀ D₀ hpos hrad hdeg 4 false (by simpa using h6) hε6
  -- Round 2 (`4 → 3`):
  obtain ⟨M2, H2, pos2, hM2, hL2, h3, hpos2, hrad2, hdeg2, hnorm2, herr2⟩ :=
    gridPauli_split_step H1 pos1 _ _ hpos1 hrad1 hdeg1 3 false (by simpa using h4) hε6
  -- Round 3 (`3 → 2`):
  obtain ⟨M3, H3, pos3, hM3, hL3, h2, hpos3, hrad3, hdeg3, hnorm3, herr3⟩ :=
    gridPauli_split_step H2 pos2 _ _ hpos2 hrad2 hdeg2 2 true (by simpa using h3) hε6
  -- Round 4 (`2 → RealXZHam`):
  obtain ⟨M4, H_real, pos4, hM4, htwoL, hpos4, hrad4, hnorm4, herr4⟩ :=
    gridPauli2_to_gridRealXZ H3 pos3 _ _ hpos3 hrad3 hdeg3 (by simpa using h2) hε6
  -- Round 5 (`RealXZHam → GridSignedHeis R_fin`):
  obtain ⟨G, hGN, hGE, hGnorm, herr5⟩ :=
    gridRealXZ_to_gridSignedHeis H_real pos4 _ hpos4 hrad4 hε6
  -- Round 6 (`GridSignedHeis R_fin → PosTri`):
  obtain ⟨sites, hnd, weights, C_shift, hSlen, hWlen, hWpos, hWbd, hWadj, herr6⟩ :=
    htri G hε6
  rw [← hc13] at hnorm1 hnorm2 hnorm3 hnorm4
  rw [← hc40] at hGnorm
  -- Vertex & edge count bounds:
  have hN4_le : N + M1 + M2 + M3 + M4 ≤ N + 1111 * H.length := by omega
  have hGN_le : G.N ≤ 4444 * (N + H.length + 1) := by omega
  have hGE_le : G.ham.edges.length ≤ 40000 * (N + H.length + 1) := by omega
  -- Monomial norm bounds through all 6 stages (with opaque `B` so `linarith` never expands `B^59049`!):
  obtain ⟨B, hB_def⟩ : ∃ x : ℝ, x = pauliHamNorm H + (N : ℝ) + (H.length : ℝ) + 1 / ε + ε + 1 := ⟨_, rfl⟩
  have hH_nn : 0 ≤ pauliHamNorm H := pauliHamNorm_nonneg H
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  have hL_nn : (0 : ℝ) ≤ (H.length : ℝ) := Nat.cast_nonneg _
  have hinv_pos : (0 : ℝ) < 1 / ε := by positivity
  have hinv6_pos : (0 : ℝ) < 1 / (ε / 6) := by positivity
  have hB1 : 1 ≤ B := by linarith only [hB_def, hH_nn, hN_nn, hL_nn, hinv_pos, hε]
  have hB_pow : ∀ k l : ℕ, k ≤ l → B ^ k ≤ B ^ l := fun k l hkl => pow_le_pow_right₀ hB1 hkl
  have hinv6 : 1 / (ε / 6) = 6 * (1 / ε) := by field_simp [hε.ne']
  have hnormH_le : pauliHamNorm H ≤ B := by linarith only [hB_def, hN_nn, hL_nn, hinv_pos, hε]
  have hN_le : (N : ℝ) ≤ B := by linarith only [hB_def, hH_nn, hL_nn, hinv_pos, hε]
  have hL_le : (H.length : ℝ) ≤ B := by linarith only [hB_def, hH_nn, hN_nn, hinv_pos, hε]
  have hinv_le : 1 / ε ≤ B := by linarith only [hB_def, hH_nn, hN_nn, hL_nn, hε]
  have heps_le : ε ≤ B := by linarith only [hB_def, hH_nn, hN_nn, hL_nn, hinv_pos]
  -- Stage 1:
  have hB1_le : pauliHamNorm H1 ≤ c13 * 6 ^ 9 * B ^ 9 := by
    have harg : pauliHamNorm H + (H.length : ℝ) + 1 / (ε / 6) + 1 ≤ 6 * B := by
      rw [hinv6]; linarith only [hB_def, hH_nn, hN_nn, hL_nn, hinv_pos, hε]
    have hnn : 0 ≤ pauliHamNorm H + (H.length : ℝ) + 1 / (ε / 6) + 1 := by
      linarith only [hH_nn, hL_nn, hinv6_pos]
    calc pauliHamNorm H1
        ≤ c13 * (pauliHamNorm H + (H.length : ℝ) + 1 / (ε / 6) + 1) ^ 9 := hnorm1
      _ ≤ c13 * (6 * B) ^ 9 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn harg 9) hc13_nn
      _ = c13 * 6 ^ 9 * B ^ 9 := by rw [mul_pow, mul_assoc]
  -- Stage 2:
  have hB2_le : pauliHamNorm H2 ≤ c13 * (A1 + 17) ^ 9 * B ^ 81 := by
    have hL1_R : (H1.length : ℝ) ≤ 10 * B := by
      have h1 : (H1.length : ℝ) ≤ 10 * (H.length : ℝ) := by exact_mod_cast hL1
      linarith only [h1, hL_le]
    have hB_9 : B ≤ B ^ 9 := by simpa using hB_pow 1 9 (by omega)
    have h1_9 : 1 ≤ B ^ 9 := by simpa using hB_pow 0 9 (by omega)
    have harg : pauliHamNorm H1 + (H1.length : ℝ) + 1 / (ε / 6) + 1 ≤ (A1 + 17) * B ^ 9 := by
      rw [hinv6]
      have hnnB : 0 ≤ B ^ 9 := by positivity
      have hcoef : c13 * 6 ^ 9 + 10 + 6 + 1 ≤ A1 + 17 := by linarith only [hA1_eq]
      have hmul := mul_le_mul_of_nonneg_right hcoef hnnB
      rw [add_mul, add_mul, add_mul, one_mul] at hmul
      have h10 : (H1.length : ℝ) ≤ 10 * B ^ 9 := by linarith only [hL1_R, hB_9]
      have h6 : 6 * (1 / ε) ≤ 6 * B ^ 9 := by linarith only [hinv_le, hB_9]
      exact le_trans (add_le_add (add_le_add (add_le_add hB1_le h10) h6) h1_9) hmul
    have hnn : 0 ≤ pauliHamNorm H1 + (H1.length : ℝ) + 1 / (ε / 6) + 1 := by
      have h1 := pauliHamNorm_nonneg H1; have h2 : (0 : ℝ) ≤ (H1.length : ℝ) := Nat.cast_nonneg _
      linarith only [h1, h2, hinv6_pos]
    calc pauliHamNorm H2
        ≤ c13 * (pauliHamNorm H1 + (H1.length : ℝ) + 1 / (ε / 6) + 1) ^ 9 := hnorm2
      _ ≤ c13 * ((A1 + 17) * B ^ 9) ^ 9 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn harg 9) hc13_nn
      _ = c13 * (A1 + 17) ^ 9 * B ^ 81 := by rw [mul_pow, ← pow_mul, mul_assoc]
  -- Stage 3:
  have hB3_le : pauliHamNorm H3 ≤ c13 * (A2 + 107) ^ 9 * B ^ 729 := by
    have hL2_R : (H2.length : ℝ) ≤ 100 * B := by
      have h1 : H2.length ≤ 100 * H.length := by omega
      have h2 : (H2.length : ℝ) ≤ 100 * (H.length : ℝ) := by exact_mod_cast h1
      linarith only [h2, hL_le]
    have hB_81 : B ≤ B ^ 81 := by simpa using hB_pow 1 81 (by omega)
    have h1_81 : 1 ≤ B ^ 81 := by simpa using hB_pow 0 81 (by omega)
    have harg : pauliHamNorm H2 + (H2.length : ℝ) + 1 / (ε / 6) + 1 ≤ (A2 + 107) * B ^ 81 := by
      rw [hinv6]
      have hnnB : 0 ≤ B ^ 81 := by positivity
      have hcoef : c13 * (A1 + 17) ^ 9 + 100 + 6 + 1 ≤ A2 + 107 := by linarith only [hA2_eq]
      have hmul := mul_le_mul_of_nonneg_right hcoef hnnB
      rw [add_mul, add_mul, add_mul, one_mul] at hmul
      have h100 : (H2.length : ℝ) ≤ 100 * B ^ 81 := by linarith only [hL2_R, hB_81]
      have h6 : 6 * (1 / ε) ≤ 6 * B ^ 81 := by linarith only [hinv_le, hB_81]
      exact le_trans (add_le_add (add_le_add (add_le_add hB2_le h100) h6) h1_81) hmul
    have hnn : 0 ≤ pauliHamNorm H2 + (H2.length : ℝ) + 1 / (ε / 6) + 1 := by
      have h1 := pauliHamNorm_nonneg H2; have h2 : (0 : ℝ) ≤ (H2.length : ℝ) := Nat.cast_nonneg _
      linarith only [h1, h2, hinv6_pos]
    calc pauliHamNorm H3
        ≤ c13 * (pauliHamNorm H2 + (H2.length : ℝ) + 1 / (ε / 6) + 1) ^ 9 := hnorm3
      _ ≤ c13 * ((A2 + 107) * B ^ 81) ^ 9 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn harg 9) hc13_nn
      _ = c13 * (A2 + 107) ^ 9 * B ^ 729 := by rw [mul_pow, ← pow_mul, mul_assoc]
  -- Stage 4:
  have hB4_le : realXZHamNorm H_real ≤ c13 * (A3 + 1007) ^ 9 * B ^ 6561 := by
    have hL3_R : (H3.length : ℝ) ≤ 1000 * B := by
      have h1 : H3.length ≤ 1000 * H.length := by omega
      have h2 : (H3.length : ℝ) ≤ 1000 * (H.length : ℝ) := by exact_mod_cast h1
      linarith only [h2, hL_le]
    have hB_729 : B ≤ B ^ 729 := by simpa using hB_pow 1 729 (by omega)
    have h1_729 : 1 ≤ B ^ 729 := by simpa using hB_pow 0 729 (by omega)
    have harg : pauliHamNorm H3 + (H3.length : ℝ) + 1 / (ε / 6) + 1 ≤ (A3 + 1007) * B ^ 729 := by
      rw [hinv6]
      have hnnB : 0 ≤ B ^ 729 := by positivity
      have hcoef : c13 * (A2 + 107) ^ 9 + 1000 + 6 + 1 ≤ A3 + 1007 := by linarith only [hA3_eq]
      have hmul := mul_le_mul_of_nonneg_right hcoef hnnB
      rw [add_mul, add_mul, add_mul, one_mul] at hmul
      have h1000 : (H3.length : ℝ) ≤ 1000 * B ^ 729 := by linarith only [hL3_R, hB_729]
      have h6 : 6 * (1 / ε) ≤ 6 * B ^ 729 := by linarith only [hinv_le, hB_729]
      exact le_trans (add_le_add (add_le_add (add_le_add hB3_le h1000) h6) h1_729) hmul
    have hnn : 0 ≤ pauliHamNorm H3 + (H3.length : ℝ) + 1 / (ε / 6) + 1 := by
      have h1 := pauliHamNorm_nonneg H3; have h2 : (0 : ℝ) ≤ (H3.length : ℝ) := Nat.cast_nonneg _
      linarith only [h1, h2, hinv6_pos]
    calc realXZHamNorm H_real
        ≤ c13 * (pauliHamNorm H3 + (H3.length : ℝ) + 1 / (ε / 6) + 1) ^ 9 := hnorm4
      _ ≤ c13 * ((A3 + 1007) * B ^ 729) ^ 9 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn harg 9) hc13_nn
      _ = c13 * (A3 + 1007) ^ 9 * B ^ 6561 := by rw [mul_pow, ← pow_mul, mul_assoc]
  -- Stage 5:
  have hB5_le : G.ham.totNorm ≤ c40 * (A4 + 1118) ^ 9 * B ^ 59049 := by
    have hB_6561 : B ≤ B ^ 6561 := by simpa using hB_pow 1 6561 (by omega)
    have h1_6561 : 1 ≤ B ^ 6561 := by simpa using hB_pow 0 6561 (by omega)
    have harg : realXZHamNorm H_real + ((N + M1 + M2 + M3 + M4 : ℕ) : ℝ) + 1 / (ε / 6) + ε / 6 + 1 ≤
        (A4 + 1118) * B ^ 6561 := by
      rw [hinv6]
      have hN4' : ((N + M1 + M2 + M3 + M4 : ℕ) : ℝ) ≤ 1112 * B ^ 6561 := by
        have h1 : ((N + M1 + M2 + M3 + M4 : ℕ) : ℝ) ≤ (N : ℝ) + 1111 * (H.length : ℝ) := by exact_mod_cast hN4_le
        linarith only [h1, hN_le, hL_le, hB_6561]
      have h6 : 6 * (1 / ε) ≤ 6 * B ^ 6561 := by linarith only [hinv_le, hB_6561]
      have he : ε / 6 ≤ B ^ 6561 := by linarith only [heps_le, hB_6561, hε]
      have hnnB : 0 ≤ B ^ 6561 := by positivity
      have hcoef : c13 * (A3 + 1007) ^ 9 + 1112 + 6 + 1 + 1 ≤ A4 + 1118 := by linarith only [hA4_eq]
      have hmul := mul_le_mul_of_nonneg_right hcoef hnnB
      rw [add_mul, add_mul, add_mul, add_mul, one_mul] at hmul
      exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add hB4_le hN4') h6) he) h1_6561) hmul
    have hnn : 0 ≤ realXZHamNorm H_real + ((N + M1 + M2 + M3 + M4 : ℕ) : ℝ) + 1 / (ε / 6) + ε / 6 + 1 := by
      have h0 : 0 ≤ realXZHamNorm H_real := by
        unfold realXZHamNorm
        have h1 : 0 ≤ ∑ b : Fin (N + M1 + M2 + M3 + M4), (|H_real.oneLocalX b| + |H_real.oneLocalZ b|) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have h2 : 0 ≤ (H_real.twoLocal.map fun t => |t.coeff|).sum := by
          induction H_real.twoLocal with
          | nil => simp
          | cons a tl ih => simp only [List.map_cons, List.sum_cons]; linarith [abs_nonneg a.coeff]
        linarith [abs_nonneg H_real.constShift, Nat.cast_nonneg (α := ℝ) H_real.twoLocal.length]
      have h1 : (0 : ℝ) ≤ ((N + M1 + M2 + M3 + M4 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith only [h0, h1, hinv6_pos, hε6]
    calc G.ham.totNorm
        ≤ c40 * (realXZHamNorm H_real + ((N + M1 + M2 + M3 + M4 : ℕ) : ℝ) + 1 / (ε / 6) + ε / 6 + 1) ^ 9 := hGnorm
      _ ≤ c40 * ((A4 + 1118) * B ^ 6561) ^ 9 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn harg 9) hc40_nn
      _ = c40 * (A4 + 1118) ^ 9 * B ^ 59049 := by rw [mul_pow, ← pow_mul, mul_assoc]
  -- Stage 6 weight bound:
  have hWbd_fin : ∀ e ∈ weights, (e.2.2 : ℝ) ≤ C_W * B ^ D_W := by
    intro e he
    have hB_59 : B ≤ B ^ 59049 := by simpa using hB_pow 1 59049 (by omega)
    have h1_59 : 1 ≤ B ^ 59049 := by simpa using hB_pow 0 59049 (by omega)
    have hGE_R : (G.ham.edges.length : ℝ) ≤ 120000 * B ^ 59049 := by
      have h1 : (G.ham.edges.length : ℝ) ≤ 40000 * ((N : ℝ) + (H.length : ℝ) + 1) := by exact_mod_cast hGE_le
      have h2 : (N : ℝ) + (H.length : ℝ) + 1 ≤ 3 * B := by linarith only [hN_le, hL_le, hB1]
      linarith only [h1, h2, hB_59]
    have harg : G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / (ε / 6) + ε / 6 + 1 ≤ A5 * B ^ 59049 := by
      rw [hinv6]
      have h6 : 6 * (1 / ε) ≤ 6 * B ^ 59049 := by linarith only [hinv_le, hB_59]
      have he' : ε / 6 ≤ B ^ 59049 := by linarith only [heps_le, hB_59, hε]
      have hnnB : 0 ≤ B ^ 59049 := by positivity
      have hcoef : c40 * (A4 + 1118) ^ 9 + 120000 + 6 + 1 + 1 ≤ A5 := by linarith only [hA5_eq]
      have hmul := mul_le_mul_of_nonneg_right hcoef hnnB
      rw [add_mul, add_mul, add_mul, add_mul, one_mul] at hmul
      exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add hB5_le hGE_R) h6) he') h1_59) hmul
    have hnn : 0 ≤ G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / (ε / 6) + ε / 6 + 1 := by
      have h0 := G.ham.totNorm_nonneg
      have h1 : (0 : ℝ) ≤ (G.ham.edges.length : ℝ) := Nat.cast_nonneg _
      linarith only [h0, h1, hinv6_pos, hε6]
    calc (e.2.2 : ℝ)
        ≤ CW_tri * (G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / (ε / 6) + ε / 6 + 1) ^ DW_tri := hWbd e he
      _ ≤ CW_tri * (A5 * B ^ 59049) ^ DW_tri :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn harg DW_tri) hCW_tri.le
      _ = C_W * B ^ D_W := by
          dsimp only [C_W, D_W]; rw [mul_pow, ← pow_mul, mul_assoc]
  refine ⟨sites, hnd, weights, C_shift, ?_, ?_, hWpos, ?_, hWadj, ?_⟩
  · calc sites.length ≤ G.N + CN_tri * G.ham.edges.length := hSlen
      _ ≤ 4444 * (N + H.length + 1) + CN_tri * (40000 * (N + H.length + 1)) :=
          Nat.add_le_add hGN_le (Nat.mul_le_mul_left CN_tri hGE_le)
      _ = C_N * (N + H.length + 1) := by dsimp only [C_N]; ring
  · calc weights.length ≤ CE_tri * G.ham.edges.length := hWlen
      _ ≤ CE_tri * (40000 * (N + H.length + 1)) := Nat.mul_le_mul_left CE_tri hGE_le
      _ = C_E * (N + H.length + 1) := by dsimp only [C_E]; ring
  · rw [← hB_def]; exact hWbd_fin
  · have h1 := abs_le.mp herr1; have h2 := abs_le.mp herr2
    have h3 := abs_le.mp herr3; have h4 := abs_le.mp herr4
    have h5 := abs_le.mp herr5; have h6' := abs_le.mp herr6
    rw [abs_le]; constructor <;> linarith

end
end QMC.Preconditions.GridPauliToHeis
