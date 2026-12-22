import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import QMC.Routing.InducedLattice
import QMC.Preconditions.SingletDimerBDL
import QMC.Preconditions.SignedToPosTri

/-!
# Generic Parallel Path Subdivision & Degree-3 Reduction on `ℤ²`

Provides the two foundational `O(1)`-round parallel singlet-dimer BDL engines needed by
`GridToSignedTri.lean`:

1. **`subdivideOddPaths`**: Given any simple `SignedHeisHam N` embedded injectively on `ℤ²`,
   and for each edge `e` an even-length list of fresh interior points `pts(e)` (so the path
   `pos u :: pts(e) ++ [pos v]` has odd length `2k + 1 ≤ 3^m`), runs **`m` parallel `posSub`
   BDL rounds** to replace every edge `e` by its chain of unit edges along `pts(e)`, with
   explicit linear vertex/edge blowup, exact edge-set bijection with consecutive chain pairs,
   and polynomial `totNorm` bound!

2. **`reduceDegToThree`**: Given any `GridSignedHeis R` (simple signed Heisenberg Hamiltonian
   embedded injectively on `ℤ²` with edge `L_∞` radius `≤ R`), runs **1 parallel `posSub` round**
   followed by **`Nat.clog 2 ((2 * R + 1) ^ 2)` parallel `fork` rounds** (a fixed constant
   depending only on `R`!) to produce a `GridSignedHeis R'` whose maximum vertex degree is
   **`≤ 3`**, with linear vertex/edge blowup (constant depending only on `R`) and polynomial `totNorm`!
-/

namespace QMC.Preconditions.SubdivideGrid

open Matrix BigOperators Finset QMC.Spin QMC.Routing QMC.Reduction
open QMC.Preconditions.BDL QMC.Preconditions.Mediator QMC.Preconditions.SingletDimer
open QMC.Preconditions.SignedToPosTri

noncomputable section

/-! ### 1. Core Structures & Universal Polynomial Norm Helpers -/

/-- A simple signed Heisenberg Hamiltonian injectively embedded on `ℤ²` with edge `L_∞` radius `≤ R`. -/
structure GridSignedHeis (R : ℕ) where
  N : ℕ
  pos : Fin N → Point
  pos_inj : Function.Injective pos
  ham : SignedHeisHam N
  edges_nodup : (ham.edges.map fun e => (e.u, e.v)).Nodup
  edges_lt : ∀ e ∈ ham.edges, e.u.val < e.v.val
  edges_nonzero : ∀ e ∈ ham.edges, e.w ≠ 0
  edges_rad : ∀ e ∈ ham.edges,
    |(pos e.u).1 - (pos e.v).1| ≤ (R : ℤ) ∧ |(pos e.u).2 - (pos e.v).2| ≤ (R : ℤ)

/-- Vertex degree of `u : Fin N` in an edge list `edges`. -/
def edgeDeg {N : ℕ} (edges : List (SignedHeisEdge N)) (u : Fin N) : ℕ :=
  (edges.filter fun e => decide (e.u = u ∨ e.v = u)).length

lemma parallelDimerDelta_pos' {N M : ℕ} (H : SignedHeisHam N)
    (gs : Fin M → DimerGadget N) {ε : ℝ} (hε : 0 < ε) :
    0 < parallelDimerDelta H gs ε := by
  unfold parallelDimerDelta
  have hΛ : 0 < max (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H gs).totNorm)
                    (parallelDimerTargetHam H gs).totNorm + 1 := by
    have h0 := (parallelDimerVmHam gs).totNorm_nonneg
    have h1 := le_max_left (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H gs).totNorm
    have h2 := le_max_left (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H gs).totNorm)
                           (parallelDimerTargetHam H gs).totNorm
    linarith
  positivity

lemma sum_sq_le_sq_sum_nn {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  have h1 : ∀ i ∈ s, f i ≤ ∑ j ∈ s, f j := fun i hi => Finset.single_le_sum hf hi
  calc ∑ i ∈ s, (f i) ^ 2 = ∑ i ∈ s, f i * f i := Finset.sum_congr rfl fun i _ => sq (f i)
    _ ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h1 i hi) (hf i hi)
    _ = (∑ i ∈ s, f i) * (∑ j ∈ s, f j) := (Finset.sum_mul ..).symm
    _ = (∑ i ∈ s, f i) ^ 2 := (sq _).symm

lemma filter_edgeNorm_le' {N : ℕ} (l : List (SignedHeisEdge N)) (p : SignedHeisEdge N → Bool) :
    ((l.filter p).map fun x => 3 * |x.w|).sum ≤ (l.map fun x => 3 * |x.w|).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases p a
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [abs_nonneg a.w]
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]; linarith

/-- Universal `parallelDimerDelta` polynomial bound: if `B ≥ 1`, `1/ε ≤ B`, `ε ≤ B`, and
    `vm.totNorm, ve.totNorm, target.totNorm ≤ C_Λ * B ^ 2` (with `C_Λ ≥ 1`), then
    `1 ≤ Δ`, `√Δ ≤ 6000 * C_Λ ^ 3 * B ^ 7`, and `Δ ≤ (6000 * C_Λ ^ 3) ^ 2 * B ^ 14`! -/
lemma parallelDimerDelta_poly_bound {N M : ℕ} (H : SignedHeisHam N)
    (gs : Fin M → DimerGadget N) {ε B C_Λ : ℝ} (hε : 0 < ε) (hB1 : 1 ≤ B) (hC1 : 1 ≤ C_Λ)
    (hinv : 1 / ε ≤ B) (heps : ε ≤ B)
    (hvm : (parallelDimerVmHam gs).totNorm ≤ C_Λ * B ^ 2)
    (hve : (parallelDimerVeHam H gs).totNorm ≤ C_Λ * B ^ 2)
    (htgt : (parallelDimerTargetHam H gs).totNorm ≤ C_Λ * B ^ 2) :
    1 ≤ parallelDimerDelta H gs ε ∧
    Real.sqrt (parallelDimerDelta H gs ε) ≤ 6000 * C_Λ ^ 3 * B ^ 7 ∧
    parallelDimerDelta H gs ε ≤ (6000 * C_Λ ^ 3) ^ 2 * B ^ 14 := by
  obtain ⟨Λ, hΛ_def⟩ : ∃ x : ℝ, x = max (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H gs).totNorm)
      (parallelDimerTargetHam H gs).totNorm + 1 := ⟨_, rfl⟩
  obtain ⟨s, hs_def⟩ : ∃ x : ℝ, x = (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε + 16 * Λ + 2 * ε + 2 := ⟨_, rfl⟩
  have hΔ_eq : parallelDimerDelta H gs ε = s ^ 2 := by
    dsimp only [parallelDimerDelta]; rw [← hΛ_def, ← hs_def]
  have hΛ_nn : 0 ≤ Λ := by
    have h0 := (parallelDimerVmHam gs).totNorm_nonneg
    have h1 := le_max_left (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H gs).totNorm
    have h2 := le_max_left (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H gs).totNorm)
                           (parallelDimerTargetHam H gs).totNorm
    linarith only [hΛ_def, h0, h1, h2]
  have hB2_ge1 : 1 ≤ B ^ 2 := one_le_pow₀ hB1
  have hΛ_le : Λ ≤ 2 * C_Λ * B ^ 2 := by
    have h1 : max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H gs).totNorm ≤ C_Λ * B ^ 2 :=
      max_le hvm hve
    have h2 : max (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H gs).totNorm)
                  (parallelDimerTargetHam H gs).totNorm ≤ C_Λ * B ^ 2 := max_le h1 htgt
    have hCB : 1 ≤ C_Λ * B ^ 2 := by nlinarith only [hC1, hB2_ge1]
    linarith only [hΛ_def, h2, hCB]
  have hs_pos : 0 < s := by rw [hs_def]; positivity
  have hs_ge1 : 1 ≤ s := by
    have h0 : 0 ≤ (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε := by positivity
    linarith only [hs_def, h0, hΛ_nn, hε]
  have hC_pow : C_Λ ≤ C_Λ ^ 2 ∧ C_Λ ^ 2 ≤ C_Λ ^ 3 ∧ 1 ≤ C_Λ ^ 3 := by
    refine ⟨?_, ?_, one_le_pow₀ hC1⟩
    · have h2 : C_Λ ^ 2 = C_Λ * C_Λ := sq C_Λ; nlinarith only [hC1, h2]
    · have h2 : 0 ≤ C_Λ ^ 2 := by positivity
      have h3 : C_Λ ^ 3 = C_Λ ^ 2 * C_Λ := by ring
      nlinarith only [hC1, h2, h3]
  have hB_pow : ∀ {a b : ℕ}, a ≤ b → B ^ a ≤ B ^ b := fun h => pow_le_pow_right₀ hB1 h
  have hΛ2 : Λ ^ 2 ≤ 4 * C_Λ ^ 2 * B ^ 4 := by
    have h1 := pow_le_pow_left₀ hΛ_nn hΛ_le 2
    have h2 : (2 * C_Λ * B ^ 2) ^ 2 = 4 * C_Λ ^ 2 * B ^ 4 := by ring
    linarith only [h1, h2]
  have hΛ3 : Λ ^ 3 ≤ 8 * C_Λ ^ 3 * B ^ 6 := by
    have h1 := pow_le_pow_left₀ hΛ_nn hΛ_le 3
    have h2 : (2 * C_Λ * B ^ 2) ^ 3 = 8 * C_Λ ^ 3 * B ^ 6 := by ring
    linarith only [h1, h2]
  have hB4_6 : B ^ 4 ≤ B ^ 6 := hB_pow (by norm_num)
  have hB2_7 : B ^ 2 ≤ B ^ 7 := hB_pow (by norm_num)
  have hB1_7 : B ≤ B ^ 7 := by simpa using hB_pow (a := 1) (b := 7) (by norm_num)
  have h1_7 : 1 ≤ B ^ 7 := one_le_pow₀ hB1
  have hCB46 : C_Λ ^ 2 * B ^ 4 ≤ C_Λ ^ 3 * B ^ 6 :=
    mul_le_mul hC_pow.2.1 hB4_6 (by positivity) (by positivity)
  have hCB27 : C_Λ * B ^ 2 ≤ C_Λ ^ 3 * B ^ 7 :=
    mul_le_mul (le_trans hC_pow.1 hC_pow.2.1) hB2_7 (by positivity) (by positivity)
  have hCB17 : B ≤ C_Λ ^ 3 * B ^ 7 := by
    have := mul_le_mul hC_pow.2.2 hB1_7 (by positivity) (by positivity); linarith only [this]
  have hCB07 : 1 ≤ C_Λ ^ 3 * B ^ 7 := by
    have := mul_le_mul hC_pow.2.2 h1_7 (by positivity) (by positivity); linarith only [this]
  have hdiv : (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε ≤ 5300 * C_Λ ^ 3 * B ^ 7 := by
    have hnum : 75 * Λ ^ 2 + 624 * Λ ^ 3 ≤ 5300 * C_Λ ^ 3 * B ^ 6 := by
      have hnn : 0 ≤ C_Λ ^ 3 * B ^ 6 := by positivity
      linarith only [hΛ2, hΛ3, hCB46, hnn]
    rw [div_eq_mul_inv, show ε⁻¹ = 1 / ε from (one_div ε).symm]
    have hmul := mul_le_mul hnum hinv (by positivity) (by positivity)
    have hp : 5300 * C_Λ ^ 3 * B ^ 6 * B = 5300 * C_Λ ^ 3 * B ^ 7 := by ring
    linarith only [hmul, hp]
  have hs_le : s ≤ 6000 * C_Λ ^ 3 * B ^ 7 := by
    linarith only [hs_def, hdiv, hΛ_le, hCB27, heps, hCB17, hCB07]
  rw [hΔ_eq, Real.sqrt_sq hs_pos.le]
  refine ⟨by nlinarith only [hs_ge1], hs_le, ?_⟩
  have hsq := pow_le_pow_left₀ hs_pos.le hs_le 2
  have hp : (6000 * C_Λ ^ 3 * B ^ 7) ^ 2 = (6000 * C_Λ ^ 3) ^ 2 * B ^ 14 := by ring
  linarith only [hsq, hp]

/-- Universal `totNorm` bound for `parallelDimerSimHam H_keep gs Δ` when `Δ = parallelDimerDelta H_keep gs ε`! -/
lemma parallelDimerSimHam_totNorm_le {N M : ℕ} (H : SignedHeisHam N)
    (gs : Fin M → DimerGadget N) {ε B C_Λ : ℝ} (hε : 0 < ε) (hB1 : 1 ≤ B) (hC1 : 1 ≤ C_Λ)
    (hM : (M : ℝ) ≤ B) (hinv : 1 / ε ≤ B) (heps : ε ≤ B)
    (hvm : (parallelDimerVmHam gs).totNorm ≤ C_Λ * B ^ 2)
    (hve : (parallelDimerVeHam H gs).totNorm ≤ C_Λ * B ^ 2)
    (htgt : (parallelDimerTargetHam H gs).totNorm ≤ C_Λ * B ^ 2) :
    (parallelDimerSimHam H gs (parallelDimerDelta H gs ε)).totNorm ≤
      (2 * 10 ^ 8 : ℝ) * C_Λ ^ 7 * B ^ 16 := by
  obtain ⟨hΔ1, hsqrtΔ, hΔ_le⟩ := parallelDimerDelta_poly_bound H gs hε hB1 hC1 hinv heps hvm hve htgt
  obtain ⟨Δ, hΔ_def⟩ : ∃ x : ℝ, x = parallelDimerDelta H gs ε := ⟨_, rfl⟩
  rw [← hΔ_def] at hΔ1 hsqrtΔ hΔ_le ⊢
  have hΔ_pos : 0 < Δ := by linarith only [hΔ1]
  have hsqrtΔ_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  -- Split `totNorm` of `parallelDimerSimHam`:
  have hH0_edge : (((dimerH0Ham N M).edges.map fun e => { e with w := Δ * e.w }).map
      fun e => 3 * |e.w|).sum = (3 / 2 : ℝ) * (M : ℝ) * Δ := by
    dsimp only [dimerH0Ham]
    rw [List.map_map, List.map_map]
    have hgen : ∀ l : List (Fin M),
        (l.map (((fun e : SignedHeisEdge (N + 2 * M) => 3 * |e.w|) ∘
          fun e : SignedHeisEdge (N + 2 * M) => { e with w := Δ * e.w }) ∘
          fun k => (⟨dimerA N M k, dimerB N M k, dimerA_ne_dimerB N M k, 1 / 2⟩ : SignedHeisEdge (N + 2 * M)))).sum =
        (3 / 2 : ℝ) * (l.length : ℝ) * Δ := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.length_cons,
            Nat.cast_add, Nat.cast_one, abs_mul, abs_of_pos hΔ_pos,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ih]
          ring
    simpa using hgen (List.finRange M)
  have hVm_edge : (((parallelDimerVmHam gs).edges.map fun e => { e with w := Real.sqrt Δ * e.w }).map
      fun e => 3 * |e.w|).sum = Real.sqrt Δ * (parallelDimerVmHam gs).edgeNorm := by
    unfold SignedHeisHam.edgeNorm
    rw [List.map_map]
    have hgen : ∀ l : List (SignedHeisEdge (N + 2 * M)),
        (l.map ((fun e => 3 * |e.w|) ∘ fun e => { e with w := Real.sqrt Δ * e.w })).sum =
        Real.sqrt Δ * (l.map fun e => 3 * |e.w|).sum := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply, abs_mul,
            abs_of_pos hsqrtΔ_pos, ih]
          ring
    exact hgen (parallelDimerVmHam gs).edges
  have htot_split : (parallelDimerSimHam H gs Δ).totNorm ≤
      3 * (M : ℝ) * Δ + Real.sqrt Δ * (parallelDimerVmHam gs).totNorm + (parallelDimerVeHam H gs).totNorm := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerSimHam
    simp only [List.map_append, List.sum_append]
    rw [hH0_edge, hVm_edge]
    have hconst : |Δ * (dimerH0Ham N M).const + (parallelDimerVeHam H gs).const| ≤
        (3 / 2 : ℝ) * (M : ℝ) * Δ + |(parallelDimerVeHam H gs).const| := by
      have h1 := abs_add_le (Δ * (dimerH0Ham N M).const) (parallelDimerVeHam H gs).const
      have hc : Δ * (dimerH0Ham N M).const = (3 / 2 : ℝ) * (M : ℝ) * Δ := by
        dsimp only [dimerH0Ham]; ring
      have hnn : 0 ≤ (3 / 2 : ℝ) * (M : ℝ) * Δ :=
        mul_nonneg (mul_nonneg (by norm_num) hM0) hΔ_pos.le
      rw [hc] at h1 ⊢
      rw [abs_of_nonneg hnn] at h1
      linarith only [h1]
    have hvm_e : (parallelDimerVmHam gs).edgeNorm ≤ (parallelDimerVmHam gs).totNorm := by
      unfold SignedHeisHam.totNorm; linarith only [abs_nonneg (parallelDimerVmHam gs).const]
    have hvm_mul := mul_le_mul_of_nonneg_left hvm_e hsqrtΔ_pos.le
    change |Δ * (dimerH0Ham N M).const + (parallelDimerVeHam H gs).const| +
        ((3 / 2 : ℝ) * (M : ℝ) * Δ + Real.sqrt Δ * (parallelDimerVmHam gs).edgeNorm +
          (parallelDimerVeHam H gs).edgeNorm) ≤
      3 * (M : ℝ) * Δ + Real.sqrt Δ * (parallelDimerVmHam gs).totNorm +
        (|(parallelDimerVeHam H gs).const| + (parallelDimerVeHam H gs).edgeNorm)
    linarith only [hconst, hvm_mul]
  -- Bound each of the 3 terms by `C_Λ ^ 7 * B ^ 16`:
  have hB_pow : ∀ {a b : ℕ}, a ≤ b → B ^ a ≤ B ^ b := fun h => pow_le_pow_right₀ hB1 h
  have hC_pow : ∀ {a b : ℕ}, a ≤ b → C_Λ ^ a ≤ C_Λ ^ b := fun h => pow_le_pow_right₀ hC1 h
  have ht1 : 3 * (M : ℝ) * Δ ≤ 3 * (6000 : ℝ) ^ 2 * C_Λ ^ 7 * B ^ 16 := by
    have h1 := mul_le_mul hM hΔ_le hΔ_pos.le (by linarith only [hB1])
    have hp : B * ((6000 * C_Λ ^ 3) ^ 2 * B ^ 14) = (6000 : ℝ) ^ 2 * C_Λ ^ 6 * B ^ 15 := by ring
    have hC67 : C_Λ ^ 6 ≤ C_Λ ^ 7 := hC_pow (by norm_num)
    have hB15 : B ^ 15 ≤ B ^ 16 := hB_pow (by norm_num)
    have hmul := mul_le_mul hC67 hB15 (by positivity) (by positivity)
    nlinarith only [h1, hp, hmul]
  have ht2 : Real.sqrt Δ * (parallelDimerVmHam gs).totNorm ≤ 6000 * C_Λ ^ 7 * B ^ 16 := by
    have h1 := mul_le_mul hsqrtΔ hvm (parallelDimerVmHam gs).totNorm_nonneg (by positivity)
    have hp : 6000 * C_Λ ^ 3 * B ^ 7 * (C_Λ * B ^ 2) = 6000 * C_Λ ^ 4 * B ^ 9 := by ring
    have hC47 : C_Λ ^ 4 ≤ C_Λ ^ 7 := hC_pow (by norm_num)
    have hB9 : B ^ 9 ≤ B ^ 16 := hB_pow (by norm_num)
    have hmul := mul_le_mul hC47 hB9 (by positivity) (by positivity)
    nlinarith only [h1, hp, hmul]
  have ht3 : (parallelDimerVeHam H gs).totNorm ≤ C_Λ ^ 7 * B ^ 16 := by
    have hC17 : C_Λ ^ 1 ≤ C_Λ ^ 7 := hC_pow (by norm_num)
    have hB2 : B ^ 2 ≤ B ^ 16 := hB_pow (by norm_num)
    have hmul := mul_le_mul (by simpa using hC17 : C_Λ ≤ C_Λ ^ 7) hB2 (by positivity) (by positivity)
    linarith only [hve, hmul]
  have hnn : 0 ≤ C_Λ ^ 7 * B ^ 16 := by positivity
  linarith only [htot_split, ht1, ht2, ht3, hnn]

/-! ### 2. Generic `m`-Round Parallel Odd-Length Path Subdivision (`subdivideOddPaths`) -/

/-- Unordered consecutive pairs of a path `l : List Point` (as a `Prop` predicate on `{p, q}`). -/
def isChainStep (p q : Point) : List Point → Prop
  | [] => False
  | [_] => False
  | a :: b :: tl => ((a = p ∧ b = q) ∨ (a = q ∧ b = p)) ∨ isChainStep p q (b :: tl)

lemma isChainStep_symm {p q : Point} {l : List Point} (h : isChainStep p q l) :
    isChainStep q p l := by
  induction l with
  | nil => exact h
  | cons a tl ih =>
      cases tl with
      | nil => exact h
      | cons b rest =>
          rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hrest
          · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (ih hrest)

lemma isChainStep_append_cons {p q : Point} (l₁ : List Point) (m : Point) (l₂ : List Point) :
    isChainStep p q (l₁ ++ m :: l₂) ↔
      isChainStep p q (l₁ ++ [m]) ∨ isChainStep p q (m :: l₂) := by
  induction l₁ with
  | nil => simp [isChainStep]
  | cons a tl ih =>
      cases tl with
      | nil =>
          simp only [List.cons_append, List.nil_append, isChainStep, or_false]
      | cons b rest =>
          simp only [List.cons_append, isChainStep] at ih ⊢
          rw [ih]; tauto

lemma isChainStep_reverse {p q : Point} (l : List Point) :
    isChainStep p q l.reverse ↔ isChainStep p q l := by
  induction l with
  | nil => simp [isChainStep]
  | cons a tl ih =>
      cases tl with
      | nil => simp [isChainStep]
      | cons b rest =>
          rw [List.reverse_cons, show (b :: rest).reverse ++ [a] = rest.reverse ++ [b, a] by simp [List.reverse_cons]]
          have h1 := isChainStep_append_cons (p := p) (q := q) rest.reverse b [a]
          rw [h1]
          have h2 : isChainStep p q (rest.reverse ++ [b]) ↔ isChainStep p q (b :: rest) := by
            rw [← List.reverse_cons]; exact ih
          rw [h2]
          simp only [isChainStep, or_false]
          tauto

private lemma sublist_flatMap_self {α β : Type*} {l₁ l₂ : List α} (f : α → List β) (h : l₁.Sublist l₂) :
    (l₁.flatMap f).Sublist (l₂.flatMap f) := by
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons a _ ih => simp only [List.flatMap_cons]; exact List.Sublist.trans ih (List.sublist_append_right _ _)
  | cons_cons a _ ih => simp only [List.flatMap_cons]; exact List.Sublist.append (List.Sublist.refl _) ih

/-- Split an even-length list `pts` (`pts.length = 2 * k`, `k ≥ 1`) into `(pts₁, a, pts₂, b, pts₃)`
    such that `pts₁ ++ a :: pts₂ ++ b :: pts₃ = pts`, all 3 sub-lists have even length, and if
    `pts.length + 1 ≤ 3 ^ (m + 1)` then each `ptsᵢ.length + 1 ≤ 3 ^ m`! -/
def splitEvenPts (pts : List Point) (hne : pts ≠ []) (hev : Even pts.length) :
    List Point × Point × List Point × Point × List Point :=
  let k := pts.length / 2
  let q := (k - 1) / 3
  let r := (k - 1) % 3
  let k₁ := q + if 1 ≤ r then 1 else 0
  let k₂ := q + if 2 ≤ r then 1 else 0
  let i₁ := 2 * k₁
  let i₂ := 2 * k₁ + 1 + 2 * k₂
  have hi₁ : i₁ < pts.length := by
    rcases hev with ⟨t, ht⟩
    have hlen : 0 < pts.length := List.length_pos_of_ne_nil hne
    dsimp only [i₁, k₁, q, r, k]; split_ifs <;> omega
  have hi₂ : i₂ < pts.length := by
    rcases hev with ⟨t, ht⟩
    have hlen : 0 < pts.length := List.length_pos_of_ne_nil hne
    dsimp only [i₂, k₁, k₂, q, r, k]; split_ifs <;> omega
  (pts.take i₁, pts[i₁], (pts.drop (i₁ + 1)).take (2 * k₂), pts[i₂], pts.drop (i₂ + 1))

lemma splitEvenPts_spec (pts : List Point) (hne : pts ≠ []) (hev : Even pts.length) :
    let (p₁, a, p₂, b, p₃) := splitEvenPts pts hne hev
    p₁ ++ [a] ++ p₂ ++ [b] ++ p₃ = pts ∧
    Even p₁.length ∧ Even p₂.length ∧ Even p₃.length ∧
    (∀ m : ℕ, pts.length + 1 ≤ 3 ^ (m + 1) →
      p₁.length + 1 ≤ 3 ^ m ∧ p₂.length + 1 ≤ 3 ^ m ∧ p₃.length + 1 ≤ 3 ^ m) := by
  unfold splitEvenPts
  dsimp only
  set k := pts.length / 2
  set q := (k - 1) / 3
  set r := (k - 1) % 3
  set k₁ := q + if 1 ≤ r then 1 else 0
  set k₂ := q + if 2 ≤ r then 1 else 0
  set i₁ := 2 * k₁
  set i₂ := 2 * k₁ + 1 + 2 * k₂
  rcases hev with ⟨t, ht⟩
  have hlen_pos : 0 < pts.length := List.length_pos_of_ne_nil hne
  have hk_eq : k = t := by dsimp only [k]; omega
  have hk1 : 1 ≤ k := by omega
  have hqr : 3 * q + r = k - 1 ∧ r < 3 := by dsimp only [q, r]; omega
  have hk12 : k₁ + k₂ + q = k - 1 := by dsimp only [k₁, k₂]; split_ifs <;> omega
  have hi₁_lt : i₁ < pts.length := by dsimp only [i₁]; omega
  have hi₂_lt : i₂ < pts.length := by dsimp only [i₂]; omega
  have hrecon : pts.take i₁ ++ [pts[i₁]] ++ (pts.drop (i₁ + 1)).take (2 * k₂) ++
      [pts[i₂]] ++ pts.drop (i₂ + 1) = pts := by
    have h1 : pts.take i₁ ++ [pts[i₁]] = pts.take (i₁ + 1) := by
      rw [List.take_succ_eq_append_getElem hi₁_lt]
    have h2 : (pts.drop (i₁ + 1)).take (2 * k₂) ++ [pts[i₂]] =
        (pts.drop (i₁ + 1)).take (2 * k₂ + 1) := by
      have hget : (pts.drop (i₁ + 1))[2 * k₂]'(by rw [List.length_drop]; dsimp only [i₁]; omega) = pts[i₂] := by
        simp [List.getElem_drop, i₂, i₁]
      rw [List.take_succ_eq_append_getElem (by rw [List.length_drop]; dsimp only [i₁]; omega), hget]
    have h3 : (pts.drop (i₁ + 1)).take (2 * k₂ + 1) ++ pts.drop (i₂ + 1) = pts.drop (i₁ + 1) := by
      have hdrop : pts.drop (i₂ + 1) = (pts.drop (i₁ + 1)).drop (2 * k₂ + 1) := by
        rw [List.drop_drop]; congr 1
      rw [hdrop, List.take_append_drop]
    rw [h1, List.append_assoc, List.append_assoc, ← List.append_assoc ((pts.drop (i₁ + 1)).take (2 * k₂)),
        h2, h3, List.take_append_drop]
  have hlen1 : (pts.take i₁).length = 2 * k₁ := by rw [List.length_take]; dsimp only [i₁]; omega
  have hlen2 : ((pts.drop (i₁ + 1)).take (2 * k₂)).length = 2 * k₂ := by
    rw [List.length_take, List.length_drop]; dsimp only [i₁]; omega
  have hlen3 : (pts.drop (i₂ + 1)).length = 2 * q := by
    rw [List.length_drop]; dsimp only [i₂]; omega
  refine ⟨hrecon, ⟨k₁, by rw [hlen1]; omega⟩, ⟨k₂, by rw [hlen2]; omega⟩, ⟨q, by rw [hlen3]; omega⟩, ?_⟩
  intro m hm
  have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
  rw [hlen1, hlen2, hlen3]
  have h3odd : 3 ^ m % 2 = 1 := by
    clear hm hpow
    induction m with
    | zero => decide
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
  have hk_bound : 2 * k + 1 ≤ 3 * 3 ^ m := by omega
  have hq_bound : 2 * q + 1 ≤ 3 ^ m := by omega
  have hk1_bound : 2 * k₁ + 1 ≤ 3 ^ m := by dsimp only [k₁]; split_ifs <;> omega
  have hk2_bound : 2 * k₂ + 1 ≤ 3 ^ m := by dsimp only [k₂]; split_ifs <;> omega
  exact ⟨hk1_bound, hk2_bound, hq_bound⟩

/-- A simple signed Heisenberg graph whose edges are annotated with pairwise disjoint
    even-length interior point lists `pts : List Point` on `ℤ²`. -/
structure PathGraph where
  N : ℕ
  pos : Fin N → Point
  pos_inj : Function.Injective pos
  const : ℝ
  items : List (SignedHeisEdge N × List Point)
  edges_nodup : (items.map fun p => (p.1.u, p.1.v)).Nodup
  edges_lt : ∀ p ∈ items, p.1.u.val < p.1.v.val
  edges_nonzero : ∀ p ∈ items, p.1.w ≠ 0
  pts_even : ∀ p ∈ items, Even p.2.length
  pts_nodup : (items.flatMap Prod.snd).Nodup
  pts_disj : ∀ (i : Fin N) (q : Point), q ∈ items.flatMap Prod.snd → pos i ≠ q

def PathGraph.ham (G : PathGraph) : SignedHeisHam G.N :=
  ⟨G.const, G.items.map Prod.fst⟩

/-- The full chain of points `(pos e.u :: pts) ++ [pos e.v]` for an item `(e, pts)`. -/
def PathGraph.itemChain (G : PathGraph) (p : SignedHeisEdge G.N × List Point) : List Point :=
  (G.pos p.1.u :: p.2) ++ [G.pos p.1.v]

set_option maxHeartbeats 2400000 in
/-- One parallel `posSub` round on a `PathGraph`: subdivides EVERY item with `pts ≠ []`
    in parallel into 3 sub-items, keeping all `pts = []` items in `H_keep`! -/
def subdivideOddPathsStep (G : PathGraph) (m : ℕ)
    (hlen : ∀ p ∈ G.items, p.2.length + 1 ≤ 3 ^ (m + 1)) {ε : ℝ} (hε : 0 < ε) :
    { G' : PathGraph //
      G'.N ≤ G.N + 2 * G.items.length ∧
      G'.items.length ≤ 3 * G.items.length ∧
      (∀ p ∈ G'.items, p.2.length + 1 ≤ 3 ^ m) ∧
      (∀ q, (∃ i : Fin G'.N, G'.pos i = q) ∨ q ∈ G'.items.flatMap Prod.snd ↔
            (∃ i : Fin G.N, G.pos i = q) ∨ q ∈ G.items.flatMap Prod.snd) ∧
      (∀ p q : Point,
        (∃ it ∈ G'.items, isChainStep p q (G'.itemChain it)) ↔
        (∃ it ∈ G.items, isChainStep p q (G.itemChain it))) ∧
      G'.ham.totNorm ≤ (2 * 10 ^ 13 : ℝ) *
        (G.ham.totNorm + (G.items.length : ℝ) + 1 / ε + ε + 1) ^ 16 ∧
      |groundEnergy G'.ham.toMatrix - groundEnergy G.ham.toMatrix| ≤ ε } := by
  let keepItems := G.items.filter fun p => decide (p.2 = [])
  let subItems := G.items.filter fun p => decide (p.2 ≠ [])
  let M := subItems.length
  have hkeep_sub : keepItems.Sublist G.items := List.filter_sublist
  have hsub_sub : subItems.Sublist G.items := List.filter_sublist
  have hM_le : M ≤ G.items.length := List.length_filter_le _ _
  have hkeep_le : keepItems.length ≤ G.items.length := List.length_filter_le _ _
  have hsub_mem : ∀ k : Fin M, subItems[k.val] ∈ G.items ∧ subItems[k.val].2 ≠ [] := fun k => by
    have h := List.mem_filter.mp (List.getElem_mem k.isLt)
    exact ⟨h.1, of_decide_eq_true h.2⟩
  have hkeep_mem : ∀ p ∈ keepItems, p ∈ G.items ∧ p.2 = [] := fun p hp => by
    have h := List.mem_filter.mp hp
    exact ⟨h.1, of_decide_eq_true h.2⟩
  -- Build `H_keep` and `gs : Fin M → DimerGadget G.N`:
  let H_keep : SignedHeisHam G.N := ⟨G.const, keepItems.map Prod.fst⟩
  let gs : Fin M → DimerGadget G.N := fun k =>
    let e := subItems[k.val].1
    DimerGadget.posSub e.u e.v e.hne 1 e.w
  obtain ⟨Δ, hΔ_def⟩ : { x : ℝ // x = parallelDimerDelta H_keep gs ε } := ⟨_, rfl⟩
  have hΔ_pos : 0 < Δ := hΔ_def ▸ parallelDimerDelta_pos' H_keep gs hε
  have hsqrtΔ_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  -- Split each `subItems[k].2` into `(p₁, a, p₂, b, p₃)`:
  let splitK : Fin M → List Point × Point × List Point × Point × List Point := fun k =>
    splitEvenPts subItems[k.val].2 (hsub_mem k).2 (G.pts_even _ (hsub_mem k).1)
  -- New positions `pos' : Fin (G.N + 2 * M) → Point`:
  let pos' : Fin (G.N + 2 * M) → Point := fun i =>
    if h : i.val < G.N then G.pos ⟨i.val, h⟩
    else
      let idx := i.val - G.N
      let k : Fin M := ⟨idx / 2, by omega⟩
      let sp := splitK k
      if idx % 2 = 0 then sp.2.1 else sp.2.2.2.1
  have hpos'_orig : ∀ u : Fin G.N, pos' (origEmb G.N (2 * M) u) = G.pos u := fun u => by
    dsimp only [pos']; simp [origEmb_val]
  have hpos'_A : ∀ k : Fin M, pos' (dimerA G.N M k) = (splitK k).2.1 := fun k => by
    dsimp only [pos', dimerA]
    have h1 : ¬(G.N + 2 * k.val < G.N) := by omega
    have h2 : (G.N + 2 * k.val - G.N) / 2 = k.val := by omega
    have h3 : (G.N + 2 * k.val - G.N) % 2 = 0 := by omega
    simp only [h1, ↓reduceDIte, h2, h3, ↓reduceIte]
  have hpos'_B : ∀ k : Fin M, pos' (dimerB G.N M k) = (splitK k).2.2.2.1 := fun k => by
    dsimp only [pos', dimerB]
    have h1 : ¬(G.N + 2 * k.val + 1 < G.N) := by omega
    have h2 : (G.N + 2 * k.val + 1 - G.N) / 2 = k.val := by omega
    have h3 : ¬((G.N + 2 * k.val + 1 - G.N) % 2 = 0) := by omega
    simp only [h1, ↓reduceDIte, h2, h3, ↓reduceIte]
  -- Key nodup fact on `subItems.flatMap Prod.snd`:
  have hsub_pts_nodup : (subItems.flatMap Prod.snd).Nodup :=
    G.pts_nodup.sublist (sublist_flatMap_self Prod.snd hsub_sub)
  have hsub_pts_eq : subItems.flatMap Prod.snd =
      (List.finRange M).flatMap fun k =>
        let sp := splitK k
        sp.1 ++ [sp.2.1] ++ sp.2.2.1 ++ [sp.2.2.2.1] ++ sp.2.2.2.2 := by
    have h1 : subItems.flatMap Prod.snd = (List.finRange M).flatMap fun k => subItems[k.val].2 := by
      have hof : subItems = List.ofFn (fun k : Fin M => subItems[k.val]) := by
        apply List.ext_getElem (by simp [M]); intro i hi _; simp [List.getElem_ofFn]
      conv_lhs => rw [hof]
      rw [List.ofFn_eq_map, List.flatMap_map]
    rw [h1]
    congr 1; funext k
    exact (splitEvenPts_spec subItems[k.val].2 (hsub_mem k).2 (G.pts_even _ (hsub_mem k).1)).1.symm
  -- Flatten `subItems.flatMap Prod.snd` vs `pos'` dimer vertices and `newItems` interior points!
  have hdimer_in_pts : ∀ (k : Fin M),
      (splitK k).2.1 ∈ G.items.flatMap Prod.snd ∧ (splitK k).2.2.2.1 ∈ G.items.flatMap Prod.snd := fun k => by
    have hrec := (splitEvenPts_spec subItems[k.val].2 (hsub_mem k).2 (G.pts_even _ (hsub_mem k).1)).1
    have ha : (splitK k).2.1 ∈ subItems[k.val].2 := by
      rw [← hrec]; dsimp only [splitK]; simp only [List.mem_append, List.mem_singleton]; tauto
    have hb : (splitK k).2.2.2.1 ∈ subItems[k.val].2 := by
      rw [← hrec]; dsimp only [splitK]; simp only [List.mem_append, List.mem_singleton]; tauto
    exact ⟨List.mem_flatMap.mpr ⟨subItems[k.val], (hsub_mem k).1, ha⟩,
           List.mem_flatMap.mpr ⟨subItems[k.val], (hsub_mem k).1, hb⟩⟩
  -- Pairwise disjointness across distinct `k₁ ≠ k₂` in `subItems`:
  have hsub_disj : ∀ (k₁ k₂ : Fin M), k₁ ≠ k₂ →
      ∀ q, q ∈ subItems[k₁.val].2 → q ∉ subItems[k₂.val].2 := by
    intro k₁ k₂ hne q hq₁ hq₂
    have hnd := hsub_pts_nodup
    have hof : subItems = List.ofFn (fun k : Fin M => subItems[k.val]) := by
      apply List.ext_getElem (by simp [M]); intro i hi _; simp [List.getElem_ofFn]
    rw [hof, List.ofFn_eq_map, List.flatMap_map] at hnd
    have hpw := List.nodup_flatMap.mp hnd
    have hdisj := List.pairwise_iff_getElem.mp hpw.2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hd := hdisj k₁.val k₂.val (by simp) (by simp) hlt
      simp only [List.getElem_finRange] at hd
      exact hd hq₁ hq₂
    · have hd := hdisj k₂.val k₁.val (by simp) (by simp) hgt
      simp only [List.getElem_finRange] at hd
      exact hd hq₂ hq₁
  -- Within a single `k`, the 5 pieces `p₁, [a], p₂, [b], p₃` are pairwise disjoint and nodup!
  have hsp_nodup : ∀ k : Fin M,
      let sp := splitK k
      (sp.1 ++ [sp.2.1] ++ sp.2.2.1 ++ [sp.2.2.2.1] ++ sp.2.2.2.2).Nodup := fun k => by
    have hrec : (splitK k).1 ++ [(splitK k).2.1] ++ (splitK k).2.2.1 ++ [(splitK k).2.2.2.1] ++ (splitK k).2.2.2.2 =
        subItems[k.val].2 :=
      (splitEvenPts_spec subItems[k.val].2 (hsub_mem k).2 (G.pts_even _ (hsub_mem k).1)).1
    dsimp only; rw [hrec]
    have hpw := List.nodup_flatMap.mp hsub_pts_nodup
    exact hpw.1 subItems[k.val] (List.getElem_mem k.isLt)
  -- Injectivity of `pos'`:
  have hpos'_inj : Function.Injective pos' := by
    intro i j hij
    by_cases hi : i.val < G.N <;> by_cases hj : j.val < G.N
    · dsimp only [pos'] at hij; simp only [hi, hj, ↓reduceDIte] at hij
      exact Fin.ext (by simpa using congrArg Fin.val (G.pos_inj hij))
    · exfalso
      set kj : Fin M := ⟨(j.val - G.N) / 2, by omega⟩
      by_cases hev : (j.val - G.N) % 2 = 0
      · have hj_eq : j = dimerA G.N M kj := Fin.ext (by dsimp only [dimerA, kj]; omega)
        have hi_eq : i = origEmb G.N (2 * M) ⟨i.val, hi⟩ := Fin.ext (by simp [origEmb_val])
        rw [hi_eq, hj_eq, hpos'_orig, hpos'_A] at hij
        exact G.pts_disj ⟨i.val, hi⟩ _ (hdimer_in_pts kj).1 hij
      · have hj_eq : j = dimerB G.N M kj := Fin.ext (by dsimp only [dimerB, kj]; omega)
        have hi_eq : i = origEmb G.N (2 * M) ⟨i.val, hi⟩ := Fin.ext (by simp [origEmb_val])
        rw [hi_eq, hj_eq, hpos'_orig, hpos'_B] at hij
        exact G.pts_disj ⟨i.val, hi⟩ _ (hdimer_in_pts kj).2 hij
    · exfalso
      set ki : Fin M := ⟨(i.val - G.N) / 2, by omega⟩
      by_cases hev : (i.val - G.N) % 2 = 0
      · have hi_eq : i = dimerA G.N M ki := Fin.ext (by dsimp only [dimerA, ki]; omega)
        have hj_eq : j = origEmb G.N (2 * M) ⟨j.val, hj⟩ := Fin.ext (by simp [origEmb_val])
        rw [hi_eq, hj_eq, hpos'_A, hpos'_orig] at hij
        exact G.pts_disj ⟨j.val, hj⟩ _ (hdimer_in_pts ki).1 hij.symm
      · have hi_eq : i = dimerB G.N M ki := Fin.ext (by dsimp only [dimerB, ki]; omega)
        have hj_eq : j = origEmb G.N (2 * M) ⟨j.val, hj⟩ := Fin.ext (by simp [origEmb_val])
        rw [hi_eq, hj_eq, hpos'_B, hpos'_orig] at hij
        exact G.pts_disj ⟨j.val, hj⟩ _ (hdimer_in_pts ki).2 hij.symm
    · set ki : Fin M := ⟨(i.val - G.N) / 2, by omega⟩
      set kj : Fin M := ⟨(j.val - G.N) / 2, by omega⟩
      have hrec_i := (splitEvenPts_spec subItems[ki.val].2 (hsub_mem ki).2 (G.pts_even _ (hsub_mem ki).1)).1
      have hrec_j := (splitEvenPts_spec subItems[kj.val].2 (hsub_mem kj).2 (G.pts_even _ (hsub_mem kj).1)).1
      have hk_eq : ki = kj := by
        by_contra hne
        have hmem_i : pos' i ∈ subItems[ki.val].2 := by
          by_cases hei : (i.val - G.N) % 2 = 0
          · have hi_eq : i = dimerA G.N M ki := Fin.ext (by dsimp only [dimerA, ki]; omega)
            rw [hi_eq, hpos'_A, ← hrec_i]; dsimp only [splitK]; simp only [List.mem_append, List.mem_singleton]; tauto
          · have hi_eq : i = dimerB G.N M ki := Fin.ext (by dsimp only [dimerB, ki]; omega)
            rw [hi_eq, hpos'_B, ← hrec_i]; dsimp only [splitK]; simp only [List.mem_append, List.mem_singleton]; tauto
        have hmem_j : pos' j ∈ subItems[kj.val].2 := by
          by_cases hej : (j.val - G.N) % 2 = 0
          · have hj_eq : j = dimerA G.N M kj := Fin.ext (by dsimp only [dimerA, kj]; omega)
            rw [hj_eq, hpos'_A, ← hrec_j]; dsimp only [splitK]; simp only [List.mem_append, List.mem_singleton]; tauto
          · have hj_eq : j = dimerB G.N M kj := Fin.ext (by dsimp only [dimerB, kj]; omega)
            rw [hj_eq, hpos'_B, ← hrec_j]; dsimp only [splitK]; simp only [List.mem_append, List.mem_singleton]; tauto
        rw [hij] at hmem_i
        exact hsub_disj ki kj hne _ hmem_i hmem_j
      have hab_ne : (splitK ki).2.1 ≠ (splitK ki).2.2.2.1 := by
        have hnd := hsp_nodup ki
        intro hab
        simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_singleton] at hnd
        exact hnd.1.2.2 (splitK ki).2.1 (Or.inl (Or.inr rfl)) (splitK ki).2.2.2.1 rfl hab
      by_cases hei : (i.val - G.N) % 2 = 0 <;> by_cases hej : (j.val - G.N) % 2 = 0
      · have hval := congrArg Fin.val hk_eq; dsimp only [ki, kj] at hval; exact Fin.ext (by omega)
      · exfalso
        have hi_eq : i = dimerA G.N M ki := Fin.ext (by dsimp only [dimerA, ki]; omega)
        have hj_eq : j = dimerB G.N M kj := Fin.ext (by dsimp only [dimerB, kj]; omega)
        rw [hi_eq, hj_eq, hpos'_A, hpos'_B, ← hk_eq] at hij
        exact hab_ne hij
      · exfalso
        have hi_eq : i = dimerB G.N M ki := Fin.ext (by dsimp only [dimerB, ki]; omega)
        have hj_eq : j = dimerA G.N M kj := Fin.ext (by dsimp only [dimerA, kj]; omega)
        rw [hi_eq, hj_eq, hpos'_B, hpos'_A, ← hk_eq] at hij
        exact hab_ne hij.symm
      · have hval := congrArg Fin.val hk_eq; dsimp only [ki, kj] at hval; exact Fin.ext (by omega)
  -- Build the new `items'` list:
  let newItems : List (SignedHeisEdge (G.N + 2 * M) × List Point) :=
    (keepItems.map fun p => (p.1.liftOrig (M := M), [])) ++
    (List.finRange M).flatMap fun k =>
      let e := subItems[k.val].1
      let sp := splitK k
      [ (⟨origEmb G.N (2 * M) e.u, dimerA G.N M k, origEmb_ne_dimerA G.N M e.u k, Real.sqrt Δ * 1⟩, sp.1),
        (⟨dimerA G.N M k, dimerB G.N M k, dimerA_ne_dimerB G.N M k, Δ * (1 / 2)⟩, sp.2.2.1),
        (⟨origEmb G.N (2 * M) e.v, dimerB G.N M k, origEmb_ne_dimerB G.N M e.v k, Real.sqrt Δ * e.w⟩, sp.2.2.2.2.reverse) ]
  -- Check `newItems` properties: `edges_nodup`, `edges_lt`, `edges_nonzero`, `pts_even`, `pts_nodup`, `pts_disj`!
  have hnew_lt : ∀ p ∈ newItems, p.1.u.val < p.1.v.val := by
    intro p hp
    rcases List.mem_append.mp hp with hk | hs
    · rcases List.mem_map.mp hk with ⟨p0, hp0, rfl⟩
      simpa [SignedHeisEdge.liftOrig, origEmb_val] using G.edges_lt p0 (hkeep_mem p0 hp0).1
    · rcases List.mem_flatMap.mp hs with ⟨k, _, hpk⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpk
      rcases hpk with rfl | rfl | rfl <;> simp [origEmb_val, dimerA, dimerB] <;> omega
  have hnew_nz : ∀ p ∈ newItems, p.1.w ≠ 0 := by
    intro p hp
    rcases List.mem_append.mp hp with hk | hs
    · rcases List.mem_map.mp hk with ⟨p0, hp0, rfl⟩
      exact G.edges_nonzero p0 (hkeep_mem p0 hp0).1
    · rcases List.mem_flatMap.mp hs with ⟨k, _, hpk⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpk
      have hwk := G.edges_nonzero _ (hsub_mem k).1
      rcases hpk with rfl | rfl | rfl
      · exact mul_ne_zero (ne_of_gt hsqrtΔ_pos) one_ne_zero
      · exact mul_ne_zero (ne_of_gt hΔ_pos) (by norm_num)
      · exact mul_ne_zero (ne_of_gt hsqrtΔ_pos) hwk
  have hnew_even : ∀ p ∈ newItems, Even p.2.length := by
    intro p hp
    rcases List.mem_append.mp hp with hk | hs
    · rcases List.mem_map.mp hk with ⟨_, _, rfl⟩; exact ⟨0, rfl⟩
    · rcases List.mem_flatMap.mp hs with ⟨k, _, hpk⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpk
      have hsp := splitEvenPts_spec subItems[k.val].2 (hsub_mem k).2 (G.pts_even _ (hsub_mem k).1)
      rcases hpk with rfl | rfl | rfl
      · exact hsp.2.1
      · exact hsp.2.2.1
      · simp only [List.length_reverse]; exact hsp.2.2.2.1
  have hnew_len_le : ∀ p ∈ newItems, p.2.length + 1 ≤ 3 ^ m := by
    intro p hp
    rcases List.mem_append.mp hp with hk | hs
    · rcases List.mem_map.mp hk with ⟨_, _, rfl⟩
      simp only [List.length_nil, zero_add]; exact Nat.one_le_pow m 3 (by decide)
    · rcases List.mem_flatMap.mp hs with ⟨k, _, hpk⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpk
      have hsp := (splitEvenPts_spec subItems[k.val].2 (hsub_mem k).2 (G.pts_even _ (hsub_mem k).1)).2.2.2.2
        m (hlen _ (hsub_mem k).1)
      rcases hpk with rfl | rfl | rfl
      · exact hsp.1
      · exact hsp.2.1
      · simp only [List.length_reverse]; exact hsp.2.2
  have hnew_nodup : (newItems.map fun p => (p.1.u, p.1.v)).Nodup := by
    dsimp only [newItems]
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · -- Keep edges nodup:
      rw [List.map_map]
      have hkeep_nd : (keepItems.map fun p => (p.1.u, p.1.v)).Nodup :=
        G.edges_nodup.sublist (hkeep_sub.map _)
      have hinj : Function.Injective (fun pr : Fin G.N × Fin G.N =>
          (origEmb G.N (2 * M) pr.1, origEmb G.N (2 * M) pr.2)) := fun a b h => by
        have h1 := congrArg (fun x => x.1.val) h
        have h2 := congrArg (fun x => x.2.val) h
        simp only [origEmb_val] at h1 h2
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      have heq : (keepItems.map ((fun p : SignedHeisEdge (G.N + 2 * M) × List Point => (p.1.u, p.1.v)) ∘
          fun p => (p.1.liftOrig (M := M), []))) =
          (keepItems.map fun p => (p.1.u, p.1.v)).map
            (fun pr => (origEmb G.N (2 * M) pr.1, origEmb G.N (2 * M) pr.2)) := by
        rw [List.map_map]; rfl
      rw [heq]; exact hkeep_nd.map hinj
    · -- Subdivided edges nodup:
      rw [List.map_flatMap]
      have hpair : ∀ l : List (Fin M), l.Nodup →
          (l.flatMap fun k =>
            [(origEmb G.N (2 * M) subItems[k.val].1.u, dimerA G.N M k),
             (dimerA G.N M k, dimerB G.N M k),
             (origEmb G.N (2 * M) subItems[k.val].1.v, dimerB G.N M k)]).Nodup := by
        intro l hl; induction l with
        | nil => simp
        | cons k tl ih =>
            rcases List.nodup_cons.mp hl with ⟨hk, htl⟩
            simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
            have hdisj : ∀ pr : Fin (G.N + 2 * M) × Fin (G.N + 2 * M),
                (pr.2 = dimerA G.N M k ∨ pr.2 = dimerB G.N M k) →
                pr ∉ tl.flatMap (fun k' =>
                  [(origEmb G.N (2 * M) subItems[k'.val].1.u, dimerA G.N M k'),
                   (dimerA G.N M k', dimerB G.N M k'),
                   (origEmb G.N (2 * M) subItems[k'.val].1.v, dimerB G.N M k')]) := by
              intro pr hpr hmem
              rcases List.mem_flatMap.mp hmem with ⟨k', hk', hpr'⟩
              have hne : k ≠ k' := fun h => hk (h ▸ hk')
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr'
              rcases hpr' with rfl | rfl | rfl <;> rcases hpr with h | h
              · exact dimerA_ne_dimerA hne h.symm
              · exact dimerA_ne_dimerB' k' k h
              · exact dimerA_ne_dimerB' k k' h.symm
              · exact dimerB_ne_dimerB hne h.symm
              · exact dimerA_ne_dimerB' k k' h.symm
              · exact dimerB_ne_dimerB hne h.symm
            refine ⟨?_, ?_, ?_, ih htl⟩
            · intro hmem
              rcases List.mem_cons.mp hmem with h1 | hmem
              · exact dimerA_ne_dimerB G.N M k (congrArg Prod.snd h1)
              · rcases List.mem_cons.mp hmem with h2 | hmem
                · exact dimerA_ne_dimerB G.N M k (congrArg Prod.snd h2)
                · exact hdisj _ (Or.inl rfl) hmem
            · intro hmem
              rcases List.mem_cons.mp hmem with h1 | hmem
              · exact origEmb_ne_dimerA G.N M _ k (congrArg Prod.fst h1).symm
              · exact hdisj _ (Or.inr rfl) hmem
            · exact hdisj _ (Or.inr rfl)
      have hnd_sub := hpair (List.finRange M) (List.nodup_finRange M)
      simpa only [List.map_cons, List.map_nil] using hnd_sub
    · -- Keep edges disjoint from subdivided edges (keep has `.2.val < G.N`, sub has `.2.val ≥ G.N`):
      intro a ha b hb heq
      rcases List.mem_map.mp ha with ⟨p1, hp1, rfl⟩
      rcases List.mem_map.mp hb with ⟨p2, hp2, rfl⟩
      rcases List.mem_map.mp hp1 with ⟨p0, _, rfl⟩
      rcases List.mem_flatMap.mp hp2 with ⟨k, _, hpk⟩
      have h1 : (p0.1.liftOrig (M := M)).v.val < G.N := by simp [SignedHeisEdge.liftOrig, origEmb_val]
      have h2 := congrArg (fun x => x.2.val) heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpk
      rcases hpk with rfl | rfl | rfl <;> simp [dimerA, dimerB] at h2 <;> omega
  -- `newItems.flatMap Prod.snd` is nodup and disjoint from `pos'`!
  have hnew_flat : newItems.flatMap Prod.snd =
      (List.finRange M).flatMap fun k =>
        let sp := splitK k
        sp.1 ++ sp.2.2.1 ++ sp.2.2.2.2.reverse := by
    dsimp only [newItems]
    rw [List.flatMap_append]
    have h1 : (keepItems.map fun p => (p.1.liftOrig (M := M), ([] : List Point))).flatMap Prod.snd = [] := by
      rw [List.flatMap_eq_nil_iff]; intro p hp
      rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; rfl
    have hfm_fm : ∀ l : List (Fin M),
        (l.flatMap fun k =>
          ([ (⟨origEmb G.N (2 * M) subItems[k.val].1.u, dimerA G.N M k,
               origEmb_ne_dimerA G.N M subItems[k.val].1.u k, Real.sqrt Δ * 1⟩, (splitK k).1),
             (⟨dimerA G.N M k, dimerB G.N M k, dimerA_ne_dimerB G.N M k, Δ * (1 / 2)⟩, (splitK k).2.2.1),
             (⟨origEmb G.N (2 * M) subItems[k.val].1.v, dimerB G.N M k,
               origEmb_ne_dimerB G.N M subItems[k.val].1.v k, Real.sqrt Δ * subItems[k.val].1.w⟩,
               (splitK k).2.2.2.2.reverse) ] :
            List (SignedHeisEdge (G.N + 2 * M) × List Point))).flatMap Prod.snd =
        l.flatMap fun k =>
          let sp := splitK k
          sp.1 ++ sp.2.2.1 ++ sp.2.2.2.2.reverse := by
      intro l; induction l with
      | nil => simp
      | cons k tl ih =>
          rw [List.flatMap_cons, List.flatMap_append, ih, List.flatMap_cons]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rw [h1, List.nil_append, hfm_fm]
  have hnew_pts_nodup : (newItems.flatMap Prod.snd).Nodup := by
    rw [hnew_flat, List.nodup_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · have hnd := hsp_nodup k
      have hsub : ((splitK k).1 ++ (splitK k).2.2.1 ++ (splitK k).2.2.2.2).Sublist
          ((splitK k).1 ++ [(splitK k).2.1] ++ (splitK k).2.2.1 ++ [(splitK k).2.2.2.1] ++ (splitK k).2.2.2.2) := by
        simp only [List.append_assoc]
        refine List.Sublist.append (List.Sublist.refl _) ?_
        refine List.Sublist.trans ?_ (List.sublist_append_right [(splitK k).2.1] _)
        refine List.Sublist.append (List.Sublist.refl _) ?_
        exact List.sublist_append_right [(splitK k).2.2.2.1] _
      have hnd3 := hnd.sublist hsub
      simp only [List.nodup_append] at hnd3 ⊢
      refine ⟨hnd3.1, List.nodup_reverse.mpr hnd3.2.1, fun a ha b hb => hnd3.2.2 a ha b (List.mem_reverse.mp hb)⟩
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hlt q hqi hqj
      have hi' : i < M := by simpa using hi
      have hj' : j < M := by simpa using hj
      simp only [List.getElem_finRange] at hqi hqj
      have hrec_i := (splitEvenPts_spec subItems[i].2 (hsub_mem ⟨i, hi'⟩).2 (G.pts_even _ (hsub_mem ⟨i, hi'⟩).1)).1
      have hrec_j := (splitEvenPts_spec subItems[j].2 (hsub_mem ⟨j, hj'⟩).2 (G.pts_even _ (hsub_mem ⟨j, hj'⟩).1)).1
      have hmi : q ∈ subItems[i].2 := by
        rw [← hrec_i]; dsimp only [splitK] at hqi
        simp only [List.mem_append, List.mem_reverse] at hqi ⊢; tauto
      have hmj : q ∈ subItems[j].2 := by
        rw [← hrec_j]; dsimp only [splitK] at hqj
        simp only [List.mem_append, List.mem_reverse] at hqj ⊢; tauto
      exact hsub_disj ⟨i, hi'⟩ ⟨j, hj'⟩ (Fin.ne_of_val_ne (by dsimp only; omega)) q hmi hmj
  have hnew_pts_disj : ∀ (i : Fin (G.N + 2 * M)) (q : Point),
      q ∈ newItems.flatMap Prod.snd → pos' i ≠ q := by
    intro i q hq
    rw [hnew_flat, List.mem_flatMap] at hq
    rcases hq with ⟨kq, _, hqk⟩
    have hrec_q := (splitEvenPts_spec subItems[kq.val].2 (hsub_mem kq).2 (G.pts_even _ (hsub_mem kq).1)).1
    have hq_in_sub : q ∈ subItems[kq.val].2 := by
      rw [← hrec_q]; dsimp only [splitK] at hqk
      simp only [List.mem_append, List.mem_reverse] at hqk ⊢; tauto
    by_cases hi : i.val < G.N
    · have hi_eq : i = origEmb G.N (2 * M) ⟨i.val, hi⟩ := Fin.ext (by simp [origEmb_val])
      rw [hi_eq, hpos'_orig]
      exact G.pts_disj ⟨i.val, hi⟩ q (List.mem_flatMap.mpr ⟨subItems[kq.val], (hsub_mem kq).1, hq_in_sub⟩)
    · set ki : Fin M := ⟨(i.val - G.N) / 2, by omega⟩
      by_cases hkeq : ki = kq
      · subst hkeq
        have hnd := hsp_nodup ki
        rw [List.nodup_append] at hnd
        have hnd1 := hnd.1; rw [List.nodup_append] at hnd1
        have hnd2 := hnd1.1; rw [List.nodup_append] at hnd2
        have hnd3 := hnd2.1; rw [List.nodup_append] at hnd3
        by_cases hei : (i.val - G.N) % 2 = 0
        · have hi_eq : i = dimerA G.N M ki := Fin.ext (by dsimp only [dimerA, ki]; omega)
          rw [hi_eq, hpos'_A]
          simp only [List.mem_append, List.mem_reverse] at hqk
          rcases hqk with (h1 | h2) | h3
          · exact (hnd3.2.2 _ h1 _ (List.mem_singleton.mpr rfl)).symm
          · exact hnd2.2.2 _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) _ h2
          · exact hnd.2.2 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))) _ h3
        · have hi_eq : i = dimerB G.N M ki := Fin.ext (by dsimp only [dimerB, ki]; omega)
          rw [hi_eq, hpos'_B]
          simp only [List.mem_append, List.mem_reverse] at hqk
          rcases hqk with (h1 | h2) | h3
          · exact (hnd1.2.2 _ (List.mem_append_left _ (List.mem_append_left _ h1)) _ (List.mem_singleton.mpr rfl)).symm
          · exact (hnd1.2.2 _ (List.mem_append_right _ h2) _ (List.mem_singleton.mpr rfl)).symm
          · exact hnd.2.2 _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) _ h3
      · intro heq
        have hmi : pos' i ∈ subItems[ki.val].2 := by
          have hrec_i := (splitEvenPts_spec subItems[ki.val].2 (hsub_mem ki).2 (G.pts_even _ (hsub_mem ki).1)).1
          by_cases hei : (i.val - G.N) % 2 = 0
          · have hi_eq : i = dimerA G.N M ki := Fin.ext (by dsimp only [dimerA, ki]; omega)
            rw [hi_eq, hpos'_A, ← hrec_i]; dsimp only [splitK]; simp only [List.mem_append, List.mem_singleton]; tauto
          · have hi_eq : i = dimerB G.N M ki := Fin.ext (by dsimp only [dimerB, ki]; omega)
            rw [hi_eq, hpos'_B, ← hrec_i]; dsimp only [splitK]; simp only [List.mem_append, List.mem_singleton]; tauto
        rw [heq] at hmi
        exact hsub_disj ki kq hkeq q hmi hq_in_sub
  -- Construct `G' : PathGraph`:
  let G' : PathGraph :=
    ⟨G.N + 2 * M, pos', hpos'_inj, (parallelDimerSimHam H_keep gs Δ).const, newItems,
     hnew_nodup, hnew_lt, hnew_nz, hnew_even, hnew_pts_nodup, hnew_pts_disj⟩
  -- Verify `G'.ham.toMatrix = (parallelDimerSimHam H_keep gs Δ).toMatrix`!
  have hG'_mat : G'.ham.toMatrix = (parallelDimerSimHam H_keep gs Δ).toMatrix := by
    dsimp only [G', PathGraph.ham, parallelDimerSimHam, SignedHeisHam.toMatrix]
    congr 1
    change edgeListMat (newItems.map Prod.fst) = edgeListMat _
    rw [edgeListMat_append, edgeListMat_append]
    have hve_edges : (parallelDimerVeHam H_keep gs).edges =
        (keepItems.map Prod.fst).map (SignedHeisEdge.liftOrig (M := M)) := by
      dsimp only [parallelDimerVeHam, H_keep]
      have hflat : ((List.finRange M).flatMap fun k => (gs k).veEdges) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro k _; rfl
      rw [hflat, List.append_nil]
    rw [hve_edges]
    dsimp only [newItems]
    rw [List.map_append, edgeListMat_append]
    have hkeep_eq : edgeListMat ((keepItems.map fun p => (p.1.liftOrig (M := M), ([] : List Point))).map Prod.fst) =
        edgeListMat ((keepItems.map Prod.fst).map (SignedHeisEdge.liftOrig (M := M))) := by
      rw [List.map_map, List.map_map]; rfl
    rw [hkeep_eq]
    have hH0 : edgeListMat ((dimerH0Ham G.N M).edges.map fun e => { e with w := Δ * e.w }) =
        ∑ k : Fin M, ((Δ * (1 / 2) : ℝ) : ℂ) • heisenberg (G.N + 2 * M) (dimerA G.N M k) (dimerB G.N M k) := by
      dsimp only [dimerH0Ham, edgeListMat]
      rw [List.map_map, List.map_map, ← List.sum_ofFn]
      congr 1; apply List.ext_getElem (by simp)
      intro i hi _; simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn,
        Function.comp_apply, Fin.cast_mk]
    have hVm : edgeListMat ((parallelDimerVmHam gs).edges.map fun e => { e with w := Real.sqrt Δ * e.w }) =
        ∑ k : Fin M,
          (((Real.sqrt Δ * 1 : ℝ) : ℂ) •
            heisenberg (G.N + 2 * M) (origEmb G.N (2 * M) subItems[k.val].1.u) (dimerA G.N M k) +
           ((Real.sqrt Δ * subItems[k.val].1.w : ℝ) : ℂ) •
            heisenberg (G.N + 2 * M) (origEmb G.N (2 * M) subItems[k.val].1.v) (dimerB G.N M k)) := by
      dsimp only [parallelDimerVmHam]
      rw [List.map_flatMap, edgeListMat_flatMap_finRange]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [gs, DimerGadget.vmEdges, edgeListMat]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hLHS : edgeListMat (((List.finRange M).flatMap fun k =>
          ([ (⟨origEmb G.N (2 * M) subItems[k.val].1.u, dimerA G.N M k,
               origEmb_ne_dimerA G.N M subItems[k.val].1.u k, Real.sqrt Δ * 1⟩, (splitK k).1),
             (⟨dimerA G.N M k, dimerB G.N M k, dimerA_ne_dimerB G.N M k, Δ * (1 / 2)⟩, (splitK k).2.2.1),
             (⟨origEmb G.N (2 * M) subItems[k.val].1.v, dimerB G.N M k,
               origEmb_ne_dimerB G.N M subItems[k.val].1.v k, Real.sqrt Δ * subItems[k.val].1.w⟩,
               (splitK k).2.2.2.2.reverse) ] :
            List (SignedHeisEdge (G.N + 2 * M) × List Point))).map Prod.fst) =
        ∑ k : Fin M,
          (((Real.sqrt Δ * 1 : ℝ) : ℂ) •
            heisenberg (G.N + 2 * M) (origEmb G.N (2 * M) subItems[k.val].1.u) (dimerA G.N M k) +
           ((Δ * (1 / 2) : ℝ) : ℂ) •
            heisenberg (G.N + 2 * M) (dimerA G.N M k) (dimerB G.N M k) +
           ((Real.sqrt Δ * subItems[k.val].1.w : ℝ) : ℂ) •
            heisenberg (G.N + 2 * M) (origEmb G.N (2 * M) subItems[k.val].1.v) (dimerB G.N M k)) := by
      rw [List.map_flatMap, edgeListMat_flatMap_finRange]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [edgeListMat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
    rw [hLHS, hH0, hVm]
    have hsum : (∑ k : Fin M,
          (((Real.sqrt Δ * 1 : ℝ) : ℂ) •
            heisenberg (G.N + 2 * M) (origEmb G.N (2 * M) subItems[k.val].1.u) (dimerA G.N M k) +
           ((Δ * (1 / 2) : ℝ) : ℂ) •
            heisenberg (G.N + 2 * M) (dimerA G.N M k) (dimerB G.N M k) +
           ((Real.sqrt Δ * subItems[k.val].1.w : ℝ) : ℂ) •
            heisenberg (G.N + 2 * M) (origEmb G.N (2 * M) subItems[k.val].1.v) (dimerB G.N M k))) =
        (∑ k : Fin M, ((Δ * (1 / 2) : ℝ) : ℂ) •
            heisenberg (G.N + 2 * M) (dimerA G.N M k) (dimerB G.N M k)) +
        (∑ k : Fin M,
          (((Real.sqrt Δ * 1 : ℝ) : ℂ) •
            heisenberg (G.N + 2 * M) (origEmb G.N (2 * M) subItems[k.val].1.u) (dimerA G.N M k) +
           ((Real.sqrt Δ * subItems[k.val].1.w : ℝ) : ℂ) •
            heisenberg (G.N + 2 * M) (origEmb G.N (2 * M) subItems[k.val].1.v) (dimerB G.N M k))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by abel
    rw [hsum]; abel
  -- Verify `(parallelDimerTargetHam H_keep gs).toMatrix = G.ham.toMatrix`!
  have htgt_eq : (parallelDimerTargetHam H_keep gs).toMatrix = G.ham.toMatrix := by
    dsimp only [parallelDimerTargetHam, H_keep, PathGraph.ham, SignedHeisHam.toMatrix]
    congr 1
    change edgeListMat ((keepItems.map Prod.fst) ++ _) = edgeListMat (G.items.map Prod.fst)
    rw [edgeListMat_append, edgeListMat_flatMap_finRange]
    have hsub_mat : (∑ k : Fin M, edgeListMat (gs k).targetEdges) = edgeListMat (subItems.map Prod.fst) := by
      have h1 : ∀ k : Fin M, edgeListMat (gs k).targetEdges =
          (subItems[k.val].1.w : ℂ) • heisenberg G.N subItems[k.val].1.u subItems[k.val].1.v := fun k => by
        dsimp only [gs, DimerGadget.targetEdges, edgeListMat]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
      simp_rw [h1]
      dsimp only [edgeListMat]
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [M]); intro i hi _; simp [List.getElem_ofFn]
    rw [hsub_mat]
    have hpart : ∀ l : List (SignedHeisEdge G.N × List Point),
        edgeListMat ((l.filter fun p => decide (p.2 = [])).map Prod.fst) +
        edgeListMat ((l.filter fun p => decide (p.2 ≠ [])).map Prod.fst) = edgeListMat (l.map Prod.fst) := by
      intro l; induction l with
      | nil => simp [edgeListMat]
      | cons p tl ih =>
          simp only [List.filter_cons]
          by_cases hp : p.2 = []
          · rw [decide_eq_true hp, decide_eq_false (not_not.mpr hp)]
            simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
            simp only [edgeListMat, List.map_cons, List.sum_cons] at ih ⊢
            rw [← ih]; abel
          · rw [decide_eq_false hp, decide_eq_true hp]
            simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
            simp only [edgeListMat, List.map_cons, List.sum_cons] at ih ⊢
            rw [← ih]; abel
    exact hpart G.items
  have hbdl := parallel_dimer_bdl_simulation H_keep gs hε
  dsimp only at hbdl
  rw [← hΔ_def, ← hG'_mat, htgt_eq] at hbdl
  -- Point-set and chain-step preservation!
  have hpts_pres : ∀ q, ((∃ i : Fin G'.N, G'.pos i = q) ∨ q ∈ G'.items.flatMap Prod.snd) ↔
      ((∃ i : Fin G.N, G.pos i = q) ∨ q ∈ G.items.flatMap Prod.snd) := by
    intro q; constructor
    · rintro (⟨i, rfl⟩ | hq)
      · dsimp only [G'] at i ⊢
        by_cases hi : i.val < G.N
        · have hval : pos' i = G.pos ⟨i.val, hi⟩ := by dsimp only [pos']; simp [hi]
          exact Or.inl ⟨⟨i.val, hi⟩, hval.symm⟩
        · set k : Fin M := ⟨(i.val - G.N) / 2, by omega⟩
          by_cases hev : (i.val - G.N) % 2 = 0
          · have hi_eq : i = dimerA G.N M k := Fin.ext (by dsimp only [dimerA, k]; omega)
            rw [hi_eq, hpos'_A]; exact Or.inr (hdimer_in_pts k).1
          · have hi_eq : i = dimerB G.N M k := Fin.ext (by dsimp only [dimerB, k]; omega)
            rw [hi_eq, hpos'_B]; exact Or.inr (hdimer_in_pts k).2
      · rw [show G'.items.flatMap Prod.snd = newItems.flatMap Prod.snd from rfl, hnew_flat, List.mem_flatMap] at hq
        rcases hq with ⟨k, _, hqk⟩
        have hrec := (splitEvenPts_spec subItems[k.val].2 (hsub_mem k).2 (G.pts_even _ (hsub_mem k).1)).1
        refine Or.inr (List.mem_flatMap.mpr ⟨subItems[k.val], (hsub_mem k).1, ?_⟩)
        rw [← hrec]; dsimp only [splitK] at hqk; simp only [List.mem_append, List.mem_reverse] at hqk ⊢; tauto
    · rintro (⟨u, rfl⟩ | hq)
      · exact Or.inl ⟨origEmb G.N (2 * M) u, hpos'_orig u⟩
      · rcases List.mem_flatMap.mp hq with ⟨it, hit, hqit⟩
        have hne : it.2 ≠ [] := fun h => by rw [h] at hqit; cases hqit
        have hmem_sub : it ∈ subItems := List.mem_filter.mpr ⟨hit, decide_eq_true hne⟩
        obtain ⟨k_nat, hk_lt, rfl⟩ := List.getElem_of_mem hmem_sub
        let k : Fin M := ⟨k_nat, hk_lt⟩
        have hrec := (splitEvenPts_spec subItems[k.val].2 (hsub_mem k).2 (G.pts_even _ (hsub_mem k).1)).1
        rw [← hrec] at hqit
        simp only [List.mem_append, List.mem_singleton] at hqit
        rcases hqit with (((h1 | rfl) | h2) | rfl) | h3
        · refine Or.inr ?_; rw [show G'.items.flatMap Prod.snd = newItems.flatMap Prod.snd from rfl, hnew_flat]
          exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k, by dsimp only [splitK]; simp only [List.mem_append, List.mem_reverse]; tauto⟩
        · exact Or.inl ⟨dimerA G.N M k, hpos'_A k⟩
        · refine Or.inr ?_; rw [show G'.items.flatMap Prod.snd = newItems.flatMap Prod.snd from rfl, hnew_flat]
          exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k, by dsimp only [splitK]; simp only [List.mem_append, List.mem_reverse]; tauto⟩
        · exact Or.inl ⟨dimerB G.N M k, hpos'_B k⟩
        · refine Or.inr ?_; rw [show G'.items.flatMap Prod.snd = newItems.flatMap Prod.snd from rfl, hnew_flat]
          exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k, by dsimp only [splitK]; simp only [List.mem_append, List.mem_reverse]; tauto⟩
  have hsteps_pres : ∀ p q : Point,
      (∃ it ∈ G'.items, isChainStep p q (G'.itemChain it)) ↔
      (∃ it ∈ G.items, isChainStep p q (G.itemChain it)) := by
    have hsplit_chain : ∀ k : Fin M, ∀ p q : Point,
        isChainStep p q (G.itemChain subItems[k.val]) ↔
        isChainStep p q ((G.pos subItems[k.val].1.u :: (splitK k).1) ++ [(splitK k).2.1]) ∨
        isChainStep p q (((splitK k).2.1 :: (splitK k).2.2.1) ++ [(splitK k).2.2.2.1]) ∨
        isChainStep p q ((G.pos subItems[k.val].1.v :: (splitK k).2.2.2.2.reverse) ++ [(splitK k).2.2.2.1]) := by
      intro k p q
      unfold PathGraph.itemChain
      have hrec : (splitK k).1 ++ [(splitK k).2.1] ++ (splitK k).2.2.1 ++ [(splitK k).2.2.2.1] ++ (splitK k).2.2.2.2 =
          subItems[k.val].2 :=
        (splitEvenPts_spec subItems[k.val].2 (hsub_mem k).2 (G.pts_even _ (hsub_mem k).1)).1
      conv_lhs => rw [← hrec]
      have hrew : (G.pos subItems[k.val].1.u ::
            ((splitK k).1 ++ [(splitK k).2.1] ++ (splitK k).2.2.1 ++ [(splitK k).2.2.2.1] ++ (splitK k).2.2.2.2)) ++
            [G.pos subItems[k.val].1.v] =
          (G.pos subItems[k.val].1.u :: (splitK k).1) ++ (splitK k).2.1 ::
            ((splitK k).2.2.1 ++ (splitK k).2.2.2.1 :: ((splitK k).2.2.2.2 ++ [G.pos subItems[k.val].1.v])) := by
        simp [List.append_assoc]
      rw [hrew, isChainStep_append_cons]
      have hmid : isChainStep p q ((splitK k).2.1 :: ((splitK k).2.2.1 ++ (splitK k).2.2.2.1 ::
            ((splitK k).2.2.2.2 ++ [G.pos subItems[k.val].1.v]))) ↔
          isChainStep p q (((splitK k).2.1 :: (splitK k).2.2.1) ++ [(splitK k).2.2.2.1]) ∨
          isChainStep p q ((splitK k).2.2.2.1 :: ((splitK k).2.2.2.2 ++ [G.pos subItems[k.val].1.v])) :=
        isChainStep_append_cons (p := p) (q := q) ((splitK k).2.1 :: (splitK k).2.2.1) (splitK k).2.2.2.1 _
      have hrev3 : isChainStep p q ((splitK k).2.2.2.1 :: ((splitK k).2.2.2.2 ++ [G.pos subItems[k.val].1.v])) ↔
          isChainStep p q ((G.pos subItems[k.val].1.v :: (splitK k).2.2.2.2.reverse) ++ [(splitK k).2.2.2.1]) := by
        rw [← isChainStep_reverse]
        simp [List.reverse_append]
      rw [hmid, hrev3]
    intro p q; constructor
    · rintro ⟨it, hit, hst⟩
      rcases List.mem_append.mp hit with hk | hs
      · rcases List.mem_map.mp hk with ⟨it0, hit0, rfl⟩
        refine ⟨it0, (hkeep_mem it0 hit0).1, ?_⟩
        unfold PathGraph.itemChain at hst ⊢
        dsimp only [G', SignedHeisEdge.liftOrig] at hst
        rw [hpos'_orig, hpos'_orig] at hst
        rw [(hkeep_mem it0 hit0).2]; exact hst
      · rcases List.mem_flatMap.mp hs with ⟨k, _, hitk⟩
        refine ⟨subItems[k.val], (hsub_mem k).1, (hsplit_chain k p q).mpr ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hitk
        rcases hitk with rfl | rfl | rfl
        · exact Or.inl (by unfold PathGraph.itemChain at hst; dsimp only [G'] at hst; rwa [hpos'_orig, hpos'_A] at hst)
        · exact Or.inr (Or.inl (by unfold PathGraph.itemChain at hst; dsimp only [G'] at hst; rwa [hpos'_A, hpos'_B] at hst))
        · exact Or.inr (Or.inr (by unfold PathGraph.itemChain at hst; dsimp only [G'] at hst; rwa [hpos'_orig, hpos'_B] at hst))
    · rintro ⟨it, hit, hst⟩
      by_cases hemp : it.2 = []
      · have hmk : it ∈ keepItems := List.mem_filter.mpr ⟨hit, decide_eq_true hemp⟩
        refine ⟨(it.1.liftOrig (M := M), []), List.mem_append_left _ (List.mem_map.mpr ⟨it, hmk, rfl⟩), ?_⟩
        unfold PathGraph.itemChain at hst ⊢
        dsimp only [G', SignedHeisEdge.liftOrig]
        rw [hpos'_orig, hpos'_orig]; rwa [hemp] at hst
      · have hms : it ∈ subItems := List.mem_filter.mpr ⟨hit, decide_eq_true hemp⟩
        obtain ⟨k_nat, hk_lt, rfl⟩ := List.getElem_of_mem hms
        let k : Fin M := ⟨k_nat, hk_lt⟩
        rcases (hsplit_chain k p q).mp hst with h1 | h2 | h3
        · refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, List.mem_cons_self ..⟩), ?_⟩
          unfold PathGraph.itemChain; dsimp only [G']; rwa [hpos'_orig, hpos'_A]
        · refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
            List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩), ?_⟩
          unfold PathGraph.itemChain; dsimp only [G']; rwa [hpos'_A, hpos'_B]
        · refine ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩), ?_⟩
          unfold PathGraph.itemChain; dsimp only [G']; rwa [hpos'_orig, hpos'_B]
  -- Polynomial `totNorm` bound using `parallelDimerSimHam_totNorm_le`!
  have htotNorm : G'.ham.totNorm ≤ (2 * 10 ^ 13 : ℝ) *
      (G.ham.totNorm + (G.items.length : ℝ) + 1 / ε + ε + 1) ^ 16 := by
    clear hnew_len_le hG'_mat htgt_eq hbdl hpts_pres hsteps_pres hdimer_in_pts hsub_disj hsp_nodup
      hsub_pts_eq hpos'_orig hpos'_A hpos'_B hnew_flat
    -- First show `G'.ham.totNorm = (parallelDimerSimHam H_keep gs Δ).totNorm`:
    have heq_norm : G'.ham.totNorm = (parallelDimerSimHam H_keep gs Δ).totNorm := by
      unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm
      congr 1
      dsimp only [G', PathGraph.ham, parallelDimerSimHam, newItems]
      rw [List.map_append, List.map_append, List.sum_append, List.map_append, List.map_append,
          List.sum_append, List.sum_append]
      have hve_edges : (parallelDimerVeHam H_keep gs).edges =
          (keepItems.map Prod.fst).map (SignedHeisEdge.liftOrig (M := M)) := by
        dsimp only [parallelDimerVeHam, H_keep]
        have hflat : ((List.finRange M).flatMap fun k => (gs k).veEdges) = [] := by
          rw [List.flatMap_eq_nil_iff]; intro k _; rfl
        rw [hflat, List.append_nil]
      rw [hve_edges]
      have hkeep_n : (((keepItems.map fun p => (p.1.liftOrig (M := M), ([] : List Point))).map Prod.fst).map
          fun e => 3 * |e.w|).sum =
          (((keepItems.map Prod.fst).map (SignedHeisEdge.liftOrig (M := M))).map fun e => 3 * |e.w|).sum := by
        rw [List.map_map, List.map_map, List.map_map, List.map_map]; rfl
      rw [hkeep_n]
      have hsub_n : ((((List.finRange M).flatMap fun k =>
            ([ (⟨origEmb G.N (2 * M) subItems[k.val].1.u, dimerA G.N M k,
                 origEmb_ne_dimerA G.N M subItems[k.val].1.u k, Real.sqrt Δ * 1⟩, (splitK k).1),
               (⟨dimerA G.N M k, dimerB G.N M k, dimerA_ne_dimerB G.N M k, Δ * (1 / 2)⟩, (splitK k).2.2.1),
               (⟨origEmb G.N (2 * M) subItems[k.val].1.v, dimerB G.N M k,
                 origEmb_ne_dimerB G.N M subItems[k.val].1.v k, Real.sqrt Δ * subItems[k.val].1.w⟩,
                 (splitK k).2.2.2.2.reverse) ] :
              List (SignedHeisEdge (G.N + 2 * M) × List Point))).map Prod.fst).map fun e => 3 * |e.w|).sum =
          (((dimerH0Ham G.N M).edges.map fun e => { e with w := Δ * e.w }).map fun e => 3 * |e.w|).sum +
          (((parallelDimerVmHam gs).edges.map fun e => { e with w := Real.sqrt Δ * e.w }).map fun e => 3 * |e.w|).sum := by
        dsimp only [dimerH0Ham, parallelDimerVmHam]
        rw [List.map_flatMap, List.map_flatMap, List.map_flatMap, List.map_flatMap, List.map_map, List.map_map]
        have hgen : ∀ l : List (Fin M),
            (l.flatMap fun k =>
              ([ (⟨origEmb G.N (2 * M) subItems[k.val].1.u, dimerA G.N M k,
                   origEmb_ne_dimerA G.N M subItems[k.val].1.u k, Real.sqrt Δ * 1⟩, (splitK k).1),
                 (⟨dimerA G.N M k, dimerB G.N M k, dimerA_ne_dimerB G.N M k, Δ * (1 / 2)⟩, (splitK k).2.2.1),
                 (⟨origEmb G.N (2 * M) subItems[k.val].1.v, dimerB G.N M k,
                   origEmb_ne_dimerB G.N M subItems[k.val].1.v k, Real.sqrt Δ * subItems[k.val].1.w⟩,
                   (splitK k).2.2.2.2.reverse) ] :
                List (SignedHeisEdge (G.N + 2 * M) × List Point)).map ((fun e => 3 * |e.w|) ∘ Prod.fst)).sum =
            (l.map (((fun e : SignedHeisEdge (G.N + 2 * M) => 3 * |e.w|) ∘
              fun e : SignedHeisEdge (G.N + 2 * M) => { e with w := Δ * e.w }) ∘
              fun k => (⟨dimerA G.N M k, dimerB G.N M k, dimerA_ne_dimerB G.N M k, 1 / 2⟩ :
                SignedHeisEdge (G.N + 2 * M)))).sum +
            (l.flatMap fun k => ((gs k).vmEdges k).map ((fun e => 3 * |e.w|) ∘ fun e => { e with w := Real.sqrt Δ * e.w })).sum := by
          intro l; induction l with
          | nil => simp
          | cons k tl ih =>
              rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, List.flatMap_cons,
                  List.sum_append, ih]
              simp only [gs, DimerGadget.vmEdges, List.map_cons, List.map_nil, List.sum_cons,
                List.sum_nil, Function.comp_apply, add_zero]
              ring
        simpa [List.map_map] using hgen (List.finRange M)
      rw [hsub_n]; ring
    rw [heq_norm, hΔ_def]
    obtain ⟨B, hB_def⟩ : ∃ x : ℝ, x = G.ham.totNorm + (G.items.length : ℝ) + 1 / ε + ε + 1 := ⟨_, rfl⟩
    rw [← hB_def]
    have hB1 : 1 ≤ B := by
      have h0 := G.ham.totNorm_nonneg
      have h1 : (0 : ℝ) ≤ (G.items.length : ℝ) := Nat.cast_nonneg _
      have h2 : 0 < 1 / ε := by positivity
      linarith only [hB_def, h0, h1, h2, hε]
    have hB_G : G.ham.totNorm ≤ B := by
      have h1 : (0 : ℝ) ≤ (G.items.length : ℝ) := Nat.cast_nonneg _
      have h2 : 0 < 1 / ε := by positivity
      linarith only [hB_def, h1, h2, hε]
    have hB_M : (M : ℝ) ≤ B := by
      have h0 := G.ham.totNorm_nonneg
      have h1 : (M : ℝ) ≤ (G.items.length : ℝ) := by exact_mod_cast hM_le
      have h2 : 0 < 1 / ε := by positivity
      linarith only [hB_def, h0, h1, h2, hε]
    have hB_inv : 1 / ε ≤ B := by
      have h0 := G.ham.totNorm_nonneg
      have h1 : (0 : ℝ) ≤ (G.items.length : ℝ) := Nat.cast_nonneg _
      linarith only [hB_def, h0, h1, hε]
    have hB_eps : ε ≤ B := by
      have h0 := G.ham.totNorm_nonneg
      have h1 : (0 : ℝ) ≤ (G.items.length : ℝ) := Nat.cast_nonneg _
      have h2 : 0 < 1 / ε := by positivity
      linarith only [hB_def, h0, h1, h2]
    have hB1_2 : B ≤ B ^ 2 := by nlinarith only [hB1]
    have hsub_edge_le : (subItems.map fun p => 3 * |p.1.w|).sum ≤ G.ham.edgeNorm := by
      have h1 : (subItems.map fun p => 3 * |p.1.w|).sum =
          ((G.items.filter fun p => decide (p.2 ≠ [])).map fun p => 3 * |p.1.w|).sum := rfl
      have hgen : ∀ l : List (SignedHeisEdge G.N × List Point),
          ((l.filter fun p => decide (p.2 ≠ [])).map fun p => 3 * |p.1.w|).sum ≤
          (l.map fun p => 3 * |p.1.w|).sum := by
        intro l; induction l with
        | nil => simp
        | cons p tl ih =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            by_cases h : p.2 ≠ []
            · rw [decide_eq_true h]; simp only [↓reduceIte, List.map_cons, List.sum_cons]; linarith only [ih]
            · rw [decide_eq_false h]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith only [ih, abs_nonneg p.1.w]
      have h2 := hgen G.items
      rw [show (G.items.map fun p => 3 * |p.1.w|).sum = G.ham.edgeNorm by
        unfold PathGraph.ham SignedHeisHam.edgeNorm; rw [List.map_map]; rfl] at h2
      exact h2
    have hkeep_edge_le : (keepItems.map fun p => 3 * |p.1.w|).sum ≤ G.ham.edgeNorm := by
      have hgen : ∀ l : List (SignedHeisEdge G.N × List Point),
          ((l.filter fun p => decide (p.2 = [])).map fun p => 3 * |p.1.w|).sum ≤
          (l.map fun p => 3 * |p.1.w|).sum := by
        intro l; induction l with
        | nil => simp
        | cons p tl ih =>
            simp only [List.filter_cons, List.map_cons, List.sum_cons]
            by_cases h : p.2 = []
            · rw [decide_eq_true h]; simp only [↓reduceIte, List.map_cons, List.sum_cons]; linarith only [ih]
            · rw [decide_eq_false h]; simp only [Bool.false_eq_true, ↓reduceIte]; linarith only [ih, abs_nonneg p.1.w]
      have h2 := hgen G.items
      rw [show (G.items.map fun p => 3 * |p.1.w|).sum = G.ham.edgeNorm by
        unfold PathGraph.ham SignedHeisHam.edgeNorm; rw [List.map_map]; rfl] at h2
      exact h2
    have hGe_le : G.ham.edgeNorm ≤ B := by
      have : G.ham.edgeNorm ≤ G.ham.totNorm := by
        unfold SignedHeisHam.totNorm; linarith only [abs_nonneg G.ham.const]
      linarith only [this, hB_G]
    have hsum_sub : ∑ k : Fin M, 3 * |subItems[k.val].1.w| = (subItems.map fun p => 3 * |p.1.w|).sum := by
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [M]); intro i hi _; simp [List.getElem_ofFn]
    have hvm_le : (parallelDimerVmHam gs).totNorm ≤ 5 * B ^ 2 := by
      unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVmHam
      simp only [abs_zero, zero_add, List.map_flatMap]
      have hfm : ∀ l : List (Fin M),
          (l.flatMap fun k => ((gs k).vmEdges k).map fun e => 3 * |e.w|).sum =
          (l.map fun k => 3 + 3 * |subItems[k.val].1.w|).sum := by
        intro l; induction l with
        | nil => simp
        | cons k tl ih =>
            rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
            simp [gs, DimerGadget.vmEdges, abs_one]
      rw [hfm (List.finRange M)]
      have hfin : ((List.finRange M).map fun k => 3 + 3 * |subItems[k.val].1.w|).sum =
          3 * (M : ℝ) + (subItems.map fun p => 3 * |p.1.w|).sum := by
        have h1 : ((List.finRange M).map fun k => 3 + 3 * |subItems[k.val].1.w|).sum =
            ∑ k : Fin M, (3 + 3 * |subItems[k.val].1.w|) := by
          rw [← List.sum_ofFn]; congr 1
          apply List.ext_getElem (by simp); intro i hi _; simp [List.getElem_ofFn]
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_sub]; ring
      rw [hfin]; linarith only [hB_M, hsub_edge_le, hGe_le, hB1_2]
    have hve_le : (parallelDimerVeHam H_keep gs).totNorm ≤ 5 * B ^ 2 := by
      unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVeHam H_keep
      have hflat : ((List.finRange M).flatMap fun k => (gs k).veEdges) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro k _; rfl
      dsimp only
      rw [hflat, List.append_nil, List.map_map, List.map_map]
      have hlift : (keepItems.map (((fun e : SignedHeisEdge (G.N + 2 * M) => 3 * |e.w|) ∘
          (SignedHeisEdge.liftOrig (M := M))) ∘ Prod.fst)).sum =
          (keepItems.map fun p => 3 * |p.1.w|).sum := rfl
      rw [hlift]
      have hself_nn : 0 ≤ ∑ k : Fin M, (gs k).selfShift :=
        Finset.sum_nonneg fun k _ => by dsimp only [gs, DimerGadget.selfShift]; positivity
      have hself_le : ∑ k : Fin M, (gs k).selfShift ≤ 3 * B ^ 2 := by
        have hterm : ∀ k : Fin M, (gs k).selfShift = (3 / 2 : ℝ) * (1 + |subItems[k.val].1.w| ^ 2) := fun k => by
          simp [gs, DimerGadget.selfShift, sq_abs]
        simp_rw [hterm]
        have hsq := sum_sq_le_sq_sum_nn Finset.univ (fun k : Fin M => |subItems[k.val].1.w|) (fun _ _ => abs_nonneg _)
        have hsum_w : ∑ k : Fin M, |subItems[k.val].1.w| ≤ B := by
          have h3 : 3 * ∑ k : Fin M, |subItems[k.val].1.w| = (subItems.map fun p => 3 * |p.1.w|).sum := by
            rw [Finset.mul_sum]; exact hsum_sub
          have hnn : 0 ≤ ∑ k : Fin M, |subItems[k.val].1.w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith only [h3, hsub_edge_le, hGe_le, hnn]
        have hsq_B : (∑ k : Fin M, |subItems[k.val].1.w|) ^ 2 ≤ B ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum_w 2
        have hexp : ∑ k : Fin M, (3 / 2 : ℝ) * (1 + |subItems[k.val].1.w| ^ 2) =
            (3 / 2 : ℝ) * (M : ℝ) + (3 / 2 : ℝ) * ∑ k : Fin M, |subItems[k.val].1.w| ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        rw [hexp]; linarith only [hB_M, hB1_2, hsq, hsq_B]
      have habs := abs_add_le G.const (∑ k : Fin M, (gs k).selfShift)
      rw [abs_of_nonneg hself_nn] at habs
      have hGconst : |G.const| + G.ham.edgeNorm = G.ham.totNorm := rfl
      linarith only [habs, hself_le, hkeep_edge_le, hGconst, hB_G, hB1_2, hB1]
    have htgt_le : (parallelDimerTargetHam H_keep gs).totNorm ≤ 5 * B ^ 2 := by
      unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerTargetHam H_keep
      dsimp only
      rw [List.map_append, List.sum_append, List.map_map, List.map_flatMap]
      have hfm : ∀ l : List (Fin M),
          (l.flatMap fun k => (gs k).targetEdges.map fun e => 3 * |e.w|).sum =
          (l.map fun k => 3 * |subItems[k.val].1.w|).sum := by
        intro l; induction l with
        | nil => simp
        | cons k tl ih =>
            rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
            simp [gs, DimerGadget.targetEdges]
      rw [hfm (List.finRange M)]
      have hsub_s : ((List.finRange M).map fun k => 3 * |subItems[k.val].1.w|).sum =
          (subItems.map fun p => 3 * |p.1.w|).sum := by
        rw [← hsum_sub, ← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp); intro i hi _; simp [List.getElem_ofFn]
      rw [hsub_s]
      have hkeep_s : (keepItems.map ((fun e : SignedHeisEdge G.N => 3 * |e.w|) ∘ Prod.fst)).sum =
          (keepItems.map fun p => 3 * |p.1.w|).sum := rfl
      rw [hkeep_s]
      have hGconst : |G.const| + G.ham.edgeNorm = G.ham.totNorm := rfl
      linarith only [hkeep_edge_le, hsub_edge_le, hGconst, hB_G, hGe_le, hB1_2, hB1]
    have hsim := parallelDimerSimHam_totNorm_le H_keep gs hε hB1 (by norm_num : (1 : ℝ) ≤ 5)
      hB_M hB_inv hB_eps hvm_le hve_le htgt_le
    have hcoeff : (2 * 10 ^ 8 : ℝ) * (5 : ℝ) ^ 7 ≤ (2 * 10 ^ 13 : ℝ) := by norm_num
    have hB16 : (0 : ℝ) ≤ B ^ 16 := by positivity
    nlinarith only [hsim, hcoeff, hB16]
  -- Assemble return subtype!
  refine ⟨G', ?_, ?_, hnew_len_le, hpts_pres, hsteps_pres, htotNorm, hbdl⟩
  · dsimp only [G']; omega
  · have hlen_new : newItems.length = keepItems.length + 3 * M := by
      dsimp only [newItems]; rw [List.length_append, List.length_map]
      have hgen : ∀ l : List (Fin M),
          (l.flatMap fun k =>
            ([ (⟨origEmb G.N (2 * M) subItems[k.val].1.u, dimerA G.N M k,
                 origEmb_ne_dimerA G.N M subItems[k.val].1.u k, Real.sqrt Δ * 1⟩, (splitK k).1),
               (⟨dimerA G.N M k, dimerB G.N M k, dimerA_ne_dimerB G.N M k, Δ * (1 / 2)⟩, (splitK k).2.2.1),
               (⟨origEmb G.N (2 * M) subItems[k.val].1.v, dimerB G.N M k,
                 origEmb_ne_dimerB G.N M subItems[k.val].1.v k, Real.sqrt Δ * subItems[k.val].1.w⟩,
                 (splitK k).2.2.2.2.reverse) ] :
              List (SignedHeisEdge (G.N + 2 * M) × List Point))).length = 3 * l.length := by
        intro l; induction l with
        | nil => simp
        | cons _ tl ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega
      have hfm := hgen (List.finRange M); simp only [List.length_finRange] at hfm; omega
    -- Note `keepItems.length + M = G.items.length` so `keepItems.length + 3 * M ≤ 3 * G.items.length`!
    have hkm : keepItems.length + M = G.items.length := by
      have hgen : ∀ l : List (SignedHeisEdge G.N × List Point),
          (l.filter fun p => decide (p.2 = [])).length + (l.filter fun p => decide (p.2 ≠ [])).length = l.length := by
        intro l; induction l with
        | nil => simp
        | cons p tl ih =>
            simp only [List.filter_cons]
            by_cases h : p.2 = []
            · rw [decide_eq_true h, decide_eq_false (not_not.mpr h)]
              simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
            · rw [decide_eq_false h, decide_eq_true h]
              simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      exact hgen G.items
    dsimp only [G']; omega

/-- Explicit iterated polynomial norm bound for `m` parallel BDL subdivision rounds! -/
def polyIter : ℕ → ℝ → ℝ
  | 0, B => B
  | k + 1, B => polyIter k ((3 : ℝ) ^ k * ((2 * 10 ^ 13 : ℝ) * B ^ 16) + B)

lemma polyIter_mono (m : ℕ) : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → polyIter m a ≤ polyIter m b := by
  induction m with
  | zero => intro _ _ _ h; exact h
  | succ k ih =>
      intro a b ha hab
      dsimp only [polyIter]
      refine ih (by positivity) ?_
      have hp : a ^ 16 ≤ b ^ 16 := pow_le_pow_left₀ ha hab 16
      have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ k * (2 * 10 ^ 13 : ℝ) := by positivity
      nlinarith only [hp, hab, h3]

/-- For every fixed `m : ℕ`, `polyIter m B` is bounded by an explicit monomial `C * B ^ d` for `B ≥ 1`! -/
lemma polyIter_le_monomial (m : ℕ) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ B : ℝ, 1 ≤ B → polyIter m B ≤ C * B ^ d := by
  induction m with
  | zero => exact ⟨1, 1, zero_lt_one, fun B _ => by simp [polyIter]⟩
  | succ k ih =>
      obtain ⟨C, d, hC, hbound⟩ := ih
      let A : ℝ := (3 : ℝ) ^ k * (2 * 10 ^ 13 : ℝ) + 1
      have hA : 1 ≤ A := by dsimp only [A]; linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ k * (2 * 10 ^ 13 : ℝ) by positivity]
      refine ⟨C * A ^ d, 16 * d, by positivity, fun B hB => ?_⟩
      dsimp only [polyIter]
      have hB16 : B ≤ B ^ 16 := by simpa using pow_le_pow_right₀ hB (by norm_num : 1 ≤ 16)
      have hstep : (3 : ℝ) ^ k * ((2 * 10 ^ 13 : ℝ) * B ^ 16) + B ≤ A * B ^ 16 := by
        dsimp only [A]; linarith only [hB16]
      have h1 : polyIter k ((3 : ℝ) ^ k * ((2 * 10 ^ 13 : ℝ) * B ^ 16) + B) ≤ polyIter k (A * B ^ 16) :=
        polyIter_mono k (by positivity) hstep
      have hAB1 : 1 ≤ A * B ^ 16 := by
        have hB16_1 : 1 ≤ B ^ 16 := one_le_pow₀ hB
        nlinarith only [hA, hB16_1]
      have h2 := hbound (A * B ^ 16) hAB1
      have h3 : C * (A * B ^ 16) ^ d = (C * A ^ d) * B ^ (16 * d) := by
        rw [mul_pow, ← pow_mul]; ring
      linarith only [h1, h2, h3]

theorem subdivideOddPaths (m : ℕ) :
    ∀ (G : PathGraph) (_hlen : ∀ p ∈ G.items, p.2.length + 1 ≤ 3 ^ m) {ε : ℝ} (_hε : 0 < ε),
    ∃ (G' : PathGraph),
      G'.N ≤ G.N + (3 ^ m - 1) * G.items.length ∧
      G'.items.length ≤ 3 ^ m * G.items.length ∧
      (∀ p ∈ G'.items, p.2 = []) ∧
      (∀ q, (∃ i : Fin G'.N, G'.pos i = q) ↔
            (∃ i : Fin G.N, G.pos i = q) ∨ q ∈ G.items.flatMap Prod.snd) ∧
      (∀ p q : Point,
        (∃ it ∈ G'.items, (G'.pos it.1.u = p ∧ G'.pos it.1.v = q) ∨ (G'.pos it.1.u = q ∧ G'.pos it.1.v = p)) ↔
        (∃ it ∈ G.items, isChainStep p q (G.itemChain it))) ∧
      G'.ham.totNorm ≤ polyIter m
        (3 ^ m * (G.ham.totNorm + (G.items.length : ℝ) + ((m : ℝ) + 1) / ε + ε + 1)) ∧
      |groundEnergy G'.ham.toMatrix - groundEnergy G.ham.toMatrix| ≤ ε := by
  induction m with
  | zero =>
      intro G hlen ε hε
      have hall_nil : ∀ p ∈ G.items, p.2 = [] := fun p hp => by
        have h := hlen p hp; simp only [pow_zero] at h
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hflat_nil : G.items.flatMap Prod.snd = [] :=
        List.flatMap_eq_nil_iff.mpr hall_nil
      refine ⟨G, by simp, by simp, hall_nil, ?_, ?_, ?_, by simp [hε.le]⟩
      · intro q; simp [hflat_nil]
      · intro p q; constructor <;> rintro ⟨it, hit, h⟩ <;> refine ⟨it, hit, ?_⟩
        · unfold PathGraph.itemChain; rw [hall_nil it hit]; simpa [isChainStep] using h
        · unfold PathGraph.itemChain at h; rw [hall_nil it hit] at h; simpa [isChainStep] using h
      · unfold polyIter; simp only [pow_zero, Nat.cast_zero, zero_add, one_mul]
        have h1 : (0 : ℝ) ≤ (G.items.length : ℝ) := Nat.cast_nonneg _
        have h2 : 0 < 1 / ε := by positivity
        linarith only [h1, h2, hε]
  | succ k ih =>
      intro G hlen ε hε
      have hε_step : 0 < ε / ((k : ℝ) + 2) := by positivity
      have hε_rem : 0 < ε * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by positivity
      obtain ⟨G1, hN1, hE1, hlen1, hpts1, hsteps1, hnorm1, herr1⟩ :=
        subdivideOddPathsStep G k hlen hε_step
      obtain ⟨G2, hN2, hE2, hnil2, hpts2, hsteps2, hnorm2, herr2⟩ :=
        ih G1 hlen1 hε_rem
      refine ⟨G2, ?_, ?_, hnil2, ?_, ?_, ?_, ?_⟩
      · have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
        have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
        have hcalc : G2.N ≤ G.N + 2 * G.items.length + (3 ^ k - 1) * (3 * G.items.length) := by
          have := Nat.mul_le_mul_left (3 ^ k - 1) hE1; omega
        have hcoef : 2 + (3 ^ k - 1) * 3 = 3 ^ (k + 1) - 1 := by omega
        have hmul : 2 * G.items.length + (3 ^ k - 1) * (3 * G.items.length) =
            (2 + (3 ^ k - 1) * 3) * G.items.length := by ring
        rw [← hcoef, ← hmul]; omega
      · have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
        calc G2.items.length ≤ 3 ^ k * G1.items.length := hE2
          _ ≤ 3 ^ k * (3 * G.items.length) := Nat.mul_le_mul_left _ hE1
          _ = 3 ^ (k + 1) * G.items.length := by rw [h3]; ring
      · intro q
        rw [hpts2 q, hpts1 q]
      · intro p q
        rw [hsteps2 p q, hsteps1 p q]
      · obtain ⟨B, hB_def⟩ : ∃ x : ℝ,
            x = (3 : ℝ) ^ (k + 1) * (G.ham.totNorm + (G.items.length : ℝ) + (((k + 1 : ℕ) : ℝ) + 1) / ε + ε + 1) :=
          ⟨_, rfl⟩
        rw [← hB_def]
        dsimp only [polyIter]
        have h3k_pos : (0 : ℝ) ≤ (3 : ℝ) ^ k := by positivity
        have h3k1 : (1 : ℝ) ≤ (3 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
        have hstep_base : G.ham.totNorm + (G.items.length : ℝ) + 1 / (ε / ((k : ℝ) + 2)) + ε / ((k : ℝ) + 2) + 1 ≤ B := by
          have hinv : 1 / (ε / ((k : ℝ) + 2)) = (((k + 1 : ℕ) : ℝ) + 1) / ε := by
            push_cast; field_simp; ring
          have heps_le : ε / ((k : ℝ) + 2) ≤ ε :=
            div_le_self hε.le (by have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith only [hk0])
          have hG0 := G.ham.totNorm_nonneg
          have hE0 : (0 : ℝ) ≤ (G.items.length : ℝ) := Nat.cast_nonneg _
          have hinv0 : (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 1) / ε := by positivity
          have h1 : G.ham.totNorm + (G.items.length : ℝ) + (((k + 1 : ℕ) : ℝ) + 1) / ε + ε + 1 ≤ B := by
            rw [hB_def]; exact le_mul_of_one_le_left (by linarith only [hG0, hE0, hinv0, hε]) h3k1
          rw [hinv]; linarith only [heps_le, h1]
        have hG1_le : G1.ham.totNorm ≤ (2 * 10 ^ 13 : ℝ) * B ^ 16 := by
          have hnn : 0 ≤ G.ham.totNorm + (G.items.length : ℝ) + 1 / (ε / ((k : ℝ) + 2)) + ε / ((k : ℝ) + 2) + 1 := by
            have h0 := G.ham.totNorm_nonneg
            have h1 : (0 : ℝ) ≤ (G.items.length : ℝ) := Nat.cast_nonneg _
            have h2 : 0 < 1 / (ε / ((k : ℝ) + 2)) := by positivity
            linarith only [h0, h1, h2, hε_step]
          have hp := pow_le_pow_left₀ hnn hstep_base 16
          exact le_trans hnorm1 (mul_le_mul_of_nonneg_left hp (by positivity))
        have hB1_le : (3 : ℝ) ^ k * (G1.ham.totNorm + (G1.items.length : ℝ) +
              ((k : ℝ) + 1) / (ε * ((k : ℝ) + 1) / ((k : ℝ) + 2)) +
              ε * ((k : ℝ) + 1) / ((k : ℝ) + 2) + 1) ≤
            (3 : ℝ) ^ k * ((2 * 10 ^ 13 : ℝ) * B ^ 16) + B := by
          have hinv2 : ((k : ℝ) + 1) / (ε * ((k : ℝ) + 1) / ((k : ℝ) + 2)) = (((k + 1 : ℕ) : ℝ) + 1) / ε := by
            have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
            have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
            push_cast; field_simp [hk1, hk2, hε.ne']; ring
          have heps2 : ε * ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ ε := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]; nlinarith only [hε]
          have hE1' : (G1.items.length : ℝ) ≤ 3 * (G.items.length : ℝ) := by exact_mod_cast hE1
          have h3pow : (3 : ℝ) ^ (k + 1) = (3 : ℝ) ^ k * 3 := by ring
          have hG0 := G.ham.totNorm_nonneg
          have hinv0 : (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 1) / ε := by positivity
          have h1 : (3 : ℝ) ^ k * ((G1.items.length : ℝ) + (((k + 1 : ℕ) : ℝ) + 1) / ε +
              ε * ((k : ℝ) + 1) / ((k : ℝ) + 2) + 1) ≤ B := by
            rw [hB_def, h3pow]
            have hinner : (G1.items.length : ℝ) + (((k + 1 : ℕ) : ℝ) + 1) / ε +
                ε * ((k : ℝ) + 1) / ((k : ℝ) + 2) + 1 ≤
                3 * (G.ham.totNorm + (G.items.length : ℝ) + (((k + 1 : ℕ) : ℝ) + 1) / ε + ε + 1) := by
              linarith only [hE1', heps2, hG0, hinv0, hε]
            have hmul := mul_le_mul_of_nonneg_left hinner h3k_pos
            linarith only [hmul]
          have h2 := mul_le_mul_of_nonneg_left hG1_le h3k_pos
          rw [hinv2]; linarith only [h1, h2]
        have hB1_nn : 0 ≤ (3 : ℝ) ^ k * (G1.ham.totNorm + (G1.items.length : ℝ) +
              ((k : ℝ) + 1) / (ε * ((k : ℝ) + 1) / ((k : ℝ) + 2)) +
              ε * ((k : ℝ) + 1) / ((k : ℝ) + 2) + 1) := by
          have h0 := G1.ham.totNorm_nonneg
          have h1 : (0 : ℝ) ≤ (G1.items.length : ℝ) := Nat.cast_nonneg _
          have h2 : 0 ≤ ((k : ℝ) + 1) / (ε * ((k : ℝ) + 1) / ((k : ℝ) + 2)) := by positivity
          exact mul_nonneg h3k_pos (by linarith only [h0, h1, h2, hε_rem])
        exact le_trans hnorm2 (polyIter_mono k hB1_nn hB1_le)
      · have h1 := abs_le.mp herr1
        have h2 := abs_le.mp herr2
        have hsum : ε / ((k : ℝ) + 2) + ε * ((k : ℝ) + 1) / ((k : ℝ) + 2) = ε := by
          have hne : ((k : ℝ) + 2) ≠ 0 := by positivity
          field_simp [hne]; ring
        exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, hsum], by linarith only [h1.2, h2.2, hsum]⟩

/-! ### 3. `O(1)`-Round Degree-`≤ 3` Reduction on `ℤ²` (`reduceDegToThree`) -/

/-- The other endpoint of an edge `e` incident to `u`. -/
def nbrOf {N : ℕ} (u : Fin N) (e : SignedHeisEdge N) : Fin N :=
  if e.u = u then e.v else e.u

lemma nbrOf_ne {N : ℕ} {u : Fin N} {e : SignedHeisEdge N} (h : e.u = u ∨ e.v = u) :
    nbrOf u e ≠ u := by
  unfold nbrOf
  split_ifs with hu
  · exact hu ▸ e.hne.symm
  · rcases h with h1 | h2
    · exact absurd h1 hu
    · exact h2 ▸ e.hne

lemma nbrOf_pair_eq {N : ℕ} {u : Fin N} {e₁ e₂ : SignedHeisEdge N}
    (hlt1 : e₁.u.val < e₁.v.val) (hlt2 : e₂.u.val < e₂.v.val)
    (hi1 : e₁.u = u ∨ e₁.v = u) (hi2 : e₂.u = u ∨ e₂.v = u)
    (hn : nbrOf u e₁ = nbrOf u e₂) :
    (e₁.u, e₁.v) = (e₂.u, e₂.v) := by
  unfold nbrOf at hn
  split_ifs at hn with h1 h2 h2
  · rw [h1, h2, hn]
  · exfalso
    rcases hi2 with h2' | h2'
    · exact h2 h2'
    · have : e₂.u.val < u.val := h2' ▸ hlt2
      have : u.val < e₁.v.val := h1 ▸ hlt1
      have : e₁.v.val = e₂.u.val := congrArg Fin.val hn
      omega
  · exfalso
    rcases hi1 with h1' | h1'
    · exact h1 h1'
    · have : e₁.u.val < u.val := h1' ▸ hlt1
      have : u.val < e₂.v.val := h2 ▸ hlt2
      have : e₁.u.val = e₂.v.val := congrArg Fin.val hn
      omega
  · rcases hi1 with h1' | h1'
    · exact absurd h1' h1
    · rcases hi2 with h2' | h2'
      · exact absurd h2' h2
      · rw [h1', h2', hn]

lemma edgeListMat_perm {N : ℕ} {l₁ l₂ : List (SignedHeisEdge N)} (hp : l₁.Perm l₂) :
    edgeListMat l₁ = edgeListMat l₂ := by
  unfold edgeListMat
  exact (hp.map _).sum_eq

lemma edgeDeg_append {N : ℕ} (l₁ l₂ : List (SignedHeisEdge N)) (u : Fin N) :
    edgeDeg (l₁ ++ l₂) u = edgeDeg l₁ u + edgeDeg l₂ u := by
  simp [edgeDeg, List.filter_append]

lemma edgeDeg_map_w {N : ℕ} (l : List (SignedHeisEdge N)) (f : ℝ → ℝ) (u : Fin N) :
    edgeDeg (l.map fun e => { e with w := f e.w }) u = edgeDeg l u := by
  unfold edgeDeg
  rw [List.filter_map, List.length_map]
  congr 1

lemma edgeDeg_liftOrig {N M : ℕ} (l : List (SignedHeisEdge N)) (u : Fin N) :
    edgeDeg (l.map (SignedHeisEdge.liftOrig (M := M))) (origEmb N (2 * M) u) = edgeDeg l u := by
  unfold edgeDeg
  rw [List.filter_map, List.length_map]
  exact congrArg List.length (List.filter_congr fun e _ => by
    simp only [Function.comp_apply, SignedHeisEdge.liftOrig]
    apply decide_eq_decide.mpr
    constructor
    · rintro (h | h)
      · exact Or.inl (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this))
      · exact Or.inr (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this))
    · rintro (rfl | rfl) <;> simp)

lemma edgeDeg_liftOrig_new {N M : ℕ} (l : List (SignedHeisEdge N)) (x : Fin (N + 2 * M))
    (hx : N ≤ x.val) :
    edgeDeg (l.map (SignedHeisEdge.liftOrig (M := M))) x = 0 := by
  unfold edgeDeg
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he
  rcases List.mem_map.mp he with ⟨e0, _, rfl⟩
  rw [decide_eq_true_eq]
  simp only [SignedHeisEdge.liftOrig]
  rintro (h | h) <;> have hv := congrArg Fin.val h <;> simp [origEmb_val] at hv <;> omega

lemma filter_len_eq_sum_ite {α : Type*} [DecidableEq α] (l : List α) (p : α → Bool) (a₀ : α)
    (hp : ∀ x, p x = decide (x = a₀)) :
    (l.filter p).length = (l.map fun x => if x = a₀ then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons, hp]
      by_cases h : a = a₀ <;> simp [h, ih] <;> omega

lemma list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [ih]

lemma edgeDeg_perm {N : ℕ} {l₁ l₂ : List (SignedHeisEdge N)} (hp : l₁.Perm l₂) (u : Fin N) :
    edgeDeg l₁ u = edgeDeg l₂ u :=
  (hp.filter _).length_eq

lemma edgeDeg_le_of_sublist {N : ℕ} {l₁ l₂ : List (SignedHeisEdge N)} (hs : l₁.Sublist l₂) (u : Fin N) :
    edgeDeg l₁ u ≤ edgeDeg l₂ u :=
  (hs.filter _).length_le

/-- Every vertex in a `GridSignedHeis R` has degree `≤ (2 * R + 1) ^ 2`. -/
lemma gridSignedHeis_deg_le {R : ℕ} (G : GridSignedHeis R) (u : Fin G.N) :
    edgeDeg G.ham.edges u ≤ (2 * R + 1) ^ 2 := by
  let inc := G.ham.edges.filter fun e => decide (e.u = u ∨ e.v = u)
  let pts := inc.map fun e => G.pos (nbrOf u e)
  have hnodup : pts.Nodup := by
    have hnodup_inc : (inc.map fun e => (e.u, e.v)).Nodup :=
      G.edges_nodup.sublist ((List.filter_sublist).map _)
    rw [List.nodup_iff_injective_getElem] at hnodup_inc ⊢
    intro i j hij
    have hi : i.val < inc.length := by simpa [pts] using i.isLt
    have hj : j.val < inc.length := by simpa [pts] using j.isLt
    simp only [pts, List.getElem_map] at hij
    have hnbr : nbrOf u inc[i.val] = nbrOf u inc[j.val] := G.pos_inj hij
    have hi_mem := List.mem_filter.mp (List.getElem_mem hi)
    have hj_mem := List.mem_filter.mp (List.getElem_mem hj)
    have hpair : (inc[i.val].u, inc[i.val].v) = (inc[j.val].u, inc[j.val].v) :=
      nbrOf_pair_eq (G.edges_lt _ hi_mem.1) (G.edges_lt _ hj_mem.1)
        (of_decide_eq_true hi_mem.2) (of_decide_eq_true hj_mem.2) hnbr
    have heq := hnodup_inc (a₁ := ⟨i.val, by simpa using hi⟩) (a₂ := ⟨j.val, by simpa using hj⟩)
      (by simpa [List.getElem_map] using hpair)
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  let box : Finset Point :=
    Finset.Icc ((G.pos u).1 - (R : ℤ)) ((G.pos u).1 + (R : ℤ)) ×ˢ
    Finset.Icc ((G.pos u).2 - (R : ℤ)) ((G.pos u).2 + (R : ℤ))
  have hsub : pts.toFinset ⊆ box := by
    intro p hp
    rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨e, he, rfl⟩
    have he' := List.mem_filter.mp he
    have hrad := G.edges_rad e he'.1
    have hdist : |(G.pos u).1 - (G.pos (nbrOf u e)).1| ≤ (R : ℤ) ∧
        |(G.pos u).2 - (G.pos (nbrOf u e)).2| ≤ (R : ℤ) := by
      unfold nbrOf
      split_ifs with hu
      · rw [← hu]; exact hrad
      · rcases of_decide_eq_true he'.2 with h1 | h2
        · exact absurd h1 hu
        · rw [← h2, abs_sub_comm (G.pos e.v).1, abs_sub_comm (G.pos e.v).2]; exact hrad
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    have h1 := abs_le.mp hdist.1
    have h2 := abs_le.mp hdist.2
    omega
  have hcard_box : box.card = (2 * R + 1) ^ 2 := by
    simp only [box, Finset.card_product, Int.card_Icc]
    have h1 : (((G.pos u).1 + (R : ℤ)) + 1 - ((G.pos u).1 - (R : ℤ))).toNat = 2 * R + 1 := by omega
    have h2 : (((G.pos u).2 + (R : ℤ)) + 1 - ((G.pos u).2 - (R : ℤ))).toNat = 2 * R + 1 := by omega
    rw [h1, h2, sq]
  calc edgeDeg G.ham.edges u = pts.length := by simp [edgeDeg, inc, pts]
    _ = pts.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ box.card := Finset.card_le_card hsub
    _ = (2 * R + 1) ^ 2 := hcard_box

/-- Pair up elements of a list into disjoint pairs plus at most 1 leftover element. -/
def pairUp {α : Type*} : List α → List (α × α) × List α
  | [] => ([], [])
  | [a] => ([], [a])
  | a :: b :: tl =>
      let r := pairUp tl
      ((a, b) :: r.1, r.2)

lemma pairUp_spec {α : Type*} (l : List α) :
    2 * (pairUp l).1.length + (pairUp l).2.length = l.length ∧
    (pairUp l).2.length ≤ 1 ∧
    ((pairUp l).2 ++ (pairUp l).1.flatMap fun p => [p.1, p.2]).Perm l := by
  induction l using pairUp.induct with
  | case1 => simp [pairUp]
  | case2 a => simp [pairUp]
  | case3 a b tl ih =>
      rcases ih with ⟨hlen, hrem, hperm⟩
      simp only [pairUp, List.length_cons, List.flatMap_cons]
      refine ⟨by omega, hrem, ?_⟩
      have h1 : ((pairUp tl).2 ++ ([a, b] ++ (pairUp tl).1.flatMap fun p => [p.1, p.2])).Perm
          ([a, b] ++ ((pairUp tl).2 ++ (pairUp tl).1.flatMap fun p => [p.1, p.2])) := by
        rw [← List.append_assoc, ← List.append_assoc]
        exact (List.perm_append_comm.append_right _)
      exact h1.trans (hperm.append_left [a, b])

/-- Intermediate bipartite-hub structure maintained across parallel `fork` rounds:
    - No two hubs are adjacent.
    - Non-hubs have degree `≤ 3`.
    - Hubs have degree `≤ D`.
    - Every neighbor of a hub has degree `≤ 2` and is adjacent to at most ONE hub.
    - No two distinct neighbors of the same hub are adjacent. -/
structure StarSplitGraph (R D : ℕ) where
  base : GridSignedHeis R
  isHub : Fin base.N → Bool
  hub_no_adj : ∀ e ∈ base.ham.edges, ¬ (isHub e.u = true ∧ isHub e.v = true)
  nonhub_deg : ∀ x : Fin base.N, isHub x = false → edgeDeg base.ham.edges x ≤ 3
  hub_deg : ∀ q : Fin base.N, isHub q = true → edgeDeg base.ham.edges q ≤ D
  hub_nbr_deg : ∀ e ∈ base.ham.edges,
    (isHub e.u = true → edgeDeg base.ham.edges e.v ≤ 2) ∧
    (isHub e.v = true → edgeDeg base.ham.edges e.u ≤ 2)
  hub_nbr_unique : ∀ e₁ ∈ base.ham.edges, ∀ e₂ ∈ base.ham.edges,
    ∀ w q₁ q₂ : Fin base.N, isHub q₁ = true → isHub q₂ = true →
    ((e₁.u = q₁ ∧ e₁.v = w) ∨ (e₁.u = w ∧ e₁.v = q₁)) →
    ((e₂.u = q₂ ∧ e₂.v = w) ∨ (e₂.u = w ∧ e₂.v = q₂)) → q₁ = q₂
  no_hub_triangle : ∀ e₁ ∈ base.ham.edges, ∀ e₂ ∈ base.ham.edges, ∀ e₃ ∈ base.ham.edges,
    ∀ q w₁ w₂ : Fin base.N, isHub q = true → w₁ ≠ w₂ →
    ((e₁.u = q ∧ e₁.v = w₁) ∨ (e₁.u = w₁ ∧ e₁.v = q)) →
    ((e₂.u = q ∧ e₂.v = w₂) ∨ (e₂.u = w₂ ∧ e₂.v = q)) →
    ¬ ((e₃.u = w₁ ∧ e₃.v = w₂) ∨ (e₃.u = w₂ ∧ e₃.v = w₁))

set_option maxHeartbeats 1600000 in
/-- **Phase 1 of `reduceDegToThree`**: 1 parallel `posSub` round on all edges of `G : GridSignedHeis R`,
    producing a `StarSplitGraph ((2 * R + 5) * R) ((2 * R + 1) ^ 2)` where original vertices are hubs
    and every fresh dimer vertex is a degree-2 non-hub adjacent to a single hub! -/
theorem starSplit_of_grid {R : ℕ} (G : GridSignedHeis R) {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : StarSplitGraph ((2 * R + 5) * R) ((2 * R + 1) ^ 2),
      G'.base.N = G.N + 2 * G.ham.edges.length ∧
      G'.base.ham.edges.length = 3 * G.ham.edges.length ∧
      G'.base.ham.totNorm ≤ (2 * 10 ^ 13 : ℝ) *
        (G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / ε + ε + 1) ^ 16 ∧
      |groundEnergy G'.base.ham.toMatrix - groundEnergy G.ham.toMatrix| ≤ ε := by
  let M := G.ham.edges.length
  let H_keep : SignedHeisHam G.N := ⟨G.ham.const, []⟩
  let gs : Fin M → DimerGadget G.N := fun k =>
    let e := G.ham.edges[k.val]
    DimerGadget.posSub e.u e.v e.hne e.w 1
  obtain ⟨Δ, hΔ_def⟩ : { x : ℝ // x = parallelDimerDelta H_keep gs ε } := ⟨_, rfl⟩
  have hΔ_pos : 0 < Δ := by rw [hΔ_def]; exact parallelDimerDelta_pos' H_keep gs hε
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  let simHam := parallelDimerSimHam H_keep gs Δ
  let S : ℤ := 2 * (R : ℤ) + 5
  let pos' : Fin (G.N + 2 * M) → Point := fun i =>
    if h : i.val < G.N then
      (S * (G.pos ⟨i.val, h⟩).1, S * (G.pos ⟨i.val, h⟩).2)
    else
      let idx := i.val - G.N
      let k : Fin M := ⟨idx / 2, by omega⟩
      let e := G.ham.edges[k.val]
      if idx % 2 = 0 then
        (S * (G.pos e.u).1 + ((G.pos e.v).1 - (G.pos e.u).1),
         S * (G.pos e.u).2 + ((G.pos e.v).2 - (G.pos e.u).2))
      else
        (S * (G.pos e.v).1 + ((G.pos e.u).1 - (G.pos e.v).1),
         S * (G.pos e.v).2 + ((G.pos e.u).2 - (G.pos e.v).2))
  have hpos'_orig : ∀ u : Fin G.N, pos' (origEmb G.N (2 * M) u) = (S * (G.pos u).1, S * (G.pos u).2) := by
    intro u; simp [pos', origEmb_val, u.isLt]
  have hpos'_A : ∀ k : Fin M, pos' (dimerA G.N M k) =
      (S * (G.pos G.ham.edges[k.val].u).1 + ((G.pos G.ham.edges[k.val].v).1 - (G.pos G.ham.edges[k.val].u).1),
       S * (G.pos G.ham.edges[k.val].u).2 + ((G.pos G.ham.edges[k.val].v).2 - (G.pos G.ham.edges[k.val].u).2)) := by
    intro k
    have h1 : ¬ (dimerA G.N M k).val < G.N := by simp [dimerA]
    have h2 : ((dimerA G.N M k).val - G.N) % 2 = 0 := by simp [dimerA]
    have h3 : ((dimerA G.N M k).val - G.N) / 2 = k.val := by simp [dimerA]
    simp only [pos', h1, ↓reduceDIte, h2, ↓reduceIte, h3]
  have hpos'_B : ∀ k : Fin M, pos' (dimerB G.N M k) =
      (S * (G.pos G.ham.edges[k.val].v).1 + ((G.pos G.ham.edges[k.val].u).1 - (G.pos G.ham.edges[k.val].v).1),
       S * (G.pos G.ham.edges[k.val].v).2 + ((G.pos G.ham.edges[k.val].u).2 - (G.pos G.ham.edges[k.val].v).2)) := by
    intro k
    have h1 : ¬ (dimerB G.N M k).val < G.N := by simp [dimerB]; omega
    have h2 : ((dimerB G.N M k).val - G.N) % 2 ≠ 0 := by simp [dimerB]; omega
    have h3 : ((dimerB G.N M k).val - G.N) / 2 = k.val := by simp [dimerB]; omega
    simp only [pos', h1, ↓reduceDIte, h2, ↓reduceIte, h3]
  have hball_eq : ∀ (p₁ p₂ d₁ d₂ : Point),
      |d₁.1| ≤ (R : ℤ) → |d₁.2| ≤ (R : ℤ) → |d₂.1| ≤ (R : ℤ) → |d₂.2| ≤ (R : ℤ) →
      (S * p₁.1 + d₁.1, S * p₁.2 + d₁.2) = (S * p₂.1 + d₂.1, S * p₂.2 + d₂.2) →
      p₁ = p₂ ∧ d₁ = d₂ := by
    intro p₁ p₂ d₁ d₂ h1x h1y h2x h2y heq
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    dsimp only at hx hy
    have h1x' := abs_le.mp h1x; have h1y' := abs_le.mp h1y
    have h2x' := abs_le.mp h2x; have h2y' := abs_le.mp h2y
    have hS_def : S = 2 * (R : ℤ) + 5 := rfl
    have hp1 : p₁.1 = p₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · nlinarith only [hx, h1x', h2x', hS_def, hlt]
      · nlinarith only [hx, h1x', h2x', hS_def, hgt]
    have hp2 : p₁.2 = p₂.2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · nlinarith only [hy, h1y', h2y', hS_def, hlt]
      · nlinarith only [hy, h1y', h2y', hS_def, hgt]
    exact ⟨Prod.ext hp1 hp2, Prod.ext (by rw [hp1] at hx; linarith only [hx]) (by rw [hp2] at hy; linarith only [hy])⟩
  have hpos'_inj : Function.Injective pos' := by
    have hclassify : ∀ x : Fin (G.N + 2 * M),
        (∃ u : Fin G.N, x = origEmb G.N (2 * M) u) ∨
        (∃ k : Fin M, x = dimerA G.N M k) ∨
        (∃ k : Fin M, x = dimerB G.N M k) := by
      intro x
      by_cases hx : x.val < G.N
      · exact Or.inl ⟨⟨x.val, hx⟩, Fin.ext (by simp [origEmb_val])⟩
      · by_cases hev : (x.val - G.N) % 2 = 0
        · exact Or.inr (Or.inl ⟨⟨(x.val - G.N) / 2, by omega⟩, Fin.ext (by simp [dimerA]; omega)⟩)
        · exact Or.inr (Or.inr ⟨⟨(x.val - G.N) / 2, by omega⟩, Fin.ext (by simp [dimerB]; omega)⟩)
    have hrad_k : ∀ k : Fin M,
        |(G.pos G.ham.edges[k.val].v).1 - (G.pos G.ham.edges[k.val].u).1| ≤ (R : ℤ) ∧
        |(G.pos G.ham.edges[k.val].v).2 - (G.pos G.ham.edges[k.val].u).2| ≤ (R : ℤ) := fun k => by
      have h := G.edges_rad G.ham.edges[k.val] (List.getElem_mem k.isLt)
      exact ⟨by rw [abs_sub_comm]; exact h.1, by rw [abs_sub_comm]; exact h.2⟩
    have hrad_k' : ∀ k : Fin M,
        |(G.pos G.ham.edges[k.val].u).1 - (G.pos G.ham.edges[k.val].v).1| ≤ (R : ℤ) ∧
        |(G.pos G.ham.edges[k.val].u).2 - (G.pos G.ham.edges[k.val].v).2| ≤ (R : ℤ) := fun k =>
      G.edges_rad G.ham.edges[k.val] (List.getElem_mem k.isLt)
    have h0R : |(0 : ℤ)| ≤ (R : ℤ) := by simp
    have hedge_idx_eq : ∀ k₁ k₂ : Fin M,
        (G.ham.edges[k₁.val].u, G.ham.edges[k₁.val].v) = (G.ham.edges[k₂.val].u, G.ham.edges[k₂.val].v) →
        k₁ = k₂ := by
      intro k₁ k₂ hp
      have hnd := List.nodup_iff_injective_getElem.mp G.edges_nodup
      have h : (⟨k₁.val, by simpa [M] using k₁.isLt⟩ : Fin (G.ham.edges.map fun e => (e.u, e.v)).length) =
               ⟨k₂.val, by simpa [M] using k₂.isLt⟩ :=
        hnd (by simpa [List.getElem_map] using hp)
      exact Fin.ext (by simpa using congrArg Fin.val h)
    intro x y hxy
    rcases hclassify x with ⟨u₁, rfl⟩ | ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
    rcases hclassify y with ⟨u₂, rfl⟩ | ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩
    · rw [hpos'_orig, hpos'_orig] at hxy
      have hxy' : (S * (G.pos u₁).1 + (0 : ℤ), S * (G.pos u₁).2 + (0 : ℤ)) =
          (S * (G.pos u₂).1 + (0 : ℤ), S * (G.pos u₂).2 + (0 : ℤ)) := by
        simpa only [add_zero] using hxy
      have h1 := (hball_eq (G.pos u₁) (G.pos u₂) (0, 0) (0, 0) h0R h0R h0R h0R hxy').1
      rw [G.pos_inj h1]
    · rw [hpos'_orig, hpos'_A] at hxy
      let d₂ : Point := ((G.pos G.ham.edges[k₂.val].v).1 - (G.pos G.ham.edges[k₂.val].u).1,
                         (G.pos G.ham.edges[k₂.val].v).2 - (G.pos G.ham.edges[k₂.val].u).2)
      have hxy' : (S * (G.pos u₁).1 + (0 : ℤ), S * (G.pos u₁).2 + (0 : ℤ)) =
          (S * (G.pos G.ham.edges[k₂.val].u).1 + d₂.1, S * (G.pos G.ham.edges[k₂.val].u).2 + d₂.2) := by
        simpa only [add_zero] using hxy
      have h2 := (hball_eq (G.pos u₁) (G.pos G.ham.edges[k₂.val].u) (0, 0) d₂ h0R h0R (hrad_k k₂).1 (hrad_k k₂).2 hxy').2
      have hv : G.pos G.ham.edges[k₂.val].v = G.pos G.ham.edges[k₂.val].u :=
        Prod.ext (by have := congrArg Prod.fst h2; dsimp only [d₂] at this; omega)
                 (by have := congrArg Prod.snd h2; dsimp only [d₂] at this; omega)
      exact absurd (G.pos_inj hv).symm G.ham.edges[k₂.val].hne
    · rw [hpos'_orig, hpos'_B] at hxy
      let d₂ : Point := ((G.pos G.ham.edges[k₂.val].u).1 - (G.pos G.ham.edges[k₂.val].v).1,
                         (G.pos G.ham.edges[k₂.val].u).2 - (G.pos G.ham.edges[k₂.val].v).2)
      have hxy' : (S * (G.pos u₁).1 + (0 : ℤ), S * (G.pos u₁).2 + (0 : ℤ)) =
          (S * (G.pos G.ham.edges[k₂.val].v).1 + d₂.1, S * (G.pos G.ham.edges[k₂.val].v).2 + d₂.2) := by
        simpa only [add_zero] using hxy
      have h2 := (hball_eq (G.pos u₁) (G.pos G.ham.edges[k₂.val].v) (0, 0) d₂ h0R h0R (hrad_k' k₂).1 (hrad_k' k₂).2 hxy').2
      have hv : G.pos G.ham.edges[k₂.val].u = G.pos G.ham.edges[k₂.val].v :=
        Prod.ext (by have := congrArg Prod.fst h2; dsimp only [d₂] at this; omega)
                 (by have := congrArg Prod.snd h2; dsimp only [d₂] at this; omega)
      exact absurd (G.pos_inj hv) G.ham.edges[k₂.val].hne
    · rw [hpos'_A, hpos'_orig] at hxy
      let d₁ : Point := ((G.pos G.ham.edges[k₁.val].v).1 - (G.pos G.ham.edges[k₁.val].u).1,
                         (G.pos G.ham.edges[k₁.val].v).2 - (G.pos G.ham.edges[k₁.val].u).2)
      have hxy' : (S * (G.pos G.ham.edges[k₁.val].u).1 + d₁.1, S * (G.pos G.ham.edges[k₁.val].u).2 + d₁.2) =
          (S * (G.pos u₂).1 + (0 : ℤ), S * (G.pos u₂).2 + (0 : ℤ)) := by
        simpa only [add_zero] using hxy
      have h2 := (hball_eq (G.pos G.ham.edges[k₁.val].u) (G.pos u₂) d₁ (0, 0) (hrad_k k₁).1 (hrad_k k₁).2 h0R h0R hxy').2
      have hv : G.pos G.ham.edges[k₁.val].v = G.pos G.ham.edges[k₁.val].u :=
        Prod.ext (by have := congrArg Prod.fst h2; dsimp only [d₁] at this; omega)
                 (by have := congrArg Prod.snd h2; dsimp only [d₁] at this; omega)
      exact absurd (G.pos_inj hv).symm G.ham.edges[k₁.val].hne
    · rw [hpos'_A, hpos'_A] at hxy
      let d₁ : Point := ((G.pos G.ham.edges[k₁.val].v).1 - (G.pos G.ham.edges[k₁.val].u).1,
                         (G.pos G.ham.edges[k₁.val].v).2 - (G.pos G.ham.edges[k₁.val].u).2)
      let d₂ : Point := ((G.pos G.ham.edges[k₂.val].v).1 - (G.pos G.ham.edges[k₂.val].u).1,
                         (G.pos G.ham.edges[k₂.val].v).2 - (G.pos G.ham.edges[k₂.val].u).2)
      obtain ⟨hp, hd⟩ := hball_eq (G.pos G.ham.edges[k₁.val].u) (G.pos G.ham.edges[k₂.val].u) d₁ d₂
        (hrad_k k₁).1 (hrad_k k₁).2 (hrad_k k₂).1 (hrad_k k₂).2 hxy
      have hu : G.ham.edges[k₁.val].u = G.ham.edges[k₂.val].u := G.pos_inj hp
      have hv : G.ham.edges[k₁.val].v = G.ham.edges[k₂.val].v := G.pos_inj (Prod.ext
        (by have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.fst hd; dsimp only [d₁, d₂] at h1 h2; omega)
        (by have h1 := congrArg Prod.snd hp; have h2 := congrArg Prod.snd hd; dsimp only [d₁, d₂] at h1 h2; omega))
      rw [hedge_idx_eq k₁ k₂ (Prod.ext hu hv)]
    · rw [hpos'_A, hpos'_B] at hxy
      let d₁ : Point := ((G.pos G.ham.edges[k₁.val].v).1 - (G.pos G.ham.edges[k₁.val].u).1,
                         (G.pos G.ham.edges[k₁.val].v).2 - (G.pos G.ham.edges[k₁.val].u).2)
      let d₂ : Point := ((G.pos G.ham.edges[k₂.val].u).1 - (G.pos G.ham.edges[k₂.val].v).1,
                         (G.pos G.ham.edges[k₂.val].u).2 - (G.pos G.ham.edges[k₂.val].v).2)
      obtain ⟨hp, hd⟩ := hball_eq (G.pos G.ham.edges[k₁.val].u) (G.pos G.ham.edges[k₂.val].v) d₁ d₂
        (hrad_k k₁).1 (hrad_k k₁).2 (hrad_k' k₂).1 (hrad_k' k₂).2 hxy
      have hu : G.ham.edges[k₁.val].u = G.ham.edges[k₂.val].v := G.pos_inj hp
      have hv : G.ham.edges[k₁.val].v = G.ham.edges[k₂.val].u := G.pos_inj (Prod.ext
        (by have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.fst hd; dsimp only [d₁, d₂] at h1 h2; omega)
        (by have h1 := congrArg Prod.snd hp; have h2 := congrArg Prod.snd hd; dsimp only [d₁, d₂] at h1 h2; omega))
      have hlt1 := G.edges_lt G.ham.edges[k₁.val] (List.getElem_mem k₁.isLt)
      have hlt2 := G.edges_lt G.ham.edges[k₂.val] (List.getElem_mem k₂.isLt)
      have h1 : G.ham.edges[k₁.val].u.val = G.ham.edges[k₂.val].v.val := congrArg Fin.val hu
      have h2 : G.ham.edges[k₁.val].v.val = G.ham.edges[k₂.val].u.val := congrArg Fin.val hv
      omega
    · rw [hpos'_B, hpos'_orig] at hxy
      let d₁ : Point := ((G.pos G.ham.edges[k₁.val].u).1 - (G.pos G.ham.edges[k₁.val].v).1,
                         (G.pos G.ham.edges[k₁.val].u).2 - (G.pos G.ham.edges[k₁.val].v).2)
      have hxy' : (S * (G.pos G.ham.edges[k₁.val].v).1 + d₁.1, S * (G.pos G.ham.edges[k₁.val].v).2 + d₁.2) =
          (S * (G.pos u₂).1 + (0 : ℤ), S * (G.pos u₂).2 + (0 : ℤ)) := by
        simpa only [add_zero] using hxy
      have h2 := (hball_eq (G.pos G.ham.edges[k₁.val].v) (G.pos u₂) d₁ (0, 0) (hrad_k' k₁).1 (hrad_k' k₁).2 h0R h0R hxy').2
      have hv : G.pos G.ham.edges[k₁.val].u = G.pos G.ham.edges[k₁.val].v :=
        Prod.ext (by have := congrArg Prod.fst h2; dsimp only [d₁] at this; omega)
                 (by have := congrArg Prod.snd h2; dsimp only [d₁] at this; omega)
      exact absurd (G.pos_inj hv) G.ham.edges[k₁.val].hne
    · rw [hpos'_B, hpos'_A] at hxy
      let d₁ : Point := ((G.pos G.ham.edges[k₁.val].u).1 - (G.pos G.ham.edges[k₁.val].v).1,
                         (G.pos G.ham.edges[k₁.val].u).2 - (G.pos G.ham.edges[k₁.val].v).2)
      let d₂ : Point := ((G.pos G.ham.edges[k₂.val].v).1 - (G.pos G.ham.edges[k₂.val].u).1,
                         (G.pos G.ham.edges[k₂.val].v).2 - (G.pos G.ham.edges[k₂.val].u).2)
      obtain ⟨hp, hd⟩ := hball_eq (G.pos G.ham.edges[k₁.val].v) (G.pos G.ham.edges[k₂.val].u) d₁ d₂
        (hrad_k' k₁).1 (hrad_k' k₁).2 (hrad_k k₂).1 (hrad_k k₂).2 hxy
      have hu : G.ham.edges[k₁.val].v = G.ham.edges[k₂.val].u := G.pos_inj hp
      have hv : G.ham.edges[k₁.val].u = G.ham.edges[k₂.val].v := G.pos_inj (Prod.ext
        (by have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.fst hd; dsimp only [d₁, d₂] at h1 h2; omega)
        (by have h1 := congrArg Prod.snd hp; have h2 := congrArg Prod.snd hd; dsimp only [d₁, d₂] at h1 h2; omega))
      have hlt1 := G.edges_lt G.ham.edges[k₁.val] (List.getElem_mem k₁.isLt)
      have hlt2 := G.edges_lt G.ham.edges[k₂.val] (List.getElem_mem k₂.isLt)
      have h1 : G.ham.edges[k₁.val].v.val = G.ham.edges[k₂.val].u.val := congrArg Fin.val hu
      have h2 : G.ham.edges[k₁.val].u.val = G.ham.edges[k₂.val].v.val := congrArg Fin.val hv
      omega
    · rw [hpos'_B, hpos'_B] at hxy
      let d₁ : Point := ((G.pos G.ham.edges[k₁.val].u).1 - (G.pos G.ham.edges[k₁.val].v).1,
                         (G.pos G.ham.edges[k₁.val].u).2 - (G.pos G.ham.edges[k₁.val].v).2)
      let d₂ : Point := ((G.pos G.ham.edges[k₂.val].u).1 - (G.pos G.ham.edges[k₂.val].v).1,
                         (G.pos G.ham.edges[k₂.val].u).2 - (G.pos G.ham.edges[k₂.val].v).2)
      obtain ⟨hp, hd⟩ := hball_eq (G.pos G.ham.edges[k₁.val].v) (G.pos G.ham.edges[k₂.val].v) d₁ d₂
        (hrad_k' k₁).1 (hrad_k' k₁).2 (hrad_k' k₂).1 (hrad_k' k₂).2 hxy
      have hv : G.ham.edges[k₁.val].v = G.ham.edges[k₂.val].v := G.pos_inj hp
      have hu : G.ham.edges[k₁.val].u = G.ham.edges[k₂.val].u := G.pos_inj (Prod.ext
        (by have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.fst hd; dsimp only [d₁, d₂] at h1 h2; omega)
        (by have h1 := congrArg Prod.snd hp; have h2 := congrArg Prod.snd hd; dsimp only [d₁, d₂] at h1 h2; omega))
      rw [hedge_idx_eq k₁ k₂ (Prod.ext hu hv)]
  have hve_nil : (parallelDimerVeHam H_keep gs).edges = [] := by
    simp [parallelDimerVeHam, H_keep, gs, DimerGadget.veEdges]
  have hsim_edges : simHam.edges =
      ((List.finRange M).map fun k => ⟨dimerA G.N M k, dimerB G.N M k, dimerA_ne_dimerB G.N M k, Δ * (1 / 2)⟩) ++
      ((List.finRange M).flatMap fun k =>
        [ ⟨origEmb G.N (2 * M) G.ham.edges[k.val].u, dimerA G.N M k, origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * G.ham.edges[k.val].w⟩,
          ⟨origEmb G.N (2 * M) G.ham.edges[k.val].v, dimerB G.N M k, origEmb_ne_dimerB _ _ _ _, Real.sqrt Δ * 1⟩ ]) := by
    dsimp only [simHam, parallelDimerSimHam]
    rw [hve_nil, List.append_nil]
    congr 1
    · dsimp only [dimerH0Ham]; rw [List.map_map]; rfl
    · dsimp only [parallelDimerVmHam]; rw [List.map_flatMap]; rfl
  have hedges_len : simHam.edges.length = 3 * M := by
    rw [hsim_edges, List.length_append, List.length_map, List.length_finRange, List.length_flatMap]
    have hsum2 : ((List.finRange M).map fun _ => 2).sum = 2 * M := by
      have hrep : ((List.finRange M).map fun _ => 2) = List.replicate M 2 := by
        apply List.ext_getElem (by simp); intro i hi _; simp
      rw [hrep, List.sum_replicate, smul_eq_mul]; omega
    have hmap : ((List.finRange M).map fun k =>
        ([ ⟨origEmb G.N (2 * M) G.ham.edges[k.val].u, dimerA G.N M k, origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * G.ham.edges[k.val].w⟩,
           ⟨origEmb G.N (2 * M) G.ham.edges[k.val].v, dimerB G.N M k, origEmb_ne_dimerB _ _ _ _, Real.sqrt Δ * 1⟩ ] :
          List (SignedHeisEdge (G.N + 2 * M))).length) = (List.finRange M).map fun _ => 2 := rfl
    rw [hmap, hsum2]; omega
  have hmem_sim : ∀ e ∈ simHam.edges,
      (∃ k : Fin M, e = ⟨dimerA G.N M k, dimerB G.N M k, dimerA_ne_dimerB G.N M k, Δ * (1 / 2)⟩) ∨
      (∃ k : Fin M, e = ⟨origEmb G.N (2 * M) G.ham.edges[k.val].u, dimerA G.N M k, origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * G.ham.edges[k.val].w⟩) ∨
      (∃ k : Fin M, e = ⟨origEmb G.N (2 * M) G.ham.edges[k.val].v, dimerB G.N M k, origEmb_ne_dimerB _ _ _ _, Real.sqrt Δ * 1⟩) := by
    intro e he
    rw [hsim_edges, List.mem_append] at he
    rcases he with h0 | h1
    · rcases List.mem_map.mp h0 with ⟨k, _, rfl⟩
      exact Or.inl ⟨k, rfl⟩
    · rcases List.mem_flatMap.mp h1 with ⟨k, _, hk⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact Or.inr (Or.inl ⟨k, rfl⟩)
      · exact Or.inr (Or.inr ⟨k, rfl⟩)
  have hedges_nodup : (simHam.edges.map fun e => (e.u, e.v)).Nodup := by
    rw [hsim_edges, List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_map]
      exact (List.nodup_finRange M).map (fun k₁ k₂ h => by
        have hv := congrArg (fun p : Fin (G.N + 2 * M) × Fin (G.N + 2 * M) => p.1.val) h
        simp [dimerA] at hv; exact Fin.ext hv)
    · rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun k _ => ?_, (List.nodup_finRange M).pairwise_of_forall_ne fun k₁ _ k₂ _ hne => ?_⟩
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
          not_false_eq_true, List.nodup_nil, and_true]
        intro h; have hv := congrArg (fun p : Fin (G.N + 2 * M) × Fin (G.N + 2 * M) => p.2.val) h
        simp [dimerA, dimerB] at hv
      · intro p hp1 hp2
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
        rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;>
        have hv := congrArg (fun q : Fin (G.N + 2 * M) × Fin (G.N + 2 * M) => q.2.val) h <;>
        simp [dimerA, dimerB] at hv <;> exact hne (Fin.ext (by omega))
    · intro p₁ hp₁ p₂ hp₂ hp_eq
      subst hp_eq
      rcases List.mem_map.mp hp₁ with ⟨e1, he1, rfl⟩
      rcases List.mem_map.mp he1 with ⟨k1, _, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨e2, he2, h12⟩
      rcases List.mem_flatMap.mp he2 with ⟨k2, _, hk2⟩
      have hv := congrArg (fun q : Fin (G.N + 2 * M) × Fin (G.N + 2 * M) => q.1.val) h12
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk2
      rcases hk2 with rfl | rfl <;>
      simp [dimerA, origEmb_val] at hv <;>
      have := G.ham.edges[k2.val].u.isLt <;> have := G.ham.edges[k2.val].v.isLt <;> omega
  have hedges_lt : ∀ e ∈ simHam.edges, e.u.val < e.v.val := by
    intro e he
    rcases hmem_sim e he with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp [dimerA, dimerB]
    · simp [origEmb_val, dimerA]; have := G.ham.edges[k.val].u.isLt; omega
    · simp [origEmb_val, dimerB]; have := G.ham.edges[k.val].v.isLt; omega
  have hedges_nz : ∀ e ∈ simHam.edges, e.w ≠ 0 := by
    intro e he
    rcases hmem_sim e he with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · positivity
    · exact mul_ne_zero hsqrt_pos.ne' (G.edges_nonzero _ (List.getElem_mem k.isLt))
    · positivity
  have hedges_rad : ∀ e ∈ simHam.edges,
      |(pos' e.u).1 - (pos' e.v).1| ≤ (((2 * R + 5) * R : ℕ) : ℤ) ∧
      |(pos' e.u).2 - (pos' e.v).2| ≤ (((2 * R + 5) * R : ℕ) : ℤ) := by
    intro e he
    have hle_R : (R : ℤ) ≤ (((2 * R + 5) * R : ℕ) : ℤ) := by push_cast; nlinarith
    rcases hmem_sim e he with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [hpos'_A, hpos'_B]
      have hrad := G.edges_rad G.ham.edges[k.val] (List.getElem_mem k.isLt)
      let ux := (G.pos G.ham.edges[k.val].u).1; let uy := (G.pos G.ham.edges[k.val].u).2
      let vx := (G.pos G.ham.edges[k.val].v).1; let vy := (G.pos G.ham.edges[k.val].v).2
      have hx : (S * ux + (vx - ux)) - (S * vx + (ux - vx)) = (2 * (R : ℤ) + 3) * (ux - vx) := by
        dsimp only [S]; ring
      have hy : (S * uy + (vy - uy)) - (S * vy + (uy - vy)) = (2 * (R : ℤ) + 3) * (uy - vy) := by
        dsimp only [S]; ring
      change |(S * ux + (vx - ux)) - (S * vx + (ux - vx))| ≤ _ ∧
             |(S * uy + (vy - uy)) - (S * vy + (uy - vy))| ≤ _
      rw [hx, hy, abs_mul, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ 2 * (R : ℤ) + 3)]
      push_cast; constructor <;> nlinarith only [hrad.1, hrad.2]
    · rw [hpos'_orig, hpos'_A]
      have hrad := G.edges_rad G.ham.edges[k.val] (List.getElem_mem k.isLt)
      let ux := (G.pos G.ham.edges[k.val].u).1; let uy := (G.pos G.ham.edges[k.val].u).2
      let vx := (G.pos G.ham.edges[k.val].v).1; let vy := (G.pos G.ham.edges[k.val].v).2
      have hx : S * ux - (S * ux + (vx - ux)) = ux - vx := by omega
      have hy : S * uy - (S * uy + (vy - uy)) = uy - vy := by omega
      change |S * ux - (S * ux + (vx - ux))| ≤ _ ∧ |S * uy - (S * uy + (vy - uy))| ≤ _
      rw [hx, hy]; exact ⟨le_trans hrad.1 hle_R, le_trans hrad.2 hle_R⟩
    · rw [hpos'_orig, hpos'_B]
      have hrad := G.edges_rad G.ham.edges[k.val] (List.getElem_mem k.isLt)
      let ux := (G.pos G.ham.edges[k.val].u).1; let uy := (G.pos G.ham.edges[k.val].u).2
      let vx := (G.pos G.ham.edges[k.val].v).1; let vy := (G.pos G.ham.edges[k.val].v).2
      have hx : S * vx - (S * vx + (ux - vx)) = -(ux - vx) := by omega
      have hy : S * vy - (S * vy + (uy - vy)) = -(uy - vy) := by omega
      change |S * vx - (S * vx + (ux - vx))| ≤ _ ∧ |S * vy - (S * vy + (uy - vy))| ≤ _
      rw [hx, hy, abs_neg, abs_neg]; exact ⟨le_trans hrad.1 hle_R, le_trans hrad.2 hle_R⟩
  let base' : GridSignedHeis ((2 * R + 5) * R) :=
    ⟨G.N + 2 * M, pos', hpos'_inj, simHam, hedges_nodup, hedges_lt, hedges_nz, hedges_rad⟩
  let isHub' : Fin (G.N + 2 * M) → Bool := fun x => decide (x.val < G.N)
  -- Degree computation helper for `simHam.edges`
  have hsum_ind_unique : ∀ (k : Fin M), ((List.finRange M).map fun k' => if k' = k then 1 else 0).sum = 1 := by
    intro k
    have hgen : ∀ (l : List (Fin M)), l.Nodup → k ∈ l → (l.map fun x => if x = k then 1 else 0).sum = 1 := by
      intro l hnd hk; induction l with
      | nil => cases hk
      | cons a tl ih =>
          rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
          by_cases ha : a = k
          · subst ha; simp only [↓reduceIte]
            have h0 : (tl.map fun x => if x = a then 1 else 0).sum = 0 := by
              rw [List.sum_eq_zero_iff]; intro n hn
              rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
              simp [show x ≠ a from fun h => hnd.1 (h ▸ hx)]
            omega
          · simp only [ha, ↓reduceIte, zero_add]
            exact ih hnd.2 (by rcases List.mem_cons.mp hk with rfl | h; exact absurd rfl ha; exact h)
    exact hgen _ (List.nodup_finRange M) (List.mem_finRange k)
  have hdeg_A : ∀ k : Fin M, edgeDeg simHam.edges (dimerA G.N M k) = 2 := by
    intro k
    rw [hsim_edges, edgeDeg_append]
    have h1 : edgeDeg ((List.finRange M).map fun k' =>
        ⟨dimerA G.N M k', dimerB G.N M k', dimerA_ne_dimerB G.N M k', Δ * (1 / 2)⟩) (dimerA G.N M k) = 1 := by
      unfold edgeDeg; rw [List.filter_map, List.length_map]
      rw [filter_len_eq_sum_ite _ _ k (fun k' => by
        simp only [Function.comp_apply]; apply decide_eq_decide.mpr
        constructor
        · rintro (h | h)
          · by_contra hne; exact dimerA_ne_dimerA hne h
          · exact absurd h (dimerA_ne_dimerB' k k').symm
        · rintro rfl; exact Or.inl rfl), hsum_ind_unique k]
    have h2 : edgeDeg ((List.finRange M).flatMap fun k' =>
        [ ⟨origEmb G.N (2 * M) G.ham.edges[k'.val].u, dimerA G.N M k', origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * G.ham.edges[k'.val].w⟩,
          ⟨origEmb G.N (2 * M) G.ham.edges[k'.val].v, dimerB G.N M k', origEmb_ne_dimerB _ _ _ _, Real.sqrt Δ * 1⟩ ])
        (dimerA G.N M k) = 1 := by
      unfold edgeDeg; rw [List.filter_flatMap, List.length_flatMap]
      have hmap : ((List.finRange M).map fun k' =>
          (([ ⟨origEmb G.N (2 * M) G.ham.edges[k'.val].u, dimerA G.N M k', origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * G.ham.edges[k'.val].w⟩,
              ⟨origEmb G.N (2 * M) G.ham.edges[k'.val].v, dimerB G.N M k', origEmb_ne_dimerB _ _ _ _, Real.sqrt Δ * 1⟩ ] :
            List (SignedHeisEdge (G.N + 2 * M))).filter
            fun e => decide (e.u = dimerA G.N M k ∨ e.v = dimerA G.N M k)).length) =
          (List.finRange M).map fun k' => if k' = k then 1 else 0 := by
        apply List.map_congr_left; intro k' _
        by_cases hk' : k' = k
        · subst hk'; simp [origEmb_ne_dimerA, (dimerA_ne_dimerB' k' k').symm]
        · simp [hk', origEmb_ne_dimerA, dimerA_ne_dimerA hk', (dimerA_ne_dimerB' k k').symm]
      rw [hmap, hsum_ind_unique k]
    omega
  have hdeg_B : ∀ k : Fin M, edgeDeg simHam.edges (dimerB G.N M k) = 2 := by
    intro k
    rw [hsim_edges, edgeDeg_append]
    have h1 : edgeDeg ((List.finRange M).map fun k' =>
        ⟨dimerA G.N M k', dimerB G.N M k', dimerA_ne_dimerB G.N M k', Δ * (1 / 2)⟩) (dimerB G.N M k) = 1 := by
      unfold edgeDeg; rw [List.filter_map, List.length_map]
      rw [filter_len_eq_sum_ite _ _ k (fun k' => by
        simp only [Function.comp_apply]; apply decide_eq_decide.mpr
        constructor
        · rintro (h | h)
          · exact absurd h (dimerA_ne_dimerB' k' k)
          · by_contra hne; exact dimerB_ne_dimerB hne h
        · rintro rfl; exact Or.inr rfl), hsum_ind_unique k]
    have h2 : edgeDeg ((List.finRange M).flatMap fun k' =>
        [ ⟨origEmb G.N (2 * M) G.ham.edges[k'.val].u, dimerA G.N M k', origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * G.ham.edges[k'.val].w⟩,
          ⟨origEmb G.N (2 * M) G.ham.edges[k'.val].v, dimerB G.N M k', origEmb_ne_dimerB _ _ _ _, Real.sqrt Δ * 1⟩ ])
        (dimerB G.N M k) = 1 := by
      unfold edgeDeg; rw [List.filter_flatMap, List.length_flatMap]
      have hmap : ((List.finRange M).map fun k' =>
          (([ ⟨origEmb G.N (2 * M) G.ham.edges[k'.val].u, dimerA G.N M k', origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * G.ham.edges[k'.val].w⟩,
              ⟨origEmb G.N (2 * M) G.ham.edges[k'.val].v, dimerB G.N M k', origEmb_ne_dimerB _ _ _ _, Real.sqrt Δ * 1⟩ ] :
            List (SignedHeisEdge (G.N + 2 * M))).filter
            fun e => decide (e.u = dimerB G.N M k ∨ e.v = dimerB G.N M k)).length) =
          (List.finRange M).map fun k' => if k' = k then 1 else 0 := by
        apply List.map_congr_left; intro k' _
        by_cases hk' : k' = k
        · subst hk'; simp [origEmb_ne_dimerB, dimerA_ne_dimerB' k' k']
        · simp [hk', origEmb_ne_dimerB, dimerA_ne_dimerB' k' k, dimerB_ne_dimerB hk']
      rw [hmap, hsum_ind_unique k]
    omega
  have hdeg_orig : ∀ u : Fin G.N, edgeDeg simHam.edges (origEmb G.N (2 * M) u) = edgeDeg G.ham.edges u := by
    intro u
    rw [hsim_edges, edgeDeg_append]
    have h1 : edgeDeg ((List.finRange M).map fun k' =>
        ⟨dimerA G.N M k', dimerB G.N M k', dimerA_ne_dimerB G.N M k', Δ * (1 / 2)⟩) (origEmb G.N (2 * M) u) = 0 := by
      unfold edgeDeg; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he; rcases List.mem_map.mp he with ⟨k', _, rfl⟩
      simp [ (origEmb_ne_dimerA G.N M u k').symm, (origEmb_ne_dimerB G.N M u k').symm ]
    rw [h1, zero_add]
    unfold edgeDeg
    rw [List.filter_flatMap, List.length_flatMap]
    have hmap : ((List.finRange M).map fun k' =>
        (([ ⟨origEmb G.N (2 * M) G.ham.edges[k'.val].u, dimerA G.N M k', origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * G.ham.edges[k'.val].w⟩,
            ⟨origEmb G.N (2 * M) G.ham.edges[k'.val].v, dimerB G.N M k', origEmb_ne_dimerB _ _ _ _, Real.sqrt Δ * 1⟩ ] :
          List (SignedHeisEdge (G.N + 2 * M))).filter
          fun e => decide (e.u = origEmb G.N (2 * M) u ∨ e.v = origEmb G.N (2 * M) u)).length) =
        (List.finRange M).map fun k' => if G.ham.edges[k'.val].u = u ∨ G.ham.edges[k'.val].v = u then 1 else 0 := by
      apply List.map_congr_left; intro k' _
      have hne1 : dimerA G.N M k' ≠ origEmb G.N (2 * M) u := (origEmb_ne_dimerA _ _ _ _).symm
      have hne2 : dimerB G.N M k' ≠ origEmb G.N (2 * M) u := (origEmb_ne_dimerB _ _ _ _).symm
      have heq_u : (origEmb G.N (2 * M) G.ham.edges[k'.val].u = origEmb G.N (2 * M) u) ↔ G.ham.edges[k'.val].u = u :=
        ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this), fun h => by rw [h]⟩
      have heq_v : (origEmb G.N (2 * M) G.ham.edges[k'.val].v = origEmb G.N (2 * M) u) ↔ G.ham.edges[k'.val].v = u :=
        ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this), fun h => by rw [h]⟩
      have huv_ne := G.ham.edges[k'.val].hne
      by_cases hu : G.ham.edges[k'.val].u = u
      · have hv : G.ham.edges[k'.val].v ≠ u := fun h => huv_ne (hu.trans h.symm)
        simp [hu, hv, heq_u, heq_v, hne1, hne2]
      · by_cases hv : G.ham.edges[k'.val].v = u
        · simp [hu, hv, heq_u, heq_v, hne1, hne2]
        · simp [hu, hv, heq_u, heq_v, hne1, hne2]
    rw [hmap]
    have hsum_eq : ∀ (l : List (SignedHeisEdge G.N)),
        ((List.finRange l.length).map fun k => if l[k.val].u = u ∨ l[k.val].v = u then 1 else 0).sum =
        (l.filter fun e => decide (e.u = u ∨ e.v = u)).length := by
      intro l
      have h1 : (List.finRange l.length).map (fun k => if l[k.val].u = u ∨ l[k.val].v = u then 1 else 0) =
          l.map (fun e => if e.u = u ∨ e.v = u then 1 else 0) := by
        apply List.ext_getElem (by simp)
        intro i hi _; simp
      rw [h1]
      clear h1
      induction l with
      | nil => simp
      | cons e tl ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          by_cases h : e.u = u ∨ e.v = u <;> simp [h, ih] <;> omega
    exact hsum_eq G.ham.edges
  have hnonhub_deg2 : ∀ x : Fin (G.N + 2 * M), isHub' x = false → edgeDeg simHam.edges x = 2 := by
    intro x hx
    have hge : G.N ≤ x.val := by simp [isHub'] at hx; omega
    by_cases hev : (x.val - G.N) % 2 = 0
    · have hxA : x = dimerA G.N M ⟨(x.val - G.N) / 2, by omega⟩ := Fin.ext (by simp [dimerA]; omega)
      rw [hxA]; exact hdeg_A _
    · have hxB : x = dimerB G.N M ⟨(x.val - G.N) / 2, by omega⟩ := Fin.ext (by simp [dimerB]; omega)
      rw [hxB]; exact hdeg_B _
  let G' : StarSplitGraph ((2 * R + 5) * R) ((2 * R + 1) ^ 2) := {
    base := base'
    isHub := isHub'
    hub_no_adj := by
      intro e he ⟨hu, hv⟩
      rcases hmem_sim e he with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
      simp [isHub', dimerA, dimerB] at hu hv <;> omega
    nonhub_deg := by
      intro x hx; rw [hnonhub_deg2 x hx]; omega
    hub_deg := by
      intro q hq
      have hq_lt : q.val < G.N := by simpa [isHub'] using hq
      have hq_eq : q = origEmb G.N (2 * M) ⟨q.val, hq_lt⟩ := Fin.ext (by simp [origEmb_val])
      rw [hq_eq, hdeg_orig]
      exact gridSignedHeis_deg_le G ⟨q.val, hq_lt⟩
    hub_nbr_deg := by
      intro e he
      constructor <;> intro h
      · have hv_nh : isHub' e.v = false := by
          rcases hmem_sim e he with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
          simp [isHub', dimerA, dimerB] at h ⊢ <;> omega
        rw [hnonhub_deg2 e.v hv_nh]
      · have hu_nh : isHub' e.u = false := by
          rcases hmem_sim e he with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
          simp [isHub', dimerA, dimerB] at h ⊢ <;> omega
        rw [hnonhub_deg2 e.u hu_nh]
    hub_nbr_unique := by
      intro e₁ he₁ e₂ he₂ w q₁ q₂ hq₁ hq₂ h1 h2
      have hq1_lt : q₁.val < G.N := by simpa [isHub'] using hq₁
      have hq2_lt : q₂.val < G.N := by simpa [isHub'] using hq₂
      rcases hmem_sim e₁ he₁ with ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
      rcases hmem_sim e₂ he₂ with ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩
      · rcases h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp [dimerA, dimerB] at hq1_lt <;> omega
      · rcases h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp [dimerA, dimerB] at hq1_lt <;> omega
      · rcases h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp [dimerA, dimerB] at hq1_lt <;> omega
      · rcases h2 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp [dimerA, dimerB] at hq2_lt <;> omega
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨h1a, h1b⟩
        · rcases h2 with ⟨rfl, h2w⟩ | ⟨h2a, h2b⟩
          · have hk : k₁ = k₂ := Fin.ext (by have := congrArg Fin.val h2w; simp [dimerA] at this; omega)
            subst hk; rfl
          · exfalso; have := congrArg Fin.val h2b; simp [dimerA] at this; omega
        · exfalso; have := congrArg Fin.val h1b; simp [dimerA] at this; omega
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨h1a, h1b⟩
        · rcases h2 with ⟨rfl, h2w⟩ | ⟨h2a, h2b⟩
          · exfalso; have := congrArg Fin.val h2w; simp [dimerA, dimerB] at this; omega
          · exfalso; have := congrArg Fin.val h2b; simp [dimerB] at this; omega
        · exfalso; have := congrArg Fin.val h1b; simp [dimerA] at this; omega
      · rcases h2 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp [dimerA, dimerB] at hq2_lt <;> omega
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨h1a, h1b⟩
        · rcases h2 with ⟨rfl, h2w⟩ | ⟨h2a, h2b⟩
          · exfalso; have := congrArg Fin.val h2w; simp [dimerA, dimerB] at this; omega
          · exfalso; have := congrArg Fin.val h2b; simp [dimerA] at this; omega
        · exfalso; have := congrArg Fin.val h1b; simp [dimerB] at this; omega
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨h1a, h1b⟩
        · rcases h2 with ⟨rfl, h2w⟩ | ⟨h2a, h2b⟩
          · have hk : k₁ = k₂ := Fin.ext (by have := congrArg Fin.val h2w; simp [dimerB] at this; omega)
            subst hk; rfl
          · exfalso; have := congrArg Fin.val h2b; simp [dimerB] at this; omega
        · exfalso; have := congrArg Fin.val h1b; simp [dimerB] at this; omega
    no_hub_triangle := by
      intro e₁ he₁ e₂ he₂ e₃ he₃ q w₁ w₂ hq hne h1 h2 h3
      have hq_lt : q.val < G.N := by simpa [isHub'] using hq
      -- Only `dimerH0` edges connect two non-hubs, i.e., `dimerA k` and `dimerB k`.
      -- If `dimerA k` and `dimerB k` were both adjacent to `q`, then `u_k = v_k`, impossible!
      have he1_cases : (∃ k₁ : Fin M, q = origEmb G.N (2 * M) G.ham.edges[k₁.val].u ∧ w₁ = dimerA G.N M k₁) ∨
          (∃ k₁ : Fin M, q = origEmb G.N (2 * M) G.ham.edges[k₁.val].v ∧ w₁ = dimerB G.N M k₁) := by
        rcases hmem_sim e₁ he₁ with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rcases h1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp [dimerA, dimerB] at hq_lt <;> omega
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inl ⟨k, rfl, rfl⟩
          · simp [dimerA] at hq_lt
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inr ⟨k, rfl, rfl⟩
          · simp [dimerB] at hq_lt; omega
      have he2_cases : (∃ k₂ : Fin M, q = origEmb G.N (2 * M) G.ham.edges[k₂.val].u ∧ w₂ = dimerA G.N M k₂) ∨
          (∃ k₂ : Fin M, q = origEmb G.N (2 * M) G.ham.edges[k₂.val].v ∧ w₂ = dimerB G.N M k₂) := by
        rcases hmem_sim e₂ he₂ with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rcases h2 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp [dimerA, dimerB] at hq_lt <;> omega
        · rcases h2 with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inl ⟨k, rfl, rfl⟩
          · simp [dimerA] at hq_lt
        · rcases h2 with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inr ⟨k, rfl, rfl⟩
          · simp [dimerB] at hq_lt; omega
      have hw1_ge : G.N ≤ w₁.val := by rcases he1_cases with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩ <;> simp [dimerA, dimerB] <;> omega
      have hw2_ge : G.N ≤ w₂.val := by rcases he2_cases with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩ <;> simp [dimerA, dimerB] <;> omega
      rcases hmem_sim e₃ he₃ with ⟨k₃, rfl⟩ | ⟨k₃, rfl⟩ | ⟨k₃, rfl⟩
      · rcases h3 with ⟨hw1_eq, hw2_eq⟩ | ⟨hw2_eq, hw1_eq⟩
        · rcases he1_cases with ⟨k₁, hq1, rfl⟩ | ⟨k₁, hq1, rfl⟩ <;>
          rcases he2_cases with ⟨k₂, hq2, rfl⟩ | ⟨k₂, hq2, rfl⟩
          · have := congrArg Fin.val hw2_eq; simp [dimerA, dimerB] at this; omega
          · have hk1 : k₁ = k₃ := Fin.ext (by have := congrArg Fin.val hw1_eq; simp [dimerA] at this; omega)
            have hk2 : k₂ = k₃ := Fin.ext (by have := congrArg Fin.val hw2_eq; simp [dimerB] at this; omega)
            rw [hk1] at hq1; rw [hk2] at hq2
            have huv : G.ham.edges[k₃.val].u = G.ham.edges[k₃.val].v :=
              Fin.ext (by have := congrArg Fin.val (hq1.symm.trans hq2); simpa [origEmb_val] using this)
            exact G.ham.edges[k₃.val].hne huv
          · have := congrArg Fin.val hw1_eq; simp [dimerA, dimerB] at this; omega
          · have := congrArg Fin.val hw1_eq; simp [dimerA, dimerB] at this; omega
        · rcases he1_cases with ⟨k₁, hq1, rfl⟩ | ⟨k₁, hq1, rfl⟩ <;>
          rcases he2_cases with ⟨k₂, hq2, rfl⟩ | ⟨k₂, hq2, rfl⟩
          · have := congrArg Fin.val hw1_eq; simp [dimerA, dimerB] at this; omega
          · have := congrArg Fin.val hw1_eq; simp [dimerA, dimerB] at this; omega
          · have hk1 : k₁ = k₃ := Fin.ext (by have := congrArg Fin.val hw1_eq; simp [dimerB] at this; omega)
            have hk2 : k₂ = k₃ := Fin.ext (by have := congrArg Fin.val hw2_eq; simp [dimerA] at this; omega)
            rw [hk1] at hq1; rw [hk2] at hq2
            have huv : G.ham.edges[k₃.val].v = G.ham.edges[k₃.val].u :=
              Fin.ext (by have := congrArg Fin.val (hq1.symm.trans hq2); simpa [origEmb_val] using this)
            exact G.ham.edges[k₃.val].hne huv.symm
          · have := congrArg Fin.val hw2_eq; simp [dimerA, dimerB] at this; omega
      · rcases h3 with ⟨h3a, _⟩ | ⟨h3a, _⟩
        · have := congrArg Fin.val h3a; simp [origEmb_val] at this; have := G.ham.edges[k₃.val].u.isLt; omega
        · have := congrArg Fin.val h3a; simp [origEmb_val] at this; have := G.ham.edges[k₃.val].u.isLt; omega
      · rcases h3 with ⟨h3a, _⟩ | ⟨h3a, _⟩
        · have := congrArg Fin.val h3a; simp [origEmb_val] at this; have := G.ham.edges[k₃.val].v.isLt; omega
        · have := congrArg Fin.val h3a; simp [origEmb_val] at this; have := G.ham.edges[k₃.val].v.isLt; omega
  }
  -- Polynomial `totNorm` bound & BDL simulation error
  obtain ⟨B, hB_def⟩ : ∃ x : ℝ, x = G.ham.totNorm + (M : ℝ) + 1 / ε + ε + 1 := ⟨_, rfl⟩
  have hG0 := G.ham.totNorm_nonneg
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hinv0 : (0 : ℝ) < 1 / ε := by positivity
  have hB1 : 1 ≤ B := by linarith only [hB_def, hG0, hM0, hinv0, hε]
  have hB2_ge1 : 1 ≤ B ^ 2 := one_le_pow₀ hB1
  have hB_le_B2 : B ≤ B ^ 2 := by nlinarith only [hB1]
  have hsum_w : (∑ k : Fin M, 3 * |G.ham.edges[k.val].w|) = (G.ham.edges.map fun e => 3 * |e.w|).sum := by
    rw [← List.sum_ofFn]; congr 1
    apply List.ext_getElem (by simp [M])
    intro i hi _; simp
  have hsum_w_le : (∑ k : Fin M, 3 * |G.ham.edges[k.val].w|) ≤ G.ham.totNorm := by
    rw [hsum_w]; unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm; linarith only [abs_nonneg G.ham.const]
  have hvm_le : (parallelDimerVmHam gs).totNorm ≤ 5 * B ^ 2 := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVmHam
    simp only [abs_zero, zero_add]
    rw [List.map_flatMap, list_sum_flatMap]
    have hmap : ((List.finRange M).map fun k => ((gs k).vmEdges k).map (fun e => 3 * |e.w|) |>.sum) =
        List.ofFn fun k : Fin M => 3 * |G.ham.edges[k.val].w| + 3 := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp [gs, DimerGadget.vmEdges]
    change ((List.finRange M).map fun k => ((gs k).vmEdges k).map (fun e => 3 * |e.w|) |>.sum).sum ≤ 5 * B ^ 2
    rw [hmap, List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : (∑ k : Fin M, 3 * |G.ham.edges[k.val].w|) + (M : ℝ) * 3 ≤ 3 * B := by
      linarith only [hsum_w_le, hB_def, hG0, hM0, hinv0, hε]
    nlinarith only [h1, hB_le_B2]
  have hve_le : (parallelDimerVeHam H_keep gs).totNorm ≤ 5 * B ^ 2 := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm
    rw [hve_nil]; simp only [List.map_nil, List.sum_nil, add_zero]
    dsimp only [parallelDimerVeHam, H_keep]
    have hss : ∀ k : Fin M, (gs k).selfShift = (3 / 2 : ℝ) * (G.ham.edges[k.val].w ^ 2 + 1) := by
      intro k; simp [gs, DimerGadget.selfShift]
    have hsum_ss : ∑ k : Fin M, (gs k).selfShift =
        (3 / 2 : ℝ) * ((∑ k : Fin M, G.ham.edges[k.val].w ^ 2) + (M : ℝ)) := by
      simp_rw [hss, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hsq_le : ∑ k : Fin M, G.ham.edges[k.val].w ^ 2 ≤ G.ham.totNorm ^ 2 := by
      have h1 : ∑ k : Fin M, G.ham.edges[k.val].w ^ 2 = ∑ k : Fin M, (|G.ham.edges[k.val].w|) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => (sq_abs _).symm
      rw [h1]
      have h2 := sum_sq_le_sq_sum_nn Finset.univ (fun k : Fin M => |G.ham.edges[k.val].w|) (fun k _ => abs_nonneg _)
      have h3 : (∑ k : Fin M, |G.ham.edges[k.val].w|) ≤ G.ham.totNorm := by
        have h3' : 3 * (∑ k : Fin M, |G.ham.edges[k.val].w|) = ∑ k : Fin M, 3 * |G.ham.edges[k.val].w| := by
          rw [Finset.mul_sum]
        have hnn : 0 ≤ ∑ k : Fin M, |G.ham.edges[k.val].w| := Finset.sum_nonneg fun k _ => abs_nonneg _
        linarith only [h3', hsum_w_le, hnn]
      have h4 : (∑ k : Fin M, |G.ham.edges[k.val].w|) ^ 2 ≤ G.ham.totNorm ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => abs_nonneg _) h3 2
      exact le_trans h2 h4
    have htri : |G.ham.const + ∑ k : Fin M, (gs k).selfShift| ≤
        |G.ham.const| + |∑ k : Fin M, (gs k).selfShift| := abs_add_le _ _
    have hss_nn : 0 ≤ ∑ k : Fin M, (gs k).selfShift := by
      rw [hsum_ss]; positivity
    have hconst_le : |G.ham.const| ≤ G.ham.totNorm := by
      unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm
      have hnn : 0 ≤ (G.ham.edges.map fun e => 3 * |e.w|).sum :=
        List.sum_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨e, _, rfl⟩; positivity
      linarith only [hnn]
    rw [abs_of_nonneg hss_nn] at htri
    have hG_le_B : G.ham.totNorm ≤ B := by linarith only [hB_def, hM0, hinv0, hε]
    have hG2_le_B2 : G.ham.totNorm ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hG0 hG_le_B 2
    have hM_le_B : (M : ℝ) ≤ B := by linarith only [hB_def, hG0, hinv0, hε]
    rw [hsum_ss] at htri ⊢
    calc |G.ham.const + (3 / 2 : ℝ) * ((∑ k : Fin M, G.ham.edges[k.val].w ^ 2) + (M : ℝ))|
        ≤ |G.ham.const| + (3 / 2 : ℝ) * ((∑ k : Fin M, G.ham.edges[k.val].w ^ 2) + (M : ℝ)) := htri
      _ ≤ B + (3 / 2 : ℝ) * (B ^ 2 + B) := by linarith only [hconst_le, hG_le_B, hsq_le, hG2_le_B2, hM_le_B]
      _ ≤ 5 * B ^ 2 := by linarith only [hB_le_B2, hB2_ge1]
  have htgt_eq : (parallelDimerTargetHam H_keep gs).edges = G.ham.edges := by
    dsimp only [parallelDimerTargetHam, H_keep, gs, DimerGadget.targetEdges]
    simp only [List.nil_append, mul_one]
    have hfl : ∀ l : List (Fin M), (l.flatMap fun k => [G.ham.edges[k.val]]) = l.map fun k => G.ham.edges[k.val] := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]
    rw [hfl]
    apply List.ext_getElem (by simp [M])
    intro i hi _; simp
  have htgt_ham_eq : parallelDimerTargetHam H_keep gs = G.ham := by
    rcases G with ⟨N0, pos0, pinj0, ⟨c0, e0⟩, nd0, lt0, nz0, rad0⟩
    dsimp only [parallelDimerTargetHam, H_keep] at htgt_eq ⊢
    congr 1
  have htgt_le : (parallelDimerTargetHam H_keep gs).totNorm ≤ 5 * B ^ 2 := by
    rw [htgt_ham_eq]
    have hG_le_B : G.ham.totNorm ≤ B := by linarith only [hB_def, hM0, hinv0, hε]
    nlinarith only [hG_le_B, hB_le_B2]
  have htot : simHam.totNorm ≤ (2 * 10 ^ 13 : ℝ) * B ^ 16 := by
    have hsim_le := parallelDimerSimHam_totNorm_le H_keep gs hε hB1 (by norm_num : (1 : ℝ) ≤ 5)
      (by linarith only [hB_def, hG0, hinv0, hε])
      (by linarith only [hB_def, hG0, hM0, hε])
      (by linarith only [hB_def, hG0, hM0, hinv0]) hvm_le hve_le htgt_le
    rw [← hΔ_def] at hsim_le
    have hcoef : (2 * 10 ^ 8 : ℝ) * (5 : ℝ) ^ 7 ≤ (2 * 10 ^ 13 : ℝ) := by norm_num
    have hB16_nn : 0 ≤ B ^ 16 := by positivity
    exact le_trans hsim_le (mul_le_mul_of_nonneg_right hcoef hB16_nn)
  have herr : |groundEnergy simHam.toMatrix - groundEnergy G.ham.toMatrix| ≤ ε := by
    have hbdl := parallel_dimer_bdl_simulation H_keep gs hε
    dsimp only at hbdl
    rw [← hΔ_def, htgt_ham_eq] at hbdl
    exact hbdl
  refine ⟨G', rfl, hedges_len, ?_, herr⟩
  rw [← hB_def]; exact htot

set_option maxHeartbeats 1200000 in
/-- **Phase 2 step of `reduceDegToThree`**: 1 parallel `fork` round on a `StarSplitGraph R D`,
    pairing incident edges at every hub to halve hub degree `D ↦ (D + 1) / 2` while keeping
    non-hub degree `≤ 3`, radius `≤ 10 * R + 2`, linear blowup `N' ≤ N + |E|`, `|E'| ≤ 3 * |E|`,
    and polynomial `totNorm`! -/
theorem starSplit_fork_step {R D : ℕ} (G : StarSplitGraph R D) {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : StarSplitGraph (10 * R + 2) ((D + 1) / 2),
      G'.base.N ≤ G.base.N + G.base.ham.edges.length ∧
      G'.base.ham.edges.length ≤ 3 * G.base.ham.edges.length ∧
      G'.base.ham.totNorm ≤ (3 * 10 ^ 17 : ℝ) *
        (G.base.ham.totNorm + (G.base.ham.edges.length : ℝ) + 1 / ε + ε + 1) ^ 16 ∧
      |groundEnergy G'.base.ham.toMatrix - groundEnergy G.base.ham.toMatrix| ≤ ε := by
  let N := G.base.N
  let es := G.base.ham.edges
  let nonHubEdges := es.filter fun e => !G.isHub e.u && !G.isHub e.v
  let hubInc : Fin N → List (SignedHeisEdge N) := fun q =>
    if G.isHub q then es.filter fun e => decide (e.u = q ∨ e.v = q) else []
  -- Every edge of `es` lies in either `nonHubEdges` or a UNIQUE `hubInc q`.
  have hpart_perm : (nonHubEdges ++ (List.finRange N).flatMap hubInc).Perm es := by
    have hnodup_es : es.Nodup :=
      List.Nodup.of_map (fun e : SignedHeisEdge N => (e.u, e.v)) G.base.edges_nodup
    have hnodup_lhs : (nonHubEdges ++ (List.finRange N).flatMap hubInc).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnodup_es.filter _, ?_, ?_⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun q _ => ?_, (List.nodup_finRange N).pairwise_of_forall_ne fun q₁ _ q₂ _ hne => ?_⟩
        · dsimp only [hubInc]; split_ifs
          · exact hnodup_es.filter _
          · exact List.nodup_nil
        · intro e he1 he2
          change e ∈ (if G.isHub q₁ = true then es.filter fun e => decide (e.u = q₁ ∨ e.v = q₁) else []) at he1
          change e ∈ (if G.isHub q₂ = true then es.filter fun e => decide (e.u = q₂ ∨ e.v = q₂) else []) at he2
          split_ifs at he1 with hq1
          · split_ifs at he2 with hq2
            · have h1 := List.mem_filter.mp he1
              have h2 := List.mem_filter.mp he2
              rcases of_decide_eq_true h1.2 with rfl | rfl <;>
              rcases of_decide_eq_true h2.2 with h | h
              · exact hne h
              · exact G.hub_no_adj e h1.1 ⟨hq1, h ▸ hq2⟩
              · exact G.hub_no_adj e h1.1 ⟨h ▸ hq2, hq1⟩
              · exact hne h
            · cases he2
          · cases he1
      · intro e₁ he₁ e₂ he₂ heq
        subst heq
        have h1 := List.mem_filter.mp he₁
        rcases List.mem_flatMap.mp he₂ with ⟨q, _, hq⟩
        dsimp only [hubInc] at hq
        split_ifs at hq with hqt
        · have h2 := List.mem_filter.mp hq
          rcases of_decide_eq_true h2.2 with rfl | rfl <;> simp [hqt] at h1
        · cases hq
    refine (List.perm_ext_iff_of_nodup hnodup_lhs hnodup_es).mpr fun e => ?_
    constructor
    · intro he
      rcases List.mem_append.mp he with h1 | h2
      · exact (List.mem_filter.mp h1).1
      · rcases List.mem_flatMap.mp h2 with ⟨q, _, hq⟩
        dsimp only [hubInc] at hq; split_ifs at hq
        · exact (List.mem_filter.mp hq).1
        · cases hq
    · intro he
      by_cases hu : G.isHub e.u = true
      · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e.u, List.mem_finRange _, ?_⟩)
        dsimp only [hubInc]; simp [hu, he]
      · by_cases hv : G.isHub e.v = true
        · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e.v, List.mem_finRange _, ?_⟩)
          dsimp only [hubInc]; simp [hv, he]
        · refine List.mem_append_left _ (List.mem_filter.mpr ⟨he, ?_⟩)
          simp [Bool.eq_false_iff.mpr hu, Bool.eq_false_iff.mpr hv]
  let hubPairs : List (Fin N × SignedHeisEdge N × SignedHeisEdge N) :=
    (List.finRange N).flatMap fun q => (pairUp (hubInc q)).1.map fun p => (q, p.1, p.2)
  let keepEdges : List (SignedHeisEdge N) :=
    nonHubEdges ++ (List.finRange N).flatMap fun q => (pairUp (hubInc q)).2
  -- Key permutation: `keepEdges ++ hubPairs.flatMap (fun t => [t.2.1, t.2.2]) ~ es`!
  have hsplit_perm : (keepEdges ++ hubPairs.flatMap fun t => [t.2.1, t.2.2]).Perm es := by
    have hflat : ∀ l : List (Fin N),
        ((l.flatMap fun q => (pairUp (hubInc q)).2) ++
         (l.flatMap fun q => ((pairUp (hubInc q)).1.map fun p => (q, p.1, p.2))).flatMap fun t => [t.2.1, t.2.2]).Perm
        (l.flatMap hubInc) := by
      intro l; induction l with
      | nil => simp
      | cons q tl ih =>
          simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_map]
          have h1 : (((pairUp (hubInc q)).2 ++ tl.flatMap fun q => (pairUp (hubInc q)).2) ++
              (((pairUp (hubInc q)).1.flatMap fun p => [p.1, p.2]) ++
                (tl.flatMap fun q => (pairUp (hubInc q)).1.map fun p => (q, p.1, p.2)).flatMap fun t => [t.2.1, t.2.2])).Perm
              (((pairUp (hubInc q)).2 ++ (pairUp (hubInc q)).1.flatMap fun p => [p.1, p.2]) ++
               ((tl.flatMap fun q => (pairUp (hubInc q)).2) ++
                (tl.flatMap fun q => (pairUp (hubInc q)).1.map fun p => (q, p.1, p.2)).flatMap fun t => [t.2.1, t.2.2])) := by
            have ha := List.perm_append_comm (l₁ := tl.flatMap fun q => (pairUp (hubInc q)).2)
              (l₂ := (pairUp (hubInc q)).1.flatMap fun p => [p.1, p.2])
            simpa only [List.append_assoc] using
              (ha.append_right ((tl.flatMap fun q => (pairUp (hubInc q)).1.map fun p => (q, p.1, p.2)).flatMap fun t => [t.2.1, t.2.2])).append_left (pairUp (hubInc q)).2
          exact h1.trans ((pairUp_spec (hubInc q)).2.2.append ih)
    have hassoc : keepEdges ++ hubPairs.flatMap (fun t => [t.2.1, t.2.2]) =
        nonHubEdges ++ ((List.finRange N).flatMap (fun q => (pairUp (hubInc q)).2) ++
            hubPairs.flatMap (fun t => [t.2.1, t.2.2])) := by
      simp [keepEdges, List.append_assoc]
    rw [hassoc]
    exact ((hflat (List.finRange N)).append_left nonHubEdges).trans hpart_perm
  let M := hubPairs.length
  have hlen_split : keepEdges.length + 2 * M = es.length := by
    have h := hsplit_perm.length_eq
    rw [List.length_append, List.length_flatMap] at h
    have h2 : (hubPairs.map fun t => ([t.2.1, t.2.2] : List (SignedHeisEdge N)).length).sum = 2 * M := by
      have hm : (hubPairs.map fun t => ([t.2.1, t.2.2] : List (SignedHeisEdge N)).length) = List.replicate M 2 := by
        apply List.ext_getElem (by simp [M])
        intro i hi _; simp
      rw [hm, List.sum_replicate, smul_eq_mul]; omega
    omega
  have hnodup_split : (keepEdges ++ hubPairs.flatMap fun t => [t.2.1, t.2.2]).Nodup :=
    hsplit_perm.nodup_iff.mpr (List.Nodup.of_map (fun e : SignedHeisEdge N => (e.u, e.v)) G.base.edges_nodup)
  -- Helper extracting canonical ordered `(q, i₀, lam₀, i₁, lam₁)` for each pair `k : Fin M`.
  have hpair_props : ∀ k : Fin M,
      let t := hubPairs[k.val]
      G.isHub t.1 = true ∧ t.2.1 ∈ es ∧ t.2.2 ∈ es ∧
      (t.2.1.u = t.1 ∨ t.2.1.v = t.1) ∧ (t.2.2.u = t.1 ∨ t.2.2.v = t.1) ∧
      nbrOf t.1 t.2.1 ≠ nbrOf t.1 t.2.2 := by
    intro k
    have hmem : hubPairs[k.val] ∈ hubPairs := List.getElem_mem k.isLt
    rcases List.mem_flatMap.mp hmem with ⟨q, _, hq⟩
    rcases List.mem_map.mp hq with ⟨⟨e₁, e₂⟩, hp, ht_eq⟩
    dsimp only at ht_eq
    have hhq : e₁ ∈ hubInc q ∧ e₂ ∈ hubInc q := by
      have hperm_q := (pairUp_spec (hubInc q)).2.2
      have hmem1 : e₁ ∈ (pairUp (hubInc q)).2 ++ (pairUp (hubInc q)).1.flatMap fun p => [p.1, p.2] :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨(e₁, e₂), hp, by simp⟩)
      have hmem2 : e₂ ∈ (pairUp (hubInc q)).2 ++ (pairUp (hubInc q)).1.flatMap fun p => [p.1, p.2] :=
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨(e₁, e₂), hp, by simp⟩)
      exact ⟨hperm_q.subset hmem1, hperm_q.subset hmem2⟩
    have hq_hub : G.isHub q = true := by
      by_contra h; dsimp only [hubInc] at hhq; simp [Bool.eq_false_iff.mpr h] at hhq
    have he1_f : e₁ ∈ es ∧ (e₁.u = q ∨ e₁.v = q) := by
      dsimp only [hubInc] at hhq; simp only [hq_hub, ↓reduceIte, List.mem_filter, decide_eq_true_eq] at hhq
      exact hhq.1
    have he2_f : e₂ ∈ es ∧ (e₂.u = q ∨ e₂.v = q) := by
      dsimp only [hubInc] at hhq; simp only [hq_hub, ↓reduceIte, List.mem_filter, decide_eq_true_eq] at hhq
      exact hhq.2
    -- `e₁ ≠ e₂` from `hnodup_split`!
    have hpair_nd : (hubPairs.flatMap fun t => [t.2.1, t.2.2]).Nodup :=
      (List.nodup_append.mp hnodup_split).2.1
    have he12_ne : e₁ ≠ e₂ := by
      have hsub := List.nodup_flatMap.mp hpair_nd
      have hnd2 := hsub.1 hubPairs[k.val] hmem
      rw [← ht_eq] at hnd2
      simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnd2
      exact hnd2.1
    have hnbr_ne : nbrOf q e₁ ≠ nbrOf q e₂ := by
      intro hsame
      have hpair := nbrOf_pair_eq (G.base.edges_lt e₁ he1_f.1) (G.base.edges_lt e₂ he2_f.1) he1_f.2 he2_f.2 hsame
      have hnd_uv := G.base.edges_nodup
      -- `e₁, e₂ ∈ es` with same `(u, v)` and `es` has `Nodup` on `(u, v)` implies `e₁ = e₂`!
      obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem he1_f.1
      obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem he2_f.1
      have hidx := List.nodup_iff_injective_getElem.mp hnd_uv
        (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩) (by simpa [List.getElem_map] using hpair)
      have hi12 : i₁ = i₂ := congrArg Fin.val hidx
      exact he12_ne (by subst hi12; rfl)
    rw [← ht_eq]; exact ⟨hq_hub, he1_f.1, he2_f.1, he1_f.2, he2_f.2, hnbr_ne⟩
  let qOf : Fin M → Fin N := fun k => hubPairs[k.val].1
  let i0Of : Fin M → Fin N := fun k =>
    let w1 := nbrOf (qOf k) hubPairs[k.val].2.1
    let w2 := nbrOf (qOf k) hubPairs[k.val].2.2
    if w1.val < w2.val then w1 else w2
  let i1Of : Fin M → Fin N := fun k =>
    let w1 := nbrOf (qOf k) hubPairs[k.val].2.1
    let w2 := nbrOf (qOf k) hubPairs[k.val].2.2
    if w1.val < w2.val then w2 else w1
  let lam0Of : Fin M → ℝ := fun k =>
    let w1 := nbrOf (qOf k) hubPairs[k.val].2.1
    let w2 := nbrOf (qOf k) hubPairs[k.val].2.2
    if w1.val < w2.val then hubPairs[k.val].2.1.w else hubPairs[k.val].2.2.w
  let lam1Of : Fin M → ℝ := fun k =>
    let w1 := nbrOf (qOf k) hubPairs[k.val].2.1
    let w2 := nbrOf (qOf k) hubPairs[k.val].2.2
    if w1.val < w2.val then hubPairs[k.val].2.2.w else hubPairs[k.val].2.1.w
  have hi0_lt_i1 : ∀ k : Fin M, (i0Of k).val < (i1Of k).val := by
    intro k
    have hne := (hpair_props k).2.2.2.2.2
    dsimp only [i0Of, i1Of]
    split_ifs with h
    · exact h
    · have : (nbrOf (qOf k) hubPairs[k.val].2.1).val ≠ (nbrOf (qOf k) hubPairs[k.val].2.2).val :=
        Fin.val_ne_of_ne hne
      omega
  have hi0_ne_q : ∀ k : Fin M, i0Of k ≠ qOf k := by
    intro k; have hp := hpair_props k
    dsimp only [i0Of]; split_ifs
    · exact nbrOf_ne hp.2.2.2.1
    · exact nbrOf_ne hp.2.2.2.2.1
  have hi1_ne_q : ∀ k : Fin M, i1Of k ≠ qOf k := by
    intro k; have hp := hpair_props k
    dsimp only [i1Of]; split_ifs
    · exact nbrOf_ne hp.2.2.2.2.1
    · exact nbrOf_ne hp.2.2.2.1
  have hi0_nonhub : ∀ k : Fin M, G.isHub (i0Of k) = false := by
    intro k; have hp := hpair_props k
    have hnh : ∀ e ∈ es, (e.u = qOf k ∨ e.v = qOf k) → G.isHub (nbrOf (qOf k) e) = false := by
      intro e he hinc; unfold nbrOf
      split_ifs with hu
      · rw [Bool.eq_false_iff]; intro hv; exact G.hub_no_adj e he ⟨hu ▸ hp.1, hv⟩
      · rcases hinc with h1 | h2
        · exact absurd h1 hu
        · rw [Bool.eq_false_iff]; intro hu'; exact G.hub_no_adj e he ⟨hu', h2 ▸ hp.1⟩
    dsimp only [i0Of]; split_ifs
    · exact hnh _ hp.2.1 hp.2.2.2.1
    · exact hnh _ hp.2.2.1 hp.2.2.2.2.1
  have hi1_nonhub : ∀ k : Fin M, G.isHub (i1Of k) = false := by
    intro k; have hp := hpair_props k
    have hnh : ∀ e ∈ es, (e.u = qOf k ∨ e.v = qOf k) → G.isHub (nbrOf (qOf k) e) = false := by
      intro e he hinc; unfold nbrOf
      split_ifs with hu
      · rw [Bool.eq_false_iff]; intro hv; exact G.hub_no_adj e he ⟨hu ▸ hp.1, hv⟩
      · rcases hinc with h1 | h2
        · exact absurd h1 hu
        · rw [Bool.eq_false_iff]; intro hu'; exact G.hub_no_adj e he ⟨hu', h2 ▸ hp.1⟩
    dsimp only [i1Of]; split_ifs
    · exact hnh _ hp.2.2.1 hp.2.2.2.2.1
    · exact hnh _ hp.2.1 hp.2.2.2.1
  have hlam_nz : ∀ k : Fin M, lam0Of k ≠ 0 ∧ lam1Of k ≠ 0 := by
    intro k; have hp := hpair_props k
    have h1 := G.base.edges_nonzero _ hp.2.1
    have h2 := G.base.edges_nonzero _ hp.2.2.1
    dsimp only [lam0Of, lam1Of]; split_ifs <;> exact ⟨by assumption, by assumption⟩
  -- Key uniqueness: all paired neighbors `{i0Of k, i1Of k}` across all `k : Fin M` are PAIRWISE DISJOINT!
  have hpair_edge_of_nbr : ∀ (k : Fin M) (w : Fin N),
      (w = i0Of k ∨ w = i1Of k) →
      ∃ e ∈ [hubPairs[k.val].2.1, hubPairs[k.val].2.2],
        e ∈ es ∧ ((e.u = qOf k ∧ e.v = w) ∨ (e.u = w ∧ e.v = qOf k)) := by
    intro k w hw
    have hp := hpair_props k
    have hmk : ∀ e ∈ es, (e.u = qOf k ∨ e.v = qOf k) →
        (e.u = qOf k ∧ e.v = nbrOf (qOf k) e) ∨ (e.u = nbrOf (qOf k) e ∧ e.v = qOf k) := by
      intro e _ hinc; unfold nbrOf; split_ifs with hu
      · exact Or.inl ⟨hu, rfl⟩
      · rcases hinc with h1 | h2
        · exact absurd h1 hu
        · exact Or.inr ⟨rfl, h2⟩
    have hw' : w = nbrOf (qOf k) hubPairs[k.val].2.1 ∨ w = nbrOf (qOf k) hubPairs[k.val].2.2 := by
      dsimp only [i0Of, i1Of] at hw; split_ifs at hw <;> tauto
    rcases hw' with rfl | rfl
    · exact ⟨hubPairs[k.val].2.1, by simp, hp.2.1, hmk _ hp.2.1 hp.2.2.2.1⟩
    · exact ⟨hubPairs[k.val].2.2, by simp, hp.2.2.1, hmk _ hp.2.2.1 hp.2.2.2.2.1⟩
  have hpaired_disjoint : ∀ k₁ k₂ : Fin M, k₁ ≠ k₂ →
      i0Of k₁ ≠ i0Of k₂ ∧ i0Of k₁ ≠ i1Of k₂ ∧ i1Of k₁ ≠ i0Of k₂ ∧ i1Of k₁ ≠ i1Of k₂ := by
    have hdisj_one : ∀ k₁ k₂ : Fin M, k₁ ≠ k₂ → ∀ w : Fin N,
        (w = i0Of k₁ ∨ w = i1Of k₁) → (w = i0Of k₂ ∨ w = i1Of k₂) → False := by
      intro k₁ k₂ hne w hw1 hw2
      obtain ⟨e₁, he1_in, he1_es, h1_end⟩ := hpair_edge_of_nbr k₁ w hw1
      obtain ⟨e₂, he2_in, he2_es, h2_end⟩ := hpair_edge_of_nbr k₂ w hw2
      have hq_eq : qOf k₁ = qOf k₂ :=
        G.hub_nbr_unique e₁ he1_es e₂ he2_es w (qOf k₁) (qOf k₂)
          (hpair_props k₁).1 (hpair_props k₂).1 h1_end h2_end
      have hpair_eq : (e₁.u, e₁.v) = (e₂.u, e₂.v) := by
        have hlt1 := G.base.edges_lt e₁ he1_es
        have hlt2 := G.base.edges_lt e₂ he2_es
        rw [← hq_eq] at h2_end
        rcases h1_end with ⟨h1u, h1v⟩ | ⟨h1u, h1v⟩ <;>
        rcases h2_end with ⟨h2u, h2v⟩ | ⟨h2u, h2v⟩
        · rw [h1u, h1v, h2u, h2v]
        · exfalso; have := congrArg Fin.val (h1u.trans h2v.symm); have := congrArg Fin.val (h1v.trans h2u.symm); omega
        · exfalso; have := congrArg Fin.val (h1u.trans h2v.symm); have := congrArg Fin.val (h1v.trans h2u.symm); omega
        · rw [h1u, h1v, h2u, h2v]
      have he12_eq : e₁ = e₂ := by
        obtain ⟨j₁, hj₁, rfl⟩ := List.getElem_of_mem he1_es
        obtain ⟨j₂, hj₂, rfl⟩ := List.getElem_of_mem he2_es
        have hidx := List.nodup_iff_injective_getElem.mp G.base.edges_nodup
          (a₁ := ⟨j₁, by simpa using hj₁⟩) (a₂ := ⟨j₂, by simpa using hj₂⟩) (by simpa [List.getElem_map] using hpair_eq)
        have hj : j₁ = j₂ := congrArg Fin.val hidx
        subst hj; rfl
      subst he12_eq
      -- Contradicts `Nodup` of `hubPairs.flatMap (fun t => [t.2.1, t.2.2])`!
      have hnd_hp : (hubPairs.flatMap fun t => [t.2.1, t.2.2]).Nodup :=
        (List.nodup_append.mp hnodup_split).2.1
      have hflat_eq : (hubPairs.flatMap fun t => [t.2.1, t.2.2]) =
          (List.finRange M).flatMap fun k => [hubPairs[k.val].2.1, hubPairs[k.val].2.2] := by
        have hm : hubPairs = (List.finRange M).map fun k => hubPairs[k.val] := by
          apply List.ext_getElem (by simp [M]); intro i hi _; simp
        conv_lhs => rw [hm]
        rw [List.flatMap_map]
      rw [hflat_eq, List.nodup_flatMap] at hnd_hp
      have hdisj := hnd_hp.2
      have hpw := (List.pairwise_iff_getElem.mp hdisj)
      by_cases hlt : k₁.val < k₂.val
      · have hd := hpw k₁.val k₂.val (by simpa using k₁.isLt) (by simpa using k₂.isLt) hlt
        simp only [List.getElem_finRange] at hd
        exact hd he1_in he2_in
      · have hgt : k₂.val < k₁.val := by have := Fin.val_ne_of_ne hne; omega
        have hd := hpw k₂.val k₁.val (by simpa using k₂.isLt) (by simpa using k₁.isLt) hgt
        simp only [List.getElem_finRange] at hd
        exact hd he2_in he1_in
    intro k₁ k₂ hne
    exact ⟨fun h => hdisj_one k₁ k₂ hne (i0Of k₁) (Or.inl rfl) (Or.inl h),
           fun h => hdisj_one k₁ k₂ hne (i0Of k₁) (Or.inl rfl) (Or.inr h),
           fun h => hdisj_one k₁ k₂ hne (i1Of k₁) (Or.inr rfl) (Or.inl h),
           fun h => hdisj_one k₁ k₂ hne (i1Of k₁) (Or.inr rfl) (Or.inr h)⟩
  -- Also no paired neighbor `w ∈ {i0Of k, i1Of k}` is adjacent to ANY hub in `keepEdges`!
  have hpaired_no_keep_hub : ∀ (k : Fin M) (w : Fin N), (w = i0Of k ∨ w = i1Of k) →
      ∀ e ∈ keepEdges, ∀ q : Fin N, G.isHub q = true →
        ¬ ((e.u = q ∧ e.v = w) ∨ (e.u = w ∧ e.v = q)) := by
    intro k w hw e he_keep q hq hinc
    obtain ⟨e₁, he1_in, he1_es, h1_end⟩ := hpair_edge_of_nbr k w hw
    have he_es : e ∈ es := hsplit_perm.subset (List.mem_append_left _ he_keep)
    have hq_eq : q = qOf k := G.hub_nbr_unique e he_es e₁ he1_es w q (qOf k) hq (hpair_props k).1 hinc h1_end
    have hpair_eq : (e.u, e.v) = (e₁.u, e₁.v) := by
      have hlt1 := G.base.edges_lt e he_es
      have hlt2 := G.base.edges_lt e₁ he1_es
      rw [hq_eq] at hinc
      rcases hinc with ⟨h1u, h1v⟩ | ⟨h1u, h1v⟩ <;> rcases h1_end with ⟨h2u, h2v⟩ | ⟨h2u, h2v⟩
      · rw [h1u, h1v, h2u, h2v]
      · exfalso; have := congrArg Fin.val (h1u.trans h2v.symm); have := congrArg Fin.val (h1v.trans h2u.symm); omega
      · exfalso; have := congrArg Fin.val (h1u.trans h2v.symm); have := congrArg Fin.val (h1v.trans h2u.symm); omega
      · rw [h1u, h1v, h2u, h2v]
    have he_eq : e = e₁ := by
      obtain ⟨j₁, hj₁, rfl⟩ := List.getElem_of_mem he_es
      obtain ⟨j₂, hj₂, rfl⟩ := List.getElem_of_mem he1_es
      have hidx := List.nodup_iff_injective_getElem.mp G.base.edges_nodup
        (a₁ := ⟨j₁, by simpa using hj₁⟩) (a₂ := ⟨j₂, by simpa using hj₂⟩) (by simpa [List.getElem_map] using hpair_eq)
      have hj : j₁ = j₂ := congrArg Fin.val hidx
      subst hj; rfl
    subst he_eq
    have hdisj := (List.nodup_append.mp hnodup_split).2.2
    exact hdisj e he_keep e (List.mem_flatMap.mpr ⟨hubPairs[k.val], List.getElem_mem k.isLt, he1_in⟩) rfl
  -- Build the parallel fork gadgets!
  let H_keep : SignedHeisHam N := ⟨G.base.ham.const, keepEdges⟩
  let gs : Fin M → DimerGadget N := fun k =>
    DimerGadget.fork (i0Of k) (i1Of k) (qOf k)
      (Fin.ne_of_lt (hi0_lt_i1 k)) (hi0_ne_q k) (hi1_ne_q k)
      (lam0Of k) (lam1Of k) 1
  obtain ⟨Δ, hΔ_def⟩ : { x : ℝ // x = parallelDimerDelta H_keep gs ε } := ⟨_, rfl⟩
  have hΔ_pos : 0 < Δ := by rw [hΔ_def]; exact parallelDimerDelta_pos' H_keep gs hε
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
  let simHam := parallelDimerSimHam H_keep gs Δ
  -- Mod-5 injective grid positions with radius `≤ 10 * R + 2`!
  let pos' : Fin (N + 2 * M) → Point := fun x =>
    if h : x.val < N then
      (5 * (G.base.pos ⟨x.val, h⟩).1, 5 * (G.base.pos ⟨x.val, h⟩).2)
    else
      let idx := x.val - N
      let k : Fin M := ⟨idx / 2, by omega⟩
      if idx % 2 = 0 then
        (5 * (G.base.pos (i0Of k)).1 + 1, 5 * (G.base.pos (i0Of k)).2)
      else
        (5 * (G.base.pos (i0Of k)).1 + 2, 5 * (G.base.pos (i0Of k)).2)
  have hpos'_orig : ∀ u : Fin N, pos' (origEmb N (2 * M) u) = (5 * (G.base.pos u).1, 5 * (G.base.pos u).2) := by
    intro u; simp [pos', origEmb_val, u.isLt]
  have hpos'_A : ∀ k : Fin M, pos' (dimerA N M k) =
      (5 * (G.base.pos (i0Of k)).1 + 1, 5 * (G.base.pos (i0Of k)).2) := by
    intro k
    have h1 : ¬ (dimerA N M k).val < N := by simp [dimerA]
    have h2 : ((dimerA N M k).val - N) % 2 = 0 := by simp [dimerA]
    have h3 : ((dimerA N M k).val - N) / 2 = k.val := by simp [dimerA]
    simp only [pos', h1, ↓reduceDIte, h2, ↓reduceIte, h3]
  have hpos'_B : ∀ k : Fin M, pos' (dimerB N M k) =
      (5 * (G.base.pos (i0Of k)).1 + 2, 5 * (G.base.pos (i0Of k)).2) := by
    intro k
    have h1 : ¬ (dimerB N M k).val < N := by simp [dimerB]; omega
    have h2 : ((dimerB N M k).val - N) % 2 ≠ 0 := by simp [dimerB]; omega
    have h3 : ((dimerB N M k).val - N) / 2 = k.val := by simp [dimerB]; omega
    simp only [pos', h1, ↓reduceDIte, h2, ↓reduceIte, h3]
  have hpos'_inj : Function.Injective pos' := by
    have hclassify : ∀ x : Fin (N + 2 * M),
        (∃ u : Fin N, x = origEmb N (2 * M) u) ∨
        (∃ k : Fin M, x = dimerA N M k) ∨
        (∃ k : Fin M, x = dimerB N M k) := by
      intro x
      by_cases hx : x.val < N
      · exact Or.inl ⟨⟨x.val, hx⟩, Fin.ext (by simp [origEmb_val])⟩
      · by_cases hev : (x.val - N) % 2 = 0
        · exact Or.inr (Or.inl ⟨⟨(x.val - N) / 2, by omega⟩, Fin.ext (by simp [dimerA]; omega)⟩)
        · exact Or.inr (Or.inr ⟨⟨(x.val - N) / 2, by omega⟩, Fin.ext (by simp [dimerB]; omega)⟩)
    intro x y hxy
    rcases hclassify x with ⟨u₁, rfl⟩ | ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
    rcases hclassify y with ⟨u₂, rfl⟩ | ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩
    · rw [hpos'_orig, hpos'_orig] at hxy
      have h1 := congrArg Prod.fst hxy; have h2 := congrArg Prod.snd hxy; dsimp only at h1 h2
      have hu : u₁ = u₂ := G.base.pos_inj (Prod.ext (by omega) (by omega))
      rw [hu]
    · rw [hpos'_orig, hpos'_A] at hxy; have h1 := congrArg Prod.fst hxy; dsimp only at h1; omega
    · rw [hpos'_orig, hpos'_B] at hxy; have h1 := congrArg Prod.fst hxy; dsimp only at h1; omega
    · rw [hpos'_A, hpos'_orig] at hxy; have h1 := congrArg Prod.fst hxy; dsimp only at h1; omega
    · rw [hpos'_A, hpos'_A] at hxy
      have h1 := congrArg Prod.fst hxy; have h2 := congrArg Prod.snd hxy; dsimp only at h1 h2
      have hi : i0Of k₁ = i0Of k₂ := G.base.pos_inj (Prod.ext (by omega) (by omega))
      by_contra hne; exact (hpaired_disjoint k₁ k₂ (fun h => hne (by rw [h]))).1 hi
    · rw [hpos'_A, hpos'_B] at hxy; have h1 := congrArg Prod.fst hxy; dsimp only at h1; omega
    · rw [hpos'_B, hpos'_orig] at hxy; have h1 := congrArg Prod.fst hxy; dsimp only at h1; omega
    · rw [hpos'_B, hpos'_A] at hxy; have h1 := congrArg Prod.fst hxy; dsimp only at h1; omega
    · rw [hpos'_B, hpos'_B] at hxy
      have h1 := congrArg Prod.fst hxy; have h2 := congrArg Prod.snd hxy; dsimp only at h1 h2
      have hi : i0Of k₁ = i0Of k₂ := G.base.pos_inj (Prod.ext (by omega) (by omega))
      by_contra hne; exact (hpaired_disjoint k₁ k₂ (fun h => hne (by rw [h]))).1 hi
  -- Explicit edge list decomposition of `simHam.edges`
  let eH0 : List (SignedHeisEdge (N + 2 * M)) :=
    (List.finRange M).map fun k => ⟨dimerA N M k, dimerB N M k, dimerA_ne_dimerB N M k, Δ * (1 / 2)⟩
  let eVm : List (SignedHeisEdge (N + 2 * M)) :=
    (List.finRange M).flatMap fun k =>
      [ ⟨origEmb N (2 * M) (i0Of k), dimerA N M k, origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * lam0Of k⟩,
        ⟨origEmb N (2 * M) (i1Of k), dimerA N M k, origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * lam1Of k⟩,
        ⟨origEmb N (2 * M) (qOf k), dimerB N M k, origEmb_ne_dimerB _ _ _ _, Real.sqrt Δ * 1⟩ ]
  let eKeep : List (SignedHeisEdge (N + 2 * M)) :=
    keepEdges.map (SignedHeisEdge.liftOrig (M := M))
  let eVe : List (SignedHeisEdge (N + 2 * M)) :=
    (List.finRange M).map fun k =>
      ⟨origEmb N (2 * M) (i0Of k), origEmb N (2 * M) (i1Of k),
        fun h => (Fin.ne_of_lt (hi0_lt_i1 k)) (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this)),
        lam0Of k * lam1Of k⟩
  have hsim_edges : simHam.edges = eH0 ++ eVm ++ (eKeep ++ eVe) := by
    dsimp only [simHam, parallelDimerSimHam]
    congr 1
    · congr 1
      · dsimp only [dimerH0Ham, eH0]; rw [List.map_map]; rfl
      · dsimp only [parallelDimerVmHam, eVm]; rw [List.map_flatMap]; rfl
    · dsimp only [parallelDimerVeHam, H_keep, eKeep, eVe]
      rw [List.map_append]; congr 1
      rw [List.map_flatMap]
      have hfl : ∀ l : List (Fin M),
          (l.flatMap fun k => ((gs k).veEdges).map (SignedHeisEdge.liftOrig (M := M))) =
          l.map fun k =>
            ⟨origEmb N (2 * M) (i0Of k), origEmb N (2 * M) (i1Of k),
              fun h => (Fin.ne_of_lt (hi0_lt_i1 k)) (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this)),
              lam0Of k * lam1Of k⟩ := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ih =>
            rw [List.flatMap_cons, List.map_cons, ih]
            simp [gs, DimerGadget.veEdges, SignedHeisEdge.liftOrig]
      exact hfl (List.finRange M)
  have hedges_len : simHam.edges.length ≤ 3 * es.length := by
    rw [hsim_edges, List.length_append, List.length_append, List.length_append]
    have h1 : eH0.length = M := by simp [eH0]
    have h2 : eVm.length = 3 * M := by
      rw [List.length_flatMap]
      have hm : ((List.finRange M).map fun k =>
          ([ ⟨origEmb N (2 * M) (i0Of k), dimerA N M k, origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * lam0Of k⟩,
             ⟨origEmb N (2 * M) (i1Of k), dimerA N M k, origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * lam1Of k⟩,
             ⟨origEmb N (2 * M) (qOf k), dimerB N M k, origEmb_ne_dimerB _ _ _ _, Real.sqrt Δ * 1⟩ ] :
            List (SignedHeisEdge (N + 2 * M))).length) = List.replicate M 3 := by
        apply List.ext_getElem (by simp); intro i hi _; simp
      rw [hm, List.sum_replicate, smul_eq_mul]; omega
    have h3 : eKeep.length = keepEdges.length := by simp [eKeep]
    have h4 : eVe.length = M := by simp [eVe]
    omega
  have hedges_nodup : (simHam.edges.map fun e => (e.u, e.v)).Nodup := by
    rw [hsim_edges, List.map_append, List.map_append, List.map_append]
    have hnd_H0 : (eH0.map fun e => (e.u, e.v)).Nodup := by
      dsimp only [eH0]; rw [List.map_map]
      exact (List.nodup_finRange M).map fun k₁ k₂ h => by
        have hv := congrArg (fun p : Fin (N + 2 * M) × Fin (N + 2 * M) => p.1.val) h
        simp [dimerA] at hv; exact Fin.ext hv
    have hnd_Vm : (eVm.map fun e => (e.u, e.v)).Nodup := by
      dsimp only [eVm]; rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun k _ => ?_, (List.nodup_finRange M).pairwise_of_forall_ne fun k₁ _ k₂ _ hne => ?_⟩
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, not_false_eq_true, List.nodup_nil, or_false, and_true]
        refine ⟨?_, ?_⟩
        · rintro (h | h)
          · have hv := congrArg (fun p : Fin (N + 2 * M) × Fin (N + 2 * M) => p.1.val) h
            simp [origEmb_val] at hv; exact (Fin.ne_of_lt (hi0_lt_i1 k)) (Fin.ext hv)
          · have hv := congrArg (fun p : Fin (N + 2 * M) × Fin (N + 2 * M) => p.2.val) h
            simp [dimerA, dimerB] at hv
        · intro h
          have hv := congrArg (fun p : Fin (N + 2 * M) × Fin (N + 2 * M) => p.2.val) h
          simp [dimerA, dimerB] at hv
      · intro p hp1 hp2
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
        rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with h | h | h <;>
        have hv := congrArg (fun q : Fin (N + 2 * M) × Fin (N + 2 * M) => q.2.val) h <;>
        simp [dimerA, dimerB] at hv <;> exact hne (Fin.ext (by omega))
    have hnd_Keep : (eKeep.map fun e => (e.u, e.v)).Nodup := by
      dsimp only [eKeep]; rw [List.map_map]
      have hnd_k : (keepEdges.map fun e => (e.u, e.v)).Nodup := by
        have h1 := (hsplit_perm.map fun e : SignedHeisEdge N => (e.u, e.v)).nodup_iff.mpr G.base.edges_nodup
        rw [List.map_append, List.nodup_append] at h1
        exact h1.1
      have hinj : Function.Injective (fun p : Fin N × Fin N => (origEmb N (2 * M) p.1, origEmb N (2 * M) p.2)) := by
        intro p₁ p₂ h
        have h1 := congrArg (fun q : Fin (N + 2 * M) × Fin (N + 2 * M) => q.1.val) h
        have h2 := congrArg (fun q : Fin (N + 2 * M) × Fin (N + 2 * M) => q.2.val) h
        simp [origEmb_val] at h1 h2; exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      have hmap_eq : (keepEdges.map ((fun e : SignedHeisEdge (N + 2 * M) => (e.u, e.v)) ∘ SignedHeisEdge.liftOrig (M := M))) =
          (keepEdges.map fun e => (e.u, e.v)).map (fun p => (origEmb N (2 * M) p.1, origEmb N (2 * M) p.2)) := by
        rw [List.map_map]; rfl
      rw [hmap_eq]; exact hnd_k.map hinj
    have hnd_Ve : (eVe.map fun e => (e.u, e.v)).Nodup := by
      dsimp only [eVe]; rw [List.map_map]
      exact (List.nodup_finRange M).map fun k₁ k₂ h => by
        have hv := congrArg (fun p : Fin (N + 2 * M) × Fin (N + 2 * M) => p.1.val) h
        simp [origEmb_val] at hv
        by_contra hne; exact (hpaired_disjoint k₁ k₂ hne).1 (Fin.ext hv)
    -- Disjointness between the 4 blocks:
    -- `eH0` has `u ≥ N, v ≥ N`; `eVm` has `u < N, v ≥ N`; `eKeep` and `eVe` have `u < N, v < N` (disjoint by `no_hub_triangle`!).
    have hKeep_Ve_disj : ∀ p₁ ∈ eKeep.map (fun e => (e.u, e.v)), ∀ p₂ ∈ eVe.map (fun e => (e.u, e.v)), p₁ ≠ p₂ := by
      intro p₁ hp1 p₂ hp2 hp_eq
      subst hp_eq
      rcases List.mem_map.mp hp1 with ⟨e1, he1, rfl⟩
      rcases List.mem_map.mp he1 with ⟨ek, hek, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨e2, he2, h12⟩
      rcases List.mem_map.mp he2 with ⟨k, _, rfl⟩
      have hu : ek.u = i0Of k := Fin.ext (by have := congrArg (fun q : Fin (N + 2 * M) × Fin (N + 2 * M) => q.1.val) h12; simpa [origEmb_val, SignedHeisEdge.liftOrig] using this.symm)
      have hv : ek.v = i1Of k := Fin.ext (by have := congrArg (fun q : Fin (N + 2 * M) × Fin (N + 2 * M) => q.2.val) h12; simpa [origEmb_val, SignedHeisEdge.liftOrig] using this.symm)
      obtain ⟨ea, _, hea_es, hea_end⟩ := hpair_edge_of_nbr k (i0Of k) (Or.inl rfl)
      obtain ⟨eb, _, heb_es, heb_end⟩ := hpair_edge_of_nbr k (i1Of k) (Or.inr rfl)
      have hek_es : ek ∈ es := hsplit_perm.subset (List.mem_append_left _ hek)
      exact G.no_hub_triangle ea hea_es eb heb_es ek hek_es (qOf k) (i0Of k) (i1Of k)
        (hpair_props k).1 (Fin.ne_of_lt (hi0_lt_i1 k)) hea_end heb_end (Or.inl ⟨hu, hv⟩)
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨hnd_H0, hnd_Vm, ?_⟩, ⟨hnd_Keep, hnd_Ve, hKeep_Ve_disj⟩, ?_⟩
    · intro p₁ hp1 p₂ hp2 hp_eq
      subst hp_eq
      rcases List.mem_map.mp hp1 with ⟨e1, he1, rfl⟩
      rcases List.mem_map.mp he1 with ⟨k1, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨e2, he2, h12⟩
      rcases List.mem_flatMap.mp he2 with ⟨k2, _, hk2⟩
      have hv := congrArg (fun q : Fin (N + 2 * M) × Fin (N + 2 * M) => q.1.val) h12
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk2
      rcases hk2 with rfl | rfl | rfl <;>
      simp [dimerA, origEmb_val] at hv <;>
      have := (i0Of k2).isLt <;> have := (i1Of k2).isLt <;> have := (qOf k2).isLt <;> omega
    · intro p₁ hp1 p₂ hp2 hp_eq
      subst hp_eq
      have hp1_v : N ≤ p₁.2.val := by
        rcases List.mem_append.mp hp1 with h | h
        · rcases List.mem_map.mp h with ⟨e1, he1, rfl⟩
          rcases List.mem_map.mp he1 with ⟨k1, _, rfl⟩; simp [dimerB]; omega
        · rcases List.mem_map.mp h with ⟨e1, he1, rfl⟩
          rcases List.mem_flatMap.mp he1 with ⟨k1, _, hk1⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk1
          rcases hk1 with rfl | rfl | rfl <;> simp [dimerA, dimerB] <;> omega
      have hp2_v : p₁.2.val < N := by
        rcases List.mem_append.mp hp2 with h | h
        · rcases List.mem_map.mp h with ⟨e2, he2, rfl⟩
          rcases List.mem_map.mp he2 with ⟨ek, _, rfl⟩; simp [SignedHeisEdge.liftOrig, origEmb_val, ek.v.isLt]
        · rcases List.mem_map.mp h with ⟨e2, he2, rfl⟩
          rcases List.mem_map.mp he2 with ⟨k2, _, rfl⟩; simp [origEmb_val, (i1Of k2).isLt]
      omega
  have hedges_lt : ∀ e ∈ simHam.edges, e.u.val < e.v.val := by
    intro e he
    rw [hsim_edges, List.mem_append, List.mem_append, List.mem_append] at he
    rcases he with (h0 | h1) | (h2 | h3)
    · rcases List.mem_map.mp h0 with ⟨k, _, rfl⟩; simp [dimerA, dimerB]
    · rcases List.mem_flatMap.mp h1 with ⟨k, _, hk⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> simp [origEmb_val, dimerA, dimerB] <;>
      have := (i0Of k).isLt <;> have := (i1Of k).isLt <;> have := (qOf k).isLt <;> omega
    · rcases List.mem_map.mp h2 with ⟨ek, hek, rfl⟩
      simp only [SignedHeisEdge.liftOrig, origEmb_val]
      exact G.base.edges_lt ek (hsplit_perm.subset (List.mem_append_left _ hek))
    · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩
      simp only [origEmb_val]; exact hi0_lt_i1 k
  have hedges_nz : ∀ e ∈ simHam.edges, e.w ≠ 0 := by
    intro e he
    rw [hsim_edges, List.mem_append, List.mem_append, List.mem_append] at he
    rcases he with (h0 | h1) | (h2 | h3)
    · rcases List.mem_map.mp h0 with ⟨k, _, rfl⟩; positivity
    · rcases List.mem_flatMap.mp h1 with ⟨k, _, hk⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · exact mul_ne_zero hsqrt_pos.ne' (hlam_nz k).1
      · exact mul_ne_zero hsqrt_pos.ne' (hlam_nz k).2
      · positivity
    · rcases List.mem_map.mp h2 with ⟨ek, hek, rfl⟩
      exact G.base.edges_nonzero ek (hsplit_perm.subset (List.mem_append_left _ hek))
    · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩
      exact mul_ne_zero (hlam_nz k).1 (hlam_nz k).2
  have hdist_q_nbr : ∀ (k : Fin M) (w : Fin N), (w = i0Of k ∨ w = i1Of k) →
      |(G.base.pos (qOf k)).1 - (G.base.pos w).1| ≤ (R : ℤ) ∧
      |(G.base.pos (qOf k)).2 - (G.base.pos w).2| ≤ (R : ℤ) := by
    intro k w hw
    obtain ⟨e, _, he_es, hend⟩ := hpair_edge_of_nbr k w hw
    have hrad := G.base.edges_rad e he_es
    rcases hend with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [← hu, ← hv]; exact hrad
    · rw [← hv, ← hu, abs_sub_comm (G.base.pos e.v).1, abs_sub_comm (G.base.pos e.v).2]; exact hrad
  have hedges_rad : ∀ e ∈ simHam.edges,
      |(pos' e.u).1 - (pos' e.v).1| ≤ ((10 * R + 2 : ℕ) : ℤ) ∧
      |(pos' e.u).2 - (pos' e.v).2| ≤ ((10 * R + 2 : ℕ) : ℤ) := by
    intro e he
    rw [hsim_edges, List.mem_append, List.mem_append, List.mem_append] at he
    rcases he with (h0 | h1) | (h2 | h3)
    · rcases List.mem_map.mp h0 with ⟨k, _, rfl⟩
      rw [hpos'_A, hpos'_B]; dsimp only; push_cast; constructor <;> rw [abs_le] <;> omega
    · rcases List.mem_flatMap.mp h1 with ⟨k, _, hk⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · rw [hpos'_orig, hpos'_A]; dsimp only; push_cast; constructor <;> rw [abs_le] <;> omega
      · rw [hpos'_orig, hpos'_A]; dsimp only
        have d0 := hdist_q_nbr k (i0Of k) (Or.inl rfl)
        have d1 := hdist_q_nbr k (i1Of k) (Or.inr rfl)
        have d0x := abs_le.mp d0.1; have d0y := abs_le.mp d0.2
        have d1x := abs_le.mp d1.1; have d1y := abs_le.mp d1.2
        push_cast; constructor <;> rw [abs_le] <;> omega
      · rw [hpos'_orig, hpos'_B]; dsimp only
        have d0 := hdist_q_nbr k (i0Of k) (Or.inl rfl)
        have d0x := abs_le.mp d0.1; have d0y := abs_le.mp d0.2
        push_cast; constructor <;> rw [abs_le] <;> omega
    · rcases List.mem_map.mp h2 with ⟨ek, hek, rfl⟩
      dsimp only [SignedHeisEdge.liftOrig]
      rw [hpos'_orig, hpos'_orig]; dsimp only
      have hrad := G.base.edges_rad ek (hsplit_perm.subset (List.mem_append_left _ hek))
      have rx := abs_le.mp hrad.1; have ry := abs_le.mp hrad.2
      push_cast; constructor <;> rw [abs_le] <;> omega
    · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩
      rw [hpos'_orig, hpos'_orig]; dsimp only
      have d0 := hdist_q_nbr k (i0Of k) (Or.inl rfl)
      have d1 := hdist_q_nbr k (i1Of k) (Or.inr rfl)
      have d0x := abs_le.mp d0.1; have d0y := abs_le.mp d0.2
      have d1x := abs_le.mp d1.1; have d1y := abs_le.mp d1.2
      push_cast; constructor <;> rw [abs_le] <;> omega
  let base' : GridSignedHeis (10 * R + 2) :=
    ⟨N + 2 * M, pos', hpos'_inj, simHam, hedges_nodup, hedges_lt, hedges_nz, hedges_rad⟩
  let isHub' : Fin (N + 2 * M) → Bool := fun x =>
    if h : x.val < N then G.isHub ⟨x.val, h⟩ else false
  have hisHub'_orig : ∀ u : Fin N, isHub' (origEmb N (2 * M) u) = G.isHub u := by
    intro u; simp [isHub', origEmb_val, u.isLt]
  have hisHub'_A : ∀ k : Fin M, isHub' (dimerA N M k) = false := by
    intro k; simp [isHub', dimerA]
  have hisHub'_B : ∀ k : Fin M, isHub' (dimerB N M k) = false := by
    intro k; simp only [isHub', dimerB]; rw [dif_neg (by omega)]
  -- Exact degree bounds for every vertex class in `simHam.edges`!
  have hsum_ind_unique : ∀ (k : Fin M), ((List.finRange M).map fun k' => if k' = k then 1 else 0).sum = 1 := by
    intro k
    have hgen : ∀ (l : List (Fin M)), l.Nodup → k ∈ l → (l.map fun x => if x = k then 1 else 0).sum = 1 := by
      intro l hnd hk; induction l with
      | nil => cases hk
      | cons a tl ih =>
          rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
          by_cases ha : a = k
          · subst ha; simp only [↓reduceIte]
            have h0 : (tl.map fun x => if x = a then 1 else 0).sum = 0 := by
              rw [List.sum_eq_zero_iff]; intro n hn
              rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
              simp [show x ≠ a from fun h => hnd.1 (h ▸ hx)]
            omega
          · simp only [ha, ↓reduceIte, zero_add]
            exact ih hnd.2 (by rcases List.mem_cons.mp hk with rfl | h; exact absurd rfl ha; exact h)
    exact hgen _ (List.nodup_finRange M) (List.mem_finRange k)
  have hdeg_B : ∀ k : Fin M, edgeDeg simHam.edges (dimerB N M k) = 2 := by
    intro k
    rw [hsim_edges, edgeDeg_append, edgeDeg_append, edgeDeg_append]
    have hH0 : edgeDeg eH0 (dimerB N M k) = 1 := by
      unfold edgeDeg; dsimp only [eH0]; rw [List.filter_map, List.length_map]
      rw [filter_len_eq_sum_ite _ _ k (fun k' => by
        simp only [Function.comp_apply]; apply decide_eq_decide.mpr
        constructor
        · rintro (h | h)
          · exact absurd h (dimerA_ne_dimerB' k' k)
          · by_contra hne; exact dimerB_ne_dimerB hne h
        · rintro rfl; exact Or.inr rfl), hsum_ind_unique k]
    have hVm : edgeDeg eVm (dimerB N M k) = 1 := by
      unfold edgeDeg; dsimp only [eVm]; rw [List.filter_flatMap, List.length_flatMap]
      have hmap : ((List.finRange M).map fun k' =>
          (([ ⟨origEmb N (2 * M) (i0Of k'), dimerA N M k', origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * lam0Of k'⟩,
              ⟨origEmb N (2 * M) (i1Of k'), dimerA N M k', origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * lam1Of k'⟩,
              ⟨origEmb N (2 * M) (qOf k'), dimerB N M k', origEmb_ne_dimerB _ _ _ _, Real.sqrt Δ * 1⟩ ] :
            List (SignedHeisEdge (N + 2 * M))).filter
            fun e => decide (e.u = dimerB N M k ∨ e.v = dimerB N M k)).length) =
          (List.finRange M).map fun k' => if k' = k then 1 else 0 := by
        apply List.map_congr_left; intro k' _
        by_cases hk' : k' = k
        · subst hk'
          simp [origEmb_ne_dimerB, dimerA_ne_dimerB' k' k']
        · simp [hk', origEmb_ne_dimerB, dimerA_ne_dimerB' k' k, dimerB_ne_dimerB hk']
      rw [hmap, hsum_ind_unique k]
    have hKeep : edgeDeg eKeep (dimerB N M k) = 0 :=
      edgeDeg_liftOrig_new keepEdges (dimerB N M k) (by simp [dimerB]; omega)
    have hVe : edgeDeg eVe (dimerB N M k) = 0 := by
      unfold edgeDeg; dsimp only [eVe]; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he; rcases List.mem_map.mp he with ⟨k', _, rfl⟩
      simp [origEmb_ne_dimerB]
    omega
  have hdeg_A : ∀ k : Fin M, edgeDeg simHam.edges (dimerA N M k) = 3 := by
    intro k
    rw [hsim_edges, edgeDeg_append, edgeDeg_append, edgeDeg_append]
    have hH0 : edgeDeg eH0 (dimerA N M k) = 1 := by
      unfold edgeDeg; dsimp only [eH0]; rw [List.filter_map, List.length_map]
      rw [filter_len_eq_sum_ite _ _ k (fun k' => by
        simp only [Function.comp_apply]; apply decide_eq_decide.mpr
        constructor
        · rintro (h | h)
          · by_contra hne; exact dimerA_ne_dimerA hne h
          · exact absurd h (dimerA_ne_dimerB' k k').symm
        · rintro rfl; exact Or.inl rfl), hsum_ind_unique k]
    have hVm : edgeDeg eVm (dimerA N M k) = 2 := by
      unfold edgeDeg; dsimp only [eVm]; rw [List.filter_flatMap, List.length_flatMap]
      have hmap : ((List.finRange M).map fun k' =>
          (([ ⟨origEmb N (2 * M) (i0Of k'), dimerA N M k', origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * lam0Of k'⟩,
              ⟨origEmb N (2 * M) (i1Of k'), dimerA N M k', origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * lam1Of k'⟩,
              ⟨origEmb N (2 * M) (qOf k'), dimerB N M k', origEmb_ne_dimerB _ _ _ _, Real.sqrt Δ * 1⟩ ] :
            List (SignedHeisEdge (N + 2 * M))).filter
            fun e => decide (e.u = dimerA N M k ∨ e.v = dimerA N M k)).length) =
          (List.finRange M).map fun k' => if k' = k then 2 else 0 := by
        apply List.map_congr_left; intro k' _
        by_cases hk' : k' = k
        · subst hk'
          simp [origEmb_ne_dimerA, (dimerA_ne_dimerB' k' k').symm]
        · simp [hk', origEmb_ne_dimerA, dimerA_ne_dimerA hk', (dimerA_ne_dimerB' k k').symm]
      rw [hmap]
      have h2 : ((List.finRange M).map fun k' => if k' = k then 2 else 0) =
          ((List.finRange M).map fun k' => if k' = k then 1 else 0).map (2 * ·) := by
        rw [List.map_map]; apply List.map_congr_left; intro k' _; dsimp only [Function.comp_apply]; split_ifs <;> rfl
      rw [h2, List.sum_map_mul_left, List.map_id', hsum_ind_unique k]; omega
    have hKeep : edgeDeg eKeep (dimerA N M k) = 0 :=
      edgeDeg_liftOrig_new keepEdges (dimerA N M k) (by simp [dimerA])
    have hVe : edgeDeg eVe (dimerA N M k) = 0 := by
      unfold edgeDeg; dsimp only [eVe]; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he; rcases List.mem_map.mp he with ⟨k', _, rfl⟩
      simp [origEmb_ne_dimerA]
    omega
  have hdeg_H0_orig : ∀ u : Fin N, edgeDeg eH0 (origEmb N (2 * M) u) = 0 := by
    intro u; unfold edgeDeg; dsimp only [eH0]
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro e he; rcases List.mem_map.mp he with ⟨k, _, rfl⟩
    simp [(origEmb_ne_dimerA N M u k).symm, (origEmb_ne_dimerB N M u k).symm]
  have hdeg_hub : ∀ q : Fin N, G.isHub q = true → edgeDeg simHam.edges (origEmb N (2 * M) q) ≤ (D + 1) / 2 := by
    intro q hq
    rw [hsim_edges, edgeDeg_append, edgeDeg_append, edgeDeg_append, hdeg_H0_orig, zero_add, edgeDeg_liftOrig]
    have hVe0 : edgeDeg eVe (origEmb N (2 * M) q) = 0 := by
      unfold edgeDeg; dsimp only [eVe]; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he; rcases List.mem_map.mp he with ⟨k, _, rfl⟩
      simp only [decide_eq_true_eq, not_or]
      constructor <;> intro h
      · have heq : i0Of k = q := Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this)
        have := hi0_nonhub k; rw [heq, hq] at this; exact Bool.noConfusion this
      · have heq : i1Of k = q := Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this)
        have := hi1_nonhub k; rw [heq, hq] at this; exact Bool.noConfusion this
    rw [hVe0, add_zero]
    -- Count `eVm` edges at `origEmb q`: exactly `# { k | qOf k = q } = (pairUp (hubInc q)).1.length`!
    have hVm_cnt : edgeDeg eVm (origEmb N (2 * M) q) = (pairUp (hubInc q)).1.length := by
      unfold edgeDeg; dsimp only [eVm]; rw [List.filter_flatMap, List.length_flatMap]
      have hmap : ((List.finRange M).map fun k =>
          (([ ⟨origEmb N (2 * M) (i0Of k), dimerA N M k, origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * lam0Of k⟩,
              ⟨origEmb N (2 * M) (i1Of k), dimerA N M k, origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * lam1Of k⟩,
              ⟨origEmb N (2 * M) (qOf k), dimerB N M k, origEmb_ne_dimerB _ _ _ _, Real.sqrt Δ * 1⟩ ] :
            List (SignedHeisEdge (N + 2 * M))).filter
            fun e => decide (e.u = origEmb N (2 * M) q ∨ e.v = origEmb N (2 * M) q)).length) =
          (List.finRange M).map fun k => if qOf k = q then 1 else 0 := by
        apply List.map_congr_left; intro k _
        have hne0 : origEmb N (2 * M) (i0Of k) ≠ origEmb N (2 * M) q := fun h => by
          have heq : i0Of k = q := Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this)
          have := hi0_nonhub k; rw [heq, hq] at this; exact Bool.noConfusion this
        have hne1 : origEmb N (2 * M) (i1Of k) ≠ origEmb N (2 * M) q := fun h => by
          have heq : i1Of k = q := Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this)
          have := hi1_nonhub k; rw [heq, hq] at this; exact Bool.noConfusion this
        have heq_q : (origEmb N (2 * M) (qOf k) = origEmb N (2 * M) q) ↔ qOf k = q :=
          ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this), fun h => by rw [h]⟩
        by_cases hqk : qOf k = q
        · simp [hqk, hne0, hne1, heq_q, (origEmb_ne_dimerA N M q k).symm, (origEmb_ne_dimerB N M q k).symm]
        · simp [hqk, hne0, hne1, heq_q, (origEmb_ne_dimerA N M q k).symm, (origEmb_ne_dimerB N M q k).symm]
      rw [hmap]
      have hsum_hp : ((List.finRange M).map fun k => if qOf k = q then 1 else 0).sum =
          (hubPairs.filter fun t => decide (t.1 = q)).length := by
        have h1 : ((List.finRange M).map fun k => if qOf k = q then 1 else 0) =
            hubPairs.map fun t => if t.1 = q then 1 else 0 := by
          apply List.ext_getElem (by simp [M]); intro i hi _; simp [qOf]
        rw [h1]
        have hgen : ∀ l : List (Fin N × SignedHeisEdge N × SignedHeisEdge N),
            (l.map fun t => if t.1 = q then 1 else 0).sum = (l.filter fun t => decide (t.1 = q)).length := by
          intro l; induction l with
          | nil => simp
          | cons a tl ih =>
              simp only [List.map_cons, List.sum_cons, List.filter_cons]
              by_cases h : a.1 = q <;> simp [h, ih] <;> omega
        exact hgen hubPairs
      rw [hsum_hp]
      dsimp only [hubPairs]
      rw [List.filter_flatMap, List.length_flatMap]
      have hmap2 : ((List.finRange N).map fun q' =>
          (((pairUp (hubInc q')).1.map fun p => (q', p.1, p.2)).filter fun t => decide (t.1 = q)).length) =
          (List.finRange N).map fun q' => if q' = q then (pairUp (hubInc q)).1.length else 0 := by
        apply List.map_congr_left; intro q' _
        by_cases hq' : q' = q
        · subst hq'; rw [List.filter_map, List.length_map]
          have hall : (pairUp (hubInc q')).1.filter (fun _ => true) = (pairUp (hubInc q')).1 := List.filter_true _
          simp [hall]
        · rw [List.filter_map, List.length_map]
          have hnil : (pairUp (hubInc q')).1.filter (fun _ => decide (q' = q)) = [] :=
            List.filter_eq_nil_iff.mpr fun _ _ => by simp [hq']
          simp [hq', hnil]
      rw [hmap2]
      have hgen_c : ∀ (c : ℕ) (l : List (Fin N)), l.Nodup → q ∈ l →
          (l.map fun q' => if q' = q then c else 0).sum = c := by
        intro c l hnd hql; induction l with
        | nil => cases hql
        | cons a tl ih =>
            rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
            by_cases ha : a = q
            · subst ha; simp only [↓reduceIte]
              have h0 : (tl.map fun x => if x = a then c else 0).sum = 0 := by
                rw [List.sum_eq_zero_iff]; intro n hn
                rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
                simp [show x ≠ a from fun h => hnd.1 (h ▸ hx)]
              omega
            · simp only [ha, ↓reduceIte, zero_add]
              exact ih hnd.2 (by rcases List.mem_cons.mp hql with rfl | h; exact absurd rfl ha; exact h)
      exact hgen_c _ _ (List.nodup_finRange N) (List.mem_finRange q)
    -- Count `keepEdges` at `q`: at most `(pairUp (hubInc q)).2.length`!
    have hKeep_cnt : edgeDeg keepEdges q = (pairUp (hubInc q)).2.length := by
      dsimp only [keepEdges]; rw [edgeDeg_append]
      have hnh0 : edgeDeg nonHubEdges q = 0 := by
        unfold edgeDeg; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he; have hf := List.mem_filter.mp he
        simp only [decide_eq_true_eq, not_or]
        constructor <;> rintro rfl <;> simp [hq] at hf
      rw [hnh0, zero_add]
      unfold edgeDeg; rw [List.filter_flatMap, List.length_flatMap]
      have hmap2 : ((List.finRange N).map fun q' =>
          ((pairUp (hubInc q')).2.filter fun e => decide (e.u = q ∨ e.v = q)).length) =
          (List.finRange N).map fun q' => if q' = q then (pairUp (hubInc q)).2.length else 0 := by
        apply List.map_congr_left; intro q' _
        by_cases hq' : q' = q
        · subst hq'
          have hall : (pairUp (hubInc q')).2.filter (fun e => decide (e.u = q' ∨ e.v = q')) = (pairUp (hubInc q')).2 := by
            apply List.filter_eq_self.mpr; intro e he
            have hmem := (pairUp_spec (hubInc q')).2.2.subset (List.mem_append_left _ he)
            dsimp only [hubInc] at hmem; simp only [hq, ↓reduceIte, List.mem_filter] at hmem
            exact hmem.2
          rw [hall]; simp
        · have hnil : (pairUp (hubInc q')).2.filter (fun e => decide (e.u = q ∨ e.v = q)) = [] := by
            apply List.filter_eq_nil_iff.mpr; intro e he
            have hmem := (pairUp_spec (hubInc q')).2.2.subset (List.mem_append_left _ he)
            dsimp only [hubInc] at hmem
            split_ifs at hmem with hq't
            · have hf := List.mem_filter.mp hmem
              simp only [decide_eq_true_eq]
              intro hinc
              rcases of_decide_eq_true hf.2 with rfl | rfl <;> rcases hinc with h | h
              · exact hq' h
              · exact G.hub_no_adj e hf.1 ⟨hq't, h ▸ hq⟩
              · exact G.hub_no_adj e hf.1 ⟨h ▸ hq, hq't⟩
              · exact hq' h
            · cases hmem
          rw [hnil]; simp [hq']
      rw [hmap2]
      have hgen_c : ∀ (c : ℕ) (l : List (Fin N)), l.Nodup → q ∈ l →
          (l.map fun q' => if q' = q then c else 0).sum = c := by
        intro c l hnd hql; induction l with
        | nil => cases hql
        | cons a tl ih =>
            rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
            by_cases ha : a = q
            · subst ha; simp only [↓reduceIte]
              have h0 : (tl.map fun x => if x = a then c else 0).sum = 0 := by
                rw [List.sum_eq_zero_iff]; intro n hn
                rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
                simp [show x ≠ a from fun h => hnd.1 (h ▸ hx)]
              omega
            · simp only [ha, ↓reduceIte, zero_add]
              exact ih hnd.2 (by rcases List.mem_cons.mp hql with rfl | h; exact absurd rfl ha; exact h)
      exact hgen_c _ _ (List.nodup_finRange N) (List.mem_finRange q)
    rw [hVm_cnt, hKeep_cnt]
    have hsp := pairUp_spec (hubInc q)
    have hinc_len : (hubInc q).length = edgeDeg es q := by dsimp only [hubInc, edgeDeg]; simp [hq]; rfl
    have hdegD : edgeDeg es q ≤ D := G.hub_deg q hq
    omega
  have hdeg_nonhub_orig : ∀ w : Fin N, G.isHub w = false →
      edgeDeg simHam.edges (origEmb N (2 * M) w) ≤ 3 ∧
      ((∀ k : Fin M, w ≠ i0Of k ∧ w ≠ i1Of k) → edgeDeg simHam.edges (origEmb N (2 * M) w) ≤ edgeDeg es w) := by
    intro w hw
    rw [hsim_edges, edgeDeg_append, edgeDeg_append, edgeDeg_append, hdeg_H0_orig, zero_add, edgeDeg_liftOrig]
    have hkeep_le : edgeDeg keepEdges w ≤ edgeDeg es w := by
      have h1 : edgeDeg (keepEdges ++ hubPairs.flatMap fun t => [t.2.1, t.2.2]) w = edgeDeg es w :=
        edgeDeg_perm hsplit_perm w
      rw [edgeDeg_append] at h1; omega
    by_cases hpaired : ∃ k : Fin M, w = i0Of k ∨ w = i1Of k
    · rcases hpaired with ⟨k0, hk0⟩
      -- `w` is paired in UNIQUE gadget `k0`!
      have hk0_uniq : ∀ k : Fin M, (w = i0Of k ∨ w = i1Of k) → k = k0 := by
        intro k hk; by_contra hne
        have hd := hpaired_disjoint k k0 hne
        rcases hk with rfl | rfl <;> rcases hk0 with h | h
        · exact hd.1 h
        · exact hd.2.1 h
        · exact hd.2.2.1 h
        · exact hd.2.2.2 h
      have hVm_1 : edgeDeg eVm (origEmb N (2 * M) w) = 1 := by
        unfold edgeDeg; dsimp only [eVm]; rw [List.filter_flatMap, List.length_flatMap]
        have hmap : ((List.finRange M).map fun k =>
            (([ ⟨origEmb N (2 * M) (i0Of k), dimerA N M k, origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * lam0Of k⟩,
                ⟨origEmb N (2 * M) (i1Of k), dimerA N M k, origEmb_ne_dimerA _ _ _ _, Real.sqrt Δ * lam1Of k⟩,
                ⟨origEmb N (2 * M) (qOf k), dimerB N M k, origEmb_ne_dimerB _ _ _ _, Real.sqrt Δ * 1⟩ ] :
              List (SignedHeisEdge (N + 2 * M))).filter
              fun e => decide (e.u = origEmb N (2 * M) w ∨ e.v = origEmb N (2 * M) w)).length) =
            (List.finRange M).map fun k => if k = k0 then 1 else 0 := by
          apply List.map_congr_left; intro k _
          have hq_ne : origEmb N (2 * M) (qOf k) ≠ origEmb N (2 * M) w := fun h => by
            have heq : qOf k = w := Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this)
            have hqh : G.isHub (qOf k) = true := (hpair_props k).1
            rw [heq, hw] at hqh; exact Bool.noConfusion hqh
          have heq0 : (origEmb N (2 * M) (i0Of k) = origEmb N (2 * M) w) ↔ i0Of k = w :=
            ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this), fun h => by rw [h]⟩
          have heq1 : (origEmb N (2 * M) (i1Of k) = origEmb N (2 * M) w) ↔ i1Of k = w :=
            ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this), fun h => by rw [h]⟩
          by_cases hk : k = k0
          · subst hk
            rcases hk0 with h0 | h1
            · have hne1 : i1Of k ≠ w := fun h => (Fin.ne_of_lt (hi0_lt_i1 k)) (h0.symm.trans h.symm)
              simp [h0.symm, hne1, hq_ne, heq1, (origEmb_ne_dimerA N M w k).symm, (origEmb_ne_dimerB N M w k).symm]
            · have hne0 : i0Of k ≠ w := fun h => (Fin.ne_of_lt (hi0_lt_i1 k)) (h.trans h1)
              simp [h1.symm, hne0, hq_ne, heq0, (origEmb_ne_dimerA N M w k).symm, (origEmb_ne_dimerB N M w k).symm]
          · have hne0 : i0Of k ≠ w := fun h => hk (hk0_uniq k (Or.inl h.symm))
            have hne1 : i1Of k ≠ w := fun h => hk (hk0_uniq k (Or.inr h.symm))
            simp [hk, hne0, hne1, hq_ne, heq0, heq1, (origEmb_ne_dimerA N M w k).symm, (origEmb_ne_dimerB N M w k).symm]
        rw [hmap, hsum_ind_unique k0]
      have hVe_1 : edgeDeg eVe (origEmb N (2 * M) w) = 1 := by
        unfold edgeDeg; dsimp only [eVe]; rw [List.filter_map, List.length_map]
        rw [filter_len_eq_sum_ite _ _ k0 (fun k => by
          simp only [Function.comp_apply]; apply decide_eq_decide.mpr
          constructor
          · rintro (h | h)
            · exact hk0_uniq k (Or.inl (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this)).symm)
            · exact hk0_uniq k (Or.inr (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this)).symm)
          · rintro rfl; rcases hk0 with h0 | h1
            · exact Or.inl (by rw [h0])
            · exact Or.inr (by rw [h1])), hsum_ind_unique k0]
      -- And `edgeDeg keepEdges w ≤ edgeDeg es w - 1 ≤ 2 - 1 = 1`!
      obtain ⟨e_p, he_p_in, he_p_es, he_p_end⟩ := hpair_edge_of_nbr k0 w hk0
      have hdeg_es_le2 : edgeDeg es w ≤ 2 := by
        rcases he_p_end with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact hv ▸ (G.hub_nbr_deg e_p he_p_es).1 (hu ▸ (hpair_props k0).1)
        · exact hu ▸ (G.hub_nbr_deg e_p he_p_es).2 (hv ▸ (hpair_props k0).1)
      have hpair_ge1 : 1 ≤ edgeDeg (hubPairs.flatMap fun t => [t.2.1, t.2.2]) w := by
        unfold edgeDeg
        have hmem_f : e_p ∈ (hubPairs.flatMap fun t => [t.2.1, t.2.2]).filter fun e => decide (e.u = w ∨ e.v = w) := by
          refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨hubPairs[k0.val], List.getElem_mem k0.isLt, he_p_in⟩, ?_⟩
          simp only [decide_eq_true_eq]; rcases he_p_end with ⟨_, hv⟩ | ⟨hu, _⟩; exact Or.inr hv; exact Or.inl hu
        exact List.length_pos_of_mem hmem_f
      have hsplit_deg : edgeDeg keepEdges w + edgeDeg (hubPairs.flatMap fun t => [t.2.1, t.2.2]) w = edgeDeg es w := by
        rw [← edgeDeg_append]; exact edgeDeg_perm hsplit_perm w
      refine ⟨by omega, fun hnot => ?_⟩
      exfalso; rcases hk0 with h0 | h1
      · exact (hnot k0).1 h0
      · exact (hnot k0).2 h1
    · push_neg at hpaired
      have hVm_0 : edgeDeg eVm (origEmb N (2 * M) w) = 0 := by
        unfold edgeDeg; dsimp only [eVm]; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he; rcases List.mem_flatMap.mp he with ⟨k, _, hk⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl
        · simp only [decide_eq_true_eq, not_or]
          exact ⟨fun h => (hpaired k).1 (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this)).symm,
                 (origEmb_ne_dimerA N M w k).symm⟩
        · simp only [decide_eq_true_eq, not_or]
          exact ⟨fun h => (hpaired k).2 (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this)).symm,
                 (origEmb_ne_dimerA N M w k).symm⟩
        · simp only [decide_eq_true_eq, not_or]
          exact ⟨fun h => by
            have heq : qOf k = w := Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this)
            have hqh : G.isHub (qOf k) = true := (hpair_props k).1
            rw [heq, hw] at hqh; exact Bool.noConfusion hqh,
                 (origEmb_ne_dimerB N M w k).symm⟩
      have hVe_0 : edgeDeg eVe (origEmb N (2 * M) w) = 0 := by
        unfold edgeDeg; dsimp only [eVe]; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he; rcases List.mem_map.mp he with ⟨k, _, rfl⟩
        simp only [decide_eq_true_eq, not_or]
        exact ⟨fun h => (hpaired k).1 (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this)).symm,
               fun h => (hpaired k).2 (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this)).symm⟩
      have hdeg3 : edgeDeg es w ≤ 3 := G.nonhub_deg w hw
      exact ⟨by omega, fun _ => by omega⟩
  -- Helper characterizing every hub-incident edge in `simHam.edges`!
  have hhub_edge_char : ∀ e ∈ simHam.edges, ∀ q w : Fin (N + 2 * M),
      isHub' q = true → ((e.u = q ∧ e.v = w) ∨ (e.u = w ∧ e.v = q)) →
      (∃ k : Fin M, q = origEmb N (2 * M) (qOf k) ∧ w = dimerB N M k) ∨
      (∃ ek ∈ keepEdges, e = ek.liftOrig (M := M) ∧
        ∃ q0 w0 : Fin N, q = origEmb N (2 * M) q0 ∧ w = origEmb N (2 * M) w0 ∧
          G.isHub q0 = true ∧ G.isHub w0 = false ∧
          ((ek.u = q0 ∧ ek.v = w0) ∨ (ek.u = w0 ∧ ek.v = q0))) := by
    intro e he q w hq hinc
    have hq_lt : q.val < N := by
      by_contra h; dsimp only [isHub'] at hq; rw [dif_neg h] at hq; exact Bool.noConfusion hq
    have hq_hub : G.isHub ⟨q.val, hq_lt⟩ = true := by simpa [isHub', hq_lt] using hq
    rw [hsim_edges, List.mem_append, List.mem_append, List.mem_append] at he
    rcases he with (h0 | h1) | (h2 | h3)
    · rcases List.mem_map.mp h0 with ⟨k, _, rfl⟩
      rcases hinc with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp [dimerA, dimerB] at hq_lt <;> omega
    · rcases List.mem_flatMap.mp h1 with ⟨k, _, hk⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · rcases hinc with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · have := hi0_nonhub k; rw [hisHub'_orig] at hq; rw [hq] at this; exact Bool.noConfusion this
        · simp [dimerA] at hq_lt
      · rcases hinc with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · have := hi1_nonhub k; rw [hisHub'_orig] at hq; rw [hq] at this; exact Bool.noConfusion this
        · simp [dimerA] at hq_lt
      · rcases hinc with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inl ⟨k, rfl, rfl⟩
        · simp [dimerB] at hq_lt; omega
    · rcases List.mem_map.mp h2 with ⟨ek, hek, rfl⟩
      have hek_es : ek ∈ es := hsplit_perm.subset (List.mem_append_left _ hek)
      rcases hinc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hu : G.isHub ek.u = true := by dsimp only [SignedHeisEdge.liftOrig] at hq; rwa [hisHub'_orig] at hq
        have hv : G.isHub ek.v = false := by rw [Bool.eq_false_iff]; intro hv; exact G.hub_no_adj ek hek_es ⟨hu, hv⟩
        exact Or.inr ⟨ek, hek, rfl, ek.u, ek.v, rfl, rfl, hu, hv, Or.inl ⟨rfl, rfl⟩⟩
      · have hv : G.isHub ek.v = true := by dsimp only [SignedHeisEdge.liftOrig] at hq; rwa [hisHub'_orig] at hq
        have hu : G.isHub ek.u = false := by rw [Bool.eq_false_iff]; intro hu; exact G.hub_no_adj ek hek_es ⟨hu, hv⟩
        exact Or.inr ⟨ek, hek, rfl, ek.v, ek.u, rfl, rfl, hv, hu, Or.inr ⟨rfl, rfl⟩⟩
    · rcases List.mem_map.mp h3 with ⟨k, _, rfl⟩
      rcases hinc with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · have := hi0_nonhub k; rw [hisHub'_orig] at hq; rw [hq] at this; exact Bool.noConfusion this
      · have := hi1_nonhub k; rw [hisHub'_orig] at hq; rw [hq] at this; exact Bool.noConfusion this
  let G' : StarSplitGraph (10 * R + 2) ((D + 1) / 2) := {
    base := base'
    isHub := isHub'
    hub_no_adj := by
      intro e he ⟨hu, hv⟩
      rcases hhub_edge_char e he e.u e.v hu (Or.inl ⟨rfl, rfl⟩) with ⟨k, _, hvB⟩ | ⟨_, _, _, _, w0, _, hvO, _, hw0, _⟩
      · rw [hvB, hisHub'_B] at hv; exact Bool.noConfusion hv
      · rw [hvO, hisHub'_orig, hw0] at hv; exact Bool.noConfusion hv
    nonhub_deg := by
      intro x hx
      by_cases hlt : x.val < N
      · have hx_eq : x = origEmb N (2 * M) ⟨x.val, hlt⟩ := Fin.ext (by simp [origEmb_val])
        have hnh : G.isHub ⟨x.val, hlt⟩ = false := by simpa [isHub', hlt] using hx
        rw [hx_eq]; exact (hdeg_nonhub_orig ⟨x.val, hlt⟩ hnh).1
      · have hxlt : x.val < N + 2 * M := x.isLt
        by_cases hev : (x.val - N) % 2 = 0
        · have hxA : x = dimerA N M ⟨(x.val - N) / 2, by omega⟩ := Fin.ext (by simp [dimerA]; omega)
          rw [hxA, hdeg_A]
        · have hxB : x = dimerB N M ⟨(x.val - N) / 2, by omega⟩ := Fin.ext (by simp [dimerB]; omega)
          rw [hxB, hdeg_B]; omega
    hub_deg := by
      intro q hq
      have hlt : q.val < N := by by_contra h; dsimp only [isHub'] at hq; rw [dif_neg h] at hq; exact Bool.noConfusion hq
      have hq_eq : q = origEmb N (2 * M) ⟨q.val, hlt⟩ := Fin.ext (by simp [origEmb_val])
      have hqh : G.isHub ⟨q.val, hlt⟩ = true := by simpa [isHub', hlt] using hq
      rw [hq_eq]; exact hdeg_hub ⟨q.val, hlt⟩ hqh
    hub_nbr_deg := by
      intro e he
      have hone : ∀ q w : Fin (N + 2 * M), isHub' q = true →
          ((e.u = q ∧ e.v = w) ∨ (e.u = w ∧ e.v = q)) → edgeDeg simHam.edges w ≤ 2 := by
        intro q w hq hinc
        rcases hhub_edge_char e he q w hq hinc with ⟨k, _, rfl⟩ | ⟨ek, hek, _, q0, w0, _, rfl, hq0, hw0, hend⟩
        · rw [hdeg_B]
        · have hnot_p : ∀ k : Fin M, w0 ≠ i0Of k ∧ w0 ≠ i1Of k := fun k =>
            ⟨fun h => hpaired_no_keep_hub k w0 (Or.inl h) ek hek q0 hq0 hend,
             fun h => hpaired_no_keep_hub k w0 (Or.inr h) ek hek q0 hq0 hend⟩
          have hle1 := (hdeg_nonhub_orig w0 hw0).2 hnot_p
          have hek_es : ek ∈ es := hsplit_perm.subset (List.mem_append_left _ hek)
          have hle2 : edgeDeg es w0 ≤ 2 := by
            rcases hend with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact hv ▸ (G.hub_nbr_deg ek hek_es).1 (hu ▸ hq0)
            · exact hu ▸ (G.hub_nbr_deg ek hek_es).2 (hv ▸ hq0)
          exact le_trans hle1 hle2
      exact ⟨fun hu => hone e.u e.v hu (Or.inl ⟨rfl, rfl⟩), fun hv => hone e.v e.u hv (Or.inr ⟨rfl, rfl⟩)⟩
    hub_nbr_unique := by
      intro e₁ he₁ e₂ he₂ w q₁ q₂ hq₁ hq₂ h1 h2
      rcases hhub_edge_char e₁ he₁ q₁ w hq₁ h1 with ⟨k₁, rfl, hw1⟩ | ⟨ek₁, hek₁, _, q0₁, w0₁, rfl, hw1, hq0₁, _, hend₁⟩ <;>
      rcases hhub_edge_char e₂ he₂ q₂ w hq₂ h2 with ⟨k₂, rfl, hw2⟩ | ⟨ek₂, hek₂, _, q0₂, w0₂, rfl, hw2, hq0₂, _, hend₂⟩
      · have hk : k₁ = k₂ := Fin.ext (by have := congrArg Fin.val (hw1.symm.trans hw2); simp [dimerB] at this; omega)
        subst hk; rfl
      · exfalso; exact (origEmb_ne_dimerB N M w0₂ k₁).symm (hw1.symm.trans hw2)
      · exfalso; exact origEmb_ne_dimerB N M w0₁ k₂ (hw1.symm.trans hw2)
      · have hw_eq : w0₁ = w0₂ := Fin.ext (by have := congrArg Fin.val (hw1.symm.trans hw2); simpa [origEmb_val] using this)
        subst hw_eq
        have hq_eq := G.hub_nbr_unique ek₁ (hsplit_perm.subset (List.mem_append_left _ hek₁))
          ek₂ (hsplit_perm.subset (List.mem_append_left _ hek₂)) w0₁ q0₁ q0₂ hq0₁ hq0₂ hend₁ hend₂
        rw [hq_eq]
    no_hub_triangle := by
      intro e₁ he₁ e₂ he₂ e₃ he₃ q w₁ w₂ hq hne h1 h2 h3
      -- Any `dimerB k` is ONLY adjacent to `dimerA k` and `origEmb (qOf k)`, neither of which can be the other neighbor of `q`!
      have hB_not_adj : ∀ (k : Fin M) (w : Fin (N + 2 * M)),
          w ≠ origEmb N (2 * M) (qOf k) →
          (∃ e ∈ simHam.edges, (e.u = origEmb N (2 * M) (qOf k) ∧ e.v = w) ∨ (e.u = w ∧ e.v = origEmb N (2 * M) (qOf k))) →
          ¬ ((e₃.u = dimerB N M k ∧ e₃.v = w) ∨ (e₃.u = w ∧ e₃.v = dimerB N M k)) := by
        intro k w hw_neq ⟨ew, hew, hew_end⟩ h3B
        -- From `e₃ ∈ simHam.edges` touching `dimerB k`, `w` must be `dimerA k` or `origEmb (qOf k)`.
        have hw_cases : w = dimerA N M k ∨ w = origEmb N (2 * M) (qOf k) := by
          have he3 := he₃
          rw [hsim_edges, List.mem_append, List.mem_append, List.mem_append] at he3
          rcases he3 with (h0 | h1') | (h2' | h3')
          · rcases List.mem_map.mp h0 with ⟨k', _, rfl⟩
            rcases h3B with ⟨h3a, rfl⟩ | ⟨rfl, h3b⟩
            · exfalso; exact dimerA_ne_dimerB' k' k h3a
            · have hk : k' = k := Fin.ext (by have := congrArg Fin.val h3b; simp [dimerB] at this; omega)
              subst hk; exact Or.inl rfl
          · rcases List.mem_flatMap.mp h1' with ⟨k', _, hk'⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
            rcases hk' with rfl | rfl | rfl
            · rcases h3B with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h (origEmb_ne_dimerB _ _ _ _)
              · exact absurd h (dimerA_ne_dimerB' k' k)
            · rcases h3B with ⟨h, _⟩ | ⟨_, h⟩
              · exact absurd h (origEmb_ne_dimerB _ _ _ _)
              · exact absurd h (dimerA_ne_dimerB' k' k)
            · rcases h3B with ⟨h, _⟩ | ⟨rfl, h⟩
              · exact absurd h (origEmb_ne_dimerB _ _ _ _)
              · have hk : k' = k := Fin.ext (by have := congrArg Fin.val h; simp [dimerB] at this; omega)
                subst hk; exact Or.inr rfl
          · rcases List.mem_map.mp h2' with ⟨ek, _, rfl⟩
            rcases h3B with ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (origEmb_ne_dimerB _ _ _ _)
          · rcases List.mem_map.mp h3' with ⟨k', _, rfl⟩
            rcases h3B with ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (origEmb_ne_dimerB _ _ _ _)
        rcases hw_cases with rfl | rfl
        · -- `dimerA k` is NEVER adjacent to hub `origEmb (qOf k)`!
          have hq_hub' : isHub' (origEmb N (2 * M) (qOf k)) = true := by rw [hisHub'_orig]; exact (hpair_props k).1
          rcases hhub_edge_char ew hew (origEmb N (2 * M) (qOf k)) (dimerA N M k) hq_hub' hew_end with
            ⟨k', _, hAB⟩ | ⟨_, _, _, _, w0, _, hAO, _, _, _⟩
          · exact dimerA_ne_dimerB' k k' hAB
          · exact (origEmb_ne_dimerA N M w0 k).symm hAO
        · exact hw_neq rfl
      rcases hhub_edge_char e₁ he₁ q w₁ hq h1 with ⟨k₁, rfl, rfl⟩ | ⟨ek₁, hek₁, _, q0₁, w0₁, rfl, rfl, hq0₁, _, hend₁⟩
      · exact hB_not_adj k₁ w₂ (by
          intro hq_eq; subst hq_eq; rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
          · exact e₂.hne (h2a.trans h2b.symm)
          · exact e₂.hne (h2a.trans h2b.symm)) ⟨e₂, he₂, h2⟩ h3
      · rcases hhub_edge_char e₂ he₂ (origEmb N (2 * M) q0₁) w₂ hq h2 with
          ⟨k₂, hq_eq, rfl⟩ | ⟨ek₂, hek₂, _, q0₂, w0₂, hq_eq, rfl, hq0₂, _, hend₂⟩
        · rw [hq_eq] at h1
          exact hB_not_adj k₂ (origEmb N (2 * M) w0₁) (by
            intro hw_eq; rw [hw_eq] at h1; rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
            · exact e₁.hne (h1a.trans h1b.symm)
            · exact e₁.hne (h1a.trans h1b.symm)) ⟨e₁, he₁, h1⟩ (Or.symm h3)
        · -- Both `ek₁, ek₂ ∈ keepEdges` incident to hub `q0₁ = q0₂`!
          -- Impossible because `(pairUp (hubInc q0₁)).2.length ≤ 1`!
          have hq12 : q0₁ = q0₂ := Fin.ext (by have := congrArg Fin.val hq_eq; simpa [origEmb_val] using this)
          subst hq12
          have hin_rem : ∀ ek ∈ keepEdges,
              (ek.u = q0₁ ∨ ek.v = q0₁) → ek ∈ (pairUp (hubInc q0₁)).2 := by
            intro ek hek hinc
            rcases List.mem_append.mp hek with hnh | hfl
            · have hf := List.mem_filter.mp hnh
              rcases hinc with rfl | rfl <;> simp [hq0₁] at hf
            · rcases List.mem_flatMap.mp hfl with ⟨q', _, hq'⟩
              have hmem_q' := (pairUp_spec (hubInc q')).2.2.subset (List.mem_append_left _ hq')
              dsimp only [hubInc] at hmem_q'
              split_ifs at hmem_q' with hq't
              · have hf := List.mem_filter.mp hmem_q'
                have hqq' : q' = q0₁ := by
                  rcases of_decide_eq_true hf.2 with rfl | rfl <;> rcases hinc with h | h
                  · exact h
                  · exact absurd ⟨hq't, h ▸ hq0₁⟩ (G.hub_no_adj ek hf.1)
                  · exact absurd ⟨h ▸ hq0₁, hq't⟩ (G.hub_no_adj ek hf.1)
                  · exact h
                subst hqq'; exact hq'
              · cases hmem_q'
          have hm1 : ek₁ ∈ (pairUp (hubInc q0₁)).2 := hin_rem ek₁ hek₁ (by rcases hend₁ with ⟨hu, _⟩ | ⟨_, hv⟩; exact Or.inl hu; exact Or.inr hv)
          have hm2 : ek₂ ∈ (pairUp (hubInc q0₁)).2 := hin_rem ek₂ hek₂ (by rcases hend₂ with ⟨hu, _⟩ | ⟨_, hv⟩; exact Or.inl hu; exact Or.inr hv)
          have hle1 : (pairUp (hubInc q0₁)).2.length ≤ 1 := (pairUp_spec (hubInc q0₁)).2.1
          have hek_eq : ek₁ = ek₂ := by
            cases hrem : (pairUp (hubInc q0₁)).2 with
            | nil => rw [hrem] at hm1; cases hm1
            | cons a tl =>
                rw [hrem] at hle1 hm1 hm2
                have htl : tl = [] := by simpa using hle1
                subst htl; simp at hm1 hm2; exact hm1.trans hm2.symm
          subst hek_eq
          have hw_eq : w0₁ = w0₂ := by
            rcases hend₁ with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases hend₂ with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
            · exact hv1.symm.trans hv2
            · exact absurd (hu1.trans hv2.symm) ek₁.hne
            · exact absurd (hu2.trans hv1.symm) ek₁.hne
            · exact hu1.symm.trans hu2
          exact hne (by rw [hw_eq])
  }
  -- Target matrix equality: `(parallelDimerTargetHam H_keep gs).toMatrix = G.base.ham.toMatrix`!
  have htgt_mat : (parallelDimerTargetHam H_keep gs).toMatrix = G.base.ham.toMatrix := by
    unfold parallelDimerTargetHam SignedHeisHam.toMatrix
    change _ + edgeListMat _ = _ + edgeListMat _
    congr 1
    rw [edgeListMat_append keepEdges, ← edgeListMat_perm hsplit_perm, edgeListMat_append keepEdges]
    congr 1
    have hfl_eq : ((List.finRange M).flatMap fun k => (gs k).targetEdges) =
        (List.finRange M).flatMap fun k =>
          [ ⟨i0Of k, qOf k, hi0_ne_q k, lam0Of k * 1⟩, ⟨i1Of k, qOf k, hi1_ne_q k, lam1Of k * 1⟩ ] := rfl
    rw [hfl_eq, edgeListMat_flatMap_finRange]
    have hrhs : edgeListMat (hubPairs.flatMap fun t => [t.2.1, t.2.2]) =
        ∑ k : Fin M, edgeListMat [hubPairs[k.val].2.1, hubPairs[k.val].2.2] := by
      have hm : hubPairs = (List.finRange M).map fun k => hubPairs[k.val] := by
        apply List.ext_getElem (by simp [M]); intro i hi _; simp
      conv_lhs => rw [hm]
      rw [List.flatMap_map]
      exact edgeListMat_flatMap_finRange (fun k : Fin M => [hubPairs[k.val].2.1, hubPairs[k.val].2.2])
    rw [hrhs]
    refine Finset.sum_congr rfl fun k _ => ?_
    have he_mat : ∀ e ∈ es, (e.u = qOf k ∨ e.v = qOf k) →
        (e.w : ℂ) • heisenberg N (nbrOf (qOf k) e) (qOf k) = (e.w : ℂ) • heisenberg N e.u e.v := by
      intro e _ hinc; unfold nbrOf; split_ifs with hu
      · rw [← hu, heisenberg_symm e.hne]
      · rcases hinc with h1 | h2
        · exact absurd h1 hu
        · rw [← h2]
    have hp := hpair_props k
    have h1 := he_mat _ hp.2.1 hp.2.2.2.1
    have h2 := he_mat _ hp.2.2.1 hp.2.2.2.2.1
    simp only [edgeListMat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_one]
    dsimp only [i0Of, i1Of, lam0Of, lam1Of]
    split_ifs
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
  -- Polynomial `totNorm` bound via `parallelDimerSimHam_totNorm_le` with `C_Λ = 20`!
  obtain ⟨B, hB_def⟩ : ∃ x : ℝ, x = G.base.ham.totNorm + (G.base.ham.edges.length : ℝ) + 1 / ε + ε + 1 := ⟨_, rfl⟩
  have hG0 := G.base.ham.totNorm_nonneg
  have hE0 : (0 : ℝ) ≤ (G.base.ham.edges.length : ℝ) := Nat.cast_nonneg _
  have hinv0 : (0 : ℝ) < 1 / ε := by positivity
  have hB1 : 1 ≤ B := by linarith only [hB_def, hG0, hE0, hinv0, hε]
  have hB_le_B2 : B ≤ B ^ 2 := by nlinarith only [hB1]
  have hM_le_E : (M : ℝ) ≤ (G.base.ham.edges.length : ℝ) := by exact_mod_cast (by change keepEdges.length + 2 * M = G.base.ham.edges.length at hlen_split; omega : M ≤ G.base.ham.edges.length)
  have hM_le_B : (M : ℝ) ≤ B := by linarith only [hM_le_E, hB_def, hG0, hinv0, hε]
  have hsum_lam : ∑ k : Fin M, (3 * |lam0Of k| + 3 * |lam1Of k|) ≤ G.base.ham.totNorm := by
    have hperm_sum : ((keepEdges ++ hubPairs.flatMap fun t => [t.2.1, t.2.2]).map fun e => 3 * |e.w|).sum =
        (G.base.ham.edges.map fun e => 3 * |e.w|).sum := (hsplit_perm.map _).sum_eq
    rw [List.map_append, List.sum_append] at hperm_sum
    have hk_nn : 0 ≤ (keepEdges.map fun e => 3 * |e.w|).sum :=
      List.sum_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨e, _, rfl⟩; positivity
    have hfl_sum : ((hubPairs.flatMap fun t => [t.2.1, t.2.2]).map fun e => 3 * |e.w|).sum =
        ∑ k : Fin M, (3 * |lam0Of k| + 3 * |lam1Of k|) := by
      have hm : hubPairs = (List.finRange M).map fun k => hubPairs[k.val] := by
        apply List.ext_getElem (by simp [M]); intro i hi _; simp
      conv_lhs => rw [hm]
      rw [List.flatMap_map, List.map_flatMap, list_sum_flatMap, ← List.sum_ofFn]
      congr 1; apply List.ext_getElem (by simp)
      intro i hi _
      have hiM : i < M := by simpa using hi
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change 3 * |(hubPairs[i]'hiM).2.1.w| + 3 * |(hubPairs[i]'hiM).2.2.w| =
        3 * |lam0Of ⟨i, hiM⟩| + 3 * |lam1Of ⟨i, hiM⟩|
      dsimp only [lam0Of, lam1Of]; split_ifs <;> ring
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm
    linarith only [hperm_sum, hk_nn, hfl_sum, abs_nonneg G.base.ham.const]
  have hsum_abs_le : ∑ k : Fin M, (|lam0Of k| + |lam1Of k|) ≤ G.base.ham.totNorm := by
    have h3 : 3 * ∑ k : Fin M, (|lam0Of k| + |lam1Of k|) = ∑ k : Fin M, (3 * |lam0Of k| + 3 * |lam1Of k|) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have hnn : 0 ≤ ∑ k : Fin M, (|lam0Of k| + |lam1Of k|) := Finset.sum_nonneg fun k _ => by positivity
    linarith only [h3, hsum_lam, hnn]
  have hvm_le : (parallelDimerVmHam gs).totNorm ≤ 20 * B ^ 2 := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVmHam
    simp only [abs_zero, zero_add]
    rw [List.map_flatMap, list_sum_flatMap]
    have hmap : ((List.finRange M).map fun k => ((gs k).vmEdges k).map (fun e => 3 * |e.w|) |>.sum) =
        List.ofFn fun k : Fin M => (3 * |lam0Of k| + 3 * |lam1Of k|) + 3 := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp [gs, DimerGadget.vmEdges]; ring
    change ((List.finRange M).map fun k => ((gs k).vmEdges k).map (fun e => 3 * |e.w|) |>.sum).sum ≤ 20 * B ^ 2
    rw [hmap, List.sum_ofFn, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hG_le_B : G.base.ham.totNorm ≤ B := by linarith only [hB_def, hE0, hinv0, hε]
    nlinarith only [hsum_lam, hG_le_B, hM_le_B, hB_le_B2]
  have hve_le : (parallelDimerVeHam H_keep gs).totNorm ≤ 20 * B ^ 2 := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerVeHam
    dsimp only [H_keep]
    have hconst_le : |G.base.ham.const| ≤ G.base.ham.totNorm := by
      unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm
      have hnn : 0 ≤ (G.base.ham.edges.map fun e => 3 * |e.w|).sum :=
        List.sum_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨e, _, rfl⟩; positivity
      linarith only [hnn]
    have hsq_le : ∑ k : Fin M, (lam0Of k ^ 2 + lam1Of k ^ 2) ≤ G.base.ham.totNorm ^ 2 := by
      have h1 : ∀ k : Fin M, lam0Of k ^ 2 + lam1Of k ^ 2 ≤ (|lam0Of k| + |lam1Of k|) ^ 2 := fun k => by
        have h0 := abs_nonneg (lam0Of k); have h1 := abs_nonneg (lam1Of k)
        have s0 : lam0Of k ^ 2 = |lam0Of k| ^ 2 := (sq_abs _).symm
        have s1 : lam1Of k ^ 2 = |lam1Of k| ^ 2 := (sq_abs _).symm
        nlinarith only [h0, h1, s0, s1]
      calc ∑ k : Fin M, (lam0Of k ^ 2 + lam1Of k ^ 2)
          ≤ ∑ k : Fin M, (|lam0Of k| + |lam1Of k|) ^ 2 := Finset.sum_le_sum fun k _ => h1 k
        _ ≤ (∑ k : Fin M, (|lam0Of k| + |lam1Of k|)) ^ 2 :=
            sum_sq_le_sq_sum_nn Finset.univ _ (fun k _ => by positivity)
        _ ≤ G.base.ham.totNorm ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => by positivity) hsum_abs_le 2
    have hss_le : |∑ k : Fin M, (gs k).selfShift| ≤ (3 / 2 : ℝ) * G.base.ham.totNorm ^ 2 + (3 / 2 : ℝ) * (M : ℝ) := by
      have hss_eq : ∑ k : Fin M, (gs k).selfShift =
          (3 / 2 : ℝ) * ((∑ k : Fin M, (lam0Of k ^ 2 + lam1Of k ^ 2)) + (M : ℝ)) := by
        have h1 : ∀ k : Fin M, (gs k).selfShift = (3 / 2 : ℝ) * ((lam0Of k ^ 2 + lam1Of k ^ 2) + 1) := fun k => by
          simp [gs, DimerGadget.selfShift]
        simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hss_eq, abs_of_nonneg (by positivity)]
      linarith only [hsq_le]
    have hkeep_edge_le : (keepEdges.map fun e => 3 * |e.w|).sum ≤ G.base.ham.totNorm := by
      have hperm_sum : ((keepEdges ++ hubPairs.flatMap fun t => [t.2.1, t.2.2]).map fun e => 3 * |e.w|).sum =
          (G.base.ham.edges.map fun e => 3 * |e.w|).sum := (hsplit_perm.map _).sum_eq
      rw [List.map_append, List.sum_append] at hperm_sum
      have hnn : 0 ≤ ((hubPairs.flatMap fun t => [t.2.1, t.2.2]).map fun e => 3 * |e.w|).sum :=
        List.sum_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨e, _, rfl⟩; positivity
      unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm; linarith only [hperm_sum, hnn, abs_nonneg G.base.ham.const]
    have hve_edge_le : (((List.finRange M).flatMap fun k => (gs k).veEdges).map fun e => 3 * |e.w|).sum ≤
        3 * G.base.ham.totNorm ^ 2 := by
      rw [List.map_flatMap, list_sum_flatMap]
      have hmap : ((List.finRange M).map fun k => ((gs k).veEdges.map fun e => 3 * |e.w|).sum) =
          List.ofFn fun k : Fin M => 3 * (|lam0Of k| * |lam1Of k|) := by
        apply List.ext_getElem (by simp)
        intro i hi _; simp [gs, DimerGadget.veEdges, abs_mul]
      change ((List.finRange M).map fun k => ((gs k).veEdges.map fun e => 3 * |e.w|).sum).sum ≤ 3 * G.base.ham.totNorm ^ 2
      rw [hmap, List.sum_ofFn, ← Finset.mul_sum]
      have hprod : ∑ k : Fin M, |lam0Of k| * |lam1Of k| ≤ ∑ k : Fin M, (lam0Of k ^ 2 + lam1Of k ^ 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h0 : 0 ≤ (|lam0Of k| - |lam1Of k|) ^ 2 := sq_nonneg _
        have s0 : lam0Of k ^ 2 = |lam0Of k| ^ 2 := (sq_abs _).symm
        have s1 : lam1Of k ^ 2 = |lam1Of k| ^ 2 := (sq_abs _).symm
        nlinarith only [h0, s0, s1]
      linarith only [hprod, hsq_le]
    have hmap_lift : (((keepEdges ++ (List.finRange M).flatMap fun k => (gs k).veEdges).map
        (SignedHeisEdge.liftOrig (M := M))).map fun e => 3 * |e.w|).sum =
        (keepEdges.map fun e => 3 * |e.w|).sum +
        (((List.finRange M).flatMap fun k => (gs k).veEdges).map fun e => 3 * |e.w|).sum := by
      rw [List.map_map, List.map_append, List.sum_append]; rfl
    change |G.base.ham.const + ∑ k : Fin M, (gs k).selfShift| +
      (((keepEdges ++ (List.finRange M).flatMap fun k => (gs k).veEdges).map
        (SignedHeisEdge.liftOrig (M := M))).map fun e => 3 * |e.w|).sum ≤ 20 * B ^ 2
    rw [hmap_lift]
    have htri := abs_add_le G.base.ham.const (∑ k : Fin M, (gs k).selfShift)
    have hG_le_B : G.base.ham.totNorm ≤ B := by linarith only [hB_def, hE0, hinv0, hε]
    have hG2_le_B2 : G.base.ham.totNorm ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hG0 hG_le_B 2
    nlinarith only [htri, hconst_le, hss_le, hkeep_edge_le, hve_edge_le, hG_le_B, hG2_le_B2, hM_le_B, hB_le_B2]
  have htgt_le : (parallelDimerTargetHam H_keep gs).totNorm ≤ 20 * B ^ 2 := by
    unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm parallelDimerTargetHam
    dsimp only [H_keep]
    change |G.base.ham.const| + ((keepEdges ++ (List.finRange M).flatMap fun k => (gs k).targetEdges).map fun e => 3 * |e.w|).sum ≤ 20 * B ^ 2
    rw [List.map_append, List.sum_append, List.map_flatMap, list_sum_flatMap]
    have hmap : ((List.finRange M).map fun k => ((gs k).targetEdges.map fun e => 3 * |e.w|).sum) =
        List.ofFn fun k : Fin M => 3 * |lam0Of k| + 3 * |lam1Of k| := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp [gs, DimerGadget.targetEdges]
    change |G.base.ham.const| + ((keepEdges.map fun e => 3 * |e.w|).sum +
        ((List.finRange M).map fun k => ((gs k).targetEdges.map fun e => 3 * |e.w|).sum).sum) ≤ 20 * B ^ 2
    rw [hmap, List.sum_ofFn]
    have hkeep_edge_le : (keepEdges.map fun e => 3 * |e.w|).sum ≤ G.base.ham.totNorm := by
      have hperm_sum : ((keepEdges ++ hubPairs.flatMap fun t => [t.2.1, t.2.2]).map fun e => 3 * |e.w|).sum =
          (G.base.ham.edges.map fun e => 3 * |e.w|).sum := (hsplit_perm.map _).sum_eq
      rw [List.map_append, List.sum_append] at hperm_sum
      have hnn : 0 ≤ ((hubPairs.flatMap fun t => [t.2.1, t.2.2]).map fun e => 3 * |e.w|).sum :=
        List.sum_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨e, _, rfl⟩; positivity
      unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm; linarith only [hperm_sum, hnn, abs_nonneg G.base.ham.const]
    have hconst_le : |G.base.ham.const| ≤ G.base.ham.totNorm := by
      unfold SignedHeisHam.totNorm SignedHeisHam.edgeNorm
      have hnn : 0 ≤ (G.base.ham.edges.map fun e => 3 * |e.w|).sum :=
        List.sum_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨e, _, rfl⟩; positivity
      linarith only [hnn]
    have hG_le_B : G.base.ham.totNorm ≤ B := by linarith only [hB_def, hE0, hinv0, hε]
    nlinarith only [hconst_le, hkeep_edge_le, hsum_lam, hG_le_B, hB_le_B2]
  have htot : simHam.totNorm ≤ (3 * 10 ^ 17 : ℝ) * B ^ 16 := by
    have hsim_le := parallelDimerSimHam_totNorm_le H_keep gs hε hB1 (by norm_num : (1 : ℝ) ≤ 20)
      hM_le_B (by linarith only [hB_def, hG0, hE0, hε])
      (by linarith only [hB_def, hG0, hE0, hinv0]) hvm_le hve_le htgt_le
    rw [← hΔ_def] at hsim_le
    have hcoef : (2 * 10 ^ 8 : ℝ) * (20 : ℝ) ^ 7 ≤ (3 * 10 ^ 17 : ℝ) := by norm_num
    have hB16_nn : 0 ≤ B ^ 16 := by positivity
    exact le_trans hsim_le (mul_le_mul_of_nonneg_right hcoef hB16_nn)
  have herr : |groundEnergy simHam.toMatrix - groundEnergy G.base.ham.toMatrix| ≤ ε := by
    have hbdl := parallel_dimer_bdl_simulation H_keep gs hε
    dsimp only at hbdl
    rw [← hΔ_def, htgt_mat] at hbdl
    exact hbdl
  refine ⟨G', ?_, hedges_len, ?_, herr⟩
  · change N + 2 * M ≤ N + G.base.ham.edges.length
    change keepEdges.length + 2 * M = G.base.ham.edges.length at hlen_split
    omega
  · rw [← hB_def]; exact htot

/-- Radius recurrence across `k` parallel `fork` rounds: `R ↦ 10 * R + 2`. -/
def forkRadius : ℕ → ℕ → ℕ
  | 0, R => R
  | k + 1, R => forkRadius k (10 * R + 2)

/-- Polynomial norm recurrence across `k` parallel `fork` rounds. -/
def polyIterFork : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => polyIterFork k ((3 : ℝ) ^ k * ((3 * 10 ^ 17 : ℝ) * x ^ 16) + x)

lemma polyIterFork_mono : ∀ (k : ℕ) {x y : ℝ}, 0 ≤ x → x ≤ y → polyIterFork k x ≤ polyIterFork k y
  | 0, _, _, _, hxy => hxy
  | k + 1, x, y, hx, hxy => by
      dsimp only [polyIterFork]
      have hx16 : x ^ 16 ≤ y ^ 16 := pow_le_pow_left₀ hx hxy 16
      have h1 : 0 ≤ (3 : ℝ) ^ k * ((3 * 10 ^ 17 : ℝ) * x ^ 16) + x := by positivity
      have h2 : (3 : ℝ) ^ k * ((3 * 10 ^ 17 : ℝ) * x ^ 16) + x ≤
          (3 : ℝ) ^ k * ((3 * 10 ^ 17 : ℝ) * y ^ 16) + y := by
        have hm := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hx16 (by norm_num : (0 : ℝ) ≤ (3 * 10 ^ 17 : ℝ)))
          (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ k)
        linarith only [hm, hxy]
      exact polyIterFork_mono k h1 h2

lemma polyIterFork_le_monomial : ∀ (k : ℕ), ∃ C : ℝ, 0 < C ∧
    ∀ {x : ℝ}, 1 ≤ x → polyIterFork k x ≤ C * x ^ (16 ^ k)
  | 0 => ⟨1, by norm_num, fun {x} _ => by simp [polyIterFork]⟩
  | k + 1 => by
      obtain ⟨Ck, hCk, ih⟩ := polyIterFork_le_monomial k
      let K : ℝ := (3 : ℝ) ^ k * (3 * 10 ^ 17 : ℝ) + 1
      have hK_pos : 0 < K := by positivity
      refine ⟨Ck * K ^ (16 ^ k), by positivity, fun {x} hx1 => ?_⟩
      dsimp only [polyIterFork]
      have hx16 : x ≤ x ^ 16 := by
        have h15 : (1 : ℝ) ≤ x ^ 15 := one_le_pow₀ hx1
        have h16 : x ^ 16 = x * x ^ 15 := by ring
        nlinarith only [hx1, h15, h16]
      have hstep : (3 : ℝ) ^ k * ((3 * 10 ^ 17 : ℝ) * x ^ 16) + x ≤ K * x ^ 16 := by
        dsimp only [K]; nlinarith only [hx16]
      have hnn : 0 ≤ (3 : ℝ) ^ k * ((3 * 10 ^ 17 : ℝ) * x ^ 16) + x := by positivity
      have hK_ge1 : 1 ≤ K := by dsimp only [K]; linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ k * (3 * 10 ^ 17 : ℝ) by positivity]
      have hKx_ge1 : 1 ≤ K * x ^ 16 := by nlinarith [one_le_pow₀ hx1 (n := 16)]
      calc polyIterFork k ((3 : ℝ) ^ k * ((3 * 10 ^ 17 : ℝ) * x ^ 16) + x)
          ≤ polyIterFork k (K * x ^ 16) := polyIterFork_mono k hnn hstep
        _ ≤ Ck * (K * x ^ 16) ^ (16 ^ k) := ih hKx_ge1
        _ = (Ck * K ^ (16 ^ k)) * x ^ (16 ^ (k + 1)) := by
              rw [mul_pow, ← pow_mul, pow_succ', mul_assoc]

/-- Iterated `k`-round parallel `fork` reduction: drops hub degree `2^k ↦ 1`. -/
theorem starSplit_fork_iter : ∀ (k R : ℕ) (G : StarSplitGraph R (2 ^ k)) {ε : ℝ} (_ : 0 < ε),
    ∃ G' : StarSplitGraph (forkRadius k R) 1,
      G'.base.N ≤ G.base.N + (3 ^ k - 1) * G.base.ham.edges.length ∧
      G'.base.ham.edges.length ≤ 3 ^ k * G.base.ham.edges.length ∧
      G'.base.ham.totNorm ≤ polyIterFork k ((3 : ℝ) ^ k *
        (G.base.ham.totNorm + (G.base.ham.edges.length : ℝ) + ((k : ℝ) + 1) / ε + ε + 1)) ∧
      |groundEnergy G'.base.ham.toMatrix - groundEnergy G.base.ham.toMatrix| ≤ ε
  | 0, R, G, ε, hε => by
      refine ⟨G, by simp, by simp, ?_, by simp [hε.le]⟩
      dsimp only [polyIterFork]; simp only [pow_zero, Nat.cast_zero, zero_add, one_mul]
      have h1 : (0 : ℝ) ≤ (G.base.ham.edges.length : ℝ) := Nat.cast_nonneg _
      have h2 : 0 < 1 / ε := by positivity
      linarith only [h1, h2, hε]
  | k + 1, R, G, ε, hε => by
      have hε_step : 0 < ε / ((k : ℝ) + 2) := by positivity
      have hε_rem : 0 < ε * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by positivity
      obtain ⟨G1, hN1, hE1, hnorm1, herr1⟩ := starSplit_fork_step G hε_step
      have hD1 : (2 ^ (k + 1) + 1) / 2 = 2 ^ k := by
        rw [pow_succ]; omega
      let G1' : StarSplitGraph (10 * R + 2) (2 ^ k) := {
        base := G1.base
        isHub := G1.isHub
        hub_no_adj := G1.hub_no_adj
        nonhub_deg := G1.nonhub_deg
        hub_deg := fun q hq => by have := G1.hub_deg q hq; omega
        hub_nbr_deg := G1.hub_nbr_deg
        hub_nbr_unique := G1.hub_nbr_unique
        no_hub_triangle := G1.no_hub_triangle
      }
      obtain ⟨G2, hN2, hE2, hnorm2, herr2⟩ := starSplit_fork_iter k (10 * R + 2) G1' hε_rem
      dsimp only [G1'] at hN2 hE2 hnorm2 herr2
      refine ⟨G2, ?_, ?_, ?_, ?_⟩
      · have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
        have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
        have hcalc : G2.base.N ≤ G.base.N + G.base.ham.edges.length + (3 ^ k - 1) * (3 * G.base.ham.edges.length) := by
          have := Nat.mul_le_mul_left (3 ^ k - 1) hE1; omega
        have hcoef : 1 + (3 ^ k - 1) * 3 ≤ 3 ^ (k + 1) - 1 := by omega
        have hmul : G.base.ham.edges.length + (3 ^ k - 1) * (3 * G.base.ham.edges.length) =
            (1 + (3 ^ k - 1) * 3) * G.base.ham.edges.length := by ring
        have hle := Nat.mul_le_mul_right G.base.ham.edges.length hcoef
        omega
      · have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
        calc G2.base.ham.edges.length ≤ 3 ^ k * G1.base.ham.edges.length := hE2
          _ ≤ 3 ^ k * (3 * G.base.ham.edges.length) := Nat.mul_le_mul_left _ hE1
          _ = 3 ^ (k + 1) * G.base.ham.edges.length := by rw [h3]; ring
      · obtain ⟨B, hB_def⟩ : ∃ x : ℝ,
            x = (3 : ℝ) ^ (k + 1) * (G.base.ham.totNorm + (G.base.ham.edges.length : ℝ) +
              (((k + 1 : ℕ) : ℝ) + 1) / ε + ε + 1) := ⟨_, rfl⟩
        rw [← hB_def]; dsimp only [polyIterFork]
        have h3k_pos : (0 : ℝ) ≤ (3 : ℝ) ^ k := by positivity
        have h3k1 : (1 : ℝ) ≤ (3 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
        have hG0 := G.base.ham.totNorm_nonneg
        have hE0 : (0 : ℝ) ≤ (G.base.ham.edges.length : ℝ) := Nat.cast_nonneg _
        have hinv0 : (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 1) / ε := by positivity
        have hstep_base : G.base.ham.totNorm + (G.base.ham.edges.length : ℝ) +
            1 / (ε / ((k : ℝ) + 2)) + ε / ((k : ℝ) + 2) + 1 ≤ B := by
          have hinv : 1 / (ε / ((k : ℝ) + 2)) = (((k + 1 : ℕ) : ℝ) + 1) / ε := by push_cast; field_simp; ring
          have heps_le : ε / ((k : ℝ) + 2) ≤ ε :=
            div_le_self hε.le (by have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith only [hk0])
          have h1 : G.base.ham.totNorm + (G.base.ham.edges.length : ℝ) +
              (((k + 1 : ℕ) : ℝ) + 1) / ε + ε + 1 ≤ B := by
            rw [hB_def]; exact le_mul_of_one_le_left (by linarith only [hG0, hE0, hinv0, hε]) h3k1
          rw [hinv]; linarith only [heps_le, h1]
        have hG1_le : G1.base.ham.totNorm ≤ (3 * 10 ^ 17 : ℝ) * B ^ 16 := by
          have hnn : 0 ≤ G.base.ham.totNorm + (G.base.ham.edges.length : ℝ) +
              1 / (ε / ((k : ℝ) + 2)) + ε / ((k : ℝ) + 2) + 1 := by
            have h2 : 0 < 1 / (ε / ((k : ℝ) + 2)) := by positivity
            linarith only [hG0, hE0, h2, hε_step]
          exact le_trans hnorm1 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hstep_base 16) (by positivity))
        have hB1_le : (3 : ℝ) ^ k * (G1.base.ham.totNorm + (G1.base.ham.edges.length : ℝ) +
              ((k : ℝ) + 1) / (ε * ((k : ℝ) + 1) / ((k : ℝ) + 2)) +
              ε * ((k : ℝ) + 1) / ((k : ℝ) + 2) + 1) ≤
            (3 : ℝ) ^ k * ((3 * 10 ^ 17 : ℝ) * B ^ 16) + B := by
          have hinv2 : ((k : ℝ) + 1) / (ε * ((k : ℝ) + 1) / ((k : ℝ) + 2)) = (((k + 1 : ℕ) : ℝ) + 1) / ε := by
            have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
            have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
            push_cast; field_simp [hk1, hk2, hε.ne']; ring
          have heps2 : ε * ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ ε := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]; nlinarith only [hε]
          have hE1' : (G1.base.ham.edges.length : ℝ) ≤ 3 * (G.base.ham.edges.length : ℝ) := by exact_mod_cast hE1
          have h3pow : (3 : ℝ) ^ (k + 1) = (3 : ℝ) ^ k * 3 := by ring
          have h1 : (3 : ℝ) ^ k * ((G1.base.ham.edges.length : ℝ) + (((k + 1 : ℕ) : ℝ) + 1) / ε +
              ε * ((k : ℝ) + 1) / ((k : ℝ) + 2) + 1) ≤ B := by
            rw [hB_def, h3pow]
            have hinner : (G1.base.ham.edges.length : ℝ) + (((k + 1 : ℕ) : ℝ) + 1) / ε +
                ε * ((k : ℝ) + 1) / ((k : ℝ) + 2) + 1 ≤
                3 * (G.base.ham.totNorm + (G.base.ham.edges.length : ℝ) + (((k + 1 : ℕ) : ℝ) + 1) / ε + ε + 1) := by
              linarith only [hE1', heps2, hG0, hinv0, hε]
            have hmul := mul_le_mul_of_nonneg_left hinner h3k_pos
            linarith only [hmul]
          have h2 := mul_le_mul_of_nonneg_left hG1_le h3k_pos
          rw [hinv2]; linarith only [h1, h2]
        have hB1_nn : 0 ≤ (3 : ℝ) ^ k * (G1.base.ham.totNorm + (G1.base.ham.edges.length : ℝ) +
              ((k : ℝ) + 1) / (ε * ((k : ℝ) + 1) / ((k : ℝ) + 2)) +
              ε * ((k : ℝ) + 1) / ((k : ℝ) + 2) + 1) := by
          have h0 := G1.base.ham.totNorm_nonneg
          have h1 : (0 : ℝ) ≤ (G1.base.ham.edges.length : ℝ) := Nat.cast_nonneg _
          have h2 : 0 ≤ ((k : ℝ) + 1) / (ε * ((k : ℝ) + 1) / ((k : ℝ) + 2)) := by positivity
          exact mul_nonneg h3k_pos (by linarith only [h0, h1, h2, hε_rem])
        exact le_trans hnorm2 (polyIterFork_mono k hB1_nn hB1_le)
      · have h1 := abs_le.mp herr1
        have h2 := abs_le.mp herr2
        have hsum : ε / ((k : ℝ) + 2) + ε * ((k : ℝ) + 1) / ((k : ℝ) + 2) = ε := by
          have hne : ((k : ℝ) + 2) ≠ 0 := by positivity
          field_simp [hne]; ring
        exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, hsum], by linarith only [h1.2, h2.2, hsum]⟩

/-- Number of parallel `fork` rounds needed to drop degree `(2 * R + 1) ^ 2` to `≤ 1`. -/
def deg3Rounds (R : ℕ) : ℕ := Nat.clog 2 ((2 * R + 1) ^ 2)

/-- Final `L_∞` grid radius after `reduceDegToThree` (depends ONLY on `R`). -/
def deg3Radius (R : ℕ) : ℕ := forkRadius (deg3Rounds R) ((2 * R + 5) * R)

/-- Explicit polynomial norm bound for `reduceDegToThree` as a function of `R` and `B`. -/
def deg3NormBound (R : ℕ) (B : ℝ) : ℝ :=
  polyIterFork (deg3Rounds R) ((3 : ℝ) ^ (deg3Rounds R) *
    ((2 * 10 ^ 13 : ℝ) * (2 * B) ^ 16 + (2 * (deg3Rounds R : ℝ) + 7) * B))

lemma deg3NormBound_poly (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ}, 1 ≤ B →
      deg3NormBound R B ≤ C * B ^ (16 ^ (deg3Rounds R + 1)) := by
  obtain ⟨Ck, hCk, hmono⟩ := polyIterFork_le_monomial (deg3Rounds R)
  let K : ℝ := (3 : ℝ) ^ (deg3Rounds R) * ((2 * 10 ^ 13 : ℝ) * 2 ^ 16 + (2 * (deg3Rounds R : ℝ) + 7))
  have hK_ge1 : 1 ≤ K := by
    have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (deg3Rounds R) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
    have hR0 : (0 : ℝ) ≤ (deg3Rounds R : ℝ) := Nat.cast_nonneg _
    have hinner : (1 : ℝ) ≤ (2 * 10 ^ 13 : ℝ) * 2 ^ 16 + (2 * (deg3Rounds R : ℝ) + 7) := by linarith
    dsimp only [K]; nlinarith only [h3, hinner]
  have hK_pos : 0 < K := by linarith only [hK_ge1]
  refine ⟨Ck * K ^ (16 ^ (deg3Rounds R)), by positivity, fun {B} hB1 => ?_⟩
  unfold deg3NormBound
  have hB16 : B ≤ B ^ 16 := by
    have h15 : (1 : ℝ) ≤ B ^ 15 := one_le_pow₀ hB1
    have h16 : B ^ 16 = B * B ^ 15 := by ring
    nlinarith only [hB1, h15, h16]
  have harg_le : (3 : ℝ) ^ (deg3Rounds R) *
      ((2 * 10 ^ 13 : ℝ) * (2 * B) ^ 16 + (2 * (deg3Rounds R : ℝ) + 7) * B) ≤ K * B ^ 16 := by
    have h2B : (2 * B) ^ 16 = 2 ^ 16 * B ^ 16 := mul_pow 2 B 16
    have h3nn : (0 : ℝ) ≤ (3 : ℝ) ^ (deg3Rounds R) := by positivity
    have hc_nn : (0 : ℝ) ≤ 2 * (deg3Rounds R : ℝ) + 7 := by positivity
    have hmul : (2 * (deg3Rounds R : ℝ) + 7) * B ≤ (2 * (deg3Rounds R : ℝ) + 7) * B ^ 16 :=
      mul_le_mul_of_nonneg_left hB16 hc_nn
    have hinner : (2 * 10 ^ 13 : ℝ) * (2 * B) ^ 16 + (2 * (deg3Rounds R : ℝ) + 7) * B ≤
        ((2 * 10 ^ 13 : ℝ) * 2 ^ 16 + (2 * (deg3Rounds R : ℝ) + 7)) * B ^ 16 := by
      rw [h2B]; linarith only [hmul]
    dsimp only [K]; conv_rhs => rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hinner h3nn
  have harg_nn : 0 ≤ (3 : ℝ) ^ (deg3Rounds R) *
      ((2 * 10 ^ 13 : ℝ) * (2 * B) ^ 16 + (2 * (deg3Rounds R : ℝ) + 7) * B) := by positivity
  have hKB1 : 1 ≤ K * B ^ 16 := by
    have hB16_1 : (1 : ℝ) ≤ B ^ 16 := one_le_pow₀ hB1
    nlinarith only [hK_ge1, hB16_1]
  calc polyIterFork (deg3Rounds R) ((3 : ℝ) ^ (deg3Rounds R) *
          ((2 * 10 ^ 13 : ℝ) * (2 * B) ^ 16 + (2 * (deg3Rounds R : ℝ) + 7) * B))
      ≤ polyIterFork (deg3Rounds R) (K * B ^ 16) := polyIterFork_mono _ harg_nn harg_le
    _ ≤ Ck * (K * B ^ 16) ^ (16 ^ (deg3Rounds R)) := hmono hKB1
    _ = (Ck * K ^ (16 ^ (deg3Rounds R))) * B ^ (16 ^ (deg3Rounds R + 1)) := by
          rw [mul_pow, ← pow_mul, pow_succ', mul_assoc]

/-- **MASTER THEOREM 2: `O(1)`-ROUND DEGREE-`≤ 3` REDUCTION ON `ℤ²`**:
    Given ANY `G : GridSignedHeis R` and ANY `ε > 0`, produces a `GridSignedHeis (deg3Radius R)`
    whose EVERY vertex has degree **`≤ 3`**, with linear vertex/edge blowup (factor `3^(deg3Rounds R + 1)`),
    explicit polynomial `totNorm ≤ deg3NormBound R (totNorm + |E| + 1/ε + ε + 1)`, and
    `|E_0(G') - E_0(G)| ≤ ε`! -/
theorem reduceDegToThree {R : ℕ} (G : GridSignedHeis R) {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : GridSignedHeis (deg3Radius R),
      (∀ u : Fin G'.N, edgeDeg G'.ham.edges u ≤ 3) ∧
      G'.N ≤ G.N + 3 ^ (deg3Rounds R + 1) * G.ham.edges.length ∧
      G'.ham.edges.length ≤ 3 ^ (deg3Rounds R + 1) * G.ham.edges.length ∧
      G'.ham.totNorm ≤ deg3NormBound R (G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / ε + ε + 1) ∧
      |groundEnergy G'.ham.toMatrix - groundEnergy G.ham.toMatrix| ≤ ε := by
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨S1, hN1, hE1, hnorm1, herr1⟩ := starSplit_of_grid G hε2
  have hD_le : (2 * R + 1) ^ 2 ≤ 2 ^ deg3Rounds R :=
    Nat.le_pow_clog (by decide : 1 < 2) ((2 * R + 1) ^ 2)
  let S1' : StarSplitGraph ((2 * R + 5) * R) (2 ^ deg3Rounds R) := {
    base := S1.base
    isHub := S1.isHub
    hub_no_adj := S1.hub_no_adj
    nonhub_deg := S1.nonhub_deg
    hub_deg := fun q hq => le_trans (S1.hub_deg q hq) hD_le
    hub_nbr_deg := S1.hub_nbr_deg
    hub_nbr_unique := S1.hub_nbr_unique
    no_hub_triangle := S1.no_hub_triangle
  }
  obtain ⟨S2, hN2, hE2, hnorm2, herr2⟩ := starSplit_fork_iter (deg3Rounds R) ((2 * R + 5) * R) S1' hε2
  refine ⟨S2.base, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    cases hu : S2.isHub u
    · exact S2.nonhub_deg u hu
    · exact le_trans (S2.hub_deg u hu) (by omega)
  · have h3 : 3 ^ (deg3Rounds R + 1) = 3 * 3 ^ (deg3Rounds R) := by ring
    have h1 : 1 ≤ 3 ^ (deg3Rounds R) := Nat.one_le_pow _ 3 (by decide)
    have hcalc : S2.base.N ≤ G.N + 2 * G.ham.edges.length + (3 ^ deg3Rounds R - 1) * (3 * G.ham.edges.length) := by
      dsimp only [S1'] at hN2
      have hmul' : (3 ^ deg3Rounds R - 1) * S1.base.ham.edges.length =
          (3 ^ deg3Rounds R - 1) * (3 * G.ham.edges.length) := by rw [hE1]
      omega
    have hcoef : 2 + (3 ^ deg3Rounds R - 1) * 3 ≤ 3 ^ (deg3Rounds R + 1) := by omega
    have hmul : 2 * G.ham.edges.length + (3 ^ deg3Rounds R - 1) * (3 * G.ham.edges.length) =
        (2 + (3 ^ deg3Rounds R - 1) * 3) * G.ham.edges.length := by ring
    have hle := Nat.mul_le_mul_right G.ham.edges.length hcoef
    omega
  · have h3 : 3 ^ (deg3Rounds R + 1) = 3 * 3 ^ (deg3Rounds R) := by ring
    dsimp only [S1'] at hE2; rw [hE1] at hE2
    calc S2.base.ham.edges.length ≤ 3 ^ deg3Rounds R * (3 * G.ham.edges.length) := hE2
      _ = 3 ^ (deg3Rounds R + 1) * G.ham.edges.length := by rw [h3]; ring
  · obtain ⟨B, hB_def⟩ : ∃ x : ℝ, x = G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / ε + ε + 1 := ⟨_, rfl⟩
    rw [← hB_def]; unfold deg3NormBound
    have hG0 := G.ham.totNorm_nonneg
    have hE0 : (0 : ℝ) ≤ (G.ham.edges.length : ℝ) := Nat.cast_nonneg _
    have hinv0 : (0 : ℝ) < 1 / ε := by positivity
    have hB1 : 1 ≤ B := by linarith only [hB_def, hG0, hE0, hinv0, hε]
    have hstep1_arg : G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / (ε / 2) + ε / 2 + 1 ≤ 2 * B := by
      have hinv2 : 1 / (ε / 2) = 2 * (1 / ε) := by field_simp [hε.ne']
      rw [hinv2]; linarith only [hB_def, hG0, hE0, hinv0, hε]
    have hS1_norm : S1.base.ham.totNorm ≤ (2 * 10 ^ 13 : ℝ) * (2 * B) ^ 16 := by
      have hnn : 0 ≤ G.ham.totNorm + (G.ham.edges.length : ℝ) + 1 / (ε / 2) + ε / 2 + 1 := by
        have h2 : 0 < 1 / (ε / 2) := by positivity
        linarith only [hG0, hE0, h2, hε2]
      exact le_trans hnorm1 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hstep1_arg 16) (by positivity))
    dsimp only [S1'] at hnorm2
    have h3nn : (0 : ℝ) ≤ (3 : ℝ) ^ (deg3Rounds R) := by positivity
    have harg_le : (3 : ℝ) ^ (deg3Rounds R) * (S1.base.ham.totNorm + (S1.base.ham.edges.length : ℝ) +
          ((deg3Rounds R : ℝ) + 1) / (ε / 2) + ε / 2 + 1) ≤
        (3 : ℝ) ^ (deg3Rounds R) * ((2 * 10 ^ 13 : ℝ) * (2 * B) ^ 16 + (2 * (deg3Rounds R : ℝ) + 7) * B) := by
      refine mul_le_mul_of_nonneg_left ?_ h3nn
      have hE1' : (S1.base.ham.edges.length : ℝ) = 3 * (G.ham.edges.length : ℝ) := by exact_mod_cast hE1
      have hinv_k : ((deg3Rounds R : ℝ) + 1) / (ε / 2) = (2 * (deg3Rounds R : ℝ) + 2) * (1 / ε) := by
        field_simp [hε.ne']
      have hE_le_B : (G.ham.edges.length : ℝ) ≤ B := by linarith only [hB_def, hG0, hinv0, hε]
      have hinv_le_B : 1 / ε ≤ B := by linarith only [hB_def, hG0, hE0, hε]
      have heps_le_B : ε / 2 ≤ B := by linarith only [hB_def, hG0, hE0, hinv0, hε]
      have h2k_le : (2 * (deg3Rounds R : ℝ) + 2) * (1 / ε) ≤ (2 * (deg3Rounds R : ℝ) + 2) * B :=
        mul_le_mul_of_nonneg_left hinv_le_B (by positivity)
      rw [hE1', hinv_k]
      linarith only [hS1_norm, hE_le_B, h2k_le, heps_le_B, hB1]
    have harg_nn : 0 ≤ (3 : ℝ) ^ (deg3Rounds R) * (S1.base.ham.totNorm + (S1.base.ham.edges.length : ℝ) +
          ((deg3Rounds R : ℝ) + 1) / (ε / 2) + ε / 2 + 1) := by
      have h0 := S1.base.ham.totNorm_nonneg
      have h1 : (0 : ℝ) ≤ (S1.base.ham.edges.length : ℝ) := Nat.cast_nonneg _
      have h2 : 0 ≤ ((deg3Rounds R : ℝ) + 1) / (ε / 2) := by positivity
      exact mul_nonneg h3nn (by linarith only [h0, h1, h2, hε2])
    exact le_trans hnorm2 (polyIterFork_mono _ harg_nn harg_le)
  · dsimp only [S1'] at herr2
    have h1 := abs_le.mp herr1
    have h2 := abs_le.mp herr2
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩

end
end QMC.Preconditions.SubdivideGrid
