import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import QMC.DiamondWires.SpinCell
import QMC.DiamondWires.MatrixAnalysis
import QMC.DiamondWires.ChainDefs
import QMC.DiamondWires.OpenChainGap
import QMC.DiamondWires.OpenChainCert
import QMC.DiamondWires.TransferBuffer
import QMC.DiamondWires.StarPerron
import QMC.DiamondWires.StarJoining
import QMC.DiamondWires.LoopExpansion
import QMC.DiamondWires.TransferParity
import QMC.DiamondWires.ActiveSector
import QMC.DiamondWires.PauliCluster
import QMC.DiamondWires.NetworkContraction
import QMC.DiamondWires.DWCompEval
import QMC.DiamondWires.DWEvalPure
import QMC.DiamondWires.DWEvalSpec
import QMC.DiamondWires.WireTrotter

/-!
# Sections 5.3 & 5.4 of the paper: Single-Wire Coupling and Singlet–Triplet Splitting

This file formalizes:
1. **Unitary equivalences** between `StarJoining.pairStarNetwork`, `WireTrotter.segsActHam 2 (pairSegs ...)`,
   and `LoopExpansion.expPHam`, intertwining total `SU(2)` spin (`segsTotSpin`, `segsTotSpinSq`) and
   the global `x`-half-turn rotation (`sysGlobalRot`), together with the exact low-space singlet/triplet
   traces of `W_P(univ)` and `Z_P(1)`.
2. **Section 5.3 (`lem:move`)**: Limit inclusion–exclusion wrapper (`abstract_lem_move_flip_of_tendsto`),
   doubled short-star block approximation (`doubled_star_block_approx`), and instantiations `lem_move_R`
   and `lem_move_P` for Experiments `R` and `P`.
3. **Section 5.4 (`single_wire_coupling` & `odd_rate_agree_B_2B`)**: Chaining the four comparison steps
   of Figure `fig:comparison` to extract the exact sign `(-1)^m` and magnitude `ρ^m e^{±O(√L)}` of the
   singlet–triplet splitting `E_t - E_s` uniformly in endpoint degrees `d1, d2 ∈ {1, 2, 3}`.
-/

namespace QMC.DiamondWires.SingleWire

noncomputable section

open Matrix BigOperators Finset Filter Topology
open QMC.DiamondWires QMC.DiamondWires.OpenChainGap QMC.DiamondWires.TransferBuffer
open QMC.DiamondWires.ActiveSector QMC.DiamondWires.DWCompEval QMC.DiamondWires.DWEvalPure QMC.DiamondWires.DWEvalSpec
open scoped ComplexOrder Kronecker

/-! ## Section 1: Spin Operators, Unitary Equivalences & Pair Low-Space Traces -/

section Part1UnitaryEquiv

/-- Total Cartesian `SU(2)` spin operator on `CellNetIdx V C = (V → Fin 2) × (C → CellIdx)`:
    center spin-1/2 sum plus cell spin sum, matching `StarJoining.StarNetwork.totSpin`. -/
def cellNetTotSpin (V C : Type*) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (α : Fin 3) : Matrix (WireTrotter.CellNetIdx V C) (WireTrotter.CellNetIdx V C) ℂ :=
  kronSum
    (WireTrotter.genPiSum (κ := fun _ : V => Fin 2) (fun _ => spinHalfComp α))
    (WireTrotter.genPiSum (κ := fun _ : C => CellIdx) (fun _ => StarJoining.cellSpinComp α))

/-- Total `SU(2)` spin operator on `Fin (2 ^ p) × (Fin M → CellIdx)` (active-sector basis of
    `WireTrotter.segsActHam p segs`). -/
def segsTotSpin (p M : ℕ) (α : Fin 3) :
    Matrix (Fin (2 ^ p) × (Fin M → CellIdx)) (Fin (2 ^ p) × (Fin M → CellIdx)) ℂ :=
  WireTrotter.bitsPermMat p (Fin M) * cellNetTotSpin (Fin p) (Fin M) α *
    (WireTrotter.bitsPermMat p (Fin M))ᴴ

/-- Total `SU(2)` spin Casimir `S² = ∑ α, (S^α)²` on `Fin (2 ^ p) × (Fin M → CellIdx)`. -/
def segsTotSpinSq (p M : ℕ) :
    Matrix (Fin (2 ^ p) × (Fin M → CellIdx)) (Fin (2 ^ p) × (Fin M → CellIdx)) ℂ :=
  ∑ α : Fin 3, segsTotSpin p M α * segsTotSpin p M α

/-- Global `x`-half-turn rotation `exp(i π S_tot^x)` on `CellNetIdx V C`:
    `(⊗_v rotXHalf) ⊗ (⊗_c cellRotX)`. -/
def cellNetRotX (V C : Type*) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] :
    Matrix (WireTrotter.CellNetIdx V C) (WireTrotter.CellNetIdx V C) ℂ :=
  WireTrotter.genPiKron (κ := fun _ : V => Fin 2) (fun _ => StarJoining.rotXHalf) ⊗ₖ
    WireTrotter.genPiKron (κ := fun _ : C => CellIdx) (fun _ => StarJoining.cellRotX)

/-- Helper: sum of `(List.finRange k).map f` equals `∑ i : Fin k, f i`. -/
private lemma list_map_finRange_sum {k : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin k → α) :
    ((List.finRange k).map f).sum = ∑ i : Fin k, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange k), List.toFinset_finRange]

/-- Helper: sum of `l.flatMap g` equals sum of `(g a).sum` over `a ∈ l`. -/
private lemma list_flatMap_sum {α β : Type*} [AddCommMonoid β] (l : List α) (g : α → List β) :
    (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Helper: conjugate transpose of `WireTrotter.genPiKron`. -/
private lemma genPiKron_conjTranspose {I : Type*} [Fintype I] [DecidableEq I] {κ : I → Type*}
    [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)] (f : ∀ r, Matrix (κ r) (κ r) ℂ) :
    (WireTrotter.genPiKron f)ᴴ = WireTrotter.genPiKron (fun r => (f r)ᴴ) := by
  ext x y; simp [conjTranspose_apply, WireTrotter.genPiKron, Matrix.of_apply, star_prod]

/-- Helper: `WireTrotter.genPiKron` of identities is `1`. -/
private lemma genPiKron_one {I : Type*} [Fintype I] [DecidableEq I] {κ : I → Type*}
    [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)] :
    WireTrotter.genPiKron (fun r : I => (1 : Matrix (κ r) (κ r) ℂ)) = 1 := by
  ext x y; simp only [WireTrotter.genPiKron, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨r, hr⟩ : ∃ r, x r ≠ y r := by by_contra hall; push Not at hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

/-- Helper: conjugation of `genPiOpAt` by a product unitary `genPiKron Q`. -/
private lemma genPiKron_conj_genPiOpAt {I : Type*} [Fintype I] [DecidableEq I] {κ : I → Type*}
    [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)] (Q : ∀ r, Matrix (κ r) (κ r) ℂ)
    (hQ : ∀ r, (Q r)ᴴ * Q r = 1) (r₀ : I) (A : Matrix (κ r₀) (κ r₀) ℂ) :
    (WireTrotter.genPiKron Q)ᴴ * WireTrotter.genPiOpAt r₀ A * WireTrotter.genPiKron Q =
      WireTrotter.genPiOpAt r₀ ((Q r₀)ᴴ * A * Q r₀) := by
  rw [WireTrotter.genPiOpAt_eq_genPiKron, WireTrotter.genPiOpAt_eq_genPiKron,
    genPiKron_conjTranspose, WireTrotter.genPiKron_mul, WireTrotter.genPiKron_mul]
  congr 1; funext r
  by_cases h : r = r₀
  · subst h; simp
  · simp [h, hQ r]

/-- Helper: commutator of `kronSum`. -/
private lemma kronSum_comm {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A₁ A₂ : Matrix α α ℂ) (B₁ B₂ : Matrix β β ℂ) :
    kronSum A₁ B₁ * kronSum A₂ B₂ - kronSum A₂ B₂ * kronSum A₁ B₁ =
      kronSum (A₁ * A₂ - A₂ * A₁) (B₁ * B₂ - B₂ * B₁) := by
  unfold kronSum
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  ext ⟨a, b⟩ ⟨a', b'⟩; simp [Matrix.kroneckerMap_apply]; ring

/-- Helper: commutator of `genPiSum`. -/
private lemma genPiSum_comm {I : Type*} [Fintype I] [DecidableEq I] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A B : Matrix κ κ ℂ) :
    WireTrotter.genPiSum (κ := fun _ : I => κ) (fun _ => A) *
      WireTrotter.genPiSum (κ := fun _ : I => κ) (fun _ => B) -
    WireTrotter.genPiSum (κ := fun _ : I => κ) (fun _ => B) *
      WireTrotter.genPiSum (κ := fun _ : I => κ) (fun _ => A) =
    WireTrotter.genPiSum (κ := fun _ : I => κ) (fun _ => A * B - B * A) := by
  have hsame : ∀ (i : I) (P Q : Matrix κ κ ℂ),
      WireTrotter.genPiOpAt (κ := fun _ : I => κ) i P * WireTrotter.genPiOpAt (κ := fun _ : I => κ) i Q =
        WireTrotter.genPiOpAt (κ := fun _ : I => κ) i (P * Q) := fun i P Q => by
    rw [WireTrotter.genPiOpAt_eq_genPiKron, WireTrotter.genPiOpAt_eq_genPiKron,
      WireTrotter.genPiOpAt_eq_genPiKron, WireTrotter.genPiKron_mul]
    congr 1; funext r; by_cases h : r = i <;> simp [h]
  have hne : ∀ (i j : I), i ≠ j →
      WireTrotter.genPiOpAt (κ := fun _ : I => κ) i A * WireTrotter.genPiOpAt (κ := fun _ : I => κ) j B =
      WireTrotter.genPiOpAt (κ := fun _ : I => κ) j B * WireTrotter.genPiOpAt (κ := fun _ : I => κ) i A :=
    fun i j hij => by
      rw [WireTrotter.genPiOpAt_eq_genPiKron, WireTrotter.genPiOpAt_eq_genPiKron,
        WireTrotter.genPiKron_mul, WireTrotter.genPiKron_mul]
      congr 1; funext r
      by_cases h1 : r = i
      · subst h1; simp [hij]
      · by_cases h2 : r = j
        · subst h2; simp [Ne.symm hij]
        · simp [h1, h2]
  unfold WireTrotter.genPiSum
  rw [Matrix.sum_mul, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [hsame, hsame]; ext x y; simp only [Matrix.sub_apply, WireTrotter.genPiOpAt, Matrix.of_apply]; split_ifs <;> simp
  · intro j _ hji; rw [hne i j hji.symm, sub_self]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Helper: additivity of `kronSum`. -/
private lemma kronSum_add {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A₁ A₂ : Matrix α α ℂ) (B₁ B₂ : Matrix β β ℂ) :
    kronSum A₁ B₁ + kronSum A₂ B₂ = kronSum (A₁ + A₂) (B₁ + B₂) := by
  ext ⟨a, b⟩ ⟨a', b'⟩; simp [kronSum, Matrix.kroneckerMap_apply]; ring

/-- Helper: scalar multiplication of `kronSum`. -/
private lemma kronSum_smul {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (c : ℂ) (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    c • kronSum A B = kronSum (c • A) (c • B) := by
  ext ⟨a, b⟩ ⟨a', b'⟩; simp [kronSum, Matrix.kroneckerMap_apply]; ring

/-- Helper: additivity of `WireTrotter.genPiSum`. -/
private lemma genPiSum_add {I : Type*} [Fintype I] [DecidableEq I] {κ : I → Type*}
    [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)]
    (f g : ∀ r, Matrix (κ r) (κ r) ℂ) :
    WireTrotter.genPiSum f + WireTrotter.genPiSum g = WireTrotter.genPiSum (fun r => f r + g r) := by
  ext x y; simp only [WireTrotter.genPiSum, Matrix.add_apply, Matrix.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => by simp only [WireTrotter.genPiOpAt, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> ring

/-- Helper: scalar multiplication of `WireTrotter.genPiSum`. -/
private lemma genPiSum_smul {I : Type*} [Fintype I] [DecidableEq I] {κ : I → Type*}
    [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)]
    (c : ℂ) (f : ∀ r, Matrix (κ r) (κ r) ℂ) :
    c • WireTrotter.genPiSum f = WireTrotter.genPiSum (fun r => c • f r) := by
  ext x y; simp only [WireTrotter.genPiSum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by simp only [WireTrotter.genPiOpAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Single-cell `tipSwapMat` entrywise conjugation identity. -/
private lemma tipSwapMat_conj_entry (A : Matrix CellIdx CellIdx ℂ) (x y : CellIdx) :
    (tipSwapMat * A * tipSwapMat) x y = A (tipSwapEquiv x) (tipSwapEquiv y) := by
  simp only [Matrix.mul_apply, tipSwapMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (tipSwapEquiv y)]
  · rw [Finset.sum_eq_single (tipSwapEquiv x)]
    · have h2 : tipSwapEquiv (tipSwapEquiv y) = y := by rcases y with ⟨a, d, b⟩; rfl
      simp [h2]
    · intro z _ hz; simp [hz]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro z _ hz
    have hne : y ≠ tipSwapEquiv z := fun h => hz (by rw [h]; rcases z with ⟨a, d, b⟩; rfl)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- `tipSwapMat` commutes with every single-cell Cartesian spin component `cellSpinComp α`. -/
lemma tipSwapMat_conj_cellSpinComp (α : Fin 3) :
    tipSwapMat * StarJoining.cellSpinComp α * tipSwapMat = StarJoining.cellSpinComp α := by
  have h1 : tipSwapMat * cellSp * tipSwapMat = cellSp := by
    ext ⟨a, d, b⟩ ⟨a', d', b'⟩
    rw [tipSwapMat_conj_entry]
    simp only [tipSwapEquiv, Equiv.coe_fn_mk, cellSp, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    by_cases ha : a = a' <;> by_cases hd : d = d' <;> by_cases hb : b = b' <;>
      simp only [ha, hd, hb, ↓reduceIte, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    ring
  have h2 : tipSwapMat * cellSm * tipSwapMat = cellSm := by
    ext ⟨a, d, b⟩ ⟨a', d', b'⟩
    rw [tipSwapMat_conj_entry]
    simp only [tipSwapEquiv, Equiv.coe_fn_mk, cellSm, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    by_cases ha : a = a' <;> by_cases hd : d = d' <;> by_cases hb : b = b' <;>
      simp only [ha, hd, hb, ↓reduceIte, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    ring
  have h3 : tipSwapMat * cellSz * tipSwapMat = cellSz := by
    ext ⟨a, d, b⟩ ⟨a', d', b'⟩
    rw [tipSwapMat_conj_entry]
    simp only [tipSwapEquiv, Equiv.coe_fn_mk, cellSz, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    by_cases ha : a = a' <;> by_cases hd : d = d' <;> by_cases hb : b = b' <;>
      simp only [ha, hd, hb, ↓reduceIte, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    ring
  fin_cases α
  · dsimp [StarJoining.cellSpinComp, StarJoining.cellSx]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, h1, h2]
  · dsimp [StarJoining.cellSpinComp, StarJoining.cellSy]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, h1, h2]
  · exact h3

/-- `tipSwapMat` commutes with `StarJoining.cellRotX`. -/
lemma tipSwapMat_conj_starCellRotX :
    tipSwapMat * StarJoining.cellRotX * tipSwapMat = StarJoining.cellRotX := by
  ext ⟨a, d, b⟩ ⟨a', d', b'⟩
  rw [tipSwapMat_conj_entry]
  simp only [tipSwapEquiv, Equiv.coe_fn_mk, StarJoining.cellRotX, Matrix.kroneckerMap_apply]
  ring

/-- `WireTrotter.cellNetUnitary` intertwines `cellNetTotSpin`. -/
lemma cellNetUnitary_conj_cellNetTotSpin {V₁ V₂ C₁ C₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    (eV : V₁ ≃ V₂) (eC : C₁ ≃ C₂) (flip : C₁ → Bool) (α : Fin 3) :
    WireTrotter.cellNetUnitary eV eC flip * cellNetTotSpin V₁ C₁ α *
      (WireTrotter.cellNetUnitary eV eC flip)ᴴ = cellNetTotSpin V₂ C₂ α := by
  unfold WireTrotter.cellNetUnitary cellNetTotSpin kronSum WireTrotter.genPiSum
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one,
    WireTrotter.permCenterMat_mul_conjTranspose, WireTrotter.permFlipCellMat_mul_conjTranspose]
  congr 1
  · congr 1
    rw [Matrix.mul_sum, Matrix.sum_mul, ← eV.sum_comp]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact WireTrotter.permCenterMat_conj_genPiOpAt eV v (spinHalfComp α)
  · congr 1
    rw [Matrix.mul_sum, Matrix.sum_mul, ← eC.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [WireTrotter.permFlipCellMat_conj_genPiOpAt]
    cases flip c
    · simp
    · simp [tipSwapMat_conj_cellSpinComp]

/-- `WireTrotter.cellNetUnitary` intertwines `cellNetRotX`. -/
lemma cellNetUnitary_conj_cellNetRotX {V₁ V₂ C₁ C₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    (eV : V₁ ≃ V₂) (eC : C₁ ≃ C₂) (flip : C₁ → Bool) :
    WireTrotter.cellNetUnitary eV eC flip * cellNetRotX V₁ C₁ *
      (WireTrotter.cellNetUnitary eV eC flip)ᴴ = cellNetRotX V₂ C₂ := by
  unfold WireTrotter.cellNetUnitary cellNetRotX
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    WireTrotter.permCenterMat_conj_genPiKron, WireTrotter.permFlipCellMat_conj_genPiKron]
  congr 1
  congr 1; funext c₂
  cases h : flip (eC.symm c₂) <;> simp [h, tipSwapMat_conj_starCellRotX]

/-- Canonical total diamond count of a pair with wire length `m` and degrees `d1, d2`. -/
def pairTotalCells (m d1 d2 halfLen : ℕ) : ℕ :=
  m + (d1 - 1) * halfLen + (d2 - 1) * halfLen

lemma segsTotalDiamonds_pairSegs (m d1 d2 halfLen : ℕ) :
    segsTotalDiamonds (pairSegs m d1 d2 halfLen) = pairTotalCells m d1 d2 halfLen := by
  unfold pairSegs segsTotalDiamonds pairTotalCells
  simp [WireSeg.len, List.map_replicate, List.sum_replicate, add_mul, add_assoc]

lemma expPCells_pair (m d1 d2 halfLen : ℕ) :
    LoopExpansion.expPCells m ((d1 - 1) + (d2 - 1)) (fun _ => halfLen) =
      pairTotalCells m d1 d2 halfLen := by
  unfold LoopExpansion.expPCells pairTotalCells
  simp [Finset.sum_const, add_mul, add_assoc]

/-- Port-bond list of one auxiliary arm of length `len` attached to center `v` starting at cell `off`. -/
def pairArmBonds (M : ℕ) (v : Fin 2) (off len : ℕ) (hlen : 1 ≤ len) (hhi : off + len ≤ M) :
    List (WireTrotter.NetPort (Fin 2) (Fin M) × WireTrotter.NetPort (Fin 2) (Fin M)) :=
  [(.center v, .cellLeft ⟨off, by omega⟩)] ++
  ((List.finRange (len - 1)).map fun k =>
    (.cellRight ⟨off + k.val, by omega⟩, .cellLeft ⟨off + k.val + 1, by omega⟩))

/-- Canonical port-bond list of an isolated pair on `Fin 2` centers and `Fin (pairTotalCells m d1 d2 halfLen)` cells. -/
def pairCanonBonds (m d1 d2 halfLen : ℕ) (hm : 1 ≤ m) (hh : 1 ≤ halfLen) :
    List (WireTrotter.NetPort (Fin 2) (Fin (pairTotalCells m d1 d2 halfLen)) ×
          WireTrotter.NetPort (Fin 2) (Fin (pairTotalCells m d1 d2 halfLen))) :=
  let M := pairTotalCells m d1 d2 halfLen
  [(.center 0, .cellLeft ⟨0, by dsimp [M, pairTotalCells]; omega⟩)] ++
  ((List.finRange (m - 1)).map fun k =>
    (.cellRight ⟨k.val, by dsimp [M, pairTotalCells]; omega⟩,
     .cellLeft ⟨k.val + 1, by dsimp [M, pairTotalCells]; omega⟩)) ++
  [(.cellRight ⟨m - 1, by dsimp [M, pairTotalCells]; omega⟩, .center 1)] ++
  ((List.finRange (d1 - 1)).flatMap fun r =>
    pairArmBonds M 0 (m + r.val * halfLen) halfLen hh (by
      dsimp [M, pairTotalCells]
      have h1 : (r.val + 1) * halfLen ≤ (d1 - 1) * halfLen :=
        Nat.mul_le_mul_right halfLen (Nat.succ_le_of_lt r.isLt)
      rw [add_mul, one_mul] at h1; omega)) ++
  ((List.finRange (d2 - 1)).flatMap fun r =>
    pairArmBonds M 1 (m + (d1 - 1) * halfLen + r.val * halfLen) halfLen hh (by
      dsimp [M, pairTotalCells]
      have h1 : (r.val + 1) * halfLen ≤ (d2 - 1) * halfLen :=
        Nat.mul_le_mul_right halfLen (Nat.succ_le_of_lt r.isLt)
      rw [add_mul, one_mul] at h1; omega))

/-- Helper: `segOffset.go acc (List.replicate k s)` places copies at `acc + r * s.len`. -/
private lemma segOffset_go_replicate (acc k : ℕ) (s : WireSeg) :
    segOffset.go acc (List.replicate k s) =
      (List.finRange k).map fun r => (s, acc + r.val * s.len) := by
  induction k generalizing acc with
  | zero => simp [segOffset.go]
  | succ k ih =>
    rw [List.replicate_succ, segOffset.go, ih (acc + s.len), List.finRange_succ,
      List.map_cons, List.map_map]
    simp only [Fin.val_zero, zero_mul, add_zero, Function.comp_def, Fin.val_succ]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    congr 1; ring

/-- Exact bond-list identification between `compSegs_eq_cellNetHamOf` for `pairSegs` and `pairCanonBonds`. -/
theorem pairSegs_cellNetHamOf_conj (m d1 d2 halfLen : ℕ) (hm : 1 ≤ m) (hh : 1 ≤ halfLen) :
    let segs := pairSegs m d1 d2 halfLen
    have hval : ValidSegs 2 segs := pairSegs_valid hm hh
    let eC : Fin (segsTotalDiamonds segs) ≃ Fin (pairTotalCells m d1 d2 halfLen) :=
      finCongr (segsTotalDiamonds_pairSegs m d1 d2 halfLen)
    let U := WireTrotter.cellNetUnitary (Equiv.refl (Fin 2)) eC (fun _ => false)
    let Hseg : Matrix (WireTrotter.CellNetIdx (Fin 2) (Fin (segsTotalDiamonds segs)))
        (WireTrotter.CellNetIdx (Fin 2) (Fin (segsTotalDiamonds segs))) ℂ :=
      WireTrotter.compCellNetHam (componentOfSegs 2 segs hval) (WireTrotter.segsSiteEquiv 2 segs)
    U * Hseg * Uᴴ =
      WireTrotter.cellNetHamOf (Fin 2) (Fin (pairTotalCells m d1 d2 halfLen))
        (pairCanonBonds m d1 d2 halfLen hm hh) := by
  intro segs hval eC U Hseg
  dsimp only [Hseg]
  rw [WireTrotter.compSegs_eq_cellNetHamOf 2 segs hval]
  refine WireTrotter.cellNetUnitary_conj_cellNetHamOf (Equiv.refl (Fin 2)) eC (fun _ => false) _ _ ?_
  have hmap_port : ∀ p : WireTrotter.NetPort (Fin 2) (Fin (segsTotalDiamonds segs)),
      WireTrotter.mapPort (Equiv.refl (Fin 2)) eC (fun _ => false) p =
        match p with
        | .center v => .center v
        | .cellLeft c => .cellLeft (eC c)
        | .cellRight c => .cellRight (eC c) := fun p => by
    cases p <;> rfl
  have hmap_bond_sum : ∀ l : List (WireTrotter.NetPort (Fin 2) (Fin (segsTotalDiamonds segs)) ×
        WireTrotter.NetPort (Fin 2) (Fin (segsTotalDiamonds segs))),
      l.map (fun b => WireTrotter.netBondOp
          (WireTrotter.mapPort (Equiv.refl (Fin 2)) eC (fun _ => false) b.1)
          (WireTrotter.mapPort (Equiv.refl (Fin 2)) eC (fun _ => false) b.2)) =
      (l.map fun b => (WireTrotter.mapPort (Equiv.refl (Fin 2)) eC (fun _ => false) b.1,
                       WireTrotter.mapPort (Equiv.refl (Fin 2)) eC (fun _ => false) b.2)).map
        (fun b => WireTrotter.netBondOp b.1 b.2) := fun l => by
    rw [List.map_map]; rfl
  rw [hmap_bond_sum]
  congr 1
  have hmap_eq : ∀ (xs : List (WireSeg × ℕ))
      (hxs : ∀ sd ∈ xs, sd.1 ∈ segs ∧ sd.2 + sd.1.len ≤ segsTotalDiamonds segs),
      (xs.attach.flatMap fun ⟨sd, hsd⟩ =>
        WireTrotter.segPortBonds 2 (segsTotalDiamonds segs) sd.2 sd.1
          (hval sd.1 (hxs sd hsd).1) (hxs sd hsd).2).map
        (fun b => (WireTrotter.mapPort (Equiv.refl (Fin 2)) eC (fun _ => false) b.1,
                   WireTrotter.mapPort (Equiv.refl (Fin 2)) eC (fun _ => false) b.2)) =
      xs.attach.flatMap fun ⟨sd, hsd⟩ =>
        WireTrotter.segPortBonds 2 (pairTotalCells m d1 d2 halfLen) sd.2 sd.1
          (hval sd.1 (hxs sd hsd).1) (by rw [← segsTotalDiamonds_pairSegs]; exact (hxs sd hsd).2) := by
    intro xs hxs
    rw [List.map_flatMap]
    refine List.flatMap_congr fun ⟨sd, hsd⟩ _ => ?_
    rcases sd with ⟨s, off⟩
    cases s with
    | full u v l =>
      simp only [WireTrotter.segPortBonds, List.map_append, List.map_cons, List.map_nil,
        List.map_map, hmap_port]
      rfl
    | half u l =>
      simp only [WireTrotter.segPortBonds, List.map_append, List.map_cons, List.map_nil,
        List.map_map, hmap_port]
      rfl
  have hsegOff : segOffset segs =
      [(.full 0 1 m, 0)] ++
      ((List.finRange (d1 - 1)).map fun r => (.half 0 halfLen, m + r.val * halfLen)) ++
      ((List.finRange (d2 - 1)).map fun r => (.half 1 halfLen, m + (d1 - 1) * halfLen + r.val * halfLen)) := by
    change segOffset.go 0 ([.full 0 1 m] ++ List.replicate (d1 - 1) (.half 0 halfLen) ++
      List.replicate (d2 - 1) (.half 1 halfLen)) = _
    rw [List.append_assoc, List.singleton_append, segOffset.go.eq_def]
    simp only [zero_add]
    have hlen1 : (WireSeg.full 0 1 m).len = m := rfl
    rw [hlen1]
    have happ := WireTrotter.segOffset_go_append m (List.replicate (d1 - 1) (.half 0 halfLen))
      (List.replicate (d2 - 1) (.half 1 halfLen))
    have htd : segsTotalDiamonds (List.replicate (d1 - 1) (.half 0 halfLen)) = (d1 - 1) * halfLen := by
      simp [segsTotalDiamonds, WireSeg.len, List.map_replicate, List.sum_replicate]
    rw [happ, htd, segOffset_go_replicate, segOffset_go_replicate]
    simp [WireSeg.len]
  have hbounds : ∀ sd ∈ ([(.full 0 1 m, 0)] ++
      ((List.finRange (d1 - 1)).map fun r => (.half 0 halfLen, m + r.val * halfLen)) ++
      ((List.finRange (d2 - 1)).map fun r => (.half 1 halfLen, m + (d1 - 1) * halfLen + r.val * halfLen))),
      sd.1 ∈ segs ∧ sd.2 + sd.1.len ≤ pairTotalCells m d1 d2 halfLen := by
    intro sd hsd
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_finRange, true_and] at hsd
    rcases hsd with (rfl | ⟨r, rfl⟩) | ⟨r, rfl⟩
    · refine ⟨by simp [segs, pairSegs], by simp [WireSeg.len, pairTotalCells]; omega⟩
    · refine ⟨by simp [segs, pairSegs]; have := r.isLt; omega, ?_⟩
      simp only [WireSeg.len, pairTotalCells]
      have h1 : (r.val + 1) * halfLen ≤ (d1 - 1) * halfLen :=
        Nat.mul_le_mul_right halfLen (Nat.succ_le_of_lt r.isLt)
      rw [add_mul, one_mul] at h1; omega
    · refine ⟨by simp [segs, pairSegs]; have := r.isLt; omega, ?_⟩
      simp only [WireSeg.len, pairTotalCells]
      have h1 : (r.val + 1) * halfLen ≤ (d2 - 1) * halfLen :=
        Nat.mul_le_mul_right halfLen (Nat.succ_le_of_lt r.isLt)
      rw [add_mul, one_mul] at h1; omega
  have hsegBounds : ∀ sd ∈ segOffset segs, sd.1 ∈ segs ∧ sd.2 + sd.1.len ≤ segsTotalDiamonds segs := fun sd hsd => by
    rw [segsTotalDiamonds_pairSegs]; exact hbounds sd (hsegOff ▸ hsd)
  rw [hmap_eq (segOffset segs) hsegBounds]
  have hflat_congr : ∀ (l₁ l₂ : List (WireSeg × ℕ)) (heq : l₁ = l₂)
      (h1 : ∀ sd ∈ l₁, sd.1 ∈ segs ∧ sd.2 + sd.1.len ≤ pairTotalCells m d1 d2 halfLen)
      (h2 : ∀ sd ∈ l₂, sd.1 ∈ segs ∧ sd.2 + sd.1.len ≤ pairTotalCells m d1 d2 halfLen),
      (l₁.attach.flatMap fun ⟨sd, hsd⟩ =>
        WireTrotter.segPortBonds 2 (pairTotalCells m d1 d2 halfLen) sd.2 sd.1
          (hval sd.1 (h1 sd hsd).1) (h1 sd hsd).2) =
      (l₂.attach.flatMap fun ⟨sd, hsd⟩ =>
        WireTrotter.segPortBonds 2 (pairTotalCells m d1 d2 halfLen) sd.2 sd.1
          (hval sd.1 (h2 sd hsd).1) (h2 sd hsd).2) := by
    intro l₁ l₂ heq h1 h2; subst heq; rfl
  rw [hflat_congr (segOffset segs) _ hsegOff (fun sd hsd => hbounds sd (hsegOff ▸ hsd)) hbounds]
  have hattach_app : ∀ (a b : List (WireSeg × ℕ))
      (hab : ∀ x ∈ a ++ b, x.1 ∈ segs ∧ x.2 + x.1.len ≤ pairTotalCells m d1 d2 halfLen),
      ((a ++ b).attach.flatMap fun ⟨sd, hsd⟩ =>
        WireTrotter.segPortBonds 2 (pairTotalCells m d1 d2 halfLen) sd.2 sd.1
          (hval sd.1 (hab sd hsd).1) (hab sd hsd).2) =
      (a.attach.flatMap fun ⟨sd, hsd⟩ =>
        WireTrotter.segPortBonds 2 (pairTotalCells m d1 d2 halfLen) sd.2 sd.1
          (hval sd.1 (hab sd (List.mem_append_left _ hsd)).1) (hab sd (List.mem_append_left _ hsd)).2) ++
      (b.attach.flatMap fun ⟨sd, hsd⟩ =>
        WireTrotter.segPortBonds 2 (pairTotalCells m d1 d2 halfLen) sd.2 sd.1
          (hval sd.1 (hab sd (List.mem_append_right _ hsd)).1) (hab sd (List.mem_append_right _ hsd)).2) := by
    intro a b hab
    induction a with
    | nil => simp
    | cons x tl ih =>
      simp only [List.cons_append, List.attach_cons, List.flatMap_cons, List.flatMap_map, List.append_assoc]
      congr 1
      exact ih (fun y hy => hab y (List.mem_cons_of_mem _ hy))
  have hmap_att : ∀ (k : ℕ) (g : Fin k → WireSeg × ℕ)
      (hg : ∀ r : Fin k, (g r).1 ∈ segs ∧ (g r).2 + (g r).1.len ≤ pairTotalCells m d1 d2 halfLen),
      (((List.finRange k).map g).attach.flatMap fun ⟨sd, hsd⟩ =>
        WireTrotter.segPortBonds 2 (pairTotalCells m d1 d2 halfLen) sd.2 sd.1
          (hval sd.1 (by rcases List.mem_map.mp hsd with ⟨r, _, rfl⟩; exact (hg r).1))
          (by rcases List.mem_map.mp hsd with ⟨r, _, rfl⟩; exact (hg r).2)) =
      (List.finRange k).flatMap fun r =>
        WireTrotter.segPortBonds 2 (pairTotalCells m d1 d2 halfLen) (g r).2 (g r).1
          (hval (g r).1 (hg r).1) (hg r).2 := by
    intro k g hg
    have hgen : ∀ (l : List (Fin k)),
        ((l.map g).attach.flatMap fun ⟨sd, hsd⟩ =>
          WireTrotter.segPortBonds 2 (pairTotalCells m d1 d2 halfLen) sd.2 sd.1
            (hval sd.1 (by rcases List.mem_map.mp hsd with ⟨r, _, rfl⟩; exact (hg r).1))
            (by rcases List.mem_map.mp hsd with ⟨r, _, rfl⟩; exact (hg r).2)) =
        l.flatMap fun r =>
          WireTrotter.segPortBonds 2 (pairTotalCells m d1 d2 halfLen) (g r).2 (g r).1
            (hval (g r).1 (hg r).1) (hg r).2 := by
      intro l; induction l with
      | nil => simp
      | cons r tl ih =>
        dsimp only [List.map]
        rw [List.attach_cons, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
        exact congrArg (_ ++ ·) ih
    exact hgen (List.finRange k)
  rw [hattach_app _ _ hbounds, hattach_app _ _ (fun x hx => hbounds x (List.mem_append_left _ hx))]
  unfold pairCanonBonds
  simp only [List.attach_cons, List.attach_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_nil]
  congr 1
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
  · simp [WireTrotter.segPortBonds]
  · rw [hmap_att (d1 - 1) (fun r => (.half 0 halfLen, m + r.val * halfLen))
      (fun r => hbounds _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange r)))))]
    refine List.flatMap_congr fun r _ => ?_
    simp [WireTrotter.segPortBonds, pairArmBonds]
  · rw [hmap_att (d2 - 1) (fun r => (.half 1 halfLen, m + (d1 - 1) * halfLen + r.val * halfLen))
      (fun r => hbounds _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange r))))]
    refine List.flatMap_congr fun r _ => ?_
    simp [WireTrotter.segPortBonds, pairArmBonds]

/-- Canonical arm-side function for Experiment `P` matching `pairSegs m d1 d2 halfLen`:
    the first `d1 - 1` auxiliary arms attach to center `0` (`false`) and the next `d2 - 1`
    attach to center `1` (`true`). -/
def pairArmSide (d1 d2 : ℕ) : Fin ((d1 - 1) + (d2 - 1)) → Bool :=
  fun r => decide (d1 - 1 ≤ r.val)

/-- Cell bijection `Fin (pairTotalCells m d1 d2 halfLen) ≃ Fin (expPCells m ((d1 - 1) + (d2 - 1)) (fun _ => halfLen))`
    built directly through `LoopExpansion.expPCellEquiv`! -/
def canonToExpPCell (m d1 d2 halfLen : ℕ) (hh : 0 < halfLen) :
    Fin (pairTotalCells m d1 d2 halfLen) ≃
      Fin (LoopExpansion.expPCells m ((d1 - 1) + (d2 - 1)) (fun _ => halfLen)) :=
  let kArms := (d1 - 1) + (d2 - 1)
  let e1 : Fin (pairTotalCells m d1 d2 halfLen) ≃ Fin m ⊕ (Σ _ : Fin kArms, Fin halfLen) :=
    { toFun := fun k =>
        if h1 : k.val < m then Sum.inl ⟨k.val, h1⟩
        else
          let q := (k.val - m) / halfLen
          let rem := (k.val - m) % halfLen
          have hq : q < kArms := Nat.div_lt_of_lt_mul (by
            have hk := k.isLt; dsimp [pairTotalCells] at hk; dsimp [kArms]; rw [mul_comm, add_mul]; omega)
          have hrem : rem < halfLen := Nat.mod_lt _ hh
          Sum.inr ⟨⟨q, hq⟩, ⟨rem, hrem⟩⟩
      invFun := fun s => match s with
        | Sum.inl j => ⟨j.val, by dsimp [pairTotalCells]; omega⟩
        | Sum.inr ⟨r, j⟩ => ⟨m + r.val * halfLen + j.val, by
            dsimp [pairTotalCells]
            have h1 : (r.val + 1) * halfLen ≤ kArms * halfLen :=
              Nat.mul_le_mul_right halfLen (Nat.succ_le_of_lt r.isLt)
            dsimp [kArms] at h1; rw [add_mul] at h1; linarith [j.isLt]⟩
      left_inv := fun k => by
        dsimp only
        by_cases h1 : k.val < m
        · simp [h1]
        · simp only [h1, ↓reduceDIte]
          apply Fin.ext; dsimp
          have hd := Nat.div_add_mod (k.val - m) halfLen
          rw [mul_comm] at hd; omega
      right_inv := fun s => by
        cases s with
        | inl j => simp [j.isLt]
        | inr rj =>
          rcases rj with ⟨r, j⟩
          have hge : ¬ (m + r.val * halfLen + j.val < m) := by omega
          simp only [hge, ↓reduceDIte]
          have hdiv : (m + r.val * halfLen + j.val - m) / halfLen = r.val := by
            rw [show m + r.val * halfLen + j.val - m = j.val + r.val * halfLen by omega,
              Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt j.isLt, zero_add]
          have hmod : (m + r.val * halfLen + j.val - m) % halfLen = j.val := by
            rw [show m + r.val * halfLen + j.val - m = j.val + r.val * halfLen by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
          congr 1; exact Sigma.ext (Fin.ext hdiv) (heq_of_eq (Fin.ext hmod)) }
  e1.trans (LoopExpansion.expPCellEquiv m kArms (fun _ => halfLen))

/-- Permutation equivalence from `CellNetIdx (Fin 2) (Fin (pairTotalCells m d1 d2 halfLen))`
    to `SysPhys (expPCells m ((d1 - 1) + (d2 - 1)) (fun _ => halfLen)) 2`. -/
def canonToExpPEquiv (m d1 d2 halfLen : ℕ) (hh : 0 < halfLen) :
    WireTrotter.CellNetIdx (Fin 2) (Fin (pairTotalCells m d1 d2 halfLen)) ≃
      LoopExpansion.SysPhys (LoopExpansion.expPCells m ((d1 - 1) + (d2 - 1)) (fun _ => halfLen)) 2 :=
  (Equiv.prodComm (Fin 2 → Fin 2) (Fin (pairTotalCells m d1 d2 halfLen) → CellIdx)).trans
    ((Equiv.piCongrLeft' (fun _ => CellIdx) (canonToExpPCell m d1 d2 halfLen hh)).prodCongr
      (Equiv.refl (Fin 2 → Fin 2)))

private lemma pauli2_half_eq_spinHalfComp (α : Fin 3) :
    ((2 : ℂ)⁻¹) • LoopExpansion.pauli2 α = spinHalfComp α := by
  fin_cases α <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [LoopExpansion.pauli2, spinHalfComp, spinHalfX, spinHalfY, spinHalfZ] <;> ring)

private lemma cellRotX_star_eq_loop : StarJoining.cellRotX = LoopExpansion.cellRotX := by
  have h1 : StarJoining.rotXHalf = Complex.I • LoopExpansion.pauli2 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [StarJoining.rotXHalf, LoopExpansion.pauli2]
  have h2 : StarJoining.rotXOne = LoopExpansion.spin1RotX := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [StarJoining.rotXOne, LoopExpansion.spin1RotX]
  rw [StarJoining.cellRotX, LoopExpansion.cellRotX, h1, h2]

/-- Exact unitary equivalence between canonical `cellNetHamOf` and `LoopExpansion.expPHam ... 1`,
    also intertwining `cellNetRotX` with `LoopExpansion.sysGlobalRot _ 2`! -/
theorem canon_conj_expPHam (m d1 d2 halfLen : ℕ) (hm : 0 < m) (hh : 0 < halfLen) :
    let M := pairTotalCells m d1 d2 halfLen
    let kArms := (d1 - 1) + (d2 - 1)
    let U := WireTrotter.permEquivMat (canonToExpPEquiv m d1 d2 halfLen hh)
    U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
    U * WireTrotter.cellNetHamOf (Fin 2) (Fin M) (pairCanonBonds m d1 d2 halfLen hm hh) * Uᴴ =
      LoopExpansion.expPHam m hm kArms (fun _ => halfLen) (fun _ => hh) (pairArmSide d1 d2) 1 ∧
    U * cellNetRotX (Fin 2) (Fin M) * Uᴴ =
      LoopExpansion.sysGlobalRot (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 := by
  intro M kArms U
  let eC := canonToExpPCell m d1 d2 halfLen hh
  let eW := Equiv.piCongrLeft' (fun _ => CellIdx) eC
  have heqv_symm : ∀ (w : Fin (LoopExpansion.expPCells m kArms (fun _ => halfLen)) → CellIdx) (v : Fin 2 → Fin 2),
      (canonToExpPEquiv m d1 d2 halfLen hh).symm (w, v) = (v, eW.symm w) := fun _ _ => rfl
  have heW_symm_apply : ∀ (w : Fin (LoopExpansion.expPCells m kArms (fun _ => halfLen)) → CellIdx) (r : Fin M),
      eW.symm w r = w (eC r) := fun w r => by
    simp [eW]
  refine ⟨WireTrotter.permEquivMat_mul_conjTranspose _, WireTrotter.permEquivMat_conjTranspose_mul _, ?_, ?_⟩
  · -- Show `U * cellNetHamOf ... * Uᴴ = expPHam ... 1`
    have hcell_op : ∀ (c : Fin M) (A : Matrix CellIdx CellIdx ℂ),
        U * ((1 : Matrix (Fin 2 → Fin 2) _ ℂ) ⊗ₖ WireTrotter.genPiOpAt (κ := fun _ : Fin M => CellIdx) c A) * Uᴴ =
          LoopExpansion.sysCellOp (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 (eC c) A := fun c A => by
      ext ⟨w₁, v₁⟩ ⟨w₂, v₂⟩
      rw [WireTrotter.permEquivMat_conj_apply, heqv_symm, heqv_symm]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, WireTrotter.genPiOpAt,
        LoopExpansion.sysCellOp, cellOpAt, Matrix.of_apply, heW_symm_apply]
      by_cases hv : v₁ = v₂
      · subst hv; simp only [↓reduceIte, one_mul]
        have hiff : (∀ r : Fin M, r ≠ c → w₁ (eC r) = w₂ (eC r)) ↔
            (∀ j : Fin (LoopExpansion.expPCells m kArms (fun _ => halfLen)), j ≠ eC c → w₁ j = w₂ j) := by
          constructor
          · intro h j hj
            have h1 := h (eC.symm j) (fun heq => hj (by rw [← heq, eC.apply_symm_apply]))
            rwa [eC.apply_symm_apply] at h1
          · intro h r hr
            exact h (eC r) (fun heq => hr (eC.injective heq))
        by_cases hc : ∀ j : Fin (LoopExpansion.expPCells m kArms (fun _ => halfLen)), j ≠ eC c → w₁ j = w₂ j
        · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
        · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
      · simp [hv]
    have hcenter_op : ∀ (x : Fin 2) (α : Fin 3),
        U * WireTrotter.portSpinOp (.center x : WireTrotter.NetPort (Fin 2) (Fin M)) α * Uᴴ =
          LoopExpansion.freeSpinOp (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 x α := fun x α => by
      ext ⟨w₁, v₁⟩ ⟨w₂, v₂⟩
      rw [WireTrotter.permEquivMat_conj_apply, heqv_symm, heqv_symm]
      simp only [WireTrotter.portSpinOp, Matrix.kroneckerMap_apply, Matrix.one_apply,
        WireTrotter.genPiOpAt, LoopExpansion.freeSpinOp, Matrix.of_apply]
      have hweq : (eW.symm w₁ = eW.symm w₂) ↔ w₁ = w₂ := eW.symm.injective.eq_iff
      have hs := congrFun (congrFun (pauli2_half_eq_spinHalfComp α) (v₁ x)) (v₂ x)
      simp only [Matrix.smul_apply, smul_eq_mul] at hs
      by_cases hw : w₁ = w₂ <;> by_cases hv : ∀ y : Fin 2, y ≠ x → v₁ y = v₂ y <;>
        simp [hw, hv, hs, hweq]
    have hbond_cell : ∀ (c₁ c₂ : Fin M),
        U * WireTrotter.netBondOp (.cellRight c₁) (.cellLeft c₂) * Uᴴ =
          Matrix.of fun p₁ p₂ : LoopExpansion.SysPhys (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 =>
            if p₁.2 = p₂.2 then
              chainConnector (LoopExpansion.expPCells m kArms (fun _ => halfLen)) (eC c₁) (eC c₂) p₁.1 p₂.1
            else 0 := fun c₁ c₂ => by
      unfold WireTrotter.netBondOp
      rw [Matrix.mul_sum, Matrix.sum_mul]
      have hterm : ∀ α : Fin 3,
          U * (WireTrotter.portSpinOp (.cellRight c₁ : WireTrotter.NetPort (Fin 2) (Fin M)) α *
               WireTrotter.portSpinOp (.cellLeft c₂ : WireTrotter.NetPort (Fin 2) (Fin M)) α) * Uᴴ =
          LoopExpansion.sysCellOp (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 (eC c₁) (rightTipOp α) *
          LoopExpansion.sysCellOp (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 (eC c₂) (leftTipOp α) := fun α => by
        calc U * (WireTrotter.portSpinOp (.cellRight c₁) α * WireTrotter.portSpinOp (.cellLeft c₂) α) * Uᴴ
            = (U * WireTrotter.portSpinOp (.cellRight c₁) α * Uᴴ) *
              (U * WireTrotter.portSpinOp (.cellLeft c₂) α * Uᴴ) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc Uᴴ U, WireTrotter.permEquivMat_conjTranspose_mul, Matrix.one_mul]
          _ = _ := by rw [WireTrotter.portSpinOp, WireTrotter.portSpinOp, hcell_op, hcell_op]
      simp_rw [hterm]
      ext ⟨w₁, v₁⟩ ⟨w₂, v₂⟩
      simp only [Matrix.sum_apply, Matrix.mul_apply, LoopExpansion.sysCellOp, Matrix.of_apply,
        Fintype.sum_prod_type_right]
      by_cases hv : v₁ = v₂
      · subst hv
        simp only [↓reduceIte, chainConnector, Matrix.sum_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_eq_single v₁]
        · simp
        · intro v _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hv, ↓reduceIte]
        refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_
        by_cases h1 : v₁ = v
        · subst h1; simp [hv]
        · simp [h1]
    have hbond_cL : ∀ (x : Fin 2) (c : Fin M),
        U * WireTrotter.netBondOp (.center x) (.cellLeft c) * Uᴴ =
          LoopExpansion.freeLeftConnector (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 x (eC c) := fun x c => by
      unfold WireTrotter.netBondOp LoopExpansion.freeLeftConnector
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      calc U * (WireTrotter.portSpinOp (.center x) α * WireTrotter.portSpinOp (.cellLeft c) α) * Uᴴ
          = (U * WireTrotter.portSpinOp (.center x) α * Uᴴ) *
            (U * WireTrotter.portSpinOp (.cellLeft c) α * Uᴴ) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Uᴴ U, WireTrotter.permEquivMat_conjTranspose_mul, Matrix.one_mul]
        _ = _ := by rw [hcenter_op, WireTrotter.portSpinOp, hcell_op]
    have hbond_Rc : ∀ (c : Fin M) (x : Fin 2),
        U * WireTrotter.netBondOp (.cellRight c) (.center x) * Uᴴ =
          LoopExpansion.freeRightConnector (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 x (eC c) := fun c x => by
      rw [WireTrotter.netBondOp_comm (by simp)]
      unfold WireTrotter.netBondOp LoopExpansion.freeRightConnector
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      calc U * (WireTrotter.portSpinOp (.center x) α * WireTrotter.portSpinOp (.cellRight c) α) * Uᴴ
          = (U * WireTrotter.portSpinOp (.center x) α * Uᴴ) *
            (U * WireTrotter.portSpinOp (.cellRight c) α * Uᴴ) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc Uᴴ U, WireTrotter.permEquivMat_conjTranspose_mul, Matrix.one_mul]
        _ = _ := by rw [hcenter_op, WireTrotter.portSpinOp, hcell_op]
    have heC_wire : ∀ j : Fin m,
        eC ⟨j.val, by dsimp [M, pairTotalCells]; omega⟩ = LoopExpansion.expPWireCell m kArms (fun _ => halfLen) j :=
      fun j => by simp only [eC, canonToExpPCell, Equiv.trans_apply, Equiv.coe_fn_mk, j.isLt, ↓reduceDIte,
        LoopExpansion.expPWireCell]; rfl
    have heC_arm1 : ∀ (r : Fin (d1 - 1)) (j : Fin halfLen),
        eC ⟨m + r.val * halfLen + j.val, by
            dsimp [M, pairTotalCells]
            have h1 : (r.val + 1) * halfLen ≤ (d1 - 1) * halfLen :=
              Nat.mul_le_mul_right halfLen (Nat.succ_le_of_lt r.isLt)
            rw [add_mul, one_mul] at h1; have := j.isLt; omega⟩ =
        LoopExpansion.expPArmCell m kArms (fun _ => halfLen) ⟨r.val, by dsimp [kArms]; omega⟩ j := fun r j => by
      have hge : ¬ (m + r.val * halfLen + j.val < m) := by omega
      have hdiv : (m + r.val * halfLen + j.val - m) / halfLen = r.val := by
        rw [show m + r.val * halfLen + j.val - m = j.val + r.val * halfLen by omega,
          Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt j.isLt, zero_add]
      have hmod : (m + r.val * halfLen + j.val - m) % halfLen = j.val := by
        rw [show m + r.val * halfLen + j.val - m = j.val + r.val * halfLen by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      simp only [eC, canonToExpPCell, Equiv.trans_apply, Equiv.coe_fn_mk, hge, ↓reduceDIte,
        LoopExpansion.expPArmCell]
      congr 1; congr 1; exact Sigma.ext (Fin.ext hdiv) (heq_of_eq (Fin.ext hmod))
    have heC_arm2 : ∀ (r : Fin (d2 - 1)) (j : Fin halfLen),
        eC ⟨m + (d1 - 1) * halfLen + r.val * halfLen + j.val, by
            dsimp [M, pairTotalCells]
            have h1 : (r.val + 1) * halfLen ≤ (d2 - 1) * halfLen :=
              Nat.mul_le_mul_right halfLen (Nat.succ_le_of_lt r.isLt)
            rw [add_mul, one_mul] at h1; have := j.isLt; omega⟩ =
        LoopExpansion.expPArmCell m kArms (fun _ => halfLen) ⟨(d1 - 1) + r.val, by dsimp [kArms]; omega⟩ j := fun r j => by
      have hge : ¬ (m + (d1 - 1) * halfLen + r.val * halfLen + j.val < m) := by omega
      have hrew : m + (d1 - 1) * halfLen + r.val * halfLen + j.val - m = j.val + ((d1 - 1) + r.val) * halfLen := by
        rw [add_mul]; omega
      have hdiv : (m + (d1 - 1) * halfLen + r.val * halfLen + j.val - m) / halfLen = (d1 - 1) + r.val := by
        rw [hrew, Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt j.isLt, zero_add]
      have hmod : (m + (d1 - 1) * halfLen + r.val * halfLen + j.val - m) % halfLen = j.val := by
        rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      simp only [eC, canonToExpPCell, Equiv.trans_apply, Equiv.coe_fn_mk, hge, ↓reduceDIte,
        LoopExpansion.expPArmCell]
      congr 1; congr 1; exact Sigma.ext (Fin.ext hdiv) (heq_of_eq (Fin.ext hmod))
    have hlist_conj : ∀ l : List (WireTrotter.NetPort (Fin 2) (Fin M) × WireTrotter.NetPort (Fin 2) (Fin M)),
        U * (l.map fun b => WireTrotter.netBondOp b.1 b.2).sum * Uᴴ =
        (l.map fun b => U * WireTrotter.netBondOp b.1 b.2 * Uᴴ).sum := fun l => by
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.add_mul, ih]
    let S := LoopExpansion.SysPhys (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2
    have hlist_finRange : ∀ {k : ℕ} (f : Fin k → Matrix S S ℂ),
        ((List.finRange k).map f).sum = ∑ i : Fin k, f i := fun f => list_map_finRange_sum f
    have hflat_sum : ∀ {k : ℕ} (g : Fin k → List (Matrix S S ℂ)),
        ((List.finRange k).flatMap g).sum = ∑ r : Fin k, (g r).sum := fun g => by
      rw [list_flatMap_sum, list_map_finRange_sum]
    unfold WireTrotter.cellNetHamOf LoopExpansion.expPHam
    simp only [Complex.ofReal_one, one_smul]
    rw [Matrix.mul_add, Matrix.add_mul, hlist_conj]
    have hcells : U * ((1 : Matrix (Fin 2 → Fin 2) _ ℂ) ⊗ₖ
          WireTrotter.genPiSum (κ := fun _ : Fin M => CellIdx) (fun _ => cellHam)) * Uᴴ =
        ∑ i : Fin (LoopExpansion.expPCells m kArms (fun _ => halfLen)),
          LoopExpansion.sysCellOp (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 i cellHam := by
      unfold WireTrotter.genPiSum
      have hkr : (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) ⊗ₖ
          (∑ c : Fin M, WireTrotter.genPiOpAt (κ := fun _ : Fin M => CellIdx) c cellHam) =
          ∑ c : Fin M, (1 : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) ⊗ₖ
            WireTrotter.genPiOpAt (κ := fun _ : Fin M => CellIdx) c cellHam := by
        ext ⟨a, b⟩ ⟨a', b'⟩; simp [Matrix.kroneckerMap_apply, Finset.mul_sum]
      rw [hkr, Matrix.mul_sum, Matrix.sum_mul]
      simp_rw [hcell_op]
      exact eC.sum_comp (fun i => LoopExpansion.sysCellOp (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 i cellHam)
    rw [hcells]
    unfold pairCanonBonds
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, List.map_map, Function.comp_def, List.map_flatMap]
    rw [hbond_cL, hbond_Rc, heC_wire ⟨0, hm⟩, heC_wire ⟨m - 1, by omega⟩]
    have hwire_bonds : ((List.finRange (m - 1)).map fun k =>
        U * WireTrotter.netBondOp
          (.cellRight (⟨k.val, by dsimp [M, pairTotalCells]; omega⟩ : Fin M))
          (.cellLeft (⟨k.val + 1, by dsimp [M, pairTotalCells]; omega⟩ : Fin M)) * Uᴴ).sum =
        ∑ j : Fin (m - 1), Matrix.of fun p₁ p₂ =>
          if p₁.2 = p₂.2 then
            chainConnector (LoopExpansion.expPCells m kArms (fun _ => halfLen))
              (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨j.val, by omega⟩)
              (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨j.val + 1, by omega⟩) p₁.1 p₂.1
          else 0 := by
      rw [hlist_finRange]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hbond_cell, heC_wire ⟨k.val, by omega⟩, heC_wire ⟨k.val + 1, by omega⟩]
    have hsplit_kArms : ∀ (f : Fin kArms → Matrix S S ℂ),
        ∑ r : Fin kArms, f r =
          (∑ r : Fin (d1 - 1), f ⟨r.val, by dsimp [kArms]; omega⟩) +
          (∑ r : Fin (d2 - 1), f ⟨(d1 - 1) + r.val, by dsimp [kArms]; omega⟩) := fun f => by
      rw [← (finSumFinEquiv (m := d1 - 1) (n := d2 - 1)).sum_comp, Fintype.sum_sum_type]; rfl
    have harms1 : (((List.finRange (d1 - 1)).flatMap fun r =>
          (pairArmBonds (pairTotalCells m d1 d2 halfLen) 0 (m + r.val * halfLen) halfLen hh (by
            dsimp [pairTotalCells]
            have h1 : (r.val + 1) * halfLen ≤ (d1 - 1) * halfLen :=
              Nat.mul_le_mul_right halfLen (Nat.succ_le_of_lt r.isLt)
            rw [add_mul, one_mul] at h1; omega)).map fun b => U * WireTrotter.netBondOp b.1 b.2 * Uᴴ)).sum =
        (∑ r : Fin (d1 - 1), LoopExpansion.freeLeftConnector (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2
          (LoopExpansion.sideFreeIdx (pairArmSide d1 d2 ⟨r.val, by omega⟩))
          (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) ⟨r.val, by omega⟩ ⟨0, hh⟩)) +
        (∑ r : Fin (d1 - 1), ∑ j : Fin (halfLen - 1), Matrix.of fun p₁ p₂ =>
          if p₁.2 = p₂.2 then
            chainConnector (LoopExpansion.expPCells m kArms (fun _ => halfLen))
              (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) ⟨r.val, by omega⟩ ⟨j.val, by omega⟩)
              (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) ⟨r.val, by omega⟩ ⟨j.val + 1, by omega⟩)
              p₁.1 p₂.1
          else 0) := by
      rw [hflat_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold pairArmBonds
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, List.map_map, Function.comp_def, hlist_finRange]
      rw [hbond_cL]
      have hside : LoopExpansion.sideFreeIdx (pairArmSide d1 d2 ⟨r.val, by omega⟩) = 0 := by
        simp [pairArmSide, LoopExpansion.sideFreeIdx, show ¬ (d1 - 1 ≤ r.val) by omega]
      rw [hside]
      have h0 := heC_arm1 r ⟨0, hh⟩
      simp only [add_zero] at h0
      refine congrArg₂ (· + ·) (by rw [h0]) (Finset.sum_congr rfl fun k _ => ?_)
      have h1 := heC_arm1 r ⟨k.val + 1, by omega⟩
      have hbd1 : m + r.val * halfLen + k.val + 1 < M := by
        dsimp [M, pairTotalCells]
        have hlt := Nat.mul_le_mul_right halfLen (show r.val + 1 ≤ d1 - 1 by omega)
        rw [add_mul, one_mul] at hlt; omega
      have hidx : (⟨m + r.val * halfLen + k.val + 1, hbd1⟩ : Fin M) =
          ⟨m + r.val * halfLen + (k.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hbond_cell, heC_arm1 r ⟨k.val, by omega⟩, hidx, h1]
    have harms2 : (((List.finRange (d2 - 1)).flatMap fun r =>
          (pairArmBonds (pairTotalCells m d1 d2 halfLen) 1 (m + (d1 - 1) * halfLen + r.val * halfLen) halfLen hh (by
            dsimp [pairTotalCells]
            have h1 : (r.val + 1) * halfLen ≤ (d2 - 1) * halfLen :=
              Nat.mul_le_mul_right halfLen (Nat.succ_le_of_lt r.isLt)
            rw [add_mul, one_mul] at h1; omega)).map fun b => U * WireTrotter.netBondOp b.1 b.2 * Uᴴ)).sum =
        (∑ r : Fin (d2 - 1), LoopExpansion.freeLeftConnector (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2
          (LoopExpansion.sideFreeIdx (pairArmSide d1 d2 ⟨(d1 - 1) + r.val, by omega⟩))
          (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) ⟨(d1 - 1) + r.val, by omega⟩ ⟨0, hh⟩)) +
        (∑ r : Fin (d2 - 1), ∑ j : Fin (halfLen - 1), Matrix.of fun p₁ p₂ =>
          if p₁.2 = p₂.2 then
            chainConnector (LoopExpansion.expPCells m kArms (fun _ => halfLen))
              (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) ⟨(d1 - 1) + r.val, by omega⟩ ⟨j.val, by omega⟩)
              (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) ⟨(d1 - 1) + r.val, by omega⟩ ⟨j.val + 1, by omega⟩)
              p₁.1 p₂.1
          else 0) := by
      rw [hflat_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold pairArmBonds
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, List.map_map, Function.comp_def, hlist_finRange]
      rw [hbond_cL]
      have hside : LoopExpansion.sideFreeIdx (pairArmSide d1 d2 ⟨(d1 - 1) + r.val, by omega⟩) = 1 := by
        simp [pairArmSide, LoopExpansion.sideFreeIdx]
      rw [hside]
      have h0 := heC_arm2 r ⟨0, hh⟩
      simp only [add_zero] at h0
      refine congrArg₂ (· + ·) (by rw [h0]) (Finset.sum_congr rfl fun k _ => ?_)
      have h1 := heC_arm2 r ⟨k.val + 1, by omega⟩
      have hbd2 : m + (d1 - 1) * halfLen + r.val * halfLen + k.val + 1 < M := by
        dsimp [M, pairTotalCells]
        have hlt := Nat.mul_le_mul_right halfLen (show r.val + 1 ≤ d2 - 1 by omega)
        rw [add_mul, one_mul] at hlt; omega
      have hidx : (⟨m + (d1 - 1) * halfLen + r.val * halfLen + k.val + 1, hbd2⟩ : Fin M) =
          ⟨m + (d1 - 1) * halfLen + r.val * halfLen + (k.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hbond_cell, heC_arm2 r ⟨k.val, by omega⟩, hidx, h1]
    rw [hwire_bonds, harms1, harms2,
      hsplit_kArms (fun r => ∑ j : Fin (halfLen - 1), Matrix.of fun p₁ p₂ =>
        if p₁.2 = p₂.2 then
          chainConnector (LoopExpansion.expPCells m kArms (fun _ => halfLen))
            (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) r ⟨j.val, by omega⟩)
            (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) r ⟨j.val + 1, by omega⟩) p₁.1 p₂.1
        else 0),
      hsplit_kArms (fun r => LoopExpansion.freeLeftConnector (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2
        (LoopExpansion.sideFreeIdx (pairArmSide d1 d2 r))
        (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) r ⟨0, hh⟩))]
    ac_rfl
  · -- Show `U * cellNetRotX * Uᴴ = sysGlobalRot _ 2`
    ext ⟨w₁, v₁⟩ ⟨w₂, v₂⟩
    rw [WireTrotter.permEquivMat_conj_apply, heqv_symm, heqv_symm]
    simp only [cellNetRotX, Matrix.kroneckerMap_apply, WireTrotter.genPiKron,
      LoopExpansion.sysGlobalRot, Matrix.of_apply, heW_symm_apply]
    have h1 : StarJoining.rotXHalf = Complex.I • LoopExpansion.pauli2 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [StarJoining.rotXHalf, LoopExpansion.pauli2]
    rw [mul_comm, h1, cellRotX_star_eq_loop]
    congr 1
    exact eC.prod_comp (fun i => LoopExpansion.cellRotX (w₁ i) (w₂ i))

/-- Global `x`-half-turn rotation on `pairStarNetwork` (all qubit centers + all arm cells). -/
def pairStarRotX (d₁ d₂ : ℕ) (hd₁1 : 1 ≤ d₁) (hd₁3 : d₁ ≤ 3)
    (hd₂1 : 1 ≤ d₂) (hd₂3 : d₂ ≤ 3) (on : Fin 2 → Bool)
    (L₁ : Fin d₁ → ℕ) (hL₁ : ∀ r, 1 ≤ L₁ r)
    (L₂ : Fin d₂ → ℕ) (hL₂ : ∀ r, 1 ≤ L₂ r) :
    let N := StarJoining.pairStarNetwork d₁ d₂ hd₁1 hd₁3 hd₂1 hd₂3 on L₁ hL₁ L₂ hL₂
    Matrix N.Idx N.Idx ℂ :=
  let N := StarJoining.pairStarNetwork d₁ d₂ hd₁1 hd₁3 hd₂1 hd₂3 on L₁ hL₁ L₂ hL₂
  WireTrotter.genPiKron (κ := fun v : Fin 2 => (N.kind v).CoreIdx) (fun v => match v with
    | ⟨0, _⟩ => StarJoining.rotXHalf
    | ⟨1, _⟩ => StarJoining.rotXHalf) ⊗ₖ
  WireTrotter.genPiKron (κ := fun _ : StarJoining.SegNode N.segLen => CellIdx)
    (fun _ => StarJoining.cellRotX)

set_option maxHeartbeats 600000 in
/-- Unitary equivalence between `StarJoining.pairStarNetwork ... (fun _ => true)` (splitting `m`
    into `m₁ = m / 2` and `m₂ = m - m / 2`) and canonical `cellNetHamOf` on `pairCanonBonds`,
    intertwining `N.H₁`, `N.totSpin`, and `pairStarRotX`! -/
theorem pairStarNetwork_conj_canon (d₁ d₂ m halfLen : ℕ)
    (hd₁1 : 1 ≤ d₁) (hd₁3 : d₁ ≤ 3) (hd₂1 : 1 ≤ d₂) (hd₂3 : d₂ ≤ 3)
    (hm : 2 ≤ m) (hh : 1 ≤ halfLen) :
    let m₁ := m / 2
    let m₂ := m - m / 2
    let L₁ : Fin d₁ → ℕ := fun r => if r.val = 0 then m₁ else halfLen
    let L₂ : Fin d₂ → ℕ := fun r => if r.val = 0 then m₂ else halfLen
    have hL₁ : ∀ r, 1 ≤ L₁ r := fun r => by dsimp [L₁, m₁]; split_ifs <;> omega
    have hL₂ : ∀ r, 1 ≤ L₂ r := fun r => by dsimp [L₂, m₂]; split_ifs <;> omega
    let N := StarJoining.pairStarNetwork d₁ d₂ hd₁1 hd₁3 hd₂1 hd₂3 (fun _ => true) L₁ hL₁ L₂ hL₂
    let M := pairTotalCells m d₁ d₂ halfLen
    ∃ U : Matrix (WireTrotter.CellNetIdx (Fin 2) (Fin M)) N.Idx ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      U * N.H₁ * Uᴴ = WireTrotter.cellNetHamOf (Fin 2) (Fin M) (pairCanonBonds m d₁ d₂ halfLen (by omega) hh) ∧
      (∀ α : Fin 3, U * N.totSpin α * Uᴴ = cellNetTotSpin (Fin 2) (Fin M) α) ∧
      U * pairStarRotX d₁ d₂ hd₁1 hd₁3 hd₂1 hd₂3 (fun _ => true) L₁ hL₁ L₂ hL₂ * Uᴴ =
        cellNetRotX (Fin 2) (Fin M) := by
  intro m₁ m₂ L₁ L₂ hL₁ hL₂ N M
  let eCore : StarJoining.StarNetCoreIdx N.kind ≃ (Fin 2 → Fin 2) :=
    { toFun := fun f v => match v with
        | ⟨0, _⟩ => f ⟨0, by omega⟩
        | ⟨1, _⟩ => f ⟨1, by omega⟩
      invFun := fun g v => match v with
        | ⟨0, _⟩ => g ⟨0, by omega⟩
        | ⟨1, _⟩ => g ⟨1, by omega⟩
      left_inv := fun f => funext fun v => by match v with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
      right_inv := fun g => funext fun v => by match v with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl }
  let U₀ : Matrix (WireTrotter.CellNetIdx (Fin 2) (StarJoining.SegNode N.segLen)) N.Idx ℂ :=
    WireTrotter.permEquivMat (eCore.prodCongr (Equiv.refl _))
  -- Helper lemmas for `N.segLen`
  have hseg0 : ∀ r : Fin d₁, N.segLen (.inl ⟨⟨0, by omega⟩, r⟩) = L₁ r := fun _ => rfl
  have hseg1 : ∀ r : Fin d₂, N.segLen (.inl ⟨⟨1, by omega⟩, r⟩) = L₂ r := fun _ => rfl
  let toCellIdx : StarJoining.SegNode N.segLen → Fin M := fun nd =>
    match hnd : nd.1 with
    | .inl ⟨⟨0, _⟩, r⟩ =>
      if hr : r.val = 0 then
        ⟨nd.2.val, by
          have hlt : nd.2.val < L₁ r := lt_of_lt_of_eq nd.2.isLt (by rw [hnd]; rfl)
          have hi : nd.2.val < m₁ := by simp [L₁, hr] at hlt; exact hlt
          dsimp [M, pairTotalCells, m₁] at hi ⊢; omega⟩
      else
        ⟨m + (r.val - 1) * halfLen + nd.2.val, by
          have hr' : r.val < d₁ := r.isLt
          have hlt : nd.2.val < L₁ r := lt_of_lt_of_eq nd.2.isLt (by rw [hnd]; rfl)
          have hi : nd.2.val < halfLen := by simp [L₁, hr] at hlt; exact hlt
          dsimp [M, pairTotalCells]
          have hmul : r.val * halfLen ≤ (d₁ - 1) * halfLen := Nat.mul_le_mul_right halfLen (by omega)
          have hsub : (r.val - 1) * halfLen + halfLen = r.val * halfLen := by
            have : (r.val - 1) + 1 = r.val := by omega
            calc (r.val - 1) * halfLen + halfLen = ((r.val - 1) + 1) * halfLen := by ring
              _ = r.val * halfLen := by rw [this]
          omega⟩
    | .inl ⟨⟨1, _⟩, r⟩ =>
      if hr : r.val = 0 then
        ⟨m - 1 - nd.2.val, by
          have hlt : nd.2.val < L₂ r := lt_of_lt_of_eq nd.2.isLt (by rw [hnd]; rfl)
          have hi : nd.2.val < m₂ := by simp [L₂, hr] at hlt; exact hlt
          dsimp [M, pairTotalCells, m₂] at hi ⊢; omega⟩
      else
        ⟨m + (d₁ - 1) * halfLen + (r.val - 1) * halfLen + nd.2.val, by
          have hr' : r.val < d₂ := r.isLt
          have hlt : nd.2.val < L₂ r := lt_of_lt_of_eq nd.2.isLt (by rw [hnd]; rfl)
          have hi : nd.2.val < halfLen := by simp [L₂, hr] at hlt; exact hlt
          dsimp [M, pairTotalCells]
          have hmul : r.val * halfLen ≤ (d₂ - 1) * halfLen := Nat.mul_le_mul_right halfLen (by omega)
          have hsub : (r.val - 1) * halfLen + halfLen = r.val * halfLen := by
            have : (r.val - 1) + 1 = r.val := by omega
            calc (r.val - 1) * halfLen + halfLen = ((r.val - 1) + 1) * halfLen := by ring
              _ = r.val * halfLen := by rw [this]
          omega⟩
    | .inr w => Fin.elim0 w
  let mkNode0 (r : Fin d₁) (i : Fin (L₁ r)) : StarJoining.SegNode N.segLen :=
    ⟨.inl ⟨⟨0, by omega⟩, r⟩, i⟩
  let mkNode1 (r : Fin d₂) (i : Fin (L₂ r)) : StarJoining.SegNode N.segLen :=
    ⟨.inl ⟨⟨1, by omega⟩, r⟩, i⟩
  let fromCellIdx : Fin M → StarJoining.SegNode N.segLen := fun k =>
    if h1 : k.val < m₁ then
      mkNode0 ⟨0, by omega⟩ ⟨k.val, by simpa [L₁] using h1⟩
    else if h2 : k.val < m then
      mkNode1 ⟨0, by omega⟩ ⟨m - 1 - k.val, by
        have : m - 1 - k.val < m₂ := by dsimp [m₁, m₂] at h1 ⊢; omega
        simpa [L₂] using this⟩
    else if h3 : k.val < m + (d₁ - 1) * halfLen then
      let q := (k.val - m) / halfLen
      let rem := (k.val - m) % halfLen
      have hq : q < d₁ - 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm halfLen (d₁ - 1)]; omega)
      have hrem : rem < halfLen := Nat.mod_lt _ (by omega)
      mkNode0 ⟨q + 1, by omega⟩ ⟨rem, by simpa [L₁] using hrem⟩
    else
      let q := (k.val - (m + (d₁ - 1) * halfLen)) / halfLen
      let rem := (k.val - (m + (d₁ - 1) * halfLen)) % halfLen
      have hq : q < d₂ - 1 := Nat.div_lt_of_lt_mul (by
        have hk := k.isLt; dsimp [M, pairTotalCells] at hk; rw [mul_comm halfLen (d₂ - 1)]; omega)
      have hrem : rem < halfLen := Nat.mod_lt _ (by omega)
      mkNode1 ⟨q + 1, by omega⟩ ⟨rem, by simpa [L₂] using hrem⟩
  have hleft : Function.LeftInverse fromCellIdx toCellIdx := by
    rintro ⟨s, i⟩
    cases s with
    | inl vr =>
      rcases vr with ⟨v, r⟩
      match v with
      | ⟨0, _⟩ =>
        by_cases hr : r.val = 0
        · have hr0 : r = ⟨0, hd₁1⟩ := Fin.ext hr
          subst hr0
          have hi : i.val < m₁ := by have hlt : i.val < L₁ ⟨0, hd₁1⟩ := i.isLt; simpa [L₁] using hlt
          dsimp [toCellIdx, fromCellIdx, mkNode0]
          simp only [↓reduceDIte, hi]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext rfl))
        · have hi : i.val < halfLen := by have hlt : i.val < L₁ r := i.isLt; simp [L₁, hr] at hlt; exact hlt
          have hr' : r.val < d₁ := r.isLt
          have hmul : r.val * halfLen ≤ (d₁ - 1) * halfLen := Nat.mul_le_mul_right halfLen (by omega)
          have hsub : (r.val - 1) * halfLen + halfLen = r.val * halfLen := by
            have : (r.val - 1) + 1 = r.val := by omega
            calc (r.val - 1) * halfLen + halfLen = ((r.val - 1) + 1) * halfLen := by ring
              _ = r.val * halfLen := by rw [this]
          have hge1 : ¬ (m + (r.val - 1) * halfLen + i.val < m₁) := by dsimp [m₁]; omega
          have hge2 : ¬ (m + (r.val - 1) * halfLen + i.val < m) := by omega
          have hlt3 : m + (r.val - 1) * halfLen + i.val < m + (d₁ - 1) * halfLen := by omega
          have hdiv : ((m + (r.val - 1) * halfLen + i.val) - m) / halfLen = r.val - 1 := by
            rw [show m + (r.val - 1) * halfLen + i.val - m = i.val + (r.val - 1) * halfLen by omega,
              Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt hi, zero_add]
          have hmod : ((m + (r.val - 1) * halfLen + i.val) - m) % halfLen = i.val := by
            rw [show m + (r.val - 1) * halfLen + i.val - m = i.val + (r.val - 1) * halfLen by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
          have hr_eq : (⟨((m + (r.val - 1) * halfLen + i.val) - m) / halfLen + 1, by rw [hdiv]; have := r.isLt; omega⟩ : Fin d₁) = r :=
            Fin.ext (by change ((m + (r.val - 1) * halfLen + i.val) - m) / halfLen + 1 = r.val; rw [hdiv]; omega)
          have hto : toCellIdx ⟨Sum.inl ⟨⟨0, by omega⟩, r⟩, i⟩ =
              ⟨m + (r.val - 1) * halfLen + i.val, by dsimp [M, pairTotalCells]; omega⟩ := by
            dsimp [toCellIdx]; simp only [hr, ↓reduceDIte]
          rw [hto]
          dsimp only [fromCellIdx, mkNode0]
          simp only [hge1, hge2, hlt3, ↓reduceDIte]
          refine Sigma.ext ?_ ?_
          · dsimp only; congr 1; exact Sigma.ext rfl (heq_of_eq hr_eq)
          · refine (Fin.heq_ext_iff ?_).mpr (by dsimp; exact hmod)
            dsimp only; congr 1; congr 1; exact Sigma.ext rfl (heq_of_eq hr_eq)
      | ⟨1, _⟩ =>
        by_cases hr : r.val = 0
        · have hr0 : r = ⟨0, hd₂1⟩ := Fin.ext hr
          subst hr0
          have hi : i.val < m₂ := by have hlt : i.val < L₂ ⟨0, hd₂1⟩ := i.isLt; simpa [L₂] using hlt
          have hge1 : ¬ (m - 1 - i.val < m₁) := by dsimp [m₁, m₂] at hi ⊢; omega
          have hlt2 : m - 1 - i.val < m := by omega
          dsimp [toCellIdx, fromCellIdx, mkNode1]
          simp only [↓reduceDIte, hge1, hlt2]
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; dsimp [m₁, m₂] at hi ⊢; omega)))
        · have hi : i.val < halfLen := by have hlt : i.val < L₂ r := i.isLt; simp [L₂, hr] at hlt; exact hlt
          have hge1 : ¬ (m + (d₁ - 1) * halfLen + (r.val - 1) * halfLen + i.val < m₁) := by dsimp [m₁]; omega
          have hge2 : ¬ (m + (d₁ - 1) * halfLen + (r.val - 1) * halfLen + i.val < m) := by omega
          have hge3 : ¬ (m + (d₁ - 1) * halfLen + (r.val - 1) * halfLen + i.val < m + (d₁ - 1) * halfLen) := by omega
          have hdiv : ((m + (d₁ - 1) * halfLen + (r.val - 1) * halfLen + i.val) - (m + (d₁ - 1) * halfLen)) / halfLen = r.val - 1 := by
            rw [show m + (d₁ - 1) * halfLen + (r.val - 1) * halfLen + i.val - (m + (d₁ - 1) * halfLen) =
              i.val + (r.val - 1) * halfLen by omega,
              Nat.add_mul_div_right _ _ hh, Nat.div_eq_of_lt hi, zero_add]
          have hmod : ((m + (d₁ - 1) * halfLen + (r.val - 1) * halfLen + i.val) - (m + (d₁ - 1) * halfLen)) % halfLen = i.val := by
            rw [show m + (d₁ - 1) * halfLen + (r.val - 1) * halfLen + i.val - (m + (d₁ - 1) * halfLen) =
              i.val + (r.val - 1) * halfLen by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
          have hr_eq : (⟨((m + (d₁ - 1) * halfLen + (r.val - 1) * halfLen + i.val) - (m + (d₁ - 1) * halfLen)) / halfLen + 1, by rw [hdiv]; have hr' : r.val < d₂ := r.isLt; omega⟩ : Fin d₂) = r :=
            Fin.ext (by change ((m + (d₁ - 1) * halfLen + (r.val - 1) * halfLen + i.val) - (m + (d₁ - 1) * halfLen)) / halfLen + 1 = r.val; rw [hdiv]; omega)
          have hto : toCellIdx ⟨Sum.inl ⟨⟨1, by omega⟩, r⟩, i⟩ =
              ⟨m + (d₁ - 1) * halfLen + (r.val - 1) * halfLen + i.val, by
                dsimp [M, pairTotalCells]
                have hr' : r.val < d₂ := r.isLt
                have hmul : r.val * halfLen ≤ (d₂ - 1) * halfLen := Nat.mul_le_mul_right halfLen (by omega)
                have hsub : (r.val - 1) * halfLen + halfLen = r.val * halfLen := by
                  have : (r.val - 1) + 1 = r.val := by omega
                  calc (r.val - 1) * halfLen + halfLen = ((r.val - 1) + 1) * halfLen := by ring
                    _ = r.val * halfLen := by rw [this]
                omega⟩ := by
            dsimp [toCellIdx]; simp only [hr, ↓reduceDIte]
          rw [hto]
          dsimp only [fromCellIdx, mkNode1]
          simp only [hge1, hge2, hge3, ↓reduceDIte]
          refine Sigma.ext ?_ ?_
          · dsimp only; congr 1; exact Sigma.ext rfl (heq_of_eq hr_eq)
          · refine (Fin.heq_ext_iff ?_).mpr (by dsimp; exact hmod)
            dsimp only; congr 1; congr 1; exact Sigma.ext rfl (heq_of_eq hr_eq)
    | inr w => exact Fin.elim0 w
  have hright : Function.RightInverse fromCellIdx toCellIdx := fun k => by
    dsimp [fromCellIdx]
    by_cases h1 : k.val < m₁
    · simp only [h1, ↓reduceDIte, mkNode0, toCellIdx]
    · by_cases h2 : k.val < m
      · simp only [h1, h2, ↓reduceDIte, mkNode1, toCellIdx]
        exact Fin.ext (by dsimp; omega)
      · by_cases h3 : k.val < m + (d₁ - 1) * halfLen
        · simp only [h1, h2, h3, ↓reduceDIte, mkNode0, toCellIdx]
          apply Fin.ext; dsimp
          have hd := Nat.div_add_mod (k.val - m) halfLen
          rw [mul_comm] at hd; omega
        · simp only [h1, h2, h3, ↓reduceDIte, mkNode1, toCellIdx]
          apply Fin.ext; dsimp
          have hd := Nat.div_add_mod (k.val - (m + (d₁ - 1) * halfLen)) halfLen
          rw [mul_comm] at hd; omega
  let eCell : StarJoining.SegNode N.segLen ≃ Fin M :=
    { toFun := toCellIdx, invFun := fromCellIdx, left_inv := hleft, right_inv := hright }
  let flip : StarJoining.SegNode N.segLen → Bool := fun ⟨s, _⟩ =>
    match s with
    | .inl ⟨⟨1, _⟩, r⟩ => decide (r.val = 0)
    | _ => false
  let U₁ : Matrix (WireTrotter.CellNetIdx (Fin 2) (Fin M))
      (WireTrotter.CellNetIdx (Fin 2) (StarJoining.SegNode N.segLen)) ℂ :=
    WireTrotter.cellNetUnitary (Equiv.refl (Fin 2)) eCell flip
  let U : Matrix (WireTrotter.CellNetIdx (Fin 2) (Fin M)) N.Idx ℂ := U₁ * U₀
  have hU₀1 : U₀ * U₀ᴴ = 1 := WireTrotter.permEquivMat_mul_conjTranspose _
  have hU₀2 : U₀ᴴ * U₀ = 1 := WireTrotter.permEquivMat_conjTranspose_mul _
  have hU₁1 : U₁ * U₁ᴴ = 1 := WireTrotter.cellNetUnitary_mul_conjTranspose _ _ _
  have hU₁2 : U₁ᴴ * U₁ = 1 := WireTrotter.cellNetUnitary_conjTranspose_mul _ _ _
  have hU1 : U * Uᴴ = 1 := by
    dsimp [U]; rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U₀, hU₀1, Matrix.one_mul, hU₁1]
  have hU2 : Uᴴ * U = 1 := by
    dsimp [U]; rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U₁ᴴ, hU₁2, Matrix.one_mul, hU₀2]
  let arm0Bonds (r : Fin (d₁ - 1)) :
      List (WireTrotter.NetPort (Fin 2) (StarJoining.SegNode N.segLen) ×
            WireTrotter.NetPort (Fin 2) (StarJoining.SegNode N.segLen)) :=
    let r' : Fin d₁ := ⟨r.val + 1, by omega⟩
    have hLr : L₁ r' = halfLen := by simp [L₁, r']
    [(.center 0, .cellLeft (mkNode0 r' ⟨0, by rw [hLr]; omega⟩))] ++
    ((List.finRange (halfLen - 1)).map fun k =>
      (.cellRight (mkNode0 r' ⟨k.val, by rw [hLr]; omega⟩),
       .cellLeft (mkNode0 r' ⟨k.val + 1, by rw [hLr]; omega⟩)))
  let arm1Bonds (r : Fin (d₂ - 1)) :
      List (WireTrotter.NetPort (Fin 2) (StarJoining.SegNode N.segLen) ×
            WireTrotter.NetPort (Fin 2) (StarJoining.SegNode N.segLen)) :=
    let r' : Fin d₂ := ⟨r.val + 1, by omega⟩
    have hLr : L₂ r' = halfLen := by simp [L₂, r']
    [(.center 1, .cellLeft (mkNode1 r' ⟨0, by rw [hLr]; omega⟩))] ++
    ((List.finRange (halfLen - 1)).map fun k =>
      (.cellRight (mkNode1 r' ⟨k.val, by rw [hLr]; omega⟩),
       .cellLeft (mkNode1 r' ⟨k.val + 1, by rw [hLr]; omega⟩)))
  let bs₀ : List (WireTrotter.NetPort (Fin 2) (StarJoining.SegNode N.segLen) ×
                  WireTrotter.NetPort (Fin 2) (StarJoining.SegNode N.segLen)) :=
    [(.center 0, .cellLeft (mkNode0 ⟨0, by omega⟩ ⟨0, by dsimp [L₁, m₁]; omega⟩))] ++
    ((List.finRange (m₁ - 1)).map fun k =>
      (.cellRight (mkNode0 ⟨0, by omega⟩ ⟨k.val, by dsimp [L₁, m₁]; omega⟩),
       .cellLeft (mkNode0 ⟨0, by omega⟩ ⟨k.val + 1, by dsimp [L₁, m₁]; omega⟩))) ++
    [(.cellRight (mkNode0 ⟨0, by omega⟩ ⟨m₁ - 1, by dsimp [L₁, m₁]; omega⟩),
      .cellRight (mkNode1 ⟨0, by omega⟩ ⟨m₂ - 1, by dsimp [L₂, m₂]; omega⟩))] ++
    ((List.finRange (m₂ - 1)).map fun k =>
      (.cellRight (mkNode1 ⟨0, by omega⟩ ⟨k.val, by dsimp [L₂, m₂]; omega⟩),
       .cellLeft (mkNode1 ⟨0, by omega⟩ ⟨k.val + 1, by dsimp [L₂, m₂]; omega⟩))) ++
    [(.center 1, .cellLeft (mkNode1 ⟨0, by omega⟩ ⟨0, by dsimp [L₂, m₂]; omega⟩))] ++
    ((List.finRange (d₁ - 1)).flatMap arm0Bonds) ++
    ((List.finRange (d₂ - 1)).flatMap arm1Bonds)
  have hU₀_cell : ∀ (nd : StarJoining.SegNode N.segLen) (A : Matrix CellIdx CellIdx ℂ),
      U₀ * ((1 : Matrix (StarJoining.StarNetCoreIdx N.kind) _ ℂ) ⊗ₖ StarJoining.nodeOpAt nd A) * U₀ᴴ =
        (1 : Matrix (Fin 2 → Fin 2) _ ℂ) ⊗ₖ
          WireTrotter.genPiOpAt (κ := fun _ : StarJoining.SegNode N.segLen => CellIdx) nd A := fun nd A => by
    ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
    rw [WireTrotter.permEquivMat_conj_apply]
    simp only [Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.refl_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, StarJoining.nodeOpAt,
      WireTrotter.genPiOpAt, Matrix.of_apply, Equiv.apply_eq_iff_eq]
  have hU₀_center0 : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ),
      U₀ * (StarJoining.depOpAt (α := fun u : Fin 2 => (N.kind u).CoreIdx) ⟨0, by omega⟩ A ⊗ₖ
        (1 : Matrix (StarJoining.SegNode N.segLen → CellIdx) (StarJoining.SegNode N.segLen → CellIdx) ℂ)) * U₀ᴴ =
        WireTrotter.genPiOpAt (κ := fun _ : Fin 2 => Fin 2) 0 A ⊗ₖ
          (1 : Matrix (StarJoining.SegNode N.segLen → CellIdx) (StarJoining.SegNode N.segLen → CellIdx) ℂ) := fun A => by
    ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
    rw [WireTrotter.permEquivMat_conj_apply]
    simp only [Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.refl_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, StarJoining.depOpAt,
      WireTrotter.genPiOpAt, Matrix.of_apply, Fin.forall_fin_two, eCore, Equiv.coe_fn_symm_mk]
    change (if ((0 : Fin 2) ≠ 0 → u₁ 0 = u₂ 0) ∧ ((1 : Fin 2) ≠ 0 → u₁ 1 = u₂ 1) then A (u₁ 0) (u₂ 0) else 0) *
        (if w₁ = w₂ then 1 else 0) =
      (if ((0 : Fin 2) ≠ 0 → u₁ 0 = u₂ 0) ∧ ((1 : Fin 2) ≠ 0 → u₁ 1 = u₂ 1) then A (u₁ 0) (u₂ 0) else 0) *
        (if w₁ = w₂ then 1 else 0)
    rfl
  have hU₀_center1 : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ),
      U₀ * (StarJoining.depOpAt (α := fun u : Fin 2 => (N.kind u).CoreIdx) ⟨1, by omega⟩ A ⊗ₖ
        (1 : Matrix (StarJoining.SegNode N.segLen → CellIdx) (StarJoining.SegNode N.segLen → CellIdx) ℂ)) * U₀ᴴ =
        WireTrotter.genPiOpAt (κ := fun _ : Fin 2 => Fin 2) 1 A ⊗ₖ
          (1 : Matrix (StarJoining.SegNode N.segLen → CellIdx) (StarJoining.SegNode N.segLen → CellIdx) ℂ) := fun A => by
    ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
    rw [WireTrotter.permEquivMat_conj_apply]
    simp only [Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.refl_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, StarJoining.depOpAt,
      WireTrotter.genPiOpAt, Matrix.of_apply, Fin.forall_fin_two, eCore, Equiv.coe_fn_symm_mk]
    change (if ((0 : Fin 2) ≠ 1 → u₁ 0 = u₂ 0) ∧ ((1 : Fin 2) ≠ 1 → u₁ 1 = u₂ 1) then A (u₁ 1) (u₂ 1) else 0) *
        (if w₁ = w₂ then 1 else 0) =
      (if ((0 : Fin 2) ≠ 1 → u₁ 0 = u₂ 0) ∧ ((1 : Fin 2) ≠ 1 → u₁ 1 = u₂ 1) then A (u₁ 1) (u₂ 1) else 0) *
        (if w₁ = w₂ then 1 else 0)
    rfl
  have hU₀_conj_mul : ∀ (A B : Matrix N.Idx N.Idx ℂ),
      U₀ * (A * B) * U₀ᴴ = (U₀ * A * U₀ᴴ) * (U₀ * B * U₀ᴴ) := fun A B => by
    calc U₀ * (A * B) * U₀ᴴ = U₀ * A * (U₀ᴴ * U₀) * B * U₀ᴴ := by rw [hU₀2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U₀ * A * U₀ᴴ) * (U₀ * B * U₀ᴴ) := by simp only [Matrix.mul_assoc]
  have hU₀_nodeBond : ∀ (nd₁ nd₂ : StarJoining.SegNode N.segLen) (b₁ b₂ : Bool),
      U₀ * ((1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
        StarJoining.nodeBond nd₁ nd₂ b₁ b₂) * U₀ᴴ =
        WireTrotter.netBondOp (if b₁ then .cellRight nd₁ else .cellLeft nd₁)
          (if b₂ then .cellRight nd₂ else .cellLeft nd₂) := by
    intro nd₁ nd₂ b₁ b₂
    have hkr : (1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
        StarJoining.nodeBond nd₁ nd₂ b₁ b₂ =
        ∑ α : Fin 3,
          ((1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
            StarJoining.nodeOpAt nd₁ (StarJoining.sideTipOp b₁ α)) *
          ((1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
            StarJoining.nodeOpAt nd₂ (StarJoining.sideTipOp b₂ α)) := by
      unfold StarJoining.nodeBond
      have h1 : (1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
          (∑ α : Fin 3, StarJoining.nodeOpAt nd₁ (StarJoining.sideTipOp b₁ α) *
            StarJoining.nodeOpAt nd₂ (StarJoining.sideTipOp b₂ α)) =
          ∑ α : Fin 3, (1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
            (StarJoining.nodeOpAt nd₁ (StarJoining.sideTipOp b₁ α) *
              StarJoining.nodeOpAt nd₂ (StarJoining.sideTipOp b₂ α)) := by
        ext ⟨a, x⟩ ⟨a', y⟩; simp [Matrix.kroneckerMap_apply, Finset.mul_sum]
      rw [h1]
      refine Finset.sum_congr rfl fun α _ => by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hkr, Matrix.mul_sum, Matrix.sum_mul, WireTrotter.netBondOp]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hU₀_conj_mul, hU₀_cell, hU₀_cell]
    cases b₁ <;> cases b₂ <;> rfl
  have hU₀_att0 : ∀ (r : Fin d₁),
      U₀ * (∑ α : Fin 3,
        StarJoining.depOpAt (α := fun u : Fin 2 => (N.kind u).CoreIdx) ⟨0, by omega⟩ (spinHalfComp α) ⊗ₖ
        StarJoining.nodeOpAt (mkNode0 r ⟨0, hL₁ r⟩) (leftTipOp α)) * U₀ᴴ =
      WireTrotter.netBondOp (.center 0) (.cellLeft (mkNode0 r ⟨0, hL₁ r⟩)) := fun r => by
    rw [Matrix.mul_sum, Matrix.sum_mul, WireTrotter.netBondOp]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [show StarJoining.depOpAt (α := fun u : Fin 2 => (N.kind u).CoreIdx) ⟨0, by omega⟩ (spinHalfComp α) ⊗ₖ
          StarJoining.nodeOpAt (mkNode0 r ⟨0, hL₁ r⟩) (leftTipOp α) =
        (StarJoining.depOpAt (α := fun u : Fin 2 => (N.kind u).CoreIdx) ⟨0, by omega⟩ (spinHalfComp α) ⊗ₖ 1) *
        (1 ⊗ₖ StarJoining.nodeOpAt (mkNode0 r ⟨0, hL₁ r⟩) (leftTipOp α)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]]
    rw [hU₀_conj_mul, hU₀_center0, hU₀_cell]; rfl
  have hU₀_att1 : ∀ (r : Fin d₂),
      U₀ * (∑ α : Fin 3,
        StarJoining.depOpAt (α := fun u : Fin 2 => (N.kind u).CoreIdx) ⟨1, by omega⟩ (spinHalfComp α) ⊗ₖ
        StarJoining.nodeOpAt (mkNode1 r ⟨0, hL₂ r⟩) (leftTipOp α)) * U₀ᴴ =
      WireTrotter.netBondOp (.center 1) (.cellLeft (mkNode1 r ⟨0, hL₂ r⟩)) := fun r => by
    rw [Matrix.mul_sum, Matrix.sum_mul, WireTrotter.netBondOp]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [show StarJoining.depOpAt (α := fun u : Fin 2 => (N.kind u).CoreIdx) ⟨1, by omega⟩ (spinHalfComp α) ⊗ₖ
          StarJoining.nodeOpAt (mkNode1 r ⟨0, hL₂ r⟩) (leftTipOp α) =
        (StarJoining.depOpAt (α := fun u : Fin 2 => (N.kind u).CoreIdx) ⟨1, by omega⟩ (spinHalfComp α) ⊗ₖ 1) *
        (1 ⊗ₖ StarJoining.nodeOpAt (mkNode1 r ⟨0, hL₂ r⟩) (leftTipOp α)) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]]
    rw [hU₀_conj_mul, hU₀_center1, hU₀_cell]; rfl
  have hU₀_H₁ : U₀ * N.H₁ * U₀ᴴ = WireTrotter.cellNetHamOf (Fin 2) (StarJoining.SegNode N.segLen) bs₀ := by
    let S₀ := WireTrotter.CellNetIdx (Fin 2) (StarJoining.SegNode N.segLen)
    have hlist_fin : ∀ {k : ℕ} (f : Fin k → Matrix S₀ S₀ ℂ),
        ((List.finRange k).map f).sum = ∑ i : Fin k, f i := fun f => list_map_finRange_sum f
    have hflat_fin : ∀ {k : ℕ} (g : Fin k → List (Matrix S₀ S₀ ℂ)),
        ((List.finRange k).flatMap g).sum = ∑ i : Fin k, (g i).sum := fun g => by
      rw [list_flatMap_sum, list_map_finRange_sum]
    have hcore0 : N.toSegNetwork.H_ext = 0 := by
      ext x y
      simp only [StarJoining.StarNetwork.toSegNetwork, StarJoining.depSum, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.zero_apply]
      change StarJoining.depOpAt (α := fun u : Fin 2 => (N.kind u).CoreIdx) 0 (0 : Matrix (Fin 2) (Fin 2) ℂ) x y +
        StarJoining.depOpAt (α := fun u : Fin 2 => (N.kind u).CoreIdx) 1 (0 : Matrix (Fin 2) (Fin 2) ℂ) x y = 0
      have h00 : (0 : Matrix (Fin 2) (Fin 2) ℂ) (x 0) (y 0) = 0 := rfl
      have h01 : (0 : Matrix (Fin 2) (Fin 2) ℂ) (x 1) (y 1) = 0 := rfl
      simp only [StarJoining.depOpAt, Matrix.of_apply, h00, h01, ite_self, add_zero]
    let T1 : Matrix N.Idx N.Idx ℂ :=
      (1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
        ∑ s : StarJoining.StarNetSeg N.kind 0, StarJoining.segChainHam N.toSegNetwork.len s
    let T2 : Matrix N.Idx N.Idx ℂ :=
      ∑ e : Fin (Fintype.card (Σ v : Fin 2, Fin (N.kind v).deg)), ∑ α : Fin 3,
        N.toSegNetwork.attOp e α ⊗ₖ
        StarJoining.nodeOpAt (StarJoining.segTipNode N.toSegNetwork.hlen (N.toSegNetwork.attTip e))
          (StarJoining.sideTipOp (N.toSegNetwork.attTip e).2 α)
    let T3 : Matrix N.Idx N.Idx ℂ :=
      (1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
        StarJoining.nodeBond
          (StarJoining.segTipNode N.toSegNetwork.hlen (N.toSegNetwork.joinL 0))
          (StarJoining.segTipNode N.toSegNetwork.hlen (N.toSegNetwork.joinR 0))
          (N.toSegNetwork.joinL 0).2 (N.toSegNetwork.joinR 0).2
    have hH₁_split : (N.H₁ : Matrix N.Idx N.Idx ℂ) = (T1 + T2) + T3 := by
      unfold StarJoining.StarNetwork.H₁ StarJoining.SegNetwork.H₁ StarJoining.SegNetwork.H₀ kronSum
      rw [hcore0, Matrix.zero_kronecker, zero_add, Fin.sum_univ_one]
      rfl
    rw [hH₁_split, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
    dsimp only [T1, T2, T3]
    have hjoin : U₀ * (((1 : Matrix _ _ ℂ) ⊗ₖ StarJoining.nodeBond
        (StarJoining.segTipNode N.toSegNetwork.hlen (N.toSegNetwork.joinL 0))
        (StarJoining.segTipNode N.toSegNetwork.hlen (N.toSegNetwork.joinR 0))
        (N.toSegNetwork.joinL 0).2 (N.toSegNetwork.joinR 0).2) : Matrix N.Idx N.Idx ℂ) * U₀ᴴ =
      WireTrotter.netBondOp
        (.cellRight (mkNode0 ⟨0, by omega⟩ ⟨m₁ - 1, by dsimp [L₁, m₁]; omega⟩))
        (.cellRight (mkNode1 ⟨0, by omega⟩ ⟨m₂ - 1, by dsimp [L₂, m₂]; omega⟩)) := by
      exact hU₀_nodeBond
        (mkNode0 ⟨0, by omega⟩ ⟨m₁ - 1, by dsimp [L₁, m₁]; omega⟩)
        (mkNode1 ⟨0, by omega⟩ ⟨m₂ - 1, by dsimp [L₂, m₂]; omega⟩) true true
    have hatt : U₀ * ((∑ e : Fin (Fintype.card (Σ v : Fin 2, Fin (N.kind v).deg)), ∑ α : Fin 3,
          N.toSegNetwork.attOp e α ⊗ₖ
          StarJoining.nodeOpAt (StarJoining.segTipNode N.toSegNetwork.hlen (N.toSegNetwork.attTip e))
            (StarJoining.sideTipOp (N.toSegNetwork.attTip e).2 α)) : Matrix N.Idx N.Idx ℂ) * U₀ᴴ =
        (∑ r : Fin d₁, WireTrotter.netBondOp (.center (0 : Fin 2)) (.cellLeft (mkNode0 r ⟨0, hL₁ r⟩))) +
        (∑ r : Fin d₂, WireTrotter.netBondOp (.center (1 : Fin 2)) (.cellLeft (mkNode1 r ⟨0, hL₂ r⟩))) := by
      have hterm0 : ∀ r : Fin d₁,
          U₀ * ((∑ α : Fin 3,
            N.toSegNetwork.attOp ((Fintype.equivFin (Σ v : Fin 2, Fin (N.kind v).deg)) ⟨⟨0, by omega⟩, r⟩) α ⊗ₖ
            StarJoining.nodeOpAt (StarJoining.segTipNode N.toSegNetwork.hlen
              (N.toSegNetwork.attTip ((Fintype.equivFin (Σ v : Fin 2, Fin (N.kind v).deg)) ⟨⟨0, by omega⟩, r⟩)))
              (StarJoining.sideTipOp (N.toSegNetwork.attTip
                ((Fintype.equivFin (Σ v : Fin 2, Fin (N.kind v).deg)) ⟨⟨0, by omega⟩, r⟩)).2 α)) : Matrix N.Idx N.Idx ℂ) * U₀ᴴ =
          WireTrotter.netBondOp (.center (0 : Fin 2)) (.cellLeft (mkNode0 r ⟨0, hL₁ r⟩)) := fun r => by
        have h1 : ∀ α : Fin 3,
            N.toSegNetwork.attOp ((Fintype.equivFin (Σ v : Fin 2, Fin (N.kind v).deg)) ⟨⟨0, by omega⟩, r⟩) α =
              StarJoining.depOpAt (α := fun u : Fin 2 => (N.kind u).CoreIdx) ⟨0, by omega⟩ (spinHalfComp α) := fun α => by
          dsimp only [StarJoining.StarNetwork.toSegNetwork]
          rw [Equiv.symm_apply_apply]; rfl
        have h2 : N.toSegNetwork.attTip ((Fintype.equivFin (Σ v : Fin 2, Fin (N.kind v).deg)) ⟨⟨0, by omega⟩, r⟩) =
            (Sum.inl ⟨⟨0, by omega⟩, r⟩, false) := by
          dsimp only [StarJoining.StarNetwork.toSegNetwork]
          rw [Equiv.symm_apply_apply]
        simp_rw [h1, h2]
        exact hU₀_att0 r
      have hterm1 : ∀ r : Fin d₂,
          U₀ * ((∑ α : Fin 3,
            N.toSegNetwork.attOp ((Fintype.equivFin (Σ v : Fin 2, Fin (N.kind v).deg)) ⟨⟨1, by omega⟩, r⟩) α ⊗ₖ
            StarJoining.nodeOpAt (StarJoining.segTipNode N.toSegNetwork.hlen
              (N.toSegNetwork.attTip ((Fintype.equivFin (Σ v : Fin 2, Fin (N.kind v).deg)) ⟨⟨1, by omega⟩, r⟩)))
              (StarJoining.sideTipOp (N.toSegNetwork.attTip
                ((Fintype.equivFin (Σ v : Fin 2, Fin (N.kind v).deg)) ⟨⟨1, by omega⟩, r⟩)).2 α)) : Matrix N.Idx N.Idx ℂ) * U₀ᴴ =
          WireTrotter.netBondOp (.center (1 : Fin 2)) (.cellLeft (mkNode1 r ⟨0, hL₂ r⟩)) := fun r => by
        have h1 : ∀ α : Fin 3,
            N.toSegNetwork.attOp ((Fintype.equivFin (Σ v : Fin 2, Fin (N.kind v).deg)) ⟨⟨1, by omega⟩, r⟩) α =
              StarJoining.depOpAt (α := fun u : Fin 2 => (N.kind u).CoreIdx) ⟨1, by omega⟩ (spinHalfComp α) := fun α => by
          dsimp only [StarJoining.StarNetwork.toSegNetwork]
          rw [Equiv.symm_apply_apply]; rfl
        have h2 : N.toSegNetwork.attTip ((Fintype.equivFin (Σ v : Fin 2, Fin (N.kind v).deg)) ⟨⟨1, by omega⟩, r⟩) =
            (Sum.inl ⟨⟨1, by omega⟩, r⟩, false) := by
          dsimp only [StarJoining.StarNetwork.toSegNetwork]
          rw [Equiv.symm_apply_apply]
        simp_rw [h1, h2]
        exact hU₀_att1 r
      rw [Matrix.mul_sum, Matrix.sum_mul,
        ← (Fintype.equivFin (Σ v : Fin 2, Fin (N.kind v).deg)).sum_comp,
        Fintype.sum_sigma, Fin.sum_univ_two]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ => hterm0 r) (Finset.sum_congr rfl fun r _ => hterm1 r)
    have hsegs : U₀ * (((1 : Matrix _ _ ℂ) ⊗ₖ ∑ s : StarJoining.StarNetSeg N.kind 0,
          StarJoining.segChainHam N.toSegNetwork.len s) : Matrix N.Idx N.Idx ℂ) * U₀ᴴ =
        ((1 : Matrix (Fin 2 → Fin 2) _ ℂ) ⊗ₖ
          WireTrotter.genPiSum (κ := fun _ : StarJoining.SegNode N.segLen => CellIdx) (fun _ => cellHam)) +
        (∑ r : Fin d₁, ∑ k : Fin (L₁ r - 1),
          WireTrotter.netBondOp (.cellRight (mkNode0 r ⟨k.val, by have := hL₁ r; omega⟩))
            (.cellLeft (mkNode0 r ⟨k.val + 1, by have := hL₁ r; omega⟩))) +
        (∑ r : Fin d₂, ∑ k : Fin (L₂ r - 1),
          WireTrotter.netBondOp (.cellRight (mkNode1 r ⟨k.val, by have := hL₂ r; omega⟩))
            (.cellLeft (mkNode1 r ⟨k.val + 1, by have := hL₂ r; omega⟩))) := by
      change U₀ * ((1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
          ∑ s : StarJoining.StarNetSeg N.kind 0, StarJoining.segChainHam N.segLen s) * U₀ᴴ = _
      have hsum_split : (∑ s : StarJoining.StarNetSeg N.kind 0, StarJoining.segChainHam N.segLen s) =
          (∑ nd : StarJoining.SegNode N.segLen, StarJoining.nodeOpAt nd cellHam) +
          (∑ s : StarJoining.StarNetSeg N.kind 0, ∑ k : Fin (N.segLen s - 1),
            StarJoining.nodeBond (⟨s, ⟨k.val, by have := N.hsegLen s; omega⟩⟩ : StarJoining.SegNode N.segLen)
              (⟨s, ⟨k.val + 1, by have := N.hsegLen s; omega⟩⟩ : StarJoining.SegNode N.segLen) true false) := by
        unfold StarJoining.segChainHam
        rw [Finset.sum_add_distrib]
        congr 1
        exact (Fintype.sum_sigma (f := fun nd : StarJoining.SegNode N.segLen => StarJoining.nodeOpAt nd cellHam)).symm
      have hkr_add : ∀ A B : Matrix (StarJoining.SegNode N.segLen → CellIdx) (StarJoining.SegNode N.segLen → CellIdx) ℂ,
          (1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ (A + B) =
            ((1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ A) +
            ((1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ B) := by
        intro A B; ext ⟨a, x⟩ ⟨a', y⟩; simp [Matrix.kroneckerMap_apply, mul_add]
      have hkr_sum : ∀ {ι' : Type} [Fintype ι']
          (f : ι' → Matrix (StarJoining.SegNode N.segLen → CellIdx) (StarJoining.SegNode N.segLen → CellIdx) ℂ),
          (1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ (∑ i : ι', f i) =
            ∑ i : ι', ((1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ f i) := by
        intro ι' _ f; ext ⟨a, x⟩ ⟨a', y⟩; simp [Matrix.kroneckerMap_apply, Finset.mul_sum]
      rw [hsum_split, hkr_add, Matrix.mul_add, Matrix.add_mul]
      have hcells0 : U₀ * ((1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
            ∑ nd : StarJoining.SegNode N.segLen, StarJoining.nodeOpAt nd cellHam) * U₀ᴴ =
          (1 : Matrix (Fin 2 → Fin 2) _ ℂ) ⊗ₖ
            WireTrotter.genPiSum (κ := fun _ : StarJoining.SegNode N.segLen => CellIdx) (fun _ => cellHam) := by
        rw [hkr_sum, Matrix.mul_sum, Matrix.sum_mul]
        simp_rw [hU₀_cell]
        ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
        simp [WireTrotter.genPiSum, Matrix.kroneckerMap_apply, Finset.mul_sum]
      rw [hcells0, add_assoc]
      refine congrArg₂ (· + ·) rfl ?_
      rw [Fintype.sum_sum_type, Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, add_zero,
        Fintype.sum_sigma, Fin.sum_univ_two, hkr_add, Matrix.mul_add, Matrix.add_mul]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [hkr_sum, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hkr_sum, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact hU₀_nodeBond ⟨Sum.inl ⟨0, r⟩, ⟨k.val, by omega⟩⟩
          ⟨Sum.inl ⟨0, r⟩, ⟨k.val + 1, by omega⟩⟩ true false
      · rw [hkr_sum, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hkr_sum, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        exact hU₀_nodeBond ⟨Sum.inl ⟨1, r⟩, ⟨k.val, by omega⟩⟩
          ⟨Sum.inl ⟨1, r⟩, ⟨k.val + 1, by omega⟩⟩ true false
    have hsplit_d : ∀ {d : ℕ} (hd : 1 ≤ d) (f : Fin d → Matrix S₀ S₀ ℂ),
        ∑ r : Fin d, f r = f ⟨0, by omega⟩ + ∑ r : Fin (d - 1), f ⟨r.val + 1, by omega⟩ := fun {d} hd f => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      rw [Fin.sum_univ_succ]; rfl
    rw [hsegs, hatt, hjoin, WireTrotter.cellNetHamOf]
    simp only [bs₀, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, List.map_map, List.map_flatMap]
    rw [hlist_fin, hlist_fin, hflat_fin, hflat_fin]
    have harm0_sum : (∑ r : Fin (d₁ - 1), ((arm0Bonds r).map fun b => WireTrotter.netBondOp b.1 b.2).sum) =
        (∑ r : Fin (d₁ - 1), WireTrotter.netBondOp (.center (0 : Fin 2)) (.cellLeft (mkNode0 ⟨r.val + 1, by omega⟩ ⟨0, hL₁ ⟨r.val + 1, by omega⟩⟩))) +
        (∑ r : Fin (d₁ - 1), ∑ k : Fin (L₁ ⟨r.val + 1, by omega⟩ - 1),
          WireTrotter.netBondOp (.cellRight (mkNode0 ⟨r.val + 1, by omega⟩ ⟨k.val, by have := hL₁ ⟨r.val + 1, by omega⟩; omega⟩))
            (.cellLeft (mkNode0 ⟨r.val + 1, by omega⟩ ⟨k.val + 1, by have := hL₁ ⟨r.val + 1, by omega⟩; omega⟩))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [arm0Bonds]
      simp only [List.map_cons, List.sum_cons, List.map_map, hlist_fin]
      congr 1
    have harm1_sum : (∑ r : Fin (d₂ - 1), ((arm1Bonds r).map fun b => WireTrotter.netBondOp b.1 b.2).sum) =
        (∑ r : Fin (d₂ - 1), WireTrotter.netBondOp (.center (1 : Fin 2)) (.cellLeft (mkNode1 ⟨r.val + 1, by omega⟩ ⟨0, hL₂ ⟨r.val + 1, by omega⟩⟩))) +
        (∑ r : Fin (d₂ - 1), ∑ k : Fin (L₂ ⟨r.val + 1, by omega⟩ - 1),
          WireTrotter.netBondOp (.cellRight (mkNode1 ⟨r.val + 1, by omega⟩ ⟨k.val, by have := hL₂ ⟨r.val + 1, by omega⟩; omega⟩))
            (.cellLeft (mkNode1 ⟨r.val + 1, by omega⟩ ⟨k.val + 1, by have := hL₂ ⟨r.val + 1, by omega⟩; omega⟩))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [arm1Bonds]
      simp only [List.map_cons, List.sum_cons, List.map_map, hlist_fin]
      congr 1
    rw [harm0_sum, harm1_sum,
        hsplit_d hd₁1 (fun r => WireTrotter.netBondOp (.center (0 : Fin 2)) (.cellLeft (mkNode0 r ⟨0, hL₁ r⟩))),
        hsplit_d hd₂1 (fun r => WireTrotter.netBondOp (.center (1 : Fin 2)) (.cellLeft (mkNode1 r ⟨0, hL₂ r⟩))),
        hsplit_d hd₁1 (fun r => ∑ k : Fin (L₁ r - 1),
          WireTrotter.netBondOp (.cellRight (mkNode0 r ⟨k.val, by have := hL₁ r; omega⟩))
            (.cellLeft (mkNode0 r ⟨k.val + 1, by have := hL₁ r; omega⟩))),
        hsplit_d hd₂1 (fun r => ∑ k : Fin (L₂ r - 1),
          WireTrotter.netBondOp (.cellRight (mkNode1 r ⟨k.val, by have := hL₂ r; omega⟩))
            (.cellLeft (mkNode1 r ⟨k.val + 1, by have := hL₂ r; omega⟩)))]
    have h0_eq : (∑ k : Fin (L₁ ⟨0, by omega⟩ - 1),
        WireTrotter.netBondOp (V := Fin 2) (.cellRight (mkNode0 ⟨0, by omega⟩ ⟨k.val, by have := hL₁ ⟨0, by omega⟩; omega⟩))
          (.cellLeft (mkNode0 ⟨0, by omega⟩ ⟨k.val + 1, by have := hL₁ ⟨0, by omega⟩; omega⟩))) =
        ∑ k : Fin (m₁ - 1),
          WireTrotter.netBondOp (V := Fin 2) (.cellRight (mkNode0 ⟨0, by omega⟩ ⟨k.val, by dsimp only [L₁, m₁]; simp only [↓reduceIte]; omega⟩))
            (.cellLeft (mkNode0 ⟨0, by omega⟩ ⟨k.val + 1, by dsimp only [L₁, m₁]; simp only [↓reduceIte]; omega⟩)) := rfl
    have h1_eq : (∑ k : Fin (L₂ ⟨0, by omega⟩ - 1),
        WireTrotter.netBondOp (V := Fin 2) (.cellRight (mkNode1 ⟨0, by omega⟩ ⟨k.val, by have := hL₂ ⟨0, by omega⟩; omega⟩))
          (.cellLeft (mkNode1 ⟨0, by omega⟩ ⟨k.val + 1, by have := hL₂ ⟨0, by omega⟩; omega⟩))) =
        ∑ k : Fin (m₂ - 1),
          WireTrotter.netBondOp (V := Fin 2) (.cellRight (mkNode1 ⟨0, by omega⟩ ⟨k.val, by dsimp only [L₂, m₂]; simp only [↓reduceIte]; omega⟩))
            (.cellLeft (mkNode1 ⟨0, by omega⟩ ⟨k.val + 1, by dsimp only [L₂, m₂]; simp only [↓reduceIte]; omega⟩)) := rfl
    rw [h0_eq, h1_eq]
    have hcomm : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Matrix S₀ S₀ ℂ),
        (((a0 + (a1 + a2) + (a3 + a4)) + ((a5 + a6) + (a7 + a8))) + a9) =
          a0 + ((((((a5 + a1) + a9) + a3) + a7) + (a6 + a2)) + (a8 + a4)) :=
      fun _ _ _ _ _ _ _ _ _ _ => by abel
    exact hcomm _ _ _ _ _ _ _ _ _ _
  have hU₁_H₁ : U₁ * WireTrotter.cellNetHamOf (Fin 2) (StarJoining.SegNode N.segLen) bs₀ * U₁ᴴ =
      WireTrotter.cellNetHamOf (Fin 2) (Fin M) (pairCanonBonds m d₁ d₂ halfLen (by omega) hh) := by
    refine WireTrotter.cellNetUnitary_conj_cellNetHamOf (Equiv.refl (Fin 2)) eCell flip bs₀ _ ?_
    let S₁ := WireTrotter.CellNetIdx (Fin 2) (Fin M)
    have hlist_fin : ∀ {k : ℕ} (f : Fin k → Matrix S₁ S₁ ℂ),
        ((List.finRange k).map f).sum = ∑ i : Fin k, f i := fun f => list_map_finRange_sum f
    have hflat_fin : ∀ {k : ℕ} (g : Fin k → List (Matrix S₁ S₁ ℂ)),
        ((List.finRange k).flatMap g).sum = ∑ i : Fin k, (g i).sum := fun g => by
      rw [list_flatMap_sum, list_map_finRange_sum]
    have hmap_nd0_0 : ∀ (i : Fin (L₁ ⟨0, by omega⟩)),
        eCell (mkNode0 ⟨0, by omega⟩ i) = ⟨i.val, by
          dsimp [M, pairTotalCells]; have hi : i.val < m₁ := by simpa [L₁] using i.isLt
          dsimp [m₁] at hi; omega⟩ ∧
        flip (mkNode0 ⟨0, by omega⟩ i) = false := fun i => ⟨by simp [eCell, toCellIdx, mkNode0], rfl⟩
    have hmap_nd1_0 : ∀ (i : Fin (L₂ ⟨0, by omega⟩)),
        eCell (mkNode1 ⟨0, by omega⟩ i) = ⟨m - 1 - i.val, by
          dsimp [M, pairTotalCells]; have hi : i.val < m₂ := by simpa [L₂] using i.isLt
          dsimp [m₂] at hi; omega⟩ ∧
        flip (mkNode1 ⟨0, by omega⟩ i) = true := fun i => ⟨by simp [eCell, toCellIdx, mkNode1], rfl⟩
    have hmap_nd0_arm : ∀ (r : Fin (d₁ - 1)) (i : Fin (L₁ ⟨r.val + 1, by omega⟩)),
        eCell (mkNode0 ⟨r.val + 1, by omega⟩ i) =
          ⟨m + r.val * halfLen + i.val, by
            dsimp [M, pairTotalCells]
            have hi : i.val < halfLen := by simpa [L₁] using i.isLt
            have h1 : (r.val + 1) * halfLen ≤ (d₁ - 1) * halfLen :=
              Nat.mul_le_mul_right halfLen (Nat.succ_le_of_lt r.isLt)
            rw [add_mul, one_mul] at h1; omega⟩ ∧
        flip (mkNode0 ⟨r.val + 1, by omega⟩ i) = false := fun r i =>
      ⟨by simp [eCell, toCellIdx, mkNode0], rfl⟩
    have hmap_nd1_arm : ∀ (r : Fin (d₂ - 1)) (i : Fin (L₂ ⟨r.val + 1, by omega⟩)),
        eCell (mkNode1 ⟨r.val + 1, by omega⟩ i) =
          ⟨m + (d₁ - 1) * halfLen + r.val * halfLen + i.val, by
            dsimp [M, pairTotalCells]
            have hi : i.val < halfLen := by simpa [L₂] using i.isLt
            have h1 : (r.val + 1) * halfLen ≤ (d₂ - 1) * halfLen :=
              Nat.mul_le_mul_right halfLen (Nat.succ_le_of_lt r.isLt)
            rw [add_mul, one_mul] at h1; omega⟩ ∧
        flip (mkNode1 ⟨r.val + 1, by omega⟩ i) = false := fun r i =>
      ⟨by simp [eCell, toCellIdx, mkNode1], by change decide (r.val + 1 = 0) = false; simp⟩
    let mainBond : Fin (m - 1) → Matrix S₁ S₁ ℂ := fun k =>
      WireTrotter.netBondOp
        (.cellRight ⟨k.val, by dsimp [M, pairTotalCells]; omega⟩)
        (.cellLeft ⟨k.val + 1, by dsimp [M, pairTotalCells]; omega⟩)
    have hmain_split :
        (∑ k : Fin (m₁ - 1), mainBond ⟨k.val, by dsimp [m₁]; omega⟩) +
        mainBond ⟨m₁ - 1, by dsimp [m₁]; omega⟩ +
        (∑ k : Fin (m₂ - 1), mainBond ⟨m - 2 - k.val, by dsimp [m₁, m₂]; omega⟩) =
        ∑ k : Fin (m - 1), mainBond k := by
      have hm_eq : (m₁ - 1) + 1 + (m₂ - 1) = m - 1 := by dsimp [m₁, m₂]; omega
      rw [← (finCongr hm_eq).sum_comp]
      rw [← (finSumFinEquiv (m := (m₁ - 1) + 1) (n := m₂ - 1)).sum_comp, Fintype.sum_sum_type,
          ← (finSumFinEquiv (m := m₁ - 1) (n := 1)).sum_comp, Fintype.sum_sum_type, Fin.sum_univ_one]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => rfl) ?_) ?_
      · congr 1
      · let rev : Fin (m₂ - 1) ≃ Fin (m₂ - 1) :=
          { toFun := fun k => ⟨(m₂ - 1) - 1 - k.val, by omega⟩
            invFun := fun k => ⟨(m₂ - 1) - 1 - k.val, by omega⟩
            left_inv := fun k => Fin.ext (by dsimp; omega)
            right_inv := fun k => Fin.ext (by dsimp; omega) }
        rw [← rev.sum_comp]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; exact Fin.ext (by simp [rev]; dsimp [m₁, m₂]; omega)
    simp only [bs₀, pairCanonBonds, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.map_map, List.map_flatMap]
    rw [hlist_fin, hlist_fin, hlist_fin, hflat_fin, hflat_fin, hflat_fin, hflat_fin]
    simp only [Function.comp_apply]
    have hp1 : WireTrotter.netBondOp
        (WireTrotter.mapPort (Equiv.refl (Fin 2)) eCell flip (.center 0))
        (WireTrotter.mapPort (Equiv.refl (Fin 2)) eCell flip (.cellLeft (mkNode0 ⟨0, by omega⟩ ⟨0, by dsimp [L₁, m₁]; omega⟩))) =
      WireTrotter.netBondOp (.center 0) (.cellLeft ⟨0, by dsimp [M, pairTotalCells]; omega⟩) := by
      simp [WireTrotter.mapPort, hmap_nd0_0]
    have hp2 : (∑ k : Fin (m₁ - 1), WireTrotter.netBondOp
        (WireTrotter.mapPort (Equiv.refl (Fin 2)) eCell flip (.cellRight (mkNode0 ⟨0, by omega⟩ ⟨k.val, by dsimp [L₁, m₁]; omega⟩)))
        (WireTrotter.mapPort (Equiv.refl (Fin 2)) eCell flip (.cellLeft (mkNode0 ⟨0, by omega⟩ ⟨k.val + 1, by dsimp [L₁, m₁]; omega⟩)))) =
      ∑ k : Fin (m₁ - 1), mainBond ⟨k.val, by dsimp [m₁]; omega⟩ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [WireTrotter.mapPort, hmap_nd0_0, mainBond]
    have hp3 : WireTrotter.netBondOp
        (WireTrotter.mapPort (Equiv.refl (Fin 2)) eCell flip (.cellRight (mkNode0 ⟨0, by omega⟩ ⟨m₁ - 1, by dsimp [L₁, m₁]; omega⟩)))
        (WireTrotter.mapPort (Equiv.refl (Fin 2)) eCell flip (.cellRight (mkNode1 ⟨0, by omega⟩ ⟨m₂ - 1, by dsimp [L₂, m₂]; omega⟩))) =
      mainBond ⟨m₁ - 1, by dsimp [m₁]; omega⟩ := by
      simp only [WireTrotter.mapPort, hmap_nd0_0, hmap_nd1_0, Bool.false_eq_true, ↓reduceIte, mainBond]
      exact congrArg (WireTrotter.netBondOp _) (congrArg WireTrotter.NetPort.cellLeft (Fin.ext (by dsimp [m₁, m₂]; omega)))
    have hp4 : (∑ k : Fin (m₂ - 1), WireTrotter.netBondOp
        (WireTrotter.mapPort (Equiv.refl (Fin 2)) eCell flip (.cellRight (mkNode1 ⟨0, by omega⟩ ⟨k.val, by dsimp [L₂, m₂]; omega⟩)))
        (WireTrotter.mapPort (Equiv.refl (Fin 2)) eCell flip (.cellLeft (mkNode1 ⟨0, by omega⟩ ⟨k.val + 1, by dsimp [L₂, m₂]; omega⟩)))) =
      ∑ k : Fin (m₂ - 1), mainBond ⟨m - 2 - k.val, by dsimp [m₁, m₂]; omega⟩ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [WireTrotter.mapPort, hmap_nd1_0, ↓reduceIte, mainBond]
      rw [WireTrotter.netBondOp_comm (by simp)]
      refine congrArg₂ WireTrotter.netBondOp
        (congrArg WireTrotter.NetPort.cellRight (Fin.ext (by dsimp; omega)))
        (congrArg WireTrotter.NetPort.cellLeft (Fin.ext (by dsimp; omega)))
    have hp5 : WireTrotter.netBondOp
        (WireTrotter.mapPort (Equiv.refl (Fin 2)) eCell flip (.center 1))
        (WireTrotter.mapPort (Equiv.refl (Fin 2)) eCell flip (.cellLeft (mkNode1 ⟨0, by omega⟩ ⟨0, by dsimp [L₂, m₂]; omega⟩))) =
      WireTrotter.netBondOp (.cellRight ⟨m - 1, by dsimp [M, pairTotalCells]; omega⟩) (.center 1) := by
      simp only [WireTrotter.mapPort, Equiv.refl_apply, hmap_nd1_0, ↓reduceIte, Nat.sub_zero]
      exact WireTrotter.netBondOp_comm (by simp)
    have hp6 : (∑ r : Fin (d₁ - 1), ((arm0Bonds r).map fun b =>
          WireTrotter.netBondOp (WireTrotter.mapPort (Equiv.refl (Fin 2)) eCell flip b.1)
            (WireTrotter.mapPort (Equiv.refl (Fin 2)) eCell flip b.2)).sum) =
        ∑ r : Fin (d₁ - 1), ((pairArmBonds M 0 (m + r.val * halfLen) halfLen hh (by
          dsimp [M, pairTotalCells]
          have h1 : (r.val + 1) * halfLen ≤ (d₁ - 1) * halfLen :=
            Nat.mul_le_mul_right halfLen (Nat.succ_le_of_lt r.isLt)
          rw [add_mul, one_mul] at h1; omega)).map fun b => WireTrotter.netBondOp b.1 b.2).sum := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [arm0Bonds, pairArmBonds]
      simp only [List.map_cons, List.sum_cons, List.map_map, hlist_fin, Function.comp_apply]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ => ?_)
      · simp [WireTrotter.mapPort, hmap_nd0_arm]
      · simp only [WireTrotter.mapPort, hmap_nd0_arm, Bool.false_eq_true, ↓reduceIte]
        exact congrArg (WireTrotter.netBondOp _) (congrArg WireTrotter.NetPort.cellLeft (Fin.ext (by dsimp; omega)))
    have hp7 : (∑ r : Fin (d₂ - 1), ((arm1Bonds r).map fun b =>
          WireTrotter.netBondOp (WireTrotter.mapPort (Equiv.refl (Fin 2)) eCell flip b.1)
            (WireTrotter.mapPort (Equiv.refl (Fin 2)) eCell flip b.2)).sum) =
        ∑ r : Fin (d₂ - 1), ((pairArmBonds M 1 (m + (d₁ - 1) * halfLen + r.val * halfLen) halfLen hh (by
          dsimp [M, pairTotalCells]
          have h1 : (r.val + 1) * halfLen ≤ (d₂ - 1) * halfLen :=
            Nat.mul_le_mul_right halfLen (Nat.succ_le_of_lt r.isLt)
          rw [add_mul, one_mul] at h1; omega)).map fun b => WireTrotter.netBondOp b.1 b.2).sum := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [arm1Bonds, pairArmBonds]
      simp only [List.map_cons, List.sum_cons, List.map_map, hlist_fin, Function.comp_apply]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ => ?_)
      · simp [WireTrotter.mapPort, hmap_nd1_arm]
      · simp only [WireTrotter.mapPort, hmap_nd1_arm, Bool.false_eq_true, ↓reduceIte]
        exact congrArg (WireTrotter.netBondOp _) (congrArg WireTrotter.NetPort.cellLeft (Fin.ext (by dsimp; omega)))
    rw [hp1, hp2, hp3, hp4, hp5, hp6, hp7]
    have hcomb : ∀ (a b c d e f g : Matrix S₁ S₁ ℂ),
        a + b + c + d + e + f + g = a + (b + c + d) + e + f + g := fun _ _ _ _ _ _ _ => by abel
    rw [hcomb, hmain_split]
  have hU₀_spin : ∀ α : Fin 3, U₀ * N.totSpin α * U₀ᴴ =
      cellNetTotSpin (Fin 2) (StarJoining.SegNode N.segLen) α := fun α => by
    have htot_eq : N.totSpin α =
        (StarJoining.depSum (α := fun u : Fin 2 => (N.kind u).CoreIdx)
          (fun v => (N.kind v).coreSpinComp α) ⊗ₖ
          (1 : Matrix (StarJoining.SegNode N.segLen → CellIdx) (StarJoining.SegNode N.segLen → CellIdx) ℂ)) +
        ((1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
          StarJoining.nodeSpinComp (StarJoining.SegNode N.segLen) α) := rfl
    rw [htot_eq, Matrix.mul_add, Matrix.add_mul]
    unfold cellNetTotSpin kronSum WireTrotter.genPiSum
    refine congrArg₂ (· + ·) ?_ ?_
    · unfold StarJoining.depSum
      have hkr : (∑ v : Fin 2, StarJoining.depOpAt (α := fun u : Fin 2 => (N.kind u).CoreIdx) v
            ((N.kind v).coreSpinComp α)) ⊗ₖ
          (1 : Matrix (StarJoining.SegNode N.segLen → CellIdx) (StarJoining.SegNode N.segLen → CellIdx) ℂ) =
          ∑ v : Fin 2, StarJoining.depOpAt (α := fun u : Fin 2 => (N.kind u).CoreIdx) v
            ((N.kind v).coreSpinComp α) ⊗ₖ
          (1 : Matrix (StarJoining.SegNode N.segLen → CellIdx) (StarJoining.SegNode N.segLen → CellIdx) ℂ) := by
        ext ⟨a, x⟩ ⟨a', y⟩; simp [Matrix.kroneckerMap_apply]; ring
      rw [hkr, Matrix.mul_sum, Matrix.sum_mul, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 := hU₀_center0 (spinHalfComp α)
      have h1 := hU₀_center1 (spinHalfComp α)
      ext ⟨a, x⟩ ⟨a', y⟩
      have h0' := congrFun (congrFun h0 (a, x)) (a', y)
      have h1' := congrFun (congrFun h1 (a, x)) (a', y)
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply] at h0' h1' ⊢
      change (U₀ * (StarJoining.depOpAt (α := fun u : Fin 2 => (N.kind u).CoreIdx) ⟨0, by omega⟩ (spinHalfComp α) ⊗ₖ
          (1 : Matrix (StarJoining.SegNode N.segLen → CellIdx) (StarJoining.SegNode N.segLen → CellIdx) ℂ)) * U₀ᴴ) (a, x) (a', y) +
        (U₀ * (StarJoining.depOpAt (α := fun u : Fin 2 => (N.kind u).CoreIdx) ⟨1, by omega⟩ (spinHalfComp α) ⊗ₖ
          (1 : Matrix (StarJoining.SegNode N.segLen → CellIdx) (StarJoining.SegNode N.segLen → CellIdx) ℂ)) * U₀ᴴ) (a, x) (a', y) = _
      rw [h0', h1']; ring
    · unfold StarJoining.nodeSpinComp
      have hkr : (1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
          (∑ nd : StarJoining.SegNode N.segLen, StarJoining.nodeOpAt nd (StarJoining.cellSpinComp α)) =
          ∑ nd : StarJoining.SegNode N.segLen, (1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
            StarJoining.nodeOpAt nd (StarJoining.cellSpinComp α) := by
        ext ⟨a, x⟩ ⟨a', y⟩; simp [Matrix.kroneckerMap_apply, Finset.mul_sum]
      rw [hkr, Matrix.mul_sum, Matrix.sum_mul]
      simp_rw [hU₀_cell]
      ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩; simp [Matrix.kroneckerMap_apply, Finset.mul_sum]
  have hU₀_rot : U₀ * pairStarRotX d₁ d₂ hd₁1 hd₁3 hd₂1 hd₂3 (fun _ => true) L₁ hL₁ L₂ hL₂ * U₀ᴴ =
      cellNetRotX (Fin 2) (StarJoining.SegNode N.segLen) := by
    ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
    rw [WireTrotter.permEquivMat_conj_apply]
    simp only [Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
      pairStarRotX, cellNetRotX, Matrix.kroneckerMap_apply, WireTrotter.genPiKron, Matrix.of_apply,
      Fin.prod_univ_two]
    rfl
  refine ⟨U, hU1, hU2, ?_, ?_, ?_⟩
  · dsimp [U]
    calc (U₁ * U₀) * N.H₁ * (U₁ * U₀)ᴴ = U₁ * (U₀ * N.H₁ * U₀ᴴ) * U₁ᴴ := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU₀_H₁, hU₁_H₁]
  · intro α; dsimp [U]
    calc (U₁ * U₀) * N.totSpin α * (U₁ * U₀)ᴴ = U₁ * (U₀ * N.totSpin α * U₀ᴴ) * U₁ᴴ := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU₀_spin α, cellNetUnitary_conj_cellNetTotSpin]
  · dsimp [U]
    calc (U₁ * U₀) * pairStarRotX d₁ d₂ hd₁1 hd₁3 hd₂1 hd₂3 (fun _ => true) L₁ hL₁ L₂ hL₂ * (U₁ * U₀)ᴴ
        = U₁ * (U₀ * pairStarRotX d₁ d₂ hd₁1 hd₁3 hd₂1 hd₂3 (fun _ => true) L₁ hL₁ L₂ hL₂ * U₀ᴴ) * U₁ᴴ := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU₀_rot, cellNetUnitary_conj_cellNetRotX]

/-- **Part 1A Master Equivalence**: `StarJoining.pairStarNetwork ... (fun _ => true)` is unitarily
    equivalent to `WireTrotter.segsActHam 2 (pairSegs m d1 d2 halfLen)`, intertwining `N.H₁`,
    `N.totSpin α`, and `N.totSpinSq` with `segsActHam`, `segsTotSpin`, and `segsTotSpinSq`! -/
theorem pairStarNetwork_unitary_segsActHam (d₁ d₂ m halfLen : ℕ)
    (hd₁1 : 1 ≤ d₁) (hd₁3 : d₁ ≤ 3) (hd₂1 : 1 ≤ d₂) (hd₂3 : d₂ ≤ 3)
    (hm : 2 ≤ m) (hh : 1 ≤ halfLen) :
    let m₁ := m / 2
    let m₂ := m - m / 2
    let L₁ : Fin d₁ → ℕ := fun r => if r.val = 0 then m₁ else halfLen
    let L₂ : Fin d₂ → ℕ := fun r => if r.val = 0 then m₂ else halfLen
    have hL₁ : ∀ r, 1 ≤ L₁ r := fun r => by dsimp [L₁, m₁]; split_ifs <;> omega
    have hL₂ : ∀ r, 1 ≤ L₂ r := fun r => by dsimp [L₂, m₂]; split_ifs <;> omega
    let N := StarJoining.pairStarNetwork d₁ d₂ hd₁1 hd₁3 hd₂1 hd₂3 (fun _ => true) L₁ hL₁ L₂ hL₂
    let segs := pairSegs m d₁ d₂ halfLen
    have hval : ValidSegs 2 segs := pairSegs_valid (by omega) hh
    ∃ U : Matrix (Fin (2 ^ 2) × (Fin (segsTotalDiamonds segs) → CellIdx)) N.Idx ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      U * N.H₁ * Uᴴ = WireTrotter.segsActHam 2 segs hval ∧
      (∀ α : Fin 3, U * N.totSpin α * Uᴴ = segsTotSpin 2 (segsTotalDiamonds segs) α) ∧
      U * N.totSpinSq * Uᴴ = segsTotSpinSq 2 (segsTotalDiamonds segs) := by
  intro m₁ m₂ L₁ L₂ hL₁ hL₂ N segs hval
  obtain ⟨U_N, hUN1, hUN2, hUN_H, hUN_S, _⟩ :=
    pairStarNetwork_conj_canon d₁ d₂ m halfLen hd₁1 hd₁3 hd₂1 hd₂3 hm hh
  let eC : Fin (segsTotalDiamonds segs) ≃ Fin (pairTotalCells m d₁ d₂ halfLen) :=
    finCongr (segsTotalDiamonds_pairSegs m d₁ d₂ halfLen)
  let U_seg := WireTrotter.cellNetUnitary (Equiv.refl (Fin 2)) eC (fun _ => false)
  have hUs1 : U_seg * U_segᴴ = 1 := WireTrotter.cellNetUnitary_mul_conjTranspose _ _ _
  have hUs2 : U_segᴴ * U_seg = 1 := WireTrotter.cellNetUnitary_conjTranspose_mul _ _ _
  have hUs_H := pairSegs_cellNetHamOf_conj m d₁ d₂ halfLen (by omega) hh
  let B := WireTrotter.bitsPermMat 2 (Fin (segsTotalDiamonds segs))
  have hB1 : B * Bᴴ = 1 := WireTrotter.bitsPermMat_mul_conjTranspose _ _
  have hB2 : Bᴴ * B = 1 := WireTrotter.bitsPermMat_conjTranspose_mul _ _
  let U : Matrix (Fin (2 ^ 2) × (Fin (segsTotalDiamonds segs) → CellIdx)) N.Idx ℂ := B * U_segᴴ * U_N
  have hU1 : U * Uᴴ = 1 := by
    dsimp [U]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U_N, hUN1, Matrix.one_mul, ← Matrix.mul_assoc U_segᴴ, hUs2, Matrix.one_mul, hB1]
  have hU2 : Uᴴ * U = 1 := by
    dsimp [U]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Bᴴ, hB2, Matrix.one_mul, ← Matrix.mul_assoc U_seg, hUs1, Matrix.one_mul, hUN2]
  have hU_H : U * N.H₁ * Uᴴ = WireTrotter.segsActHam 2 segs hval := by
    dsimp [U, WireTrotter.segsActHam]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    have hstep1 : B * U_segᴴ * U_N * N.H₁ * (U_Nᴴ * (U_seg * Bᴴ)) =
        B * (U_segᴴ * (U_N * N.H₁ * U_Nᴴ) * U_seg) * Bᴴ := by simp only [Matrix.mul_assoc]
    rw [hstep1, hUN_H, ← hUs_H]
    let Hseg : Matrix (WireTrotter.CellNetIdx (Fin 2) (Fin (segsTotalDiamonds segs)))
        (WireTrotter.CellNetIdx (Fin 2) (Fin (segsTotalDiamonds segs))) ℂ :=
      WireTrotter.compCellNetHam (componentOfSegs 2 segs hval) (WireTrotter.segsSiteEquiv 2 segs)
    have hstep2 : U_segᴴ * (U_seg * Hseg * U_segᴴ) * U_seg = Hseg := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U_segᴴ U_seg, hUs2, Matrix.one_mul, Matrix.mul_one]
    exact congrArg (fun X => B * X * Bᴴ) hstep2
  have hU_S : ∀ α : Fin 3, U * N.totSpin α * Uᴴ = segsTotSpin 2 (segsTotalDiamonds segs) α := fun α => by
    dsimp [U, segsTotSpin]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    have hstep1 : B * U_segᴴ * U_N * N.totSpin α * (U_Nᴴ * (U_seg * Bᴴ)) =
        B * (U_segᴴ * (U_N * N.totSpin α * U_Nᴴ) * U_seg) * Bᴴ := by simp only [Matrix.mul_assoc]
    rw [hstep1, hUN_S α, ← cellNetUnitary_conj_cellNetTotSpin (Equiv.refl (Fin 2)) eC (fun _ => false) α]
    have hstep2 : U_segᴴ * (U_seg * cellNetTotSpin (Fin 2) (Fin (segsTotalDiamonds segs)) α * U_segᴴ) * U_seg =
        cellNetTotSpin (Fin 2) (Fin (segsTotalDiamonds segs)) α := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U_segᴴ U_seg, hUs2, Matrix.one_mul, Matrix.mul_one]
    rw [hstep2]
  have hU_S2 : U * N.totSpinSq * Uᴴ = segsTotSpinSq 2 (segsTotalDiamonds segs) := by
    unfold StarJoining.StarNetwork.totSpinSq segsTotSpinSq
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    calc U * (N.totSpin α * N.totSpin α) * Uᴴ
        = (U * N.totSpin α * Uᴴ) * (U * N.totSpin α * Uᴴ) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul]
      _ = segsTotSpin 2 (segsTotalDiamonds segs) α * segsTotSpin 2 (segsTotalDiamonds segs) α := by
            rw [hU_S α]
  exact ⟨U, hU1, hU2, hU_H, hU_S, hU_S2⟩

/-- **Part 1B Master Equivalence**: `StarJoining.pairStarNetwork ... (fun _ => true)` is unitarily
    equivalent to `LoopExpansion.expPHam m _ ((d1 - 1) + (d2 - 1)) (fun _ => halfLen) _ (pairArmSide d1 d2) 1`,
    intertwining `pairStarRotX` with `LoopExpansion.sysGlobalRot _ 2`! -/
theorem pairStarNetwork_unitary_expPHam (d₁ d₂ m halfLen : ℕ)
    (hd₁1 : 1 ≤ d₁) (hd₁3 : d₁ ≤ 3) (hd₂1 : 1 ≤ d₂) (hd₂3 : d₂ ≤ 3)
    (hm : 2 ≤ m) (hh : 1 ≤ halfLen) :
    let m₁ := m / 2
    let m₂ := m - m / 2
    let L₁ : Fin d₁ → ℕ := fun r => if r.val = 0 then m₁ else halfLen
    let L₂ : Fin d₂ → ℕ := fun r => if r.val = 0 then m₂ else halfLen
    have hL₁ : ∀ r, 1 ≤ L₁ r := fun r => by dsimp [L₁, m₁]; split_ifs <;> omega
    have hL₂ : ∀ r, 1 ≤ L₂ r := fun r => by dsimp [L₂, m₂]; split_ifs <;> omega
    let N := StarJoining.pairStarNetwork d₁ d₂ hd₁1 hd₁3 hd₂1 hd₂3 (fun _ => true) L₁ hL₁ L₂ hL₂
    let kArms := (d₁ - 1) + (d₂ - 1)
    ∃ U : Matrix (LoopExpansion.SysPhys (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2) N.Idx ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      U * N.H₁ * Uᴴ = LoopExpansion.expPHam m (by omega) kArms (fun _ => halfLen) (fun _ => hh) (pairArmSide d₁ d₂) 1 ∧
      U * pairStarRotX d₁ d₂ hd₁1 hd₁3 hd₂1 hd₂3 (fun _ => true) L₁ hL₁ L₂ hL₂ * Uᴴ =
        LoopExpansion.sysGlobalRot (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 := by
  intro m₁ m₂ L₁ L₂ hL₁ hL₂ N kArms
  obtain ⟨U_N, hUN1, hUN2, hUN_H, _, hUN_R⟩ :=
    pairStarNetwork_conj_canon d₁ d₂ m halfLen hd₁1 hd₁3 hd₂1 hd₂3 hm hh
  obtain ⟨hUe1, hUe2, hUe_H, hUe_R⟩ := canon_conj_expPHam m d₁ d₂ halfLen (by omega) hh
  set U_e := WireTrotter.permEquivMat (canonToExpPEquiv m d₁ d₂ halfLen hh)
  let U := U_e * U_N
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · dsimp [U]; rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_N, hUN1, Matrix.one_mul, hUe1]
  · dsimp [U]; rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_eᴴ, hUe2, Matrix.one_mul, hUN2]
  · dsimp [U]; rw [conjTranspose_mul]
    calc U_e * U_N * N.H₁ * (U_Nᴴ * U_eᴴ) = U_e * (U_N * N.H₁ * U_Nᴴ) * U_eᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUN_H, hUe_H]
  · dsimp [U]; rw [conjTranspose_mul]
    calc U_e * U_N * pairStarRotX d₁ d₂ hd₁1 hd₁3 hd₂1 hd₂3 (fun _ => true) L₁ hL₁ L₂ hL₂ * (U_Nᴴ * U_eᴴ)
        = U_e * (U_N * pairStarRotX d₁ d₂ hd₁1 hd₁3 hd₂1 hd₂3 (fun _ => true) L₁ hL₁ L₂ hL₂ * U_Nᴴ) * U_eᴴ := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hUN_R, hUe_R]

/-! ### Exact Action of `cellNetRotX` on `S_tot^x` Integer Eigenvectors & Pair Low-Space Traces -/

private def rotXDiagU2 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![1, 1; 1, -1]

private def rotXDiagU3 : Matrix (Fin 3) (Fin 3) ℂ :=
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  !![(2 : ℂ)⁻¹, -s, (2 : ℂ)⁻¹; s, 0, -s; (2 : ℂ)⁻¹, s, (2 : ℂ)⁻¹]

private lemma inv_sqrt2_sq_local :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private lemma rotXDiagU2_unit : rotXDiagU2 * rotXDiagU2ᴴ = 1 ∧ rotXDiagU2ᴴ * rotXDiagU2 = 1 := by
  have hh : rotXDiagU2ᴴ = rotXDiagU2 := by ext i j; fin_cases i <;> fin_cases j <;> simp [rotXDiagU2]
  have hm : rotXDiagU2 * rotXDiagU2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotXDiagU2, Matrix.mul_apply, Fin.sum_univ_two, inv_sqrt2_sq_local] <;> norm_num
  exact ⟨by rw [hh, hm], by rw [hh, hm]⟩

private lemma rotXDiagU3_unit : rotXDiagU3 * rotXDiagU3ᴴ = 1 ∧ rotXDiagU3ᴴ * rotXDiagU3 = 1 := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := inv_sqrt2_sq_local
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotXDiagU3, Matrix.mul_apply, Fin.sum_univ_three, hsq, map_ofNat] <;> norm_num)

/-- On `CellNetIdx (Fin 2) (Fin M)` (2 qubits + `M` cells), EVERY eigenvalue of `S_tot^x` is an
    integer `k : ℤ`, and `cellNetRotX` acts on any `k`-eigenvector of `S_tot^x` by `((-1 : ℂ) ^ k.natAbs)`
    (in particular `+1` on `k = 0`, `-1` on `k = ±1`)! -/
lemma cellNetRotX_mulVec_of_spinX_eig (M : ℕ) (ψ : WireTrotter.CellNetIdx (Fin 2) (Fin M) → ℂ)
    (k : ℤ) (hk : cellNetTotSpin (Fin 2) (Fin M) 0 *ᵥ ψ = ((k : ℤ) : ℂ) • ψ) :
    cellNetRotX (Fin 2) (Fin M) *ᵥ ψ = (((-1 : ℝ) ^ k.natAbs : ℝ) : ℂ) • ψ := by
  let Ucell : Matrix CellIdx CellIdx ℂ := rotXDiagU2 ⊗ₖ (rotXDiagU3 ⊗ₖ rotXDiagU2)
  have hUcell_1 : Ucell * Ucellᴴ = 1 := by
    dsimp [Ucell]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      rotXDiagU2_unit.1, rotXDiagU3_unit.1, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hUcell_2 : Ucellᴴ * Ucell = 1 := by
    dsimp [Ucell]; rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      rotXDiagU2_unit.2, rotXDiagU3_unit.2, Matrix.one_kronecker_one, Matrix.one_kronecker_one]
  have hU2_sX : rotXDiagU2ᴴ * spinHalfX * rotXDiagU2 =
      Matrix.diagonal (fun a : Fin 2 => if a = 0 then ((1 / 2 : ℝ) : ℂ) else ((-(1 / 2) : ℝ) : ℂ)) := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, inv_sqrt2_sq_local]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotXDiagU2, spinHalfX, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | done | (ring_nf; rw [hsq]; ring)
  have hU2_rX : rotXDiagU2ᴴ * StarJoining.rotXHalf * rotXDiagU2 =
      Matrix.diagonal (fun a : Fin 2 => if a = 0 then Complex.I else -Complex.I) := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, inv_sqrt2_sq_local]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotXDiagU2, StarJoining.rotXHalf, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | done | (ring_nf; rw [hsq]; ring)
  have hU3_sX : rotXDiagU3ᴴ * spin1X * rotXDiagU3 =
      Matrix.diagonal (fun d : Fin 3 => ((1 - (d.val : ℤ) : ℤ) : ℂ)) := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := inv_sqrt2_sq_local
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, hsq]
    have hinv2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 * 2 = 1 := by rw [hsq2]; norm_num
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotXDiagU3, spin1X, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]
    all_goals ring_nf
    all_goals simp [hsq2]
  have hU3_rX : rotXDiagU3ᴴ * StarJoining.rotXOne * rotXDiagU3 =
      Matrix.diagonal (fun d : Fin 3 => if d = 1 then (1 : ℂ) else -1) := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := inv_sqrt2_sq_local
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, hsq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotXDiagU3, StarJoining.rotXOne, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]
    all_goals ring_nf
    all_goals simp [hsq2]
    all_goals norm_num
  have hcell_sX_eq : StarJoining.cellSx =
      (spinHalfX ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) +
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spin1X ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) +
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ spinHalfX)) := by
    have hhalf : ((2 : ℂ)⁻¹) • (spinHalfSp + spinHalfSm) = spinHalfX := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [spinHalfSp, spinHalfSm, spinHalfX]
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * (2 : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      field_simp [hne]; rw [sq]; exact hsq
    have hone : ((2 : ℂ)⁻¹) • (spin1Sp + spin1Sm) = spin1X := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [spin1Sp, spin1Sm, spin1X, mul_comm (2 : ℂ)⁻¹, hs2]
    unfold StarJoining.cellSx cellSp cellSm
    ext ⟨a, d, b⟩ ⟨a', d', b'⟩
    have h1 := congrFun (congrFun hhalf a) a'
    have h2 := congrFun (congrFun hone d) d'
    have h3 := congrFun (congrFun hhalf b) b'
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, smul_eq_mul] at h1 h2 h3 ⊢
    linear_combination h1 * ((1 : Matrix (Fin 3) (Fin 3) ℂ) d d' * (1 : Matrix (Fin 2) (Fin 2) ℂ) b b') +
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) a a' * (h2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) b b')) +
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) a a' * ((1 : Matrix (Fin 3) (Fin 3) ℂ) d d' * h3))
  let cellEig : CellIdx → ℤ := fun ⟨a, d, b⟩ =>
    (if a = 0 then (1 : ℤ) else 0) + (if b = 0 then (1 : ℤ) else 0) - 1 + (1 - (d.val : ℤ))
  have hUcell_sX : Ucellᴴ * StarJoining.cellSx * Ucell =
      Matrix.diagonal (fun x : CellIdx => ((cellEig x : ℤ) : ℂ)) := by
    rw [hcell_sX_eq]
    dsimp [Ucell]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, rotXDiagU2_unit.2, rotXDiagU3_unit.2, hU2_sX, hU3_sX]
    ext ⟨a, d, b⟩ ⟨a', d', b'⟩
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, cellEig]
    by_cases ha : a = a' <;> by_cases hd : d = d' <;> by_cases hb : b = b'
    · subst ha hd hb
      fin_cases a <;> fin_cases d <;> fin_cases b <;> norm_num
    · simp [ha, hd, hb]
    · simp [ha, hd, hb]
    · simp [ha, hd, hb]
    · simp [ha, hd, hb]
    · simp [ha, hd, hb]
    · simp [ha, hd, hb]
    · simp [ha, hd, hb]
  have hUcell_rX : Ucellᴴ * StarJoining.cellRotX * Ucell =
      Matrix.diagonal (fun x : CellIdx => (((-1 : ℝ) ^ (cellEig x).natAbs : ℝ) : ℂ)) := by
    dsimp [Ucell, StarJoining.cellRotX]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hU2_rX, hU3_rX]
    ext ⟨a, d, b⟩ ⟨a', d', b'⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, cellEig]
    by_cases ha : a = a' <;> by_cases hd : d = d' <;> by_cases hb : b = b'
    · subst ha hd hb
      fin_cases a <;> fin_cases d <;> fin_cases b <;>
        simp [Complex.I_mul_I]
    · simp [ha, hd, hb]
    · simp [ha, hd, hb]
    · simp [ha, hd, hb]
    · simp [ha, hd, hb]
    · simp [ha, hd, hb]
    · simp [ha, hd, hb]
    · simp [ha, hd, hb]
  let W : Matrix (WireTrotter.CellNetIdx (Fin 2) (Fin M)) (WireTrotter.CellNetIdx (Fin 2) (Fin M)) ℂ :=
    WireTrotter.genPiKron (κ := fun _ : Fin 2 => Fin 2) (fun _ => rotXDiagU2) ⊗ₖ
    WireTrotter.genPiKron (κ := fun _ : Fin M => CellIdx) (fun _ => Ucell)
  have hW1 : W * Wᴴ = 1 := by
    dsimp [W]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      genPiKron_conjTranspose, genPiKron_conjTranspose, WireTrotter.genPiKron_mul, WireTrotter.genPiKron_mul]
    simp_rw [rotXDiagU2_unit.1, hUcell_1, genPiKron_one, Matrix.one_kronecker_one]
  have hW2 : Wᴴ * W = 1 := by
    dsimp [W]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      genPiKron_conjTranspose, genPiKron_conjTranspose, WireTrotter.genPiKron_mul, WireTrotter.genPiKron_mul]
    simp_rw [rotXDiagU2_unit.2, hUcell_2, genPiKron_one, Matrix.one_kronecker_one]
  let totEig : WireTrotter.CellNetIdx (Fin 2) (Fin M) → ℤ := fun ⟨u, w⟩ =>
    ((if u 0 = 0 then (1 : ℤ) else 0) + (if u 1 = 0 then (1 : ℤ) else 0) - 1) + ∑ c : Fin M, cellEig (w c)
  have hW_sX : Wᴴ * cellNetTotSpin (Fin 2) (Fin M) 0 * W =
      Matrix.diagonal (fun p => ((totEig p : ℤ) : ℂ)) := by
    dsimp [W, cellNetTotSpin, kronSum, WireTrotter.genPiSum]
    rw [Matrix.conjTranspose_kronecker, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one, genPiKron_conjTranspose, genPiKron_conjTranspose,
      WireTrotter.genPiKron_mul, WireTrotter.genPiKron_mul]
    simp_rw [rotXDiagU2_unit.2, hUcell_2, genPiKron_one]
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    have h1 : ∀ v : Fin 2,
        WireTrotter.genPiKron (fun _ : Fin 2 => rotXDiagU2ᴴ) *
          WireTrotter.genPiOpAt (κ := fun _ : Fin 2 => Fin 2) v (spinHalfComp 0) *
          WireTrotter.genPiKron (fun _ : Fin 2 => rotXDiagU2) =
        WireTrotter.genPiOpAt (κ := fun _ : Fin 2 => Fin 2) v
          (Matrix.diagonal (fun a : Fin 2 => if a = 0 then ((1 / 2 : ℝ) : ℂ) else ((-(1 / 2) : ℝ) : ℂ))) := fun v => by
      have := genPiKron_conj_genPiOpAt (fun _ : Fin 2 => rotXDiagU2) (fun _ => rotXDiagU2_unit.2) v spinHalfX
      rw [genPiKron_conjTranspose] at this
      simpa [spinHalfComp, hU2_sX] using this
    have h2 : ∀ c : Fin M,
        WireTrotter.genPiKron (fun _ : Fin M => Ucellᴴ) *
          WireTrotter.genPiOpAt (κ := fun _ : Fin M => CellIdx) c (StarJoining.cellSpinComp 0) *
          WireTrotter.genPiKron (fun _ : Fin M => Ucell) =
        WireTrotter.genPiOpAt (κ := fun _ : Fin M => CellIdx) c
          (Matrix.diagonal (fun x : CellIdx => ((cellEig x : ℤ) : ℂ))) := fun c => by
      have := genPiKron_conj_genPiOpAt (fun _ : Fin M => Ucell) (fun _ => hUcell_2) c StarJoining.cellSx
      rw [genPiKron_conjTranspose] at this
      simpa [StarJoining.cellSpinComp, hUcell_sX] using this
    simp_rw [h1, h2]
    ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.one_apply,
      WireTrotter.genPiOpAt, Matrix.of_apply, Matrix.diagonal_apply, totEig]
    by_cases hu : u₁ = u₂ <;> by_cases hw : w₁ = w₂
    · subst hu hw
      simp only [↓reduceIte, mul_one, one_mul, Fin.sum_univ_two, implies_true, Int.cast_add,
        Int.cast_sub, Int.cast_one, Int.cast_sum]
      have hpair : (if u₁ 0 = 0 then ((1 / 2 : ℝ) : ℂ) else ((-(1 / 2) : ℝ) : ℂ)) +
          (if u₁ 1 = 0 then ((1 / 2 : ℝ) : ℂ) else ((-(1 / 2) : ℝ) : ℂ)) =
          (((if u₁ 0 = 0 then (1 : ℤ) else 0) : ℤ) : ℂ) + (((if u₁ 1 = 0 then (1 : ℤ) else 0) : ℤ) : ℂ) - 1 := by
        by_cases h0 : u₁ 0 = 0 <;> by_cases h1' : u₁ 1 = 0 <;> simp [h0, h1'] <;> norm_num
      rw [hpair]
    · have hne : (u₁, w₁) ≠ (u₂, w₂) := fun h => hw (congrArg Prod.snd h)
      rw [ite_eq_right hne, ite_eq_right hw, mul_zero, zero_add]
      rw [Finset.sum_eq_zero fun c _ => ?_, mul_zero]
      by_cases hc : ∀ r : Fin M, r ≠ c → w₁ r = w₂ r
      · have hne_c : w₁ c ≠ w₂ c := fun h => hw (funext fun j => if hj : j = c then hj ▸ h else hc j hj)
        simp [hne_c]
      · simp [hc]
    · have hne : (u₁, w₁) ≠ (u₂, w₂) := fun h => hu (congrArg Prod.fst h)
      rw [ite_eq_right hne, ite_eq_right hu, zero_mul, add_zero]
      rw [Finset.sum_eq_zero fun v _ => ?_, zero_mul]
      by_cases hv : ∀ r : Fin 2, r ≠ v → u₁ r = u₂ r
      · have hne_v : u₁ v ≠ u₂ v := fun h => hu (funext fun j => if hj : j = v then hj ▸ h else hv j hj)
        simp [hne_v]
      · simp [hv]
    · have hne : (u₁, w₁) ≠ (u₂, w₂) := fun h => hu (congrArg Prod.fst h)
      simp [hne, hu, hw]
  have hW_rX : Wᴴ * cellNetRotX (Fin 2) (Fin M) * W =
      Matrix.diagonal (fun p => (((-1 : ℝ) ^ (totEig p).natAbs : ℝ) : ℂ)) := by
    dsimp [W, cellNetRotX]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      genPiKron_conjTranspose, genPiKron_conjTranspose, WireTrotter.genPiKron_mul, WireTrotter.genPiKron_mul,
      WireTrotter.genPiKron_mul, WireTrotter.genPiKron_mul]
    simp_rw [hU2_rX, hUcell_rX]
    ext ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
    simp only [Matrix.kroneckerMap_apply, WireTrotter.genPiKron, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hu : u₁ = u₂ <;> by_cases hw : w₁ = w₂
    · subst hu hw
      simp only [↓reduceIte, Fin.prod_univ_two]
      have hneg_pow : ∀ a b : ℤ,
          (((-1 : ℝ) ^ a.natAbs : ℝ) : ℂ) * (((-1 : ℝ) ^ b.natAbs : ℝ) : ℂ) =
          (((-1 : ℝ) ^ (a + b).natAbs : ℝ) : ℂ) := fun a b => by
        rw [← Complex.ofReal_mul, ← pow_add]
        congr 1
        have hmod : (a.natAbs + b.natAbs) % 2 = (a + b).natAbs % 2 := by omega
        have hpar : Even (a.natAbs + b.natAbs) ↔ Even (a + b).natAbs := by
          rw [Nat.even_iff, Nat.even_iff, hmod]
        by_cases hp : Even (a + b).natAbs
        · rw [hp.neg_one_pow, (hpar.mpr hp).neg_one_pow]
        · have ho1 : Odd (a + b).natAbs := Nat.not_even_iff_odd.mp hp
          have ho2 : Odd (a.natAbs + b.natAbs) := Nat.not_even_iff_odd.mp (fun h => hp (hpar.mp h))
          rw [ho1.neg_one_pow, ho2.neg_one_pow]
      have hprod_cell : ∏ c : Fin M, (((-1 : ℝ) ^ (cellEig (w₁ c)).natAbs : ℝ) : ℂ) =
          (((-1 : ℝ) ^ (∑ c : Fin M, cellEig (w₁ c)).natAbs : ℝ) : ℂ) := by
        have hgen : ∀ s : Finset (Fin M),
            ∏ c ∈ s, (((-1 : ℝ) ^ (cellEig (w₁ c)).natAbs : ℝ) : ℂ) =
            (((-1 : ℝ) ^ (∑ c ∈ s, cellEig (w₁ c)).natAbs : ℝ) : ℂ) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, hneg_pow]
        exact hgen Finset.univ
      have hq : (if u₁ 0 = 0 then Complex.I else -Complex.I) * (if u₁ 1 = 0 then Complex.I else -Complex.I) =
          (((-1 : ℝ) ^ ((if u₁ 0 = 0 then (1 : ℤ) else 0) + (if u₁ 1 = 0 then (1 : ℤ) else 0) - 1).natAbs : ℝ) : ℂ) := by
        by_cases h0 : u₁ 0 = 0 <;> by_cases h1' : u₁ 1 = 0 <;> simp [h0, h1', Complex.I_mul_I]
      rw [hq, hprod_cell, hneg_pow]
    · have hne : (u₁, w₁) ≠ (u₂, w₂) := fun h => hw (congrArg Prod.snd h)
      rw [ite_eq_right hne]
      obtain ⟨c, hc⟩ : ∃ c, w₁ c ≠ w₂ c := by by_contra hall; push Not at hall; exact hw (funext hall)
      rw [Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc]), mul_zero]
    · have hne : (u₁, w₁) ≠ (u₂, w₂) := fun h => hu (congrArg Prod.fst h)
      rw [ite_eq_right hne]
      obtain ⟨v, hv⟩ : ∃ v, u₁ v ≠ u₂ v := by by_contra hall; push Not at hall; exact hu (funext hall)
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), zero_mul]
    · have hne : (u₁, w₁) ≠ (u₂, w₂) := fun h => hu (congrArg Prod.fst h)
      rw [ite_eq_right hne]
      obtain ⟨v, hv⟩ : ∃ v, u₁ v ≠ u₂ v := by by_contra hall; push Not at hall; exact hu (funext hall)
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), zero_mul]
  let z := Wᴴ *ᵥ ψ
  have hz_eig : ∀ p, totEig p ≠ k → z p = 0 := fun p hne => by
    have hD : Matrix.diagonal (fun q => ((totEig q : ℤ) : ℂ)) *ᵥ z = ((k : ℤ) : ℂ) • z := by
      rw [← hW_sX]; dsimp [z]
      calc (Wᴴ * cellNetTotSpin (Fin 2) (Fin M) 0 * W) *ᵥ (Wᴴ *ᵥ ψ)
          = (Wᴴ * cellNetTotSpin (Fin 2) (Fin M) 0) *ᵥ ((W * Wᴴ) *ᵥ ψ) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Wᴴ *ᵥ (cellNetTotSpin (Fin 2) (Fin M) 0 *ᵥ ψ) := by
              rw [hW1, one_mulVec, ← Matrix.mulVec_mulVec]
        _ = ((k : ℤ) : ℂ) • (Wᴴ *ᵥ ψ) := by rw [hk, Matrix.mulVec_smul]
    have hp := congrFun hD p
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hp
    have hsub : (((totEig p : ℤ) : ℂ) - ((k : ℤ) : ℂ)) * z p = 0 := by linear_combination hp
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Int.cast_injective.ne hne))
  have hRz : (Wᴴ * cellNetRotX (Fin 2) (Fin M) * W) *ᵥ z = (((-1 : ℝ) ^ k.natAbs : ℝ) : ℂ) • z := by
    rw [hW_rX]; ext p
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hp : totEig p = k
    · rw [hp]
    · rw [hz_eig p hp, mul_zero, mul_zero]
  calc cellNetRotX (Fin 2) (Fin M) *ᵥ ψ
      = (W * (Wᴴ * cellNetRotX (Fin 2) (Fin M) * W) * Wᴴ) *ᵥ ψ := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc W Wᴴ, hW1, Matrix.one_mul, Matrix.mul_one]
    _ = W *ᵥ ((Wᴴ * cellNetRotX (Fin 2) (Fin M) * W) *ᵥ z) := by
          simp only [z, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = (((-1 : ℝ) ^ k.natAbs : ℝ) : ℂ) • ψ := by
          rw [hRz, Matrix.mulVec_smul]; dsimp [z]; rw [Matrix.mulVec_mulVec, hW1, one_mulVec]

private lemma vec_comb1 {ι : Type*} (s2 : ℂ) (a b c : ι → ℂ) :
    (2 : ℂ)⁻¹ • ((-1 : ℂ) • a) + s2 • b + (2 : ℂ)⁻¹ • ((-1 : ℂ) • c) =
      -((2 : ℂ)⁻¹ • a - s2 • b + (2 : ℂ)⁻¹ • c) := by
  ext x; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma vec_comb2 {ι : Type*} (s2 : ℂ) (a b c : ι → ℂ) :
    (2 : ℂ)⁻¹ • ((-1 : ℂ) • a) - s2 • b + (2 : ℂ)⁻¹ • ((-1 : ℂ) • c) =
      -((2 : ℂ)⁻¹ • a + s2 • b + (2 : ℂ)⁻¹ • c) := by
  ext x; simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma vec_comb3 {ι : Type*} (s2 : ℂ) (a c : ι → ℂ) :
    s2 • ((-1 : ℂ) • a - (-1 : ℂ) • c) = -(s2 • (a - c)) := by
  ext x; simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

set_option maxHeartbeats 400000 in
/-- On any pair `N = pairStarNetwork ... (fun _ => true)` with `m ≥ 2` and gap above the
    4-dimensional low space `{ψ_s, ψ_t 0, ψ_t 1, ψ_t 2}`, `pairStarRotX` acts as `+1` on the
    singlet `ψ_s` and has trace `-1` on the 3-dimensional triplet subspace `span {ψ_t a}`! -/
theorem pairStarRotX_low_traces (d₁ d₂ m halfLen : ℕ)
    (hd₁1 : 1 ≤ d₁) (hd₁3 : d₁ ≤ 3) (hd₂1 : 1 ≤ d₂) (hd₂3 : d₂ ≤ 3)
    (hm : 2 ≤ m) (hh : 1 ≤ halfLen) :
    let m₁ := m / 2
    let m₂ := m - m / 2
    let L₁ : Fin d₁ → ℕ := fun r => if r.val = 0 then m₁ else halfLen
    let L₂ : Fin d₂ → ℕ := fun r => if r.val = 0 then m₂ else halfLen
    have hL₁ : ∀ r, 1 ≤ L₁ r := fun r => by dsimp [L₁, m₁]; split_ifs <;> omega
    have hL₂ : ∀ r, 1 ≤ L₂ r := fun r => by dsimp [L₂, m₂]; split_ifs <;> omega
    let N := StarJoining.pairStarNetwork d₁ d₂ hd₁1 hd₁3 hd₂1 hd₂3 (fun _ => true) L₁ hL₁ L₂ hL₂
    let R := pairStarRotX d₁ d₂ hd₁1 hd₁3 hd₂1 hd₂3 (fun _ => true) L₁ hL₁ L₂ hL₂
    ∀ (E_s E_t g : ℝ) (ψ_s : N.Idx → ℂ) (ψ_t : Fin 3 → N.Idx → ℂ),
      (∀ α : Fin 3, N.H₁ * N.totSpin α = N.totSpin α * N.H₁) →
      E_t < min E_s E_t + g →
      star ψ_s ⬝ᵥ ψ_s = 1 →
      (∀ a : Fin 3, star ψ_s ⬝ᵥ ψ_t a = 0) →
      (∀ a b : Fin 3, star (ψ_t a) ⬝ᵥ ψ_t b = if a = b then 1 else 0) →
      N.H₁ *ᵥ ψ_s = ((E_s : ℝ) : ℂ) • ψ_s →
      (∀ α : Fin 3, N.totSpin α *ᵥ ψ_s = 0) →
      (∀ a : Fin 3, N.H₁ *ᵥ ψ_t a = ((E_t : ℝ) : ℂ) • ψ_t a ∧
        N.totSpinSq *ᵥ ψ_t a = (2 : ℂ) • ψ_t a) →
      N.totSpin 2 *ᵥ ψ_t 0 = (1 : ℂ) • ψ_t 0 →
      N.totSpin 2 *ᵥ ψ_t 1 = 0 →
      N.totSpin 2 *ᵥ ψ_t 2 = (-1 : ℂ) • ψ_t 2 →
      (∀ v : N.Idx → ℂ, star ψ_s ⬝ᵥ v = 0 → (∀ a : Fin 3, star (ψ_t a) ⬝ᵥ v = 0) →
        (min E_s E_t + g) * normSqG v ≤ rayleighG N.H₁ v) →
      R *ᵥ ψ_s = ψ_s ∧
      (∑ a : Fin 3, star (ψ_t a) ⬝ᵥ (R *ᵥ ψ_t a)) = -1 := by
  intro m₁ m₂ L₁ L₂ hL₁ hL₂ N R E_s E_t g ψ_s ψ_t hH_comm hEt_lt hψs_dot hst_orth hψt_orth
    hψs_H hψs_spin hψt_HS2 hSz0 hSz1 hSz2 hgap
  let M := pairTotalCells m d₁ d₂ halfLen
  obtain ⟨U, hU1, hU2, _, hUS', hUR'⟩ :=
    pairStarNetwork_conj_canon d₁ d₂ m halfLen hd₁1 hd₁3 hd₂1 hd₂3 hm hh
  have hUS : ∀ α : Fin 3, U * N.totSpin α * Uᴴ = cellNetTotSpin (Fin 2) (Fin M) α := hUS'
  have hUR : U * R * Uᴴ = cellNetRotX (Fin 2) (Fin M) := hUR'
  have hR_of_Sx : ∀ (v : N.Idx → ℂ) (k : ℤ),
      N.totSpin 0 *ᵥ v = ((k : ℤ) : ℂ) • v → R *ᵥ v = (((-1 : ℝ) ^ k.natAbs : ℝ) : ℂ) • v := fun v k hv => by
    have hUv : cellNetTotSpin (Fin 2) (Fin (pairTotalCells m d₁ d₂ halfLen)) 0 *ᵥ (U *ᵥ v) =
        ((k : ℤ) : ℂ) • (U *ᵥ v) := by
      rw [← hUS 0]
      calc (U * N.totSpin 0 * Uᴴ) *ᵥ (U *ᵥ v)
          = (U * N.totSpin 0) *ᵥ ((Uᴴ * U) *ᵥ v) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = U *ᵥ (N.totSpin 0 *ᵥ v) := by rw [hU2, one_mulVec, ← Matrix.mulVec_mulVec]
        _ = ((k : ℤ) : ℂ) • (U *ᵥ v) := by rw [hv, Matrix.mulVec_smul]
    have hRU := cellNetRotX_mulVec_of_spinX_eig (pairTotalCells m d₁ d₂ halfLen) (U *ᵥ v) k hUv
    rw [← hUR] at hRU
    calc R *ᵥ v = (Uᴴ * (U * R * Uᴴ) * U) *ᵥ v := by
            have heq : Uᴴ * (U * R * Uᴴ) * U = R := by
              calc Uᴴ * (U * R * Uᴴ) * U = (Uᴴ * U) * R * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
                _ = R := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
            rw [heq]
      _ = Uᴴ *ᵥ ((U * R * Uᴴ) *ᵥ (U *ᵥ v)) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Uᴴ *ᵥ ((((-1 : ℝ) ^ k.natAbs : ℝ) : ℂ) • (U *ᵥ v)) := by rw [hRU]
      _ = (((-1 : ℝ) ^ k.natAbs : ℝ) : ℂ) • v := by rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hU2, one_mulVec]
  have hR_singlet : R *ᵥ ψ_s = ψ_s := by
    have h0 := hR_of_Sx ψ_s 0 (by simpa using hψs_spin 0)
    simpa using h0
  have hsu2_spinHalf :
      let sp := spinHalfX + Complex.I • spinHalfY
      let sm := spinHalfX - Complex.I • spinHalfY
      sp * sm - sm * sp = (2 : ℂ) • spinHalfZ ∧
      spinHalfZ * sp - sp * spinHalfZ = sp ∧
      spinHalfZ * sm - sm * spinHalfZ = -sm := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [spinHalfX, spinHalfY, spinHalfZ] <;>
        ring_nf <;> simp [Complex.I_sq])
  have hsu2_cell :
      let sp := StarJoining.cellSx + Complex.I • StarJoining.cellSy
      let sm := StarJoining.cellSx - Complex.I • StarJoining.cellSy
      sp * sm - sm * sp = (2 : ℂ) • cellSz ∧
      cellSz * sp - sp * cellSz = sp ∧
      cellSz * sm - sm * cellSz = -sm := by
    have hsp : StarJoining.cellSx + Complex.I • StarJoining.cellSy = cellSp := by
      unfold StarJoining.cellSx StarJoining.cellSy
      ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring_nf; simp [Complex.I_sq]; ring
    have hsm : StarJoining.cellSx - Complex.I • StarJoining.cellSy = cellSm := by
      unfold StarJoining.cellSx StarJoining.cellSy
      ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring_nf; simp [Complex.I_sq]; ring
    rw [hsp, hsm]
    have h1 : spin1Sp * spin1Sm - spin1Sm * spin1Sp = (2 : ℂ) • spin1Z ∧
        spin1Z * spin1Sp - spin1Sp * spin1Z = spin1Sp ∧
        spin1Z * spin1Sm - spin1Sm * spin1Z = -spin1Sm := by
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      refine ⟨?_, ?_, ?_⟩ <;>
        (ext i j; fin_cases i <;> fin_cases j <;>
          simp [spin1Sp, spin1Sm, spin1Z, hsq])
    have h2 : spinHalfSp * spinHalfSm - spinHalfSm * spinHalfSp = (2 : ℂ) • spinHalfZ ∧
        spinHalfZ * spinHalfSp - spinHalfSp * spinHalfZ = spinHalfSp ∧
        spinHalfZ * spinHalfSm - spinHalfSm * spinHalfZ = -spinHalfSm := by
      refine ⟨?_, ?_, ?_⟩ <;>
        (ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.neg_apply,
            Fin.sum_univ_two, spinHalfSp, spinHalfSm, spinHalfZ, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] <;> norm_num)
    have hcs_sp : cellSp = kronSum spinHalfSp (kronSum spin1Sp spinHalfSp) := by
      unfold cellSp kronSum; ext ⟨a, d, b⟩ ⟨a', d', b'⟩
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases ha : a = a' <;> by_cases hd : d = d' <;> by_cases hb : b = b' <;> simp [ha, hd, hb]
      ring
    have hcs_sm : cellSm = kronSum spinHalfSm (kronSum spin1Sm spinHalfSm) := by
      unfold cellSm kronSum; ext ⟨a, d, b⟩ ⟨a', d', b'⟩
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases ha : a = a' <;> by_cases hd : d = d' <;> by_cases hb : b = b' <;> simp [ha, hd, hb]
      ring
    have hcs_sz : cellSz = kronSum spinHalfZ (kronSum spin1Z spinHalfZ) := by
      unfold cellSz kronSum; ext ⟨a, d, b⟩ ⟨a', d', b'⟩
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases ha : a = a' <;> by_cases hd : d = d' <;> by_cases hb : b = b' <;> simp [ha, hd, hb]
      ring
    rw [hcs_sp, hcs_sm, hcs_sz]
    refine ⟨?_, ?_, ?_⟩
    · rw [kronSum_comm, kronSum_comm, h2.1, h1.1]; unfold kronSum; ext ⟨a, d, b⟩ ⟨a', d', b'⟩; simp; ring
    · rw [kronSum_comm, kronSum_comm, h2.2.1, h1.2.1]
    · rw [kronSum_comm, kronSum_comm, h2.2.2, h1.2.2]; unfold kronSum; ext ⟨a, d, b⟩ ⟨a', d', b'⟩; simp; ring
  let Sp_c := cellNetTotSpin (Fin 2) (Fin M) 0 + Complex.I • cellNetTotSpin (Fin 2) (Fin M) 1
  let Sm_c := cellNetTotSpin (Fin 2) (Fin M) 0 - Complex.I • cellNetTotSpin (Fin 2) (Fin M) 1
  let Sz_c := cellNetTotSpin (Fin 2) (Fin M) 2
  have hSp_c_eq : Sp_c = kronSum
      (WireTrotter.genPiSum (κ := fun _ : Fin 2 => Fin 2) (fun _ => spinHalfX + Complex.I • spinHalfY))
      (WireTrotter.genPiSum (κ := fun _ : Fin M => CellIdx) (fun _ => StarJoining.cellSx + Complex.I • StarJoining.cellSy)) := by
    dsimp only [Sp_c, cellNetTotSpin, spinHalfComp, StarJoining.cellSpinComp]
    rw [kronSum_smul, kronSum_add, genPiSum_smul, genPiSum_smul, genPiSum_add, genPiSum_add]
  have hSm_c_eq : Sm_c = kronSum
      (WireTrotter.genPiSum (κ := fun _ : Fin 2 => Fin 2) (fun _ => spinHalfX - Complex.I • spinHalfY))
      (WireTrotter.genPiSum (κ := fun _ : Fin M => CellIdx) (fun _ => StarJoining.cellSx - Complex.I • StarJoining.cellSy)) := by
    dsimp only [Sm_c, cellNetTotSpin, spinHalfComp, StarJoining.cellSpinComp]
    rw [sub_eq_add_neg, ← neg_smul, kronSum_smul, kronSum_add, genPiSum_smul, genPiSum_smul, genPiSum_add, genPiSum_add]
    simp only [neg_smul, ← sub_eq_add_neg]
  have hSz_c_eq : Sz_c = kronSum
      (WireTrotter.genPiSum (κ := fun _ : Fin 2 => Fin 2) (fun _ => spinHalfZ))
      (WireTrotter.genPiSum (κ := fun _ : Fin M => CellIdx) (fun _ => cellSz)) := rfl
  have hsu2_c : Sp_c * Sm_c - Sm_c * Sp_c = (2 : ℂ) • Sz_c ∧
      Sz_c * Sp_c - Sp_c * Sz_c = Sp_c ∧ Sz_c * Sm_c - Sm_c * Sz_c = -Sm_c := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hSp_c_eq, hSm_c_eq, hSz_c_eq, kronSum_comm, genPiSum_comm, genPiSum_comm, hsu2_spinHalf.1, hsu2_cell.1,
        ← genPiSum_smul, ← genPiSum_smul, ← kronSum_smul]
    · rw [hSz_c_eq, hSp_c_eq, kronSum_comm, genPiSum_comm, genPiSum_comm, hsu2_spinHalf.2.1, hsu2_cell.2.1]
    · rw [hSz_c_eq, hSm_c_eq, kronSum_comm, genPiSum_comm, genPiSum_comm, hsu2_spinHalf.2.2, hsu2_cell.2.2]
      rw [← neg_one_smul ℂ (spinHalfX - Complex.I • spinHalfY),
        ← neg_one_smul ℂ (StarJoining.cellSx - Complex.I • StarJoining.cellSy),
        ← genPiSum_smul, ← genPiSum_smul, ← kronSum_smul, neg_one_smul]
  let Sp := N.totSpin 0 + Complex.I • N.totSpin 1
  let Sm := N.totSpin 0 - Complex.I • N.totSpin 1
  have hU_Sp : U * Sp * Uᴴ = Sp_c := by
    dsimp [Sp, Sp_c]; rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hUS 0, hUS 1]
  have hU_Sm : U * Sm * Uᴴ = Sm_c := by
    dsimp [Sm, Sm_c]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hUS 0, hUS 1]
  have hpull : ∀ A B : Matrix N.Idx N.Idx ℂ, U * A * Uᴴ = U * B * Uᴴ → A = B := fun A B h => by
    calc A = (Uᴴ * U) * A * (Uᴴ * U) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
      _ = Uᴴ * (U * A * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (U * B * Uᴴ) * U := by rw [h]
      _ = (Uᴴ * U) * B * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
  have hconj_mul : ∀ A B : Matrix N.Idx N.Idx ℂ, U * (A * B) * Uᴴ = (U * A * Uᴴ) * (U * B * Uᴴ) := fun A B => by
    calc U * (A * B) * Uᴴ = U * A * (Uᴴ * U) * B * Uᴴ := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U * A * Uᴴ) * (U * B * Uᴴ) := by simp only [Matrix.mul_assoc]
  have hSpSm_comm : Sp * Sm - Sm * Sp = (2 : ℂ) • N.totSpin 2 := by
    apply hpull; rw [Matrix.mul_sub, Matrix.sub_mul, hconj_mul, hconj_mul, hU_Sp, hU_Sm,
      Matrix.mul_smul, Matrix.smul_mul, hUS 2]; exact hsu2_c.1
  have hSzSp_comm : N.totSpin 2 * Sp - Sp * N.totSpin 2 = Sp := by
    apply hpull; rw [Matrix.mul_sub, Matrix.sub_mul, hconj_mul, hconj_mul, hU_Sp, hUS 2]; exact hsu2_c.2.1
  have hSzSm_comm : N.totSpin 2 * Sm - Sm * N.totSpin 2 = -Sm := by
    apply hpull; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
      hconj_mul, hconj_mul, hU_Sm, hUS 2]; exact hsu2_c.2.2
  have hSp_adj : Spᴴ = Sm := by
    dsimp [Sp, Sm]; rw [conjTranspose_add, conjTranspose_smul, (N.totSpin_isHermitian 0).eq,
      (N.totSpin_isHermitian 1).eq, RCLike.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg]
  have hSm_adj : Smᴴ = Sp := by rw [← hSp_adj, conjTranspose_conjTranspose]
  have hSmSp : Sm * Sp = N.totSpinSq - N.totSpin 2 * N.totSpin 2 - N.totSpin 2 := by
    have hsum : Sp * Sm + Sm * Sp = (2 : ℂ) • (N.totSpin 0 * N.totSpin 0 + N.totSpin 1 * N.totSpin 1) := by
      dsimp [Sp, Sm]
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.I_mul_I]
      ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hS2 : N.totSpinSq = N.totSpin 0 * N.totSpin 0 + N.totSpin 1 * N.totSpin 1 + N.totSpin 2 * N.totSpin 2 := by
      unfold StarJoining.StarNetwork.totSpinSq; rw [Fin.sum_univ_three]
    ext x y
    have h1 := congrFun (congrFun hsum x) y
    have h2 := congrFun (congrFun hSpSm_comm x) y
    have h3 := congrFun (congrFun hS2 x) y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
    linear_combination (h1 - h2 - 2 * h3) / 2
  have hSpSm : Sp * Sm = N.totSpinSq - N.totSpin 2 * N.totSpin 2 + N.totSpin 2 := by
    ext x y
    have h1 := congrFun (congrFun hSmSp x) y
    have h2 := congrFun (congrFun hSpSm_comm x) y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination h1 + h2
  have hH_Sp : N.H₁ * Sp = Sp * N.H₁ := by
    dsimp [Sp]; rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hH_comm 0, hH_comm 1]
  have hH_Sm : N.H₁ * Sm = Sm * N.H₁ := by
    dsimp [Sm]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hH_comm 0, hH_comm 1]
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hs2_star : star s2 = s2 := by dsimp [s2]; simp
  have hs2_sq : s2 * s2 = (2 : ℂ)⁻¹ := inv_sqrt2_sq_local
  let φ_p : N.Idx → ℂ := s2 • (Sp *ᵥ ψ_t 1)
  let φ_m : N.Idx → ℂ := s2 • (Sm *ᵥ ψ_t 1)
  have hdot_adj : ∀ (A : Matrix N.Idx N.Idx ℂ) (x y : N.Idx → ℂ),
      star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Aᴴ *ᵥ y) := fun A x y => by
    rw [star_mulVec, ← Matrix.dotProduct_mulVec]
  have hφp_dot : star φ_p ⬝ᵥ φ_p = 1 := by
    dsimp [φ_p]; rw [star_smul, smul_dotProduct, dotProduct_smul, hs2_star, hdot_adj, hSp_adj,
      Matrix.mulVec_mulVec, hSmSp, Matrix.sub_mulVec, Matrix.sub_mulVec, (hψt_HS2 1).2,
      ← Matrix.mulVec_mulVec, hSz1, Matrix.mulVec_zero, sub_zero, sub_zero, dotProduct_smul,
      hψt_orth 1 1, ite_eq_left rfl, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, ← mul_assoc, hs2_sq]
    norm_num
  have hφm_dot : star φ_m ⬝ᵥ φ_m = 1 := by
    dsimp [φ_m]; rw [star_smul, smul_dotProduct, dotProduct_smul, hs2_star, hdot_adj, hSm_adj,
      Matrix.mulVec_mulVec, hSpSm, Matrix.add_mulVec, Matrix.sub_mulVec, (hψt_HS2 1).2,
      ← Matrix.mulVec_mulVec, hSz1, Matrix.mulVec_zero, sub_zero, add_zero, dotProduct_smul,
      hψt_orth 1 1, ite_eq_left rfl, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, ← mul_assoc, hs2_sq]
    norm_num
  have hφp_Sz : N.totSpin 2 *ᵥ φ_p = (1 : ℂ) • φ_p := by
    dsimp [φ_p]; rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      show N.totSpin 2 * Sp = Sp * N.totSpin 2 + Sp from eq_add_of_sub_eq' hSzSp_comm,
      Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hSz1, Matrix.mulVec_zero, zero_add, one_smul]
  have hφm_Sz : N.totSpin 2 *ᵥ φ_m = (-1 : ℂ) • φ_m := by
    dsimp [φ_m]; rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      show N.totSpin 2 * Sm = Sm * N.totSpin 2 - Sm by
        ext x y; have h := congrFun (congrFun hSzSm_comm x) y; simp at h ⊢; linear_combination h,
      Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hSz1, Matrix.mulVec_zero, zero_sub,
      smul_neg, neg_one_smul]
  have hφp_H : N.H₁ *ᵥ φ_p = ((E_t : ℝ) : ℂ) • φ_p := by
    dsimp only [φ_p]; rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hH_Sp, ← Matrix.mulVec_mulVec,
      (hψt_HS2 1).1, Matrix.mulVec_smul, smul_smul, mul_comm, ← smul_smul]
  have hφm_H : N.H₁ *ᵥ φ_m = ((E_t : ℝ) : ℂ) • φ_m := by
    dsimp only [φ_m]; rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hH_Sm, ← Matrix.mulVec_mulVec,
      (hψt_HS2 1).1, Matrix.mulVec_smul, smul_smul, mul_comm, ← smul_smul]
  have horth_Sz : ∀ (u v : N.Idx → ℂ) (a b : ℂ), a ≠ b →
      N.totSpin 2 *ᵥ u = a • u → N.totSpin 2 *ᵥ v = b • v → star a = a → star u ⬝ᵥ v = 0 :=
    fun u v a b hab hu hv ha => by
      have h1 : a * (star u ⬝ᵥ v) = b * (star u ⬝ᵥ v) := by
        calc a * (star u ⬝ᵥ v) = star a * (star u ⬝ᵥ v) := by rw [ha]
          _ = star (a • u) ⬝ᵥ v := by rw [star_smul, smul_dotProduct, smul_eq_mul]
          _ = star (N.totSpin 2 *ᵥ u) ⬝ᵥ v := by rw [hu]
          _ = star u ⬝ᵥ (N.totSpin 2 *ᵥ v) := by rw [hdot_adj, (N.totSpin_isHermitian 2).eq]
          _ = b * (star u ⬝ᵥ v) := by rw [hv, dotProduct_smul, smul_eq_mul]
      exact (mul_eq_zero.mp (by linear_combination h1 : (a - b) * (star u ⬝ᵥ v) = 0)).resolve_left (sub_ne_zero.mpr hab)
  have hdot_smul : ∀ (a : ℂ) (u v : N.Idx → ℂ), u ⬝ᵥ (a • v) = a * (u ⬝ᵥ v) := fun a u v => by
    rw [dotProduct_smul, smul_eq_mul]
  have hφp_prop : ∃ c : ℂ, star c * c = 1 ∧ φ_p = c • ψ_t 0 := by
    let c := star (ψ_t 0) ⬝ᵥ φ_p
    let w := φ_p - c • ψ_t 0
    have hw_s : star ψ_s ⬝ᵥ w = 0 := by
      dsimp only [w]; rw [dotProduct_sub, hdot_smul c (star ψ_s) (ψ_t 0), hst_orth 0, mul_zero, sub_zero]
      exact horth_Sz ψ_s φ_p 0 1 (by norm_num) (by simpa using hψs_spin 2) hφp_Sz (by simp)
    have hw_0 : star (ψ_t 0) ⬝ᵥ w = 0 := by
      dsimp only [w]; rw [dotProduct_sub, hdot_smul c (star (ψ_t 0)) (ψ_t 0), hψt_orth 0 0, ite_eq_left rfl, mul_one, sub_self]
    have hw_1 : star (ψ_t 1) ⬝ᵥ w = 0 := by
      dsimp only [w]; rw [dotProduct_sub, hdot_smul c (star (ψ_t 1)) (ψ_t 0), hψt_orth 1 0, ite_eq_right (by decide), mul_zero, sub_zero]
      exact horth_Sz (ψ_t 1) φ_p 0 1 (by norm_num) (by simpa using hSz1) hφp_Sz (by simp)
    have hw_2 : star (ψ_t 2) ⬝ᵥ w = 0 := by
      dsimp only [w]; rw [dotProduct_sub, hdot_smul c (star (ψ_t 2)) (ψ_t 0), hψt_orth 2 0, ite_eq_right (by decide), mul_zero, sub_zero]
      exact horth_Sz (ψ_t 2) φ_p (-1) 1 (by norm_num) hSz2 hφp_Sz (by simp)
    have hw_H : N.H₁ *ᵥ w = ((E_t : ℝ) : ℂ) • w := by
      dsimp only [w]; rw [Matrix.mulVec_sub, hφp_H, Matrix.mulVec_smul N.H₁ c (ψ_t 0), (hψt_HS2 0).1,
        smul_smul c ((E_t : ℝ) : ℂ), mul_comm c, ← smul_smul, ← smul_sub]
    have hw_ray : rayleighG N.H₁ w = E_t * normSqG w := by
      unfold rayleighG; rw [hw_H, hdot_smul, Complex.re_ofReal_mul, normSqG_eq_dotProduct_re]
    have hw_gap := hgap w hw_s (fun a => match a with | ⟨0, _⟩ => hw_0 | ⟨1, _⟩ => hw_1 | ⟨2, _⟩ => hw_2)
    rw [hw_ray] at hw_gap
    have hw_ns0 : normSqG w = 0 := by have hnn := normSqG_nonneg w; nlinarith only [hw_gap, hEt_lt, hnn]
    have hw0 : w = 0 := by
      funext x
      have hle : Complex.normSq (w x) ≤ 0 := by
        rw [← hw_ns0]; exact Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (w i)) (Finset.mem_univ x)
      exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
    have hφeq : φ_p = c • ψ_t 0 := sub_eq_zero.mp hw0
    refine ⟨c, ?_, hφeq⟩
    have h1 := hφp_dot
    rw [hφeq, star_smul, smul_dotProduct, hdot_smul, hψt_orth 0 0, ite_eq_left rfl,
      smul_eq_mul, mul_one] at h1
    exact h1
  have hφm_prop : ∃ c : ℂ, star c * c = 1 ∧ φ_m = c • ψ_t 2 := by
    let c := star (ψ_t 2) ⬝ᵥ φ_m
    let w := φ_m - c • ψ_t 2
    have hw_s : star ψ_s ⬝ᵥ w = 0 := by
      dsimp only [w]; rw [dotProduct_sub, hdot_smul c (star ψ_s) (ψ_t 2), hst_orth 2, mul_zero, sub_zero]
      exact horth_Sz ψ_s φ_m 0 (-1) (by norm_num) (by simpa using hψs_spin 2) hφm_Sz (by simp)
    have hw_0 : star (ψ_t 0) ⬝ᵥ w = 0 := by
      dsimp only [w]; rw [dotProduct_sub, hdot_smul c (star (ψ_t 0)) (ψ_t 2), hψt_orth 0 2, ite_eq_right (by decide), mul_zero, sub_zero]
      exact horth_Sz (ψ_t 0) φ_m 1 (-1) (by norm_num) hSz0 hφm_Sz (by simp)
    have hw_1 : star (ψ_t 1) ⬝ᵥ w = 0 := by
      dsimp only [w]; rw [dotProduct_sub, hdot_smul c (star (ψ_t 1)) (ψ_t 2), hψt_orth 1 2, ite_eq_right (by decide), mul_zero, sub_zero]
      exact horth_Sz (ψ_t 1) φ_m 0 (-1) (by norm_num) (by simpa using hSz1) hφm_Sz (by simp)
    have hw_2 : star (ψ_t 2) ⬝ᵥ w = 0 := by
      dsimp only [w]; rw [dotProduct_sub, hdot_smul c (star (ψ_t 2)) (ψ_t 2), hψt_orth 2 2, ite_eq_left rfl, mul_one, sub_self]
    have hw_H : N.H₁ *ᵥ w = ((E_t : ℝ) : ℂ) • w := by
      dsimp only [w]; rw [Matrix.mulVec_sub, hφm_H, Matrix.mulVec_smul N.H₁ c (ψ_t 2), (hψt_HS2 2).1,
        smul_smul c ((E_t : ℝ) : ℂ), mul_comm c, ← smul_smul, ← smul_sub]
    have hw_ray : rayleighG N.H₁ w = E_t * normSqG w := by
      unfold rayleighG; rw [hw_H, hdot_smul, Complex.re_ofReal_mul, normSqG_eq_dotProduct_re]
    have hw_gap := hgap w hw_s (fun a => match a with | ⟨0, _⟩ => hw_0 | ⟨1, _⟩ => hw_1 | ⟨2, _⟩ => hw_2)
    rw [hw_ray] at hw_gap
    have hw_ns0 : normSqG w = 0 := by have hnn := normSqG_nonneg w; nlinarith only [hw_gap, hEt_lt, hnn]
    have hw0 : w = 0 := by
      funext x
      have hle : Complex.normSq (w x) ≤ 0 := by
        rw [← hw_ns0]; exact Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (w i)) (Finset.mem_univ x)
      exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
    have hφeq : φ_m = c • ψ_t 2 := sub_eq_zero.mp hw0
    refine ⟨c, ?_, hφeq⟩
    have h1 := hφm_dot
    rw [hφeq, star_smul, smul_dotProduct, hdot_smul, hψt_orth 2 2, ite_eq_left rfl,
      smul_eq_mul, mul_one] at h1
    exact h1
  obtain ⟨cp, hcp_n, hcp_eq⟩ := hφp_prop
  obtain ⟨cm, hcm_n, hcm_eq⟩ := hφm_prop
  have hSp_φp : Sp *ᵥ φ_p = 0 := by
    have hns : star (Sp *ᵥ φ_p) ⬝ᵥ (Sp *ᵥ φ_p) = 0 := by
      rw [hdot_adj, hSp_adj, Matrix.mulVec_mulVec, hSmSp, Matrix.sub_mulVec, Matrix.sub_mulVec,
        hcp_eq, Matrix.mulVec_smul, (hψt_HS2 0).2, ← Matrix.mulVec_mulVec, ← hcp_eq, hφp_Sz,
        Matrix.mulVec_smul, hφp_Sz, one_smul, one_smul, smul_smul, mul_comm cp 2, ← smul_smul, ← hcp_eq]
      have h0 : (2 : ℂ) • φ_p - φ_p - φ_p = 0 := by ext x; simp; ring
      rw [h0, dotProduct_zero]
    funext x
    have hnsr : normSqG (Sp *ᵥ φ_p) = 0 := by rw [← normSqG_eq_dotProduct_re, hns, Complex.zero_re]
    have hle : Complex.normSq ((Sp *ᵥ φ_p) x) ≤ 0 := by
      rw [← hnsr]; exact Finset.single_le_sum (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ x)
    exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
  have hSm_φm : Sm *ᵥ φ_m = 0 := by
    have hns : star (Sm *ᵥ φ_m) ⬝ᵥ (Sm *ᵥ φ_m) = 0 := by
      rw [hdot_adj, hSm_adj, Matrix.mulVec_mulVec, hSpSm, Matrix.add_mulVec, Matrix.sub_mulVec,
        hcm_eq, Matrix.mulVec_smul, (hψt_HS2 2).2, ← Matrix.mulVec_mulVec, ← hcm_eq, hφm_Sz,
        Matrix.mulVec_smul, hφm_Sz, smul_smul cm 2, mul_comm cm 2, ← smul_smul, ← hcm_eq,
        smul_smul (-1 : ℂ) (-1 : ℂ)]
      have h0 : (2 : ℂ) • φ_m - (-1 * -1 : ℂ) • φ_m + (-1 : ℂ) • φ_m = 0 := by ext x; simp; ring
      rw [h0, dotProduct_zero]
    funext x
    have hnsr : normSqG (Sm *ᵥ φ_m) = 0 := by rw [← normSqG_eq_dotProduct_re, hns, Complex.zero_re]
    have hle : Complex.normSq ((Sm *ᵥ φ_m) x) ≤ 0 := by
      rw [← hnsr]; exact Finset.single_le_sum (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ x)
    exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
  have hSm_φp : Sm *ᵥ φ_p = ((Real.sqrt 2 : ℝ) : ℂ) • ψ_t 1 := by
    dsimp only [φ_p]; rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hSmSp, Matrix.sub_mulVec, Matrix.sub_mulVec,
      (hψt_HS2 1).2, ← Matrix.mulVec_mulVec, hSz1, Matrix.mulVec_zero, sub_zero, sub_zero, smul_smul]
    refine congrArg (· • ψ_t 1) ?_
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    dsimp only [s2]; field_simp [hne]; exact hsq.symm
  have hSp_φm : Sp *ᵥ φ_m = ((Real.sqrt 2 : ℝ) : ℂ) • ψ_t 1 := by
    dsimp only [φ_m]; rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hSpSm, Matrix.add_mulVec, Matrix.sub_mulVec,
      (hψt_HS2 1).2, ← Matrix.mulVec_mulVec, hSz1, Matrix.mulVec_zero, sub_zero, add_zero, smul_smul]
    refine congrArg (· • ψ_t 1) ?_
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    dsimp only [s2]; field_simp [hne]; exact hsq.symm
  have hSx_eq : N.totSpin 0 = ((2 : ℂ)⁻¹) • (Sp + Sm) := by
    dsimp only [Sp, Sm]; ext x y; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hSx_p : N.totSpin 0 *ᵥ φ_p = s2 • ψ_t 1 := by
    rw [hSx_eq, Matrix.smul_mulVec, Matrix.add_mulVec, hSp_φp, hSm_φp, zero_add, smul_smul]
    refine congrArg (· • ψ_t 1) ?_
    dsimp only [s2]
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    field_simp [hne]; exact hsq
  have hSx_m : N.totSpin 0 *ᵥ φ_m = s2 • ψ_t 1 := by
    rw [hSx_eq, Matrix.smul_mulVec, Matrix.add_mulVec, hSp_φm, hSm_φm, add_zero, smul_smul]
    refine congrArg (· • ψ_t 1) ?_
    dsimp only [s2]
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    field_simp [hne]; exact hsq
  have hSx_1 : N.totSpin 0 *ᵥ ψ_t 1 = s2 • (φ_p + φ_m) := by
    have h1 : Sp *ᵥ ψ_t 1 = ((Real.sqrt 2 : ℝ) : ℂ) • φ_p := by
      dsimp only [φ_p, s2]; rw [smul_smul]
      have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [mul_inv_cancel₀ hne, one_smul]
    have h2 : Sm *ᵥ ψ_t 1 = ((Real.sqrt 2 : ℝ) : ℂ) • φ_m := by
      dsimp only [φ_m, s2]; rw [smul_smul]
      have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
      rw [mul_inv_cancel₀ hne, one_smul]
    rw [hSx_eq, Matrix.smul_mulVec, Matrix.add_mulVec, h1, h2, ← smul_add, smul_smul]
    refine congrArg (· • (φ_p + φ_m)) ?_
    dsimp only [s2]
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    field_simp [hne]; exact hsq
  let e_p : N.Idx → ℂ := (2 : ℂ)⁻¹ • (φ_p + ((Real.sqrt 2 : ℝ) : ℂ) • ψ_t 1 + φ_m)
  let e_0 : N.Idx → ℂ := s2 • (φ_p - φ_m)
  let e_m : N.Idx → ℂ := (2 : ℂ)⁻¹ • (φ_p - ((Real.sqrt 2 : ℝ) : ℂ) • ψ_t 1 + φ_m)
  have hsqrt2_s2 : ((Real.sqrt 2 : ℝ) : ℂ) * s2 = 1 := by
    dsimp [s2]; exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  have h2_s2 : (2 : ℂ) * s2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [← hsq, mul_assoc, hsqrt2_s2, mul_one]
  have hR_ep : R *ᵥ e_p = (-1 : ℂ) • e_p := by
    have hSx : N.totSpin 0 *ᵥ e_p = ((1 : ℤ) : ℂ) • e_p := by
      dsimp only [e_p]
      rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_add,
        Matrix.mulVec_smul (N.totSpin 0) ((Real.sqrt 2 : ℝ) : ℂ),
        hSx_p, hSx_1, hSx_m, smul_smul, hsqrt2_s2, one_smul]
      ext x; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Int.cast_one, one_mul]
      linear_combination (2 : ℂ)⁻¹ * ψ_t 1 x * h2_s2
    simpa using hR_of_Sx e_p 1 hSx
  have hR_e0 : R *ᵥ e_0 = e_0 := by
    have hSx : N.totSpin 0 *ᵥ e_0 = ((0 : ℤ) : ℂ) • e_0 := by
      dsimp only [e_0]; rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hSx_p, hSx_m, sub_self, smul_zero, Int.cast_zero, zero_smul]
    simpa using hR_of_Sx e_0 0 hSx
  have hR_em : R *ᵥ e_m = (-1 : ℂ) • e_m := by
    have hSx : N.totSpin 0 *ᵥ e_m = ((-1 : ℤ) : ℂ) • e_m := by
      dsimp only [e_m]
      rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub,
        Matrix.mulVec_smul (N.totSpin 0) ((Real.sqrt 2 : ℝ) : ℂ),
        hSx_p, hSx_1, hSx_m, smul_smul, hsqrt2_s2, one_smul]
      ext x; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Int.cast_neg, Int.cast_one]
      linear_combination (2 : ℂ)⁻¹ * ψ_t 1 x * h2_s2
    simpa using hR_of_Sx e_m (-1) hSx
  have hφp_exp : φ_p = (2 : ℂ)⁻¹ • e_p + s2 • e_0 + (2 : ℂ)⁻¹ • e_m := by
    ext x; dsimp only [e_p, e_0, e_m]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(φ_p x - φ_m x) * hs2_sq
  have hφm_exp : φ_m = (2 : ℂ)⁻¹ • e_p - s2 • e_0 + (2 : ℂ)⁻¹ • e_m := by
    ext x; dsimp only [e_p, e_0, e_m]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(φ_m x - φ_p x) * hs2_sq
  have hψ1_exp : ψ_t 1 = s2 • (e_p - e_m) := by
    ext x; dsimp only [e_p, e_m]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -ψ_t 1 x * hsqrt2_s2
  have hR_φp : R *ᵥ φ_p = -φ_m := by
    rw [hφp_exp, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul R (2 : ℂ)⁻¹ e_p, Matrix.mulVec_smul R s2 e_0, Matrix.mulVec_smul R (2 : ℂ)⁻¹ e_m,
      hR_ep, hR_e0, hR_em, hφm_exp]
    exact vec_comb1 s2 e_p e_0 e_m
  have hR_φm : R *ᵥ φ_m = -φ_p := by
    rw [hφm_exp, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_smul R (2 : ℂ)⁻¹ e_p, Matrix.mulVec_smul R s2 e_0, Matrix.mulVec_smul R (2 : ℂ)⁻¹ e_m,
      hR_ep, hR_e0, hR_em, hφp_exp]
    exact vec_comb2 s2 e_p e_0 e_m
  have hR_ψ1 : R *ᵥ ψ_t 1 = -ψ_t 1 := by
    rw [hψ1_exp, Matrix.mulVec_smul R s2 (e_p - e_m), Matrix.mulVec_sub, hR_ep, hR_em]
    exact vec_comb3 s2 e_p e_m
  have htr0 : star (ψ_t 0) ⬝ᵥ (R *ᵥ ψ_t 0) = 0 := by
    have h1 : star φ_p ⬝ᵥ (R *ᵥ φ_p) = star (ψ_t 0) ⬝ᵥ (R *ᵥ ψ_t 0) := by
      rw [hcp_eq, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, hcp_n, one_mul]
    rw [← h1, hR_φp, dotProduct_neg, hcp_eq, hcm_eq, star_smul, smul_dotProduct, dotProduct_smul,
      hψt_orth 0 2, ite_eq_right (by decide), smul_zero, smul_zero, neg_zero]
  have htr1 : star (ψ_t 1) ⬝ᵥ (R *ᵥ ψ_t 1) = -1 := by
    rw [hR_ψ1, dotProduct_neg, hψt_orth 1 1, ite_eq_left rfl]
  have htr2 : star (ψ_t 2) ⬝ᵥ (R *ᵥ ψ_t 2) = 0 := by
    have h1 : star φ_m ⬝ᵥ (R *ᵥ φ_m) = star (ψ_t 2) ⬝ᵥ (R *ᵥ ψ_t 2) := by
      rw [hcm_eq, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, hcm_n, one_mul]
    rw [← h1, hR_φm, dotProduct_neg, hcm_eq, hcp_eq, star_smul, smul_dotProduct, dotProduct_smul,
      hψt_orth 2 0, ite_eq_right (by decide), smul_zero, smul_zero, neg_zero]
  exact ⟨hR_singlet, by rw [Fin.sum_univ_three, htr0, htr1, htr2]; ring⟩

/-- Functional calculus `hermFunGen hH f` acts on any eigenvector `H *ᵥ v = lam • v` as `f lam • v`. -/
lemma hermFunGen_mulVec_of_eig {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ)
    {v : ι → ℂ} {lam : ℝ} (hv : H *ᵥ v = ((lam : ℝ) : ℂ) • v) :
    hermFunGen hH f *ᵥ v = ((f lam : ℝ) : ℂ) • v := by
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let w : ι → ℂ := Uᴴ *ᵥ v
  have hDw : Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *ᵥ w = ((lam : ℝ) : ℂ) • w := by
    have h1 := congrArg (Uᴴ *ᵥ ·) hv
    rw [Matrix.mulVec_smul] at h1
    have hspec : Uᴴ * H * U = Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
      conv_lhs => rw [herm_spectral_decomp hH]
      change Uᴴ * (U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ) * U = _
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, Matrix.mul_one]
    have h2 : Uᴴ *ᵥ (H *ᵥ v) = Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *ᵥ w := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, ← hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc (Uᴴ * H), hU1, Matrix.mul_one]
    exact h2.symm.trans h1
  have hDfw : Matrix.diagonal (fun i => ((f (hH.eigenvalues i) : ℝ) : ℂ)) *ᵥ w =
      ((f lam : ℝ) : ℂ) • w := by
    funext i
    have hi := congrFun hDw i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi ⊢
    by_cases heq : hH.eigenvalues i = lam
    · rw [heq]
    · have hne : ((hH.eigenvalues i : ℝ) : ℂ) - ((lam : ℝ) : ℂ) ≠ 0 := fun h =>
        heq (Complex.ofReal_inj.mp (sub_eq_zero.mp h))
      have hw0 : w i = 0 := (mul_eq_zero.mp (by linear_combination hi)).resolve_left hne
      rw [hw0, mul_zero, mul_zero]
  unfold hermFunGen
  change (U * Matrix.diagonal (fun i => ((f (hH.eigenvalues i) : ℝ) : ℂ)) * Uᴴ) *ᵥ v = _
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change U *ᵥ (Matrix.diagonal (fun i => ((f (hH.eigenvalues i) : ℝ) : ℂ)) *ᵥ w) = _
  rw [hDfw, Matrix.mulVec_smul]
  dsimp only [w]
  rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]

/-- Exact spectral projector & trace identities for any Hermitian matrix `H` having a 4-dimensional
    low-energy subspace `{ψ_s, ψ_t 0, ψ_t 1, ψ_t 2}` (`1` state at `E_s`, `3` at `E_t`, `|E_t - E_s| < g / 2`)
    separated by gap `g > 0` from all orthogonal vectors. -/
theorem herm_four_low_space_proj {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {E_s E_t g : ℝ} (hg : 0 < g) (hsplit : |E_t - E_s| < g / 2)
    {ψ_s : ι → ℂ} {ψ_t : Fin 3 → ι → ℂ}
    (hψs_n : star ψ_s ⬝ᵥ ψ_s = 1)
    (hst_orth : ∀ a : Fin 3, star ψ_s ⬝ᵥ ψ_t a = 0)
    (hψt_orth : ∀ a b : Fin 3, star (ψ_t a) ⬝ᵥ ψ_t b = if a = b then 1 else 0)
    (hψs_H : H *ᵥ ψ_s = ((E_s : ℝ) : ℂ) • ψ_s)
    (hψt_H : ∀ a : Fin 3, H *ᵥ ψ_t a = ((E_t : ℝ) : ℂ) • ψ_t a)
    (hgap : ∀ v : ι → ℂ, star ψ_s ⬝ᵥ v = 0 → (∀ a : Fin 3, star (ψ_t a) ⬝ᵥ v = 0) →
      (min E_s E_t + g) * normSqG v ≤ rayleighG H v) :
    let E₁ := min E_s E_t
    let P := hermFunGen hH (fun x => if x < E₁ + g / 2 then 1 else 0)
    let Q := hermFunGen hH (fun x => if x < E₁ + g / 2 then 0 else 1)
    P = Matrix.of (fun x y => ψ_s x * star (ψ_s y) + ∑ a : Fin 3, ψ_t a x * star (ψ_t a y)) ∧
    hermGroundEnergy hH = E₁ ∧
    (∀ i, hH.eigenvalues i = E_s ∨ hH.eigenvalues i = E_t ∨ E₁ + g ≤ hH.eigenvalues i) ∧
    (P.trace).re = 4 ∧
    ((P * H).trace).re / 4 = (E_s + 3 * E_t) / 4 ∧
    (∀ (O : Matrix ι ι ℂ) (t : ℝ),
      (O * P * hermExp hH t).trace =
        ((Real.exp (-t * E_s) : ℝ) : ℂ) * (star ψ_s ⬝ᵥ (O *ᵥ ψ_s)) +
        ((Real.exp (-t * E_t) : ℝ) : ℂ) * (∑ a : Fin 3, star (ψ_t a) ⬝ᵥ (O *ᵥ ψ_t a))) ∧
    (∀ (O : Matrix ι ι ℂ) (t : ℝ), 0 ≤ t → opNormBoundGen O 1 →
      ‖(O * Q * hermExp hH t).trace‖ ≤ (Fintype.card ι : ℝ) * Real.exp (-t * (E₁ + g))) := by
  intro E₁ P Q
  have hEs_lt : E_s < E₁ + g / 2 := by
    have h1 := (abs_lt.mp hsplit).1; have h2 := (abs_lt.mp hsplit).2
    dsimp [E₁]; rcases le_total E_s E_t with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hEt_lt : E_t < E₁ + g / 2 := by
    have h1 := (abs_lt.mp hsplit).1; have h2 := (abs_lt.mp hsplit).2
    dsimp [E₁]; rcases le_total E_s E_t with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hP_herm : P.IsHermitian := hermFunGen_isHermitian hH _
  have hP_idem : P * P = P := by
    dsimp only [P]; rw [hermFunGen_mul]; congr 1; funext x; split_ifs <;> ring
  have hP_ψs : P *ᵥ ψ_s = ψ_s := by
    have h := hermFunGen_mulVec_of_eig hH (fun x => if x < E₁ + g / 2 then 1 else 0) hψs_H
    simpa [P, hEs_lt] using h
  have hP_ψt : ∀ a : Fin 3, P *ᵥ ψ_t a = ψ_t a := fun a => by
    have h := hermFunGen_mulVec_of_eig hH (fun x => if x < E₁ + g / 2 then 1 else 0) (hψt_H a)
    simpa [P, hEt_lt] using h
  have hdot_P : ∀ u v : ι → ℂ, star u ⬝ᵥ (P *ᵥ v) = star (P *ᵥ u) ⬝ᵥ v := fun u v => by
    rw [star_mulVec, hP_herm.eq, dotProduct_mulVec]
  have hP_orth : ∀ v : ι → ℂ, star ψ_s ⬝ᵥ v = 0 → (∀ a : Fin 3, star (ψ_t a) ⬝ᵥ v = 0) →
      P *ᵥ v = 0 := fun v hvs hvt => by
    let u := P *ᵥ v
    have hus : star ψ_s ⬝ᵥ u = 0 := by rw [hdot_P, hP_ψs, hvs]
    have hut : ∀ a : Fin 3, star (ψ_t a) ⬝ᵥ u = 0 := fun a => by rw [hdot_P, hP_ψt a, hvt a]
    have hlo := hgap u hus hut
    -- Upper bound `rayleighG H u ≤ (E₁ + g / 2) * normSqG u` from spectral expansion of `H * P`
    have hhi : rayleighG H u ≤ (E₁ + g / 2) * normSqG u := by
      let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
      have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      let w : ι → ℂ := Uᴴ *ᵥ v
      have hHu : H *ᵥ u = hermFunGen hH (fun x => x * (if x < E₁ + g / 2 then 1 else 0)) *ᵥ v := by
        dsimp only [u, P]; rw [Matrix.mulVec_mulVec]
        have hHP : H * hermFunGen hH (fun x => if x < E₁ + g / 2 then 1 else 0) =
            hermFunGen hH (fun x => x * (if x < E₁ + g / 2 then 1 else 0)) := by
          conv_lhs => arg 1; rw [← hermFunGen_id hH]
          rw [hermFunGen_mul]; rfl
        rw [hHP]
      have hstar_mul_re : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hu_norm : normSqG u = ∑ i : ι, (if hH.eigenvalues i < E₁ + g / 2 then 1 else 0) * Complex.normSq (w i) := by
        have h1 : normSqG u = (star u ⬝ᵥ u).re := (normSqG_eq_dotProduct_re u).symm
        have h2 : star u ⬝ᵥ u = star w ⬝ᵥ (Matrix.diagonal (fun i =>
            ((if hH.eigenvalues i < E₁ + g / 2 then (1 : ℝ) else 0 : ℝ) : ℂ)) *ᵥ w) := by
          have hPP : star u ⬝ᵥ u = star v ⬝ᵥ (P *ᵥ v) := by
            dsimp only [u]; rw [star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hP_herm.eq, hP_idem]
          rw [hPP]
          change star v ⬝ᵥ ((U * Matrix.diagonal (fun i =>
            ((if hH.eigenvalues i < E₁ + g / 2 then (1 : ℝ) else 0 : ℝ) : ℂ)) * Uᴴ) *ᵥ v) = _
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec]
          have hstarw : star v ᵥ* U = star w := by
            dsimp only [w]; rw [star_mulVec, conjTranspose_conjTranspose]
          rw [hstarw]
        rw [h1, h2]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmul : star (w i) * (((if hH.eigenvalues i < E₁ + g / 2 then (1 : ℝ) else 0 : ℝ) : ℂ) * w i) =
            ((if hH.eigenvalues i < E₁ + g / 2 then (1 : ℝ) else 0 : ℝ) : ℂ) * (star (w i) * w i) := by ring
        rw [hmul, Complex.re_ofReal_mul, hstar_mul_re]
      have hray_eq : rayleighG H u = ∑ i : ι, (hH.eigenvalues i * (if hH.eigenvalues i < E₁ + g / 2 then 1 else 0)) *
          Complex.normSq (w i) := by
        unfold rayleighG
        have h2 : star u ⬝ᵥ (H *ᵥ u) = star w ⬝ᵥ (Matrix.diagonal (fun i =>
            ((hH.eigenvalues i * (if hH.eigenvalues i < E₁ + g / 2 then (1 : ℝ) else 0) : ℝ) : ℂ)) *ᵥ w) := by
          rw [hHu]
          have hPmul : star u ⬝ᵥ (hermFunGen hH (fun x => x * (if x < E₁ + g / 2 then 1 else 0)) *ᵥ v) =
              star v ⬝ᵥ (hermFunGen hH (fun x => x * (if x < E₁ + g / 2 then 1 else 0)) *ᵥ v) := by
            dsimp only [u]; rw [star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hP_herm.eq]
            dsimp only [P]; rw [hermFunGen_mul]
            refine congrArg (star v ⬝ᵥ ·) (congrArg (· *ᵥ v)
              (congrArg (hermFunGen hH) (funext fun x => by split_ifs <;> ring)))
          rw [hPmul]
          change star v ⬝ᵥ ((U * Matrix.diagonal (fun i =>
            ((hH.eigenvalues i * (if hH.eigenvalues i < E₁ + g / 2 then (1 : ℝ) else 0) : ℝ) : ℂ)) * Uᴴ) *ᵥ v) = _
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec]
          have hstarw : star v ᵥ* U = star w := by
            dsimp only [w]; rw [star_mulVec, conjTranspose_conjTranspose]
          rw [hstarw]
        rw [h2]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmul : star (w i) * (((hH.eigenvalues i * (if hH.eigenvalues i < E₁ + g / 2 then (1 : ℝ) else 0) : ℝ) : ℂ) * w i) =
            ((hH.eigenvalues i * (if hH.eigenvalues i < E₁ + g / 2 then (1 : ℝ) else 0) : ℝ) : ℂ) * (star (w i) * w i) := by ring
        rw [hmul, Complex.re_ofReal_mul, hstar_mul_re]
      rw [hray_eq, hu_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with hlt
      · have hnn := Complex.normSq_nonneg (w i); nlinarith
      · simp
    have hu0 : normSqG u = 0 := by have hnn := normSqG_nonneg u; nlinarith
    funext x
    have hle : Complex.normSq (u x) ≤ 0 := by
      rw [← hu0]; exact Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (u i)) (Finset.mem_univ x)
    exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
  let P' : Matrix ι ι ℂ := Matrix.of fun x y => ψ_s x * star (ψ_s y) + ∑ a : Fin 3, ψ_t a x * star (ψ_t a y)
  have hP'_mulVec : ∀ v : ι → ℂ,
      P' *ᵥ v = (star ψ_s ⬝ᵥ v) • ψ_s + ∑ a : Fin 3, (star (ψ_t a) ⬝ᵥ v) • ψ_t a := fun v => by
    funext x
    simp only [P', Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Pi.star_apply]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y _ => by ring) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => by ring
  have hP_eq_P' : P = P' := by
    have hmv : ∀ v : ι → ℂ, P *ᵥ v = P' *ᵥ v := fun v => by
      let w := v - P' *ᵥ v
      have hws : star ψ_s ⬝ᵥ w = 0 := by
        dsimp only [w]; rw [hP'_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
          hψs_n, smul_eq_mul, mul_one, dotProduct_sum]
        have hsum0 : ∑ a : Fin 3, star ψ_s ⬝ᵥ ((star (ψ_t a) ⬝ᵥ v) • ψ_t a) = 0 :=
          Finset.sum_eq_zero fun a _ => by rw [dotProduct_smul, hst_orth a, smul_zero]
        rw [hsum0, add_zero, sub_self]
      have hwt : ∀ b : Fin 3, star (ψ_t b) ⬝ᵥ w = 0 := fun b => by
        dsimp only [w]; rw [hP'_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul]
        have hts : star (ψ_t b) ⬝ᵥ ψ_s = 0 := by
          have h1 := congrArg star (hst_orth b)
          simpa [dotProduct, star_sum, star_mul', mul_comm] using h1
        rw [hts, smul_zero, zero_add, dotProduct_sum]
        have hsum : ∑ a : Fin 3, star (ψ_t b) ⬝ᵥ ((star (ψ_t a) ⬝ᵥ v) • ψ_t a) = star (ψ_t b) ⬝ᵥ v := by
          rw [Finset.sum_eq_single b]
          · rw [dotProduct_smul, hψt_orth b b, ite_eq_left rfl, smul_eq_mul, mul_one]
          · intro a _ hab; rw [dotProduct_smul, hψt_orth b a, ite_eq_right (Ne.symm hab), smul_zero]
          · intro h; exact (h (Finset.mem_univ b)).elim
        rw [hsum, sub_self]
      have hPw : P *ᵥ w = 0 := hP_orth w hws hwt
      have hPP' : P *ᵥ (P' *ᵥ v) = P' *ᵥ v := by
        rw [hP'_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, hP_ψs, Matrix.mulVec_sum]
        refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun a _ => by rw [Matrix.mulVec_smul, hP_ψt a])
      have hv : v = P' *ᵥ v + w := by dsimp only [w]; abel
      conv_lhs => rw [hv]
      rw [Matrix.mulVec_add, hPP', hPw, add_zero]
    ext i j
    have h := congrFun (hmv (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using h
  have heig_dich : ∀ i : ι, hH.eigenvalues i = E_s ∨ hH.eigenvalues i = E_t ∨ E₁ + g ≤ hH.eigenvalues i := fun i => by
    let e : ι → ℂ := ⇑(hH.eigenvectorBasis i)
    have he_H : H *ᵥ e = ((hH.eigenvalues i : ℝ) : ℂ) • e := by
      simpa [e, RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis i
    have he_n : star e ⬝ᵥ e = 1 := by
      have h2 := hH.eigenvectorBasis.orthonormal
      have h3 := orthonormal_iff_ite.mp h2 i i
      simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct] at h3
      simpa [e, dotProduct, mul_comm] using h3
    by_cases hlt : hH.eigenvalues i < E₁ + g / 2
    · have hPe : P *ᵥ e = e := by
        have h := hermFunGen_mulVec_of_eig hH (fun x => if x < E₁ + g / 2 then 1 else 0) he_H
        simpa [P, hlt] using h
      rw [hP_eq_P', hP'_mulVec] at hPe
      by_cases hcs : star ψ_s ⬝ᵥ e = 0
      · -- Some triplet overlap must be nonzero since `e ≠ 0`
        have hex : ∃ a : Fin 3, star (ψ_t a) ⬝ᵥ e ≠ 0 := by
          by_contra hall; push Not at hall
          have he0 : e = 0 := by rw [← hPe, hcs, zero_smul, zero_add]; exact Finset.sum_eq_zero fun a _ => by rw [hall a, zero_smul]
          rw [he0, dotProduct_zero] at he_n; exact zero_ne_one he_n
        obtain ⟨a, ha⟩ := hex
        have h1 : star (ψ_t a) ⬝ᵥ (H *ᵥ e) = ((hH.eigenvalues i : ℝ) : ℂ) * (star (ψ_t a) ⬝ᵥ e) := by
          rw [he_H, dotProduct_smul, smul_eq_mul]
        have h2 : star (ψ_t a) ⬝ᵥ (H *ᵥ e) = ((E_t : ℝ) : ℂ) * (star (ψ_t a) ⬝ᵥ e) := by
          have hsym : star (ψ_t a) ⬝ᵥ (H *ᵥ e) = star (H *ᵥ ψ_t a) ⬝ᵥ e := by
            rw [star_mulVec, hH.eq, dotProduct_mulVec]
          rw [hsym, hψt_H a, star_smul, smul_dotProduct,
            RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
        have hlam : hH.eigenvalues i = E_t := Complex.ofReal_inj.mp (mul_right_cancel₀ ha (h1.symm.trans h2))
        exact Or.inr (Or.inl hlam)
      · have h1 : star ψ_s ⬝ᵥ (H *ᵥ e) = ((hH.eigenvalues i : ℝ) : ℂ) * (star ψ_s ⬝ᵥ e) := by
          rw [he_H, dotProduct_smul, smul_eq_mul]
        have h2 : star ψ_s ⬝ᵥ (H *ᵥ e) = ((E_s : ℝ) : ℂ) * (star ψ_s ⬝ᵥ e) := by
          have hsym : star ψ_s ⬝ᵥ (H *ᵥ e) = star (H *ᵥ ψ_s) ⬝ᵥ e := by
            rw [star_mulVec, hH.eq, dotProduct_mulVec]
          rw [hsym, hψs_H, star_smul, smul_dotProduct,
            RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
        have hlam : hH.eigenvalues i = E_s := Complex.ofReal_inj.mp (mul_right_cancel₀ hcs (h1.symm.trans h2))
        exact Or.inl hlam
    · have hPe0 : P *ᵥ e = 0 := by
        have h := hermFunGen_mulVec_of_eig hH (fun x => if x < E₁ + g / 2 then 1 else 0) he_H
        simpa [P, hlt] using h
      have hes : star ψ_s ⬝ᵥ e = 0 := by rw [← hP_ψs, ← hdot_P, hPe0, dotProduct_zero]
      have het : ∀ a : Fin 3, star (ψ_t a) ⬝ᵥ e = 0 := fun a => by rw [← hP_ψt a, ← hdot_P, hPe0, dotProduct_zero]
      have hg_e := hgap e hes het
      have hne_ns : normSqG e = 1 := by rw [← normSqG_eq_dotProduct_re, he_n, Complex.one_re]
      have hray_e : rayleighG H e = hH.eigenvalues i := by
        unfold rayleighG; rw [he_H, dotProduct_smul, he_n, smul_eq_mul, mul_one, Complex.ofReal_re]
      rw [hne_ns, mul_one, hray_e] at hg_e
      exact Or.inr (Or.inr hg_e)
  have hgs : hermGroundEnergy hH = E₁ := by
    have hns_s : normSqG ψ_s = 1 := by rw [← normSqG_eq_dotProduct_re, hψs_n, Complex.one_re]
    have hns_t : normSqG (ψ_t 0) = 1 := by
      rw [← normSqG_eq_dotProduct_re, hψt_orth 0 0, ite_eq_left rfl, Complex.one_re]
    have hle_s : hermGroundEnergy hH ≤ E_s := by
      have h := hermGroundEnergy_le_rayleighG hH hns_s
      unfold rayleighG at h; rw [hψs_H, dotProduct_smul, hψs_n, smul_eq_mul, mul_one, Complex.ofReal_re] at h
      exact h
    have hle_t : hermGroundEnergy hH ≤ E_t := by
      have h := hermGroundEnergy_le_rayleighG hH hns_t
      unfold rayleighG at h
      rw [hψt_H 0, dotProduct_smul, hψt_orth 0 0, ite_eq_left rfl, smul_eq_mul, mul_one, Complex.ofReal_re] at h
      exact h
    obtain ⟨i, hi⟩ := exists_eigenvalue_eq_hermGroundEnergy hH
    have hge : E₁ ≤ hermGroundEnergy hH := by
      rw [← hi]
      rcases heig_dich i with h | h | h
      · rw [h]; exact min_le_left _ _
      · rw [h]; exact min_le_right _ _
      · linarith
    exact le_antisymm (le_min hle_s hle_t) hge
  have htr_P : (P.trace).re = 4 := by
    rw [hP_eq_P']
    have htr : P'.trace = (4 : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, P', Matrix.of_apply, Finset.sum_add_distrib]
      have h1 : ∑ x : ι, ψ_s x * star (ψ_s x) = 1 := by
        simpa [dotProduct, mul_comm] using hψs_n
      have h2 : ∑ x : ι, ∑ a : Fin 3, ψ_t a x * star (ψ_t a x) = 3 := by
        rw [Finset.sum_comm]
        have hta : ∀ a : Fin 3, ∑ x : ι, ψ_t a x * star (ψ_t a x) = 1 := fun a => by
          have h0 : star (ψ_t a) ⬝ᵥ ψ_t a = 1 := by simpa using hψt_orth a a
          simpa [dotProduct, mul_comm] using h0
        simp_rw [hta]; norm_num
      rw [h1, h2]; norm_num
    rw [htr]; norm_num
  have htr_PH : ((P * H).trace).re / 4 = (E_s + 3 * E_t) / 4 := by
    have h1 : (P * H).trace = (H * P').trace := by rw [hP_eq_P', Matrix.trace_mul_comm]
    have h2 : (H * P').trace = ((E_s + 3 * E_t : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P', Matrix.of_apply]
      have hrow : ∀ x : ι, ∑ y : ι, H x y * (ψ_s y * star (ψ_s x) + ∑ a : Fin 3, ψ_t a y * star (ψ_t a x)) =
          ((E_s : ℝ) : ℂ) * (ψ_s x * star (ψ_s x)) +
            ∑ a : Fin 3, ((E_t : ℝ) : ℂ) * (ψ_t a x * star (ψ_t a x)) := fun x => by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        refine congrArg₂ (· + ·) ?_ ?_
        · have hs : ∑ y : ι, H x y * (ψ_s y * star (ψ_s x)) = (H *ᵥ ψ_s) x * star (ψ_s x) := by
            simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by ring
          rw [hs, hψs_H, Pi.smul_apply, smul_eq_mul]; ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          have ht : ∑ y : ι, H x y * (ψ_t a y * star (ψ_t a x)) = (H *ᵥ ψ_t a) x * star (ψ_t a x) := by
            simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by ring
          rw [ht, hψt_H a, Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [hrow, Finset.sum_add_distrib]
      have hs : ∑ x : ι, ((E_s : ℝ) : ℂ) * (ψ_s x * star (ψ_s x)) = ((E_s : ℝ) : ℂ) := by
        rw [← Finset.mul_sum, show ∑ x : ι, ψ_s x * star (ψ_s x) = 1 by simpa [dotProduct, mul_comm] using hψs_n, mul_one]
      have ht : ∑ x : ι, ∑ a : Fin 3, ((E_t : ℝ) : ℂ) * (ψ_t a x * star (ψ_t a x)) = 3 * ((E_t : ℝ) : ℂ) := by
        rw [Finset.sum_comm]
        have hta : ∀ a : Fin 3, ∑ x : ι, ((E_t : ℝ) : ℂ) * (ψ_t a x * star (ψ_t a x)) = ((E_t : ℝ) : ℂ) := fun a => by
          rw [← Finset.mul_sum]
          have h0 : star (ψ_t a) ⬝ᵥ ψ_t a = 1 := by simpa using hψt_orth a a
          have ha : ∑ x : ι, ψ_t a x * star (ψ_t a x) = 1 := by simpa [dotProduct, mul_comm] using h0
          rw [ha, mul_one]
        simp_rw [hta]; simp
      rw [hs, ht]; push_cast; ring
    rw [h1, h2, Complex.ofReal_re]
  have htr_OP : ∀ (O : Matrix ι ι ℂ) (t : ℝ),
      (O * P * hermExp hH t).trace =
        ((Real.exp (-t * E_s) : ℝ) : ℂ) * (star ψ_s ⬝ᵥ (O *ᵥ ψ_s)) +
        ((Real.exp (-t * E_t) : ℝ) : ℂ) * (∑ a : Fin 3, star (ψ_t a) ⬝ᵥ (O *ᵥ ψ_t a)) := fun O t => by
    have hcomm : P * hermExp hH t = hermExp hH t * P := by
      dsimp only [P, hermExp]; rw [hermFunGen_mul, hermFunGen_mul]; congr 1; funext x; ring
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hP_eq_P']
    have hEψs : hermExp hH t *ᵥ ψ_s = ((Real.exp (-t * E_s) : ℝ) : ℂ) • ψ_s :=
      hermFunGen_mulVec_of_eig hH (fun x => Real.exp (-t * x)) hψs_H
    have hEψt : ∀ a : Fin 3, hermExp hH t *ᵥ ψ_t a = ((Real.exp (-t * E_t) : ℝ) : ℂ) • ψ_t a := fun a =>
      hermFunGen_mulVec_of_eig hH (fun x => Real.exp (-t * x)) (hψt_H a)
    have htr_outer : ∀ (A : Matrix ι ι ℂ) (u : ι → ℂ),
        (A * Matrix.of (fun x y => u x * star (u y))).trace = star u ⬝ᵥ (A *ᵥ u) := fun A u => by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec,
        dotProduct, Finset.mul_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have hP'_split : P' = Matrix.of (fun x y => ψ_s x * star (ψ_s y)) +
        ∑ a : Fin 3, Matrix.of (fun x y => ψ_t a x * star (ψ_t a y)) := by
      ext x y; simp [P']
    rw [hP'_split, Matrix.mul_add, Matrix.trace_add, Matrix.mul_sum, Matrix.trace_sum, htr_outer]
    have h1 : star ψ_s ⬝ᵥ ((O * hermExp hH t) *ᵥ ψ_s) =
        ((Real.exp (-t * E_s) : ℝ) : ℂ) * (star ψ_s ⬝ᵥ (O *ᵥ ψ_s)) := by
      rw [← Matrix.mulVec_mulVec, hEψs, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have h2 : ∑ a : Fin 3, (O * hermExp hH t * Matrix.of (fun x y => ψ_t a x * star (ψ_t a y))).trace =
        ((Real.exp (-t * E_t) : ℝ) : ℂ) * ∑ a : Fin 3, star (ψ_t a) ⬝ᵥ (O *ᵥ ψ_t a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [htr_outer, ← Matrix.mulVec_mulVec, hEψt a, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [h1, h2]
  have htr_OQ : ∀ (O : Matrix ι ι ℂ) (t : ℝ), 0 ≤ t → opNormBoundGen O 1 →
      ‖(O * Q * hermExp hH t).trace‖ ≤ (Fintype.card ι : ℝ) * Real.exp (-t * (E₁ + g)) := fun O t ht hO => by
    let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hQE : Q * hermExp hH t = hermFunGen hH (fun x => (if x < E₁ + g / 2 then 0 else 1) * Real.exp (-t * x)) :=
      hermFunGen_mul hH _ _
    rw [Matrix.mul_assoc, hQE]
    unfold hermFunGen
    let D : Matrix ι ι ℂ := Matrix.diagonal (fun i =>
      (((if hH.eigenvalues i < E₁ + g / 2 then (0 : ℝ) else 1) * Real.exp (-t * hH.eigenvalues i) : ℝ) : ℂ))
    have htr_eq : (O * (U * D * Uᴴ)).trace = ((Uᴴ * O * U) * D).trace := by
      calc (O * (U * D * Uᴴ)).trace = (Uᴴ * (O * (U * D))).trace := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = ((Uᴴ * O * U) * D).trace := by simp only [Matrix.mul_assoc]
    rw [htr_eq]
    have htr_sum : ((Uᴴ * O * U) * D).trace = ∑ i : ι, (Uᴴ * O * U) i i * D i i := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, Matrix.diagonal_apply]
    rw [htr_sum]
    calc ‖∑ i : ι, (Uᴴ * O * U) i i * D i i‖
        ≤ ∑ i : ι, ‖(Uᴴ * O * U) i i * D i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, Real.exp (-t * (E₁ + g)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul]
          dsimp only [D]; rw [Matrix.diagonal_apply_eq]
          by_cases hlt : hH.eigenvalues i < E₁ + g / 2
          · simp [hlt, Real.exp_nonneg]
          · simp only [hlt, ↓reduceIte, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
            have hge : E₁ + g ≤ hH.eigenvalues i := by
              rcases heig_dich i with h | h | h
              · exact absurd (h ▸ hEs_lt) hlt
              · exact absurd (h ▸ hEt_lt) hlt
              · exact h
            have hexp : Real.exp (-t * hH.eigenvalues i) ≤ Real.exp (-t * (E₁ + g)) :=
              Real.exp_le_exp.mpr (by nlinarith)
            have hent : ‖(Uᴴ * O * U) i i‖ ≤ 1 := by
              let ei : ι → ℂ := U *ᵥ Pi.single i 1
              have hei_norm : normSqG ei = 1 := by
                have h1 : normSqG ei = (star ei ⬝ᵥ ei).re := (normSqG_eq_dotProduct_re ei).symm
                have h2 : star ei ⬝ᵥ ei = 1 := by
                  dsimp only [ei]
                  rw [star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
                    hU2, Matrix.one_mulVec, dotProduct_single, Pi.star_apply, Pi.single_eq_same,
                    star_one, mul_one]
                rw [h1, h2, Complex.one_re]
              have hval : (Uᴴ * O * U) i i = star ei ⬝ᵥ (O *ᵥ ei) := by
                dsimp only [ei]
                rw [star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
                simp [dotProduct, Matrix.mulVec, Pi.single_apply]
              rw [hval]
              simpa [hei_norm] using norm_dotProduct_mulVec_le hO ei ei
            calc ‖(Uᴴ * O * U) i i‖ * Real.exp (-t * hH.eigenvalues i)
                ≤ 1 * Real.exp (-t * (E₁ + g)) :=
                  mul_le_mul hent hexp (Real.exp_nonneg _) zero_le_one
              _ = Real.exp (-t * (E₁ + g)) := one_mul _
      _ = (Fintype.card ι : ℝ) * Real.exp (-t * (E₁ + g)) := by simp
  exact ⟨hP_eq_P', hgs, heig_dich, htr_P, htr_PH, htr_OP, htr_OQ⟩

/-- `LoopExpansion.expPHam ... 1` for a pair configuration is Hermitian (via unitary equivalence with `pairStarNetwork.H₁`). -/
lemma pairExpPHam_isHermitian (d1 d2 m halfLen : ℕ)
    (hd11 : 1 ≤ d1) (hd13 : d1 ≤ 3) (hd21 : 1 ≤ d2) (hd23 : d2 ≤ 3)
    (hm : 2 ≤ m) (hh : 1 ≤ halfLen) :
    (LoopExpansion.expPHam m (by omega) ((d1 - 1) + (d2 - 1)) (fun _ => halfLen) (fun _ => by omega)
      (pairArmSide d1 d2) 1).IsHermitian := by
  obtain ⟨U, _, _, hH, _⟩ := pairStarNetwork_unitary_expPHam d1 d2 m halfLen hd11 hd13 hd21 hd23 hm hh
  let m₁ := m / 2; let m₂ := m - m / 2
  let L₁ : Fin d1 → ℕ := fun r => if r.val = 0 then m₁ else halfLen
  let L₂ : Fin d2 → ℕ := fun r => if r.val = 0 then m₂ else halfLen
  have hL₁ : ∀ r, 1 ≤ L₁ r := fun r => by dsimp [L₁, m₁]; split_ifs <;> omega
  have hL₂ : ∀ r, 1 ≤ L₂ r := fun r => by dsimp [L₂, m₂]; split_ifs <;> omega
  let N := StarJoining.pairStarNetwork d1 d2 hd11 hd13 hd21 hd23 (fun _ => true) L₁ hL₁ L₂ hL₂
  -- Actually `H_P` is also unitarily equivalent to `segsActHam 2 (pairSegs m d1 d2 halfLen)` which is always Hermitian!
  obtain ⟨Us, hUs1, hUs2, hUsH, _, _⟩ :=
    pairStarNetwork_unitary_segsActHam d1 d2 m halfLen hd11 hd13 hd21 hd23 hm hh
  have hHs := WireTrotter.segsActHam_isHermitian 2 (pairSegs m d1 d2 halfLen) (pairSegs_valid (by omega) hh)
  have hHN : N.H₁.IsHermitian := by
    have heq : N.H₁ = Usᴴ * WireTrotter.segsActHam 2 (pairSegs m d1 d2 halfLen) (pairSegs_valid (by omega) hh) * Us := by
      rw [← hUsH]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Usᴴ Us, hUs2, Matrix.one_mul, Matrix.mul_one]
    rw [heq, Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hHs.eq, Matrix.mul_assoc]
  rw [← hH, Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hHN.eq, Matrix.mul_assoc]

/-- **Part 1 Main Spectral Export**: For large `L`, `m ∈ [L, 2L]`, `halfLen ∈ [L/3, 2L]`, `d1, d2 ∈ {1,2,3}`,
    `segsActHam 2 (pairSegs m d1 d2 halfLen)` has exact 1 singlet (`E_s`) + 3 degenerate triplet (`E_t`)
    low-energy eigenstates separated by uniform constant gap `g_pair > 0`, AND simultaneously
    `LoopExpansion.expPHam ... 1` has the exact same low-energy eigenvalues `(E_s, E_t)` with
    ordinary and global-rotation thermal traces matching `e^{-t E_s} + 3 e^{-t E_t}` and `e^{-t E_s} - e^{-t E_t}`
    up to `4 * 12^(pairTotalCells m d1 d2 halfLen) * e^{-t (min E_s E_t + g_pair)}`. -/
theorem pair_segsActHam_and_expP_low_space :
    ∃ (g_pair C_pair c_exp : ℝ) (L_pair : ℕ) (_hL_pair : 24 ≤ L_pair),
      0 < g_pair ∧ 0 < C_pair ∧ 0 < c_exp ∧
      ∀ (L d1 d2 m halfLen : ℕ)
        (_hL : L_pair ≤ L) (_hd11 : 1 ≤ d1) (_hd13 : d1 ≤ 3) (_hd21 : 1 ≤ d2) (_hd23 : d2 ≤ 3)
        (_hm_lo : L ≤ m) (_hm_hi : m ≤ 2 * L) (_hh_lo : L / 3 ≤ halfLen) (_hh_hi : halfLen ≤ 2 * L),
        let segs := pairSegs m d1 d2 halfLen
        have hval : ValidSegs 2 segs := pairSegs_valid (by omega) (by omega)
        have hH := WireTrotter.segsActHam_isHermitian 2 segs hval
        let kArms := (d1 - 1) + (d2 - 1)
        let H_P := LoopExpansion.expPHam m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
          (pairArmSide d1 d2) 1
        have hH_P : H_P.IsHermitian :=
          pairExpPHam_isHermitian d1 d2 m halfLen (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        ∃ (E_s E_t : ℝ),
          |E_t - E_s| ≤ C_pair * Real.exp (-c_exp * (L : ℝ)) ∧
          |E_t - E_s| < g_pair / 2 ∧
          hermGroundEnergy hH = min E_s E_t ∧
          (∀ i, hH.eigenvalues i = E_s ∨ hH.eigenvalues i = E_t ∨
            min E_s E_t + g_pair ≤ hH.eigenvalues i) ∧
          ((hermFunGen hH (fun x => if x < min E_s E_t + g_pair / 2 then 1 else 0)).trace).re = 4 ∧
          ((hermFunGen hH (fun x => if x < min E_s E_t + g_pair / 2 then 1 else 0) *
            WireTrotter.segsActHam 2 segs hval).trace).re / 4 = (E_s + 3 * E_t) / 4 ∧
          (∃ (ψ_s : Fin (2 ^ 2) × (Fin (segsTotalDiamonds segs) → CellIdx) → ℂ)
             (ψ_t : Fin 3 → Fin (2 ^ 2) × (Fin (segsTotalDiamonds segs) → CellIdx) → ℂ),
            star ψ_s ⬝ᵥ ψ_s = 1 ∧
            (∀ a : Fin 3, star ψ_s ⬝ᵥ ψ_t a = 0) ∧
            (∀ a b : Fin 3, star (ψ_t a) ⬝ᵥ ψ_t b = if a = b then 1 else 0) ∧
            WireTrotter.segsActHam 2 segs hval *ᵥ ψ_s = ((E_s : ℝ) : ℂ) • ψ_s ∧
            (∀ α : Fin 3, segsTotSpin 2 (segsTotalDiamonds segs) α *ᵥ ψ_s = 0) ∧
            (∀ a : Fin 3, WireTrotter.segsActHam 2 segs hval *ᵥ ψ_t a = ((E_t : ℝ) : ℂ) • ψ_t a ∧
              segsTotSpinSq 2 (segsTotalDiamonds segs) *ᵥ ψ_t a = (2 : ℂ) • ψ_t a)) ∧
          (∀ t : ℝ, 0 ≤ t →
            let dimP : ℝ := (4 : ℝ) * (12 : ℝ) ^ (pairTotalCells m d1 d2 halfLen)
            |((hermExp hH_P t).trace).re - (Real.exp (-t * E_s) + 3 * Real.exp (-t * E_t))| ≤
              dimP * Real.exp (-t * (min E_s E_t + g_pair)) ∧
            ‖(LoopExpansion.sysGlobalRot (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 *
                hermExp hH_P t).trace -
              ((Real.exp (-t * E_s) - Real.exp (-t * E_t) : ℝ) : ℂ)‖ ≤
              dimP * Real.exp (-t * (min E_s E_t + g_pair))) := by
  obtain ⟨c_pair, hc_pair, hpair⟩ := StarJoining.pair_singlet_triplet_low_space TransferParity.canonicalBaseTraceHyp
  obtain ⟨g_pair, C_pair, p_pair, hg_pair, hC_pair, hp_pair2, hnet⟩ := hpair 24 (by norm_num)
  let c_exp : ℝ := c_pair / 16
  have hc_exp : 0 < c_exp := by dsimp [c_exp]; positivity
  -- Choose `L_pair` large enough that `p = L / 8 ≥ max p_pair 2` and `C_pair * exp(-c_exp * L) < g_pair / 2`
  have htend : Filter.Tendsto (fun L : ℕ => C_pair * Real.exp (-c_exp * (L : ℝ))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun L : ℕ => -c_exp * (L : ℝ)) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C_pair
  have hev := htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < g_pair / 2))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨L_sm, hL_sm⟩ := hev
  let L_pair : ℕ := max 24 (max (8 * p_pair + 16) L_sm)
  refine ⟨g_pair, C_pair, c_exp, L_pair, le_max_left _ _, hg_pair, hC_pair, hc_exp, ?_⟩
  intro L d1 d2 m halfLen hL hd11 hd13 hd21 hd23 hm_lo hm_hi hh_lo hh_hi segs hval hH kArms H_P hH_P
  let p : ℕ := L / 8
  have hp_ge : p_pair ≤ p := by dsimp [p, L_pair] at hL ⊢; omega
  have hp2 : 2 ≤ p := by dsimp [p, L_pair] at hL ⊢; omega
  have hm2 : 2 ≤ m := by dsimp [L_pair] at hL; omega
  have hh1 : 1 ≤ halfLen := by dsimp [L_pair] at hL; omega
  let m₁ : ℕ := m / 2
  let m₂ : ℕ := m - m / 2
  let L₁ : Fin d1 → ℕ := fun r => if r.val = 0 then m₁ else halfLen
  let L₂ : Fin d2 → ℕ := fun r => if r.val = 0 then m₂ else halfLen
  have hL₁ : ∀ r, 1 ≤ L₁ r := fun r => by dsimp [L₁, m₁]; split_ifs <;> omega
  have hL₂ : ∀ r, 1 ≤ L₂ r := fun r => by dsimp [L₂, m₂]; split_ifs <;> omega
  have hL_le_16p : (L : ℝ) ≤ 16 * (p : ℝ) := by
    have h1 : L ≤ 16 * p := by dsimp [p, L_pair] at hL ⊢; omega
    exact_mod_cast h1
  have hL₁_le : ∀ r, (L₁ r : ℝ) ≤ 24 * (p : ℝ) := fun r => by
    have h1 : L₁ r ≤ 24 * p := by dsimp [L₁, m₁, p, L_pair] at hL ⊢; split_ifs <;> omega
    exact_mod_cast h1
  have hL₂_le : ∀ r, (L₂ r : ℝ) ≤ 24 * (p : ℝ) := fun r => by
    have h1 : L₂ r ≤ 24 * p := by dsimp [L₂, m₂, p, L_pair] at hL ⊢; split_ifs <;> omega
    exact_mod_cast h1
  have hL₁_rat : ∀ r₁ r₂, (L₁ r₁ : ℝ) ≤ 24 * (L₁ r₂ : ℝ) := fun r₁ r₂ => by
    have h1 : L₁ r₁ ≤ 24 * L₁ r₂ := by dsimp [L₁, m₁, L_pair] at hL ⊢; split_ifs <;> omega
    exact_mod_cast h1
  have hL₂_rat : ∀ r₁ r₂, (L₂ r₁ : ℝ) ≤ 24 * (L₂ r₂ : ℝ) := fun r₁ r₂ => by
    have h1 : L₂ r₁ ≤ 24 * L₂ r₂ := by dsimp [L₂, m₂, L_pair] at hL ⊢; split_ifs <;> omega
    exact_mod_cast h1
  have hL₁_sep : 3 * p + 1 ≤ L₁ ⟨0, by omega⟩ := by dsimp [L₁, m₁, p, L_pair] at hL ⊢; omega
  have hL₂_sep : 3 * p + 1 ≤ L₂ ⟨0, by omega⟩ := by dsimp [L₂, m₂, p, L_pair] at hL ⊢; omega
  let N := StarJoining.pairStarNetwork d1 d2 hd11 hd13 hd21 hd23 (fun _ => true) L₁ hL₁ L₂ hL₂
  obtain ⟨E_s, E_t, ψ_sN, ψ_tN, _, hE1_min, hsplit_p, hψsN_n, hstN_orth, hψtN_orth,
    hψsN_H, hψsN_spin, hψtN_HS2, hSz0, hSz1, hSz2, hgapN⟩ :=
    hnet p hp_ge hp2 d1 d2 hd11 hd13 hd21 hd23 (fun _ => true) L₁ hL₁ L₂ hL₂
      hL₁_le hL₂_le hL₁_rat hL₂_rat hL₁_sep hL₂_sep
  have hgapN' : ∀ v : N.Idx → ℂ, star ψ_sN ⬝ᵥ v = 0 → (∀ a : Fin 3, star (ψ_tN a) ⬝ᵥ v = 0) →
      (min E_s E_t + g_pair) * normSqG v ≤ rayleighG N.H₁ v := fun v hvs hvt => by
    have h := hgapN v hvs hvt
    rwa [hE1_min] at h
  have hsplit_L : |E_t - E_s| ≤ C_pair * Real.exp (-c_exp * (L : ℝ)) := by
    have h1 : -c_pair * (p : ℝ) ≤ -c_exp * (L : ℝ) := by dsimp [c_exp]; nlinarith only [hc_pair, hL_le_16p]
    exact hsplit_p.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hC_pair.le)
  have hsplit_lt : |E_t - E_s| < g_pair / 2 :=
    lt_of_le_of_lt hsplit_L (hL_sm L (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL))
  -- 1. Transfer to `segsActHam 2 segs hval` via `pairStarNetwork_unitary_segsActHam`
  obtain ⟨U_s, hUs1, hUs2, hUs_H, hUs_spin, hUs_S2⟩ :=
    pairStarNetwork_unitary_segsActHam d1 d2 m halfLen hd11 hd13 hd21 hd23 hm2 hh1
  let ψ_s := U_s *ᵥ ψ_sN
  let ψ_t : Fin 3 → _ := fun a => U_s *ᵥ ψ_tN a
  have hUs_dot : ∀ u v : N.Idx → ℂ, star (U_s *ᵥ u) ⬝ᵥ (U_s *ᵥ v) = star u ⬝ᵥ v := fun u v => by
    rw [star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hUs2, Matrix.one_mulVec]
  have hψs_n : star ψ_s ⬝ᵥ ψ_s = 1 := by dsimp [ψ_s]; rw [hUs_dot, hψsN_n]
  have hst_orth : ∀ a : Fin 3, star ψ_s ⬝ᵥ ψ_t a = 0 := fun a => by dsimp [ψ_s, ψ_t]; rw [hUs_dot, hstN_orth a]
  have hψt_orth : ∀ a b : Fin 3, star (ψ_t a) ⬝ᵥ ψ_t b = if a = b then 1 else 0 := fun a b => by
    dsimp [ψ_t]; rw [hUs_dot, hψtN_orth a b]
  have hUs_conj_mv : ∀ (A : Matrix N.Idx N.Idx ℂ) (x : N.Idx → ℂ),
      (U_s * A * U_sᴴ) *ᵥ (U_s *ᵥ x) = U_s *ᵥ (A *ᵥ x) := fun A x => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (U_s * A), hUs2, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hψs_H : WireTrotter.segsActHam 2 segs hval *ᵥ ψ_s = ((E_s : ℝ) : ℂ) • ψ_s := by
    dsimp only [ψ_s]; rw [← hUs_H, hUs_conj_mv, hψsN_H, Matrix.mulVec_smul]
  have hψs_spin : ∀ α : Fin 3, segsTotSpin 2 (segsTotalDiamonds segs) α *ᵥ ψ_s = 0 := fun α => by
    dsimp only [ψ_s]; rw [← hUs_spin α, hUs_conj_mv, hψsN_spin α, Matrix.mulVec_zero]
  have hψt_HS2 : ∀ a : Fin 3, WireTrotter.segsActHam 2 segs hval *ᵥ ψ_t a = ((E_t : ℝ) : ℂ) • ψ_t a ∧
      segsTotSpinSq 2 (segsTotalDiamonds segs) *ᵥ ψ_t a = (2 : ℂ) • ψ_t a := fun a => by
    constructor
    · dsimp only [ψ_t]; rw [← hUs_H, hUs_conj_mv, (hψtN_HS2 a).1, Matrix.mulVec_smul]
    · dsimp only [ψ_t]; rw [← hUs_S2, hUs_conj_mv, (hψtN_HS2 a).2, Matrix.mulVec_smul]
  have hgap_s : ∀ v, star ψ_s ⬝ᵥ v = 0 → (∀ a : Fin 3, star (ψ_t a) ⬝ᵥ v = 0) →
      (min E_s E_t + g_pair) * normSqG v ≤ rayleighG (WireTrotter.segsActHam 2 segs hval) v := fun v hvs hvt => by
    let w := U_sᴴ *ᵥ v
    have hws : star ψ_sN ⬝ᵥ w = 0 := by
      dsimp only [w]; rw [← hUs_dot, Matrix.mulVec_mulVec, hUs1, Matrix.one_mulVec]; exact hvs
    have hwt : ∀ a : Fin 3, star (ψ_tN a) ⬝ᵥ w = 0 := fun a => by
      dsimp only [w]; rw [← hUs_dot, Matrix.mulVec_mulVec, hUs1, Matrix.one_mulVec]; exact hvt a
    have hgn := hgapN' w hws hwt
    have hns : normSqG w = normSqG v := by
      rw [← normSqG_eq_dotProduct_re, ← normSqG_eq_dotProduct_re]
      dsimp only [w]; rw [star_mulVec, conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hUs1, Matrix.one_mulVec]
    have hray : rayleighG N.H₁ w = rayleighG (WireTrotter.segsActHam 2 segs hval) v := by
      unfold rayleighG; dsimp only [w]
      rw [← hUs_H, star_mulVec, conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rwa [hns, hray] at hgn
  obtain ⟨_, hgs_s, heig_s, htr_P_s, htr_PH_s, _, _⟩ :=
    herm_four_low_space_proj hH hg_pair hsplit_lt hψs_n hst_orth hψt_orth hψs_H (fun a => (hψt_HS2 a).1) hgap_s
  -- 2. Transfer to `H_P` via `pairStarNetwork_unitary_expPHam` + `pairStarRotX_low_traces`
  obtain ⟨U_P, hUP1, hUP2, hUP_H, hUP_rot⟩ :=
    pairStarNetwork_unitary_expPHam d1 d2 m halfLen hd11 hd13 hd21 hd23 hm2 hh1
  have hEt_lt_gap : E_t < min E_s E_t + g_pair := by
    have h1 := (abs_lt.mp hsplit_lt).1; have h2 := (abs_lt.mp hsplit_lt).2
    rcases le_total E_s E_t with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hrot_tr := pairStarRotX_low_traces d1 d2 m halfLen hd11 hd13 hd21 hd23 hm2 hh1 E_s E_t g_pair
    ψ_sN ψ_tN (N.H₁_comm_totSpin hp2 (StarJoining.pairStarNetwork_wellSeparated d1 d2 hd11 hd13 hd21 hd23
      (fun _ => true) L₁ hL₁ L₂ hL₂ hL₁_sep hL₂_sep)) hEt_lt_gap hψsN_n hstN_orth hψtN_orth
    hψsN_H hψsN_spin hψtN_HS2 hSz0 hSz1 hSz2 hgapN'
  have hH_N : N.H₁.IsHermitian :=
    N.hH₁ hp2 (StarJoining.pairStarNetwork_wellSeparated d1 d2 hd11 hd13 hd21 hd23
      (fun _ => true) L₁ hL₁ L₂ hL₂ hL₁_sep hL₂_sep)
  obtain ⟨_, _, _, _, _, htr_OP_N, htr_OQ_N⟩ :=
    herm_four_low_space_proj hH_N hg_pair hsplit_lt hψsN_n hstN_orth hψtN_orth hψsN_H (fun a => (hψtN_HS2 a).1) hgapN'
  refine ⟨E_s, E_t, hsplit_L, hsplit_lt, hgs_s, heig_s, htr_P_s, htr_PH_s,
    ⟨ψ_s, ψ_t, hψs_n, hst_orth, hψt_orth, hψs_H, hψs_spin, hψt_HS2⟩, ?_⟩
  intro t ht dimP
  have hcard_N : (Fintype.card N.Idx : ℝ) = dimP := by
    let SP := LoopExpansion.SysPhys (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2
    have hcard_P : Fintype.card SP = 4 * 12 ^ (pairTotalCells m d1 d2 halfLen) := by
      dsimp only [SP, LoopExpansion.SysPhys]
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        show Fintype.card CellIdx = 12 by decide, expPCells_pair]
      norm_num; ring
    have heq_card : Fintype.card N.Idx = Fintype.card SP := by
      have h1 : (1 : Matrix N.Idx N.Idx ℂ).trace = (1 : Matrix SP SP ℂ).trace := by
        calc (1 : Matrix N.Idx N.Idx ℂ).trace = (U_Pᴴ * U_P).trace := by rw [hUP2]
          _ = (U_P * U_Pᴴ).trace := Matrix.trace_mul_comm _ _
          _ = (1 : Matrix SP SP ℂ).trace := by rw [hUP1]
      simp only [Matrix.trace_one, Fintype.card] at h1
      exact_mod_cast h1
    rw [heq_card, hcard_P]; dsimp [dimP]; push_cast; ring
  let R_N : Matrix N.Idx N.Idx ℂ := pairStarRotX d1 d2 hd11 hd13 hd21 hd23 (fun _ => true) L₁ hL₁ L₂ hL₂
  let P_N := hermFunGen hH_N (fun x => if x < min E_s E_t + g_pair / 2 then 1 else 0)
  let Q_N := hermFunGen hH_N (fun x => if x < min E_s E_t + g_pair / 2 then 0 else 1)
  have hPQ_N : P_N + Q_N = 1 := by
    dsimp only [P_N, Q_N]
    rw [← hermFunGen_one hH_N]
    unfold hermFunGen
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    refine congrArg (· * _) (congrArg (_ * ·) ?_)
    ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; split_ifs <;> norm_num
    · simp [hij]
  have htr_Z_eq : (hermExp hH_P t).trace = (hermExp hH_N t).trace := by
    have h := WireTrotter.trace_hermExp_mul_conj_unitary hH_N hH_P U_P hUP1 hUP2 hUP_H 1 1
      (by rw [Matrix.mul_one, hUP1]) t
    simpa [Matrix.mul_one] using h
  have htr_W_eq : (LoopExpansion.sysGlobalRot (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 *
        hermExp hH_P t).trace =
      (R_N * hermExp hH_N t).trace := by
    rw [Matrix.trace_mul_comm, Matrix.trace_mul_comm R_N]
    exact WireTrotter.trace_hermExp_mul_conj_unitary hH_N hH_P U_P hUP1 hUP2 hUP_H R_N _ hUP_rot t
  have hR_op : opNormBoundGen R_N 1 := by
    refine ⟨zero_le_one, fun v => ?_⟩
    have hR2 : R_Nᴴ * R_N = 1 := by
      have hrh : StarJoining.rotXHalfᴴ * StarJoining.rotXHalf = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [StarJoining.rotXHalf, Matrix.mul_apply, Fin.sum_univ_two]
      have hrc : StarJoining.cellRotXᴴ * StarJoining.cellRotX = 1 := by
        rw [StarJoining.cellRotX_conjTranspose, StarJoining.cellRotX_mul_self]
      dsimp only [R_N]; unfold pairStarRotX
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      let fCore : ∀ v : Fin 2, Matrix (N.kind v).CoreIdx (N.kind v).CoreIdx ℂ := fun v =>
        match v with | ⟨0, _⟩ => StarJoining.rotXHalf | ⟨1, _⟩ => StarJoining.rotXHalf
      have hA : (WireTrotter.genPiKron (κ := fun v : Fin 2 => (N.kind v).CoreIdx) fCore)ᴴ *
          WireTrotter.genPiKron (κ := fun v : Fin 2 => (N.kind v).CoreIdx) fCore = 1 := by
        rw [genPiKron_conjTranspose, WireTrotter.genPiKron_mul]
        have h1 : (fun v : Fin 2 => (fCore v)ᴴ * fCore v) =
            (fun v : Fin 2 => (1 : Matrix (N.kind v).CoreIdx (N.kind v).CoreIdx ℂ)) := by
          funext v; match v with | ⟨0, _⟩ => exact hrh | ⟨1, _⟩ => exact hrh
        rw [h1]; exact genPiKron_one (κ := fun v : Fin 2 => (N.kind v).CoreIdx)
      have hB : (WireTrotter.genPiKron (κ := fun _ : StarJoining.SegNode N.segLen => CellIdx)
            (fun _ => StarJoining.cellRotX))ᴴ *
          WireTrotter.genPiKron (κ := fun _ : StarJoining.SegNode N.segLen => CellIdx)
            (fun _ => StarJoining.cellRotX) = 1 := by
        rw [genPiKron_conjTranspose, WireTrotter.genPiKron_mul]
        simpa [hrc] using genPiKron_one (κ := fun _ : StarJoining.SegNode N.segLen => CellIdx)
      rw [hA, hB, Matrix.one_kronecker_one]
    have hns : normSqG (R_N *ᵥ v) = normSqG v := by
      rw [← normSqG_eq_dotProduct_re, ← normSqG_eq_dotProduct_re, star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hR2, Matrix.one_mulVec]
    rw [hns, one_pow, one_mul]
  constructor
  · have hsplit_tr : (hermExp hH_N t).trace =
        (1 * P_N * hermExp hH_N t).trace + (1 * Q_N * hermExp hH_N t).trace := by
      rw [Matrix.one_mul, Matrix.one_mul, ← Matrix.trace_add, ← Matrix.add_mul, hPQ_N, Matrix.one_mul]
    have hmain : (1 * P_N * hermExp hH_N t).trace =
        ((Real.exp (-t * E_s) + 3 * Real.exp (-t * E_t) : ℝ) : ℂ) := by
      rw [htr_OP_N 1 t]
      simp only [Matrix.one_mulVec, hψsN_n, mul_one]
      have h3 : ∑ a : Fin 3, star (ψ_tN a) ⬝ᵥ ψ_tN a = 3 := by
        simp [hψtN_orth]
      rw [h3]; push_cast; ring
    have hrem := htr_OQ_N 1 t ht (by refine ⟨zero_le_one, fun v => by simp⟩)
    rw [hcard_N] at hrem
    rw [htr_Z_eq, hsplit_tr, hmain, Complex.add_re, Complex.ofReal_re, add_sub_cancel_left]
    exact (Complex.abs_re_le_norm _).trans hrem
  · have hsplit_tr : (R_N * hermExp hH_N t).trace =
        (R_N * P_N * hermExp hH_N t).trace + (R_N * Q_N * hermExp hH_N t).trace := by
      rw [← Matrix.trace_add, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.add_mul,
        hPQ_N, Matrix.one_mul]
    have hmain : (R_N * P_N * hermExp hH_N t).trace =
        ((Real.exp (-t * E_s) - Real.exp (-t * E_t) : ℝ) : ℂ) := by
      rw [htr_OP_N R_N t, hrot_tr.1, hψsN_n, mul_one, hrot_tr.2]; push_cast; ring
    have hrem := htr_OQ_N R_N t ht hR_op
    rw [hcard_N] at hrem
    rw [htr_W_eq, hsplit_tr, hmain, add_sub_cancel_left]
    exact hrem

end Part1UnitaryEquiv

/-! ## Section 2: Limit Inclusion–Exclusion Wrapper & Multi-Slice Trotter Inner Product -/

section Part2LimitMove

open Filter

private lemma tendsto_finset_sum_local {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ → ℂ) (L : ι → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (L i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, L i)) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_local {ι X : Type*} [TopologicalSpace X] [DecidableEq ι]
    (s : Finset ι) (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Limit Inclusion–Exclusion Wrapper (Section 5.3, `lem:move`)**:
    Given a sequence of finite-dimensional history vectors `Γs s : (Fin n → Bool) → (ι s → ℂ)` and
    linear functionals `Ls s : (ι s → ℂ) →ₗ[ℂ] ℂ` with uniformly bounded norms `≤ M_L` (eventually as `s → ∞`),
    if `star (Γs s u) ⬝ᵥ Γs s v → Tr(U ∏_j (D_{u_j v_j} D_{u_j v_j}ᴴ + R_{u_j v_j}))` and `Ls s (Γs s u) → F u`,
    then constructing a limiting Hilbert-space representation via the PSD square root of the limiting Gram
    matrix `G` reduces both the upper bound and bounded-flip lower bound directly to
    `TransferParity.abstract_lem_move_norm_bound` and `TransferParity.abstract_lem_move_flip`! -/
theorem abstract_lem_move_flip_of_tendsto {n : ℕ} (hn : 0 < n) {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Nonempty β]
    {ι : ℕ → Type*} [∀ s, Fintype (ι s)]
    {U : Matrix α α ℂ} {b : Bool → Bool → ℝ} {b₀ δ M_L c C_L C_α : ℝ}
    {D : Bool → Bool → Matrix α β ℂ} {R : Bool → Bool → Matrix α α ℂ}
    {F : (Fin n → Bool) → ℂ}
    {Γs : ∀ s : ℕ, (Fin n → Bool) → (ι s → ℂ)}
    (Ls : ∀ s : ℕ, (ι s → ℂ) →ₗ[ℂ] ℂ)
    (hb_diag : ∀ x : Bool, b x x = 1) (hb_symm : b false true = b true false)
    (hb₀_pos : 0 < b₀) (hb_ge : b₀ ≤ b false true)
    (hU_unit : Uᴴ * U = 1)
    (hU_P : ∀ u v, U * (D u v * (D u v)ᴴ) = (D u v * (D u v)ᴴ) * U)
    (hU_R : ∀ u v, U * R u v = R u v * U)
    (hD_ov : ∀ u v u' v', (D u v)ᴴ * D u' v' = (((b u u' * b v v' : ℝ) : ℂ)) • (1 : Matrix β β ℂ))
    (hR_norm : ∀ u v, opNormBoundGen (R u v) δ)
    (hgram_lim : ∀ u v : Fin n → Bool,
      Tendsto (fun s => star (Γs s u) ⬝ᵥ Γs s v) atTop
        (nhds ((U * finProd (fun j : Fin n => D (u j) (v j) * (D (u j) (v j))ᴴ + R (u j) (v j))).trace)))
    (hF_lim : ∀ u : Fin n → Bool, Tendsto (fun s => Ls s (Γs s u)) atTop (nhds (F u)))
    (hM_L_nn : 0 ≤ M_L)
    (hLs_bound : ∀ᶠ s in atTop, ∀ v : ι s → ℂ, ‖Ls s v‖ ≤ M_L * Real.sqrt (normSqG v)) :
    (∀ u : Fin n → Bool, ‖F u‖ ≤ M_L * Real.sqrt ((Fintype.card α : ℝ) * (1 + δ) ^ n)) ∧
    (0 < c → δ ≤ Real.exp (-c * (n : ℝ)) → M_L ≤ Real.exp (C_L * (n : ℝ)) →
      (Fintype.card α : ℝ) ≤ Real.exp (C_α * (n : ℝ)) →
      ∀ (K : ℝ) (u₀ u_star : Fin n → Bool), Real.exp (-K * (n : ℝ)) ≤ ‖F u_star‖ →
        ∃ T : Finset (Fin n),
          T.card ≤ TransferParity.moveFlipMax c C_L C_α b₀ K ∧
          Real.exp (-TransferParity.moveFlipRate b₀ K * (n : ℝ)) ≤ ‖F (TransferParity.flipCfg u₀ T)‖) := by
  let Cfg := Fin n → Bool
  let G : Matrix Cfg Cfg ℂ := Matrix.of fun u v =>
    (U * finProd (fun j : Fin n => D (u j) (v j) * (D (u j) (v j))ᴴ + R (u j) (v j))).trace
  have hG : G.IsHermitian := by
    ext u v
    simp only [Matrix.conjTranspose_apply]
    have h1 : Tendsto (fun s => star (star (Γs s v) ⬝ᵥ Γs s u)) atTop (nhds (star (G v u))) :=
      (continuous_star.continuousAt.tendsto.comp (hgram_lim v u))
    have h2 : ∀ s, star (star (Γs s v) ⬝ᵥ Γs s u) = star (Γs s u) ⬝ᵥ Γs s v := fun s => by
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have h1' : Tendsto (fun s => star (Γs s u) ⬝ᵥ Γs s v) atTop (nhds (star (G v u))) :=
      h1.congr h2
    exact tendsto_nhds_unique h1' (hgram_lim u v)
  have hF_bd : ∀ c : Cfg → ℂ, 0 ≤ rayleighG G c ∧ ‖F ⬝ᵥ c‖ ≤ M_L * Real.sqrt (rayleighG G c) := fun c => by
    let ws : ∀ s : ℕ, ι s → ℂ := fun s => ∑ u : Cfg, c u • Γs s u
    have hns_eq : ∀ s : ℕ, ((normSqG (ws s) : ℝ) : ℂ) =
        ∑ u : Cfg, ∑ v : Cfg, star (c u) * c v * (star (Γs s u) ⬝ᵥ Γs s v) := fun s => by
      have h1 : ((normSqG (ws s) : ℝ) : ℂ) = star (ws s) ⬝ᵥ ws s := by
        unfold normSqG; rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
      rw [h1]
      dsimp only [ws]
      rw [star_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [star_smul, smul_dotProduct, dotProduct_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
    have hns_limC : Tendsto (fun s => ((normSqG (ws s) : ℝ) : ℂ)) atTop (nhds (star c ⬝ᵥ (G *ᵥ c))) := by
      have hsum : Tendsto (fun s => ∑ u : Cfg, ∑ v : Cfg, star (c u) * c v * (star (Γs s u) ⬝ᵥ Γs s v))
          atTop (nhds (∑ u : Cfg, ∑ v : Cfg, star (c u) * c v * G u v)) :=
        tendsto_finset_sum_local _ _ _ fun u _ =>
          tendsto_finset_sum_local _ _ _ fun v _ => (hgram_lim u v).const_mul _
      have hrhs : ∑ u : Cfg, ∑ v : Cfg, star (c u) * c v * G u v = star c ⬝ᵥ (G *ᵥ c) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      rw [hrhs] at hsum
      exact hsum.congr fun s => (hns_eq s).symm
    have hns_lim : Tendsto (fun s => normSqG (ws s)) atTop (nhds (rayleighG G c)) := by
      have hre := Complex.continuous_re.continuousAt.tendsto.comp hns_limC
      exact hre.congr fun s => by simp
    have hray_nn : 0 ≤ rayleighG G c :=
      ge_of_tendsto hns_lim (Eventually.of_forall fun s => normSqG_nonneg (ws s))
    have hL_lim : Tendsto (fun s => Ls s (ws s)) atTop (nhds (F ⬝ᵥ c)) := by
      have hsum : Tendsto (fun s => ∑ u : Cfg, c u * Ls s (Γs s u)) atTop (nhds (∑ u : Cfg, c u * F u)) :=
        tendsto_finset_sum_local _ _ _ fun u _ => (hF_lim u).const_mul (c u)
      have hrhs : ∑ u : Cfg, c u * F u = F ⬝ᵥ c := by
        simp only [dotProduct]; exact Finset.sum_congr rfl fun u _ => mul_comm _ _
      rw [hrhs] at hsum
      exact hsum.congr fun s => by
        dsimp only [ws]; rw [map_sum]
        exact Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]
    have hnorm_lim : Tendsto (fun s => ‖Ls s (ws s)‖) atTop (nhds ‖F ⬝ᵥ c‖) :=
      continuous_norm.continuousAt.tendsto.comp hL_lim
    have hrhs_lim : Tendsto (fun s => M_L * Real.sqrt (normSqG (ws s))) atTop (nhds (M_L * Real.sqrt (rayleighG G c))) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp hns_lim).const_mul M_L
    have hle := le_of_tendsto_of_tendsto hnorm_lim hrhs_lim (hLs_bound.mono fun s hs => hs (ws s))
    exact ⟨hray_nn, hle⟩
  have hG_nn : ∀ i : Cfg, 0 ≤ hG.eigenvalues i := fun i => by
    let e : Cfg → ℂ := ⇑(hG.eigenvectorBasis i)
    have he_H : G *ᵥ e = ((hG.eigenvalues i : ℝ) : ℂ) • e := by
      simpa [e, RCLike.real_smul_eq_coe_smul] using hG.mulVec_eigenvectorBasis i
    have he_n : star e ⬝ᵥ e = 1 := by
      have h3 := orthonormal_iff_ite.mp hG.eigenvectorBasis.orthonormal i i
      simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct] at h3
      simpa [e, dotProduct, mul_comm] using h3
    have hray : rayleighG G e = hG.eigenvalues i := by
      unfold rayleighG; rw [he_H, dotProduct_smul, he_n, smul_eq_mul, mul_one, Complex.ofReal_re]
    rw [← hray]; exact (hF_bd e).1
  let M : Matrix Cfg Cfg ℂ := hermFunGen hG Real.sqrt
  let Mp : Matrix Cfg Cfg ℂ := hermFunGen hG (fun x => if 0 < x then (Real.sqrt x)⁻¹ else 0)
  let P : Matrix Cfg Cfg ℂ := hermFunGen hG (fun x => if 0 < x then 1 else 0)
  have hM_herm : M.IsHermitian := hermFunGen_isHermitian hG _
  have hP_herm : P.IsHermitian := hermFunGen_isHermitian hG _
  have hM_sq : Mᴴ * M = G := by
    rw [hM_herm.eq]; dsimp only [M]; rw [hermFunGen_mul]
    conv_rhs => rw [← hermFunGen_id hG]
    unfold hermFunGen
    refine congrArg (· * _) (congrArg (_ * ·) ?_)
    ext i j; simp only [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, id_eq, Real.mul_self_sqrt (hG_nn i)]
    · simp [hij]
  have hM_Mp : M * Mp = P := by
    dsimp only [M, Mp, P]; rw [hermFunGen_mul]
    unfold hermFunGen
    refine congrArg (· * _) (congrArg (_ * ·) ?_)
    ext i j; simp only [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      split_ifs with hpos
      · rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne']
      · simp
    · simp [hij]
  have hMp_M : Mp * M = P := by
    dsimp only [M, Mp, P]; rw [hermFunGen_mul]
    unfold hermFunGen
    refine congrArg (· * _) (congrArg (_ * ·) ?_)
    ext i j; simp only [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      split_ifs with hpos
      · rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']
      · simp
    · simp [hij]
  have hMP : M * P = M := by
    dsimp only [M, P]; rw [hermFunGen_mul]
    unfold hermFunGen
    refine congrArg (· * _) (congrArg (_ * ·) ?_)
    ext i j; simp only [Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      split_ifs with hpos
      · simp
      · have h0 : hG.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) (hG_nn i)
        simp [h0]
    · simp [hij]
  have hP_idem : P * P = P := by
    dsimp only [P]; rw [hermFunGen_mul]; congr 1; funext x; split_ifs <;> ring
  have hnorm_M : ∀ c : Cfg → ℂ, normSqG (M *ᵥ c) = rayleighG G c := fun c => by
    rw [← normSqG_eq_dotProduct_re, star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hM_sq]; rfl
  have hF_P : ∀ c : Cfg → ℂ, F ⬝ᵥ (P *ᵥ c) = F ⬝ᵥ c := fun c => by
    let d := c - P *ᵥ c
    have hMd : M *ᵥ d = 0 := by
      dsimp only [d]; rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hMP, sub_self]
    have h0 : ‖F ⬝ᵥ d‖ ≤ 0 := by
      have h1 := (hF_bd d).2
      rw [← hnorm_M d, hMd, show normSqG (0 : Cfg → ℂ) = 0 by simp [normSqG], Real.sqrt_zero, mul_zero] at h1
      exact h1
    have hd0 : F ⬝ᵥ d = 0 := norm_le_zero_iff.mp h0
    dsimp only [d] at hd0; rw [dotProduct_sub] at hd0
    exact (sub_eq_zero.mp hd0).symm
  have hP_le : ∀ v : Cfg → ℂ, normSqG (P *ᵥ v) ≤ normSqG v := fun v => by
    have hsub : normSqG v - normSqG (P *ᵥ v) = normSqG ((1 - P) *ᵥ v) := by
      rw [← normSqG_eq_dotProduct_re, ← normSqG_eq_dotProduct_re, ← normSqG_eq_dotProduct_re]
      have h1 : star (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = star v ⬝ᵥ (P *ᵥ v) := by
        rw [star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hP_herm.eq, hP_idem]
      have h2 : star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) = star v ⬝ᵥ ((1 - P) *ᵥ v) := by
        rw [star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        have hQ : (1 - P)ᴴ * (1 - P) = 1 - P := by
          rw [conjTranspose_sub, conjTranspose_one, hP_herm.eq, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP_idem, sub_self, sub_zero]
        rw [hQ]
      rw [h1, h2, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
    linarith [normSqG_nonneg ((1 - P) *ᵥ v)]
  let Γ_lim : (Fin n → Bool) → (Cfg → ℂ) := fun u => M *ᵥ Pi.single u 1
  let L_lim : (Cfg → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => F ⬝ᵥ (Mp *ᵥ v)
      map_add' := fun x y => by rw [Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun a x => by rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; simp }
  have hgram_lim' : ∀ u v : Fin n → Bool,
      star (Γ_lim u) ⬝ᵥ Γ_lim v =
        (U * finProd (fun j : Fin n => D (u j) (v j) * (D (u j) (v j))ᴴ + R (u j) (v j))).trace := fun u v => by
    dsimp only [Γ_lim]
    rw [star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hM_sq]
    simp [dotProduct, Matrix.mulVec, Pi.single_apply, G]
  have hL_eq : ∀ u : Fin n → Bool, L_lim (Γ_lim u) = F u := fun u => by
    dsimp only [L_lim, Γ_lim, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Matrix.mulVec_mulVec, hMp_M, hF_P]
    simp [dotProduct, Pi.single_apply]
  have hL_bd : ∀ v : Cfg → ℂ, ‖L_lim v‖ ≤ M_L * Real.sqrt (normSqG v) := fun v => by
    dsimp only [L_lim, LinearMap.coe_mk, AddHom.coe_mk]
    calc ‖F ⬝ᵥ (Mp *ᵥ v)‖
        ≤ M_L * Real.sqrt (rayleighG G (Mp *ᵥ v)) := (hF_bd (Mp *ᵥ v)).2
      _ = M_L * Real.sqrt (normSqG (M *ᵥ (Mp *ᵥ v))) := by rw [hnorm_M]
      _ = M_L * Real.sqrt (normSqG (P *ᵥ v)) := by rw [Matrix.mulVec_mulVec, hM_Mp]
      _ ≤ M_L * Real.sqrt (normSqG v) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hP_le v)) hM_L_nn
  constructor
  · intro u
    rw [← hL_eq u]
    calc ‖L_lim (Γ_lim u)‖
        ≤ M_L * Real.sqrt (normSqG (Γ_lim u)) := hL_bd (Γ_lim u)
      _ ≤ M_L * Real.sqrt ((Fintype.card α : ℝ) * (1 + δ) ^ n) :=
          mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (TransferParity.abstract_lem_move_norm_bound
              hb_diag hb_symm hb₀_pos hb_ge hU_unit hD_ov hR_norm hgram_lim' u))
            hM_L_nn
  · intro hc_pos hδ_exp hML_exp hα_exp K u₀ u_star hu_star
    have hu_star' : Real.exp (-K * (n : ℝ)) ≤ ‖L_lim (Γ_lim u_star)‖ := by rwa [hL_eq u_star]
    obtain ⟨T, hT_card, hT_lb⟩ := TransferParity.abstract_lem_move_flip hn L_lim
      hb_diag hb_symm hb₀_pos hb_ge hU_unit hU_P hU_R hD_ov hR_norm hgram_lim' hL_bd
      hc_pos hδ_exp hML_exp hα_exp u₀ u_star hu_star'
    exact ⟨T, hT_card, by rwa [hL_eq] at hT_lb⟩

/-- Matrix-level convergence of the first-order list Trotter product formula, deduced directly
    from `TransferBuffer.tendsto_trotter_list_mul_trace` by testing against matrix units `Matrix.single j i 1`. -/
lemma tendsto_trotter_list_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₀ : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian)
    (Bs : List (Matrix ι ι ℂ))
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hsplit : H = H₀ + Bs.sum) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s : ℕ =>
      (hermExp hH₀ (t / (s : ℝ)) *
        (Bs.map fun B => (1 : Matrix ι ι ℂ) - ((t / (s : ℝ) : ℝ) : ℂ) • B).prod) ^ s)
      atTop (nhds (hermExp hH t)) := by
  have hunit : ∀ (i j : ι) (A : Matrix ι ι ℂ), (Matrix.single j i (1 : ℂ) * A).trace = A i j := fun i j A => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro r _ hrj
      exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hrj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have h := tendsto_trotter_list_mul_trace hH₀ Bs hH hsplit (Matrix.single j i (1 : ℂ)) ht
  rw [hunit i j] at h
  exact h.congr fun s => hunit i j _

private lemma tendsto_finProd_mat {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {n : ℕ} (f : ℕ → Fin n → Matrix ι ι ℂ) (L : Fin n → Matrix ι ι ℂ),
      (∀ j : Fin n, Tendsto (fun s => f s j) atTop (nhds (L j))) →
      Tendsto (fun s => finProd (f s)) atTop (nhds (finProd L))
  | 0, _, _, _ => by simp only [finProd_zero]; exact tendsto_const_nhds
  | n + 1, f, L, hf => by
    simp only [finProd_succ]
    exact (hf 0).mul (tendsto_finProd_mat (fun s j => f s j.succ) (fun j => L j.succ) (fun j => hf j.succ))

private lemma kron_finProd_local {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] :
    ∀ {m : ℕ} (A : Fin m → Matrix ι₁ ι₁ ℂ) (B : Fin m → Matrix ι₂ ι₂ ℂ),
      finProd (fun i => A i ⊗ₖ B i) = finProd A ⊗ₖ finProd B
  | 0, _, _ => by simp [finProd_zero]
  | m + 1, A, B => by
    rw [finProd_succ, finProd_succ, finProd_succ, kron_finProd_local, Matrix.mul_kronecker_mul]

private lemma finProd_conj_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix ι ι ℂ) (hUV : U * V = 1) (hVU : V * U = 1) :
    ∀ {m : ℕ} (f : Fin m → Matrix ι ι ℂ),
      U * finProd f * V = finProd (fun i => U * f i * V)
  | 0, _ => by simp [finProd_zero, hUV]
  | m + 1, f => by
    rw [finProd_succ, finProd_succ, ← finProd_conj_local U V hUV hVU]
    calc U * (f 0 * finProd (fun i => f i.succ)) * V
        = (U * f 0) * (1 * finProd (fun i => f i.succ)) * V := by simp [Matrix.mul_assoc]
      _ = (U * f 0) * ((V * U) * finProd (fun i => f i.succ)) * V := by rw [hVU]
      _ = (U * f 0 * V) * (U * finProd (fun i => f i.succ) * V) := by simp [Matrix.mul_assoc]

private lemma map_star_finProd_local {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {m : ℕ} (A : Fin m → Matrix ι ι ℂ),
      (finProd A).map (starRingEnd ℂ) = finProd (fun i => (A i).map (starRingEnd ℂ))
  | 0, _ => by ext i j; simp [finProd_zero, Matrix.one_apply]
  | m + 1, A => by
    rw [finProd_succ, finProd_succ, ← map_star_finProd_local]
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma finProd_eq_list_prod_local {α : Type*} [Monoid α] :
    ∀ {m : ℕ} (f : Fin m → α), finProd f = ((List.finRange m).map f).prod
  | 0, _ => by simp [finProd_zero]
  | m + 1, f => by
    rw [finProd_succ, finProd_eq_list_prod_local, List.finRange_succ, List.map_cons, List.prod_cons,
      List.map_map]; rfl

lemma finProd_eq_wordMatProd {α : Type*} [Monoid α] {m : ℕ} (f : Fin m → α) :
    finProd f = LoopExpansion.wordMatProd f :=
  finProd_eq_list_prod_local f

private lemma finProd_split_mul {α : Type*} [Monoid α] {n s : ℕ} (f : Fin (n * s) → α) :
    finProd f = finProd (fun j : Fin n => finProd (fun ℓ : Fin s =>
      f ⟨j.val * s + ℓ.val, by
        have hj := j.isLt; have hℓ := ℓ.isLt
        have h1 : (j.val + 1) * s ≤ n * s := Nat.mul_le_mul_right s hj
        rw [add_mul, one_mul] at h1; omega⟩)) := by
  induction n with
  | zero =>
      rw [finProd_eq_list_prod_local, finProd_zero]
      have hnil : (List.finRange (0 * s)).map f = [] := List.eq_nil_of_length_eq_zero (by simp)
      rw [hnil, List.prod_nil]
  | succ n ih =>
    -- Use `List.finRange` directly so `a + b` vs `(n + 1) * s` matches cleanly!
    have hlist : (List.finRange ((n + 1) * s)).map f =
        ((List.finRange s).map fun ℓ : Fin s => f ⟨ℓ.val, by have := ℓ.isLt; nlinarith⟩) ++
        ((List.finRange (n * s)).map fun k : Fin (n * s) => f ⟨s + k.val, by have := k.isLt; nlinarith⟩) := by
      apply List.ext_getElem
      · simp [add_mul, one_mul]; omega
      · intro i hi1 hi2
        simp only [List.length_map, List.length_finRange] at hi1
        by_cases his : i < s
        · rw [List.getElem_append_left (by simp; omega)]
          simp [List.getElem_finRange]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
          exact congrArg f (Fin.ext (by dsimp; omega))
    rw [finProd_eq_list_prod_local, hlist, List.prod_append, ← finProd_eq_list_prod_local,
      ← finProd_eq_list_prod_local, ih, finProd_succ]
    refine congrArg₂ (· * ·) (finProd_congr fun ℓ => by simp) ?_
    refine finProd_congr fun j => finProd_congr fun ℓ => congrArg f (Fin.ext (by dsimp; ring))

/-- Slice-index decomposition `HistIdx (n * s) ≃ (Fin n → HistIdx s)`. -/
def sliceHist {n s : ℕ} (j : Fin n) (h : HistIdx (n * s)) : HistIdx s :=
  fun ℓ => h ⟨j.val * s + ℓ.val, by
    have hj := j.isLt; have hℓ := ℓ.isLt
    have h1 : (j.val + 1) * s ≤ n * s := Nat.mul_le_mul_right s hj
    rw [add_mul, one_mul] at h1; omega⟩

/-- Join `n` slices of length `s` into a single `n * s`-step history (`hs_pos : 0 < s`). -/
def joinSliceHist {n s : ℕ} (hs : 0 < s) (g : Fin n → HistIdx s) : HistIdx (n * s) :=
  fun k => g ⟨k.val / s, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm n s))⟩
    ⟨k.val % s, Nat.mod_lt _ hs⟩

def histSliceEquiv (n s : ℕ) (hs : 0 < s) : HistIdx (n * s) ≃ (Fin n → HistIdx s) where
  toFun := fun h j => sliceHist j h
  invFun := joinSliceHist hs
  left_inv := fun h => by
    funext k; dsimp only [sliceHist, joinSliceHist]
    congr 1; apply Fin.ext; dsimp only
    have := Nat.div_add_mod k.val s; rw [mul_comm] at this; omega
  right_inv := fun g => by
    funext j ℓ; dsimp only [sliceHist, joinSliceHist]
    have hdiv : (j.val * s + ℓ.val) / s = j.val := by
      rw [add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt ℓ.isLt, zero_add]
    have hmod : (j.val * s + ℓ.val) % s = ℓ.val := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ℓ.isLt]
    exact congrArg₂ g (Fin.ext hdiv) (Fin.ext hmod)

/-- A finite-dimensional piece with two contact-switched Hamiltonians `H false, H true`,
    `p` exposed spin-vector tips, and a common anti-unitary time-reversal symmetry `Θ = U ∘ conj`. -/
structure MultiSlicePiece (ι : Type*) [Fintype ι] [DecidableEq ι] (p : ℕ) where
  H : Bool → Matrix ι ι ℂ
  hH : ∀ b : Bool, (H b).IsHermitian
  tip : Fin p → Fin 3 → Matrix ι ι ℂ
  htip : ∀ r α, (tip r α).IsHermitian
  U : Matrix ι ι ℂ
  hU1 : U * Uᴴ = 1
  hU2 : Uᴴ * U = 1
  hUH : ∀ b : Bool, U * (H b).map (starRingEnd ℂ) * Uᴴ = H b
  hUtip : ∀ r α, U * (tip r α).map (starRingEnd ℂ) * Uᴴ = -(tip r α)

/-- Restrict a `MultiSlicePiece` to a single contact setting `b : Bool`. -/
def MultiSlicePiece.slice {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : MultiSlicePiece ι p) (b : Bool) : TimeRevPiece ι p where
  H := A.H b
  hH := A.hH b
  tip := A.tip
  htip := A.htip
  U := A.U
  hU1 := A.hU1
  hU2 := A.hU2
  hUH := A.hUH b
  hUtip := A.hUtip

/-- Multi-slice imaginary-time Trotter propagator for contact schedule `u : Fin n → Bool`,
    using `s` steps per slice (duration `τ` per slice, total `n * s` steps). -/
def multiPieceProp {ι : Type*} [Fintype ι] [DecidableEq ι] {p n : ℕ}
    (A : MultiSlicePiece ι p) (u : Fin n → Bool) (s : ℕ) (τ : ℝ)
    (h : Fin p → HistIdx (n * s)) : Matrix ι ι ℂ :=
  finProd (fun j : Fin n => pieceProp (A.slice (u j)) s τ (fun r => sliceHist j (h r)))

/-- Multi-slice history vector `Γ_u^{(s)}(h) = Tr(X · multiPieceProp A u s τ h)`. -/
def multiPieceVec {ι : Type*} [Fintype ι] [DecidableEq ι] {p n : ℕ}
    (A : MultiSlicePiece ι p) (X : Matrix ι ι ℂ) (u : Fin n → Bool) (s : ℕ) (τ : ℝ) :
    (Fin p → HistIdx (n * s)) → ℂ :=
  fun h => (X * multiPieceProp A u s τ h).trace

/-- Asymmetric doubled Hamiltonian `H_A(b₁) ⊗ 1 + 1 ⊗ H_A(b₂) + ∑_{r,β} tip_r^β ⊗ tip_r^β`. -/
def doubledHam2 {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : MultiSlicePiece ι p) (b₁ b₂ : Bool) : Matrix (ι × ι) (ι × ι) ℂ :=
  kronSum (A.H b₁) (A.H b₂) + ∑ r : Fin p, ∑ β : Fin 3, A.tip r β ⊗ₖ A.tip r β

lemma doubledHam2_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (A : MultiSlicePiece ι p) (b₁ b₂ : Bool) :
    (doubledHam2 A b₁ b₂).IsHermitian := by
  unfold doubledHam2
  refine Matrix.IsHermitian.add (kronSum_isHermitian (A.hH b₁) (A.hH b₂)) ?_
  rw [Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Matrix.conjTranspose_kronecker, (A.htip r β).eq]

lemma star_multiPieceVec {ι : Type*} [Fintype ι] [DecidableEq ι] {p n : ℕ}
    (A : MultiSlicePiece ι p) (X : Matrix ι ι ℂ) (u : Fin n → Bool) (s : ℕ) (τ : ℝ)
    (h : Fin p → HistIdx (n * s)) :
    star (multiPieceVec A X u s τ h) =
      ((A.U * X.map (starRingEnd ℂ) * A.Uᴴ) * multiPieceProp A u s τ h).trace := by
  unfold multiPieceVec
  have htr_star : star (X * multiPieceProp A u s τ h).trace =
      ((X * multiPieceProp A u s τ h).map (starRingEnd ℂ)).trace := by
    simp [Matrix.trace, Matrix.diag]
  have hmap_mul : (X * multiPieceProp A u s τ h).map (starRingEnd ℂ) =
      X.map (starRingEnd ℂ) * (multiPieceProp A u s τ h).map (starRingEnd ℂ) := by
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hconj_prop : A.U * (multiPieceProp A u s τ h).map (starRingEnd ℂ) * A.Uᴴ =
      multiPieceProp A u s τ h := by
    unfold multiPieceProp
    rw [map_star_finProd_local, finProd_conj_local A.U A.Uᴴ A.hU1 A.hU2]
    exact finProd_congr fun j => timeRev_conj_pieceProp (A.slice (u j)) s τ (fun r => sliceHist j (h r))
  rw [htr_star, hmap_mul]
  calc (X.map (starRingEnd ℂ) * (multiPieceProp A u s τ h).map (starRingEnd ℂ)).trace
      = (A.Uᴴ * A.U * X.map (starRingEnd ℂ) * (A.Uᴴ * A.U) *
          (multiPieceProp A u s τ h).map (starRingEnd ℂ)).trace := by rw [A.hU2]; simp
    _ = ((A.U * X.map (starRingEnd ℂ) * A.Uᴴ) *
          (A.U * (multiPieceProp A u s τ h).map (starRingEnd ℂ) * A.Uᴴ)).trace := by
          have hcyc := Matrix.trace_mul_comm A.Uᴴ
            (A.U * X.map (starRingEnd ℂ) * A.Uᴴ * A.U * (multiPieceProp A u s τ h).map (starRingEnd ℂ))
          simpa [Matrix.mul_assoc] using hcyc
    _ = ((A.U * X.map (starRingEnd ℂ) * A.Uᴴ) * multiPieceProp A u s τ h).trace := by rw [hconj_prop]

/-- Raw tip expansion operator `1` at `0`, `i √τ tip_r^β` at `β + 1`, independent of any `U`. -/
def tipAOpRaw {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    (tip : Fin p → Fin 3 → Matrix ι ι ℂ) (τ : ℝ) (r : Fin p) : Fin 4 → Matrix ι ι ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • tip r 0
  | ⟨2, _⟩ => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • tip r 1
  | ⟨3, _⟩ => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • tip r 2

/-- Raw single-slice Trotter propagator `∏_ℓ [e^{-(t/s) H} ∏_r tipAOpRaw tip (t/s) r (h r ℓ)]`. -/
def rawProp {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (tip : Fin p → Fin 3 → Matrix ι ι ℂ) (s : ℕ) (t : ℝ) (h : Fin p → HistIdx s) : Matrix ι ι ℂ :=
  let τ := t / (s : ℝ)
  finProd (fun ℓ : Fin s => hermExp hH τ * finProd (fun r : Fin p => tipAOpRaw tip τ r (h r ℓ)))

private lemma sum_tipAOpRaw_kron {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {p : ℕ}
    (tip₁ : Fin p → Fin 3 → Matrix ι₁ ι₁ ℂ) (tip₂ : Fin p → Fin 3 → Matrix ι₂ ι₂ ℂ)
    {τ : ℝ} (hτ : 0 ≤ τ) (r : Fin p) :
    ∑ a : Fin 4, tipAOpRaw tip₁ τ r a ⊗ₖ tipAOpRaw tip₂ τ r a =
      (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) -
        ((τ : ℝ) : ℂ) • (∑ β : Fin 3, tip₁ r β ⊗ₖ tip₂ r β) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_three]
  dsimp only [tipAOpRaw]
  have hcoeff : (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) * (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) = -((τ : ℝ) : ℂ) := by
    have hsq : ((Real.sqrt τ : ℝ) : ℂ) * ((Real.sqrt τ : ℝ) : ℂ) = ((τ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hτ]
    calc (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) * (Complex.I * ((Real.sqrt τ : ℝ) : ℂ))
        = (Complex.I * Complex.I) * (((Real.sqrt τ : ℝ) : ℂ) * ((Real.sqrt τ : ℝ) : ℂ)) := by ring
      _ = -((τ : ℝ) : ℂ) := by rw [Complex.I_mul_I, hsq]; ring
  rw [Matrix.one_kronecker_one, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, hcoeff,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, hcoeff,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, hcoeff]
  simp only [neg_smul, smul_add]; abel

private lemma sum_rawProp_kron {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {p : ℕ}
    {H₁ : Matrix ι₁ ι₁ ℂ} (hH₁ : H₁.IsHermitian) (tip₁ : Fin p → Fin 3 → Matrix ι₁ ι₁ ℂ)
    {H₂ : Matrix ι₂ ι₂ ℂ} (hH₂ : H₂.IsHermitian) (tip₂ : Fin p → Fin 3 → Matrix ι₂ ι₂ ℂ)
    (s : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let Bs : List (Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) :=
      (List.finRange p).map (fun r => ∑ β : Fin 3, tip₁ r β ⊗ₖ tip₂ r β)
    ∑ h : Fin p → HistIdx s, rawProp hH₁ tip₁ s t h ⊗ₖ rawProp hH₂ tip₂ s t h =
      (hermExp (kronSum_isHermitian hH₁ hH₂) (t / (s : ℝ)) *
        (Bs.map fun B => (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) - ((t / (s : ℝ) : ℝ) : ℂ) • B).prod) ^ s := by
  intro Bs
  set τ := t / (s : ℝ)
  have hτ : 0 ≤ τ := div_nonneg ht (Nat.cast_nonneg s)
  have hkron : ∀ h : Fin p → HistIdx s,
      rawProp hH₁ tip₁ s t h ⊗ₖ rawProp hH₂ tip₂ s t h =
      finProd (fun ℓ : Fin s =>
        hermExp (kronSum_isHermitian hH₁ hH₂) τ *
          finProd (fun r : Fin p => tipAOpRaw tip₁ τ r (h r ℓ) ⊗ₖ tipAOpRaw tip₂ τ r (h r ℓ))) := fun h => by
    unfold rawProp
    rw [← kron_finProd_local]
    refine finProd_congr fun ℓ => ?_
    rw [Matrix.mul_kronecker_mul, ← hermExp_kronSum hH₁ hH₂ τ, ← kron_finProd_local]
  simp_rw [hkron]
  let e : (Fin p → Fin s → Fin 4) ≃ (Fin s → Fin p → Fin 4) := Equiv.piComm _
  rw [← e.symm.sum_comp]
  have hflip : ∀ v : Fin s → Fin p → Fin 4,
      (finProd fun ℓ : Fin s =>
        hermExp (kronSum_isHermitian hH₁ hH₂) τ *
          finProd (fun r : Fin p => tipAOpRaw tip₁ τ r (e.symm v r ℓ) ⊗ₖ tipAOpRaw tip₂ τ r (e.symm v r ℓ))) =
      finProd fun ℓ : Fin s =>
        hermExp (kronSum_isHermitian hH₁ hH₂) τ *
          finProd (fun r : Fin p => tipAOpRaw tip₁ τ r (v ℓ r) ⊗ₖ tipAOpRaw tip₂ τ r (v ℓ r)) := fun v =>
    finProd_congr fun ℓ => congrArg _ (finProd_congr fun r => by simp [e])
  simp_rw [hflip]
  rw [sum_finProd (F := fun (_ : Fin s) (a : Fin p → Fin 4) =>
    hermExp (kronSum_isHermitian hH₁ hH₂) τ *
      finProd (fun r : Fin p => tipAOpRaw tip₁ τ r (a r) ⊗ₖ tipAOpRaw tip₂ τ r (a r)))]
  have hstep : ∀ ℓ : Fin s,
      (∑ a : Fin p → Fin 4,
        hermExp (kronSum_isHermitian hH₁ hH₂) τ *
          finProd (fun r : Fin p => tipAOpRaw tip₁ τ r (a r) ⊗ₖ tipAOpRaw tip₂ τ r (a r))) =
      hermExp (kronSum_isHermitian hH₁ hH₂) τ *
        (Bs.map fun B => (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) - (τ : ℂ) • B).prod := fun _ => by
    rw [← Finset.mul_sum,
      sum_finProd (F := fun (r : Fin p) (α : Fin 4) => tipAOpRaw tip₁ τ r α ⊗ₖ tipAOpRaw tip₂ τ r α)]
    congr 1
    dsimp only [Bs]
    rw [List.map_map, ← finProd_eq_list_prod_local]
    exact finProd_congr fun r => sum_tipAOpRaw_kron tip₁ tip₂ hτ r
  rw [finProd_congr hstep, finProd_const]

/-- **Multi-Slice Doubled Inner-Product Limit (Section 5.3, Step 2)**:
    For any contact settings `u, v : Fin n → Bool` and slice duration `τ ≥ 0`,
    `star (multiPieceVec A X u s τ) ⬝ᵥ multiPieceVec A X v s τ` converges as `s → ∞` to
    `Tr((X_TR ⊗ X) * ∏_j exp(-τ H_double(u_j, v_j)))`! -/
theorem tendsto_multiPieceVec_inner {ι : Type*} [Fintype ι] [DecidableEq ι] {p n : ℕ}
    (A : MultiSlicePiece ι p) (X : Matrix ι ι ℂ) (u v : Fin n → Bool) {τ : ℝ} (hτ : 0 ≤ τ) :
    let X_TR := A.U * X.map (starRingEnd ℂ) * A.Uᴴ
    Tendsto (fun s : ℕ => star (multiPieceVec A X u s τ) ⬝ᵥ multiPieceVec A X v s τ) atTop
      (nhds (((X_TR ⊗ₖ X) * finProd (fun j : Fin n => hermExp (doubledHam2_isHermitian A (u j) (v j)) τ)).trace)) := by
  intro X_TR
  let Bs : List (Matrix (ι × ι) (ι × ι) ℂ) :=
    (List.finRange p).map (fun r => ∑ β : Fin 3, A.tip r β ⊗ₖ A.tip r β)
  have hsplit : ∀ b₁ b₂ : Bool, doubledHam2 A b₁ b₂ = kronSum (A.H b₁) (A.H b₂) + Bs.sum := fun b₁ b₂ => by
    unfold doubledHam2; dsimp only [Bs]; rw [list_map_finRange_sum]
  let sliceLim : ℕ → Fin n → Matrix (ι × ι) (ι × ι) ℂ := fun s j =>
    (hermExp (kronSum_isHermitian (A.hH (u j)) (A.hH (v j))) (τ / (s : ℝ)) *
      (Bs.map fun B => (1 : Matrix (ι × ι) (ι × ι) ℂ) - ((τ / (s : ℝ) : ℝ) : ℂ) • B).prod) ^ s
  have hslice_lim : ∀ j : Fin n,
      Tendsto (fun s => sliceLim s j) atTop (nhds (hermExp (doubledHam2_isHermitian A (u j) (v j)) τ)) :=
    fun j => tendsto_trotter_list_matrix (kronSum_isHermitian (A.hH (u j)) (A.hH (v j))) Bs
      (doubledHam2_isHermitian A (u j) (v j)) (hsplit (u j) (v j)) hτ
  have hprod_lim : Tendsto (fun s => finProd (sliceLim s)) atTop
      (nhds (finProd (fun j : Fin n => hermExp (doubledHam2_isHermitian A (u j) (v j)) τ))) :=
    tendsto_finProd_mat sliceLim _ hslice_lim
  have htr_lim : Tendsto (fun s => ((X_TR ⊗ₖ X) * finProd (sliceLim s)).trace) atTop
      (nhds (((X_TR ⊗ₖ X) * finProd (fun j : Fin n => hermExp (doubledHam2_isHermitian A (u j) (v j)) τ)).trace)) := by
    have hcont : Continuous (fun M : Matrix (ι × ι) (ι × ι) ℂ => ((X_TR ⊗ₖ X) * M).trace) := by
      unfold Matrix.trace Matrix.diag
      refine continuous_finset_sum_local _ _ fun x _ => ?_
      simp only [Matrix.mul_apply]
      exact continuous_finset_sum_local _ _ fun y _ =>
        continuous_const.mul ((continuous_apply x).comp (continuous_apply y))
    exact hcont.continuousAt.tendsto.comp hprod_lim
  refine htr_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs_pos : 0 < s := hs
  have hterm : ∀ h : Fin p → HistIdx (n * s),
      star (multiPieceVec A X u s τ h) * multiPieceVec A X v s τ h =
      ((X_TR ⊗ₖ X) * (multiPieceProp A u s τ h ⊗ₖ multiPieceProp A v s τ h)).trace := fun h => by
    rw [star_multiPieceVec, multiPieceVec, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
  symm
  calc star (multiPieceVec A X u s τ) ⬝ᵥ multiPieceVec A X v s τ
      = ∑ h : Fin p → HistIdx (n * s), ((X_TR ⊗ₖ X) * (multiPieceProp A u s τ h ⊗ₖ multiPieceProp A v s τ h)).trace := by
          simp only [dotProduct, Pi.star_apply]; exact Finset.sum_congr rfl fun h _ => hterm h
    _ = ((X_TR ⊗ₖ X) * ∑ h : Fin p → HistIdx (n * s), multiPieceProp A u s τ h ⊗ₖ multiPieceProp A v s τ h).trace := by
          rw [← Matrix.trace_sum, ← Finset.mul_sum]
    _ = ((X_TR ⊗ₖ X) * finProd (sliceLim s)).trace := by
          congr 2
          let e1 : (Fin p → HistIdx (n * s)) ≃ (Fin p → Fin n → HistIdx s) :=
            Equiv.piCongrRight fun _ => histSliceEquiv n s hs_pos
          let e : (Fin p → HistIdx (n * s)) ≃ (Fin n → Fin p → HistIdx s) := e1.trans (Equiv.piComm _)
          rw [← e.symm.sum_comp]
          have hrew : ∀ g : Fin n → Fin p → HistIdx s,
              multiPieceProp A u s τ (e.symm g) ⊗ₖ multiPieceProp A v s τ (e.symm g) =
              finProd (fun j : Fin n =>
                rawProp (A.hH (u j)) A.tip s τ (g j) ⊗ₖ rawProp (A.hH (v j)) A.tip s τ (g j)) := fun g => by
            unfold multiPieceProp
            rw [← kron_finProd_local]
            refine finProd_congr fun j => ?_
            have hslice_eq : (fun r : Fin p => sliceHist j (e.symm g r)) = g j := by
              funext r
              have := (histSliceEquiv n s hs_pos).apply_symm_apply (fun j' => g j' r)
              exact congrFun this j
            rw [hslice_eq]; rfl
          simp_rw [hrew]
          rw [sum_finProd (F := fun (j : Fin n) (h_j : Fin p → HistIdx s) =>
            rawProp (A.hH (u j)) A.tip s τ h_j ⊗ₖ rawProp (A.hH (v j)) A.tip s τ h_j)]
          exact finProd_congr fun j => sum_rawProp_kron (A.hH (u j)) A.tip (A.hH (v j)) A.tip s hτ

/-- **Multi-Slice 1-Copy Contraction Limit**:
    Contracting a `MultiSlicePiece A` (switched by `u : Fin n → Bool`) against a fixed-Hamiltonian
    remaining piece `(H_B, tip_B)` across `p` cut bonds at `n * s` total Trotter steps converges as
    `s → ∞` to `Tr((X_A ⊗ X_B) * ∏_j exp(-τ H_joined(u_j)))`! -/
theorem tendsto_multiSlice_contract {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {p n : ℕ} (hn : 0 < n)
    (A : MultiSlicePiece ι₁ p)
    {H_B : Matrix ι₂ ι₂ ℂ} (hH_B : H_B.IsHermitian)
    (tip_B : Fin p → Fin 3 → Matrix ι₂ ι₂ ℂ) (htip_B : ∀ r α, (tip_B r α).IsHermitian)
    (X_A : Matrix ι₁ ι₁ ℂ) (X_B : Matrix ι₂ ι₂ ℂ)
    (u : Fin n → Bool) {τ : ℝ} (hτ : 0 ≤ τ) :
    let H_join : Bool → Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ := fun b =>
      kronSum (A.H b) H_B + ∑ r : Fin p, ∑ β : Fin 3, A.tip r β ⊗ₖ tip_B r β
    have hH_join : ∀ b : Bool, (H_join b).IsHermitian := fun b => by
      dsimp only [H_join]
      refine Matrix.IsHermitian.add (kronSum_isHermitian (A.hH b) hH_B) ?_
      rw [Matrix.IsHermitian, conjTranspose_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [conjTranspose_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Matrix.conjTranspose_kronecker, (A.htip r β).eq, (htip_B r β).eq]
    Tendsto (fun s : ℕ =>
        ∑ h : Fin p → HistIdx (n * s),
          multiPieceVec A X_A u s τ h * (X_B * rawProp hH_B tip_B (n * s) ((n : ℝ) * τ) h).trace)
      atTop
      (nhds (((X_A ⊗ₖ X_B) * finProd (fun j : Fin n => hermExp (hH_join (u j)) τ)).trace)) := by
  intro H_join hH_join
  let Bs : List (Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) :=
    (List.finRange p).map (fun r => ∑ β : Fin 3, A.tip r β ⊗ₖ tip_B r β)
  have hsplit : ∀ b : Bool, H_join b = kronSum (A.H b) H_B + Bs.sum := fun b => by
    dsimp only [H_join, Bs]; rw [list_map_finRange_sum]
  let sliceLim : ℕ → Fin n → Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ := fun s j =>
    (hermExp (kronSum_isHermitian (A.hH (u j)) hH_B) (τ / (s : ℝ)) *
      (Bs.map fun B => (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) - ((τ / (s : ℝ) : ℝ) : ℂ) • B).prod) ^ s
  have hslice_lim : ∀ j : Fin n,
      Tendsto (fun s => sliceLim s j) atTop (nhds (hermExp (hH_join (u j)) τ)) :=
    fun j => tendsto_trotter_list_matrix (kronSum_isHermitian (A.hH (u j)) hH_B) Bs
      (hH_join (u j)) (hsplit (u j)) hτ
  have hprod_lim : Tendsto (fun s => finProd (sliceLim s)) atTop
      (nhds (finProd (fun j : Fin n => hermExp (hH_join (u j)) τ))) :=
    tendsto_finProd_mat sliceLim _ hslice_lim
  have htr_lim : Tendsto (fun s => ((X_A ⊗ₖ X_B) * finProd (sliceLim s)).trace) atTop
      (nhds (((X_A ⊗ₖ X_B) * finProd (fun j : Fin n => hermExp (hH_join (u j)) τ)).trace)) := by
    have hcont : Continuous (fun M : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ => ((X_A ⊗ₖ X_B) * M).trace) := by
      unfold Matrix.trace Matrix.diag
      refine continuous_finset_sum_local _ _ fun x _ => ?_
      simp only [Matrix.mul_apply]
      exact continuous_finset_sum_local _ _ fun y _ =>
        continuous_const.mul ((continuous_apply x).comp (continuous_apply y))
    exact hcont.continuousAt.tendsto.comp hprod_lim
  refine htr_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs_pos : 0 < s := hs
  have hdiv_eq : ((n : ℝ) * τ) / ((n * s : ℕ) : ℝ) = τ / (s : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast; field_simp [hn_ne]
  have hB_split : ∀ h : Fin p → HistIdx (n * s),
      rawProp hH_B tip_B (n * s) ((n : ℝ) * τ) h =
      finProd (fun j : Fin n => rawProp hH_B tip_B s τ (fun r => sliceHist j (h r))) := fun h => by
    unfold rawProp
    rw [hdiv_eq, finProd_split_mul]
    rfl
  have hterm : ∀ h : Fin p → HistIdx (n * s),
      multiPieceVec A X_A u s τ h * (X_B * rawProp hH_B tip_B (n * s) ((n : ℝ) * τ) h).trace =
      ((X_A ⊗ₖ X_B) * (multiPieceProp A u s τ h ⊗ₖ rawProp hH_B tip_B (n * s) ((n : ℝ) * τ) h)).trace := fun h => by
    unfold multiPieceVec
    rw [← Matrix.mul_kronecker_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
  symm
  calc ∑ h : Fin p → HistIdx (n * s),
          multiPieceVec A X_A u s τ h * (X_B * rawProp hH_B tip_B (n * s) ((n : ℝ) * τ) h).trace
      = ((X_A ⊗ₖ X_B) * ∑ h : Fin p → HistIdx (n * s),
          multiPieceProp A u s τ h ⊗ₖ rawProp hH_B tip_B (n * s) ((n : ℝ) * τ) h).trace := by
          simp_rw [hterm]; rw [← Matrix.trace_sum, ← Finset.mul_sum]
    _ = ((X_A ⊗ₖ X_B) * finProd (sliceLim s)).trace := by
          congr 2
          let e1 : (Fin p → HistIdx (n * s)) ≃ (Fin p → Fin n → HistIdx s) :=
            Equiv.piCongrRight fun _ => histSliceEquiv n s hs_pos
          let e : (Fin p → HistIdx (n * s)) ≃ (Fin n → Fin p → HistIdx s) := e1.trans (Equiv.piComm _)
          rw [← e.symm.sum_comp]
          have hrew : ∀ g : Fin n → Fin p → HistIdx s,
              multiPieceProp A u s τ (e.symm g) ⊗ₖ rawProp hH_B tip_B (n * s) ((n : ℝ) * τ) (e.symm g) =
              finProd (fun j : Fin n =>
                rawProp (A.hH (u j)) A.tip s τ (g j) ⊗ₖ rawProp hH_B tip_B s τ (g j)) := fun g => by
            rw [hB_split]
            unfold multiPieceProp
            rw [← kron_finProd_local]
            refine finProd_congr fun j => ?_
            have hslice_eq : (fun r : Fin p => sliceHist j (e.symm g r)) = g j := by
              funext r
              have := (histSliceEquiv n s hs_pos).apply_symm_apply (fun j' => g j' r)
              exact congrFun this j
            rw [hslice_eq]; rfl
          simp_rw [hrew]
          rw [sum_finProd (F := fun (j : Fin n) (h_j : Fin p → HistIdx s) =>
            rawProp (A.hH (u j)) A.tip s τ h_j ⊗ₖ rawProp hH_B tip_B s τ h_j)]
          exact finProd_congr fun j => sum_rawProp_kron (A.hH (u j)) A.tip hH_B tip_B s hτ

/-- `z`-axis half-turn sign on a history equals `StarJoining.paritySign`. -/
lemma histHalfTurnSign_two_eq_paritySign (s : ℕ) (h : HistIdx s) :
    TransferParity.histHalfTurnSign s 2 h = StarJoining.paritySign s h := by
  rw [TransferParity.histHalfTurnSign_eq_prod]
  unfold StarJoining.paritySign
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  generalize h ℓ = a
  fin_cases a <;> rfl

/-- **Axis Half-Turn Covariance for `multiPieceVec`**:
    If unitary `R` fixes both `A.H false` and `A.H true`, transforms every `A.tip r β` by
    `axisHalfTurnLabelSign α (β + 1)`, and transforms `X` by `ε ∈ ℝ`, then
    `(∏ r, histHalfTurnSign (n * s) α (h r)) * multiPieceVec A X u s τ h = ε * multiPieceVec A X u s τ h`! -/
theorem multiPieceVec_halfTurn {ι : Type*} [Fintype ι] [DecidableEq ι] {p n : ℕ}
    (A : MultiSlicePiece ι p) (X R : Matrix ι ι ℂ) (α : Fin 3) (ε : ℝ)
    (hR1 : R * Rᴴ = 1) (hR2 : Rᴴ * R = 1)
    (hRH : ∀ b : Bool, R * A.H b * Rᴴ = A.H b)
    (hRtip : ∀ r (β : Fin 3), R * A.tip r β * Rᴴ =
      ((TransferParity.axisHalfTurnLabelSign α ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) • A.tip r β)
    (hRX : R * X * Rᴴ = (ε : ℂ) • X)
    (u : Fin n → Bool) (s : ℕ) (τ : ℝ) (h : Fin p → HistIdx (n * s)) :
    (∏ r : Fin p, ((TransferParity.histHalfTurnSign (n * s) α (h r) : ℝ) : ℂ)) * multiPieceVec A X u s τ h =
      (ε : ℂ) * multiPieceVec A X u s τ h := by
  have hRE : ∀ (b : Bool) (t : ℝ), R * hermExp (A.slice b).hH t * Rᴴ = hermExp (A.slice b).hH t := fun b t => by
    have hcomm : R * (A.slice b).H = (A.slice b).H * R := by
      calc R * (A.slice b).H = R * (A.slice b).H * (Rᴴ * R) := by rw [hR2, Matrix.mul_one]
        _ = (R * (A.slice b).H * Rᴴ) * R := by rw [← Matrix.mul_assoc]
        _ = (A.slice b).H * R := by exact congrArg (· * R) (hRH b)
    have hc : R * hermExp (A.slice b).hH t = hermExp (A.slice b).hH t * R := by
      unfold hermExp; exact hermFunGen_commute (A.slice b).hH _ hcomm
    rw [hc, Matrix.mul_assoc, hR1, Matrix.mul_one]
  have hRtipA : ∀ (b : Bool) (t : ℝ) (r : Fin p) (a : Fin 4),
      R * tipAOp (A.slice b) t r a * Rᴴ =
      ((TransferParity.axisHalfTurnLabelSign α a : ℝ) : ℂ) • tipAOp (A.slice b) t r a := fun b t r a => by
    fin_cases a
    · simp [tipAOp, TransferParity.axisHalfTurnLabelSign, hR1]
    · simp only [tipAOp, Matrix.mul_smul, Matrix.smul_mul, MultiSlicePiece.slice, hRtip]; rw [smul_comm]; rfl
    · simp only [tipAOp, Matrix.mul_smul, Matrix.smul_mul, MultiSlicePiece.slice, hRtip]; rw [smul_comm]; rfl
    · simp only [tipAOp, Matrix.mul_smul, Matrix.smul_mul, MultiSlicePiece.slice, hRtip]; rw [smul_comm]; rfl
  have hfinProd_smul : ∀ {m : ℕ} (c : Fin m → ℂ) (M : Fin m → Matrix ι ι ℂ),
      finProd (fun i => c i • M i) = (∏ i : Fin m, c i) • finProd M := by
    intro m c M; induction m with
    | zero => simp [finProd_zero]
    | succ m ih =>
      rw [finProd_succ, finProd_succ, Fin.prod_univ_succ, ih (fun i => c i.succ) (fun i => M i.succ),
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hRslice : ∀ (j : Fin n),
      R * pieceProp (A.slice (u j)) s τ (fun r => sliceHist j (h r)) * Rᴴ =
      (∏ r : Fin p, ((TransferParity.histHalfTurnSign s α (sliceHist j (h r)) : ℝ) : ℂ)) •
        pieceProp (A.slice (u j)) s τ (fun r => sliceHist j (h r)) := fun j => by
    unfold pieceProp
    rw [finProd_conj_local R Rᴴ hR1 hR2]
    have hstep : ∀ ℓ : Fin s,
        R * (hermExp (A.slice (u j)).hH (τ / (s : ℝ)) *
          finProd (fun r : Fin p => tipAOp (A.slice (u j)) (τ / (s : ℝ)) r (sliceHist j (h r) ℓ))) * Rᴴ =
        (∏ r : Fin p, ((TransferParity.axisHalfTurnLabelSign α (sliceHist j (h r) ℓ) : ℝ) : ℂ)) •
          (hermExp (A.slice (u j)).hH (τ / (s : ℝ)) *
            finProd (fun r : Fin p => tipAOp (A.slice (u j)) (τ / (s : ℝ)) r (sliceHist j (h r) ℓ))) := fun ℓ => by
      have hsplit : R * (hermExp (A.slice (u j)).hH (τ / (s : ℝ)) *
            finProd (fun r : Fin p => tipAOp (A.slice (u j)) (τ / (s : ℝ)) r (sliceHist j (h r) ℓ))) * Rᴴ =
          (R * hermExp (A.slice (u j)).hH (τ / (s : ℝ)) * Rᴴ) *
            (R * finProd (fun r : Fin p => tipAOp (A.slice (u j)) (τ / (s : ℝ)) r (sliceHist j (h r) ℓ)) * Rᴴ) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Rᴴ R, hR2, Matrix.one_mul]
      rw [hsplit, hRE (u j), finProd_conj_local R Rᴴ hR1 hR2]
      simp_rw [hRtipA, hfinProd_smul, Matrix.mul_smul]
    simp_rw [hstep, hfinProd_smul]
    congr 1; rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [TransferParity.histHalfTurnSign_eq_prod, Complex.ofReal_prod]
  have hprod_slices : ∀ r : Fin p,
      (∏ j : Fin n, ((TransferParity.histHalfTurnSign s α (sliceHist j (h r)) : ℝ) : ℂ)) =
        ((TransferParity.histHalfTurnSign (n * s) α (h r) : ℝ) : ℂ) := fun r => by
    simp_rw [TransferParity.histHalfTurnSign_eq_prod, ← Complex.ofReal_prod]
    congr 1
    by_cases hs0 : s = 0
    · subst hs0; simp
    · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
      let e : Fin (n * s) ≃ Fin n × Fin s :=
        { toFun := fun k => (⟨k.val / s, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm n s))⟩,
                             ⟨k.val % s, Nat.mod_lt _ hs_pos⟩)
          invFun := fun p => ⟨p.1.val * s + p.2.val, by
            have h1 : (p.1.val + 1) * s ≤ n * s := Nat.mul_le_mul_right s p.1.isLt
            rw [add_mul, one_mul] at h1; have := p.2.isLt; omega⟩
          left_inv := fun k => Fin.ext (by dsimp; have := Nat.div_add_mod k.val s; rw [mul_comm] at this; omega)
          right_inv := fun ⟨j, ℓ⟩ => Prod.ext
            (Fin.ext (by dsimp; rw [add_comm, Nat.add_mul_div_right _ _ hs_pos, Nat.div_eq_of_lt ℓ.isLt, zero_add]))
            (Fin.ext (by dsimp; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ℓ.isLt])) }
      rw [← Fintype.prod_prod_type']
      exact e.symm.prod_comp (fun ℓ => TransferParity.axisHalfTurnLabelSign α (h r ℓ))
  have hRprop : R * multiPieceProp A u s τ h * Rᴴ =
      (∏ r : Fin p, ((TransferParity.histHalfTurnSign (n * s) α (h r) : ℝ) : ℂ)) •
        multiPieceProp A u s τ h := by
    unfold multiPieceProp
    rw [finProd_conj_local R Rᴴ hR1 hR2]
    simp_rw [hRslice, hfinProd_smul]
    congr 1; rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun r _ => hprod_slices r
  have htr : ((R * X * Rᴴ) * (R * multiPieceProp A u s τ h * Rᴴ)).trace =
      (X * multiPieceProp A u s τ h).trace := by
    calc ((R * X * Rᴴ) * (R * multiPieceProp A u s τ h * Rᴴ)).trace
        = (R * (X * multiPieceProp A u s τ h) * Rᴴ).trace := by
            congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Rᴴ R, hR2, Matrix.one_mul]
      _ = (Rᴴ * R * (X * multiPieceProp A u s τ h)).trace := by
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = (X * multiPieceProp A u s τ h).trace := by rw [hR2, Matrix.one_mul]
  rw [hRX, hRprop, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul] at htr
  have hsq : (∏ r : Fin p, ((TransferParity.histHalfTurnSign (n * s) α (h r) : ℝ) : ℂ)) *
      (∏ r : Fin p, ((TransferParity.histHalfTurnSign (n * s) α (h r) : ℝ) : ℂ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun r _ => ?_
    rw [← Complex.ofReal_mul]
    have h1 : TransferParity.histHalfTurnSign (n * s) α (h r) * TransferParity.histHalfTurnSign (n * s) α (h r) = 1 := by
      rw [TransferParity.histHalfTurnSign_eq_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun ℓ _ => ?_
      generalize h r ℓ = a; fin_cases α <;> fin_cases a <;> norm_num [TransferParity.axisHalfTurnLabelSign]
    rw [h1, Complex.ofReal_one]
  unfold multiPieceVec
  calc (∏ r : Fin p, ((TransferParity.histHalfTurnSign (n * s) α (h r) : ℝ) : ℂ)) * (X * multiPieceProp A u s τ h).trace
      = (∏ r : Fin p, ((TransferParity.histHalfTurnSign (n * s) α (h r) : ℝ) : ℂ)) *
          ((ε : ℂ) * ((∏ r : Fin p, ((TransferParity.histHalfTurnSign (n * s) α (h r) : ℝ) : ℂ)) *
            (X * multiPieceProp A u s τ h).trace)) := by rw [htr]
    _ = (ε : ℂ) * (((∏ r : Fin p, ((TransferParity.histHalfTurnSign (n * s) α (h r) : ℝ) : ℂ)) *
          (∏ r : Fin p, ((TransferParity.histHalfTurnSign (n * s) α (h r) : ℝ) : ℂ))) *
          (X * multiPieceProp A u s τ h).trace) := by ring
    _ = (ε : ℂ) * (X * multiPieceProp A u s τ h).trace := by rw [hsq, one_mul]

end Part2LimitMove

/-! ## Section 3: Doubled Short-Star Block Approximation (`doubled_star_block_approx`) -/

section Part3DoubledStarBlock

open QMC.DiamondWires.StarPerron

local instance instDecidableEqStarIdx (c : StarJoining.CenterKind) (L : Fin c.deg → ℕ) :
    DecidableEq (StarJoining.StarIdx c L) :=
  inferInstanceAs (DecidableEq (c.CoreIdx × (StarJoining.StarNode c L → CellIdx)))

/-- If two Hermitian idempotents `P, Q` satisfy `P * Q = Q` and `P.trace = Q.trace`, then `P = Q`. -/
lemma herm_idem_eq_of_sub_trace_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : Matrix ι ι ℂ} (hPh : P.IsHermitian) (hQh : Q.IsHermitian)
    (hP2 : P * P = P) (hQ2 : Q * Q = Q) (hPQ : P * Q = Q) (htr : P.trace = Q.trace) :
    P = Q := by
  have hQP : Q * P = Q := by
    calc Q * P = Qᴴ * Pᴴ := by rw [hPh.eq, hQh.eq]
      _ = (P * Q)ᴴ := (Matrix.conjTranspose_mul P Q).symm
      _ = Qᴴ := by rw [hPQ]
      _ = Q := hQh.eq
  have hdiff_sq : (P - Q)ᴴ * (P - Q) = P - Q := by
    rw [conjTranspose_sub, hPh.eq, hQh.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hP2, hPQ, hQP, hQ2]
    abel
  have hhs0 : hsNormSq (P - Q) = 0 := by
    have htr_eq : hsNormSq (P - Q) = ((P - Q)ᴴ * (P - Q)).trace.re := by
      unfold hsNormSq
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
      ring
    rw [htr_eq, hdiff_sq, Matrix.trace_sub, htr, sub_self, Complex.zero_re]
  have hzero : P - Q = 0 := by
    ext i j
    have h1 : Complex.normSq ((P - Q) i j) ≤ hsNormSq (P - Q) := by
      unfold hsNormSq
      calc Complex.normSq ((P - Q) i j)
          ≤ ∑ j' : ι, Complex.normSq ((P - Q) i j') :=
            Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
        _ ≤ ∑ i' : ι, ∑ j' : ι, Complex.normSq ((P - Q) i' j') :=
            Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    have h2 : Complex.normSq ((P - Q) i j) = 0 := le_antisymm (h1.trans hhs0.le) (Complex.normSq_nonneg _)
    exact Complex.normSq_eq_zero.mp h2
  exact sub_eq_zero.mp hzero

/-- Spectral shift identity: `hermFunGen hA f = hermFunGen hH (fun x => f (x - c))` for `A = H - c • 1`. -/
lemma hermFunGen_sub_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c : ℝ)
    (hA : (H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian) (f : ℝ → ℝ) :
    hermFunGen hA f = hermFunGen hH (fun x => f (x - c)) := by
  set UH : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  set UA : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUH1 : UH * UHᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUH2 : UHᴴ * UH = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hUA1 : UA * UAᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUA2 : UAᴴ * UA = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  let DH : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((hH.eigenvalues i - c : ℝ) : ℂ))
  let DA : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))
  have hA_UH : H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) = UH * DH * UHᴴ := by
    have hH_eq : H = UH * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * UHᴴ := herm_spectral_decomp hH
    have h1_eq : ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) = UH * Matrix.diagonal (fun _ : ι => ((c : ℝ) : ℂ)) * UHᴴ := by
      have hd : Matrix.diagonal (fun _ : ι => ((c : ℝ) : ℂ)) = ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUH1]
    rw [hH_eq, h1_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; simp only [DH, Matrix.sub_apply, Matrix.diagonal_apply, Complex.ofReal_sub]
    split_ifs <;> simp
  set M : Matrix ι ι ℂ := UAᴴ * UH
  have hMD : M * DH = DA * M := by
    have hA_eq : H - ((c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) = UA * DA * UAᴴ := herm_spectral_decomp hA
    calc M * DH
        = UAᴴ * (UH * DH * UHᴴ) * UH := by
            calc M * DH = UAᴴ * UH * DH * (UHᴴ * UH) := by rw [hUH2, Matrix.mul_one]
              _ = _ := by simp [Matrix.mul_assoc]
      _ = UAᴴ * (H - ((c : ℝ) : ℂ) • 1) * UH := by rw [← hA_UH]
      _ = (UAᴴ * UA) * DA * (UAᴴ * UH) := by rw [hA_eq]; simp [Matrix.mul_assoc]
      _ = DA * M := by rw [hUA2, Matrix.one_mul]
  have hMf : M * Matrix.diagonal (fun i => ((f (hH.eigenvalues i - c) : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * M :=
    StarJoining.mul_diagonal_comp_of_intertwine M (fun i => hH.eigenvalues i - c) hA.eigenvalues hMD f
  change UA * Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * UAᴴ =
    UH * Matrix.diagonal (fun i => ((f (hH.eigenvalues i - c) : ℝ) : ℂ)) * UHᴴ
  calc UA * Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * UAᴴ
      = UA * Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * UAᴴ * (UH * UHᴴ) := by
          rw [hUH1, Matrix.mul_one]
    _ = UA * (Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ)) * M) * UHᴴ := by
          dsimp [M]; simp [Matrix.mul_assoc]
    _ = UA * (M * Matrix.diagonal (fun i => ((f (hH.eigenvalues i - c) : ℝ) : ℂ))) * UHᴴ := by rw [← hMf]
    _ = (UA * UAᴴ) * UH * Matrix.diagonal (fun i => ((f (hH.eigenvalues i - c) : ℝ) : ℂ)) * UHᴴ := by
          dsimp [M]; simp [Matrix.mul_assoc]
    _ = UH * Matrix.diagonal (fun i => ((f (hH.eigenvalues i - c) : ℝ) : ℂ)) * UHᴴ := by
          rw [hUA1, Matrix.one_mul]

private lemma shortStarPiece_hUH (c : StarJoining.CenterKind) (n : ℕ) (hn : 1 ≤ n) (u : Bool) :
    StarJoining.starTR c (fun _ => n) *
      (StarJoining.starHam c u (fun _ => n) (fun _ => hn)).map (starRingEnd ℂ) *
      (StarJoining.starTR c (fun _ => n))ᴴ =
      StarJoining.starHam c u (fun _ => n) (fun _ => hn) := by
  let L : Fin c.deg → ℕ := fun _ => n
  have hmap_kron : ∀ (A : Matrix c.CoreIdx c.CoreIdx ℂ)
      (B : Matrix (StarJoining.StarNode c L → CellIdx) (StarJoining.StarNode c L → CellIdx) ℂ),
      (A ⊗ₖ B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) ⊗ₖ B.map (starRingEnd ℂ) := fun A B => by
    ext ⟨_, _⟩ ⟨_, _⟩; simp
  have hmap_add : ∀ A B : Matrix (StarJoining.StarIdx c L) (StarJoining.StarIdx c L) ℂ,
      (A + B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) + B.map (starRingEnd ℂ) := fun A B => by
    ext _ _; simp
  have hmap_sum : ∀ {ι' : Type} [Fintype ι']
      (f : ι' → Matrix (StarJoining.StarIdx c L) (StarJoining.StarIdx c L) ℂ),
      (∑ i : ι', f i).map (starRingEnd ℂ) = ∑ i : ι', (f i).map (starRingEnd ℂ) := fun f => by
    ext _ _; simp [Matrix.sum_apply]
  have h1_c : (1 : Matrix c.CoreIdx c.CoreIdx ℂ).map (starRingEnd ℂ) = 1 := by
    ext i j; simp [Matrix.one_apply]
  have h1_n : (1 : Matrix (StarJoining.StarNode c L → CellIdx) (StarJoining.StarNode c L → CellIdx) ℂ).map (starRingEnd ℂ) = 1 := by
    ext i j; simp [Matrix.one_apply]
  have hconj_kron : ∀ (A : Matrix c.CoreIdx c.CoreIdx ℂ)
      (B : Matrix (StarJoining.StarNode c L → CellIdx) (StarJoining.StarNode c L → CellIdx) ℂ),
      StarJoining.starTR c L * (A ⊗ₖ B).map (starRingEnd ℂ) * (StarJoining.starTR c L)ᴴ =
        (c.coreTR * A.map (starRingEnd ℂ) * c.coreTRᴴ) ⊗ₖ
        (StarJoining.nodeTR (StarJoining.StarNode c L) * B.map (starRingEnd ℂ) *
          (StarJoining.nodeTR (StarJoining.StarNode c L))ᴴ) := fun A B => by
    unfold StarJoining.starTR
    rw [hmap_kron, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have hseg : ∀ r : Fin c.deg,
      StarJoining.nodeTR (StarJoining.StarNode c L) *
        (StarJoining.segChainHam L r).map (starRingEnd ℂ) *
        (StarJoining.nodeTR (StarJoining.StarNode c L))ᴴ =
      StarJoining.segChainHam L r := fun r => by
    have hma : ∀ A B : Matrix (StarJoining.StarNode c L → CellIdx) (StarJoining.StarNode c L → CellIdx) ℂ,
        (A + B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) + B.map (starRingEnd ℂ) := fun A B => by
      ext _ _; simp
    have hms : ∀ {ι' : Type} [Fintype ι']
        (f : ι' → Matrix (StarJoining.StarNode c L → CellIdx) (StarJoining.StarNode c L → CellIdx) ℂ),
        (∑ i : ι', f i).map (starRingEnd ℂ) = ∑ i : ι', (f i).map (starRingEnd ℂ) := fun f => by
      ext _ _; simp [Matrix.sum_apply]
    unfold StarJoining.segChainHam
    rw [hma, hms, hms, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.sum_mul]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => StarJoining.nodeTR_conj_cellHam _)
      (Finset.sum_congr rfl fun i _ => StarJoining.nodeTR_conj_nodeBond _ _ true false)
  have hsum_seg : StarJoining.nodeTR (StarJoining.StarNode c L) *
      (∑ r : Fin c.deg, StarJoining.segChainHam L r).map (starRingEnd ℂ) *
      (StarJoining.nodeTR (StarJoining.StarNode c L))ᴴ =
      ∑ r : Fin c.deg, StarJoining.segChainHam L r := by
    have hms : (∑ r : Fin c.deg, StarJoining.segChainHam L r).map (starRingEnd ℂ) =
        ∑ r : Fin c.deg, (StarJoining.segChainHam L r).map (starRingEnd ℂ) := by
      ext _ _; simp [Matrix.sum_apply]
    rw [hms, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun r _ => hseg r
  change StarJoining.starTR c L * (StarJoining.starHam c u L (fun _ => hn)).map (starRingEnd ℂ) *
      (StarJoining.starTR c L)ᴴ = StarJoining.starHam c u L (fun _ => hn)
  unfold StarJoining.starHam kronSum
  rw [hmap_add, hmap_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
  have hcore_part : StarJoining.starTR c L *
      (c.coreHam ⊗ₖ (1 : Matrix (StarJoining.StarNode c L → CellIdx) (StarJoining.StarNode c L → CellIdx) ℂ)).map (starRingEnd ℂ) *
      (StarJoining.starTR c L)ᴴ =
      c.coreHam ⊗ₖ (1 : Matrix (StarJoining.StarNode c L → CellIdx) (StarJoining.StarNode c L → CellIdx) ℂ) := by
    rw [hconj_kron, c.coreTR_conj_coreHam, h1_n, Matrix.mul_one, StarJoining.nodeTR_mul_conjTranspose]
  have harm_part : StarJoining.starTR c L *
      ((1 : Matrix c.CoreIdx c.CoreIdx ℂ) ⊗ₖ ∑ r : Fin c.deg, StarJoining.segChainHam L r).map (starRingEnd ℂ) *
      (StarJoining.starTR c L)ᴴ =
      (1 : Matrix c.CoreIdx c.CoreIdx ℂ) ⊗ₖ ∑ r : Fin c.deg, StarJoining.segChainHam L r := by
    rw [hconj_kron, h1_c, Matrix.mul_one, c.coreTR_unitary.1, hsum_seg]
  rw [hcore_part, harm_part]
  refine congrArg₂ (· + ·) rfl ?_
  cases u with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hz : (0 : Matrix (StarJoining.StarIdx c L) (StarJoining.StarIdx c L) ℂ).map (starRingEnd ℂ) = 0 := by
      ext _ _; simp
    rw [hz, Matrix.mul_zero, Matrix.zero_mul]
  | true =>
    simp only [↓reduceIte]
    rw [hmap_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hmap_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hconj_kron, c.coreTR_conj_coreTipOp r α]
    have hleft : StarJoining.nodeTR (StarJoining.StarNode c L) *
        (StarJoining.nodeOpAt (⟨r, ⟨0, show 0 < n by omega⟩⟩ : StarJoining.StarNode c L) (leftTipOp α)).map (starRingEnd ℂ) *
        (StarJoining.nodeTR (StarJoining.StarNode c L))ᴴ =
        -(StarJoining.nodeOpAt (⟨r, ⟨0, show 0 < n by omega⟩⟩ : StarJoining.StarNode c L) (leftTipOp α)) :=
      StarJoining.nodeTR_conj_sideTipOp _ false α
    rw [hleft]
    ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply]

private lemma shortStarPiece_hUtip (c : StarJoining.CenterKind) (n : ℕ) (hn : 1 ≤ n)
    (r : Fin c.deg) (α : Fin 3) :
    StarJoining.starTR c (fun _ => n) *
      ((1 : Matrix c.CoreIdx c.CoreIdx ℂ) ⊗ₖ
        StarJoining.nodeOpAt (⟨r, ⟨n - 1, show n - 1 < n by omega⟩⟩ : StarJoining.StarNode c (fun _ => n))
          (rightTipOp α)).map (starRingEnd ℂ) *
      (StarJoining.starTR c (fun _ => n))ᴴ =
    -((1 : Matrix c.CoreIdx c.CoreIdx ℂ) ⊗ₖ
        StarJoining.nodeOpAt (⟨r, ⟨n - 1, show n - 1 < n by omega⟩⟩ : StarJoining.StarNode c (fun _ => n))
          (rightTipOp α)) := by
  let L : Fin c.deg → ℕ := fun _ => n
  have hmap_kron : ∀ (A : Matrix c.CoreIdx c.CoreIdx ℂ)
      (B : Matrix (StarJoining.StarNode c L → CellIdx) (StarJoining.StarNode c L → CellIdx) ℂ),
      (A ⊗ₖ B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) ⊗ₖ B.map (starRingEnd ℂ) := fun A B => by
    ext ⟨_, _⟩ ⟨_, _⟩; simp
  have h1_c : (1 : Matrix c.CoreIdx c.CoreIdx ℂ).map (starRingEnd ℂ) = 1 := by
    ext i j; simp [Matrix.one_apply]
  change StarJoining.starTR c L * _ * (StarJoining.starTR c L)ᴴ = _
  unfold StarJoining.starTR
  rw [hmap_kron, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    h1_c, Matrix.mul_one, c.coreTR_unitary.1]
  have hright : StarJoining.nodeTR (StarJoining.StarNode c L) *
      (StarJoining.nodeOpAt (⟨r, ⟨n - 1, show n - 1 < n by omega⟩⟩ : StarJoining.StarNode c L) (rightTipOp α)).map (starRingEnd ℂ) *
      (StarJoining.nodeTR (StarJoining.StarNode c L))ᴴ =
      -(StarJoining.nodeOpAt (⟨r, ⟨n - 1, show n - 1 < n by omega⟩⟩ : StarJoining.StarNode c L) (rightTipOp α)) :=
    StarJoining.nodeTR_conj_sideTipOp _ true α
  rw [hright]
  ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply]

/-- Short isolated star of arm length `n` packaged as a `MultiSlicePiece` with `c.deg` exposed right tips. -/
def shortStarPiece (c : StarJoining.CenterKind) (n : ℕ) (hn : 1 ≤ n) :
    MultiSlicePiece (StarJoining.StarIdx c (fun _ => n)) c.deg where
  H := fun u => StarJoining.starHam c u (fun _ => n) (fun _ => hn)
  hH := fun u => StarJoining.starHam_isHermitian c u (fun _ => n) (fun _ => hn)
  tip := fun r α =>
    (1 : Matrix c.CoreIdx c.CoreIdx ℂ) ⊗ₖ
      StarJoining.nodeOpAt (⟨r, ⟨n - 1, show n - 1 < n by omega⟩⟩ : StarJoining.StarNode c (fun _ => n)) (rightTipOp α)
  htip := fun r α => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, conjTranspose_one,
      (StarJoining.nodeOpAt_isHermitian (rightTipOp_isHermitian α)).eq]
  U := StarJoining.starTR c (fun _ => n)
  hU1 := (StarJoining.starTR_unitary c (fun _ => n)).1
  hU2 := (StarJoining.starTR_unitary c (fun _ => n)).2
  hUH := shortStarPiece_hUH c n hn
  hUtip := shortStarPiece_hUtip c n hn

/-- Trace insertion operator on a short star: `1` for `block k`, global `x`-half-turn `rotXHalf ⊗ nodeKron cellRotX`
    for `qubit d`. -/
def starRotX : (c : StarJoining.CenterKind) → (n : ℕ) →
    Matrix (StarJoining.StarIdx c (fun _ => n)) (StarJoining.StarIdx c (fun _ => n)) ℂ
  | .block _ _ _, _ => 1
  | .qubit d hd1 hd3, n =>
      StarJoining.rotXHalf ⊗ₖ
        StarJoining.nodeKron (fun _ : StarJoining.StarNode (.qubit d hd1 hd3) (fun _ => n) => StarJoining.cellRotX)

private lemma rotXHalf_unitary :
    StarJoining.rotXHalf * StarJoining.rotXHalfᴴ = 1 ∧ StarJoining.rotXHalfᴴ * StarJoining.rotXHalf = 1 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [StarJoining.rotXHalf, Matrix.mul_apply, Fin.sum_univ_two])

private lemma rotXOne_unitary_local :
    StarJoining.rotXOne * StarJoining.rotXOneᴴ = 1 ∧ StarJoining.rotXOneᴴ * StarJoining.rotXOne = 1 := by
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [StarJoining.rotXOne, Matrix.mul_apply, Fin.sum_univ_three])

private lemma trHalfMat_conj_rotXHalf_local :
    trHalfMat * StarJoining.rotXHalf.map (starRingEnd ℂ) * trHalfMatᴴ = StarJoining.rotXHalf := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [trHalfMat, StarJoining.rotXHalf, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma trOneMat_conj_rotXOne_local :
    trOneMat * StarJoining.rotXOne.map (starRingEnd ℂ) * trOneMatᴴ = StarJoining.rotXOne := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [trOneMat, StarJoining.rotXOne, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

private lemma trCellMat_conj_cellRotX_local :
    trCellMat * StarJoining.cellRotX.map (starRingEnd ℂ) * trCellMatᴴ = StarJoining.cellRotX := by
  have hmk : ∀ {a b c d : Type} (A : Matrix a b ℂ) (B : Matrix c d ℂ),
      (A ⊗ₖ B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) ⊗ₖ B.map (starRingEnd ℂ) := fun A B => by
    ext ⟨_, _⟩ ⟨_, _⟩; simp
  dsimp only [trCellMat, StarJoining.cellRotX]
  rw [hmk, hmk, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    trHalfMat_conj_rotXHalf_local, trOneMat_conj_rotXOne_local]

private lemma rotXHalf_conj_spinHalfComp_local (α : Fin 3) :
    StarJoining.rotXHalf * spinHalfComp α * StarJoining.rotXHalfᴴ =
      ((TransferParity.axisHalfTurnLabelSign 0 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) • spinHalfComp α := by
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  fin_cases α <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [StarJoining.rotXHalf, spinHalfComp, spinHalfX, spinHalfY, spinHalfZ,
      TransferParity.axisHalfTurnLabelSign, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | done | (ring_nf; simp only [Complex.I_sq, hI3]; ring))

private lemma rotXOne_conj_spin1Comp_local :
    StarJoining.rotXOne * spin1X * StarJoining.rotXOneᴴ = spin1X ∧
    StarJoining.rotXOne * spin1Y * StarJoining.rotXOneᴴ = -spin1Y ∧
    StarJoining.rotXOne * spin1Z * StarJoining.rotXOneᴴ = -spin1Z := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [StarJoining.rotXOne, spin1X, spin1Y, spin1Z, Matrix.mul_apply, Fin.sum_univ_three])

private lemma cellRotX_conj_cellHam_local :
    StarJoining.cellRotX * cellHam * StarJoining.cellRotXᴴ = cellHam := by
  have hkron : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ),
      StarJoining.cellRotX * (A ⊗ₖ (B ⊗ₖ C)) * StarJoining.cellRotXᴴ =
        (StarJoining.rotXHalf * A * StarJoining.rotXHalfᴴ) ⊗ₖ
        ((StarJoining.rotXOne * B * StarJoining.rotXOneᴴ) ⊗ₖ
          (StarJoining.rotXHalf * C * StarJoining.rotXHalfᴴ)) := fun A B C => by
    unfold StarJoining.cellRotX
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have hX := rotXHalf_conj_spinHalfComp_local 0
  have hY := rotXHalf_conj_spinHalfComp_local 1
  have hZ := rotXHalf_conj_spinHalfComp_local 2
  simp only [spinHalfComp, TransferParity.axisHalfTurnLabelSign] at hX hY hZ
  norm_num at hX hY hZ
  obtain ⟨h1X, h1Y, h1Z⟩ := rotXOne_conj_spin1Comp_local
  unfold cellHam
  simp only [Matrix.mul_add, Matrix.add_mul, hkron, Matrix.mul_one, rotXHalf_unitary.1,
    hX, hY, hZ, h1X, h1Y, h1Z]
  ext ⟨a, d, b⟩ ⟨a', d', b'⟩
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.kroneckerMap_apply]; ring

private lemma cellRotX_conj_sideTipOp_local (side : Bool) (α : Fin 3) :
    StarJoining.cellRotX * StarJoining.sideTipOp side α * StarJoining.cellRotXᴴ =
      ((TransferParity.axisHalfTurnLabelSign 0 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) •
        StarJoining.sideTipOp side α := by
  have hkron : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ),
      StarJoining.cellRotX * (A ⊗ₖ (B ⊗ₖ C)) * StarJoining.cellRotXᴴ =
        (StarJoining.rotXHalf * A * StarJoining.rotXHalfᴴ) ⊗ₖ
        ((StarJoining.rotXOne * B * StarJoining.rotXOneᴴ) ⊗ₖ
          (StarJoining.rotXHalf * C * StarJoining.rotXHalfᴴ)) := fun A B C => by
    unfold StarJoining.cellRotX
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  cases side with
  | false =>
    change StarJoining.cellRotX * leftTipOp α * StarJoining.cellRotXᴴ = _
    unfold leftTipOp
    rw [hkron, rotXHalf_conj_spinHalfComp_local α, Matrix.mul_one, Matrix.mul_one,
      rotXOne_unitary_local.1, rotXHalf_unitary.1, Matrix.smul_kronecker]; rfl
  | true =>
    change StarJoining.cellRotX * rightTipOp α * StarJoining.cellRotXᴴ = _
    unfold rightTipOp
    rw [hkron, rotXHalf_conj_spinHalfComp_local α, Matrix.mul_one, Matrix.mul_one,
      rotXOne_unitary_local.1, rotXHalf_unitary.1, Matrix.kronecker_smul, Matrix.kronecker_smul]; rfl

lemma starRotX_unitary (c : StarJoining.CenterKind) (n : ℕ) :
    starRotX c n * (starRotX c n)ᴴ = 1 ∧ (starRotX c n)ᴴ * starRotX c n = 1 := by
  cases c with
  | block k hk1 hk2 => simp [starRotX]
  | qubit d hd1 hd3 =>
    unfold starRotX
    have hcell1 : StarJoining.cellRotX * StarJoining.cellRotXᴴ = 1 := by
      rw [StarJoining.cellRotX_conjTranspose, StarJoining.cellRotX_mul_self]
    have hcell2 : StarJoining.cellRotXᴴ * StarJoining.cellRotX = 1 := by
      rw [StarJoining.cellRotX_conjTranspose, StarJoining.cellRotX_mul_self]
    constructor
    · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, rotXHalf_unitary.1,
        StarJoining.nodeKron_conjTranspose, StarJoining.nodeKron_mul]
      simp only [hcell1, StarJoining.nodeKron_one, Matrix.one_kronecker_one]
    · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, rotXHalf_unitary.2,
        StarJoining.nodeKron_conjTranspose, StarJoining.nodeKron_mul]
      simp only [hcell2, StarJoining.nodeKron_one, Matrix.one_kronecker_one]

lemma starRotX_TR (c : StarJoining.CenterKind) (n : ℕ) :
    StarJoining.starTR c (fun _ => n) * (starRotX c n).map (starRingEnd ℂ) *
      (StarJoining.starTR c (fun _ => n))ᴴ = starRotX c n := by
  cases c with
  | block k hk1 hk2 =>
    have h1 : (1 : Matrix (StarJoining.StarIdx (.block k hk1 hk2) (fun _ => n))
        (StarJoining.StarIdx (.block k hk1 hk2) (fun _ => n)) ℂ).map (starRingEnd ℂ) = 1 := by
      ext i j; simp [Matrix.one_apply]
    simp only [starRotX, h1, Matrix.mul_one, (StarJoining.starTR_unitary _ _).1]
  | qubit d hd1 hd3 =>
    have hmk : ∀ {a b c d : Type} (A : Matrix a b ℂ) (B : Matrix c d ℂ),
        (A ⊗ₖ B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) ⊗ₖ B.map (starRingEnd ℂ) := fun A B => by
      ext ⟨_, _⟩ ⟨_, _⟩; simp
    dsimp only [starRotX, StarJoining.starTR, StarJoining.nodeTR, StarJoining.CenterKind.coreTR]
    rw [hmk, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    refine congrArg₂ (· ⊗ₖ ·) trHalfMat_conj_rotXHalf_local ?_
    rw [StarJoining.nodeKron_map_star, StarJoining.nodeKron_conjTranspose, StarJoining.nodeKron_mul,
      StarJoining.nodeKron_mul]
    exact congrArg StarJoining.nodeKron (funext fun _ => trCellMat_conj_cellRotX_local)

lemma starRotX_conj_starHam (c : StarJoining.CenterKind) (n : ℕ) (hn : 1 ≤ n) (u : Bool) :
    starRotX c n * StarJoining.starHam c u (fun _ => n) (fun _ => hn) * (starRotX c n)ᴴ =
      StarJoining.starHam c u (fun _ => n) (fun _ => hn) := by
  cases c with
  | block k hk1 hk2 => simp [starRotX]
  | qubit d hd1 hd3 =>
    let c := StarJoining.CenterKind.qubit d hd1 hd3
    let L : Fin c.deg → ℕ := fun _ => n
    let Rn := StarJoining.nodeKron (fun _ : StarJoining.StarNode c L => StarJoining.cellRotX)
    change starRotX c n * StarJoining.starHam c u L (fun _ => hn) * (starRotX c n)ᴴ =
      StarJoining.starHam c u L (fun _ => hn)
    have hcell1 : StarJoining.cellRotX * StarJoining.cellRotXᴴ = 1 := by
      rw [StarJoining.cellRotX_conjTranspose, StarJoining.cellRotX_mul_self]
    have hRn1 : Rn * Rnᴴ = 1 := by
      dsimp only [Rn]; rw [StarJoining.nodeKron_conjTranspose, StarJoining.nodeKron_mul]
      simp only [hcell1, StarJoining.nodeKron_one]
    have hRn2 : Rnᴴ * Rn = 1 := by
      dsimp only [Rn]; rw [StarJoining.nodeKron_conjTranspose, StarJoining.nodeKron_mul]
      have hcell2 : StarJoining.cellRotXᴴ * StarJoining.cellRotX = 1 := by
        rw [StarJoining.cellRotX_conjTranspose, StarJoining.cellRotX_mul_self]
      simp only [hcell2, StarJoining.nodeKron_one]
    have hRn_op : ∀ (nd : StarJoining.StarNode c L) (A : Matrix CellIdx CellIdx ℂ),
        Rn * StarJoining.nodeOpAt nd A * Rnᴴ =
          StarJoining.nodeOpAt nd (StarJoining.cellRotX * A * StarJoining.cellRotXᴴ) := fun nd A =>
      StarJoining.nodeKron_conj_nodeOpAt (fun _ => StarJoining.cellRotX) (fun _ => hcell1) nd A
    have hRn_bond : ∀ (nd₁ nd₂ : StarJoining.StarNode c L) (s₁ s₂ : Bool),
        Rn * StarJoining.nodeBond nd₁ nd₂ s₁ s₂ * Rnᴴ = StarJoining.nodeBond nd₁ nd₂ s₁ s₂ := fun nd₁ nd₂ s₁ s₂ => by
      unfold StarJoining.nodeBond
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      calc Rn * (StarJoining.nodeOpAt nd₁ (StarJoining.sideTipOp s₁ α) *
              StarJoining.nodeOpAt nd₂ (StarJoining.sideTipOp s₂ α)) * Rnᴴ
          = (Rn * StarJoining.nodeOpAt nd₁ (StarJoining.sideTipOp s₁ α) * Rnᴴ) *
              (Rn * StarJoining.nodeOpAt nd₂ (StarJoining.sideTipOp s₂ α) * Rnᴴ) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Rnᴴ Rn, hRn2, Matrix.one_mul]
        _ = StarJoining.nodeOpAt nd₁ (((TransferParity.axisHalfTurnLabelSign 0 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) •
              StarJoining.sideTipOp s₁ α) *
            StarJoining.nodeOpAt nd₂ (((TransferParity.axisHalfTurnLabelSign 0 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) •
              StarJoining.sideTipOp s₂ α) := by
              rw [hRn_op, hRn_op, cellRotX_conj_sideTipOp_local, cellRotX_conj_sideTipOp_local]
        _ = StarJoining.nodeOpAt nd₁ (StarJoining.sideTipOp s₁ α) *
            StarJoining.nodeOpAt nd₂ (StarJoining.sideTipOp s₂ α) := by
              rw [StarJoining.nodeOpAt_smul, StarJoining.nodeOpAt_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
              have hsq : ((TransferParity.axisHalfTurnLabelSign 0 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) *
                  ((TransferParity.axisHalfTurnLabelSign 0 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) = 1 := by
                fin_cases α <;> norm_num [TransferParity.axisHalfTurnLabelSign]
              rw [hsq, one_smul]
    have hRn_seg : ∀ r : Fin c.deg, Rn * StarJoining.segChainHam L r * Rnᴴ = StarJoining.segChainHam L r := fun r => by
      unfold StarJoining.segChainHam
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ => by rw [hRn_op, cellRotX_conj_cellHam_local])
        (Finset.sum_congr rfl fun i _ => hRn_bond _ _ true false)
    have hconj_kron : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ)
        (B : Matrix (StarJoining.StarNode c L → CellIdx) (StarJoining.StarNode c L → CellIdx) ℂ),
        starRotX c n * (A ⊗ₖ B) * (starRotX c n)ᴴ =
          (StarJoining.rotXHalf * A * StarJoining.rotXHalfᴴ) ⊗ₖ (Rn * B * Rnᴴ) := fun A B => by
      dsimp only [starRotX, Rn, c]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    unfold StarJoining.starHam kronSum
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
    have hc0 : c.coreHam = (0 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    rw [hc0, Matrix.zero_kronecker, Matrix.mul_zero, Matrix.zero_mul, zero_add, zero_add]
    have hseg_sum : starRotX c n * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          ∑ r : Fin c.deg, StarJoining.segChainHam L r) * (starRotX c n)ᴴ =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ∑ r : Fin c.deg, StarJoining.segChainHam L r := by
      rw [hconj_kron, Matrix.mul_one, rotXHalf_unitary.1, Matrix.mul_sum, Matrix.sum_mul]
      exact congrArg ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ·) (Finset.sum_congr rfl fun r _ => hRn_seg r)
    have h1_eq : (1 : Matrix c.CoreIdx c.CoreIdx ℂ) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    rw [h1_eq, hseg_sum]
    refine congrArg₂ (· + ·) rfl ?_
    cases u with
    | false => simp
    | true =>
      simp only [↓reduceIte, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun α _ => ?_
      have hct : c.coreTipOp r α = spinHalfComp α := rfl
      have hlt : leftTipOp α = StarJoining.sideTipOp false α := rfl
      rw [hct, hlt, hconj_kron, rotXHalf_conj_spinHalfComp_local α, hRn_op, cellRotX_conj_sideTipOp_local false α,
        StarJoining.nodeOpAt_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
      have hsq : ((TransferParity.axisHalfTurnLabelSign 0 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) *
          ((TransferParity.axisHalfTurnLabelSign 0 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) = 1 := by
        fin_cases α <;> norm_num [TransferParity.axisHalfTurnLabelSign]
      rw [hsq, one_smul]

lemma starRotX_conj_doubledHam2 (c : StarJoining.CenterKind) (n : ℕ) (hn : 1 ≤ n) (u v : Bool) :
    (starRotX c n ⊗ₖ starRotX c n) * doubledHam2 (shortStarPiece c n hn) u v *
      (starRotX c n ⊗ₖ starRotX c n)ᴴ = doubledHam2 (shortStarPiece c n hn) u v := by
  have hU1 := (starRotX_unitary c n).1
  have hconj_kron : ∀ (A B : Matrix (StarJoining.StarIdx c (fun _ => n)) _ ℂ),
      (starRotX c n ⊗ₖ starRotX c n) * (A ⊗ₖ B) * (starRotX c n ⊗ₖ starRotX c n)ᴴ =
        (starRotX c n * A * (starRotX c n)ᴴ) ⊗ₖ (starRotX c n * B * (starRotX c n)ᴴ) := fun A B => by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  unfold doubledHam2 kronSum
  dsimp only [shortStarPiece]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
    hconj_kron, hconj_kron, Matrix.mul_one, hU1,
    starRotX_conj_starHam c n hn u, starRotX_conj_starHam c n hn v]
  refine congrArg₂ (· + ·) rfl ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [hconj_kron]
  cases c with
  | block k hk1 hk2 => simp [starRotX]
  | qubit d hd1 hd3 =>
    have hcell1 : StarJoining.cellRotX * StarJoining.cellRotXᴴ = 1 := by
      rw [StarJoining.cellRotX_conjTranspose, StarJoining.cellRotX_mul_self]
    have htip : starRotX (.qubit d hd1 hd3) n *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          StarJoining.nodeOpAt (⟨r, ⟨n - 1, show n - 1 < n by omega⟩⟩ : StarJoining.StarNode (.qubit d hd1 hd3) (fun _ => n))
            (rightTipOp β)) *
        (starRotX (.qubit d hd1 hd3) n)ᴴ =
        ((TransferParity.axisHalfTurnLabelSign 0 ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) •
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
            StarJoining.nodeOpAt (⟨r, ⟨n - 1, show n - 1 < n by omega⟩⟩ : StarJoining.StarNode (.qubit d hd1 hd3) (fun _ => n))
              (rightTipOp β)) := by
      dsimp only [starRotX]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, rotXHalf_unitary.1,
        StarJoining.nodeKron_conj_nodeOpAt (fun _ => StarJoining.cellRotX) (fun _ => hcell1)]
      change (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        StarJoining.nodeOpAt _ (StarJoining.cellRotX * StarJoining.sideTipOp true β * StarJoining.cellRotXᴴ) = _
      rw [cellRotX_conj_sideTipOp_local true β, StarJoining.nodeOpAt_smul, Matrix.kronecker_smul]; rfl
    rw [htip, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    have hsq : ((TransferParity.axisHalfTurnLabelSign 0 ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) *
        ((TransferParity.axisHalfTurnLabelSign 0 ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) = 1 := by
      fin_cases β <;> norm_num [TransferParity.axisHalfTurnLabelSign]
    rw [hsq, one_smul]

/-- **Canonical Ground-Space Isometries `J_c(u)` for an Isolated Short Star**:
    From `StarJoining.isolated_star_uniform_gap_and_overlap h 1 le_rfl`, build isometries
    `J_c u : Matrix (StarIdx c (fun _ => n)) (Fin c.groundDim) ℂ` (`u = false, true`) such that:
    1. `(J_c u)ᴴ * J_c v = b_c u v • 1` with `b_c u u = 1`, `b_c false true = b_c true false ≥ β_star > 0`,
    2. `J_c u * (J_c u)ᴴ = specFilterMat hA_u g` for every `0 < g ≤ g_star`! -/
theorem shortStar_ground_isometries (h : BaseTraceHyp) :
    ∃ (g_star β_star : ℝ), 0 < g_star ∧ 0 < β_star ∧
      ∀ (c : StarJoining.CenterKind) (n : ℕ) (hn : 1 ≤ n),
        ∃ (J : Bool → Matrix (StarJoining.StarIdx c (fun _ => n)) (Fin c.groundDim) ℂ)
          (b : Bool → Bool → ℝ),
          (∀ x, b x x = 1) ∧
          b false true = b true false ∧
          β_star ≤ b false true ∧
          (∀ u v, (J u)ᴴ * J v = ((b u v : ℝ) : ℂ) • 1) ∧
          (∀ (u : Bool) {g : ℝ}, 0 < g → g ≤ g_star →
            let hH := StarJoining.starHam_isHermitian c u (fun _ => n) (fun _ => hn)
            let E := hermGroundEnergy hH
            have hA : (StarJoining.starHam c u (fun _ => n) (fun _ => hn) - ((E : ℝ) : ℂ) • 1).IsHermitian := by
              rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
                hH.eq, RCLike.star_def, Complex.conj_ofReal]
            J u * (J u)ᴴ = StarJoining.specFilterMat hA g ∧
            (∀ i : StarJoining.StarIdx c (fun _ => n), hH.eigenvalues i = E ∨ E + g_star ≤ hH.eigenvalues i)) := by
  obtain ⟨g_star, β_star, hg_star, hβ_star, hiso⟩ :=
    StarJoining.isolated_star_uniform_gap_and_overlap h 1 le_rfl
  refine ⟨g_star, β_star, hg_star, hβ_star, fun c n hn => ?_⟩
  let L : Fin c.deg → ℕ := fun _ => n
  let hL : ∀ r : Fin c.deg, 1 ≤ L r := fun _ => hn
  have hratio : ∀ r₁ r₂ : Fin c.deg, (L r₁ : ℝ) ≤ 1 * (L r₂ : ℝ) := fun _ _ => by simp [L]
  obtain ⟨hspec, hsec⟩ := hiso c L hL hratio
  obtain ⟨ψ_on, ψ_off, _, hψon_n, hψon_eig, _, hψoff_n, hψoff_eig, hβ_ov, _⟩ := hsec
  let e := StarJoining.starCfgEquiv c L
  let K := StarJoining.starSectorK c L
  let ψR : Bool → MagSector (StarJoining.starTwoS c L) K → ℝ := fun u => if u then ψ_on else ψ_off
  let b : Bool → Bool → ℝ := fun u v => ψR u ⬝ᵥ ψR v
  have hb_diag : ∀ x, b x x = 1 := fun x => by cases x <;> simp [b, ψR, hψon_n, hψoff_n]
  have hb_symm : b false true = b true false := by
    simp only [b, ψR, Bool.false_eq_true, ↓reduceIte, dotProduct_comm]
  have hb_ge : β_star ≤ b false true := by rw [hb_symm]; exact hβ_ov
  -- Un-Marshall `ψR u` into `φ_up u : StarIdx c L → ℂ` supported on `totalIdx (e x) = K`:
  let φ_up : Bool → StarJoining.StarIdx c L → ℂ := fun u x =>
    if hx : totalIdx (e x) = K then
      ((marshallPhase (StarJoining.starColor c L) (e x) : ℝ) : ℂ) * ((ψR u ⟨e x, hx⟩ : ℝ) : ℂ)
    else 0
  have hφup_supp : ∀ u x, totalIdx (e x) ≠ K → φ_up u x = 0 := fun u x hx => by simp [φ_up, hx]
  have hφup_dot : ∀ u v, star (φ_up u) ⬝ᵥ φ_up v = ((b u v : ℝ) : ℂ) := fun u v => by
    simp only [b, dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [← e.symm.sum_comp]
    have hsub : ∑ w : SpinCfg (StarJoining.starTwoS c L), star (φ_up u (e.symm w)) * φ_up v (e.symm w) =
        ∑ w ∈ Finset.univ.filter (fun w : SpinCfg (StarJoining.starTwoS c L) => totalIdx w = K),
          star (φ_up u (e.symm w)) * φ_up v (e.symm w) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw => ?_
      have hne : totalIdx w ≠ K := by simpa [Finset.mem_filter] using hw
      rw [hφup_supp u (e.symm w) (by simpa [e] using hne), star_zero, zero_mul]
    rw [hsub]
    refine Finset.sum_bij (fun w hw => (⟨w, (Finset.mem_filter.mp hw).2⟩ : MagSector (StarJoining.starTwoS c L) K))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun z _ => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, rfl⟩) (fun w hw => ?_)
    have hwk : totalIdx w = K := (Finset.mem_filter.mp hw).2
    have hwe : totalIdx (e (e.symm w)) = K := by simpa [e] using hwk
    simp only [φ_up, dite_eq_left hwe]
    have harg : (⟨e (e.symm w), hwe⟩ : MagSector (StarJoining.starTwoS c L) K) = ⟨w, hwk⟩ :=
      Subtype.ext (e.apply_symm_apply w)
    rw [harg]; simp only [e.apply_symm_apply]
    let ph : ℂ := ((marshallPhase (StarJoining.starColor c L) w : ℝ) : ℂ)
    let au : ℂ := ((ψR u ⟨w, hwk⟩ : ℝ) : ℂ)
    let av : ℂ := ((ψR v ⟨w, hwk⟩ : ℝ) : ℂ)
    have hph : ph * ph = 1 := by
      dsimp only [ph]; rw [← Complex.ofReal_mul, marshallPhase_sq, Complex.ofReal_one]
    have hsph : star ph = ph := by dsimp only [ph]; simp
    have hsau : star au = au := by dsimp only [au]; simp
    change star (ph * au) * (ph * av) = au * av
    rw [star_mul', hsph, hsau, mul_mul_mul_comm, hph, one_mul]
  have hφup_eig : ∀ u,
      StarJoining.starHam c u L hL *ᵥ φ_up u =
        ((hermGroundEnergy (StarJoining.starHam_isHermitian c u L hL) : ℝ) : ℂ) • φ_up u := fun u => by
    have hHM_eq : ∀ x y : StarJoining.StarIdx c L,
        StarJoining.starHam c u L hL x y =
          ((marshallPhase (StarJoining.starColor c L) (e x) : ℝ) : ℂ) *
          ((signedMixedHam (StarJoining.starTwoS c L) (StarJoining.starColor c L) (StarJoining.starEdges c u L hL) (e x) (e y) : ℝ) : ℂ) *
          ((marshallPhase (StarJoining.starColor c L) (e y) : ℝ) : ℂ) := fun x y => by
      have h1 := congr_fun (congr_fun (StarJoining.starHam_marshall_eq_signedMixedHam c u L hL) (e x)) (e y)
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply,
        StarJoining.starMarshallDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, e, Equiv.symm_apply_apply] at h1
      have hph : ∀ z : StarJoining.StarIdx c L,
          ((marshallPhase (StarJoining.starColor c L) (e z) : ℝ) : ℂ) *
          ((marshallPhase (StarJoining.starColor c L) (e z) : ℝ) : ℂ) = 1 := fun z => by
        rw [← Complex.ofReal_mul, marshallPhase_sq, Complex.ofReal_one]
      calc StarJoining.starHam c u L hL x y
          = 1 * StarJoining.starHam c u L hL x y * 1 := by ring
        _ = (((marshallPhase (StarJoining.starColor c L) (e x) : ℝ) : ℂ) *
              ((marshallPhase (StarJoining.starColor c L) (e x) : ℝ) : ℂ)) *
            StarJoining.starHam c u L hL x y *
            (((marshallPhase (StarJoining.starColor c L) (e y) : ℝ) : ℂ) *
              ((marshallPhase (StarJoining.starColor c L) (e y) : ℝ) : ℂ)) := by rw [hph x, hph y]
        _ = ((marshallPhase (StarJoining.starColor c L) (e x) : ℝ) : ℂ) *
            (((marshallPhase (StarJoining.starColor c L) (e x) : ℝ) : ℂ) * StarJoining.starHam c u L hL x y *
              ((marshallPhase (StarJoining.starColor c L) (e y) : ℝ) : ℂ)) *
            ((marshallPhase (StarJoining.starColor c L) (e y) : ℝ) : ℂ) := by ring
        _ = _ := by rw [h1]
    have hH_cons : ∀ x y : StarJoining.StarIdx c L, totalIdx (e x) ≠ totalIdx (e y) →
        StarJoining.starHam c u L hL x y = 0 := fun x y hne => by
      rw [hHM_eq x y]
      have h0 : signedMixedHam (StarJoining.starTwoS c L) (StarJoining.starColor c L)
          (StarJoining.starEdges c u L hL) (e x) (e y) = 0 := by
        unfold signedMixedHam; rw [Matrix.of_apply]
        have hlist : ((StarJoining.starEdges c u L hL).map fun ed =>
            mixedBond (StarJoining.starTwoS c L) ed.1 ed.2 (e x) (e y)).sum = 0 := by
          refine List.sum_eq_zero fun r hr => ?_
          rcases List.mem_map.mp hr with ⟨ed, hed, rfl⟩
          have hcol := StarJoining.starEdges_bipartite c u L hL ed hed
          exact mixedBond_eq_zero_of_totalIdx_ne (StarJoining.starTwoS c L) (fun h => hcol (by rw [h])) hne
        rw [hlist, mul_zero, zero_mul]
      rw [h0, Complex.ofReal_zero, mul_zero, zero_mul]
    have hψu_eig : signedSectorHam (StarJoining.starTwoS c L) (StarJoining.starColor c L)
        (StarJoining.starEdges c u L hL) K *ᵥ ψR u =
        (hermGroundEnergy (StarJoining.starHam_isHermitian c u L hL)) • ψR u := by
      cases u <;> simp only [ψR, Bool.false_eq_true, ↓reduceIte]
      · exact hψoff_eig
      · exact hψon_eig
    ext x; simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    by_cases hx : totalIdx (e x) = K
    · rw [← e.symm.sum_comp]
      have hsub : ∑ w : SpinCfg (StarJoining.starTwoS c L),
            StarJoining.starHam c u L hL x (e.symm w) * φ_up u (e.symm w) =
          ∑ w ∈ Finset.univ.filter (fun w : SpinCfg (StarJoining.starTwoS c L) => totalIdx w = K),
            StarJoining.starHam c u L hL x (e.symm w) * φ_up u (e.symm w) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw => ?_
        have hne : totalIdx w ≠ K := by simpa [Finset.mem_filter] using hw
        rw [hφup_supp u (e.symm w) (by simpa [e] using hne), mul_zero]
      rw [hsub]
      have hsum_eq : ∑ w ∈ Finset.univ.filter (fun w : SpinCfg (StarJoining.starTwoS c L) => totalIdx w = K),
            StarJoining.starHam c u L hL x (e.symm w) * φ_up u (e.symm w) =
          ((marshallPhase (StarJoining.starColor c L) (e x) : ℝ) : ℂ) *
            (((signedSectorHam (StarJoining.starTwoS c L) (StarJoining.starColor c L)
              (StarJoining.starEdges c u L hL) K *ᵥ ψR u) ⟨e x, hx⟩ : ℝ) : ℂ) := by
        simp only [mulVec, dotProduct, signedSectorHam, Matrix.of_apply, Complex.ofReal_sum,
          Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_bij (fun w hw => (⟨w, (Finset.mem_filter.mp hw).2⟩ : MagSector (StarJoining.starTwoS c L) K))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun z _ => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, rfl⟩) (fun w hw => ?_)
        have hwk : totalIdx w = K := (Finset.mem_filter.mp hw).2
        have hwe : totalIdx (e (e.symm w)) = K := by simpa [e] using hwk
        rw [hHM_eq x (e.symm w)]
        simp only [φ_up, dite_eq_left hwe]
        have harg : (⟨e (e.symm w), hwe⟩ : MagSector (StarJoining.starTwoS c L) K) = ⟨w, hwk⟩ :=
          Subtype.ext (e.apply_symm_apply w)
        rw [harg]; simp only [e.apply_symm_apply]
        have hph : ((marshallPhase (StarJoining.starColor c L) w : ℝ) : ℂ) *
            ((marshallPhase (StarJoining.starColor c L) w : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, marshallPhase_sq, Complex.ofReal_one]
        rw [mul_assoc (((marshallPhase (StarJoining.starColor c L) (e x) : ℝ) : ℂ) *
            ((signedMixedHam (StarJoining.starTwoS c L) (StarJoining.starColor c L)
              (StarJoining.starEdges c u L hL) (e x) w : ℝ) : ℂ)),
          ← mul_assoc ((marshallPhase (StarJoining.starColor c L) w : ℝ) : ℂ)
            ((marshallPhase (StarJoining.starColor c L) w : ℝ) : ℂ),
          hph, one_mul, mul_assoc]
      rw [hsum_eq, hψu_eig]; simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, φ_up, dite_eq_left hx]; ring
    · rw [hφup_supp u x hx, mul_zero]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : totalIdx (e y) = K
      · rw [hH_cons x y (by omega), zero_mul]
      · rw [hφup_supp u y hy, mul_zero]
  -- Helper: any ground vector `w` of `starHam c u` satisfies `specFilterMat hA g *ᵥ w = w`!
  have hP_fix : ∀ (u : Bool) {g : ℝ} (_hg : 0 < g)
      (hA : (StarJoining.starHam c u L hL - ((hermGroundEnergy (StarJoining.starHam_isHermitian c u L hL) : ℝ) : ℂ) • 1).IsHermitian)
      (w : StarJoining.StarIdx c L → ℂ),
      StarJoining.starHam c u L hL *ᵥ w = ((hermGroundEnergy (StarJoining.starHam_isHermitian c u L hL) : ℝ) : ℂ) • w →
      StarJoining.specFilterMat hA g *ᵥ w = w := fun u {g} _hg hA w hw => by
    have hAw : (StarJoining.starHam c u L hL -
        ((hermGroundEnergy (StarJoining.starHam_isHermitian c u L hL) : ℝ) : ℂ) • 1) *ᵥ w =
        (((0 : ℝ) : ℂ)) • w := by
      rw [Matrix.sub_mulVec, hw, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self, Complex.ofReal_zero, zero_smul]
    have h1 := hermFunGen_mulVec_of_eig hA (StarJoining.specFilter g) hAw
    simpa [StarJoining.specFilterMat, StarJoining.specFilter_zero] using h1
  -- Case split on `c = .block` (`groundDim = 1`) vs `c = .qubit` (`groundDim = 2`):
  cases c with
  | block k hk1 hk2 =>
    let J : Bool → Matrix (StarJoining.StarIdx (.block k hk1 hk2) L) (Fin 1) ℂ :=
      fun u => Matrix.of fun x _ => φ_up u x
    refine ⟨J, b, hb_diag, hb_symm, hb_ge, ?_, ?_⟩
    · intro u v; ext i j
      fin_cases i; fin_cases j
      simp only [J, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one]
      exact hφup_dot u v
    · intro u g hg hgle hH E hA
      refine ⟨?_, (hspec u).2.1⟩
      have hP_spec := (hspec u).2.2 hg hgle
      let P := StarJoining.specFilterMat hA g
      let Q := J u * (J u)ᴴ
      have hP_h : P.IsHermitian := StarJoining.specFilterMat_isHermitian hA g
      have hQ_h : Q.IsHermitian := by
        dsimp only [Q]; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have hJu_orth : (J u)ᴴ * J u = 1 := by
        ext i j; fin_cases i; fin_cases j
        have := hφup_dot u u; rw [hb_diag u] at this
        simpa [J, Matrix.mul_apply, conjTranspose_apply, dotProduct] using this
      have hQ2 : Q * Q = Q := by
        dsimp only [Q]; calc J u * (J u)ᴴ * (J u * (J u)ᴴ) = J u * ((J u)ᴴ * J u) * (J u)ᴴ := by simp [Matrix.mul_assoc]
          _ = J u * (J u)ᴴ := by rw [hJu_orth, Matrix.mul_one]
      have hQ_tr : Q.trace = (1 : ℂ) := by
        dsimp only [Q]; rw [Matrix.trace_mul_comm, hJu_orth]; simp [Matrix.trace]
      have hPQ : P * Q = Q := by
        have hPJ : P * J u = J u := by
          ext x j; fin_cases j
          exact congrFun (hP_fix u hg hA (φ_up u) (hφup_eig u)) x
        dsimp only [Q]; rw [← Matrix.mul_assoc, hPJ]
      exact (herm_idem_eq_of_sub_trace_zero hP_h hQ_h hP_spec.1 hQ2 hPQ (by rw [hP_spec.2, hQ_tr]; rfl)).symm
  | qubit d hd1 hd3 =>
    let cq := StarJoining.CenterKind.qubit d hd1 hd3
    have hsum_twoS : ∑ v : Fin (StarJoining.starSiteCard cq L), StarJoining.starTwoS cq L v =
        1 + 4 * ∑ r : Fin cq.deg, L r := by
      let σ := StarJoining.starSiteEquiv cq L
      have h1 : ∑ v : Fin (StarJoining.starSiteCard cq L), StarJoining.starTwoS cq L v =
          ∑ w : StarJoining.StarSite cq L, StarJoining.starTwoSSite cq L w := by
        simpa [StarJoining.starTwoS, σ] using (σ.sum_comp (StarJoining.starTwoS cq L)).symm
      rw [h1, Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hc1 : ∑ s : cq.CoreSite, StarJoining.starTwoSSite cq L (Sum.inl s) = 1 := by
        change ∑ s : Unit, StarJoining.starTwoSSite cq L (Sum.inl s) = 1
        rw [Fintype.sum_unique]; rfl
      have harm : ∀ node : StarJoining.StarNode cq L,
          ∑ q : Fin 3, StarJoining.starTwoSSite cq L (Sum.inr (node, q)) = 4 := fun _ => by
        simp [Fin.sum_univ_three, StarJoining.starTwoSSite, StarJoining.cellTwoS]
      rw [hc1]; simp_rw [harm, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ 4]
      have hcard_node : Fintype.card (StarJoining.StarNode cq L) = ∑ r : Fin cq.deg, L r := by
        simp [StarJoining.StarNode, Fintype.card_sigma, Fintype.card_fin]
      rw [hcard_node]
    have hK_eq : K = 2 * ∑ r : Fin cq.deg, L r := by
      simp [K, StarJoining.starSectorK, cq, StarJoining.CenterKind.coreCellCount]
    have hφup_Sz : ∀ u, StarJoining.starSpinComp cq L 2 *ᵥ φ_up u = ((2 : ℂ)⁻¹) • φ_up u := fun u => by
      ext x; simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single x
        (fun y _ hyx => by rw [StarJoining.starSpinZ_apply, ite_eq_right hyx.symm, zero_mul]) (by simp)]
      rw [StarJoining.starSpinZ_apply, ite_eq_left rfl, hsum_twoS]
      by_cases hx : totalIdx (e x) = K
      · rw [hx, hK_eq]; push_cast; ring
      · rw [hφup_supp u x hx, mul_zero, mul_zero]
    let φ_dn : Bool → StarJoining.StarIdx cq L → ℂ := fun u => StarJoining.starSm cq L *ᵥ φ_up u
    have hφdn_supp : ∀ u x, totalIdx (e x) ≠ K + 1 → φ_dn u x = 0 := fun u x hx => by
      dsimp only [φ_dn, mulVec, dotProduct]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : totalIdx (e y) = K
      · by_cases hsm : StarJoining.starSm cq L x y = 0
        · rw [hsm, zero_mul]
        · exfalso; have hs := StarJoining.starSm_totalIdx_shift cq L x y hsm
          change totalIdx (e x) = totalIdx (e y) + 1 at hs; exact hx (hs.trans (by omega))
      · rw [hφup_supp u y hy, mul_zero]
    have hφdn_eig : ∀ u,
        StarJoining.starHam cq u L hL *ᵥ φ_dn u =
          ((hermGroundEnergy (StarJoining.starHam_isHermitian cq u L hL) : ℝ) : ℂ) • φ_dn u := fun u => by
      dsimp only [φ_dn]
      rw [Matrix.mulVec_mulVec, StarJoining.starHam_comm_starSm cq u L hL, ← Matrix.mulVec_mulVec,
        hφup_eig u, Matrix.mulVec_smul]
    have hup_dn_orth : ∀ u v, star (φ_up u) ⬝ᵥ φ_dn v = 0 := fun u v => by
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : totalIdx (e x) = K
      · rw [hφdn_supp v x (by omega), mul_zero]
      · rw [hφup_supp u x hx, star_zero, zero_mul]
    have hdn_up_orth : ∀ u v, star (φ_dn u) ⬝ᵥ φ_up v = 0 := fun u v => by
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : totalIdx (e x) = K
      · rw [hφdn_supp u x (by omega), star_zero, zero_mul]
      · rw [hφup_supp v x hx, mul_zero]
    -- Prove `starSp cq L *ᵥ φ_up u = 0` for every `u` using `herm_idem_eq_of_sub_trace_zero` on `P = specFilterMat hA g_star`!
    have hSp_zero : ∀ u, StarJoining.starSp cq L *ᵥ φ_up u = 0 := fun u => by
      have hcomm_n : normSqG (φ_dn u) - normSqG (StarJoining.starSp cq L *ᵥ φ_up u) = 1 := by
        have h1 : star (φ_up u) ⬝ᵥ ((StarJoining.starSp cq L * StarJoining.starSm cq L -
            StarJoining.starSm cq L * StarJoining.starSp cq L) *ᵥ φ_up u) = 1 := by
          rw [StarJoining.star_comm_Sp_Sm, Matrix.smul_mulVec, hφup_Sz u, smul_smul, dotProduct_smul,
            hφup_dot u u, hb_diag u]
          norm_num
        have h2 : (star (φ_up u) ⬝ᵥ ((StarJoining.starSp cq L * StarJoining.starSm cq L -
            StarJoining.starSm cq L * StarJoining.starSp cq L) *ᵥ φ_up u)).re =
            normSqG (φ_dn u) - normSqG (StarJoining.starSp cq L *ᵥ φ_up u) := by
          rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
          have ha : (star (φ_up u) ⬝ᵥ ((StarJoining.starSp cq L * StarJoining.starSm cq L) *ᵥ φ_up u)).re =
              normSqG (φ_dn u) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← StarJoining.starSm_conjTranspose,
              ← Matrix.star_mulVec, normSqG_eq_dotProduct_re]
          have hb' : (star (φ_up u) ⬝ᵥ ((StarJoining.starSm cq L * StarJoining.starSp cq L) *ᵥ φ_up u)).re =
              normSqG (StarJoining.starSp cq L *ᵥ φ_up u) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← StarJoining.starSp_conjTranspose,
              ← Matrix.star_mulVec, normSqG_eq_dotProduct_re]
          rw [ha, hb']
        rw [← h2, h1, Complex.one_re]
      have hdn_pos : 0 < normSqG (φ_dn u) := by linarith [normSqG_nonneg (StarJoining.starSp cq L *ᵥ φ_up u)]
      let s1 : ℝ := Real.sqrt (normSqG (φ_dn u))
      have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hdn_pos
      let e0 : StarJoining.StarIdx cq L → ℂ := φ_up u
      let e1 : StarJoining.StarIdx cq L → ℂ := ((s1⁻¹ : ℝ) : ℂ) • φ_dn u
      have he0_n : star e0 ⬝ᵥ e0 = 1 := by rw [hφup_dot u u, hb_diag u, Complex.ofReal_one]
      have he1_n : star e1 ⬝ᵥ e1 = 1 := by
        have hre : (star e1 ⬝ᵥ e1).re = 1 := by
          rw [normSqG_eq_dotProduct_re]; unfold normSqG
          simp only [e1, Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
          have hsq : ∑ x, Complex.normSq (φ_dn u x) = s1 ^ 2 := (Real.sq_sqrt hdn_pos.le).symm
          rw [hsq]; field_simp [hs1_pos.ne']
        have him : (star e1 ⬝ᵥ e1).im = 0 := by
          simp only [dotProduct, Complex.im_sum, Pi.star_apply, RCLike.star_def, Complex.mul_im,
            Complex.conj_re, Complex.conj_im]
          exact Finset.sum_eq_zero fun _ _ => by ring
        exact Complex.ext (by simpa using hre) (by simpa using him)
      have he01 : star e0 ⬝ᵥ e1 = 0 := by
        dsimp only [e0, e1]; rw [dotProduct_smul, hup_dn_orth u u, smul_zero]
      have he10 : star e1 ⬝ᵥ e0 = 0 := by
        dsimp only [e0, e1]; rw [star_smul, smul_dotProduct, hdn_up_orth u u, smul_zero]
      let hH := StarJoining.starHam_isHermitian cq u L hL
      let E := hermGroundEnergy hH
      have hA : (StarJoining.starHam cq u L hL - ((E : ℝ) : ℂ) • 1).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
          hH.eq, RCLike.star_def, Complex.conj_ofReal]
      let P := StarJoining.specFilterMat hA g_star
      let Q := ketBra e0 e0 + ketBra e1 e1
      have hP_spec := (hspec u).2.2 hg_star le_rfl
      have hP_h : P.IsHermitian := StarJoining.specFilterMat_isHermitian hA g_star
      have hkb_herm : ∀ a : StarJoining.StarIdx cq L → ℂ, (ketBra a a).IsHermitian := fun a => by
        ext i j; simp [ketBra, outer, conjTranspose_apply, mul_comm]
      have hkb_mul : ∀ a b c d : StarJoining.StarIdx cq L → ℂ,
          ketBra a b * ketBra c d = (star b ⬝ᵥ c) • ketBra a d := fun a b c d => by
        ext i j; simp only [Matrix.mul_apply, ketBra, outer, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
          dotProduct, Pi.star_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hkb_tr : ∀ a b : StarJoining.StarIdx cq L → ℂ, (ketBra a b).trace = star b ⬝ᵥ a := fun a b => by
        simp only [Matrix.trace, Matrix.diag, ketBra, outer, Matrix.of_apply, dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      have hkb_mv : ∀ a b v : StarJoining.StarIdx cq L → ℂ, ketBra a b *ᵥ v = (star b ⬝ᵥ v) • a := fun a b v => by
        ext i; simp only [mulVec, dotProduct, ketBra, outer, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          Pi.star_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hQ_h : Q.IsHermitian := by
        dsimp only [Q]; exact (hkb_herm e0).add (hkb_herm e1)
      have hQ2 : Q * Q = Q := by
        dsimp only [Q]
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
          hkb_mul, hkb_mul, hkb_mul, hkb_mul,
          he0_n, he1_n, he01, he10, one_smul, one_smul, zero_smul, zero_smul, add_zero, zero_add]
      have hQ_tr : Q.trace = (2 : ℂ) := by
        dsimp only [Q]; rw [Matrix.trace_add, hkb_tr, hkb_tr, he0_n, he1_n]; norm_num
      have hPQ : P * Q = Q := by
        have hPe0 : P *ᵥ e0 = e0 := hP_fix u hg_star hA e0 (hφup_eig u)
        have hPe1 : P *ᵥ e1 = e1 := hP_fix u hg_star hA e1 (by
          dsimp only [e1]; rw [Matrix.mulVec_smul, hφdn_eig u, smul_comm])
        have hmul_kb : ∀ a b : StarJoining.StarIdx cq L → ℂ, P * ketBra a b = ketBra (P *ᵥ a) b := fun a b => by
          ext i j; simp only [Matrix.mul_apply, ketBra, outer, Matrix.of_apply, mulVec, dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        dsimp only [Q]; rw [Matrix.mul_add, hmul_kb, hmul_kb, hPe0, hPe1]
      have hP_eq_Q : P = Q := herm_idem_eq_of_sub_trace_zero hP_h hQ_h hP_spec.1 hQ2 hPQ (by
        rw [hP_spec.2, hQ_tr]; rfl)
      let w : StarJoining.StarIdx cq L → ℂ := StarJoining.starSp cq L *ᵥ φ_up u
      have hw_eig : StarJoining.starHam cq u L hL *ᵥ w = ((E : ℝ) : ℂ) • w := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, StarJoining.starHam_comm_starSp cq u L hL, ← Matrix.mulVec_mulVec,
          hφup_eig u, Matrix.mulVec_smul]
      have hw_supp : ∀ x, totalIdx (e x) = K ∨ totalIdx (e x) = K + 1 → w x = 0 := fun x hx => by
        dsimp only [w, mulVec, dotProduct]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hy : totalIdx (e y) = K
        · by_cases hsp : StarJoining.starSp cq L x y = 0
          · rw [hsp, zero_mul]
          · exfalso; have hs := StarJoining.starSp_totalIdx_shift cq L x y hsp
            change totalIdx (e x) + 1 = totalIdx (e y) at hs; omega
        · rw [hφup_supp u y hy, mul_zero]
      have h0w : star e0 ⬝ᵥ w = 0 := by
        dsimp only [e0]; simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        by_cases hx : totalIdx (e x) = K
        · rw [hw_supp x (Or.inl hx), mul_zero]
        · rw [hφup_supp u x hx, star_zero, zero_mul]
      have h1w : star e1 ⬝ᵥ w = 0 := by
        dsimp only [e1]; rw [star_smul, smul_dotProduct]
        have hdot0 : star (φ_dn u) ⬝ᵥ w = 0 := by
          simp only [dotProduct, Pi.star_apply]
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hx : totalIdx (e x) = K + 1
          · rw [hw_supp x (Or.inr hx), mul_zero]
          · rw [hφdn_supp u x hx, star_zero, zero_mul]
        rw [hdot0, smul_zero]
      have hPw : P *ᵥ w = w := hP_fix u hg_star hA w hw_eig
      calc w = P *ᵥ w := hPw.symm
        _ = Q *ᵥ w := by rw [hP_eq_Q]
        _ = (star e0 ⬝ᵥ w) • e0 + (star e1 ⬝ᵥ w) • e1 := by
              dsimp only [Q]; rw [Matrix.add_mulVec, hkb_mv, hkb_mv]
        _ = 0 := by rw [h0w, h1w, zero_smul, zero_smul, add_zero]
    have hφdn_dot : ∀ u v, star (φ_dn u) ⬝ᵥ φ_dn v = ((b u v : ℝ) : ℂ) := fun u v => by
      dsimp only [φ_dn]
      rw [star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, StarJoining.starSm_conjTranspose]
      have hsp_sm : StarJoining.starSp cq L * StarJoining.starSm cq L =
          StarJoining.starSm cq L * StarJoining.starSp cq L + (2 : ℂ) • StarJoining.starSpinComp cq L 2 := by
        have hc := StarJoining.star_comm_Sp_Sm cq L
        exact eq_add_of_sub_eq' hc
      rw [hsp_sm, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hSp_zero v, Matrix.mulVec_zero, zero_add,
        Matrix.smul_mulVec, hφup_Sz v, smul_smul, show (2 : ℂ) * (2 : ℂ)⁻¹ = 1 by norm_num, one_smul,
        hφup_dot u v]
    let J : Bool → Matrix (StarJoining.StarIdx cq L) (Fin 2) ℂ :=
      fun u => Matrix.of fun x j => if j = 0 then φ_up u x else φ_dn u x
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by
      rcases x with ⟨_ | _ | _, h⟩
      · left; rfl
      · right; rfl
      · omega
    have hJv : ∀ (u v : Bool) (i j : Fin 2), ((J u)ᴴ * J v) i j =
        star (fun x => if i = 0 then φ_up u x else φ_dn u x) ⬝ᵥ
          (fun x => if j = 0 then φ_up v x else φ_dn v x) := fun u v i j => by
      rw [Matrix.mul_apply]; rfl
    refine ⟨J, b, hb_diag, hb_symm, hb_ge, ?_, ?_⟩
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      intro u v
      apply Matrix.ext; intro (i : Fin 2) (j : Fin 2)
      change ((J u)ᴴ * J v) i j = (((b u v : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j
      rw [hJv u v i j]
      rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
      · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, mul_one]
        exact hφup_dot u v
      · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, h01, h10, mul_zero]
        exact hup_dn_orth u v
      · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, h10, mul_zero]
        exact hdn_up_orth u v
      · simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, h10, mul_one]
        exact hφdn_dot u v
    · intro u g hg hgle hH E hA
      refine ⟨?_, (hspec u).2.1⟩
      have hP_spec := (hspec u).2.2 hg hgle
      let P := StarJoining.specFilterMat hA g
      let Q := J u * (J u)ᴴ
      have hP_h : P.IsHermitian := StarJoining.specFilterMat_isHermitian hA g
      have hQ_h : Q.IsHermitian := by
        dsimp only [Q]; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hJu_orth : (J u)ᴴ * J u = 1 := by
        apply Matrix.ext; intro (i : Fin 2) (j : Fin 2)
        rw [hJv u u i j]
        rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
        · simp only [Matrix.one_apply, ↓reduceIte]
          have := hφup_dot u u; rw [hb_diag u, Complex.ofReal_one] at this; exact this
        · simp only [Matrix.one_apply, ↓reduceIte, h01, h10]
          exact hup_dn_orth u u
        · simp only [Matrix.one_apply, ↓reduceIte, h10]
          exact hdn_up_orth u u
        · simp only [Matrix.one_apply, ↓reduceIte, h10]
          have := hφdn_dot u u; rw [hb_diag u, Complex.ofReal_one] at this; exact this
      have hQ2 : Q * Q = Q := by
        dsimp only [Q]; calc J u * (J u)ᴴ * (J u * (J u)ᴴ) = J u * ((J u)ᴴ * J u) * (J u)ᴴ := by simp [Matrix.mul_assoc]
          _ = J u * (J u)ᴴ := by rw [hJu_orth, Matrix.mul_one]
      have hQ_tr : Q.trace = (2 : ℂ) := by
        dsimp only [Q]; rw [Matrix.trace_mul_comm, hJu_orth]; simp [Matrix.trace]
      have hPQ : P * Q = Q := by
        have hPJ : P * J u = J u := by
          apply Matrix.ext; intro x (j : Fin 2)
          rw [Matrix.mul_apply]
          rcases hfin2 j with rfl | rfl
          · exact congrFun (hP_fix u hg hA (φ_up u) (hφup_eig u)) x
          · exact congrFun (hP_fix u hg hA (φ_dn u) (hφdn_eig u)) x
        dsimp only [Q]; rw [← Matrix.mul_assoc, hPJ]
      exact (herm_idem_eq_of_sub_trace_zero hP_h hQ_h hP_spec.1 hQ2 hPQ (by
        rw [hP_spec.2, hQ_tr]; simp [StarJoining.CenterKind.groundDim])).symm

/-- The doubled short-star network joining two copies of `c` (contacts `u` and `v`, arm lengths `n`)
    pairwise across all `c.deg` right arm tips! -/
def doubledStarNet (c : StarJoining.CenterKind) (n : ℕ) (hn : 1 ≤ n) (u v : Bool) :
    StarJoining.StarNetwork 2 0 c.deg where
  kind := fun _ => c
  on := fun w => if w.val = 0 then u else v
  armLen := fun _ _ => n
  harmLen := fun _ _ => hn
  wireLen := fun w => w.elim0
  hwireLen := fun w => w.elim0
  joinL := fun r => (Sum.inl ⟨0, r⟩, true)
  joinR := fun r => (Sum.inl ⟨1, r⟩, true)
  hjoin_ne := fun r h => by
    have := congrArg (fun x => match x.1 with | Sum.inl p => p.1.val | Sum.inr _ => 2) h
    norm_num at this
  hjoin_disj := fun a b hab => by
    refine ⟨fun h => hab ?_, fun h => ?_, fun h => ?_, fun h => hab ?_⟩
    · have := congrArg (fun x => match x.1 with | Sum.inl p => p.2 | Sum.inr w => w.elim0) h
      exact this
    · have := congrArg (fun x => match x.1 with | Sum.inl p => p.1.val | Sum.inr _ => 2) h
      norm_num at this
    · have := congrArg (fun x => match x.1 with | Sum.inl p => p.1.val | Sum.inr _ => 2) h
      norm_num at this
    · have := congrArg (fun x => match x.1 with | Sum.inl p => p.2 | Sum.inr w => w.elim0) h
      exact this
  hjoin_not_att := fun _ _ _ => ⟨by simp, by simp⟩

/-- Canonical index equivalence between `(doubledStarNet c n hn u v).Idx` and
    `StarIdx c (fun _ => n) × StarIdx c (fun _ => n)` (independent of `u, v`). -/
def doubledStarEquiv (c : StarJoining.CenterKind) (n : ℕ) (hn : 1 ≤ n) (u v : Bool) :
    (doubledStarNet c n hn u v).Idx ≃
      StarJoining.StarIdx c (fun _ => n) × StarJoining.StarIdx c (fun _ => n) :=
  (doubledStarNet c n hn u v).decompEquiv.trans
    { toFun := fun p => (p.1 0, p.1 1)
      invFun := fun q => (fun w => if w.val = 0 then q.1 else q.2, fun w => w.elim0)
      left_inv := fun ⟨f, g⟩ => Prod.ext
        (funext fun w => by fin_cases w <;> rfl)
        (funext fun w => w.elim0)
      right_inv := fun ⟨_, _⟩ => rfl }

lemma doubledStarNet_H₀_reindex (c : StarJoining.CenterKind) (n : ℕ) (hn : 1 ≤ n) (u v : Bool) :
    Matrix.reindex (doubledStarEquiv c n hn u v) (doubledStarEquiv c n hn u v)
      (doubledStarNet c n hn u v).H₀ =
      kronSum (StarJoining.starHam c u (fun _ => n) (fun _ => hn))
              (StarJoining.starHam c v (fun _ => n) (fun _ => hn)) := by
  let N := doubledStarNet c n hn u v
  let e2 : N.StarsIdx × N.WiresIdx ≃
      StarJoining.StarIdx c (fun _ => n) × StarJoining.StarIdx c (fun _ => n) :=
    { toFun := fun p => (p.1 0, p.1 1)
      invFun := fun q => (fun w => if w.val = 0 then q.1 else q.2, fun w => w.elim0)
      left_inv := fun ⟨f, g⟩ => Prod.ext (funext fun w => by fin_cases w <;> rfl) (funext fun w => w.elim0)
      right_inv := fun ⟨_, _⟩ => rfl }
  have hcomp : Matrix.reindex (doubledStarEquiv c n hn u v) (doubledStarEquiv c n hn u v) N.H₀ =
      Matrix.reindex e2 e2 (Matrix.reindex N.decompEquiv N.decompEquiv N.H₀) := by
    ext x y; rfl
  rw [hcomp, StarJoining.StarNetwork.H₀_reindex_decomp]
  ext ⟨x₀, x₁⟩ ⟨y₀, y₁⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, kronSum, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, StarJoining.depSum, Fin.sum_univ_two,
    StarJoining.depOpAt, Matrix.of_apply, Finset.univ_eq_empty, Finset.sum_empty,
    Matrix.zero_apply, mul_zero, add_zero, e2, Equiv.coe_fn_symm_mk, ↓reduceIte, mul_one]
  have hne01 : ∀ (a₀ a₁ b₀ b₁ : StarJoining.StarIdx c (fun _ => n)),
      ((∀ w : Fin 2, w ≠ 0 → (if w.val = 0 then a₀ else a₁) = (if w.val = 0 then b₀ else b₁)) ↔ a₁ = b₁) ∧
      ((∀ w : Fin 2, w ≠ 1 → (if w.val = 0 then a₀ else a₁) = (if w.val = 0 then b₀ else b₁)) ↔ a₀ = b₀) := by
    intro a₀ a₁ b₀ b₁; constructor
    · constructor
      · intro h; simpa using h 1 (by decide)
      · intro h w hw; fin_cases w
        · exact (hw rfl).elim
        · exact h
    · constructor
      · intro h; simpa using h 0 (by decide)
      · intro h w hw; fin_cases w
        · exact h
        · exact (hw rfl).elim
  dsimp only [N, doubledStarNet]
  simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
  rw [if_congr (hne01 x₀ x₁ y₀ y₁).1 rfl rfl, if_congr (hne01 x₀ x₁ y₀ y₁).2 rfl rfl]
  by_cases h0 : x₀ = y₀ <;> by_cases h1 : x₁ = y₁ <;> simp [h0, h1]

set_option maxHeartbeats 400000 in
private lemma doubledStarNet_bond_reindex (c : StarJoining.CenterKind) (n : ℕ) (hn : 1 ≤ n)
    (u v : Bool) (r : Fin c.deg) (α : Fin 3) :
    let N := doubledStarNet c n hn u v
    let e := doubledStarEquiv c n hn u v
    Matrix.reindex e e
      ((1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
        (StarJoining.nodeOpAt (⟨Sum.inl ⟨0, r⟩, ⟨n - 1, show n - 1 < n by omega⟩⟩ : StarJoining.SegNode N.segLen) (StarJoining.sideTipOp true α) *
         StarJoining.nodeOpAt (⟨Sum.inl ⟨1, r⟩, ⟨n - 1, show n - 1 < n by omega⟩⟩ : StarJoining.SegNode N.segLen) (StarJoining.sideTipOp true α))) =
      (shortStarPiece c n hn).tip r α ⊗ₖ (shortStarPiece c n hn).tip r α := by
  intro N e
  ext ⟨⟨c₀, w₀⟩, ⟨c₁, w₁⟩⟩ ⟨⟨c₀', w₀'⟩, ⟨c₁', w₁'⟩⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    shortStarPiece, StarJoining.nodeOpAt, Matrix.of_apply]
  let nd₀ : StarJoining.SegNode N.segLen := ⟨Sum.inl ⟨0, r⟩, ⟨n - 1, show n - 1 < n by omega⟩⟩
  let nd₁ : StarJoining.SegNode N.segLen := ⟨Sum.inl ⟨1, r⟩, ⟨n - 1, show n - 1 < n by omega⟩⟩
  have hnd_ne : nd₀ ≠ nd₁ := fun h => by
    have := congrArg (fun x : StarJoining.SegNode N.segLen => match x.1 with | Sum.inl p => p.1.val | Sum.inr _ => 2) h
    dsimp only [nd₀, nd₁] at this; norm_num at this
  have hmul : (StarJoining.nodeOpAt nd₀ (rightTipOp α) * StarJoining.nodeOpAt nd₁ (rightTipOp α))
      (e.symm ((c₀, w₀), (c₁, w₁))).2 (e.symm ((c₀', w₀'), (c₁', w₁'))).2 =
      if ∀ z : StarJoining.SegNode N.segLen, z ≠ nd₀ → z ≠ nd₁ →
          (e.symm ((c₀, w₀), (c₁, w₁))).2 z = (e.symm ((c₀', w₀'), (c₁', w₁'))).2 z then
        rightTipOp α ((e.symm ((c₀, w₀), (c₁, w₁))).2 nd₀) ((e.symm ((c₀', w₀'), (c₁', w₁'))).2 nd₀) *
        rightTipOp α ((e.symm ((c₀, w₀), (c₁, w₁))).2 nd₁) ((e.symm ((c₀', w₀'), (c₁', w₁'))).2 nd₁)
      else 0 := by
    let x := (e.symm ((c₀, w₀), (c₁, w₁))).2
    let y := (e.symm ((c₀', w₀'), (c₁', w₁'))).2
    let mid : StarJoining.SegNode N.segLen → CellIdx := Function.update x nd₀ (y nd₀)
    simp only [Matrix.mul_apply, StarJoining.nodeOpAt, Matrix.of_apply]
    rw [Finset.sum_eq_single mid]
    · by_cases hall : ∀ z, z ≠ nd₀ → z ≠ nd₁ → x z = y z
      · rw [ite_eq_left hall]
        have h1 : ∀ z, z ≠ nd₀ → x z = mid z := fun z hz => (Function.update_of_ne hz _ x).symm
        have h2 : ∀ z, z ≠ nd₁ → mid z = y z := fun z hz => by
          dsimp only [mid]
          by_cases hz0 : z = nd₀
          · subst hz0; exact Function.update_self nd₀ (y nd₀) x
          · rw [Function.update_of_ne hz0]; exact hall z hz0 hz
        rw [ite_eq_left h1, ite_eq_left h2]
        dsimp only [mid]
        rw [Function.update_self, Function.update_of_ne hnd_ne.symm]
      · rw [ite_eq_right hall]
        have hnot : ¬ (∀ z, z ≠ nd₁ → mid z = y z) := by
          intro h2; apply hall; intro z hz0 hz1
          have := h2 z hz1; dsimp only [mid] at this; rwa [Function.update_of_ne hz0] at this
        rw [ite_eq_right hnot, mul_zero]
    · intro k _ hk
      by_cases h1 : ∀ z, z ≠ nd₀ → x z = k z
      · by_cases h2 : ∀ z, z ≠ nd₁ → k z = y z
        · exfalso; apply hk; funext z; dsimp only [mid]
          by_cases hz0 : z = nd₀
          · subst hz0; rw [Function.update_self]; exact h2 nd₀ hnd_ne
          · rw [Function.update_of_ne hz0]; exact (h1 z hz0).symm
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · intro h; exact (h (Finset.mem_univ mid)).elim
  change (if (e.symm ((c₀, w₀), (c₁, w₁))).1 = (e.symm ((c₀', w₀'), (c₁', w₁'))).1 then (1 : ℂ) else 0) *
      (StarJoining.nodeOpAt nd₀ (rightTipOp α) * StarJoining.nodeOpAt nd₁ (rightTipOp α))
        (e.symm ((c₀, w₀), (c₁, w₁))).2 (e.symm ((c₀', w₀'), (c₁', w₁'))).2 = _
  rw [hmul]
  have hcore_iff : ((e.symm ((c₀, w₀), (c₁, w₁))).1 = (e.symm ((c₀', w₀'), (c₁', w₁'))).1) ↔ (c₀ = c₀' ∧ c₁ = c₁') := by
    constructor
    · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h0, h1⟩; funext w; fin_cases w <;> assumption
  have hcell_iff : (∀ z : StarJoining.SegNode N.segLen, z ≠ nd₀ → z ≠ nd₁ →
        (e.symm ((c₀, w₀), (c₁, w₁))).2 z = (e.symm ((c₀', w₀'), (c₁', w₁'))).2 z) ↔
      ((∀ z : StarJoining.StarNode c (fun _ => n), z ≠ ⟨r, ⟨n - 1, show n - 1 < n by omega⟩⟩ → w₀ z = w₀' z) ∧
       (∀ z : StarJoining.StarNode c (fun _ => n), z ≠ ⟨r, ⟨n - 1, show n - 1 < n by omega⟩⟩ → w₁ z = w₁' z)) := by
    constructor
    · intro h; constructor
      · intro ⟨r', i'⟩ hne
        exact h ⟨Sum.inl ⟨0, r'⟩, i'⟩
          (fun heq => hne (by dsimp only [nd₀] at heq; cases heq; rfl))
          (fun heq => by have := congrArg (fun x : StarJoining.SegNode N.segLen =>
            match x.1 with | Sum.inl p => p.1.val | Sum.inr _ => 2) heq; dsimp only [nd₁] at this; norm_num at this)
      · intro ⟨r', i'⟩ hne
        exact h ⟨Sum.inl ⟨1, r'⟩, i'⟩
          (fun heq => by have := congrArg (fun x : StarJoining.SegNode N.segLen =>
            match x.1 with | Sum.inl p => p.1.val | Sum.inr _ => 2) heq; dsimp only [nd₀] at this; norm_num at this)
          (fun heq => hne (by dsimp only [nd₁] at heq; cases heq; rfl))
    · rintro ⟨h0, h1⟩ ⟨s, i⟩ hne0 hne1
      cases s with
      | inr w => exact w.elim0
      | inl vr =>
        rcases vr with ⟨w, r'⟩; fin_cases w
        · exact h0 ⟨r', i⟩ (fun heq => hne0 (by dsimp only [nd₀]; cases heq; rfl))
        · exact h1 ⟨r', i⟩ (fun heq => hne1 (by dsimp only [nd₁]; cases heq; rfl))
  have he_nd0 : (e.symm ((c₀, w₀), (c₁, w₁))).2 nd₀ = w₀ ⟨r, ⟨n - 1, show n - 1 < n by omega⟩⟩ := rfl
  have he_nd0' : (e.symm ((c₀', w₀'), (c₁', w₁'))).2 nd₀ = w₀' ⟨r, ⟨n - 1, show n - 1 < n by omega⟩⟩ := rfl
  have he_nd1 : (e.symm ((c₀, w₀), (c₁, w₁))).2 nd₁ = w₁ ⟨r, ⟨n - 1, show n - 1 < n by omega⟩⟩ := rfl
  have he_nd1' : (e.symm ((c₀', w₀'), (c₁', w₁'))).2 nd₁ = w₁' ⟨r, ⟨n - 1, show n - 1 < n by omega⟩⟩ := rfl
  simp only [hcore_iff, hcell_iff, he_nd0, he_nd0', he_nd1, he_nd1']
  have hite_mul : ∀ (p₀ p₁ q₀ q₁ : Prop) [Decidable p₀] [Decidable p₁] [Decidable q₀] [Decidable q₁]
      (a₀ a₁ : ℂ),
      (if p₀ ∧ p₁ then (1 : ℂ) else 0) * (if q₀ ∧ q₁ then a₀ * a₁ else 0) =
        ((if p₀ then (1 : ℂ) else 0) * (if q₀ then a₀ else 0)) *
        ((if p₁ then (1 : ℂ) else 0) * (if q₁ then a₁ else 0)) := by
    intro p₀ p₁ q₀ q₁ _ _ _ _ a₀ a₁
    by_cases hp0 : p₀ <;> by_cases hp1 : p₁ <;> by_cases hq0 : q₀ <;> by_cases hq1 : q₁ <;>
      simp [hp0, hp1, hq0, hq1]
  exact hite_mul _ _ _ _ _ _

lemma doubledStarNet_H₁_reindex (c : StarJoining.CenterKind) (n : ℕ) (hn : 1 ≤ n) (u v : Bool) :
    Matrix.reindex (doubledStarEquiv c n hn u v) (doubledStarEquiv c n hn u v)
      (doubledStarNet c n hn u v).H₁ =
      doubledHam2 (shortStarPiece c n hn) u v := by
  let N := doubledStarNet c n hn u v
  let e := doubledStarEquiv c n hn u v
  have hre_add : ∀ A B : Matrix N.Idx N.Idx ℂ,
      Matrix.reindex e e (A + B) = Matrix.reindex e e A + Matrix.reindex e e B := fun A B => by
    ext _ _; simp
  have hre_sum : ∀ {ι' : Type} [Fintype ι'] (f : ι' → Matrix N.Idx N.Idx ℂ),
      Matrix.reindex e e (∑ i : ι', f i) = ∑ i : ι', Matrix.reindex e e (f i) := fun f => by
    ext _ _; simp [Matrix.sum_apply]
  have hH₁ : N.H₁ = N.H₀ + ∑ r : Fin c.deg,
      (1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
        StarJoining.nodeBond (⟨Sum.inl ⟨0, r⟩, ⟨n - 1, show n - 1 < n by omega⟩⟩ : StarJoining.SegNode N.segLen)
          (⟨Sum.inl ⟨1, r⟩, ⟨n - 1, show n - 1 < n by omega⟩⟩ : StarJoining.SegNode N.segLen) true true := rfl
  rw [hH₁, hre_add, doubledStarNet_H₀_reindex]
  unfold doubledHam2
  refine congrArg₂ (· + ·) rfl ?_
  rw [hre_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold StarJoining.nodeBond
  have hkr_sum : (1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
      (∑ α : Fin 3,
        StarJoining.nodeOpAt (⟨Sum.inl ⟨0, r⟩, ⟨n - 1, show n - 1 < n by omega⟩⟩ : StarJoining.SegNode N.segLen) (StarJoining.sideTipOp true α) *
        StarJoining.nodeOpAt (⟨Sum.inl ⟨1, r⟩, ⟨n - 1, show n - 1 < n by omega⟩⟩ : StarJoining.SegNode N.segLen) (StarJoining.sideTipOp true α)) =
      ∑ α : Fin 3, (1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
        (StarJoining.nodeOpAt (⟨Sum.inl ⟨0, r⟩, ⟨n - 1, show n - 1 < n by omega⟩⟩ : StarJoining.SegNode N.segLen) (StarJoining.sideTipOp true α) *
         StarJoining.nodeOpAt (⟨Sum.inl ⟨1, r⟩, ⟨n - 1, show n - 1 < n by omega⟩⟩ : StarJoining.SegNode N.segLen) (StarJoining.sideTipOp true α)) := by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply, Finset.mul_sum]
  rw [hkr_sum, hre_sum]
  refine Finset.sum_congr rfl fun α _ => doubledStarNet_bond_reindex c n hn u v r α

set_option maxHeartbeats 600000 in
lemma doubledStarNet_rotX_comm_globalW (c : StarJoining.CenterKind) (n : ℕ) (hn : 1 ≤ n)
    (u v : Bool)
    (W_N : Matrix (doubledStarNet c n hn u v).Idx (doubledStarNet c n hn u v).Idx ℂ)
    (hW_spin : (doubledStarNet c n hn u v).totSpin 0 * W_N = W_N * (doubledStarNet c n hn u v).totSpin 0) :
    let e := doubledStarEquiv c n hn u v
    let W_dbl := Matrix.reindex e e W_N
    (starRotX c n ⊗ₖ starRotX c n) * W_dbl = W_dbl * (starRotX c n ⊗ₖ starRotX c n) := by
  intro e W_dbl
  cases c with
  | block k hk1 hk2 =>
    simp [starRotX]
  | qubit d hd1 hd3 =>
    let cq := StarJoining.CenterKind.qubit d hd1 hd3
    let _ : DecidableEq (StarJoining.StarIdx cq (fun _ => n)) := instDecidableEqStarIdx cq (fun _ => n)
    let N := doubledStarNet cq n hn u v
    let Sx : Matrix (StarJoining.StarIdx cq (fun _ => n) × StarJoining.StarIdx cq (fun _ => n))
        (StarJoining.StarIdx cq (fun _ => n) × StarJoining.StarIdx cq (fun _ => n)) ℂ :=
      Matrix.reindex e e (N.totSpin 0)
    have hSx_herm : Sx.IsHermitian := by
      dsimp only [Sx]
      rw [Matrix.IsHermitian, Matrix.reindex_apply, Matrix.conjTranspose_submatrix]
      have hN_h : (N.totSpin 0).IsHermitian := by
        unfold StarJoining.StarNetwork.totSpin StarJoining.SegNetwork.totSpin StarJoining.StarNetwork.toSegNetwork
        exact kronSum_isHermitian (StarJoining.depSum_isHermitian fun w => (N.kind w).coreSpinComp_isHermitian 0)
          (StarJoining.nodeSpinComp_isHermitian _ 0)
      rw [hN_h.eq]
    have hSx_comm : Sx * W_dbl = W_dbl * Sx := by
      have hre_mul : ∀ A B : Matrix N.Idx N.Idx ℂ,
          Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := fun A B => by
        simp only [Matrix.reindex_apply]; exact (Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm).symm
      change Matrix.reindex e e (N.totSpin 0) * Matrix.reindex e e W_N =
        Matrix.reindex e e W_N * Matrix.reindex e e (N.totSpin 0)
      rw [← hre_mul, ← hre_mul, hW_spin]
    -- Show `starRotX cq n ⊗ₖ starRotX cq n = hermFunGen hSx_herm (fun x => Real.cos (Real.pi * x))`!
    have hU2_sX : rotXDiagU2ᴴ * spinHalfX * rotXDiagU2 =
        Matrix.diagonal (fun a : Fin 2 => if a = 0 then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹) := by
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, inv_sqrt2_sq_local]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotXDiagU2, spinHalfX, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | done | (ring_nf; rw [hsq]; ring)
    have hU2_rX : rotXDiagU2ᴴ * StarJoining.rotXHalf * rotXDiagU2 =
        Matrix.diagonal (fun a : Fin 2 => if a = 0 then Complex.I else -Complex.I) := by
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, inv_sqrt2_sq_local]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotXDiagU2, StarJoining.rotXHalf, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | done | (ring_nf; rw [hsq]; ring)
    have hU3_sX : rotXDiagU3ᴴ * spin1X * rotXDiagU3 = Matrix.diagonal (fun d : Fin 3 => ((1 - (d.val : ℤ) : ℤ) : ℂ)) := by
      have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, inv_sqrt2_sq_local]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotXDiagU3, spin1X, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]
      all_goals ring_nf
      all_goals simp [hsq2]
    have hU3_rX : rotXDiagU3ᴴ * StarJoining.rotXOne * rotXDiagU3 = Matrix.diagonal (fun d : Fin 3 => if d.val = 1 then (1 : ℂ) else -1) := by
      have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, inv_sqrt2_sq_local]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotXDiagU3, StarJoining.rotXOne, Matrix.mul_apply, Fin.sum_univ_three, map_ofNat]
      all_goals ring_nf
      all_goals simp [hsq2]
      all_goals norm_num
    let Uc : Matrix CellIdx CellIdx ℂ := rotXDiagU2 ⊗ₖ (rotXDiagU3 ⊗ₖ rotXDiagU2)
    have hUc1 : Uc * Ucᴴ = 1 := by
      dsimp only [Uc]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, rotXDiagU2_unit.1, rotXDiagU3_unit.1,
        Matrix.one_kronecker_one, Matrix.one_kronecker_one]
    have hUc2 : Ucᴴ * Uc = 1 := by
      dsimp only [Uc]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, rotXDiagU2_unit.2, rotXDiagU3_unit.2,
        Matrix.one_kronecker_one, Matrix.one_kronecker_one]
    let mCell : CellIdx → ℤ := fun ⟨a, d, b⟩ => (if a = 0 then 0 else -1) + (1 - (d.val : ℤ)) + (if b = 0 then 1 else 0)
    have hUc_sX : Ucᴴ * StarJoining.cellSpinComp 0 * Uc = Matrix.diagonal (fun c => ((mCell c : ℝ) : ℂ)) := by
      have hcs : StarJoining.cellSpinComp 0 =
          (spinHalfX ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) +
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (spin1X ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) +
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ spinHalfX)) := by
        have hhalf : ((2 : ℂ)⁻¹) • (spinHalfSp + spinHalfSm) = spinHalfX := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [spinHalfSp, spinHalfSm, spinHalfX]
        have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * (2 : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
          have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
          field_simp [hne]; rw [sq]; exact hsq
        have hone : ((2 : ℂ)⁻¹) • (spin1Sp + spin1Sm) = spin1X := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [spin1Sp, spin1Sm, spin1X, mul_comm (2 : ℂ)⁻¹, hs2]
        change StarJoining.cellSx = _
        unfold StarJoining.cellSx cellSp cellSm
        ext ⟨a, d, b⟩ ⟨a', d', b'⟩
        have h1 := congrFun (congrFun hhalf a) a'
        have h2 := congrFun (congrFun hone d) d'
        have h3 := congrFun (congrFun hhalf b) b'
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, smul_eq_mul] at h1 h2 h3 ⊢
        linear_combination h1 * ((1 : Matrix (Fin 3) (Fin 3) ℂ) d d' * (1 : Matrix (Fin 2) (Fin 2) ℂ) b b') +
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) a a' * (h2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) b b')) +
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) a a' * ((1 : Matrix (Fin 3) (Fin 3) ℂ) d d' * h3))
      rw [hcs]
      dsimp only [Uc]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp only [Matrix.mul_one, rotXDiagU2_unit.2, rotXDiagU3_unit.2, hU2_sX, hU3_sX]
      ext ⟨a, d, b⟩ ⟨a', d', b'⟩
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, mCell]
      by_cases ha : a = a' <;> by_cases hd : d = d' <;> by_cases hb : b = b'
      · subst ha; subst hd; subst hb
        fin_cases a <;> fin_cases d <;> fin_cases b <;> norm_num
      · simp [ha, hd, hb]
      · simp [ha, hd, hb]
      · simp [ha, hd, hb]
      · simp [ha, hd, hb]
      · simp [ha, hd, hb]
      · simp [ha, hd, hb]
      · simp [ha, hd, hb]
    have hUc_rX : Ucᴴ * StarJoining.cellRotX * Uc = Matrix.diagonal (fun c => ((-1 : ℂ) ^ (mCell c))) := by
      dsimp only [Uc, StarJoining.cellRotX]
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hU2_rX, hU3_rX]
      ext ⟨a, d, b⟩ ⟨a', d', b'⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.mk.injEq, mCell]
      by_cases ha : a = a' <;> by_cases hd : d = d' <;> by_cases hb : b = b'
      · subst ha; subst hd; subst hb
        fin_cases a <;> fin_cases d <;> fin_cases b <;> norm_num
      · simp [ha, hd, hb]
      · simp [ha, hd, hb]
      · simp [ha, hd, hb]
      · simp [ha, hd, hb]
      · simp [ha, hd, hb]
      · simp [ha, hd, hb]
      · simp [ha, hd, hb]
    let Us : Matrix (StarJoining.StarIdx cq (fun _ => n)) (StarJoining.StarIdx cq (fun _ => n)) ℂ :=
      rotXDiagU2 ⊗ₖ StarJoining.nodeKron (fun _ : StarJoining.StarNode cq (fun _ => n) => Uc)
    let U_all := Us ⊗ₖ Us
    have hUs1 : Us * Usᴴ = 1 := by
      dsimp only [Us]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, rotXDiagU2_unit.1,
        StarJoining.nodeKron_conjTranspose, StarJoining.nodeKron_mul,
        show (fun _ : StarJoining.StarNode cq (fun _ => n) => Uc * Ucᴴ) = fun _ => 1 from funext fun _ => hUc1,
        StarJoining.nodeKron_one, Matrix.one_kronecker_one]
    have hUs2 : Usᴴ * Us = 1 := by
      dsimp only [Us]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, rotXDiagU2_unit.2,
        StarJoining.nodeKron_conjTranspose, StarJoining.nodeKron_mul,
        show (fun _ : StarJoining.StarNode cq (fun _ => n) => Ucᴴ * Uc) = fun _ => 1 from funext fun _ => hUc2,
        StarJoining.nodeKron_one, Matrix.one_kronecker_one]
    have hUall1 : U_all * U_allᴴ = 1 := by
      dsimp only [U_all]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUs1, Matrix.one_kronecker_one]
    have hUall2 : U_allᴴ * U_all = 1 := by
      dsimp only [U_all]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUs2, Matrix.one_kronecker_one]
    let mTot : (StarJoining.StarIdx cq (fun _ => n) × StarJoining.StarIdx cq (fun _ => n)) → ℤ :=
      fun ⟨⟨q₀, w₀⟩, ⟨q₁, w₁⟩⟩ =>
        (if q₀ = 0 then 0 else -1) + (if q₁ = 0 then 1 else 0) +
        (∑ z, mCell (w₀ z)) + (∑ z, mCell (w₁ z))
    have hSx_eq : Sx = kronSum (StarJoining.starSpinComp cq (fun _ => n) 0)
        (StarJoining.starSpinComp cq (fun _ => n) 0) := by
      have hN_spin : (N.totSpin 0 : Matrix N.Idx N.Idx ℂ) =
          ((StarJoining.depSum (fun w : Fin 2 => (N.kind w).coreSpinComp 0)) ⊗ₖ
            (1 : Matrix (StarJoining.SegNode N.segLen → CellIdx) (StarJoining.SegNode N.segLen → CellIdx) ℂ)) +
          ((1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
            StarJoining.nodeSpinComp (StarJoining.SegNode N.segLen) 0) := rfl
      ext ⟨⟨q₀, w₀⟩, ⟨q₁, w₁⟩⟩ ⟨⟨q₀', w₀'⟩, ⟨q₁', w₁'⟩⟩
      change (N.totSpin 0 : Matrix N.Idx N.Idx ℂ) (e.symm ((q₀, w₀), (q₁, w₁))) (e.symm ((q₀', w₀'), (q₁', w₁'))) = _
      rw [hN_spin]
      simp only [StarJoining.starSpinComp, kronSum, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        StarJoining.depSum, Fin.sum_univ_two, StarJoining.depOpAt, StarJoining.nodeSpinComp,
        StarJoining.nodeOpAt, Matrix.sum_apply, Matrix.of_apply, Prod.mk.injEq]
      have hW0 : (∑ nd : StarJoining.SegNode N.segLen,
          if ∀ z, z ≠ nd → (e.symm ((q₀, w₀), (q₁, w₁))).2 z = (e.symm ((q₀', w₀'), (q₁', w₁'))).2 z then
            StarJoining.cellSpinComp 0 ((e.symm ((q₀, w₀), (q₁, w₁))).2 nd) ((e.symm ((q₀', w₀'), (q₁', w₁'))).2 nd)
          else 0) =
        (if w₁ = w₁' then ∑ z : StarJoining.StarNode cq (fun _ => n),
          if ∀ z', z' ≠ z → w₀ z' = w₀' z' then StarJoining.cellSpinComp 0 (w₀ z) (w₀' z) else 0 else 0) +
        (if w₀ = w₀' then ∑ z : StarJoining.StarNode cq (fun _ => n),
          if ∀ z', z' ≠ z → w₁ z' = w₁' z' then StarJoining.cellSpinComp 0 (w₁ z) (w₁' z) else 0 else 0) := by
        rw [Fintype.sum_sigma, Fintype.sum_sum_type, Finset.univ_eq_empty (α := Fin 0), Finset.sum_empty, add_zero,
          Fintype.sum_sigma, Fin.sum_univ_two]
        refine congrArg₂ (· + ·) ?_ ?_
        · rw [Fintype.sum_sigma]
          by_cases hw1 : w₁ = w₁'
          · rw [ite_eq_left hw1]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
            have hiff : (∀ z : StarJoining.SegNode N.segLen, z ≠ ⟨Sum.inl ⟨0, r⟩, i⟩ →
                (e.symm ((q₀, w₀), (q₁, w₁))).2 z = (e.symm ((q₀', w₀'), (q₁', w₁'))).2 z) ↔
                (∀ z' : StarJoining.StarNode cq (fun _ => n), z' ≠ ⟨r, i⟩ → w₀ z' = w₀' z') := by
              constructor
              · intro h ⟨r', i'⟩ hne; exact h ⟨Sum.inl ⟨0, r'⟩, i'⟩ (fun heq => hne (by cases heq; rfl))
              · intro h ⟨s, i'⟩ hne; cases s with
                | inr ww => exact ww.elim0
                | inl vr =>
                  rcases vr with ⟨v', r'⟩
                  fin_cases v'
                  · exact h ⟨r', i'⟩ (fun heq => hne (by cases heq; rfl))
                  · exact congrFun hw1 ⟨r', i'⟩
            simp only [hiff]; rfl
          · rw [ite_eq_right hw1]
            refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun i _ => ?_
            have hnot : ¬ (∀ z : StarJoining.SegNode N.segLen, z ≠ ⟨Sum.inl ⟨0, r⟩, i⟩ →
                (e.symm ((q₀, w₀), (q₁, w₁))).2 z = (e.symm ((q₀', w₀'), (q₁', w₁'))).2 z) := by
              intro h; apply hw1; funext ⟨r', i'⟩
              exact h ⟨Sum.inl ⟨1, r'⟩, i'⟩ (fun heq => by
                have := congrArg (fun x : StarJoining.SegNode N.segLen =>
                  match x.1 with | Sum.inl p => p.1.val | Sum.inr _ => 2) heq; norm_num at this)
            rw [ite_eq_right hnot]
        · rw [Fintype.sum_sigma]
          by_cases hw0 : w₀ = w₀'
          · rw [ite_eq_left hw0]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
            have hiff : (∀ z : StarJoining.SegNode N.segLen, z ≠ ⟨Sum.inl ⟨1, r⟩, i⟩ →
                (e.symm ((q₀, w₀), (q₁, w₁))).2 z = (e.symm ((q₀', w₀'), (q₁', w₁'))).2 z) ↔
                (∀ z' : StarJoining.StarNode cq (fun _ => n), z' ≠ ⟨r, i⟩ → w₁ z' = w₁' z') := by
              constructor
              · intro h ⟨r', i'⟩ hne; exact h ⟨Sum.inl ⟨1, r'⟩, i'⟩ (fun heq => hne (by cases heq; rfl))
              · intro h ⟨s, i'⟩ hne; cases s with
                | inr ww => exact ww.elim0
                | inl vr =>
                  rcases vr with ⟨v', r'⟩
                  fin_cases v'
                  · exact congrFun hw0 ⟨r', i'⟩
                  · exact h ⟨r', i'⟩ (fun heq => hne (by cases heq; rfl))
            simp only [hiff]; rfl
          · rw [ite_eq_right hw0]
            refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun i _ => ?_
            have hnot : ¬ (∀ z : StarJoining.SegNode N.segLen, z ≠ ⟨Sum.inl ⟨1, r⟩, i⟩ →
                (e.symm ((q₀, w₀), (q₁, w₁))).2 z = (e.symm ((q₀', w₀'), (q₁', w₁'))).2 z) := by
              intro h; apply hw0; funext ⟨r', i'⟩
              exact h ⟨Sum.inl ⟨0, r'⟩, i'⟩ (fun heq => by
                have := congrArg (fun x : StarJoining.SegNode N.segLen =>
                  match x.1 with | Sum.inl p => p.1.val | Sum.inr _ => 2) heq; norm_num at this)
            rw [ite_eq_right hnot]
      have hcore_eq : ((e.symm ((q₀, w₀), (q₁, w₁))).1 = (e.symm ((q₀', w₀'), (q₁', w₁'))).1) ↔ (q₀ = q₀' ∧ q₁ = q₁') := by
        constructor
        · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
        · rintro ⟨h0, h1⟩; funext w; fin_cases w <;> assumption
      have hcell_eq : ((e.symm ((q₀, w₀), (q₁, w₁))).2 = (e.symm ((q₀', w₀'), (q₁', w₁'))).2) ↔ (w₀ = w₀' ∧ w₁ = w₁') := by
        constructor
        · intro h; exact ⟨funext fun ⟨r, i⟩ => congrFun h ⟨Sum.inl ⟨0, r⟩, i⟩,
                          funext fun ⟨r, i⟩ => congrFun h ⟨Sum.inl ⟨1, r⟩, i⟩⟩
        · rintro ⟨h0, h1⟩; funext ⟨s, i⟩; cases s with
          | inr ww => exact ww.elim0
          | inl vr =>
            rcases vr with ⟨v', r'⟩
            fin_cases v'
            · exact congrFun h0 ⟨r', i⟩
            · exact congrFun h1 ⟨r', i⟩
      have hq0_iff : (∀ w : Fin 2, w ≠ 0 → (e.symm ((q₀, w₀), (q₁, w₁))).1 w = (e.symm ((q₀', w₀'), (q₁', w₁'))).1 w) ↔ q₁ = q₁' := by
        constructor
        · intro h; exact h 1 (by decide)
        · intro h w hw; fin_cases w
          · exact (hw rfl).elim
          · exact h
      have hq1_iff : (∀ w : Fin 2, w ≠ 1 → (e.symm ((q₀, w₀), (q₁, w₁))).1 w = (e.symm ((q₀', w₀'), (q₁', w₁'))).1 w) ↔ q₀ = q₀' := by
        constructor
        · intro h; exact h 0 (by decide)
        · intro h w hw; fin_cases w
          · exact h
          · exact (hw rfl).elim
      have he0 : (e.symm ((q₀, w₀), (q₁, w₁))).1 0 = q₀ := rfl
      have he0' : (e.symm ((q₀', w₀'), (q₁', w₁'))).1 0 = q₀' := rfl
      have he1 : (e.symm ((q₀, w₀), (q₁, w₁))).1 1 = q₁ := rfl
      have he1' : (e.symm ((q₀', w₀'), (q₁', w₁'))).1 1 = q₁' := rfl
      have hN0 : (N.kind 0).coreSpinComp 0 q₀ q₀' = cq.coreSpinComp 0 q₀ q₀' := rfl
      have hN1 : (N.kind 1).coreSpinComp 0 q₁ q₁' = cq.coreSpinComp 0 q₁ q₁' := rfl
      simp only [hq0_iff, hq1_iff, hcore_eq, hcell_eq, hW0, he0, he0', he1, he1', hN0, hN1]
      by_cases hq0 : q₀ = q₀' <;> by_cases hq1 : q₁ = q₁' <;> by_cases hw0 : w₀ = w₀' <;> by_cases hw1 : w₁ = w₁' <;>
        simp only [hq0, hq1, hw0, hw1, ↓reduceIte, and_true, and_false,
          mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]
      ring
    have hUs_starSx : Usᴴ * StarJoining.starSpinComp cq (fun _ => n) 0 * Us =
        Matrix.diagonal (fun ⟨q, w⟩ => (((if q = 0 then (2 : ℝ)⁻¹ else -(2 : ℝ)⁻¹) + ∑ z, (mCell (w z) : ℝ) : ℝ) : ℂ)) := by
      unfold StarJoining.starSpinComp kronSum StarJoining.nodeSpinComp
      dsimp only [Us]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.mul_one, rotXDiagU2_unit.2,
        StarJoining.nodeKron_conjTranspose, StarJoining.nodeKron_mul,
        show (fun _ : StarJoining.StarNode cq (fun _ => n) => Ucᴴ * Uc) = fun _ => 1 from funext fun _ => hUc2,
        StarJoining.nodeKron_one]
      have hcore : rotXDiagU2ᴴ * cq.coreSpinComp 0 * rotXDiagU2 =
          Matrix.diagonal (fun a : Fin 2 => if a = 0 then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹) := hU2_sX
      have hcells : StarJoining.nodeKron (fun _ : StarJoining.StarNode cq (fun _ => n) => Ucᴴ) *
          (∑ z, StarJoining.nodeOpAt z (StarJoining.cellSpinComp 0)) *
          StarJoining.nodeKron (fun _ : StarJoining.StarNode cq (fun _ => n) => Uc) =
          Matrix.diagonal (fun w => ∑ z, ((mCell (w z) : ℝ) : ℂ)) := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        have h1 : ∀ z : StarJoining.StarNode cq (fun _ => n),
            StarJoining.nodeKron (fun _ => Ucᴴ) * StarJoining.nodeOpAt z (StarJoining.cellSpinComp 0) *
              StarJoining.nodeKron (fun _ => Uc) =
            StarJoining.nodeOpAt z (Matrix.diagonal (fun c => ((mCell c : ℝ) : ℂ))) := fun z => by
          have := StarJoining.nodeKron_conj_nodeOpAt (fun _ : StarJoining.StarNode cq (fun _ => n) => Ucᴴ)
            (fun _ => by rw [conjTranspose_conjTranspose]; exact hUc2) z (StarJoining.cellSpinComp 0)
          rw [StarJoining.nodeKron_conjTranspose] at this
          simpa [conjTranspose_conjTranspose, hUc_sX] using this
        simp_rw [h1]
        ext w w'; simp only [Matrix.sum_apply, StarJoining.nodeOpAt, Matrix.of_apply, Matrix.diagonal_apply]
        by_cases hww : w = w'
        · subst hww; simp
        · rw [ite_eq_right hww]
          refine Finset.sum_eq_zero fun z _ => ?_
          by_cases hne : ∀ z', z' ≠ z → w z' = w' z'
          · have hzw : w z ≠ w' z := fun hz => hww (funext fun z' => by
              by_cases h : z' = z
              · subst h; exact hz
              · exact hne z' h)
            simp [hzw]
          · simp [hne]
      rw [hcore, hcells]
      ext ⟨q, w⟩ ⟨q', w'⟩
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hq : q = q' <;> by_cases hw : w = w'
      · subst hq; subst hw; simp only [and_self, ↓reduceIte, mul_one, one_mul, Complex.ofReal_add, Complex.ofReal_sum]
        fin_cases q <;> simp
      · simp [hq, hw]
      · simp [hq, hw]
      · simp [hq, hw]
    have hUs_starRX : Usᴴ * starRotX cq n * Us =
        Matrix.diagonal (fun ⟨q, w⟩ => (if q = 0 then Complex.I else -Complex.I) * ∏ z, (-1 : ℂ) ^ (mCell (w z))) := by
      dsimp only [Us, starRotX]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        hU2_rX, StarJoining.nodeKron_conjTranspose, StarJoining.nodeKron_mul, StarJoining.nodeKron_mul]
      have h1 : (fun _ : StarJoining.StarNode cq (fun _ => n) => Ucᴴ * StarJoining.cellRotX * Uc) =
          fun _ => Matrix.diagonal (fun c => (-1 : ℂ) ^ (mCell c)) := funext fun _ => hUc_rX
      rw [h1]
      ext ⟨q, w⟩ ⟨q', w'⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, StarJoining.nodeKron, Matrix.of_apply, Prod.mk.injEq]
      by_cases hq : q = q' <;> by_cases hw : w = w'
      · subst hq; subst hw; simp
      · rw [ite_eq_right (fun h : q = q' ∧ w = w' => hw h.2)]
        have h0 : (∏ z : StarJoining.StarNode cq (fun _ => n), if w z = w' z then (-1 : ℂ) ^ (mCell (w z)) else 0) = 0 := by
          have hex : ∃ z, w z ≠ w' z := by by_contra hall; push Not at hall; exact hw (funext hall)
          obtain ⟨z, hz⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ z) (ite_eq_right hz)
        rw [h0, mul_zero]
      · simp [hq]
      · simp [hq]
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by
      rcases x with ⟨_ | _ | _, h⟩
      · left; rfl
      · right; rfl
      · omega
    have hDiag_Sx : U_allᴴ * Sx * U_all = Matrix.diagonal (fun p => ((mTot p : ℝ) : ℂ)) := by
      rw [hSx_eq]; unfold kronSum; dsimp only [U_all]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, hUs2, hUs_starSx]
      ext ⟨⟨q₀, w₀⟩, ⟨q₁, w₁⟩⟩ ⟨⟨q₀', w₀'⟩, ⟨q₁', w₁'⟩⟩
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq, mTot]
      by_cases h0 : q₀ = q₀' ∧ w₀ = w₀' <;> by_cases h1 : q₁ = q₁' ∧ w₁ = w₁'
      · rcases h0 with ⟨rfl, rfl⟩; rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, mul_one, one_mul]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        rcases hfin2 q₀ with rfl | rfl <;> rcases hfin2 q₁ with rfl | rfl
        · simp only [↓reduceIte]; push_cast; ring
        · simp only [↓reduceIte, h10]; push_cast; ring
        · simp only [↓reduceIte, h10]; push_cast; ring
        · simp only [h10, ↓reduceIte]; push_cast; ring
      · simp [h0, h1]
      · simp [h0, h1]
      · simp [h0, h1]
    have hDiag_RX : U_allᴴ * (starRotX cq n ⊗ₖ starRotX cq n) * U_all =
        Matrix.diagonal (fun p => ((Real.cos (Real.pi * (mTot p : ℝ)) : ℝ) : ℂ)) := by
      dsimp only [U_all]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hUs_starRX]
      ext ⟨⟨q₀, w₀⟩, ⟨q₁, w₁⟩⟩ ⟨⟨q₀', w₀'⟩, ⟨q₁', w₁'⟩⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Prod.mk.injEq, mTot]
      by_cases h0 : q₀ = q₀' ∧ w₀ = w₀' <;> by_cases h1 : q₁ = q₁' ∧ w₁ = w₁'
      · rcases h0 with ⟨rfl, rfl⟩; rcases h1 with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        have hcos : ∀ z : ℤ, ((Real.cos (Real.pi * (z : ℝ)) : ℝ) : ℂ) = (-1 : ℂ) ^ z := fun z => by
          rw [mul_comm, Real.cos_int_mul_pi, Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one]
        rw [hcos]
        have hprod_z : ∀ (s : Finset (StarJoining.StarNode cq (fun _ => n)))
            (f : StarJoining.StarNode cq (fun _ => n) → ℤ),
            ∏ z ∈ s, (-1 : ℂ) ^ (f z) = (-1 : ℂ) ^ (∑ z ∈ s, f z) := fun s f => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ih]
        rw [hprod_z, hprod_z, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have hz0 : (-1 : ℂ) ^ (0 : ℤ) = 1 := rfl
        have hz1 : (-1 : ℂ) ^ (1 : ℤ) = -1 := by norm_num
        have hzm1 : (-1 : ℂ) ^ (-1 : ℤ) = -1 := by norm_num
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        rcases hfin2 q₀ with rfl | rfl <;> rcases hfin2 q₁ with rfl | rfl
        · simp only [↓reduceIte, hz0, hz1]
          linear_combination ((-1 : ℂ) ^ (∑ z, mCell (w₀ z)) * (-1 : ℂ) ^ (∑ z, mCell (w₁ z))) * hI2
        · simp only [↓reduceIte, h10, hz0]
          linear_combination (-1 : ℂ) * ((-1 : ℂ) ^ (∑ z, mCell (w₀ z)) * (-1 : ℂ) ^ (∑ z, mCell (w₁ z))) * hI2
        · simp only [↓reduceIte, h10, hz1, hzm1]
          linear_combination (-1 : ℂ) * ((-1 : ℂ) ^ (∑ z, mCell (w₀ z)) * (-1 : ℂ) ^ (∑ z, mCell (w₁ z))) * hI2
        · simp only [↓reduceIte, h10, hz0, hzm1]
          linear_combination ((-1 : ℂ) ^ (∑ z, mCell (w₀ z)) * (-1 : ℂ) ^ (∑ z, mCell (w₁ z))) * hI2
      · simp [h0, h1]
      · simp [h0, h1]
      · simp [h0, h1]
    have hRX_eq : starRotX cq n ⊗ₖ starRotX cq n = hermFunGen hSx_herm (fun x => Real.cos (Real.pi * x)) := by
      set V : Matrix (StarJoining.StarIdx cq (fun _ => n) × StarJoining.StarIdx cq (fun _ => n))
          (StarJoining.StarIdx cq (fun _ => n) × StarJoining.StarIdx cq (fun _ => n)) ℂ :=
        hSx_herm.eigenvectorUnitary.1
      have hV1 : V * Vᴴ = 1 := Unitary.coe_mul_star_self hSx_herm.eigenvectorUnitary
      have hV2 : Vᴴ * V = 1 := Unitary.coe_star_mul_self hSx_herm.eigenvectorUnitary
      set M : Matrix _ _ ℂ := Vᴴ * U_all
      have hMD : M * Matrix.diagonal (fun p => ((mTot p : ℝ) : ℂ)) =
          Matrix.diagonal (fun p => ((hSx_herm.eigenvalues p : ℝ) : ℂ)) * M := by
        have hSx_U : Sx = U_all * Matrix.diagonal (fun p => ((mTot p : ℝ) : ℂ)) * U_allᴴ := by
          rw [← hDiag_Sx]; simp only [Matrix.mul_assoc]; rw [hUall1, Matrix.mul_one, ← Matrix.mul_assoc, hUall1, Matrix.one_mul]
        calc M * Matrix.diagonal (fun p => ((mTot p : ℝ) : ℂ))
            = Vᴴ * (U_all * Matrix.diagonal (fun p => ((mTot p : ℝ) : ℂ)) * U_allᴴ) * U_all := by
                dsimp only [M]; simp only [Matrix.mul_assoc]; rw [hUall2, Matrix.mul_one]
          _ = Vᴴ * Sx * U_all := by rw [← hSx_U]
          _ = (Vᴴ * V) * Matrix.diagonal (fun p => ((hSx_herm.eigenvalues p : ℝ) : ℂ)) * (Vᴴ * U_all) := by
                conv_lhs => rw [herm_spectral_decomp hSx_herm]
                simp only [Matrix.mul_assoc]; rfl
          _ = Matrix.diagonal (fun p => ((hSx_herm.eigenvalues p : ℝ) : ℂ)) * M := by rw [hV2, Matrix.one_mul]
      have hMf := StarJoining.mul_diagonal_comp_of_intertwine M (fun p => (mTot p : ℝ))
        hSx_herm.eigenvalues hMD (fun x => Real.cos (Real.pi * x))
      have hRX_U : starRotX cq n ⊗ₖ starRotX cq n =
          U_all * Matrix.diagonal (fun p => ((Real.cos (Real.pi * (mTot p : ℝ)) : ℝ) : ℂ)) * U_allᴴ := by
        rw [← hDiag_RX]; simp only [Matrix.mul_assoc]; rw [hUall1, Matrix.mul_one, ← Matrix.mul_assoc, hUall1, Matrix.one_mul]
      change starRotX cq n ⊗ₖ starRotX cq n =
        V * Matrix.diagonal (fun p => ((Real.cos (Real.pi * hSx_herm.eigenvalues p) : ℝ) : ℂ)) * Vᴴ
      calc starRotX cq n ⊗ₖ starRotX cq n
          = (V * Vᴴ) * (U_all * Matrix.diagonal (fun p => ((Real.cos (Real.pi * (mTot p : ℝ)) : ℝ) : ℂ)) * U_allᴴ) := by
              rw [hV1, Matrix.one_mul, hRX_U]
        _ = V * (M * Matrix.diagonal (fun p => ((Real.cos (Real.pi * (mTot p : ℝ)) : ℝ) : ℂ))) * U_allᴴ := by
              dsimp only [M]; simp [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal (fun p => ((Real.cos (Real.pi * hSx_herm.eigenvalues p) : ℝ) : ℂ)) * M) * U_allᴴ := by
              rw [hMf]
        _ = V * Matrix.diagonal (fun p => ((Real.cos (Real.pi * hSx_herm.eigenvalues p) : ℝ) : ℂ)) * Vᴴ * (U_all * U_allᴴ) := by
              dsimp only [M]; simp [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun p => ((Real.cos (Real.pi * hSx_herm.eigenvalues p) : ℝ) : ℂ)) * Vᴴ := by
              rw [hUall1, Matrix.mul_one]
    rw [hRX_eq]
    exact (hermFunGen_commute hSx_herm _ hSx_comm.symm).symm

private lemma hermFunGen_smul_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (a : ℝ) (f g : ℝ → ℝ) :
    ((a : ℝ) : ℂ) • hermFunGen hH f - hermFunGen hH g = hermFunGen hH (fun x => a * f x - g x) := by
  unfold hermFunGen
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
  refine congrArg (· * _) (congrArg (_ * ·) ?_)
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_mul]
  split_ifs <;> simp

private lemma embedBlock_reindex_equiv {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (eV : V₁ ≃ V₂) {k : ℕ}
    (f₁ : Fin k ↪ V₁) (f₂ : Fin k ↪ V₂) (hf : ∀ j, eV (f₁ j) = f₂ j)
    (rev : Fin k → Bool) (M : Matrix (ChainIdx k) (ChainIdx k) ℂ) :
    Matrix.reindex (Equiv.arrowCongr eV (Equiv.refl CellIdx)) (Equiv.arrowCongr eV (Equiv.refl CellIdx))
      (StarJoining.embedBlock f₁ rev M) = StarJoining.embedBlock f₂ rev M := by
  ext r c
  simp only [StarJoining.embedBlock, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.symm_symm]
  have h1 : (StarJoining.blockSplitEquiv f₁ ((Equiv.arrowCongr eV (Equiv.refl CellIdx)).symm r)).1 =
      (StarJoining.blockSplitEquiv f₂ r).1 := by
    funext j; change r (eV (f₁ j)) = r (f₂ j); rw [hf j]
  have h2 : (StarJoining.blockSplitEquiv f₁ ((Equiv.arrowCongr eV (Equiv.refl CellIdx)).symm c)).1 =
      (StarJoining.blockSplitEquiv f₂ c).1 := by
    funext j; change c (eV (f₁ j)) = c (f₂ j); rw [hf j]
  have hiff : ((StarJoining.blockSplitEquiv f₁ ((Equiv.arrowCongr eV (Equiv.refl CellIdx)).symm r)).2 =
        (StarJoining.blockSplitEquiv f₁ ((Equiv.arrowCongr eV (Equiv.refl CellIdx)).symm c)).2) ↔
      ((StarJoining.blockSplitEquiv f₂ r).2 = (StarJoining.blockSplitEquiv f₂ c).2) := by
    have hmem : ∀ z : V₁, (z ∈ Set.range f₁) ↔ (eV z ∈ Set.range f₂) := fun z => by
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨j, (hf j).symm⟩
      · rintro ⟨j, hj⟩; exact ⟨j, eV.injective ((hf j).trans hj)⟩
    constructor
    · intro h; funext ⟨w, hw⟩
      have h1' : eV.symm w ∉ Set.range f₁ := fun hm => hw (by simpa using (hmem (eV.symm w)).mp hm)
      have := congrFun h ⟨eV.symm w, h1'⟩
      simpa [StarJoining.blockSplitEquiv, Equiv.arrowCongr] using this
    · intro h; funext ⟨z, hz⟩
      have h2' : eV z ∉ Set.range f₂ := fun hm => hz ((hmem z).mpr hm)
      have := congrFun h ⟨eV z, h2'⟩
      simpa [StarJoining.blockSplitEquiv, Equiv.arrowCongr] using this
  rw [h1, h2, if_congr hiff rfl rfl]

set_option maxHeartbeats 800000 in
/-- **Uniform Doubled Short-Star Block Approximation (Section 5.3, Step 2–3)**:
    For any fixed ratio bounds `0 < c_τ ≤ C_τ`, there exist `c_blk > 0`, `β_star > 0`, and `n_blk ≥ 12`
    such that for EVERY center kind `c : CenterKind`, every `n ≥ n_blk`, and every `τ ∈ [c_τ * n, C_τ * n]`,
    the shifted doubled propagator
    `K(u, v) := exp(τ * (E_star(u) + E_star(v))) • hermExp (doubledHam2 (shortStarPiece c n) u v) τ`
    (with `E_star(u) = c.deg * n * bulkEnergy h + starEnergyOffset h c u`) decomposes as
    `K(u, v) = D(u, v) * D(u, v)ᴴ + R(u, v)` where:
    - `(D u v)ᴴ * D u' v' = (b u u' * b v v') • 1` with `b x x = 1`, `b false true = b true false ≥ β_star > 0`,
    - `opNormBoundGen (R u v) (Real.exp (-c_blk * n))`,
    - `U_dbl := starRotX c n ⊗ₖ starRotX c n` is unitary and commutes with both `D u v * (D u v)ᴴ` and `R u v`! -/
theorem doubled_star_block_approx (h : BaseTraceHyp) {c_τ C_τ : ℝ} (hc_τ : 0 < c_τ) (hC_τ : c_τ ≤ C_τ) :
    ∃ (c_blk β_star : ℝ) (n_blk : ℕ) (_hn_blk : 12 ≤ n_blk),
      0 < c_blk ∧ 0 < β_star ∧
      ∀ (c : StarJoining.CenterKind) (n : ℕ) (hn : n_blk ≤ n) {τ : ℝ},
        c_τ * (n : ℝ) ≤ τ → τ ≤ C_τ * (n : ℝ) →
        have hn1 : 1 ≤ n := by omega
        let E_star : Bool → ℝ := fun u =>
          (c.deg : ℝ) * (n : ℝ) * bulkEnergy h + StarJoining.starEnergyOffset h c u
        let U_dbl := starRotX c n ⊗ₖ starRotX c n
        ∃ (D : Bool → Bool → Matrix (StarJoining.StarIdx c (fun _ => n) × StarJoining.StarIdx c (fun _ => n))
            (Fin c.groundDim × Fin c.groundDim) ℂ)
          (R : Bool → Bool → Matrix (StarJoining.StarIdx c (fun _ => n) × StarJoining.StarIdx c (fun _ => n))
            (StarJoining.StarIdx c (fun _ => n) × StarJoining.StarIdx c (fun _ => n)) ℂ)
          (b : Bool → Bool → ℝ),
          (∀ x, b x x = 1) ∧
          b false true = b true false ∧
          β_star ≤ b false true ∧
          U_dblᴴ * U_dbl = 1 ∧
          (∀ u v, U_dbl * (D u v * (D u v)ᴴ) = D u v * (D u v)ᴴ * U_dbl) ∧
          (∀ u v, U_dbl * R u v = R u v * U_dbl) ∧
          (∀ u v u' v', (D u v)ᴴ * D u' v' = ((b u u' * b v v' : ℝ) : ℂ) • 1) ∧
          (∀ u v, opNormBoundGen (R u v) (Real.exp (-c_blk * (n : ℝ)))) ∧
          (∀ u v,
            ((Real.exp (τ * (E_star u + E_star v)) : ℝ) : ℂ) •
              hermExp (doubledHam2_isHermitian (shortStarPiece c n hn1) u v) τ =
              D u v * (D u v)ᴴ + R u v) := by
  obtain ⟨g_star, β_star, hg_star, hβ_star, hJ_all⟩ := shortStar_ground_isometries h
  obtain ⟨c_net, g_net, hc_net, hg_net, hnet_all⟩ := StarJoining.starNetwork_energy_and_filter_bounds h
  -- Take finite worst-case constants over `J ∈ {1, 2, 3}` (since `c.deg ∈ {1, 2, 3}`):
  obtain ⟨C_net1, p_net1, hC_net1, hp_net1, hnet1⟩ := hnet_all 2 0 1 4 (by norm_num)
  obtain ⟨C_net2, p_net2, hC_net2, hp_net2, hnet2⟩ := hnet_all 2 0 2 4 (by norm_num)
  obtain ⟨C_net3, p_net3, hC_net3, hp_net3, hnet3⟩ := hnet_all 2 0 3 4 (by norm_num)
  obtain ⟨c_off1, g_off1, C_off1, p_off1, hc_off1, hg_off1, hC_off1, hp_off1, hoff1⟩ :=
    StarJoining.starNetwork_low_energies_near_offset h 2 0 1 4 (by norm_num)
  obtain ⟨c_off2, g_off2, C_off2, p_off2, hc_off2, hg_off2, hC_off2, hp_off2, hoff2⟩ :=
    StarJoining.starNetwork_low_energies_near_offset h 2 0 2 4 (by norm_num)
  obtain ⟨c_off3, g_off3, C_off3, p_off3, hc_off3, hg_off3, hC_off3, hp_off3, hoff3⟩ :=
    StarJoining.starNetwork_low_energies_near_offset h 2 0 3 4 (by norm_num)
  let c_off : ℝ := min c_off1 (min c_off2 c_off3)
  let g_off : ℝ := min g_off1 (min g_off2 g_off3)
  let C_off : ℝ := max C_off1 (max C_off2 C_off3)
  let C_net : ℝ := max C_net1 (max C_net2 C_net3)
  let p_min : ℕ := max (max (max p_net1 p_net2) p_net3) (max (max p_off1 p_off2) p_off3)
  have hc_off : 0 < c_off := lt_min hc_off1 (lt_min hc_off2 hc_off3)
  have hg_off : 0 < g_off := lt_min hg_off1 (lt_min hg_off2 hg_off3)
  have hC_off : 0 < C_off := lt_of_lt_of_le hC_off1 (le_max_left _ _)
  have hC_net : 0 < C_net := lt_of_lt_of_le hC_net1 (le_max_left _ _)
  have hC_τ_pos : 0 < C_τ := lt_of_lt_of_le hc_τ hC_τ
  let g : ℝ := min g_star (min g_net g_off) / 2
  have hg_pos : 0 < g := by
    dsimp only [g]; have : 0 < min g_star (min g_net g_off) := lt_min hg_star (lt_min hg_net hg_off); linarith
  have hg_le_star : g ≤ g_star := by dsimp only [g]; linarith [min_le_left g_star (min g_net g_off)]
  have hg_le_net : g ≤ g_net := by dsimp only [g]; linarith [min_le_right g_star (min g_net g_off), min_le_left g_net g_off]
  have hg_le_off : g ≤ g_off := by dsimp only [g]; linarith [min_le_right g_star (min g_net g_off), min_le_right g_net g_off]
  let c_raw : ℝ := min (c_off / 4) (min (c_net / 4) (c_τ * g_off / 2))
  have hc_raw : 0 < c_raw := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let c_blk : ℝ := c_raw / 2
  have hc_blk : 0 < c_blk := by positivity
  let K_err : ℝ := 3 * C_τ * C_off + 2 * C_off / g + C_net / g + 1
  have hK_err : 0 < K_err := by dsimp only [K_err]; positivity
  obtain ⟨n_cut1, hn_cut1⟩ := exists_nat_gt (Real.log (4 * C_off / min g g_off + 1) / (c_off / 4))
  obtain ⟨n_cut2, hn_cut2⟩ := exists_nat_gt (Real.log (K_err / c_blk + 1) / (c_blk / 2) + 4 / c_blk)
  obtain ⟨n_cut3, hn_cut3⟩ := exists_nat_gt (Real.log (C_τ * C_off / (c_off / 8) + 1) / (c_off / 8))
  let n_blk : ℕ := max (max 12 (3 * max 2 p_min + 1)) (max (max n_cut1 n_cut2) n_cut3)
  refine ⟨c_blk, β_star, n_blk, le_trans (le_max_left _ _) (le_max_left _ _), hc_blk, hβ_star, ?_⟩
  intro c n hn τ hτ_lo hτ_hi hn1 E_star U_dbl
  have hdeg1 : 1 ≤ c.deg := c.deg_pos
  have hdeg3 : c.deg ≤ 3 := c.deg_le_three
  let p : ℕ := (n - 1) / 3
  have hp2 : 2 ≤ p := by dsimp only [p, n_blk] at *; omega
  have hp_min : p_min ≤ p := by dsimp only [p, n_blk] at *; omega
  have hp_le_n : p ≤ n := by dsimp only [p]; omega
  have hn_le_4p : (n : ℝ) ≤ 4 * (p : ℝ) := by
    have : n ≤ 4 * p := by dsimp only [p, n_blk] at *; omega
    exact_mod_cast this
  have h3p1_le_n : 3 * p + 1 ≤ n := by dsimp only [p]; omega
  have hnp_ge : (n : ℝ) / 4 ≤ (p : ℝ) := by linarith
  -- Obtain canonical `J_c` and `b_c`:
  obtain ⟨J, b, hb_diag, hb_symm, hb_ge, hJ_ov, hJ_proj⟩ := hJ_all c n hn1
  -- Helper: `doubledStarNet c n hn1 u v` is `WellSeparated p`:
  have hsep_all : ∀ u v : Bool, (doubledStarNet c n hn1 u v).WellSeparated p := fun u v s => by
    cases s with
    | inr w => exact w.elim0
    | inl vr =>
      refine ⟨fun h => ?_, fun _ => h3p1_le_n, fun ⟨h, _⟩ => ?_⟩ <;>
      · exfalso; rcases h with ⟨a, ha | ha⟩ <;> simp [doubledStarNet, StarJoining.StarNetwork.toSegNetwork] at ha
  -- Obtain joining unitary `W` for `J = c.deg` (dispatching `c.deg = 1, 2, 3`):
  have hnet_and_off :
      ∃ W : Matrix (ChainIdx (2 * p)) (ChainIdx (2 * p)) ℂ,
        W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧
        (∀ u v : Bool,
          let N := doubledStarNet c n hn1 u v
          let W_tot : Matrix N.Idx N.Idx ℂ := (N.toSegNetwork.toCellJoinGraph hp2 (hsep_all u v)).globalW W
          have hH₁ : N.H₁.IsHermitian := N.hH₁ hp2 (hsep_all u v)
          have hA₀ : (N.H₀ - ((hermGroundEnergy N.hH₀ : ℝ) : ℂ) • 1).IsHermitian := by
            rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
              N.hH₀.eq, RCLike.star_def, Complex.conj_ofReal]
          have hA₁ : (N.H₁ - ((hermGroundEnergy hH₁ : ℝ) : ℂ) • 1).IsHermitian := by
            rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
              hH₁.eq, RCLike.star_def, Complex.conj_ofReal]
          W_tot * W_totᴴ = 1 ∧ W_totᴴ * W_tot = 1 ∧
          (∀ α : Fin 3, N.totSpin α * W_tot = W_tot * N.totSpin α) ∧
          hsNorm (StarJoining.specFilterMat hA₁ g * W_tot - W_tot * StarJoining.specFilterMat hA₀ g) ≤
            (C_net / g) * Real.exp (-c_net * (p : ℝ)) ∧
          |hermGroundEnergy hH₁ - StarJoining.networkEnergyOffset h N| ≤ C_off * Real.exp (-c_off * (p : ℝ)) ∧
          (∀ i : N.Idx, |hH₁.eigenvalues i - StarJoining.networkEnergyOffset h N| ≤ C_off * Real.exp (-c_off * (p : ℝ)) ∨
            hermGroundEnergy hH₁ + g_off ≤ hH₁.eigenvalues i)) := by
    have hcases : c.deg = 1 ∨ c.deg = 2 ∨ c.deg = 3 := by omega
    have hdisp : ∀ {k : ℕ} (hk : c.deg = k)
        (C_n : ℝ) (p_n : ℕ) (hCn : C_n ≤ C_net) (hpn : p_n ≤ p)
        (c_o g_o C_o : ℝ) (p_o : ℕ) (hco : c_off ≤ c_o) (hgo : g_off ≤ g_o) (hCo : C_o ≤ C_off) (hpo : p_o ≤ p),
        (∃ W : Matrix (ChainIdx (2 * p)) (ChainIdx (2 * p)) ℂ,
          W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧
          (∀ α : Fin 3, StarJoining.chainSpinComp (2 * p) α * W = W * StarJoining.chainSpinComp (2 * p) α) ∧
          ∀ (N : StarJoining.StarNetwork 2 0 k),
            (∀ s, (N.segLen s : ℝ) ≤ 4 * (p : ℝ)) → (hsep : N.WellSeparated p) →
            let W_tot : Matrix N.Idx N.Idx ℂ := (N.toSegNetwork.toCellJoinGraph hp2 hsep).globalW W
            have hH₁ : N.H₁.IsHermitian := N.hH₁ hp2 hsep
            have hA₀ : (N.H₀ - ((hermGroundEnergy N.hH₀ : ℝ) : ℂ) • 1).IsHermitian := by
              rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
                N.hH₀.eq, RCLike.star_def, Complex.conj_ofReal]
            have hA₁ : (N.H₁ - ((hermGroundEnergy hH₁ : ℝ) : ℂ) • 1).IsHermitian := by
              rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
                hH₁.eq, RCLike.star_def, Complex.conj_ofReal]
            W_tot * W_totᴴ = 1 ∧ W_totᴴ * W_tot = 1 ∧
            (∀ α : Fin 3, N.totSpin α * W_tot = W_tot * N.totSpin α) ∧
            |hermGroundEnergy hH₁ - (hermGroundEnergy N.hH₀ - 2 * boundaryEnergy h * (k : ℝ))| ≤
              C_n * Real.exp (-c_net * (p : ℝ)) ∧
            ∀ {g' : ℝ}, 0 < g' → g' ≤ g_net →
              hsNorm (StarJoining.specFilterMat hA₁ g' * W_tot - W_tot * StarJoining.specFilterMat hA₀ g') ≤
                (C_n / g') * Real.exp (-c_net * (p : ℝ))) →
        (∀ (N : StarJoining.StarNetwork 2 0 k),
          (∀ s, p ≤ N.segLen s ∧ (N.segLen s : ℝ) ≤ 4 * (p : ℝ)) → (hsep : N.WellSeparated p) →
          have hH₁ : N.H₁.IsHermitian := N.hH₁ hp2 hsep
          |hermGroundEnergy hH₁ - StarJoining.networkEnergyOffset h N| ≤ C_o * Real.exp (-c_o * (p : ℝ)) ∧
          (Finset.univ.filter fun i : N.Idx => |hH₁.eigenvalues i - StarJoining.networkEnergyOffset h N| ≤
            C_o * Real.exp (-c_o * (p : ℝ))).card = 2 ^ N.numQubits ∧
          (∀ i : N.Idx, |hH₁.eigenvalues i - StarJoining.networkEnergyOffset h N| ≤ C_o * Real.exp (-c_o * (p : ℝ)) ∨
            hermGroundEnergy hH₁ + g_o ≤ hH₁.eigenvalues i)) →
        ∃ W : Matrix (ChainIdx (2 * p)) (ChainIdx (2 * p)) ℂ,
          W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧
          (∀ u v : Bool,
            let N := doubledStarNet c n hn1 u v
            let W_tot : Matrix N.Idx N.Idx ℂ := (N.toSegNetwork.toCellJoinGraph hp2 (hsep_all u v)).globalW W
            have hH₁ : N.H₁.IsHermitian := N.hH₁ hp2 (hsep_all u v)
            have hA₀ : (N.H₀ - ((hermGroundEnergy N.hH₀ : ℝ) : ℂ) • 1).IsHermitian := by
              rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
                N.hH₀.eq, RCLike.star_def, Complex.conj_ofReal]
            have hA₁ : (N.H₁ - ((hermGroundEnergy hH₁ : ℝ) : ℂ) • 1).IsHermitian := by
              rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
                hH₁.eq, RCLike.star_def, Complex.conj_ofReal]
            W_tot * W_totᴴ = 1 ∧ W_totᴴ * W_tot = 1 ∧
            (∀ α : Fin 3, N.totSpin α * W_tot = W_tot * N.totSpin α) ∧
            hsNorm (StarJoining.specFilterMat hA₁ g * W_tot - W_tot * StarJoining.specFilterMat hA₀ g) ≤
              (C_net / g) * Real.exp (-c_net * (p : ℝ)) ∧
            |hermGroundEnergy hH₁ - StarJoining.networkEnergyOffset h N| ≤ C_off * Real.exp (-c_off * (p : ℝ)) ∧
            (∀ i : N.Idx, |hH₁.eigenvalues i - StarJoining.networkEnergyOffset h N| ≤ C_off * Real.exp (-c_off * (p : ℝ)) ∨
              hermGroundEnergy hH₁ + g_off ≤ hH₁.eigenvalues i)) := by
      intro k hk C_n p_n hCn _hpn c_o g_o C_o p_o hco hgo hCo _hpo hW_ex hoff_ex
      subst hk
      obtain ⟨W, hW1, hW2, _, hW_N⟩ := hW_ex
      refine ⟨W, hW1, hW2, fun u v => ?_⟩
      let N := doubledStarNet c n hn1 u v
      have hlen : ∀ s : StarJoining.StarNetSeg N.kind 0, p ≤ N.segLen s ∧ (N.segLen s : ℝ) ≤ 4 * (p : ℝ) := fun s => by
        cases s with
        | inl vr => exact ⟨hp_le_n, hn_le_4p⟩
        | inr w => exact w.elim0
      obtain ⟨hWt1, hWt2, hWt_sp, _, hfilt⟩ := hW_N N (fun s => (hlen s).2) (hsep_all u v)
      obtain ⟨hE_o, _, hspec_o⟩ := hoff_ex N hlen (hsep_all u v)
      have hexp_o : C_o * Real.exp (-c_o * (p : ℝ)) ≤ C_off * Real.exp (-c_off * (p : ℝ)) :=
        mul_le_mul hCo (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hco) (Nat.cast_nonneg p)))
          (Real.exp_pos _).le hC_off.le
      refine ⟨hWt1, hWt2, hWt_sp,
        le_trans (hfilt hg_pos hg_le_net) (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCn hg_pos.le) (Real.exp_pos _).le),
        le_trans hE_o hexp_o, fun i => ?_⟩
      rcases hspec_o i with hlow | hhi
      · exact Or.inl (le_trans hlow hexp_o)
      · exact Or.inr (by linarith)
    rcases hcases with h1 | h2 | h3
    · exact hdisp h1 C_net1 p_net1 (le_max_left _ _) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hp_min))
        c_off1 g_off1 C_off1 p_off1 (min_le_left _ _) (min_le_left _ _) (le_max_left _ _)
        (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hp_min))
        (hnet1 p (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hp_min)) hp2)
        (hoff1 p (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hp_min)) hp2)
    · exact hdisp h2 C_net2 p_net2 (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hp_min))
        c_off2 g_off2 C_off2 p_off2 (le_trans (min_le_right _ _) (min_le_left _ _)) (le_trans (min_le_right _ _) (min_le_left _ _)) (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hp_min))
        (hnet2 p (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hp_min)) hp2)
        (hoff2 p (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hp_min)) hp2)
    · exact hdisp h3 C_net3 p_net3 (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hp_min))
        c_off3 g_off3 C_off3 p_off3 (le_trans (min_le_right _ _) (min_le_right _ _)) (le_trans (min_le_right _ _) (min_le_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hp_min))
        (hnet3 p (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hp_min)) hp2)
        (hoff3 p (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hp_min)) hp2)
  obtain ⟨W, hW1, hW2, hN_uv⟩ := hnet_and_off
  -- Fix `W_dbl` ONCE (using `u = false, v = false` — note `W_tot` is definitionally independent of `u, v`!):
  let N00 := doubledStarNet c n hn1 false false
  let e00 := doubledStarEquiv c n hn1 false false
  let W_N00 : Matrix N00.Idx N00.Idx ℂ := (N00.toSegNetwork.toCellJoinGraph hp2 (hsep_all false false)).globalW W
  let W_dbl : Matrix (StarJoining.StarIdx c (fun _ => n) × StarJoining.StarIdx c (fun _ => n))
      (StarJoining.StarIdx c (fun _ => n) × StarJoining.StarIdx c (fun _ => n)) ℂ :=
    Matrix.reindex e00 e00 W_N00
  have hW_dbl_eq : ∀ u v : Bool,
      Matrix.reindex (doubledStarEquiv c n hn1 u v) (doubledStarEquiv c n hn1 u v)
        ((((doubledStarNet c n hn1 u v).toSegNetwork.toCellJoinGraph hp2 (hsep_all u v)).globalW W) :
          Matrix (doubledStarNet c n hn1 u v).Idx (doubledStarNet c n hn1 u v).Idx ℂ) = W_dbl := fun u v => by
    let N := doubledStarNet c n hn1 u v
    let e := doubledStarEquiv c n hn1 u v
    have hre_finProd : ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
        (σ : ι₁ ≃ ι₂) (k : ℕ) (f : Fin k → Matrix ι₁ ι₁ ℂ),
        Matrix.reindex σ σ (finProd f) = finProd (fun a => Matrix.reindex σ σ (f a)) := by
      intro ι₁ ι₂ _ _ _ _ σ k f
      induction k with
      | zero => ext _ _; simp [finProd_zero, Matrix.reindex_apply, Matrix.one_apply]
      | succ k ih =>
        rw [finProd_succ, finProd_succ, ← ih]
        simp only [Matrix.reindex_apply]
        exact (Matrix.submatrix_mul_equiv _ _ σ.symm σ.symm σ.symm).symm
    let eCore : StarJoining.StarNetCoreIdx N.kind ≃ StarJoining.StarNetCoreIdx N00.kind := Equiv.refl _
    let eNode : StarJoining.SegNode N.toSegNetwork.len ≃ StarJoining.SegNode N00.toSegNetwork.len :=
      { toFun := fun ⟨s, i⟩ => ⟨s, ⟨i.val, by
          cases s with
          | inl vr => exact i.isLt
          | inr w => exact w.elim0⟩⟩
        invFun := fun ⟨s, i⟩ => ⟨s, ⟨i.val, by
          cases s with
          | inl vr => exact i.isLt
          | inr w => exact w.elim0⟩⟩
        left_inv := fun ⟨s, i⟩ => by cases s with | inl _ => rfl | inr w => exact w.elim0
        right_inv := fun ⟨s, i⟩ => by cases s with | inl _ => rfl | inr w => exact w.elim0 }
    let eIdx : N.Idx ≃ N00.Idx := eCore.prodCongr (Equiv.arrowCongr eNode (Equiv.refl CellIdx))
    have he_comp : e = eIdx.trans e00 := Equiv.ext fun ⟨a, f⟩ => rfl
    let f_uv : Fin c.deg → Matrix N.Idx N.Idx ℂ := fun a =>
      (N.toSegNetwork.toCellJoinGraph hp2 (hsep_all u v)).joinUnitaryAt W a
    let f_00 : Fin c.deg → Matrix N00.Idx N00.Idx ℂ := fun a =>
      (N00.toSegNetwork.toCellJoinGraph hp2 (hsep_all false false)).joinUnitaryAt W a
    have hstep_a : ∀ a : Fin c.deg, Matrix.reindex e e (f_uv a) = Matrix.reindex e00 e00 (f_00 a) := fun a => by
      rw [he_comp, ← Matrix.reindex_trans, Equiv.trans_apply]
      refine congrArg (Matrix.reindex e00 e00) ?_
      dsimp only [f_uv, f_00]
      unfold StarJoining.CellJoinGraph.joinUnitaryAt
      have hre_kron : Matrix.reindex eIdx eIdx
          ((1 : Matrix (StarJoining.StarNetCoreIdx N.kind) (StarJoining.StarNetCoreIdx N.kind) ℂ) ⊗ₖ
            StarJoining.embedBlock
              (StarJoining.collarEmb hp2 ((N.toSegNetwork.toCellJoinGraph hp2 (hsep_all u v)).emb a))
              (StarJoining.collarOri hp2 ((N.toSegNetwork.toCellJoinGraph hp2 (hsep_all u v)).ori a))
              (StarJoining.padLocalW p W)) =
          (1 : Matrix (StarJoining.StarNetCoreIdx N00.kind) (StarJoining.StarNetCoreIdx N00.kind) ℂ) ⊗ₖ
            Matrix.reindex (Equiv.arrowCongr eNode (Equiv.refl CellIdx)) (Equiv.arrowCongr eNode (Equiv.refl CellIdx))
              (StarJoining.embedBlock
                (StarJoining.collarEmb hp2 ((N.toSegNetwork.toCellJoinGraph hp2 (hsep_all u v)).emb a))
                (StarJoining.collarOri hp2 ((N.toSegNetwork.toCellJoinGraph hp2 (hsep_all u v)).ori a))
                (StarJoining.padLocalW p W)) := by
        ext ⟨a₁, f₁⟩ ⟨a₂, f₂⟩; rfl
      refine hre_kron.trans ?_
      refine congrArg ((1 : Matrix (StarJoining.StarNetCoreIdx N00.kind) (StarJoining.StarNetCoreIdx N00.kind) ℂ) ⊗ₖ ·) ?_
      have hori : StarJoining.collarOri hp2 ((N.toSegNetwork.toCellJoinGraph hp2 (hsep_all u v)).ori a) =
          StarJoining.collarOri hp2 ((N00.toSegNetwork.toCellJoinGraph hp2 (hsep_all false false)).ori a) := by
        funext k; rfl
      refine (congrArg (fun rev =>
        Matrix.reindex (Equiv.arrowCongr eNode (Equiv.refl CellIdx)) (Equiv.arrowCongr eNode (Equiv.refl CellIdx))
          (StarJoining.embedBlock
            (StarJoining.collarEmb hp2 ((N.toSegNetwork.toCellJoinGraph hp2 (hsep_all u v)).emb a))
            rev (StarJoining.padLocalW p W))) hori).trans ?_
      refine embedBlock_reindex_equiv eNode _ _ (fun k => ?_) _ _
      change eNode (if h : 2 * p - 1 + k.val < 3 * p then
          (⟨Sum.inl ⟨0, a⟩, ⟨n - 3 * p + (2 * p - 1 + k.val), show _ < n by omega⟩⟩ : StarJoining.SegNode N.toSegNetwork.len)
        else ⟨Sum.inl ⟨1, a⟩, ⟨n - 1 - (2 * p - 1 + k.val - 3 * p), show _ < n by omega⟩⟩) =
        (if h : 2 * p - 1 + k.val < 3 * p then
          (⟨Sum.inl ⟨0, a⟩, ⟨n - 3 * p + (2 * p - 1 + k.val), show _ < n by omega⟩⟩ : StarJoining.SegNode N00.toSegNetwork.len)
        else ⟨Sum.inl ⟨1, a⟩, ⟨n - 1 - (2 * p - 1 + k.val - 3 * p), show _ < n by omega⟩⟩)
      split_ifs <;> rfl
    exact (hre_finProd e c.deg f_uv).trans ((finProd_congr hstep_a).trans (hre_finProd e00 c.deg f_00).symm)
  have hre_mul00 : ∀ A B : Matrix N00.Idx N00.Idx ℂ,
      Matrix.reindex e00 e00 (A * B) = Matrix.reindex e00 e00 A * Matrix.reindex e00 e00 B := fun A B => by
    simp only [Matrix.reindex_apply]; exact (Matrix.submatrix_mul_equiv A B e00.symm e00.symm e00.symm).symm
  have hre_conj00 : ∀ A : Matrix N00.Idx N00.Idx ℂ,
      Matrix.reindex e00 e00 Aᴴ = (Matrix.reindex e00 e00 A)ᴴ := fun A => by
    ext _ _; simp [Matrix.reindex_apply]
  have hre_one00 : Matrix.reindex e00 e00 (1 : Matrix N00.Idx N00.Idx ℂ) = 1 := by
    ext _ _; simp [Matrix.reindex_apply, Matrix.one_apply]
  have hW_dbl_1 : W_dbl * W_dblᴴ = 1 := by
    have h1 : W_N00 * W_N00ᴴ = 1 := (hN_uv false false).1
    dsimp only [W_dbl]; rw [← hre_conj00, ← hre_mul00, h1, hre_one00]
  have hW_dbl_2 : W_dblᴴ * W_dbl = 1 := by
    have h2 : W_N00ᴴ * W_N00 = 1 := (hN_uv false false).2.1
    dsimp only [W_dbl]; rw [← hre_conj00, ← hre_mul00, h2, hre_one00]
  have hU_dbl_unit : U_dblᴴ * U_dbl = 1 := by
    dsimp only [U_dbl]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, (starRotX_unitary c n).2, Matrix.one_kronecker_one]
  have hU_dbl_1 : U_dbl * U_dblᴴ = 1 := by
    dsimp only [U_dbl]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, (starRotX_unitary c n).1, Matrix.one_kronecker_one]
  have hU_comm_W : U_dbl * W_dbl = W_dbl * U_dbl :=
    doubledStarNet_rotX_comm_globalW c n hn1 false false
      (((N00.toSegNetwork.toCellJoinGraph hp2 (hsep_all false false)).globalW W) : Matrix N00.Idx N00.Idx ℂ)
      ((hN_uv false false).2.2.1 0)
  -- Define `D u v := W_dbl * (J u ⊗ₖ J v)` and `R u v := K u v - D u v * (D u v)ᴴ`:
  let D : Bool → Bool → Matrix (StarJoining.StarIdx c (fun _ => n) × StarJoining.StarIdx c (fun _ => n))
      (Fin c.groundDim × Fin c.groundDim) ℂ :=
    fun u v => W_dbl * (J u ⊗ₖ J v)
  let Kmat : Bool → Bool → Matrix (StarJoining.StarIdx c (fun _ => n) × StarJoining.StarIdx c (fun _ => n))
      (StarJoining.StarIdx c (fun _ => n) × StarJoining.StarIdx c (fun _ => n)) ℂ :=
    fun u v => ((Real.exp (τ * (E_star u + E_star v)) : ℝ) : ℂ) •
      hermExp (doubledHam2_isHermitian (shortStarPiece c n hn1) u v) τ
  let R : Bool → Bool → Matrix (StarJoining.StarIdx c (fun _ => n) × StarJoining.StarIdx c (fun _ => n))
      (StarJoining.StarIdx c (fun _ => n) × StarJoining.StarIdx c (fun _ => n)) ℂ :=
    fun u v => Kmat u v - D u v * (D u v)ᴴ
  refine ⟨D, R, b, hb_diag, hb_symm, hb_ge, hU_dbl_unit, ?_, ?_, ?_, ?_, ?_⟩
  · -- `U_dbl * (D u v * (D u v)ᴴ) = D u v * (D u v)ᴴ * U_dbl`
    intro u v
    have hP_u : starRotX c n * (J u * (J u)ᴴ) = (J u * (J u)ᴴ) * starRotX c n := by
      let hHu := StarJoining.starHam_isHermitian c u (fun _ => n) (fun _ => hn1)
      let Eu := hermGroundEnergy hHu
      have hAu : (StarJoining.starHam c u (fun _ => n) (fun _ => hn1) - ((Eu : ℝ) : ℂ) • 1).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
          hHu.eq, RCLike.star_def, Complex.conj_ofReal]
      rw [(hJ_proj u hg_pos hg_le_star).1]
      have hcommH : StarJoining.starHam c u (fun _ => n) (fun _ => hn1) * starRotX c n =
          starRotX c n * StarJoining.starHam c u (fun _ => n) (fun _ => hn1) := by
        have h1 := starRotX_conj_starHam c n hn1 u
        calc StarJoining.starHam c u (fun _ => n) (fun _ => hn1) * starRotX c n
            = (starRotX c n * StarJoining.starHam c u (fun _ => n) (fun _ => hn1) * (starRotX c n)ᴴ) * starRotX c n := by rw [h1]
          _ = starRotX c n * StarJoining.starHam c u (fun _ => n) (fun _ => hn1) * ((starRotX c n)ᴴ * starRotX c n) := by
                simp [Matrix.mul_assoc]
          _ = starRotX c n * StarJoining.starHam c u (fun _ => n) (fun _ => hn1) := by
                rw [(starRotX_unitary c n).2, Matrix.mul_one]
      have hcommA : (StarJoining.starHam c u (fun _ => n) (fun _ => hn1) - ((Eu : ℝ) : ℂ) • 1) * starRotX c n =
          starRotX c n * (StarJoining.starHam c u (fun _ => n) (fun _ => hn1) - ((Eu : ℝ) : ℂ) • 1) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, hcommH, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      exact (StarJoining.specFilterMat_commute hAu hcommA g).symm
    have hP_v : starRotX c n * (J v * (J v)ᴴ) = (J v * (J v)ᴴ) * starRotX c n := by
      let hHv := StarJoining.starHam_isHermitian c v (fun _ => n) (fun _ => hn1)
      let Ev := hermGroundEnergy hHv
      have hAv : (StarJoining.starHam c v (fun _ => n) (fun _ => hn1) - ((Ev : ℝ) : ℂ) • 1).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
          hHv.eq, RCLike.star_def, Complex.conj_ofReal]
      rw [(hJ_proj v hg_pos hg_le_star).1]
      have hcommH : StarJoining.starHam c v (fun _ => n) (fun _ => hn1) * starRotX c n =
          starRotX c n * StarJoining.starHam c v (fun _ => n) (fun _ => hn1) := by
        have h1 := starRotX_conj_starHam c n hn1 v
        calc StarJoining.starHam c v (fun _ => n) (fun _ => hn1) * starRotX c n
            = (starRotX c n * StarJoining.starHam c v (fun _ => n) (fun _ => hn1) * (starRotX c n)ᴴ) * starRotX c n := by rw [h1]
          _ = starRotX c n * StarJoining.starHam c v (fun _ => n) (fun _ => hn1) * ((starRotX c n)ᴴ * starRotX c n) := by
                simp [Matrix.mul_assoc]
          _ = starRotX c n * StarJoining.starHam c v (fun _ => n) (fun _ => hn1) := by
                rw [(starRotX_unitary c n).2, Matrix.mul_one]
      have hcommA : (StarJoining.starHam c v (fun _ => n) (fun _ => hn1) - ((Ev : ℝ) : ℂ) • 1) * starRotX c n =
          starRotX c n * (StarJoining.starHam c v (fun _ => n) (fun _ => hn1) - ((Ev : ℝ) : ℂ) • 1) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, hcommH, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      exact (StarJoining.specFilterMat_commute hAv hcommA g).symm
    have hU_comm_Wh : U_dbl * W_dblᴴ = W_dblᴴ * U_dbl := by
      calc U_dbl * W_dblᴴ = W_dblᴴ * (W_dbl * U_dbl) * W_dblᴴ := by rw [← Matrix.mul_assoc, hW_dbl_2, Matrix.one_mul]
        _ = W_dblᴴ * (U_dbl * W_dbl) * W_dblᴴ := by rw [← hU_comm_W]
        _ = W_dblᴴ * U_dbl * (W_dbl * W_dblᴴ) := by simp [Matrix.mul_assoc]
        _ = W_dblᴴ * U_dbl := by rw [hW_dbl_1, Matrix.mul_one]
    have hDD : D u v * (D u v)ᴴ = W_dbl * ((J u * (J u)ᴴ) ⊗ₖ (J v * (J v)ᴴ)) * W_dblᴴ := by
      dsimp only [D]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.mul_assoc,
        ← Matrix.mul_assoc (J u ⊗ₖ J v), ← Matrix.mul_kronecker_mul, Matrix.mul_assoc]
    rw [hDD]
    calc U_dbl * (W_dbl * ((J u * (J u)ᴴ) ⊗ₖ (J v * (J v)ᴴ)) * W_dblᴴ)
        = (U_dbl * W_dbl) * ((J u * (J u)ᴴ) ⊗ₖ (J v * (J v)ᴴ)) * W_dblᴴ := by simp [Matrix.mul_assoc]
      _ = W_dbl * (U_dbl * ((J u * (J u)ᴴ) ⊗ₖ (J v * (J v)ᴴ))) * W_dblᴴ := by rw [hU_comm_W]; simp [Matrix.mul_assoc]
      _ = W_dbl * (((J u * (J u)ᴴ) ⊗ₖ (J v * (J v)ᴴ)) * U_dbl) * W_dblᴴ := by
            dsimp only [U_dbl]
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hP_u, hP_v]
      _ = W_dbl * ((J u * (J u)ᴴ) ⊗ₖ (J v * (J v)ᴴ)) * (U_dbl * W_dblᴴ) := by simp [Matrix.mul_assoc]
      _ = W_dbl * ((J u * (J u)ᴴ) ⊗ₖ (J v * (J v)ᴴ)) * W_dblᴴ * U_dbl := by rw [hU_comm_Wh]; simp [Matrix.mul_assoc]
  · -- `U_dbl * R u v = R u v * U_dbl`
    intro u v
    have hcomm_K : U_dbl * Kmat u v = Kmat u v * U_dbl := by
      dsimp only [Kmat]
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      have hcommH : U_dbl * doubledHam2 (shortStarPiece c n hn1) u v =
          doubledHam2 (shortStarPiece c n hn1) u v * U_dbl := by
        have h1 := starRotX_conj_doubledHam2 c n hn1 u v
        calc U_dbl * doubledHam2 (shortStarPiece c n hn1) u v
            = (U_dbl * doubledHam2 (shortStarPiece c n hn1) u v * U_dblᴴ) * U_dbl := by
                simp only [Matrix.mul_assoc, hU_dbl_unit, Matrix.mul_one]
          _ = doubledHam2 (shortStarPiece c n hn1) u v * U_dbl := by rw [h1]
      unfold hermExp
      exact hermFunGen_commute (doubledHam2_isHermitian (shortStarPiece c n hn1) u v) _ hcommH
    -- Reuse the exact `U_dbl * (D u v * (D u v)ᴴ) = ...` proof:
    have hcomm_DD : U_dbl * (D u v * (D u v)ᴴ) = D u v * (D u v)ᴴ * U_dbl := by
      have hP : ∀ w : Bool, starRotX c n * (J w * (J w)ᴴ) = (J w * (J w)ᴴ) * starRotX c n := fun w => by
        let hHw := StarJoining.starHam_isHermitian c w (fun _ => n) (fun _ => hn1)
        let Ew := hermGroundEnergy hHw
        have hAw : (StarJoining.starHam c w (fun _ => n) (fun _ => hn1) - ((Ew : ℝ) : ℂ) • 1).IsHermitian := by
          rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
            hHw.eq, RCLike.star_def, Complex.conj_ofReal]
        rw [(hJ_proj w hg_pos hg_le_star).1]
        have hcommH : StarJoining.starHam c w (fun _ => n) (fun _ => hn1) * starRotX c n =
            starRotX c n * StarJoining.starHam c w (fun _ => n) (fun _ => hn1) := by
          have h1 := starRotX_conj_starHam c n hn1 w
          calc StarJoining.starHam c w (fun _ => n) (fun _ => hn1) * starRotX c n
              = (starRotX c n * StarJoining.starHam c w (fun _ => n) (fun _ => hn1) * (starRotX c n)ᴴ) * starRotX c n := by rw [h1]
            _ = starRotX c n * StarJoining.starHam c w (fun _ => n) (fun _ => hn1) * ((starRotX c n)ᴴ * starRotX c n) := by
                  simp [Matrix.mul_assoc]
            _ = starRotX c n * StarJoining.starHam c w (fun _ => n) (fun _ => hn1) := by
                  rw [(starRotX_unitary c n).2, Matrix.mul_one]
        have hcommA : (StarJoining.starHam c w (fun _ => n) (fun _ => hn1) - ((Ew : ℝ) : ℂ) • 1) * starRotX c n =
            starRotX c n * (StarJoining.starHam c w (fun _ => n) (fun _ => hn1) - ((Ew : ℝ) : ℂ) • 1) := by
          rw [Matrix.sub_mul, Matrix.mul_sub, hcommH, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
        exact (StarJoining.specFilterMat_commute hAw hcommA g).symm
      have hU_comm_Wh : U_dbl * W_dblᴴ = W_dblᴴ * U_dbl := by
        calc U_dbl * W_dblᴴ = W_dblᴴ * (W_dbl * U_dbl) * W_dblᴴ := by rw [← Matrix.mul_assoc, hW_dbl_2, Matrix.one_mul]
          _ = W_dblᴴ * (U_dbl * W_dbl) * W_dblᴴ := by rw [← hU_comm_W]
          _ = W_dblᴴ * U_dbl * (W_dbl * W_dblᴴ) := by simp [Matrix.mul_assoc]
          _ = W_dblᴴ * U_dbl := by rw [hW_dbl_1, Matrix.mul_one]
      have hDD : D u v * (D u v)ᴴ = W_dbl * ((J u * (J u)ᴴ) ⊗ₖ (J v * (J v)ᴴ)) * W_dblᴴ := by
        dsimp only [D]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.mul_assoc,
          ← Matrix.mul_assoc (J u ⊗ₖ J v), ← Matrix.mul_kronecker_mul, Matrix.mul_assoc]
      rw [hDD]
      calc U_dbl * (W_dbl * ((J u * (J u)ᴴ) ⊗ₖ (J v * (J v)ᴴ)) * W_dblᴴ)
          = (U_dbl * W_dbl) * ((J u * (J u)ᴴ) ⊗ₖ (J v * (J v)ᴴ)) * W_dblᴴ := by simp [Matrix.mul_assoc]
        _ = W_dbl * (U_dbl * ((J u * (J u)ᴴ) ⊗ₖ (J v * (J v)ᴴ))) * W_dblᴴ := by rw [hU_comm_W]; simp [Matrix.mul_assoc]
        _ = W_dbl * (((J u * (J u)ᴴ) ⊗ₖ (J v * (J v)ᴴ)) * U_dbl) * W_dblᴴ := by
              dsimp only [U_dbl]; rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hP u, hP v]
        _ = W_dbl * ((J u * (J u)ᴴ) ⊗ₖ (J v * (J v)ᴴ)) * (U_dbl * W_dblᴴ) := by simp [Matrix.mul_assoc]
        _ = W_dbl * ((J u * (J u)ᴴ) ⊗ₖ (J v * (J v)ᴴ)) * W_dblᴴ * U_dbl := by rw [hU_comm_Wh]; simp [Matrix.mul_assoc]
    dsimp only [R]; rw [Matrix.mul_sub, Matrix.sub_mul, hcomm_K, hcomm_DD]
  · -- `(D u v)ᴴ * D u' v' = (b u u' * b v v') • 1`
    intro u v u' v'; dsimp only [D]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W_dblᴴ W_dbl, hW_dbl_2, Matrix.one_mul,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hJ_ov u u', hJ_ov v v',
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.one_kronecker_one, Complex.ofReal_mul]
  · -- `opNormBoundGen (R u v) (Real.exp (-c_blk * n))`
    intro u v
    let N := doubledStarNet c n hn1 u v
    let e := doubledStarEquiv c n hn1 u v
    have hsep : N.WellSeparated p := hsep_all u v
    obtain ⟨_, _, _, hfilt_hs, hE_off_bd, hspec_bd⟩ := hN_uv u v
    have hre_mul : ∀ A B : Matrix N.Idx N.Idx ℂ,
        Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := fun A B => by
      simp only [Matrix.reindex_apply]; exact (Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm).symm
    have hre_sub : ∀ A B : Matrix N.Idx N.Idx ℂ,
        Matrix.reindex e e (A - B) = Matrix.reindex e e A - Matrix.reindex e e B := fun A B => by
      ext _ _; simp [Matrix.reindex_apply]
    have hre_smul : ∀ (a : ℂ) (A : Matrix N.Idx N.Idx ℂ),
        Matrix.reindex e e (a • A) = a • Matrix.reindex e e A := fun a A => by
      ext _ _; simp [Matrix.reindex_apply]
    have hre_one : Matrix.reindex e e (1 : Matrix N.Idx N.Idx ℂ) = 1 := by
      ext _ _; simp [Matrix.reindex_apply, Matrix.one_apply]
    -- Show `networkEnergyOffset h N = E_star u + E_star v`:
    have hE_net_eq : StarJoining.networkEnergyOffset h N = E_star u + E_star v := by
      have h1 : (∑ v : Fin 2, ∑ _r : Fin (N.kind v).deg, N.armLen v _r) = 2 * c.deg * n := by
        rw [Fin.sum_univ_two]
        have h0 : (∑ _r : Fin c.deg, n) = c.deg * n := by simp
        change (∑ _r : Fin c.deg, n) + (∑ _r : Fin c.deg, n) = _
        rw [h0]; ring
      have h2 : (∑ v : Fin 2, (N.kind v).deg) = 2 * c.deg := by
        rw [Fin.sum_univ_two]; change c.deg + c.deg = _; ring
      have h3 : (∑ w : Fin 0, N.wireLen w) = 0 := by simp
      have h4 : (∑ v : Fin 2, StarJoining.starEnergyOffset h (N.kind v) (N.on v)) =
          StarJoining.starEnergyOffset h c u + StarJoining.starEnergyOffset h c v := by
        rw [Fin.sum_univ_two]; rfl
      unfold StarJoining.networkEnergyOffset
      rw [h1, h2, h3, h4]
      dsimp only [E_star, N, doubledStarNet]; push_cast; ring
    let hH₁_N := N.hH₁ hp2 hsep
    let E₁ := hermGroundEnergy hH₁_N
    have hA₀_N : (N.H₀ - ((hermGroundEnergy N.hH₀ : ℝ) : ℂ) • 1).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
        N.hH₀.eq, RCLike.star_def, Complex.conj_ofReal]
    have hA₁_N : (N.H₁ - ((E₁ : ℝ) : ℂ) • 1).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
        hH₁_N.eq, RCLike.star_def, Complex.conj_ofReal]
    -- Helper: every eigenvalue of `H - c • 1` equals `hH.eigenvalues j - c` for some `j`!
    have heig_sub : ∀ {ι' : Type} [Fintype ι'] [DecidableEq ι']
        {H : Matrix ι' ι' ℂ} (hH : H.IsHermitian) (c₀ : ℝ)
        (hA : (H - ((c₀ : ℝ) : ℂ) • 1).IsHermitian) (i : ι'),
        ∃ j : ι', hA.eigenvalues i = hH.eigenvalues j - c₀ := fun {ι'} _ _ {H} hH c₀ hA i => by
      let UH : Matrix ι' ι' ℂ := (hH.eigenvectorUnitary : Matrix ι' ι' ℂ)
      let UA : Matrix ι' ι' ℂ := (hA.eigenvectorUnitary : Matrix ι' ι' ℂ)
      have hUH1 : UH * UHᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      have hUH2 : UHᴴ * UH = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      have hUA2 : UAᴴ * UA = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
      let M : Matrix ι' ι' ℂ := UAᴴ * UH
      have hM_unit : M * Mᴴ = 1 := by
        dsimp only [M]; rw [Matrix.conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc UH UHᴴ, hUH1, Matrix.one_mul, hUA2]
      have hMD : M * Matrix.diagonal (fun j => ((hH.eigenvalues j - c₀ : ℝ) : ℂ)) =
          Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) * M := by
        have hA_UH : H - ((c₀ : ℝ) : ℂ) • (1 : Matrix ι' ι' ℂ) =
            UH * Matrix.diagonal (fun j => ((hH.eigenvalues j - c₀ : ℝ) : ℂ)) * UHᴴ := by
          have hH_eq : H = UH * Matrix.diagonal (fun j => ((hH.eigenvalues j : ℝ) : ℂ)) * UHᴴ := herm_spectral_decomp hH
          have h1_eq : ((c₀ : ℝ) : ℂ) • (1 : Matrix ι' ι' ℂ) = UH * Matrix.diagonal (fun _ : ι' => ((c₀ : ℝ) : ℂ)) * UHᴴ := by
            have hd : Matrix.diagonal (fun _ : ι' => ((c₀ : ℝ) : ℂ)) = ((c₀ : ℝ) : ℂ) • (1 : Matrix ι' ι' ℂ) := by
              ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
            rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUH1]
          conv_lhs => rw [hH_eq, h1_eq]
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2; ext a b; simp only [Matrix.sub_apply, Matrix.diagonal_apply, Complex.ofReal_sub]; split_ifs <;> simp
        have hA_eq : H - ((c₀ : ℝ) : ℂ) • (1 : Matrix ι' ι' ℂ) =
            UA * Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) * UAᴴ := herm_spectral_decomp hA
        calc M * Matrix.diagonal (fun j => ((hH.eigenvalues j - c₀ : ℝ) : ℂ))
            = UAᴴ * UH * Matrix.diagonal (fun j => ((hH.eigenvalues j - c₀ : ℝ) : ℂ)) * (UHᴴ * UH) := by
                dsimp only [M]; rw [hUH2, Matrix.mul_one]
          _ = UAᴴ * (UH * Matrix.diagonal (fun j => ((hH.eigenvalues j - c₀ : ℝ) : ℂ)) * UHᴴ) * UH := by
                simp only [Matrix.mul_assoc]
          _ = UAᴴ * (H - ((c₀ : ℝ) : ℂ) • 1) * UH := by rw [← hA_UH]
          _ = (UAᴴ * UA) * Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) * (UAᴴ * UH) := by
                conv_lhs => rw [hA_eq]
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) * M := by rw [hUA2, Matrix.one_mul]
      have hex : ∃ j : ι', M i j ≠ 0 := by
        by_contra hall; push Not at hall
        have h1 := congrFun (congrFun hM_unit i) i
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at h1
        have h0 : ∑ j : ι', M i j * star (M i j) = 0 := Finset.sum_eq_zero fun j _ => by rw [hall j, zero_mul]
        rw [h0] at h1; exact zero_ne_one h1
      obtain ⟨j, hMij⟩ := hex
      have hent := congrFun (congrFun hMD i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
      have hce : ((hA.eigenvalues i : ℝ) : ℂ) = ((hH.eigenvalues j - c₀ : ℝ) : ℂ) :=
        mul_right_cancel₀ hMij (by linear_combination -hent)
      exact ⟨j, Complex.ofReal_injective hce⟩
    -- Reindex `specFilterMat hA₀_N g` to `(J u * (J u)ᴴ) ⊗ₖ (J v * (J v)ᴴ)`:
    have hP₀_re : Matrix.reindex e e (StarJoining.specFilterMat hA₀_N g) = (J u * (J u)ᴴ) ⊗ₖ (J v * (J v)ᴴ) := by
      let hHu := StarJoining.starHam_isHermitian c u (fun _ => n) (fun _ => hn1)
      let hHv := StarJoining.starHam_isHermitian c v (fun _ => n) (fun _ => hn1)
      let Eu := hermGroundEnergy hHu
      let Ev := hermGroundEnergy hHv
      have hAu : (StarJoining.starHam c u (fun _ => n) (fun _ => hn1) - ((Eu : ℝ) : ℂ) • 1).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
          hHu.eq, RCLike.star_def, Complex.conj_ofReal]
      have hAv : (StarJoining.starHam c v (fun _ => n) (fun _ => hn1) - ((Ev : ℝ) : ℂ) • 1).IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
          hHv.eq, RCLike.star_def, Complex.conj_ofReal]
      have hE₀_sum : hermGroundEnergy N.hH₀ = Eu + Ev := by
        rw [← StarJoining.hermGroundEnergy_reindex e N.hH₀]
        have hre : Matrix.reindex e e N.H₀ =
            kronSum (StarJoining.starHam c u (fun _ => n) (fun _ => hn1))
                    (StarJoining.starHam c v (fun _ => n) (fun _ => hn1)) :=
          doubledStarNet_H₀_reindex c n hn1 u v
        have hEq : hermGroundEnergy (StarJoining.isHermitian_reindex e N.hH₀) =
            hermGroundEnergy (kronSum_isHermitian hHu hHv) := by
          congr 1
        rw [hEq]
        exact hermGroundEnergy_kronSum hHu hHv
      have hA₀_re : Matrix.reindex e e (N.H₀ - ((hermGroundEnergy N.hH₀ : ℝ) : ℂ) • 1) =
          kronSum (StarJoining.starHam c u (fun _ => n) (fun _ => hn1) - ((Eu : ℝ) : ℂ) • 1)
                  (StarJoining.starHam c v (fun _ => n) (fun _ => hn1) - ((Ev : ℝ) : ℂ) • 1) := by
        rw [hre_sub, hre_smul, hre_one, doubledStarNet_H₀_reindex, hE₀_sum]
        unfold kronSum
        ext ⟨a, b⟩ ⟨a', b'⟩
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Complex.ofReal_add, Prod.mk.injEq, smul_eq_mul]
        by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]; ring
      rw [← StarJoining.specFilterMat_reindex e hA₀_N g]
      have hsf_eq : StarJoining.specFilterMat (StarJoining.isHermitian_reindex e hA₀_N) g =
          StarJoining.specFilterMat (kronSum_isHermitian hAu hAv) g := by
        unfold StarJoining.specFilterMat; congr 1
      rw [hsf_eq]
      have hgap_u : ∀ i, hAu.eigenvalues i = 0 ∨ g ≤ hAu.eigenvalues i := fun i => by
        obtain ⟨j, hj⟩ := heig_sub hHu Eu hAu i
        rw [hj]
        rcases (hJ_proj u hg_pos hg_le_star).2 j with heq | hge
        · left; linarith
        · right; linarith
      have hnn_v : ∀ j, 0 ≤ hAv.eigenvalues j := fun j => by
        obtain ⟨k, hk⟩ := heig_sub hHv Ev hAv j
        rw [hk]; linarith [hermGroundEnergy_le_eigenvalues hHv k]
      rw [StarJoining.specFilterMat_kronSum_of_gapped hAu hAv hg_pos hgap_u hnn_v,
        ← (hJ_proj u hg_pos hg_le_star).1, ← (hJ_proj v hg_pos hg_le_star).1]
    -- Let `P₁_dbl := Matrix.reindex e e (specFilterMat hA₁_N g)`!
    let P₁_dbl := Matrix.reindex e e (StarJoining.specFilterMat hA₁_N g)
    have hD_eq : D u v * (D u v)ᴴ = W_dbl * Matrix.reindex e e (StarJoining.specFilterMat hA₀_N g) * W_dblᴴ := by
      rw [hP₀_re]; dsimp only [D]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.mul_assoc,
        ← Matrix.mul_assoc (J u ⊗ₖ J v), ← Matrix.mul_kronecker_mul, Matrix.mul_assoc]
    -- Split `R u v = (Kmat u v - P₁_dbl) + (P₁_dbl - D u v * (D u v)ᴴ)`:
    have hsplit_R : R u v = (Kmat u v - P₁_dbl) + (P₁_dbl - D u v * (D u v)ᴴ) := by dsimp only [R]; abel
    -- Term 2: `opNormBoundGen (P₁_dbl - D u v * (D u v)ᴴ) ((C_net / g) * exp(-c_net * p))`:
    have hTerm2 : opNormBoundGen (P₁_dbl - D u v * (D u v)ᴴ) ((C_net / g) * Real.exp (-c_net * (p : ℝ))) := by
      let W_tot_uv : Matrix N.Idx N.Idx ℂ := (N.toSegNetwork.toCellJoinGraph hp2 hsep).globalW W
      have hfac : P₁_dbl - D u v * (D u v)ᴴ =
          (Matrix.reindex e e (StarJoining.specFilterMat hA₁_N g * W_tot_uv -
            W_tot_uv * StarJoining.specFilterMat hA₀_N g)) * W_dblᴴ := by
        rw [hre_sub, hre_mul, hre_mul, show Matrix.reindex e e W_tot_uv = W_dbl from hW_dbl_eq u v,
          Matrix.sub_mul, Matrix.mul_assoc (Matrix.reindex e e (StarJoining.specFilterMat hA₁_N g)),
          hW_dbl_1, Matrix.mul_one, ← hD_eq]
      rw [hfac]
      have h1 := StarJoining.opNormBoundGen_reindex e
        (StarJoining.opNormBoundGen_le_hsNorm (StarJoining.specFilterMat hA₁_N g * W_tot_uv - W_tot_uv * StarJoining.specFilterMat hA₀_N g))
      have h2 := opNormBoundGen_mono h1 hfilt_hs
      have hW_u : opNormBoundGen W_dblᴴ 1 := opNormBoundGen_unitary (by rw [conjTranspose_conjTranspose]; exact hW_dbl_1)
      simpa [mul_one] using opNormBoundGen_mul h2 hW_u
    -- Term 1: `opNormBoundGen (Kmat u v - P₁_dbl) ...` via `opNormBoundGen_hermFunGen hH₁_N`!
    have hK_re : Kmat u v = Matrix.reindex e e (((Real.exp (τ * (E_star u + E_star v)) : ℝ) : ℂ) • hermExp hH₁_N τ) := by
      have hhe : hermExp (doubledHam2_isHermitian (shortStarPiece c n hn1) u v) τ =
          Matrix.reindex e e (hermExp hH₁_N τ) := by
        unfold hermExp
        rw [← StarJoining.hermFunGen_reindex e hH₁_N]
        have hcongr : ∀ {A B : Matrix (StarJoining.StarIdx c (fun _ => n) × StarJoining.StarIdx c (fun _ => n))
              (StarJoining.StarIdx c (fun _ => n) × StarJoining.StarIdx c (fun _ => n)) ℂ}
            (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ),
            A = B → hermFunGen hA f = hermFunGen hB f := by rintro A _ hA hB f rfl; rfl
        exact hcongr _ _ _ (doubledStarNet_H₁_reindex c n hn1 u v).symm
      dsimp only [Kmat]; rw [hre_smul, hhe]
    have hdiff_re : Kmat u v - P₁_dbl =
        Matrix.reindex e e (hermFunGen hH₁_N (fun x =>
          Real.exp (-τ * (x - (E_star u + E_star v))) - StarJoining.specFilter g (x - E₁))) := by
      rw [hK_re]; dsimp only [P₁_dbl]; rw [← hre_sub]
      refine congrArg (Matrix.reindex e e) ?_
      have hsf : StarJoining.specFilterMat hA₁_N g = hermFunGen hH₁_N (fun x => StarJoining.specFilter g (x - E₁)) := by
        unfold StarJoining.specFilterMat; exact StarJoining.hermFunGen_sub_scalar hH₁_N E₁ hA₁_N (StarJoining.specFilter g)
      rw [hsf]; unfold hermExp
      rw [hermFunGen_smul_sub hH₁_N (Real.exp (τ * (E_star u + E_star v)))]
      refine congrArg (hermFunGen hH₁_N) (funext fun x => ?_)
      rw [← Real.exp_add]; exact congrArg (· - _) (congrArg Real.exp (by ring))
    -- Exponential thresholds from `n ≥ n_blk`:
    have hn_ge_cut1 : (n_cut1 : ℝ) ≤ (n : ℝ) := by
      have h1 : n_cut1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hn)
      exact_mod_cast h1
    have hn_ge_cut2 : (n_cut2 : ℝ) ≤ (n : ℝ) := by
      have h2 : n_cut2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hn)
      exact_mod_cast h2
    have hn_ge_cut3 : (n_cut3 : ℝ) ≤ (n : ℝ) := by
      have h3 : n_cut3 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
      exact_mod_cast h3
    have hexp_p_le : Real.exp (-c_off * (p : ℝ)) ≤ Real.exp (-(c_off / 4) * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hnp_ge hc_off.le])
    have hCoff_small : C_off * Real.exp (-c_off * (p : ℝ)) ≤ min g g_off / 4 := by
      have hlog : Real.log (4 * C_off / min g g_off + 1) < (c_off / 4) * (n : ℝ) := by
        have h1 : Real.log (4 * C_off / min g g_off + 1) / (c_off / 4) < (n : ℝ) := lt_of_lt_of_le hn_cut1 hn_ge_cut1
        simpa [mul_comm] using (div_lt_iff₀ (by positivity)).mp h1
      have hmg : 0 < min g g_off := lt_min hg_pos hg_off
      have hexp : 4 * C_off / min g g_off + 1 < Real.exp ((c_off / 4) * (n : ℝ)) := by
        calc 4 * C_off / min g g_off + 1 = Real.exp (Real.log (4 * C_off / min g g_off + 1)) :=
              (Real.exp_log (by positivity)).symm
          _ < Real.exp ((c_off / 4) * (n : ℝ)) := Real.exp_lt_exp.mpr hlog
      have hinv : Real.exp (-(c_off / 4) * (n : ℝ)) ≤ min g g_off / (4 * C_off) := by
        rw [neg_mul, Real.exp_neg]
        have hgt : 4 * C_off / min g g_off < Real.exp ((c_off / 4) * (n : ℝ)) := by linarith
        have h1 := inv_le_inv₀ (Real.exp_pos _) (by positivity) |>.mpr hgt.le
        simpa [inv_div] using h1
      calc C_off * Real.exp (-c_off * (p : ℝ))
          ≤ C_off * Real.exp (-(c_off / 4) * (n : ℝ)) := mul_le_mul_of_nonneg_left hexp_p_le hC_off.le
        _ ≤ C_off * (min g g_off / (4 * C_off)) := mul_le_mul_of_nonneg_left hinv hC_off.le
        _ = min g g_off / 4 := by field_simp [hC_off.ne']
    have hτ_Coff_le1 : τ * (C_off * Real.exp (-c_off * (p : ℝ))) ≤ 1 := by
      have hlog : Real.log (C_τ * C_off / (c_off / 8) + 1) < (c_off / 8) * (n : ℝ) := by
        have h1 : Real.log (C_τ * C_off / (c_off / 8) + 1) / (c_off / 8) < (n : ℝ) := lt_of_lt_of_le hn_cut3 hn_ge_cut3
        simpa [mul_comm] using (div_lt_iff₀ (by positivity)).mp h1
      have hCτ_pos : 0 < C_τ := lt_of_lt_of_le hc_τ hC_τ
      have hlin : (c_off / 8) * (n : ℝ) ≤ Real.exp ((c_off / 8) * (n : ℝ)) := by linarith [Real.add_one_le_exp ((c_off / 8) * (n : ℝ))]
      have hexp1 : C_τ * C_off / (c_off / 8) < Real.exp ((c_off / 8) * (n : ℝ)) := by
        calc C_τ * C_off / (c_off / 8) < C_τ * C_off / (c_off / 8) + 1 := by linarith
          _ = Real.exp (Real.log (C_τ * C_off / (c_off / 8) + 1)) := (Real.exp_log (by positivity)).symm
          _ < Real.exp ((c_off / 8) * (n : ℝ)) := Real.exp_lt_exp.mpr hlog
      have hprod : C_τ * (n : ℝ) * C_off ≤ Real.exp ((c_off / 4) * (n : ℝ)) := by
        have h1 : (C_τ * C_off / (c_off / 8)) * ((c_off / 8) * (n : ℝ)) ≤
            Real.exp ((c_off / 8) * (n : ℝ)) * Real.exp ((c_off / 8) * (n : ℝ)) :=
          mul_le_mul hexp1.le hlin (by positivity) (Real.exp_pos _).le
        rw [← Real.exp_add] at h1
        have hL : (C_τ * C_off / (c_off / 8)) * ((c_off / 8) * (n : ℝ)) = C_τ * (n : ℝ) * C_off := by
          field_simp [hc_off.ne']
        have hR : (c_off / 8) * (n : ℝ) + (c_off / 8) * (n : ℝ) = (c_off / 4) * (n : ℝ) := by ring
        rwa [hL, hR] at h1
      calc τ * (C_off * Real.exp (-c_off * (p : ℝ)))
          ≤ (C_τ * (n : ℝ)) * (C_off * Real.exp (-(c_off / 4) * (n : ℝ))) :=
            mul_le_mul hτ_hi (mul_le_mul_of_nonneg_left hexp_p_le hC_off.le) (by positivity) (by positivity)
        _ = (C_τ * (n : ℝ) * C_off) * Real.exp (-(c_off / 4) * (n : ℝ)) := by ring
        _ ≤ Real.exp ((c_off / 4) * (n : ℝ)) * Real.exp (-(c_off / 4) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    let B1 : ℝ := (3 * C_τ * (n : ℝ) * C_off + 2 * C_off / g) * Real.exp (-c_off * (p : ℝ)) +
      Real.exp (-(c_τ * g_off / 2) * (n : ℝ))
    have hB1_nn : 0 ≤ B1 := by positivity
    have hTerm1 : opNormBoundGen (Kmat u v - P₁_dbl) B1 := by
      rw [hdiff_re]
      refine StarJoining.opNormBoundGen_reindex e (opNormBoundGen_hermFunGen hH₁_N _ hB1_nn fun i => ?_)
      have hτ_nn : 0 ≤ τ := le_trans (by positivity) hτ_lo
      rcases hspec_bd i with hlow | hhi
      · rw [hE_net_eq] at hlow hE_off_bd
        have hdiff_E1 : 0 ≤ hH₁_N.eigenvalues i - E₁ := sub_nonneg.mpr (hermGroundEnergy_le_eigenvalues hH₁_N i)
        have hdiff_E1_le : hH₁_N.eigenvalues i - E₁ ≤ 2 * C_off * Real.exp (-c_off * (p : ℝ)) := by
          have h1 : hH₁_N.eigenvalues i - E₁ =
              (hH₁_N.eigenvalues i - (E_star u + E_star v)) - (E₁ - (E_star u + E_star v)) := by ring
          rw [h1]
          calc (hH₁_N.eigenvalues i - (E_star u + E_star v)) - (E₁ - (E_star u + E_star v))
              ≤ |hH₁_N.eigenvalues i - (E_star u + E_star v)| + |E₁ - (E_star u + E_star v)| := by
                linarith [le_abs_self (hH₁_N.eigenvalues i - (E_star u + E_star v)),
                          neg_le_abs (E₁ - (E_star u + E_star v))]
            _ ≤ C_off * Real.exp (-c_off * (p : ℝ)) + C_off * Real.exp (-c_off * (p : ℝ)) := add_le_add hlow hE_off_bd
            _ = 2 * C_off * Real.exp (-c_off * (p : ℝ)) := by ring
        have hlt_g : hH₁_N.eigenvalues i - E₁ ≤ g := by
          have := min_le_left g g_off; linarith
        have hsf_val : StarJoining.specFilter g (hH₁_N.eigenvalues i - E₁) = 1 - (hH₁_N.eigenvalues i - E₁) / g := by
          unfold StarJoining.specFilter
          exact max_eq_right (sub_nonneg.mpr ((div_le_one hg_pos).mpr hlt_g))
        have hsf_err : |1 - StarJoining.specFilter g (hH₁_N.eigenvalues i - E₁)| ≤
            (2 * C_off / g) * Real.exp (-c_off * (p : ℝ)) := by
          rw [hsf_val, sub_sub_cancel, abs_of_nonneg (div_nonneg hdiff_E1 hg_pos.le)]
          calc (hH₁_N.eigenvalues i - E₁) / g
              ≤ (2 * C_off * Real.exp (-c_off * (p : ℝ))) / g := div_le_div_of_nonneg_right hdiff_E1_le hg_pos.le
            _ = (2 * C_off / g) * Real.exp (-c_off * (p : ℝ)) := by ring
        -- Elementary bound `|exp x - 1| ≤ 3 * |x|` for `|x| ≤ 1`:
        let x : ℝ := -τ * (hH₁_N.eigenvalues i - (E_star u + E_star v))
        have hx_le : |x| ≤ τ * (C_off * Real.exp (-c_off * (p : ℝ))) := by
          dsimp only [x]; rw [abs_mul, abs_neg, abs_of_nonneg hτ_nn]
          exact mul_le_mul_of_nonneg_left hlow hτ_nn
        have hx_le1 : |x| ≤ 1 := le_trans hx_le hτ_Coff_le1
        have hexp_err : |Real.exp x - 1| ≤ 3 * |x| := by
          have hlo : -|x| ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x, neg_abs_le x]
          have hhi_e : Real.exp x - 1 ≤ 3 * |x| := by
            have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
            have h2 := Real.exp_bound (x := |x|) (by rw [abs_of_nonneg (abs_nonneg x)]; exact hx_le1) (n := 1) (by norm_num)
            simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
              Nat.succ_eq_add_one, Nat.reduceAdd, Nat.factorial_one, mul_one] at h2
            have h3 : Real.exp |x| - 1 ≤ |(|x|)| * 2 := (abs_sub_le_iff.mp h2).1
            rw [abs_abs] at h3
            linarith [abs_nonneg x]
          rw [abs_le]; exact ⟨by linarith [abs_nonneg x], hhi_e⟩
        have hexp_err' : |Real.exp x - 1| ≤ (3 * C_τ * (n : ℝ) * C_off) * Real.exp (-c_off * (p : ℝ)) := by
          calc |Real.exp x - 1| ≤ 3 * |x| := hexp_err
            _ ≤ 3 * (τ * (C_off * Real.exp (-c_off * (p : ℝ)))) := by linarith
            _ ≤ 3 * ((C_τ * (n : ℝ)) * (C_off * Real.exp (-c_off * (p : ℝ)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτ_hi (by positivity)) (by norm_num)
            _ = (3 * C_τ * (n : ℝ) * C_off) * Real.exp (-c_off * (p : ℝ)) := by ring
        calc |Real.exp x - StarJoining.specFilter g (hH₁_N.eigenvalues i - E₁)|
            = |(Real.exp x - 1) + (1 - StarJoining.specFilter g (hH₁_N.eigenvalues i - E₁))| := by ring_nf
          _ ≤ |Real.exp x - 1| + |1 - StarJoining.specFilter g (hH₁_N.eigenvalues i - E₁)| := abs_add_le _ _
          _ ≤ (3 * C_τ * (n : ℝ) * C_off) * Real.exp (-c_off * (p : ℝ)) +
                (2 * C_off / g) * Real.exp (-c_off * (p : ℝ)) := add_le_add hexp_err' hsf_err
          _ ≤ B1 := by dsimp only [B1]; linarith [Real.exp_pos (-(c_τ * g_off / 2) * (n : ℝ))]
      · rw [hE_net_eq] at hE_off_bd
        have hsf0 : StarJoining.specFilter g (hH₁_N.eigenvalues i - E₁) = 0 :=
          StarJoining.specFilter_eq_zero hg_pos (by linarith)
        rw [hsf0, sub_zero, abs_of_pos (Real.exp_pos _)]
        have hgap_off : g_off / 2 ≤ hH₁_N.eigenvalues i - (E_star u + E_star v) := by
          have h1 : E₁ ≥ (E_star u + E_star v) - C_off * Real.exp (-c_off * (p : ℝ)) := by
            linarith [(abs_le.mp hE_off_bd).1]
          have h2 : C_off * Real.exp (-c_off * (p : ℝ)) ≤ g_off / 4 := by
            linarith [min_le_right g g_off]
          linarith
        have hexp_hi : Real.exp (-τ * (hH₁_N.eigenvalues i - (E_star u + E_star v))) ≤
            Real.exp (-(c_τ * g_off / 2) * (n : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : (c_τ * (n : ℝ)) * (g_off / 2) ≤ τ * (hH₁_N.eigenvalues i - (E_star u + E_star v)) :=
            mul_le_mul hτ_lo hgap_off (by positivity) hτ_nn
          linarith
        dsimp only [B1]
        have hnn1 : 0 ≤ (3 * C_τ * (n : ℝ) * C_off + 2 * C_off / g) * Real.exp (-c_off * (p : ℝ)) := by positivity
        linarith
    -- Combine Terms 1 and 2 and show total ≤ `exp(-c_blk * n)`:
    rw [hsplit_R]
    refine opNormBoundGen_mono (opNormBoundGen_add hTerm1 hTerm2) ?_
    have hexp_off_r : Real.exp (-c_off * (p : ℝ)) ≤ Real.exp (-c_raw * (n : ℝ)) := by
      have h1 : c_raw ≤ c_off / 4 := min_le_left _ _
      exact Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_left hnp_ge hc_off.le,
                  mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)])
    have hexp_net_r : Real.exp (-c_net * (p : ℝ)) ≤ Real.exp (-c_raw * (n : ℝ)) := by
      have h1 : c_raw ≤ c_net / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
      exact Real.exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_left hnp_ge hc_net.le,
                  mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)])
    have hexp_hi_r : Real.exp (-(c_τ * g_off / 2) * (n : ℝ)) ≤ Real.exp (-c_raw * (n : ℝ)) := by
      have h1 : c_raw ≤ c_τ * g_off / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)])
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hsum_le : B1 + (C_net / g) * Real.exp (-c_net * (p : ℝ)) ≤ (K_err * (n : ℝ)) * Real.exp (-c_raw * (n : ℝ)) := by
      dsimp only [B1, K_err]
      have h1 : (3 * C_τ * (n : ℝ) * C_off + 2 * C_off / g) * Real.exp (-c_off * (p : ℝ)) ≤
          (3 * C_τ * (n : ℝ) * C_off + 2 * C_off / g) * Real.exp (-c_raw * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_off_r (by positivity)
      have h2 : (C_net / g) * Real.exp (-c_net * (p : ℝ)) ≤ (C_net / g) * Real.exp (-c_raw * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp_net_r (by positivity)
      have h3 : 3 * C_τ * (n : ℝ) * C_off + 2 * C_off / g + 1 + C_net / g ≤
          (3 * C_τ * C_off + 2 * C_off / g + C_net / g + 1) * (n : ℝ) := by
        have hnn : 0 ≤ 2 * C_off / g + C_net / g + 1 := by positivity
        have hm := mul_le_mul_of_nonneg_left hn_ge1 hnn
        linarith
      calc (3 * C_τ * (n : ℝ) * C_off + 2 * C_off / g) * Real.exp (-c_off * (p : ℝ)) +
              Real.exp (-(c_τ * g_off / 2) * (n : ℝ)) + (C_net / g) * Real.exp (-c_net * (p : ℝ))
          ≤ (3 * C_τ * (n : ℝ) * C_off + 2 * C_off / g) * Real.exp (-c_raw * (n : ℝ)) +
              Real.exp (-c_raw * (n : ℝ)) + (C_net / g) * Real.exp (-c_raw * (n : ℝ)) := by linarith
        _ = (3 * C_τ * (n : ℝ) * C_off + 2 * C_off / g + 1 + C_net / g) * Real.exp (-c_raw * (n : ℝ)) := by ring
        _ ≤ ((3 * C_τ * C_off + 2 * C_off / g + C_net / g + 1) * (n : ℝ)) * Real.exp (-c_raw * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    have hpoly_le : K_err * (n : ℝ) ≤ Real.exp (c_blk * (n : ℝ)) := by
      have hlinB : (c_blk / 2) * (n : ℝ) ≤ Real.exp ((c_blk / 2) * (n : ℝ)) := by
        linarith [Real.add_one_le_exp ((c_blk / 2) * (n : ℝ))]
      have hlog2 : Real.log (K_err / c_blk + 1) + 2 < (c_blk / 2) * (n : ℝ) := by
        have h1 : Real.log (K_err / c_blk + 1) / (c_blk / 2) + 4 / c_blk < (n : ℝ) := lt_of_lt_of_le hn_cut2 hn_ge_cut2
        have h2 : (Real.log (K_err / c_blk + 1) / (c_blk / 2) + 4 / c_blk) * (c_blk / 2) < (n : ℝ) * (c_blk / 2) :=
          mul_lt_mul_of_pos_right h1 (by positivity)
        have hL : (Real.log (K_err / c_blk + 1) / (c_blk / 2) + 4 / c_blk) * (c_blk / 2) =
            Real.log (K_err / c_blk + 1) + 2 := by field_simp [hc_blk.ne']; ring
        linarith
      have hexp2 : 2 * (K_err / c_blk) ≤ Real.exp ((c_blk / 2) * (n : ℝ)) := by
        have h1 : Real.exp (Real.log (K_err / c_blk + 1) + 2) ≤ Real.exp ((c_blk / 2) * (n : ℝ)) :=
          Real.exp_le_exp.mpr hlog2.le
        rw [Real.exp_add, Real.exp_log (by positivity)] at h1
        have he2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have h2 : 2 * (K_err / c_blk) ≤ (K_err / c_blk + 1) * Real.exp 2 :=
          calc 2 * (K_err / c_blk) = (K_err / c_blk) * 2 := by ring
            _ ≤ (K_err / c_blk + 1) * Real.exp 2 :=
              mul_le_mul (by linarith) he2 (by norm_num) (by positivity)
        exact le_trans h2 h1
      calc K_err * (n : ℝ)
          = (2 * (K_err / c_blk)) * ((c_blk / 2) * (n : ℝ)) := by field_simp [hc_blk.ne']
        _ ≤ Real.exp ((c_blk / 2) * (n : ℝ)) * Real.exp ((c_blk / 2) * (n : ℝ)) :=
            mul_le_mul hexp2 hlinB (by positivity) (Real.exp_pos _).le
        _ = Real.exp (c_blk * (n : ℝ)) := by rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
    calc B1 + (C_net / g) * Real.exp (-c_net * (p : ℝ))
        ≤ (K_err * (n : ℝ)) * Real.exp (-c_raw * (n : ℝ)) := hsum_le
      _ ≤ Real.exp (c_blk * (n : ℝ)) * Real.exp (-c_raw * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hpoly_le (Real.exp_pos _).le
      _ = Real.exp (-c_blk * (n : ℝ)) := by
          rw [← Real.exp_add]; exact congrArg Real.exp (by dsimp only [c_blk]; ring)
  · -- `Kmat u v = D u v * (D u v)ᴴ + R u v`
    intro u v; dsimp only [R]; abel

end Part3DoubledStarBlock

/-! ## Section 4: `lem:move` for Experiments `R` and `P` (Section 5.3) -/

section Part4LemMoveRP

open Filter

local instance instDecidableEqChainIdx (k : ℕ) : DecidableEq (ChainIdx k) :=
  Fintype.decidablePiFintype

local instance instDecidableEqSegNodeFun {S : Type} [Fintype S] [DecidableEq S] (L : S → ℕ) :
    DecidableEq (StarJoining.SegNode L → CellIdx) :=
  Fintype.decidablePiFintype

local instance instDecidableEqArmFun (kArms k_a : ℕ) :
    DecidableEq (Fin kArms → ChainIdx k_a) :=
  Fintype.decidablePiFintype

/-! ### 4A. Generalized Multi-Slice Trotter Contraction (`rawStepProp`) & Transfer-Matrix Bridges -/

/-- Multi-step raw propagator on a remaining piece `(H₀, Bs, tip)`:
    at each Trotter step `ℓ`, applies `exp(-δ H₀) * ∏_{B ∈ Bs} (I - δ B) * ∏_r A_{h_r(ℓ)}(tip_r)`. -/
def rawStepProp {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {H₀ : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian)
    (Bs : List (Matrix ι ι ℂ))
    (tip : Fin p → Fin 3 → Matrix ι ι ℂ) (s : ℕ) (t : ℝ) (h : Fin p → HistIdx s) : Matrix ι ι ℂ :=
  let δ := t / (s : ℝ)
  finProd (fun ℓ : Fin s =>
    hermExp hH₀ δ *
      (Bs.map fun B => (1 : Matrix ι ι ℂ) - ((δ : ℝ) : ℂ) • B).prod *
      finProd (fun r : Fin p => tipAOpRaw tip δ r (h r ℓ)))

private lemma kronecker_sub_local {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B C : Matrix β β ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [mul_sub]

private lemma sub_kronecker_local {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix α α ℂ) (C : Matrix β β ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp [sub_mul]

private lemma kronecker_neg_local {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp

private lemma neg_kronecker_local {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨_, _⟩ ⟨_, _⟩; simp

private lemma sum_tipAOpRaw_kron_weighted {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {p : ℕ}
    (tip₁ : Fin p → Fin 3 → Matrix ι₁ ι₁ ℂ) (tip₂ : Fin p → Fin 3 → Matrix ι₂ ι₂ ℂ)
    (sgn : Fin 4 → ℝ) (hsgn0 : sgn 0 = 1) {τ : ℝ} (hτ : 0 ≤ τ) (r : Fin p) :
    ∑ a : Fin 4, ((sgn a : ℝ) : ℂ) • (tipAOpRaw tip₁ τ r a ⊗ₖ tipAOpRaw tip₂ τ r a) =
      (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) -
        ((τ : ℝ) : ℂ) • (∑ β : Fin 3,
          ((sgn ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) • (tip₁ r β ⊗ₖ tip₂ r β)) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_three]
  dsimp only [tipAOpRaw]
  have h0 : ((sgn 0 : ℝ) : ℂ) = 1 := by rw [hsgn0, Complex.ofReal_one]
  have hcoeff : Complex.I * ((Real.sqrt τ : ℝ) : ℂ) * (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) = -((τ : ℝ) : ℂ) := by
    have hsq : ((Real.sqrt τ : ℝ) : ℂ) * ((Real.sqrt τ : ℝ) : ℂ) = ((τ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hτ]
    calc Complex.I * ((Real.sqrt τ : ℝ) : ℂ) * (Complex.I * ((Real.sqrt τ : ℝ) : ℂ))
        = (Complex.I * Complex.I) * (((Real.sqrt τ : ℝ) : ℂ) * ((Real.sqrt τ : ℝ) : ℂ)) := by ring
      _ = -((τ : ℝ) : ℂ) := by rw [Complex.I_mul_I, hsq]; ring
  have hm' : ∀ s : ℂ, s * ((Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) * (Complex.I * ((Real.sqrt τ : ℝ) : ℂ))) =
      -(((τ : ℝ) : ℂ) * s) := fun s => by rw [hcoeff]; ring
  rw [Matrix.one_kronecker_one, h0, one_smul]
  simp only [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, hm', neg_smul, smul_add]
  abel

private lemma one_kron_list_step_prod {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (Bs : List (Matrix ι₂ ι₂ ℂ)) (δ : ℂ) :
    (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (Bs.map fun B => (1 : Matrix ι₂ ι₂ ℂ) - δ • B).prod =
      ((Bs.map fun B => (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ B).map
        fun B => (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) - δ • B).prod := by
  induction Bs with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.map_cons, List.prod_cons, ← ih]
    symm
    rw [← Matrix.one_kronecker_one, ← Matrix.kronecker_smul, ← kronecker_sub_local,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private lemma one_kron_list_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (Bs : List (Matrix ι₂ ι₂ ℂ)) :
    (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ Bs.sum = (Bs.map fun B => (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ B).sum := by
  induction Bs with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.sum_cons, List.map_cons, Matrix.kronecker_add, ih]

private lemma finProd_smul_local {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {m : ℕ} (c : Fin m → ℂ) (M : Fin m → Matrix α α ℂ),
      finProd (fun i => c i • M i) = (∏ i : Fin m, c i) • finProd M
  | 0, _, _ => by simp [finProd_zero]
  | m + 1, c, M => by
      rw [finProd_succ, finProd_succ, Fin.prod_univ_succ,
        finProd_smul_local (fun i => c i.succ) (fun i => M i.succ),
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private lemma sum_rawProp_rawStepProp_kron {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {p : ℕ}
    {H₁ : Matrix ι₁ ι₁ ℂ} (hH₁ : H₁.IsHermitian) (tip₁ : Fin p → Fin 3 → Matrix ι₁ ι₁ ℂ)
    {H_B0 : Matrix ι₂ ι₂ ℂ} (hH_B0 : H_B0.IsHermitian) (Bs_B : List (Matrix ι₂ ι₂ ℂ))
    (tip₂ : Fin p → Fin 3 → Matrix ι₂ ι₂ ℂ)
    (sgn : Fin p → Fin 4 → ℝ) (hsgn0 : ∀ r, sgn r 0 = 1)
    (s : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let Bs_all : List (Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) :=
      (Bs_B.map fun B => (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ B) ++
      (List.finRange p).map (fun r => ∑ β : Fin 3,
        ((sgn r ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) • (tip₁ r β ⊗ₖ tip₂ r β))
    ∑ h : Fin p → HistIdx s,
      (∏ r : Fin p, ∏ ℓ : Fin s, ((sgn r (h r ℓ) : ℝ) : ℂ)) •
        (rawProp hH₁ tip₁ s t h ⊗ₖ rawStepProp hH_B0 Bs_B tip₂ s t h) =
      (hermExp (kronSum_isHermitian hH₁ hH_B0) (t / (s : ℝ)) *
        (Bs_all.map fun B => (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) - ((t / (s : ℝ) : ℝ) : ℂ) • B).prod) ^ s := by
  intro Bs_all
  set δ := t / (s : ℝ)
  have hδ : 0 ≤ δ := div_nonneg ht (Nat.cast_nonneg s)
  have hkron : ∀ h : Fin p → HistIdx s,
      (∏ r : Fin p, ∏ ℓ : Fin s, ((sgn r (h r ℓ) : ℝ) : ℂ)) •
        (rawProp hH₁ tip₁ s t h ⊗ₖ rawStepProp hH_B0 Bs_B tip₂ s t h) =
      finProd (fun ℓ : Fin s =>
        hermExp (kronSum_isHermitian hH₁ hH_B0) δ *
          ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (Bs_B.map fun B => (1 : Matrix ι₂ ι₂ ℂ) - ((δ : ℝ) : ℂ) • B).prod) *
          finProd (fun r : Fin p =>
            ((sgn r (h r ℓ) : ℝ) : ℂ) • (tipAOpRaw tip₁ δ r (h r ℓ) ⊗ₖ tipAOpRaw tip₂ δ r (h r ℓ)))) := fun h => by
    unfold rawProp rawStepProp
    rw [← kron_finProd_local, Finset.prod_comm,
      ← finProd_smul_local (fun ℓ : Fin s => ∏ r : Fin p, ((sgn r (h r ℓ) : ℝ) : ℂ))]
    refine finProd_congr fun ℓ => ?_
    change (∏ r : Fin p, ((sgn r (h r ℓ) : ℝ) : ℂ)) •
        ((hermExp hH₁ δ * finProd (fun r => tipAOpRaw tip₁ δ r (h r ℓ))) ⊗ₖ
          (hermExp hH_B0 δ * (Bs_B.map fun B => (1 : Matrix ι₂ ι₂ ℂ) - ((δ : ℝ) : ℂ) • B).prod *
            finProd (fun r => tipAOpRaw tip₂ δ r (h r ℓ)))) = _
    rw [finProd_smul_local, Matrix.mul_smul, Matrix.mul_assoc (hermExp hH_B0 δ),
      Matrix.mul_kronecker_mul, ← hermExp_kronSum hH₁ hH_B0 δ,
      ← Matrix.one_mul (finProd fun r => tipAOpRaw tip₁ δ r (h r ℓ)),
      Matrix.mul_kronecker_mul (1 : Matrix ι₁ ι₁ ℂ),
      Matrix.mul_assoc, ← kron_finProd_local]
  simp_rw [hkron]
  let e : (Fin p → Fin s → Fin 4) ≃ (Fin s → Fin p → Fin 4) := Equiv.piComm _
  rw [← e.symm.sum_comp]
  have hflip : ∀ v : Fin s → Fin p → Fin 4,
      (finProd fun ℓ : Fin s =>
        hermExp (kronSum_isHermitian hH₁ hH_B0) δ *
          ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (Bs_B.map fun B => (1 : Matrix ι₂ ι₂ ℂ) - ((δ : ℝ) : ℂ) • B).prod) *
          finProd (fun r : Fin p =>
            ((sgn r (e.symm v r ℓ) : ℝ) : ℂ) •
              (tipAOpRaw tip₁ δ r (e.symm v r ℓ) ⊗ₖ tipAOpRaw tip₂ δ r (e.symm v r ℓ)))) =
      finProd fun ℓ : Fin s =>
        hermExp (kronSum_isHermitian hH₁ hH_B0) δ *
          ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (Bs_B.map fun B => (1 : Matrix ι₂ ι₂ ℂ) - ((δ : ℝ) : ℂ) • B).prod) *
          finProd (fun r : Fin p =>
            ((sgn r (v ℓ r) : ℝ) : ℂ) • (tipAOpRaw tip₁ δ r (v ℓ r) ⊗ₖ tipAOpRaw tip₂ δ r (v ℓ r))) := fun v =>
    finProd_congr fun ℓ => congrArg _ (finProd_congr fun r => by simp [e])
  simp_rw [hflip]
  rw [sum_finProd (F := fun (_ : Fin s) (a : Fin p → Fin 4) =>
    hermExp (kronSum_isHermitian hH₁ hH_B0) δ *
      ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (Bs_B.map fun B => (1 : Matrix ι₂ ι₂ ℂ) - ((δ : ℝ) : ℂ) • B).prod) *
      finProd (fun r : Fin p =>
        ((sgn r (a r) : ℝ) : ℂ) • (tipAOpRaw tip₁ δ r (a r) ⊗ₖ tipAOpRaw tip₂ δ r (a r))))]
  have hstep : ∀ ℓ : Fin s,
      (∑ a : Fin p → Fin 4,
        hermExp (kronSum_isHermitian hH₁ hH_B0) δ *
          ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (Bs_B.map fun B => (1 : Matrix ι₂ ι₂ ℂ) - ((δ : ℝ) : ℂ) • B).prod) *
          finProd (fun r : Fin p =>
            ((sgn r (a r) : ℝ) : ℂ) • (tipAOpRaw tip₁ δ r (a r) ⊗ₖ tipAOpRaw tip₂ δ r (a r)))) =
      hermExp (kronSum_isHermitian hH₁ hH_B0) δ *
        (Bs_all.map fun B => (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) - ((δ : ℝ) : ℂ) • B).prod := fun _ => by
    rw [← Finset.mul_sum,
      sum_finProd (F := fun (r : Fin p) (a : Fin 4) =>
        ((sgn r a : ℝ) : ℂ) • (tipAOpRaw tip₁ δ r a ⊗ₖ tipAOpRaw tip₂ δ r a)),
      Matrix.mul_assoc]
    congr 1
    dsimp only [Bs_all]
    rw [List.map_append, List.prod_append, one_kron_list_step_prod]
    congr 1
    rw [List.map_map, ← finProd_eq_list_prod_local]
    exact finProd_congr fun r => sum_tipAOpRaw_kron_weighted tip₁ tip₂ (sgn r) (hsgn0 r) hδ r
  rw [finProd_congr hstep, finProd_const]

/-- **Generalized Multi-Slice 1-Copy Contraction Limit**:
    Contracting a `MultiSlicePiece A` (switched by `u : Fin n → Bool`) against a remaining piece
    `(H_B0, Bs_B, tip_B)` with optional real tip-label sign weights `sgn r a` (`sgn r 0 = 1`)
    converges as `s → ∞` to `Tr((X_A ⊗ X_B) * ∏_j exp(-τ H_join(u_j)))`! -/
theorem tendsto_multiSlice_contract_step {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {p n : ℕ} (hn : 0 < n)
    (A : MultiSlicePiece ι₁ p)
    {H_B0 : Matrix ι₂ ι₂ ℂ} (hH_B0 : H_B0.IsHermitian)
    (Bs_B : List (Matrix ι₂ ι₂ ℂ)) (hBs_B : ∀ B ∈ Bs_B, B.IsHermitian)
    (tip_B : Fin p → Fin 3 → Matrix ι₂ ι₂ ℂ) (htip_B : ∀ r α, (tip_B r α).IsHermitian)
    (sgn : Fin p → Fin 4 → ℝ) (hsgn0 : ∀ r, sgn r 0 = 1)
    (X_A : Matrix ι₁ ι₁ ℂ) (X_B : Matrix ι₂ ι₂ ℂ)
    (u : Fin n → Bool) {τ : ℝ} (hτ : 0 ≤ τ) :
    let H_join : Bool → Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ := fun b =>
      kronSum (A.H b) (H_B0 + Bs_B.sum) +
        ∑ r : Fin p, ∑ β : Fin 3,
          ((sgn r ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) • (A.tip r β ⊗ₖ tip_B r β)
    have hH_join : ∀ b : Bool, (H_join b).IsHermitian := fun b => by
      dsimp only [H_join]
      have hBs_herm : Bs_B.sum.IsHermitian := by
        clear * - hBs_B
        induction Bs_B with
        | nil => simp [Matrix.isHermitian_zero]
        | cons B Bs ih =>
          rw [List.sum_cons]
          exact Matrix.IsHermitian.add (hBs_B B (by simp)) (ih fun B' hB' => hBs_B B' (by simp [hB']))
      refine Matrix.IsHermitian.add (kronSum_isHermitian (A.hH b) (Matrix.IsHermitian.add hH_B0 hBs_herm)) ?_
      rw [Matrix.IsHermitian, conjTranspose_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [conjTranspose_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [conjTranspose_smul, Matrix.conjTranspose_kronecker, (A.htip r β).eq, (htip_B r β).eq,
        RCLike.star_def, Complex.conj_ofReal]
    Tendsto (fun s : ℕ =>
        ∑ h : Fin p → HistIdx (n * s),
          (∏ r : Fin p, ∏ ℓ : Fin (n * s), ((sgn r (h r ℓ) : ℝ) : ℂ)) *
            multiPieceVec A X_A u s τ h *
            (X_B * rawStepProp hH_B0 Bs_B tip_B (n * s) ((n : ℝ) * τ) h).trace)
      atTop
      (nhds (((X_A ⊗ₖ X_B) * finProd (fun j : Fin n => hermExp (hH_join (u j)) τ)).trace)) := by
  intro H_join hH_join
  let Bs_all : List (Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) :=
    (Bs_B.map fun B => (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ B) ++
    (List.finRange p).map (fun r => ∑ β : Fin 3,
      ((sgn r ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) • (A.tip r β ⊗ₖ tip_B r β))
  have hsplit : ∀ b : Bool, H_join b = kronSum (A.H b) H_B0 + Bs_all.sum := fun b => by
    dsimp only [H_join, Bs_all, kronSum]
    rw [List.sum_append, ← one_kron_list_sum, list_map_finRange_sum, Matrix.kronecker_add]
    abel
  let sliceLim : ℕ → Fin n → Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ := fun s j =>
    (hermExp (kronSum_isHermitian (A.hH (u j)) hH_B0) (τ / (s : ℝ)) *
      (Bs_all.map fun B => (1 : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) - ((τ / (s : ℝ) : ℝ) : ℂ) • B).prod) ^ s
  have hslice_lim : ∀ j : Fin n,
      Tendsto (fun s => sliceLim s j) atTop (nhds (hermExp (hH_join (u j)) τ)) :=
    fun j => tendsto_trotter_list_matrix (kronSum_isHermitian (A.hH (u j)) hH_B0) Bs_all
      (hH_join (u j)) (hsplit (u j)) hτ
  have hprod_lim : Tendsto (fun s => finProd (sliceLim s)) atTop
      (nhds (finProd (fun j : Fin n => hermExp (hH_join (u j)) τ))) :=
    tendsto_finProd_mat sliceLim _ hslice_lim
  have htr_lim : Tendsto (fun s => ((X_A ⊗ₖ X_B) * finProd (sliceLim s)).trace) atTop
      (nhds (((X_A ⊗ₖ X_B) * finProd (fun j : Fin n => hermExp (hH_join (u j)) τ)).trace)) := by
    have hcont : Continuous (fun M : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ => ((X_A ⊗ₖ X_B) * M).trace) := by
      unfold Matrix.trace Matrix.diag
      refine continuous_finset_sum_local _ _ fun x _ => ?_
      simp only [Matrix.mul_apply]
      exact continuous_finset_sum_local _ _ fun y _ =>
        continuous_const.mul ((continuous_apply x).comp (continuous_apply y))
    exact hcont.continuousAt.tendsto.comp hprod_lim
  refine htr_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs_pos : 0 < s := hs
  have hdiv_eq : ((n : ℝ) * τ) / ((n * s : ℕ) : ℝ) = τ / (s : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast; field_simp [hn_ne]
  have hB_split : ∀ h : Fin p → HistIdx (n * s),
      rawStepProp hH_B0 Bs_B tip_B (n * s) ((n : ℝ) * τ) h =
      finProd (fun j : Fin n => rawStepProp hH_B0 Bs_B tip_B s τ (fun r => sliceHist j (h r))) := fun h => by
    unfold rawStepProp
    rw [hdiv_eq, finProd_split_mul]
    rfl
  have hsgn_split : ∀ h : Fin p → HistIdx (n * s),
      (∏ r : Fin p, ∏ ℓ : Fin (n * s), ((sgn r (h r ℓ) : ℝ) : ℂ)) =
      ∏ j : Fin n, ∏ r : Fin p, ∏ ℓ : Fin s, ((sgn r (sliceHist j (h r) ℓ) : ℝ) : ℂ) := fun h => by
    symm; rw [Finset.prod_comm]; symm
    refine Finset.prod_congr rfl fun r _ => ?_
    let e : Fin (n * s) ≃ Fin n × Fin s :=
      { toFun := fun k => (⟨k.val / s, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm n s))⟩,
                           ⟨k.val % s, Nat.mod_lt _ hs_pos⟩)
        invFun := fun p => ⟨p.1.val * s + p.2.val, by
          have h1 : (p.1.val + 1) * s ≤ n * s := Nat.mul_le_mul_right s p.1.isLt
          rw [add_mul, one_mul] at h1; have := p.2.isLt; omega⟩
        left_inv := fun k => Fin.ext (by dsimp; have := Nat.div_add_mod k.val s; rw [mul_comm] at this; omega)
        right_inv := fun ⟨j, ℓ⟩ => Prod.ext
          (Fin.ext (by dsimp; rw [add_comm, Nat.add_mul_div_right _ _ hs_pos, Nat.div_eq_of_lt ℓ.isLt, zero_add]))
          (Fin.ext (by dsimp; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ℓ.isLt])) }
    rw [← e.symm.prod_comp (fun k : Fin (n * s) => ((sgn r (h r k) : ℝ) : ℂ)), Fintype.prod_prod_type]
    rfl
  have hterm : ∀ h : Fin p → HistIdx (n * s),
      (∏ r : Fin p, ∏ ℓ : Fin (n * s), ((sgn r (h r ℓ) : ℝ) : ℂ)) *
        multiPieceVec A X_A u s τ h *
        (X_B * rawStepProp hH_B0 Bs_B tip_B (n * s) ((n : ℝ) * τ) h).trace =
      ((X_A ⊗ₖ X_B) *
        ((∏ r : Fin p, ∏ ℓ : Fin (n * s), ((sgn r (h r ℓ) : ℝ) : ℂ)) •
          (multiPieceProp A u s τ h ⊗ₖ rawStepProp hH_B0 Bs_B tip_B (n * s) ((n : ℝ) * τ) h))).trace := fun h => by
    unfold multiPieceVec
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_assoc, ← Matrix.mul_kronecker_mul]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
  symm
  calc ∑ h : Fin p → HistIdx (n * s),
          (∏ r : Fin p, ∏ ℓ : Fin (n * s), ((sgn r (h r ℓ) : ℝ) : ℂ)) *
            multiPieceVec A X_A u s τ h *
            (X_B * rawStepProp hH_B0 Bs_B tip_B (n * s) ((n : ℝ) * τ) h).trace
      = ((X_A ⊗ₖ X_B) * ∑ h : Fin p → HistIdx (n * s),
          (∏ r : Fin p, ∏ ℓ : Fin (n * s), ((sgn r (h r ℓ) : ℝ) : ℂ)) •
            (multiPieceProp A u s τ h ⊗ₖ rawStepProp hH_B0 Bs_B tip_B (n * s) ((n : ℝ) * τ) h)).trace := by
          simp_rw [hterm]; rw [← Matrix.trace_sum, ← Finset.mul_sum]
    _ = ((X_A ⊗ₖ X_B) * finProd (sliceLim s)).trace := by
          congr 2
          let e1 : (Fin p → HistIdx (n * s)) ≃ (Fin p → Fin n → HistIdx s) :=
            Equiv.piCongrRight fun _ => histSliceEquiv n s hs_pos
          let e : (Fin p → HistIdx (n * s)) ≃ (Fin n → Fin p → HistIdx s) := e1.trans (Equiv.piComm _)
          rw [← e.symm.sum_comp]
          have hrew : ∀ g : Fin n → Fin p → HistIdx s,
              (∏ r : Fin p, ∏ ℓ : Fin (n * s), ((sgn r (e.symm g r ℓ) : ℝ) : ℂ)) •
                (multiPieceProp A u s τ (e.symm g) ⊗ₖ rawStepProp hH_B0 Bs_B tip_B (n * s) ((n : ℝ) * τ) (e.symm g)) =
              finProd (fun j : Fin n =>
                (∏ r : Fin p, ∏ ℓ : Fin s, ((sgn r (g j r ℓ) : ℝ) : ℂ)) •
                  (rawProp (A.hH (u j)) A.tip s τ (g j) ⊗ₖ rawStepProp hH_B0 Bs_B tip_B s τ (g j))) := fun g => by
            rw [hsgn_split, hB_split]
            unfold multiPieceProp
            rw [← kron_finProd_local,
              ← finProd_smul_local (fun j : Fin n => ∏ r : Fin p, ∏ ℓ : Fin s, ((sgn r (sliceHist j (e.symm g r) ℓ) : ℝ) : ℂ))]
            refine finProd_congr fun j => ?_
            have hslice_eq : (fun r : Fin p => sliceHist j (e.symm g r)) = g j := by
              funext r
              have := (histSliceEquiv n s hs_pos).apply_symm_apply (fun j' => g j' r)
              exact congrFun this j
            have hslice_r : ∀ r : Fin p, sliceHist j (e.symm g r) = g j r := fun r => congrFun hslice_eq r
            simp_rw [hslice_r]; rfl
          simp_rw [hrew]
          rw [sum_finProd (F := fun (j : Fin n) (h_j : Fin p → HistIdx s) =>
            (∏ r : Fin p, ∏ ℓ : Fin s, ((sgn r (h_j r ℓ) : ℝ) : ℂ)) •
              (rawProp (A.hH (u j)) A.tip s τ h_j ⊗ₖ rawStepProp hH_B0 Bs_B tip_B s τ h_j))]
          exact finProd_congr fun j =>
            sum_rawProp_rawStepProp_kron (A.hH (u j)) A.tip hH_B0 Bs_B tip_B sgn hsgn0 s hτ

/-- Sum of on-site diamond cell Hamiltonians on `ChainIdx k`. -/
def chainCellsHam (k : ℕ) : Matrix (ChainIdx k) (ChainIdx k) ℂ :=
  ∑ i : Fin k, cellOpAt k i cellHam

lemma chainCellsHam_isHermitian (k : ℕ) : (chainCellsHam k).IsHermitian := by
  unfold chainCellsHam
  rw [Matrix.IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (cellOpAt_isHermitian cellHam_isHermitian).eq

/-- List of internal chain connectors on `ChainIdx k`. -/
def chainConnList (k : ℕ) : List (Matrix (ChainIdx k) (ChainIdx k) ℂ) :=
  (List.finRange (k - 1)).map fun j : Fin (k - 1) =>
    chainConnector k ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩

lemma chainConnList_isHermitian (k : ℕ) :
    ∀ B ∈ chainConnList k, B.IsHermitian := by
  intro B hB
  simp only [chainConnList, List.mem_map, List.mem_finRange, true_and] at hB
  rcases hB with ⟨j, rfl⟩
  exact chainConnector_isHermitian k _ _

lemma chainCellsHam_add_conns (k : ℕ) :
    chainCellsHam k + (chainConnList k).sum = openChainHam k := by
  unfold chainCellsHam chainConnList openChainHam
  rw [list_map_finRange_sum]

lemma hermExp_chainCellsHam (k : ℕ) (δ : ℝ) :
    hermExp (chainCellsHam_isHermitian k) δ = chainKron k (fun _ => cellProp δ) := by
  set U0 : Matrix CellIdx CellIdx ℂ :=
    (cellHam_isHermitian.eigenvectorUnitary : Matrix CellIdx CellIdx ℂ)
  have hU0_1 : U0 * U0ᴴ = 1 := Unitary.coe_mul_star_self cellHam_isHermitian.eigenvectorUnitary
  have hU0_2 : U0ᴴ * U0 = 1 := Unitary.coe_star_mul_self cellHam_isHermitian.eigenvectorUnitary
  set U : Matrix (ChainIdx k) (ChainIdx k) ℂ := chainKron k (fun _ => U0)
  have hU1 : U * Uᴴ = 1 := by
    dsimp only [U]; rw [chainKron_conjTranspose, chainKron_mul]
    simp_rw [hU0_1]; exact chainKron_one k
  have hU2 : Uᴴ * U = 1 := by
    dsimp only [U]; rw [chainKron_conjTranspose, chainKron_mul]
    simp_rw [hU0_2]; exact chainKron_one k
  let lam : CellIdx → ℝ := cellHam_isHermitian.eigenvalues
  let lamC : ChainIdx k → ℝ := fun c => ∑ i : Fin k, lam (c i)
  let D0 : Matrix CellIdx CellIdx ℂ := Matrix.diagonal (fun x => ((lam x : ℝ) : ℂ))
  let D : Matrix (ChainIdx k) (ChainIdx k) ℂ := Matrix.diagonal (fun c => ((lamC c : ℝ) : ℂ))
  have hD_herm : D.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    refine congrArg Matrix.diagonal (funext fun c => ?_)
    simp [RCLike.star_def, Complex.conj_ofReal]
  have hD_eq : D = ∑ i : Fin k, cellOpAt k i D0 := by
    ext r c
    simp only [D, D0, lamC, Matrix.diagonal_apply, Matrix.sum_apply, cellOpAt, Matrix.of_apply]
    by_cases hrc : r = c
    · subst hrc
      rw [ite_eq_left rfl, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    · rw [ite_eq_right hrc]; symm
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hall : ∀ j : Fin k, j ≠ i → r j = c j
      · have hri : r i ≠ c i := fun hi => hrc (funext fun j => if hj : j = i then hj ▸ hi else hall j hj)
        simp [hri]
      · simp [hall]
  have hspec0 : U0 * D0 * U0ᴴ = cellHam := by
    have hst := cellHam_isHermitian.spectral_theorem
    simpa [U0, D0, lam, Function.comp_def, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hst.symm
  have hconj : U * D * Uᴴ = chainCellsHam k := by
    rw [hD_eq, Matrix.mul_sum, Matrix.sum_mul]
    unfold chainCellsHam
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [U]
    rw [cellOpAt_eq_chainKron, cellOpAt_eq_chainKron, chainKron_conjTranspose, chainKron_mul, chainKron_mul]
    refine congrArg (chainKron k) (funext fun j => ?_)
    by_cases hji : j = i
    · subst hji; rw [Function.update_self, Function.update_self]; exact hspec0
    · rw [Function.update_of_ne hji, Function.update_of_ne hji, Matrix.mul_one]; exact hU0_1
  have hE := WireTrotter.hermFunGen_conj_unitary hD_herm (chainCellsHam_isHermitian k) U hU1 hU2 hconj
    (fun x => Real.exp (-δ * x))
  have hED := WireTrotter.hermFunGen_diagonal lamC (fun x => Real.exp (-δ * x))
  change hermFunGen (chainCellsHam_isHermitian k) (fun x => Real.exp (-δ * x)) = _
  rw [← hE, hED]
  have hdiag_kron : Matrix.diagonal (fun c : ChainIdx k => ((Real.exp (-δ * lamC c) : ℝ) : ℂ)) =
      chainKron k (fun _ => Matrix.diagonal (fun x : CellIdx => ((Real.exp (-δ * lam x) : ℝ) : ℂ))) := by
    ext r c
    unfold chainKron
    simp only [Matrix.diagonal_apply, Matrix.of_apply, lamC]
    by_cases hrc : r = c
    · subst hrc
      rw [ite_eq_left rfl, Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ => by simp
    · rw [ite_eq_right hrc]; symm
      have hex : ∃ j : Fin k, r j ≠ c j := by
        by_contra hall; push Not at hall; exact hrc (funext hall)
      rcases hex with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  rw [hdiag_kron]
  dsimp only [U]
  rw [chainKron_conjTranspose, chainKron_mul, chainKron_mul]
  refine congrArg (chainKron k) (funext fun _ => ?_)
  change U0 * Matrix.diagonal (fun x : CellIdx => ((Real.exp (-δ * lam x) : ℝ) : ℂ)) * U0ᴴ =
    hermFunGen cellHam_isHermitian (fun x => Real.exp (-δ * x))
  rfl

private lemma cellOpAt_smul_local {k : ℕ} (i : Fin k) (c : ℂ) (A : Matrix CellIdx CellIdx ℂ) :
    cellOpAt k i (c • A) = c • cellOpAt k i A := by
  ext r s; simp only [cellOpAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma cellOpAt_mul_local {k : ℕ} (i : Fin k) (A B : Matrix CellIdx CellIdx ℂ) :
    cellOpAt k i A * cellOpAt k i B = cellOpAt k i (A * B) := by
  rw [cellOpAt_eq_chainKron, cellOpAt_eq_chainKron, cellOpAt_eq_chainKron, chainKron_mul]
  refine congrArg (chainKron k) (funext fun j => ?_)
  by_cases hj : j = i
  · subst hj; rw [Function.update_self, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj, Function.update_of_ne hj, Matrix.mul_one]

private lemma finProd_one_local {α : Type*} [Monoid α] (f : Fin 1 → α) :
    finProd f = f 0 := by
  rw [finProd_succ, finProd_zero, mul_one]

private lemma finProd_two_local {α : Type*} [Monoid α] (f : Fin 2 → α) :
    finProd f = f 0 * f 1 := by
  rw [finProd_succ, finProd_one_local]; rfl

private lemma finProd_single_update_local {α : Type*} [Monoid α] :
    ∀ {m : ℕ} (i : Fin m) (x : α), finProd (fun j : Fin m => if j = i then x else 1) = x
  | 0, i, _ => i.elim0
  | m + 1, i, x => by
      rw [finProd_succ]
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp only [↓reduceIte]
        have hrest : (fun j : Fin m => if j.succ = (0 : Fin (m + 1)) then x else 1) = fun _ => 1 :=
          funext fun j => ite_eq_right (Fin.succ_ne_zero j)
        rw [hrest, finProd_const, one_pow, mul_one]
      · rw [ite_eq_right (Fin.succ_ne_zero i').symm, one_mul]
        have hrest : (fun j : Fin m => if j.succ = i'.succ then x else 1) =
            fun j : Fin m => if j = i' then x else 1 :=
          funext fun j => by simp only [Fin.succ_inj]
        rw [hrest, finProd_single_update_local i' x]

private lemma finProd_comm_left_local {α : Type*} [Monoid α] :
    ∀ {m : ℕ} (x : α) (f : Fin m → α), (∀ i, x * f i = f i * x) → x * finProd f = finProd f * x
  | 0, _, _, _ => by simp [finProd_zero]
  | m + 1, x, f, h => by
      rw [finProd_succ, ← mul_assoc, h 0, mul_assoc,
        finProd_comm_left_local x (fun i => f i.succ) (fun i => h i.succ), ← mul_assoc]

private lemma finProd_mul_of_comm_local {α : Type*} [Monoid α] :
    ∀ {m : ℕ} {f g : Fin m → α},
      (∀ i j : Fin m, f i * g j = g j * f i) →
      finProd (fun i => f i * g i) = finProd f * finProd g
  | 0, _, _, _ => by simp [finProd_zero]
  | m + 1, f, g, hcomm => by
      rw [finProd_succ, finProd_succ, finProd_succ,
        finProd_mul_of_comm_local (f := fun i : Fin m => f i.succ) (g := fun i : Fin m => g i.succ)
          (fun i j => hcomm i.succ j.succ)]
      have hm := finProd_comm_left_local (g 0) (fun i : Fin m => f i.succ) (fun i => (hcomm i.succ 0).symm)
      simp only [mul_assoc]; rw [← mul_assoc (g 0), hm, mul_assoc]

/-- Two-end tip operators of a `k`-cell open wire:
    `r = 0` is `rightTipOp` at cell `k - 1`, and `r = 1` is `leftTipOp` at cell `0`. -/
def chainTwoTips (k : ℕ) (hk : 0 < k) : Fin 2 → Fin 3 → Matrix (ChainIdx k) (ChainIdx k) ℂ
  | ⟨0, _⟩, β => cellOpAt k ⟨k - 1, by omega⟩ (rightTipOp β)
  | ⟨1, _⟩, β => cellOpAt k ⟨0, hk⟩ (leftTipOp β)

lemma chainTwoTips_isHermitian (k : ℕ) (hk : 0 < k) (r : Fin 2) (β : Fin 3) :
    (chainTwoTips k hk r β).IsHermitian := by
  fin_cases r
  · exact cellOpAt_isHermitian (rightTipOp_isHermitian β)
  · exact cellOpAt_isHermitian (leftTipOp_isHermitian β)

/-- One-end tip operator of a `k`-cell free-ended arm: `r = 0` is `leftTipOp` at cell `0`. -/
def chainOneTip (k : ℕ) (hk : 0 < k) : Fin 1 → Fin 3 → Matrix (ChainIdx k) (ChainIdx k) ℂ :=
  fun _ β => cellOpAt k ⟨0, hk⟩ (leftTipOp β)

lemma chainOneTip_isHermitian (k : ℕ) (hk : 0 < k) (r : Fin 1) (β : Fin 3) :
    (chainOneTip k hk r β).IsHermitian :=
  cellOpAt_isHermitian (leftTipOp_isHermitian β)

private lemma tipAOpRaw_chainTwoTips_zero (k : ℕ) (hk : 0 < k) (δ : ℝ) (a : Fin 4) :
    tipAOpRaw (chainTwoTips k hk) δ 0 a = cellOpAt k ⟨k - 1, by omega⟩ (rightTipA δ a) := by
  fin_cases a <;> simp [tipAOpRaw, chainTwoTips, rightTipA, cellOpAt_one, cellOpAt_smul_local]

private lemma tipAOpRaw_chainTwoTips_one (k : ℕ) (hk : 0 < k) (δ : ℝ) (a : Fin 4) :
    tipAOpRaw (chainTwoTips k hk) δ 1 a = cellOpAt k ⟨0, hk⟩ (leftTipA δ a) := by
  fin_cases a <;> simp [tipAOpRaw, chainTwoTips, leftTipA, cellOpAt_one, cellOpAt_smul_local]

private lemma open_connectors_chainKron_local (k : ℕ) (hk : 0 < k) (δ : ℝ)
    (α : Fin (k - 1) → Fin 4) :
    finProd (fun j : Fin (k - 1) =>
      cellOpAt k ⟨j.val, by omega⟩ (rightTipA δ (α j)) *
        cellOpAt k ⟨j.val + 1, by omega⟩ (leftTipA δ (α j))) =
    chainKron k (fun i =>
      leftTipA δ (if h : i.val = 0 then 0 else α ⟨i.val - 1, by omega⟩) *
        rightTipA δ (if h : i.val < k - 1 then α ⟨i.val, h⟩ else 0)) := by
  simp_rw [cellOpAt_eq_chainKron, chainKron_mul]
  rw [chainKron_finProd]
  congr 1; funext i
  rw [finProd_mul_of_comm_local]
  · have hR : finProd (fun j : Fin (k - 1) =>
        Function.update (fun _ : Fin k => (1 : Matrix CellIdx CellIdx ℂ)) ⟨j.val, by omega⟩ (rightTipA δ (α j)) i) =
        rightTipA δ (if h : i.val < k - 1 then α ⟨i.val, h⟩ else 0) := by
      by_cases hi : i.val < k - 1
      · let j0 : Fin (k - 1) := ⟨i.val, hi⟩
        have heq : (fun j : Fin (k - 1) =>
            Function.update (fun _ : Fin k => (1 : Matrix CellIdx CellIdx ℂ)) ⟨j.val, by omega⟩ (rightTipA δ (α j)) i) =
            (fun j : Fin (k - 1) => if j = j0 then rightTipA δ (α j0) else 1) := by
          funext j; by_cases hj : j = j0
          · subst hj; simp [j0]
          · have hne : i ≠ ⟨j.val, by omega⟩ := fun h => hj (Fin.ext (by simp [j0, h]))
            simp [hj, Function.update, hne]
        rw [heq, finProd_single_update_local, dite_eq_left hi]
      · have hzero : (fun j : Fin (k - 1) =>
            Function.update (fun _ : Fin k => (1 : Matrix CellIdx CellIdx ℂ)) ⟨j.val, by omega⟩ (rightTipA δ (α j)) i) =
            fun _ => 1 := funext fun j => by
          have hne : i ≠ ⟨j.val, by omega⟩ := fun h => hi (by have := congrArg Fin.val h; exact lt_of_eq_of_lt this j.isLt)
          simp [Function.update, hne]
        rw [hzero, finProd_const, one_pow, dite_eq_right hi]; rfl
    have hL : finProd (fun j : Fin (k - 1) =>
        Function.update (fun _ : Fin k => (1 : Matrix CellIdx CellIdx ℂ)) ⟨j.val + 1, by omega⟩ (leftTipA δ (α j)) i) =
        leftTipA δ (if h : i.val = 0 then 0 else α ⟨i.val - 1, by omega⟩) := by
      by_cases hi0 : i.val = 0
      · have hzero : (fun j : Fin (k - 1) =>
            Function.update (fun _ : Fin k => (1 : Matrix CellIdx CellIdx ℂ)) ⟨j.val + 1, by omega⟩ (leftTipA δ (α j)) i) =
            fun _ => 1 := funext fun j => by
          have hne : i ≠ ⟨j.val + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          simp [Function.update, hne]
        rw [hzero, finProd_const, one_pow, dite_eq_left hi0]; rfl
      · let j0 : Fin (k - 1) := ⟨i.val - 1, by omega⟩
        have heq : (fun j : Fin (k - 1) =>
            Function.update (fun _ : Fin k => (1 : Matrix CellIdx CellIdx ℂ)) ⟨j.val + 1, by omega⟩ (leftTipA δ (α j)) i) =
            (fun j : Fin (k - 1) => if j = j0 then leftTipA δ (α j0) else 1) := by
          funext j; by_cases hj : j = j0
          · subst hj; have hEq : i = ⟨j0.val + 1, by omega⟩ := Fin.ext (by simp [j0]; omega)
            rw [ite_eq_left rfl, hEq, Function.update_self]
          · have hne : i ≠ ⟨j.val + 1, by omega⟩ := fun h => hj (Fin.ext (by
              have := congrArg Fin.val h; simp [j0] at this ⊢; omega))
            simp [hj, Function.update, hne]
        rw [heq, finProd_single_update_local, dite_eq_right hi0]
    rw [hR, hL, rightTipA_comm_leftTipA]
  · intro j1 j2; simp only [Function.update_apply]; split_ifs <;> simp [rightTipA_comm_leftTipA]

private lemma chainOp_open_connectors_with_ends (k : ℕ) (hk : 0 < k) (δ : ℝ)
    (α : Fin (k - 1) → Fin 4) (aL aR : Fin 4) :
    finProd (fun j : Fin (k - 1) =>
        cellOpAt k ⟨j.val, by omega⟩ (rightTipA δ (α j)) *
          cellOpAt k ⟨j.val + 1, by omega⟩ (leftTipA δ (α j))) *
      cellOpAt k ⟨k - 1, by omega⟩ (rightTipA δ aR) *
      cellOpAt k ⟨0, hk⟩ (leftTipA δ aL) =
    chainKron k (fun i =>
      leftTipA δ (if h : i.val = 0 then aL else α ⟨i.val - 1, by omega⟩) *
        rightTipA δ (if h : i.val < k - 1 then α ⟨i.val, h⟩ else aR)) := by
  have hopen := open_connectors_chainKron_local k hk δ α
  rw [hopen, Matrix.mul_assoc]
  have hends : cellOpAt k ⟨k - 1, by omega⟩ (rightTipA δ aR) * cellOpAt k ⟨0, hk⟩ (leftTipA δ aL) =
      chainKron k (fun i =>
        (if i.val = 0 then leftTipA δ aL else 1) * (if i.val = k - 1 then rightTipA δ aR else 1)) := by
    have hcomm : cellOpAt k ⟨k - 1, by omega⟩ (rightTipA δ aR) * cellOpAt k ⟨0, hk⟩ (leftTipA δ aL) =
        cellOpAt k ⟨0, hk⟩ (leftTipA δ aL) * cellOpAt k ⟨k - 1, by omega⟩ (rightTipA δ aR) := by
      by_cases hk1 : k = 1
      · subst hk1
        change cellOpAt 1 0 (rightTipA δ aR) * cellOpAt 1 0 (leftTipA δ aL) =
          cellOpAt 1 0 (leftTipA δ aL) * cellOpAt 1 0 (rightTipA δ aR)
        rw [cellOpAt_mul_local, cellOpAt_mul_local, rightTipA_comm_leftTipA]
      · exact cellOpAt_comm_ne (fun h => hk1 (by have := congrArg Fin.val h; dsimp at this; omega)) _ _
    rw [hcomm, cellOpAt_eq_chainKron, cellOpAt_eq_chainKron, chainKron_mul]
    refine congrArg (chainKron k) (funext fun i => ?_)
    have h1 : Function.update (fun _ : Fin k => (1 : Matrix CellIdx CellIdx ℂ)) ⟨0, hk⟩ (leftTipA δ aL) i =
        if i.val = 0 then leftTipA δ aL else 1 := by
      by_cases hi : i.val = 0
      · have hEq : i = ⟨0, hk⟩ := Fin.ext hi; rw [hEq, Function.update_self, ite_eq_left rfl]
      · have hne : i ≠ ⟨0, hk⟩ := fun h => hi (congrArg Fin.val h)
        rw [Function.update_of_ne hne, ite_eq_right hi]
    have h2 : Function.update (fun _ : Fin k => (1 : Matrix CellIdx CellIdx ℂ)) ⟨k - 1, by omega⟩ (rightTipA δ aR) i =
        if i.val = k - 1 then rightTipA δ aR else 1 := by
      by_cases hi : i.val = k - 1
      · have hEq : i = ⟨k - 1, by omega⟩ := Fin.ext hi; rw [hEq, Function.update_self, ite_eq_left rfl]
      · have hne : i ≠ ⟨k - 1, by omega⟩ := fun h => hi (congrArg Fin.val h)
        rw [Function.update_of_ne hne, ite_eq_right hi]
    rw [h1, h2]
  rw [hends, chainKron_mul]
  refine congrArg (chainKron k) (funext fun i => ?_)
  have hL0 : leftTipA δ 0 = 1 := rfl
  have hR0 : rightTipA δ 0 = 1 := rfl
  by_cases h0 : i.val = 0 <;> by_cases hlt : i.val < k - 1
  · have hne : i.val ≠ k - 1 := by omega
    rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left hlt, dite_eq_left hlt,
      ite_eq_left h0, ite_eq_right hne, hL0, Matrix.one_mul, Matrix.mul_one]
    exact rightTipA_comm_leftTipA δ (α ⟨i.val, hlt⟩) aL
  · have heq : i.val = k - 1 := by omega
    rw [dite_eq_left h0, dite_eq_left h0, dite_eq_right hlt, dite_eq_right hlt,
      ite_eq_left h0, ite_eq_left heq, hL0, hR0, Matrix.one_mul, Matrix.one_mul]
  · have hne : i.val ≠ k - 1 := by omega
    rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left hlt, dite_eq_left hlt,
      ite_eq_right h0, ite_eq_right hne, Matrix.one_mul, Matrix.mul_one]
  · have heq : i.val = k - 1 := by omega
    rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right hlt, dite_eq_right hlt,
      ite_eq_right h0, ite_eq_left heq, hR0, Matrix.one_mul, Matrix.mul_one]

private lemma mat_pow_apply_succ_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) :
    ∀ (k' : ℕ) (a b : ι),
      (T ^ (k' + 1)) a b =
        ∑ u : Fin k' → ι, ∏ i : Fin (k' + 1),
          T (if h0 : i.val = 0 then a else u ⟨i.val - 1, by omega⟩)
            (if h1 : i.val < k' then u ⟨i.val, h1⟩ else b)
  | 0, a, b => by simp
  | m + 1, a, b => by
      rw [pow_succ, Matrix.mul_apply]
      have hrew : (∑ x : ι, (T ^ (m + 1)) a x * T x b) =
          ∑ x : ι, (∑ u : Fin m → ι, ∏ i : Fin (m + 1),
            T (if h0 : i.val = 0 then a else u ⟨i.val - 1, by omega⟩)
              (if h1 : i.val < m then u ⟨i.val, h1⟩ else x)) * T x b :=
        Finset.sum_congr rfl fun x _ => congrArg (· * T x b) (mat_pow_apply_succ_local T m a x)
      rw [hrew]
      let e : (Fin (m + 1) → ι) ≃ (Fin m → ι) × ι :=
        { toFun := fun u => (fun j => u ⟨j.val, by omega⟩, u ⟨m, by omega⟩)
          invFun := fun p j => if hj : j.val < m then p.1 ⟨j.val, hj⟩ else p.2
          left_inv := fun u => funext fun j => by
            by_cases hj : j.val < m
            · simp [hj]
            · have hjm : j.val = m := by have := j.isLt; omega
              have hj_eq : j = ⟨m, by omega⟩ := Fin.ext hjm
              dsimp only; rw [dite_eq_right hj, hj_eq]
          right_inv := fun ⟨u, x⟩ => Prod.ext (funext fun j => by simp [j.isLt]) (by simp) }
      symm
      rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hlt1 : i.val < m + 1 := i.isLt
        by_cases h0 : i.val = 0 <;> by_cases hlt : i.val < m
        · simp only [Fin.val_castSucc, h0, Nat.zero_lt_succ, ↓reduceDIte, e, Equiv.coe_fn_symm_mk]
        · simp only [Fin.val_castSucc, h0, Nat.zero_lt_succ, ↓reduceDIte, e, Equiv.coe_fn_symm_mk]
        · have hsub : i.val - 1 < m := by omega
          simp only [Fin.val_castSucc, h0, hlt, hlt1, hsub, ↓reduceDIte, e, Equiv.coe_fn_symm_mk]
        · have hsub : i.val - 1 < m := by omega
          simp only [Fin.val_castSucc, h0, hlt, hlt1, hsub, ↓reduceDIte, e, Equiv.coe_fn_symm_mk]
      · have hne0 : ¬ (m + 1 = 0) := by omega
        have hnlt : ¬ (m + 1 < m + 1) := by omega
        have hltm : ¬ (m < m) := by omega
        simp only [Fin.val_last, hne0, hnlt, Nat.add_sub_cancel, hltm, ↓reduceDIte, e, Equiv.coe_fn_symm_mk]

/-- Exact finite-`s` identity for general `(u, v)` entry of `(transferMat s t) ^ k` via `rawStepProp`. -/
lemma transferMat_pow_eq_rawStepProp (k : ℕ) (hk : 0 < k) (s : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (h : Fin 2 → HistIdx s) :
    ((((transferMat s t) ^ k) (h 1) (h 0) : ℝ) : ℂ) =
      ((1 : Matrix (ChainIdx k) (ChainIdx k) ℂ) *
        rawStepProp (chainCellsHam_isHermitian k) (chainConnList k) (chainTwoTips k hk) s t h).trace := by
  have hcoe : ((((transferMat s t) ^ k) (h 1) (h 0) : ℝ) : ℂ) = ((transferMatC s t) ^ k) (h 1) (h 0) := by
    have hmap : ∀ m : ℕ, ((transferMat s t) ^ m).map (Complex.ofReal) = (transferMatC s t) ^ m := by
      have h1 : (transferMat s t).map (Complex.ofReal) = transferMatC s t := by
        ext u v
        simp only [Matrix.map_apply, transferMat]
        exact Complex.ext rfl (by simp [transferMatC_im_eq_zero])
      intro m; induction m with
      | zero => ext u v; simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
      | succ m ih =>
        rw [pow_succ, pow_succ, ← ih, ← h1]
        ext u v; simp [Matrix.mul_apply]
    simpa [Matrix.map_apply] using congr_fun (congr_fun (hmap k) (h 1)) (h 0)
  rw [hcoe, Matrix.one_mul]
  set δ := t / (s : ℝ)
  have hδ : 0 ≤ δ := div_nonneg ht (Nat.cast_nonneg s)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [mat_pow_apply_succ_local (transferMatC s t) k' (h 1) (h 0)]
  simp only [transferMatC, Matrix.of_apply]
  have h1 : ∀ u : Fin k' → HistIdx s,
      (∏ i : Fin (k' + 1),
        (finProd fun ℓ : Fin s =>
          cellProp δ *
            leftTipA δ ((if h0 : i.val = 0 then h 1 else u ⟨i.val - 1, by omega⟩) ℓ) *
            rightTipA δ ((if h1 : i.val < k' then u ⟨i.val, h1⟩ else h 0) ℓ)).trace) =
      (finProd fun ℓ : Fin s =>
        chainKron (k' + 1) fun i =>
          cellProp δ *
            leftTipA δ (if h0 : i.val = 0 then h 1 ℓ else u ⟨i.val - 1, by omega⟩ ℓ) *
            rightTipA δ (if h1 : i.val < k' then u ⟨i.val, h1⟩ ℓ else h 0 ℓ)).trace := fun u => by
    rw [← chainKron_trace, ← chainKron_finProd]
    refine congrArg Matrix.trace (finProd_congr fun ℓ =>
      congrArg (chainKron (k' + 1)) (funext fun i => ?_))
    by_cases h0 : i.val = 0 <;> by_cases hk' : i.val < k'
    · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left hk', dite_eq_left hk']
    · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_right hk', dite_eq_right hk']
    · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left hk', dite_eq_left hk']
    · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right hk', dite_eq_right hk']
  rw [Finset.sum_congr rfl fun u _ => h1 u, ← Matrix.trace_sum]
  refine congrArg Matrix.trace ?_
  let e : (Fin k' → Fin s → Fin 4) ≃ (Fin s → Fin k' → Fin 4) := Equiv.piComm _
  rw [← e.symm.sum_comp]
  have hflip : ∀ v : Fin s → Fin k' → Fin 4,
      (finProd fun ℓ : Fin s =>
        chainKron (k' + 1) fun i =>
          cellProp δ *
            leftTipA δ (if h0 : i.val = 0 then h 1 ℓ else e.symm v ⟨i.val - 1, by omega⟩ ℓ) *
            rightTipA δ (if h1 : i.val < k' then e.symm v ⟨i.val, h1⟩ ℓ else h 0 ℓ)) =
      finProd fun ℓ : Fin s =>
        chainKron (k' + 1) (fun _ => cellProp δ) *
          finProd (fun j : Fin k' =>
            cellOpAt (k' + 1) ⟨j.val, by omega⟩ (rightTipA δ (v ℓ j)) *
              cellOpAt (k' + 1) ⟨j.val + 1, by omega⟩ (leftTipA δ (v ℓ j))) *
          cellOpAt (k' + 1) ⟨k', by omega⟩ (rightTipA δ (h 0 ℓ)) *
          cellOpAt (k' + 1) ⟨0, by omega⟩ (leftTipA δ (h 1 ℓ)) := fun v => by
    refine finProd_congr fun ℓ => ?_
    have hc := chainOp_open_connectors_with_ends (k' + 1) (Nat.succ_pos k') δ (v ℓ) (h 1 ℓ) (h 0 ℓ)
    have hc' : (finProd fun j : Fin k' =>
          cellOpAt (k' + 1) ⟨j.val, by omega⟩ (rightTipA δ (v ℓ j)) *
            cellOpAt (k' + 1) ⟨j.val + 1, by omega⟩ (leftTipA δ (v ℓ j))) *
        cellOpAt (k' + 1) ⟨k', by omega⟩ (rightTipA δ (h 0 ℓ)) *
        cellOpAt (k' + 1) ⟨0, by omega⟩ (leftTipA δ (h 1 ℓ)) =
      chainKron (k' + 1) (fun i =>
        leftTipA δ (if h0 : i.val = 0 then h 1 ℓ else v ℓ ⟨i.val - 1, by omega⟩) *
          rightTipA δ (if h1 : i.val < k' then v ℓ ⟨i.val, h1⟩ else h 0 ℓ)) := by
      refine hc.trans (congrArg (chainKron (k' + 1)) (funext fun i => ?_))
      by_cases h0 : i.val = 0 <;> by_cases h1 : i.val < k'
      · rw [dite_eq_left h0, dite_eq_left (by omega : i.val < k' + 1 - 1), dite_eq_left h1]
      · rw [dite_eq_left h0, dite_eq_right (by omega : ¬ i.val < k' + 1 - 1), dite_eq_right h1]
      · rw [dite_eq_right h0, dite_eq_left (by omega : i.val < k' + 1 - 1), dite_eq_left h1]
      · rw [dite_eq_right h0, dite_eq_right (by omega : ¬ i.val < k' + 1 - 1), dite_eq_right h1]
    rw [Matrix.mul_assoc (chainKron (k' + 1) _), Matrix.mul_assoc (chainKron (k' + 1) _),
      hc', chainKron_mul]
    exact congrArg (chainKron (k' + 1)) (funext fun i => by
      simp only [e, Equiv.piComm_symm, Equiv.piComm_apply, Matrix.mul_assoc])
  rw [Finset.sum_congr rfl fun v _ => hflip v,
    sum_finProd (F := fun (ℓ : Fin s) (α : Fin k' → Fin 4) =>
      chainKron (k' + 1) (fun _ => cellProp δ) *
        finProd (fun j : Fin k' =>
          cellOpAt (k' + 1) ⟨j.val, by omega⟩ (rightTipA δ (α j)) *
            cellOpAt (k' + 1) ⟨j.val + 1, by omega⟩ (leftTipA δ (α j))) *
        cellOpAt (k' + 1) ⟨k', by omega⟩ (rightTipA δ (h 0 ℓ)) *
        cellOpAt (k' + 1) ⟨0, by omega⟩ (leftTipA δ (h 1 ℓ)))]
  unfold rawStepProp
  refine finProd_congr fun ℓ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_finProd (F := fun (j : Fin k') (a : Fin 4) =>
      cellOpAt (k' + 1) ⟨j.val, by omega⟩ (rightTipA δ a) *
        cellOpAt (k' + 1) ⟨j.val + 1, by omega⟩ (leftTipA δ a)),
    hermExp_chainCellsHam]
  have hconns : finProd (fun j : Fin k' =>
        ∑ a : Fin 4, cellOpAt (k' + 1) ⟨j.val, by omega⟩ (rightTipA δ a) *
          cellOpAt (k' + 1) ⟨j.val + 1, by omega⟩ (leftTipA δ a)) =
      ((chainConnList (k' + 1)).map fun B =>
        (1 : Matrix (ChainIdx (k' + 1)) (ChainIdx (k' + 1)) ℂ) - ((δ : ℝ) : ℂ) • B).prod := by
    unfold chainConnList
    rw [List.map_map, ← finProd_eq_list_prod_local]
    exact finProd_congr fun j => sum_connector_tipA (k' + 1) _ _ hδ
  rw [hconns, Matrix.mul_assoc (chainKron (k' + 1) _ * _), finProd_two_local,
    tipAOpRaw_chainTwoTips_zero, tipAOpRaw_chainTwoTips_one]
  rfl

/-- Exact finite-`s` identity for general `(u, v)` entry of `(transferMatX s t) ^ k` via `rawStepProp`. -/
lemma transferMatX_pow_eq_rawStepProp (k : ℕ) (hk : 0 < k) (s : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (h : Fin 2 → HistIdx s) :
    ((((StarJoining.transferMatX s t) ^ k) (h 1) (h 0) : ℝ) : ℂ) =
      (StarJoining.chainRotX k *
        rawStepProp (chainCellsHam_isHermitian k) (chainConnList k) (chainTwoTips k hk) s t h).trace := by
  have hcoe : ((((StarJoining.transferMatX s t) ^ k) (h 1) (h 0) : ℝ) : ℂ) =
      ((StarJoining.transferMatXC s t) ^ k) (h 1) (h 0) := by
    have hmap : ∀ m : ℕ, ((StarJoining.transferMatX s t) ^ m).map (Complex.ofReal) =
        (StarJoining.transferMatXC s t) ^ m := by
      have h1 : (StarJoining.transferMatX s t).map (Complex.ofReal) = StarJoining.transferMatXC s t := by
        ext u v
        simp only [Matrix.map_apply, StarJoining.transferMatX]
        exact Complex.ext rfl (by simp [StarJoining.transferMatXC_im_eq_zero])
      intro m; induction m with
      | zero => ext u v; simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
      | succ m ih =>
        rw [pow_succ, pow_succ, ← ih, ← h1]
        ext u v; simp [Matrix.mul_apply]
    simpa [Matrix.map_apply] using congr_fun (congr_fun (hmap k) (h 1)) (h 0)
  rw [hcoe]
  set δ := t / (s : ℝ)
  have hδ : 0 ≤ δ := div_nonneg ht (Nat.cast_nonneg s)
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [mat_pow_apply_succ_local (StarJoining.transferMatXC s t) k' (h 1) (h 0)]
  simp only [StarJoining.transferMatXC, Matrix.of_apply]
  have h1 : ∀ u : Fin k' → HistIdx s,
      (∏ i : Fin (k' + 1),
        (StarJoining.cellRotX * finProd fun ℓ : Fin s =>
          cellProp δ *
            leftTipA δ ((if h0 : i.val = 0 then h 1 else u ⟨i.val - 1, by omega⟩) ℓ) *
            rightTipA δ ((if h1 : i.val < k' then u ⟨i.val, h1⟩ else h 0) ℓ)).trace) =
      (StarJoining.chainRotX (k' + 1) * finProd fun ℓ : Fin s =>
        chainKron (k' + 1) fun i =>
          cellProp δ *
            leftTipA δ (if h0 : i.val = 0 then h 1 ℓ else u ⟨i.val - 1, by omega⟩ ℓ) *
            rightTipA δ (if h1 : i.val < k' then u ⟨i.val, h1⟩ ℓ else h 0 ℓ)).trace := fun u => by
    rw [← chainKron_trace, ← chainKron_mul]
    unfold StarJoining.chainRotX
    rw [← chainKron_finProd]
    refine congrArg (fun M => (chainKron (k' + 1) (fun _ => StarJoining.cellRotX) * M).trace)
      (finProd_congr fun ℓ => congrArg (chainKron (k' + 1)) (funext fun i => ?_))
    by_cases h0 : i.val = 0 <;> by_cases hk' : i.val < k'
    · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left hk', dite_eq_left hk']
    · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_right hk', dite_eq_right hk']
    · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left hk', dite_eq_left hk']
    · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right hk', dite_eq_right hk']
  rw [Finset.sum_congr rfl fun u _ => h1 u, ← Matrix.trace_sum, ← Finset.mul_sum]
  refine congrArg (fun M => (StarJoining.chainRotX (k' + 1) * M).trace) ?_
  let e : (Fin k' → Fin s → Fin 4) ≃ (Fin s → Fin k' → Fin 4) := Equiv.piComm _
  rw [← e.symm.sum_comp]
  have hflip : ∀ v : Fin s → Fin k' → Fin 4,
      (finProd fun ℓ : Fin s =>
        chainKron (k' + 1) fun i =>
          cellProp δ *
            leftTipA δ (if h0 : i.val = 0 then h 1 ℓ else e.symm v ⟨i.val - 1, by omega⟩ ℓ) *
            rightTipA δ (if h1 : i.val < k' then e.symm v ⟨i.val, h1⟩ ℓ else h 0 ℓ)) =
      finProd fun ℓ : Fin s =>
        chainKron (k' + 1) (fun _ => cellProp δ) *
          finProd (fun j : Fin k' =>
            cellOpAt (k' + 1) ⟨j.val, by omega⟩ (rightTipA δ (v ℓ j)) *
              cellOpAt (k' + 1) ⟨j.val + 1, by omega⟩ (leftTipA δ (v ℓ j))) *
          cellOpAt (k' + 1) ⟨k', by omega⟩ (rightTipA δ (h 0 ℓ)) *
          cellOpAt (k' + 1) ⟨0, by omega⟩ (leftTipA δ (h 1 ℓ)) := fun v => by
    refine finProd_congr fun ℓ => ?_
    have hc := chainOp_open_connectors_with_ends (k' + 1) (Nat.succ_pos k') δ (v ℓ) (h 1 ℓ) (h 0 ℓ)
    have hc' : (finProd fun j : Fin k' =>
          cellOpAt (k' + 1) ⟨j.val, by omega⟩ (rightTipA δ (v ℓ j)) *
            cellOpAt (k' + 1) ⟨j.val + 1, by omega⟩ (leftTipA δ (v ℓ j))) *
        cellOpAt (k' + 1) ⟨k', by omega⟩ (rightTipA δ (h 0 ℓ)) *
        cellOpAt (k' + 1) ⟨0, by omega⟩ (leftTipA δ (h 1 ℓ)) =
      chainKron (k' + 1) (fun i =>
        leftTipA δ (if h0 : i.val = 0 then h 1 ℓ else v ℓ ⟨i.val - 1, by omega⟩) *
          rightTipA δ (if h1 : i.val < k' then v ℓ ⟨i.val, h1⟩ else h 0 ℓ)) := by
      refine hc.trans (congrArg (chainKron (k' + 1)) (funext fun i => ?_))
      by_cases h0 : i.val = 0 <;> by_cases h1 : i.val < k'
      · rw [dite_eq_left h0, dite_eq_left (by omega : i.val < k' + 1 - 1), dite_eq_left h1]
      · rw [dite_eq_left h0, dite_eq_right (by omega : ¬ i.val < k' + 1 - 1), dite_eq_right h1]
      · rw [dite_eq_right h0, dite_eq_left (by omega : i.val < k' + 1 - 1), dite_eq_left h1]
      · rw [dite_eq_right h0, dite_eq_right (by omega : ¬ i.val < k' + 1 - 1), dite_eq_right h1]
    rw [Matrix.mul_assoc (chainKron (k' + 1) _), Matrix.mul_assoc (chainKron (k' + 1) _),
      hc', chainKron_mul]
    exact congrArg (chainKron (k' + 1)) (funext fun i => by
      simp only [e, Equiv.piComm_symm, Equiv.piComm_apply, Matrix.mul_assoc])
  rw [Finset.sum_congr rfl fun v _ => hflip v,
    sum_finProd (F := fun (ℓ : Fin s) (α : Fin k' → Fin 4) =>
      chainKron (k' + 1) (fun _ => cellProp δ) *
        finProd (fun j : Fin k' =>
          cellOpAt (k' + 1) ⟨j.val, by omega⟩ (rightTipA δ (α j)) *
            cellOpAt (k' + 1) ⟨j.val + 1, by omega⟩ (leftTipA δ (α j))) *
        cellOpAt (k' + 1) ⟨k', by omega⟩ (rightTipA δ (h 0 ℓ)) *
        cellOpAt (k' + 1) ⟨0, by omega⟩ (leftTipA δ (h 1 ℓ)))]
  unfold rawStepProp
  refine finProd_congr fun ℓ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_finProd (F := fun (j : Fin k') (a : Fin 4) =>
      cellOpAt (k' + 1) ⟨j.val, by omega⟩ (rightTipA δ a) *
        cellOpAt (k' + 1) ⟨j.val + 1, by omega⟩ (leftTipA δ a)),
    hermExp_chainCellsHam]
  have hconns : finProd (fun j : Fin k' =>
        ∑ a : Fin 4, cellOpAt (k' + 1) ⟨j.val, by omega⟩ (rightTipA δ a) *
          cellOpAt (k' + 1) ⟨j.val + 1, by omega⟩ (leftTipA δ a)) =
      ((chainConnList (k' + 1)).map fun B =>
        (1 : Matrix (ChainIdx (k' + 1)) (ChainIdx (k' + 1)) ℂ) - ((δ : ℝ) : ℂ) • B).prod := by
    unfold chainConnList
    rw [List.map_map, ← finProd_eq_list_prod_local]
    exact finProd_congr fun j => sum_connector_tipA (k' + 1) _ _ hδ
  rw [hconns, Matrix.mul_assoc (chainKron (k' + 1) _ * _), finProd_two_local,
    tipAOpRaw_chainTwoTips_zero, tipAOpRaw_chainTwoTips_one]
  rfl

lemma transferMatX_pow_free_eq_rawStepProp (k : ℕ) (hk : 0 < k) (s : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (h₀ : HistIdx s) :
    ((((StarJoining.transferMatX s t) ^ k) h₀ (freeHist s) : ℝ) : ℂ) =
      (StarJoining.chainRotX k *
        rawStepProp (chainCellsHam_isHermitian k) (chainConnList k) (chainOneTip k hk) s t (fun _ => h₀)).trace := by
  have h2 := transferMatX_pow_eq_rawStepProp k hk s ht ![freeHist s, h₀]
  simpa only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] using h2.trans (by
    refine congrArg (fun M => (StarJoining.chainRotX k * M).trace) ?_
    unfold rawStepProp
    refine finProd_congr fun ℓ => congrArg (fun M =>
      hermExp (chainCellsHam_isHermitian k) (t / (s : ℝ)) *
        ((chainConnList k).map fun B => (1 : Matrix (ChainIdx k) (ChainIdx k) ℂ) - ((t / (s : ℝ) : ℝ) : ℂ) • B).prod * M) ?_
    rw [finProd_two_local, finProd_one_local]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : tipAOpRaw (chainTwoTips k hk) (t / (s : ℝ)) 0 (freeHist s ℓ) = 1 := rfl
    have h1 : tipAOpRaw (chainTwoTips k hk) (t / (s : ℝ)) 1 (h₀ ℓ) =
        tipAOpRaw (chainOneTip k hk) (t / (s : ℝ)) 0 (h₀ ℓ) := by
      generalize h₀ ℓ = a; fin_cases a <;> rfl
    rw [h0, Matrix.one_mul, h1])

private lemma loopCellRotX_eq_starCellRotX : LoopExpansion.cellRotX = StarJoining.cellRotX := by
  unfold LoopExpansion.cellRotX StarJoining.cellRotX
  have h1 : (Complex.I • LoopExpansion.pauli2 0) = StarJoining.rotXHalf := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [LoopExpansion.pauli2, StarJoining.rotXHalf]
  have h2 : LoopExpansion.spin1RotX = StarJoining.rotXOne := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [LoopExpansion.spin1RotX, StarJoining.rotXOne]
  rw [h1, h2]

/-- Bridge equalities between `TransferParity` and `StarJoining` transfer/parity matrices. -/
lemma rotTransferMat_eq_transferMatX (s : ℕ) (t : ℝ) :
    TransferParity.rotTransferMat s t = StarJoining.transferMatX s t := by
  ext u v
  simp only [TransferParity.rotTransferMat, TransferParity.rotTransferMatC,
    TransferParity.genTransferMatC, StarJoining.transferMatX, StarJoining.transferMatXC,
    Matrix.map_apply, Matrix.of_apply]
  rw [Matrix.trace_mul_comm, loopCellRotX_eq_starCellRotX]

lemma histParityMat_eq_parityOp (s : ℕ) :
    TransferParity.histParityMat s = StarJoining.parityOp s := by
  ext u v
  simp only [TransferParity.histParityMat, StarJoining.parityOp, Matrix.diagonal_apply]
  split_ifs with h
  · rw [← TransferParity.histHalfTurnSign_two, histHalfTurnSign_two_eq_paritySign]
  · rfl

lemma oddProj_eq_starOddProj (s : ℕ) :
    TransferParity.oddProj s = StarJoining.oddProj s := by
  unfold TransferParity.oddProj StarJoining.oddProj
  rw [histParityMat_eq_parityOp, one_div]

lemma tendsto_oddProj_normTransferMat_pow_trace (h : BaseTraceHyp) (k : ℕ) (hk : 0 < k)
    {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun s : ℕ => (StarJoining.oddProj s * (StarJoining.normTransferMat h s B) ^ k).trace)
      atTop (nhds (TransferParity.wM h B k hk)) := by
  let scal : ℝ := Real.exp (B * bulkEnergy h)
  have hscal_pow : scal ^ k = Real.exp (B * (k : ℝ) * bulkEnergy h) := by
    dsimp [scal]; rw [← Real.exp_nat_mul]; congr 1; ring
  have h1 := ((OpenChainGap.tendsto_transferMat_pow_trace k hk hB).sub
    (TransferParity.tendsto_histParityMat_mul_transferMat_pow_trace k hk hB)).const_mul (scal ^ k / 2)
  have hval : scal ^ k / 2 * (ringPartFn k hk B - LoopExpansion.twistedRingPartFn k hk B) =
      TransferParity.wM h B k hk := by
    unfold TransferParity.wM; rw [hscal_pow]; ring
  rw [hval] at h1
  refine h1.congr fun s => ?_
  have hdef : StarJoining.normTransferMat h s B = scal • transferMat s B := rfl
  rw [hdef, smul_pow, ← oddProj_eq_starOddProj, TransferParity.oddProj, Matrix.smul_mul,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

lemma tendsto_oddProj_normTransferMatX_pow_trace (h : BaseTraceHyp) (k : ℕ) (hk : 0 < k)
    {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun s : ℕ => (StarJoining.oddProj s * (StarJoining.normTransferMatX h s B) ^ k).trace)
      atTop (nhds (TransferParity.wMX h B k hk)) := by
  let scal : ℝ := Real.exp (B * bulkEnergy h)
  have hscal_pow : scal ^ k = Real.exp (B * (k : ℝ) * bulkEnergy h) := by
    dsimp [scal]; rw [← Real.exp_nat_mul]; congr 1; ring
  have h1 := ((TransferParity.tendsto_rotTransferMat_pow_trace k hk hB).sub
    (TransferParity.tendsto_histParityMat_mul_rotTransferMat_pow_trace k hk hB)).const_mul (scal ^ k / 2)
  have hval : scal ^ k / 2 *
      ((LoopExpansion.chainGlobalRot k * NormedSpace.exp (((-B : ℝ) : ℂ) • ringChainHam k hk)).trace.re -
       (LoopExpansion.chainGlobalRot k * NormedSpace.exp (((-B : ℝ) : ℂ) • LoopExpansion.twistedRingChainHam k hk)).trace.re) =
      TransferParity.wMX h B k hk := by
    unfold TransferParity.wMX; rw [hscal_pow]; ring
  rw [hval] at h1
  refine h1.congr fun s => ?_
  have hdef : StarJoining.normTransferMatX h s B = scal • TransferParity.rotTransferMat s B := by
    rw [rotTransferMat_eq_transferMatX]; rfl
  rw [hdef, smul_pow, ← oddProj_eq_starOddProj, TransferParity.oddProj, Matrix.smul_mul,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

private lemma cauchy_schwarz_complex_real_weights {ι : Type*} [Fintype ι]
    (v : ι → ℂ) (w : ι → ℝ) :
    ‖∑ x : ι, v x * ((w x : ℝ) : ℂ)‖ ≤ Real.sqrt (normSqG v) * Real.sqrt (∑ x : ι, (w x) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x : ι => ‖v x‖) (fun x : ι => |w x|)
  have h1 : ‖∑ x : ι, v x * ((w x : ℝ) : ℂ)‖ ≤ ∑ x : ι, ‖v x‖ * |w x| :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
  have h2 : ∑ x : ι, ‖v x‖ * |w x| ≤ Real.sqrt (normSqG v) * Real.sqrt (∑ x : ι, (w x) ^ 2) := by
    have hns : normSqG v = ∑ i : ι, ‖v i‖ ^ 2 := by
      unfold normSqG; exact Finset.sum_congr rfl fun i _ => Complex.normSq_eq_norm_sq (v i)
    rw [hns, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hnn : 0 ≤ ∑ x : ι, ‖v x‖ * |w x| :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)
    rw [Real.le_sqrt hnn (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    simpa only [sq_abs] using hcs
  exact le_trans h1 h2

private lemma sum_sq_oddProj_mul_pow {s k : ℕ} (A : Matrix (HistIdx s) (HistIdx s) ℝ)
    (hA_symm : A.IsSymm) :
    ∑ a : HistIdx s, ∑ b : HistIdx s, ((StarJoining.oddProj s * A ^ k) a b) ^ 2 =
      (StarJoining.oddProj s * A ^ (2 * k)).trace := by
  have hP_symm : (StarJoining.oddProj s).IsSymm := by
    unfold StarJoining.oddProj
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one,
      (StarJoining.parityOp_isSymm s).eq]
  have hP_idem : StarJoining.oddProj s * StarJoining.oddProj s = StarJoining.oddProj s := by
    unfold StarJoining.oddProj
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, StarJoining.parityOp_mul_self]
    ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring
  have hAk_symm : (A ^ k).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_pow, hA_symm.eq]
  have htr : ∑ a : HistIdx s, ∑ b : HistIdx s, ((StarJoining.oddProj s * A ^ k) a b) ^ 2 =
      ((StarJoining.oddProj s * A ^ k) * (StarJoining.oddProj s * A ^ k)ᵀ).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  rw [htr, Matrix.transpose_mul, hAk_symm.eq, hP_symm.eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (A ^ k) (A ^ k), ← pow_add, ← two_mul, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP_idem]

/-! ### 4B. `cellRotZ` Conjugation Properties & Twist-Moving Unitary -/

private lemma rotZHalf_mul_self_local : StarJoining.rotZHalf * StarJoining.rotZHalf = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [StarJoining.rotZHalf, Matrix.mul_apply, Fin.sum_univ_two]

private lemma rotZHalf_conjTranspose_local : StarJoining.rotZHalfᴴ = -StarJoining.rotZHalf := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [StarJoining.rotZHalf]

private lemma rotZHalf_unitary_local :
    StarJoining.rotZHalf * StarJoining.rotZHalfᴴ = 1 ∧ StarJoining.rotZHalfᴴ * StarJoining.rotZHalf = 1 := by
  rw [rotZHalf_conjTranspose_local, Matrix.mul_neg, Matrix.neg_mul, rotZHalf_mul_self_local, neg_neg]
  exact ⟨rfl, rfl⟩

private lemma rotZHalf_conj_spinHalf_local (α : Fin 3) :
    StarJoining.rotZHalf * spinHalfComp α * StarJoining.rotZHalfᴴ =
      ((TransferParity.axisHalfTurnLabelSign 2 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) • spinHalfComp α := by
  fin_cases α <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [StarJoining.rotZHalf, spinHalfComp, spinHalfX, spinHalfY, spinHalfZ,
        TransferParity.axisHalfTurnLabelSign, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]

private lemma rotZHalf_conj_rotXHalf_local :
    StarJoining.rotZHalf * StarJoining.rotXHalf * StarJoining.rotZHalfᴴ = -StarJoining.rotXHalf := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [StarJoining.rotZHalf, StarJoining.rotXHalf, Matrix.mul_apply, Fin.sum_univ_two]

private lemma rotZOne_mul_self_local : StarJoining.rotZOne * StarJoining.rotZOne = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [StarJoining.rotZOne, Matrix.mul_apply, Fin.sum_univ_three]

private lemma rotZOne_conjTranspose_local : StarJoining.rotZOneᴴ = StarJoining.rotZOne := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [StarJoining.rotZOne]

private lemma rotZOne_conj_rotXOne_local :
    StarJoining.rotZOne * StarJoining.rotXOne * StarJoining.rotZOne = StarJoining.rotXOne := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [StarJoining.rotZOne, StarJoining.rotXOne, Matrix.mul_apply, Fin.sum_univ_three]

private lemma rotZOne_conj_spin1X : StarJoining.rotZOne * spin1X * StarJoining.rotZOne = -spin1X := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [StarJoining.rotZOne, spin1X, Matrix.mul_apply, Fin.sum_univ_three]

private lemma rotZOne_conj_spin1Y : StarJoining.rotZOne * spin1Y * StarJoining.rotZOne = -spin1Y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [StarJoining.rotZOne, spin1Y, Matrix.mul_apply, Fin.sum_univ_three]

private lemma rotZOne_conj_spin1Z : StarJoining.rotZOne * spin1Z * StarJoining.rotZOne = spin1Z := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [StarJoining.rotZOne, spin1Z, Matrix.mul_apply, Fin.sum_univ_three]

private lemma cellRotZ_mul_self_local : StarJoining.cellRotZ * StarJoining.cellRotZ = 1 := by
  unfold StarJoining.cellRotZ
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    rotZHalf_mul_self_local, rotZOne_mul_self_local]
  rw [kronecker_neg_local, kronecker_neg_local, neg_kronecker_local, neg_neg,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]

private lemma cellRotZ_conjTranspose_local : StarJoining.cellRotZᴴ = StarJoining.cellRotZ := by
  unfold StarJoining.cellRotZ
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    rotZHalf_conjTranspose_local, rotZOne_conjTranspose_local,
    kronecker_neg_local, kronecker_neg_local, neg_kronecker_local, neg_neg]

private lemma cellRotZ_conj_leftTipOp_local (α : Fin 3) :
    StarJoining.cellRotZ * leftTipOp α * StarJoining.cellRotZ =
      ((TransferParity.axisHalfTurnLabelSign 2 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) • leftTipOp α := by
  unfold StarJoining.cellRotZ leftTipOp
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one, rotZOne_mul_self_local, rotZHalf_mul_self_local,
    kronecker_neg_local, kronecker_neg_local, ← neg_kronecker_local,
    ← Matrix.mul_neg, ← rotZHalf_conjTranspose_local, rotZHalf_conj_spinHalf_local,
    Matrix.smul_kronecker, Matrix.one_kronecker_one]

private lemma cellRotZ_conj_rightTipOp_local (α : Fin 3) :
    StarJoining.cellRotZ * rightTipOp α * StarJoining.cellRotZ =
      ((TransferParity.axisHalfTurnLabelSign 2 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) • rightTipOp α := by
  unfold StarJoining.cellRotZ rightTipOp
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one, rotZOne_mul_self_local, rotZHalf_mul_self_local,
    neg_kronecker_local, ← kronecker_neg_local, ← kronecker_neg_local,
    ← Matrix.mul_neg, ← rotZHalf_conjTranspose_local, rotZHalf_conj_spinHalf_local,
    Matrix.kronecker_smul, Matrix.kronecker_smul]

private lemma cellRotZ_conj_cellHam_local :
    StarJoining.cellRotZ * cellHam * StarJoining.cellRotZ = cellHam := by
  have hX : StarJoining.rotZHalf * spinHalfX * StarJoining.rotZHalf = spinHalfX := by
    have h := rotZHalf_conj_spinHalf_local 0
    rw [rotZHalf_conjTranspose_local, Matrix.mul_neg] at h
    simpa [spinHalfComp, TransferParity.axisHalfTurnLabelSign] using h
  have hY : StarJoining.rotZHalf * spinHalfY * StarJoining.rotZHalf = spinHalfY := by
    have h := rotZHalf_conj_spinHalf_local 1
    rw [rotZHalf_conjTranspose_local, Matrix.mul_neg] at h
    simpa [spinHalfComp, TransferParity.axisHalfTurnLabelSign] using h
  have hZ : StarJoining.rotZHalf * spinHalfZ * StarJoining.rotZHalf = -spinHalfZ := by
    have h := rotZHalf_conj_spinHalf_local 2
    rw [rotZHalf_conjTranspose_local, Matrix.mul_neg] at h
    have h' := congrArg Neg.neg h
    simpa [spinHalfComp, TransferParity.axisHalfTurnLabelSign] using h'
  have htermL : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ),
      StarJoining.cellRotZ * (A ⊗ₖ (B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) * StarJoining.cellRotZ =
        (StarJoining.rotZHalf * A * StarJoining.rotZHalf) ⊗ₖ
          ((-(StarJoining.rotZOne * B * StarJoining.rotZOne)) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := fun A B => by
    unfold StarJoining.cellRotZ
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, rotZHalf_mul_self_local, kronecker_neg_local, ← neg_kronecker_local]
  have htermR : ∀ (B : Matrix (Fin 3) (Fin 3) ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ),
      StarJoining.cellRotZ * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (B ⊗ₖ A)) * StarJoining.cellRotZ =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          ((-(StarJoining.rotZOne * B * StarJoining.rotZOne)) ⊗ₖ
            (StarJoining.rotZHalf * A * StarJoining.rotZHalf)) := fun B A => by
    unfold StarJoining.cellRotZ
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, rotZHalf_mul_self_local, neg_kronecker_local, ← kronecker_neg_local, ← neg_kronecker_local]
  unfold cellHam
  dsimp only
  simp only [Matrix.mul_add, Matrix.add_mul, htermL, htermR, hX, hY, hZ,
    rotZOne_conj_spin1X, rotZOne_conj_spin1Y, rotZOne_conj_spin1Z, neg_neg,
    neg_kronecker_local, kronecker_neg_local]

private lemma cellRotZ_conj_cellRotX_local :
    StarJoining.cellRotZ * StarJoining.cellRotX * StarJoining.cellRotZ = StarJoining.cellRotX := by
  unfold StarJoining.cellRotZ StarJoining.cellRotX
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    rotZOne_conj_rotXOne_local]
  have h1 : StarJoining.rotZHalf * StarJoining.rotXHalf * StarJoining.rotZHalf = StarJoining.rotXHalf := by
    have h := rotZHalf_conj_rotXHalf_local
    rw [rotZHalf_conjTranspose_local, Matrix.mul_neg] at h
    exact neg_inj.mp h
  rw [h1]

private lemma twistedChainConnector_eq_sum (c : ℕ) (i j : Fin c) (hij : i ≠ j) :
    LoopExpansion.twistedChainConnector c i j =
      ∑ α : Fin 3, ((TransferParity.axisHalfTurnLabelSign 2 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) •
        (cellOpAt c i (rightTipOp α) * cellOpAt c j (leftTipOp α)) := by
  unfold LoopExpansion.twistedChainConnector chainConnector
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hcomm : cellOpAt c j (leftTipOp α) * cellOpAt c i (2 • rightTipOp 2) =
      cellOpAt c i (2 • rightTipOp 2) * cellOpAt c j (leftTipOp α) :=
    cellOpAt_comm_ne hij.symm _ _
  have hreass : cellOpAt c i (2 • rightTipOp 2) *
        (cellOpAt c i (rightTipOp α) * cellOpAt c j (leftTipOp α)) *
        cellOpAt c i (2 • rightTipOp 2) =
      cellOpAt c i ((2 • rightTipOp 2) * rightTipOp α * (2 • rightTipOp 2)) *
        cellOpAt c j (leftTipOp α) := by
    calc cellOpAt c i (2 • rightTipOp 2) *
            (cellOpAt c i (rightTipOp α) * cellOpAt c j (leftTipOp α)) *
            cellOpAt c i (2 • rightTipOp 2)
        = cellOpAt c i (2 • rightTipOp 2) * cellOpAt c i (rightTipOp α) *
            (cellOpAt c j (leftTipOp α) * cellOpAt c i (2 • rightTipOp 2)) := by simp only [Matrix.mul_assoc]
      _ = cellOpAt c i (2 • rightTipOp 2) * cellOpAt c i (rightTipOp α) *
            (cellOpAt c i (2 • rightTipOp 2) * cellOpAt c j (leftTipOp α)) := by rw [hcomm]
      _ = (cellOpAt c i (2 • rightTipOp 2) * cellOpAt c i (rightTipOp α) *
            cellOpAt c i (2 • rightTipOp 2)) * cellOpAt c j (leftTipOp α) := by simp only [Matrix.mul_assoc]
      _ = cellOpAt c i ((2 • rightTipOp 2) * rightTipOp α * (2 • rightTipOp 2)) *
            cellOpAt c j (leftTipOp α) := by rw [cellOpAt_mul_local, cellOpAt_mul_local]
  rw [hreass]
  have hsingle : (2 • rightTipOp 2) * rightTipOp α * (2 • rightTipOp 2) =
      ((TransferParity.axisHalfTurnLabelSign 2 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) • rightTipOp α := by
    have hsz : ∀ β : Fin 3,
        (2 • spinHalfComp 2) * spinHalfComp β * (2 • spinHalfComp 2) =
          ((TransferParity.axisHalfTurnLabelSign 2 ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) • spinHalfComp β := by
      intro β; fin_cases β <;>
      · ext r s; fin_cases r <;> fin_cases s <;>
          simp [spinHalfComp, spinHalfX, spinHalfY, spinHalfZ,
            TransferParity.axisHalfTurnLabelSign, Matrix.mul_apply, Fin.sum_univ_two]
    unfold rightTipOp
    rw [← Matrix.kronecker_smul, ← Matrix.kronecker_smul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul, Matrix.one_mul, Matrix.one_mul, hsz α,
      Matrix.kronecker_smul, Matrix.kronecker_smul]
  rw [hsingle, cellOpAt_smul_local, Matrix.smul_mul]

private lemma chainKron_cellRotZ_conj_connector {c : ℕ} (P : Fin c → Prop) [DecidablePred P]
    (i j : Fin c) (hij : i ≠ j) :
    let Z := chainKron c (fun k => if P k then StarJoining.cellRotZ else 1)
    Z * chainConnector c i j * Z =
      if P i ↔ P j then chainConnector c i j else LoopExpansion.twistedChainConnector c i j := by
  intro Z
  have hZ2 : Z * Z = 1 := by
    dsimp only [Z]; rw [chainKron_mul]
    have h : (fun k : Fin c => (if P k then StarJoining.cellRotZ else 1) *
        (if P k then StarJoining.cellRotZ else 1)) = fun _ => 1 := funext fun k => by
      by_cases hk : P k
      · rw [ite_eq_left hk]; exact cellRotZ_mul_self_local
      · rw [ite_eq_right hk]; exact Matrix.one_mul 1
    rw [h, chainKron_one]
  have hZ_cell : ∀ (k : Fin c) (A : Matrix CellIdx CellIdx ℂ),
      Z * cellOpAt c k A * Z =
        cellOpAt c k (if P k then StarJoining.cellRotZ * A * StarJoining.cellRotZ else A) := fun k A => by
    dsimp only [Z]
    rw [cellOpAt_eq_chainKron, cellOpAt_eq_chainKron, chainKron_mul, chainKron_mul]
    refine congrArg (chainKron c) (funext fun r => ?_)
    by_cases hr : r = k
    · subst hr; rw [Function.update_self, Function.update_self]
      by_cases hk : P r
      · rw [ite_eq_left hk, ite_eq_left hk]
      · rw [ite_eq_right hk, ite_eq_right hk, Matrix.one_mul, Matrix.mul_one]
    · rw [Function.update_of_ne hr, Function.update_of_ne hr, Matrix.mul_one]
      by_cases hpr : P r
      · rw [ite_eq_left hpr]; exact cellRotZ_mul_self_local
      · rw [ite_eq_right hpr]; exact Matrix.one_mul 1
  have hsgn_sq : ∀ α : Fin 3,
      ((TransferParity.axisHalfTurnLabelSign 2 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) *
      ((TransferParity.axisHalfTurnLabelSign 2 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) = 1 := fun α => by
    fin_cases α <;> norm_num [TransferParity.axisHalfTurnLabelSign]
  unfold chainConnector
  rw [Matrix.mul_sum, Matrix.sum_mul]
  have hterm : ∀ α : Fin 3,
      Z * (cellOpAt c i (rightTipOp α) * cellOpAt c j (leftTipOp α)) * Z =
      ((if P i ↔ P j then (1 : ℂ) else ((TransferParity.axisHalfTurnLabelSign 2 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ))) •
        (cellOpAt c i (rightTipOp α) * cellOpAt c j (leftTipOp α)) := fun α => by
    have hsp : Z * (cellOpAt c i (rightTipOp α) * cellOpAt c j (leftTipOp α)) * Z =
        (Z * cellOpAt c i (rightTipOp α) * Z) * (Z * cellOpAt c j (leftTipOp α) * Z) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Z Z, hZ2, Matrix.one_mul]
    rw [hsp, hZ_cell, hZ_cell]
    by_cases hi : P i <;> by_cases hj : P j
    · simp only [hi, hj, iff_self, ↓reduceIte, cellRotZ_conj_rightTipOp_local,
        cellRotZ_conj_leftTipOp_local, cellOpAt_smul_local, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hsgn_sq, one_smul]
    · simp only [hi, hj, iff_false, not_true_eq_false, ↓reduceIte, cellRotZ_conj_rightTipOp_local,
        cellOpAt_smul_local, Matrix.smul_mul]
    · simp only [hi, hj, false_iff, not_true_eq_false, ↓reduceIte, cellRotZ_conj_leftTipOp_local,
        cellOpAt_smul_local, Matrix.mul_smul]
    · simp only [hi, hj, iff_self, ↓reduceIte, one_smul]
  simp_rw [hterm]
  split_ifs with hiff
  · simp only [one_smul]
  · rw [twistedChainConnector_eq_sum c i j hij]

/-! ### 4C. Experiment `R`: Definitions, Ring Reindexing, & `lem_move_R` -/

/-- Convert a Boolean slice configuration `u : Fin n → Bool` into the active slice set `T : Finset (Fin n)`. -/
def cfgToFinset {n : ℕ} (u : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j => u j = true

lemma switchInd_cfgToFinset {n : ℕ} (u : Fin n → Bool) (j : Fin n) :
    LoopExpansion.switchInd (cfgToFinset u) j = if u j then 1 else 0 := by
  unfold LoopExpansion.switchInd cfgToFinset
  cases h : u j <;> simp [h]

/-- Reference energy per unit time `E_{*,R}(u)` for Experiment `R`. -/
def E_ref_R (h : BaseTraceHyp) (m d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (u : Bool) : ℝ :=
  (m : ℝ) * bulkEnergy h + StarJoining.starEnergyOffset h (.block d hd1 hd2) u

/-- Normalized Experiment `R` signal `F_R(u) = ρ^{-m} exp(τ ∑_j E_{*,R}(u_j)) W_R(T_u)`. -/
def F_R (h : BaseTraceHyp) (m d : ℕ) (hm : 0 < m) (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {n : ℕ} (ρ τ : ℝ) (u : Fin n → Bool) : ℂ :=
  ((ρ⁻¹ ^ m * Real.exp (τ * ∑ j : Fin n, E_ref_R h m d hd1 hd2 (u j)) *
    LoopExpansion.expRW m d hm (by omega) τ (cfgToFinset u) : ℝ) : ℂ)

/-- Cell bijection gluing the `(2n + d)`-cell block star and the `(m - 2n)`-cell wire into `Fin (m + d)`. -/
private def expRCellEquiv (m d n : ℕ) (h2n : 2 * n < m) :
    Fin (n + d + n) ⊕ Fin (m - 2 * n) ≃ Fin (m + d) where
  toFun
    | Sum.inl i =>
      if h1 : i.val < n then ⟨m - n + i.val, by omega⟩
      else if h2 : i.val < n + d then ⟨m + (i.val - n), by omega⟩
      else ⟨i.val - (n + d), by omega⟩
    | Sum.inr j => ⟨n + j.val, by omega⟩
  invFun := fun k =>
    if h1 : k.val < n then Sum.inl ⟨n + d + k.val, by omega⟩
    else if h2 : k.val < m - n then Sum.inr ⟨k.val - n, by omega⟩
    else if h3 : k.val < m then Sum.inl ⟨k.val - (m - n), by omega⟩
    else Sum.inl ⟨n + (k.val - m), by omega⟩
  left_inv := by
    rintro (i | j)
    · by_cases h1 : i.val < n
      · have a1 : ¬ (m - n + i.val < n) := by omega
        have a2 : ¬ (m - n + i.val < m - n) := by omega
        have a3 : m - n + i.val < m := by omega
        simp only [h1, ↓reduceDIte, a1, a2, a3]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
      · by_cases h2 : i.val < n + d
        · have a1 : ¬ (m + (i.val - n) < n) := by omega
          have a2 : ¬ (m + (i.val - n) < m - n) := by omega
          have a3 : ¬ (m + (i.val - n) < m) := by omega
          simp only [h1, h2, ↓reduceDIte, a1, a2, a3]
          exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        · have a1 : i.val - (n + d) < n := by omega
          simp only [h1, h2, ↓reduceDIte, a1]
          exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · have a1 : ¬ (n + j.val < n) := by omega
      have a2 : n + j.val < m - n := by omega
      simp only [a1, a2, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv := fun k => by
    by_cases h1 : k.val < n
    · have b1 : ¬ (n + d + k.val < n) := by omega
      have b2 : ¬ (n + d + k.val < n + d) := by omega
      simp only [h1, ↓reduceDIte, b1, b2]
      exact Fin.ext (by dsimp; omega)
    · by_cases h2 : k.val < m - n
      · simp only [h1, h2, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)
      · by_cases h3 : k.val < m
        · have b1 : k.val - (m - n) < n := by omega
          simp only [h1, h2, h3, ↓reduceDIte, b1]
          exact Fin.ext (by dsimp; omega)
        · have b1 : ¬ (n + (k.val - m) < n) := by omega
          have b2 : n + (k.val - m) < n + d := by omega
          simp only [h1, h2, h3, ↓reduceDIte, b1, b2]
          exact Fin.ext (by dsimp; omega)

/-- Basis equivalence gluing `StarIdx (.block d) (fun _ => n) × ChainIdx (m - 2*n)` to `ChainIdx (m + d)`. -/
private def expRJoinEquiv (m d n : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (h2n : 2 * n < m) :
    StarJoining.StarIdx (.block d hd1 hd2) (fun _ => n) × ChainIdx (m - 2 * n) ≃ ChainIdx (m + d) :=
  ((StarJoining.blockStarChainEquiv hd1 hd2 (fun _ => n)).prodCongr (Equiv.refl _)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      (Equiv.piCongrLeft' (fun _ => CellIdx) (expRCellEquiv m d n h2n)))

private lemma expRJoinEquiv_cellOp_left {m d n : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (h2n : 2 * n < m)
    (i : Fin (n + d + n)) (A : Matrix CellIdx CellIdx ℂ) :
    let e_s := StarJoining.blockStarChainEquiv hd1 hd2 (fun _ => n)
    let e := expRJoinEquiv m d n hd1 hd2 h2n
    Matrix.reindex e e (Matrix.reindex e_s.symm e_s.symm (cellOpAt (n + d + n) i A) ⊗ₖ
        (1 : Matrix (ChainIdx (m - 2 * n)) (ChainIdx (m - 2 * n)) ℂ)) =
      cellOpAt (m + d) (expRCellEquiv m d n h2n (Sum.inl i)) A := by
  intro e_s e
  let e_comb : ChainIdx (n + d + n) × ChainIdx (m - 2 * n) ≃ ChainIdx (m + d) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      (Equiv.piCongrLeft' (fun _ => CellIdx) (expRCellEquiv m d n h2n))
  have hstep : Matrix.reindex e e (Matrix.reindex e_s.symm e_s.symm (cellOpAt (n + d + n) i A) ⊗ₖ
        (1 : Matrix (ChainIdx (m - 2 * n)) (ChainIdx (m - 2 * n)) ℂ)) =
      Matrix.reindex e_comb e_comb (cellOpAt (n + d + n) i A ⊗ₖ
        (1 : Matrix (ChainIdx (m - 2 * n)) (ChainIdx (m - 2 * n)) ℂ)) := by
    have he1 : ∀ x : ChainIdx (m + d), (e.symm x).1 = e_s.symm (e_comb.symm x).1 := fun _ => rfl
    have he2 : ∀ x : ChainIdx (m + d), (e.symm x).2 = (e_comb.symm x).2 := fun _ => rfl
    ext r c
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    rw [he1 r, he1 c, he2 r, he2 c]
    simp only [Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [hstep]
  ext r c
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, cellOpAt, Matrix.of_apply]
  set σ := expRCellEquiv m d n h2n
  have hL : ∀ x : ChainIdx (m + d), (e_comb.symm x).1 = fun a => x (σ (Sum.inl a)) := fun x =>
    funext fun a => by simp [e_comb, σ]
  have hR : ∀ x : ChainIdx (m + d), (e_comb.symm x).2 = fun b => x (σ (Sum.inr b)) := fun x =>
    funext fun b => by simp [e_comb, σ]
  rw [hL r, hL c, hR r, hR c]
  have hiff : ((∀ a : Fin (n + d + n), a ≠ i → r (σ (Sum.inl a)) = c (σ (Sum.inl a))) ∧
        (fun b : Fin (m - 2 * n) => r (σ (Sum.inr b))) = (fun b => c (σ (Sum.inr b)))) ↔
      (∀ k : Fin (m + d), k ≠ σ (Sum.inl i) → r k = c k) := by
    constructor
    · rintro ⟨ha, hb⟩ k hk
      rcases σ.surjective k with ⟨a | b, rfl⟩
      · exact ha a (fun h => hk (by rw [h]))
      · exact congrFun hb b
    · intro hall
      refine ⟨fun a ha => hall (σ (Sum.inl a)) (fun h => ha (Sum.inl.inj (σ.injective h))),
        funext fun b => hall (σ (Sum.inr b)) (fun h => by have := σ.injective h; cases this)⟩
  by_cases hc : ∀ k : Fin (m + d), k ≠ σ (Sum.inl i) → r k = c k
  · have h2 := hiff.mpr hc
    rw [ite_eq_left h2.1, ite_eq_left h2.2, ite_eq_left hc, mul_one]
  · rw [ite_eq_right hc]
    by_cases h1 : ∀ a : Fin (n + d + n), a ≠ i → r (σ (Sum.inl a)) = c (σ (Sum.inl a))
    · have h2 : (fun b : Fin (m - 2 * n) => r (σ (Sum.inr b))) ≠ (fun b => c (σ (Sum.inr b))) :=
        fun h => hc (hiff.mp ⟨h1, h⟩)
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private lemma expRJoinEquiv_cellOp_right {m d n : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (h2n : 2 * n < m)
    (j : Fin (m - 2 * n)) (A : Matrix CellIdx CellIdx ℂ) :
    let e := expRJoinEquiv m d n hd1 hd2 h2n
    Matrix.reindex e e ((1 : Matrix (StarJoining.StarIdx (.block d hd1 hd2) (fun _ => n)) _ ℂ) ⊗ₖ
        cellOpAt (m - 2 * n) j A) =
      cellOpAt (m + d) (expRCellEquiv m d n h2n (Sum.inr j)) A := by
  intro e
  let e_comb : ChainIdx (n + d + n) × ChainIdx (m - 2 * n) ≃ ChainIdx (m + d) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      (Equiv.piCongrLeft' (fun _ => CellIdx) (expRCellEquiv m d n h2n))
  have hstep : Matrix.reindex e e ((1 : Matrix (StarJoining.StarIdx (.block d hd1 hd2) (fun _ => n)) _ ℂ) ⊗ₖ
        cellOpAt (m - 2 * n) j A) =
      Matrix.reindex e_comb e_comb ((1 : Matrix (ChainIdx (n + d + n)) (ChainIdx (n + d + n)) ℂ) ⊗ₖ
        cellOpAt (m - 2 * n) j A) := by
    let e_s := StarJoining.blockStarChainEquiv hd1 hd2 (fun _ => n)
    have he1 : ∀ x : ChainIdx (m + d), (e.symm x).1 = e_s.symm (e_comb.symm x).1 := fun _ => rfl
    have he2 : ∀ x : ChainIdx (m + d), (e.symm x).2 = (e_comb.symm x).2 := fun _ => rfl
    ext r c
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, he1, he2, e_s.symm.injective.eq_iff]
  rw [hstep]
  ext r c
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, cellOpAt, Matrix.of_apply]
  set σ := expRCellEquiv m d n h2n
  have hL : ∀ x : ChainIdx (m + d), (e_comb.symm x).1 = fun a => x (σ (Sum.inl a)) := fun x =>
    funext fun a => by simp [e_comb, σ]
  have hR : ∀ x : ChainIdx (m + d), (e_comb.symm x).2 = fun b => x (σ (Sum.inr b)) := fun x =>
    funext fun b => by simp [e_comb, σ]
  rw [hL r, hL c, hR r, hR c]
  have hiff : ((fun a : Fin (n + d + n) => r (σ (Sum.inl a))) = (fun a => c (σ (Sum.inl a))) ∧
        ∀ b : Fin (m - 2 * n), b ≠ j → r (σ (Sum.inr b)) = c (σ (Sum.inr b))) ↔
      (∀ k : Fin (m + d), k ≠ σ (Sum.inr j) → r k = c k) := by
    constructor
    · rintro ⟨ha, hb⟩ k hk
      rcases σ.surjective k with ⟨a | b, rfl⟩
      · exact congrFun ha a
      · exact hb b (fun h => hk (by rw [h]))
    · intro hall
      refine ⟨funext fun a => hall (σ (Sum.inl a)) (fun h => by have := σ.injective h; cases this),
        fun b hb => hall (σ (Sum.inr b)) (fun h => hb (Sum.inr.inj (σ.injective h)))⟩
  by_cases hc : ∀ k : Fin (m + d), k ≠ σ (Sum.inr j) → r k = c k
  · have h2 := hiff.mpr hc
    rw [ite_eq_left h2.1, ite_eq_left h2.2, ite_eq_left hc, one_mul]
  · rw [ite_eq_right hc]
    by_cases h1 : (fun a : Fin (n + d + n) => r (σ (Sum.inl a))) = (fun a => c (σ (Sum.inl a)))
    · have h2 : ¬ ∀ b : Fin (m - 2 * n), b ≠ j → r (σ (Sum.inr b)) = c (σ (Sum.inr b)) :=
        fun h => hc (hiff.mp ⟨h1, h⟩)
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private lemma blockStarChainEquiv_reindex_core_local {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (L : Fin (StarJoining.CenterKind.block k hk1 hk2).deg → ℕ)
    (j : Fin k) (M : Matrix CellIdx CellIdx ℂ) :
    let e := StarJoining.blockStarChainEquiv hk1 hk2 L
    let L0 := L (StarJoining.blockArm0 hk1 hk2)
    let L1 := L (StarJoining.blockArm1 hk1 hk2)
    Matrix.reindex e e (cellOpAt k j M ⊗ₖ
        (1 : Matrix (StarJoining.StarNode (.block k hk1 hk2) L → CellIdx) _ ℂ)) =
      cellOpAt (L0 + k + L1) ⟨L0 + j.val, by have := j.isLt; omega⟩ M := by
  intro e L0 L1
  let m := L0 + k + L1
  let pos : Fin m := ⟨L0 + j.val, by have := j.isLt; omega⟩
  have hne01 : StarJoining.blockArm1 hk1 hk2 ≠ StarJoining.blockArm0 hk1 hk2 := fun h => by
    have := congrArg Fin.val h; simp [StarJoining.blockArm0, StarJoining.blockArm1] at this
  ext r c
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  change (cellOpAt k j M ⊗ₖ
      (1 : Matrix (StarJoining.StarNode (.block k hk1 hk2) L → CellIdx) _ ℂ))
      ((e.symm r).1, (e.symm r).2) ((e.symm c).1, (e.symm c).2) = _
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, cellOpAt, Matrix.of_apply]
  have hiff : ((∀ t : Fin k, t ≠ j → (e.symm r).1 t = (e.symm c).1 t) ∧ (e.symm r).2 = (e.symm c).2) ↔
      (∀ i : Fin m, i ≠ pos → r i = c i) := by
    constructor
    · rintro ⟨hcore, harms⟩ i hi
      have hre : e (e.symm r) i = r i := congr_fun (Equiv.apply_symm_apply e r) i
      have hce : e (e.symm c) i = c i := congr_fun (Equiv.apply_symm_apply e c) i
      have he_app : ∀ (p : StarJoining.StarIdx (.block k hk1 hk2) L) (t : Fin m),
          e p t = if h0 : t.val < L0 then
              tipSwapEquiv (p.2 ⟨StarJoining.blockArm0 hk1 hk2, ⟨L0 - 1 - t.val, by omega⟩⟩)
            else if h1 : t.val < L0 + k then
              p.1 ⟨t.val - L0, by omega⟩
            else
              p.2 ⟨StarJoining.blockArm1 hk1 hk2, ⟨t.val - (L0 + k), by have := t.isLt; omega⟩⟩ :=
        fun _ _ => rfl
      rw [← hre, ← hce, he_app, he_app]
      by_cases h0 : i.val < L0
      · simp only [dite_eq_left h0, harms]
      · by_cases h1 : i.val < L0 + k
        · simp only [dite_eq_right h0, dite_eq_left h1]
          exact hcore ⟨i.val - L0, by omega⟩ (fun he => hi (Fin.ext (by
            have := congrArg Fin.val he; dsimp [pos] at this ⊢; omega)))
        · simp only [dite_eq_right h0, dite_eq_right h1, harms]
    · intro hall
      refine ⟨fun t ht => hall ⟨L0 + t.val, by have := t.isLt; omega⟩ (fun h => ht (Fin.ext (by
          have := congrArg Fin.val h; dsimp [pos] at this; omega))), funext fun ⟨arm, idx⟩ => ?_⟩
      rcases StarJoining.block_deg_eq hk1 hk2 arm with rfl | rfl
      · dsimp only [e, StarJoining.blockStarChainEquiv, Equiv.coe_fn_symm_mk]
        simp only [↓reduceDIte]
        exact congrArg tipSwapEquiv (hall ⟨L0 - 1 - idx.val, by have := idx.isLt; omega⟩
          (fun h => by have := congrArg Fin.val h; dsimp [pos] at this; have := idx.isLt; omega))
      · dsimp only [e, StarJoining.blockStarChainEquiv, Equiv.coe_fn_symm_mk]
        simp only [dite_eq_right hne01]
        exact hall ⟨L0 + k + idx.val, by have := idx.isLt; omega⟩
          (fun h => by have := congrArg Fin.val h; dsimp [pos] at this; have := idx.isLt; omega)
  by_cases hc : ∀ i : Fin m, i ≠ pos → r i = c i
  · have h2 := hiff.mpr hc
    rw [ite_eq_left h2.1, ite_eq_left h2.2, ite_eq_left hc, mul_one]; rfl
  · rw [ite_eq_right hc]
    by_cases h1 : ∀ t : Fin k, t ≠ j → (e.symm r).1 t = (e.symm c).1 t
    · have h2 : (e.symm r).2 ≠ (e.symm c).2 := fun h => hc (hiff.mp ⟨h1, h⟩)
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private lemma blockStarChainEquiv_reindex_arm0_local {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (L : Fin (StarJoining.CenterKind.block k hk1 hk2).deg → ℕ)
    (j : Fin (L (StarJoining.blockArm0 hk1 hk2))) (M : Matrix CellIdx CellIdx ℂ) :
    let e := StarJoining.blockStarChainEquiv hk1 hk2 L
    let L0 := L (StarJoining.blockArm0 hk1 hk2)
    let L1 := L (StarJoining.blockArm1 hk1 hk2)
    Matrix.reindex e e ((1 : Matrix (StarJoining.CenterKind.block k hk1 hk2).CoreIdx _ ℂ) ⊗ₖ
        StarJoining.nodeOpAt (⟨StarJoining.blockArm0 hk1 hk2, j⟩ : StarJoining.StarNode (.block k hk1 hk2) L) M) =
      cellOpAt (L0 + k + L1) ⟨L0 - 1 - j.val, by have := j.isLt; omega⟩ (tipSwapMat * M * tipSwapMat) := by
  intro e L0 L1
  let m := L0 + k + L1
  let pos : Fin m := ⟨L0 - 1 - j.val, by have := j.isLt; omega⟩
  have hne01 : StarJoining.blockArm1 hk1 hk2 ≠ StarJoining.blockArm0 hk1 hk2 := fun h => by
    have := congrArg Fin.val h; simp [StarJoining.blockArm0, StarJoining.blockArm1] at this
  ext r c
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  change ((1 : Matrix (StarJoining.CenterKind.block k hk1 hk2).CoreIdx _ ℂ) ⊗ₖ
      StarJoining.nodeOpAt (⟨StarJoining.blockArm0 hk1 hk2, j⟩ : StarJoining.StarNode (.block k hk1 hk2) L) M)
      ((e.symm r).1, (e.symm r).2) ((e.symm c).1, (e.symm c).2) = _
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, StarJoining.nodeOpAt, cellOpAt, Matrix.of_apply]
  have hiff : ((e.symm r).1 = (e.symm c).1 ∧
        ∀ v : StarJoining.StarNode (.block k hk1 hk2) L, v ≠ ⟨StarJoining.blockArm0 hk1 hk2, j⟩ →
          (e.symm r).2 v = (e.symm c).2 v) ↔
      (∀ i : Fin m, i ≠ pos → r i = c i) := by
    constructor
    · rintro ⟨hcore, harms⟩ i hi
      have hre : e (e.symm r) i = r i := congr_fun (Equiv.apply_symm_apply e r) i
      have hce : e (e.symm c) i = c i := congr_fun (Equiv.apply_symm_apply e c) i
      have he_app : ∀ (p : StarJoining.StarIdx (.block k hk1 hk2) L) (t : Fin m),
          e p t = if h0 : t.val < L0 then
              tipSwapEquiv (p.2 ⟨StarJoining.blockArm0 hk1 hk2, ⟨L0 - 1 - t.val, by omega⟩⟩)
            else if h1 : t.val < L0 + k then
              p.1 ⟨t.val - L0, by omega⟩
            else
              p.2 ⟨StarJoining.blockArm1 hk1 hk2, ⟨t.val - (L0 + k), by have := t.isLt; omega⟩⟩ :=
        fun _ _ => rfl
      rw [← hre, ← hce, he_app, he_app]
      by_cases h0 : i.val < L0
      · simp only [dite_eq_left h0]
        have hne : (⟨StarJoining.blockArm0 hk1 hk2, ⟨L0 - 1 - i.val, by omega⟩⟩ :
            StarJoining.StarNode (.block k hk1 hk2) L) ≠ ⟨StarJoining.blockArm0 hk1 hk2, j⟩ := fun he => hi (Fin.ext (by
          have hv := congrArg (fun x : StarJoining.StarNode (.block k hk1 hk2) L => x.2.val) he
          dsimp [pos, L0] at hv ⊢; have := j.isLt; omega))
        exact congrArg tipSwapEquiv (harms _ hne)
      · by_cases h1 : i.val < L0 + k
        · simp only [dite_eq_right h0, dite_eq_left h1]; rw [hcore]
        · simp only [dite_eq_right h0, dite_eq_right h1]
          exact harms _ (fun he => hne01 (congrArg Sigma.fst he))
    · intro hall
      refine ⟨funext fun t => hall ⟨L0 + t.val, by have := t.isLt; omega⟩ (fun h => by
          have := congrArg Fin.val h; dsimp [pos] at this; have := j.isLt; omega), fun ⟨arm, idx⟩ hv => ?_⟩
      rcases StarJoining.block_deg_eq hk1 hk2 arm with rfl | rfl
      · have hne_idx : idx.val ≠ j.val := fun h => hv (Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr h))
        dsimp only [e, StarJoining.blockStarChainEquiv, Equiv.coe_fn_symm_mk]
        simp only [↓reduceDIte]
        exact congrArg tipSwapEquiv (hall ⟨L0 - 1 - idx.val, by have := idx.isLt; omega⟩
          (fun h => hne_idx (by have := congrArg Fin.val h; dsimp [pos] at this; have := idx.isLt; have := j.isLt; omega)))
      · dsimp only [e, StarJoining.blockStarChainEquiv, Equiv.coe_fn_symm_mk]
        simp only [dite_eq_right hne01]
        exact hall ⟨L0 + k + idx.val, by have := idx.isLt; omega⟩
          (fun h => by have := congrArg Fin.val h; dsimp [pos] at this; have := j.isLt; omega)
  by_cases hc : ∀ i : Fin m, i ≠ pos → r i = c i
  · have h2 := hiff.mpr hc
    rw [ite_eq_left h2.1, ite_eq_left h2.2, ite_eq_left hc, one_mul, tipSwapMat_conj_entry]
    simp only [e, StarJoining.blockStarChainEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte]; rfl
  · rw [ite_eq_right hc]
    by_cases h1 : (e.symm r).1 = (e.symm c).1
    · have h2 : ¬ ∀ v : StarJoining.StarNode (.block k hk1 hk2) L, v ≠ ⟨StarJoining.blockArm0 hk1 hk2, j⟩ →
          (e.symm r).2 v = (e.symm c).2 v := fun h => hc (hiff.mp ⟨h1, h⟩)
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private lemma blockStarChainEquiv_reindex_arm1_local {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (L : Fin (StarJoining.CenterKind.block k hk1 hk2).deg → ℕ)
    (j : Fin (L (StarJoining.blockArm1 hk1 hk2))) (M : Matrix CellIdx CellIdx ℂ) :
    let e := StarJoining.blockStarChainEquiv hk1 hk2 L
    let L0 := L (StarJoining.blockArm0 hk1 hk2)
    let L1 := L (StarJoining.blockArm1 hk1 hk2)
    Matrix.reindex e e ((1 : Matrix (StarJoining.CenterKind.block k hk1 hk2).CoreIdx _ ℂ) ⊗ₖ
        StarJoining.nodeOpAt (⟨StarJoining.blockArm1 hk1 hk2, j⟩ : StarJoining.StarNode (.block k hk1 hk2) L) M) =
      cellOpAt (L0 + k + L1) ⟨L0 + k + j.val, by have := j.isLt; omega⟩ M := by
  intro e L0 L1
  let m := L0 + k + L1
  let pos : Fin m := ⟨L0 + k + j.val, by have := j.isLt; omega⟩
  have hne01 : StarJoining.blockArm1 hk1 hk2 ≠ StarJoining.blockArm0 hk1 hk2 := fun h => by
    have := congrArg Fin.val h; simp [StarJoining.blockArm0, StarJoining.blockArm1] at this
  ext r c
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  change ((1 : Matrix (StarJoining.CenterKind.block k hk1 hk2).CoreIdx _ ℂ) ⊗ₖ
      StarJoining.nodeOpAt (⟨StarJoining.blockArm1 hk1 hk2, j⟩ : StarJoining.StarNode (.block k hk1 hk2) L) M)
      ((e.symm r).1, (e.symm r).2) ((e.symm c).1, (e.symm c).2) = _
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, StarJoining.nodeOpAt, cellOpAt, Matrix.of_apply]
  have hiff : ((e.symm r).1 = (e.symm c).1 ∧
        ∀ v : StarJoining.StarNode (.block k hk1 hk2) L, v ≠ ⟨StarJoining.blockArm1 hk1 hk2, j⟩ →
          (e.symm r).2 v = (e.symm c).2 v) ↔
      (∀ i : Fin m, i ≠ pos → r i = c i) := by
    constructor
    · rintro ⟨hcore, harms⟩ i hi
      have hre : e (e.symm r) i = r i := congr_fun (Equiv.apply_symm_apply e r) i
      have hce : e (e.symm c) i = c i := congr_fun (Equiv.apply_symm_apply e c) i
      have he_app : ∀ (p : StarJoining.StarIdx (.block k hk1 hk2) L) (t : Fin m),
          e p t = if h0 : t.val < L0 then
              tipSwapEquiv (p.2 ⟨StarJoining.blockArm0 hk1 hk2, ⟨L0 - 1 - t.val, by omega⟩⟩)
            else if h1 : t.val < L0 + k then
              p.1 ⟨t.val - L0, by omega⟩
            else
              p.2 ⟨StarJoining.blockArm1 hk1 hk2, ⟨t.val - (L0 + k), by have := t.isLt; omega⟩⟩ :=
        fun _ _ => rfl
      rw [← hre, ← hce, he_app, he_app]
      by_cases h0 : i.val < L0
      · simp only [dite_eq_left h0]
        exact congrArg tipSwapEquiv (harms _ (fun he => hne01 (congrArg Sigma.fst he).symm))
      · by_cases h1 : i.val < L0 + k
        · simp only [dite_eq_right h0, dite_eq_left h1]; rw [hcore]
        · simp only [dite_eq_right h0, dite_eq_right h1]
          have hne : (⟨StarJoining.blockArm1 hk1 hk2, ⟨i.val - (L0 + k), by have := i.isLt; omega⟩⟩ :
              StarJoining.StarNode (.block k hk1 hk2) L) ≠ ⟨StarJoining.blockArm1 hk1 hk2, j⟩ := fun he => hi (Fin.ext (by
            have hv := congrArg (fun x : StarJoining.StarNode (.block k hk1 hk2) L => x.2.val) he
            dsimp [pos, L0] at hv ⊢; omega))
          exact harms _ hne
    · intro hall
      refine ⟨funext fun t => hall ⟨L0 + t.val, by have := t.isLt; omega⟩ (fun h => by
          have := congrArg Fin.val h; dsimp [pos] at this; have := t.isLt; omega), fun ⟨arm, idx⟩ hv => ?_⟩
      rcases StarJoining.block_deg_eq hk1 hk2 arm with rfl | rfl
      · dsimp only [e, StarJoining.blockStarChainEquiv, Equiv.coe_fn_symm_mk]
        simp only [↓reduceDIte]
        exact congrArg tipSwapEquiv (hall ⟨L0 - 1 - idx.val, by have := idx.isLt; omega⟩
          (fun h => by have := congrArg Fin.val h; dsimp [pos] at this; have := idx.isLt; omega))
      · have hne_idx : idx.val ≠ j.val := fun h => hv (Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr h))
        dsimp only [e, StarJoining.blockStarChainEquiv, Equiv.coe_fn_symm_mk]
        simp only [dite_eq_right hne01]
        exact hall ⟨L0 + k + idx.val, by have := idx.isLt; omega⟩
          (fun h => hne_idx (by have := congrArg Fin.val h; dsimp [pos] at this; omega))
  by_cases hc : ∀ i : Fin m, i ≠ pos → r i = c i
  · have h2 := hiff.mpr hc
    rw [ite_eq_left h2.1, ite_eq_left h2.2, ite_eq_left hc, one_mul]
    simp only [e, StarJoining.blockStarChainEquiv, Equiv.coe_fn_symm_mk, dite_eq_right hne01]; rfl
  · rw [ite_eq_right hc]
    by_cases h1 : (e.symm r).1 = (e.symm c).1
    · have h2 : ¬ ∀ v : StarJoining.StarNode (.block k hk1 hk2) L, v ≠ ⟨StarJoining.blockArm1 hk1 hk2, j⟩ →
          (e.symm r).2 v = (e.symm c).2 v := fun h => hc (hiff.mp ⟨h1, h⟩)
      rw [ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

set_option maxHeartbeats 600000 in
/-- Reindexing the joined Hamiltonian of `shortStarPiece (.block d) n` + `(m - 2*n)`-cell wire
    recovers `expRHam` (untwisted) and `Z_arc * expRHamTwist * Z_arc` (twisted on `r = 1`)! -/
private lemma expRJoin_ham_reindex {m d n : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hn1 : 1 ≤ n)
    (h2n : 2 * n < m) (b : Bool) (twist : Bool) :
    let A := shortStarPiece (.block d hd1 hd2) n hn1
    let k_w := m - 2 * n
    have hkw : 0 < k_w := by dsimp [k_w]; omega
    let sgn : Fin 2 → Fin 4 → ℝ := fun r a =>
      if twist ∧ r.val = 1 then TransferParity.axisHalfTurnLabelSign 2 a else 1
    let H_join : Matrix (StarJoining.StarIdx (.block d hd1 hd2) (fun _ => n) × ChainIdx k_w) _ ℂ :=
      kronSum (A.H b) (chainCellsHam k_w + (chainConnList k_w).sum) +
        ∑ r : Fin 2, ∑ β : Fin 3,
          ((sgn r ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) • (A.tip r β ⊗ₖ chainTwoTips k_w hkw r β)
    let e := expRJoinEquiv m d n hd1 hd2 h2n
    let Z_arc : Matrix (ChainIdx (m + d)) (ChainIdx (m + d)) ℂ :=
      chainKron (m + d) (fun i => if i.val < n then StarJoining.cellRotZ else 1)
    Matrix.reindex e e H_join =
      if twist then
        Z_arc * LoopExpansion.expRHamTwist m d (by omega) (by omega) (if b then 1 else 0) * Z_arc
      else
        LoopExpansion.expRHam m d (by omega) (by omega) (if b then 1 else 0) := by
  intro A k_w hkw sgn H_join e Z_arc
  let e_s := StarJoining.blockStarChainEquiv hd1 hd2 (fun _ => n)
  let σ := expRCellEquiv m d n h2n
  have hre_add : ∀ X Y : Matrix (StarJoining.StarIdx (.block d hd1 hd2) (fun _ => n) × ChainIdx k_w) _ ℂ,
      Matrix.reindex e e (X + Y) = Matrix.reindex e e X + Matrix.reindex e e Y := fun _ _ => by
    ext _ _; simp [Matrix.reindex_apply]
  have hre_sub : ∀ X Y : Matrix (StarJoining.StarIdx (.block d hd1 hd2) (fun _ => n) × ChainIdx k_w) _ ℂ,
      Matrix.reindex e e (X - Y) = Matrix.reindex e e X - Matrix.reindex e e Y := fun _ _ => by
    ext _ _; simp [Matrix.reindex_apply]
  have hre_smul : ∀ (c : ℂ) (X : Matrix (StarJoining.StarIdx (.block d hd1 hd2) (fun _ => n) × ChainIdx k_w) _ ℂ),
      Matrix.reindex e e (c • X) = c • Matrix.reindex e e X := fun _ _ => by
    ext _ _; simp [Matrix.reindex_apply]
  have hre_mul : ∀ X Y : Matrix (StarJoining.StarIdx (.block d hd1 hd2) (fun _ => n) × ChainIdx k_w) _ ℂ,
      Matrix.reindex e e (X * Y) = Matrix.reindex e e X * Matrix.reindex e e Y := fun X Y => by
    simp only [Matrix.reindex_apply]; exact (Matrix.submatrix_mul_equiv X Y e.symm e.symm e.symm).symm
  have hre_sum : ∀ {ι' : Type} [Fintype ι']
      (f : ι' → Matrix (StarJoining.StarIdx (.block d hd1 hd2) (fun _ => n) × ChainIdx k_w) _ ℂ),
      Matrix.reindex e e (∑ i : ι', f i) = ∑ i : ι', Matrix.reindex e e (f i) := fun f => by
    ext _ _; simp [Matrix.reindex_apply, Matrix.sum_apply]
  have hstar_true : Matrix.reindex e_s e_s (A.H true) = openChainHam (n + d + n) :=
    StarJoining.blockStarChainEquiv_reindex_starHam hd1 hd2 (fun _ => n) (fun _ => hn1)
  have hstar_diff : A.H true - A.H false =
      (∑ α : Fin 3, (StarJoining.CenterKind.block d hd1 hd2).coreTipOp (StarJoining.blockArm0 hd1 hd2) α ⊗ₖ
        StarJoining.nodeOpAt (⟨StarJoining.blockArm0 hd1 hd2, ⟨0, show 0 < n by omega⟩⟩ :
          StarJoining.StarNode (.block d hd1 hd2) (fun _ => n))
          (leftTipOp α)) +
      (∑ α : Fin 3, (StarJoining.CenterKind.block d hd1 hd2).coreTipOp (StarJoining.blockArm1 hd1 hd2) α ⊗ₖ
        StarJoining.nodeOpAt (⟨StarJoining.blockArm1 hd1 hd2, ⟨0, show 0 < n by omega⟩⟩ :
          StarJoining.StarNode (.block d hd1 hd2) (fun _ => n))
          (leftTipOp α)) := by
    change StarJoining.starHam (.block d hd1 hd2) true (fun _ => n) (fun _ => hn1) -
      StarJoining.starHam (.block d hd1 hd2) false (fun _ => n) (fun _ => hn1) = _
    unfold StarJoining.starHam
    simp only [↓reduceIte, Bool.false_eq_true, add_zero, add_sub_cancel_left]
    rw [StarJoining.sum_block_deg hd1 hd2]
  have hstar_contacts_re : Matrix.reindex e_s e_s (A.H true - A.H false) =
      chainConnector (n + d + n) ⟨n - 1, by omega⟩ ⟨n, by omega⟩ +
      chainConnector (n + d + n) ⟨n + d - 1, by omega⟩ ⟨n + d, by omega⟩ := by
    rw [hstar_diff]
    have hra : ∀ X Y : Matrix (StarJoining.StarIdx (.block d hd1 hd2) (fun _ => n)) _ ℂ,
        Matrix.reindex e_s e_s (X + Y) = Matrix.reindex e_s e_s X + Matrix.reindex e_s e_s Y := fun _ _ => by
      ext _ _; simp [Matrix.reindex_apply]
    have hrs : ∀ f : Fin 3 → Matrix (StarJoining.StarIdx (.block d hd1 hd2) (fun _ => n)) _ ℂ,
        Matrix.reindex e_s e_s (∑ α : Fin 3, f α) = ∑ α : Fin 3, Matrix.reindex e_s e_s (f α) := fun f => by
      ext _ _; simp [Matrix.reindex_apply, Matrix.sum_apply]
    have hrm : ∀ X Y : Matrix (StarJoining.StarIdx (.block d hd1 hd2) (fun _ => n)) _ ℂ,
        Matrix.reindex e_s e_s (X * Y) = Matrix.reindex e_s e_s X * Matrix.reindex e_s e_s Y := fun X Y => by
      simp only [Matrix.reindex_apply]; exact (Matrix.submatrix_mul_equiv X Y e_s.symm e_s.symm e_s.symm).symm
    rw [hra, hrs, hrs]
    refine congrArg₂ (· + ·) ?_ ?_
    · unfold chainConnector; refine Finset.sum_congr rfl fun α _ => ?_
      change Matrix.reindex e_s e_s (cellOpAt d ⟨0, by omega⟩ (leftTipOp α) ⊗ₖ
          StarJoining.nodeOpAt (⟨StarJoining.blockArm0 hd1 hd2, ⟨0, show 0 < n by omega⟩⟩ :
            StarJoining.StarNode (.block d hd1 hd2) (fun _ => n)) (leftTipOp α)) = _
      have hmul : cellOpAt d ⟨0, by omega⟩ (leftTipOp α) ⊗ₖ
          StarJoining.nodeOpAt (⟨StarJoining.blockArm0 hd1 hd2, ⟨0, show 0 < n by omega⟩⟩ :
            StarJoining.StarNode (.block d hd1 hd2) (fun _ => n)) (leftTipOp α) =
          (cellOpAt d ⟨0, by omega⟩ (leftTipOp α) ⊗ₖ 1) *
          (1 ⊗ₖ StarJoining.nodeOpAt (⟨StarJoining.blockArm0 hd1 hd2, ⟨0, show 0 < n by omega⟩⟩ :
            StarJoining.StarNode (.block d hd1 hd2) (fun _ => n)) (leftTipOp α)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      rw [hmul, hrm, blockStarChainEquiv_reindex_core_local,
        blockStarChainEquiv_reindex_arm0_local, tipSwapMat_conj_leftTipOp]
      have hne : (⟨n + 0, by omega⟩ : Fin (n + d + n)) ≠ ⟨n - 1 - 0, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [cellOpAt_comm_ne hne]
      simp only [Nat.sub_zero, Nat.add_zero]
    · unfold chainConnector; refine Finset.sum_congr rfl fun α _ => ?_
      change Matrix.reindex e_s e_s (cellOpAt d ⟨d - 1, by omega⟩ (rightTipOp α) ⊗ₖ
          StarJoining.nodeOpAt (⟨StarJoining.blockArm1 hd1 hd2, ⟨0, show 0 < n by omega⟩⟩ :
            StarJoining.StarNode (.block d hd1 hd2) (fun _ => n)) (leftTipOp α)) = _
      have hmul : cellOpAt d ⟨d - 1, by omega⟩ (rightTipOp α) ⊗ₖ
          StarJoining.nodeOpAt (⟨StarJoining.blockArm1 hd1 hd2, ⟨0, show 0 < n by omega⟩⟩ :
            StarJoining.StarNode (.block d hd1 hd2) (fun _ => n)) (leftTipOp α) =
          (cellOpAt d ⟨d - 1, by omega⟩ (rightTipOp α) ⊗ₖ 1) *
          (1 ⊗ₖ StarJoining.nodeOpAt (⟨StarJoining.blockArm1 hd1 hd2, ⟨0, show 0 < n by omega⟩⟩ :
            StarJoining.StarNode (.block d hd1 hd2) (fun _ => n)) (leftTipOp α)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      rw [hmul, hrm, blockStarChainEquiv_reindex_core_local,
        blockStarChainEquiv_reindex_arm1_local]
      have h1 : (⟨n + (d - 1), by omega⟩ : Fin (n + d + n)) = ⟨n + d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨n + d + 0, by omega⟩ : Fin (n + d + n)) = ⟨n + d, by omega⟩ := Fin.ext rfl
      rw [h1, h2]
  have hstar_b_re : Matrix.reindex e_s e_s (A.H b) =
      openChainHam (n + d + n) -
        (if b then (0 : ℂ) else (1 : ℂ)) •
          (chainConnector (n + d + n) ⟨n - 1, by omega⟩ ⟨n, by omega⟩ +
           chainConnector (n + d + n) ⟨n + d - 1, by omega⟩ ⟨n + d, by omega⟩) := by
    cases b with
    | true => simp [hstar_true]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
      have hsub : A.H false = A.H true - (A.H true - A.H false) := by abel
      rw [hsub]
      have hrs : Matrix.reindex e_s e_s (A.H true - (A.H true - A.H false)) =
          Matrix.reindex e_s e_s (A.H true) - Matrix.reindex e_s e_s (A.H true - A.H false) := by
        ext _ _; simp [Matrix.reindex_apply]
      rw [hrs, hstar_true, hstar_contacts_re]
  let SIdx := StarJoining.StarIdx (.block d hd1 hd2) (fun _ => n)
  have hkr_sumL : ∀ {ι' : Type} [Fintype ι']
      (f : ι' → Matrix SIdx SIdx ℂ),
      (∑ i : ι', f i) ⊗ₖ (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) =
        ∑ i : ι', f i ⊗ₖ (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) := fun f => by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  have hkr_sumR : ∀ {ι' : Type} [Fintype ι'] (f : ι' → Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ),
      (1 : Matrix SIdx SIdx ℂ) ⊗ₖ (∑ j : ι', f j) =
        ∑ j : ι', (1 : Matrix SIdx SIdx ℂ) ⊗ₖ f j := fun f => by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  -- Helper to push `Matrix.reindex e_s.symm e_s.symm` on `chainConnector`:
  have hconn_left : ∀ i j : Fin (n + d + n),
      Matrix.reindex e e (Matrix.reindex e_s.symm e_s.symm (chainConnector (n + d + n) i j) ⊗ₖ
          (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ)) =
        chainConnector (m + d) (σ (Sum.inl i)) (σ (Sum.inl j)) := fun i j => by
    unfold chainConnector
    have h1 : Matrix.reindex e_s.symm e_s.symm (∑ α : Fin 3, cellOpAt (n + d + n) i (rightTipOp α) *
          cellOpAt (n + d + n) j (leftTipOp α)) ⊗ₖ (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) =
        ∑ α : Fin 3, (Matrix.reindex e_s.symm e_s.symm (cellOpAt (n + d + n) i (rightTipOp α)) ⊗ₖ 1) *
          (Matrix.reindex e_s.symm e_s.symm (cellOpAt (n + d + n) j (leftTipOp α)) ⊗ₖ 1) := by
      have hrs : Matrix.reindex e_s.symm e_s.symm (∑ α : Fin 3, cellOpAt (n + d + n) i (rightTipOp α) *
            cellOpAt (n + d + n) j (leftTipOp α)) =
          ∑ α : Fin 3, Matrix.reindex e_s.symm e_s.symm (cellOpAt (n + d + n) i (rightTipOp α)) *
            Matrix.reindex e_s.symm e_s.symm (cellOpAt (n + d + n) j (leftTipOp α)) := by
        ext r c
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hm := (Matrix.submatrix_mul_equiv (cellOpAt (n + d + n) i (rightTipOp α))
          (cellOpAt (n + d + n) j (leftTipOp α)) e_s e_s e_s).symm
        exact congr_fun (congr_fun hm r) c
      rw [hrs, hkr_sumL]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [h1, hre_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hre_mul, expRJoinEquiv_cellOp_left, expRJoinEquiv_cellOp_left]
  have hconn_right : ∀ i j : Fin k_w,
      Matrix.reindex e e ((1 : Matrix SIdx SIdx ℂ) ⊗ₖ
          chainConnector k_w i j) =
        chainConnector (m + d) (σ (Sum.inr i)) (σ (Sum.inr j)) := fun i j => by
    unfold chainConnector
    have h1 : (1 : Matrix SIdx SIdx ℂ) ⊗ₖ
        (∑ α : Fin 3, cellOpAt k_w i (rightTipOp α) * cellOpAt k_w j (leftTipOp α)) =
        ∑ α : Fin 3, ((1 : Matrix SIdx SIdx ℂ) ⊗ₖ
            cellOpAt k_w i (rightTipOp α)) *
          ((1 : Matrix SIdx SIdx ℂ) ⊗ₖ
            cellOpAt k_w j (leftTipOp α)) := by
      rw [hkr_sumR]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [h1, hre_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hre_mul, expRJoinEquiv_cellOp_right, expRJoinEquiv_cellOp_right]
  -- Evaluate the three parts of `Matrix.reindex e e H_join`:
  have hpartA : Matrix.reindex e e (A.H b ⊗ₖ (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ)) =
      (∑ i : Fin (n + d + n), cellOpAt (m + d) (σ (Sum.inl i)) cellHam) +
      (∑ i : Fin (n + d + n - 1), chainConnector (m + d) (σ (Sum.inl ⟨i.val, by omega⟩))
        (σ (Sum.inl ⟨i.val + 1, by omega⟩))) -
      (if b then (0 : ℂ) else (1 : ℂ)) •
        (chainConnector (m + d) ⟨m - 1, by omega⟩ ⟨m, by omega⟩ +
         chainConnector (m + d) ⟨m + d - 1, by omega⟩ ⟨0, by omega⟩) := by
    have hAb : A.H b = Matrix.reindex e_s.symm e_s.symm (Matrix.reindex e_s e_s (A.H b)) := by
      ext r c; simp [Matrix.reindex_apply]
    rw [hAb, hstar_b_re]
    unfold openChainHam
    have hre_s_sub : ∀ X Y : Matrix (ChainIdx (n + d + n)) (ChainIdx (n + d + n)) ℂ,
        Matrix.reindex e_s.symm e_s.symm (X - Y) =
          Matrix.reindex e_s.symm e_s.symm X - Matrix.reindex e_s.symm e_s.symm Y := fun _ _ => by
      ext _ _; simp [Matrix.reindex_apply]
    have hre_s_add : ∀ X Y : Matrix (ChainIdx (n + d + n)) (ChainIdx (n + d + n)) ℂ,
        Matrix.reindex e_s.symm e_s.symm (X + Y) =
          Matrix.reindex e_s.symm e_s.symm X + Matrix.reindex e_s.symm e_s.symm Y := fun _ _ => by
      ext _ _; simp [Matrix.reindex_apply]
    have hre_s_smul : ∀ (c : ℂ) (X : Matrix (ChainIdx (n + d + n)) (ChainIdx (n + d + n)) ℂ),
        Matrix.reindex e_s.symm e_s.symm (c • X) = c • Matrix.reindex e_s.symm e_s.symm X := fun _ _ => by
      ext _ _; simp [Matrix.reindex_apply]
    have hre_s_sum : ∀ {ι' : Type} [Fintype ι'] (f : ι' → Matrix (ChainIdx (n + d + n)) (ChainIdx (n + d + n)) ℂ),
        Matrix.reindex e_s.symm e_s.symm (∑ i : ι', f i) = ∑ i : ι', Matrix.reindex e_s.symm e_s.symm (f i) := fun f => by
      ext _ _; simp [Matrix.reindex_apply, Matrix.sum_apply]
    rw [hre_s_sub, hre_s_add, hre_s_smul, hre_s_add, hre_s_sum, hre_s_sum,
      sub_kronecker_local, Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.add_kronecker,
      hre_sub, hre_add, hre_smul, hre_add, hkr_sumL, hkr_sumL, hre_sum, hre_sum]
    have h1 : (∑ i : Fin (n + d + n), Matrix.reindex e e
          (Matrix.reindex e_s.symm e_s.symm (cellOpAt (n + d + n) i cellHam) ⊗ₖ
            (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ))) =
        ∑ i : Fin (n + d + n), cellOpAt (m + d) (σ (Sum.inl i)) cellHam :=
      Finset.sum_congr rfl fun i _ => expRJoinEquiv_cellOp_left hd1 hd2 h2n i cellHam
    have h2 : (∑ i : Fin (n + d + n - 1), Matrix.reindex e e
          (Matrix.reindex e_s.symm e_s.symm (chainConnector (n + d + n) ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) ⊗ₖ
            (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ))) =
        ∑ i : Fin (n + d + n - 1), chainConnector (m + d) (σ (Sum.inl ⟨i.val, by omega⟩))
          (σ (Sum.inl ⟨i.val + 1, by omega⟩)) :=
      Finset.sum_congr rfl fun i _ => hconn_left ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
    rw [h1, h2, hconn_left, hconn_left]
    have hσ1 : σ (Sum.inl ⟨n - 1, by omega⟩) = ⟨m - 1, by omega⟩ :=
      Fin.ext (by dsimp [σ, expRCellEquiv]; rw [dite_eq_left (by omega)]; dsimp; omega)
    have hσ2 : σ (Sum.inl ⟨n, by omega⟩) = ⟨m, by omega⟩ :=
      Fin.ext (by dsimp [σ, expRCellEquiv]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; dsimp; omega)
    have hσ3 : σ (Sum.inl ⟨n + d - 1, by omega⟩) = ⟨m + d - 1, by omega⟩ :=
      Fin.ext (by dsimp [σ, expRCellEquiv]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; dsimp; omega)
    have hσ4 : σ (Sum.inl ⟨n + d, by omega⟩) = ⟨0, by omega⟩ :=
      Fin.ext (by dsimp [σ, expRCellEquiv]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp; omega)
    rw [hσ1, hσ2, hσ3, hσ4]
  have hpartB : Matrix.reindex e e ((1 : Matrix SIdx SIdx ℂ) ⊗ₖ
        (chainCellsHam k_w + (chainConnList k_w).sum)) =
      (∑ j : Fin k_w, cellOpAt (m + d) (σ (Sum.inr j)) cellHam) +
      (∑ j : Fin (k_w - 1), chainConnector (m + d) (σ (Sum.inr ⟨j.val, by omega⟩))
        (σ (Sum.inr ⟨j.val + 1, by omega⟩))) := by
    rw [chainCellsHam_add_conns]
    unfold openChainHam
    rw [Matrix.kronecker_add, hre_add, hkr_sumR, hkr_sumR, hre_sum, hre_sum]
    refine congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ => expRJoinEquiv_cellOp_right hd1 hd2 h2n j cellHam)
      (Finset.sum_congr rfl fun j _ => hconn_right ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩)
  have hpartC : Matrix.reindex e e (∑ r : Fin 2, ∑ β : Fin 3,
        ((sgn r ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) • (A.tip r β ⊗ₖ chainTwoTips k_w hkw r β)) =
      chainConnector (m + d) ⟨m - n - 1, by omega⟩ ⟨m - n, by omega⟩ +
      (if twist then LoopExpansion.twistedChainConnector (m + d) ⟨n - 1, by omega⟩ ⟨n, by omega⟩
       else chainConnector (m + d) ⟨n - 1, by omega⟩ ⟨n, by omega⟩) := by
    rw [hre_sum, Fin.sum_univ_two]
    refine congrArg₂ (· + ·) ?_ ?_
    · -- `r = 0`: star arm 0 outer tip (`m - n`, `leftTipOp`) ↔ wire right tip (`m - n - 1`, `rightTipOp`)
      rw [hre_sum]; unfold chainConnector
      refine Finset.sum_congr rfl fun β _ => ?_
      have hs0 : ((sgn 0 ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) = 1 := by simp [sgn]
      rw [hs0, one_smul]
      have hAtip0 : A.tip (StarJoining.blockArm0 hd1 hd2) β =
          Matrix.reindex e_s.symm e_s.symm (cellOpAt (n + d + n) ⟨0, by omega⟩ (leftTipOp β)) := by
        have h := blockStarChainEquiv_reindex_arm0_local hd1 hd2 (fun _ => n) ⟨n - 1, by omega⟩ (rightTipOp β)
        dsimp only at h
        rw [tipSwapMat_conj_rightTipOp] at h
        have hidx : (⟨n - 1 - (n - 1), by omega⟩ : Fin (n + d + n)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at h
        have h2 : A.tip (StarJoining.blockArm0 hd1 hd2) β =
            Matrix.reindex e_s.symm e_s.symm (Matrix.reindex e_s e_s (A.tip (StarJoining.blockArm0 hd1 hd2) β)) := by
          ext _ _; simp [Matrix.reindex_apply]
        rw [h2]; exact congrArg (Matrix.reindex e_s.symm e_s.symm) h
      change Matrix.reindex e e (A.tip (StarJoining.blockArm0 hd1 hd2) β ⊗ₖ chainTwoTips k_w hkw 0 β) = _
      rw [hAtip0]
      have hmul : Matrix.reindex e_s.symm e_s.symm (cellOpAt (n + d + n) ⟨0, by omega⟩ (leftTipOp β)) ⊗ₖ
          chainTwoTips k_w hkw 0 β =
          (Matrix.reindex e_s.symm e_s.symm (cellOpAt (n + d + n) ⟨0, by omega⟩ (leftTipOp β)) ⊗ₖ 1) *
          (1 ⊗ₖ cellOpAt k_w ⟨k_w - 1, by omega⟩ (rightTipOp β)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]; rfl
      rw [hmul, hre_mul, expRJoinEquiv_cellOp_left, expRJoinEquiv_cellOp_right]
      have hσL : σ (Sum.inl ⟨0, by omega⟩) = ⟨m - n, by omega⟩ :=
        Fin.ext (by dsimp [σ, expRCellEquiv]; rw [dite_eq_left (by omega)])
      have hσR : σ (Sum.inr ⟨k_w - 1, by omega⟩) = ⟨m - n - 1, by omega⟩ :=
        Fin.ext (by dsimp [σ, expRCellEquiv, k_w]; omega)
      rw [hσL, hσR]
      exact cellOpAt_comm_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega) _ _
    · -- `r = 1`: star arm 1 outer tip (`n - 1`, `rightTipOp`) ↔ wire left tip (`n`, `leftTipOp`)
      rw [hre_sum]
      have hterm1 : ∀ β : Fin 3,
          Matrix.reindex e e (((sgn 1 ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) •
            (A.tip (StarJoining.blockArm1 hd1 hd2) β ⊗ₖ chainTwoTips k_w hkw 1 β)) =
          ((if twist then ((TransferParity.axisHalfTurnLabelSign 2 ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) else 1)) •
            (cellOpAt (m + d) ⟨n - 1, by omega⟩ (rightTipOp β) *
             cellOpAt (m + d) ⟨n, by omega⟩ (leftTipOp β)) := fun β => by
        rw [hre_smul]
        have hs1 : ((sgn 1 ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) =
            if twist then ((TransferParity.axisHalfTurnLabelSign 2 ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) else 1 := by
          cases twist <;> simp [sgn]
        rw [hs1]; congr 1
        have hAtip1 : A.tip (StarJoining.blockArm1 hd1 hd2) β =
            Matrix.reindex e_s.symm e_s.symm (cellOpAt (n + d + n) ⟨n + d + n - 1, by omega⟩ (rightTipOp β)) := by
          have h := blockStarChainEquiv_reindex_arm1_local hd1 hd2 (fun _ => n) ⟨n - 1, by omega⟩ (rightTipOp β)
          dsimp only at h
          have hidx : (⟨n + d + (n - 1), by omega⟩ : Fin (n + d + n)) = ⟨n + d + n - 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx] at h
          have h2 : A.tip (StarJoining.blockArm1 hd1 hd2) β =
              Matrix.reindex e_s.symm e_s.symm (Matrix.reindex e_s e_s (A.tip (StarJoining.blockArm1 hd1 hd2) β)) := by
            ext _ _; simp [Matrix.reindex_apply]
          rw [h2]; exact congrArg (Matrix.reindex e_s.symm e_s.symm) h
        rw [hAtip1]
        have hmul : Matrix.reindex e_s.symm e_s.symm (cellOpAt (n + d + n) ⟨n + d + n - 1, by omega⟩ (rightTipOp β)) ⊗ₖ
            chainTwoTips k_w hkw 1 β =
            (Matrix.reindex e_s.symm e_s.symm (cellOpAt (n + d + n) ⟨n + d + n - 1, by omega⟩ (rightTipOp β)) ⊗ₖ 1) *
            (1 ⊗ₖ cellOpAt k_w ⟨0, hkw⟩ (leftTipOp β)) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]; rfl
        rw [hmul, hre_mul, expRJoinEquiv_cellOp_left, expRJoinEquiv_cellOp_right]
        have hσL : σ (Sum.inl ⟨n + d + n - 1, by omega⟩) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp [σ, expRCellEquiv]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp; omega)
        have hσR : σ (Sum.inr ⟨0, hkw⟩) = ⟨n, by omega⟩ :=
          Fin.ext (by dsimp [σ, expRCellEquiv])
        rw [hσL, hσR]
      have hterm1' : ∑ β : Fin 3, Matrix.reindex e e (((sgn 1 ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) •
            (A.tip (StarJoining.blockArm1 hd1 hd2) β ⊗ₖ chainTwoTips k_w hkw 1 β)) =
          ∑ β : Fin 3, ((if twist then ((TransferParity.axisHalfTurnLabelSign 2 ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) else 1)) •
            (cellOpAt (m + d) ⟨n - 1, by omega⟩ (rightTipOp β) *
             cellOpAt (m + d) ⟨n, by omega⟩ (leftTipOp β)) :=
        Finset.sum_congr rfl fun β _ => hterm1 β
      change ∑ β : Fin 3, Matrix.reindex e e (((sgn 1 ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) •
            (A.tip (StarJoining.blockArm1 hd1 hd2) β ⊗ₖ chainTwoTips k_w hkw 1 β)) = _
      rw [hterm1']
      cases twist with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, one_smul]; rfl
      | true =>
        simp only [↓reduceIte]
        exact (twistedChainConnector_eq_sum (m + d) ⟨n - 1, by omega⟩ ⟨n, by omega⟩
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)).symm
  -- Merge all cell sums into `∑ i : Fin (m + d), cellOpAt (m + d) i cellHam`:
  have hcells_all : (∑ i : Fin (n + d + n), cellOpAt (m + d) (σ (Sum.inl i)) cellHam) +
      (∑ j : Fin k_w, cellOpAt (m + d) (σ (Sum.inr j)) cellHam) =
      ∑ i : Fin (m + d), cellOpAt (m + d) i cellHam := by
    rw [← Fintype.sum_sum_type (fun x : Fin (n + d + n) ⊕ Fin k_w => cellOpAt (m + d) (σ x) cellHam)]
    exact σ.sum_comp (fun i => cellOpAt (m + d) i cellHam)
  -- Merge all ring bonds into `∑ i : Fin (m + d), chainConnector (m + d) i ((i + 1) % (m + d))`:
  have hbonds_all :
      (∑ i : Fin (n + d + n - 1), chainConnector (m + d) (σ (Sum.inl ⟨i.val, by omega⟩))
        (σ (Sum.inl ⟨i.val + 1, by omega⟩))) +
      (∑ j : Fin (k_w - 1), chainConnector (m + d) (σ (Sum.inr ⟨j.val, by omega⟩))
        (σ (Sum.inr ⟨j.val + 1, by omega⟩))) +
      chainConnector (m + d) ⟨m - n - 1, by omega⟩ ⟨m - n, by omega⟩ +
      chainConnector (m + d) ⟨n - 1, by omega⟩ ⟨n, by omega⟩ =
      ∑ i : Fin (m + d), chainConnector (m + d) i ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩ := by
    let eB : (Fin (n + d + n - 1) ⊕ Fin (k_w - 1)) ⊕ Bool ≃ Fin (m + d) :=
      { toFun
          | Sum.inl (Sum.inl i) => σ (Sum.inl ⟨i.val, by omega⟩)
          | Sum.inl (Sum.inr j) => σ (Sum.inr ⟨j.val, by omega⟩)
          | Sum.inr false => ⟨m - n - 1, by omega⟩
          | Sum.inr true => ⟨n - 1, by omega⟩
        invFun := fun k =>
          if h1 : k.val < n - 1 then Sum.inl (Sum.inl ⟨n + d + k.val, by omega⟩)
          else if h2 : k.val = n - 1 then Sum.inr true
          else if h3 : k.val < m - n - 1 then Sum.inl (Sum.inr ⟨k.val - n, by omega⟩)
          else if h4 : k.val = m - n - 1 then Sum.inr false
          else if h5 : k.val < m then Sum.inl (Sum.inl ⟨k.val - (m - n), by omega⟩)
          else Sum.inl (Sum.inl ⟨n + (k.val - m), by omega⟩)
        left_inv := by
          rintro ((i | j) | side)
          · by_cases hi1 : i.val < n
            · have s_eq : (σ (Sum.inl ⟨i.val, by omega⟩)).val = m - n + i.val := by
                dsimp [σ, expRCellEquiv]; rw [dite_eq_left hi1]
              have a1 : ¬ (m - n + i.val < n - 1) := by omega
              have a2 : ¬ (m - n + i.val = n - 1) := by omega
              have a3 : ¬ (m - n + i.val < m - n - 1) := by omega
              have a4 : ¬ (m - n + i.val = m - n - 1) := by omega
              have a5 : m - n + i.val < m := by omega
              simp only [s_eq, a1, a2, a3, a4, a5, ↓reduceDIte]
              exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (by dsimp; omega))
            · by_cases hi2 : i.val < n + d
              · have s_eq : (σ (Sum.inl ⟨i.val, by omega⟩)).val = m + (i.val - n) := by
                  dsimp [σ, expRCellEquiv]; rw [dite_eq_right hi1, dite_eq_left hi2]
                have a1 : ¬ (m + (i.val - n) < n - 1) := by omega
                have a2 : ¬ (m + (i.val - n) = n - 1) := by omega
                have a3 : ¬ (m + (i.val - n) < m - n - 1) := by omega
                have a4 : ¬ (m + (i.val - n) = m - n - 1) := by omega
                have a5 : ¬ (m + (i.val - n) < m) := by omega
                simp only [s_eq, a1, a2, a3, a4, a5, ↓reduceDIte]
                exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (by dsimp; omega))
              · have s_eq : (σ (Sum.inl ⟨i.val, by omega⟩)).val = i.val - (n + d) := by
                  dsimp [σ, expRCellEquiv]; rw [dite_eq_right hi1, dite_eq_right hi2]
                have a1 : i.val - (n + d) < n - 1 := by omega
                simp only [s_eq, a1, ↓reduceDIte]
                exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (by dsimp; omega))
          · have s_eq : (σ (Sum.inr ⟨j.val, by omega⟩)).val = n + j.val := rfl
            have a1 : ¬ (n + j.val < n - 1) := by omega
            have a2 : ¬ (n + j.val = n - 1) := by omega
            have a3 : n + j.val < m - n - 1 := by dsimp [k_w] at j; omega
            simp only [s_eq, a1, a2, a3, ↓reduceDIte]
            exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by dsimp; omega))
          · cases side with
            | false =>
              have a1 : ¬ (m - n - 1 < n - 1) := by omega
              have a2 : ¬ (m - n - 1 = n - 1) := by omega
              have a3 : ¬ (m - n - 1 < m - n - 1) := by omega
              simp only [a1, a2, a3, ↓reduceDIte]
            | true =>
              have a1 : ¬ (n - 1 < n - 1) := by omega
              simp only [a1, ↓reduceDIte]
        right_inv := fun k => by
          by_cases h1 : k.val < n - 1
          · simp only [h1, ↓reduceDIte]; apply Fin.ext
            dsimp [σ, expRCellEquiv]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp; omega
          · by_cases h2 : k.val = n - 1
            · dsimp only; rw [dite_eq_right h1, dite_eq_left h2]; exact Fin.ext (by dsimp; omega)
            · by_cases h3 : k.val < m - n - 1
              · dsimp only; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]; exact Fin.ext (by dsimp [σ, expRCellEquiv]; omega)
              · by_cases h4 : k.val = m - n - 1
                · dsimp only; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4]; exact Fin.ext (by dsimp; omega)
                · by_cases h5 : k.val < m
                  · simp only [h1, h2, h3, h4, h5, ↓reduceDIte]; apply Fin.ext
                    dsimp [σ, expRCellEquiv]; rw [dite_eq_left (by omega)]; dsimp; omega
                  · simp only [h1, h2, h3, h4, h5, ↓reduceDIte]; apply Fin.ext
                    dsimp [σ, expRCellEquiv]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]; dsimp; omega }
    rw [← eB.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
    have hab : ∀ a1 a2 a3 a4 : Matrix (ChainIdx (m + d)) (ChainIdx (m + d)) ℂ,
        a1 + a2 + a3 + a4 = (a1 + a2) + (a4 + a3) := fun _ _ _ _ => by abel
    rw [hab]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_)
    · refine Finset.sum_congr rfl fun i _ => congrArg _ (Fin.ext ?_)
      simp only [eB, σ, expRCellEquiv, Equiv.coe_fn_mk]
      by_cases hi1 : i.val < n
      · rw [dite_eq_left hi1]
        by_cases hi1' : i.val + 1 < n
        · rw [dite_eq_left hi1']; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [dite_eq_right hi1', dite_eq_left (by omega)]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [dite_eq_right hi1]
        by_cases hi2 : i.val < n + d
        · rw [dite_eq_left hi2]
          by_cases hi2' : i.val + 1 < n + d
          · rw [dite_eq_right (by omega), dite_eq_left hi2']; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [dite_eq_right (by omega), dite_eq_right hi2']; dsimp
            have heq : m + (i.val - n) + 1 = m + d := by omega
            rw [heq, Nat.mod_self]; omega
        · rw [dite_eq_right hi2, dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp
          rw [Nat.mod_eq_of_lt (by omega)]; omega
    · refine Finset.sum_congr rfl fun j _ => congrArg _ (Fin.ext ?_)
      simp only [eB, σ, expRCellEquiv, Equiv.coe_fn_mk]
      dsimp [k_w] at j ⊢
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · exact congrArg _ (Fin.ext (by simp only [eB, Equiv.coe_fn_mk]; rw [Nat.mod_eq_of_lt (by omega)]; omega))
    · exact congrArg _ (Fin.ext (by simp only [eB, Equiv.coe_fn_mk]; rw [Nat.mod_eq_of_lt (by omega)]; omega))
  -- Identify `expRHam m d _ _ (if b then 1 else 0)`:
  have hexpR_eq : LoopExpansion.expRHam m d (by omega) (by omega) (if b then 1 else 0) =
      (∑ i : Fin (m + d), cellOpAt (m + d) i cellHam) +
      (∑ i : Fin (m + d), chainConnector (m + d) i ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩) -
      (if b then (0 : ℂ) else (1 : ℂ)) •
        (chainConnector (m + d) ⟨m - 1, by omega⟩ ⟨m, by omega⟩ +
         chainConnector (m + d) ⟨m + d - 1, by omega⟩ ⟨0, by omega⟩) := by
    unfold LoopExpansion.expRHam
    have hdiff : ∀ i : Fin (m + d),
        ((LoopExpansion.expRWeight m d (by omega) (by omega) (if b then 1 else 0) (i, ⟨4, by omega⟩) : ℝ) : ℂ) •
          chainConnector (m + d) i ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩ =
        chainConnector (m + d) i ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩ -
          (if i = ⟨m - 1, by omega⟩ ∨ i = ⟨m + d - 1, by omega⟩ then
            (if b then (0 : ℂ) else (1 : ℂ)) •
              chainConnector (m + d) i ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩
           else 0) := fun i => by
      unfold LoopExpansion.expRWeight LoopExpansion.expRLeftEdge LoopExpansion.expRRightEdge LoopExpansion.ringTwistEdge
      by_cases h1 : i = ⟨m - 1, by omega⟩
      · subst h1; cases b <;> simp
      · by_cases h2 : i = ⟨m + d - 1, by omega⟩
        · subst h2; cases b <;> simp
        · simp [h1, h2]
    simp_rw [hdiff, Finset.sum_sub_distrib]
    have htwo : (∑ i : Fin (m + d),
        if i = ⟨m - 1, by omega⟩ ∨ i = ⟨m + d - 1, by omega⟩ then
          (if b then (0 : ℂ) else (1 : ℂ)) •
            chainConnector (m + d) i ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩
        else 0) =
        (if b then (0 : ℂ) else (1 : ℂ)) •
          (chainConnector (m + d) ⟨m - 1, by omega⟩ ⟨m, by omega⟩ +
           chainConnector (m + d) ⟨m + d - 1, by omega⟩ ⟨0, by omega⟩) := by
      have hne_idx : (⟨m - 1, by omega⟩ : Fin (m + d)) ≠ ⟨m + d - 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hsplit : ∀ i : Fin (m + d),
          (if i = ⟨m - 1, by omega⟩ ∨ i = ⟨m + d - 1, by omega⟩ then
            (if b then (0 : ℂ) else (1 : ℂ)) •
              chainConnector (m + d) i ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩
          else 0) =
          (if i = ⟨m - 1, by omega⟩ then
            (if b then (0 : ℂ) else (1 : ℂ)) •
              chainConnector (m + d) i ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩
          else 0) +
          (if i = ⟨m + d - 1, by omega⟩ then
            (if b then (0 : ℂ) else (1 : ℂ)) •
              chainConnector (m + d) i ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩
          else 0) := fun i => by
        by_cases h1 : i = ⟨m - 1, by omega⟩
        · subst h1; simp [hne_idx]
        · by_cases h2 : i = ⟨m + d - 1, by omega⟩
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← smul_add]
      congr 1; refine congrArg₂ (· + ·) ?_ ?_
      · exact congrArg _ (Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega))
      · exact congrArg _ (Fin.ext (by dsimp; rw [show m + d - 1 + 1 = m + d by omega, Nat.mod_self]))
    rw [htwo, add_sub_assoc]
  -- Assemble `Matrix.reindex e e H_join`:
  dsimp only [H_join, kronSum]
  rw [hre_add, hre_add, hpartA, hpartB, hpartC]
  have huntw : ((∑ i : Fin (n + d + n), cellOpAt (m + d) (σ (Sum.inl i)) cellHam) +
        (∑ i : Fin (n + d + n - 1), chainConnector (m + d) (σ (Sum.inl ⟨i.val, by omega⟩))
          (σ (Sum.inl ⟨i.val + 1, by omega⟩))) -
        (if b then (0 : ℂ) else (1 : ℂ)) •
          (chainConnector (m + d) ⟨m - 1, by omega⟩ ⟨m, by omega⟩ +
           chainConnector (m + d) ⟨m + d - 1, by omega⟩ ⟨0, by omega⟩)) +
      ((∑ j : Fin k_w, cellOpAt (m + d) (σ (Sum.inr j)) cellHam) +
        (∑ j : Fin (k_w - 1), chainConnector (m + d) (σ (Sum.inr ⟨j.val, by omega⟩))
          (σ (Sum.inr ⟨j.val + 1, by omega⟩)))) +
      (chainConnector (m + d) ⟨m - n - 1, by omega⟩ ⟨m - n, by omega⟩ +
       chainConnector (m + d) ⟨n - 1, by omega⟩ ⟨n, by omega⟩) =
      LoopExpansion.expRHam m d (by omega) (by omega) (if b then 1 else 0) := by
    rw [hexpR_eq, ← hcells_all, ← hbonds_all]; abel
  cases twist with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact huntw
  | true =>
    simp only [↓reduceIte]
    -- Show `Z_arc * expRHamTwist * Z_arc = expRHam + (twistedChainConnector (n-1) n - chainConnector (n-1) n)`:
    have hZ2 : Z_arc * Z_arc = 1 := by
      dsimp only [Z_arc]; rw [chainKron_mul]
      have h : (fun i : Fin (m + d) => (if i.val < n then StarJoining.cellRotZ else 1) *
          (if i.val < n then StarJoining.cellRotZ else 1)) = fun _ => 1 := funext fun i => by
        by_cases hi : i.val < n
        · rw [ite_eq_left hi]; exact cellRotZ_mul_self_local
        · rw [ite_eq_right hi]; exact Matrix.one_mul 1
      rw [h, chainKron_one]
    have hZ_cellHam : ∀ i : Fin (m + d), Z_arc * cellOpAt (m + d) i cellHam * Z_arc =
        cellOpAt (m + d) i cellHam := fun i => by
      dsimp only [Z_arc]
      rw [cellOpAt_eq_chainKron, chainKron_mul, chainKron_mul]
      refine congrArg (chainKron (m + d)) (funext fun r => ?_)
      by_cases hr : r = i
      · subst hr; rw [Function.update_self]
        by_cases hi : r.val < n
        · rw [ite_eq_left hi]; exact cellRotZ_conj_cellHam_local
        · rw [ite_eq_right hi, Matrix.one_mul, Matrix.mul_one]
      · rw [Function.update_of_ne hr, Matrix.mul_one]
        by_cases hi : r.val < n
        · rw [ite_eq_left hi]; exact cellRotZ_mul_self_local
        · rw [ite_eq_right hi]; exact Matrix.one_mul 1
    have hZ_twist_cancel :
        Z_arc * LoopExpansion.twistedChainConnector (m + d) ⟨m + d - 1, by omega⟩ ⟨0, by omega⟩ * Z_arc =
          chainConnector (m + d) ⟨m + d - 1, by omega⟩ ⟨0, by omega⟩ := by
      have h1 := chainKron_cellRotZ_conj_connector (c := m + d) (fun i => i.val < n)
        ⟨m + d - 1, by omega⟩ ⟨0, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      have hiff : ¬ ((m + d - 1 < n) ↔ (0 < n)) := by omega
      rw [ite_eq_right hiff] at h1
      calc Z_arc * LoopExpansion.twistedChainConnector (m + d) ⟨m + d - 1, by omega⟩ ⟨0, by omega⟩ * Z_arc
          = Z_arc * (Z_arc * chainConnector (m + d) ⟨m + d - 1, by omega⟩ ⟨0, by omega⟩ * Z_arc) * Z_arc := by
              rw [h1]
        _ = (Z_arc * Z_arc) * chainConnector (m + d) ⟨m + d - 1, by omega⟩ ⟨0, by omega⟩ * (Z_arc * Z_arc) := by
              simp only [Matrix.mul_assoc]
        _ = chainConnector (m + d) ⟨m + d - 1, by omega⟩ ⟨0, by omega⟩ := by
              rw [hZ2, Matrix.one_mul, Matrix.mul_one]
    have hZ_expR_twist :
        Z_arc * LoopExpansion.expRHamTwist m d (by omega) (by omega) (if b then 1 else 0) * Z_arc =
          LoopExpansion.expRHam m d (by omega) (by omega) (if b then 1 else 0) +
            (LoopExpansion.twistedChainConnector (m + d) ⟨n - 1, by omega⟩ ⟨n, by omega⟩ -
             chainConnector (m + d) ⟨n - 1, by omega⟩ ⟨n, by omega⟩) := by
      unfold LoopExpansion.expRHamTwist
      rw [hexpR_eq]
      have hconj_all : ∀ X Y : Matrix (ChainIdx (m + d)) (ChainIdx (m + d)) ℂ,
          Z_arc * (X + Y) * Z_arc = Z_arc * X * Z_arc + Z_arc * Y * Z_arc := fun _ _ => by
        rw [Matrix.mul_add, Matrix.add_mul]
      have hconj_sub : ∀ X Y : Matrix (ChainIdx (m + d)) (ChainIdx (m + d)) ℂ,
          Z_arc * (X - Y) * Z_arc = Z_arc * X * Z_arc - Z_arc * Y * Z_arc := fun _ _ => by
        rw [Matrix.mul_sub, Matrix.sub_mul]
      have hconj_smul : ∀ (c : ℂ) (X : Matrix (ChainIdx (m + d)) (ChainIdx (m + d)) ℂ),
          Z_arc * (c • X) * Z_arc = c • (Z_arc * X * Z_arc) := fun _ _ => by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [hconj_all, hconj_sub, hconj_all, hconj_smul, hconj_all, hconj_smul, hconj_sub,
        Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
      simp_rw [hZ_cellHam]
      have hZ_c_mm : Z_arc * chainConnector (m + d) ⟨m - 1, by omega⟩ ⟨m, by omega⟩ * Z_arc =
          chainConnector (m + d) ⟨m - 1, by omega⟩ ⟨m, by omega⟩ := by
        have h1 := chainKron_cellRotZ_conj_connector (c := m + d) (fun i => i.val < n)
          ⟨m - 1, by omega⟩ ⟨m, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        have hiff : (m - 1 < n) ↔ (m < n) := by omega
        simpa only [hiff, ↓reduceIte] using h1
      have hZ_c_md0 : Z_arc * chainConnector (m + d) ⟨m + d - 1, by omega⟩ ⟨0, by omega⟩ * Z_arc =
          LoopExpansion.twistedChainConnector (m + d) ⟨m + d - 1, by omega⟩ ⟨0, by omega⟩ := by
        have h1 := chainKron_cellRotZ_conj_connector (c := m + d) (fun i => i.val < n)
          ⟨m + d - 1, by omega⟩ ⟨0, by omega⟩ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        have hiff : ¬ ((m + d - 1 < n) ↔ (0 < n)) := by omega
        simpa only [hiff, ↓reduceIte] using h1
      have hZ_sum_bonds :
          (∑ i : Fin (m + d), Z_arc * chainConnector (m + d) i ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩ * Z_arc) =
          (∑ i : Fin (m + d), chainConnector (m + d) i ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩) +
            (LoopExpansion.twistedChainConnector (m + d) ⟨n - 1, by omega⟩ ⟨n, by omega⟩ -
             chainConnector (m + d) ⟨n - 1, by omega⟩ ⟨n, by omega⟩) +
            (LoopExpansion.twistedChainConnector (m + d) ⟨m + d - 1, by omega⟩ ⟨0, by omega⟩ -
             chainConnector (m + d) ⟨m + d - 1, by omega⟩ ⟨0, by omega⟩) := by
        have hterm : ∀ i : Fin (m + d),
            Z_arc * chainConnector (m + d) i ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩ * Z_arc =
            chainConnector (m + d) i ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩ +
              (if i = ⟨n - 1, by omega⟩ then
                LoopExpansion.twistedChainConnector (m + d) ⟨n - 1, by omega⟩ ⟨n, by omega⟩ -
                chainConnector (m + d) ⟨n - 1, by omega⟩ ⟨n, by omega⟩
              else 0) +
              (if i = ⟨m + d - 1, by omega⟩ then
                LoopExpansion.twistedChainConnector (m + d) ⟨m + d - 1, by omega⟩ ⟨0, by omega⟩ -
                chainConnector (m + d) ⟨m + d - 1, by omega⟩ ⟨0, by omega⟩
              else 0) := fun i => by
          have hne_next : i ≠ ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this
            by_cases hlast : i.val + 1 < m + d
            · rw [Nat.mod_eq_of_lt hlast] at this; omega
            · have heq : i.val + 1 = m + d := by omega
              rw [heq, Nat.mod_self] at this; omega
          have h1 := chainKron_cellRotZ_conj_connector (c := m + d) (fun k => k.val < n) i
            ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩ hne_next
          rw [h1]
          by_cases hni : i = ⟨n - 1, by omega⟩
          · subst hni
            have hne2 : (⟨n - 1, by omega⟩ : Fin (m + d)) ≠ ⟨m + d - 1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hnext : (⟨(n - 1 + 1) % (m + d), Nat.mod_lt _ (by omega)⟩ : Fin (m + d)) = ⟨n, by omega⟩ :=
              Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
            have hiff : ¬ ((n - 1 < n) ↔ ((n - 1 + 1) % (m + d) < n)) := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [ite_eq_right hiff, ite_eq_left rfl, ite_eq_right hne2, hnext]; abel
          · by_cases hmi : i = ⟨m + d - 1, by omega⟩
            · subst hmi
              have hnext : (⟨(m + d - 1 + 1) % (m + d), Nat.mod_lt _ (by omega)⟩ : Fin (m + d)) = ⟨0, by omega⟩ :=
                Fin.ext (by dsimp; rw [show m + d - 1 + 1 = m + d by omega, Nat.mod_self])
              have hiff : ¬ ((m + d - 1 < n) ↔ ((m + d - 1 + 1) % (m + d) < n)) := by
                rw [show m + d - 1 + 1 = m + d by omega, Nat.mod_self]; omega
              rw [ite_eq_right hiff, ite_eq_right hni, ite_eq_left rfl, hnext]; abel
            · have hiff : (i.val < n) ↔ ((i.val + 1) % (m + d) < n) := by
                have hlt : i.val + 1 < m + d := by
                  have : i.val ≠ m + d - 1 := fun h => hmi (Fin.ext h)
                  omega
                rw [Nat.mod_eq_of_lt hlt]
                have : i.val ≠ n - 1 := fun h => hni (Fin.ext h)
                omega
              rw [ite_eq_left hiff, ite_eq_right hni, ite_eq_right hmi, add_zero, add_zero]
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hZ_sum_bonds, hZ_c_mm, hZ_c_md0, hZ_twist_cancel]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, zero_smul, one_smul, add_zero]; abel
      · simp only [↓reduceIte, Complex.ofReal_one, zero_smul, one_smul, sub_zero]; abel
    rw [hZ_expR_twist, ← huntw]
    abel

private lemma reindex_finProd_local {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) :
    ∀ {n : ℕ} (f : Fin n → Matrix α α ℂ),
      Matrix.reindex e e (finProd f) = finProd (fun j => Matrix.reindex e e (f j))
  | 0, _ => by ext _ _; simp [finProd_zero, Matrix.reindex_apply, Matrix.one_apply]
  | k + 1, f => by
      rw [finProd_succ, finProd_succ, ← reindex_finProd_local e (fun j => f j.succ)]
      simp only [Matrix.reindex_apply]
      exact (Matrix.submatrix_mul_equiv _ _ e.symm e.symm e.symm).symm

private lemma trace_reindex_eq_local {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix α α ℂ) :
    M.trace = (Matrix.reindex e e M).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (e.symm.sum_comp (fun x => M x x)).symm

private lemma expR_joined_trace_eq {m d n : ℕ} (hm : 0 < m) (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    (hn1 : 1 ≤ n) (h2n : 2 * n < m) (u : Fin n → Bool) (τ : ℝ) (twist : Bool)
    (sgn : Fin 2 → Fin 4 → ℝ)
    (hsgn : ∀ r a, sgn r a = if twist ∧ r.val = 1 then TransferParity.axisHalfTurnLabelSign 2 a else 1)
    (hH_join : ∀ j : Fin n,
      (kronSum ((shortStarPiece (.block d hd1 hd2) n hn1).H (u j))
          (chainCellsHam (m - 2 * n) + (chainConnList (m - 2 * n)).sum) +
        ∑ r : Fin 2, ∑ β : Fin 3,
          ((sgn r ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) •
            ((shortStarPiece (.block d hd1 hd2) n hn1).tip r β ⊗ₖ chainTwoTips (m - 2 * n) (by omega) r β)).IsHermitian) :
    let c : StarJoining.CenterKind := .block d hd1 hd2
    let _ : DecidableEq (StarJoining.StarIdx c (fun _ => n)) := instDecidableEqStarIdx c (fun _ => n)
    (((1 : Matrix (StarJoining.StarIdx c (fun _ => n)) (StarJoining.StarIdx c (fun _ => n)) ℂ) ⊗ₖ
          (1 : Matrix (ChainIdx (m - 2 * n)) (ChainIdx (m - 2 * n)) ℂ)) *
        finProd (fun j : Fin n => hermExp (hH_join j) τ)).trace =
      (LoopExpansion.wordMatProd (fun j : Fin n =>
        NormedSpace.exp (((-τ : ℝ) : ℂ) •
          (if twist then LoopExpansion.expRHamTwist m d hm (by omega) (LoopExpansion.switchInd (cfgToFinset u) j)
           else LoopExpansion.expRHam m d hm (by omega) (LoopExpansion.switchInd (cfgToFinset u) j))))).trace := by
  intro c _
  let e := expRJoinEquiv m d n hd1 hd2 h2n
  rw [Matrix.one_kronecker_one, Matrix.one_mul, trace_reindex_eq_local e, reindex_finProd_local e]
  have hsgn_mat : ∀ j : Fin n,
      kronSum ((shortStarPiece (.block d hd1 hd2) n hn1).H (u j))
          (chainCellsHam (m - 2 * n) + (chainConnList (m - 2 * n)).sum) +
        ∑ r : Fin 2, ∑ β : Fin 3,
          ((sgn r ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) •
            ((shortStarPiece (.block d hd1 hd2) n hn1).tip r β ⊗ₖ chainTwoTips (m - 2 * n) (by omega) r β) =
      kronSum ((shortStarPiece (.block d hd1 hd2) n hn1).H (u j))
          (chainCellsHam (m - 2 * n) + (chainConnList (m - 2 * n)).sum) +
        ∑ r : Fin 2, ∑ β : Fin 3,
          (((if twist ∧ r.val = 1 then TransferParity.axisHalfTurnLabelSign 2 ⟨β.val + 1, by omega⟩ else 1 : ℝ) : ℂ)) •
            ((shortStarPiece (.block d hd1 hd2) n hn1).tip r β ⊗ₖ chainTwoTips (m - 2 * n) (by omega) r β) := fun j => by
    refine congrArg (kronSum ((shortStarPiece (.block d hd1 hd2) n hn1).H (u j))
        (chainCellsHam (m - 2 * n) + (chainConnList (m - 2 * n)).sum) + ·) ?_
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hsgn]
  cases twist with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [finProd_eq_list_prod_local]
    refine congrArg Matrix.trace (congrArg LoopExpansion.wordMatProd (funext fun j => ?_))
    rw [hermExp, ← StarJoining.hermFunGen_reindex e]
    have hHj := (congrArg (Matrix.reindex e e) (hsgn_mat j)).trans
      (expRJoin_ham_reindex hd1 hd2 hn1 h2n (u j) false)
    simp only [Bool.false_eq_true, ↓reduceIte] at hHj
    rw [switchInd_cfgToFinset]
    have hH0 : (LoopExpansion.expRHam m d hm (by omega) (if u j then 1 else 0)).IsHermitian := by
      rw [← hHj]; exact StarJoining.isHermitian_reindex e (hH_join j)
    have hcongr : ∀ {X Y : Matrix (ChainIdx (m + d)) (ChainIdx (m + d)) ℂ}
        (hX : X.IsHermitian) (hY : Y.IsHermitian), X = Y →
        hermFunGen hX (fun x => Real.exp (-τ * x)) = NormedSpace.exp (((-τ : ℝ) : ℂ) • Y) := by
      rintro X _ hX hY rfl
      rw [Complex.ofReal_neg, ← hermExp_eq_matrix_exp hX τ]; rfl
    exact hcongr _ hH0 hHj
  | true =>
    simp only [↓reduceIte]
    let Z_arc : Matrix (ChainIdx (m + d)) (ChainIdx (m + d)) ℂ :=
      chainKron (m + d) (fun i => if i.val < n then StarJoining.cellRotZ else 1)
    have hZ2 : Z_arc * Z_arc = 1 := by
      dsimp only [Z_arc]; rw [chainKron_mul]
      have h : (fun i : Fin (m + d) => (if i.val < n then StarJoining.cellRotZ else 1) *
          (if i.val < n then StarJoining.cellRotZ else 1)) = fun _ => 1 := funext fun i => by
        by_cases hi : i.val < n
        · rw [ite_eq_left hi]; exact cellRotZ_mul_self_local
        · rw [ite_eq_right hi]; exact Matrix.one_mul 1
      rw [h, chainKron_one]
    have hZ_herm : Z_arcᴴ = Z_arc := by
      dsimp only [Z_arc]; rw [chainKron_conjTranspose]
      refine congrArg (chainKron (m + d)) (funext fun i => ?_)
      by_cases hi : i.val < n
      · rw [ite_eq_left hi]; exact cellRotZ_conjTranspose_local
      · rw [ite_eq_right hi]; exact conjTranspose_one
    have hterm : ∀ j : Fin n,
        Matrix.reindex e e (hermExp (hH_join j) τ) =
        Z_arc * NormedSpace.exp (((-τ : ℝ) : ℂ) •
          LoopExpansion.expRHamTwist m d hm (by omega) (LoopExpansion.switchInd (cfgToFinset u) j)) * Z_arc := fun j => by
      rw [hermExp, ← StarJoining.hermFunGen_reindex e]
      have hHj := (congrArg (Matrix.reindex e e) (hsgn_mat j)).trans
        (expRJoin_ham_reindex hd1 hd2 hn1 h2n (u j) true)
      simp only [↓reduceIte] at hHj
      rw [switchInd_cfgToFinset]
      have hZHT : (Z_arc * LoopExpansion.expRHamTwist m d hm (by omega) (if u j then 1 else 0) * Z_arc).IsHermitian := by
        rw [← hHj]; exact StarJoining.isHermitian_reindex e (hH_join j)
      have hHT : (LoopExpansion.expRHamTwist m d hm (by omega) (if u j then 1 else 0)).IsHermitian := by
        have hback : LoopExpansion.expRHamTwist m d hm (by omega) (if u j then 1 else 0) =
            Z_arc * (Z_arc * LoopExpansion.expRHamTwist m d hm (by omega) (if u j then 1 else 0) * Z_arc) * Z_arc := by
          simp only [Matrix.mul_assoc]; rw [hZ2, Matrix.mul_one, ← Matrix.mul_assoc, hZ2, Matrix.one_mul]
        rw [hback, Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, hZ_herm, hZHT.eq, ← Matrix.mul_assoc]
      have hcongr : ∀ {X Y : Matrix (ChainIdx (m + d)) (ChainIdx (m + d)) ℂ}
          (hX : X.IsHermitian) (hY : Y.IsHermitian), X = Y →
          hermFunGen hX (fun x => Real.exp (-τ * x)) = hermFunGen hY (fun x => Real.exp (-τ * x)) := by
        rintro X _ hX hY rfl; rfl
      rw [hcongr _ hZHT hHj]
      have hconj := WireTrotter.hermFunGen_conj_unitary hHT hZHT Z_arc
        (by rw [hZ_herm]; exact hZ2) (by rw [hZ_herm]; exact hZ2) (by rw [hZ_herm])
        (fun x => Real.exp (-τ * x))
      have hexpT : hermFunGen hHT (fun x => Real.exp (-τ * x)) =
          NormedSpace.exp (((-τ : ℝ) : ℂ) • LoopExpansion.expRHamTwist m d hm (by omega) (if u j then 1 else 0)) := by
        rw [Complex.ofReal_neg, ← hermExp_eq_matrix_exp hHT τ]; rfl
      rw [hexpT, hZ_herm] at hconj
      exact hconj.symm
    simp_rw [hterm]
    rw [← finProd_conj_local Z_arc Z_arc hZ2 hZ2, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      hZ2, Matrix.one_mul, finProd_eq_list_prod_local]
    rfl

private lemma chainCells_add_conns_isHermitian (k : ℕ) :
    (chainCellsHam k + (chainConnList k).sum).IsHermitian := by
  rw [chainCellsHam_add_conns]
  exact openChainHam_isHermitian k

set_option maxHeartbeats 800000 in
private lemma expR_Ls_tendsto (h_base : BaseTraceHyp) {m d n : ℕ}
    (hm : 0 < m) (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hn1 : 1 ≤ n) (h2n : 2 * n < m)
    {B τ ρ : ℝ} (hB_pos : 0 < B) (hτ_nn : 0 ≤ τ) (hnτ_eq : (n : ℝ) * τ = B)
    (u : Fin n → Bool) :
    let c : StarJoining.CenterKind := .block d hd1 hd2
    let k_w : ℕ := m - 2 * n
    let E_star : Bool → ℝ := fun u => (c.deg : ℝ) * (n : ℝ) * bulkEnergy h_base + StarJoining.starEnergyOffset h_base c u
    let A_star := shortStarPiece c n hn1
    Tendsto (fun s : ℕ =>
        ((ρ⁻¹ ^ m * 2 : ℝ) : ℂ) * ∑ h : Fin 2 → HistIdx (n * s),
          (((Real.exp (τ * ∑ j : Fin n, E_star (u j)) : ℝ) : ℂ) * multiPieceVec A_star 1 u s τ h) *
          (((StarJoining.oddProj (n * s) * (StarJoining.normTransferMat h_base (n * s) B) ^ k_w)
            (h 1) (h 0) : ℝ) : ℂ))
      atTop (nhds (F_R h_base m d hm hd1 hd2 ρ τ u)) := by
  intro c k_w E_star A_star
  let SIdx := StarJoining.StarIdx c (fun _ => n)
  have hn_pos : 0 < n := by omega
  have hkw : 0 < k_w := by dsimp [k_w]; omega
  have hX1 : A_star.U * (1 : Matrix SIdx SIdx ℂ).map (starRingEnd ℂ) * A_star.Uᴴ = 1 := by
    have h1 : (1 : Matrix SIdx SIdx ℂ).map (starRingEnd ℂ) = 1 := by
      ext i j; simp [Matrix.one_apply]
    rw [h1, Matrix.mul_one, A_star.hU1]
  let sgn0 : Fin 2 → Fin 4 → ℝ := fun _ _ => 1
  let sgn1 : Fin 2 → Fin 4 → ℝ := fun r a =>
    if r.val = 1 then TransferParity.axisHalfTurnLabelSign 2 a else 1
  have hlim0 := tendsto_multiSlice_contract_step hn_pos A_star (chainCellsHam_isHermitian k_w)
    (chainConnList k_w) (chainConnList_isHermitian k_w) (chainTwoTips k_w hkw)
    (chainTwoTips_isHermitian k_w hkw) sgn0 (fun _ => rfl) 1 1 u hτ_nn
  have hlim1 := tendsto_multiSlice_contract_step hn_pos A_star (chainCellsHam_isHermitian k_w)
    (chainConnList k_w) (chainConnList_isHermitian k_w) (chainTwoTips k_w hkw)
    (chainTwoTips_isHermitian k_w hkw) sgn1 (fun r => by fin_cases r <;> rfl) 1 1 u hτ_nn
  have hval0 := expR_joined_trace_eq hm hd1 hd2 hn1 h2n u τ false sgn0 (fun _ _ => by simp [sgn0]) (fun j => by
    refine Matrix.IsHermitian.add (kronSum_isHermitian (A_star.hH (u j)) (chainCells_add_conns_isHermitian k_w)) ?_
    rw [Matrix.IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_kronecker, (A_star.htip r β).eq, (chainTwoTips_isHermitian k_w hkw r β).eq])
  simp only [Bool.false_eq_true, ↓reduceIte] at hval0
  have hval1 := expR_joined_trace_eq hm hd1 hd2 hn1 h2n u τ true sgn1 (fun r a => by simp [sgn1]) (fun j => by
    refine Matrix.IsHermitian.add (kronSum_isHermitian (A_star.hH (u j)) (chainCells_add_conns_isHermitian k_w)) ?_
    rw [Matrix.IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_kronecker, (A_star.htip r β).eq, (chainTwoTips_isHermitian k_w hkw r β).eq])
  simp only [↓reduceIte] at hval1
  have hlim0' : Tendsto (fun s : ℕ => ∑ h : Fin 2 → HistIdx (n * s),
        (∏ r : Fin 2, ∏ ℓ : Fin (n * s), ((sgn0 r (h r ℓ) : ℝ) : ℂ)) *
          multiPieceVec A_star 1 u s τ h *
          (1 * rawStepProp (chainCellsHam_isHermitian k_w) (chainConnList k_w) (chainTwoTips k_w hkw)
            (n * s) ((n : ℝ) * τ) h).trace) atTop
      (nhds ((LoopExpansion.wordMatProd (fun j : Fin n =>
        NormedSpace.exp (((-τ : ℝ) : ℂ) •
          LoopExpansion.expRHam m d hm (by omega) (LoopExpansion.switchInd (cfgToFinset u) j)))).trace)) := by
    dsimp only at hlim0
    rw [← hval0]
    exact hlim0
  have hlim1' : Tendsto (fun s : ℕ => ∑ h : Fin 2 → HistIdx (n * s),
        (∏ r : Fin 2, ∏ ℓ : Fin (n * s), ((sgn1 r (h r ℓ) : ℝ) : ℂ)) *
          multiPieceVec A_star 1 u s τ h *
          (1 * rawStepProp (chainCellsHam_isHermitian k_w) (chainConnList k_w) (chainTwoTips k_w hkw)
            (n * s) ((n : ℝ) * τ) h).trace) atTop
      (nhds ((LoopExpansion.wordMatProd (fun j : Fin n =>
        NormedSpace.exp (((-τ : ℝ) : ℂ) •
          LoopExpansion.expRHamTwist m d hm (by omega) (LoopExpansion.switchInd (cfgToFinset u) j)))).trace)) := by
    dsimp only at hlim1
    rw [← hval1]
    exact hlim1
  have htr_re0 : (LoopExpansion.wordMatProd (fun j : Fin n =>
        NormedSpace.exp (((-τ : ℝ) : ℂ) •
          LoopExpansion.expRHam m d hm (by omega) (LoopExpansion.switchInd (cfgToFinset u) j)))).trace =
      ((LoopExpansion.expRZ m d hm (by omega) τ (cfgToFinset u) : ℝ) : ℂ) := by
    have him : ((LoopExpansion.wordMatProd (fun j : Fin n =>
        NormedSpace.exp (((-τ : ℝ) : ℂ) •
          LoopExpansion.expRHam m d hm (by omega) (LoopExpansion.switchInd (cfgToFinset u) j)))).trace).im = 0 := by
      have hreal : ∀ s : ℕ, (∑ h : Fin 2 → HistIdx (n * s),
          (∏ r : Fin 2, ∏ ℓ : Fin (n * s), ((sgn0 r (h r ℓ) : ℝ) : ℂ)) *
            multiPieceVec A_star 1 u s τ h *
            (1 * rawStepProp (chainCellsHam_isHermitian k_w) (chainConnList k_w) (chainTwoTips k_w hkw)
              (n * s) ((n : ℝ) * τ) h).trace).im = 0 := fun s => by
        rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun h _ => ?_
        have h1 : (∏ r : Fin 2, ∏ ℓ : Fin (n * s), ((sgn0 r (h r ℓ) : ℝ) : ℂ)) = 1 := by simp [sgn0]
        have h2 : (multiPieceVec A_star 1 u s τ h).im = 0 := by
          have hst := star_multiPieceVec A_star 1 u s τ h
          rw [hX1] at hst
          have him' : -(multiPieceVec A_star 1 u s τ h).im = (multiPieceVec A_star 1 u s τ h).im := by
            have hc := congrArg Complex.im hst
            simpa only [RCLike.star_def, Complex.conj_im, multiPieceVec] using hc
          linarith
        have h3 : ((1 * rawStepProp (chainCellsHam_isHermitian k_w) (chainConnList k_w) (chainTwoTips k_w hkw)
            (n * s) ((n : ℝ) * τ) h).trace).im = 0 := by
          rw [← transferMat_pow_eq_rawStepProp k_w hkw (n * s) (mul_nonneg (Nat.cast_nonneg n) hτ_nn) h,
            Complex.ofReal_im]
        rw [h1, one_mul, Complex.mul_im, h2, h3]; ring
      have hlim_im := (Complex.continuous_im.continuousAt.tendsto.comp hlim0').congr hreal
      exact tendsto_nhds_unique hlim_im tendsto_const_nhds
    exact Complex.ext rfl him
  have htr_re1 : (LoopExpansion.wordMatProd (fun j : Fin n =>
        NormedSpace.exp (((-τ : ℝ) : ℂ) •
          LoopExpansion.expRHamTwist m d hm (by omega) (LoopExpansion.switchInd (cfgToFinset u) j)))).trace =
      ((LoopExpansion.expRZTwist m d hm (by omega) τ (cfgToFinset u) : ℝ) : ℂ) := by
    have him : ((LoopExpansion.wordMatProd (fun j : Fin n =>
        NormedSpace.exp (((-τ : ℝ) : ℂ) •
          LoopExpansion.expRHamTwist m d hm (by omega) (LoopExpansion.switchInd (cfgToFinset u) j)))).trace).im = 0 := by
      have hreal : ∀ s : ℕ, (∑ h : Fin 2 → HistIdx (n * s),
          (∏ r : Fin 2, ∏ ℓ : Fin (n * s), ((sgn1 r (h r ℓ) : ℝ) : ℂ)) *
            multiPieceVec A_star 1 u s τ h *
            (1 * rawStepProp (chainCellsHam_isHermitian k_w) (chainConnList k_w) (chainTwoTips k_w hkw)
              (n * s) ((n : ℝ) * τ) h).trace).im = 0 := fun s => by
        rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun h _ => ?_
        have h1 : (∏ r : Fin 2, ∏ ℓ : Fin (n * s), ((sgn1 r (h r ℓ) : ℝ) : ℂ)).im = 0 := by
          simp_rw [← Complex.ofReal_prod]; rw [Complex.ofReal_im]
        have h2 : (multiPieceVec A_star 1 u s τ h).im = 0 := by
          have hst := star_multiPieceVec A_star 1 u s τ h
          rw [hX1] at hst
          have him' : -(multiPieceVec A_star 1 u s τ h).im = (multiPieceVec A_star 1 u s τ h).im := by
            have hc := congrArg Complex.im hst
            simpa only [RCLike.star_def, Complex.conj_im, multiPieceVec] using hc
          linarith
        have h3 : ((1 * rawStepProp (chainCellsHam_isHermitian k_w) (chainConnList k_w) (chainTwoTips k_w hkw)
            (n * s) ((n : ℝ) * τ) h).trace).im = 0 := by
          rw [← transferMat_pow_eq_rawStepProp k_w hkw (n * s) (mul_nonneg (Nat.cast_nonneg n) hτ_nn) h,
            Complex.ofReal_im]
        rw [Complex.mul_im, Complex.mul_im, h1, h2, h3]; ring
      have hlim_im := (Complex.continuous_im.continuousAt.tendsto.comp hlim1').congr hreal
      exact tendsto_nhds_unique hlim_im tendsto_const_nhds
    exact Complex.ext rfl him
  rw [htr_re0] at hlim0'
  rw [htr_re1] at hlim1'
  let sc : ℝ := ρ⁻¹ ^ m * Real.exp (τ * ∑ j : Fin n, E_ref_R h_base m d hd1 hd2 (u j))
  have hdiff_lim := (hlim0'.sub hlim1').const_mul ((sc : ℝ) : ℂ)
  have hlim_target : ((sc : ℝ) : ℂ) *
      (((LoopExpansion.expRZ m d hm (by omega) τ (cfgToFinset u) : ℝ) : ℂ) -
       ((LoopExpansion.expRZTwist m d hm (by omega) τ (cfgToFinset u) : ℝ) : ℂ)) =
      F_R h_base m d hm hd1 hd2 ρ τ u := by
    unfold F_R LoopExpansion.expRW; dsimp only [sc]; push_cast; ring
  rw [hlim_target] at hdiff_lim
  refine hdiff_lim.congr fun s => ?_
  have hexp_match : Real.exp (τ * ∑ j : Fin n, E_star (u j)) *
      Real.exp (B * (k_w : ℝ) * bulkEnergy h_base) =
      Real.exp (τ * ∑ j : Fin n, E_ref_R h_base m d hd1 hd2 (u j)) := by
    rw [← Real.exp_add]; congr 1
    have hdeg : (c.deg : ℝ) = 2 := rfl
    have hkw_cast : (k_w : ℝ) = (m : ℝ) - 2 * (n : ℝ) := by
      dsimp [k_w]; rw [Nat.cast_sub (by omega : 2 * n ≤ m)]; push_cast; ring
    dsimp only [E_star, E_ref_R]
    rw [hdeg, hkw_cast]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hnτ_eq]; ring
  have hodd_entry : ∀ h : Fin 2 → HistIdx (n * s),
      2 * ((StarJoining.oddProj (n * s) * (StarJoining.normTransferMat h_base (n * s) B) ^ k_w) (h 1) (h 0)) =
      Real.exp (B * (k_w : ℝ) * bulkEnergy h_base) *
        (((transferMat (n * s) B) ^ k_w) (h 1) (h 0) -
          StarJoining.paritySign (n * s) (h 1) * ((transferMat (n * s) B) ^ k_w) (h 1) (h 0)) := fun h => by
    have hnorm_pow : (StarJoining.normTransferMat h_base (n * s) B) ^ k_w =
        Real.exp (B * (k_w : ℝ) * bulkEnergy h_base) • (transferMat (n * s) B) ^ k_w := by
      change (Real.exp (B * bulkEnergy h_base) • transferMat (n * s) B) ^ k_w = _
      rw [smul_pow, ← Real.exp_nat_mul]; congr 2; ring
    rw [hnorm_pow, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    unfold StarJoining.oddProj StarJoining.parityOp
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul, smul_eq_mul]
    ring
  have hsgn1_eq : ∀ h : Fin 2 → HistIdx (n * s),
      (∏ r : Fin 2, ∏ ℓ : Fin (n * s), ((sgn1 r (h r ℓ) : ℝ) : ℂ)) =
        ((StarJoining.paritySign (n * s) (h 1) : ℝ) : ℂ) := fun h => by
    rw [Fin.prod_univ_two]
    have h0 : (∏ ℓ : Fin (n * s), ((sgn1 0 (h 0 ℓ) : ℝ) : ℂ)) = 1 := by simp [sgn1]
    rw [h0, one_mul, ← Complex.ofReal_prod]
    congr 1
    rw [← histHalfTurnSign_two_eq_paritySign, TransferParity.histHalfTurnSign_eq_prod]
    rfl
  dsimp only [sc]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have h0_s : (∏ r : Fin 2, ∏ ℓ : Fin (n * s), ((sgn0 r (h r ℓ) : ℝ) : ℂ)) = 1 := by simp [sgn0]
  rw [h0_s, one_mul, hsgn1_eq, hnτ_eq,
    ← transferMat_pow_eq_rawStepProp k_w hkw (n * s) hB_pos.le h]
  have h2m : ((ρ⁻¹ ^ m * 2 : ℝ) : ℂ) *
      (((Real.exp (τ * ∑ j : Fin n, E_star (u j)) : ℝ) : ℂ) * multiPieceVec A_star 1 u s τ h *
        (((StarJoining.oddProj (n * s) * (StarJoining.normTransferMat h_base (n * s) B) ^ k_w) (h 1) (h 0) : ℝ) : ℂ)) =
      ((ρ⁻¹ ^ m : ℝ) : ℂ) * ((Real.exp (τ * ∑ j : Fin n, E_star (u j)) : ℝ) : ℂ) *
        multiPieceVec A_star 1 u s τ h *
        (((2 * ((StarJoining.oddProj (n * s) * (StarJoining.normTransferMat h_base (n * s) B) ^ k_w) (h 1) (h 0)) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [h2m, hodd_entry h, ← hexp_match]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub]
  ring

private lemma expR_Ls_bound (h_base : BaseTraceHyp) {m n k_w : ℕ}
    (hn_pos : 0 < n) (h2kw : 0 < 2 * k_w) {B ρ eps_w : ℝ}
    (hB_pos : 0 < B) (hρ_pos : 0 < ρ) (heps_w_pos : 0 < eps_w) :
    let M_L : ℝ := 2 * ρ⁻¹ ^ m * Real.sqrt (TransferParity.wM h_base B (2 * k_w) h2kw + eps_w)
    ∀ᶠ s in atTop, ∀ v : (Fin 2 → HistIdx (n * s)) → ℂ,
      ‖((ρ⁻¹ ^ m * 2 : ℝ) : ℂ) * ∑ h : Fin 2 → HistIdx (n * s),
          v h * (((StarJoining.oddProj (n * s) * (StarJoining.normTransferMat h_base (n * s) B) ^ k_w)
            (h 1) (h 0) : ℝ) : ℂ)‖ ≤ M_L * Real.sqrt (normSqG v) := by
  intro M_L
  have hns_top : Tendsto (fun s : ℕ => n * s) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N => ⟨N, fun s hs => by nlinarith⟩
  have hlim_tr := (tendsto_oddProj_normTransferMat_pow_trace h_base (2 * k_w) h2kw hB_pos.le).comp hns_top
  have hev := hlim_tr.eventually (gt_mem_nhds (lt_add_of_pos_right _ heps_w_pos))
  refine hev.mono fun s hs v => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ρ⁻¹ ^ m * 2)]
  have hcs := cauchy_schwarz_complex_real_weights v
    (fun h : Fin 2 → HistIdx (n * s) =>
      (StarJoining.oddProj (n * s) * (StarJoining.normTransferMat h_base (n * s) B) ^ k_w) (h 1) (h 0))
  have hsum_sq : ∑ h : Fin 2 → HistIdx (n * s),
      ((StarJoining.oddProj (n * s) * (StarJoining.normTransferMat h_base (n * s) B) ^ k_w) (h 1) (h 0)) ^ 2 =
      (StarJoining.oddProj (n * s) * (StarJoining.normTransferMat h_base (n * s) B) ^ (2 * k_w)).trace := by
    let e2 : (Fin 2 → HistIdx (n * s)) ≃ HistIdx (n * s) × HistIdx (n * s) :=
      { toFun := fun h => (h 1, h 0)
        invFun := fun p => ![p.2, p.1]
        left_inv := fun h => funext fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← e2.symm.sum_comp, Fintype.sum_prod_type]
    simpa only [e2, Equiv.coe_fn_symm_mk, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] using
      sum_sq_oddProj_mul_pow (StarJoining.normTransferMat h_base (n * s) B)
        (StarJoining.normTransferMat_isSymm h_base (n * s) B)
  rw [hsum_sq] at hcs
  have hsq_le : Real.sqrt ((StarJoining.oddProj (n * s) *
      (StarJoining.normTransferMat h_base (n * s) B) ^ (2 * k_w)).trace) ≤
      Real.sqrt (TransferParity.wM h_base B (2 * k_w) h2kw + eps_w) :=
    Real.sqrt_le_sqrt hs.le
  calc ρ⁻¹ ^ m * 2 * ‖∑ h : Fin 2 → HistIdx (n * s),
          v h * (((StarJoining.oddProj (n * s) * (StarJoining.normTransferMat h_base (n * s) B) ^ k_w)
            (h 1) (h 0) : ℝ) : ℂ)‖
      ≤ ρ⁻¹ ^ m * 2 * (Real.sqrt (normSqG v) *
          Real.sqrt ((StarJoining.oddProj (n * s) *
            (StarJoining.normTransferMat h_base (n * s) B) ^ (2 * k_w)).trace)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ ρ⁻¹ ^ m * 2 * (Real.sqrt (normSqG v) *
          Real.sqrt (TransferParity.wM h_base B (2 * k_w) h2kw + eps_w)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le (Real.sqrt_nonneg _)) (by positivity)
    _ = M_L * Real.sqrt (normSqG v) := by dsimp only [M_L]; ring

private lemma exp_ML_bound {w ρ r_minus C_odd : ℝ} {L m n k_w : ℕ}
    (hrm : 0 < r_minus) (hρ_lo : r_minus ≤ ρ) (hCodd : 0 < C_odd)
    (hn1 : 1 ≤ n) (hL_lt : L < (n + 1) * (n + 1)) (hm_eq : m = k_w + 2 * n)
    (hw_ub : Real.sqrt w ≤ ρ ^ k_w * Real.exp (C_odd * Real.sqrt (L : ℝ)))
    {c_pref c_exp : ℝ} (hc_pref : 0 ≤ c_pref) (hc_le : c_pref * Real.sqrt 2 ≤ Real.exp (c_exp * (n : ℝ))) :
    c_pref * ρ⁻¹ ^ m * Real.sqrt (w + ρ ^ (2 * k_w) * Real.exp (2 * C_odd * Real.sqrt (L : ℝ))) ≤
      Real.exp ((2 * (-Real.log r_minus) + 2 * C_odd + c_exp) * (n : ℝ)) := by
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hrm hρ_lo
  set eps_w : ℝ := ρ ^ (2 * k_w) * Real.exp (2 * C_odd * Real.sqrt (L : ℝ))
  have heps_w_pos : 0 < eps_w := by dsimp only [eps_w]; positivity
  have hw_le_eps : w ≤ eps_w := by
    have hsq1 : (Real.sqrt w) ^ 2 ≤ (ρ ^ k_w * Real.exp (C_odd * Real.sqrt (L : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hw_ub 2
    have hsq2 : (ρ ^ k_w * Real.exp (C_odd * Real.sqrt (L : ℝ))) ^ 2 = eps_w := by
      dsimp only [eps_w]; rw [mul_pow, ← pow_mul, mul_comm k_w 2, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hsq2] at hsq1
    by_cases hnn : 0 ≤ w
    · rwa [Real.sq_sqrt hnn] at hsq1
    · linarith only [hnn, heps_w_pos]
  have hsqrt_le : Real.sqrt (w + eps_w) ≤ Real.sqrt 2 * (ρ ^ k_w * Real.exp (C_odd * Real.sqrt (L : ℝ))) := by
    have h1 : w + eps_w ≤ 2 * eps_w := by linarith only [hw_le_eps]
    calc Real.sqrt (w + eps_w)
        ≤ Real.sqrt (2 * eps_w) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 2 * Real.sqrt eps_w := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * (ρ ^ k_w * Real.exp (C_odd * Real.sqrt (L : ℝ))) := by
          congr 1; dsimp only [eps_w]
          rw [Real.sqrt_mul (pow_nonneg hρ_pos.le _)]
          have h1' : ρ ^ (2 * k_w) = (ρ ^ k_w) ^ 2 := by rw [← pow_mul, mul_comm]
          have h2' : Real.exp (2 * C_odd * Real.sqrt (L : ℝ)) = (Real.exp (C_odd * Real.sqrt (L : ℝ))) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [h1', h2', Real.sqrt_sq (pow_nonneg hρ_pos.le _), Real.sqrt_sq (Real.exp_pos _).le]
  have hρ_cancel : ρ⁻¹ ^ m * ρ ^ k_w = ρ⁻¹ ^ (2 * n) := by
    rw [hm_eq, pow_add, mul_comm (ρ⁻¹ ^ k_w), mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ_pos.ne', one_pow, mul_one]
  have hρ_inv_le : ρ⁻¹ ^ (2 * n) ≤ Real.exp ((2 * (-Real.log r_minus)) * (n : ℝ)) := by
    have h1 : ρ⁻¹ ≤ r_minus⁻¹ := inv_anti₀ hrm hρ_lo
    calc ρ⁻¹ ^ (2 * n) ≤ r_minus⁻¹ ^ (2 * n) := pow_le_pow_left₀ (by positivity) h1 _
      _ = (Real.exp (-Real.log r_minus)) ^ (2 * n) := by rw [Real.exp_neg, Real.exp_log hrm]
      _ = Real.exp ((2 * (-Real.log r_minus)) * (n : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hsqrtL_le : Real.sqrt (L : ℝ) ≤ 2 * (n : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : (L : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hL_lt.le
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      push_cast; linarith only [hn1r]
    have h3 : ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (2 * (n : ℝ)) * (2 * (n : ℝ)) :=
      mul_le_mul h2 h2 (by positivity) (by positivity)
    nlinarith only [h1, h3]
  calc c_pref * ρ⁻¹ ^ m * Real.sqrt (w + eps_w)
      ≤ c_pref * ρ⁻¹ ^ m * (Real.sqrt 2 * (ρ ^ k_w * Real.exp (C_odd * Real.sqrt (L : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ = (c_pref * Real.sqrt 2) * (ρ⁻¹ ^ m * ρ ^ k_w) * Real.exp (C_odd * Real.sqrt (L : ℝ)) := by ring
    _ = (c_pref * Real.sqrt 2) * ρ⁻¹ ^ (2 * n) * Real.exp (C_odd * Real.sqrt (L : ℝ)) := by rw [hρ_cancel]
    _ ≤ Real.exp (c_exp * (n : ℝ)) * Real.exp ((2 * (-Real.log r_minus)) * (n : ℝ)) *
          Real.exp (C_odd * (2 * (n : ℝ))) :=
        mul_le_mul (mul_le_mul hc_le hρ_inv_le (by positivity) (Real.exp_pos _).le)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsqrtL_le hCodd.le))
          (Real.exp_pos _).le (by positivity)
    _ = Real.exp ((2 * (-Real.log r_minus) + 2 * C_odd + c_exp) * (n : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- **`lem:move` for Experiment `R` (Section 5.3, Lemma `lem:move`)**:
    Given `C_B ≥ 2` and the odd-rate constants `r_minus, r_plus, C_odd`, produces uniform constants
    `c_R, C_LR, C_αR, b₀_R, K_hiR > 0` and threshold `L_R ≥ 16` such that for every `L ≥ L_R`,
    `m ∈ [L, 2L]`, `d ∈ {1, 2}`, `n = Nat.sqrt L`, `τ = (C_B * L) / n`:
    1. `‖F_R(u)‖ ≤ exp(K_hiR * n)` for all `u : Fin n → Bool`, and
    2. if `exp(-K * n) ≤ ‖F_R(u_star)‖`, then for ANY `u₀ : Fin n → Bool` there exists `T : Finset (Fin n)`
       with `T.card ≤ moveFlipMax c_R C_LR C_αR b₀_R K` and
       `exp(-moveFlipRate b₀_R K * n) ≤ ‖F_R(flipCfg u₀ T)‖`! -/
theorem lem_move_R (h_base : BaseTraceHyp) {C_B r_minus r_plus C_odd : ℝ}
    (hCB : 2 ≤ C_B) (hrm : 0 < r_minus) (hrmp : r_minus < r_plus) (hrp1 : r_plus < 1)
    (hCodd : 0 < C_odd) :
    ∃ (c_R C_LR C_αR b₀_R K_hiR : ℝ) (L_R : ℕ) (hLR : 16 ≤ L_R),
      0 < c_R ∧ 0 < C_LR ∧ 0 < C_αR ∧ 0 < b₀_R ∧ 0 < K_hiR ∧
      ∀ (L : ℕ) (hL : L_R ≤ L),
        let B : ℝ := C_B * (L : ℝ)
        let n : ℕ := Nat.sqrt L
        let τ : ℝ := B / (n : ℝ)
        ∀ (m d : ℕ) (hm : 0 < m) (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
          (hm_lo : L ≤ m) (_hm_hi : m ≤ 2 * L),
          ∀ {ρ : ℝ}, r_minus ≤ ρ → ρ ≤ r_plus →
            (have h2kw : 0 < 2 * (m - 2 * n) := by
              have hsq : n * n ≤ L := Nat.sqrt_le L
              have hL16 : 16 ≤ L := le_trans hLR hL
              have hn4 : 4 ≤ n := Nat.le_sqrt.mpr (by omega)
              have h2n : 2 * n < m := by nlinarith
              omega
            Real.sqrt (TransferParity.wM h_base B (2 * (m - 2 * n)) h2kw) ≤
              ρ ^ (m - 2 * n) * Real.exp (C_odd * Real.sqrt (L : ℝ))) →
            (∀ u : Fin n → Bool,
              ‖F_R h_base m d hm hd1 hd2 ρ τ u‖ ≤ Real.exp (K_hiR * (n : ℝ))) ∧
            (∀ (K : ℝ) (u₀ u_star : Fin n → Bool),
              Real.exp (-K * (n : ℝ)) ≤ ‖F_R h_base m d hm hd1 hd2 ρ τ u_star‖ →
              ∃ T : Finset (Fin n),
                T.card ≤ TransferParity.moveFlipMax c_R C_LR C_αR b₀_R K ∧
                Real.exp (-TransferParity.moveFlipRate b₀_R K * (n : ℝ)) ≤
                  ‖F_R h_base m d hm hd1 hd2 ρ τ (TransferParity.flipCfg u₀ T)‖) := by
  obtain ⟨c_blk, β_star, n_blk, hn_blk12, hc_blk, hβ_star, hblk⟩ :=
    doubled_star_block_approx h_base (c_τ := C_B) (C_τ := 4 * C_B) (by linarith) (by linarith)
  have hlog_rm_neg : Real.log r_minus < 0 := Real.log_neg hrm (lt_trans hrmp hrp1)
  let C_LR : ℝ := 2 * (-Real.log r_minus) + 2 * C_odd + 2
  let C_αR : ℝ := 8 * Real.log 12
  let K_hiR : ℝ := C_LR + C_αR / 2 + 1
  have hC_LR_pos : 0 < C_LR := by dsimp only [C_LR]; linarith
  have hlog12_pos : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have hC_αR_pos : 0 < C_αR := by dsimp only [C_αR]; positivity
  have hK_hiR_pos : 0 < K_hiR := by dsimp only [K_hiR]; linarith
  let L_R : ℕ := max 16 (n_blk * n_blk)
  refine ⟨c_blk, C_LR, C_αR, β_star, K_hiR, L_R, le_max_left _ _,
    hc_blk, hC_LR_pos, hC_αR_pos, hβ_star, hK_hiR_pos, ?_⟩
  intro L hL B n τ m d hm hd1 hd2 hm_lo hm_hi ρ hρ_lo hρ_hi hwM_ub
  have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hL
  have hn_ge_blk : n_blk ≤ n := Nat.le_sqrt.mpr (le_trans (le_max_right _ _) hL)
  have hn12 : 12 ≤ n := le_trans hn_blk12 hn_ge_blk
  have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hsq_le : n * n ≤ L := Nat.sqrt_le L
  have hL_lt : L < (n + 1) * (n + 1) := Nat.lt_succ_sqrt L
  have h2n_lt_m : 2 * n < m := by nlinarith only [hsq_le, hn12, hm_lo]
  let k_w : ℕ := m - 2 * n
  have hkw : 0 < k_w := by dsimp [k_w]; omega
  have h2kw : 0 < 2 * k_w := by omega
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hτ_nn : 0 ≤ τ := by dsimp only [τ]; positivity
  have hnτ_eq : (n : ℝ) * τ = B := by
    dsimp only [τ]; have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    field_simp [hn_ne]
  have hτ_lo : C_B * (n : ℝ) ≤ τ := by
    dsimp only [τ, B]
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn_pos)]
    have h1 : (n : ℝ) * (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast hsq_le
    nlinarith only [h1, hCB]
  have hτ_hi : τ ≤ (4 * C_B) * (n : ℝ) := by
    dsimp only [τ, B]
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
    have h1 : (L : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hL_lt.le
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      push_cast; linarith only [hn1r]
    have hL4 : (L : ℝ) ≤ 4 * (n : ℝ) * (n : ℝ) := by
      have hsq' : ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (2 * (n : ℝ)) * (2 * (n : ℝ)) :=
        mul_le_mul h2 h2 (by positivity) (by positivity)
      linarith only [h1, hsq']
    have hm1 := mul_le_mul_of_nonneg_left hL4 (by linarith only [hCB] : 0 ≤ C_B)
    linarith only [hm1]
  -- Apply `doubled_star_block_approx` to `c := .block d hd1 hd2`:
  let c : StarJoining.CenterKind := .block d hd1 hd2
  let SIdx := StarJoining.StarIdx c (fun _ => n)
  obtain ⟨D, R, b, hb_diag, hb_symm, hb_ge, _, _, _, hD_ov, hR_norm, hK_eq⟩ :=
    hblk c n hn_ge_blk hτ_lo hτ_hi
  let E_star : Bool → ℝ := fun u =>
    (c.deg : ℝ) * (n : ℝ) * bulkEnergy h_base + StarJoining.starEnergyOffset h_base c u
  let A_star := shortStarPiece c n hn1
  let ι_R : ℕ → Type := fun s => Fin 2 → HistIdx (n * s)
  let Γs : ∀ s : ℕ, (Fin n → Bool) → (ι_R s → ℂ) := fun s u h =>
    ((Real.exp (τ * ∑ j : Fin n, E_star (u j)) : ℝ) : ℂ) *
      multiPieceVec A_star 1 u s τ h
  let Ls : ∀ s : ℕ, (ι_R s → ℂ) →ₗ[ℂ] ℂ := fun s =>
    { toFun := fun v => ((ρ⁻¹ ^ m * 2 : ℝ) : ℂ) *
        ∑ h : Fin 2 → HistIdx (n * s),
          v h * (((StarJoining.oddProj (n * s) * (StarJoining.normTransferMat h_base (n * s) B) ^ k_w)
            (h 1) (h 0) : ℝ) : ℂ)
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun a v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]; ring }
  have hX1 : A_star.U * (1 : Matrix SIdx SIdx ℂ).map (starRingEnd ℂ) * A_star.Uᴴ = 1 := by
    have h1 : (1 : Matrix SIdx SIdx ℂ).map (starRingEnd ℂ) = 1 := by
      ext i j; simp [Matrix.one_apply]
    rw [h1, Matrix.mul_one, A_star.hU1]
  -- Step 1: Gram matrix limit (using `U = 1`!):
  have hgram_lim : ∀ u v : Fin n → Bool,
      Tendsto (fun s => star (Γs s u) ⬝ᵥ Γs s v) atTop
        (nhds (((1 : Matrix (SIdx × SIdx) (SIdx × SIdx) ℂ) *
          finProd (fun j : Fin n => D (u j) (v j) * (D (u j) (v j))ᴴ + R (u j) (v j))).trace)) := fun u v => by
    have hbase := tendsto_multiPieceVec_inner A_star 1 u v hτ_nn
    dsimp only at hbase
    rw [hX1, Matrix.one_kronecker_one] at hbase
    let sc : ℝ := Real.exp (τ * ∑ j : Fin n, (E_star (u j) + E_star (v j)))
    have hmul := hbase.const_mul ((sc : ℝ) : ℂ)
    have hlim_eq : ((sc : ℝ) : ℂ) *
        ((1 : Matrix (SIdx × SIdx) (SIdx × SIdx) ℂ) *
          finProd (fun j : Fin n => hermExp (doubledHam2_isHermitian A_star (u j) (v j)) τ)).trace =
        ((1 : Matrix (SIdx × SIdx) (SIdx × SIdx) ℂ) *
          finProd (fun j : Fin n => D (u j) (v j) * (D (u j) (v j))ᴴ + R (u j) (v j))).trace := by
      have hprod_sc : (∏ j : Fin n, ((Real.exp (τ * (E_star (u j) + E_star (v j))) : ℝ) : ℂ)) = ((sc : ℝ) : ℂ) := by
        rw [← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum]
      simp_rw [← hK_eq]
      rw [finProd_smul_local, hprod_sc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [hlim_eq] at hmul
    refine hmul.congr fun s => ?_
    dsimp only [Γs, dotProduct, Pi.star_apply, sc]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hexp : Real.exp (τ * ∑ j : Fin n, E_star (u j)) * Real.exp (τ * ∑ j : Fin n, E_star (v j)) =
        Real.exp (τ * ∑ j : Fin n, (E_star (u j) + E_star (v j))) := by
      rw [← Real.exp_add, ← mul_add, ← Finset.sum_add_distrib]
    have hst : star (((Real.exp (τ * ∑ j : Fin n, E_star (u j)) : ℝ) : ℂ) * multiPieceVec A_star 1 u s τ h) =
        ((Real.exp (τ * ∑ j : Fin n, E_star (u j)) : ℝ) : ℂ) * star (multiPieceVec A_star 1 u s τ h) := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [hst, ← hexp]; push_cast; ring
  -- Step 2: Signal limit `Ls s (Γs s u) → F_R u`:
  have hF_lim : ∀ u : Fin n → Bool,
      Tendsto (fun s => Ls s (Γs s u)) atTop (nhds (F_R h_base m d hm hd1 hd2 ρ τ u)) := fun u =>
    expR_Ls_tendsto h_base hm hd1 hd2 hn1 h2n_lt_m hB_pos hτ_nn hnτ_eq u
  -- Step 3: Eventual operator-norm bound `‖Ls s v‖ ≤ M_L * √(normSqG v)` with `M_L ≤ exp(C_LR * n)`:
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hrm hρ_lo
  let eps_w : ℝ := ρ ^ (2 * k_w) * Real.exp (2 * C_odd * Real.sqrt (L : ℝ))
  have heps_w_pos : 0 < eps_w := mul_pos (pow_pos hρ_pos _) (Real.exp_pos _)
  let M_L : ℝ := 2 * ρ⁻¹ ^ m * Real.sqrt (TransferParity.wM h_base B (2 * k_w) h2kw + eps_w)
  have hM_L_nn : 0 ≤ M_L :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr hρ_pos.le) m)) (Real.sqrt_nonneg _)
  have h2s2_le : 2 * Real.sqrt 2 ≤ Real.exp (2 * (n : ℝ)) := by
    have h1 : 2 * Real.sqrt 2 ≤ 4 := by
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith only [hsq2]
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have hsq := pow_le_pow_left₀ (by norm_num) he1 2
      rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; exact hsq
    have h3 : Real.exp 2 ≤ Real.exp (2 * (n : ℝ)) := by
      have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      exact Real.exp_le_exp.mpr (by linarith only [hn1r])
    linarith only [h1, h2, h3]
  have hM_L_le : M_L ≤ Real.exp (C_LR * (n : ℝ)) :=
    exp_ML_bound hrm hρ_lo hCodd hn1 hL_lt (by omega) hwM_ub (by norm_num) h2s2_le
  have hLs_bound : ∀ᶠ s in atTop, ∀ v : ι_R s → ℂ, ‖Ls s v‖ ≤ M_L * Real.sqrt (normSqG v) :=
    expR_Ls_bound h_base hn_pos h2kw hB_pos hρ_pos heps_w_pos
  -- Step 4: Dimension bound `Fintype.card α ≤ exp(C_αR * n)` & apply `abstract_lem_move_flip_of_tendsto`:
  have hcard_le : (Fintype.card (StarJoining.StarIdx c (fun _ => n) × StarJoining.StarIdx c (fun _ => n)) : ℝ) ≤
      Real.exp (C_αR * (n : ℝ)) := by
    have hcard_cell : Fintype.card CellIdx = 12 := by simp [CellIdx]
    have hcard_star : Fintype.card (StarJoining.StarIdx c (fun _ => n)) = 12 ^ (n + d + n) := by
      rw [Fintype.card_congr (StarJoining.blockStarChainEquiv hd1 hd2 (fun _ => n))]
      simp [ChainIdx, hcard_cell]
    have hcard_prod : Fintype.card (StarJoining.StarIdx c (fun _ => n) × StarJoining.StarIdx c (fun _ => n)) ≤
        12 ^ (8 * n) := by
      rw [Fintype.card_prod, hcard_star, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (Fintype.card (StarJoining.StarIdx c (fun _ => n) × StarJoining.StarIdx c (fun _ => n)) : ℝ)
        ≤ ((12 ^ (8 * n) : ℕ) : ℝ) := by exact_mod_cast hcard_prod
      _ = (12 : ℝ) ^ (8 * n) := by push_cast; rfl
      _ = (Real.exp (Real.log 12)) ^ (8 * n) := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp (C_αR * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; dsimp only [C_αR]; push_cast; ring
  have : Nonempty (Fin c.groundDim × Fin c.groundDim) :=
    ⟨(⟨0, by dsimp [c, StarJoining.CenterKind.groundDim]; omega⟩,
      ⟨0, by dsimp [c, StarJoining.CenterKind.groundDim]; omega⟩)⟩
  obtain ⟨hub, hflip⟩ := abstract_lem_move_flip_of_tendsto (n := n) hn_pos
    (U := (1 : Matrix (SIdx × SIdx) (SIdx × SIdx) ℂ))
    (b := b) (b₀ := β_star) (δ := Real.exp (-c_blk * (n : ℝ))) (M_L := M_L)
    (c := c_blk) (C_L := C_LR) (C_α := C_αR) (D := D) (R := R)
    (F := F_R h_base m d hm hd1 hd2 ρ τ) (Γs := Γs) Ls
    hb_diag hb_symm hβ_star hb_ge
    (by simp) (fun _ _ => by simp) (fun _ _ => by simp)
    hD_ov hR_norm hgram_lim hF_lim hM_L_nn hLs_bound
  refine ⟨fun u => ?_, fun K u₀ u_star hstar => hflip hc_blk le_rfl hM_L_le hcard_le K u₀ u_star hstar⟩
  -- Upper bound `M_L * √(|α| * (1 + δ)^n) ≤ exp(K_hiR * n)`:
  have h1d : (1 + Real.exp (-c_blk * (n : ℝ))) ^ n ≤ Real.exp (2 * (n : ℝ)) := by
    have hle2 : 1 + Real.exp (-c_blk * (n : ℝ)) ≤ 2 := by
      have hexp1 : Real.exp (-c_blk * (n : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc_blk]) (Nat.cast_nonneg n))
      linarith only [hexp1]
    calc (1 + Real.exp (-c_blk * (n : ℝ))) ^ n
        ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hle2 n
      _ ≤ (Real.exp 2) ^ n := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (2 : ℝ)]) n
      _ = Real.exp (2 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hsqrt_prod : Real.sqrt ((Fintype.card (StarJoining.StarIdx c (fun _ => n) ×
        StarJoining.StarIdx c (fun _ => n)) : ℝ) * (1 + Real.exp (-c_blk * (n : ℝ))) ^ n) ≤
      Real.exp ((C_αR / 2 + 1) * (n : ℝ)) := by
    calc Real.sqrt ((Fintype.card (StarJoining.StarIdx c (fun _ => n) ×
            StarJoining.StarIdx c (fun _ => n)) : ℝ) * (1 + Real.exp (-c_blk * (n : ℝ))) ^ n)
        ≤ Real.sqrt (Real.exp (C_αR * (n : ℝ)) * Real.exp (2 * (n : ℝ))) :=
          Real.sqrt_le_sqrt (mul_le_mul hcard_le h1d (by positivity) (Real.exp_pos _).le)
      _ = Real.sqrt ((Real.exp ((C_αR / 2 + 1) * (n : ℝ))) ^ 2) := by
          congr 1; rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ = Real.exp ((C_αR / 2 + 1) * (n : ℝ)) := Real.sqrt_sq (Real.exp_pos _).le
  calc ‖F_R h_base m d hm hd1 hd2 ρ τ u‖
      ≤ M_L * Real.sqrt ((Fintype.card (StarJoining.StarIdx c (fun _ => n) ×
          StarJoining.StarIdx c (fun _ => n)) : ℝ) * (1 + Real.exp (-c_blk * (n : ℝ))) ^ n) := hub u
    _ ≤ Real.exp (C_LR * (n : ℝ)) * Real.exp ((C_αR / 2 + 1) * (n : ℝ)) :=
        mul_le_mul hM_L_le hsqrt_prod (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (K_hiR * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; dsimp only [K_hiR]; ring

/-! ### Part 4D: `lem:move` for Experiment `P` -/

private lemma opNormBoundGen_kronecker_left {α₁ β₁ γ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype γ] [DecidableEq α₁] [DecidableEq β₁] [DecidableEq γ]
    {A : Matrix α₁ β₁ ℂ} {c : ℝ} (hA : opNormBoundGen A c) :
    opNormBoundGen (A ⊗ₖ (1 : Matrix γ γ ℂ)) c := by
  refine ⟨hA.1, fun v => ?_⟩
  have hmv : ∀ (a : α₁) (g : γ), ((A ⊗ₖ (1 : Matrix γ γ ℂ)) *ᵥ v) (a, g) =
      (A *ᵥ (fun b => v (b, g))) a := fun a g => by
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single g]
    · simp
    · intro g' _ hg'; simp [hg'.symm]
    · intro hg; exact absurd (Finset.mem_univ g) hg
  have hlhs : normSqG ((A ⊗ₖ (1 : Matrix γ γ ℂ)) *ᵥ v) =
      ∑ g : γ, normSqG (A *ᵥ (fun b => v (b, g))) := by
    unfold normSqG
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hmv a g]
  have hrhs : normSqG v = ∑ g : γ, normSqG (fun b => v (b, g)) := by
    unfold normSqG; exact Fintype.sum_prod_type_right _
  rw [hlhs, hrhs, Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ => hA.2 (fun b => v (b, g))

private lemma opNormBoundGen_kronecker_right {γ α₂ β₂ : Type*}
    [Fintype γ] [Fintype α₂] [Fintype β₂] [DecidableEq γ] [DecidableEq α₂] [DecidableEq β₂]
    {B : Matrix α₂ β₂ ℂ} {c : ℝ} (hB : opNormBoundGen B c) :
    opNormBoundGen ((1 : Matrix γ γ ℂ) ⊗ₖ B) c := by
  refine ⟨hB.1, fun v => ?_⟩
  have hmv : ∀ (g : γ) (a : α₂), (((1 : Matrix γ γ ℂ) ⊗ₖ B) *ᵥ v) (g, a) =
      (B *ᵥ (fun b => v (g, b))) a := fun g a => by
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single g]
    · simp
    · intro g' _ hg'; exact Finset.sum_eq_zero fun b _ => by simp [hg'.symm]
    · intro hg; exact absurd (Finset.mem_univ g) hg
  have hlhs : normSqG (((1 : Matrix γ γ ℂ) ⊗ₖ B) *ᵥ v) =
      ∑ g : γ, normSqG (B *ᵥ (fun b => v (g, b))) := by
    unfold normSqG
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hmv g a]
  have hrhs : normSqG v = ∑ g : γ, normSqG (fun b => v (g, b)) := by
    unfold normSqG; exact Fintype.sum_prod_type _
  rw [hlhs, hrhs, Finset.mul_sum]
  exact Finset.sum_le_sum fun g _ => hB.2 (fun b => v (g, b))

private lemma opNormBoundGen_kronecker {α₁ α₂ β₁ β₂ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq α₂] [DecidableEq β₁] [DecidableEq β₂]
    {A : Matrix α₁ β₁ ℂ} {B : Matrix α₂ β₂ ℂ} {c₁ c₂ : ℝ}
    (hA : opNormBoundGen A c₁) (hB : opNormBoundGen B c₂) :
    opNormBoundGen (A ⊗ₖ B) (c₁ * c₂) := by
  have hfac : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix α₂ α₂ ℂ)) * ((1 : Matrix β₁ β₁ ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hfac]
  exact opNormBoundGen_mul (opNormBoundGen_kronecker_left hA) (opNormBoundGen_kronecker_right hB)

private lemma opNormBoundGen_isometry_proj {α γ : Type*} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] {D : Matrix α γ ℂ} (hD : Dᴴ * D = 1) :
    opNormBoundGen (D * Dᴴ) 1 := by
  refine ⟨zero_le_one, fun v => ?_⟩
  let P : Matrix α α ℂ := D * Dᴴ
  have hPh : Pᴴ = P := by dsimp only [P]; rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hP2 : P * P = P := by
    dsimp only [P]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ D Dᴴ, hD, Matrix.one_mul]
  have hQ_nn : 0 ≤ normSqG ((1 - P) *ᵥ v) := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hQ_eq : normSqG ((1 - P) *ᵥ v) = normSqG v - normSqG (P *ᵥ v) := by
    have h1 : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [conjTranspose_sub, conjTranspose_one, hPh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hP2]; abel
    have h2 : Pᴴ * P = P := by rw [hPh, hP2]
    rw [← normSqG_eq_dotProduct_re, ← normSqG_eq_dotProduct_re, ← normSqG_eq_dotProduct_re,
      star_mulVec, star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, h2, Matrix.sub_mulVec, Matrix.one_mulVec,
      dotProduct_sub, Complex.sub_re]
  rw [one_pow, one_mul]; linarith

private lemma finProd_const_one {α : Type*} [Monoid α] :
    ∀ {m : ℕ}, finProd (fun _ : Fin m => (1 : α)) = 1
  | 0 => finProd_zero _
  | k + 1 => by rw [finProd_succ, finProd_const_one, one_mul]

private lemma finProd_congr_len {α : Type*} [Fintype α] [DecidableEq α]
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : Fin m₁ → Matrix α α ℂ) :
    finProd f = finProd (fun r : Fin m₂ => f ⟨r.val, h ▸ r.isLt⟩) := by
  subst h; rfl

private lemma finProd_append_local {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {p₁ p₂ : ℕ} (f : Fin (p₁ + p₂) → Matrix α α ℂ),
      finProd f = finProd (fun r : Fin p₁ => f ⟨r.val, by omega⟩) *
        finProd (fun r : Fin p₂ => f ⟨p₁ + r.val, by omega⟩)
  | 0, _, f => by
      rw [finProd_zero, Matrix.one_mul, finProd_congr_len (Nat.zero_add _) f]
      exact finProd_congr fun r => congrArg f (Fin.ext (Nat.zero_add r.val).symm)
  | k + 1, p₂, f => by
      have hsucc : finProd f = f ⟨0, by omega⟩ * finProd (fun r : Fin (k + p₂) => f ⟨r.val + 1, by omega⟩) := by
        rw [finProd_congr_len (show k + 1 + p₂ = (k + p₂) + 1 by omega) f, finProd_succ]; rfl
      rw [hsucc, finProd_append_local (p₁ := k) (p₂ := p₂) (fun r => f ⟨r.val + 1, by omega⟩),
        finProd_succ, Matrix.mul_assoc]
      congr 1; congr 1
      exact finProd_congr fun r => congrArg f (Fin.ext (by dsimp; omega))

private lemma finProd_two_pos_local {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {m : ℕ} (f : Fin m → Matrix α α ℂ) (r₁ r₂ : Fin m),
      r₁.val < r₂.val → (∀ r : Fin m, r ≠ r₁ → r ≠ r₂ → f r = 1) →
      finProd f = f r₁ * f r₂
  | 0, _, r₁, _, _, _ => Fin.elim0 r₁
  | k + 1, f, r₁, r₂, hlt, hone => by
      rw [finProd_succ]
      by_cases h0 : r₁.val = 0
      · have hr1 : r₁ = 0 := Fin.ext h0
        subst hr1
        have hr2_pos : 0 < r₂.val := hlt
        let r₂' : Fin k := ⟨r₂.val - 1, by omega⟩
        have hsucc_eq : finProd (fun i : Fin k => f i.succ) = f r₂ := by
          have h1 : (fun i : Fin k => f i.succ) = fun i : Fin k => if i = r₂' then f r₂ else 1 := by
            funext i
            by_cases hi : i = r₂'
            · subst hi; rw [ite_eq_left rfl]; exact congrArg f (Fin.ext (by dsimp [r₂']; omega))
            · rw [ite_eq_right hi]
              refine hone i.succ (Fin.succ_ne_zero i) (fun he => hi (Fin.ext ?_))
              have := congrArg Fin.val he; dsimp [r₂'] at this ⊢; omega
          rw [h1, finProd_single_update_local]
        rw [hsucc_eq]
      · have h0_ne1 : (0 : Fin (k + 1)) ≠ r₁ := fun h => h0 (congrArg Fin.val h).symm
        have h0_ne2 : (0 : Fin (k + 1)) ≠ r₂ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        rw [hone 0 h0_ne1 h0_ne2, Matrix.one_mul]
        let r₁' : Fin k := ⟨r₁.val - 1, by omega⟩
        let r₂' : Fin k := ⟨r₂.val - 1, by omega⟩
        have ih := finProd_two_pos_local (fun i : Fin k => f i.succ) r₁' r₂' (by dsimp [r₁', r₂']; omega)
          (fun i hi1 hi2 => hone i.succ
            (fun h => hi1 (Fin.ext (by have := congrArg Fin.val h; dsimp [r₁'] at this ⊢; omega)))
            (fun h => hi2 (Fin.ext (by have := congrArg Fin.val h; dsimp [r₂'] at this ⊢; omega))))
        rw [ih]
        exact congrArg₂ (· * ·)
          (congrArg f (Fin.ext (by dsimp [r₁']; omega)))
          (congrArg f (Fin.ext (by dsimp [r₂']; omega)))

/-- Tensor product of two independent `MultiSlicePiece`s (`p₁ + p₂` boundary tips). -/
private def prodPiece {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {p₁ p₂ : ℕ} (A₁ : MultiSlicePiece ι₁ p₁) (A₂ : MultiSlicePiece ι₂ p₂) :
    MultiSlicePiece (ι₁ × ι₂) (p₁ + p₂) where
  H b := kronSum (A₁.H b) (A₂.H b)
  hH b := kronSum_isHermitian (A₁.hH b) (A₂.hH b)
  tip r β :=
    if h : r.val < p₁ then A₁.tip ⟨r.val, h⟩ β ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)
    else (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ A₂.tip ⟨r.val - p₁, by omega⟩ β
  htip r β := by
    by_cases h : r.val < p₁
    · rw [dite_eq_left h, Matrix.IsHermitian, Matrix.conjTranspose_kronecker, conjTranspose_one, (A₁.htip _ β).eq]
    · rw [dite_eq_right h, Matrix.IsHermitian, Matrix.conjTranspose_kronecker, conjTranspose_one, (A₂.htip _ β).eq]
  U := A₁.U ⊗ₖ A₂.U
  hU1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, A₁.hU1, A₂.hU1, Matrix.one_kronecker_one]
  hU2 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, A₁.hU2, A₂.hU2, Matrix.one_kronecker_one]
  hUH b := by
    unfold kronSum
    have hmap_add : (A₁.H b ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) + (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ A₂.H b).map (starRingEnd ℂ) =
        (A₁.H b).map (starRingEnd ℂ) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) +
        (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (A₂.H b).map (starRingEnd ℂ) := by
      ext ⟨_, _⟩ ⟨_, _⟩; simp only [Matrix.map_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, map_add, map_mul]; split_ifs <;> simp
    rw [hmap_add, Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one, A₁.hUH b, A₂.hUH b, A₁.hU1, A₂.hU1]
  hUtip r β := by
    by_cases h : r.val < p₁
    · rw [dite_eq_left h]
      have hmap : (A₁.tip ⟨r.val, h⟩ β ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)).map (starRingEnd ℂ) =
          (A₁.tip ⟨r.val, h⟩ β).map (starRingEnd ℂ) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) := by
        ext ⟨_, _⟩ ⟨_, _⟩; simp only [Matrix.map_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, map_mul]; split_ifs <;> simp
      rw [hmap, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, A₁.hUtip, A₂.hU1, neg_kronecker_local]
    · rw [dite_eq_right h]
      have hmap : ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ A₂.tip ⟨r.val - p₁, by omega⟩ β).map (starRingEnd ℂ) =
          (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ (A₂.tip ⟨r.val - p₁, by omega⟩ β).map (starRingEnd ℂ) := by
        ext ⟨_, _⟩ ⟨_, _⟩; simp only [Matrix.map_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, map_mul]; split_ifs <;> simp
      rw [hmap, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, A₁.hU1, A₂.hUtip, kronecker_neg_local]

private lemma multiPieceVec_prodPiece {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {p₁ p₂ n : ℕ}
    (A₁ : MultiSlicePiece ι₁ p₁) (A₂ : MultiSlicePiece ι₂ p₂)
    (X₁ : Matrix ι₁ ι₁ ℂ) (X₂ : Matrix ι₂ ι₂ ℂ)
    (u : Fin n → Bool) (s : ℕ) (τ : ℝ) (h : Fin (p₁ + p₂) → HistIdx (n * s)) :
    multiPieceVec (prodPiece A₁ A₂) (X₁ ⊗ₖ X₂) u s τ h =
      multiPieceVec A₁ X₁ u s τ (fun r => h ⟨r.val, by omega⟩) *
      multiPieceVec A₂ X₂ u s τ (fun r => h ⟨p₁ + r.val, by omega⟩) := by
  have hprop : multiPieceProp (prodPiece A₁ A₂) u s τ h =
      multiPieceProp A₁ u s τ (fun r => h ⟨r.val, by omega⟩) ⊗ₖ
      multiPieceProp A₂ u s τ (fun r => h ⟨p₁ + r.val, by omega⟩) := by
    unfold multiPieceProp pieceProp
    rw [← kron_finProd_local]
    refine finProd_congr fun j => ?_
    rw [← kron_finProd_local]
    refine finProd_congr fun ℓ => ?_
    rw [Matrix.mul_kronecker_mul]
    have hexp : hermExp ((prodPiece A₁ A₂).slice (u j)).hH (τ / (s : ℝ)) =
        hermExp (A₁.slice (u j)).hH (τ / (s : ℝ)) ⊗ₖ hermExp (A₂.slice (u j)).hH (τ / (s : ℝ)) :=
      hermExp_kronSum (A₁.hH (u j)) (A₂.hH (u j)) (τ / (s : ℝ))
    rw [hexp]
    congr 1
    rw [finProd_append_local]
    have hL : finProd (fun r : Fin p₁ => tipAOp ((prodPiece A₁ A₂).slice (u j)) (τ / (s : ℝ))
          ⟨r.val, by omega⟩ (sliceHist j (h ⟨r.val, by omega⟩) ℓ)) =
        finProd (fun r : Fin p₁ => tipAOp (A₁.slice (u j)) (τ / (s : ℝ)) r
          (sliceHist j (h ⟨r.val, by omega⟩) ℓ)) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) := by
      have h1 : ∀ r : Fin p₁, tipAOp ((prodPiece A₁ A₂).slice (u j)) (τ / (s : ℝ))
            ⟨r.val, by omega⟩ (sliceHist j (h ⟨r.val, by omega⟩) ℓ) =
          tipAOp (A₁.slice (u j)) (τ / (s : ℝ)) r (sliceHist j (h ⟨r.val, by omega⟩) ℓ) ⊗ₖ
            (1 : Matrix ι₂ ι₂ ℂ) := fun r => by
        generalize sliceHist j (h ⟨r.val, by omega⟩) ℓ = a
        fin_cases a
        · simp [tipAOp]
        · simp [tipAOp, MultiSlicePiece.slice, prodPiece, r.isLt, Matrix.smul_kronecker]
        · simp [tipAOp, MultiSlicePiece.slice, prodPiece, r.isLt, Matrix.smul_kronecker]
        · simp [tipAOp, MultiSlicePiece.slice, prodPiece, r.isLt, Matrix.smul_kronecker]
      rw [finProd_congr h1, kron_finProd_local, finProd_const_one]
    have hR : finProd (fun r : Fin p₂ => tipAOp ((prodPiece A₁ A₂).slice (u j)) (τ / (s : ℝ))
          ⟨p₁ + r.val, by omega⟩ (sliceHist j (h ⟨p₁ + r.val, by omega⟩) ℓ)) =
        (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ finProd (fun r : Fin p₂ => tipAOp (A₂.slice (u j)) (τ / (s : ℝ)) r
          (sliceHist j (h ⟨p₁ + r.val, by omega⟩) ℓ)) := by
      have h2 : ∀ r : Fin p₂, tipAOp ((prodPiece A₁ A₂).slice (u j)) (τ / (s : ℝ))
            ⟨p₁ + r.val, by omega⟩ (sliceHist j (h ⟨p₁ + r.val, by omega⟩) ℓ) =
          (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ tipAOp (A₂.slice (u j)) (τ / (s : ℝ)) r
            (sliceHist j (h ⟨p₁ + r.val, by omega⟩) ℓ) := fun r => by
        have hnot : ¬ (p₁ + r.val < p₁) := by omega
        generalize sliceHist j (h ⟨p₁ + r.val, by omega⟩) ℓ = a
        fin_cases a
        · simp [tipAOp]
        · simp [tipAOp, MultiSlicePiece.slice, prodPiece, hnot, Matrix.kronecker_smul]
        · simp [tipAOp, MultiSlicePiece.slice, prodPiece, hnot, Matrix.kronecker_smul]
        · simp [tipAOp, MultiSlicePiece.slice, prodPiece, hnot, Matrix.kronecker_smul]
      rw [finProd_congr h2, kron_finProd_local, finProd_const_one]
    rw [hL, hR, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  unfold multiPieceVec
  rw [hprop, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

private lemma trHalfMat_conj_rotXHalf :
    trHalfMat * StarJoining.rotXHalf.map (starRingEnd ℂ) * trHalfMatᴴ = StarJoining.rotXHalf := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [trHalfMat, StarJoining.rotXHalf, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma trOneMat_conj_rotXOne :
    trOneMat * StarJoining.rotXOne.map (starRingEnd ℂ) * trOneMatᴴ = StarJoining.rotXOne := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [trOneMat, StarJoining.rotXOne, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

private lemma trCellMat_conj_cellRotX :
    trCellMat * StarJoining.cellRotX.map (starRingEnd ℂ) * trCellMatᴴ = StarJoining.cellRotX := by
  unfold trCellMat StarJoining.cellRotX
  have hmap : (StarJoining.rotXHalf ⊗ₖ (StarJoining.rotXOne ⊗ₖ StarJoining.rotXHalf)).map (starRingEnd ℂ) =
      StarJoining.rotXHalf.map (starRingEnd ℂ) ⊗ₖ
        (StarJoining.rotXOne.map (starRingEnd ℂ) ⊗ₖ StarJoining.rotXHalf.map (starRingEnd ℂ)) := by
    ext ⟨_, _, _⟩ ⟨_, _, _⟩; simp [Matrix.kroneckerMap_apply]
  rw [hmap, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    trHalfMat_conj_rotXHalf, trOneMat_conj_rotXOne]

private lemma starTR_conj_starRotX_qubit {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (n : ℕ) (hn1 : 1 ≤ n) :
    let c : StarJoining.CenterKind := .qubit d hd1 hd3
    let A := shortStarPiece c n hn1
    A.U * (starRotX c n).map (starRingEnd ℂ) * A.Uᴴ = starRotX c n := by
  intro c A
  let V := StarJoining.StarNode c (fun _ => n)
  have hmap : (StarJoining.rotXHalf ⊗ₖ StarJoining.nodeKron (fun _ : V => StarJoining.cellRotX)).map (starRingEnd ℂ) =
      StarJoining.rotXHalf.map (starRingEnd ℂ) ⊗ₖ
        StarJoining.nodeKron (fun _ : V => StarJoining.cellRotX.map (starRingEnd ℂ)) := by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply, StarJoining.nodeKron]
  have hnode : StarJoining.nodeKron (fun _ : V => trCellMat) *
      StarJoining.nodeKron (fun _ : V => StarJoining.cellRotX.map (starRingEnd ℂ)) *
      (StarJoining.nodeKron (fun _ : V => trCellMat))ᴴ =
      StarJoining.nodeKron (fun _ : V => StarJoining.cellRotX) := by
    rw [StarJoining.nodeKron_conjTranspose, StarJoining.nodeKron_mul, StarJoining.nodeKron_mul]
    exact congrArg StarJoining.nodeKron (funext fun _ => trCellMat_conj_cellRotX)
  change (trHalfMat ⊗ₖ StarJoining.nodeKron (fun _ : V => trCellMat)) *
      (StarJoining.rotXHalf ⊗ₖ StarJoining.nodeKron (fun _ : V => StarJoining.cellRotX)).map (starRingEnd ℂ) *
      (trHalfMat ⊗ₖ StarJoining.nodeKron (fun _ : V => trCellMat))ᴴ =
    StarJoining.rotXHalf ⊗ₖ StarJoining.nodeKron (fun _ : V => StarJoining.cellRotX)
  rw [hmap, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    trHalfMat_conj_rotXHalf, hnode]

/-- Global `z`-half-turn unitary `R_z` on a qubit star (`rotZHalf ⊗ nodeKron cellRotZ`). -/
private def qubitStarRotZ {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (n : ℕ) :
    Matrix (StarJoining.StarIdx (.qubit d hd1 hd3) (fun _ => n))
      (StarJoining.StarIdx (.qubit d hd1 hd3) (fun _ => n)) ℂ :=
  StarJoining.rotZHalf ⊗ₖ StarJoining.nodeKron (fun _ => StarJoining.cellRotZ)

/-- **Qubit-Star Parity Constraint**: on the support of `multiPieceVec` for a qubit star with
    `starRotX`, the product of boundary tip parities across all `d` arms is `-1`! -/
private lemma qubitStar_multiPieceVec_parity {d n : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hn1 : 1 ≤ n)
    (u : Fin n → Bool) (s : ℕ) (τ : ℝ) (h : Fin d → HistIdx (n * s)) :
    let c : StarJoining.CenterKind := .qubit d hd1 hd3
    let A := shortStarPiece c n hn1
    multiPieceVec A (starRotX c n) u s τ h ≠ 0 →
      ∏ r : Fin d, StarJoining.paritySign (n * s) (h r) = -1 := by
  intro c A hne
  let _ : DecidableEq (StarJoining.StarIdx c (fun _ => n)) := instDecidableEqStarIdx c (fun _ => n)
  let V := StarJoining.StarNode c (fun _ => n)
  let Nz : Matrix (V → CellIdx) (V → CellIdx) ℂ := StarJoining.nodeKron (fun _ : V => StarJoining.cellRotZ)
  let R := qubitStarRotZ hd1 hd3 n
  have hN1 : Nz * Nzᴴ = 1 := by
    dsimp only [Nz]; rw [StarJoining.nodeKron_conjTranspose, StarJoining.nodeKron_mul]
    simpa only [cellRotZ_conjTranspose_local, cellRotZ_mul_self_local] using (StarJoining.nodeKron_one (V := V))
  have hN2 : Nzᴴ * Nz = 1 := by
    dsimp only [Nz]; rw [StarJoining.nodeKron_conjTranspose, StarJoining.nodeKron_mul]
    simpa only [cellRotZ_conjTranspose_local, cellRotZ_mul_self_local] using (StarJoining.nodeKron_one (V := V))
  have hR1 : R * Rᴴ = 1 := by
    dsimp only [R, qubitStarRotZ]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, rotZHalf_unitary_local.1, hN1,
      Matrix.one_kronecker_one]
  have hR2 : Rᴴ * R = 1 := by
    dsimp only [R, qubitStarRotZ]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, rotZHalf_unitary_local.2, hN2,
      Matrix.one_kronecker_one]
  have hN_nodeOp : ∀ (x : V) (M : Matrix CellIdx CellIdx ℂ),
      Nz * StarJoining.nodeOpAt x M * Nzᴴ =
      StarJoining.nodeOpAt x (StarJoining.cellRotZ * M * StarJoining.cellRotZ) := fun x M => by
    have h := StarJoining.nodeKron_conj_nodeOpAt (V := V) (fun _ => StarJoining.cellRotZ)
      (fun _ => by rw [cellRotZ_conjTranspose_local]; exact cellRotZ_mul_self_local) x M
    simpa only [cellRotZ_conjTranspose_local] using h
  have hRH : ∀ b : Bool, R * A.H b * Rᴴ = A.H b := fun b => by
    change R * StarJoining.starHam c b (fun _ => n) (fun _ => hn1) * Rᴴ =
      StarJoining.starHam c b (fun _ => n) (fun _ => hn1)
    unfold StarJoining.starHam
    have hcore0 : c.coreHam = 0 := rfl
    rw [hcore0, kronSum, Matrix.zero_kronecker, zero_add]
    have hconj_add : ∀ X Y : Matrix (StarJoining.StarIdx c (fun _ => n)) (StarJoining.StarIdx c (fun _ => n)) ℂ,
        R * (X + Y) * Rᴴ = R * X * Rᴴ + R * Y * Rᴴ := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]
    have hconj_sum : ∀ {ι' : Type} [Fintype ι']
        (f : ι' → Matrix (StarJoining.StarIdx c (fun _ => n)) (StarJoining.StarIdx c (fun _ => n)) ℂ),
        R * (∑ i : ι', f i) * Rᴴ = ∑ i : ι', R * f i * Rᴴ := fun f => by rw [Matrix.mul_sum, Matrix.sum_mul]
    have hN_seg : ∀ r : Fin c.deg, Nz * StarJoining.segChainHam (fun _ => n) r * Nzᴴ =
        StarJoining.segChainHam (fun _ => n) r := fun r => by
      unfold StarJoining.segChainHam StarJoining.nodeBond
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
      · rw [hN_nodeOp, cellRotZ_conj_cellHam_local]
      · rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hstep : Nz * (StarJoining.nodeOpAt (⟨r, ⟨j.val, by omega⟩⟩ : V) (rightTipOp α) *
              StarJoining.nodeOpAt (⟨r, ⟨j.val + 1, by omega⟩⟩ : V) (leftTipOp α)) * Nzᴴ =
            (Nz * StarJoining.nodeOpAt (⟨r, ⟨j.val, by omega⟩⟩ : V) (rightTipOp α) * Nzᴴ) *
            (Nz * StarJoining.nodeOpAt (⟨r, ⟨j.val + 1, by omega⟩⟩ : V) (leftTipOp α) * Nzᴴ) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Nzᴴ Nz, hN2, Matrix.one_mul]
        change Nz * (StarJoining.nodeOpAt (⟨r, ⟨j.val, by omega⟩⟩ : V) (rightTipOp α) *
              StarJoining.nodeOpAt (⟨r, ⟨j.val + 1, by omega⟩⟩ : V) (leftTipOp α)) * Nzᴴ = _
        rw [hstep, hN_nodeOp, hN_nodeOp, cellRotZ_conj_rightTipOp_local, cellRotZ_conj_leftTipOp_local,
          StarJoining.nodeOpAt_smul, StarJoining.nodeOpAt_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hsq : ((TransferParity.axisHalfTurnLabelSign 2 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) *
            ((TransferParity.axisHalfTurnLabelSign 2 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) = 1 := by
          fin_cases α <;> norm_num [TransferParity.axisHalfTurnLabelSign]
        rw [hsq, one_smul]; rfl
    have hN_arm : Nz * (∑ r : Fin c.deg, StarJoining.segChainHam (fun _ => n) r) * Nzᴴ =
        ∑ r : Fin c.deg, StarJoining.segChainHam (fun _ => n) r := by
      rw [Matrix.mul_sum, Matrix.sum_mul]; exact Finset.sum_congr rfl fun r _ => hN_seg r
    have hbase : R * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (∑ r : Fin c.deg, StarJoining.segChainHam (fun _ => n) r)) * Rᴴ =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (∑ r : Fin c.deg, StarJoining.segChainHam (fun _ => n) r) := by
      dsimp only [R, qubitStarRotZ]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, rotZHalf_unitary_local.1, hN_arm]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact hbase
    | true =>
      simp only [↓reduceIte]
      rw [hconj_add, hbase, hconj_sum]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun r _ => ?_)
      rw [hconj_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      dsimp only [R, qubitStarRotZ]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      change (StarJoining.rotZHalf * spinHalfComp α * StarJoining.rotZHalfᴴ) ⊗ₖ
          (Nz * StarJoining.nodeOpAt (⟨r, ⟨0, by dsimp; omega⟩⟩ : V) (leftTipOp α) * Nzᴴ) = _
      rw [rotZHalf_conj_spinHalf_local, hN_nodeOp, cellRotZ_conj_leftTipOp_local,
        StarJoining.nodeOpAt_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
      have hsq : ((TransferParity.axisHalfTurnLabelSign 2 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) *
          ((TransferParity.axisHalfTurnLabelSign 2 ⟨α.val + 1, by omega⟩ : ℝ) : ℂ) = 1 := by
        fin_cases α <;> norm_num [TransferParity.axisHalfTurnLabelSign]
      rw [hsq, one_smul]; rfl
  have hRtip : ∀ r (β : Fin 3), R * A.tip r β * Rᴴ =
      ((TransferParity.axisHalfTurnLabelSign 2 ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) • A.tip r β := fun r β => by
    dsimp only [R, qubitStarRotZ, A, shortStarPiece]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, rotZHalf_unitary_local.1, hN_nodeOp, cellRotZ_conj_rightTipOp_local,
      StarJoining.nodeOpAt_smul, Matrix.kronecker_smul]
  have hRX : R * starRotX c n * Rᴴ = ((-1 : ℝ) : ℂ) • starRotX c n := by
    have hnode : Nz * StarJoining.nodeKron (fun _ : V => StarJoining.cellRotX) * Nzᴴ =
        StarJoining.nodeKron (fun _ : V => StarJoining.cellRotX) := by
      dsimp only [Nz]; rw [StarJoining.nodeKron_conjTranspose, StarJoining.nodeKron_mul, StarJoining.nodeKron_mul]
      exact congrArg StarJoining.nodeKron (funext fun _ => by
        rw [cellRotZ_conjTranspose_local]; exact cellRotZ_conj_cellRotX_local)
    change (StarJoining.rotZHalf ⊗ₖ Nz) *
        (StarJoining.rotXHalf ⊗ₖ StarJoining.nodeKron (fun _ : V => StarJoining.cellRotX)) *
        (StarJoining.rotZHalf ⊗ₖ Nz)ᴴ =
      ((-1 : ℝ) : ℂ) • (StarJoining.rotXHalf ⊗ₖ StarJoining.nodeKron (fun _ : V => StarJoining.cellRotX))
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      rotZHalf_conj_rotXHalf_local, hnode, neg_kronecker_local]; simp
  have hht := multiPieceVec_halfTurn A (starRotX c n) R 2 (-1) hR1 hR2 hRH hRtip hRX u s τ h
  have hmul : (((∏ r : Fin d, StarJoining.paritySign (n * s) (h r) : ℝ) : ℂ)) *
      multiPieceVec A (starRotX c n) u s τ h =
      ((-1 : ℝ) : ℂ) * multiPieceVec A (starRotX c n) u s τ h := by
    rw [Complex.ofReal_prod]
    change (∏ r : Fin c.deg, ((StarJoining.paritySign (n * s) (h r) : ℝ) : ℂ)) * _ = _
    simpa only [histHalfTurnSign_two_eq_paritySign] using hht
  exact Complex.ofReal_injective (mul_right_cancel₀ hne hmul)

/-- Auxiliary arm vector `(normTransferMatX^k *ᵥ freeVec) h` vanishes on odd-parity histories. -/
private lemma armVec_parity_eq_one (h_base : BaseTraceHyp) (s k : ℕ) (t : ℝ) (h : HistIdx s) :
    ((StarJoining.normTransferMatX h_base s t) ^ k *ᵥ StarJoining.freeVec s) h ≠ 0 →
      StarJoining.paritySign s h = 1 := by
  intro hne
  let A := StarJoining.normTransferMatX h_base s t
  have hcomm : StarJoining.parityOp s * A = A * StarJoining.parityOp s := by
    calc StarJoining.parityOp s * A
        = StarJoining.parityOp s * A * (StarJoining.parityOp s * StarJoining.parityOp s) := by
            rw [StarJoining.parityOp_mul_self, Matrix.mul_one]
      _ = (StarJoining.parityOp s * A * StarJoining.parityOp s) * StarJoining.parityOp s := by
            rw [← Matrix.mul_assoc]
      _ = A * StarJoining.parityOp s := by rw [StarJoining.parityOp_conj_normTransferMatX]
  have hcomm_pow : ∀ m : ℕ, StarJoining.parityOp s * A ^ m = A ^ m * StarJoining.parityOp s := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
  have hfree : StarJoining.parityOp s *ᵥ StarJoining.freeVec s = StarJoining.freeVec s := by
    ext x
    unfold StarJoining.parityOp StarJoining.freeVec
    rw [Matrix.mulVec_diagonal]
    by_cases hx : x = freeHist s
    · subst hx
      have hps : StarJoining.paritySign s (freeHist s) = 1 := by
        unfold StarJoining.paritySign StarJoining.tipParitySign freeHist; simp
      rw [hps, one_mul]
    · simp [Pi.single_eq_of_ne hx]
  have heq : (StarJoining.parityOp s *ᵥ (A ^ k *ᵥ StarJoining.freeVec s)) h =
      (A ^ k *ᵥ StarJoining.freeVec s) h := by
    rw [Matrix.mulVec_mulVec, hcomm_pow k, ← Matrix.mulVec_mulVec, hfree]
  have hlhs : (StarJoining.parityOp s *ᵥ (A ^ k *ᵥ StarJoining.freeVec s)) h =
      StarJoining.paritySign s h * (A ^ k *ᵥ StarJoining.freeVec s) h := by
    unfold StarJoining.parityOp; rw [Matrix.mulVec_diagonal]
  rw [hlhs] at heq
  exact mul_right_cancel₀ hne (heq.trans (one_mul _).symm)

/-! #### Independent Multi-Arm Remainder System (`PairRemIdx`) -/

private def piKron {kArms k_a : ℕ} (f : Fin kArms → Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ) :
    Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ :=
  Matrix.of fun r c => ∏ i : Fin kArms, f i (r i) (c i)

private def piOpAt {kArms k_a : ℕ} (i : Fin kArms) (M : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ) :
    Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ :=
  Matrix.of fun r c => if ∀ j : Fin kArms, j ≠ i → r j = c j then M (r i) (c i) else 0

private def piSum {kArms k_a : ℕ} (f : Fin kArms → Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ) :
    Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ :=
  ∑ i : Fin kArms, piOpAt i (f i)

private lemma piOpAt_eq_piKron {kArms k_a : ℕ} (i : Fin kArms)
    (M : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ) :
    piOpAt (kArms := kArms) i M = piKron (Function.update (fun _ => 1) i M) := by
  ext r c
  simp only [piOpAt, piKron, Matrix.of_apply]
  by_cases h : ∀ j : Fin kArms, j ≠ i → r j = c j
  · rw [ite_eq_left h, Finset.prod_eq_single i]
    · rw [Function.update_self]
    · intro j _ hj; rw [Function.update_of_ne hj, Matrix.one_apply, ite_eq_left (h j hj)]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [ite_eq_right h]
    push Not at h; obtain ⟨j, hj_ne, hj_val⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by
      rw [Function.update_of_ne hj_ne, Matrix.one_apply, ite_eq_right hj_val])).symm

private lemma piKron_one {kArms k_a : ℕ} :
    piKron (fun _ : Fin kArms => (1 : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ)) = 1 := by
  ext r c
  simp only [piKron, Matrix.of_apply, Matrix.one_apply]
  by_cases h : r = c
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin kArms, r i ≠ c i := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma piKron_mul {kArms k_a : ℕ} (f g : Fin kArms → Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ) :
    piKron f * piKron g = piKron (fun i => f i * g i) := by
  ext r c
  simp only [Matrix.mul_apply, piKron, Matrix.of_apply]
  calc ∑ x : Fin kArms → ChainIdx k_a, (∏ i : Fin kArms, f i (r i) (x i)) * (∏ i : Fin kArms, g i (x i) (c i))
      = ∑ x : Fin kArms → ChainIdx k_a, ∏ i : Fin kArms, (f i (r i) (x i) * g i (x i) (c i)) :=
        Finset.sum_congr rfl fun x _ => (Finset.prod_mul_distrib).symm
    _ = ∏ i : Fin kArms, ∑ y : ChainIdx k_a, f i (r i) y * g i y (c i) :=
        (Fintype.prod_sum (fun i y => f i (r i) y * g i y (c i))).symm

private lemma piKron_trace {kArms k_a : ℕ} (f : Fin kArms → Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ) :
    (piKron f).trace = ∏ i : Fin kArms, (f i).trace := by
  simp only [Matrix.trace, Matrix.diag, piKron, Matrix.of_apply]
  exact (Fintype.prod_sum (fun i y => f i y y)).symm

private lemma piKron_finProd {kArms k_a : ℕ} :
    ∀ {m : ℕ} (f : Fin m → Fin kArms → Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ),
      finProd (fun ℓ : Fin m => piKron (f ℓ)) = piKron (fun i => finProd (fun ℓ => f ℓ i))
  | 0, _ => by simp only [finProd_zero]; exact piKron_one.symm
  | m + 1, f => by
      rw [finProd_succ, piKron_finProd (fun ℓ => f ℓ.succ), piKron_mul]
      exact congrArg piKron (funext fun i => (finProd_succ (fun ℓ => f ℓ i)).symm)

private lemma piOpAt_isHermitian {kArms k_a : ℕ} (i : Fin kArms)
    {M : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ} (hM : M.IsHermitian) :
    (piOpAt (kArms := kArms) i M).IsHermitian := by
  ext r c
  simp only [conjTranspose_apply, piOpAt, Matrix.of_apply]
  by_cases h : ∀ j : Fin kArms, j ≠ i → r j = c j
  · have h' : ∀ j : Fin kArms, j ≠ i → c j = r j := fun j hj => (h j hj).symm
    rw [ite_eq_left h, ite_eq_left h']
    exact congr_fun (congr_fun hM.eq (r i)) (c i)
  · have h' : ¬ ∀ j : Fin kArms, j ≠ i → c j = r j := fun h2 => h fun j hj => (h2 j hj).symm
    rw [ite_eq_right h, ite_eq_right h', star_zero]

private lemma piSum_isHermitian {kArms k_a : ℕ}
    {f : Fin kArms → Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ} (hf : ∀ i, (f i).IsHermitian) :
    (piSum f).IsHermitian := by
  unfold piSum; rw [Matrix.IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (piOpAt_isHermitian i (hf i)).eq

private lemma hermExp_piSum {k_a : ℕ} :
    ∀ {kArms : ℕ} (f : Fin kArms → Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ)
      (hf : ∀ i, (f i).IsHermitian) (t : ℝ),
      hermExp (piSum_isHermitian hf) t = piKron (fun i => hermExp (hf i) t)
  | 0, f, hf, t => by
      have h0 : piSum f = 0 := by unfold piSum; simp
      have h1 : hermExp (piSum_isHermitian hf) t = 1 := by
        rw [hermExp_eq_matrix_exp, h0, smul_zero, NormedSpace.exp_zero]
      rw [h1]; ext r c
      have hrc : r = c := funext fun i => Fin.elim0 i
      subst hrc; simp [piKron]
  | k + 1, f, hf, t => by
      let e : (Fin (k + 1) → ChainIdx k_a) ≃ ChainIdx k_a × (Fin k → ChainIdx k_a) :=
        { toFun := fun x => (x 0, fun i => x i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun x => funext fun i => Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨_, _⟩ => rfl }
      have hre : Matrix.reindex e e (piSum f) = kronSum (f 0) (piSum (fun i : Fin k => f i.succ)) := by
        ext ⟨a1, b1⟩ ⟨a2, b2⟩
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, piSum, Matrix.sum_apply,
          Fin.sum_univ_succ, piOpAt, Matrix.of_apply, kronSum, Matrix.add_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply]
        have h0 : (∀ j : Fin (k + 1), j ≠ 0 →
            Fin.cons (α := fun _ => ChainIdx k_a) a1 b1 j = Fin.cons (α := fun _ => ChainIdx k_a) a2 b2 j) ↔ b1 = b2 := by
          constructor
          · intro h; funext j; exact h j.succ (Fin.succ_ne_zero j)
          · rintro rfl j hj
            cases j using Fin.cases with
            | zero => exact absurd rfl hj
            | succ _ => rfl
        have hsucc : ∀ i : Fin k,
            (∀ j : Fin (k + 1), j ≠ i.succ →
              Fin.cons (α := fun _ => ChainIdx k_a) a1 b1 j = Fin.cons (α := fun _ => ChainIdx k_a) a2 b2 j) ↔
              (a1 = a2 ∧ ∀ j : Fin k, j ≠ i → b1 j = b2 j) := fun i => by
          constructor
          · intro h; refine ⟨h 0 (Fin.succ_ne_zero i).symm, fun j hj => h j.succ (fun he => hj (Fin.succ_injective _ he))⟩
          · rintro ⟨ha, hb⟩ j hj
            cases j using Fin.cases with
            | zero => exact ha
            | succ j' => exact hb j' (fun he => hj (congrArg Fin.succ he))
        dsimp only [e, Equiv.coe_fn_symm_mk]
        refine congrArg₂ (· + ·) ?_ ?_
        · by_cases hb : b1 = b2
          · rw [ite_eq_left (h0.mpr hb), ite_eq_left hb, mul_one]; rfl
          · rw [ite_eq_right (fun h => hb (h0.mp h)), ite_eq_right hb, mul_zero]
        · by_cases ha : a1 = a2
          · rw [ite_eq_left ha, one_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hb : ∀ j : Fin k, j ≠ i → b1 j = b2 j
            · rw [ite_eq_left ((hsucc i).mpr ⟨ha, hb⟩), ite_eq_left hb]; rfl
            · rw [ite_eq_right (fun h => hb ((hsucc i).mp h).2), ite_eq_right hb]
          · rw [ite_eq_right ha, zero_mul]
            exact Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (fun h => ha ((hsucc i).mp h).1)]
      have hre_exp : Matrix.reindex e e (hermExp (piSum_isHermitian hf) t) =
          hermExp (hf 0) t ⊗ₖ piKron (fun i : Fin k => hermExp (hf i.succ) t) := by
        rw [hermExp, ← StarJoining.hermFunGen_reindex e]
        have hcongr : ∀ {X Y : Matrix (ChainIdx k_a × (Fin k → ChainIdx k_a))
              (ChainIdx k_a × (Fin k → ChainIdx k_a)) ℂ}
            (hX : X.IsHermitian) (hY : Y.IsHermitian), X = Y →
            hermFunGen hX (fun x => Real.exp (-t * x)) = hermExp hY t := by
          rintro X _ hX hY rfl; rfl
        have hkr : (kronSum (f 0) (piSum fun i : Fin k => f i.succ)).IsHermitian :=
          kronSum_isHermitian (hf 0) (piSum_isHermitian fun i => hf i.succ)
        rw [hcongr _ hkr hre, hermExp_kronSum (hf 0) (piSum_isHermitian fun i => hf i.succ),
          hermExp_piSum (fun i => f i.succ) (fun i => hf i.succ) t]
      ext r c
      have h := congr_fun (congr_fun hre_exp (e r)) (e c)
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, piKron,
        Matrix.of_apply, Equiv.symm_apply_apply] at h ⊢
      dsimp only [e, Equiv.coe_fn_mk] at h
      rw [h, Fin.prod_univ_succ]

private abbrev PairRemIdx (k_w kArms k_a : ℕ) := ChainIdx k_w × (Fin kArms → ChainIdx k_a)

private def armTipIdx (d1 d2 : ℕ) (i : Fin ((d1 - 1) + (d2 - 1))) : Fin (d1 + d2) :=
  if h : i.val < d1 - 1 then ⟨1 + i.val, by omega⟩
  else ⟨d1 + 1 + (i.val - (d1 - 1)), by omega⟩

private def pairRemCellsHam (k_w kArms k_a : ℕ) :
    Matrix (PairRemIdx k_w kArms k_a) (PairRemIdx k_w kArms k_a) ℂ :=
  kronSum (chainCellsHam k_w) (piSum (fun _ : Fin kArms => chainCellsHam k_a))

private lemma pairRemCellsHam_isHermitian (k_w kArms k_a : ℕ) :
    (pairRemCellsHam k_w kArms k_a).IsHermitian :=
  kronSum_isHermitian (chainCellsHam_isHermitian k_w) (piSum_isHermitian fun _ => chainCellsHam_isHermitian k_a)

private def pairRemConnList (k_w kArms k_a : ℕ) :
    List (Matrix (PairRemIdx k_w kArms k_a) (PairRemIdx k_w kArms k_a) ℂ) :=
  (chainConnList k_w).map (fun M => M ⊗ₖ (1 : Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ)) ++
  ((List.finRange kArms).flatMap fun i =>
    (chainConnList k_a).map fun M => (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ piOpAt i M)

private lemma pairRemConnList_isHermitian (k_w kArms k_a : ℕ) :
    ∀ B ∈ pairRemConnList k_w kArms k_a, B.IsHermitian := by
  intro B hB
  unfold pairRemConnList at hB
  rcases List.mem_append.mp hB with hL | hR
  · rcases List.mem_map.mp hL with ⟨M, hM, rfl⟩
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, conjTranspose_one, (chainConnList_isHermitian k_w M hM).eq]
  · rcases List.mem_flatMap.mp hR with ⟨i, _, hMi⟩
    rcases List.mem_map.mp hMi with ⟨M, hM, rfl⟩
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, conjTranspose_one,
      (piOpAt_isHermitian i (chainConnList_isHermitian k_a M hM)).eq]

private def pairRemTips (d1 d2 k_w k_a : ℕ) (hkw : 0 < k_w) (hka : 0 < k_a)
    (r : Fin (d1 + d2)) (β : Fin 3) :
    Matrix (PairRemIdx k_w ((d1 - 1) + (d2 - 1)) k_a) (PairRemIdx k_w ((d1 - 1) + (d2 - 1)) k_a) ℂ :=
  let kArms := (d1 - 1) + (d2 - 1)
  if h0 : r.val = 0 then
    cellOpAt k_w ⟨0, hkw⟩ (leftTipOp β) ⊗ₖ (1 : Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ)
  else if h1 : r.val < d1 then
    (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ
      piOpAt (kArms := kArms) ⟨r.val - 1, by omega⟩ (cellOpAt k_a ⟨0, hka⟩ (leftTipOp β))
  else if h2 : r.val = d1 then
    cellOpAt k_w ⟨k_w - 1, by omega⟩ (rightTipOp β) ⊗ₖ
      (1 : Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ)
  else
    (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ
      piOpAt (kArms := kArms) ⟨(d1 - 1) + (r.val - d1 - 1), by omega⟩ (cellOpAt k_a ⟨0, hka⟩ (leftTipOp β))

private lemma pairRemTips_isHermitian (d1 d2 k_w k_a : ℕ) (hkw : 0 < k_w) (hka : 0 < k_a)
    (r : Fin (d1 + d2)) (β : Fin 3) :
    (pairRemTips d1 d2 k_w k_a hkw hka r β).IsHermitian := by
  unfold pairRemTips
  by_cases h0 : r.val = 0
  · rw [dite_eq_left h0, Matrix.IsHermitian, Matrix.conjTranspose_kronecker, conjTranspose_one,
      (cellOpAt_isHermitian (leftTipOp_isHermitian β)).eq]
  · rw [dite_eq_right h0]
    by_cases h1 : r.val < d1
    · rw [dite_eq_left h1, Matrix.IsHermitian, Matrix.conjTranspose_kronecker, conjTranspose_one,
        (piOpAt_isHermitian _ (cellOpAt_isHermitian (leftTipOp_isHermitian β))).eq]
    · rw [dite_eq_right h1]
      by_cases h2 : r.val = d1
      · rw [dite_eq_left h2, Matrix.IsHermitian, Matrix.conjTranspose_kronecker, conjTranspose_one,
          (cellOpAt_isHermitian (rightTipOp_isHermitian β)).eq]
      · rw [dite_eq_right h2, Matrix.IsHermitian, Matrix.conjTranspose_kronecker, conjTranspose_one,
          (piOpAt_isHermitian _ (cellOpAt_isHermitian (leftTipOp_isHermitian β))).eq]

private def pairRemRotX (k_w kArms k_a : ℕ) :
    Matrix (PairRemIdx k_w kArms k_a) (PairRemIdx k_w kArms k_a) ℂ :=
  StarJoining.chainRotX k_w ⊗ₖ piKron (fun _ : Fin kArms => StarJoining.chainRotX k_a)

private lemma pairRem_cells_add_conns (k_w kArms k_a : ℕ) :
    pairRemCellsHam k_w kArms k_a + (pairRemConnList k_w kArms k_a).sum =
      kronSum (openChainHam k_w) (piSum (fun _ : Fin kArms => openChainHam k_a)) := by
  unfold pairRemCellsHam pairRemConnList
  rw [List.sum_append]
  have hL : ((chainConnList k_w).map fun M => M ⊗ₖ
      (1 : Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ)).sum =
      (chainConnList k_w).sum ⊗ₖ (1 : Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ) := by
    induction (chainConnList k_w) with
    | nil => simp
    | cons a l ih => simp [List.map_cons, List.sum_cons, ih, Matrix.add_kronecker]
  have hR : (((List.finRange kArms).flatMap fun i =>
      (chainConnList k_a).map fun M => (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ piOpAt i M)).sum =
      (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ piSum (fun _ : Fin kArms => (chainConnList k_a).sum) := by
    have hinner : ∀ i : Fin kArms, ((chainConnList k_a).map fun M =>
        (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ piOpAt i M).sum =
        (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ piOpAt i (chainConnList k_a).sum := fun i => by
      induction (chainConnList k_a) with
      | nil =>
        have hpi0 : piOpAt (kArms := kArms) i (0 : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ) = 0 := by
          ext _ _; simp [piOpAt]
        simp [hpi0]
      | cons a l ih =>
        have hpi_add : ∀ X Y : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ,
            piOpAt (kArms := kArms) i (X + Y) = piOpAt i X + piOpAt i Y := fun _ _ => by
          ext _ _; simp only [piOpAt, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
        simp [List.map_cons, List.sum_cons, ih, hpi_add, Matrix.kronecker_add]
    have hflat : ∀ (L : List (Fin kArms)),
        (L.flatMap fun i => (chainConnList k_a).map fun M =>
          (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ piOpAt i M).sum =
        (L.map fun i => (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ piOpAt i (chainConnList k_a).sum).sum := fun L => by
      induction L with
      | nil => simp
      | cons i t ih => simp [List.flatMap_cons, List.sum_append, ih, hinner]
    rw [hflat, show ((List.finRange kArms).map fun i =>
        (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ piOpAt i (chainConnList k_a).sum).sum =
        ∑ i : Fin kArms, (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ piOpAt i (chainConnList k_a).sum by
          rw [← Fin.sum_univ_def]]
    unfold piSum
    ext ⟨_, _⟩ ⟨_, _⟩
    simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [hL, hR]
  unfold kronSum
  have hpiSum_add : piSum (fun _ : Fin kArms => chainCellsHam k_a) +
      piSum (fun _ : Fin kArms => (chainConnList k_a).sum) =
      piSum (fun _ : Fin kArms => openChainHam k_a) := by
    unfold piSum; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← chainCellsHam_add_conns]
    ext _ _; simp only [piOpAt, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
  rw [← chainCellsHam_add_conns, Matrix.add_kronecker, ← hpiSum_add, Matrix.kronecker_add]
  abel

private lemma pairRem_rawStepProp_trace {d1 d2 k_w k_a : ℕ} (hd11 : 1 ≤ d1) (hd21 : 1 ≤ d2)
    (hkw : 0 < k_w) (hka : 0 < k_a) (s : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (h : Fin (d1 + d2) → HistIdx s) :
    let kArms := (d1 - 1) + (d2 - 1)
    (pairRemRotX k_w kArms k_a *
      rawStepProp (pairRemCellsHam_isHermitian k_w kArms k_a) (pairRemConnList k_w kArms k_a)
        (pairRemTips d1 d2 k_w k_a hkw hka) s t h).trace =
      ((((StarJoining.transferMatX s t) ^ k_w) (h ⟨0, by omega⟩) (h ⟨d1, by omega⟩) : ℝ) : ℂ) *
        ∏ i : Fin kArms, ((((StarJoining.transferMatX s t) ^ k_a) (h (armTipIdx d1 d2 i)) (freeHist s) : ℝ) : ℂ) := by
  intro kArms
  let h_w : Fin 2 → HistIdx s := ![h ⟨d1, by omega⟩, h ⟨0, by omega⟩]
  have hwire := transferMatX_pow_eq_rawStepProp k_w hkw s ht h_w
  simp only [h_w, Matrix.cons_val_one, Matrix.cons_val_zero] at hwire
  have harms : ∀ i : Fin kArms,
      ((((StarJoining.transferMatX s t) ^ k_a) (h (armTipIdx d1 d2 i)) (freeHist s) : ℝ) : ℂ) =
      (StarJoining.chainRotX k_a * rawStepProp (chainCellsHam_isHermitian k_a) (chainConnList k_a)
        (chainOneTip k_a hka) s t (fun _ => h (armTipIdx d1 d2 i))).trace := fun i =>
    transferMatX_pow_free_eq_rawStepProp k_a hka s ht (h (armTipIdx d1 d2 i))
  rw [hwire]
  simp_rw [harms]
  rw [← piKron_trace, ← Matrix.trace_kronecker, ← piKron_mul, Matrix.mul_kronecker_mul]
  refine congrArg (fun M => (pairRemRotX k_w kArms k_a * M).trace) ?_
  unfold rawStepProp
  rw [← piKron_finProd, ← kron_finProd_local]
  refine finProd_congr fun ℓ => ?_
  set δ := t / (s : ℝ)
  have hδ : 0 ≤ δ := div_nonneg ht (Nat.cast_nonneg s)
  -- Factor each of the 3 parts of step `ℓ`:
  have h1 : hermExp (pairRemCellsHam_isHermitian k_w kArms k_a) δ =
      hermExp (chainCellsHam_isHermitian k_w) δ ⊗ₖ
        piKron (fun _ : Fin kArms => hermExp (chainCellsHam_isHermitian k_a) δ) := by
    have h1' : hermExp (kronSum_isHermitian (chainCellsHam_isHermitian k_w)
        (piSum_isHermitian fun _ : Fin kArms => chainCellsHam_isHermitian k_a)) δ =
        hermExp (chainCellsHam_isHermitian k_w) δ ⊗ₖ
          piKron (fun _ : Fin kArms => hermExp (chainCellsHam_isHermitian k_a) δ) := by
      rw [hermExp_kronSum (chainCellsHam_isHermitian k_w)
        (piSum_isHermitian fun _ : Fin kArms => chainCellsHam_isHermitian k_a), hermExp_piSum]
    exact h1'
  have h2 : ((pairRemConnList k_w kArms k_a).map fun B =>
        (1 : Matrix (PairRemIdx k_w kArms k_a) (PairRemIdx k_w kArms k_a) ℂ) - ((δ : ℝ) : ℂ) • B).prod =
      (((chainConnList k_w).map fun B => (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) - ((δ : ℝ) : ℂ) • B).prod) ⊗ₖ
        piKron (fun _ : Fin kArms =>
          ((chainConnList k_a).map fun B => (1 : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ) - ((δ : ℝ) : ℂ) • B).prod) := by
    unfold pairRemConnList
    rw [List.map_append, List.prod_append]
    have hL : (((chainConnList k_w).map fun M => M ⊗ₖ
          (1 : Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ)).map fun B =>
          (1 : Matrix (PairRemIdx k_w kArms k_a) (PairRemIdx k_w kArms k_a) ℂ) - ((δ : ℝ) : ℂ) • B).prod =
        (((chainConnList k_w).map fun B => (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) - ((δ : ℝ) : ℂ) • B).prod) ⊗ₖ
          (1 : Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ) := by
      induction (chainConnList k_w) with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih,
          ← Matrix.one_kronecker_one, ← Matrix.smul_kronecker, ← sub_kronecker_local,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hR : ((((List.finRange kArms).flatMap fun i =>
          (chainConnList k_a).map fun M => (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ piOpAt i M)).map fun B =>
          (1 : Matrix (PairRemIdx k_w kArms k_a) (PairRemIdx k_w kArms k_a) ℂ) - ((δ : ℝ) : ℂ) • B).prod =
        (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ
          piKron (fun _ : Fin kArms =>
            ((chainConnList k_a).map fun B => (1 : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ) - ((δ : ℝ) : ℂ) • B).prod) := by
      have hinner : ∀ i : Fin kArms,
          (((chainConnList k_a).map fun M => (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ piOpAt i M).map fun B =>
            (1 : Matrix (PairRemIdx k_w kArms k_a) (PairRemIdx k_w kArms k_a) ℂ) - ((δ : ℝ) : ℂ) • B).prod =
          (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ
            piOpAt i (((chainConnList k_a).map fun B =>
              (1 : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ) - ((δ : ℝ) : ℂ) • B).prod) := fun i => by
        induction (chainConnList k_a) with
        | nil =>
          have hpi1 : piOpAt (kArms := kArms) i (1 : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ) = 1 := by
            rw [piOpAt_eq_piKron, Function.update_eq_self, piKron_one]
          simp [hpi1]
        | cons a l ih =>
          rw [List.map_cons, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih]
          have hsub_pi : (1 : Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ) -
              ((δ : ℝ) : ℂ) • piOpAt i a =
              piOpAt i ((1 : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ) - ((δ : ℝ) : ℂ) • a) := by
            ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, piOpAt,
              Matrix.of_apply, smul_eq_mul]
            by_cases hrest : ∀ j : Fin kArms, j ≠ i → r j = c j
            · rw [ite_eq_left hrest, ite_eq_left hrest]
              have hiff : r = c ↔ r i = c i := ⟨fun h => congrFun h i, fun hi => funext fun j =>
                if hj : j = i then hj ▸ hi else hrest j hj⟩
              by_cases hi : r i = c i
              · rw [ite_eq_left (hiff.mpr hi), ite_eq_left hi]
              · rw [ite_eq_right (fun h => hi (hiff.mp h)), ite_eq_right hi]
            · rw [ite_eq_right hrest, ite_eq_right hrest]
              have hne : r ≠ c := fun h => hrest fun j _ => congrFun h j
              rw [ite_eq_right hne]; ring
          have hpi_mul : ∀ X Y : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ,
              piOpAt (kArms := kArms) i X * piOpAt i Y = piOpAt i (X * Y) := fun X Y => by
            rw [piOpAt_eq_piKron, piOpAt_eq_piKron, piOpAt_eq_piKron, piKron_mul]
            refine congrArg piKron (funext fun j => ?_)
            by_cases hj : j = i
            · subst hj; simp
            · simp [hj]
          rw [← Matrix.one_kronecker_one, ← Matrix.kronecker_smul, ← kronecker_sub_local, hsub_pi,
            ← Matrix.mul_kronecker_mul, Matrix.mul_one, hpi_mul]
      have hflat : ∀ (L : List (Fin kArms)),
          ((L.flatMap fun i => (chainConnList k_a).map fun M =>
            (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ piOpAt i M).map fun B =>
            (1 : Matrix (PairRemIdx k_w kArms k_a) (PairRemIdx k_w kArms k_a) ℂ) - ((δ : ℝ) : ℂ) • B).prod =
          (L.map fun i => (1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ
            piOpAt i (((chainConnList k_a).map fun B =>
              (1 : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ) - ((δ : ℝ) : ℂ) • B).prod)).prod := fun L => by
        induction L with
        | nil => simp
        | cons i t ih => rw [List.flatMap_cons, List.map_append, List.prod_append, ih, hinner, List.map_cons, List.prod_cons]
      rw [hflat, ← finProd_eq_list_prod_local]
      simp_rw [piOpAt_eq_piKron]
      rw [kron_finProd_local, finProd_const_one, piKron_finProd]
      congr 1; refine congrArg piKron (funext fun i => ?_)
      have hupd : (fun j : Fin kArms => Function.update (fun _ : Fin kArms =>
          (1 : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ)) j
          (((chainConnList k_a).map fun B => (1 : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ) - ((δ : ℝ) : ℂ) • B).prod) i) =
          (fun j : Fin kArms => if j = i then
            ((chainConnList k_a).map fun B => (1 : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ) - ((δ : ℝ) : ℂ) • B).prod else 1) := by
        funext j; by_cases hj : j = i
        · subst hj; simp
        · rw [Function.update_of_ne (Ne.symm hj), ite_eq_right hj]
      rw [hupd, finProd_single_update_local]
    rw [hL, hR, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have h3 : finProd (fun r : Fin (d1 + d2) => tipAOpRaw (pairRemTips d1 d2 k_w k_a hkw hka) δ r (h r ℓ)) =
      finProd (fun r : Fin 2 => tipAOpRaw (chainTwoTips k_w hkw) δ r (h_w r ℓ)) ⊗ₖ
        piKron (fun i : Fin kArms =>
          finProd (fun r : Fin 1 => tipAOpRaw (chainOneTip k_a hka) δ r (h (armTipIdx d1 d2 i) ℓ))) := by
    let W : Fin (d1 + d2) → Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ := fun r =>
      if h0 : r.val = 0 then cellOpAt k_w ⟨0, hkw⟩ (leftTipA δ (h r ℓ))
      else if h2 : r.val = d1 then cellOpAt k_w ⟨k_w - 1, by omega⟩ (rightTipA δ (h r ℓ))
      else 1
    let A : Fin (d1 + d2) → Fin kArms → Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ := fun r i =>
      if r = armTipIdx d1 d2 i then cellOpAt k_a ⟨0, hka⟩ (leftTipA δ (h r ℓ)) else 1
    have hcell1 : ∀ {len : ℕ} (j : Fin len), cellOpAt len j 1 = 1 := fun j => by
      ext x y; simp only [cellOpAt, Matrix.of_apply, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [ite_eq_right hxy]
        by_cases h1 : ∀ z, z ≠ j → x z = y z
        · have h2 : x j ≠ y j := fun he => hxy (funext fun z => if hz : z = j then hz ▸ he else h1 z hz)
          rw [ite_eq_left h1, ite_eq_right h2]
        · rw [ite_eq_right h1]
    have hpi_smul : ∀ (i : Fin kArms) (c : ℂ) (M : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ),
        piOpAt (kArms := kArms) i (c • M) = c • piOpAt i M := fun i c M => by
      ext x y; simp only [piOpAt, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; split_ifs <;> ring
    have hfac_r : ∀ r : Fin (d1 + d2),
        tipAOpRaw (pairRemTips d1 d2 k_w k_a hkw hka) δ r (h r ℓ) = W r ⊗ₖ piKron (A r) := fun r => by
      have h0_ne_arm : ∀ i : Fin kArms, (⟨0, by omega⟩ : Fin (d1 + d2)) ≠ armTipIdx d1 d2 i := fun i h => by
        have hi := i.isLt; dsimp [kArms] at hi
        have hv := congrArg Fin.val h; dsimp [armTipIdx] at hv; split_ifs at hv <;> (dsimp only at hv; omega)
      have hd1_ne_arm : ∀ i : Fin kArms, (⟨d1, by omega⟩ : Fin (d1 + d2)) ≠ armTipIdx d1 d2 i := fun i h => by
        have hi := i.isLt; dsimp [kArms] at hi
        have hv := congrArg Fin.val h; dsimp [armTipIdx] at hv; split_ifs at hv <;> (dsimp only at hv; omega)
      by_cases h0 : r.val = 0
      · have hr0 : r = ⟨0, by omega⟩ := Fin.ext h0
        have hA1 : A r = fun _ => 1 := funext fun i => ite_eq_right (hr0 ▸ h0_ne_arm i)
        rw [hA1, piKron_one]
        dsimp only [W]; rw [dite_eq_left h0]
        generalize h r ℓ = a
        fin_cases a
        · simp [tipAOpRaw, leftTipA, hcell1]
        · dsimp only [tipAOpRaw, leftTipA, pairRemTips]; rw [dite_eq_left h0, cellOpAt_smul_local, Matrix.smul_kronecker]
        · dsimp only [tipAOpRaw, leftTipA, pairRemTips]; rw [dite_eq_left h0, cellOpAt_smul_local, Matrix.smul_kronecker]
        · dsimp only [tipAOpRaw, leftTipA, pairRemTips]; rw [dite_eq_left h0, cellOpAt_smul_local, Matrix.smul_kronecker]
      · by_cases h1 : r.val < d1
        · have hne_d1 : r.val ≠ d1 := by omega
          have hW1 : W r = 1 := by dsimp only [W]; rw [dite_eq_right h0, dite_eq_right hne_d1]
          let i₀ : Fin kArms := ⟨r.val - 1, by dsimp [kArms]; omega⟩
          have hr_eq : r = armTipIdx d1 d2 i₀ := Fin.ext (by
            dsimp [armTipIdx, i₀]; rw [dite_eq_left (by omega)]; dsimp; omega)
          have hA_upd : A r = Function.update (fun _ => 1) i₀ (cellOpAt k_a ⟨0, hka⟩ (leftTipA δ (h r ℓ))) := by
            funext i; dsimp only [A]
            by_cases hi : i = i₀
            · subst hi; rw [ite_eq_left hr_eq, Function.update_self]
            · have hne : r ≠ armTipIdx d1 d2 i := fun he => hi (by
                have hi_lt := i.isLt; dsimp [kArms] at hi_lt
                have hv := congrArg Fin.val (hr_eq.symm.trans he)
                dsimp [armTipIdx, i₀] at hv; rw [dite_eq_left (by omega)] at hv
                split_ifs at hv <;> (dsimp only at hv; exact Fin.ext (by dsimp [i₀]; omega)))
              rw [ite_eq_right hne, Function.update_of_ne hi]
          rw [hW1, hA_upd, ← piOpAt_eq_piKron]
          generalize h r ℓ = a
          fin_cases a
          · have hpi1 : piOpAt (kArms := kArms) i₀ (1 : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ) = 1 := by
              rw [piOpAt_eq_piKron, Function.update_eq_self, piKron_one]
            simp [tipAOpRaw, leftTipA, hcell1, hpi1]
          · dsimp only [tipAOpRaw, leftTipA, pairRemTips, i₀]
            rw [dite_eq_right h0, dite_eq_left h1, cellOpAt_smul_local, hpi_smul, Matrix.kronecker_smul]
          · dsimp only [tipAOpRaw, leftTipA, pairRemTips, i₀]
            rw [dite_eq_right h0, dite_eq_left h1, cellOpAt_smul_local, hpi_smul, Matrix.kronecker_smul]
          · dsimp only [tipAOpRaw, leftTipA, pairRemTips, i₀]
            rw [dite_eq_right h0, dite_eq_left h1, cellOpAt_smul_local, hpi_smul, Matrix.kronecker_smul]
        · by_cases h2 : r.val = d1
          · have hrd1 : r = ⟨d1, by omega⟩ := Fin.ext h2
            have hA1 : A r = fun _ => 1 := funext fun i => ite_eq_right (hrd1 ▸ hd1_ne_arm i)
            rw [hA1, piKron_one]
            dsimp only [W]; rw [dite_eq_right h0, dite_eq_left h2]
            generalize h r ℓ = a
            fin_cases a
            · simp [tipAOpRaw, rightTipA, hcell1]
            · dsimp only [tipAOpRaw, rightTipA, pairRemTips]
              rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left h2, cellOpAt_smul_local, Matrix.smul_kronecker]
            · dsimp only [tipAOpRaw, rightTipA, pairRemTips]
              rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left h2, cellOpAt_smul_local, Matrix.smul_kronecker]
            · dsimp only [tipAOpRaw, rightTipA, pairRemTips]
              rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left h2, cellOpAt_smul_local, Matrix.smul_kronecker]
          · have hW1 : W r = 1 := by dsimp only [W]; rw [dite_eq_right h0, dite_eq_right h2]
            let i₀ : Fin kArms := ⟨(d1 - 1) + (r.val - d1 - 1), by dsimp [kArms]; omega⟩
            have hr_eq : r = armTipIdx d1 d2 i₀ := Fin.ext (by
              dsimp [armTipIdx, i₀]; rw [dite_eq_right (by omega)]; dsimp; omega)
            have hA_upd : A r = Function.update (fun _ => 1) i₀ (cellOpAt k_a ⟨0, hka⟩ (leftTipA δ (h r ℓ))) := by
              funext i; dsimp only [A]
              by_cases hi : i = i₀
              · subst hi; rw [ite_eq_left hr_eq, Function.update_self]
              · have hne : r ≠ armTipIdx d1 d2 i := fun he => hi (by
                  have hi_lt := i.isLt; dsimp [kArms] at hi_lt
                  have hv := congrArg Fin.val (hr_eq.symm.trans he)
                  dsimp [armTipIdx, i₀] at hv; rw [dite_eq_right (by omega)] at hv
                  split_ifs at hv <;> (dsimp only at hv; exact Fin.ext (by dsimp [i₀]; omega)))
                rw [ite_eq_right hne, Function.update_of_ne hi]
            rw [hW1, hA_upd, ← piOpAt_eq_piKron]
            generalize h r ℓ = a
            fin_cases a
            · have hpi1 : piOpAt (kArms := kArms) i₀ (1 : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ) = 1 := by
                rw [piOpAt_eq_piKron, Function.update_eq_self, piKron_one]
              simp [tipAOpRaw, leftTipA, hcell1, hpi1]
            · dsimp only [tipAOpRaw, leftTipA, pairRemTips, i₀]
              rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, cellOpAt_smul_local, hpi_smul, Matrix.kronecker_smul]
            · dsimp only [tipAOpRaw, leftTipA, pairRemTips, i₀]
              rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, cellOpAt_smul_local, hpi_smul, Matrix.kronecker_smul]
            · dsimp only [tipAOpRaw, leftTipA, pairRemTips, i₀]
              rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2, cellOpAt_smul_local, hpi_smul, Matrix.kronecker_smul]
    rw [finProd_congr hfac_r, kron_finProd_local, piKron_finProd]
    refine congrArg₂ (· ⊗ₖ ·) ?_ (congrArg piKron (funext fun i => ?_))
    · rw [finProd_two_pos_local W ⟨0, by omega⟩ ⟨d1, by omega⟩ (by dsimp; omega)
        (fun r hr1 hr2 => by
          dsimp only [W]
          rw [dite_eq_right (fun h => hr1 (Fin.ext h)), dite_eq_right (fun h => hr2 (Fin.ext h))])]
      dsimp only [W]
      rw [dite_eq_left rfl, dite_eq_right (by omega : d1 ≠ 0), dite_eq_left rfl,
        finProd_two_local, tipAOpRaw_chainTwoTips_zero, tipAOpRaw_chainTwoTips_one]
      simp only [h_w, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases hkw1 : k_w = 1
      · subst hkw1
        change cellOpAt 1 0 (leftTipA δ (h ⟨0, by omega⟩ ℓ)) * cellOpAt 1 0 (rightTipA δ (h ⟨d1, by omega⟩ ℓ)) =
          cellOpAt 1 0 (rightTipA δ (h ⟨d1, by omega⟩ ℓ)) * cellOpAt 1 0 (leftTipA δ (h ⟨0, by omega⟩ ℓ))
        rw [cellOpAt_mul_local, cellOpAt_mul_local, rightTipA_comm_leftTipA]
      · exact cellOpAt_comm_ne (fun h => hkw1 (by have := congrArg Fin.val h; dsimp at this; omega)) _ _
    · have hupd : (fun r : Fin (d1 + d2) => A r i) =
          (fun r : Fin (d1 + d2) => if r = armTipIdx d1 d2 i then
            cellOpAt k_a ⟨0, hka⟩ (leftTipA δ (h (armTipIdx d1 d2 i) ℓ)) else 1) := by
        funext r; dsimp only [A]
        by_cases hr : r = armTipIdx d1 d2 i
        · subst hr; simp
        · simp [hr]
      rw [hupd, finProd_single_update_local, finProd_one_local]
      generalize h (armTipIdx d1 d2 i) ℓ = a
      fin_cases a <;> simp [tipAOpRaw, chainOneTip, leftTipA, hcell1, cellOpAt_smul_local]
  rw [h1, h2, h3, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, piKron_mul, piKron_mul]

/-! #### Exact Basis Reindexing `expPJoinEquiv` & Hamiltonian / Rotation Identification -/

private def expPCellDomainEquiv0 {d1 d2 m halfLen n : ℕ}
    (hd11 : 1 ≤ d1) (hd13 : d1 ≤ 3) (hd21 : 1 ≤ d2) (hd23 : d2 ≤ 3)
    (h2n : 2 * n < m) (hn_h : n < halfLen) :
    let c1 : StarJoining.CenterKind := .qubit d1 hd11 hd13
    let c2 : StarJoining.CenterKind := .qubit d2 hd21 hd23
    let kArms := (d1 - 1) + (d2 - 1)
    ((StarJoining.StarNode c1 (fun _ => n) ⊕ StarJoining.StarNode c2 (fun _ => n)) ⊕
      (Fin (m - 2 * n) ⊕ (Fin kArms × Fin (halfLen - n)))) ≃
      Fin m ⊕ (Σ _ : Fin kArms, Fin halfLen) where
  toFun
    | Sum.inl (Sum.inl ⟨r, j⟩) =>
        if hr : r.val = 0 then Sum.inl ⟨j.val, by have := j.isLt; dsimp at this; omega⟩
        else Sum.inr ⟨⟨r.val - 1, by have := r.isLt; dsimp [StarJoining.CenterKind.deg] at this; omega⟩,
          ⟨j.val, by have := j.isLt; dsimp at this; omega⟩⟩
    | Sum.inl (Sum.inr ⟨r, j⟩) =>
        if hr : r.val = 0 then Sum.inl ⟨m - 1 - j.val, by have := j.isLt; dsimp at this; omega⟩
        else Sum.inr ⟨⟨(d1 - 1) + (r.val - 1), by have := r.isLt; dsimp [StarJoining.CenterKind.deg] at this; omega⟩,
          ⟨j.val, by have := j.isLt; dsimp at this; omega⟩⟩
    | Sum.inr (Sum.inl j) => Sum.inl ⟨n + j.val, by omega⟩
    | Sum.inr (Sum.inr (r, j)) => Sum.inr ⟨r, ⟨n + j.val, by omega⟩⟩
  invFun
    | Sum.inl j =>
        if h1 : j.val < n then Sum.inl (Sum.inl ⟨⟨0, by dsimp [StarJoining.CenterKind.deg]; omega⟩, ⟨j.val, h1⟩⟩)
        else if h2 : j.val < m - n then Sum.inr (Sum.inl ⟨j.val - n, by omega⟩)
        else Sum.inl (Sum.inr ⟨⟨0, by dsimp [StarJoining.CenterKind.deg]; omega⟩, ⟨m - 1 - j.val, by dsimp; omega⟩⟩)
    | Sum.inr ⟨r, j⟩ =>
        if hj : j.val < n then
          if hr : r.val < d1 - 1 then
            Sum.inl (Sum.inl ⟨⟨1 + r.val, by dsimp [StarJoining.CenterKind.deg]; omega⟩, ⟨j.val, hj⟩⟩)
          else
            Sum.inl (Sum.inr ⟨⟨1 + (r.val - (d1 - 1)), by dsimp [StarJoining.CenterKind.deg]; omega⟩, ⟨j.val, hj⟩⟩)
        else Sum.inr (Sum.inr (r, ⟨j.val - n, by omega⟩))
  left_inv := by
    rintro ((⟨r, j⟩ | ⟨r, j⟩) | (j | ⟨r, j⟩))
    · have hj_lt : j.val < n := j.isLt
      have hr_lt : r.val < d1 := r.isLt
      by_cases hr : r.val = 0
      · simp only [dite_eq_left hr, hj_lt, ↓reduceDIte]
        exact congrArg (Sum.inl ∘ Sum.inl) (Sigma.ext (Fin.ext hr.symm) (heq_of_eq (Fin.ext rfl)))
      · have hlt : r.val - 1 < d1 - 1 := by omega
        simp only [dite_eq_right hr, hj_lt, hlt, ↓reduceDIte]
        exact congrArg (Sum.inl ∘ Sum.inl) (Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq (Fin.ext rfl)))
    · have hj_lt : j.val < n := j.isLt
      have hr_lt : r.val < d2 := r.isLt
      by_cases hr : r.val = 0
      · have ha : ¬ (m - 1 - j.val < n) := by omega
        have hb : ¬ (m - 1 - j.val < m - n) := by omega
        simp only [dite_eq_left hr, ha, hb, ↓reduceDIte]
        exact congrArg (Sum.inl ∘ Sum.inr) (Sigma.ext (Fin.ext hr.symm) (heq_of_eq (Fin.ext (by dsimp; omega))))
      · have hnot : ¬ ((d1 - 1) + (r.val - 1) < d1 - 1) := by omega
        simp only [dite_eq_right hr, hj_lt, hnot, ↓reduceDIte]
        exact congrArg (Sum.inl ∘ Sum.inr) (Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq (Fin.ext rfl)))
    · have ha : ¬ (n + j.val < n) := by omega
      have hb : n + j.val < m - n := by omega
      simp only [ha, hb, ↓reduceDIte]
      exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
    · have ha : ¬ (n + j.val < n) := by omega
      simp only [ha, ↓reduceDIte]
      exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext rfl (Fin.ext (by dsimp; omega)))
  right_inv := by
    rintro (j | ⟨r, j⟩)
    · by_cases h1 : j.val < n
      · simp only [h1, ↓reduceDIte]
      · by_cases h2 : j.val < m - n
        · simp only [h1, h2, ↓reduceDIte]; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        · simp only [h1, h2, ↓reduceDIte]; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · by_cases hj : j.val < n
      · by_cases hr : r.val < d1 - 1
        · have hne : ¬ (1 + r.val = 0) := by omega
          simp only [hj, hr, hne, ↓reduceDIte]
          exact congrArg Sum.inr (Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq (Fin.ext rfl)))
        · have hne : ¬ (1 + (r.val - (d1 - 1)) = 0) := by omega
          simp only [hj, hr, hne, ↓reduceDIte]
          exact congrArg Sum.inr (Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq (Fin.ext rfl)))
      · simp only [hj, ↓reduceDIte]
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))))

private def expPCellEquivP {d1 d2 m halfLen n : ℕ}
    (hd11 : 1 ≤ d1) (hd13 : d1 ≤ 3) (hd21 : 1 ≤ d2) (hd23 : d2 ≤ 3)
    (h2n : 2 * n < m) (hn_h : n < halfLen) :
    let c1 : StarJoining.CenterKind := .qubit d1 hd11 hd13
    let c2 : StarJoining.CenterKind := .qubit d2 hd21 hd23
    let kArms := (d1 - 1) + (d2 - 1)
    ((StarJoining.StarNode c1 (fun _ => n) ⊕ StarJoining.StarNode c2 (fun _ => n)) ⊕
      (Fin (m - 2 * n) ⊕ (Fin kArms × Fin (halfLen - n)))) ≃
      Fin (LoopExpansion.expPCells m kArms (fun _ => halfLen)) :=
  (expPCellDomainEquiv0 hd11 hd13 hd21 hd23 h2n hn_h).trans
    (LoopExpansion.expPCellEquiv m ((d1 - 1) + (d2 - 1)) (fun _ => halfLen))

/-- Exact basis equivalence `expPJoinEquiv` from joined `(Star1 × Star2) × (WireRem × ArmsRem)`
    to `LoopExpansion.SysPhys (expPCells ...) 2`, applying `tipSwapEquiv` on Star 2 arm 0! -/
private def expPJoinEquiv {d1 d2 m halfLen n : ℕ}
    (hd11 : 1 ≤ d1) (hd13 : d1 ≤ 3) (hd21 : 1 ≤ d2) (hd23 : d2 ≤ 3)
    (h2n : 2 * n < m) (hn_h : n < halfLen) :
    let c1 : StarJoining.CenterKind := .qubit d1 hd11 hd13
    let c2 : StarJoining.CenterKind := .qubit d2 hd21 hd23
    let kArms := (d1 - 1) + (d2 - 1)
    ((StarJoining.StarIdx c1 (fun _ => n) × StarJoining.StarIdx c2 (fun _ => n)) ×
      PairRemIdx (m - 2 * n) kArms (halfLen - n)) ≃
      LoopExpansion.SysPhys (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 :=
  let c1 : StarJoining.CenterKind := .qubit d1 hd11 hd13
  let c2 : StarJoining.CenterKind := .qubit d2 hd21 hd23
  let kArms := (d1 - 1) + (d2 - 1)
  let σ := expPCellEquivP hd11 hd13 hd21 hd23 h2n hn_h
  { toFun := fun x =>
      let ((⟨q1, s1⟩, ⟨q2, s2⟩), ⟨w, a⟩) := x
      (fun i => match σ.symm i with
        | Sum.inl (Sum.inl p) => s1 p
        | Sum.inl (Sum.inr p) => if p.1.val = 0 then tipSwapEquiv (s2 p) else s2 p
        | Sum.inr (Sum.inl j) => w j
        | Sum.inr (Sum.inr (r, j)) => a r j,
       fun v => if v.val = 0 then q1 else q2)
    invFun := fun y =>
      let (cells, qubits) := y
      ((⟨qubits 0, fun p => cells (σ (Sum.inl (Sum.inl p)))⟩,
        ⟨qubits 1, fun p => if p.1.val = 0 then tipSwapEquiv (cells (σ (Sum.inl (Sum.inr p))))
                            else cells (σ (Sum.inl (Sum.inr p)))⟩),
       ⟨fun j => cells (σ (Sum.inr (Sum.inl j))),
        fun r j => cells (σ (Sum.inr (Sum.inr (r, j))))⟩)
    left_inv := by
      rintro ⟨⟨⟨q1, s1⟩, ⟨q2, s2⟩⟩, ⟨w, a⟩⟩
      refine Prod.ext (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)) (Prod.ext ?_ ?_)
      · funext p; dsimp only; rw [Equiv.symm_apply_apply]
      · funext p; dsimp only; rw [Equiv.symm_apply_apply]; dsimp only
        by_cases hp : p.1.val = 0
        · rw [ite_eq_left hp, ite_eq_left hp]; exact tipSwapEquiv.left_inv (s2 p)
        · rw [ite_eq_right hp, ite_eq_right hp]
      · funext j; dsimp only; rw [Equiv.symm_apply_apply]
      · funext r j; dsimp only; rw [Equiv.symm_apply_apply]
    right_inv := by
      rintro ⟨cells, qubits⟩
      refine Prod.ext (funext fun i => ?_) (funext fun v => ?_)
      · dsimp only
        cases hσ : σ.symm i with
        | inl ab =>
          cases ab with
          | inl p =>
            dsimp only
            have : σ (Sum.inl (Sum.inl p)) = i := by rw [← hσ, Equiv.apply_symm_apply]
            rw [this]
          | inr p =>
            dsimp only
            have : σ (Sum.inl (Sum.inr p)) = i := by rw [← hσ, Equiv.apply_symm_apply]
            by_cases hp : p.1.val = 0
            · have hinv : ∀ x, tipSwapEquiv (tipSwapEquiv x) = x := tipSwapEquiv.left_inv
              rw [ite_eq_left hp, ite_eq_left hp, hinv, this]
            · rw [ite_eq_right hp, ite_eq_right hp, this]
        | inr cd =>
          cases cd with
          | inl j =>
            dsimp only
            have : σ (Sum.inr (Sum.inl j)) = i := by rw [← hσ, Equiv.apply_symm_apply]
            rw [this]
          | inr rj =>
            rcases rj with ⟨r, j⟩
            dsimp only
            have : σ (Sum.inr (Sum.inr (r, j))) = i := by rw [← hσ, Equiv.apply_symm_apply]
            rw [this]
      · fin_cases v <;> rfl }

private lemma tipSwapEquiv_cellRotX (x y : CellIdx) :
    StarJoining.cellRotX (tipSwapEquiv x) (tipSwapEquiv y) = StarJoining.cellRotX x y := by
  rcases x with ⟨a, s, b⟩; rcases y with ⟨a', s', b'⟩
  simp only [tipSwapEquiv, Equiv.coe_fn_mk, StarJoining.cellRotX, Matrix.kroneckerMap_apply]
  ring

private lemma expPJoin_rotX_reindex {d1 d2 m halfLen n : ℕ}
    (hd11 : 1 ≤ d1) (hd13 : d1 ≤ 3) (hd21 : 1 ≤ d2) (hd23 : d2 ≤ 3)
    (h2n : 2 * n < m) (hn_h : n < halfLen) :
    let c1 : StarJoining.CenterKind := .qubit d1 hd11 hd13
    let c2 : StarJoining.CenterKind := .qubit d2 hd21 hd23
    let kArms := (d1 - 1) + (d2 - 1)
    let e := expPJoinEquiv hd11 hd13 hd21 hd23 h2n hn_h
    Matrix.reindex e e ((starRotX c1 n ⊗ₖ starRotX c2 n) ⊗ₖ pairRemRotX (m - 2 * n) kArms (halfLen - n)) =
      LoopExpansion.sysGlobalRot (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 := by
  intro c1 c2 kArms e
  let σ := expPCellEquivP hd11 hd13 hd21 hd23 h2n hn_h
  have hrotHalf : StarJoining.rotXHalf = Complex.I • LoopExpansion.pauli2 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [StarJoining.rotXHalf, LoopExpansion.pauli2]
  ext ⟨cL, qL⟩ ⟨cR, qR⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    starRotX, StarJoining.nodeKron, pairRemRotX, StarJoining.chainRotX, chainKron, piKron,
    LoopExpansion.sysGlobalRot, Matrix.of_apply, loopCellRotX_eq_starCellRotX, ← hrotHalf,
    Fin.prod_univ_two]
  have hcells : (∏ p : StarJoining.StarNode c1 (fun _ => n),
        StarJoining.cellRotX (cL (σ (Sum.inl (Sum.inl p)))) (cR (σ (Sum.inl (Sum.inl p))))) *
      (∏ p : StarJoining.StarNode c2 (fun _ => n),
        StarJoining.cellRotX (if p.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr p)))) else cL (σ (Sum.inl (Sum.inr p))))
          (if p.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr p)))) else cR (σ (Sum.inl (Sum.inr p))))) *
      ((∏ j : Fin (m - 2 * n), StarJoining.cellRotX (cL (σ (Sum.inr (Sum.inl j)))) (cR (σ (Sum.inr (Sum.inl j))))) *
        ∏ r : Fin kArms, ∏ j : Fin (halfLen - n),
          StarJoining.cellRotX (cL (σ (Sum.inr (Sum.inr (r, j))))) (cR (σ (Sum.inr (Sum.inr (r, j)))))) =
      ∏ i : Fin (LoopExpansion.expPCells m kArms (fun _ => halfLen)), StarJoining.cellRotX (cL i) (cR i) := by
    have h2 : (∏ p : StarJoining.StarNode c2 (fun _ => n),
        StarJoining.cellRotX (if p.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr p)))) else cL (σ (Sum.inl (Sum.inr p))))
          (if p.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr p)))) else cR (σ (Sum.inl (Sum.inr p))))) =
        ∏ p : StarJoining.StarNode c2 (fun _ => n),
          StarJoining.cellRotX (cL (σ (Sum.inl (Sum.inr p)))) (cR (σ (Sum.inl (Sum.inr p)))) :=
      Finset.prod_congr rfl fun p _ => by
        by_cases hp : p.1.val = 0
        · rw [ite_eq_left hp, ite_eq_left hp, tipSwapEquiv_cellRotX]
        · rw [ite_eq_right hp, ite_eq_right hp]
    rw [h2, ← Fintype.prod_prod_type',
      ← Fintype.prod_sum_type (fun x : Fin (m - 2 * n) ⊕ (Fin kArms × Fin (halfLen - n)) =>
        StarJoining.cellRotX (cL (σ (Sum.inr x))) (cR (σ (Sum.inr x)))),
      ← Fintype.prod_sum_type (fun x : StarJoining.StarNode c1 (fun _ => n) ⊕ StarJoining.StarNode c2 (fun _ => n) =>
        StarJoining.cellRotX (cL (σ (Sum.inl x))) (cR (σ (Sum.inl x)))),
      ← Fintype.prod_sum_type (fun x => StarJoining.cellRotX (cL (σ x)) (cR (σ x)))]
    exact σ.prod_comp (fun i => StarJoining.cellRotX (cL i) (cR i))
  dsimp only [e, expPJoinEquiv, Equiv.coe_fn_symm_mk]
  change (StarJoining.rotXHalf (qL 0) (qR 0) *
      (∏ p : StarJoining.StarNode c1 (fun _ => n),
        StarJoining.cellRotX (cL (σ (Sum.inl (Sum.inl p)))) (cR (σ (Sum.inl (Sum.inl p))))) *
      (StarJoining.rotXHalf (qL 1) (qR 1) *
        ∏ p : StarJoining.StarNode c2 (fun _ => n),
          StarJoining.cellRotX (if p.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr p)))) else cL (σ (Sum.inl (Sum.inr p))))
            (if p.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr p)))) else cR (σ (Sum.inl (Sum.inr p)))))) *
      ((∏ j : Fin (m - 2 * n), StarJoining.cellRotX (cL (σ (Sum.inr (Sum.inl j)))) (cR (σ (Sum.inr (Sum.inl j))))) *
        ∏ r : Fin kArms, ∏ j : Fin (halfLen - n),
          StarJoining.cellRotX (cL (σ (Sum.inr (Sum.inr (r, j))))) (cR (σ (Sum.inr (Sum.inr (r, j)))))) = _
  rw [← hcells]; ring

private lemma tipSwapEquiv_conj_entry (M : Matrix CellIdx CellIdx ℂ) (x y : CellIdx) :
    M (tipSwapEquiv x) (tipSwapEquiv y) = (tipSwapMat * M * tipSwapMat) x y := by
  simp only [Matrix.mul_apply, tipSwapMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (tipSwapEquiv y)]
  · have hinv : tipSwapEquiv (tipSwapEquiv y) = y := tipSwapEquiv.left_inv y
    rw [hinv, ite_eq_left rfl, mul_one, Finset.sum_eq_single (tipSwapEquiv x)]
    · simp
    · intro k _ hk; rw [ite_eq_right hk, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    have hne : y ≠ tipSwapEquiv k := fun h => hk (by rw [h]; exact (tipSwapEquiv.left_inv k).symm)
    rw [ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_fin_split_head {α : Type*} [AddCommMonoid α] {d : ℕ} (hd : 1 ≤ d) (f : Fin d → α) :
    ∑ r : Fin d, f r = f ⟨0, by omega⟩ + ∑ i : Fin (d - 1), f ⟨1 + i.val, by omega⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => congrArg f (Fin.ext (by dsimp; omega)))

private lemma prod_fin_split_head {α : Type*} [CommMonoid α] {d : ℕ} (hd : 1 ≤ d) (f : Fin d → α) :
    ∏ r : Fin d, f r = f ⟨0, by omega⟩ * ∏ i : Fin (d - 1), f ⟨1 + i.val, by omega⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [Fin.prod_univ_succ]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => congrArg f (Fin.ext (by dsimp; omega)))

set_option maxHeartbeats 800000 in
/-- Reindexing any single-cell or single-qubit operator through `expPJoinEquiv`. -/
private lemma expPJoin_ham_reindex {d1 d2 m halfLen n : ℕ}
    (hd11 : 1 ≤ d1) (hd13 : d1 ≤ 3) (hd21 : 1 ≤ d2) (hd23 : d2 ≤ 3)
    (hn1 : 1 ≤ n) (h2n : 2 * n < m) (hn_h : n < halfLen) (b : Bool) :
    let c1 : StarJoining.CenterKind := .qubit d1 hd11 hd13
    let c2 : StarJoining.CenterKind := .qubit d2 hd21 hd23
    let kArms := (d1 - 1) + (d2 - 1)
    let k_w := m - 2 * n
    let k_a := halfLen - n
    let A₁ := shortStarPiece c1 n hn1
    let A₂ := shortStarPiece c2 n hn1
    let A := prodPiece A₁ A₂
    let H_join := kronSum (A.H b) (pairRemCellsHam k_w kArms k_a + (pairRemConnList k_w kArms k_a).sum) +
      ∑ r : Fin (d1 + d2), ∑ β : Fin 3,
        (A.tip r β ⊗ₖ pairRemTips d1 d2 k_w k_a (by omega) (by omega) r β)
    let e := expPJoinEquiv hd11 hd13 hd21 hd23 h2n hn_h
    Matrix.reindex e e H_join =
      LoopExpansion.expPHam m (by omega) kArms (fun _ => halfLen) (fun _ => by omega)
        (pairArmSide d1 d2) (if b then 1 else 0) := by
  intro c1 c2 kArms k_w k_a A₁ A₂ A H_join e
  let σ := expPCellEquivP hd11 hd13 hd21 hd23 h2n hn_h
  have hσ_def : expPCellEquivP hd11 hd13 hd21 hd23 h2n hn_h = σ := rfl
  let cTot := LoopExpansion.expPCells m kArms (fun _ => halfLen)
  let S1 := StarJoining.StarIdx c1 (fun _ => n)
  let S2 := StarJoining.StarIdx c2 (fun _ => n)
  let Rem := PairRemIdx k_w kArms k_a
  let JIdx := (S1 × S2) × Rem
  have hre_add : ∀ X Y : Matrix JIdx JIdx ℂ,
      Matrix.reindex e e (X + Y) = Matrix.reindex e e X + Matrix.reindex e e Y := fun _ _ => by
    ext _ _; simp [Matrix.reindex_apply]
  have hre_mul : ∀ X Y : Matrix JIdx JIdx ℂ,
      Matrix.reindex e e (X * Y) = Matrix.reindex e e X * Matrix.reindex e e Y := fun X Y => by
    simp only [Matrix.reindex_apply]; exact (Matrix.submatrix_mul_equiv X Y e.symm e.symm e.symm).symm
  have hre_sum : ∀ {ι' : Type} [Fintype ι'] (f : ι' → Matrix JIdx JIdx ℂ),
      Matrix.reindex e e (∑ i : ι', f i) = ∑ i : ι', Matrix.reindex e e (f i) := fun f => by
    ext _ _; simp [Matrix.reindex_apply, Matrix.sum_apply]
  -- Helper: reindex single-qubit operator on center 0 or center 1:
  have hq0 : ∀ α : Fin 3,
      Matrix.reindex e e (((spinHalfComp α ⊗ₖ (1 : Matrix (StarJoining.StarNode c1 (fun _ => n) → CellIdx)
          (StarJoining.StarNode c1 (fun _ => n) → CellIdx) ℂ)) ⊗ₖ (1 : Matrix S2 S2 ℂ)) ⊗ₖ (1 : Matrix Rem Rem ℂ)) =
        LoopExpansion.freeSpinOp cTot 2 ⟨0, by omega⟩ α := fun α => by
    ext ⟨cL, qL⟩ ⟨cR, qR⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, LoopExpansion.freeSpinOp, Matrix.of_apply]
    have hpauli := congr_fun (congr_fun (pauli2_half_eq_spinHalfComp α) (qL 0)) (qR 0)
    simp only [Matrix.smul_apply, smul_eq_mul] at hpauli
    have hiff : ((fun p => cL (σ (Sum.inl (Sum.inl p)))) = (fun p => cR (σ (Sum.inl (Sum.inl p)))) ∧
        ((qL 1 = qR 1 ∧ (fun p : StarJoining.StarNode c2 (fun _ => n) =>
          if p.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr p)))) else cL (σ (Sum.inl (Sum.inr p)))) =
          (fun p => if p.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr p)))) else cR (σ (Sum.inl (Sum.inr p))))) ∧
        ((fun j => cL (σ (Sum.inr (Sum.inl j)))) = (fun j => cR (σ (Sum.inr (Sum.inl j)))) ∧
         (fun r j => cL (σ (Sum.inr (Sum.inr (r, j))))) = (fun r j => cR (σ (Sum.inr (Sum.inr (r, j)))))))) ↔
        (cL = cR ∧ ∀ y : Fin 2, y ≠ ⟨0, by omega⟩ → qL y = qR y) := by
      constructor
      · rintro ⟨h1, ⟨hq1, h2⟩, hw, ha⟩
        refine ⟨funext fun i => ?_, fun y hy => match y with
          | ⟨0, _⟩ => absurd rfl hy
          | ⟨1, _⟩ => hq1⟩
        rcases σ.surjective i with ⟨((p | p) | (j | ⟨r, j⟩)), rfl⟩
        · exact congrFun h1 p
        · have hp := congrFun h2 p
          by_cases h0 : p.1.val = 0
          · rw [ite_eq_left h0, ite_eq_left h0] at hp; exact tipSwapEquiv.injective hp
          · rw [ite_eq_right h0, ite_eq_right h0] at hp; exact hp
        · exact congrFun hw j
        · exact congrFun (congrFun ha r) j
      · rintro ⟨rfl, hq⟩
        exact ⟨rfl, ⟨hq ⟨1, by omega⟩ (Fin.ne_of_val_ne (by norm_num : (1 : ℕ) ≠ 0)), rfl⟩, rfl, rfl⟩
    dsimp only [e, expPJoinEquiv, Equiv.coe_fn_symm_mk]
    simp_rw [hσ_def]
    by_cases h : cL = cR ∧ ∀ y : Fin 2, y ≠ ⟨0, by omega⟩ → qL y = qR y
    · obtain ⟨h1, ⟨hq1, h2⟩, hw, ha⟩ := hiff.mpr h
      have hS2 : (⟨qL 1, fun p : StarJoining.StarNode c2 (fun _ => n) =>
            if p.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr p)))) else cL (σ (Sum.inl (Sum.inr p)))⟩ : S2) =
            ⟨qR 1, fun p => if p.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr p)))) else cR (σ (Sum.inl (Sum.inr p)))⟩ :=
        Prod.ext hq1 h2
      have hRem : (⟨fun j => cL (σ (Sum.inr (Sum.inl j))), fun r j => cL (σ (Sum.inr (Sum.inr (r, j))))⟩ : Rem) =
            ⟨fun j => cR (σ (Sum.inr (Sum.inl j))), fun r j => cR (σ (Sum.inr (Sum.inr (r, j))))⟩ :=
        Prod.ext hw ha
      rw [ite_eq_left h, ← hpauli, ite_eq_left h1, ite_eq_left hS2, ite_eq_left hRem]
      simp only [mul_one]; rfl
    · rw [ite_eq_right h]
      by_cases h1 : (fun p => cL (σ (Sum.inl (Sum.inl p)))) = (fun p => cR (σ (Sum.inl (Sum.inl p))))
      · by_cases h2 : (⟨qL 1, fun p : StarJoining.StarNode c2 (fun _ => n) =>
            if p.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr p)))) else cL (σ (Sum.inl (Sum.inr p)))⟩ : S2) =
            ⟨qR 1, fun p => if p.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr p)))) else cR (σ (Sum.inl (Sum.inr p)))⟩
        · have hrem : (⟨fun j => cL (σ (Sum.inr (Sum.inl j))), fun r j => cL (σ (Sum.inr (Sum.inr (r, j))))⟩ : Rem) ≠
              ⟨fun j => cR (σ (Sum.inr (Sum.inl j))), fun r j => cR (σ (Sum.inr (Sum.inr (r, j))))⟩ := fun hr =>
            h (hiff.mp ⟨h1, Prod.mk.inj h2, Prod.mk.inj hr⟩)
          rw [ite_eq_right hrem, mul_zero]
        · rw [ite_eq_right h2, mul_zero, zero_mul]
      · rw [ite_eq_right h1, mul_zero, zero_mul, zero_mul]
  have hq1 : ∀ α : Fin 3,
      Matrix.reindex e e (((1 : Matrix S1 S1 ℂ) ⊗ₖ
          (spinHalfComp α ⊗ₖ (1 : Matrix (StarJoining.StarNode c2 (fun _ => n) → CellIdx)
            (StarJoining.StarNode c2 (fun _ => n) → CellIdx) ℂ))) ⊗ₖ (1 : Matrix Rem Rem ℂ)) =
        LoopExpansion.freeSpinOp cTot 2 ⟨1, by omega⟩ α := fun α => by
    ext ⟨cL, qL⟩ ⟨cR, qR⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, LoopExpansion.freeSpinOp, Matrix.of_apply]
    have hpauli := congr_fun (congr_fun (pauli2_half_eq_spinHalfComp α) (qL 1)) (qR 1)
    simp only [Matrix.smul_apply, smul_eq_mul] at hpauli
    have hiff : ((qL 0 = qR 0 ∧ (fun p => cL (σ (Sum.inl (Sum.inl p)))) = (fun p => cR (σ (Sum.inl (Sum.inl p))))) ∧
        ((fun p : StarJoining.StarNode c2 (fun _ => n) =>
          if p.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr p)))) else cL (σ (Sum.inl (Sum.inr p)))) =
          (fun p => if p.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr p)))) else cR (σ (Sum.inl (Sum.inr p)))) ∧
        ((fun j => cL (σ (Sum.inr (Sum.inl j)))) = (fun j => cR (σ (Sum.inr (Sum.inl j)))) ∧
         (fun r j => cL (σ (Sum.inr (Sum.inr (r, j))))) = (fun r j => cR (σ (Sum.inr (Sum.inr (r, j)))))))) ↔
        (cL = cR ∧ ∀ y : Fin 2, y ≠ ⟨1, by omega⟩ → qL y = qR y) := by
      constructor
      · rintro ⟨⟨hq0', h1⟩, h2, hw, ha⟩
        refine ⟨funext fun i => ?_, fun y hy => match y with
          | ⟨0, _⟩ => hq0'
          | ⟨1, _⟩ => absurd rfl hy⟩
        rcases σ.surjective i with ⟨((p | p) | (j | ⟨r, j⟩)), rfl⟩
        · exact congrFun h1 p
        · have hp := congrFun h2 p
          by_cases h0 : p.1.val = 0
          · rw [ite_eq_left h0, ite_eq_left h0] at hp; exact tipSwapEquiv.injective hp
          · rw [ite_eq_right h0, ite_eq_right h0] at hp; exact hp
        · exact congrFun hw j
        · exact congrFun (congrFun ha r) j
      · rintro ⟨rfl, hq⟩
        exact ⟨⟨hq ⟨0, by omega⟩ (Fin.ne_of_val_ne (by norm_num : (0 : ℕ) ≠ 1)), rfl⟩, rfl, rfl, rfl⟩
    dsimp only [e, expPJoinEquiv, Equiv.coe_fn_symm_mk]
    simp_rw [hσ_def]
    by_cases h : cL = cR ∧ ∀ y : Fin 2, y ≠ ⟨1, by omega⟩ → qL y = qR y
    · obtain ⟨⟨hq0', h1⟩, h2, hw, ha⟩ := hiff.mpr h
      have hS1 : (⟨qL 0, fun p => cL (σ (Sum.inl (Sum.inl p)))⟩ : S1) = ⟨qR 0, fun p => cR (σ (Sum.inl (Sum.inl p)))⟩ :=
        Prod.ext hq0' h1
      have hRem : (⟨fun j => cL (σ (Sum.inr (Sum.inl j))), fun r j => cL (σ (Sum.inr (Sum.inr (r, j))))⟩ : Rem) =
            ⟨fun j => cR (σ (Sum.inr (Sum.inl j))), fun r j => cR (σ (Sum.inr (Sum.inr (r, j))))⟩ :=
        Prod.ext hw ha
      rw [ite_eq_left h, ← hpauli, ite_eq_left hS1, ite_eq_left h2, ite_eq_left hRem]
      simp only [mul_one, one_mul]; rfl
    · rw [ite_eq_right h]
      by_cases h1 : (⟨qL 0, fun p => cL (σ (Sum.inl (Sum.inl p)))⟩ : S1) = ⟨qR 0, fun p => cR (σ (Sum.inl (Sum.inl p)))⟩
      · by_cases h2 : (fun p : StarJoining.StarNode c2 (fun _ => n) =>
            if p.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr p)))) else cL (σ (Sum.inl (Sum.inr p)))) =
            (fun p => if p.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr p)))) else cR (σ (Sum.inl (Sum.inr p))))
        · have hrem : (⟨fun j => cL (σ (Sum.inr (Sum.inl j))), fun r j => cL (σ (Sum.inr (Sum.inr (r, j))))⟩ : Rem) ≠
              ⟨fun j => cR (σ (Sum.inr (Sum.inl j))), fun r j => cR (σ (Sum.inr (Sum.inr (r, j))))⟩ := fun hr =>
            h (hiff.mp ⟨Prod.mk.inj h1, h2, Prod.mk.inj hr⟩)
          rw [ite_eq_right hrem, mul_zero]
        · rw [ite_eq_right h2, mul_zero, mul_zero, zero_mul]
      · rw [ite_eq_right h1, zero_mul, zero_mul]
  -- Helper: reindex single-cell operator in each of the 4 blocks:
  have hcell_s1 : ∀ (p : StarJoining.StarNode c1 (fun _ => n)) (M : Matrix CellIdx CellIdx ℂ),
      Matrix.reindex e e ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ StarJoining.nodeOpAt p M) ⊗ₖ
          (1 : Matrix S2 S2 ℂ)) ⊗ₖ (1 : Matrix Rem Rem ℂ)) =
        LoopExpansion.sysCellOp cTot 2 (σ (Sum.inl (Sum.inl p))) M := fun p M => by
    ext ⟨cL, qL⟩ ⟨cR, qR⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, StarJoining.nodeOpAt, LoopExpansion.sysCellOp, cellOpAt, Matrix.of_apply]
    have hiff : ((qL 0 = qR 0 ∧ ∀ x, x ≠ p → cL (σ (Sum.inl (Sum.inl x))) = cR (σ (Sum.inl (Sum.inl x)))) ∧
        ((qL 1 = qR 1 ∧ (fun x : StarJoining.StarNode c2 (fun _ => n) =>
          if x.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr x)))) else cL (σ (Sum.inl (Sum.inr x)))) =
          (fun x => if x.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr x)))) else cR (σ (Sum.inl (Sum.inr x))))) ∧
        ((fun j => cL (σ (Sum.inr (Sum.inl j)))) = (fun j => cR (σ (Sum.inr (Sum.inl j)))) ∧
         (fun r j => cL (σ (Sum.inr (Sum.inr (r, j))))) = (fun r j => cR (σ (Sum.inr (Sum.inr (r, j)))))))) ↔
        (qL = qR ∧ ∀ i : Fin cTot, i ≠ σ (Sum.inl (Sum.inl p)) → cL i = cR i) := by
      constructor
      · rintro ⟨⟨hq0', h1⟩, ⟨hq1', h2⟩, hw, ha⟩
        refine ⟨funext fun y => match y with | ⟨0, _⟩ => hq0' | ⟨1, _⟩ => hq1', fun i hi => ?_⟩
        rcases σ.surjective i with ⟨((x | x) | (j | ⟨r, j⟩)), rfl⟩
        · exact h1 x (fun h => hi (by rw [h]))
        · have hx := congrFun h2 x
          by_cases h0 : x.1.val = 0
          · rw [ite_eq_left h0, ite_eq_left h0] at hx; exact tipSwapEquiv.injective hx
          · rw [ite_eq_right h0, ite_eq_right h0] at hx; exact hx
        · exact congrFun hw j
        · exact congrFun (congrFun ha r) j
      · rintro ⟨rfl, hc⟩
        refine ⟨⟨rfl, fun x hx => hc _ (fun h => hx (Sum.inl.inj (Sum.inl.inj (σ.injective h))))⟩,
          ⟨rfl, funext fun x => by
            have := hc (σ (Sum.inl (Sum.inr x))) (fun h => by have := σ.injective h; cases this)
            rw [this]⟩,
          funext fun j => hc (σ (Sum.inr (Sum.inl j))) (fun h => by have := σ.injective h; cases this),
          funext fun r => funext fun j => hc (σ (Sum.inr (Sum.inr (r, j)))) (fun h => by have := σ.injective h; cases this)⟩
    dsimp only [e, expPJoinEquiv, Equiv.coe_fn_symm_mk]
    simp_rw [hσ_def]
    by_cases h : qL = qR ∧ ∀ i : Fin cTot, i ≠ σ (Sum.inl (Sum.inl p)) → cL i = cR i
    · obtain ⟨⟨hq0', h1⟩, ⟨hq1', h2⟩, hw, ha⟩ := hiff.mpr h
      have hS2 : (⟨qL 1, fun x : StarJoining.StarNode c2 (fun _ => n) =>
            if x.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr x)))) else cL (σ (Sum.inl (Sum.inr x)))⟩ : S2) =
            ⟨qR 1, fun x => if x.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr x)))) else cR (σ (Sum.inl (Sum.inr x)))⟩ :=
        Prod.ext hq1' h2
      have hRem : (⟨fun j => cL (σ (Sum.inr (Sum.inl j))), fun r j => cL (σ (Sum.inr (Sum.inr (r, j))))⟩ : Rem) =
            ⟨fun j => cR (σ (Sum.inr (Sum.inl j))), fun r j => cR (σ (Sum.inr (Sum.inr (r, j))))⟩ :=
        Prod.ext hw ha
      rw [ite_eq_left h.1, ite_eq_left h.2]
      split_ifs
      · simp only [hq0', ↓reduceIte, one_mul, mul_one]
      · exact absurd hq0' ‹_›
    · have hrhs : (if qL = qR then if ∀ i : Fin cTot, i ≠ σ (Sum.inl (Sum.inl p)) → cL i = cR i then
          M (cL (σ (Sum.inl (Sum.inl p)))) (cR (σ (Sum.inl (Sum.inl p)))) else 0 else 0) = 0 := by
        by_cases h1 : qL = qR
        · rw [ite_eq_left h1, ite_eq_right (fun h2 => h ⟨h1, h2⟩)]
        · rw [ite_eq_right h1]
      rw [hrhs]
      by_cases ha : qL 0 = qR 0
      · by_cases hb : ∀ x, x ≠ p → cL (σ (Sum.inl (Sum.inl x))) = cR (σ (Sum.inl (Sum.inl x)))
        · by_cases hc : (⟨qL 1, fun x : StarJoining.StarNode c2 (fun _ => n) =>
              if x.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr x)))) else cL (σ (Sum.inl (Sum.inr x)))⟩ : S2) =
              ⟨qR 1, fun x => if x.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr x)))) else cR (σ (Sum.inl (Sum.inr x)))⟩
          · have hrem : (⟨fun j => cL (σ (Sum.inr (Sum.inl j))), fun r j => cL (σ (Sum.inr (Sum.inr (r, j))))⟩ : Rem) ≠
                ⟨fun j => cR (σ (Sum.inr (Sum.inl j))), fun r j => cR (σ (Sum.inr (Sum.inr (r, j))))⟩ := fun hr =>
              h (hiff.mp ⟨⟨ha, hb⟩, Prod.mk.inj hc, Prod.mk.inj hr⟩)
            rw [ite_eq_right hrem, mul_zero]
          · rw [ite_eq_right hc, mul_zero, zero_mul]
        · rw [ite_eq_right hb, mul_zero, zero_mul, zero_mul]
      · simp only [ha, ↓reduceIte, zero_mul]
  have hcell_s2 : ∀ (p : StarJoining.StarNode c2 (fun _ => n)) (M : Matrix CellIdx CellIdx ℂ),
      Matrix.reindex e e (((1 : Matrix S1 S1 ℂ) ⊗ₖ
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ StarJoining.nodeOpAt p M)) ⊗ₖ (1 : Matrix Rem Rem ℂ)) =
        LoopExpansion.sysCellOp cTot 2 (σ (Sum.inl (Sum.inr p)))
          (if p.1.val = 0 then tipSwapMat * M * tipSwapMat else M) := fun p M => by
    ext ⟨cL, qL⟩ ⟨cR, qR⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, StarJoining.nodeOpAt, LoopExpansion.sysCellOp, cellOpAt, Matrix.of_apply]
    have hiff : ((qL 0 = qR 0 ∧ (fun x => cL (σ (Sum.inl (Sum.inl x)))) = (fun x => cR (σ (Sum.inl (Sum.inl x))))) ∧
        ((qL 1 = qR 1 ∧ ∀ x : StarJoining.StarNode c2 (fun _ => n), x ≠ p →
          (if x.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr x)))) else cL (σ (Sum.inl (Sum.inr x)))) =
          (if x.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr x)))) else cR (σ (Sum.inl (Sum.inr x))))) ∧
        ((fun j => cL (σ (Sum.inr (Sum.inl j)))) = (fun j => cR (σ (Sum.inr (Sum.inl j)))) ∧
         (fun r j => cL (σ (Sum.inr (Sum.inr (r, j))))) = (fun r j => cR (σ (Sum.inr (Sum.inr (r, j)))))))) ↔
        (qL = qR ∧ ∀ i : Fin cTot, i ≠ σ (Sum.inl (Sum.inr p)) → cL i = cR i) := by
      constructor
      · rintro ⟨⟨hq0', h1⟩, ⟨hq1', h2⟩, hw, ha⟩
        refine ⟨funext fun y => match y with | ⟨0, _⟩ => hq0' | ⟨1, _⟩ => hq1', fun i hi => ?_⟩
        rcases σ.surjective i with ⟨((x | x) | (j | ⟨r, j⟩)), rfl⟩
        · exact congrFun h1 x
        · have hx := h2 x (fun h => hi (by rw [h]))
          by_cases h0 : x.1.val = 0
          · rw [ite_eq_left h0, ite_eq_left h0] at hx; exact tipSwapEquiv.injective hx
          · rw [ite_eq_right h0, ite_eq_right h0] at hx; exact hx
        · exact congrFun hw j
        · exact congrFun (congrFun ha r) j
      · rintro ⟨rfl, hc⟩
        refine ⟨⟨rfl, funext fun x => hc (σ (Sum.inl (Sum.inl x))) (fun h => by have := σ.injective h; cases this)⟩,
          ⟨rfl, fun x hx => by
            have := hc (σ (Sum.inl (Sum.inr x))) (fun h => hx (Sum.inr.inj (Sum.inl.inj (σ.injective h))))
            rw [this]⟩,
          funext fun j => hc (σ (Sum.inr (Sum.inl j))) (fun h => by have := σ.injective h; cases this),
          funext fun r => funext fun j => hc (σ (Sum.inr (Sum.inr (r, j)))) (fun h => by have := σ.injective h; cases this)⟩
    dsimp only [e, expPJoinEquiv, Equiv.coe_fn_symm_mk]
    simp_rw [hσ_def]
    by_cases h : qL = qR ∧ ∀ i : Fin cTot, i ≠ σ (Sum.inl (Sum.inr p)) → cL i = cR i
    · obtain ⟨⟨hq0', h1⟩, ⟨hq1', h2⟩, hw, ha⟩ := hiff.mpr h
      have hS1 : (⟨qL 0, fun x => cL (σ (Sum.inl (Sum.inl x)))⟩ : S1) = ⟨qR 0, fun x => cR (σ (Sum.inl (Sum.inl x)))⟩ :=
        Prod.ext hq0' h1
      have hRem : (⟨fun j => cL (σ (Sum.inr (Sum.inl j))), fun r j => cL (σ (Sum.inr (Sum.inr (r, j))))⟩ : Rem) =
            ⟨fun j => cR (σ (Sum.inr (Sum.inl j))), fun r j => cR (σ (Sum.inr (Sum.inr (r, j))))⟩ :=
        Prod.ext hw ha
      rw [ite_eq_left h.1, ite_eq_left h.2]
      have hM : M (if p.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr p)))) else cL (σ (Sum.inl (Sum.inr p))))
            (if p.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr p)))) else cR (σ (Sum.inl (Sum.inr p)))) =
          (if p.1.val = 0 then tipSwapMat * M * tipSwapMat else M)
            (cL (σ (Sum.inl (Sum.inr p)))) (cR (σ (Sum.inl (Sum.inr p)))) := by
        by_cases hp0 : p.1.val = 0
        · rw [ite_eq_left hp0, ite_eq_left hp0, ite_eq_left hp0, tipSwapEquiv_conj_entry M]
        · rw [ite_eq_right hp0, ite_eq_right hp0, ite_eq_right hp0]
      split_ifs
      · simp only [hq1', ↓reduceIte, hM, one_mul, mul_one]
      all_goals first | exact absurd hS1 ‹_› | exact absurd hq1' ‹_›
    · have hrhs : (if qL = qR then if ∀ i : Fin cTot, i ≠ σ (Sum.inl (Sum.inr p)) → cL i = cR i then
          (if p.1.val = 0 then tipSwapMat * M * tipSwapMat else M)
            (cL (σ (Sum.inl (Sum.inr p)))) (cR (σ (Sum.inl (Sum.inr p)))) else 0 else 0) = 0 := by
        by_cases h1 : qL = qR
        · rw [ite_eq_left h1, ite_eq_right (fun h2 => h ⟨h1, h2⟩)]
        · rw [ite_eq_right h1]
      rw [hrhs]
      by_cases h1 : (⟨qL 0, fun x => cL (σ (Sum.inl (Sum.inl x)))⟩ : S1) = ⟨qR 0, fun x => cR (σ (Sum.inl (Sum.inl x)))⟩
      · by_cases hq1' : qL 1 = qR 1
        · by_cases h2 : ∀ x : StarJoining.StarNode c2 (fun _ => n), x ≠ p →
              (if x.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr x)))) else cL (σ (Sum.inl (Sum.inr x)))) =
              (if x.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr x)))) else cR (σ (Sum.inl (Sum.inr x))))
          · have hrem : (⟨fun j => cL (σ (Sum.inr (Sum.inl j))), fun r j => cL (σ (Sum.inr (Sum.inr (r, j))))⟩ : Rem) ≠
                ⟨fun j => cR (σ (Sum.inr (Sum.inl j))), fun r j => cR (σ (Sum.inr (Sum.inr (r, j))))⟩ := fun hr =>
              h (hiff.mp ⟨Prod.mk.inj h1, ⟨hq1', h2⟩, Prod.mk.inj hr⟩)
            rw [ite_eq_right hrem, mul_zero]
          · rw [ite_eq_right h2, mul_zero, mul_zero, zero_mul]
        · simp only [hq1', ↓reduceIte, zero_mul, mul_zero]
      · rw [ite_eq_right h1, zero_mul, zero_mul]
  have hcell_w : ∀ (j : Fin k_w) (M : Matrix CellIdx CellIdx ℂ),
      Matrix.reindex e e ((1 : Matrix (S1 × S2) (S1 × S2) ℂ) ⊗ₖ
          (cellOpAt k_w j M ⊗ₖ (1 : Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ))) =
        LoopExpansion.sysCellOp cTot 2 (σ (Sum.inr (Sum.inl j))) M := fun j M => by
    ext ⟨cL, qL⟩ ⟨cR, qR⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, LoopExpansion.sysCellOp, cellOpAt, Matrix.of_apply]
    have hiff : (((qL 0 = qR 0 ∧ (fun x => cL (σ (Sum.inl (Sum.inl x)))) = (fun x => cR (σ (Sum.inl (Sum.inl x))))) ∧
        (qL 1 = qR 1 ∧ (fun x : StarJoining.StarNode c2 (fun _ => n) =>
          if x.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr x)))) else cL (σ (Sum.inl (Sum.inr x)))) =
          (fun x => if x.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr x)))) else cR (σ (Sum.inl (Sum.inr x)))))) ∧
        ((∀ j' : Fin k_w, j' ≠ j → cL (σ (Sum.inr (Sum.inl j'))) = cR (σ (Sum.inr (Sum.inl j')))) ∧
         (fun r j' => cL (σ (Sum.inr (Sum.inr (r, j'))))) = (fun r j' => cR (σ (Sum.inr (Sum.inr (r, j'))))))) ↔
        (qL = qR ∧ ∀ i : Fin cTot, i ≠ σ (Sum.inr (Sum.inl j)) → cL i = cR i) := by
      constructor
      · rintro ⟨⟨⟨hq0', h1⟩, ⟨hq1', h2⟩⟩, hw, ha⟩
        refine ⟨funext fun y => match y with | ⟨0, _⟩ => hq0' | ⟨1, _⟩ => hq1', fun i hi => ?_⟩
        rcases σ.surjective i with ⟨((x | x) | (j' | ⟨r, j'⟩)), rfl⟩
        · exact congrFun h1 x
        · have hx := congrFun h2 x
          by_cases h0 : x.1.val = 0
          · rw [ite_eq_left h0, ite_eq_left h0] at hx; exact tipSwapEquiv.injective hx
          · rw [ite_eq_right h0, ite_eq_right h0] at hx; exact hx
        · exact hw j' (fun h => hi (by rw [h]))
        · exact congrFun (congrFun ha r) j'
      · rintro ⟨rfl, hc⟩
        refine ⟨⟨⟨rfl, funext fun x => hc (σ (Sum.inl (Sum.inl x))) (fun h => by have := σ.injective h; cases this)⟩,
          ⟨rfl, funext fun x => by
            have := hc (σ (Sum.inl (Sum.inr x))) (fun h => by have := σ.injective h; cases this)
            rw [this]⟩⟩,
          fun j' hj' => hc _ (fun h => hj' (Sum.inl.inj (Sum.inr.inj (σ.injective h)))),
          funext fun r => funext fun j' => hc (σ (Sum.inr (Sum.inr (r, j')))) (fun h => by have := σ.injective h; cases this)⟩
    dsimp only [e, expPJoinEquiv, Equiv.coe_fn_symm_mk]
    simp_rw [hσ_def]
    by_cases h : qL = qR ∧ ∀ i : Fin cTot, i ≠ σ (Sum.inr (Sum.inl j)) → cL i = cR i
    · obtain ⟨⟨⟨hq0', h1⟩, ⟨hq1', h2⟩⟩, hw, ha⟩ := hiff.mpr h
      have hS : ((⟨qL 0, fun x => cL (σ (Sum.inl (Sum.inl x)))⟩,
            ⟨qL 1, fun x : StarJoining.StarNode c2 (fun _ => n) =>
              if x.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr x)))) else cL (σ (Sum.inl (Sum.inr x)))⟩) : S1 × S2) =
          (⟨qR 0, fun x => cR (σ (Sum.inl (Sum.inl x)))⟩,
            ⟨qR 1, fun x => if x.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr x)))) else cR (σ (Sum.inl (Sum.inr x)))⟩) :=
        Prod.ext (Prod.ext hq0' h1) (Prod.ext hq1' h2)
      rw [ite_eq_left h.1, ite_eq_left h.2, ite_eq_left hS, ite_eq_left hw, ite_eq_left ha]
      ring
    · have hrhs : (if qL = qR then if ∀ i : Fin cTot, i ≠ σ (Sum.inr (Sum.inl j)) → cL i = cR i then
          M (cL (σ (Sum.inr (Sum.inl j)))) (cR (σ (Sum.inr (Sum.inl j)))) else 0 else 0) = 0 := by
        by_cases h1 : qL = qR
        · rw [ite_eq_left h1, ite_eq_right (fun h2 => h ⟨h1, h2⟩)]
        · rw [ite_eq_right h1]
      rw [hrhs]
      by_cases hS : ((⟨qL 0, fun x => cL (σ (Sum.inl (Sum.inl x)))⟩,
            ⟨qL 1, fun x : StarJoining.StarNode c2 (fun _ => n) =>
              if x.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr x)))) else cL (σ (Sum.inl (Sum.inr x)))⟩) : S1 × S2) =
          (⟨qR 0, fun x => cR (σ (Sum.inl (Sum.inl x)))⟩,
            ⟨qR 1, fun x => if x.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr x)))) else cR (σ (Sum.inl (Sum.inr x)))⟩)
      · by_cases hw : ∀ j' : Fin k_w, j' ≠ j → cL (σ (Sum.inr (Sum.inl j'))) = cR (σ (Sum.inr (Sum.inl j')))
        · have ha : (fun r j' => cL (σ (Sum.inr (Sum.inr (r, j'))))) ≠ (fun r j' => cR (σ (Sum.inr (Sum.inr (r, j'))))) := fun ha' =>
            h (hiff.mp ⟨⟨Prod.mk.inj (Prod.mk.inj hS).1, Prod.mk.inj (Prod.mk.inj hS).2⟩, hw, ha'⟩)
          rw [ite_eq_right ha, mul_zero, mul_zero]
        · rw [ite_eq_right hw, zero_mul, mul_zero]
      · rw [ite_eq_right hS, zero_mul]
  have hcell_a : ∀ (r : Fin kArms) (j : Fin k_a) (M : Matrix CellIdx CellIdx ℂ),
      Matrix.reindex e e ((1 : Matrix (S1 × S2) (S1 × S2) ℂ) ⊗ₖ
          ((1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ piOpAt r (cellOpAt k_a j M))) =
        LoopExpansion.sysCellOp cTot 2 (σ (Sum.inr (Sum.inr (r, j)))) M := fun r j M => by
    ext ⟨cL, qL⟩ ⟨cR, qR⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, piOpAt, LoopExpansion.sysCellOp, cellOpAt, Matrix.of_apply]
    have hiff : (((qL 0 = qR 0 ∧ (fun x => cL (σ (Sum.inl (Sum.inl x)))) = (fun x => cR (σ (Sum.inl (Sum.inl x))))) ∧
        (qL 1 = qR 1 ∧ (fun x : StarJoining.StarNode c2 (fun _ => n) =>
          if x.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr x)))) else cL (σ (Sum.inl (Sum.inr x)))) =
          (fun x => if x.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr x)))) else cR (σ (Sum.inl (Sum.inr x)))))) ∧
        ((fun j' => cL (σ (Sum.inr (Sum.inl j')))) = (fun j' => cR (σ (Sum.inr (Sum.inl j')))) ∧
         ((∀ r' : Fin kArms, r' ≠ r → (fun j' => cL (σ (Sum.inr (Sum.inr (r', j'))))) = (fun j' => cR (σ (Sum.inr (Sum.inr (r', j')))))) ∧
          ∀ j' : Fin k_a, j' ≠ j → cL (σ (Sum.inr (Sum.inr (r, j')))) = cR (σ (Sum.inr (Sum.inr (r, j'))))))) ↔
        (qL = qR ∧ ∀ i : Fin cTot, i ≠ σ (Sum.inr (Sum.inr (r, j))) → cL i = cR i) := by
      constructor
      · rintro ⟨⟨⟨hq0', h1⟩, ⟨hq1', h2⟩⟩, hw, hr', hj'⟩
        refine ⟨funext fun y => match y with | ⟨0, _⟩ => hq0' | ⟨1, _⟩ => hq1', fun i hi => ?_⟩
        rcases σ.surjective i with ⟨((x | x) | (j₀ | ⟨r₀, j₀⟩)), rfl⟩
        · exact congrFun h1 x
        · have hx := congrFun h2 x
          by_cases h0 : x.1.val = 0
          · rw [ite_eq_left h0, ite_eq_left h0] at hx; exact tipSwapEquiv.injective hx
          · rw [ite_eq_right h0, ite_eq_right h0] at hx; exact hx
        · exact congrFun hw j₀
        · by_cases hrr : r₀ = r
          · subst hrr; exact hj' j₀ (fun h => hi (by rw [h]))
          · exact congrFun (hr' r₀ hrr) j₀
      · rintro ⟨rfl, hc⟩
        refine ⟨⟨⟨rfl, funext fun x => hc (σ (Sum.inl (Sum.inl x))) (fun h => by have := σ.injective h; cases this)⟩,
          ⟨rfl, funext fun x => by
            have := hc (σ (Sum.inl (Sum.inr x))) (fun h => by have := σ.injective h; cases this)
            rw [this]⟩⟩,
          funext fun j₀ => hc (σ (Sum.inr (Sum.inl j₀))) (fun h => by have := σ.injective h; cases this),
          fun r₀ hr₀ => funext fun j₀ => hc (σ (Sum.inr (Sum.inr (r₀, j₀))))
            (fun h => hr₀ (congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj (σ.injective h))))),
          fun j₀ hj₀ => hc (σ (Sum.inr (Sum.inr (r, j₀))))
            (fun h => hj₀ (congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj (σ.injective h)))))⟩
    dsimp only [e, expPJoinEquiv, Equiv.coe_fn_symm_mk]
    simp_rw [hσ_def]
    by_cases h : qL = qR ∧ ∀ i : Fin cTot, i ≠ σ (Sum.inr (Sum.inr (r, j))) → cL i = cR i
    · obtain ⟨⟨⟨hq0', h1⟩, ⟨hq1', h2⟩⟩, hw, hr', hj'⟩ := hiff.mpr h
      have hS : ((⟨qL 0, fun x => cL (σ (Sum.inl (Sum.inl x)))⟩,
            ⟨qL 1, fun x : StarJoining.StarNode c2 (fun _ => n) =>
              if x.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr x)))) else cL (σ (Sum.inl (Sum.inr x)))⟩) : S1 × S2) =
          (⟨qR 0, fun x => cR (σ (Sum.inl (Sum.inl x)))⟩,
            ⟨qR 1, fun x => if x.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr x)))) else cR (σ (Sum.inl (Sum.inr x)))⟩) :=
        Prod.ext (Prod.ext hq0' h1) (Prod.ext hq1' h2)
      rw [ite_eq_left h.1, ite_eq_left h.2, ite_eq_left hS, ite_eq_left hw, ite_eq_left hr', ite_eq_left hj']
      ring
    · have hrhs : (if qL = qR then if ∀ i : Fin cTot, i ≠ σ (Sum.inr (Sum.inr (r, j))) → cL i = cR i then
          M (cL (σ (Sum.inr (Sum.inr (r, j))))) (cR (σ (Sum.inr (Sum.inr (r, j))))) else 0 else 0) = 0 := by
        by_cases h1 : qL = qR
        · rw [ite_eq_left h1, ite_eq_right (fun h2 => h ⟨h1, h2⟩)]
        · rw [ite_eq_right h1]
      rw [hrhs]
      by_cases hS : ((⟨qL 0, fun x => cL (σ (Sum.inl (Sum.inl x)))⟩,
            ⟨qL 1, fun x : StarJoining.StarNode c2 (fun _ => n) =>
              if x.1.val = 0 then tipSwapEquiv (cL (σ (Sum.inl (Sum.inr x)))) else cL (σ (Sum.inl (Sum.inr x)))⟩) : S1 × S2) =
          (⟨qR 0, fun x => cR (σ (Sum.inl (Sum.inl x)))⟩,
            ⟨qR 1, fun x => if x.1.val = 0 then tipSwapEquiv (cR (σ (Sum.inl (Sum.inr x)))) else cR (σ (Sum.inl (Sum.inr x)))⟩)
      · by_cases hw : (fun j' => cL (σ (Sum.inr (Sum.inl j')))) = (fun j' => cR (σ (Sum.inr (Sum.inl j'))))
        · by_cases hr' : ∀ r' : Fin kArms, r' ≠ r → (fun j' => cL (σ (Sum.inr (Sum.inr (r', j'))))) = (fun j' => cR (σ (Sum.inr (Sum.inr (r', j')))))
          · have hj' : ¬ ∀ j' : Fin k_a, j' ≠ j → cL (σ (Sum.inr (Sum.inr (r, j')))) = cR (σ (Sum.inr (Sum.inr (r, j')))) := fun hj =>
              h (hiff.mp ⟨⟨Prod.mk.inj (Prod.mk.inj hS).1, Prod.mk.inj (Prod.mk.inj hS).2⟩, hw, hr', hj⟩)
            rw [ite_eq_left hr', ite_eq_right hj', mul_zero, mul_zero]
          · rw [ite_eq_right hr', mul_zero, mul_zero]
        · rw [ite_eq_right hw, zero_mul, mul_zero]
      · rw [ite_eq_right hS, zero_mul]
  -- Helper: `sysConn i j` for `Matrix.of (if p1.2 = p2.2 then chainConnector cTot i j p1.1 p2.1 else 0)`:
  let sysConn : Fin cTot → Fin cTot → Matrix (LoopExpansion.SysPhys cTot 2) (LoopExpansion.SysPhys cTot 2) ℂ :=
    fun i j => Matrix.of fun p₁ p₂ => if p₁.2 = p₂.2 then chainConnector cTot i j p₁.1 p₂.1 else 0
  have hsysConn_eq : ∀ i j : Fin cTot,
      sysConn i j = ∑ α : Fin 3, LoopExpansion.sysCellOp cTot 2 i (rightTipOp α) *
        LoopExpansion.sysCellOp cTot 2 j (leftTipOp α) := fun i j => by
    ext ⟨cL, qL⟩ ⟨cR, qR⟩
    simp only [sysConn, Matrix.of_apply, chainConnector, Matrix.sum_apply, Matrix.mul_apply,
      LoopExpansion.sysCellOp, Fintype.sum_prod_type]
    by_cases hq : qL = qR
    · subst hq; rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun cM _ => ?_
      rw [Finset.sum_eq_single qL]
      · simp
      · intro qM _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hq]
      refine (Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun cM _ =>
        Finset.sum_eq_zero fun qM _ => ?_).symm
      by_cases h1 : qL = qM
      · subst h1; simp [hq]
      · simp [h1]
  have hsysCell_comm : ∀ {i j : Fin cTot} (_hne : i ≠ j) (M N : Matrix CellIdx CellIdx ℂ),
      LoopExpansion.sysCellOp cTot 2 i M * LoopExpansion.sysCellOp cTot 2 j N =
        LoopExpansion.sysCellOp cTot 2 j N * LoopExpansion.sysCellOp cTot 2 i M := fun {i j} hne M N => by
    ext ⟨cL, qL⟩ ⟨cR, qR⟩
    simp only [Matrix.mul_apply, LoopExpansion.sysCellOp, Matrix.of_apply, Fintype.sum_prod_type]
    by_cases hq : qL = qR
    · subst hq
      have h1 : ∀ X Y : Matrix (ChainIdx cTot) (ChainIdx cTot) ℂ,
          ∑ cM : ChainIdx cTot, ∑ qM : Fin 2 → Fin 2,
            (if qL = qM then X cL cM else 0) * (if qM = qL then Y cM cR else 0) = (X * Y) cL cR := fun X Y => by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun cM _ => ?_
        rw [Finset.sum_eq_single qL]
        · simp
        · intro qM _ hne'; simp [hne'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h1]
      exact congr_fun (congr_fun (cellOpAt_comm_ne hne M N) cL) cR
    · have h0 : ∀ X Y : Matrix (ChainIdx cTot) (ChainIdx cTot) ℂ,
          ∑ cM : ChainIdx cTot, ∑ qM : Fin 2 → Fin 2,
            (if qL = qM then X cL cM else 0) * (if qM = qR then Y cM cR else 0) = 0 := fun X Y =>
        Finset.sum_eq_zero fun cM _ => Finset.sum_eq_zero fun qM _ => by
          by_cases h1 : qL = qM
          · subst h1; simp [hq]
          · simp [h1]
      rw [h0, h0]
  -- Distribute `kron` sums:
  have hkr_sumL : ∀ {α β ι' : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Fintype ι']
      (f : ι' → Matrix α α ℂ), (∑ i : ι', f i) ⊗ₖ (1 : Matrix β β ℂ) = ∑ i : ι', f i ⊗ₖ (1 : Matrix β β ℂ) := fun f => by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  have hkr_sumR : ∀ {α β ι' : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Fintype ι']
      (f : ι' → Matrix β β ℂ), (1 : Matrix α α ℂ) ⊗ₖ (∑ i : ι', f i) = ∑ i : ι', (1 : Matrix α α ℂ) ⊗ₖ f i := fun f => by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  -- Evaluate the 4 pieces of `Matrix.reindex e e H_join`:
  -- (1) Star 1 Hamiltonian:
  have hpartS1 : Matrix.reindex e e ((A₁.H b ⊗ₖ (1 : Matrix S2 S2 ℂ)) ⊗ₖ (1 : Matrix Rem Rem ℂ)) =
      (∑ p : StarJoining.StarNode c1 (fun _ => n), LoopExpansion.sysCellOp cTot 2 (σ (Sum.inl (Sum.inl p))) cellHam) +
      (∑ r : Fin d1, ∑ j : Fin (n - 1),
        sysConn (σ (Sum.inl (Sum.inl ⟨r, ⟨j.val, by dsimp; omega⟩⟩)))
          (σ (Sum.inl (Sum.inl ⟨r, ⟨j.val + 1, by dsimp; omega⟩⟩)))) +
      (if b then
        LoopExpansion.freeLeftConnector cTot 2 ⟨0, by omega⟩ (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨0, by omega⟩) +
        ∑ i : Fin (d1 - 1), LoopExpansion.freeLeftConnector cTot 2 ⟨0, by omega⟩
          (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) ⟨i.val, by omega⟩ ⟨0, by omega⟩)
      else 0) := by
    change Matrix.reindex e e ((StarJoining.starHam c1 b (fun _ => n) (fun _ => hn1) ⊗ₖ (1 : Matrix S2 S2 ℂ)) ⊗ₖ
      (1 : Matrix Rem Rem ℂ)) = _
    unfold StarJoining.starHam StarJoining.segChainHam StarJoining.nodeBond StarJoining.sideTipOp
    simp only [↓reduceIte, Bool.false_eq_true]
    have hcore0 : c1.coreHam = 0 := rfl
    rw [hcore0, kronSum, Matrix.zero_kronecker, zero_add,
      Matrix.add_kronecker, Matrix.add_kronecker, hre_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_add_distrib, Matrix.kronecker_add, Matrix.add_kronecker, Matrix.add_kronecker, hre_add,
        hkr_sumR, hkr_sumL, hkr_sumL, hre_sum, hkr_sumR, hkr_sumL, hkr_sumL, hre_sum]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r _ => ?_)
      · rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hkr_sumR, hkr_sumL, hkr_sumL, hre_sum]
        exact Finset.sum_congr rfl fun j _ => hcell_s1 ⟨r, j⟩ cellHam
      · rw [hkr_sumR, hkr_sumL, hkr_sumL, hre_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hkr_sumR, hkr_sumL, hkr_sumL, hre_sum, hsysConn_eq]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hm1 : (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
              (StarJoining.nodeOpAt (⟨r, ⟨j.val, by dsimp; omega⟩⟩ : StarJoining.StarNode c1 (fun _ => n)) (rightTipOp α) *
               StarJoining.nodeOpAt (⟨r, ⟨j.val + 1, by dsimp; omega⟩⟩ : StarJoining.StarNode c1 (fun _ => n)) (leftTipOp α))) ⊗ₖ
            (1 : Matrix S2 S2 ℂ)) ⊗ₖ (1 : Matrix Rem Rem ℂ) =
            ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
              StarJoining.nodeOpAt (⟨r, ⟨j.val, by dsimp; omega⟩⟩ : StarJoining.StarNode c1 (fun _ => n)) (rightTipOp α)) ⊗ₖ
              (1 : Matrix S2 S2 ℂ)) ⊗ₖ (1 : Matrix Rem Rem ℂ)) *
            ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
              StarJoining.nodeOpAt (⟨r, ⟨j.val + 1, by dsimp; omega⟩⟩ : StarJoining.StarNode c1 (fun _ => n)) (leftTipOp α)) ⊗ₖ
              (1 : Matrix S2 S2 ℂ)) ⊗ₖ (1 : Matrix Rem Rem ℂ)) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
        rw [hm1, hre_mul, hcell_s1, hcell_s1]
    · cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Matrix.zero_kronecker]
        ext _ _; simp [Matrix.reindex_apply]
      | true =>
        simp only [↓reduceIte]
        rw [hkr_sumL, hkr_sumL, hre_sum]
        have hterm : ∀ r : Fin c1.deg,
            Matrix.reindex e e (((∑ α : Fin 3, c1.coreTipOp r α ⊗ₖ
              StarJoining.nodeOpAt (⟨r, ⟨0, by dsimp; omega⟩⟩ : StarJoining.StarNode c1 (fun _ => n)) (leftTipOp α)) ⊗ₖ
              (1 : Matrix S2 S2 ℂ)) ⊗ₖ (1 : Matrix Rem Rem ℂ)) =
            LoopExpansion.freeLeftConnector cTot 2 ⟨0, by omega⟩ (σ (Sum.inl (Sum.inl ⟨r, ⟨0, by dsimp; omega⟩⟩))) := fun r => by
          rw [hkr_sumL, hkr_sumL, hre_sum]; unfold LoopExpansion.freeLeftConnector
          refine Finset.sum_congr rfl fun α _ => ?_
          have hm1 : ((c1.coreTipOp r α ⊗ₖ StarJoining.nodeOpAt (⟨r, ⟨0, by dsimp; omega⟩⟩ : StarJoining.StarNode c1 (fun _ => n)) (leftTipOp α)) ⊗ₖ
                (1 : Matrix S2 S2 ℂ)) ⊗ₖ (1 : Matrix Rem Rem ℂ) =
              (((spinHalfComp α ⊗ₖ (1 : Matrix (StarJoining.StarNode c1 (fun _ => n) → CellIdx)
                (StarJoining.StarNode c1 (fun _ => n) → CellIdx) ℂ)) ⊗ₖ
                (1 : Matrix S2 S2 ℂ)) ⊗ₖ (1 : Matrix Rem Rem ℂ)) *
              ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ StarJoining.nodeOpAt (⟨r, ⟨0, by dsimp; omega⟩⟩ : StarJoining.StarNode c1 (fun _ => n)) (leftTipOp α)) ⊗ₖ
                (1 : Matrix S2 S2 ℂ)) ⊗ₖ (1 : Matrix Rem Rem ℂ)) := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
              Matrix.mul_one, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]; rfl
          rw [hm1, hre_mul, hq0 α, hcell_s1]
        rw [Finset.sum_congr rfl fun r _ => hterm r]
        have hsplit : (∑ r : Fin d1, LoopExpansion.freeLeftConnector cTot 2 ⟨0, by omega⟩
            (σ (Sum.inl (Sum.inl ⟨r, ⟨0, by dsimp; omega⟩⟩)))) =
            LoopExpansion.freeLeftConnector cTot 2 ⟨0, by omega⟩
              (σ (Sum.inl (Sum.inl ⟨⟨0, by dsimp [c1, StarJoining.CenterKind.deg]; omega⟩, ⟨0, by dsimp; omega⟩⟩))) +
            ∑ i : Fin (d1 - 1), LoopExpansion.freeLeftConnector cTot 2 ⟨0, by omega⟩
              (σ (Sum.inl (Sum.inl ⟨⟨1 + i.val, by dsimp [c1, StarJoining.CenterKind.deg]; omega⟩, ⟨0, by dsimp; omega⟩⟩))) :=
          sum_fin_split_head hd11 (fun r : Fin d1 => LoopExpansion.freeLeftConnector cTot 2 ⟨0, by omega⟩
            (σ (Sum.inl (Sum.inl ⟨r, ⟨0, by dsimp; omega⟩⟩))))
        change (∑ r : Fin d1, LoopExpansion.freeLeftConnector cTot 2 ⟨0, by omega⟩
            (σ (Sum.inl (Sum.inl ⟨r, ⟨0, by dsimp; omega⟩⟩)))) = _
        rw [hsplit]
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
        · refine congrArg (LoopExpansion.freeLeftConnector cTot 2 ⟨0, by omega⟩) ?_
          dsimp only [σ, expPCellEquivP, expPCellDomainEquiv0, LoopExpansion.expPWireCell,
            Equiv.trans_apply, Equiv.coe_fn_mk]; rfl
        · refine congrArg (LoopExpansion.freeLeftConnector cTot 2 ⟨0, by omega⟩) ?_
          dsimp only [σ, expPCellEquivP, expPCellDomainEquiv0, LoopExpansion.expPArmCell,
            Equiv.trans_apply, Equiv.coe_fn_mk]
          have hne : ¬ (1 + i.val = 0) := by omega
          rw [dite_eq_right hne]
          exact congrArg (LoopExpansion.expPCellEquiv m kArms (fun _ => halfLen))
            (congrArg Sum.inr (Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq (Fin.ext rfl))))
  -- (2) Star 2 Hamiltonian:
  have hpartS2 : Matrix.reindex e e (((1 : Matrix S1 S1 ℂ) ⊗ₖ A₂.H b) ⊗ₖ (1 : Matrix Rem Rem ℂ)) =
      (∑ p : StarJoining.StarNode c2 (fun _ => n), LoopExpansion.sysCellOp cTot 2 (σ (Sum.inl (Sum.inr p))) cellHam) +
      (∑ j : Fin (n - 1),
        sysConn (σ (Sum.inl (Sum.inr ⟨⟨0, by dsimp [c2, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val + 1, by dsimp; omega⟩⟩)))
          (σ (Sum.inl (Sum.inr ⟨⟨0, by dsimp [c2, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val, by dsimp; omega⟩⟩)))) +
      (∑ i : Fin (d2 - 1), ∑ j : Fin (n - 1),
        sysConn (σ (Sum.inl (Sum.inr ⟨⟨1 + i.val, by dsimp [c2, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val, by dsimp; omega⟩⟩)))
          (σ (Sum.inl (Sum.inr ⟨⟨1 + i.val, by dsimp [c2, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val + 1, by dsimp; omega⟩⟩)))) +
      (if b then
        LoopExpansion.freeRightConnector cTot 2 ⟨1, by omega⟩ (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨m - 1, by omega⟩) +
        ∑ i : Fin (d2 - 1), LoopExpansion.freeLeftConnector cTot 2 ⟨1, by omega⟩
          (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) ⟨(d1 - 1) + i.val, by omega⟩ ⟨0, by omega⟩)
      else 0) := by
    change Matrix.reindex e e (((1 : Matrix S1 S1 ℂ) ⊗ₖ StarJoining.starHam c2 b (fun _ => n) (fun _ => hn1)) ⊗ₖ
      (1 : Matrix Rem Rem ℂ)) = _
    unfold StarJoining.starHam StarJoining.segChainHam StarJoining.nodeBond StarJoining.sideTipOp
    simp only [↓reduceIte, Bool.false_eq_true]
    have hcore0 : c2.coreHam = 0 := rfl
    rw [hcore0, kronSum, Matrix.zero_kronecker, zero_add,
      Matrix.kronecker_add, Matrix.add_kronecker, hre_add]
    have hassoc : ∀ a1 a2 a3 a4 : Matrix (LoopExpansion.SysPhys cTot 2) (LoopExpansion.SysPhys cTot 2) ℂ,
        (a1 + (a2 + a3)) + a4 = a1 + a2 + a3 + a4 := fun _ _ _ _ => by abel
    rw [← hassoc]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.sum_add_distrib, Matrix.kronecker_add, Matrix.kronecker_add, Matrix.add_kronecker, hre_add,
        hkr_sumR, hkr_sumR, hkr_sumL, hre_sum, hkr_sumR, hkr_sumR, hkr_sumL, hre_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hkr_sumR, hkr_sumR, hkr_sumL, hre_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcell_s2 ⟨r, j⟩ cellHam]
        by_cases hp0 : r.val = 0
        · rw [ite_eq_left hp0, tipSwapMat_conj_cellHam]
        · rw [ite_eq_right hp0]
      · have hterm : ∀ r : Fin c2.deg,
            Matrix.reindex e e (((1 : Matrix S1 S1 ℂ) ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
              ∑ j : Fin (n - 1), ∑ α : Fin 3,
                StarJoining.nodeOpAt (⟨r, ⟨j.val, by dsimp; omega⟩⟩ : StarJoining.StarNode c2 (fun _ => n)) (rightTipOp α) *
                StarJoining.nodeOpAt (⟨r, ⟨j.val + 1, by dsimp; omega⟩⟩ : StarJoining.StarNode c2 (fun _ => n)) (leftTipOp α))) ⊗ₖ
              (1 : Matrix Rem Rem ℂ)) =
            if r.val = 0 then
              ∑ j : Fin (n - 1), sysConn (σ (Sum.inl (Sum.inr ⟨r, ⟨j.val + 1, by dsimp; omega⟩⟩)))
                (σ (Sum.inl (Sum.inr ⟨r, ⟨j.val, by dsimp; omega⟩⟩)))
            else
              ∑ j : Fin (n - 1), sysConn (σ (Sum.inl (Sum.inr ⟨r, ⟨j.val, by dsimp; omega⟩⟩)))
                (σ (Sum.inl (Sum.inr ⟨r, ⟨j.val + 1, by dsimp; omega⟩⟩))) := fun r => by
          rw [hkr_sumR, hkr_sumR, hkr_sumL, hre_sum]
          have hj_eq : ∀ j : Fin (n - 1),
              Matrix.reindex e e (((1 : Matrix S1 S1 ℂ) ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
                ∑ α : Fin 3,
                  StarJoining.nodeOpAt (⟨r, ⟨j.val, by dsimp; omega⟩⟩ : StarJoining.StarNode c2 (fun _ => n)) (rightTipOp α) *
                  StarJoining.nodeOpAt (⟨r, ⟨j.val + 1, by dsimp; omega⟩⟩ : StarJoining.StarNode c2 (fun _ => n)) (leftTipOp α))) ⊗ₖ
                (1 : Matrix Rem Rem ℂ)) =
              if r.val = 0 then
                sysConn (σ (Sum.inl (Sum.inr ⟨r, ⟨j.val + 1, by dsimp; omega⟩⟩))) (σ (Sum.inl (Sum.inr ⟨r, ⟨j.val, by dsimp; omega⟩⟩)))
              else
                sysConn (σ (Sum.inl (Sum.inr ⟨r, ⟨j.val, by dsimp; omega⟩⟩))) (σ (Sum.inl (Sum.inr ⟨r, ⟨j.val + 1, by dsimp; omega⟩⟩))) := fun j => by
            rw [hkr_sumR, hkr_sumR, hkr_sumL, hre_sum]
            have hα_eq : ∀ α : Fin 3,
                Matrix.reindex e e (((1 : Matrix S1 S1 ℂ) ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
                  (StarJoining.nodeOpAt (⟨r, ⟨j.val, by dsimp; omega⟩⟩ : StarJoining.StarNode c2 (fun _ => n)) (rightTipOp α) *
                   StarJoining.nodeOpAt (⟨r, ⟨j.val + 1, by dsimp; omega⟩⟩ : StarJoining.StarNode c2 (fun _ => n)) (leftTipOp α)))) ⊗ₖ
                  (1 : Matrix Rem Rem ℂ)) =
                LoopExpansion.sysCellOp cTot 2 (σ (Sum.inl (Sum.inr ⟨r, ⟨j.val, by dsimp; omega⟩⟩)))
                  (if r.val = 0 then leftTipOp α else rightTipOp α) *
                LoopExpansion.sysCellOp cTot 2 (σ (Sum.inl (Sum.inr ⟨r, ⟨j.val + 1, by dsimp; omega⟩⟩)))
                  (if r.val = 0 then rightTipOp α else leftTipOp α) := fun α => by
              have hm1 : ((1 : Matrix S1 S1 ℂ) ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
                    (StarJoining.nodeOpAt (⟨r, ⟨j.val, by dsimp; omega⟩⟩ : StarJoining.StarNode c2 (fun _ => n)) (rightTipOp α) *
                     StarJoining.nodeOpAt (⟨r, ⟨j.val + 1, by dsimp; omega⟩⟩ : StarJoining.StarNode c2 (fun _ => n)) (leftTipOp α)))) ⊗ₖ
                    (1 : Matrix Rem Rem ℂ) =
                  (((1 : Matrix S1 S1 ℂ) ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
                    StarJoining.nodeOpAt (⟨r, ⟨j.val, by dsimp; omega⟩⟩ : StarJoining.StarNode c2 (fun _ => n)) (rightTipOp α))) ⊗ₖ
                    (1 : Matrix Rem Rem ℂ)) *
                  (((1 : Matrix S1 S1 ℂ) ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
                    StarJoining.nodeOpAt (⟨r, ⟨j.val + 1, by dsimp; omega⟩⟩ : StarJoining.StarNode c2 (fun _ => n)) (leftTipOp α))) ⊗ₖ
                    (1 : Matrix Rem Rem ℂ)) := by
                rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                  Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]
              rw [hm1, hre_mul, hcell_s2, hcell_s2]
              by_cases hr0 : r.val = 0
              · rw [ite_eq_left hr0, ite_eq_left hr0, ite_eq_left hr0, ite_eq_left hr0,
                  tipSwapMat_conj_rightTipOp, tipSwapMat_conj_leftTipOp]
              · rw [ite_eq_right hr0, ite_eq_right hr0, ite_eq_right hr0, ite_eq_right hr0]
            rw [Finset.sum_congr rfl fun α _ => hα_eq α]
            by_cases hr0 : r.val = 0
            · rw [ite_eq_left hr0, hsysConn_eq]
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [ite_eq_left hr0, ite_eq_left hr0]
              have hne : σ (Sum.inl (Sum.inr ⟨r, ⟨j.val, by dsimp; omega⟩⟩)) ≠
                  σ (Sum.inl (Sum.inr ⟨r, ⟨j.val + 1, by dsimp; omega⟩⟩)) := fun h => by
                have := Sum.inr.inj (Sum.inl.inj (σ.injective h))
                have hv := congrArg (fun p : StarJoining.StarNode c2 (fun _ => n) => p.2.val) this
                dsimp at hv; omega
              exact hsysCell_comm hne _ _
            · rw [ite_eq_right hr0, hsysConn_eq]
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [ite_eq_right hr0, ite_eq_right hr0]
          by_cases hr0 : r.val = 0
          · rw [ite_eq_left hr0]; exact Finset.sum_congr rfl fun j _ => by rw [hj_eq j, ite_eq_left hr0]
          · rw [ite_eq_right hr0]; exact Finset.sum_congr rfl fun j _ => by rw [hj_eq j, ite_eq_right hr0]
        rw [Finset.sum_congr rfl fun r _ => hterm r]
        change (∑ r : Fin d2, _) = _
        rw [sum_fin_split_head hd21]
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
        · simp only [↓reduceIte]
          exact Finset.sum_congr rfl fun j _ => rfl
        · have hne : ¬ (1 + i.val = 0) := by omega
          rw [ite_eq_right hne]; rfl
    · cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Matrix.kronecker_zero, Matrix.zero_kronecker]
        ext _ _; simp [Matrix.reindex_apply]
      | true =>
        simp only [↓reduceIte]
        rw [hkr_sumR, hkr_sumL, hre_sum]
        have hterm : ∀ r : Fin c2.deg,
            Matrix.reindex e e (((1 : Matrix S1 S1 ℂ) ⊗ₖ
              ∑ α : Fin 3, c2.coreTipOp r α ⊗ₖ
                StarJoining.nodeOpAt (⟨r, ⟨0, by dsimp; omega⟩⟩ : StarJoining.StarNode c2 (fun _ => n)) (leftTipOp α)) ⊗ₖ
              (1 : Matrix Rem Rem ℂ)) =
            if r.val = 0 then
              LoopExpansion.freeRightConnector cTot 2 ⟨1, by omega⟩ (σ (Sum.inl (Sum.inr ⟨r, ⟨0, by dsimp; omega⟩⟩)))
            else
              LoopExpansion.freeLeftConnector cTot 2 ⟨1, by omega⟩ (σ (Sum.inl (Sum.inr ⟨r, ⟨0, by dsimp; omega⟩⟩))) := fun r => by
          rw [hkr_sumR, hkr_sumL, hre_sum]
          have hα : ∀ α : Fin 3,
              Matrix.reindex e e (((1 : Matrix S1 S1 ℂ) ⊗ₖ (c2.coreTipOp r α ⊗ₖ
                StarJoining.nodeOpAt (⟨r, ⟨0, by dsimp; omega⟩⟩ : StarJoining.StarNode c2 (fun _ => n)) (leftTipOp α))) ⊗ₖ
                (1 : Matrix Rem Rem ℂ)) =
              LoopExpansion.freeSpinOp cTot 2 ⟨1, by omega⟩ α *
                LoopExpansion.sysCellOp cTot 2 (σ (Sum.inl (Sum.inr ⟨r, ⟨0, by dsimp; omega⟩⟩)))
                  (if r.val = 0 then rightTipOp α else leftTipOp α) := fun α => by
            have hm1 : ((1 : Matrix S1 S1 ℂ) ⊗ₖ (c2.coreTipOp r α ⊗ₖ
                  StarJoining.nodeOpAt (⟨r, ⟨0, by dsimp; omega⟩⟩ : StarJoining.StarNode c2 (fun _ => n)) (leftTipOp α))) ⊗ₖ
                  (1 : Matrix Rem Rem ℂ) =
                (((1 : Matrix S1 S1 ℂ) ⊗ₖ (spinHalfComp α ⊗ₖ
                  (1 : Matrix (StarJoining.StarNode c2 (fun _ => n) → CellIdx)
                    (StarJoining.StarNode c2 (fun _ => n) → CellIdx) ℂ))) ⊗ₖ
                  (1 : Matrix Rem Rem ℂ)) *
                (((1 : Matrix S1 S1 ℂ) ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
                  StarJoining.nodeOpAt (⟨r, ⟨0, by dsimp; omega⟩⟩ : StarJoining.StarNode c2 (fun _ => n)) (leftTipOp α))) ⊗ₖ
                  (1 : Matrix Rem Rem ℂ)) := by
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                Matrix.mul_one, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]; rfl
            rw [hm1, hre_mul, hq1 α, hcell_s2]
            by_cases hr0 : r.val = 0
            · rw [ite_eq_left hr0, ite_eq_left hr0, tipSwapMat_conj_leftTipOp]
            · rw [ite_eq_right hr0, ite_eq_right hr0]
          rw [Finset.sum_congr rfl fun α _ => hα α]
          by_cases hr0 : r.val = 0
          · rw [ite_eq_left hr0]; unfold LoopExpansion.freeRightConnector
            exact Finset.sum_congr rfl fun α _ => by rw [ite_eq_left hr0]
          · rw [ite_eq_right hr0]; unfold LoopExpansion.freeLeftConnector
            exact Finset.sum_congr rfl fun α _ => by rw [ite_eq_right hr0]
        rw [Finset.sum_congr rfl fun r _ => hterm r]
        change (∑ r : Fin d2, _) = _
        rw [sum_fin_split_head hd21]
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
        · simp only [↓reduceIte]
          refine congrArg (LoopExpansion.freeRightConnector cTot 2 ⟨1, by omega⟩) ?_
          dsimp only [σ, expPCellEquivP, expPCellDomainEquiv0, LoopExpansion.expPWireCell,
            Equiv.trans_apply, Equiv.coe_fn_mk]
          change (LoopExpansion.expPCellEquiv m kArms (fun _ => halfLen))
            (if hr : (0 : ℕ) = 0 then Sum.inl ⟨m - 1 - 0, by omega⟩
             else Sum.inr ⟨⟨(d1 - 1) + ((0 : ℕ) - 1), by omega⟩, ⟨0, by omega⟩⟩) = _
          rw [dite_eq_left rfl]; rfl
        · have hne : ¬ (1 + i.val = 0) := by omega
          rw [ite_eq_right hne]
          refine congrArg (LoopExpansion.freeLeftConnector cTot 2 ⟨1, by omega⟩) ?_
          dsimp only [σ, expPCellEquivP, expPCellDomainEquiv0, LoopExpansion.expPArmCell,
            Equiv.trans_apply, Equiv.coe_fn_mk]
          change (LoopExpansion.expPCellEquiv m kArms (fun _ => halfLen))
            (if hr : 1 + i.val = 0 then Sum.inl ⟨m - 1 - 0, by omega⟩
             else Sum.inr ⟨⟨(d1 - 1) + (1 + i.val - 1), by dsimp [kArms]; omega⟩, ⟨0, by omega⟩⟩) = _
          rw [dite_eq_right hne]
          exact congrArg (LoopExpansion.expPCellEquiv m kArms (fun _ => halfLen))
            (congrArg Sum.inr (Sigma.ext (Fin.ext (by dsimp; omega)) (heq_of_eq (Fin.ext rfl))))
  -- (3) Remainder Hamiltonian (wire + aux arms):
  have hpartRem : Matrix.reindex e e ((1 : Matrix (S1 × S2) (S1 × S2) ℂ) ⊗ₖ
        (pairRemCellsHam k_w kArms k_a + (pairRemConnList k_w kArms k_a).sum)) =
      (∑ j : Fin k_w, LoopExpansion.sysCellOp cTot 2 (σ (Sum.inr (Sum.inl j))) cellHam) +
      (∑ j : Fin (k_w - 1), sysConn (σ (Sum.inr (Sum.inl ⟨j.val, by omega⟩))) (σ (Sum.inr (Sum.inl ⟨j.val + 1, by omega⟩)))) +
      (∑ r : Fin kArms, ∑ j : Fin k_a, LoopExpansion.sysCellOp cTot 2 (σ (Sum.inr (Sum.inr (r, j)))) cellHam) +
      (∑ r : Fin kArms, ∑ j : Fin (k_a - 1),
        sysConn (σ (Sum.inr (Sum.inr (r, ⟨j.val, by omega⟩)))) (σ (Sum.inr (Sum.inr (r, ⟨j.val + 1, by omega⟩))))) := by
    rw [pairRem_cells_add_conns]
    unfold kronSum piSum openChainHam
    rw [Matrix.kronecker_add, hre_add]
    have hW : Matrix.reindex e e ((1 : Matrix (S1 × S2) (S1 × S2) ℂ) ⊗ₖ
        (((∑ j : Fin k_w, cellOpAt k_w j cellHam) +
          ∑ j : Fin (k_w - 1), chainConnector k_w ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩) ⊗ₖ
          (1 : Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ))) =
        (∑ j : Fin k_w, LoopExpansion.sysCellOp cTot 2 (σ (Sum.inr (Sum.inl j))) cellHam) +
        (∑ j : Fin (k_w - 1), sysConn (σ (Sum.inr (Sum.inl ⟨j.val, by omega⟩))) (σ (Sum.inr (Sum.inl ⟨j.val + 1, by omega⟩)))) := by
      rw [Matrix.add_kronecker, Matrix.kronecker_add, hre_add,
        hkr_sumL, hkr_sumR, hre_sum, hkr_sumL, hkr_sumR, hre_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => hcell_w j cellHam)
        (Finset.sum_congr rfl fun j _ => ?_)
      unfold chainConnector
      rw [hkr_sumL, hkr_sumR, hre_sum, hsysConn_eq]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hm1 : (1 : Matrix (S1 × S2) (S1 × S2) ℂ) ⊗ₖ
            ((cellOpAt k_w ⟨j.val, by omega⟩ (rightTipOp α) * cellOpAt k_w ⟨j.val + 1, by omega⟩ (leftTipOp α)) ⊗ₖ
              (1 : Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ)) =
          ((1 : Matrix (S1 × S2) (S1 × S2) ℂ) ⊗ₖ
            (cellOpAt k_w ⟨j.val, by omega⟩ (rightTipOp α) ⊗ₖ
              (1 : Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ))) *
          ((1 : Matrix (S1 × S2) (S1 × S2) ℂ) ⊗ₖ
            (cellOpAt k_w ⟨j.val + 1, by omega⟩ (leftTipOp α) ⊗ₖ
              (1 : Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ))) := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
      rw [hm1, hre_mul, hcell_w, hcell_w]
    have hA : Matrix.reindex e e ((1 : Matrix (S1 × S2) (S1 × S2) ℂ) ⊗ₖ
        ((1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ
          ∑ r : Fin kArms, piOpAt r ((∑ j : Fin k_a, cellOpAt k_a j cellHam) +
            ∑ j : Fin (k_a - 1), chainConnector k_a ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩))) =
        (∑ r : Fin kArms, ∑ j : Fin k_a, LoopExpansion.sysCellOp cTot 2 (σ (Sum.inr (Sum.inr (r, j)))) cellHam) +
        (∑ r : Fin kArms, ∑ j : Fin (k_a - 1),
          sysConn (σ (Sum.inr (Sum.inr (r, ⟨j.val, by omega⟩)))) (σ (Sum.inr (Sum.inr (r, ⟨j.val + 1, by omega⟩))))) := by
      have hpi_add : ∀ (r : Fin kArms) (X Y : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ),
          piOpAt (kArms := kArms) r (X + Y) = piOpAt r X + piOpAt r Y := fun _ _ _ => by
        ext _ _; simp only [piOpAt, Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
      have hpi_sum : ∀ {ι' : Type} [Fintype ι'] (r : Fin kArms) (f : ι' → Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ),
          piOpAt (kArms := kArms) r (∑ i : ι', f i) = ∑ i : ι', piOpAt r (f i) := fun r f => by
        ext _ _; simp only [piOpAt, Matrix.sum_apply, Matrix.of_apply]; split_ifs <;> simp
      have hpi_mul : ∀ (r : Fin kArms) (X Y : Matrix (ChainIdx k_a) (ChainIdx k_a) ℂ),
          piOpAt (kArms := kArms) r (X * Y) = piOpAt r X * piOpAt r Y := fun r X Y => by
        rw [piOpAt_eq_piKron, piOpAt_eq_piKron, piOpAt_eq_piKron, piKron_mul]
        refine congrArg piKron (funext fun i => ?_)
        by_cases hi : i = r
        · subst hi; simp
        · simp [hi]
      rw [hkr_sumR, hkr_sumR, hre_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hpi_add, hpi_sum, hpi_sum, Matrix.kronecker_add, Matrix.kronecker_add, hre_add,
        hkr_sumR, hkr_sumR, hre_sum, hkr_sumR, hkr_sumR, hre_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => hcell_a r j cellHam)
        (Finset.sum_congr rfl fun j _ => ?_)
      unfold chainConnector
      rw [hpi_sum, hkr_sumR, hkr_sumR, hre_sum, hsysConn_eq]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [hpi_mul]
      have hm1 : (1 : Matrix (S1 × S2) (S1 × S2) ℂ) ⊗ₖ
            ((1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ
              (piOpAt r (cellOpAt k_a ⟨j.val, by omega⟩ (rightTipOp α)) *
               piOpAt r (cellOpAt k_a ⟨j.val + 1, by omega⟩ (leftTipOp α)))) =
          ((1 : Matrix (S1 × S2) (S1 × S2) ℂ) ⊗ₖ
            ((1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ piOpAt r (cellOpAt k_a ⟨j.val, by omega⟩ (rightTipOp α)))) *
          ((1 : Matrix (S1 × S2) (S1 × S2) ℂ) ⊗ₖ
            ((1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ piOpAt r (cellOpAt k_a ⟨j.val + 1, by omega⟩ (leftTipOp α)))) := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
      rw [hm1, hre_mul, hcell_a, hcell_a]
    have h4 : ∀ a b c d : Matrix (LoopExpansion.SysPhys cTot 2) (LoopExpansion.SysPhys cTot 2) ℂ,
        (a + b) + (c + d) = a + b + c + d := fun _ _ _ _ => by abel
    rw [hW, hA, h4]
  -- (4) Boundary join tips `∑ r : Fin (d1 + d2), ∑ β : Fin 3, A.tip r β ⊗ₖ pairRemTips r β`:
  have hpartJoin : Matrix.reindex e e (∑ r : Fin (d1 + d2), ∑ β : Fin 3,
        A.tip r β ⊗ₖ pairRemTips d1 d2 k_w k_a (by omega) (by omega) r β) =
      sysConn (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨n - 1, by omega⟩)
        (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨n, by omega⟩) +
      sysConn (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨m - n - 1, by omega⟩)
        (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨m - n, by omega⟩) +
      ∑ r : Fin kArms, sysConn (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) r ⟨n - 1, by omega⟩)
        (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) r ⟨n, by omega⟩) := by
    rw [hre_sum]
    have htip_r : ∀ r : Fin (d1 + d2),
        Matrix.reindex e e (∑ β : Fin 3, A.tip r β ⊗ₖ pairRemTips d1 d2 k_w k_a (by omega) (by omega) r β) =
        if h0 : r.val = 0 then
          sysConn (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨n - 1, by omega⟩)
            (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨n, by omega⟩)
        else if h1 : r.val < d1 then
          sysConn (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) ⟨r.val - 1, by dsimp [kArms]; omega⟩ ⟨n - 1, by omega⟩)
            (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) ⟨r.val - 1, by dsimp [kArms]; omega⟩ ⟨n, by omega⟩)
        else if h2 : r.val = d1 then
          sysConn (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨m - n - 1, by omega⟩)
            (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨m - n, by omega⟩)
        else
          sysConn (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) ⟨(d1 - 1) + (r.val - d1 - 1), by dsimp [kArms]; omega⟩ ⟨n - 1, by omega⟩)
            (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) ⟨(d1 - 1) + (r.val - d1 - 1), by dsimp [kArms]; omega⟩ ⟨n, by omega⟩) := fun r => by
      rw [hre_sum]
      by_cases h0 : r.val = 0
      · rw [dite_eq_left h0, hsysConn_eq]
        refine Finset.sum_congr rfl fun β _ => ?_
        have hlt : r.val < c1.deg := by dsimp [c1, StarJoining.CenterKind.deg]; omega
        dsimp only [A, prodPiece, A₁, shortStarPiece, pairRemTips]
        rw [dite_eq_left hlt, dite_eq_left h0]
        have hm1 : (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
              StarJoining.nodeOpAt (⟨⟨r.val, hlt⟩, ⟨n - 1, by dsimp; omega⟩⟩ : StarJoining.StarNode c1 (fun _ => n)) (rightTipOp β)) ⊗ₖ
              (1 : Matrix S2 S2 ℂ)) ⊗ₖ
            (cellOpAt k_w ⟨0, by omega⟩ (leftTipOp β) ⊗ₖ
              (1 : Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ)) =
            ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
              StarJoining.nodeOpAt (⟨⟨r.val, hlt⟩, ⟨n - 1, by dsimp; omega⟩⟩ : StarJoining.StarNode c1 (fun _ => n)) (rightTipOp β)) ⊗ₖ
              (1 : Matrix S2 S2 ℂ)) ⊗ₖ (1 : Matrix Rem Rem ℂ)) *
            ((1 : Matrix (S1 × S2) (S1 × S2) ℂ) ⊗ₖ
              (cellOpAt k_w ⟨0, by omega⟩ (leftTipOp β) ⊗ₖ
                (1 : Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ))) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
        rw [hm1, hre_mul, hcell_s1, hcell_w]
        refine congrArg₂ (· * ·)
          (congrArg (fun idx => LoopExpansion.sysCellOp cTot 2 idx (rightTipOp β)) ?_)
          (congrArg (fun idx => LoopExpansion.sysCellOp cTot 2 idx (leftTipOp β)) ?_)
        · dsimp only [σ, expPCellEquivP, expPCellDomainEquiv0, LoopExpansion.expPWireCell,
            Equiv.trans_apply, Equiv.coe_fn_mk]; rw [dite_eq_left h0]
        · dsimp only [σ, expPCellEquivP, expPCellDomainEquiv0, LoopExpansion.expPWireCell,
            Equiv.trans_apply, Equiv.coe_fn_mk]; rfl
      · rw [dite_eq_right h0]
        by_cases h1 : r.val < d1
        · rw [dite_eq_left h1, hsysConn_eq]
          refine Finset.sum_congr rfl fun β _ => ?_
          have hlt : r.val < c1.deg := by dsimp [c1, StarJoining.CenterKind.deg]; omega
          dsimp only [A, prodPiece, A₁, shortStarPiece, pairRemTips]
          rw [dite_eq_left hlt, dite_eq_right h0, dite_eq_left h1]
          have hm1 : (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
                StarJoining.nodeOpAt (⟨⟨r.val, hlt⟩, ⟨n - 1, by dsimp; omega⟩⟩ : StarJoining.StarNode c1 (fun _ => n)) (rightTipOp β)) ⊗ₖ
                (1 : Matrix S2 S2 ℂ)) ⊗ₖ
              ((1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ
                piOpAt (kArms := kArms) ⟨r.val - 1, by dsimp [kArms]; omega⟩ (cellOpAt k_a ⟨0, by omega⟩ (leftTipOp β))) =
              ((((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
                StarJoining.nodeOpAt (⟨⟨r.val, hlt⟩, ⟨n - 1, by dsimp; omega⟩⟩ : StarJoining.StarNode c1 (fun _ => n)) (rightTipOp β)) ⊗ₖ
                (1 : Matrix S2 S2 ℂ)) ⊗ₖ (1 : Matrix Rem Rem ℂ)) *
              ((1 : Matrix (S1 × S2) (S1 × S2) ℂ) ⊗ₖ
                ((1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ
                  piOpAt (kArms := kArms) ⟨r.val - 1, by dsimp [kArms]; omega⟩ (cellOpAt k_a ⟨0, by omega⟩ (leftTipOp β)))) := by
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
          rw [hm1, hre_mul, hcell_s1, hcell_a]
          refine congrArg₂ (· * ·)
            (congrArg (fun idx => LoopExpansion.sysCellOp cTot 2 idx (rightTipOp β)) ?_)
            (congrArg (fun idx => LoopExpansion.sysCellOp cTot 2 idx (leftTipOp β)) ?_)
          · dsimp only [σ, expPCellEquivP, expPCellDomainEquiv0, LoopExpansion.expPArmCell,
              Equiv.trans_apply, Equiv.coe_fn_mk]; rw [dite_eq_right h0]
          · dsimp only [σ, expPCellEquivP, expPCellDomainEquiv0, LoopExpansion.expPArmCell,
              Equiv.trans_apply, Equiv.coe_fn_mk]; rfl
        · rw [dite_eq_right h1]
          by_cases h2 : r.val = d1
          · rw [dite_eq_left h2, hsysConn_eq]
            refine Finset.sum_congr rfl fun β _ => ?_
            have hnot : ¬ (r.val < c1.deg) := by dsimp [c1, StarJoining.CenterKind.deg]; omega
            dsimp only [A, prodPiece, A₂, shortStarPiece, pairRemTips]
            rw [dite_eq_right hnot, dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]
            have hm1 : ((1 : Matrix S1 S1 ℂ) ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
                  StarJoining.nodeOpAt (⟨⟨r.val - c1.deg, by dsimp [c1, c2, StarJoining.CenterKind.deg]; omega⟩, ⟨n - 1, by dsimp; omega⟩⟩ : StarJoining.StarNode c2 (fun _ => n)) (rightTipOp β))) ⊗ₖ
                (cellOpAt k_w ⟨k_w - 1, by omega⟩ (rightTipOp β) ⊗ₖ
                  (1 : Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ)) =
                (((1 : Matrix S1 S1 ℂ) ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
                  StarJoining.nodeOpAt (⟨⟨r.val - c1.deg, by dsimp [c1, c2, StarJoining.CenterKind.deg]; omega⟩, ⟨n - 1, by dsimp; omega⟩⟩ : StarJoining.StarNode c2 (fun _ => n)) (rightTipOp β))) ⊗ₖ
                  (1 : Matrix Rem Rem ℂ)) *
                ((1 : Matrix (S1 × S2) (S1 × S2) ℂ) ⊗ₖ
                  (cellOpAt k_w ⟨k_w - 1, by omega⟩ (rightTipOp β) ⊗ₖ
                    (1 : Matrix (Fin kArms → ChainIdx k_a) (Fin kArms → ChainIdx k_a) ℂ))) := by
              rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
            rw [hm1, hre_mul, hcell_s2, hcell_w]
            have hsub0 : r.val - c1.deg = 0 := by dsimp [c1, StarJoining.CenterKind.deg]; omega
            rw [ite_eq_left hsub0, tipSwapMat_conj_rightTipOp]
            have hσL : σ (Sum.inl (Sum.inr ⟨⟨r.val - c1.deg, by dsimp [c1, c2, StarJoining.CenterKind.deg]; omega⟩, ⟨n - 1, by dsimp; omega⟩⟩)) =
                LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨m - n, by omega⟩ := by
              dsimp only [σ, expPCellEquivP, expPCellDomainEquiv0, LoopExpansion.expPWireCell,
                Equiv.trans_apply, Equiv.coe_fn_mk]
              rw [dite_eq_left hsub0]; congr 1; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
            have hσR : σ (Sum.inr (Sum.inl ⟨k_w - 1, by omega⟩)) =
                LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨m - n - 1, by omega⟩ := by
              dsimp only [σ, expPCellEquivP, expPCellDomainEquiv0, LoopExpansion.expPWireCell,
                Equiv.trans_apply, Equiv.coe_fn_mk]
              congr 1; exact congrArg Sum.inl (Fin.ext (by dsimp [k_w]; omega))
            rw [hσL, hσR]
            have hne : LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨m - n, by omega⟩ ≠
                LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨m - n - 1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; simp only [LoopExpansion.expPWireCell_val] at this; omega
            exact hsysCell_comm hne _ _
          · rw [dite_eq_right h2, hsysConn_eq]
            refine Finset.sum_congr rfl fun β _ => ?_
            have hnot : ¬ (r.val < c1.deg) := by dsimp [c1, StarJoining.CenterKind.deg]; omega
            dsimp only [A, prodPiece, A₂, shortStarPiece, pairRemTips]
            rw [dite_eq_right hnot, dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
            have hm1 : ((1 : Matrix S1 S1 ℂ) ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
                  StarJoining.nodeOpAt (⟨⟨r.val - c1.deg, by dsimp [c1, c2, StarJoining.CenterKind.deg]; omega⟩, ⟨n - 1, by dsimp; omega⟩⟩ : StarJoining.StarNode c2 (fun _ => n)) (rightTipOp β))) ⊗ₖ
                ((1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ
                  piOpAt (kArms := kArms) ⟨(d1 - 1) + (r.val - d1 - 1), by dsimp [kArms]; omega⟩ (cellOpAt k_a ⟨0, by omega⟩ (leftTipOp β))) =
                (((1 : Matrix S1 S1 ℂ) ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
                  StarJoining.nodeOpAt (⟨⟨r.val - c1.deg, by dsimp [c1, c2, StarJoining.CenterKind.deg]; omega⟩, ⟨n - 1, by dsimp; omega⟩⟩ : StarJoining.StarNode c2 (fun _ => n)) (rightTipOp β))) ⊗ₖ
                  (1 : Matrix Rem Rem ℂ)) *
                ((1 : Matrix (S1 × S2) (S1 × S2) ℂ) ⊗ₖ
                  ((1 : Matrix (ChainIdx k_w) (ChainIdx k_w) ℂ) ⊗ₖ
                    piOpAt (kArms := kArms) ⟨(d1 - 1) + (r.val - d1 - 1), by dsimp [kArms]; omega⟩ (cellOpAt k_a ⟨0, by omega⟩ (leftTipOp β)))) := by
              rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
            rw [hm1, hre_mul, hcell_s2, hcell_a]
            have hsub_ne : ¬ (r.val - c1.deg = 0) := by dsimp [c1, StarJoining.CenterKind.deg]; omega
            rw [ite_eq_right hsub_ne]
            refine congrArg₂ (· * ·)
              (congrArg (fun idx => LoopExpansion.sysCellOp cTot 2 idx (rightTipOp β)) ?_)
              (congrArg (fun idx => LoopExpansion.sysCellOp cTot 2 idx (leftTipOp β)) ?_)
            · dsimp only [σ, expPCellEquivP, expPCellDomainEquiv0, LoopExpansion.expPArmCell,
                Equiv.trans_apply, Equiv.coe_fn_mk]; rw [dite_eq_right hsub_ne]; rfl
            · dsimp only [σ, expPCellEquivP, expPCellDomainEquiv0, LoopExpansion.expPArmCell,
                Equiv.trans_apply, Equiv.coe_fn_mk]; rfl
    rw [Finset.sum_congr rfl fun r _ => htip_r r]
    -- Reindex `Fin (d1 + d2)` into `(Bool ⊕ Fin kArms)` via `0 ↦ inl false`, `d1 ↦ inl true`, `armTipIdx i ↦ inr i`:
    let eT : Bool ⊕ Fin kArms ≃ Fin (d1 + d2) :=
      { toFun
          | Sum.inl false => ⟨0, by omega⟩
          | Sum.inl true => ⟨d1, by omega⟩
          | Sum.inr i => armTipIdx d1 d2 i
        invFun := fun r =>
          if h0 : r.val = 0 then Sum.inl false
          else if h1 : r.val < d1 then Sum.inr ⟨r.val - 1, by omega⟩
          else if h2 : r.val = d1 then Sum.inl true
          else Sum.inr ⟨(d1 - 1) + (r.val - d1 - 1), by omega⟩
        left_inv := by
          rintro (b' | i)
          · cases b' with
            | false => simp
            | true =>
              have ha : ¬ (d1 = 0) := by omega
              simp [ha]
          · dsimp only [armTipIdx]
            by_cases hi : i.val < d1 - 1
            · rw [dite_eq_left hi]
              have ha : ¬ (1 + i.val = 0) := by omega
              have hb : 1 + i.val < d1 := by omega
              simp only [ha, hb, ↓reduceDIte]
              exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
            · rw [dite_eq_right hi]
              have ha : ¬ (d1 + 1 + (i.val - (d1 - 1)) = 0) := by omega
              have hb : ¬ (d1 + 1 + (i.val - (d1 - 1)) < d1) := by omega
              have hc : ¬ (d1 + 1 + (i.val - (d1 - 1)) = d1) := by omega
              simp only [ha, hb, hc, ↓reduceDIte]
              exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
        right_inv := fun r => by
          by_cases h0 : r.val = 0
          · simp only [h0, ↓reduceDIte]; exact Fin.ext h0.symm
          · by_cases h1 : r.val < d1
            · simp only [h0, h1, ↓reduceDIte, armTipIdx]
              rw [dite_eq_left (by omega)]; exact Fin.ext (by dsimp; omega)
            · by_cases h2 : r.val = d1
              · dsimp only; rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]; exact Fin.ext h2.symm
              · dsimp only; rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
                dsimp only [armTipIdx]; rw [dite_eq_right (by omega)]; exact Fin.ext (by dsimp; omega) }
    rw [← eT.sum_comp, Fintype.sum_sum_type, Fintype.sum_bool]
    have hsw : ∀ x y z : Matrix (LoopExpansion.SysPhys cTot 2) (LoopExpansion.SysPhys cTot 2) ℂ,
        (y + x) + z = x + y + z := fun _ _ _ => by abel
    rw [hsw]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl fun i _ => ?_)
    · simp [eT]
    · dsimp only [eT, Equiv.coe_fn_mk]
      rw [dite_eq_right (by omega : ¬ d1 = 0), dite_eq_right (by omega : ¬ d1 < d1), dite_eq_left rfl]
    · have heT_inr : eT (Sum.inr i) = armTipIdx d1 d2 i := rfl
      rw [heT_inr]
      by_cases hi : i.val < d1 - 1
      · have ha : (armTipIdx d1 d2 i).val = 1 + i.val := by dsimp [armTipIdx]; simp [hi]
        simp only [ha, show ¬ (1 + i.val = 0) by omega, show 1 + i.val < d1 by omega, ↓reduceDIte]
        have hi' : (⟨1 + i.val - 1, by dsimp [kArms]; omega⟩ : Fin kArms) = i := Fin.ext (by dsimp; omega)
        rw [hi']
      · have ha : (armTipIdx d1 d2 i).val = d1 + 1 + (i.val - (d1 - 1)) := by dsimp [armTipIdx]; simp [hi]
        simp only [ha, show ¬ (d1 + 1 + (i.val - (d1 - 1)) = 0) by omega,
          show ¬ (d1 + 1 + (i.val - (d1 - 1)) < d1) by omega,
          show ¬ (d1 + 1 + (i.val - (d1 - 1)) = d1) by omega, ↓reduceDIte]
        have hi' : (⟨(d1 - 1) + (d1 + 1 + (i.val - (d1 - 1)) - d1 - 1), by dsimp [kArms]; omega⟩ : Fin kArms) = i :=
          Fin.ext (by dsimp; omega)
        rw [hi']
  -- Combine all 4 pieces and match `LoopExpansion.expPHam`:
  dsimp only [H_join]
  rw [hre_add, hpartJoin]
  dsimp only [A, prodPiece, kronSum]
  rw [Matrix.add_kronecker, hre_add, hre_add, hpartS1, hpartS2, hpartRem]
  -- (a) All cells sum to `∑ i : Fin cTot, sysCellOp cTot 2 i cellHam`:
  have hcells_all :
      (∑ p : StarJoining.StarNode c1 (fun _ => n), LoopExpansion.sysCellOp cTot 2 (σ (Sum.inl (Sum.inl p))) cellHam) +
      (∑ p : StarJoining.StarNode c2 (fun _ => n), LoopExpansion.sysCellOp cTot 2 (σ (Sum.inl (Sum.inr p))) cellHam) +
      (∑ j : Fin k_w, LoopExpansion.sysCellOp cTot 2 (σ (Sum.inr (Sum.inl j))) cellHam) +
      (∑ r : Fin kArms, ∑ j : Fin k_a, LoopExpansion.sysCellOp cTot 2 (σ (Sum.inr (Sum.inr (r, j)))) cellHam) =
      ∑ i : Fin cTot, LoopExpansion.sysCellOp cTot 2 i cellHam := by
    have h1 := (Fintype.sum_sum_type (fun x : StarJoining.StarNode c1 (fun _ => n) ⊕ StarJoining.StarNode c2 (fun _ => n) =>
      LoopExpansion.sysCellOp cTot 2 (σ (Sum.inl x)) cellHam)).symm
    have h2 := (Fintype.sum_sum_type (fun x : Fin k_w ⊕ (Fin kArms × Fin k_a) =>
      LoopExpansion.sysCellOp cTot 2 (σ (Sum.inr x)) cellHam)).symm
    have h3 : (∑ r : Fin kArms, ∑ j : Fin k_a, LoopExpansion.sysCellOp cTot 2 (σ (Sum.inr (Sum.inr (r, j)))) cellHam) =
        ∑ rj : Fin kArms × Fin k_a, LoopExpansion.sysCellOp cTot 2 (σ (Sum.inr (Sum.inr rj))) cellHam :=
      (Fintype.sum_prod_type (fun rj : Fin kArms × Fin k_a =>
        LoopExpansion.sysCellOp cTot 2 (σ (Sum.inr (Sum.inr rj))) cellHam)).symm
    have h4 := (Fintype.sum_sum_type (fun x => LoopExpansion.sysCellOp cTot 2 (σ x) cellHam)).symm
    calc _ = ((∑ p, LoopExpansion.sysCellOp cTot 2 (σ (Sum.inl (Sum.inl p))) cellHam) +
              (∑ p, LoopExpansion.sysCellOp cTot 2 (σ (Sum.inl (Sum.inr p))) cellHam)) +
             ((∑ j, LoopExpansion.sysCellOp cTot 2 (σ (Sum.inr (Sum.inl j))) cellHam) +
              (∑ rj : Fin kArms × Fin k_a, LoopExpansion.sysCellOp cTot 2 (σ (Sum.inr (Sum.inr rj))) cellHam)) := by rw [h3]; abel
      _ = ∑ x, LoopExpansion.sysCellOp cTot 2 (σ x) cellHam := by rw [h1, h2, h4]
      _ = ∑ i : Fin cTot, LoopExpansion.sysCellOp cTot 2 i cellHam :=
            σ.sum_comp (fun i => LoopExpansion.sysCellOp cTot 2 i cellHam)
  -- (b) All wire bonds sum to `∑ j : Fin (m - 1), sysConn (wire j) (wire (j + 1))`:
  have hwire_bonds :
      (∑ j : Fin (n - 1), sysConn (σ (Sum.inl (Sum.inl ⟨⟨0, by dsimp [c1, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val, by dsimp; omega⟩⟩)))
          (σ (Sum.inl (Sum.inl ⟨⟨0, by dsimp [c1, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val + 1, by dsimp; omega⟩⟩)))) +
      sysConn (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨n - 1, by omega⟩)
        (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨n, by omega⟩) +
      (∑ j : Fin (k_w - 1), sysConn (σ (Sum.inr (Sum.inl ⟨j.val, by omega⟩)))
          (σ (Sum.inr (Sum.inl ⟨j.val + 1, by omega⟩)))) +
      sysConn (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨m - n - 1, by omega⟩)
        (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨m - n, by omega⟩) +
      (∑ j : Fin (n - 1), sysConn (σ (Sum.inl (Sum.inr ⟨⟨0, by dsimp [c2, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val + 1, by dsimp; omega⟩⟩)))
          (σ (Sum.inl (Sum.inr ⟨⟨0, by dsimp [c2, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val, by dsimp; omega⟩⟩)))) =
      ∑ j : Fin (m - 1), sysConn (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨j.val, by omega⟩)
        (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨j.val + 1, by omega⟩) := by
    let eW : ((Fin (n - 1) ⊕ Fin (k_w - 1)) ⊕ Fin (n - 1)) ⊕ Bool ≃ Fin (m - 1) :=
      { toFun
          | Sum.inl (Sum.inl (Sum.inl j)) => ⟨j.val, by omega⟩
          | Sum.inl (Sum.inl (Sum.inr j)) => ⟨n + j.val, by dsimp [k_w] at j; omega⟩
          | Sum.inl (Sum.inr j) => ⟨m - 2 - j.val, by omega⟩
          | Sum.inr false => ⟨n - 1, by omega⟩
          | Sum.inr true => ⟨m - n - 1, by omega⟩
        invFun := fun k =>
          if h1 : k.val < n - 1 then Sum.inl (Sum.inl (Sum.inl ⟨k.val, h1⟩))
          else if h2 : k.val = n - 1 then Sum.inr false
          else if h3 : k.val < m - n - 1 then Sum.inl (Sum.inl (Sum.inr ⟨k.val - n, by dsimp [k_w]; omega⟩))
          else if h4 : k.val = m - n - 1 then Sum.inr true
          else Sum.inl (Sum.inr ⟨m - 2 - k.val, by omega⟩)
        left_inv := by
          rintro (((j | j) | j) | side)
          · simp [j.isLt]
          · have ha : ¬ (n + j.val < n - 1) := by omega
            have hb : ¬ (n + j.val = n - 1) := by omega
            have hc : n + j.val < m - n - 1 := by dsimp [k_w] at j; omega
            simp only [ha, hb, hc, ↓reduceDIte]
            exact congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Fin.ext (by dsimp; omega))
          · have ha : ¬ (m - 2 - j.val < n - 1) := by omega
            have hb : ¬ (m - 2 - j.val = n - 1) := by omega
            have hc : ¬ (m - 2 - j.val < m - n - 1) := by omega
            have hd : ¬ (m - 2 - j.val = m - n - 1) := by omega
            simp only [ha, hb, hc, hd, ↓reduceDIte]
            exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by dsimp; omega))
          · cases side with
            | false => simp
            | true =>
              have ha : ¬ (m - n - 1 < n - 1) := by omega
              have hb : ¬ (m - n - 1 = n - 1) := by omega
              simp [ha, hb]
        right_inv := fun k => by
          by_cases h1 : k.val < n - 1
          · simp only [h1, ↓reduceDIte]
          · by_cases h2 : k.val = n - 1
            · dsimp only; rw [dite_eq_right h1, dite_eq_left h2]; exact Fin.ext (by dsimp; omega)
            · by_cases h3 : k.val < m - n - 1
              · dsimp only; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]; exact Fin.ext (by dsimp; omega)
              · by_cases h4 : k.val = m - n - 1
                · dsimp only; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_left h4]
                  exact Fin.ext (by dsimp; omega)
                · dsimp only; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]
                  exact Fin.ext (by dsimp; omega) }
    rw [← eW.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
    have hrearr : ∀ a1 a2 a3 a4 a5 : Matrix (LoopExpansion.SysPhys cTot 2) (LoopExpansion.SysPhys cTot 2) ℂ,
        a1 + a2 + a3 + a4 + a5 = ((a1 + a3) + a5) + (a4 + a2) := fun _ _ _ _ _ => by abel
    rw [hrearr]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) (congrArg₂ (· + ·) ?_ ?_)
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [eW, Equiv.coe_fn_mk, σ, expPCellEquivP, expPCellDomainEquiv0, LoopExpansion.expPWireCell, Equiv.trans_apply]
      rw [dite_eq_left rfl, dite_eq_left rfl]
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [eW, Equiv.coe_fn_mk, σ, expPCellEquivP, expPCellDomainEquiv0, LoopExpansion.expPWireCell, Equiv.trans_apply]
      rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [eW, Equiv.coe_fn_mk, σ, expPCellEquivP, expPCellDomainEquiv0, LoopExpansion.expPWireCell, Equiv.trans_apply]
      rw [dite_eq_left rfl, dite_eq_left rfl]
      congr 1
      · congr 1; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
      · congr 1; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · dsimp only [eW, Equiv.coe_fn_mk]; congr 1; congr 1; exact Fin.ext (by dsimp; omega)
    · dsimp only [eW, Equiv.coe_fn_mk]; congr 1; congr 1; exact Fin.ext (by dsimp; omega)
  -- (c) All auxiliary arm bonds sum to `∑ r : Fin kArms, ∑ j : Fin (halfLen - 1), sysConn (arm r j) (arm r (j + 1))`:
  have harm_bonds :
      (∑ i : Fin (d1 - 1), ∑ j : Fin (n - 1),
        sysConn (σ (Sum.inl (Sum.inl ⟨⟨1 + i.val, by dsimp [c1, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val, by dsimp; omega⟩⟩)))
          (σ (Sum.inl (Sum.inl ⟨⟨1 + i.val, by dsimp [c1, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val + 1, by dsimp; omega⟩⟩)))) +
      (∑ i : Fin (d2 - 1), ∑ j : Fin (n - 1),
        sysConn (σ (Sum.inl (Sum.inr ⟨⟨1 + i.val, by dsimp [c2, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val, by dsimp; omega⟩⟩)))
          (σ (Sum.inl (Sum.inr ⟨⟨1 + i.val, by dsimp [c2, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val + 1, by dsimp; omega⟩⟩)))) +
      (∑ r : Fin kArms, sysConn (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) r ⟨n - 1, by omega⟩)
        (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) r ⟨n, by omega⟩)) +
      (∑ r : Fin kArms, ∑ j : Fin (k_a - 1),
        sysConn (σ (Sum.inr (Sum.inr (r, ⟨j.val, by omega⟩)))) (σ (Sum.inr (Sum.inr (r, ⟨j.val + 1, by omega⟩))))) =
      ∑ r : Fin kArms, ∑ j : Fin (halfLen - 1),
        sysConn (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) r ⟨j.val, by omega⟩)
          (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) r ⟨j.val + 1, by omega⟩) := by
    have hfront : (∑ i : Fin (d1 - 1), ∑ j : Fin (n - 1),
          sysConn (σ (Sum.inl (Sum.inl ⟨⟨1 + i.val, by dsimp [c1, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val, by dsimp; omega⟩⟩)))
            (σ (Sum.inl (Sum.inl ⟨⟨1 + i.val, by dsimp [c1, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val + 1, by dsimp; omega⟩⟩)))) +
        (∑ i : Fin (d2 - 1), ∑ j : Fin (n - 1),
          sysConn (σ (Sum.inl (Sum.inr ⟨⟨1 + i.val, by dsimp [c2, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val, by dsimp; omega⟩⟩)))
            (σ (Sum.inl (Sum.inr ⟨⟨1 + i.val, by dsimp [c2, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val + 1, by dsimp; omega⟩⟩)))) =
        ∑ r : Fin kArms, ∑ j : Fin (n - 1),
          sysConn (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) r ⟨j.val, by omega⟩)
            (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) r ⟨j.val + 1, by omega⟩) := by
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
        (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      · dsimp only [σ, expPCellEquivP, expPCellDomainEquiv0, LoopExpansion.expPArmCell, Equiv.trans_apply, Equiv.coe_fn_mk]
        rw [dite_eq_right (by omega : ¬ 1 + i.val = 0), dite_eq_right (by omega : ¬ 1 + i.val = 0)]
        congr 1 <;> (congr 1; exact congrArg Sum.inr (Sigma.ext (Fin.ext (by simp)) (heq_of_eq (Fin.ext rfl))))
      · dsimp only [σ, expPCellEquivP, expPCellDomainEquiv0, LoopExpansion.expPArmCell, Equiv.trans_apply, Equiv.coe_fn_mk]
        rw [dite_eq_right (by omega : ¬ 1 + i.val = 0), dite_eq_right (by omega : ¬ 1 + i.val = 0)]
        congr 1 <;> (congr 1; exact congrArg Sum.inr (Sigma.ext (Fin.ext (by simp)) (heq_of_eq (Fin.ext rfl))))
    rw [hfront, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    let eA : (Fin (n - 1) ⊕ Unit) ⊕ Fin (k_a - 1) ≃ Fin (halfLen - 1) :=
      { toFun
          | Sum.inl (Sum.inl j) => ⟨j.val, by omega⟩
          | Sum.inl (Sum.inr ()) => ⟨n - 1, by omega⟩
          | Sum.inr j => ⟨n + j.val, by dsimp [k_a] at j; omega⟩
        invFun := fun k =>
          if h1 : k.val < n - 1 then Sum.inl (Sum.inl ⟨k.val, h1⟩)
          else if h2 : k.val = n - 1 then Sum.inl (Sum.inr ())
          else Sum.inr ⟨k.val - n, by dsimp [k_a]; omega⟩
        left_inv := by
          rintro ((j | ⟨⟩) | j)
          · simp [j.isLt]
          · simp
          · have ha : ¬ (n + j.val < n - 1) := by omega
            have hb : ¬ (n + j.val = n - 1) := by omega
            simp only [ha, hb, ↓reduceDIte]
            exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
        right_inv := fun k => by
          by_cases h1 : k.val < n - 1
          · simp only [h1, ↓reduceDIte]
          · by_cases h2 : k.val = n - 1
            · dsimp only; rw [dite_eq_right h1, dite_eq_left h2]; exact Fin.ext (by dsimp; omega)
            · dsimp only; rw [dite_eq_right h1, dite_eq_right h2]; exact Fin.ext (by dsimp; omega) }
    rw [← eA.sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => rfl) ?_)
      (Finset.sum_congr rfl fun j _ => ?_)
    · dsimp only [eA, Equiv.coe_fn_mk]; congr 1; congr 1; exact Fin.ext (by dsimp; omega)
    · dsimp only [eA, Equiv.coe_fn_mk, σ, expPCellEquivP, expPCellDomainEquiv0, LoopExpansion.expPArmCell, Equiv.trans_apply]
      rfl
  -- (d) Split Star 1 arm bonds into `r = 0` (wire) + `r ≥ 1` (aux arms):
  have hS1_bonds : (∑ r : Fin d1, ∑ j : Fin (n - 1),
        sysConn (σ (Sum.inl (Sum.inl ⟨r, ⟨j.val, by dsimp; omega⟩⟩))) (σ (Sum.inl (Sum.inl ⟨r, ⟨j.val + 1, by dsimp; omega⟩⟩)))) =
      (∑ j : Fin (n - 1), sysConn (σ (Sum.inl (Sum.inl ⟨⟨0, by dsimp [c1, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val, by dsimp; omega⟩⟩)))
          (σ (Sum.inl (Sum.inl ⟨⟨0, by dsimp [c1, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val + 1, by dsimp; omega⟩⟩)))) +
      (∑ i : Fin (d1 - 1), ∑ j : Fin (n - 1),
        sysConn (σ (Sum.inl (Sum.inl ⟨⟨1 + i.val, by dsimp [c1, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val, by dsimp; omega⟩⟩)))
          (σ (Sum.inl (Sum.inl ⟨⟨1 + i.val, by dsimp [c1, StarJoining.CenterKind.deg]; omega⟩, ⟨j.val + 1, by dsimp; omega⟩⟩)))) :=
    sum_fin_split_head hd11 (fun r : Fin d1 => ∑ j : Fin (n - 1),
      sysConn (σ (Sum.inl (Sum.inl ⟨r, ⟨j.val, by dsimp; omega⟩⟩))) (σ (Sum.inl (Sum.inl ⟨r, ⟨j.val + 1, by dsimp; omega⟩⟩))))
  -- (e) Contacts match `((if b then 1 else 0 : ℝ) : ℂ) • (...)`:
  have hcontacts :
      (if b then
        LoopExpansion.freeLeftConnector cTot 2 ⟨0, by omega⟩ (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨0, by omega⟩) +
        ∑ i : Fin (d1 - 1), LoopExpansion.freeLeftConnector cTot 2 ⟨0, by omega⟩
          (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) ⟨i.val, by omega⟩ ⟨0, by omega⟩)
      else 0) +
      (if b then
        LoopExpansion.freeRightConnector cTot 2 ⟨1, by omega⟩ (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨m - 1, by omega⟩) +
        ∑ i : Fin (d2 - 1), LoopExpansion.freeLeftConnector cTot 2 ⟨1, by omega⟩
          (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) ⟨(d1 - 1) + i.val, by omega⟩ ⟨0, by omega⟩)
      else 0) =
      (((if b then (1 : ℝ) else 0) : ℝ) : ℂ) •
        (LoopExpansion.freeLeftConnector cTot 2 ⟨0, by omega⟩ (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨0, by omega⟩) +
         LoopExpansion.freeRightConnector cTot 2 ⟨1, by omega⟩ (LoopExpansion.expPWireCell m kArms (fun _ => halfLen) ⟨m - 1, by omega⟩) +
         ∑ r : Fin kArms, LoopExpansion.freeLeftConnector cTot 2 (LoopExpansion.sideFreeIdx (pairArmSide d1 d2 r))
           (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) r ⟨0, by omega⟩)) := by
    cases b with
    | false => simp
    | true =>
      simp only [↓reduceIte, Complex.ofReal_one, one_smul]
      have harms_c : (∑ r : Fin kArms, LoopExpansion.freeLeftConnector cTot 2
            (LoopExpansion.sideFreeIdx (pairArmSide d1 d2 r))
            (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) r ⟨0, by omega⟩)) =
          (∑ i : Fin (d1 - 1), LoopExpansion.freeLeftConnector cTot 2 ⟨0, by omega⟩
            (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) ⟨i.val, by omega⟩ ⟨0, by omega⟩)) +
          (∑ i : Fin (d2 - 1), LoopExpansion.freeLeftConnector cTot 2 ⟨1, by omega⟩
            (LoopExpansion.expPArmCell m kArms (fun _ => halfLen) ⟨(d1 - 1) + i.val, by omega⟩ ⟨0, by omega⟩)) := by
        rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
        · have hside : LoopExpansion.sideFreeIdx (pairArmSide d1 d2 (finSumFinEquiv (Sum.inl i))) = ⟨0, by omega⟩ := by
            simp [pairArmSide, LoopExpansion.sideFreeIdx, show ¬ (d1 - 1 ≤ i.val) by omega]
          rw [hside]; rfl
        · have hside : LoopExpansion.sideFreeIdx (pairArmSide d1 d2 (finSumFinEquiv (Sum.inr i))) = ⟨1, by omega⟩ := by
            simp [pairArmSide, LoopExpansion.sideFreeIdx]
          rw [hside]; rfl
      have h4 : ∀ a b c d : Matrix (LoopExpansion.SysPhys cTot 2) (LoopExpansion.SysPhys cTot 2) ℂ,
          (a + b) + (c + d) = a + c + (b + d) := fun _ _ _ _ => by abel
      rw [harms_c, h4]
  -- Final assembly:
  have hrearr_all : ∀ (a1 a2 a3 a4 b1 b2 b3 b4 b5 c1' c2' c3' c4' d1' d2' :
      Matrix (LoopExpansion.SysPhys cTot 2) (LoopExpansion.SysPhys cTot 2) ℂ),
      (((a1 + (b1 + c1') + d1') + (a2 + b5 + c2' + d2')) + (a3 + b3 + a4 + c4')) + (b2 + b4 + c3') =
      (a1 + a2 + a3 + a4) + (b1 + b2 + b3 + b4 + b5) + (c1' + c2' + c3' + c4') + (d1' + d2') :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by abel
  unfold LoopExpansion.expPHam
  rw [hS1_bonds, hrearr_all, hcells_all, hwire_bonds, harm_bonds, hcontacts]

set_option synthInstance.maxSize 512 in
private lemma expP_joined_trace_eq {d1 d2 m halfLen n : ℕ}
    (hm : 0 < m) (hd11 : 1 ≤ d1) (hd13 : d1 ≤ 3) (hd21 : 1 ≤ d2) (hd23 : d2 ≤ 3)
    (hn1 : 1 ≤ n) (h2n : 2 * n < m) (hn_h : n < halfLen) (u : Fin n → Bool) (τ : ℝ) :
    let c1 : StarJoining.CenterKind := .qubit d1 hd11 hd13
    let c2 : StarJoining.CenterKind := .qubit d2 hd21 hd23
    let kArms := (d1 - 1) + (d2 - 1)
    let A := prodPiece (shortStarPiece c1 n hn1) (shortStarPiece c2 n hn1)
    ∀ (hH_join : ∀ j : Fin n,
      (kronSum (A.H (u j)) (pairRemCellsHam (m - 2 * n) kArms (halfLen - n) +
          (pairRemConnList (m - 2 * n) kArms (halfLen - n)).sum) +
        ∑ r : Fin (d1 + d2), ∑ β : Fin 3,
          ((1 : ℝ) : ℂ) • (A.tip r β ⊗ₖ pairRemTips d1 d2 (m - 2 * n) (halfLen - n) (by omega) (by omega) r β)).IsHermitian),
      (((starRotX c1 n ⊗ₖ starRotX c2 n) ⊗ₖ pairRemRotX (m - 2 * n) kArms (halfLen - n)) *
        finProd (fun j : Fin n => hermExp (hH_join j) τ)).trace =
        LoopExpansion.expPW m hm kArms (fun _ => halfLen) (fun _ => by omega) (pairArmSide d1 d2) τ (cfgToFinset u) := by
  intro c1 c2 kArms A hH_join
  let e := expPJoinEquiv hd11 hd13 hd21 hd23 h2n hn_h
  let JIdx := (StarJoining.StarIdx c1 (fun _ => n) × StarJoining.StarIdx c2 (fun _ => n)) ×
    PairRemIdx (m - 2 * n) kArms (halfLen - n)
  have hre_mul : ∀ X Y : Matrix JIdx JIdx ℂ,
      Matrix.reindex e e (X * Y) = Matrix.reindex e e X * Matrix.reindex e e Y := fun X Y => by
    simp only [Matrix.reindex_apply]; exact (Matrix.submatrix_mul_equiv X Y e.symm e.symm e.symm).symm
  rw [trace_reindex_eq_local e, hre_mul, expPJoin_rotX_reindex, reindex_finProd_local e, finProd_eq_list_prod_local]
  unfold LoopExpansion.expPW
  refine congrArg (fun M => (LoopExpansion.sysGlobalRot (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2 * M).trace)
    (congrArg LoopExpansion.wordMatProd (funext fun j => ?_))
  rw [hermExp, ← StarJoining.hermFunGen_reindex e]
  have h1_drop : kronSum ((prodPiece (shortStarPiece c1 n hn1) (shortStarPiece c2 n hn1)).H (u j))
        (pairRemCellsHam (m - 2 * n) kArms (halfLen - n) + (pairRemConnList (m - 2 * n) kArms (halfLen - n)).sum) +
      ∑ r : Fin (d1 + d2), ∑ β : Fin 3,
        ((1 : ℝ) : ℂ) • ((prodPiece (shortStarPiece c1 n hn1) (shortStarPiece c2 n hn1)).tip r β ⊗ₖ
          pairRemTips d1 d2 (m - 2 * n) (halfLen - n) (by omega) (by omega) r β) =
      kronSum ((prodPiece (shortStarPiece c1 n hn1) (shortStarPiece c2 n hn1)).H (u j))
        (pairRemCellsHam (m - 2 * n) kArms (halfLen - n) + (pairRemConnList (m - 2 * n) kArms (halfLen - n)).sum) +
      ∑ r : Fin (d1 + d2), ∑ β : Fin 3,
        ((prodPiece (shortStarPiece c1 n hn1) (shortStarPiece c2 n hn1)).tip r β ⊗ₖ
          pairRemTips d1 d2 (m - 2 * n) (halfLen - n) (by omega) (by omega) r β) := by
    refine congrArg (kronSum _ _ + ·) (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun β _ => by simp)
  have hHj := (congrArg (Matrix.reindex e e) h1_drop).trans
    (expPJoin_ham_reindex hd11 hd13 hd21 hd23 hn1 h2n hn_h (u j))
  rw [switchInd_cfgToFinset]
  have hH_P : (LoopExpansion.expPHam m hm kArms (fun _ => halfLen) (fun _ => by omega)
      (pairArmSide d1 d2) (if u j then 1 else 0)).IsHermitian := by
    rw [← hHj]; exact StarJoining.isHermitian_reindex e (hH_join j)
  have hcongr : ∀ {X Y : Matrix (LoopExpansion.SysPhys (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2)
        (LoopExpansion.SysPhys (LoopExpansion.expPCells m kArms (fun _ => halfLen)) 2) ℂ}
      (hX : X.IsHermitian) (hY : Y.IsHermitian), X = Y →
      hermFunGen hX (fun x => Real.exp (-τ * x)) = NormedSpace.exp (((-τ : ℝ) : ℂ) • Y) := by
    rintro X _ hX hY rfl
    rw [Complex.ofReal_neg, ← hermExp_eq_matrix_exp hX τ]; rfl
  exact hcongr _ hH_P hHj

/-- Reference energy `E_{*,P}(u)` for Experiment `P` (Section 5.3). -/
noncomputable def E_ref_P (h_base : BaseTraceHyp) (d1 d2 m halfLen : ℕ)
    (hd11 : 1 ≤ d1) (hd13 : d1 ≤ 3) (hd21 : 1 ≤ d2) (hd23 : d2 ≤ 3) (u : Bool) : ℝ :=
  let kArms := (d1 - 1) + (d2 - 1)
  ((m + kArms * halfLen : ℕ) : ℝ) * bulkEnergy h_base +
    (kArms : ℝ) * boundaryEnergy h_base +
    StarJoining.starEnergyOffset h_base (.qubit d1 hd11 hd13) u +
    StarJoining.starEnergyOffset h_base (.qubit d2 hd21 hd23) u

/-- Normalized signal `F_P(u)` for Experiment `P` (Section 5.3):
    `F_P(u) = ρ^{-m} * exp(τ ∑_j E_{*,P}(u_j)) * W_P(cfgToFinset u)`. -/
noncomputable def F_P (h_base : BaseTraceHyp) (d1 d2 m halfLen : ℕ)
    (hd11 : 1 ≤ d1) (hd13 : d1 ≤ 3) (hd21 : 1 ≤ d2) (hd23 : d2 ≤ 3)
    (hm : 0 < m) (hh : 0 < halfLen) (ρ τ : ℝ) {n : ℕ} (u : Fin n → Bool) : ℂ :=
  ((ρ⁻¹ ^ m * Real.exp (τ * ∑ j : Fin n, E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (u j)) : ℝ) : ℂ) *
    LoopExpansion.expPW m hm ((d1 - 1) + (d2 - 1)) (fun _ => halfLen) (fun _ => hh) (pairArmSide d1 d2) τ (cfgToFinset u)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
private lemma expP_Ls_tendsto (h_base : BaseTraceHyp) {d1 d2 m halfLen n : ℕ}
    (hd11 : 1 ≤ d1) (hd13 : d1 ≤ 3) (hd21 : 1 ≤ d2) (hd23 : d2 ≤ 3)
    (hm : 0 < m) (hh : 0 < halfLen) (hn1 : 1 ≤ n) (h2n : 2 * n < m) (hn_h : n < halfLen)
    {B τ ρ : ℝ} (hB_pos : 0 < B) (hτ_nn : 0 ≤ τ) (hnτ_eq : (n : ℝ) * τ = B)
    (u : Fin n → Bool) :
    let c1 : StarJoining.CenterKind := .qubit d1 hd11 hd13
    let c2 : StarJoining.CenterKind := .qubit d2 hd21 hd23
    let kArms : ℕ := (d1 - 1) + (d2 - 1)
    let k_w : ℕ := m - 2 * n
    let k_a : ℕ := halfLen - n
    let E_star1 : Bool → ℝ := fun b => (c1.deg : ℝ) * (n : ℝ) * bulkEnergy h_base + StarJoining.starEnergyOffset h_base c1 b
    let E_star2 : Bool → ℝ := fun b => (c2.deg : ℝ) * (n : ℝ) * bulkEnergy h_base + StarJoining.starEnergyOffset h_base c2 b
    let A_P := prodPiece (shortStarPiece c1 n hn1) (shortStarPiece c2 n hn1)
    let X1 := starRotX c1 n
    let X2 := starRotX c2 n
    Tendsto (fun s : ℕ =>
        ((ρ⁻¹ ^ m : ℝ) : ℂ) * ∑ h : Fin (d1 + d2) → HistIdx (n * s),
          (((Real.exp (τ * ∑ j : Fin n, (E_star1 (u j) + E_star2 (u j))) : ℝ) : ℂ) *
            multiPieceVec A_P (X1 ⊗ₖ X2) u s τ h) *
          (((StarJoining.oddProj (n * s) * (StarJoining.normTransferMatX h_base (n * s) B) ^ k_w)
              (h ⟨0, by omega⟩) (h ⟨d1, by omega⟩) *
            ∏ i : Fin kArms, (Real.exp (B * boundaryEnergy h_base) *
              ((StarJoining.normTransferMatX h_base (n * s) B) ^ k_a *ᵥ StarJoining.freeVec (n * s))
                (h (armTipIdx d1 d2 i))) : ℝ) : ℂ))
      atTop (nhds (F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 hm hh ρ τ u)) := by
  intro c1 c2 kArms k_w k_a E_star1 E_star2 A_P X1 X2
  have hn_pos : 0 < n := by omega
  have hkw : 0 < k_w := by dsimp [k_w]; omega
  have hka : 0 < k_a := by dsimp [k_a]; omega
  let A1 := shortStarPiece c1 n hn1
  let A2 := shortStarPiece c2 n hn1
  let wArm : ∀ s : ℕ, HistIdx (n * s) → ℝ := fun s ha =>
    Real.exp (B * boundaryEnergy h_base) *
      ((StarJoining.normTransferMatX h_base (n * s) B) ^ k_a *ᵥ StarJoining.freeVec (n * s)) ha
  let sgn1 : Fin (d1 + d2) → Fin 4 → ℝ := fun _ _ => 1
  have hlim := tendsto_multiSlice_contract_step hn_pos A_P
    (pairRemCellsHam_isHermitian k_w kArms k_a) (pairRemConnList k_w kArms k_a)
    (pairRemConnList_isHermitian k_w kArms k_a) (pairRemTips d1 d2 k_w k_a hkw hka)
    (pairRemTips_isHermitian d1 d2 k_w k_a hkw hka) sgn1 (fun _ => rfl)
    (X1 ⊗ₖ X2) (pairRemRotX k_w kArms k_a) u hτ_nn
  have hval := expP_joined_trace_eq hm hd11 hd13 hd21 hd23 hn1 h2n hn_h u τ (fun j => by
    refine Matrix.IsHermitian.add (kronSum_isHermitian (A_P.hH (u j)) ?_) ?_
    · rw [pairRem_cells_add_conns]
      exact kronSum_isHermitian (openChainHam_isHermitian k_w) (piSum_isHermitian fun _ => openChainHam_isHermitian k_a)
    · rw [Matrix.IsHermitian, conjTranspose_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [conjTranspose_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, Matrix.conjTranspose_kronecker,
        (A_P.htip r β).eq, (pairRemTips_isHermitian d1 d2 k_w k_a hkw hka r β).eq])
  have hlim' : Tendsto (fun s : ℕ => ∑ h : Fin (d1 + d2) → HistIdx (n * s),
        (∏ r : Fin (d1 + d2), ∏ ℓ : Fin (n * s), ((sgn1 r (h r ℓ) : ℝ) : ℂ)) *
          multiPieceVec A_P (X1 ⊗ₖ X2) u s τ h *
          (pairRemRotX k_w kArms k_a *
            rawStepProp (pairRemCellsHam_isHermitian k_w kArms k_a) (pairRemConnList k_w kArms k_a)
              (pairRemTips d1 d2 k_w k_a hkw hka) (n * s) ((n : ℝ) * τ) h).trace) atTop
      (nhds (LoopExpansion.expPW m hm kArms (fun _ => halfLen) (fun _ => hh) (pairArmSide d1 d2) τ (cfgToFinset u))) := by
    dsimp only at hlim
    rw [← hval]
    exact hlim
  let sc : ℝ := ρ⁻¹ ^ m * Real.exp (τ * ∑ j : Fin n, E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (u j))
  have hmul := hlim'.const_mul ((sc : ℝ) : ℂ)
  refine hmul.congr fun s => ?_
  dsimp only [sc]
  rw [Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hsgn : (∏ r : Fin (d1 + d2), ∏ ℓ : Fin (n * s), ((sgn1 r (h r ℓ) : ℝ) : ℂ)) = 1 := by simp [sgn1]
  rw [hsgn, one_mul, hnτ_eq, pairRem_rawStepProp_trace hd11 hd21 hkw hka (n * s) hB_pos.le h]
  have hexp_match : Real.exp (τ * ∑ j : Fin n, (E_star1 (u j) + E_star2 (u j))) *
      (Real.exp (B * (k_w : ℝ) * bulkEnergy h_base) *
       Real.exp (B * ((kArms : ℝ) * ((k_a : ℝ) * bulkEnergy h_base + boundaryEnergy h_base)))) =
      Real.exp (τ * ∑ j : Fin n, E_ref_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 (u j)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have hkw_c : (k_w : ℝ) = (m : ℝ) - 2 * (n : ℝ) := by
      dsimp [k_w]; rw [Nat.cast_sub (by omega : 2 * n ≤ m)]; push_cast; ring
    have hka_c : (k_a : ℝ) = (halfLen : ℝ) - (n : ℝ) := by
      dsimp [k_a]; rw [Nat.cast_sub (by omega : n ≤ halfLen)]
    have hkArms_eq : ((d1 - 1 : ℕ) : ℝ) + ((d2 - 1 : ℕ) : ℝ) = (kArms : ℝ) := by
      dsimp [kArms]; push_cast; rfl
    have hd_sum : (d1 : ℝ) + (d2 : ℝ) = 2 + (kArms : ℝ) := by
      rw [← hkArms_eq, Nat.cast_sub hd11, Nat.cast_sub hd21]; push_cast; ring
    dsimp only [E_star1, E_star2, E_ref_P, c1, c2, StarJoining.CenterKind.deg]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hkw_c, hka_c]
    push_cast; rw [hkArms_eq, ← hnτ_eq]
    linear_combination (n : ℝ) * (n : ℝ) * τ * bulkEnergy h_base * hd_sum
  have hnorm_w : (StarJoining.normTransferMatX h_base (n * s) B) ^ k_w =
      Real.exp (B * (k_w : ℝ) * bulkEnergy h_base) • (StarJoining.transferMatX (n * s) B) ^ k_w := by
    change (Real.exp (B * bulkEnergy h_base) • StarJoining.transferMatX (n * s) B) ^ k_w = _
    rw [smul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hnorm_a : ∀ ha : HistIdx (n * s),
      wArm s ha = Real.exp (B * ((k_a : ℝ) * bulkEnergy h_base + boundaryEnergy h_base)) *
        ((StarJoining.transferMatX (n * s) B) ^ k_a) ha (freeHist (n * s)) := fun ha => by
    dsimp only [wArm]
    have hpow : (StarJoining.normTransferMatX h_base (n * s) B) ^ k_a =
        Real.exp (B * (k_a : ℝ) * bulkEnergy h_base) • (StarJoining.transferMatX (n * s) B) ^ k_a := by
      change (Real.exp (B * bulkEnergy h_base) • StarJoining.transferMatX (n * s) B) ^ k_a = _
      rw [smul_pow, ← Real.exp_nat_mul]; congr 2; ring
    have hfree : ((StarJoining.transferMatX (n * s) B) ^ k_a *ᵥ StarJoining.freeVec (n * s)) ha =
        ((StarJoining.transferMatX (n * s) B) ^ k_a) ha (freeHist (n * s)) := by
      simp [StarJoining.freeVec, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hpow, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hfree, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hprod_arms : (∏ i : Fin kArms, wArm s (h (armTipIdx d1 d2 i))) =
      Real.exp (B * ((kArms : ℝ) * ((k_a : ℝ) * bulkEnergy h_base + boundaryEnergy h_base))) *
      ∏ i : Fin kArms, ((StarJoining.transferMatX (n * s) B) ^ k_a) (h (armTipIdx d1 d2 i)) (freeHist (n * s)) := by
    simp_rw [hnorm_a, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_nat_mul]
    congr 2; ring
  by_cases hmv0 : multiPieceVec A_P (X1 ⊗ₖ X2) u s τ h = 0
  · simp [hmv0]
  · by_cases harm0 : ∏ i : Fin kArms, wArm s (h (armTipIdx d1 d2 i)) = 0
    · have htr0 : (∏ i : Fin kArms,
          ((StarJoining.transferMatX (n * s) B) ^ k_a) (h (armTipIdx d1 d2 i)) (freeHist (n * s))) = 0 := by
        rw [hprod_arms] at harm0
        exact (mul_eq_zero.mp harm0).resolve_left (Real.exp_pos _).ne'
      have htr0C : (∏ i : Fin kArms,
          ((((StarJoining.transferMatX (n * s) B) ^ k_a) (h (armTipIdx d1 d2 i)) (freeHist (n * s)) : ℝ) : ℂ)) = 0 := by
        rw [← Complex.ofReal_prod, htr0, Complex.ofReal_zero]
      have harm0' : (∏ i : Fin kArms, Real.exp (B * boundaryEnergy h_base) *
          ((StarJoining.normTransferMatX h_base (n * s) B) ^ k_a *ᵥ StarJoining.freeVec (n * s))
            (h (armTipIdx d1 d2 i))) = 0 := harm0
      rw [harm0', htr0C]; simp
    · have hmv1_ne : multiPieceVec A1 X1 u s τ (fun r : Fin d1 => h ⟨r.val, by omega⟩) ≠ 0 := by
        have hsplit := multiPieceVec_prodPiece A1 A2 X1 X2 u s τ h
        change multiPieceVec (prodPiece A1 A2) (X1 ⊗ₖ X2) u s τ h ≠ 0 at hmv0
        rw [hsplit] at hmv0
        exact left_ne_zero_of_mul hmv0
      have hpar_prod : ∏ r : Fin d1, StarJoining.paritySign (n * s) (h ⟨r.val, by omega⟩) = -1 :=
        qubitStar_multiPieceVec_parity hd11 hd13 hn1 u s τ (fun r => h ⟨r.val, by omega⟩) hmv1_ne
      have harm_ne : ∀ i : Fin kArms, wArm s (h (armTipIdx d1 d2 i)) ≠ 0 := fun i hi =>
        harm0 (Finset.prod_eq_zero (Finset.mem_univ i) hi)
      have hpar_arm : ∀ i : Fin kArms, StarJoining.paritySign (n * s) (h (armTipIdx d1 d2 i)) = 1 := fun i => by
        apply armVec_parity_eq_one h_base (n * s) k_a B
        intro hz; exact harm_ne i (by simp [wArm, hz])
      have hpar0 : StarJoining.paritySign (n * s) (h ⟨0, by omega⟩) = -1 := by
        have hsplit : (∏ r : Fin d1, StarJoining.paritySign (n * s) (h ⟨r.val, by omega⟩)) =
            StarJoining.paritySign (n * s) (h ⟨0, by omega⟩) *
            ∏ i : Fin (d1 - 1), StarJoining.paritySign (n * s) (h ⟨1 + i.val, by omega⟩) :=
          prod_fin_split_head hd11 (fun r : Fin d1 => StarJoining.paritySign (n * s) (h ⟨r.val, by omega⟩))
        have haux1 : ∏ i : Fin (d1 - 1), StarJoining.paritySign (n * s) (h ⟨1 + i.val, by omega⟩) = 1 := by
          refine Finset.prod_eq_one fun i _ => ?_
          have hidx : (⟨1 + i.val, by omega⟩ : Fin (d1 + d2)) = armTipIdx d1 d2 ⟨i.val, by omega⟩ := by
            dsimp [armTipIdx]; rw [dite_eq_left i.isLt]
          rw [hidx]; exact hpar_arm ⟨i.val, by omega⟩
        rw [hsplit, haux1, mul_one] at hpar_prod; exact hpar_prod
      have hodd_eq : (StarJoining.oddProj (n * s) * (StarJoining.normTransferMatX h_base (n * s) B) ^ k_w)
            (h ⟨0, by omega⟩) (h ⟨d1, by omega⟩) =
          Real.exp (B * (k_w : ℝ) * bulkEnergy h_base) *
            ((StarJoining.transferMatX (n * s) B) ^ k_w) (h ⟨0, by omega⟩) (h ⟨d1, by omega⟩) := by
        rw [hnorm_w, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
        unfold StarJoining.oddProj StarJoining.parityOp
        rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
        simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul, smul_eq_mul, hpar0]
        ring
      have hprod_arms' : (∏ i : Fin kArms, Real.exp (B * boundaryEnergy h_base) *
            ((StarJoining.normTransferMatX h_base (n * s) B) ^ k_a *ᵥ StarJoining.freeVec (n * s))
              (h (armTipIdx d1 d2 i))) =
          Real.exp (B * ((kArms : ℝ) * ((k_a : ℝ) * bulkEnergy h_base + boundaryEnergy h_base))) *
          ∏ i : Fin kArms, ((StarJoining.transferMatX (n * s) B) ^ k_a) (h (armTipIdx d1 d2 i)) (freeHist (n * s)) :=
        hprod_arms
      rw [hodd_eq, hprod_arms', ← Complex.ofReal_prod, ← hexp_match]
      simp only [Complex.ofReal_mul]
      ring

private lemma expP_Ls_bound_at (h_base : BaseTraceHyp) {d1 d2 m k_w k_a ns : ℕ}
    (hd11 : 1 ≤ d1) (hd13 : d1 ≤ 3) (hd21 : 1 ≤ d2) (hd23 : d2 ≤ 3)
    {B ρ W_ub : ℝ} (hρ_pos : 0 < ρ)
    (hs_w : (StarJoining.oddProj ns * (StarJoining.normTransferMatX h_base ns B) ^ (2 * k_w)).trace ≤ W_ub)
    (hs_a : Real.exp (2 * B * boundaryEnergy h_base) *
      (StarJoining.freeVec ns ⬝ᵥ ((StarJoining.normTransferMatX h_base ns B) ^ (2 * k_a) *ᵥ StarJoining.freeVec ns)) ≤ 2)
    (v : (Fin (d1 + d2) → HistIdx ns) → ℂ) :
    let kArms : ℕ := (d1 - 1) + (d2 - 1)
    let wArm : HistIdx ns → ℝ := fun ha =>
      Real.exp (B * boundaryEnergy h_base) *
        ((StarJoining.normTransferMatX h_base ns B) ^ k_a *ᵥ StarJoining.freeVec ns) ha
    let wWeight : (Fin (d1 + d2) → HistIdx ns) → ℝ := fun h =>
      (StarJoining.oddProj ns * (StarJoining.normTransferMatX h_base ns B) ^ k_w)
        (h ⟨0, by omega⟩) (h ⟨d1, by omega⟩) *
      ∏ i : Fin kArms, wArm (h (armTipIdx d1 d2 i))
    ‖((ρ⁻¹ ^ m : ℝ) : ℂ) * ∑ h : Fin (d1 + d2) → HistIdx ns, v h * ((wWeight h : ℝ) : ℂ)‖ ≤
      (4 * ρ⁻¹ ^ m * Real.sqrt W_ub) * Real.sqrt (normSqG v) := by
  intro kArms wArm wWeight
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ρ⁻¹ ^ m)]
  have hcs := cauchy_schwarz_complex_real_weights v wWeight
  let eI : (HistIdx ns × HistIdx ns) × (Fin kArms → HistIdx ns) ≃ (Fin (d1 + d2) → HistIdx ns) :=
    { toFun := fun p r =>
        if h0 : r.val = 0 then p.1.1
        else if h1 : r.val < d1 then p.2 ⟨r.val - 1, by dsimp [kArms]; omega⟩
        else if h2 : r.val = d1 then p.1.2
        else p.2 ⟨(d1 - 1) + (r.val - d1 - 1), by dsimp [kArms]; omega⟩
      invFun := fun h => ((h ⟨0, by omega⟩, h ⟨d1, by omega⟩), fun i => h (armTipIdx d1 d2 i))
      left_inv := by
        rintro ⟨⟨h0, h1⟩, ha⟩
        refine Prod.ext (Prod.ext (by simp) ?_) (funext fun i => ?_)
        · simp [show ¬ (d1 = 0) by omega]
        · dsimp only [armTipIdx]
          by_cases hi : i.val < d1 - 1
          · rw [dite_eq_left hi, dite_eq_right (by omega : ¬ 1 + i.val = 0), dite_eq_left (by omega : 1 + i.val < d1)]
            congr 1; exact Fin.ext (by dsimp; omega)
          · rw [dite_eq_right hi, dite_eq_right (by omega : ¬ d1 + 1 + (i.val - (d1 - 1)) = 0),
              dite_eq_right (by omega : ¬ d1 + 1 + (i.val - (d1 - 1)) < d1),
              dite_eq_right (by omega : ¬ d1 + 1 + (i.val - (d1 - 1)) = d1)]
            congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun h => funext fun r => by
        by_cases h0 : r.val = 0
        · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext h0.symm
        · by_cases h1 : r.val < d1
          · dsimp only; rw [dite_eq_right h0, dite_eq_left h1]
            dsimp only [armTipIdx]; rw [dite_eq_left (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
          · by_cases h2 : r.val = d1
            · dsimp only; rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left h2]; congr 1; exact Fin.ext h2.symm
            · dsimp only; rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]
              dsimp only [armTipIdx]; rw [dite_eq_right (by omega)]; congr 1; exact Fin.ext (by dsimp; omega) }
  have hsum_sq : ∑ h : Fin (d1 + d2) → HistIdx ns, (wWeight h) ^ 2 =
      (StarJoining.oddProj ns * (StarJoining.normTransferMatX h_base ns B) ^ (2 * k_w)).trace *
      (wArm ⬝ᵥ wArm) ^ kArms := by
    rw [← eI.sum_comp, Fintype.sum_prod_type]
    have hterm_e : ∀ (p : HistIdx ns × HistIdx ns) (ha : Fin kArms → HistIdx ns),
        (wWeight (eI (p, ha))) ^ 2 =
        ((StarJoining.oddProj ns * (StarJoining.normTransferMatX h_base ns B) ^ k_w) p.1 p.2) ^ 2 *
        ∏ i : Fin kArms, (wArm (ha i)) ^ 2 := fun p ha => by
      have h0 : eI (p, ha) ⟨0, by omega⟩ = p.1 := by simp [eI]
      have hd1' : eI (p, ha) ⟨d1, by omega⟩ = p.2 := by
        simp [eI, show ¬ (d1 = 0) by omega]
      have harm_e : ∀ i : Fin kArms, eI (p, ha) (armTipIdx d1 d2 i) = ha i := fun i => by
        dsimp only [eI, Equiv.coe_fn_mk]
        by_cases hi : i.val < d1 - 1
        · have hv : (armTipIdx d1 d2 i).val = 1 + i.val := by dsimp [armTipIdx]; simp [hi]
          simp only [hv, show ¬ (1 + i.val = 0) by omega, show 1 + i.val < d1 by omega, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        · have hv : (armTipIdx d1 d2 i).val = d1 + 1 + (i.val - (d1 - 1)) := by dsimp [armTipIdx]; simp [hi]
          simp only [hv, show ¬ (d1 + 1 + (i.val - (d1 - 1)) = 0) by omega,
            show ¬ (d1 + 1 + (i.val - (d1 - 1)) < d1) by omega,
            show ¬ (d1 + 1 + (i.val - (d1 - 1)) = d1) by omega, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      dsimp only [wWeight]
      rw [h0, hd1', mul_pow, ← Finset.prod_pow]
      congr 1; exact Finset.prod_congr rfl fun i _ => by rw [harm_e i]
    simp_rw [hterm_e, ← Finset.mul_sum, ← Finset.sum_mul]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [Fintype.sum_prod_type]
      exact sum_sq_oddProj_mul_pow (StarJoining.normTransferMatX h_base ns B)
        (StarJoining.normTransferMatX_isSymm h_base ns B)
    · rw [← Fintype.prod_sum (fun (_ : Fin kArms) (x : HistIdx ns) => (wArm x) ^ 2)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; simp only [dotProduct, sq]
  have hwarm_dot : wArm ⬝ᵥ wArm ≤ 2 := by
    let A := StarJoining.normTransferMatX h_base ns B
    have hsymm : Aᵀ = A := (StarJoining.normTransferMatX_isSymm h_base ns B).eq
    have hdot_eq : wArm ⬝ᵥ wArm =
        Real.exp (2 * B * boundaryEnergy h_base) * (StarJoining.freeVec ns ⬝ᵥ (A ^ (2 * k_a) *ᵥ StarJoining.freeVec ns)) := by
      have hpow_t : (A ^ k_a)ᵀ = A ^ k_a := by rw [Matrix.transpose_pow, hsymm]
      have h1 : (A ^ k_a *ᵥ StarJoining.freeVec ns) ⬝ᵥ (A ^ k_a *ᵥ StarJoining.freeVec ns) =
          StarJoining.freeVec ns ⬝ᵥ (A ^ (2 * k_a) *ᵥ StarJoining.freeVec ns) := by
        calc (A ^ k_a *ᵥ StarJoining.freeVec ns) ⬝ᵥ (A ^ k_a *ᵥ StarJoining.freeVec ns)
            = ((A ^ k_a *ᵥ StarJoining.freeVec ns) ᵥ* A ^ k_a) ⬝ᵥ StarJoining.freeVec ns :=
              Matrix.dotProduct_mulVec _ _ _
          _ = ((A ^ k_a)ᵀ *ᵥ (A ^ k_a *ᵥ StarJoining.freeVec ns)) ⬝ᵥ StarJoining.freeVec ns := by
              rw [Matrix.mulVec_transpose]
          _ = (A ^ (2 * k_a) *ᵥ StarJoining.freeVec ns) ⬝ᵥ StarJoining.freeVec ns := by
              rw [hpow_t, Matrix.mulVec_mulVec, ← pow_add, show k_a + k_a = 2 * k_a by omega]
          _ = StarJoining.freeVec ns ⬝ᵥ (A ^ (2 * k_a) *ᵥ StarJoining.freeVec ns) := dotProduct_comm _ _
      dsimp only [wArm, dotProduct]
      calc ∑ x, Real.exp (B * boundaryEnergy h_base) * (A ^ k_a *ᵥ StarJoining.freeVec ns) x *
              (Real.exp (B * boundaryEnergy h_base) * (A ^ k_a *ᵥ StarJoining.freeVec ns) x)
          = (Real.exp (B * boundaryEnergy h_base) * Real.exp (B * boundaryEnergy h_base)) *
              ((A ^ k_a *ᵥ StarJoining.freeVec ns) ⬝ᵥ (A ^ k_a *ᵥ StarJoining.freeVec ns)) := by
              simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = Real.exp (2 * B * boundaryEnergy h_base) *
              (StarJoining.freeVec ns ⬝ᵥ (A ^ (2 * k_a) *ᵥ StarJoining.freeVec ns)) := by
              rw [h1, ← Real.exp_add, show B * boundaryEnergy h_base + B * boundaryEnergy h_base =
                2 * B * boundaryEnergy h_base by ring]
    rw [hdot_eq]; exact hs_a
  have hpow_le16 : (wArm ⬝ᵥ wArm) ^ kArms ≤ 16 := by
    have hnn : 0 ≤ wArm ⬝ᵥ wArm := Finset.sum_nonneg fun x _ => mul_self_nonneg _
    calc (wArm ⬝ᵥ wArm) ^ kArms ≤ (2 : ℝ) ^ kArms := pow_le_pow_left₀ hnn hwarm_dot _
      _ ≤ (2 : ℝ) ^ 4 := pow_le_pow_right₀ (by norm_num) (by dsimp [kArms]; omega)
      _ = 16 := by norm_num
  have htr_nn : 0 ≤ (StarJoining.oddProj ns * (StarJoining.normTransferMatX h_base ns B) ^ (2 * k_w)).trace := by
    rw [← sum_sq_oddProj_mul_pow (StarJoining.normTransferMatX h_base ns B)
      (StarJoining.normTransferMatX_isSymm h_base ns B)]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq_le : Real.sqrt (∑ h : Fin (d1 + d2) → HistIdx ns, (wWeight h) ^ 2) ≤ 4 * Real.sqrt W_ub := by
    rw [hsum_sq]
    calc Real.sqrt ((StarJoining.oddProj ns * (StarJoining.normTransferMatX h_base ns B) ^ (2 * k_w)).trace *
            (wArm ⬝ᵥ wArm) ^ kArms)
        ≤ Real.sqrt (W_ub * 16) :=
          Real.sqrt_le_sqrt (mul_le_mul hs_w hpow_le16 (pow_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) _)
            (by linarith [htr_nn, hs_w]))
      _ = Real.sqrt W_ub * Real.sqrt 16 := Real.sqrt_mul (by linarith [htr_nn, hs_w]) _
      _ = 4 * Real.sqrt W_ub := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  calc ρ⁻¹ ^ m * ‖∑ h : Fin (d1 + d2) → HistIdx ns, v h * ((wWeight h : ℝ) : ℂ)‖
      ≤ ρ⁻¹ ^ m * (Real.sqrt (normSqG v) * Real.sqrt (∑ h : Fin (d1 + d2) → HistIdx ns, (wWeight h) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ ρ⁻¹ ^ m * (Real.sqrt (normSqG v) * (4 * Real.sqrt W_ub)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le (Real.sqrt_nonneg _)) (by positivity)
    _ = (4 * ρ⁻¹ ^ m * Real.sqrt W_ub) * Real.sqrt (normSqG v) := by ring

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 400000 in
/-- **`lem:move` for Experiment `P` (Section 5.3, Lemma `lem:move`)**:
    Given `C_B ≥ 2` and odd-rate constants `r_minus, r_plus, C_odd`, produces uniform constants
    `c_P, C_LP, C_αP, b₀_P, K_hiP > 0` and threshold `L_P ≥ 144` such that for every `L ≥ L_P`,
    `d1, d2 ∈ {1, 2, 3}`, `m ∈ [L, 2L]`, `halfLen ∈ [L/3, 2L]`, `n = Nat.sqrt L`, `τ = (C_B * L) / n`:
    1. `‖F_P(u)‖ ≤ exp(K_hiP * n)` for all `u : Fin n → Bool`, and
    2. if `exp(-K * n) ≤ ‖F_P(u_star)‖`, then for ANY `u₀ : Fin n → Bool` there exists `T : Finset (Fin n)`
       with `T.card ≤ moveFlipMax c_P C_LP C_αP b₀_P K` and
       `exp(-moveFlipRate b₀_P K * n) ≤ ‖F_P(flipCfg u₀ T)‖`! -/
theorem lem_move_P (h_base : BaseTraceHyp) {C_B r_minus r_plus C_odd : ℝ}
    (hCB : 2 ≤ C_B) (hrm : 0 < r_minus) (hrmp : r_minus < r_plus) (hrp1 : r_plus < 1)
    (hCodd : 0 < C_odd) :
    ∃ (c_P C_LP C_αP b₀_P K_hiP : ℝ) (L_P : ℕ) (hLP : 144 ≤ L_P),
      0 < c_P ∧ 0 < C_LP ∧ 0 < C_αP ∧ 0 < b₀_P ∧ 0 < K_hiP ∧
      ∀ (L : ℕ) (hL : L_P ≤ L),
        let B : ℝ := C_B * (L : ℝ)
        let n : ℕ := Nat.sqrt L
        let τ : ℝ := B / (n : ℝ)
        ∀ (d1 d2 m halfLen : ℕ)
          (hd11 : 1 ≤ d1) (hd13 : d1 ≤ 3) (hd21 : 1 ≤ d2) (hd23 : d2 ≤ 3)
          (hm : 0 < m) (hh : 0 < halfLen)
          (hm_lo : L ≤ m) (_hm_hi : m ≤ 2 * L) (_hh_lo : L / 3 ≤ halfLen) (_hh_hi : halfLen ≤ 2 * L),
          ∀ {ρ : ℝ}, r_minus ≤ ρ → ρ ≤ r_plus →
            (have h2kw : 0 < 2 * (m - 2 * n) := by
              have hsq : n * n ≤ L := Nat.sqrt_le L
              have hL144 : 144 ≤ L := le_trans hLP hL
              have hn12 : 12 ≤ n := Nat.le_sqrt.mpr (by omega)
              have h2n : 2 * n < m := by nlinarith
              omega
            Real.sqrt (TransferParity.wMX h_base B (2 * (m - 2 * n)) h2kw) ≤
              ρ ^ (m - 2 * n) * Real.exp (C_odd * Real.sqrt (L : ℝ))) →
            (∀ u : Fin n → Bool,
              ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 hm hh ρ τ u‖ ≤ Real.exp (K_hiP * (n : ℝ))) ∧
            (∀ (K : ℝ) (u₀ u_star : Fin n → Bool),
              Real.exp (-K * (n : ℝ)) ≤ ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 hm hh ρ τ u_star‖ →
              ∃ T : Finset (Fin n),
                T.card ≤ TransferParity.moveFlipMax c_P C_LP C_αP b₀_P K ∧
                Real.exp (-TransferParity.moveFlipRate b₀_P K * (n : ℝ)) ≤
                  ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 hm hh ρ τ (TransferParity.flipCfg u₀ T)‖) := by
  obtain ⟨c_blk, β_star, n_blk, hn_blk12, hc_blk, hβ_star, hblk⟩ :=
    doubled_star_block_approx h_base (c_τ := C_B) (C_τ := 4 * C_B) (by linarith) (by linarith)
  let a_t : ℝ := max 4 (4 * C_B)
  have ha_t1 : 1 ≤ a_t := le_trans (by norm_num : (1 : ℝ) ≤ 4) (le_max_left _ _)
  obtain ⟨c_tm, C_tm, k_tm, hc_tm, hC_tm, hk_tm2, htm⟩ :=
    StarJoining.normTransferMatX_dominant_even_bounds h_base a_t ha_t1
  -- Choose `n_3` so that `3 * exp(-c_blk * n) ≤ exp(-(c_blk / 2) * n)` for `n ≥ n_3`:
  obtain ⟨n_3, hn_3⟩ := exists_nat_gt (Real.log 3 / (c_blk / 2))
  -- Choose `k_eps` so that `C_tm * exp(-c_tm * k) ≤ 1` for `k ≥ k_eps`:
  obtain ⟨k_eps, hk_eps⟩ := exists_nat_gt (Real.log (C_tm + 1) / c_tm)
  let c_P : ℝ := c_blk / 2
  have hc_P_pos : 0 < c_P := by dsimp [c_P]; positivity
  let b₀_P : ℝ := β_star * β_star
  have hb₀_P_pos : 0 < b₀_P := mul_pos hβ_star hβ_star
  have hlog_rm_neg : Real.log r_minus < 0 := Real.log_neg hrm (lt_trans hrmp hrp1)
  let C_LP : ℝ := 2 * (-Real.log r_minus) + 2 * C_odd + 3
  let C_αP : ℝ := 16 * Real.log 12
  let K_hiP : ℝ := C_LP + C_αP / 2 + 1
  have hC_LP_pos : 0 < C_LP := by dsimp only [C_LP]; linarith
  have hlog12_pos : 0 < Real.log 12 := Real.log_pos (by norm_num)
  have hC_αP_pos : 0 < C_αP := by dsimp only [C_αP]; positivity
  have hK_hiP_pos : 0 < K_hiP := by dsimp only [K_hiP]; linarith
  let n_min : ℕ := max n_blk n_3
  let L_P : ℕ := max 144 (max (n_min * n_min) (4 * max k_tm k_eps + 4))
  refine ⟨c_P, C_LP, C_αP, b₀_P, K_hiP, L_P, le_max_left _ _,
    hc_P_pos, hC_LP_pos, hC_αP_pos, hb₀_P_pos, hK_hiP_pos, ?_⟩
  intro L hL B n τ d1 d2 m halfLen hd11 hd13 hd21 hd23 hm hh hm_lo hm_hi hh_lo hh_hi ρ hρ_lo hρ_hi hwMX_ub
  have hL144 : 144 ≤ L := le_trans (le_max_left _ _) hL
  have hn_ge_min : n_min ≤ n := Nat.le_sqrt.mpr (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL)
  have hn_ge_blk : n_blk ≤ n := le_trans (le_max_left _ _) hn_ge_min
  have hn_ge_3 : n_3 ≤ n := le_trans (le_max_right _ _) hn_ge_min
  have hn12 : 12 ≤ n := le_trans hn_blk12 hn_ge_blk
  have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hsq_le : n * n ≤ L := Nat.sqrt_le L
  have hL_lt : L < (n + 1) * (n + 1) := Nat.lt_succ_sqrt L
  have h12n_le_L : 12 * n ≤ L := by nlinarith only [hsq_le, hn12]
  have h2n_lt_m : 2 * n < m := by omega
  have hn_lt_h : n < halfLen := by omega
  let kArms : ℕ := (d1 - 1) + (d2 - 1)
  let k_w : ℕ := m - 2 * n
  let k_a : ℕ := halfLen - n
  have hkw : 0 < k_w := by dsimp [k_w]; omega
  have hka : 0 < k_a := by dsimp [k_a]; omega
  have h2kw : 0 < 2 * k_w := by omega
  have h2ka_ge : L / 4 ≤ 2 * k_a := by dsimp [k_a]; omega
  have h2ka_le : 2 * k_a ≤ 4 * L := by dsimp [k_a]; omega
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hτ_nn : 0 ≤ τ := by dsimp only [τ]; positivity
  have hnτ_eq : (n : ℝ) * τ = B := by
    dsimp only [τ]; have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    field_simp [hn_ne]
  have hτ_lo : C_B * (n : ℝ) ≤ τ := by
    dsimp only [τ, B]
    rw [le_div_iff₀ (Nat.cast_pos.mpr hn_pos)]
    have h1 : (n : ℝ) * (n : ℝ) ≤ (L : ℝ) := by exact_mod_cast hsq_le
    nlinarith only [h1, hCB]
  have hτ_hi : τ ≤ (4 * C_B) * (n : ℝ) := by
    dsimp only [τ, B]
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
    have h1 : (L : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hL_lt.le
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      push_cast; linarith only [hn1r]
    have hL4 : (L : ℝ) ≤ 4 * (n : ℝ) * (n : ℝ) := by
      have hsq' : ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (2 * (n : ℝ)) * (2 * (n : ℝ)) :=
        mul_le_mul h2 h2 (by positivity) (by positivity)
      linarith only [h1, hsq']
    have hm1 := mul_le_mul_of_nonneg_left hL4 (by linarith only [hCB] : 0 ≤ C_B)
    linarith only [hm1]
  -- Apply `doubled_star_block_approx` to `c1 := .qubit d1` and `c2 := .qubit d2`:
  let c1 : StarJoining.CenterKind := .qubit d1 hd11 hd13
  let c2 : StarJoining.CenterKind := .qubit d2 hd21 hd23
  let S1 := StarJoining.StarIdx c1 (fun _ => n)
  let S2 := StarJoining.StarIdx c2 (fun _ => n)
  obtain ⟨D1, R1, b1, hb1_diag, hb1_symm, hb1_ge, hU1_u, hU1_D, hU1_R, hD1_ov, hR1_norm, hK1_eq⟩ :=
    hblk c1 n hn_ge_blk hτ_lo hτ_hi
  obtain ⟨D2, R2, b2, hb2_diag, hb2_symm, hb2_ge, hU2_u, hU2_D, hU2_R, hD2_ov, hR2_norm, hK2_eq⟩ :=
    hblk c2 n hn_ge_blk hτ_lo hτ_hi
  let E_star1 : Bool → ℝ := fun u => (c1.deg : ℝ) * (n : ℝ) * bulkEnergy h_base + StarJoining.starEnergyOffset h_base c1 u
  let E_star2 : Bool → ℝ := fun u => (c2.deg : ℝ) * (n : ℝ) * bulkEnergy h_base + StarJoining.starEnergyOffset h_base c2 u
  let A1 := shortStarPiece c1 n hn1
  let A2 := shortStarPiece c2 n hn1
  let A_P := prodPiece A1 A2
  let X1 := starRotX c1 n
  let X2 := starRotX c2 n
  let U_dbl1 : Matrix (S1 × S1) (S1 × S1) ℂ := X1 ⊗ₖ X1
  let U_dbl2 : Matrix (S2 × S2) (S2 × S2) ℂ := X2 ⊗ₖ X2
  let U_P : Matrix ((S1 × S1) × (S2 × S2)) ((S1 × S1) × (S2 × S2)) ℂ := U_dbl1 ⊗ₖ U_dbl2
  let D_P : Bool → Bool → Matrix ((S1 × S1) × (S2 × S2))
      ((Fin c1.groundDim × Fin c1.groundDim) × (Fin c2.groundDim × Fin c2.groundDim)) ℂ :=
    fun u v => D1 u v ⊗ₖ D2 u v
  let R_P : Bool → Bool → Matrix ((S1 × S1) × (S2 × S2)) ((S1 × S1) × (S2 × S2)) ℂ :=
    fun u v => (D1 u v * (D1 u v)ᴴ) ⊗ₖ R2 u v + R1 u v ⊗ₖ (D2 u v * (D2 u v)ᴴ) + R1 u v ⊗ₖ R2 u v
  let b_P : Bool → Bool → ℝ := fun u v => b1 u v * b2 u v
  -- Verify `D_P, R_P, U_P, b_P` axioms:
  have hbP_diag : ∀ x : Bool, b_P x x = 1 := fun x => by simp [b_P, hb1_diag, hb2_diag]
  have hbP_symm : b_P false true = b_P true false := by simp [b_P, hb1_symm, hb2_symm]
  have hbP_ge : b₀_P ≤ b_P false true :=
    mul_le_mul hb1_ge hb2_ge hβ_star.le (le_trans hβ_star.le hb1_ge)
  have hUP_u : U_Pᴴ * U_P = 1 := by
    dsimp only [U_P]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU1_u, hU2_u,
      Matrix.one_kronecker_one]
  have hUP_D : ∀ u v : Bool, U_P * (D_P u v * (D_P u v)ᴴ) = (D_P u v * (D_P u v)ᴴ) * U_P := fun u v => by
    dsimp only [U_P, D_P]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hU1_D, hU2_D]
  have hUP_R : ∀ u v : Bool, U_P * R_P u v = R_P u v * U_P := fun u v => by
    dsimp only [U_P, R_P]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hU1_D, hU2_R, hU1_R, hU2_D]
  have hDP_ov : ∀ u v u' v' : Bool, (D_P u v)ᴴ * D_P u' v' = ((b_P u u' * b_P v v' : ℝ) : ℂ) • 1 := fun u v u' v' => by
    dsimp only [D_P, b_P]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hD1_ov, hD2_ov,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.one_kronecker_one]
    congr 1; push_cast; ring
  have hRP_norm : ∀ u v : Bool, opNormBoundGen (R_P u v) (Real.exp (-c_P * (n : ℝ))) := fun u v => by
    have hD1_iso : (D1 u v)ᴴ * D1 u v = 1 := by
      rw [hD1_ov, hb1_diag, hb1_diag]; simp
    have hD2_iso : (D2 u v)ᴴ * D2 u v = 1 := by
      rw [hD2_ov, hb2_diag, hb2_diag]; simp
    have h1 := opNormBoundGen_kronecker (opNormBoundGen_isometry_proj hD1_iso) (hR2_norm u v)
    have h2 := opNormBoundGen_kronecker (hR1_norm u v) (opNormBoundGen_isometry_proj hD2_iso)
    have h3 := opNormBoundGen_kronecker (hR1_norm u v) (hR2_norm u v)
    have hsum := opNormBoundGen_add (opNormBoundGen_add h1 h2) h3
    have hle : 1 * Real.exp (-c_blk * (n : ℝ)) + Real.exp (-c_blk * (n : ℝ)) * 1 +
        Real.exp (-c_blk * (n : ℝ)) * Real.exp (-c_blk * (n : ℝ)) ≤ Real.exp (-c_P * (n : ℝ)) := by
      have he1 : Real.exp (-c_blk * (n : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc_blk]) (Nat.cast_nonneg n))
      have h3_le : (3 : ℝ) ≤ Real.exp ((c_blk / 2) * (n : ℝ)) := by
        have hlt : Real.log 3 / (c_blk / 2) < (n : ℝ) := lt_of_lt_of_le hn_3 (Nat.cast_le.mpr hn_ge_3)
        have hmul := (div_lt_iff₀ (by linarith only [hc_blk] : 0 < c_blk / 2)).mp hlt
        have hexp := Real.exp_lt_exp.mpr (by linarith only [hmul] : Real.log 3 < (c_blk / 2) * (n : ℝ))
        rw [Real.exp_log (by norm_num)] at hexp; exact hexp.le
      calc 1 * Real.exp (-c_blk * (n : ℝ)) + Real.exp (-c_blk * (n : ℝ)) * 1 +
              Real.exp (-c_blk * (n : ℝ)) * Real.exp (-c_blk * (n : ℝ))
          ≤ 3 * Real.exp (-c_blk * (n : ℝ)) := by
            have hpos := Real.exp_pos (-c_blk * (n : ℝ))
            have hsq : Real.exp (-c_blk * (n : ℝ)) * Real.exp (-c_blk * (n : ℝ)) ≤ Real.exp (-c_blk * (n : ℝ)) :=
              mul_le_of_le_one_right hpos.le he1
            linarith only [hsq]
        _ ≤ Real.exp ((c_blk / 2) * (n : ℝ)) * Real.exp (-c_blk * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h3_le (Real.exp_pos _).le
        _ = Real.exp (-c_P * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; dsimp [c_P]; ring
    exact opNormBoundGen_mono hsum hle
  -- Define `Γs_P` and `Ls_P`:
  let ι_P : ℕ → Type := fun s => Fin (d1 + d2) → HistIdx (n * s)
  let Γs : ∀ s : ℕ, (Fin n → Bool) → (ι_P s → ℂ) := fun s u h =>
    ((Real.exp (τ * ∑ j : Fin n, (E_star1 (u j) + E_star2 (u j))) : ℝ) : ℂ) *
      multiPieceVec A_P (X1 ⊗ₖ X2) u s τ h
  let wArm : ∀ s : ℕ, HistIdx (n * s) → ℝ := fun s ha =>
    Real.exp (B * boundaryEnergy h_base) *
      ((StarJoining.normTransferMatX h_base (n * s) B) ^ k_a *ᵥ StarJoining.freeVec (n * s)) ha
  let wWeight : ∀ s : ℕ, ι_P s → ℝ := fun s h =>
    (StarJoining.oddProj (n * s) * (StarJoining.normTransferMatX h_base (n * s) B) ^ k_w)
      (h ⟨0, by omega⟩) (h ⟨d1, by omega⟩) *
    ∏ i : Fin kArms, wArm s (h (armTipIdx d1 d2 i))
  let Ls : ∀ s : ℕ, (ι_P s → ℂ) →ₗ[ℂ] ℂ := fun s =>
    { toFun := fun v => ((ρ⁻¹ ^ m : ℝ) : ℂ) * ∑ h : ι_P s, v h * ((wWeight s h : ℝ) : ℂ)
      map_add' := fun v₁ v₂ => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun a v => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]; ring }
  -- Step 1: Gram matrix limit (factorizing into `Star 1 × Star 2`):
  have hgram_lim : ∀ u v : Fin n → Bool,
      Tendsto (fun s => star (Γs s u) ⬝ᵥ Γs s v) atTop
        (nhds ((U_P * finProd (fun j : Fin n => D_P (u j) (v j) * (D_P (u j) (v j))ᴴ + R_P (u j) (v j))).trace)) := fun u v => by
    have h1 := tendsto_multiPieceVec_inner A1 X1 u v hτ_nn
    have h2 := tendsto_multiPieceVec_inner A2 X2 u v hτ_nn
    dsimp only at h1 h2
    rw [starTR_conj_starRotX_qubit hd11 hd13 n hn1] at h1
    rw [starTR_conj_starRotX_qubit hd21 hd23 n hn1] at h2
    let sc1 : ℝ := Real.exp (τ * ∑ j : Fin n, (E_star1 (u j) + E_star1 (v j)))
    let sc2 : ℝ := Real.exp (τ * ∑ j : Fin n, (E_star2 (u j) + E_star2 (v j)))
    have h1s : Tendsto (fun s => ((sc1 : ℝ) : ℂ) * (star (multiPieceVec A1 X1 u s τ) ⬝ᵥ multiPieceVec A1 X1 v s τ)) atTop
        (nhds ((U_dbl1 * finProd (fun j : Fin n => D1 (u j) (v j) * (D1 (u j) (v j))ᴴ + R1 (u j) (v j))).trace)) := by
      have hm1 := h1.const_mul ((sc1 : ℝ) : ℂ)
      have hlim1 : ((sc1 : ℝ) : ℂ) * (U_dbl1 * finProd (fun j : Fin n => hermExp (doubledHam2_isHermitian A1 (u j) (v j)) τ)).trace =
          (U_dbl1 * finProd (fun j : Fin n => D1 (u j) (v j) * (D1 (u j) (v j))ᴴ + R1 (u j) (v j))).trace := by
        have hp : (∏ j : Fin n, ((Real.exp (τ * (E_star1 (u j) + E_star1 (v j))) : ℝ) : ℂ)) = ((sc1 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum]
        simp_rw [← hK1_eq]; rw [finProd_smul_local, hp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      rwa [hlim1] at hm1
    have h2s : Tendsto (fun s => ((sc2 : ℝ) : ℂ) * (star (multiPieceVec A2 X2 u s τ) ⬝ᵥ multiPieceVec A2 X2 v s τ)) atTop
        (nhds ((U_dbl2 * finProd (fun j : Fin n => D2 (u j) (v j) * (D2 (u j) (v j))ᴴ + R2 (u j) (v j))).trace)) := by
      have hm2 := h2.const_mul ((sc2 : ℝ) : ℂ)
      have hlim2 : ((sc2 : ℝ) : ℂ) * (U_dbl2 * finProd (fun j : Fin n => hermExp (doubledHam2_isHermitian A2 (u j) (v j)) τ)).trace =
          (U_dbl2 * finProd (fun j : Fin n => D2 (u j) (v j) * (D2 (u j) (v j))ᴴ + R2 (u j) (v j))).trace := by
        have hp : (∏ j : Fin n, ((Real.exp (τ * (E_star2 (u j) + E_star2 (v j))) : ℝ) : ℂ)) = ((sc2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum]
        simp_rw [← hK2_eq]; rw [finProd_smul_local, hp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      rwa [hlim2] at hm2
    have hprod := h1s.mul h2s
    have hlim_prod : (U_dbl1 * finProd (fun j : Fin n => D1 (u j) (v j) * (D1 (u j) (v j))ᴴ + R1 (u j) (v j))).trace *
          (U_dbl2 * finProd (fun j : Fin n => D2 (u j) (v j) * (D2 (u j) (v j))ᴴ + R2 (u j) (v j))).trace =
        (U_P * finProd (fun j : Fin n => D_P (u j) (v j) * (D_P (u j) (v j))ᴴ + R_P (u j) (v j))).trace := by
      rw [← Matrix.trace_kronecker, Matrix.mul_kronecker_mul, ← kron_finProd_local]
      refine congrArg (fun M => (U_P * M).trace) (finProd_congr fun j => ?_)
      dsimp only [D_P, R_P]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.add_kronecker, Matrix.kronecker_add, Matrix.kronecker_add]
      abel
    rw [hlim_prod] at hprod
    refine hprod.congr fun s => ?_
    let eH : (Fin d1 → HistIdx (n * s)) × (Fin d2 → HistIdx (n * s)) ≃ ι_P s :=
      { toFun := fun p r => if hr : r.val < d1 then p.1 ⟨r.val, hr⟩ else p.2 ⟨r.val - d1, by omega⟩
        invFun := fun h => (fun r => h ⟨r.val, by omega⟩, fun r => h ⟨d1 + r.val, by omega⟩)
        left_inv := fun ⟨h1, h2⟩ => Prod.ext (funext fun r => by simp [r.isLt])
          (funext fun r => by simp [show ¬ (d1 + r.val < d1) by omega])
        right_inv := fun h => funext fun r => by
          by_cases hr : r.val < d1
          · simp [hr]
          · simp only [hr, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega) }
    dsimp only [Γs, dotProduct, Pi.star_apply, sc1, sc2]
    rw [← eH.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ (h1 : Fin d1 → HistIdx (n * s)) (h2 : Fin d2 → HistIdx (n * s)),
        star (((Real.exp (τ * ∑ j : Fin n, (E_star1 (u j) + E_star2 (u j))) : ℝ) : ℂ) *
            multiPieceVec A_P (X1 ⊗ₖ X2) u s τ (eH (h1, h2))) *
          (((Real.exp (τ * ∑ j : Fin n, (E_star1 (v j) + E_star2 (v j))) : ℝ) : ℂ) *
            multiPieceVec A_P (X1 ⊗ₖ X2) v s τ (eH (h1, h2))) =
        (((Real.exp (τ * ∑ j : Fin n, (E_star1 (u j) + E_star1 (v j))) : ℝ) : ℂ) *
            (star (multiPieceVec A1 X1 u s τ h1) * multiPieceVec A1 X1 v s τ h1)) *
        (((Real.exp (τ * ∑ j : Fin n, (E_star2 (u j) + E_star2 (v j))) : ℝ) : ℂ) *
            (star (multiPieceVec A2 X2 u s τ h2) * multiPieceVec A2 X2 v s τ h2)) := fun h1 h2 => by
      have hmv_u : multiPieceVec A_P (X1 ⊗ₖ X2) u s τ (eH (h1, h2)) =
          multiPieceVec A1 X1 u s τ h1 * multiPieceVec A2 X2 u s τ h2 := by
        have h0 := multiPieceVec_prodPiece A1 A2 X1 X2 u s τ (eH (h1, h2))
        refine h0.trans (congrArg₂ (· * ·) (congrArg (multiPieceVec A1 X1 u s τ) ?_)
          (congrArg (multiPieceVec A2 X2 u s τ) ?_))
        · funext r; dsimp only [eH, Equiv.coe_fn_mk]
          have hr : r.val < d1 := r.isLt
          simp only [hr, ↓reduceDIte]; rfl
        · funext r; dsimp only [eH, Equiv.coe_fn_mk]
          have hc1 : c1.deg = d1 := rfl
          simp only [hc1, show ¬ (d1 + r.val < d1) by omega, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      have hmv_v : multiPieceVec A_P (X1 ⊗ₖ X2) v s τ (eH (h1, h2)) =
          multiPieceVec A1 X1 v s τ h1 * multiPieceVec A2 X2 v s τ h2 := by
        have h0 := multiPieceVec_prodPiece A1 A2 X1 X2 v s τ (eH (h1, h2))
        refine h0.trans (congrArg₂ (· * ·) (congrArg (multiPieceVec A1 X1 v s τ) ?_)
          (congrArg (multiPieceVec A2 X2 v s τ) ?_))
        · funext r; dsimp only [eH, Equiv.coe_fn_mk]
          have hr : r.val < d1 := r.isLt
          simp only [hr, ↓reduceDIte]; rfl
        · funext r; dsimp only [eH, Equiv.coe_fn_mk]
          have hc1 : c1.deg = d1 := rfl
          simp only [hc1, show ¬ (d1 + r.val < d1) by omega, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      rw [hmv_u, hmv_v]
      have hst1 : star (((Real.exp (τ * ∑ j : Fin n, (E_star1 (u j) + E_star2 (u j))) : ℝ) : ℂ) *
            (multiPieceVec A1 X1 u s τ h1 * multiPieceVec A2 X2 u s τ h2)) =
          ((Real.exp (τ * ∑ j : Fin n, (E_star1 (u j) + E_star2 (u j))) : ℝ) : ℂ) *
            (star (multiPieceVec A1 X1 u s τ h1) * star (multiPieceVec A2 X2 u s τ h2)) := by
        rw [star_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
        exact (fun (a b c : ℂ) => by ring : ∀ a b c : ℂ, c * b * a = a * (b * c)) _ _ _
      rw [hst1]
      have hexp_eq : Real.exp (τ * ∑ j : Fin n, (E_star1 (u j) + E_star2 (u j))) *
            Real.exp (τ * ∑ j : Fin n, (E_star1 (v j) + E_star2 (v j))) =
          Real.exp (τ * ∑ j : Fin n, (E_star1 (u j) + E_star1 (v j))) *
            Real.exp (τ * ∑ j : Fin n, (E_star2 (u j) + E_star2 (v j))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine congrArg Real.exp ?_
        simp only [Finset.sum_add_distrib]
        exact (fun (a1 a2 b1 b2 : ℝ) => by ring :
          ∀ a1 a2 b1 b2 : ℝ, τ * (a1 + a2) + τ * (b1 + b2) = τ * (a1 + b1) + τ * (a2 + b2)) _ _ _ _
      have hmul_c : ((Real.exp (τ * ∑ j : Fin n, (E_star1 (u j) + E_star2 (u j))) : ℝ) : ℂ) *
            ((Real.exp (τ * ∑ j : Fin n, (E_star1 (v j) + E_star2 (v j))) : ℝ) : ℂ) =
          ((Real.exp (τ * ∑ j : Fin n, (E_star1 (u j) + E_star1 (v j))) : ℝ) : ℂ) *
            ((Real.exp (τ * ∑ j : Fin n, (E_star2 (u j) + E_star2 (v j))) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hexp_eq]
      have hring1 : ∀ (a b c d e f : ℂ), a * (c * e) * (b * (d * f)) = (a * b) * ((c * d) * (e * f)) :=
        fun _ _ _ _ _ _ => by ring
      have hring2 : ∀ (a b c d e f : ℂ), (a * b) * ((c * d) * (e * f)) = (a * (c * d)) * (b * (e * f)) :=
        fun _ _ _ _ _ _ => by ring
      rw [hring1, hmul_c, hring2]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, Finset.mul_sum]; rfl
  -- Step 2: Signal limit `Ls s (Γs s u) → F_P u`:
  have hF_lim : ∀ u : Fin n → Bool,
      Tendsto (fun s => Ls s (Γs s u)) atTop
        (nhds (F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 hm hh ρ τ u)) := fun u =>
    expP_Ls_tendsto h_base hd11 hd13 hd21 hd23 hm hh hn1 h2n_lt_m hn_lt_h hB_pos hτ_nn hnτ_eq u
  -- Step 3: Eventual operator-norm bound `‖Ls s v‖ ≤ M_L * √(normSqG v)` with `M_L ≤ exp(C_LP * n)`:
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hrm hρ_lo
  let eps_w : ℝ := ρ ^ (2 * k_w) * Real.exp (2 * C_odd * Real.sqrt (L : ℝ))
  have heps_w_pos : 0 < eps_w := mul_pos (pow_pos hρ_pos _) (Real.exp_pos _)
  let M_L : ℝ := 4 * ρ⁻¹ ^ m * Real.sqrt (TransferParity.wMX h_base B (2 * k_w) h2kw + eps_w)
  have hM_L_nn : 0 ≤ M_L :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr hρ_pos.le) m)) (Real.sqrt_nonneg _)
  have h4s2_le : 4 * Real.sqrt 2 ≤ Real.exp (3 * (n : ℝ)) := by
    have h1 : 4 * Real.sqrt 2 ≤ 8 := by
      have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith only [hsq2]
    have h2 : (8 : ℝ) ≤ Real.exp 3 := by
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have hcb := pow_le_pow_left₀ (by norm_num) he1 3
      rw [← Real.exp_nat_mul] at hcb; norm_num at hcb; exact hcb
    have h3 : Real.exp 3 ≤ Real.exp (3 * (n : ℝ)) := by
      have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      exact Real.exp_le_exp.mpr (by linarith only [hn1r])
    linarith only [h1, h2, h3]
  have hM_L_le : M_L ≤ Real.exp (C_LP * (n : ℝ)) :=
    exp_ML_bound hrm hρ_lo hCodd hn1 hL_lt (by omega) hwMX_ub (by norm_num) h4s2_le
  have hLs_bound : ∀ᶠ s in atTop, ∀ v : ι_P s → ℂ, ‖Ls s v‖ ≤ M_L * Real.sqrt (normSqG v) := by
    have hns_top : Tendsto (fun s : ℕ => n * s) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N => ⟨N, fun s hs => by nlinarith only [hn1, hs]⟩
    have hlim_tr := (tendsto_oddProj_normTransferMatX_pow_trace h_base (2 * k_w) h2kw hB_pos.le).comp hns_top
    have hev_w := hlim_tr.eventually (gt_mem_nhds (lt_add_of_pos_right _ heps_w_pos))
    have h2ka_ge_ktm : k_tm ≤ 2 * k_a := by
      have h1 : 4 * max k_tm k_eps + 4 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
      have h2 : max k_tm k_eps ≤ L / 4 := by omega
      exact le_trans (le_max_left _ _) (le_trans h2 h2ka_ge)
    have h2ka_ge_keps : k_eps ≤ 2 * k_a := by
      have h1 : 4 * max k_tm k_eps + 4 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
      have h2 : max k_tm k_eps ≤ L / 4 := by omega
      exact le_trans (le_max_right _ _) (le_trans h2 h2ka_ge)
    have hB_lo_a : ((2 * k_a : ℕ) : ℝ) / a_t ≤ B := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : ((2 * k_a : ℕ) : ℝ) ≤ 4 * (L : ℝ) := by exact_mod_cast h2ka_le
      have h4le : (4 : ℝ) ≤ a_t := le_max_left _ _
      have hBge : (L : ℝ) ≤ B := by dsimp only [B]; nlinarith only [hCB, Nat.cast_nonneg (α := ℝ) L]
      nlinarith only [h1, h4le, hBge, hB_pos]
    have hB_hi_a : B ≤ a_t * ((2 * k_a : ℕ) : ℝ) := by
      have h4CB : 4 * C_B ≤ a_t := le_max_right _ _
      have hL_le : (L : ℝ) ≤ 4 * ((2 * k_a : ℕ) : ℝ) := by
        have : L ≤ 4 * (2 * k_a) := by dsimp [k_a]; omega
        exact_mod_cast this
      dsimp only [B]; nlinarith only [h4CB, hL_le, hCB, Nat.cast_nonneg (α := ℝ) (2 * k_a)]
    have hev_a := hns_top.eventually (htm (2 * k_a) h2ka_ge_ktm B hB_lo_a hB_hi_a)
    have hε_le1 : C_tm * Real.exp (-c_tm * ((2 * k_a : ℕ) : ℝ)) ≤ 1 := by
      have hlt : Real.log (C_tm + 1) / c_tm < ((2 * k_a : ℕ) : ℝ) :=
        lt_of_lt_of_le hk_eps (Nat.cast_le.mpr h2ka_ge_keps)
      have hmul := (div_lt_iff₀ hc_tm).mp hlt
      have hexp := Real.exp_lt_exp.mpr (by linarith only [hmul] : Real.log (C_tm + 1) < c_tm * ((2 * k_a : ℕ) : ℝ))
      rw [Real.exp_log (by positivity)] at hexp
      rw [show -c_tm * ((2 * k_a : ℕ) : ℝ) = -(c_tm * ((2 * k_a : ℕ) : ℝ)) by ring, Real.exp_neg,
        ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith only [hexp]
    refine (hev_w.and hev_a).mono fun s ⟨hs_w, hs_a⟩ v => ?_
    have hbd : Real.exp (2 * B * boundaryEnergy h_base) *
        (StarJoining.freeVec (n * s) ⬝ᵥ
          ((StarJoining.normTransferMatX h_base (n * s) B) ^ (2 * k_a) *ᵥ StarJoining.freeVec (n * s))) ≤ 2 := by
      have h1 := (abs_sub_le_iff.mp hs_a.2.1).1
      calc Real.exp (2 * B * boundaryEnergy h_base) *
              (StarJoining.freeVec (n * s) ⬝ᵥ
                ((StarJoining.normTransferMatX h_base (n * s) B) ^ (2 * k_a) *ᵥ StarJoining.freeVec (n * s)))
          ≤ 1 + C_tm * Real.exp (-c_tm * ((2 * k_a : ℕ) : ℝ)) := sub_le_iff_le_add'.mp h1
        _ ≤ 1 + 1 := add_le_add le_rfl hε_le1
        _ = 2 := by norm_num
    exact expP_Ls_bound_at h_base hd11 hd13 hd21 hd23 hρ_pos hs_w.le hbd v
  -- Step 4: Dimension bound `Fintype.card ((S1 × S1) × (S2 × S2)) ≤ exp(C_αP * n)` & apply `abstract_lem_move_flip_of_tendsto`:
  have hcard_le : (Fintype.card ((S1 × S1) × (S2 × S2)) : ℝ) ≤ Real.exp (C_αP * (n : ℝ)) := by
    have hcard_cell : Fintype.card CellIdx = 12 := by simp [CellIdx]
    have hcard_S1 : Fintype.card S1 = 2 * 12 ^ (d1 * n) := by
      dsimp only [S1, StarJoining.StarIdx, StarJoining.CenterKind.CoreIdx, StarJoining.StarNode]
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_sigma, Fintype.card_fin, hcard_cell]
      simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]; rfl
    have hcard_S2 : Fintype.card S2 = 2 * 12 ^ (d2 * n) := by
      dsimp only [S2, StarJoining.StarIdx, StarJoining.CenterKind.CoreIdx, StarJoining.StarNode]
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_sigma, Fintype.card_fin, hcard_cell]
      simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]; rfl
    have hcard_tot : Fintype.card ((S1 × S1) × (S2 × S2)) ≤ 12 ^ (16 * n) := by
      rw [Fintype.card_prod (α := S1 × S1) (β := S2 × S2),
        Fintype.card_prod (α := S1) (β := S1),
        Fintype.card_prod (α := S2) (β := S2), hcard_S1, hcard_S2]
      have h16 : 16 * 12 ^ (2 * d1 * n + 2 * d2 * n) ≤ 12 ^ (16 * n) := by
        have h16_le : 16 ≤ 12 ^ 2 := by norm_num
        calc 16 * 12 ^ (2 * d1 * n + 2 * d2 * n)
            ≤ 12 ^ 2 * 12 ^ (2 * d1 * n + 2 * d2 * n) := Nat.mul_le_mul_right _ h16_le
          _ = 12 ^ (2 + (2 * d1 * n + 2 * d2 * n)) := (pow_add 12 _ _).symm
          _ ≤ 12 ^ (16 * n) := Nat.pow_le_pow_right (by norm_num) (by nlinarith only [hd13, hd23, hn1])
      have heq : 2 * 12 ^ (d1 * n) * (2 * 12 ^ (d1 * n)) * (2 * 12 ^ (d2 * n) * (2 * 12 ^ (d2 * n))) =
          16 * 12 ^ (2 * d1 * n + 2 * d2 * n) := by
        have h1 : 12 ^ (d1 * n) * 12 ^ (d1 * n) = 12 ^ (2 * d1 * n) := by
          rw [← pow_add]; congr 1; ring
        have h2 : 12 ^ (d2 * n) * 12 ^ (d2 * n) = 12 ^ (2 * d2 * n) := by
          rw [← pow_add]; congr 1; ring
        calc _ = 16 * ((12 ^ (d1 * n) * 12 ^ (d1 * n)) * (12 ^ (d2 * n) * 12 ^ (d2 * n))) := by ring
          _ = 16 * (12 ^ (2 * d1 * n) * 12 ^ (2 * d2 * n)) := by rw [h1, h2]
          _ = 16 * 12 ^ (2 * d1 * n + 2 * d2 * n) := by rw [← pow_add]
      rw [heq]; exact h16
    calc (Fintype.card ((S1 × S1) × (S2 × S2)) : ℝ)
        ≤ ((12 ^ (16 * n) : ℕ) : ℝ) := by exact_mod_cast hcard_tot
      _ = (12 : ℝ) ^ (16 * n) := by push_cast; rfl
      _ = (Real.exp (Real.log 12)) ^ (16 * n) := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp (C_αP * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; dsimp only [C_αP]; push_cast; ring
  have : Nonempty ((Fin c1.groundDim × Fin c1.groundDim) × (Fin c2.groundDim × Fin c2.groundDim)) :=
    ⟨((⟨0, by dsimp [c1, StarJoining.CenterKind.groundDim]; omega⟩,
       ⟨0, by dsimp [c1, StarJoining.CenterKind.groundDim]; omega⟩),
      (⟨0, by dsimp [c2, StarJoining.CenterKind.groundDim]; omega⟩,
       ⟨0, by dsimp [c2, StarJoining.CenterKind.groundDim]; omega⟩))⟩
  obtain ⟨hub, hflip⟩ := abstract_lem_move_flip_of_tendsto (n := n) hn_pos
    (U := U_P) (b := b_P) (b₀ := b₀_P) (δ := Real.exp (-c_P * (n : ℝ))) (M_L := M_L)
    (c := c_P) (C_L := C_LP) (C_α := C_αP) (D := D_P) (R := R_P)
    (F := F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 hm hh ρ τ) (Γs := Γs) Ls
    hbP_diag hbP_symm hb₀_P_pos hbP_ge hUP_u hUP_D hUP_R hDP_ov hRP_norm hgram_lim hF_lim hM_L_nn hLs_bound
  refine ⟨fun u => ?_, fun K u₀ u_star hstar => hflip hc_P_pos le_rfl hM_L_le hcard_le K u₀ u_star hstar⟩
  have h1d : (1 + Real.exp (-c_P * (n : ℝ))) ^ n ≤ Real.exp (2 * (n : ℝ)) := by
    have hle2 : 1 + Real.exp (-c_P * (n : ℝ)) ≤ 2 := by
      have hexp1 : Real.exp (-c_P * (n : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hc_P_pos]) (Nat.cast_nonneg n))
      linarith only [hexp1]
    calc (1 + Real.exp (-c_P * (n : ℝ))) ^ n
        ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hle2 n
      _ ≤ (Real.exp 2) ^ n := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (2 : ℝ)]) n
      _ = Real.exp (2 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hsqrt_prod : Real.sqrt ((Fintype.card ((S1 × S1) × (S2 × S2)) : ℝ) *
        (1 + Real.exp (-c_P * (n : ℝ))) ^ n) ≤ Real.exp ((C_αP / 2 + 1) * (n : ℝ)) := by
    calc Real.sqrt ((Fintype.card ((S1 × S1) × (S2 × S2)) : ℝ) * (1 + Real.exp (-c_P * (n : ℝ))) ^ n)
        ≤ Real.sqrt (Real.exp (C_αP * (n : ℝ)) * Real.exp (2 * (n : ℝ))) :=
          Real.sqrt_le_sqrt (mul_le_mul hcard_le h1d (by positivity) (Real.exp_pos _).le)
      _ = Real.sqrt ((Real.exp ((C_αP / 2 + 1) * (n : ℝ))) ^ 2) := by
          congr 1; rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ = Real.exp ((C_αP / 2 + 1) * (n : ℝ)) := Real.sqrt_sq (Real.exp_pos _).le
  calc ‖F_P h_base d1 d2 m halfLen hd11 hd13 hd21 hd23 hm hh ρ τ u‖
      ≤ M_L * Real.sqrt ((Fintype.card ((S1 × S1) × (S2 × S2)) : ℝ) * (1 + Real.exp (-c_P * (n : ℝ))) ^ n) := hub u
    _ ≤ Real.exp (C_LP * (n : ℝ)) * Real.exp ((C_αP / 2 + 1) * (n : ℝ)) :=
        mul_le_mul hM_L_le hsqrt_prod (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (K_hiP * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; dsimp only [K_hiP]; ring

end Part4LemMoveRP

end

end QMC.DiamondWires.SingleWire
