import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic
import QMC.DiamondWires.SpinCell
import QMC.DiamondWires.ChainDefs
import QMC.DiamondWires.MatrixAnalysis
import QMC.DiamondWires.OpenChainGap
import QMC.DiamondWires.ActiveSector
import QMC.DiamondWires.PauliCluster
import QMC.DiamondWires.TransferBuffer
import QMC.DiamondWires.LoopExpansion
import QMC.DiamondWires.TransferParity
import QMC.DiamondWires.NetworkContraction
import QMC.DiamondWires.DWCompEval
import QMC.DiamondWires.DWEvalPure
import QMC.DiamondWires.DWEvalSpec

/-!
# Active-Sector Isometry & Multi-Vertex Graph Trotter Contraction (`WireTrotter.lean`)

Provides the exact quantum-to-tensor-network bridge for Sections 6.1–6.5 of the paper:

1. **Section 1 — Universal Active-Sector Isometry (`cellNetIso`)**:
   For ANY `n`-qubit system partitioned by `e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n` into `p` center
   qubits and `M` four-qubit diamonds `(0 = tipC, 1 = diagA, 2 = diagB, 3 = tipD)`:
   - Constructs the exact isometry `cellNetIso e : Matrix (Fin (2 ^ n)) (ActIdx p M) ℂ`,
     where `ActIdx p M := (Fin p → Fin 2) × (Fin M → CellIdx)`.
   - Proves `cellNetIso_isometry`, `cellNetIso_range` (exact range = all-active triplet diagonal
     subspace `∀ δ, swapOp n (diagA δ) (diagB δ) *ᵥ w = w`), and `cellNetIso_conj_diamond` /
     `cellNetIso_conj_connBond`, yielding `cellNetIso_conj_compHam` for any `DWComponent n` and
     `compSpectralSpec_of_cellNetHam` for `DWEvalSpec.CompSpectralSpec`.
2. **Section 2 — General `N`-Vertex `GraphPiece` & Graph Trotter Contraction**:
   Generalizes `TransferBuffer.sepNetwork_trotter_factorization` from 2 pieces to arbitrary
   `N` vertices and `E` edges (`src dst : E → Fin N`, `src e ≠ dst e`) with intact/cut bitvector
   `x : E → Bool`, proving both 1-copy (`Tr((X ⊗ 1) e^{-t H})`) and 2-copy
   (`Tr(e^{-t H} (Q ⊗ 1) e^{-t H} (Q ⊗ 1))`) exact finite-`s` contractions into
   `NetworkContraction.contractNet`, convergence as `s → ∞`, doubled-graph Euclidean norm bounds,
   and exact half-turn parity sign identities on `HistIdx s`.

- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace QMC.DiamondWires.WireTrotter

open Matrix BigOperators Finset Filter Topology
open scoped Kronecker
open QMC.Spin QMC.Preconditions.BDL
open QMC.DiamondWires
open QMC.DiamondWires.OpenChainGap QMC.DiamondWires.ActiveSector
open QMC.DiamondWires.PauliCluster QMC.DiamondWires.TransferBuffer
open QMC.DiamondWires.LoopExpansion QMC.DiamondWires.TransferParity
open QMC.DiamondWires.NetworkContraction
open QMC.DiamondWires.DWCompEval QMC.DiamondWires.DWEvalPure QMC.DiamondWires.DWEvalSpec

noncomputable section

/-! ## Section 1: Universal Multi-Diamond Active-Sector Isometry (`cellNetIso`) -/

section ActiveSectorIsometry

/-- Active-sector state space for `p` center qubits and `M` diamond cells:
    `(Fin p → Fin 2) × (Fin M → CellIdx)` (dimension `2^p · 12^M`). -/
abbrev ActIdx (p M : ℕ) := (Fin p → Fin 2) × (Fin M → CellIdx)

/-- Physical bit state space partitioned into `p` center bits and `M` 4-bit diamond registers. -/
abbrev PartIdx (p M : ℕ) := (Fin p → Fin 2) × (Fin M → Fin (2 ^ 4))

/-- Extract bit `k` of `x : Fin (2 ^ n)` as `Fin 2`. -/
def bitAt {n : ℕ} (x : Fin (2 ^ n)) (k : Fin n) : Fin 2 :=
  ⟨if x.val.testBit k.val then 1 else 0, by split_ifs <;> omega⟩

/-- Pack 4 bits `(b 0, b 1, b 2, b 3)` into `Fin (2 ^ 4)` (`b i` is bit `i`). -/
def pack4 (b : Fin 4 → Fin 2) : Fin (2 ^ 4) :=
  ⟨(b 0).val + 2 * (b 1).val + 4 * (b 2).val + 8 * (b 3).val, by
    have h0 := (b 0).isLt; have h1 := (b 1).isLt; have h2 := (b 2).isLt; have h3 := (b 3).isLt
    omega⟩

lemma pack4_testBit (b : Fin 4 → Fin 2) (s : Fin 4) :
    (pack4 b).val.testBit s.val = decide ((b s).val = 1) := by
  have hb : ∀ k : Fin 4, (b k).val = 0 ∨ (b k).val = 1 := fun k => by have := (b k).isLt; omega
  rcases hb 0 with h0' | h0' <;> rcases hb 1 with h1' | h1' <;>
  rcases hb 2 with h2' | h2' <;> rcases hb 3 with h3' | h3' <;>
  fin_cases s <;> simp [pack4, h0', h1', h2', h3'] <;> decide

private lemma geom_two_sum (m : ℕ) : ∑ i ∈ Finset.range m, 2 ^ i + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ]; omega

private lemma bitSum_range_lt (m : ℕ) (g : ℕ → ℕ) (hg : ∀ i < m, g i ≤ 1) :
    ∑ i ∈ Finset.range m, g i * 2 ^ i < 2 ^ m := by
  calc ∑ i ∈ Finset.range m, g i * 2 ^ i
      ≤ ∑ i ∈ Finset.range m, 2 ^ i := Finset.sum_le_sum fun i hi => by
        have := hg i (Finset.mem_range.mp hi)
        nlinarith [Nat.one_le_two_pow (n := i)]
    _ < 2 ^ m := by have := geom_two_sum m; omega

private lemma bitSum_range_testBit (m : ℕ) (g : ℕ → ℕ) (hg : ∀ i < m, g i ≤ 1) (k : ℕ) :
    (∑ i ∈ Finset.range m, g i * 2 ^ i).testBit k =
      if k < m then decide (g k = 1) else false := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    set lo := ∑ i ∈ Finset.range m, g i * 2 ^ i
    have hlo : lo < 2 ^ m := bitSum_range_lt m g fun i hi => hg i (Nat.lt_succ_of_lt hi)
    have hgm : g m = 0 ∨ g m = 1 := by have := hg m (Nat.lt_succ_self m); omega
    rcases hgm with h0 | h1
    · simp only [h0, zero_mul, add_zero]
      rw [ih (fun i hi => hg i (Nat.lt_succ_of_lt hi))]
      by_cases hlt : k < m
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · by_cases hkm : k = m
        · subst hkm; simp [h0]
        · have hge : ¬ k < m + 1 := by omega
          simp [hlt, hge]
    · simp only [h1, one_mul]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases hlt : k < m
      · have hdvd : 2 ^ k ∣ 2 ^ m := Nat.pow_dvd_pow 2 hlt.le
        have hdiv : (lo + 2 ^ m) / 2 ^ k = lo / 2 ^ k + 2 ^ (m - k) := by
          rw [Nat.add_div_of_dvd_left hdvd, Nat.pow_div hlt.le (by norm_num)]
        have heven : 2 ∣ 2 ^ (m - k) := by
          have : m - k = (m - k - 1) + 1 := by omega
          rw [this, pow_succ]; exact dvd_mul_left 2 _
        have hmod : (lo / 2 ^ k + 2 ^ (m - k)) % 2 = (lo / 2 ^ k) % 2 := by
          obtain ⟨q, hq⟩ := heven; rw [hq]; omega
        rw [hdiv, hmod, ← Nat.testBit_eq_decide_div_mod_eq,
          ih (fun i hi => hg i (Nat.lt_succ_of_lt hi))]
        simp [hlt, Nat.lt_succ_of_lt hlt]
      · by_cases hkm : k = m
        · subst hkm
          have hdiv : (lo + 2 ^ k) / 2 ^ k = 1 := by
            rw [Nat.add_div_of_dvd_left (dvd_refl _), Nat.div_self (Nat.two_pow_pos k),
              Nat.div_eq_of_lt hlo, zero_add]
          rw [hdiv]; simp [h1]
        · have hge : m + 1 ≤ k := by omega
          have hlt2 : lo + 2 ^ m < 2 ^ k := by
            have : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hge
            rw [pow_succ, mul_two] at this; omega
          rw [Nat.div_eq_of_lt hlt2]
          have hnot : ¬ k < m + 1 := by omega
          simp [hnot]

private lemma bitSum_fin_lt {n : ℕ} (f : Fin n → ℕ) (hf : ∀ k, f k ≤ 1) :
    ∑ k : Fin n, f k * 2 ^ k.val < 2 ^ n := by
  have hconv : ∑ k : Fin n, f k * 2 ^ k.val =
      ∑ k ∈ Finset.range n, (if hk : k < n then f ⟨k, hk⟩ else 0) * 2 ^ k := by
    trans (∑ k : Fin n, (if hk : k.val < n then f ⟨k.val, hk⟩ else 0) * 2 ^ k.val)
    · exact Finset.sum_congr rfl fun k _ => by simp [k.isLt]
    · exact Fin.sum_univ_eq_sum_range (fun k => (if hk : k < n then f ⟨k, hk⟩ else 0) * 2 ^ k) n
  rw [hconv]
  exact bitSum_range_lt n _ fun i hi => by simp [hi]; exact hf ⟨i, hi⟩

private lemma bitSum_fin_testBit {n : ℕ} (f : Fin n → ℕ) (hf : ∀ k, f k ≤ 1) (k : ℕ) :
    (∑ i : Fin n, f i * 2 ^ i.val).testBit k =
      if hk : k < n then decide (f ⟨k, hk⟩ = 1) else false := by
  have hconv : ∑ i : Fin n, f i * 2 ^ i.val =
      ∑ i ∈ Finset.range n, (if hi : i < n then f ⟨i, hi⟩ else 0) * 2 ^ i := by
    trans (∑ i : Fin n, (if hi : i.val < n then f ⟨i.val, hi⟩ else 0) * 2 ^ i.val)
    · exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    · exact Fin.sum_univ_eq_sum_range (fun i => (if hi : i < n then f ⟨i, hi⟩ else 0) * 2 ^ i) n
  rw [hconv, bitSum_range_testBit n _ (fun i hi => by simp [hi]; exact hf ⟨i, hi⟩) k]
  split_ifs with hk <;> simp

private def decompBitOf {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    (y : PartIdx p M) (k : Fin n) : ℕ :=
  match e.symm k with
  | .inl v => (y.1 v).val
  | .inr (δ, s) => if (y.2 δ).val.testBit s.val then 1 else 0

private lemma decompBitOf_le_one {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    (y : PartIdx p M) (k : Fin n) : decompBitOf e y k ≤ 1 := by
  unfold decompBitOf
  cases h : e.symm k with
  | inl v => dsimp only; have := (y.1 v).isLt; omega
  | inr q => rcases q with ⟨δ, s⟩; dsimp only; split_ifs <;> omega

private lemma bool_decide_ite (b : Bool) : b = decide ((if b = true then 1 else 0) = 1) := by
  cases b <;> rfl

private lemma bitFlip1_ite (b : Bool) :
    (if (!b) = true then 1 else 0) = (bitFlip 1 0 ⟨if b = true then 1 else 0, by split_ifs <;> omega⟩).val := by
  cases b <;> decide

/-- Bit-decomposition equivalence `Fin (2 ^ n) ≃ (Fin p → Fin 2) × (Fin M → Fin 16)` induced by
    any site bijection `e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n`
    (with diamond slot ordering `0 = tipC, 1 = diagA, 2 = diagB, 3 = tipD`). -/
def bitDecompEquiv {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n) :
    Fin (2 ^ n) ≃ PartIdx p M where
  toFun x := (fun v => bitAt x (e (.inl v)), fun δ => pack4 fun s => bitAt x (e (.inr (δ, s))))
  invFun y := ⟨∑ k : Fin n, decompBitOf e y k * 2 ^ k.val, bitSum_fin_lt _ (decompBitOf_le_one e y)⟩
  left_inv x := by
    apply Fin.ext
    refine Nat.eq_of_testBit_eq fun k => ?_
    dsimp only
    rw [bitSum_fin_testBit _ (decompBitOf_le_one e _) k]
    by_cases hk : k < n
    · rw [dite_eq_left hk]
      unfold decompBitOf
      cases hs : e.symm ⟨k, hk⟩ with
      | inl v =>
        have hev : e (.inl v) = ⟨k, hk⟩ := by rw [← hs, e.apply_symm_apply]
        simp only [hev, bitAt]
        cases x.val.testBit k <;> simp
      | inr q =>
        rcases q with ⟨δ, s⟩
        have hep : e (.inr (δ, s)) = ⟨k, hk⟩ := by rw [← hs, e.apply_symm_apply]
        simp only [pack4_testBit, hep, bitAt]
        cases x.val.testBit k <;> simp
    · rw [dite_eq_right hk]
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm
  right_inv y := by
    apply Prod.ext
    · funext v
      apply Fin.ext
      dsimp only [bitAt]
      rw [bitSum_fin_testBit _ (decompBitOf_le_one e y) (e (.inl v)).val, dite_eq_left (e (.inl v)).isLt]
      have hval : decompBitOf e y (e (.inl v)) = (y.1 v).val := by simp [decompBitOf]
      rw [Fin.eta, hval]
      have hv : (y.1 v).val = 0 ∨ (y.1 v).val = 1 := by have := (y.1 v).isLt; omega
      rcases hv with h0 | h1
      · simp [h0]
      · simp [h1]
    · funext δ
      apply Fin.ext
      refine Nat.eq_of_testBit_eq fun r => ?_
      by_cases hr : r < 4
      · change (pack4 (fun s : Fin 4 => bitAt _ (e (.inr (δ, s))))).val.testBit r = (y.2 δ).val.testBit r
        rw [pack4_testBit _ ⟨r, hr⟩]
        have hval : decompBitOf e y (e (.inr (δ, ⟨r, hr⟩))) = if (y.2 δ).val.testBit r then 1 else 0 := by
          simp [decompBitOf]
        have hbit : (bitAt (⟨∑ k : Fin n, decompBitOf e y k * 2 ^ k.val,
            bitSum_fin_lt _ (decompBitOf_le_one e y)⟩ : Fin (2 ^ n)) (e (.inr (δ, ⟨r, hr⟩)))).val =
            if (y.2 δ).val.testBit r then 1 else 0 := by
          unfold bitAt
          dsimp only
          rw [bitSum_fin_testBit _ (decompBitOf_le_one e y) (e (.inr (δ, ⟨r, hr⟩))).val,
              dite_eq_left (e (.inr (δ, ⟨r, hr⟩))).isLt, Fin.eta, hval]
          cases (y.2 δ).val.testBit r <;> rfl
        rw [hbit]
        exact (bool_decide_ite _).symm
      · have h1 : (pack4 (fun s : Fin 4 => bitAt (⟨∑ k : Fin n, decompBitOf e y k * 2 ^ k.val,
            bitSum_fin_lt _ (decompBitOf_le_one e y)⟩ : Fin (2 ^ n)) (e (.inr (δ, s))))).val < 2 ^ r :=
          lt_of_lt_of_le (Fin.isLt _) (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h2 : (y.2 δ).val < 2 ^ r :=
          lt_of_lt_of_le (y.2 δ).isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

lemma bitDecompEquiv_testBit_center {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    (x : Fin (2 ^ n)) (v : Fin p) :
    x.val.testBit (e (.inl v)).val = decide (((bitDecompEquiv e x).1 v).val = 1) := by
  simp only [bitDecompEquiv, Equiv.coe_fn_mk, bitAt]
  exact bool_decide_ite _

lemma bitDecompEquiv_testBit_diamond {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    (x : Fin (2 ^ n)) (δ : Fin M) (s : Fin 4) :
    x.val.testBit (e (.inr (δ, s))).val = ((bitDecompEquiv e x).2 δ).val.testBit s.val := by
  simp only [bitDecompEquiv, Equiv.coe_fn_mk, pack4_testBit, bitAt]
  exact bool_decide_ite _

lemma bitDecompEquiv_bitFlip_center {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    (x : Fin (2 ^ n)) (v : Fin p) :
    bitDecompEquiv e (bitFlip n (e (.inl v)) x) =
      (Function.update (bitDecompEquiv e x).1 v (bitFlip 1 0 ((bitDecompEquiv e x).1 v)),
       (bitDecompEquiv e x).2) := by
  apply Prod.ext
  · funext w
    apply Fin.ext
    simp only [bitDecompEquiv, Equiv.coe_fn_mk, bitAt, bitFlip_testBit]
    by_cases hw : w = v
    · subst hw
      simp only [Function.update_self, ite_true]
      exact bitFlip1_ite _
    · have hne : (e (.inl w)).val ≠ (e (.inl v)).val := fun h => hw (by
        have := e.injective (Fin.ext h); exact Sum.inl.inj this)
      simp [Function.update_of_ne hw, hne]
  · funext δ
    apply Fin.ext
    refine Nat.eq_of_testBit_eq fun r => ?_
    by_cases hr : r < 4
    · rw [← bitDecompEquiv_testBit_diamond e _ δ ⟨r, hr⟩,
          ← bitDecompEquiv_testBit_diamond e x δ ⟨r, hr⟩, bitFlip_testBit]
      have hne : (e (.inr (δ, ⟨r, hr⟩))).val ≠ (e (.inl v)).val := fun h => by
        have := e.injective (Fin.ext h); cases this
      simp [hne]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ((bitDecompEquiv e _).2 δ).isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le ((bitDecompEquiv e x).2 δ).isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]

lemma bitDecompEquiv_bitFlip_diamond {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    (x : Fin (2 ^ n)) (δ : Fin M) (s : Fin 4) :
    bitDecompEquiv e (bitFlip n (e (.inr (δ, s))) x) =
      ((bitDecompEquiv e x).1,
       Function.update (bitDecompEquiv e x).2 δ (bitFlip 4 s ((bitDecompEquiv e x).2 δ))) := by
  apply Prod.ext
  · funext w
    apply Fin.ext
    simp only [bitDecompEquiv, Equiv.coe_fn_mk, bitAt, bitFlip_testBit]
    have hne : (e (.inl w)).val ≠ (e (.inr (δ, s))).val := fun h => by
      have := e.injective (Fin.ext h); cases this
    simp [hne]
  · funext δ'
    apply Fin.ext
    refine Nat.eq_of_testBit_eq fun r => ?_
    by_cases hr : r < 4
    · rw [← bitDecompEquiv_testBit_diamond e _ δ' ⟨r, hr⟩, bitFlip_testBit]
      by_cases hδ : δ' = δ
      · subst hδ
        simp only [Function.update_self, bitFlip_testBit]
        rw [← bitDecompEquiv_testBit_diamond e x δ' ⟨r, hr⟩]
        have heq : (e (.inr (δ', ⟨r, hr⟩))).val = (e (.inr (δ', s))).val ↔ r = s.val := by
          constructor
          · intro h
            have := Prod.mk.inj (Sum.inr.inj (e.injective (Fin.ext h)))
            exact congrArg Fin.val this.2
          · intro h
            exact congrArg (fun t : Fin 4 => (e (.inr (δ', t))).val) (show (⟨r, hr⟩ : Fin 4) = s from Fin.ext h)
        by_cases hrs : r = s.val
        · simp [hrs]
        · have hne : (e (.inr (δ', ⟨r, hr⟩))).val ≠ (e (.inr (δ', s))).val := fun h => hrs (heq.mp h)
          simp [hne, hrs]
      · simp only [Function.update_of_ne hδ]
        rw [← bitDecompEquiv_testBit_diamond e x δ' ⟨r, hr⟩]
        have hne : (e (.inr (δ', ⟨r, hr⟩))).val ≠ (e (.inr (δ, s))).val := fun h => hδ (by
          have := Prod.mk.inj (Sum.inr.inj (e.injective (Fin.ext h))); exact this.1)
        simp [hne]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ((bitDecompEquiv e _).2 δ').isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (Function.update (bitDecompEquiv e x).2 δ
            (bitFlip 4 s ((bitDecompEquiv e x).2 δ)) δ').isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- Universal active-sector isometry `cellNetIso e : Matrix (Fin (2 ^ n)) (ActIdx p M) ℂ`
    embedding `(Fin p → Fin 2) × (Fin M → CellIdx)` onto the all-active triplet diagonal subspace
    of `Fin (2 ^ n)` (where each diamond's 4 sites are ordered `0 = tipC, 1 = diagA, 2 = diagB, 3 = tipD`). -/
def cellNetIso {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n) :
    Matrix (Fin (2 ^ n)) (ActIdx p M) ℂ :=
  Matrix.of fun x u =>
    (if (bitDecompEquiv e x).1 = u.1 then (1 : ℂ) else 0) *
    ∏ δ : Fin M, cellEmb ((bitDecompEquiv e x).2 δ) (u.2 δ)

/-- Helper: general tensor-product matrix entry multiplication over `Fin M`. -/
private lemma pi_prod_mul {M : ℕ} {α β γ : Type*} [Fintype β]
    (A : Fin M → Matrix α β ℂ) (B : Fin M → Matrix β γ ℂ)
    (r : Fin M → α) (c : Fin M → γ) :
    (∑ m : Fin M → β, (∏ δ : Fin M, A δ (r δ) (m δ)) * (∏ δ : Fin M, B δ (m δ) (c δ))) =
    ∏ δ : Fin M, (A δ * B δ) (r δ) (c δ) := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (δ : Fin M) (b : β) => A δ (r δ) b * B δ b (c δ))]
  rfl

private lemma star_ite_one_zero {P : Prop} [Decidable P] :
    star (if P then (1 : ℂ) else 0) = if P then (1 : ℂ) else 0 := by
  split_ifs <;> simp

set_option backward.isDefEq.respectTransparency false in
/-- `cellNetIso e` is an exact isometry (`Vᴴ * V = 1`). -/
theorem cellNetIso_isometry {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n) :
    (cellNetIso e)ᴴ * cellNetIso e = 1 := by
  ext u₁ u₂
  rw [Matrix.mul_apply, Fintype.sum_equiv (bitDecompEquiv e)
    (fun x => (cellNetIso e)ᴴ u₁ x * cellNetIso e x u₂)
    (fun y : PartIdx p M =>
      ((if y.1 = u₁.1 then (1 : ℂ) else 0) * ∏ δ : Fin M, cellEmbᴴ (u₁.2 δ) (y.2 δ)) *
      ((if y.1 = u₂.1 then (1 : ℂ) else 0) * ∏ δ : Fin M, cellEmb (y.2 δ) (u₂.2 δ)))
    (fun x => by
      simp only [conjTranspose_apply, cellNetIso, Matrix.of_apply, star_mul', star_ite_one_zero, star_prod])]
  rw [Fintype.sum_prod_type]
  have hcent : ∀ y₁ : Fin p → Fin 2,
      (∑ y₂ : Fin M → Fin (2 ^ 4),
        ((if y₁ = u₁.1 then (1 : ℂ) else 0) * ∏ δ : Fin M, cellEmbᴴ (u₁.2 δ) (y₂ δ)) *
        ((if y₁ = u₂.1 then (1 : ℂ) else 0) * ∏ δ : Fin M, cellEmb (y₂ δ) (u₂.2 δ))) =
      ((if y₁ = u₁.1 then (1 : ℂ) else 0) * (if y₁ = u₂.1 then (1 : ℂ) else 0)) *
      (∏ δ : Fin M, (cellEmbᴴ * cellEmb) (u₁.2 δ) (u₂.2 δ)) := fun y₁ => by
    have hrew : ∀ y₂ : Fin M → Fin (2 ^ 4),
        ((if y₁ = u₁.1 then (1 : ℂ) else 0) * ∏ δ : Fin M, cellEmbᴴ (u₁.2 δ) (y₂ δ)) *
        ((if y₁ = u₂.1 then (1 : ℂ) else 0) * ∏ δ : Fin M, cellEmb (y₂ δ) (u₂.2 δ)) =
        ((if y₁ = u₁.1 then (1 : ℂ) else 0) * (if y₁ = u₂.1 then (1 : ℂ) else 0)) *
        ((∏ δ : Fin M, cellEmbᴴ (u₁.2 δ) (y₂ δ)) * (∏ δ : Fin M, cellEmb (y₂ δ) (u₂.2 δ))) := fun _ => by ring
    simp_rw [hrew, ← Finset.mul_sum]
    rw [pi_prod_mul]
  simp_rw [hcent, ← Finset.sum_mul, cellEmb_isometry]
  have h1 : (∑ y₁ : Fin p → Fin 2, (if y₁ = u₁.1 then (1 : ℂ) else 0) * (if y₁ = u₂.1 then (1 : ℂ) else 0)) =
      if u₁.1 = u₂.1 then 1 else 0 := by
    rw [Finset.sum_eq_single u₁.1]
    · simp
    · intro y₁ _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 : (∏ δ : Fin M, (1 : Matrix CellIdx CellIdx ℂ) (u₁.2 δ) (u₂.2 δ)) =
      if u₁.2 = u₂.2 then 1 else 0 := by
    by_cases h : u₁.2 = u₂.2
    · rw [h]; simp
    · rw [ite_eq_right h]
      obtain ⟨δ, hδ⟩ : ∃ δ, u₁.2 δ ≠ u₂.2 δ := by
        by_contra hall; push Not at hall; exact h (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ δ) (by simp [hδ])
  rw [h1, h2, Matrix.one_apply]
  by_cases h : u₁ = u₂
  · subst h; simp
  · rw [ite_eq_right h]
    by_cases h1' : u₁.1 = u₂.1
    · have h2' : u₁.2 ≠ u₂.2 := fun h2' => h (Prod.ext h1' h2')
      simp [h1', h2']
    · simp [h1']

/-- Exact projector `V * Vᴴ` in decomposed coordinates: identity on centers, `cellEmb * cellEmbᴴ` on each diamond. -/
lemma cellNetIso_proj_apply {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    (x₁ x₂ : Fin (2 ^ n)) :
    (cellNetIso e * (cellNetIso e)ᴴ) x₁ x₂ =
      (if (bitDecompEquiv e x₁).1 = (bitDecompEquiv e x₂).1 then (1 : ℂ) else 0) *
      ∏ δ : Fin M, (cellEmb * cellEmbᴴ) ((bitDecompEquiv e x₁).2 δ) ((bitDecompEquiv e x₂).2 δ) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ u₁ : Fin p → Fin 2,
      (∑ u₂ : Fin M → CellIdx, cellNetIso e x₁ (u₁, u₂) * (cellNetIso e)ᴴ (u₁, u₂) x₂) =
      ((if (bitDecompEquiv e x₁).1 = u₁ then (1 : ℂ) else 0) *
        (if (bitDecompEquiv e x₂).1 = u₁ then (1 : ℂ) else 0)) *
      ∏ δ : Fin M, (cellEmb * cellEmbᴴ) ((bitDecompEquiv e x₁).2 δ) ((bitDecompEquiv e x₂).2 δ) := fun u₁ => by
    have hrew : ∀ u₂ : Fin M → CellIdx,
        cellNetIso e x₁ (u₁, u₂) * (cellNetIso e)ᴴ (u₁, u₂) x₂ =
        ((if (bitDecompEquiv e x₁).1 = u₁ then (1 : ℂ) else 0) *
          (if (bitDecompEquiv e x₂).1 = u₁ then (1 : ℂ) else 0)) *
        ((∏ δ : Fin M, cellEmb ((bitDecompEquiv e x₁).2 δ) (u₂ δ)) *
          (∏ δ : Fin M, cellEmbᴴ (u₂ δ) ((bitDecompEquiv e x₂).2 δ))) := fun u₂ => by
      simp only [conjTranspose_apply, cellNetIso, Matrix.of_apply, star_mul', star_ite_one_zero, star_prod]
      ring
    simp_rw [hrew, ← Finset.mul_sum]
    rw [pi_prod_mul]
  simp_rw [hinner, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_eq_single (bitDecompEquiv e x₁).1]
  · simp [eq_comm]
  · intro u₁ _ hne; simp [Ne.symm hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Exact diagonal-swap action in decomposed coordinates: `swapOp n (diagA δ) (diagB δ)` acts
    solely as `swapOp 4 1 2` on diamond `δ`'s 4-bit register! -/
lemma bitDecompEquiv_bitSwap_diag {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    (x : Fin (2 ^ n)) (δ : Fin M) :
    bitDecompEquiv e (bitSwap n (e (.inr (δ, 1))) (e (.inr (δ, 2))) x) =
      ((bitDecompEquiv e x).1,
       Function.update (bitDecompEquiv e x).2 δ (bitSwap 4 1 2 ((bitDecompEquiv e x).2 δ))) := by
  apply Prod.ext
  · funext w
    apply Fin.ext
    simp only [bitDecompEquiv, Equiv.coe_fn_mk, bitAt, bitSwap_testBit]
    have hne1 : (e (.inl w)).val ≠ (e (.inr (δ, 1))).val := fun h => by
      have := e.injective (Fin.ext h); cases this
    have hne2 : (e (.inl w)).val ≠ (e (.inr (δ, 2))).val := fun h => by
      have := e.injective (Fin.ext h); cases this
    simp [hne1, hne2]
  · funext δ'
    apply Fin.ext
    refine Nat.eq_of_testBit_eq fun r => ?_
    by_cases hr : r < 4
    · rw [← bitDecompEquiv_testBit_diamond e _ δ' ⟨r, hr⟩, bitSwap_testBit]
      by_cases hδ : δ' = δ
      · subst hδ
        simp only [Function.update_self, bitSwap_testBit]
        have heq1 : (e (.inr (δ', ⟨r, hr⟩))).val = (e (.inr (δ', 1))).val ↔ r = 1 := by
          constructor
          · intro h; exact congrArg Fin.val (Prod.mk.inj (Sum.inr.inj (e.injective (Fin.ext h)))).2
          · intro h
            exact congrArg (fun t : Fin 4 => (e (.inr (δ', t))).val) (show (⟨r, hr⟩ : Fin 4) = 1 from Fin.ext h)
        have heq2 : (e (.inr (δ', ⟨r, hr⟩))).val = (e (.inr (δ', 2))).val ↔ r = 2 := by
          constructor
          · intro h; exact congrArg Fin.val (Prod.mk.inj (Sum.inr.inj (e.injective (Fin.ext h)))).2
          · intro h
            exact congrArg (fun t : Fin 4 => (e (.inr (δ', t))).val) (show (⟨r, hr⟩ : Fin 4) = 2 from Fin.ext h)
        have htb1 : x.val.testBit (e (.inr (δ', 1))).val = ((bitDecompEquiv e x).2 δ').val.testBit 1 :=
          bitDecompEquiv_testBit_diamond e x δ' 1
        have htb2 : x.val.testBit (e (.inr (δ', 2))).val = ((bitDecompEquiv e x).2 δ').val.testBit 2 :=
          bitDecompEquiv_testBit_diamond e x δ' 2
        have h1v : (1 : Fin 4).val = 1 := rfl
        have h2v : (2 : Fin 4).val = 2 := rfl
        by_cases hr1 : r = 1
        · rw [ite_eq_left (heq1.mpr hr1), h1v, ite_eq_left hr1, htb2, h2v]
        · rw [ite_eq_right (fun h => hr1 (heq1.mp h)), h1v, ite_eq_right hr1]
          by_cases hr2 : r = 2
          · rw [ite_eq_left (heq2.mpr hr2), h2v, ite_eq_left hr2, htb1]
          · rw [ite_eq_right (fun h => hr2 (heq2.mp h)), h2v, ite_eq_right hr2,
                ← bitDecompEquiv_testBit_diamond e x δ' ⟨r, hr⟩]
      · simp only [Function.update_of_ne hδ]
        have hne1 : (e (.inr (δ', ⟨r, hr⟩))).val ≠ (e (.inr (δ, 1))).val := fun h => hδ (by
          exact (Prod.mk.inj (Sum.inr.inj (e.injective (Fin.ext h)))).1)
        have hne2 : (e (.inr (δ', ⟨r, hr⟩))).val ≠ (e (.inr (δ, 2))).val := fun h => hδ (by
          exact (Prod.mk.inj (Sum.inr.inj (e.injective (Fin.ext h)))).1)
        rw [ite_eq_right hne1, ite_eq_right hne2, ← bitDecompEquiv_testBit_diamond e x δ' ⟨r, hr⟩]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ((bitDecompEquiv e _).2 δ').isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (Function.update (bitDecompEquiv e x).2 δ
            (bitSwap 4 1 2 ((bitDecompEquiv e x).2 δ)) δ').isLt
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]

set_option backward.isDefEq.respectTransparency false in
/-- Exact range characterization of `cellNetIso e`:
    a vector `w : Fin (2 ^ n) → ℂ` lies in the range of `cellNetIso e` iff it is invariant under
    every diagonal swap `swapOp n (e (.inr (δ, 1))) (e (.inr (δ, 2)))`! -/
theorem cellNetIso_range {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    (w : Fin (2 ^ n) → ℂ) :
    (∀ δ : Fin M, swapOp n (e (.inr (δ, 1))) (e (.inr (δ, 2))) *ᵥ w = w) ↔
    ∃ u : ActIdx p M → ℂ, cellNetIso e *ᵥ u = w := by
  have hswap_mulVec : ∀ (δ : Fin M) (x : Fin (2 ^ n)),
      (swapOp n (e (.inr (δ, 1))) (e (.inr (δ, 2))) *ᵥ w) x =
      w (bitSwap n (e (.inr (δ, 1))) (e (.inr (δ, 2))) x) := fun δ x => by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (bitSwap n (e (.inr (δ, 1))) (e (.inr (δ, 2))) x)]
    · simp [swapOp, bitSwap_bitSwap]
    · intro y _ hne
      have hne' : x ≠ bitSwap n (e (.inr (δ, 1))) (e (.inr (δ, 2))) y := fun h => hne (by rw [h, bitSwap_bitSwap])
      simp [swapOp, hne']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hcell_swap : ∀ (a : Fin (2 ^ 4)) (c : CellIdx),
      cellEmb (bitSwap 4 1 2 a) c = cellEmb a c := by
    intro a c
    have hmul : swapOp 4 1 2 * cellEmb = cellEmb := by
      have hp : (cellEmb * cellEmbᴴ) * cellEmb = cellEmb := by
        rw [Matrix.mul_assoc, cellEmb_isometry, Matrix.mul_one]
      have hsw_proj : swapOp 4 1 2 * (cellEmb * cellEmbᴴ) = cellEmb * cellEmbᴴ := by
        have h12 : tripletProj 4 ⟨1, by omega⟩ ⟨2, by omega⟩ = tripletProj 4 1 2 := rfl
        rw [cellEmb_proj, h12, tripletProj, Matrix.mul_smul, mul_add, Matrix.mul_one,
          ActiveSector.swapOp_mul_self, add_comm]
      calc swapOp 4 1 2 * cellEmb = swapOp 4 1 2 * ((cellEmb * cellEmbᴴ) * cellEmb) := by rw [hp]
        _ = (swapOp 4 1 2 * (cellEmb * cellEmbᴴ)) * cellEmb := by rw [← Matrix.mul_assoc]
        _ = (cellEmb * cellEmbᴴ) * cellEmb := by rw [hsw_proj]
        _ = cellEmb := hp
    have h1 := congrFun (congrFun hmul a) c
    rw [Matrix.mul_apply, Finset.sum_eq_single (bitSwap 4 1 2 a)] at h1
    · simpa [swapOp, bitSwap_bitSwap] using h1
    · intro y _ hne
      have hne' : a ≠ bitSwap 4 1 2 y := fun h => hne (by rw [h, bitSwap_bitSwap])
      simp [swapOp, hne']
    · intro h; exact (h (Finset.mem_univ _)).elim
  constructor
  · intro hact
    refine ⟨(cellNetIso e)ᴴ *ᵥ w, ?_⟩
    rw [Matrix.mulVec_mulVec]
    ext x
    rw [Matrix.mulVec, dotProduct]
    have hproj_eq : ∀ x' : Fin (2 ^ n),
        (cellNetIso e * (cellNetIso e)ᴴ) x x' =
        (if (bitDecompEquiv e x).1 = (bitDecompEquiv e x').1 then (1 : ℂ) else 0) *
        ∏ δ : Fin M, ((2 : ℂ)⁻¹ *
          ((if (bitDecompEquiv e x).2 δ = (bitDecompEquiv e x').2 δ then (1 : ℂ) else 0) +
           (if (bitDecompEquiv e x).2 δ = bitSwap 4 1 2 ((bitDecompEquiv e x').2 δ) then (1 : ℂ) else 0))) := by
      intro x'
      rw [cellNetIso_proj_apply]
      congr 1
      refine Finset.prod_congr rfl fun δ _ => ?_
      rw [cellEmb_proj, tripletProj, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, swapOp, Matrix.of_apply,
        smul_eq_mul]
      rfl
    simp_rw [hproj_eq]
    rw [Fintype.sum_equiv (bitDecompEquiv e)
      (fun x' => ((if (bitDecompEquiv e x).1 = (bitDecompEquiv e x').1 then (1 : ℂ) else 0) *
        ∏ δ : Fin M, ((2 : ℂ)⁻¹ *
          ((if (bitDecompEquiv e x).2 δ = (bitDecompEquiv e x').2 δ then (1 : ℂ) else 0) +
           (if (bitDecompEquiv e x).2 δ = bitSwap 4 1 2 ((bitDecompEquiv e x').2 δ) then (1 : ℂ) else 0)))) * w x')
      (fun y : PartIdx p M =>
        ((if (bitDecompEquiv e x).1 = y.1 then (1 : ℂ) else 0) *
        ∏ δ : Fin M, ((2 : ℂ)⁻¹ *
          ((if (bitDecompEquiv e x).2 δ = y.2 δ then (1 : ℂ) else 0) +
           (if (bitDecompEquiv e x).2 δ = bitSwap 4 1 2 (y.2 δ) then (1 : ℂ) else 0)))) * w ((bitDecompEquiv e).symm y))
      (fun x' => by simp)]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (bitDecompEquiv e x).1]
    · simp only [↓reduceIte, one_mul]
      have hexp : ∀ (y₂ : Fin M → Fin (2 ^ 4)),
          (∏ δ : Fin M, ((2 : ℂ)⁻¹ *
            ((if (bitDecompEquiv e x).2 δ = y₂ δ then (1 : ℂ) else 0) +
             (if (bitDecompEquiv e x).2 δ = bitSwap 4 1 2 (y₂ δ) then (1 : ℂ) else 0)))) =
          ((2 : ℂ)⁻¹ ^ M) * ∑ σ : Fin M → Bool,
            if y₂ = (fun δ => if σ δ then bitSwap 4 1 2 ((bitDecompEquiv e x).2 δ) else (bitDecompEquiv e x).2 δ)
            then (1 : ℂ) else 0 := fun y₂ => by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        have hstep : ∀ δ : Fin M,
            ((if (bitDecompEquiv e x).2 δ = y₂ δ then (1 : ℂ) else 0) +
             (if (bitDecompEquiv e x).2 δ = bitSwap 4 1 2 (y₂ δ) then (1 : ℂ) else 0)) =
            ∑ b : Bool, if y₂ δ = (if b then bitSwap 4 1 2 ((bitDecompEquiv e x).2 δ) else (bitDecompEquiv e x).2 δ)
              then (1 : ℂ) else 0 := fun δ => by
          rw [Fintype.sum_bool, add_comm]
          have h1 : (bitDecompEquiv e x).2 δ = y₂ δ ↔ y₂ δ = (bitDecompEquiv e x).2 δ := eq_comm
          have h2 : (bitDecompEquiv e x).2 δ = bitSwap 4 1 2 (y₂ δ) ↔
              y₂ δ = bitSwap 4 1 2 ((bitDecompEquiv e x).2 δ) :=
            ⟨fun h => by rw [h, bitSwap_bitSwap], fun h => by rw [h, bitSwap_bitSwap]⟩
          simp [h1, h2]
        simp_rw [hstep]
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hy : y₂ = fun δ => if σ δ then bitSwap 4 1 2 ((bitDecompEquiv e x).2 δ) else (bitDecompEquiv e x).2 δ
        · subst hy; simp
        · rw [ite_eq_right hy]
          obtain ⟨δ, hδ⟩ : ∃ δ, y₂ δ ≠ (if σ δ then bitSwap 4 1 2 ((bitDecompEquiv e x).2 δ) else (bitDecompEquiv e x).2 δ) := by
            by_contra hall; push Not at hall; exact hy (funext hall)
          exact Finset.prod_eq_zero (Finset.mem_univ δ) (by simp [hδ])
      simp_rw [hexp, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ σ : Fin M → Bool,
          (∑ y₂ : Fin M → Fin (2 ^ 4),
            (if y₂ = (fun δ => if σ δ then bitSwap 4 1 2 ((bitDecompEquiv e x).2 δ) else (bitDecompEquiv e x).2 δ)
             then (1 : ℂ) else 0) * w ((bitDecompEquiv e).symm ((bitDecompEquiv e x).1, y₂))) = w x := fun σ => by
        rw [Finset.sum_eq_single (fun δ => if σ δ then bitSwap 4 1 2 ((bitDecompEquiv e x).2 δ) else (bitDecompEquiv e x).2 δ)]
        · simp only [↓reduceIte, one_mul]
          have hinv_set : ∀ (S : Finset (Fin M)),
              w ((bitDecompEquiv e).symm ((bitDecompEquiv e x).1,
                fun δ => if δ ∈ S then bitSwap 4 1 2 ((bitDecompEquiv e x).2 δ) else (bitDecompEquiv e x).2 δ)) =
              w x := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | insert δ₀ T hδ₀ ih =>
              set xT := (bitDecompEquiv e).symm ((bitDecompEquiv e x).1,
                fun δ => if δ ∈ T then bitSwap 4 1 2 ((bitDecompEquiv e x).2 δ) else (bitDecompEquiv e x).2 δ)
              have hsw_eq : bitSwap n (e (.inr (δ₀, 1))) (e (.inr (δ₀, 2))) xT =
                  (bitDecompEquiv e).symm ((bitDecompEquiv e x).1,
                    fun δ => if δ ∈ insert δ₀ T then bitSwap 4 1 2 ((bitDecompEquiv e x).2 δ) else (bitDecompEquiv e x).2 δ) := by
                apply (bitDecompEquiv e).injective
                rw [bitDecompEquiv_bitSwap_diag, (bitDecompEquiv e).apply_symm_apply]
                simp only [(bitDecompEquiv e).apply_symm_apply]
                apply Prod.ext
                · rfl
                · funext δ
                  by_cases hδ : δ = δ₀
                  · subst hδ; simp [hδ₀]
                  · simp [hδ]
              rw [← hsw_eq, ← hswap_mulVec δ₀ xT, hact δ₀, ih]
          have hS := hinv_set (Finset.univ.filter fun δ => σ δ = true)
          simpa using hS
        · intro y₂ _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [← mul_assoc, ← mul_pow]; norm_num
    · intro y₁ _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rintro ⟨u, rfl⟩ δ
    ext x
    rw [hswap_mulVec δ x, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hent : cellNetIso e (bitSwap n (e (.inr (δ, 1))) (e (.inr (δ, 2))) x) v = cellNetIso e x v := by
      unfold cellNetIso
      rw [Matrix.of_apply, Matrix.of_apply, bitDecompEquiv_bitSwap_diag]
      congr 1
      refine Finset.prod_congr rfl fun δ' _ => ?_
      by_cases hδ : δ' = δ
      · subst hδ; simp [hcell_swap]
      · simp [Function.update_of_ne hδ]
    rw [hent]

set_option backward.isDefEq.respectTransparency false in
/-- Factor a matrix `A` on `Fin (2 ^ n)` whose entries match `(B_c ⊗ₖ piKron B_d)` under `bitDecompEquiv e`,
    and conjugate it cleanly by `cellNetIso e`! -/
lemma cellNetIso_conj_of_factor {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (Bc : Matrix (Fin p → Fin 2) (Fin p → Fin 2) ℂ)
    (Bd : Fin M → Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℂ)
    (hA : ∀ x₁ x₂, A x₁ x₂ =
      Bc (bitDecompEquiv e x₁).1 (bitDecompEquiv e x₂).1 *
      ∏ δ : Fin M, Bd δ ((bitDecompEquiv e x₁).2 δ) ((bitDecompEquiv e x₂).2 δ)) :
    (cellNetIso e)ᴴ * A * cellNetIso e =
      Bc ⊗ₖ Matrix.of (fun (c₁ c₂ : Fin M → CellIdx) =>
        ∏ δ : Fin M, (cellEmbᴴ * Bd δ * cellEmb) (c₁ δ) (c₂ δ)) := by
  ext ⟨v₁, c₁⟩ ⟨v₂, c₂⟩
  rw [Matrix.mul_apply]
  have hinner : ∀ x₂ : Fin (2 ^ n),
      ((cellNetIso e)ᴴ * A) (v₁, c₁) x₂ =
      Bc v₁ (bitDecompEquiv e x₂).1 *
      ∏ δ : Fin M, (cellEmbᴴ * Bd δ) (c₁ δ) ((bitDecompEquiv e x₂).2 δ) := fun x₂ => by
    rw [Matrix.mul_apply]
    rw [Fintype.sum_equiv (bitDecompEquiv e)
      (fun x₁ => (cellNetIso e)ᴴ (v₁, c₁) x₁ * A x₁ x₂)
      (fun y : PartIdx p M =>
        ((if y.1 = v₁ then (1 : ℂ) else 0) * ∏ δ : Fin M, cellEmbᴴ (c₁ δ) (y.2 δ)) *
        (Bc y.1 (bitDecompEquiv e x₂).1 * ∏ δ : Fin M, Bd δ (y.2 δ) ((bitDecompEquiv e x₂).2 δ)))
      (fun x₁ => by
        rw [hA x₁ x₂]
        simp only [conjTranspose_apply, cellNetIso, Matrix.of_apply, star_mul', star_ite_one_zero, star_prod])]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single v₁]
    · simp only [↓reduceIte, one_mul]
      have hrew : ∀ y₂ : Fin M → Fin (2 ^ 4),
          (∏ δ : Fin M, cellEmbᴴ (c₁ δ) (y₂ δ)) *
            (Bc v₁ (bitDecompEquiv e x₂).1 * ∏ δ : Fin M, Bd δ (y₂ δ) ((bitDecompEquiv e x₂).2 δ)) =
          Bc v₁ (bitDecompEquiv e x₂).1 *
            ((∏ δ : Fin M, cellEmbᴴ (c₁ δ) (y₂ δ)) * ∏ δ : Fin M, Bd δ (y₂ δ) ((bitDecompEquiv e x₂).2 δ)) :=
        fun _ => by ring
      simp_rw [hrew, ← Finset.mul_sum]
      rw [pi_prod_mul]
    · intro y₁ _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hinner]
  rw [Fintype.sum_equiv (bitDecompEquiv e)
    (fun x₂ => (Bc v₁ (bitDecompEquiv e x₂).1 *
      ∏ δ : Fin M, (cellEmbᴴ * Bd δ) (c₁ δ) ((bitDecompEquiv e x₂).2 δ)) * cellNetIso e x₂ (v₂, c₂))
    (fun y : PartIdx p M =>
      (Bc v₁ y.1 * ∏ δ : Fin M, (cellEmbᴴ * Bd δ) (c₁ δ) (y.2 δ)) *
      ((if y.1 = v₂ then (1 : ℂ) else 0) * ∏ δ : Fin M, cellEmb (y.2 δ) (c₂ δ)))
    (fun x₂ => by simp only [cellNetIso, Matrix.of_apply])]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single v₂]
  · simp only [↓reduceIte, one_mul]
    have hrew : ∀ y₂ : Fin M → Fin (2 ^ 4),
        (Bc v₁ v₂ * ∏ δ : Fin M, (cellEmbᴴ * Bd δ) (c₁ δ) (y₂ δ)) *
          ∏ δ : Fin M, cellEmb (y₂ δ) (c₂ δ) =
        Bc v₁ v₂ *
          ((∏ δ : Fin M, (cellEmbᴴ * Bd δ) (c₁ δ) (y₂ δ)) * ∏ δ : Fin M, cellEmb (y₂ δ) (c₂ δ)) :=
      fun _ => by ring
    simp_rw [hrew, ← Finset.mul_sum]
    rw [pi_prod_mul]
    simp only [Matrix.kroneckerMap_apply, Matrix.of_apply]
  · intro y₁ _ hne; simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Single-center spin-1/2 operator `s_v^α` on `ActIdx p M`. -/
def actCenterSpinOp (p M : ℕ) (v : Fin p) (α : Fin 3) : Matrix (ActIdx p M) (ActIdx p M) ℂ :=
  piOpAt (κ := fun _ : Fin p => Fin 2) v (spinHalfComp α) ⊗ₖ (1 : Matrix (Fin M → CellIdx) (Fin M → CellIdx) ℂ)

/-- Single-diamond cell operator `A` at diamond `δ` on `ActIdx p M`. -/
def actCellOp (p M : ℕ) (δ : Fin M) (A : Matrix CellIdx CellIdx ℂ) : Matrix (ActIdx p M) (ActIdx p M) ℂ :=
  (1 : Matrix (Fin p → Fin 2) (Fin p → Fin 2) ℂ) ⊗ₖ piOpAt (κ := fun _ : Fin M => CellIdx) δ A

/-- Single-site spin-1/2 operator on `ActIdx p M` for a non-diagonal physical site `e s`:
    center `v` → `actCenterSpinOp v α`, left tip `C_δ` → `actCellOp δ (leftTipOp α)`,
    right tip `D_δ` → `actCellOp δ (rightTipOp α)` (and `0` on unused diagonal slots). -/
def actSiteSpinOp {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    (k : Fin n) (α : Fin 3) : Matrix (ActIdx p M) (ActIdx p M) ℂ :=
  match e.symm k with
  | .inl v => actCenterSpinOp p M v α
  | .inr (δ, ⟨0, _⟩) => actCellOp p M δ (leftTipOp α)
  | .inr (δ, ⟨3, _⟩) => actCellOp p M δ (rightTipOp α)
  | .inr _ => 0

/-- Helper: `piOpAt` entry form matches a product of `1`s and one single-coordinate matrix. -/
private lemma piOpAt_eq_prod {m : ℕ} {κ : Type*} [DecidableEq κ]
    (i : Fin m) (A : Matrix κ κ ℂ) (r c : Fin m → κ) :
    piOpAt (κ := fun _ : Fin m => κ) i A r c =
      ∏ j : Fin m, (if j = i then A else (1 : Matrix κ κ ℂ)) (r j) (c j) := by
  unfold piOpAt
  simp only [Matrix.of_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  by_cases h : ∀ j, j ≠ i → r j = c j
  · rw [ite_eq_left h]
    have h1 : ∏ j ∈ Finset.univ.erase i, (if j = i then A else (1 : Matrix κ κ ℂ)) (r j) (c j) = 1 :=
      Finset.prod_eq_one fun j hj => by
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [ite_eq_right hne, h j hne, Matrix.one_apply_eq]
    rw [h1, mul_one]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨j, hne, hrc⟩ := h
    have h0 : ∏ j' ∈ Finset.univ.erase i, (if j' = i then A else (1 : Matrix κ κ ℂ)) (r j') (c j') = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩) (by simp [hne, hrc])
    rw [h0, mul_zero]

/-- Exact conjugation of `((1/2) • pauliComp n (e (.inl v)) α)` by `cellNetIso e`. -/
lemma cellNetIso_conj_centerSpin {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    (v : Fin p) (α : Fin 3) :
    (cellNetIso e)ᴴ * (((2 : ℂ)⁻¹) • pauliComp n (e (.inl v)) α) * cellNetIso e =
      actCenterSpinOp p M v α := by
  have hfac : ∀ x₁ x₂ : Fin (2 ^ n),
      (((2 : ℂ)⁻¹) • pauliComp n (e (.inl v)) α) x₁ x₂ =
      piOpAt (κ := fun _ : Fin p => Fin 2) v (spinHalfComp α)
        (bitDecompEquiv e x₁).1 (bitDecompEquiv e x₂).1 *
      ∏ δ : Fin M, (1 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℂ)
        ((bitDecompEquiv e x₁).2 δ) ((bitDecompEquiv e x₂).2 δ) := by
    intro x₁ x₂
    have hprod1 : (∏ δ : Fin M, (1 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℂ)
        ((bitDecompEquiv e x₁).2 δ) ((bitDecompEquiv e x₂).2 δ)) =
        if (bitDecompEquiv e x₁).2 = (bitDecompEquiv e x₂).2 then 1 else 0 := by
      by_cases h : (bitDecompEquiv e x₁).2 = (bitDecompEquiv e x₂).2
      · rw [h]; simp
      · rw [ite_eq_right h]
        obtain ⟨δ, hδ⟩ : ∃ δ, (bitDecompEquiv e x₁).2 δ ≠ (bitDecompEquiv e x₂).2 δ := by
          by_contra hall; push Not at hall; exact h (funext hall)
        exact Finset.prod_eq_zero (Finset.mem_univ δ) (by simp [hδ])
    rw [hprod1]
    have hpi : piOpAt (κ := fun _ : Fin p => Fin 2) v (spinHalfComp α)
        (bitDecompEquiv e x₁).1 (bitDecompEquiv e x₂).1 =
        (if ∀ w, w ≠ v → (bitDecompEquiv e x₁).1 w = (bitDecompEquiv e x₂).1 w then (1 : ℂ) else 0) *
        spinHalfComp α ((bitDecompEquiv e x₁).1 v) ((bitDecompEquiv e x₂).1 v) := by
      unfold piOpAt
      simp only [Matrix.of_apply]
      by_cases h : ∀ w, w ≠ v → (bitDecompEquiv e x₁).1 w = (bitDecompEquiv e x₂).1 w
      · rw [ite_eq_left h, ite_eq_left h, one_mul]
      · rw [ite_eq_right h, ite_eq_right h, zero_mul]
    rw [hpi]
    have heq_other : (x₁ = x₂) ↔
        ((bitDecompEquiv e x₁).1 v = (bitDecompEquiv e x₂).1 v ∧
         (∀ w, w ≠ v → (bitDecompEquiv e x₁).1 w = (bitDecompEquiv e x₂).1 w) ∧
         (bitDecompEquiv e x₁).2 = (bitDecompEquiv e x₂).2) := by
      rw [← (bitDecompEquiv e).injective.eq_iff, Prod.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨congrFun h1 v, fun w _ => congrFun h1 w, h2⟩
      · rintro ⟨hv, hw, h2⟩; exact ⟨funext fun w => if h : w = v then h ▸ hv else hw w h, h2⟩
    have hfl_other : (x₁ = bitFlip n (e (.inl v)) x₂) ↔
        ((bitDecompEquiv e x₁).1 v = bitFlip 1 0 ((bitDecompEquiv e x₂).1 v) ∧
         (∀ w, w ≠ v → (bitDecompEquiv e x₁).1 w = (bitDecompEquiv e x₂).1 w) ∧
         (bitDecompEquiv e x₁).2 = (bitDecompEquiv e x₂).2) := by
      rw [← (bitDecompEquiv e).injective.eq_iff, bitDecompEquiv_bitFlip_center, Prod.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by simpa using congrFun h1 v, fun w hw => by simpa [Function.update_of_ne hw] using congrFun h1 w, h2⟩
      · rintro ⟨hv, hw, h2⟩
        refine ⟨funext fun w => ?_, h2⟩
        by_cases h : w = v
        · subst h; simpa using hv
        · simpa [Function.update_of_ne h] using hw w h
    have htb := bitDecompEquiv_testBit_center e x₂ v
    by_cases hrest : (∀ w, w ≠ v → (bitDecompEquiv e x₁).1 w = (bitDecompEquiv e x₂).1 w) ∧
        (bitDecompEquiv e x₁).2 = (bitDecompEquiv e x₂).2
    · rcases hrest with ⟨hrest1, hrest2⟩
      have heq' : (x₁ = x₂) ↔ ((bitDecompEquiv e x₁).1 v = (bitDecompEquiv e x₂).1 v) := by
        rw [heq_other]; exact ⟨fun h => h.1, fun h => ⟨h, hrest1, hrest2⟩⟩
      have hfl' : (x₁ = bitFlip n (e (.inl v)) x₂) ↔ ((bitDecompEquiv e x₁).1 v = bitFlip 1 0 ((bitDecompEquiv e x₂).1 v)) := by
        rw [hfl_other]; exact ⟨fun h => h.1, fun h => ⟨h, hrest1, hrest2⟩⟩
      rw [ite_eq_left hrest1, ite_eq_left hrest2, one_mul, mul_one, Matrix.smul_apply, smul_eq_mul]
      generalize (bitDecompEquiv e x₁).1 v = b₁ at heq' hfl' ⊢
      generalize (bitDecompEquiv e x₂).1 v = b₂ at heq' hfl' htb ⊢
      have hbf0 : bitFlip 1 0 (⟨0, by omega⟩ : Fin 2) = ⟨1, by omega⟩ := by decide
      have hbf1 : bitFlip 1 0 (⟨1, by omega⟩ : Fin 2) = ⟨0, by omega⟩ := by decide
      fin_cases b₁ <;> fin_cases b₂ <;> fin_cases α <;>
        (dsimp only at heq' hfl' htb ⊢
         simp only [pauliComp, σX, σY, σZ, Matrix.of_apply, spinHalfComp, spinHalfX, spinHalfY, spinHalfZ,
           heq', hfl', htb, hbf0, hbf1]
         norm_num [show (1 / 2 : ℂ) * Complex.I = Complex.I * (1 / 2) from mul_comm _ _])
    · have hneq : x₁ ≠ x₂ := fun h => hrest ⟨(heq_other.mp h).2.1, (heq_other.mp h).2.2⟩
      have hnfl : x₁ ≠ bitFlip n (e (.inl v)) x₂ := fun h => hrest ⟨(hfl_other.mp h).2.1, (hfl_other.mp h).2.2⟩
      have hrhs0 : ((if ∀ w, w ≠ v → (bitDecompEquiv e x₁).1 w = (bitDecompEquiv e x₂).1 w then (1 : ℂ) else 0) *
          spinHalfComp α ((bitDecompEquiv e x₁).1 v) ((bitDecompEquiv e x₂).1 v)) *
          (if (bitDecompEquiv e x₁).2 = (bitDecompEquiv e x₂).2 then (1 : ℂ) else 0) = 0 := by
        by_cases h1 : ∀ w, w ≠ v → (bitDecompEquiv e x₁).1 w = (bitDecompEquiv e x₂).1 w
        · have h2 : (bitDecompEquiv e x₁).2 ≠ (bitDecompEquiv e x₂).2 := fun h2 => hrest ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
      rw [hrhs0]
      fin_cases α <;> simp [pauliComp, σX, σY, σZ, hneq, hnfl]
  rw [cellNetIso_conj_of_factor e _ _ _ hfac]
  unfold actCenterSpinOp
  congr 1
  ext c₁ c₂
  simp only [Matrix.of_apply, Matrix.mul_one, cellEmb_isometry, Matrix.one_apply]
  by_cases hc : c₁ = c₂
  · subst hc; simp
  · rw [ite_eq_right hc]
    obtain ⟨δ, hδ⟩ : ∃ δ, c₁ δ ≠ c₂ δ := by by_contra hall; push Not at hall; exact hc (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ δ) (by simp [hδ])

/-- Exact conjugation of any diamond-local 4-qubit operator embedded at diamond `δ` by `cellNetIso e`. -/
lemma cellNetIso_conj_diamondLocal {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    (δ : Fin M) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (B : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℂ)
    (hA : ∀ x₁ x₂, A x₁ x₂ =
      (if (bitDecompEquiv e x₁).1 = (bitDecompEquiv e x₂).1 then (1 : ℂ) else 0) *
      (if ∀ δ' ≠ δ, (bitDecompEquiv e x₁).2 δ' = (bitDecompEquiv e x₂).2 δ' then (1 : ℂ) else 0) *
      B ((bitDecompEquiv e x₁).2 δ) ((bitDecompEquiv e x₂).2 δ)) :
    (cellNetIso e)ᴴ * A * cellNetIso e = actCellOp p M δ (cellEmbᴴ * B * cellEmb) := by
  have hfac : ∀ x₁ x₂, A x₁ x₂ =
      (1 : Matrix (Fin p → Fin 2) (Fin p → Fin 2) ℂ) (bitDecompEquiv e x₁).1 (bitDecompEquiv e x₂).1 *
      ∏ δ' : Fin M, (if δ' = δ then B else (1 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℂ))
        ((bitDecompEquiv e x₁).2 δ') ((bitDecompEquiv e x₂).2 δ') := fun x₁ x₂ => by
    rw [hA x₁ x₂, Matrix.one_apply, mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ δ)]
    simp only [↓reduceIte]
    rw [mul_comm]
    congr 1
    by_cases hall : ∀ δ' ≠ δ, (bitDecompEquiv e x₁).2 δ' = (bitDecompEquiv e x₂).2 δ'
    · rw [ite_eq_left hall]
      refine (Finset.prod_eq_one fun δ' hδ' => ?_).symm
      have hne : δ' ≠ δ := (Finset.mem_erase.mp hδ').1
      rw [ite_eq_right hne, hall δ' hne, Matrix.one_apply_eq]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨δ', hne, hne2⟩ := hall
      exact (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ δ'⟩) (by simp [hne, hne2])).symm
  rw [cellNetIso_conj_of_factor e A _ _ hfac]
  unfold actCellOp
  congr 1
  ext c₁ c₂
  rw [piOpAt_eq_prod]
  simp only [Matrix.of_apply]
  refine Finset.prod_congr rfl fun δ' _ => ?_
  split_ifs with hδ
  · rfl
  · rw [Matrix.mul_one, cellEmb_isometry]

/-- Exact factorization of `pauliComp n (e (.inr (δ, s))) α` as a diamond-local 4-qubit `pauliComp 4 s α`. -/
lemma pauliComp_diamond_local {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    (δ : Fin M) (s : Fin 4) (α : Fin 3) (x₁ x₂ : Fin (2 ^ n)) :
    pauliComp n (e (.inr (δ, s))) α x₁ x₂ =
      (if (bitDecompEquiv e x₁).1 = (bitDecompEquiv e x₂).1 then (1 : ℂ) else 0) *
      (if ∀ δ' ≠ δ, (bitDecompEquiv e x₁).2 δ' = (bitDecompEquiv e x₂).2 δ' then (1 : ℂ) else 0) *
      pauliComp 4 s α ((bitDecompEquiv e x₁).2 δ) ((bitDecompEquiv e x₂).2 δ) := by
  have heq : (x₁ = x₂) ↔
      ((bitDecompEquiv e x₁).1 = (bitDecompEquiv e x₂).1 ∧
       (∀ δ' ≠ δ, (bitDecompEquiv e x₁).2 δ' = (bitDecompEquiv e x₂).2 δ') ∧
       (bitDecompEquiv e x₁).2 δ = (bitDecompEquiv e x₂).2 δ) := by
    rw [← (bitDecompEquiv e).injective.eq_iff, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun δ' _ => congrFun h2 δ', congrFun h2 δ⟩
    · rintro ⟨h1, h2, hδ⟩; exact ⟨h1, funext fun δ' => if h : δ' = δ then h ▸ hδ else h2 δ' h⟩
  have hfl : (x₁ = bitFlip n (e (.inr (δ, s))) x₂) ↔
      ((bitDecompEquiv e x₁).1 = (bitDecompEquiv e x₂).1 ∧
       (∀ δ' ≠ δ, (bitDecompEquiv e x₁).2 δ' = (bitDecompEquiv e x₂).2 δ') ∧
       (bitDecompEquiv e x₁).2 δ = bitFlip 4 s ((bitDecompEquiv e x₂).2 δ)) := by
    rw [← (bitDecompEquiv e).injective.eq_iff, bitDecompEquiv_bitFlip_diamond, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun δ' hne => by simpa [Function.update_of_ne hne] using congrFun h2 δ',
        by simpa using congrFun h2 δ⟩
    · rintro ⟨h1, h2, hδ⟩
      refine ⟨h1, funext fun δ' => ?_⟩
      by_cases h : δ' = δ
      · subst h; simpa using hδ
      · simpa [Function.update_of_ne h] using h2 δ' h
  have htb := bitDecompEquiv_testBit_diamond e x₂ δ s
  by_cases hrest : (bitDecompEquiv e x₁).1 = (bitDecompEquiv e x₂).1 ∧
      (∀ δ' ≠ δ, (bitDecompEquiv e x₁).2 δ' = (bitDecompEquiv e x₂).2 δ')
  · rcases hrest with ⟨h1, h2⟩
    have heq' : (x₁ = x₂) ↔ ((bitDecompEquiv e x₁).2 δ = (bitDecompEquiv e x₂).2 δ) := by
      rw [heq]; exact ⟨fun h => h.2.2, fun h => ⟨h1, h2, h⟩⟩
    have hfl' : (x₁ = bitFlip n (e (.inr (δ, s))) x₂) ↔
        ((bitDecompEquiv e x₁).2 δ = bitFlip 4 s ((bitDecompEquiv e x₂).2 δ)) := by
      rw [hfl]; exact ⟨fun h => h.2.2, fun h => ⟨h1, h2, h⟩⟩
    rw [ite_eq_left h1, ite_eq_left h2, one_mul, one_mul]
    fin_cases α <;> simp only [pauliComp, σX, σY, σZ, Matrix.of_apply, heq', hfl', htb]
  · have hneq : x₁ ≠ x₂ := fun h => hrest ⟨(heq.mp h).1, (heq.mp h).2.1⟩
    have hnfl : x₁ ≠ bitFlip n (e (.inr (δ, s))) x₂ := fun h => hrest ⟨(hfl.mp h).1, (hfl.mp h).2.1⟩
    have hrhs0 : ((if (bitDecompEquiv e x₁).1 = (bitDecompEquiv e x₂).1 then (1 : ℂ) else 0) *
        (if ∀ δ' ≠ δ, (bitDecompEquiv e x₁).2 δ' = (bitDecompEquiv e x₂).2 δ' then (1 : ℂ) else 0)) *
        pauliComp 4 s α ((bitDecompEquiv e x₁).2 δ) ((bitDecompEquiv e x₂).2 δ) = 0 := by
      by_cases h1 : (bitDecompEquiv e x₁).1 = (bitDecompEquiv e x₂).1
      · have h2 : ¬ ∀ δ' ≠ δ, (bitDecompEquiv e x₁).2 δ' = (bitDecompEquiv e x₂).2 δ' := fun h2 => hrest ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
    rw [hrhs0]
    fin_cases α <;> simp [pauliComp, σX, σY, σZ, hneq, hnfl]

/-- Exact conjugation of `((1/2) • pauliComp n k α)` for ANY non-diagonal site `k` (`e.symm k` is a
    center or a diamond tip `C`/`D`) by `cellNetIso e`. -/
lemma cellNetIso_conj_nonDiagSpin {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    (k : Fin n) (hnd : ∀ δ : Fin M, k ≠ e (.inr (δ, 1)) ∧ k ≠ e (.inr (δ, 2))) (α : Fin 3) :
    (cellNetIso e)ᴴ * (((2 : ℂ)⁻¹) • pauliComp n k α) * cellNetIso e =
      actSiteSpinOp e k α := by
  unfold actSiteSpinOp
  cases hs : e.symm k with
  | inl v =>
    have hk : k = e (.inl v) := by rw [← hs, e.apply_symm_apply]
    rw [hk]; exact cellNetIso_conj_centerSpin e v α
  | inr q =>
    rcases q with ⟨δ, s⟩
    have hk : k = e (.inr (δ, s)) := by rw [← hs, e.apply_symm_apply]
    have hs1 : s ≠ 1 := fun h => (hnd δ).1 (hk.trans (by rw [h]))
    have hs2 : s ≠ 2 := fun h => (hnd δ).2 (hk.trans (by rw [h]))
    fin_cases s
    · have h0 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
      rw [hk, h0, cellNetIso_conj_diamondLocal e δ _ (((2 : ℂ)⁻¹) • pauliComp 4 0 α) (fun x₁ x₂ => by
        simp only [Matrix.smul_apply, smul_eq_mul, pauliComp_diamond_local]; ring)]
      exact congrArg (actCellOp p M δ) (cellEmb_conj_leftTip α)
    · exact (hs1 rfl).elim
    · exact (hs2 rfl).elim
    · have h3 : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
      rw [hk, h3, cellNetIso_conj_diamondLocal e δ _ (((2 : ℂ)⁻¹) • pauliComp 4 3 α) (fun x₁ x₂ => by
        simp only [Matrix.smul_apply, smul_eq_mul, pauliComp_diamond_local]; ring)]
      exact congrArg (actCellOp p M δ) (cellEmb_conj_rightTip α)

/-- Exact commutation of `cellNetIso e * (cellNetIso e)ᴴ` with `pauliComp n k α` for any non-diagonal site `k`. -/
lemma cellNetIso_proj_comm_nonDiagSpin {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    (k : Fin n) (hnd : ∀ δ : Fin M, k ≠ e (.inr (δ, 1)) ∧ k ≠ e (.inr (δ, 2))) (α : Fin 3) :
    (cellNetIso e * (cellNetIso e)ᴴ) * (((2 : ℂ)⁻¹) • pauliComp n k α) =
    (((2 : ℂ)⁻¹) • pauliComp n k α) * (cellNetIso e * (cellNetIso e)ᴴ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hcomm_swap : ∀ δ : Fin M,
      swapOp n (e (.inr (δ, 1))) (e (.inr (δ, 2))) * pauliComp n k α =
      pauliComp n k α * swapOp n (e (.inr (δ, 1))) (e (.inr (δ, 2))) := fun δ => by
    have htp := tripletProj_comm_pauliComp n (hnd δ).1 (hnd δ).2 α
    unfold tripletProj at htp
    rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, Matrix.one_mul] at htp
    conv_rhs at htp => rw [mul_add, Matrix.mul_one]
    have h2 : (2 : ℂ)⁻¹ ≠ 0 := by norm_num
    have hadd := smul_right_injective (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) h2 htp
    exact add_left_cancel hadd
  have hpres : ∀ u : ActIdx p M → ℂ,
      ∃ u' : ActIdx p M → ℂ, cellNetIso e *ᵥ u' = pauliComp n k α *ᵥ (cellNetIso e *ᵥ u) := fun u => by
    rw [← cellNetIso_range e]
    intro δ
    rw [Matrix.mulVec_mulVec, hcomm_swap δ, ← Matrix.mulVec_mulVec]
    have hact : swapOp n (e (.inr (δ, 1))) (e (.inr (δ, 2))) *ᵥ (cellNetIso e *ᵥ u) = cellNetIso e *ᵥ u :=
      ((cellNetIso_range e _).mpr ⟨u, rfl⟩) δ
    rw [hact]
  have hP_herm : (cellNetIso e * (cellNetIso e)ᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  have hA_herm : (pauliComp n k α).IsHermitian := by
    fin_cases α
    · exact σX_isHermitian n k
    · exact σY_isHermitian n k
    · exact σZ_isHermitian n k
  have hPV : ∀ (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      (∀ u, ∃ u', cellNetIso e *ᵥ u' = B *ᵥ (cellNetIso e *ᵥ u)) →
      (cellNetIso e * (cellNetIso e)ᴴ) * B * (cellNetIso e * (cellNetIso e)ᴴ) =
      B * (cellNetIso e * (cellNetIso e)ᴴ) := by
    intro B hB
    ext x y
    have hcol : ∀ v : Fin (2 ^ n) → ℂ,
        ((cellNetIso e * (cellNetIso e)ᴴ) * B * (cellNetIso e * (cellNetIso e)ᴴ)) *ᵥ v =
        (B * (cellNetIso e * (cellNetIso e)ᴴ)) *ᵥ v := fun v => by
      obtain ⟨u', hu'⟩ := hB ((cellNetIso e)ᴴ *ᵥ v)
      simp only [← Matrix.mulVec_mulVec]
      rw [← hu', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, cellNetIso_isometry, Matrix.mul_one]
    have h1 := congrFun (hcol (Pi.single y 1)) x
    simpa [Matrix.mulVec_single] using h1
  have hR := hPV (pauliComp n k α) hpres
  have hL : (cellNetIso e * (cellNetIso e)ᴴ) * pauliComp n k α =
      (cellNetIso e * (cellNetIso e)ᴴ) * pauliComp n k α * (cellNetIso e * (cellNetIso e)ᴴ) := by
    have hct := congrArg Matrix.conjTranspose hR
    simp only [conjTranspose_mul, hP_herm.eq, hA_herm.eq] at hct
    rw [← Matrix.mul_assoc] at hct
    exact hct.symm
  exact hL.trans hR

/-- Exact conjugation of any connector bond `spinDot n i j` between non-diagonal sites `i, j`! -/
theorem cellNetIso_conj_connBond {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    {i j : Fin n}
    (hi : ∀ δ : Fin M, i ≠ e (.inr (δ, 1)) ∧ i ≠ e (.inr (δ, 2)))
    (hj : ∀ δ : Fin M, j ≠ e (.inr (δ, 1)) ∧ j ≠ e (.inr (δ, 2))) :
    (cellNetIso e)ᴴ * spinDot n i j * cellNetIso e =
      ∑ α : Fin 3, actSiteSpinOp e i α * actSiteSpinOp e j α := by
  have hsplit : spinDot n i j =
      ∑ α : Fin 3, (((2 : ℂ)⁻¹) • pauliComp n i α) * (((2 : ℂ)⁻¹) • pauliComp n j α) := by
    simp only [Fin.sum_univ_three, pauliComp, spinDot, heisenberg, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_add]
    have h4 : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by norm_num
    simp only [h4]
  rw [hsplit, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hcomm := cellNetIso_proj_comm_nonDiagSpin e i hi α
  have hmul : (cellNetIso e)ᴴ * ((((2 : ℂ)⁻¹) • pauliComp n i α) * (((2 : ℂ)⁻¹) • pauliComp n j α)) *
        cellNetIso e =
      ((cellNetIso e)ᴴ * (((2 : ℂ)⁻¹) • pauliComp n i α) * cellNetIso e) *
      ((cellNetIso e)ᴴ * (((2 : ℂ)⁻¹) • pauliComp n j α) * cellNetIso e) := by
    calc (cellNetIso e)ᴴ * ((((2 : ℂ)⁻¹) • pauliComp n i α) * (((2 : ℂ)⁻¹) • pauliComp n j α)) * cellNetIso e
        = (cellNetIso e)ᴴ * ((cellNetIso e * (cellNetIso e)ᴴ) * (((2 : ℂ)⁻¹) • pauliComp n i α)) *
            (((2 : ℂ)⁻¹) • pauliComp n j α) * cellNetIso e := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (cellNetIso e)ᴴ (cellNetIso e), cellNetIso_isometry, Matrix.one_mul]
      _ = (cellNetIso e)ᴴ * ((((2 : ℂ)⁻¹) • pauliComp n i α) * (cellNetIso e * (cellNetIso e)ᴴ)) *
            (((2 : ℂ)⁻¹) • pauliComp n j α) * cellNetIso e := by rw [hcomm]
      _ = ((cellNetIso e)ᴴ * (((2 : ℂ)⁻¹) • pauliComp n i α) * cellNetIso e) *
            ((cellNetIso e)ᴴ * (((2 : ℂ)⁻¹) • pauliComp n j α) * cellNetIso e) := by
            simp only [Matrix.mul_assoc]
  rw [hmul, cellNetIso_conj_nonDiagSpin e i hi α, cellNetIso_conj_nonDiagSpin e j hj α]

set_option backward.isDefEq.respectTransparency false in
/-- Exact conjugation of a single diamond's 5 intra-diamond bonds `(s_A·s_B + s_C·s_A + s_C·s_B + s_D·s_A + s_D·s_B)`
    by `cellNetIso e`: equals `(1/4) • 1 + actCellOp p M δ cellHam`! -/
theorem cellNetIso_conj_diamond {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    (δ : Fin M) :
    (cellNetIso e)ᴴ *
      (spinDot n (e (.inr (δ, 1))) (e (.inr (δ, 2))) +
       spinDot n (e (.inr (δ, 1))) (e (.inr (δ, 0))) +
       spinDot n (e (.inr (δ, 2))) (e (.inr (δ, 0))) +
       spinDot n (e (.inr (δ, 1))) (e (.inr (δ, 3))) +
       spinDot n (e (.inr (δ, 2))) (e (.inr (δ, 3)))) *
      cellNetIso e =
      ((4 : ℂ)⁻¹) • (1 : Matrix (ActIdx p M) (ActIdx p M) ℂ) + actCellOp p M δ cellHam := by
  have hdiag : (cellNetIso e)ᴴ * spinDot n (e (.inr (δ, 1))) (e (.inr (δ, 2))) * cellNetIso e =
      ((4 : ℂ)⁻¹) • (1 : Matrix (ActIdx p M) (ActIdx p M) ℂ) := by
    have hne : e (.inr (δ, 1)) ≠ e (.inr (δ, 2)) := fun h => by
      have := Prod.mk.inj (Sum.inr.inj (e.injective h)); exact absurd this.2 (by decide)
    rw [spinDot_eq_half_swap_sub_quarter n hne]
    have hsw : swapOp n (e (.inr (δ, 1))) (e (.inr (δ, 2))) * cellNetIso e = cellNetIso e := by
      ext x u
      have h1 := congrFun (((cellNetIso_range e (cellNetIso e *ᵥ Pi.single u 1)).mpr ⟨Pi.single u 1, rfl⟩) δ) x
      rw [Matrix.mulVec_mulVec] at h1
      simpa [Matrix.mulVec_single] using h1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.mul_assoc (cellNetIso e)ᴴ, hsw, cellNetIso_isometry]
    rw [← sub_smul]
    norm_num
  have hspin_loc : ∀ (s₁ s₂ : Fin 4) (x₁ x₂ : Fin (2 ^ n)),
      spinDot n (e (.inr (δ, s₁))) (e (.inr (δ, s₂))) x₁ x₂ =
      (if (bitDecompEquiv e x₁).1 = (bitDecompEquiv e x₂).1 then (1 : ℂ) else 0) *
      (if ∀ δ' ≠ δ, (bitDecompEquiv e x₁).2 δ' = (bitDecompEquiv e x₂).2 δ' then (1 : ℂ) else 0) *
      spinDot 4 s₁ s₂ ((bitDecompEquiv e x₁).2 δ) ((bitDecompEquiv e x₂).2 δ) := by
    intro s₁ s₂ x₁ x₂
    have hsp : ∀ {m : ℕ} (a b : Fin m),
        spinDot m a b = (4 : ℂ)⁻¹ • (pauliComp m a 0 * pauliComp m b 0 +
          pauliComp m a 1 * pauliComp m b 1 + pauliComp m a 2 * pauliComp m b 2) := fun a b => by
      simp [spinDot, heisenberg, pauliComp]
    have hmul_loc : ∀ (α : Fin 3),
        (pauliComp n (e (.inr (δ, s₁))) α * pauliComp n (e (.inr (δ, s₂))) α) x₁ x₂ =
        (if (bitDecompEquiv e x₁).1 = (bitDecompEquiv e x₂).1 then (1 : ℂ) else 0) *
        (if ∀ δ' ≠ δ, (bitDecompEquiv e x₁).2 δ' = (bitDecompEquiv e x₂).2 δ' then (1 : ℂ) else 0) *
        (pauliComp 4 s₁ α * pauliComp 4 s₂ α) ((bitDecompEquiv e x₁).2 δ) ((bitDecompEquiv e x₂).2 δ) := fun α => by
      rw [Matrix.mul_apply, Fintype.sum_equiv (bitDecompEquiv e)
        (fun x => pauliComp n (e (.inr (δ, s₁))) α x₁ x * pauliComp n (e (.inr (δ, s₂))) α x x₂)
        (fun y : PartIdx p M =>
          ((if (bitDecompEquiv e x₁).1 = y.1 then (1 : ℂ) else 0) *
           (if ∀ δ' ≠ δ, (bitDecompEquiv e x₁).2 δ' = y.2 δ' then (1 : ℂ) else 0) *
           pauliComp 4 s₁ α ((bitDecompEquiv e x₁).2 δ) (y.2 δ)) *
          ((if y.1 = (bitDecompEquiv e x₂).1 then (1 : ℂ) else 0) *
           (if ∀ δ' ≠ δ, y.2 δ' = (bitDecompEquiv e x₂).2 δ' then (1 : ℂ) else 0) *
           pauliComp 4 s₂ α (y.2 δ) ((bitDecompEquiv e x₂).2 δ)))
        (fun x => by rw [pauliComp_diamond_local, pauliComp_diamond_local])]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (bitDecompEquiv e x₁).1]
      · simp only [↓reduceIte, one_mul]
        let eδ : (Fin M → Fin (2 ^ 4)) ≃ Fin (2 ^ 4) × ({δ' : Fin M // δ' ≠ δ} → Fin (2 ^ 4)) :=
          { toFun := fun f => (f δ, fun r => f r.1)
            invFun := fun ⟨a, g⟩ δ' => if h : δ' = δ then a else g ⟨δ', h⟩
            left_inv := fun f => by funext δ'; dsimp only; split_ifs with h; exact h ▸ rfl; rfl
            right_inv := fun ⟨a, g⟩ => by apply Prod.ext; simp; funext ⟨δ', hne⟩; simp [hne] }
        rw [← eδ.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single (fun r : {δ' : Fin M // δ' ≠ δ} => (bitDecompEquiv e x₁).2 r.1)]
        · have hcond : ∀ a : Fin (2 ^ 4),
              (∀ δ' ≠ δ, (bitDecompEquiv e x₁).2 δ' = eδ.symm (a, fun r => (bitDecompEquiv e x₁).2 r.1) δ') :=
            fun a δ' hne => by simp [eδ, hne]
          have hcond2 : ∀ a : Fin (2 ^ 4),
              (∀ δ' ≠ δ, eδ.symm (a, fun r => (bitDecompEquiv e x₁).2 r.1) δ' = (bitDecompEquiv e x₂).2 δ') ↔
              (∀ δ' ≠ δ, (bitDecompEquiv e x₁).2 δ' = (bitDecompEquiv e x₂).2 δ') :=
            fun a => ⟨fun h δ' hne => by simpa [eδ, hne] using h δ' hne,
                      fun h δ' hne => by simpa [eδ, hne] using h δ' hne⟩
          have heval : ∀ a : Fin (2 ^ 4), eδ.symm (a, fun r => (bitDecompEquiv e x₁).2 r.1) δ = a :=
            fun a => by simp [eδ]
          have hpull : ∀ a : Fin (2 ^ 4),
              ((if ∀ δ' ≠ δ, (bitDecompEquiv e x₁).2 δ' = eδ.symm (a, fun r => (bitDecompEquiv e x₁).2 r.1) δ' then (1 : ℂ) else 0) *
                pauliComp 4 s₁ α ((bitDecompEquiv e x₁).2 δ) (eδ.symm (a, fun r => (bitDecompEquiv e x₁).2 r.1) δ)) *
                ((if (bitDecompEquiv e x₁).1 = (bitDecompEquiv e x₂).1 then (1 : ℂ) else 0) *
                 (if ∀ δ' ≠ δ, eδ.symm (a, fun r => (bitDecompEquiv e x₁).2 r.1) δ' = (bitDecompEquiv e x₂).2 δ' then (1 : ℂ) else 0) *
                 pauliComp 4 s₂ α (eδ.symm (a, fun r => (bitDecompEquiv e x₁).2 r.1) δ) ((bitDecompEquiv e x₂).2 δ)) =
              ((if (bitDecompEquiv e x₁).1 = (bitDecompEquiv e x₂).1 then (1 : ℂ) else 0) *
               (if ∀ δ' ≠ δ, (bitDecompEquiv e x₁).2 δ' = (bitDecompEquiv e x₂).2 δ' then (1 : ℂ) else 0)) *
              (pauliComp 4 s₁ α ((bitDecompEquiv e x₁).2 δ) a *
               pauliComp 4 s₂ α a ((bitDecompEquiv e x₂).2 δ)) := fun a => by
            rw [ite_eq_left (hcond a), heval a]
            by_cases h2 : ∀ δ' ≠ δ, (bitDecompEquiv e x₁).2 δ' = (bitDecompEquiv e x₂).2 δ'
            · rw [ite_eq_left ((hcond2 a).mpr h2), ite_eq_left h2]; ring
            · rw [ite_eq_right (fun h => h2 ((hcond2 a).mp h)), ite_eq_right h2]; ring
          rw [Finset.sum_congr rfl fun a _ => hpull a, ← Finset.mul_sum, ← Matrix.mul_apply]
        · intro g _ hne
          refine Finset.sum_eq_zero fun a _ => ?_
          have hnot : ¬ ∀ δ' ≠ δ, (bitDecompEquiv e x₁).2 δ' = eδ.symm (a, g) δ' := by
            intro h; apply hne; funext ⟨δ', hδ'⟩; simpa [eδ, hδ'] using (h δ' hδ').symm
          rw [ite_eq_right hnot]; ring
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro y₁ _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsp, hsp, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.add_apply,
      Matrix.add_apply, Matrix.add_apply, hmul_loc 0, hmul_loc 1, hmul_loc 2]
    simp only [smul_eq_mul]; ring
  have hlegs : (cellNetIso e)ᴴ *
      (spinDot n (e (.inr (δ, 1))) (e (.inr (δ, 0))) +
       spinDot n (e (.inr (δ, 2))) (e (.inr (δ, 0))) +
       spinDot n (e (.inr (δ, 1))) (e (.inr (δ, 3))) +
       spinDot n (e (.inr (δ, 2))) (e (.inr (δ, 3)))) * cellNetIso e =
      actCellOp p M δ cellHam := by
    rw [cellNetIso_conj_diamondLocal e δ _
      (spinDot 4 0 1 + spinDot 4 0 2 + spinDot 4 1 3 + spinDot 4 2 3) (fun x₁ x₂ => by
        have hc1 := spinDot_comm n (e (.inr (δ, 1))) (e (.inr (δ, 0)))
        have hc2 := spinDot_comm n (e (.inr (δ, 2))) (e (.inr (δ, 0)))
        rw [hc1, hc2]
        simp only [Matrix.add_apply, hspin_loc]; ring)]
    exact congrArg (actCellOp p M δ) cellEmb_conj_cellHam
  have hsplit5 :
      (spinDot n (e (.inr (δ, 1))) (e (.inr (δ, 2))) +
       spinDot n (e (.inr (δ, 1))) (e (.inr (δ, 0))) +
       spinDot n (e (.inr (δ, 2))) (e (.inr (δ, 0))) +
       spinDot n (e (.inr (δ, 1))) (e (.inr (δ, 3))) +
       spinDot n (e (.inr (δ, 2))) (e (.inr (δ, 3)))) =
      spinDot n (e (.inr (δ, 1))) (e (.inr (δ, 2))) +
      (spinDot n (e (.inr (δ, 1))) (e (.inr (δ, 0))) +
       spinDot n (e (.inr (δ, 2))) (e (.inr (δ, 0))) +
       spinDot n (e (.inr (δ, 1))) (e (.inr (δ, 3))) +
       spinDot n (e (.inr (δ, 2))) (e (.inr (δ, 3)))) := by abel
  rw [hsplit5, Matrix.mul_add, Matrix.add_mul, hdiag, hlegs]

/-- Active-sector cell-network Hamiltonian of ANY `DWComponent n` equipped with a site bijection
    `e : Fin p ⊕ (Fin C.numDiamonds × Fin 4) ≃ Fin n` matching `C.dSite`
    (with `DWComponent` slot `(0=A, 1=B, 2=C, 3=D)` mapped to `cellEmb` slot `(1=A, 2=B, 0=C, 3=D)`). -/
def compCellNetHam {n p : ℕ} (C : DWComponent n)
    (e : Fin p ⊕ (Fin C.numDiamonds × Fin 4) ≃ Fin n) :
    Matrix (ActIdx p C.numDiamonds) (ActIdx p C.numDiamonds) ℂ :=
  (∑ δ : Fin C.numDiamonds, actCellOp p C.numDiamonds δ cellHam) +
  (C.connBonds.map fun b => ∑ α : Fin 3, actSiteSpinOp e b.1 α * actSiteSpinOp e b.2 α).sum

/-- **Master Active-Sector Isometry Theorem for `DWComponent`**:
    If `e : Fin p ⊕ (Fin C.numDiamonds × Fin 4) ≃ Fin n` matches `C.dSite` (`A↦1, B↦2, C↦0, D↦3`),
    then `cellNetIso e` maps `ActIdx p C.numDiamonds` isometrically onto `C.IsAllActive` AND
    `(cellNetIso e)ᴴ * C.ham * cellNetIso e = ((C.numDiamonds : ℝ) / 4 : ℂ) • 1 + compCellNetHam C e`! -/
theorem cellNetIso_conj_compHam {n p : ℕ} (C : DWComponent n)
    (e : Fin p ⊕ (Fin C.numDiamonds × Fin 4) ≃ Fin n)
    (hdA : ∀ δ, C.dSite δ 0 = e (.inr (δ, 1)))
    (hdB : ∀ δ, C.dSite δ 1 = e (.inr (δ, 2)))
    (hdC : ∀ δ, C.dSite δ 2 = e (.inr (δ, 0)))
    (hdD : ∀ δ, C.dSite δ 3 = e (.inr (δ, 3))) :
    (cellNetIso e)ᴴ * cellNetIso e = 1 ∧
    (∀ w, C.IsAllActive w ↔ ∃ u, cellNetIso e *ᵥ u = w) ∧
    (cellNetIso e)ᴴ * C.ham * cellNetIso e =
      (((C.numDiamonds : ℝ) / 4 : ℝ) : ℂ) • (1 : Matrix (ActIdx p C.numDiamonds) (ActIdx p C.numDiamonds) ℂ) +
        compCellNetHam C e := by
  refine ⟨cellNetIso_isometry e, ?_, ?_⟩
  · intro w
    have h1 : C.IsAllActive w ↔ ∀ δ : Fin C.numDiamonds, swapOp n (e (.inr (δ, 1))) (e (.inr (δ, 2))) *ᵥ w = w := by
      unfold DWComponent.IsAllActive; simp_rw [hdA, hdB]
    exact h1.trans (cellNetIso_range e w)
  · unfold DWComponent.ham compCellNetHam
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
    have hdiag_sum :
        (∑ δ : Fin C.numDiamonds,
          (cellNetIso e)ᴴ *
            (spinDot n (C.dSite δ 0) (C.dSite δ 1) +
             spinDot n (C.dSite δ 0) (C.dSite δ 2) +
             spinDot n (C.dSite δ 1) (C.dSite δ 2) +
             spinDot n (C.dSite δ 0) (C.dSite δ 3) +
             spinDot n (C.dSite δ 1) (C.dSite δ 3)) * cellNetIso e) =
        (((C.numDiamonds : ℝ) / 4 : ℝ) : ℂ) • (1 : Matrix (ActIdx p C.numDiamonds) (ActIdx p C.numDiamonds) ℂ) +
          ∑ δ : Fin C.numDiamonds, actCellOp p C.numDiamonds δ cellHam := by
      have hterm : ∀ δ : Fin C.numDiamonds,
          (cellNetIso e)ᴴ *
            (spinDot n (C.dSite δ 0) (C.dSite δ 1) +
             spinDot n (C.dSite δ 0) (C.dSite δ 2) +
             spinDot n (C.dSite δ 1) (C.dSite δ 2) +
             spinDot n (C.dSite δ 0) (C.dSite δ 3) +
             spinDot n (C.dSite δ 1) (C.dSite δ 3)) * cellNetIso e =
          ((4 : ℂ)⁻¹) • (1 : Matrix (ActIdx p C.numDiamonds) (ActIdx p C.numDiamonds) ℂ) +
            actCellOp p C.numDiamonds δ cellHam := fun δ => by
        rw [hdA δ, hdB δ, hdC δ, hdD δ]; exact cellNetIso_conj_diamond e δ
      calc (∑ δ : Fin C.numDiamonds,
            (cellNetIso e)ᴴ *
              (spinDot n (C.dSite δ 0) (C.dSite δ 1) +
               spinDot n (C.dSite δ 0) (C.dSite δ 2) +
               spinDot n (C.dSite δ 1) (C.dSite δ 2) +
               spinDot n (C.dSite δ 0) (C.dSite δ 3) +
               spinDot n (C.dSite δ 1) (C.dSite δ 3)) * cellNetIso e)
          = ∑ δ : Fin C.numDiamonds,
              (((4 : ℂ)⁻¹) • (1 : Matrix (ActIdx p C.numDiamonds) (ActIdx p C.numDiamonds) ℂ) +
                actCellOp p C.numDiamonds δ cellHam) :=
            Finset.sum_congr rfl fun δ _ => hterm δ
        _ = (∑ _δ : Fin C.numDiamonds,
              ((4 : ℂ)⁻¹) • (1 : Matrix (ActIdx p C.numDiamonds) (ActIdx p C.numDiamonds) ℂ)) +
              ∑ δ : Fin C.numDiamonds, actCellOp p C.numDiamonds δ cellHam :=
            Finset.sum_add_distrib
        _ = (((C.numDiamonds : ℝ) / 4 : ℝ) : ℂ) • (1 : Matrix (ActIdx p C.numDiamonds) (ActIdx p C.numDiamonds) ℂ) +
              ∑ δ : Fin C.numDiamonds, actCellOp p C.numDiamonds δ cellHam := by
            congr 1
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
            congr 1; push_cast; ring
    have hconn_sum :
        (cellNetIso e)ᴴ * (C.connBonds.map fun b => spinDot n b.1 b.2).sum * cellNetIso e =
        (C.connBonds.map fun b => ∑ α : Fin 3, actSiteSpinOp e b.1 α * actSiteSpinOp e b.2 α).sum := by
      have hlist : ∀ (l : List (Fin n × Fin n)),
          (∀ b ∈ l, ∀ δ : Fin C.numDiamonds,
            b.1 ≠ e (.inr (δ, 1)) ∧ b.1 ≠ e (.inr (δ, 2)) ∧
            b.2 ≠ e (.inr (δ, 1)) ∧ b.2 ≠ e (.inr (δ, 2))) →
          (cellNetIso e)ᴴ * (l.map fun b => spinDot n b.1 b.2).sum * cellNetIso e =
          (l.map fun b => ∑ α : Fin 3, actSiteSpinOp e b.1 α * actSiteSpinOp e b.2 α).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons b tl ih =>
          have hb := hl b List.mem_cons_self
          have htl := ih fun b' hb' => hl b' (List.mem_cons_of_mem _ hb')
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            Matrix.mul_add, Matrix.add_mul, htl,
            cellNetIso_conj_connBond e (fun δ => ⟨(hb δ).1, (hb δ).2.1⟩) (fun δ => ⟨(hb δ).2.2.1, (hb δ).2.2.2⟩)]
      exact hlist C.connBonds fun b hb δ => by
        have hdisj := C.conn_disjoint_diag b hb δ
        rw [hdA δ, hdB δ] at hdisj; exact hdisj
    rw [hdiag_sum, hconn_sum, add_assoc]

/-- Canonical site bijection for `componentOfSegs p segs hval`:
    centers `0 .. p - 1`, diamond `δ` at `p + 4 * δ + {0=A↦1, 1=B↦2, 2=C↦0, 3=D↦3}`. -/
def segsSiteEquiv (p : ℕ) (segs : List WireSeg) :
    Fin p ⊕ (Fin (segsTotalDiamonds segs) × Fin 4) ≃ Fin (segsNumQubits p segs) where
  toFun
    | .inl v => ⟨v.val, by unfold segsNumQubits; have := v.isLt; omega⟩
    | .inr (δ, ⟨0, _⟩) => ⟨p + 4 * δ.val + 2, by unfold segsNumQubits; have := δ.isLt; omega⟩
    | .inr (δ, ⟨1, _⟩) => ⟨p + 4 * δ.val + 0, by unfold segsNumQubits; have := δ.isLt; omega⟩
    | .inr (δ, ⟨2, _⟩) => ⟨p + 4 * δ.val + 1, by unfold segsNumQubits; have := δ.isLt; omega⟩
    | .inr (δ, ⟨3, _⟩) => ⟨p + 4 * δ.val + 3, by unfold segsNumQubits; have := δ.isLt; omega⟩
  invFun k :=
    if hk : k.val < p then .inl ⟨k.val, hk⟩
    else
      let off := k.val - p
      let δ : Fin (segsTotalDiamonds segs) := ⟨off / 4, by
        have := k.isLt; unfold segsNumQubits at this; omega⟩
      let s : Fin 4 :=
        match off % 4 with
        | 0 => 1
        | 1 => 2
        | 2 => 0
        | _ => 3
      .inr (δ, s)
  left_inv x := by
    rcases x with v | ⟨δ, s⟩
    · simp [v.isLt]
    · fin_cases s
      · dsimp only
        rw [dite_eq_right (by omega)]
        congr 1; apply Prod.ext
        · apply Fin.ext; dsimp only; omega
        · have hmod : (p + 4 * δ.val + 2 - p) % 4 = 2 := by omega
          rw [hmod]; rfl
      · dsimp only
        rw [dite_eq_right (by omega)]
        congr 1; apply Prod.ext
        · apply Fin.ext; dsimp only; omega
        · have hmod : (p + 4 * δ.val + 0 - p) % 4 = 0 := by omega
          rw [hmod]; rfl
      · dsimp only
        rw [dite_eq_right (by omega)]
        congr 1; apply Prod.ext
        · apply Fin.ext; dsimp only; omega
        · have hmod : (p + 4 * δ.val + 1 - p) % 4 = 1 := by omega
          rw [hmod]; rfl
      · dsimp only
        rw [dite_eq_right (by omega)]
        congr 1; apply Prod.ext
        · apply Fin.ext; dsimp only; omega
        · have hmod : (p + 4 * δ.val + 3 - p) % 4 = 3 := by omega
          rw [hmod]; rfl
  right_inv k := by
    by_cases hk : k.val < p
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      have hm : (k.val - p) % 4 < 4 := Nat.mod_lt _ (by omega)
      have hcases : (k.val - p) % 4 = 0 ∨ (k.val - p) % 4 = 1 ∨ (k.val - p) % 4 = 2 ∨ (k.val - p) % 4 = 3 := by omega
      rcases hcases with h | h | h | h <;> (simp only [h]; apply Fin.ext; dsimp only; omega)

set_option backward.isDefEq.respectTransparency false in
/-- **Direct `CompSpectralSpec` Constructor from `compCellNetHam`**:
    Given ANY `(p, segs, hvalid)` whose `H_cell := compCellNetHam (componentOfSegs p segs hvalid) (segsSiteEquiv p segs)`
    (shifted by `+(M / 4)`) has ground energy `E₀`, `2^p` low eigenvalues in `[E₀, E₀ + ε_low]`
    (`ε_low ≤ 1/(8 g_inv)`), all other eigenvalues `≥ E₀ + 1/g_inv`, and low-cluster mean `z_bar`,
    discharges `CompSpectralSpec p segs hvalid g_inv E₀ z_bar` unconditionally! -/
theorem compSpectralSpec_of_cellNetHam (p : ℕ) (segs : List WireSeg) (hvalid : ValidSegs p segs)
    {g_inv : ℕ} {E₀ z_bar ε_low : ℝ}
    (hε_nn : 0 ≤ ε_low) (hε_le : ε_low ≤ (1 : ℝ) / (8 * (g_inv : ℝ)))
    (hH_cell :
      let C := componentOfSegs p segs hvalid
      let e := segsSiteEquiv p segs
      let H_act := (((C.numDiamonds : ℝ) / 4 : ℝ) : ℂ) • (1 : Matrix (ActIdx p C.numDiamonds) (ActIdx p C.numDiamonds) ℂ) +
        compCellNetHam C e
      ∀ (hAct : H_act.IsHermitian),
        let P_low := hermFunGen hAct (fun lam => if lam < E₀ + ((1 : ℝ) / (g_inv : ℝ)) / 2 then 1 else 0)
        hermGroundEnergy hAct = E₀ ∧
        ((P_low * H_act).trace).re / ((2 ^ p : ℕ) : ℝ) = z_bar ∧
        (∀ j : ActIdx p C.numDiamonds,
          hAct.eigenvalues j ≤ E₀ + ε_low ∨ E₀ + (1 : ℝ) / (g_inv : ℝ) ≤ hAct.eigenvalues j) ∧
        (P_low.trace).re = ((2 ^ p : ℕ) : ℝ)) :
    CompSpectralSpec p segs hvalid g_inv E₀ z_bar := by
  let C := componentOfSegs p segs hvalid
  let e : Fin p ⊕ (Fin C.numDiamonds × Fin 4) ≃ Fin (segsNumQubits p segs) := segsSiteEquiv p segs
  have hconj := cellNetIso_conj_compHam C e (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  set d_act := Fintype.card (ActIdx p C.numDiamonds)
  have hd_pos : 0 < d_act := Fintype.card_pos
  let eqF : ActIdx p C.numDiamonds ≃ Fin d_act := Fintype.equivFin _
  let V : Matrix (Fin (2 ^ segsNumQubits p segs)) (Fin d_act) ℂ :=
    Matrix.of fun x j => cellNetIso e x (eqF.symm j)
  have hV_iso : Vᴴ * V = 1 := by
    ext j₁ j₂
    have h1 := congrFun (congrFun hconj.1 (eqF.symm j₁)) (eqF.symm j₂)
    simpa [V, Matrix.mul_apply, Matrix.one_apply, conjTranspose_apply, eqF.symm.injective.eq_iff] using h1
  have hV_range : ∀ w, C.IsAllActive w ↔ ∃ u : Fin d_act → ℂ, V *ᵥ u = w := fun w => by
    rw [hconj.2.1 w]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨fun j => u (eqF.symm j), ?_⟩
      ext x; simp only [Matrix.mulVec, dotProduct, V, Matrix.of_apply]
      exact Fintype.sum_equiv eqF.symm (fun i => cellNetIso e x (eqF.symm i) * u (eqF.symm i))
        (fun a => cellNetIso e x a * u a) fun _ => rfl
    · rintro ⟨u, rfl⟩
      refine ⟨fun a => u (eqF a), ?_⟩
      ext x; simp only [Matrix.mulVec, dotProduct, V, Matrix.of_apply]
      exact Fintype.sum_equiv eqF (fun a => cellNetIso e x a * u (eqF a))
        (fun i => cellNetIso e x (eqF.symm i) * u i) fun a => by simp
  set H_cell : Matrix (ActIdx p C.numDiamonds) (ActIdx p C.numDiamonds) ℂ :=
    (((C.numDiamonds : ℝ) / 4 : ℝ) : ℂ) • (1 : Matrix (ActIdx p C.numDiamonds) (ActIdx p C.numDiamonds) ℂ) +
      compCellNetHam C e
  have hCell_eq : (cellNetIso e)ᴴ * C.ham * cellNetIso e = H_cell := hconj.2.2
  have hCell_herm : H_cell.IsHermitian := by
    rw [← hCell_eq]
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      C.ham_isHermitian.eq, ← Matrix.mul_assoc]
  set H_fin : Matrix (Fin d_act) (Fin d_act) ℂ := Vᴴ * C.ham * V
  have hFin_herm : H_fin.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      C.ham_isHermitian.eq, ← Matrix.mul_assoc]
  have hFin_reindex : H_fin = H_cell.submatrix eqF.symm eqF.symm := by
    ext j₁ j₂
    have h1 := congrFun (congrFun hCell_eq (eqF.symm j₁)) (eqF.symm j₂)
    simpa [H_fin, V, Matrix.submatrix_apply, Matrix.mul_apply, conjTranspose_apply] using h1
  obtain ⟨hE₀, hz_bar, hspec, hrank⟩ := hH_cell hCell_herm
  let U_perm : Matrix (Fin d_act) (ActIdx p C.numDiamonds) ℂ :=
    Matrix.of fun j a => if eqF a = j then 1 else 0
  have hU_mul_self : U_perm * U_permᴴ = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Finset.sum_eq_single (eqF.symm j₁)]
    · simp [U_perm, Matrix.one_apply, eq_comm]
    · intro a _ hne
      have hne' : eqF a ≠ j₁ := fun h => hne (by rw [← h, eqF.symm_apply_apply])
      simp [U_perm, hne']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hU_self_mul : U_permᴴ * U_perm = 1 := by
    ext a₁ a₂
    rw [Matrix.mul_apply, Finset.sum_eq_single (eqF a₁)]
    · simp [U_perm, Matrix.one_apply, eqF.injective.eq_iff, eq_comm]
    · intro j _ hne; simp [U_perm, Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hFin_conj : H_fin = U_perm * H_cell * U_permᴴ := by
    rw [hFin_reindex]
    ext j₁ j₂
    rw [Matrix.mul_apply, Finset.sum_eq_single (eqF.symm j₂)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (eqF.symm j₁)]
      · simp [U_perm, Matrix.submatrix_apply]
      · intro a _ hne
        have hne' : eqF a ≠ j₁ := fun h => hne (by rw [← h, eqF.symm_apply_apply])
        simp [U_perm, hne']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ hne
      have hne' : eqF a ≠ j₂ := fun h => hne (by rw [← h, eqF.symm_apply_apply])
      simp [U_perm, hne']
    · intro h; exact (h (Finset.mem_univ _)).elim
  set Uc : Matrix (ActIdx p C.numDiamonds) (ActIdx p C.numDiamonds) ℂ := hCell_herm.eigenvectorUnitary.1
  set Uf : Matrix (Fin d_act) (Fin d_act) ℂ := hFin_herm.eigenvectorUnitary.1
  have hUc1 : Uc * Ucᴴ = 1 := Unitary.coe_mul_star_self hCell_herm.eigenvectorUnitary
  have hUc2 : Ucᴴ * Uc = 1 := Unitary.coe_star_mul_self hCell_herm.eigenvectorUnitary
  have hUf1 : Uf * Ufᴴ = 1 := Unitary.coe_mul_star_self hFin_herm.eigenvectorUnitary
  have hUf2 : Ufᴴ * Uf = 1 := Unitary.coe_star_mul_self hFin_herm.eigenvectorUnitary
  let W_fin : Matrix (Fin d_act) (ActIdx p C.numDiamonds) ℂ := U_perm * Uc
  have hW1 : W_fin * W_finᴴ = 1 := by
    dsimp only [W_fin]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uc, hUc1, Matrix.one_mul, hU_mul_self]
  have hW2 : W_finᴴ * W_fin = 1 := by
    dsimp only [W_fin]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U_permᴴ, hU_self_mul, Matrix.one_mul, hUc2]
  have hH_cell_diag : H_cell = Uc * Matrix.diagonal (fun a => (hCell_herm.eigenvalues a : ℂ)) * Ucᴴ := by
    simpa [Uc, hermFunGen] using (hermFunGen_id hCell_herm).symm
  have hH_fin_diag : H_fin = Uf * Matrix.diagonal (fun j => (hFin_herm.eigenvalues j : ℂ)) * Ufᴴ := by
    simpa [Uf, hermFunGen] using (hermFunGen_id hFin_herm).symm
  have hH_diag : H_fin = W_fin * Matrix.diagonal (fun a => (hCell_herm.eigenvalues a : ℂ)) * W_finᴴ := by
    conv_lhs => rw [hFin_conj, hH_cell_diag]
    dsimp only [W_fin]; simp only [conjTranspose_mul, Matrix.mul_assoc]
  let Q : Matrix (Fin d_act) (ActIdx p C.numDiamonds) ℂ := Ufᴴ * W_fin
  have hQQ1 : Q * Qᴴ = 1 := by
    dsimp only [Q]
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc W_fin,
      hW1, Matrix.one_mul, hUf2]
  have hQQ2 : Qᴴ * Q = 1 := by
    dsimp only [Q]
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Uf,
      hUf1, Matrix.one_mul, hW2]
  have hcomm_Q : Matrix.diagonal (fun i => (hFin_herm.eigenvalues i : ℂ)) * Q =
      Q * Matrix.diagonal (fun b => (hCell_herm.eigenvalues b : ℂ)) := by
    have h1 : Ufᴴ * H_fin * W_fin = Matrix.diagonal (fun i => (hFin_herm.eigenvalues i : ℂ)) * Q := by
      conv_lhs => rw [hH_fin_diag]
      dsimp only [Q]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Ufᴴ Uf, hUf2, Matrix.one_mul]
    have h2 : Ufᴴ * H_fin * W_fin = Q * Matrix.diagonal (fun b => (hCell_herm.eigenvalues b : ℂ)) := by
      conv_lhs => rw [hH_diag]
      dsimp only [Q]; simp only [Matrix.mul_assoc, hW2, Matrix.mul_one]
    exact h1.symm.trans h2
  have hQ_eig : ∀ (j : Fin d_act) (a : ActIdx p C.numDiamonds),
      Q j a ≠ 0 → hFin_herm.eigenvalues j = hCell_herm.eigenvalues a := by
    intro j a hne
    have hent := congrFun (congrFun hcomm_Q j) a
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hent
    have hsub : ((hFin_herm.eigenvalues j : ℂ) - (hCell_herm.eigenvalues a : ℂ)) * Q j a = 0 := by
      linear_combination hent
    exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hne))
  have hU_hermFun : ∀ f : ℝ → ℝ,
      hermFunGen hFin_herm f = U_perm * hermFunGen hCell_herm f * U_permᴴ := by
    intro f
    have hdiag_comm : Matrix.diagonal (fun i => (f (hFin_herm.eigenvalues i) : ℂ)) * Q =
        Q * Matrix.diagonal (fun b => (f (hCell_herm.eigenvalues b) : ℂ)) := by
      ext j a
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h0 : Q j a = 0
      · simp [h0]
      · rw [hQ_eig j a h0, mul_comm]
    calc hermFunGen hFin_herm f
        = Uf * Matrix.diagonal (fun i => (f (hFin_herm.eigenvalues i) : ℂ)) * Ufᴴ := rfl
      _ = Uf * (Matrix.diagonal (fun i => (f (hFin_herm.eigenvalues i) : ℂ)) * Q) * W_finᴴ := by
            dsimp only [Q]; simp only [Matrix.mul_assoc, hW1, Matrix.mul_one]
      _ = Uf * (Q * Matrix.diagonal (fun b => (f (hCell_herm.eigenvalues b) : ℂ))) * W_finᴴ := by
            rw [hdiag_comm]
      _ = W_fin * Matrix.diagonal (fun b => (f (hCell_herm.eigenvalues b) : ℂ)) * W_finᴴ := by
            dsimp only [Q]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uf Ufᴴ, hUf1, Matrix.one_mul]
      _ = U_perm * hermFunGen hCell_herm f * U_permᴴ := by
            dsimp only [W_fin, Uc, hermFunGen]; simp only [conjTranspose_mul, Matrix.mul_assoc]
  have heig_mem : ∀ j : Fin d_act, ∃ a : ActIdx p C.numDiamonds, hFin_herm.eigenvalues j = hCell_herm.eigenvalues a := by
    intro j
    have hrow : ∑ a : ActIdx p C.numDiamonds, Q j a * Qᴴ a j = 1 := by
      have := congrFun (congrFun hQQ1 j) j
      simpa [Matrix.mul_apply] using this
    have hex : ∃ a, Q j a ≠ 0 := by
      by_contra hall; push Not at hall
      have : ∑ a : ActIdx p C.numDiamonds, Q j a * Qᴴ a j = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [hall a]
      rw [this] at hrow; exact zero_ne_one hrow
    obtain ⟨a, ha⟩ := hex
    exact ⟨a, hQ_eig j a ha⟩
  have heig_mem_rev : ∀ a : ActIdx p C.numDiamonds, ∃ j : Fin d_act, hFin_herm.eigenvalues j = hCell_herm.eigenvalues a := by
    intro a
    have hcol : ∑ j : Fin d_act, Qᴴ a j * Q j a = 1 := by
      have := congrFun (congrFun hQQ2 a) a
      simpa [Matrix.mul_apply] using this
    have hex : ∃ j, Q j a ≠ 0 := by
      by_contra hall; push Not at hall
      have : ∑ j : Fin d_act, Qᴴ a j * Q j a = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hall j]
      rw [this] at hcol; exact zero_ne_one hcol
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, hQ_eig j a hj⟩
  refine ⟨d_act, hd_pos, V, hV_iso, hV_range, ε_low, hε_nn, hε_le, ?_, ?_, ?_, ?_⟩
  · have hge_fin : matGroundEnergy H_fin = hermGroundEnergy hFin_herm := by
      apply le_antisymm
      · obtain ⟨j, hj⟩ := exists_eigenvalue_eq_hermGroundEnergy hFin_herm
        rw [← hj]; exact QMC.QMA.SpectralApprox.matGroundEnergy_le_eigenvalue hFin_herm j
      · obtain ⟨j, hj⟩ := QMC.QMA.SpectralApprox.exists_eigenvalue_eq_matGroundEnergy hd_pos hFin_herm
        rw [← hj]; exact hermGroundEnergy_le_eigenvalues hFin_herm j
    have hge_eq : hermGroundEnergy hFin_herm = hermGroundEnergy hCell_herm := by
      apply le_antisymm
      · obtain ⟨a, ha⟩ := exists_eigenvalue_eq_hermGroundEnergy hCell_herm
        obtain ⟨j, hj⟩ := heig_mem_rev a
        rw [← ha, ← hj]; exact hermGroundEnergy_le_eigenvalues hFin_herm j
      · obtain ⟨j, hj⟩ := exists_eigenvalue_eq_hermGroundEnergy hFin_herm
        obtain ⟨a, ha⟩ := heig_mem j
        rw [← hj, ha]; exact hermGroundEnergy_le_eigenvalues hCell_herm a
    rw [hge_fin, hge_eq, hE₀]
  · have hsp := hU_hermFun (fun lam => if lam < E₀ + ((1 : ℝ) / (g_inv : ℝ)) / 2 then 1 else 0)
    rw [spectralProj, ← hermFunGen_eq_hermFun, hsp]
    have hfin_eq : Vᴴ * (componentOfSegs p segs hvalid).ham * V = H_fin := rfl
    rw [hfin_eq, hFin_conj]
    have hmul : (U_perm * hermFunGen hCell_herm (fun lam => if lam < E₀ + ((1 : ℝ) / (g_inv : ℝ)) / 2 then 1 else 0) * U_permᴴ) *
        (U_perm * H_cell * U_permᴴ) =
        U_perm * (hermFunGen hCell_herm (fun lam => if lam < E₀ + ((1 : ℝ) / (g_inv : ℝ)) / 2 then 1 else 0) * H_cell) * U_permᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U_permᴴ U_perm, hU_self_mul, Matrix.one_mul]
    rw [hmul, Matrix.trace_mul_cycle, hU_self_mul, Matrix.one_mul]
    exact hz_bar
  · intro j
    obtain ⟨a, ha⟩ := heig_mem j
    rw [ha]; exact hspec a
  · have hsp := hU_hermFun (fun lam => if lam < E₀ + ((1 : ℝ) / (g_inv : ℝ)) / 2 then 1 else 0)
    rw [spectralProj, ← hermFunGen_eq_hermFun, hsp, Matrix.trace_mul_cycle, hU_self_mul, Matrix.one_mul]
    exact hrank

end ActiveSectorIsometry

/-! ## Section 2: General `N`-Vertex `GraphPiece` & Graph Trotter Contraction (`GraphTrotter`) -/

section GraphTrotter

/-! ### Part 2A: Entrywise & 2-Copy Trotter Convergence -/

private lemma tendsto_sum_finset_aux {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ → ℂ) (l : α → ℂ) (hf : ∀ a ∈ s, Tendsto (f a) atTop (nhds (l a))) :
    Tendsto (fun n => ∑ a ∈ s, f a n) atTop (nhds (∑ a ∈ s, l a)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Entrywise convergence of list-based first-order Trotter product formula from
    `TransferBuffer.tendsto_trotter_list_mul_trace` applied to `Matrix.single j i 1`. -/
lemma tendsto_trotter_list_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₀ : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian)
    (Bs : List (Matrix ι ι ℂ))
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hsplit : H = H₀ + Bs.sum) {t : ℝ} (ht : 0 ≤ t) (i j : ι) :
    Tendsto (fun s : ℕ =>
      ((hermExp hH₀ (t / (s : ℝ)) *
        (Bs.map fun B => (1 : Matrix ι ι ℂ) - ((t / (s : ℝ) : ℝ) : ℂ) • B).prod) ^ s) i j)
      atTop (nhds ((hermExp hH t) i j)) := by
  have htr_single : ∀ M : Matrix ι ι ℂ, (Matrix.single j i (1 : ℂ) * M).trace = M i j := fun M => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Ne.symm hki]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hkj
      exact Finset.sum_eq_zero fun l _ => by simp [Ne.symm hkj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h := tendsto_trotter_list_mul_trace hH₀ Bs hH hsplit (Matrix.single j i (1 : ℂ)) ht
  simpa only [htr_single] using h

/-- 2-copy Trotter trace convergence:
    `Tr(P_s^s · Q · P_s^s · Q) → Tr(e^{-t H} · Q · e^{-t H} · Q)`. -/
lemma tendsto_trotter_list_twoCopy_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₀ : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian)
    (Bs : List (Matrix ι ι ℂ))
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hsplit : H = H₀ + Bs.sum) (Q : Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s : ℕ =>
      let Ps := (hermExp hH₀ (t / (s : ℝ)) *
        (Bs.map fun B => (1 : Matrix ι ι ℂ) - ((t / (s : ℝ) : ℝ) : ℂ) • B).prod) ^ s
      (Ps * Q * Ps * Q).trace)
      atTop (nhds ((hermExp hH t * Q * hermExp hH t * Q).trace)) := by
  have hexpand : ∀ M : Matrix ι ι ℂ,
      (M * Q * M * Q).trace =
        ∑ i : ι, ∑ l : ι, ∑ k : ι, ∑ j : ι, M i j * Q j k * M k l * Q l i := fun M => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [hexpand]
  refine tendsto_sum_finset_aux _ _ _ fun i _ =>
    tendsto_sum_finset_aux _ _ _ fun l _ =>
    tendsto_sum_finset_aux _ _ _ fun k _ =>
    tendsto_sum_finset_aux _ _ _ fun j _ => ?_
  have h1 := tendsto_trotter_list_entry hH₀ Bs hH hsplit ht i j
  have h2 := tendsto_trotter_list_entry hH₀ Bs hH hsplit ht k l
  exact ((h1.mul tendsto_const_nhds).mul h2).mul tendsto_const_nhds

/-! ### Part 2B: `GraphPiece` Propagator, 1-Copy/2-Copy Tensors, Doubled Norms & Half-Turns -/

/-- A finite-dimensional vertex subsystem with exposed spin-vector connector tips indexed by a
    finite type `I` and an anti-unitary time-reversal symmetry `Θ = U ∘ conj`. -/
structure GraphPiece (ι : Type*) [Fintype ι] [DecidableEq ι]
    (I : Type*) [Fintype I] [DecidableEq I] where
  H : Matrix ι ι ℂ
  hH : H.IsHermitian
  tip : I → Fin 3 → Matrix ι ι ℂ
  htip : ∀ r α, (tip r α).IsHermitian
  U : Matrix ι ι ℂ
  hU1 : U * Uᴴ = 1
  hU2 : Uᴴ * U = 1
  hUH : U * H.map (starRingEnd ℂ) * Uᴴ = H
  hUtip : ∀ r α, U * (tip r α).map (starRingEnd ℂ) * Uᴴ = -(tip r α)

/-- Canonical ordering `Fin (card I) ≃ I` used for finite-`s` Trotter tip-operator products. -/
def gpOrd (I : Type*) [Fintype I] : Fin (Fintype.card I) ≃ I :=
  (Fintype.equivFin I).symm

/-- Convert a `GraphPiece ι I` into a `TransferBuffer.TimeRevPiece ι (Fintype.card I)` via `gpOrd I`. -/
def GraphPiece.toTimeRevPiece {ι I : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I] [DecidableEq I] (A : GraphPiece ι I) :
    TimeRevPiece ι (Fintype.card I) where
  H := A.H
  hH := A.hH
  tip := fun k => A.tip (gpOrd I k)
  htip := fun k => A.htip (gpOrd I k)
  U := A.U
  hU1 := A.hU1
  hU2 := A.hU2
  hUH := A.hUH
  hUtip := fun k => A.hUtip (gpOrd I k)

/-- Piece-side Trotter connector expansion operator `A_0 = 1`, `A_α = i √τ tip_r^α` (`α = 1, 2, 3`). -/
def gpTipAOp {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (A : GraphPiece ι I) (τ : ℝ) (r : I) : Fin 4 → Matrix ι ι ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • A.tip r 0
  | ⟨2, _⟩ => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • A.tip r 1
  | ⟨3, _⟩ => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • A.tip r 2

/-- Vertex imaginary-time Trotter propagator for fixed connector histories `u : I → HistIdx s`. -/
def gpProp {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (A : GraphPiece ι I) (s : ℕ) (t : ℝ) (u : I → HistIdx s) : Matrix ι ι ℂ :=
  pieceProp A.toTimeRevPiece s t (fun k => u (gpOrd I k))

/-- 1-copy vertex history tensor `T_X^{(s)}(u) = Tr(X · gpProp A s t u)`. -/
def gpVec {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (A : GraphPiece ι I) (X : Matrix ι ι ℂ) (s : ℕ) (t : ℝ) : (I → HistIdx s) → ℂ :=
  fun u => (X * gpProp A s t u).trace

/-- Split a `2 * s`-step history `u : I → HistIdx (2 * s)` into its first `s` steps and last `s` steps. -/
def splitHist2 {I : Type*} {s : ℕ} (u : I → HistIdx (2 * s)) :
    (I → HistIdx s) × (I → HistIdx s) :=
  (fun r ℓ => u r ⟨ℓ.val, by omega⟩, fun r ℓ => u r ⟨s + ℓ.val, by omega⟩)

/-- Join two `s`-step histories into a `2 * s`-step history (`0..s-1` then `s..2s-1`). -/
def joinHist2 {I : Type*} {s : ℕ} (uL uR : I → HistIdx s) : I → HistIdx (2 * s) :=
  fun r ℓ => if h : ℓ.val < s then uL r ⟨ℓ.val, h⟩ else uR r ⟨ℓ.val - s, by omega⟩

/-- Equivalence `(I → HistIdx (2 * s)) ≃ (I → HistIdx s) × (I → HistIdx s)`. -/
def hist2Equiv (I : Type*) (s : ℕ) :
    (I → HistIdx (2 * s)) ≃ (I → HistIdx s) × (I → HistIdx s) where
  toFun := splitHist2
  invFun := fun p => joinHist2 p.1 p.2
  left_inv u := by
    funext r ℓ
    dsimp only [splitHist2, joinHist2]
    split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; dsimp only; omega
  right_inv p := by
    apply Prod.ext
    · funext r ℓ; simp [splitHist2, joinHist2]
    · funext r ℓ
      dsimp only [splitHist2, joinHist2]
      rw [dite_eq_right (by omega)]
      exact congrArg (p.2 r) (Fin.ext (by dsimp only; omega))

/-- 2-copy vertex history tensor on `HistIdx (2 * s)`:
    `T2_X^{(s)}(u) = Tr(gpProp A s t uL · X · gpProp A s t uR · X)`
    where `(uL, uR) = splitHist2 u`. -/
def gpVec2 {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (A : GraphPiece ι I) (X : Matrix ι ι ℂ) (s : ℕ) (t : ℝ) : (I → HistIdx (2 * s)) → ℂ :=
  fun u =>
    let p := splitHist2 u
    (gpProp A s t p.1 * X * gpProp A s t p.2 * X).trace

lemma gpVec_eq_pieceVec {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (A : GraphPiece ι I) (X : Matrix ι ι ℂ) (s : ℕ) (t : ℝ) (u : I → HistIdx s) :
    gpVec A X s t u = pieceVec A.toTimeRevPiece X s t (fun k => u (gpOrd I k)) := rfl

lemma normSqG_gpVec_eq {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (A : GraphPiece ι I) (X : Matrix ι ι ℂ) (s : ℕ) (t : ℝ) :
    normSqG (gpVec A X s t) = normSqG (pieceVec A.toTimeRevPiece X s t) := by
  unfold normSqG
  let e : (I → HistIdx s) ≃ (Fin (Fintype.card I) → HistIdx s) :=
    Equiv.arrowCongr (gpOrd I).symm (Equiv.refl _)
  exact Fintype.sum_equiv e _ _ fun u => by
    have h : e u = fun k => u (gpOrd I k) := by funext k; simp [e]
    rw [h, gpVec_eq_pieceVec]

/-- 1-copy doubled-graph convergence & Euclidean norm bound for `gpVec`. -/
theorem tendsto_normSqG_gpVec {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (A : GraphPiece ι I) (X : Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) :
    let X_TR := A.U * X.map (starRingEnd ℂ) * A.Uᴴ
    Tendsto (fun s : ℕ => normSqG (gpVec A X s t)) atTop
      (nhds ((((X_TR ⊗ₖ X) * hermExp (doubledHam_isHermitian A.toTimeRevPiece) t).trace).re)) := by
  simp_rw [normSqG_gpVec_eq]
  exact tendsto_normSqG_pieceVec A.toTimeRevPiece X ht

theorem lim_normSqG_gpVec_le {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (A : GraphPiece ι I) {X : Matrix ι ι ℂ} (hX : opNormBoundGen X 1)
    {τ_tip : ℝ} (htip : ∀ r β, opNormBoundGen (A.tip r β) τ_tip)
    {t : ℝ} (ht : 0 ≤ t) :
    let X_TR := A.U * X.map (starRingEnd ℂ) * A.Uᴴ
    0 ≤ (((X_TR ⊗ₖ X) * hermExp (doubledHam_isHermitian A.toTimeRevPiece) t).trace).re ∧
    (((X_TR ⊗ₖ X) * hermExp (doubledHam_isHermitian A.toTimeRevPiece) t).trace).re ≤
      Real.exp (t * (3 * (Fintype.card I : ℝ) * τ_tip ^ 2)) * (partFn A.hH t) ^ 2 :=
  lim_normSqG_pieceVec_le A.toTimeRevPiece hX (fun k β => htip (gpOrd I k) β) ht

/-- **6-line AM-GM + Parseval trace inequality**: for ANY Hermitian PSD matrix `E` and ANY
    contraction `Y` (`opNormBoundGen Y 1`), `‖(Y * E * Y * E).trace‖ ≤ ((E * E).trace).re`. -/
theorem norm_trace_mul_herm_mul_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℂ} (hE : E.IsHermitian) (hE_nn : ∀ i, 0 ≤ hE.eigenvalues i)
    {Y : Matrix ι ι ℂ} (hY : opNormBoundGen Y 1) :
    ‖(Y * E * Y * E).trace‖ ≤ ((E * E).trace).re := by
  set U : Matrix ι ι ℂ := hE.eigenvectorUnitary.1
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hE.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hE.eigenvectorUnitary
  set D : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((hE.eigenvalues i : ℝ) : ℂ))
  have hE_eq : E = U * D * Uᴴ := by
    simpa [U, D, hermFunGen] using (hermFunGen_id hE).symm
  set Z : Matrix ι ι ℂ := Uᴴ * Y * U
  have hZ : opNormBoundGen Z 1 := by
    refine ⟨by norm_num, fun v => ?_⟩
    have hnormU : ∀ w : ι → ℂ, normSqG (U *ᵥ w) = normSqG w := fun w => by
      rw [← normSqG_eq_dotProduct_re, ← normSqG_eq_dotProduct_re,
        star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
    have hnormUh : ∀ w : ι → ℂ, normSqG (Uᴴ *ᵥ w) = normSqG w := fun w => by
      rw [← normSqG_eq_dotProduct_re, ← normSqG_eq_dotProduct_re,
        star_mulVec, conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        hU1, Matrix.one_mulVec]
    dsimp only [Z]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hnormUh]
    have h1 := hY.2 (U *ᵥ v)
    rw [hnormU v] at h1
    exact h1
  have htr_eq : (Y * E * Y * E).trace = ∑ i : ι, ∑ j : ι,
      ((hE.eigenvalues i * hE.eigenvalues j : ℝ) : ℂ) * (Z i j * Z j i) := by
    have hcyc : (Y * E * Y * E).trace = (Z * D * Z * D).trace := by
      rw [hE_eq]
      have h1 : Y * (U * D * Uᴴ) * Y * (U * D * Uᴴ) = U * (Uᴴ * Y * U * D * (Uᴴ * Y * U) * D) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᴴ, hU1, Matrix.one_mul]
      rw [h1, Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  have hcol : ∀ j : ι, ∑ i : ι, ‖Z i j‖ ^ 2 ≤ 1 := fun j => by
    have h1 := hZ.2 (Pi.single j (1 : ℂ))
    have hns1 : normSqG (Pi.single j (1 : ℂ)) = 1 := by
      unfold normSqG; rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hns1, one_pow, mul_one] at h1
    have hnsZ : normSqG (Z *ᵥ Pi.single j (1 : ℂ)) = ∑ i : ι, ‖Z i j‖ ^ 2 := by
      unfold normSqG
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.normSq_eq_norm_sq]
    rwa [hnsZ] at h1
  have hEE : ((E * E).trace).re = ∑ i : ι, (hE.eigenvalues i) ^ 2 := by
    conv_lhs => rw [hE_eq]
    have hmul : (U * D * Uᴴ) * (U * D * Uᴴ) = U * (D * D) * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul]
    rw [hmul, Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag, Matrix.diagonal_apply,
      ↓reduceIte, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sq, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htr_eq, hEE]
  calc ‖∑ i : ι, ∑ j : ι, ((hE.eigenvalues i * hE.eigenvalues j : ℝ) : ℂ) * (Z i j * Z j i)‖
      ≤ ∑ i : ι, ‖∑ j : ι, ((hE.eigenvalues i * hE.eigenvalues j : ℝ) : ℂ) * (Z i j * Z j i)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : ι, ∑ j : ι, ‖((hE.eigenvalues i * hE.eigenvalues j : ℝ) : ℂ) * (Z i j * Z j i)‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ = ∑ i : ι, ∑ j : ι, (hE.eigenvalues i * ‖Z j i‖) * (hE.eigenvalues j * ‖Z i j‖) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hE_nn i) (hE_nn j))]
        ring
    _ ≤ ∑ i : ι, ∑ j : ι, ((hE.eigenvalues i) ^ 2 * ‖Z j i‖ ^ 2 + (hE.eigenvalues j) ^ 2 * ‖Z i j‖ ^ 2) / 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        nlinarith [sq_nonneg (hE.eigenvalues i * ‖Z j i‖ - hE.eigenvalues j * ‖Z i j‖)]
    _ = (∑ i : ι, (hE.eigenvalues i) ^ 2 * (∑ j : ι, ‖Z j i‖ ^ 2)) / 2 +
        (∑ j : ι, (hE.eigenvalues j) ^ 2 * (∑ i : ι, ‖Z i j‖ ^ 2)) / 2 := by
        simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (∑ i : ι, (hE.eigenvalues i) ^ 2 * 1) / 2 + (∑ j : ι, (hE.eigenvalues j) ^ 2 * 1) / 2 := by
        refine add_le_add (div_le_div_of_nonneg_right ?_ (by norm_num))
          (div_le_div_of_nonneg_right ?_ (by norm_num))
        · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcol i) (sq_nonneg _)
        · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcol j) (sq_nonneg _)
    _ = ∑ i : ι, (hE.eigenvalues i) ^ 2 := by simp_rw [mul_one]; ring

/-- 2-copy doubled-graph exact finite-`s` identity for `gpVec2`. -/
lemma normSqG_gpVec2_eq_doubled_trotter {ι I : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype I] [DecidableEq I]
    (A : GraphPiece ι I) (X : Matrix ι ι ℂ) (s : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let X_TR := A.U * X.map (starRingEnd ℂ) * A.Uᴴ
    let Bs : List (Matrix (ι × ι) (ι × ι) ℂ) :=
      (List.finRange (Fintype.card I)).map (fun k => ∑ β : Fin 3, A.tip (gpOrd I k) β ⊗ₖ A.tip (gpOrd I k) β)
    let Ps := (hermExp (kronSum_isHermitian A.hH A.hH) (t / (s : ℝ)) *
      (Bs.map fun B => (1 : Matrix (ι × ι) (ι × ι) ℂ) - ((t / (s : ℝ) : ℝ) : ℂ) • B).prod) ^ s
    ((normSqG (gpVec2 A X s t) : ℝ) : ℂ) =
      (Ps * (X_TR ⊗ₖ X) * Ps * (X_TR ⊗ₖ X)).trace := by
  intro X_TR Bs Ps
  set A' := A.toTimeRevPiece
  set τ := t / (s : ℝ)
  have hτ : 0 ≤ τ := div_nonneg ht (Nat.cast_nonneg s)
  have hstar_prop : ∀ u : Fin (Fintype.card I) → HistIdx s,
      A'.U * (pieceProp A' s t u).map (starRingEnd ℂ) * A'.Uᴴ = pieceProp A' s t u :=
    fun u => timeRev_conj_pieceProp A' s t u
  have hmap_mul : ∀ M N : Matrix ι ι ℂ,
      (M * N).map (starRingEnd ℂ) = M.map (starRingEnd ℂ) * N.map (starRingEnd ℂ) := fun M N => by
    ext i j; simp [Matrix.mul_apply]
  have hstar2 : ∀ uL uR : Fin (Fintype.card I) → HistIdx s,
      star (pieceProp A' s t uL * X * pieceProp A' s t uR * X).trace =
      (pieceProp A' s t uL * X_TR * pieceProp A' s t uR * X_TR).trace := fun uL uR => by
    have htr_star : ∀ M : Matrix ι ι ℂ, star M.trace = (M.map (starRingEnd ℂ)).trace := fun M => by
      simp [Matrix.trace, Matrix.diag]
    rw [htr_star, hmap_mul, hmap_mul, hmap_mul]
    have htr_conj : ∀ M : Matrix ι ι ℂ, (A.U * M * A.Uᴴ).trace = M.trace := fun M => by
      rw [Matrix.trace_mul_cycle, A.hU2, Matrix.one_mul]
    rw [← htr_conj]
    congr 1
    have hsplit : A.U * ((pieceProp A' s t uL).map (starRingEnd ℂ) * X.map (starRingEnd ℂ) *
        (pieceProp A' s t uR).map (starRingEnd ℂ) * X.map (starRingEnd ℂ)) * A.Uᴴ =
        (A.U * (pieceProp A' s t uL).map (starRingEnd ℂ) * A.Uᴴ) *
        (A.U * X.map (starRingEnd ℂ) * A.Uᴴ) *
        (A.U * (pieceProp A' s t uR).map (starRingEnd ℂ) * A.Uᴴ) *
        (A.U * X.map (starRingEnd ℂ) * A.Uᴴ) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc A.Uᴴ A.U, A.hU2, Matrix.one_mul,
          ← Matrix.mul_assoc A.Uᴴ A.U, A.hU2, Matrix.one_mul,
          ← Matrix.mul_assoc A.Uᴴ A.U, A.hU2, Matrix.one_mul]
    rw [hsplit, show A.U = A'.U from rfl, hstar_prop uL, hstar_prop uR]
    rfl
  have hsum_prop : (∑ u : Fin (Fintype.card I) → HistIdx s,
      pieceProp A' s t u ⊗ₖ pieceProp A' s t u) = Ps := by
    have hkron_prop : ∀ u : Fin (Fintype.card I) → HistIdx s,
        pieceProp A' s t u ⊗ₖ pieceProp A' s t u =
        finProd (fun ℓ : Fin s =>
          hermExp (kronSum_isHermitian A'.hH A'.hH) τ *
            finProd (fun k : Fin (Fintype.card I) =>
              tipAOp A' τ k (u k ℓ) ⊗ₖ tipAOp A' τ k (u k ℓ))) := fun u => by
      unfold pieceProp
      have hkf : ∀ {m : ℕ} (f g : Fin m → Matrix ι ι ℂ),
          finProd (fun i => f i ⊗ₖ g i) = finProd f ⊗ₖ finProd g := by
        intro m f g; induction m with
        | zero => simp [finProd_zero]
        | succ m ih => rw [finProd_succ, finProd_succ, finProd_succ, ih, ← Matrix.mul_kronecker_mul]
      rw [← hkf]
      refine finProd_congr fun ℓ => ?_
      rw [Matrix.mul_kronecker_mul, ← hermExp_kronSum A'.hH A'.hH τ, ← hkf]
    simp_rw [hkron_prop]
    let e : (Fin (Fintype.card I) → Fin s → Fin 4) ≃ (Fin s → Fin (Fintype.card I) → Fin 4) := Equiv.piComm _
    rw [← e.symm.sum_comp]
    have hflip : ∀ v : Fin s → Fin (Fintype.card I) → Fin 4,
        (finProd fun ℓ : Fin s =>
          hermExp (kronSum_isHermitian A'.hH A'.hH) τ *
            finProd (fun k : Fin (Fintype.card I) =>
              tipAOp A' τ k (e.symm v k ℓ) ⊗ₖ tipAOp A' τ k (e.symm v k ℓ))) =
        finProd fun ℓ : Fin s =>
          hermExp (kronSum_isHermitian A'.hH A'.hH) τ *
            finProd (fun k : Fin (Fintype.card I) =>
              tipAOp A' τ k (v ℓ k) ⊗ₖ tipAOp A' τ k (v ℓ k)) := fun v =>
      finProd_congr fun ℓ => congrArg _ (finProd_congr fun k => by simp [e])
    simp_rw [hflip]
    rw [sum_finProd (F := fun (_ : Fin s) (a : Fin (Fintype.card I) → Fin 4) =>
      hermExp (kronSum_isHermitian A'.hH A'.hH) τ *
        finProd (fun k : Fin (Fintype.card I) => tipAOp A' τ k (a k) ⊗ₖ tipAOp A' τ k (a k)))]
    have hstep : ∀ ℓ : Fin s,
        (∑ a : Fin (Fintype.card I) → Fin 4,
          hermExp (kronSum_isHermitian A'.hH A'.hH) τ *
            finProd (fun k : Fin (Fintype.card I) => tipAOp A' τ k (a k) ⊗ₖ tipAOp A' τ k (a k))) =
        hermExp (kronSum_isHermitian A'.hH A'.hH) τ *
          (Bs.map fun B => (1 : Matrix (ι × ι) (ι × ι) ℂ) - (τ : ℂ) • B).prod := fun _ => by
      rw [← Finset.mul_sum,
        sum_finProd (F := fun (k : Fin (Fintype.card I)) (α : Fin 4) =>
          tipAOp A' τ k α ⊗ₖ tipAOp A' τ k α)]
      congr 1
      dsimp only [Bs]
      rw [List.map_map]
      refine finProd_congr fun k => ?_
      have hsq : (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) * (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) = -(τ : ℂ) := by
        have hr : ((Real.sqrt τ : ℝ) : ℂ) * ((Real.sqrt τ : ℝ) : ℂ) = (τ : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hτ]
        calc (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) * (Complex.I * ((Real.sqrt τ : ℝ) : ℂ))
            = (Complex.I * Complex.I) * (((Real.sqrt τ : ℝ) : ℂ) * ((Real.sqrt τ : ℝ) : ℂ)) := by ring
          _ = (-1) * (τ : ℂ) := by rw [Complex.I_mul_I, hr]
          _ = -(τ : ℂ) := by ring
      simp only [Function.comp_def, Fin.sum_univ_four, Fin.sum_univ_three, tipAOp, A',
        GraphPiece.toTimeRevPiece, Matrix.one_kronecker_one, Matrix.smul_kronecker,
        Matrix.kronecker_smul, smul_smul, hsq]
      ext ⟨a, b⟩ ⟨a', b'⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [finProd_congr hstep, finProd_const]; rfl
  have hns : ((normSqG (gpVec2 A X s t) : ℝ) : ℂ) =
      ∑ u : I → HistIdx (2 * s), star (gpVec2 A X s t u) * gpVec2 A X s t u := by
    unfold normSqG; rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun u _ => by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
  rw [hns]
  let e1 := hist2Equiv I s
  let e2 : (I → HistIdx s) ≃ (Fin (Fintype.card I) → HistIdx s) :=
    Equiv.arrowCongr (gpOrd I).symm (Equiv.refl _)
  let eTot := e1.trans (Equiv.prodCongr e2 e2)
  rw [Fintype.sum_equiv eTot _ (fun p : (Fin (Fintype.card I) → HistIdx s) × (Fin (Fintype.card I) → HistIdx s) =>
      ((pieceProp A' s t p.1 ⊗ₖ pieceProp A' s t p.1) * (X_TR ⊗ₖ X) *
       (pieceProp A' s t p.2 ⊗ₖ pieceProp A' s t p.2) * (X_TR ⊗ₖ X)).trace) (fun u => by
    have hL : (eTot u).1 = fun k => (splitHist2 u).1 (gpOrd I k) := by funext k; simp [eTot, e1, e2, hist2Equiv]
    have hR : (eTot u).2 = fun k => (splitHist2 u).2 (gpOrd I k) := by funext k; simp [eTot, e1, e2, hist2Equiv]
    rw [hL, hR]
    unfold gpVec2 gpProp
    rw [hstar2, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul])]
  rw [Fintype.sum_prod_type]
  simp_rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, hsum_prop]
  rw [← Finset.sum_mul, ← Finset.sum_mul, hsum_prop]

/-- 2-copy doubled-graph convergence & Euclidean norm bound for `gpVec2`:
    `lim_{s→∞} normSqG (gpVec2 A X s t) ≤ exp(2 t · 3 |I| τ_tip²) · (partFn A.hH (2 t))²`! -/
theorem tendsto_normSqG_gpVec2 {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (A : GraphPiece ι I) (X : Matrix ι ι ℂ) {t : ℝ} (ht : 0 ≤ t) :
    let X_TR := A.U * X.map (starRingEnd ℂ) * A.Uᴴ
    let E := hermExp (doubledHam_isHermitian A.toTimeRevPiece) t
    Tendsto (fun s : ℕ => normSqG (gpVec2 A X s t)) atTop
      (nhds (((E * (X_TR ⊗ₖ X) * E * (X_TR ⊗ₖ X)).trace).re)) := by
  intro X_TR E
  let Bs : List (Matrix (ι × ι) (ι × ι) ℂ) :=
    (List.finRange (Fintype.card I)).map (fun k => ∑ β : Fin 3, A.tip (gpOrd I k) β ⊗ₖ A.tip (gpOrd I k) β)
  have hsplit : doubledHam A.toTimeRevPiece = kronSum A.H A.H + Bs.sum := by
    unfold doubledHam GraphPiece.toTimeRevPiece; dsimp only [Bs]
    have hfr : ∀ {n : ℕ} (f : Fin n → Matrix (ι × ι) (ι × ι) ℂ),
        ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
      intro n f; induction n with
      | zero => simp
      | succ n ih => rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]; exact congrArg (f 0 + ·) (ih _)
    rw [hfr]
  have hlimC := tendsto_trotter_list_twoCopy_trace (kronSum_isHermitian A.hH A.hH) Bs
    (doubledHam_isHermitian A.toTimeRevPiece) hsplit (X_TR ⊗ₖ X) ht
  have hlimR := Complex.continuous_re.continuousAt.tendsto.comp hlimC
  refine hlimR.congr fun s => ?_
  simp only [Function.comp_def]
  rw [← normSqG_gpVec2_eq_doubled_trotter A X s ht, Complex.ofReal_re]

theorem lim_normSqG_gpVec2_le {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (A : GraphPiece ι I) {X : Matrix ι ι ℂ} (hX : opNormBoundGen X 1)
    {τ_tip : ℝ} (htip : ∀ r β, opNormBoundGen (A.tip r β) τ_tip)
    {t : ℝ} (ht : 0 ≤ t) :
    let X_TR := A.U * X.map (starRingEnd ℂ) * A.Uᴴ
    let E := hermExp (doubledHam_isHermitian A.toTimeRevPiece) t
    0 ≤ ((E * (X_TR ⊗ₖ X) * E * (X_TR ⊗ₖ X)).trace).re ∧
    ((E * (X_TR ⊗ₖ X) * E * (X_TR ⊗ₖ X)).trace).re ≤
      Real.exp (2 * t * (3 * (Fintype.card I : ℝ) * τ_tip ^ 2)) * (partFn A.hH (2 * t)) ^ 2 := by
  intro X_TR E
  have hnn : 0 ≤ ((E * (X_TR ⊗ₖ X) * E * (X_TR ⊗ₖ X)).trace).re :=
    ge_of_tendsto (tendsto_normSqG_gpVec2 A X ht) (Eventually.of_forall fun _ => normSqG_nonneg _)
  refine ⟨hnn, ?_⟩
  have hXTR : opNormBoundGen X_TR 1 := opNormBoundGen_timeRev_conj A.toTimeRevPiece hX
  have hY : opNormBoundGen (X_TR ⊗ₖ X) 1 := by simpa using opNormBoundGen_kron hXTR hX
  have hE_herm : E.IsHermitian := hermExp_isHermitian (doubledHam_isHermitian A.toTimeRevPiece) t
  have hE_nn : ∀ i, 0 ≤ hE_herm.eigenvalues i :=
    herm_eigenvalues_nonneg_of_rayleigh_nonneg hE_herm fun v =>
      hermFunGen_rayleigh_nonneg (doubledHam_isHermitian A.toTimeRevPiece)
        (f := fun x => Real.exp (-t * x)) (fun _ => (Real.exp_pos _).le) v
  have hEE_eq : E * E = hermExp (doubledHam_isHermitian A.toTimeRevPiece) (2 * t) := by
    dsimp only [E]; rw [← hermExp_add, two_mul]
  have htr_cyc : (E * (X_TR ⊗ₖ X) * E * (X_TR ⊗ₖ X)).trace =
      ((X_TR ⊗ₖ X) * E * (X_TR ⊗ₖ X) * E).trace := by
    calc (E * (X_TR ⊗ₖ X) * E * (X_TR ⊗ₖ X)).trace
        = ((X_TR ⊗ₖ X) * (E * (X_TR ⊗ₖ X) * E)).trace := Matrix.trace_mul_comm _ _
      _ = ((X_TR ⊗ₖ X) * E * (X_TR ⊗ₖ X) * E).trace := by simp only [Matrix.mul_assoc]
  calc ((E * (X_TR ⊗ₖ X) * E * (X_TR ⊗ₖ X)).trace).re
      ≤ ‖((X_TR ⊗ₖ X) * E * (X_TR ⊗ₖ X) * E).trace‖ := by
        rw [htr_cyc]; exact le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
    _ ≤ ((E * E).trace).re := norm_trace_mul_herm_mul_mul_le hE_herm hE_nn hY
    _ = partFn (doubledHam_isHermitian A.toTimeRevPiece) (2 * t) := by
        rw [hEE_eq, ← partFn_eq_trace_re]
    _ ≤ Real.exp (2 * t * (3 * (Fintype.card I : ℝ) * τ_tip ^ 2)) * (partFn A.hH (2 * t)) ^ 2 :=
        partFn_doubledHam_le A.toTimeRevPiece (fun k β => htip (gpOrd I k) β) (by linarith)

/-- **Axis Half-Turn Covariance of `gpVec`**:
    If unitary `R` fixes `A.H`, transforms `A.tip r β` by `axisHalfTurnLabelSign α (β + 1)`, and
    transforms `X` by `ε ∈ ℝ`, then `(∏ r, histHalfTurnSign s α (u r)) * gpVec A X s t u = ε * gpVec A X s t u`!
    In particular, `ε = -1` directly discharges `NetworkContraction.contractNet_eq_zero_of_vertex_odd_and_edges_even`! -/
theorem gpVec_halfTurn {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
    (A : GraphPiece ι I) (X : Matrix ι ι ℂ) (R : Matrix ι ι ℂ) (α : Fin 3) (ε : ℝ)
    (hR1 : R * Rᴴ = 1) (hR2 : Rᴴ * R = 1)
    (hRH : R * A.H * Rᴴ = A.H)
    (hRtip : ∀ r (β : Fin 3), R * A.tip r β * Rᴴ =
      ((axisHalfTurnLabelSign α ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) • A.tip r β)
    (hRX : R * X * Rᴴ = (ε : ℂ) • X)
    (s : ℕ) (t : ℝ) (u : I → HistIdx s) :
    (∏ r : I, ((histHalfTurnSign s α (u r) : ℝ) : ℂ)) * gpVec A X s t u =
      (ε : ℂ) * gpVec A X s t u := by
  set τ := t / (s : ℝ)
  have hRE : R * hermExp A.hH τ * Rᴴ = hermExp A.hH τ := by
    have hcomm : R * A.H = A.H * R := by
      calc R * A.H = R * A.H * (Rᴴ * R) := by rw [hR2, Matrix.mul_one]
        _ = (R * A.H * Rᴴ) * R := by rw [← Matrix.mul_assoc]
        _ = A.H * R := by rw [hRH]
    have hc : R * hermExp A.hH τ = hermExp A.hH τ * R := by
      unfold hermExp; exact hermFunGen_commute A.hH _ hcomm
    rw [hc, Matrix.mul_assoc, hR1, Matrix.mul_one]
  have hRtipA : ∀ (k : Fin (Fintype.card I)) (a : Fin 4),
      R * tipAOp A.toTimeRevPiece τ k a * Rᴴ =
      ((axisHalfTurnLabelSign α a : ℝ) : ℂ) • tipAOp A.toTimeRevPiece τ k a := by
    intro k a
    fin_cases a
    · simp [tipAOp, axisHalfTurnLabelSign, hR1]
    · simp only [tipAOp, Matrix.mul_smul, Matrix.smul_mul, GraphPiece.toTimeRevPiece, hRtip]
      rw [smul_comm]; rfl
    · simp only [tipAOp, Matrix.mul_smul, Matrix.smul_mul, GraphPiece.toTimeRevPiece, hRtip]
      rw [smul_comm]; rfl
    · simp only [tipAOp, Matrix.mul_smul, Matrix.smul_mul, GraphPiece.toTimeRevPiece, hRtip]
      rw [smul_comm]; rfl
  have hfinProd_smul : ∀ {m : ℕ} (c : Fin m → ℂ) (M : Fin m → Matrix ι ι ℂ),
      finProd (fun i => c i • M i) = (∏ i : Fin m, c i) • finProd M := by
    intro m c M; induction m with
    | zero => simp [finProd_zero]
    | succ m ih =>
      rw [finProd_succ, finProd_succ, Fin.prod_univ_succ, ih (fun i => c i.succ) (fun i => M i.succ),
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hRE' : R * hermExp A.toTimeRevPiece.hH τ * Rᴴ = hermExp A.toTimeRevPiece.hH τ := hRE
  have hRprop : R * gpProp A s t u * Rᴴ =
      (∏ r : I, ((histHalfTurnSign s α (u r) : ℝ) : ℂ)) • gpProp A s t u := by
    unfold gpProp pieceProp
    rw [finProd_conj R Rᴴ hR1 hR2]
    have hstep : ∀ ℓ : Fin s,
        R * (hermExp A.toTimeRevPiece.hH τ *
          finProd (fun k : Fin (Fintype.card I) => tipAOp A.toTimeRevPiece τ k (u (gpOrd I k) ℓ))) * Rᴴ =
        (∏ k : Fin (Fintype.card I), ((axisHalfTurnLabelSign α (u (gpOrd I k) ℓ) : ℝ) : ℂ)) •
          (hermExp A.toTimeRevPiece.hH τ *
            finProd (fun k : Fin (Fintype.card I) => tipAOp A.toTimeRevPiece τ k (u (gpOrd I k) ℓ))) := fun ℓ => by
      have hsplit : R * (hermExp A.toTimeRevPiece.hH τ *
            finProd (fun k : Fin (Fintype.card I) => tipAOp A.toTimeRevPiece τ k (u (gpOrd I k) ℓ))) * Rᴴ =
          (R * hermExp A.toTimeRevPiece.hH τ * Rᴴ) *
            (R * finProd (fun k : Fin (Fintype.card I) => tipAOp A.toTimeRevPiece τ k (u (gpOrd I k) ℓ)) * Rᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Rᴴ R, hR2, Matrix.one_mul]
      rw [hsplit, hRE', finProd_conj R Rᴴ hR1 hR2]
      simp_rw [hRtipA, hfinProd_smul, Matrix.mul_smul]
    rw [finProd_congr hstep, hfinProd_smul]
    congr 1
    rw [Finset.prod_comm, Fintype.prod_equiv (gpOrd I) _ (fun r => ((histHalfTurnSign s α (u r) : ℝ) : ℂ)) fun k => by
      rw [histHalfTurnSign_eq_prod, Complex.ofReal_prod]]
  have hsq : (∏ r : I, ((histHalfTurnSign s α (u r) : ℝ) : ℂ)) *
      (∏ r : I, ((histHalfTurnSign s α (u r) : ℝ) : ℂ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun r _ => by rw [← Complex.ofReal_mul, histHalfTurnSign_sq, Complex.ofReal_one]
  have htr_conj : ((R * X * Rᴴ) * (R * gpProp A s t u * Rᴴ)).trace = gpVec A X s t u := by
    have hmul : (R * X * Rᴴ) * (R * gpProp A s t u * Rᴴ) = R * (X * gpProp A s t u) * Rᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Rᴴ R, hR2, Matrix.one_mul]
    rw [hmul, Matrix.trace_mul_cycle, hR2, Matrix.one_mul]; rfl
  rw [hRX, hRprop, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul] at htr_conj
  have htr_conj' : (ε : ℂ) * ((∏ r : I, ((histHalfTurnSign s α (u r) : ℝ) : ℂ)) * gpVec A X s t u) =
      gpVec A X s t u := htr_conj
  calc (∏ r : I, ((histHalfTurnSign s α (u r) : ℝ) : ℂ)) * gpVec A X s t u
      = (∏ r : I, ((histHalfTurnSign s α (u r) : ℝ) : ℂ)) *
          ((ε : ℂ) * ((∏ r : I, ((histHalfTurnSign s α (u r) : ℝ) : ℂ)) * gpVec A X s t u)) := by
          conv_lhs => rw [← htr_conj']
    _ = ((∏ r : I, ((histHalfTurnSign s α (u r) : ℝ) : ℂ)) *
          (∏ r : I, ((histHalfTurnSign s α (u r) : ℝ) : ℂ))) * ((ε : ℂ) * gpVec A X s t u) := by ring
    _ = (ε : ℂ) * gpVec A X s t u := by rw [hsq, one_mul]

/-! ### Part 2C: General `N`-Vertex, `mE`-Edge Cuttable Graph Wire Network & Exact Trotter Contraction -/

/-- State space of the `mE` split bridge wires (`bL e` left cells × `bR e` right cells per edge `e`). -/
abbrev BridgeIdx {mE : ℕ} (bL bR : Fin mE → ℕ) :=
  ∀ e : Fin mE, ChainIdx (bL e) × ChainIdx (bR e)

/-- Full state space `(∀ v : Fin N, ι v) × BridgeIdx bL bR` of an `N`-vertex, `mE`-edge wire graph. -/
abbrev GraphNetIdx {N mE : ℕ} (ι : Fin N → Type*) (bL bR : Fin mE → ℕ) :=
  (∀ v : Fin N, ι v) × BridgeIdx bL bR

instance instDecidableEqBridgeIdx {mE : ℕ} (bL bR : Fin mE → ℕ) :
    DecidableEq (BridgeIdx bL bR) := fun f g => Fintype.decidablePiFintype f g

instance instDecidableEqGraphNetIdx {N mE : ℕ} (ι : Fin N → Type*)
    [∀ v, DecidableEq (ι v)] (bL bR : Fin mE → ℕ) :
    DecidableEq (GraphNetIdx ι bL bR) := instDecidableEqProd

/-- Decoupled base Hamiltonian `∑_v H_v + ∑_e (cellSumHam (bL e) + cellSumHam (bR e))` on `GraphNetIdx`. -/
def graphCellHam {N mE : ℕ} {src dst : Fin mE → Fin N}
    {ι : Fin N → Type*} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (V : ∀ v : Fin N, GraphPiece (ι v) (Inc src dst v))
    (bL bR : Fin mE → ℕ) :
    Matrix (GraphNetIdx ι bL bR) (GraphNetIdx ι bL bR) ℂ :=
  kronSum (piSumDep (fun v => (V v).H))
    (piSumDep (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e))
      (fun e => kronSum (cellSumHam (bL e)) (cellSumHam (bR e))))

lemma graphCellHam_isHermitian {N mE : ℕ} {src dst : Fin mE → Fin N}
    {ι : Fin N → Type*} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (V : ∀ v : Fin N, GraphPiece (ι v) (Inc src dst v))
    (bL bR : Fin mE → ℕ) :
    (graphCellHam V bL bR).IsHermitian :=
  kronSum_isHermitian (piSumDep_isHermitian fun v => (V v).hH)
    (piSumDep_isHermitian fun e => kronSum_isHermitian (cellSumHam_isHermitian (bL e)) (cellSumHam_isHermitian (bR e)))

/-- Half-edge bridge tip operator: `false` (source) attaches to left tip of cell `0` of `bL e`;
    `true` (target) attaches to right tip of cell `bR e - 1` of `bR e`. -/
def bridgeHalfTipOp {mE : ℕ} (bL bR : Fin mE → ℕ) (hbL : ∀ e, 1 ≤ bL e) (hbR : ∀ e, 1 ≤ bR e)
    (e : Fin mE) (side : Bool) (β : Fin 3) :
    Matrix (ChainIdx (bL e) × ChainIdx (bR e)) (ChainIdx (bL e) × ChainIdx (bR e)) ℂ :=
  match side with
  | false => cellOpAt (bL e) ⟨0, hbL e⟩ (leftTipOp β) ⊗ₖ (1 : Matrix (ChainIdx (bR e)) (ChainIdx (bR e)) ℂ)
  | true => (1 : Matrix (ChainIdx (bL e)) (ChainIdx (bL e)) ℂ) ⊗ₖ
      cellOpAt (bR e) ⟨bR e - 1, by have := hbR e; omega⟩ (rightTipOp β)

/-- Half-edge bridge Trotter expansion operator `A_0 = 1`, `A_α = i √τ bridgeHalfTipOp`. -/
def bridgeHalfTipA {mE : ℕ} (bL bR : Fin mE → ℕ) (hbL : ∀ e, 1 ≤ bL e) (hbR : ∀ e, 1 ≤ bR e)
    (τ : ℝ) (e : Fin mE) (side : Bool) (a : Fin 4) :
    Matrix (ChainIdx (bL e) × ChainIdx (bR e)) (ChainIdx (bL e) × ChainIdx (bR e)) ℂ :=
  match side with
  | false => cellOpAt (bL e) ⟨0, hbL e⟩ (leftTipA τ a) ⊗ₖ (1 : Matrix (ChainIdx (bR e)) (ChainIdx (bR e)) ℂ)
  | true => (1 : Matrix (ChainIdx (bL e)) (ChainIdx (bL e)) ℂ) ⊗ₖ
      cellOpAt (bR e) ⟨bR e - 1, by have := hbR e; omega⟩ (rightTipA τ a)

/-- Junction bond at incident half-edge `p : Inc src dst v` connecting `(V v).tip p` to the
    corresponding end of edge `p.1.1`'s bridge. -/
def graphJuncBond {N mE : ℕ} {src dst : Fin mE → Fin N}
    {ι : Fin N → Type*} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (V : ∀ v : Fin N, GraphPiece (ι v) (Inc src dst v))
    (bL bR : Fin mE → ℕ) (hbL : ∀ e, 1 ≤ bL e) (hbR : ∀ e, 1 ≤ bR e)
    (v : Fin N) (p : Inc src dst v) :
    Matrix (GraphNetIdx ι bL bR) (GraphNetIdx ι bL bR) ℂ :=
  ∑ β : Fin 3,
    piOpAt (κ := ι) v ((V v).tip p β) ⊗ₖ
      piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) p.1.1
        (bridgeHalfTipOp bL bR hbL hbR p.1.1 p.1.2 β)

/-- Internal connector bond inside the left half `bL e` of bridge `e`. -/
def graphLeftBridgeBond {N mE : ℕ} {ι : Fin N → Type*} [∀ v, DecidableEq (ι v)]
    (bL bR : Fin mE → ℕ) (e : Fin mE) (j : Fin (bL e - 1)) :
    Matrix (GraphNetIdx ι bL bR) (GraphNetIdx ι bL bR) ℂ :=
  (1 : Matrix (∀ v : Fin N, ι v) (∀ v : Fin N, ι v) ℂ) ⊗ₖ
    piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e
      (chainConnector (bL e) ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ ⊗ₖ
        (1 : Matrix (ChainIdx (bR e)) (ChainIdx (bR e)) ℂ))

/-- Internal connector bond inside the right half `bR e` of bridge `e`. -/
def graphRightBridgeBond {N mE : ℕ} {ι : Fin N → Type*} [∀ v, DecidableEq (ι v)]
    (bL bR : Fin mE → ℕ) (e : Fin mE) (j : Fin (bR e - 1)) :
    Matrix (GraphNetIdx ι bL bR) (GraphNetIdx ι bL bR) ℂ :=
  (1 : Matrix (∀ v : Fin N, ι v) (∀ v : Fin N, ι v) ℂ) ⊗ₖ
    piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e
      ((1 : Matrix (ChainIdx (bL e)) (ChainIdx (bL e)) ℂ) ⊗ₖ
        chainConnector (bR e) ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩)

/-- Middle bridge bond joining cell `bL e - 1` of the left half to cell `0` of the right half
    (present iff edge `e` is intact, `x e = true`). -/
def graphMidBridgeBond {N mE : ℕ} {ι : Fin N → Type*} [∀ v, DecidableEq (ι v)]
    (bL bR : Fin mE → ℕ) (hbL : ∀ e, 1 ≤ bL e) (hbR : ∀ e, 1 ≤ bR e) (e : Fin mE) :
    Matrix (GraphNetIdx ι bL bR) (GraphNetIdx ι bL bR) ℂ :=
  (1 : Matrix (∀ v : Fin N, ι v) (∀ v : Fin N, ι v) ℂ) ⊗ₖ
    piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e
      (∑ β : Fin 3,
        cellOpAt (bL e) ⟨bL e - 1, by have := hbL e; omega⟩ (rightTipOp β) ⊗ₖ
        cellOpAt (bR e) ⟨0, hbR e⟩ (leftTipOp β))

/-- Complete ordered list of connector bonds for the cuttable `N`-vertex, `mE`-edge wire network
    with intact/cut indicator `x : Fin mE → Bool`:
    1. All vertex-bridge junction bonds grouped by vertex `v` in canonical `gpOrd` order;
    2. All per-edge internal bridge bonds (`bL`, optional middle bond if `x e = true`, and `bR`). -/
def graphBondList {N mE : ℕ} {src dst : Fin mE → Fin N}
    {ι : Fin N → Type*} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (V : ∀ v : Fin N, GraphPiece (ι v) (Inc src dst v))
    (bL bR : Fin mE → ℕ) (hbL : ∀ e, 1 ≤ bL e) (hbR : ∀ e, 1 ≤ bR e)
    (x : Fin mE → Bool) :
    List (Matrix (GraphNetIdx ι bL bR) (GraphNetIdx ι bL bR) ℂ) :=
  ((List.finRange N).flatMap fun v =>
    (List.finRange (Fintype.card (Inc src dst v))).map fun k =>
      graphJuncBond V bL bR hbL hbR v (gpOrd (Inc src dst v) k)) ++
  ((List.finRange mE).flatMap fun e =>
    ((List.finRange (bL e - 1)).map (graphLeftBridgeBond (ι := ι) bL bR e)) ++
    (if x e then [graphMidBridgeBond (ι := ι) bL bR hbL hbR e] else []) ++
    ((List.finRange (bR e - 1)).map (graphRightBridgeBond (ι := ι) bL bR e)))

/-- Full cuttable graph wire Hamiltonian `H_graph(x) = graphCellHam + (graphBondList x).sum`. -/
def graphNetHam {N mE : ℕ} {src dst : Fin mE → Fin N}
    {ι : Fin N → Type*} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (V : ∀ v : Fin N, GraphPiece (ι v) (Inc src dst v))
    (bL bR : Fin mE → ℕ) (hbL : ∀ e, 1 ≤ bL e) (hbR : ∀ e, 1 ≤ bR e)
    (x : Fin mE → Bool) :
    Matrix (GraphNetIdx ι bL bR) (GraphNetIdx ι bL bR) ℂ :=
  graphCellHam V bL bR + (graphBondList V bL bR hbL hbR x).sum

/-- One first-order Trotter step `P_step(x, τ)` of `graphNetHam`. -/
def graphPstep {N mE : ℕ} {src dst : Fin mE → Fin N}
    {ι : Fin N → Type*} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (V : ∀ v : Fin N, GraphPiece (ι v) (Inc src dst v))
    (bL bR : Fin mE → ℕ) (hbL : ∀ e, 1 ≤ bL e) (hbR : ∀ e, 1 ≤ bR e)
    (x : Fin mE → Bool) (τ : ℝ) :
    Matrix (GraphNetIdx ι bL bR) (GraphNetIdx ι bL bR) ℂ :=
  hermExp (graphCellHam_isHermitian V bL bR) τ *
    ((graphBondList V bL bR hbL hbR x).map fun B =>
      (1 : Matrix (GraphNetIdx ι bL bR) (GraphNetIdx ι bL bR) ℂ) - (τ : ℂ) • B).prod

/-- Exact real wire transfer matrix `W_e(x_e)` on `HistIdx s`:
    - `x e = true` (intact): `(transferMat s t) ^ (bL e + bR e)`;
    - `x e = false` (cut): `NetworkContraction.outerR ((transferMat s t) ^ (bL e) *ᵥ freeEndVec s) ((transferMat s t) ^ (bR e) *ᵥ freeEndVec s)`. -/
def graphWireMat {mE : ℕ} (bL bR : Fin mE → ℕ) (x : Fin mE → Bool) (s : ℕ) (t : ℝ) :
    Fin mE → Matrix (HistIdx s) (HistIdx s) ℝ :=
  fun e =>
    if x e then (transferMat s t) ^ (bL e + bR e)
    else NetworkContraction.outerR
      ((transferMat s t) ^ (bL e) *ᵥ freeEndVec s) ((transferMat s t) ^ (bR e) *ᵥ freeEndVec s)

private lemma piOpAt_isHermitian_local {p : ℕ} {κ : Fin p → Type*} [∀ r, DecidableEq (κ r)]
    (r : Fin p) {A : Matrix (κ r) (κ r) ℂ} (hA : A.IsHermitian) :
    (piOpAt (κ := κ) r A).IsHermitian := by
  unfold Matrix.IsHermitian
  ext u v
  simp only [conjTranspose_apply, piOpAt, Matrix.of_apply]
  by_cases hall : ∀ j, j ≠ r → u j = v j
  · have hall' : ∀ j, j ≠ r → v j = u j := fun j hj => (hall j hj).symm
    rw [ite_eq_left hall', ite_eq_left hall]
    have h1 := congrFun (congrFun hA.eq (u r)) (v r)
    simpa [conjTranspose_apply] using h1
  · have hall' : ¬ ∀ j, j ≠ r → v j = u j := fun h => hall fun j hj => (h j hj).symm
    rw [ite_eq_right hall', ite_eq_right hall, star_zero]

private lemma kron_isHermitian_local {α β : Type*} {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  unfold Matrix.IsHermitian
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
  have ha := congrFun (congrFun hA.eq a₁) a₂
  have hb := congrFun (congrFun hB.eq b₁) b₂
  simp only [conjTranspose_apply] at ha hb
  rw [ha, hb]

private lemma piOpAt_one_local {p : ℕ} {κ : Fin p → Type*} [∀ r, DecidableEq (κ r)] (r : Fin p) :
    piOpAt (κ := κ) r (1 : Matrix (κ r) (κ r) ℂ) = 1 := by
  ext u v; simp only [piOpAt, Matrix.of_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_right huv]
    by_cases hall : ∀ j, j ≠ r → u j = v j
    · rw [ite_eq_left hall]
      have hne : u r ≠ v r := fun h => huv (funext fun j => if hj : j = r then hj ▸ h else hall j hj)
      rw [ite_eq_right hne]
    · rw [ite_eq_right hall]

private lemma piOpAt_smul_local {p : ℕ} {κ : Fin p → Type*} [∀ r, DecidableEq (κ r)]
    (r : Fin p) (c : ℂ) (M : Matrix (κ r) (κ r) ℂ) :
    piOpAt (κ := κ) r (c • M) = c • piOpAt (κ := κ) r M := by
  ext u v; simp only [piOpAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma cellOpAt_smul_local (m : ℕ) (i : Fin m) (c : ℂ) (M : Matrix CellIdx CellIdx ℂ) :
    cellOpAt m i (c • M) = c • cellOpAt m i M := by
  ext u v; simp only [cellOpAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma kron_finProd_local {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    ∀ {n : ℕ} (f : Fin n → Matrix α α ℂ) (g : Fin n → Matrix β β ℂ),
      finProd (fun i => f i ⊗ₖ g i) = finProd f ⊗ₖ finProd g
  | 0, _, _ => by simp [finProd_zero]
  | n + 1, f, g => by
    rw [finProd_succ, finProd_succ, finProd_succ, kron_finProd_local (fun i => f i.succ) (fun i => g i.succ),
      ← Matrix.mul_kronecker_mul]

private lemma piOpAt_finProd_local {p : ℕ} {κ : Fin p → Type*} [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)]
    (r : Fin p) : ∀ {n : ℕ} (f : Fin n → Matrix (κ r) (κ r) ℂ),
      finProd (fun j => piOpAt (κ := κ) r (f j)) = piOpAt (κ := κ) r (finProd f)
  | 0, _ => by rw [finProd_zero, finProd_zero, piOpAt_one_local]
  | n + 1, f => by
    rw [finProd_succ, finProd_succ, piOpAt_finProd_local r (fun j => f j.succ),
      piOpAt_eq_piKronDep, piOpAt_eq_piKronDep, piOpAt_eq_piKronDep, piKronDep_mul]
    congr 1; funext j; by_cases hj : j = r
    · subst hj; simp
    · simp [hj]

private lemma list_flatMap_prod_local {α M : Type*} [Monoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]

private lemma trace_kron_local {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) : (A ⊗ₖ B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]

lemma graphNetHam_isHermitian {N mE : ℕ} {src dst : Fin mE → Fin N}
    {ι : Fin N → Type*} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (V : ∀ v : Fin N, GraphPiece (ι v) (Inc src dst v))
    (bL bR : Fin mE → ℕ) (hbL : ∀ e, 1 ≤ bL e) (hbR : ∀ e, 1 ≤ bR e)
    (x : Fin mE → Bool) :
    (graphNetHam V bL bR hbL hbR x).IsHermitian := by
  have hlist : ∀ l : List (Matrix (GraphNetIdx ι bL bR) (GraphNetIdx ι bL bR) ℂ),
      (∀ B ∈ l, B.IsHermitian) → l.sum.IsHermitian := by
    intro l hl
    induction l with
    | nil => simp [Matrix.isHermitian_zero]
    | cons B tl ih =>
      rw [List.sum_cons]
      exact (hl B List.mem_cons_self).add (ih fun B' hB' => hl B' (List.mem_cons_of_mem _ hB'))
  have hsum3_herm : ∀ (f : Fin 3 → Matrix (GraphNetIdx ι bL bR) (GraphNetIdx ι bL bR) ℂ),
      (∀ β, (f β).IsHermitian) → (∑ β : Fin 3, f β).IsHermitian := fun f hf => by
    rw [Fin.sum_univ_three]; exact ((hf 0).add (hf 1)).add (hf 2)
  have hcc_herm : ∀ (m : ℕ) (i j : Fin m), (chainConnector m i j).IsHermitian := fun m i j => by
    unfold chainConnector
    rw [Fin.sum_univ_three]
    have h1 : ∀ β : Fin 3, (cellOpAt m i (rightTipOp β) * cellOpAt m j (leftTipOp β)).IsHermitian := fun β => by
      by_cases hij : i = j
      · subst hij
        rw [cellOpAt_eq_chainKron, cellOpAt_eq_chainKron, chainKron_mul]
        have hcomm : rightTipOp β * leftTipOp β = leftTipOp β * rightTipOp β := by
          unfold rightTipOp leftTipOp
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
          simp only [Matrix.one_mul, Matrix.mul_one]
        rw [Matrix.IsHermitian, chainKron_conjTranspose]
        congr 1; funext k
        by_cases hk : k = i
        · subst hk; simp [conjTranspose_mul, (leftTipOp_isHermitian β).eq, (rightTipOp_isHermitian β).eq, hcomm]
        · simp [hk]
      · rw [cellOpAt_eq_chainKron, cellOpAt_eq_chainKron, chainKron_mul, Matrix.IsHermitian, chainKron_conjTranspose]
        congr 1; funext k
        by_cases hki : k = i
        · subst hki; simp [hij, (rightTipOp_isHermitian β).eq]
        · by_cases hkj : k = j
          · subst hkj; simp [hki, (leftTipOp_isHermitian β).eq]
          · simp [hki, hkj]
    exact ((h1 0).add (h1 1)).add (h1 2)
  refine (graphCellHam_isHermitian V bL bR).add (hlist _ fun B hB => ?_)
  unfold graphBondList at hB
  rcases List.mem_append.mp hB with hJ | hW
  · rcases List.mem_flatMap.mp hJ with ⟨v, _, hJv⟩
    rcases List.mem_map.mp hJv with ⟨k, _, rfl⟩
    refine hsum3_herm _ fun β => kron_isHermitian_local (piOpAt_isHermitian_local v ((V v).htip _ β))
      (piOpAt_isHermitian_local _ ?_)
    unfold bridgeHalfTipOp
    cases (gpOrd (Inc src dst v) k).1.2
    · exact kron_isHermitian_local (cellOpAt_isHermitian (leftTipOp_isHermitian β)) Matrix.isHermitian_one
    · exact kron_isHermitian_local Matrix.isHermitian_one (cellOpAt_isHermitian (rightTipOp_isHermitian β))
  · rcases List.mem_flatMap.mp hW with ⟨e, _, hWe⟩
    rcases List.mem_append.mp hWe with hLM | hR
    · rcases List.mem_append.mp hLM with hL | hM
      · rcases List.mem_map.mp hL with ⟨j, _, rfl⟩
        exact kron_isHermitian_local Matrix.isHermitian_one
          (piOpAt_isHermitian_local e (kron_isHermitian_local (hcc_herm _ _ _) Matrix.isHermitian_one))
      · by_cases hxe : x e = true
        · simp only [hxe, ↓reduceIte, List.mem_singleton] at hM; subst hM
          refine kron_isHermitian_local Matrix.isHermitian_one (piOpAt_isHermitian_local e ?_)
          rw [Fin.sum_univ_three]
          have h1 : ∀ β : Fin 3,
              (cellOpAt (bL e) ⟨bL e - 1, by have := hbL e; omega⟩ (rightTipOp β) ⊗ₖ
               cellOpAt (bR e) ⟨0, hbR e⟩ (leftTipOp β)).IsHermitian := fun β =>
            kron_isHermitian_local (cellOpAt_isHermitian (rightTipOp_isHermitian β))
              (cellOpAt_isHermitian (leftTipOp_isHermitian β))
          exact ((h1 0).add (h1 1)).add (h1 2)
        · simp [hxe] at hM
    · rcases List.mem_map.mp hR with ⟨j, _, rfl⟩
      exact kron_isHermitian_local Matrix.isHermitian_one
        (piOpAt_isHermitian_local e (kron_isHermitian_local Matrix.isHermitian_one (hcc_herm _ _ _)))

/-! #### Private Helpers for Exact Multi-Vertex Trotter Contraction -/

/-- Middle-bond label type (`Fin 4` if intact, `Fin 1` if cut): automatically `Fintype` with zero `cast`s! -/
private abbrev MidCode (b : Bool) := Fin (if b then 4 else 1)

private def midCodeToFin4 {b : Bool} (a : MidCode b) : Fin 4 :=
  ⟨a.val, by
    cases b
    · have h : a.val < 1 := a.isLt; omega
    · exact a.isLt⟩

private lemma midCodeToFin4_false (a : MidCode false) : midCodeToFin4 a = 0 := by
  apply Fin.ext; dsimp [midCodeToFin4]; have := a.isLt; simp at this; omega

private lemma rightTipOp_comm_leftTipOp (β₁ β₂ : Fin 3) :
    rightTipOp β₁ * leftTipOp β₂ = leftTipOp β₂ * rightTipOp β₁ := by
  unfold rightTipOp leftTipOp
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

private lemma rightTipA_comm_leftTipA_local (τ : ℝ) (a₁ a₂ : Fin 4) :
    rightTipA τ a₁ * leftTipA τ a₂ = leftTipA τ a₂ * rightTipA τ a₁ := by
  fin_cases a₁ <;> fin_cases a₂ <;>
    simp [rightTipA, leftTipA, rightTipOp_comm_leftTipOp]

private lemma wire_open_seg_chainKron (m : ℕ) (hm : 1 ≤ m) (τ : ℝ)
    (a b : Fin 4) (w : Fin (m - 1) → Fin 4) :
    cellOpAt m ⟨0, hm⟩ (leftTipA τ a) *
      finProd (fun j : Fin (m - 1) =>
        cellOpAt m ⟨j.val, by omega⟩ (rightTipA τ (w j)) *
          cellOpAt m ⟨j.val + 1, by omega⟩ (leftTipA τ (w j))) *
      cellOpAt m ⟨m - 1, by omega⟩ (rightTipA τ b) =
    chainKron m (fun i =>
      leftTipA τ (if h0 : i.val = 0 then a else w ⟨i.val - 1, by omega⟩) *
        rightTipA τ (if hk : i.val < m - 1 then w ⟨i.val, hk⟩ else b)) := by
  simp_rw [cellOpAt_eq_chainKron, chainKron_mul]
  rw [chainKron_finProd, chainKron_mul, chainKron_mul]
  congr 1; funext i
  have hfin_comm : ∀ {n : ℕ} (f g : Fin n → Matrix CellIdx CellIdx ℂ),
      (∀ i j, f i * g j = g j * f i) → finProd (fun i => f i * g i) = finProd f * finProd g := by
    intro n f g hc; induction n with
    | zero => simp [finProd_zero]
    | succ n ih =>
      rw [finProd_succ, finProd_succ, finProd_succ,
        ih (fun i => f i.succ) (fun i => g i.succ) (fun i j => hc i.succ j.succ)]
      have hcp : ∀ {k : ℕ} (x : Matrix CellIdx CellIdx ℂ) (h : Fin k → Matrix CellIdx CellIdx ℂ),
          (∀ i, h i * x = x * h i) → finProd h * x = x * finProd h := by
        intro k x h hh; induction k with
        | zero => simp [finProd_zero]
        | succ k ihk =>
          rw [finProd_succ, mul_assoc, ihk (fun i => h i.succ) (fun i => hh i.succ), ← mul_assoc, hh 0, mul_assoc]
      have hg0 := hcp (g 0) (fun i => f i.succ) (fun i => hc i.succ 0)
      calc f 0 * g 0 * (finProd (fun i : Fin n => f i.succ) * finProd (fun i : Fin n => g i.succ))
          = f 0 * (g 0 * finProd (fun i : Fin n => f i.succ)) * finProd (fun i : Fin n => g i.succ) := by simp [mul_assoc]
        _ = f 0 * (finProd (fun i : Fin n => f i.succ) * g 0) * finProd (fun i : Fin n => g i.succ) := by rw [← hg0]
        _ = f 0 * finProd (fun i : Fin n => f i.succ) * (g 0 * finProd (fun i : Fin n => g i.succ)) := by simp [mul_assoc]
  have hsingle : ∀ {n : ℕ} (j0 : Fin n) (x : Matrix CellIdx CellIdx ℂ),
      finProd (fun j : Fin n => if j = j0 then x else 1) = x := by
    intro n j0 x; induction n with
    | zero => exact Fin.elim0 j0
    | succ n ih =>
      rw [finProd_succ]
      refine Fin.cases ?_ ?_ j0
      · simp only [↓reduceIte]
        have hrest : (fun i : Fin n => if i.succ = (0 : Fin (n + 1)) then x else 1) = fun _ => 1 := by
          funext i; simp [Fin.succ_ne_zero]
        rw [hrest, finProd_const, one_pow, mul_one]
      · intro j0'
        rw [ite_eq_right (Fin.succ_ne_zero j0').symm, one_mul]
        have hsub : (fun i : Fin n => if i.succ = j0'.succ then x else 1) =
            (fun i : Fin n => if i = j0' then x else 1) := by funext i; simp [Fin.succ_inj]
        rw [hsub, ih j0']
  rw [hfin_comm _ _ fun j1 j2 => by simp only [Function.update_apply]; split_ifs <;> simp [rightTipA_comm_leftTipA_local]]
  have hR : finProd (fun j : Fin (m - 1) =>
      Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
        ⟨j.val, by omega⟩ (rightTipA τ (w j)) i) =
      rightTipA τ (if hk : i.val < m - 1 then w ⟨i.val, hk⟩ else 0) := by
    by_cases hi : i.val < m - 1
    · let j0 : Fin (m - 1) := ⟨i.val, hi⟩
      have heq : (fun j : Fin (m - 1) =>
          Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
            ⟨j.val, by omega⟩ (rightTipA τ (w j)) i) =
          (fun j : Fin (m - 1) => if j = j0 then rightTipA τ (w j0) else 1) := by
        funext j; by_cases hj : j = j0
        · subst hj; simp [j0]
        · have hne : i ≠ ⟨j.val, by omega⟩ := fun h => hj (Fin.ext (by simp [j0, h]))
          simp [hj, Function.update, hne]
      rw [heq, hsingle, dite_eq_left hi]
    · have h1 : (fun j : Fin (m - 1) =>
          Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
            ⟨j.val, by omega⟩ (rightTipA τ (w j)) i) = fun _ => 1 := by
        funext j
        have hne : i ≠ ⟨j.val, by omega⟩ := fun h =>
          hi (by have := congrArg Fin.val h; exact lt_of_eq_of_lt this j.isLt)
        simp [Function.update, hne]
      rw [h1, finProd_const, one_pow, dite_eq_right hi]; rfl
  have hL : finProd (fun j : Fin (m - 1) =>
      Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
        ⟨j.val + 1, by omega⟩ (leftTipA τ (w j)) i) =
      leftTipA τ (if h0 : i.val = 0 then 0 else w ⟨i.val - 1, by omega⟩) := by
    by_cases hi0 : i.val = 0
    · have h1 : (fun j : Fin (m - 1) =>
          Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
            ⟨j.val + 1, by omega⟩ (leftTipA τ (w j)) i) = fun _ => 1 := by
        funext j
        have hne : i ≠ ⟨j.val + 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; simp at this; omega
        simp [Function.update, hne]
      rw [h1, finProd_const, one_pow, dite_eq_left hi0]; rfl
    · let j0 : Fin (m - 1) := ⟨i.val - 1, by omega⟩
      have heq : (fun j : Fin (m - 1) =>
          Function.update (fun _ : Fin m => (1 : Matrix CellIdx CellIdx ℂ))
            ⟨j.val + 1, by omega⟩ (leftTipA τ (w j)) i) =
          (fun j : Fin (m - 1) => if j = j0 then leftTipA τ (w j0) else 1) := by
        funext j; by_cases hj : j = j0
        · subst hj
          have hEq : i = ⟨j0.val + 1, by omega⟩ := Fin.ext (by simp [j0]; omega)
          rw [ite_eq_left rfl, hEq, Function.update_self]
        · have hne : i ≠ ⟨j.val + 1, by omega⟩ := fun h => hj (Fin.ext (by
            have := congrArg Fin.val h; simp [j0] at this ⊢; omega))
          simp [hj, Function.update, hne]
      rw [heq, hsingle, dite_eq_right hi0]
  have hL0 : leftTipA τ 0 = 1 := rfl
  have hR0 : rightTipA τ 0 = 1 := rfl
  rw [hR, hL, rightTipA_comm_leftTipA_local]
  by_cases h0 : i.val = 0 <;> by_cases hk : i.val < m - 1
  · have hEq0 : i = ⟨0, hm⟩ := Fin.ext h0
    have hneEnd : i ≠ ⟨m - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
    rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left hk, dite_eq_left hk,
      Function.update_of_ne hneEnd, Function.update_apply, ite_eq_left hEq0]
    simp only [hL0, Matrix.one_mul, Matrix.mul_one]
  · have hEq0 : i = ⟨0, hm⟩ := Fin.ext h0
    have hEqEnd : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
    rw [dite_eq_left h0, dite_eq_left h0, dite_eq_right hk, dite_eq_right hk,
      Function.update_apply, ite_eq_left hEq0, Function.update_apply, ite_eq_left hEqEnd]
    simp only [hL0, hR0, Matrix.mul_one]
  · have hne0 : i ≠ ⟨0, hm⟩ := fun h => h0 (congrArg Fin.val h)
    have hneEnd : i ≠ ⟨m - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
    rw [Function.update_of_ne hne0, Function.update_of_ne hneEnd, dite_eq_right h0, dite_eq_right h0,
      dite_eq_left hk, dite_eq_left hk]
    simp only [Matrix.one_mul, Matrix.mul_one]
  · have hne0 : i ≠ ⟨0, hm⟩ := fun h => h0 (congrArg Fin.val h)
    have hEqEnd : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
    rw [Function.update_of_ne hne0, dite_eq_right h0, dite_eq_right h0,
      dite_eq_right hk, dite_eq_right hk, Function.update_apply, ite_eq_left hEqEnd]
    simp only [hR0, Matrix.one_mul, Matrix.mul_one]

set_option backward.isDefEq.respectTransparency false in
private lemma openSeg_trotter_succ (s k : ℕ) (t : ℝ) (u v : HistIdx s) :
    let τ := t / (s : ℝ)
    (∑ w : Fin k → HistIdx s,
      (finProd fun ℓ : Fin s =>
        chainKron (k + 1) fun i =>
          cellProp τ *
            leftTipA τ (if h0 : i.val = 0 then u ℓ else w ⟨i.val - 1, by omega⟩ ℓ) *
            rightTipA τ (if hk : i.val < k then w ⟨i.val, hk⟩ ℓ else v ℓ)).trace) =
    (((transferMat s t ^ (k + 1)) u v : ℝ) : ℂ) := by
  intro τ
  have htr : ∀ w : Fin k → HistIdx s,
      (finProd fun ℓ : Fin s =>
        chainKron (k + 1) fun i =>
          cellProp τ *
            leftTipA τ (if h0 : i.val = 0 then u ℓ else w ⟨i.val - 1, by omega⟩ ℓ) *
            rightTipA τ (if hk : i.val < k then w ⟨i.val, hk⟩ ℓ else v ℓ)).trace =
      ∏ i : Fin (k + 1),
        transferMatC s t
          (if h0 : i.val = 0 then u else w ⟨i.val - 1, by omega⟩)
          (if hk : i.val < k then w ⟨i.val, hk⟩ else v) := fun w => by
    rw [chainKron_finProd, chainKron_trace]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold transferMatC
    refine congrArg Matrix.trace (finProd_congr fun ℓ => ?_)
    dsimp only [τ]
    by_cases h0 : i.val = 0 <;> by_cases hk : i.val < k
    · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left hk, dite_eq_left hk]
    · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_right hk, dite_eq_right hk]
    · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left hk, dite_eq_left hk]
    · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right hk, dite_eq_right hk]
  simp_rw [htr]
  have hpow : ∀ n : ℕ, ∀ (a b : HistIdx s),
      (∑ w : Fin n → HistIdx s,
        ∏ i : Fin (n + 1),
          transferMatC s t
            (if h0 : i.val = 0 then a else w ⟨i.val - 1, by omega⟩)
            (if hk : i.val < n then w ⟨i.val, hk⟩ else b)) =
      ((transferMatC s t) ^ (n + 1)) a b := by
    intro n; induction n with
    | zero =>
      intro a b
      have huniv : (Finset.univ : Finset (Fin 0 → HistIdx s)) = {Fin.elim0} := by
        ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
      rw [huniv, Finset.sum_singleton, Fin.prod_univ_one, pow_one]
      have h0 : (0 : Fin 1).val = 0 := rfl
      have hlt : ¬ (0 : Fin 1).val < 0 := Nat.not_lt_zero 0
      rw [dite_eq_left h0, dite_eq_right hlt]
    | succ n ih =>
      intro a b
      let eSplit : (Fin (n + 1) → HistIdx s) ≃ HistIdx s × (Fin n → HistIdx s) :=
        { toFun := fun w => (w ⟨n, Nat.lt_succ_self n⟩, fun j => w ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
          invFun := fun ⟨x, w'⟩ j => if h : j.val < n then w' ⟨j.val, h⟩ else x
          left_inv := fun w => by
            funext j; dsimp only; split_ifs with h
            · rfl
            · congr 1; exact Fin.ext (by dsimp; omega)
          right_inv := fun ⟨x, w'⟩ => by
            apply Prod.ext
            · simp
            · funext j; simp [j.isLt] }
      rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type, pow_succ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← ih a x, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w' _ => ?_
      rw [Fin.prod_univ_castSucc]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hlt : i.val < n + 1 := i.isLt
        have hL : (if h0 : (i.castSucc : Fin (n + 2)).val = 0 then a
            else eSplit.symm (x, w') ⟨(i.castSucc : Fin (n + 2)).val - 1, by omega⟩) =
            (if h0 : i.val = 0 then a else w' ⟨i.val - 1, by omega⟩) := by
          simp only [Fin.val_castSucc]
          by_cases h0 : i.val = 0
          · rw [dite_eq_left h0, dite_eq_left h0]
          · rw [dite_eq_right h0, dite_eq_right h0]
            have hlt' : i.val - 1 < n := by omega
            change (if h : i.val - 1 < n then w' ⟨i.val - 1, h⟩ else x) = _
            rw [dite_eq_left hlt']
        have hR : (if hk : (i.castSucc : Fin (n + 2)).val < n + 1 then
              eSplit.symm (x, w') ⟨(i.castSucc : Fin (n + 2)).val, hk⟩ else b) =
            (if hk : i.val < n then w' ⟨i.val, hk⟩ else x) := by
          simp only [Fin.val_castSucc, dite_eq_left hlt]
          rfl
        rw [hL, hR]
      · have hlast : eSplit.symm (x, w') ⟨n, Nat.lt_succ_self n⟩ = x := by
          change (if h : n < n then w' ⟨n, h⟩ else x) = x
          rw [dite_eq_right (lt_irrefl n)]
        simp only [Fin.val_last, Nat.succ_ne_zero, ↓reduceDIte, lt_self_iff_false, Nat.add_sub_cancel, hlast]
  rw [hpow k u v]
  simpa only [Matrix.map_apply] using (congrFun (congrFun (transferMat_pow_coe s t (k + 1)) u) v).symm

private lemma openSeg_trotter_eq_transferMat_pow (s m : ℕ) (hm : 1 ≤ m) (t : ℝ)
    (u v : HistIdx s) :
    let τ := t / (s : ℝ)
    (∑ w : Fin (m - 1) → HistIdx s,
      (finProd fun ℓ : Fin s =>
        chainKron m fun i =>
          cellProp τ *
            leftTipA τ (if h0 : i.val = 0 then u ℓ else w ⟨i.val - 1, by omega⟩ ℓ) *
            rightTipA τ (if hk : i.val < m - 1 then w ⟨i.val, hk⟩ ℓ else v ℓ)).trace) =
    (((transferMat s t ^ m) u v : ℝ) : ℂ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact openSeg_trotter_succ s k t u v

private lemma finProd_snoc_local {M : Type*} [Monoid M] :
    ∀ {n : ℕ} (f : Fin (n + 1) → M),
      finProd f = finProd (fun i : Fin n => f i.castSucc) * f (Fin.last n)
  | 0, f => by simp [finProd_succ, finProd_zero]
  | n + 1, f => by
    rw [finProd_succ, finProd_snoc_local (fun i : Fin (n + 1) => f i.succ), ← mul_assoc]
    congr 1
    rw [finProd_succ]
    rfl

private lemma finProd_piOpAt_comm {p : ℕ} {κ : Fin p → Type*} [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)]
    (f : ∀ r : Fin p, Matrix (κ r) (κ r) ℂ) :
    finProd (fun r : Fin p => piOpAt (κ := κ) r (f r)) = piKronDep f := by
  simp_rw [piOpAt_eq_piKronDep]
  have hgen : ∀ (k : ℕ) (hk : k ≤ p),
      finProd (fun j : Fin k => piKronDep (κ := κ) (fun r =>
        if h : r = ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ then h ▸ f r else 1)) =
      piKronDep (κ := κ) (fun r => if r.val < k then f r else 1) := by
    intro k
    induction k with
    | zero =>
      intro _; simp only [finProd_zero, Nat.not_lt_zero, ↓reduceIte, piKronDep_one]
    | succ k ih =>
      intro hk
      rw [finProd_snoc_local]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega), piKronDep_mul]
      congr 1; funext r
      by_cases hr : r = ⟨k, hk⟩
      · subst hr; simp
      · have hrne : r.val ≠ k := fun h => hr (Fin.ext h)
        have hlt : (r.val < k) ↔ (r.val < k + 1) := by omega
        simp [hr, hlt]
  have h1 := hgen p le_rfl
  convert h1 using 1
  · refine finProd_congr fun j => ?_
    congr 1; funext r; by_cases h : r = j
    · subst h; simp
    · simp [h]
  · congr 1; funext r; simp [r.isLt]

private lemma sum_kronecker_local {α β γ : Type*} [Fintype γ]
    (f : γ → Matrix α α ℂ) (B : Matrix β β ℂ) :
    (∑ i : γ, f i) ⊗ₖ B = ∑ i : γ, f i ⊗ₖ B := by
  ext ⟨a, b⟩ ⟨a', b'⟩; simp [Matrix.kroneckerMap_apply, Finset.sum_mul]

private lemma kronecker_sum_local {α β γ : Type*} [Fintype γ]
    (A : Matrix α α ℂ) (g : γ → Matrix β β ℂ) :
    A ⊗ₖ (∑ i : γ, g i) = ∑ i : γ, A ⊗ₖ g i := by
  ext ⟨a, b⟩ ⟨a', b'⟩; simp [Matrix.kroneckerMap_apply, Finset.mul_sum]

private lemma graphLeftBridge_one_sub {N mE : ℕ} {ι : Fin N → Type*} [∀ v, DecidableEq (ι v)]
    (bL bR : Fin mE → ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (e : Fin mE) (j : Fin (bL e - 1)) :
    (1 : Matrix (GraphNetIdx ι bL bR) _ ℂ) - (τ : ℂ) • graphLeftBridgeBond (ι := ι) bL bR e j =
    (1 : Matrix (∀ v : Fin N, ι v) _ ℂ) ⊗ₖ
      piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e
        ((∑ a : Fin 4, cellOpAt (bL e) ⟨j.val, by omega⟩ (rightTipA τ a) *
          cellOpAt (bL e) ⟨j.val + 1, by omega⟩ (leftTipA τ a)) ⊗ₖ
          (1 : Matrix (ChainIdx (bR e)) _ ℂ)) := by
  rw [sum_connector_tipA (bL e) _ _ hτ]
  ext ⟨u, w⟩ ⟨u', w'⟩
  simp only [graphLeftBridgeBond, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, piOpAt, Matrix.of_apply, smul_eq_mul]
  by_cases hu : u = u' <;> by_cases hall : ∀ e', e' ≠ e → w e' = w' e'
  · subst hu; simp only [↓reduceIte, one_mul]
    rw [ite_eq_left hall, ite_eq_left hall]
    by_cases hw : w = w'
    · subst hw; simp
    · have hwe : w e ≠ w' e := fun h => hw (funext fun e' => if he' : e' = e then he' ▸ h else hall e' he')
      have hne_pair : ((u, w) : GraphNetIdx ι bL bR) ≠ (u, w') := fun h => hw (congrArg Prod.snd h)
      rw [ite_eq_right hne_pair]
      by_cases h2 : (w e).2 = (w' e).2
      · have h1 : (w e).1 ≠ (w' e).1 := fun h1 => hwe (Prod.ext h1 h2)
        rw [ite_eq_left h2, ite_eq_right h1]; ring
      · rw [ite_eq_right h2]; ring
  · subst hu
    have hne : w ≠ w' := fun h => hall fun e' _ => congrFun h e'
    have hne_pair : ((u, w) : GraphNetIdx ι bL bR) ≠ (u, w') := fun h => hne (congrArg Prod.snd h)
    rw [ite_eq_right hne_pair, ite_eq_right hall, ite_eq_right hall]; ring
  · have hne_pair : ((u, w) : GraphNetIdx ι bL bR) ≠ (u', w') := fun h => hu (congrArg Prod.fst h)
    rw [ite_eq_right hu, ite_eq_right hne_pair]; ring
  · have hne_pair : ((u, w) : GraphNetIdx ι bL bR) ≠ (u', w') := fun h => hu (congrArg Prod.fst h)
    rw [ite_eq_right hu, ite_eq_right hne_pair]; ring

private lemma graphRightBridge_one_sub {N mE : ℕ} {ι : Fin N → Type*} [∀ v, DecidableEq (ι v)]
    (bL bR : Fin mE → ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (e : Fin mE) (j : Fin (bR e - 1)) :
    (1 : Matrix (GraphNetIdx ι bL bR) _ ℂ) - (τ : ℂ) • graphRightBridgeBond (ι := ι) bL bR e j =
    (1 : Matrix (∀ v : Fin N, ι v) _ ℂ) ⊗ₖ
      piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e
        ((1 : Matrix (ChainIdx (bL e)) _ ℂ) ⊗ₖ
          (∑ a : Fin 4, cellOpAt (bR e) ⟨j.val, by omega⟩ (rightTipA τ a) *
            cellOpAt (bR e) ⟨j.val + 1, by omega⟩ (leftTipA τ a))) := by
  rw [sum_connector_tipA (bR e) _ _ hτ]
  ext ⟨u, w⟩ ⟨u', w'⟩
  simp only [graphRightBridgeBond, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, piOpAt, Matrix.of_apply, smul_eq_mul]
  by_cases hu : u = u' <;> by_cases hall : ∀ e', e' ≠ e → w e' = w' e'
  · subst hu; simp only [↓reduceIte, one_mul]
    rw [ite_eq_left hall, ite_eq_left hall]
    by_cases hw : w = w'
    · subst hw; simp
    · have hwe : w e ≠ w' e := fun h => hw (funext fun e' => if he' : e' = e then he' ▸ h else hall e' he')
      have hne_pair : ((u, w) : GraphNetIdx ι bL bR) ≠ (u, w') := fun h => hw (congrArg Prod.snd h)
      rw [ite_eq_right hne_pair]
      by_cases h1 : (w e).1 = (w' e).1
      · have h2 : (w e).2 ≠ (w' e).2 := fun h2 => hwe (Prod.ext h1 h2)
        rw [ite_eq_left h1, ite_eq_right h2]; ring
      · rw [ite_eq_right h1]; ring
  · subst hu
    have hne : w ≠ w' := fun h => hall fun e' _ => congrFun h e'
    have hne_pair : ((u, w) : GraphNetIdx ι bL bR) ≠ (u, w') := fun h => hne (congrArg Prod.snd h)
    rw [ite_eq_right hne_pair, ite_eq_right hall, ite_eq_right hall]; ring
  · have hne_pair : ((u, w) : GraphNetIdx ι bL bR) ≠ (u', w') := fun h => hu (congrArg Prod.fst h)
    rw [ite_eq_right hu, ite_eq_right hne_pair]; ring
  · have hne_pair : ((u, w) : GraphNetIdx ι bL bR) ≠ (u', w') := fun h => hu (congrArg Prod.fst h)
    rw [ite_eq_right hu, ite_eq_right hne_pair]; ring

private lemma graphMidBridge_one_sub {N mE : ℕ} {ι : Fin N → Type*} [∀ v, DecidableEq (ι v)]
    (bL bR : Fin mE → ℕ) (hbL : ∀ e, 1 ≤ bL e) (hbR : ∀ e, 1 ≤ bR e)
    {τ : ℝ} (hτ : 0 ≤ τ) (e : Fin mE) :
    (1 : Matrix (GraphNetIdx ι bL bR) _ ℂ) - (τ : ℂ) • graphMidBridgeBond (ι := ι) bL bR hbL hbR e =
    (1 : Matrix (∀ v : Fin N, ι v) _ ℂ) ⊗ₖ
      piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e
        (∑ a : Fin 4,
          cellOpAt (bL e) ⟨bL e - 1, by have := hbL e; omega⟩ (rightTipA τ a) ⊗ₖ
          cellOpAt (bR e) ⟨0, hbR e⟩ (leftTipA τ a)) := by
  have hsq : (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) * (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) = -(τ : ℂ) := by
    have hr : ((Real.sqrt τ : ℝ) : ℂ) * ((Real.sqrt τ : ℝ) : ℂ) = (τ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hτ]
    calc (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) * (Complex.I * ((Real.sqrt τ : ℝ) : ℂ))
        = (Complex.I * Complex.I) * (((Real.sqrt τ : ℝ) : ℂ) * ((Real.sqrt τ : ℝ) : ℂ)) := by ring
      _ = (-1) * (τ : ℂ) := by rw [Complex.I_mul_I, hr]
      _ = -(τ : ℂ) := by ring
  have hmid_sum : (∑ a : Fin 4,
        cellOpAt (bL e) ⟨bL e - 1, by have := hbL e; omega⟩ (rightTipA τ a) ⊗ₖ
        cellOpAt (bR e) ⟨0, hbR e⟩ (leftTipA τ a)) =
      1 - (τ : ℂ) • ∑ β : Fin 3,
        cellOpAt (bL e) ⟨bL e - 1, by have := hbL e; omega⟩ (rightTipOp β) ⊗ₖ
        cellOpAt (bR e) ⟨0, hbR e⟩ (leftTipOp β) := by
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, rightTipA, leftTipA, cellOpAt_one,
      Matrix.one_kronecker_one, cellOpAt_smul_local, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, hsq]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hmid_sum]
  ext ⟨u, w⟩ ⟨u', w'⟩
  simp only [graphMidBridgeBond, Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, piOpAt, Matrix.of_apply, smul_eq_mul]
  by_cases hu : u = u' <;> by_cases hall : ∀ e', e' ≠ e → w e' = w' e'
  · subst hu; simp only [↓reduceIte, one_mul]
    rw [ite_eq_left hall, ite_eq_left hall]
    by_cases hw : w = w'
    · subst hw; simp
    · have hwe : w e ≠ w' e := fun h => hw (funext fun e' => if he' : e' = e then he' ▸ h else hall e' he')
      have hne_pair : ((u, w) : GraphNetIdx ι bL bR) ≠ (u, w') := fun h => hw (congrArg Prod.snd h)
      rw [ite_eq_right hne_pair, ite_eq_right hwe]
  · subst hu
    have hne : w ≠ w' := fun h => hall fun e' _ => congrFun h e'
    have hne_pair : ((u, w) : GraphNetIdx ι bL bR) ≠ (u, w') := fun h => hne (congrArg Prod.snd h)
    rw [ite_eq_right hne_pair, ite_eq_right hall, ite_eq_right hall]; ring
  · have hne_pair : ((u, w) : GraphNetIdx ι bL bR) ≠ (u', w') := fun h => hu (congrArg Prod.fst h)
    rw [ite_eq_right hu, ite_eq_right hne_pair]; ring
  · have hne_pair : ((u, w) : GraphNetIdx ι bL bR) ≠ (u', w') := fun h => hu (congrArg Prod.fst h)
    rw [ite_eq_right hu, ite_eq_right hne_pair]; ring

private lemma sum_finProd_dep_local {R : Type*} [Semiring R] :
    ∀ {n : ℕ} {κ : Fin n → Type*} [∀ i, Fintype (κ i)]
      (F : ∀ i : Fin n, κ i → R),
      (∑ f : ∀ i : Fin n, κ i, finProd fun i => F i (f i)) =
      finProd fun i => ∑ a : κ i, F i a
  | 0, κ, _, _ => by
    have huniv : (Finset.univ : Finset (∀ i : Fin 0, κ i)) = {fun i => Fin.elim0 i} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
    rw [huniv, Finset.sum_singleton, finProd_zero, finProd_zero]
  | n + 1, κ, _, F => by
    let e : (∀ i : Fin (n + 1), κ i) ≃ κ 0 × (∀ i : Fin n, κ i.succ) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun ⟨a, g⟩ => Fin.cases a g
        left_inv := fun f => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, finProd_succ,
      ← sum_finProd_dep_local (fun i : Fin n => F i.succ), Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [finProd_succ]
    rfl

private lemma finProd_ite_single_local {M : Type*} [Monoid M] :
    ∀ {n : ℕ} (v₀ : Fin n) (x : M),
      finProd (fun v : Fin n => if v₀ = v then x else 1) = x
  | 0, v₀, _ => Fin.elim0 v₀
  | n + 1, v₀, x => by
    rw [finProd_succ]
    refine Fin.cases ?_ ?_ v₀
    · simp only [↓reduceIte]
      have hrest : (fun i : Fin n => if (0 : Fin (n + 1)) = i.succ then x else 1) = fun _ => 1 := by
        funext i; exact ite_eq_right (Fin.succ_ne_zero i).symm
      rw [hrest, finProd_const, one_pow, mul_one]
    · intro v₀'
      rw [ite_eq_right (Fin.succ_ne_zero v₀'), one_mul]
      have hsub : (fun i : Fin n => if v₀'.succ = i.succ then x else 1) =
          (fun i : Fin n => if v₀' = i then x else 1) := by
        funext i; simp [Fin.succ_inj]
      rw [hsub, finProd_ite_single_local v₀' x]

set_option backward.isDefEq.respectTransparency false in
/-- One-step Trotter expansion of `graphPstep V bL bR hbL hbR x τ` into a sum over step configurations
    `(η, wM, wL, wR)` using `MidCode (x e) = Fin (if x e then 4 else 1)`. -/
private lemma graphPstep_expand {N mE : ℕ} {src dst : Fin mE → Fin N}
    {ι : Fin N → Type*} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (V : ∀ v : Fin N, GraphPiece (ι v) (Inc src dst v))
    (bL bR : Fin mE → ℕ) (hbL : ∀ e, 1 ≤ bL e) (hbR : ∀ e, 1 ≤ bR e)
    (x : Fin mE → Bool) {τ : ℝ} (hτ : 0 ≤ τ) :
    graphPstep V bL bR hbL hbR x τ =
      ∑ η : Fin mE → Fin 4 × Fin 4,
      ∑ wM : ∀ e : Fin mE, MidCode (x e),
      ∑ wL : ∀ e : Fin mE, Fin (bL e - 1) → Fin 4,
      ∑ wR : ∀ e : Fin mE, Fin (bR e - 1) → Fin 4,
        piKronDep (κ := ι) (fun v =>
          hermExp (V v).hH τ *
            finProd (fun k : Fin (Fintype.card (Inc src dst v)) =>
              tipAOp (V v).toTimeRevPiece τ k
                (restrictAt src dst η v (gpOrd (Inc src dst v) k)))) ⊗ₖ
        piKronDep (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) (fun e =>
          chainKron (bL e) (fun i =>
            cellProp τ *
              leftTipA τ (if h0 : i.val = 0 then (η e).1 else wL e ⟨i.val - 1, by omega⟩) *
              rightTipA τ (if hk : i.val < bL e - 1 then wL e ⟨i.val, hk⟩ else midCodeToFin4 (wM e))) ⊗ₖ
          chainKron (bR e) (fun i =>
            cellProp τ *
              leftTipA τ (if h0 : i.val = 0 then midCodeToFin4 (wM e) else wR e ⟨i.val - 1, by omega⟩) *
              rightTipA τ (if hk : i.val < bR e - 1 then wR e ⟨i.val, hk⟩ else (η e).2))) := by
  have hsq : (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) * (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) = -(τ : ℂ) := by
    have hr : ((Real.sqrt τ : ℝ) : ℂ) * ((Real.sqrt τ : ℝ) : ℂ) = (τ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hτ]
    calc (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) * (Complex.I * ((Real.sqrt τ : ℝ) : ℂ))
        = (Complex.I * Complex.I) * (((Real.sqrt τ : ℝ) : ℂ) * ((Real.sqrt τ : ℝ) : ℂ)) := by ring
      _ = (-1) * (τ : ℂ) := by rw [Complex.I_mul_I, hr]
      _ = -(τ : ℂ) := by ring
  -- 1. Factor `hermExp (graphCellHam)`.
  have hE0 : hermExp (graphCellHam_isHermitian V bL bR) τ =
      piKronDep (κ := ι) (fun v => hermExp (V v).hH τ) ⊗ₖ
      piKronDep (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) (fun e =>
        chainKron (bL e) (fun _ => cellProp τ) ⊗ₖ chainKron (bR e) (fun _ => cellProp τ)) := by
    unfold graphCellHam
    rw [hermExp_kronSum (piSumDep_isHermitian fun v => (V v).hH)
          (piSumDep_isHermitian fun e => kronSum_isHermitian (cellSumHam_isHermitian (bL e)) (cellSumHam_isHermitian (bR e))),
        hermExp_piSumDep (fun v => (V v).hH),
        hermExp_piSumDep (fun e => kronSum_isHermitian (cellSumHam_isHermitian (bL e)) (cellSumHam_isHermitian (bR e)))]
    congr 1; congr 1; funext e
    rw [hermExp_kronSum (cellSumHam_isHermitian (bL e)) (cellSumHam_isHermitian (bR e))]
    have hcell : ∀ m : ℕ, hermExp (cellSumHam_isHermitian m) τ = chainKron m (fun _ => cellProp τ) := fun m =>
      hermExp_piSumDep (κ := fun _ : Fin m => CellIdx) (fun _ => cellHam_isHermitian) τ
    rw [hcell (bL e), hcell (bR e)]
  -- 2. Expand each single junction bond `(1 - τ • graphJuncBond v p)` over `a : Fin 4`.
  have hJ_one : ∀ (v : Fin N) (k : Fin (Fintype.card (Inc src dst v))),
      (1 : Matrix (GraphNetIdx ι bL bR) (GraphNetIdx ι bL bR) ℂ) -
        (τ : ℂ) • graphJuncBond V bL bR hbL hbR v (gpOrd (Inc src dst v) k) =
      ∑ a : Fin 4,
        piOpAt (κ := ι) v (tipAOp (V v).toTimeRevPiece τ k a) ⊗ₖ
        piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) (gpOrd (Inc src dst v) k).1.1
          (bridgeHalfTipA bL bR hbL hbR τ (gpOrd (Inc src dst v) k).1.1 (gpOrd (Inc src dst v) k).1.2 a) := by
    intro v k
    set p := gpOrd (Inc src dst v) k
    have hbr_eq : ∀ (a : Fin 4),
        bridgeHalfTipA bL bR hbL hbR τ p.1.1 p.1.2 a =
        match a with
        | ⟨0, _⟩ => 1
        | ⟨1, _⟩ => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • bridgeHalfTipOp bL bR hbL hbR p.1.1 p.1.2 0
        | ⟨2, _⟩ => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • bridgeHalfTipOp bL bR hbL hbR p.1.1 p.1.2 1
        | ⟨3, _⟩ => (Complex.I * ((Real.sqrt τ : ℝ) : ℂ)) • bridgeHalfTipOp bL bR hbL hbR p.1.1 p.1.2 2 := by
      intro a; unfold bridgeHalfTipA bridgeHalfTipOp
      cases p.1.2 <;> fin_cases a <;>
        simp [leftTipA, rightTipA, cellOpAt_one, cellOpAt_smul_local, Matrix.smul_kronecker, Matrix.kronecker_smul]
    unfold graphJuncBond
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, hbr_eq, tipAOp, GraphPiece.toTimeRevPiece]
    simp only [piOpAt_one_local, Matrix.one_kronecker_one, piOpAt_smul_local,
      Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, hsq]
    ext ⟨u, w⟩ ⟨u', w'⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  -- 3. Expand the product of ALL junction bonds grouped by `v` and reindex by `η : Fin mE → Fin 4 × Fin 4`!
  have hPJ : ((((List.finRange N).flatMap fun v =>
        (List.finRange (Fintype.card (Inc src dst v))).map fun k =>
          graphJuncBond V bL bR hbL hbR v (gpOrd (Inc src dst v) k)).map
      fun B => (1 : Matrix (GraphNetIdx ι bL bR) _ ℂ) - (τ : ℂ) • B).prod) =
      ∑ η : Fin mE → Fin 4 × Fin 4,
        piKronDep (κ := ι) (fun v =>
          finProd (fun k : Fin (Fintype.card (Inc src dst v)) =>
            tipAOp (V v).toTimeRevPiece τ k (restrictAt src dst η v (gpOrd (Inc src dst v) k)))) ⊗ₖ
        piKronDep (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) (fun e =>
          cellOpAt (bL e) ⟨0, hbL e⟩ (leftTipA τ (η e).1) ⊗ₖ
          cellOpAt (bR e) ⟨bR e - 1, by have := hbR e; omega⟩ (rightTipA τ (η e).2)) := by
    rw [List.map_flatMap, list_flatMap_prod_local]
    change finProd (fun v : Fin N =>
      (((List.finRange (Fintype.card (Inc src dst v))).map fun k =>
        graphJuncBond V bL bR hbL hbR v (gpOrd (Inc src dst v) k)).map
      fun B => (1 : Matrix (GraphNetIdx ι bL bR) _ ℂ) - (τ : ℂ) • B).prod) = _
    have hper_v : ∀ v : Fin N,
        (((List.finRange (Fintype.card (Inc src dst v))).map fun k =>
          graphJuncBond V bL bR hbL hbR v (gpOrd (Inc src dst v) k)).map
        fun B => (1 : Matrix (GraphNetIdx ι bL bR) _ ℂ) - (τ : ℂ) • B).prod =
        ∑ gv : Inc src dst v → Fin 4,
          piOpAt (κ := ι) v (finProd fun k : Fin (Fintype.card (Inc src dst v)) =>
            tipAOp (V v).toTimeRevPiece τ k (gv (gpOrd (Inc src dst v) k))) ⊗ₖ
          finProd (fun k : Fin (Fintype.card (Inc src dst v)) =>
            piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) (gpOrd (Inc src dst v) k).1.1
              (bridgeHalfTipA bL bR hbL hbR τ (gpOrd (Inc src dst v) k).1.1
                (gpOrd (Inc src dst v) k).1.2 (gv (gpOrd (Inc src dst v) k)))) := fun v => by
      rw [List.map_map]
      change finProd (fun k : Fin (Fintype.card (Inc src dst v)) =>
        (1 : Matrix (GraphNetIdx ι bL bR) _ ℂ) -
          (τ : ℂ) • graphJuncBond V bL bR hbL hbR v (gpOrd (Inc src dst v) k)) = _
      simp_rw [hJ_one, ← sum_finProd]
      let eV : (Fin (Fintype.card (Inc src dst v)) → Fin 4) ≃ (Inc src dst v → Fin 4) :=
        Equiv.arrowCongr (gpOrd (Inc src dst v)) (Equiv.refl _)
      rw [Fintype.sum_equiv eV _
        (fun gv : Inc src dst v → Fin 4 =>
          piOpAt (κ := ι) v (finProd fun k : Fin (Fintype.card (Inc src dst v)) =>
            tipAOp (V v).toTimeRevPiece τ k (gv (gpOrd (Inc src dst v) k))) ⊗ₖ
          finProd (fun k : Fin (Fintype.card (Inc src dst v)) =>
            piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) (gpOrd (Inc src dst v) k).1.1
              (bridgeHalfTipA bL bR hbL hbR τ (gpOrd (Inc src dst v) k).1.1
                (gpOrd (Inc src dst v) k).1.2 (gv (gpOrd (Inc src dst v) k)))))
        fun a => by
        rw [kron_finProd_local, piOpAt_finProd_local]
        have harg : ∀ k, eV a (gpOrd (Inc src dst v) k) = a k := fun k => by
          change a ((gpOrd (Inc src dst v)).symm (gpOrd (Inc src dst v) k)) = a k
          rw [(gpOrd (Inc src dst v)).symm_apply_apply]
        congr 1
        · congr 1; exact finProd_congr fun k => by rw [harg k]
        · exact finProd_congr fun k => by rw [harg k]]
    rw [finProd_congr hper_v, ← sum_finProd_dep_local]
    rw [Fintype.sum_equiv (netHistEquiv src dst).symm _
      (fun η : Fin mE → Fin 4 × Fin 4 =>
        piKronDep (κ := ι) (fun v =>
          finProd (fun k : Fin (Fintype.card (Inc src dst v)) =>
            tipAOp (V v).toTimeRevPiece τ k (restrictAt src dst η v (gpOrd (Inc src dst v) k)))) ⊗ₖ
        piKronDep (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) (fun e =>
          cellOpAt (bL e) ⟨0, hbL e⟩ (leftTipA τ (η e).1) ⊗ₖ
          cellOpAt (bR e) ⟨bR e - 1, by have := hbR e; omega⟩ (rightTipA τ (η e).2)))
      (fun g => by
      set η := (netHistEquiv src dst).symm g
      have hrest : ∀ v : Fin N, restrictAt src dst η v = g v := fun v => by
        have := (netHistEquiv src dst).apply_symm_apply g
        exact congrFun this v
      rw [kron_finProd_local, finProd_piOpAt_comm]
      congr 1
      · congr 1; funext v; simp_rw [hrest v]
      · have hbr_pi : ∀ (v : Fin N),
            finProd (fun k : Fin (Fintype.card (Inc src dst v)) =>
              piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) (gpOrd (Inc src dst v) k).1.1
                (bridgeHalfTipA bL bR hbL hbR τ (gpOrd (Inc src dst v) k).1.1
                  (gpOrd (Inc src dst v) k).1.2 (g v (gpOrd (Inc src dst v) k)))) =
            piKronDep (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) (fun e =>
              (if src e = v then cellOpAt (bL e) ⟨0, hbL e⟩ (leftTipA τ (η e).1) else 1) ⊗ₖ
              (if dst e = v then cellOpAt (bR e) ⟨bR e - 1, by have := hbR e; omega⟩ (rightTipA τ (η e).2) else 1)) := by
          intro v
          have hstep : ∀ (n : ℕ) (f : Fin n → Inc src dst v), Function.Injective f →
              finProd (fun j : Fin n =>
                piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) (f j).1.1
                  (bridgeHalfTipA bL bR hbL hbR τ (f j).1.1 (f j).1.2 (g v (f j)))) =
              piKronDep (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) (fun e =>
                (if ∃ j : Fin n, (f j).1 = (e, false) then cellOpAt (bL e) ⟨0, hbL e⟩ (leftTipA τ (η e).1) else 1) ⊗ₖ
                (if ∃ j : Fin n, (f j).1 = (e, true) then cellOpAt (bR e) ⟨bR e - 1, by have := hbR e; omega⟩ (rightTipA τ (η e).2) else 1)) := by
            intro n; induction n with
            | zero =>
              intro f _
              rw [finProd_zero, ← piKronDep_one]
              congr 1; funext e
              simp
            | succ n ih =>
              intro f hf
              rw [finProd_succ, piOpAt_eq_piKronDep,
                ih (fun j => f j.succ) (fun a b h => Fin.succ_injective _ (hf h)), piKronDep_mul]
              congr 1; funext e
              have hval0 : g v (f 0) = if (f 0).1.2 then (η (f 0).1.1).2 else (η (f 0).1.1).1 := by
                rw [← hrest v]; rfl
              by_cases he : e = (f 0).1.1
              · subst he
                rw [dite_eq_left rfl]
                cases hb : (f 0).1.2
                · have hne_tail : ¬ ∃ j : Fin n, (f j.succ).1 = ((f 0).1.1, false) := by
                    rintro ⟨j, hj⟩
                    have heq : f j.succ = f 0 := Subtype.ext (hj.trans (Prod.ext rfl hb.symm))
                    exact Fin.succ_ne_zero j (hf heq)
                  have hex_all : ∃ j : Fin (n + 1), (f j).1 = ((f 0).1.1, false) :=
                    ⟨0, Prod.ext rfl hb⟩
                  have hex_true : (∃ j : Fin n, (f j.succ).1 = ((f 0).1.1, true)) ↔
                      (∃ j : Fin (n + 1), (f j).1 = ((f 0).1.1, true)) := by
                    constructor
                    · rintro ⟨j, hj⟩; exact ⟨j.succ, hj⟩
                    · rintro ⟨j, hj⟩
                      refine Fin.cases ?_ (fun j' h' => ⟨j', h'⟩) j hj
                      intro h0; have := congrArg Prod.snd h0; simp [hb] at this
                  simp only [bridgeHalfTipA, hb, hval0, Bool.false_eq_true, ↓reduceIte,
                    hne_tail, hex_all, hex_true, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
                · have hne_tail : ¬ ∃ j : Fin n, (f j.succ).1 = ((f 0).1.1, true) := by
                    rintro ⟨j, hj⟩
                    have heq : f j.succ = f 0 := Subtype.ext (hj.trans (Prod.ext rfl hb.symm))
                    exact Fin.succ_ne_zero j (hf heq)
                  have hex_all : ∃ j : Fin (n + 1), (f j).1 = ((f 0).1.1, true) :=
                    ⟨0, Prod.ext rfl hb⟩
                  have hex_false : (∃ j : Fin n, (f j.succ).1 = ((f 0).1.1, false)) ↔
                      (∃ j : Fin (n + 1), (f j).1 = ((f 0).1.1, false)) := by
                    constructor
                    · rintro ⟨j, hj⟩; exact ⟨j.succ, hj⟩
                    · rintro ⟨j, hj⟩
                      refine Fin.cases ?_ (fun j' h' => ⟨j', h'⟩) j hj
                      intro h0; have := congrArg Prod.snd h0; simp [hb] at this
                  simp only [bridgeHalfTipA, hb, hval0, ↓reduceIte,
                    hne_tail, hex_all, hex_false, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
              · rw [dite_eq_right he, Matrix.one_mul]
                have hf_eq : ∀ b : Bool, (∃ j : Fin n, (f j.succ).1 = (e, b)) ↔
                    (∃ j : Fin (n + 1), (f j).1 = (e, b)) := fun b => by
                  constructor
                  · rintro ⟨j, hj⟩; exact ⟨j.succ, hj⟩
                  · rintro ⟨j, hj⟩
                    refine Fin.cases ?_ (fun j' h' => ⟨j', h'⟩) j hj
                    intro h0; exact (he (congrArg Prod.fst h0).symm).elim
                simp only [hf_eq false, hf_eq true]
          rw [hstep (Fintype.card (Inc src dst v)) (gpOrd (Inc src dst v)) (gpOrd (Inc src dst v)).injective]
          congr 1; funext e
          have hsrc_iff : (∃ k : Fin (Fintype.card (Inc src dst v)), (gpOrd (Inc src dst v) k).1 = (e, false)) ↔
              src e = v := by
            constructor
            · rintro ⟨k, hk⟩
              have hp := (gpOrd (Inc src dst v) k).2
              rw [hk] at hp; exact hp
            · intro hs
              refine ⟨(gpOrd (Inc src dst v)).symm ⟨(e, false), hs⟩, ?_⟩
              simp
          have hdst_iff : (∃ k : Fin (Fintype.card (Inc src dst v)), (gpOrd (Inc src dst v) k).1 = (e, true)) ↔
              dst e = v := by
            constructor
            · rintro ⟨k, hk⟩
              have hp := (gpOrd (Inc src dst v) k).2
              rw [hk] at hp; exact hp
            · intro hd
              refine ⟨(gpOrd (Inc src dst v)).symm ⟨(e, true), hd⟩, ?_⟩
              simp
          simp only [hsrc_iff, hdst_iff]
        simp_rw [hbr_pi, piKronDep_finProd]
        congr 1; funext e
        rw [kron_finProd_local, finProd_ite_single_local (src e), finProd_ite_single_local (dst e)])]
  -- 4. Expand per-edge internal bridge bonds (`bL`, optional middle bond, `bR`).
  have hPW : ((((List.finRange mE).flatMap fun e =>
        ((List.finRange (bL e - 1)).map (graphLeftBridgeBond (ι := ι) bL bR e)) ++
        (if x e then [graphMidBridgeBond (ι := ι) bL bR hbL hbR e] else []) ++
        ((List.finRange (bR e - 1)).map (graphRightBridgeBond (ι := ι) bL bR e))).map
      fun B => (1 : Matrix (GraphNetIdx ι bL bR) _ ℂ) - (τ : ℂ) • B).prod) =
      ∑ wM : ∀ e : Fin mE, MidCode (x e),
      ∑ wL : ∀ e : Fin mE, Fin (bL e - 1) → Fin 4,
      ∑ wR : ∀ e : Fin mE, Fin (bR e - 1) → Fin 4,
        (1 : Matrix (∀ v : Fin N, ι v) (∀ v : Fin N, ι v) ℂ) ⊗ₖ
        piKronDep (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) (fun e =>
          ((finProd fun j : Fin (bL e - 1) =>
              cellOpAt (bL e) ⟨j.val, by omega⟩ (rightTipA τ (wL e j)) *
                cellOpAt (bL e) ⟨j.val + 1, by omega⟩ (leftTipA τ (wL e j))) *
            cellOpAt (bL e) ⟨bL e - 1, by have := hbL e; omega⟩ (rightTipA τ (midCodeToFin4 (wM e)))) ⊗ₖ
          (cellOpAt (bR e) ⟨0, hbR e⟩ (leftTipA τ (midCodeToFin4 (wM e))) *
            finProd fun j : Fin (bR e - 1) =>
              cellOpAt (bR e) ⟨j.val, by omega⟩ (rightTipA τ (wR e j)) *
                cellOpAt (bR e) ⟨j.val + 1, by omega⟩ (leftTipA τ (wR e j)))) := by
    have hL_one := graphLeftBridge_one_sub (ι := ι) bL bR hτ
    have hR_one := graphRightBridge_one_sub (ι := ι) bL bR hτ
    have hM_one := graphMidBridge_one_sub (ι := ι) bL bR hbL hbR hτ
    rw [List.map_flatMap, list_flatMap_prod_local]
    change finProd (fun e : Fin mE => _) = _
    have hper_e : ∀ e : Fin mE,
        ((((List.finRange (bL e - 1)).map (graphLeftBridgeBond (ι := ι) bL bR e)) ++
          (if x e then [graphMidBridgeBond (ι := ι) bL bR hbL hbR e] else []) ++
          ((List.finRange (bR e - 1)).map (graphRightBridgeBond (ι := ι) bL bR e))).map
          fun B => (1 : Matrix (GraphNetIdx ι bL bR) _ ℂ) - (τ : ℂ) • B).prod =
        (1 : Matrix (∀ v : Fin N, ι v) _ ℂ) ⊗ₖ
          piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e
            (∑ mA : MidCode (x e),
             ∑ wl : Fin (bL e - 1) → Fin 4,
             ∑ wr : Fin (bR e - 1) → Fin 4,
              ((finProd fun j : Fin (bL e - 1) =>
                  cellOpAt (bL e) ⟨j.val, by omega⟩ (rightTipA τ (wl j)) *
                    cellOpAt (bL e) ⟨j.val + 1, by omega⟩ (leftTipA τ (wl j))) *
                cellOpAt (bL e) ⟨bL e - 1, by have := hbL e; omega⟩ (rightTipA τ (midCodeToFin4 mA))) ⊗ₖ
              (cellOpAt (bR e) ⟨0, hbR e⟩ (leftTipA τ (midCodeToFin4 mA)) *
                finProd fun j : Fin (bR e - 1) =>
                  cellOpAt (bR e) ⟨j.val, by omega⟩ (rightTipA τ (wr j)) *
                    cellOpAt (bR e) ⟨j.val + 1, by omega⟩ (leftTipA τ (wr j)))) := fun e => by
      simp only [List.map_append, List.prod_append, List.map_map]
      have hLprod : (((List.finRange (bL e - 1)).map
            ((fun B => (1 : Matrix (GraphNetIdx ι bL bR) _ ℂ) - (τ : ℂ) • B) ∘
              graphLeftBridgeBond (ι := ι) bL bR e)).prod) =
          (1 : Matrix (∀ v : Fin N, ι v) _ ℂ) ⊗ₖ
            piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e
              ((∑ wl : Fin (bL e - 1) → Fin 4, finProd fun j : Fin (bL e - 1) =>
                cellOpAt (bL e) ⟨j.val, by omega⟩ (rightTipA τ (wl j)) *
                  cellOpAt (bL e) ⟨j.val + 1, by omega⟩ (leftTipA τ (wl j))) ⊗ₖ
                (1 : Matrix (ChainIdx (bR e)) _ ℂ)) := by
        change finProd (fun j : Fin (bL e - 1) =>
          (1 : Matrix (GraphNetIdx ι bL bR) _ ℂ) - (τ : ℂ) • graphLeftBridgeBond (ι := ι) bL bR e j) = _
        simp_rw [hL_one, kron_finProd_local, finProd_const, one_pow, piOpAt_finProd_local,
          kron_finProd_local, finProd_const, one_pow, ← sum_finProd]
      have hRprod : (((List.finRange (bR e - 1)).map
            ((fun B => (1 : Matrix (GraphNetIdx ι bL bR) _ ℂ) - (τ : ℂ) • B) ∘
              graphRightBridgeBond (ι := ι) bL bR e)).prod) =
          (1 : Matrix (∀ v : Fin N, ι v) _ ℂ) ⊗ₖ
            piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e
              ((1 : Matrix (ChainIdx (bL e)) _ ℂ) ⊗ₖ
                (∑ wr : Fin (bR e - 1) → Fin 4, finProd fun j : Fin (bR e - 1) =>
                  cellOpAt (bR e) ⟨j.val, by omega⟩ (rightTipA τ (wr j)) *
                    cellOpAt (bR e) ⟨j.val + 1, by omega⟩ (leftTipA τ (wr j)))) := by
        change finProd (fun j : Fin (bR e - 1) =>
          (1 : Matrix (GraphNetIdx ι bL bR) _ ℂ) - (τ : ℂ) • graphRightBridgeBond (ι := ι) bL bR e j) = _
        simp_rw [hR_one, kron_finProd_local, finProd_const, one_pow, piOpAt_finProd_local,
          kron_finProd_local, finProd_const, one_pow, ← sum_finProd]
      have hMprod : (((if x e then [graphMidBridgeBond (ι := ι) bL bR hbL hbR e] else []).map
            fun B => (1 : Matrix (GraphNetIdx ι bL bR) _ ℂ) - (τ : ℂ) • B).prod) =
          (1 : Matrix (∀ v : Fin N, ι v) _ ℂ) ⊗ₖ
            piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e
              (∑ mA : MidCode (x e),
                cellOpAt (bL e) ⟨bL e - 1, by have := hbL e; omega⟩ (rightTipA τ (midCodeToFin4 mA)) ⊗ₖ
                cellOpAt (bR e) ⟨0, hbR e⟩ (leftTipA τ (midCodeToFin4 mA))) := by
        cases hxe : x e
        · simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.prod_nil]
          have h1 : (∑ mA : MidCode false,
              cellOpAt (bL e) ⟨bL e - 1, by have := hbL e; omega⟩ (rightTipA τ (midCodeToFin4 mA)) ⊗ₖ
              cellOpAt (bR e) ⟨0, hbR e⟩ (leftTipA τ (midCodeToFin4 mA))) = 1 := by
            simp [midCodeToFin4_false, rightTipA, leftTipA, cellOpAt_one]
          rw [h1, piOpAt_one_local, Matrix.one_kronecker_one]
        · simp only [↓reduceIte, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            mul_one, hM_one]
          rfl
      have hpi_mul : ∀ (A B : Matrix (ChainIdx (bL e) × ChainIdx (bR e)) _ ℂ),
          piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e A *
          piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e B =
          piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e (A * B) := fun A B => by
        rw [piOpAt_eq_piKronDep, piOpAt_eq_piKronDep, piOpAt_eq_piKronDep, piKronDep_mul]
        congr 1; funext e'; by_cases he' : e' = e
        · subst he'; simp
        · simp [he']
      rw [hLprod, hMprod, hRprod, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.one_mul, hpi_mul, hpi_mul]
      congr 1; congr 1
      rw [sum_kronecker_local, kronecker_sum_local]
      have h3sum : ∀ (A : (Fin (bL e - 1) → Fin 4) → Matrix (ChainIdx (bL e) × ChainIdx (bR e)) _ ℂ)
          (B : MidCode (x e) → Matrix (ChainIdx (bL e) × ChainIdx (bR e)) _ ℂ)
          (C : (Fin (bR e - 1) → Fin 4) → Matrix (ChainIdx (bL e) × ChainIdx (bR e)) _ ℂ),
          (∑ wl, A wl) * (∑ mA, B mA) * (∑ wr, C wr) =
            ∑ mA, ∑ wl, ∑ wr, A wl * B mA * C wr := fun A B C => by
        have h1 : (∑ wl, A wl) * (∑ mA, B mA) = ∑ mA, ∑ wl, A wl * B mA := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun mA _ => Finset.sum_mul _ _ _
        rw [h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun mA _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun wl _ => ?_
        exact Finset.mul_sum _ _ _
      rw [h3sum]
      refine Finset.sum_congr rfl fun mA _ => ?_
      refine Finset.sum_congr rfl fun wl _ => ?_
      refine Finset.sum_congr rfl fun wr _ => ?_
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    simp_rw [hper_e, kron_finProd_local, finProd_const, one_pow, finProd_piOpAt_comm]
    ext ⟨u, w⟩ ⟨u', w'⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, piKronDep, Matrix.of_apply]
    have hprod_expand :
        (∏ e : Fin mE,
          ∑ mA : MidCode (x e), ∑ wl : Fin (bL e - 1) → Fin 4, ∑ wr : Fin (bR e - 1) → Fin 4,
            (((finProd fun j : Fin (bL e - 1) =>
                cellOpAt (bL e) ⟨j.val, by omega⟩ (rightTipA τ (wl j)) *
                  cellOpAt (bL e) ⟨j.val + 1, by omega⟩ (leftTipA τ (wl j))) *
              cellOpAt (bL e) ⟨bL e - 1, by have := hbL e; omega⟩ (rightTipA τ (midCodeToFin4 mA))) (w e).1 (w' e).1 *
             (cellOpAt (bR e) ⟨0, hbR e⟩ (leftTipA τ (midCodeToFin4 mA)) *
              finProd fun j : Fin (bR e - 1) =>
                cellOpAt (bR e) ⟨j.val, by omega⟩ (rightTipA τ (wr j)) *
                  cellOpAt (bR e) ⟨j.val + 1, by omega⟩ (leftTipA τ (wr j))) (w e).2 (w' e).2)) =
        ∑ wM : ∀ e : Fin mE, MidCode (x e),
        ∑ wL : ∀ e : Fin mE, Fin (bL e - 1) → Fin 4,
        ∑ wR : ∀ e : Fin mE, Fin (bR e - 1) → Fin 4,
          ∏ e : Fin mE,
            (((finProd fun j : Fin (bL e - 1) =>
                cellOpAt (bL e) ⟨j.val, by omega⟩ (rightTipA τ (wL e j)) *
                  cellOpAt (bL e) ⟨j.val + 1, by omega⟩ (leftTipA τ (wL e j))) *
              cellOpAt (bL e) ⟨bL e - 1, by have := hbL e; omega⟩ (rightTipA τ (midCodeToFin4 (wM e)))) (w e).1 (w' e).1 *
             (cellOpAt (bR e) ⟨0, hbR e⟩ (leftTipA τ (midCodeToFin4 (wM e))) *
              finProd fun j : Fin (bR e - 1) =>
                cellOpAt (bR e) ⟨j.val, by omega⟩ (rightTipA τ (wR e j)) *
                  cellOpAt (bR e) ⟨j.val + 1, by omega⟩ (leftTipA τ (wR e j))) (w e).2 (w' e).2) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun wM _ => ?_
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun wL _ => ?_
      exact Fintype.prod_sum _
    rw [hprod_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun wM _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun wL _ => ?_
    rw [Finset.mul_sum]
  -- 5. Multiply `hE0 * hPJ * hPW` and apply `wire_open_seg_chainKron` on each half-bridge!
  unfold graphPstep graphBondList
  rw [List.map_append, List.prod_append, hE0, hPJ, hPW]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun wM _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun wL _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun wR _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    piKronDep_mul, piKronDep_mul, piKronDep_mul]
  congr 1; congr 1; funext e
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  congr 1
  · rw [← mul_assoc (cellOpAt (bL e) ⟨0, hbL e⟩ _),
      wire_open_seg_chainKron (bL e) (hbL e) τ (η e).1 _ (wL e), chainKron_mul]
    exact congrArg (chainKron (bL e)) (funext fun i => (Matrix.mul_assoc _ _ _).symm)
  · have hcomm_R : cellOpAt (bR e) ⟨bR e - 1, by have := hbR e; omega⟩ (rightTipA τ (η e).2) *
        (cellOpAt (bR e) ⟨0, hbR e⟩ (leftTipA τ (midCodeToFin4 (wM e))) *
          finProd fun j : Fin (bR e - 1) =>
            cellOpAt (bR e) ⟨j.val, by omega⟩ (rightTipA τ (wR e j)) *
              cellOpAt (bR e) ⟨j.val + 1, by omega⟩ (leftTipA τ (wR e j))) =
        cellOpAt (bR e) ⟨0, hbR e⟩ (leftTipA τ (midCodeToFin4 (wM e))) *
          (finProd fun j : Fin (bR e - 1) =>
            cellOpAt (bR e) ⟨j.val, by omega⟩ (rightTipA τ (wR e j)) *
              cellOpAt (bR e) ⟨j.val + 1, by omega⟩ (leftTipA τ (wR e j))) *
          cellOpAt (bR e) ⟨bR e - 1, by have := hbR e; omega⟩ (rightTipA τ (η e).2) := by
      have hcomm_c : ∀ (i : Fin (bR e)) (A B : Matrix CellIdx CellIdx ℂ),
          (i ≠ ⟨bR e - 1, by have := hbR e; omega⟩ ∨ A * B = B * A) →
          cellOpAt (bR e) ⟨bR e - 1, by have := hbR e; omega⟩ A * cellOpAt (bR e) i B =
          cellOpAt (bR e) i B * cellOpAt (bR e) ⟨bR e - 1, by have := hbR e; omega⟩ A := fun i A B hc => by
        rw [cellOpAt_eq_chainKron, cellOpAt_eq_chainKron, chainKron_mul, chainKron_mul]
        congr 1; funext k
        by_cases hk : k = ⟨bR e - 1, by have := hbR e; omega⟩
        · subst hk; by_cases hki : ⟨bR e - 1, by have := hbR e; omega⟩ = i
          · subst hki; simp [hc.resolve_left (not_not.mpr rfl)]
          · simp [Function.update_of_ne hki]
        · simp [hk]
      have hc0 := hcomm_c ⟨0, hbR e⟩ (rightTipA τ (η e).2)
        (leftTipA τ (midCodeToFin4 (wM e))) (Or.inr (rightTipA_comm_leftTipA_local τ _ _))
      have hc_fp : ∀ {k : ℕ} (M : Matrix (ChainIdx (bR e)) _ ℂ) (f : Fin k → Matrix (ChainIdx (bR e)) _ ℂ),
          (∀ j, M * f j = f j * M) → M * finProd f = finProd f * M := by
        intro k M f hf; induction k with
        | zero => simp [finProd_zero]
        | succ k ih => rw [finProd_succ, ← Matrix.mul_assoc, hf 0, Matrix.mul_assoc, ih (fun j => f j.succ) (fun j => hf j.succ), ← Matrix.mul_assoc]
      have hcf := hc_fp (cellOpAt (bR e) ⟨bR e - 1, by have := hbR e; omega⟩ (rightTipA τ (η e).2))
        (fun j : Fin (bR e - 1) =>
          cellOpAt (bR e) ⟨j.val, by omega⟩ (rightTipA τ (wR e j)) *
            cellOpAt (bR e) ⟨j.val + 1, by omega⟩ (leftTipA τ (wR e j)))
        fun j => by
        have hc1 := hcomm_c ⟨j.val, by omega⟩ (rightTipA τ (η e).2) (rightTipA τ (wR e j)) (Or.inl (by intro h; have := congrArg Fin.val h; dsimp at this; omega))
        have hc2 := hcomm_c ⟨j.val + 1, by omega⟩ (rightTipA τ (η e).2) (leftTipA τ (wR e j)) (Or.inr (rightTipA_comm_leftTipA_local τ _ _))
        rw [← Matrix.mul_assoc, hc1, Matrix.mul_assoc, hc2, ← Matrix.mul_assoc]
      rw [← Matrix.mul_assoc, hc0, Matrix.mul_assoc, hcf, ← Matrix.mul_assoc]
    rw [hcomm_R, wire_open_seg_chainKron (bR e) (hbR e) τ _ (η e).2 (wR e), chainKron_mul]
    exact congrArg (chainKron (bR e)) (funext fun i => (Matrix.mul_assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Private helper: exact wire-bridge trace contraction for fixed boundary histories `η : Fin mE → HistIdx s × HistIdx s`
    over any number of time steps `s` and total time `t`! Works uniformly for BOTH 1-copy `(s, t)` AND 2-copy `(2*s, 2*t)`! -/
private lemma graphBridge_trace_sum_eq_wireMat {mE : ℕ}
    (bL bR : Fin mE → ℕ) (hbL : ∀ e, 1 ≤ bL e) (hbR : ∀ e, 1 ≤ bR e)
    (x : Fin mE → Bool) (s : ℕ) (t : ℝ)
    (η : Fin mE → HistIdx s × HistIdx s) :
    let τ := t / (s : ℝ)
    (∑ wM : ∀ e : Fin mE, Fin s → MidCode (x e),
     ∑ wL : ∀ e : Fin mE, Fin (bL e - 1) → HistIdx s,
     ∑ wR : ∀ e : Fin mE, Fin (bR e - 1) → HistIdx s,
      ∏ e : Fin mE,
        (finProd fun ℓ : Fin s =>
          chainKron (bL e) fun i =>
            cellProp τ *
              leftTipA τ (if h0 : i.val = 0 then (η e).1 ℓ else wL e ⟨i.val - 1, by omega⟩ ℓ) *
              rightTipA τ (if hk : i.val < bL e - 1 then wL e ⟨i.val, hk⟩ ℓ else midCodeToFin4 (wM e ℓ))).trace *
        (finProd fun ℓ : Fin s =>
          chainKron (bR e) fun i =>
            cellProp τ *
              leftTipA τ (if h0 : i.val = 0 then midCodeToFin4 (wM e ℓ) else wR e ⟨i.val - 1, by omega⟩ ℓ) *
              rightTipA τ (if hk : i.val < bR e - 1 then wR e ⟨i.val, hk⟩ ℓ else (η e).2 ℓ)).trace) =
    ∏ e : Fin mE, ((graphWireMat bL bR x s t e (η e).1 (η e).2 : ℝ) : ℂ) := by
  intro τ
  have hpull : ∀ (f : ∀ e : Fin mE, (Fin s → MidCode (x e)) →
      (Fin (bL e - 1) → HistIdx s) → (Fin (bR e - 1) → HistIdx s) → ℂ),
      (∑ wM : ∀ e : Fin mE, Fin s → MidCode (x e),
       ∑ wL : ∀ e : Fin mE, Fin (bL e - 1) → HistIdx s,
       ∑ wR : ∀ e : Fin mE, Fin (bR e - 1) → HistIdx s,
        ∏ e : Fin mE, f e (wM e) (wL e) (wR e)) =
      ∏ e : Fin mE, ∑ mA, ∑ wl, ∑ wr, f e mA wl wr := fun f => by
    symm
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun wM _ => ?_
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun wL _ => ?_
    exact Fintype.prod_sum _
  refine (hpull fun e mA wl wr =>
    (finProd fun ℓ : Fin s =>
      chainKron (bL e) fun i =>
        cellProp τ *
          leftTipA τ (if h0 : i.val = 0 then (η e).1 ℓ else wl ⟨i.val - 1, by omega⟩ ℓ) *
          rightTipA τ (if hk : i.val < bL e - 1 then wl ⟨i.val, hk⟩ ℓ else midCodeToFin4 (mA ℓ))).trace *
    (finProd fun ℓ : Fin s =>
      chainKron (bR e) fun i =>
        cellProp τ *
          leftTipA τ (if h0 : i.val = 0 then midCodeToFin4 (mA ℓ) else wr ⟨i.val - 1, by omega⟩ ℓ) *
          rightTipA τ (if hk : i.val < bR e - 1 then wr ⟨i.val, hk⟩ ℓ else (η e).2 ℓ)).trace).trans ?_
  refine Finset.prod_congr rfl fun e _ => ?_
  have hfactor : ∀ mA : Fin s → MidCode (x e),
      (∑ wl : Fin (bL e - 1) → HistIdx s, ∑ wr : Fin (bR e - 1) → HistIdx s,
        (finProd fun ℓ : Fin s =>
          chainKron (bL e) fun i =>
            cellProp τ *
              leftTipA τ (if h0 : i.val = 0 then (η e).1 ℓ else wl ⟨i.val - 1, by omega⟩ ℓ) *
              rightTipA τ (if hk : i.val < bL e - 1 then wl ⟨i.val, hk⟩ ℓ else midCodeToFin4 (mA ℓ))).trace *
        (finProd fun ℓ : Fin s =>
          chainKron (bR e) fun i =>
            cellProp τ *
              leftTipA τ (if h0 : i.val = 0 then midCodeToFin4 (mA ℓ) else wr ⟨i.val - 1, by omega⟩ ℓ) *
              rightTipA τ (if hk : i.val < bR e - 1 then wr ⟨i.val, hk⟩ ℓ else (η e).2 ℓ)).trace) =
      (((transferMat s t ^ (bL e)) (η e).1 (fun ℓ => midCodeToFin4 (mA ℓ)) : ℝ) : ℂ) *
      (((transferMat s t ^ (bR e)) (fun ℓ => midCodeToFin4 (mA ℓ)) (η e).2 : ℝ) : ℂ) := fun mA => by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [openSeg_trotter_eq_transferMat_pow s (bL e) (hbL e) t (η e).1 (fun ℓ => midCodeToFin4 (mA ℓ)),
        openSeg_trotter_eq_transferMat_pow s (bR e) (hbR e) t (fun ℓ => midCodeToFin4 (mA ℓ)) (η e).2]
  simp_rw [hfactor]
  unfold graphWireMat
  cases hxe : x e
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have huniq : (Finset.univ : Finset (Fin s → MidCode false)) = {fun _ => ⟨0, by simp⟩} := by
      ext mA; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext ℓ; apply Fin.ext; have hlt : (mA ℓ).val < 1 := (mA ℓ).isLt; dsimp; omega
    have hfree : (fun ℓ : Fin s => midCodeToFin4 (⟨0, by simp⟩ : MidCode false)) = freeHist s := by
      funext ℓ; exact midCodeToFin4_false _
    rw [huniq, Finset.sum_singleton, hfree]
    simp only [NetworkContraction.outerR, Matrix.of_apply, Complex.ofReal_mul]
    have hLvec : ((transferMat s t ^ (bL e)) *ᵥ freeEndVec s) (η e).1 = (transferMat s t ^ (bL e)) (η e).1 (freeHist s) := by
      simp only [Matrix.mulVec, dotProduct, freeEndVec]
      rw [Finset.sum_eq_single (freeHist s)]
      · simp
      · intro h _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hRvec : ((transferMat s t ^ (bR e)) *ᵥ freeEndVec s) (η e).2 = (transferMat s t ^ (bR e)) (freeHist s) (η e).2 := by
      have hsym : (transferMat s t ^ (bR e))ᵀ = transferMat s t ^ (bR e) := by
        rw [Matrix.transpose_pow, (transferMat_isSymm s t).eq]
      have hent : (transferMat s t ^ (bR e)) (freeHist s) (η e).2 =
          (transferMat s t ^ (bR e)) (η e).2 (freeHist s) := by
        have h := congrFun (congrFun hsym (η e).2) (freeHist s)
        simpa only [Matrix.transpose_apply] using h
      refine Eq.trans ?_ hent.symm
      simp only [Matrix.mulVec, dotProduct, freeEndVec]
      rw [Finset.sum_eq_single (freeHist s)]
      · simp
      · intro h _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hLvec, hRvec]
  · simp only [↓reduceIte, pow_add, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    rfl

set_option maxHeartbeats 400000 in
/-- **Master 1-Copy Graph Trotter Contraction**:
    At ANY finite Trotter step count `s`, `Tr((piKronDep X ⊗ₖ 1) · graphPstep(x, t/s)^s)`
    equals `NetworkContraction.contractNet src dst (fun v => gpVec (V v) (X v) s t) (graphWireMat bL bR x s t)`! -/
theorem graphNet_trotter_oneCopy {N mE : ℕ} {src dst : Fin mE → Fin N}
    {ι : Fin N → Type*} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (V : ∀ v : Fin N, GraphPiece (ι v) (Inc src dst v))
    (bL bR : Fin mE → ℕ) (hbL : ∀ e, 1 ≤ bL e) (hbR : ∀ e, 1 ≤ bR e)
    (x : Fin mE → Bool) (X : ∀ v : Fin N, Matrix (ι v) (ι v) ℂ)
    (s : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ((piKronDep X ⊗ₖ (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) *
      graphPstep V bL bR hbL hbR x (t / (s : ℝ)) ^ s).trace =
    contractNet src dst (fun v => gpVec (V v) (X v) s t) (graphWireMat bL bR x s t) := by
  set τ := t / (s : ℝ)
  have hτ : 0 ≤ τ := div_nonneg ht (Nat.cast_nonneg s)
  let StepCfg := (Fin mE → Fin 4 × Fin 4) ×
    (∀ e : Fin mE, MidCode (x e)) ×
    (∀ e : Fin mE, Fin (bL e - 1) → Fin 4) ×
    (∀ e : Fin mE, Fin (bR e - 1) → Fin 4)
  let stepTerm : StepCfg → Matrix (GraphNetIdx ι bL bR) (GraphNetIdx ι bL bR) ℂ := fun cfg =>
    piKronDep (κ := ι) (fun v =>
      hermExp (V v).hH τ *
        finProd (fun k : Fin (Fintype.card (Inc src dst v)) =>
          tipAOp (V v).toTimeRevPiece τ k (restrictAt src dst cfg.1 v (gpOrd (Inc src dst v) k)))) ⊗ₖ
    piKronDep (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) (fun e =>
      chainKron (bL e) (fun i =>
        cellProp τ *
          leftTipA τ (if h0 : i.val = 0 then (cfg.1 e).1 else cfg.2.2.1 e ⟨i.val - 1, by omega⟩) *
          rightTipA τ (if hk : i.val < bL e - 1 then cfg.2.2.1 e ⟨i.val, hk⟩ else midCodeToFin4 (cfg.2.1 e))) ⊗ₖ
      chainKron (bR e) (fun i =>
        cellProp τ *
          leftTipA τ (if h0 : i.val = 0 then midCodeToFin4 (cfg.2.1 e) else cfg.2.2.2 e ⟨i.val - 1, by omega⟩) *
          rightTipA τ (if hk : i.val < bR e - 1 then cfg.2.2.2 e ⟨i.val, hk⟩ else (cfg.1 e).2)))
  have hP : graphPstep V bL bR hbL hbR x τ = ∑ cfg : StepCfg, stepTerm cfg := by
    rw [graphPstep_expand V bL bR hbL hbR x hτ, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun wM _ => ?_
    rw [Fintype.sum_prod_type]
  rw [hP, ← finProd_const, ← sum_finProd, Finset.mul_sum, Matrix.trace_sum]
  let eIdx : (Fin s → StepCfg) ≃
      (Fin mE → HistIdx s × HistIdx s) ×
      (∀ e : Fin mE, Fin s → MidCode (x e)) ×
      (∀ e : Fin mE, Fin (bL e - 1) → HistIdx s) ×
      (∀ e : Fin mE, Fin (bR e - 1) → HistIdx s) :=
    { toFun := fun f =>
        (fun e => (fun ℓ => ((f ℓ).1 e).1, fun ℓ => ((f ℓ).1 e).2),
         fun e ℓ => (f ℓ).2.1 e,
         fun e j ℓ => (f ℓ).2.2.1 e j,
         fun e j ℓ => (f ℓ).2.2.2 e j)
      invFun := fun ⟨η, wM, wL, wR⟩ ℓ =>
        (fun e => ((η e).1 ℓ, (η e).2 ℓ),
         fun e => wM e ℓ,
         fun e j => wL e j ℓ,
         fun e j => wR e j ℓ)
      left_inv := fun f => by
        funext ℓ
        exact Prod.ext (by funext e; exact Prod.ext rfl rfl) (Prod.ext rfl (Prod.ext rfl rfl))
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [← eIdx.symm.sum_comp, Fintype.sum_prod_type]
  unfold contractNet
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have htr_term : ∀ wM wL wR,
      ((piKronDep X ⊗ₖ (1 : Matrix (BridgeIdx bL bR) _ ℂ)) *
        finProd (fun ℓ : Fin s => stepTerm (eIdx.symm (η, wM, wL, wR) ℓ))).trace =
      (∏ v : Fin N, gpVec (V v) (X v) s t (restrictAt src dst η v)) *
      (∏ e : Fin mE,
        (finProd fun ℓ : Fin s =>
          chainKron (bL e) fun i =>
            cellProp τ *
              leftTipA τ (if h0 : i.val = 0 then (η e).1 ℓ else wL e ⟨i.val - 1, by omega⟩ ℓ) *
              rightTipA τ (if hk : i.val < bL e - 1 then wL e ⟨i.val, hk⟩ ℓ else midCodeToFin4 (wM e ℓ))).trace *
        (finProd fun ℓ : Fin s =>
          chainKron (bR e) fun i =>
            cellProp τ *
              leftTipA τ (if h0 : i.val = 0 then midCodeToFin4 (wM e ℓ) else wR e ⟨i.val - 1, by omega⟩ ℓ) *
              rightTipA τ (if hk : i.val < bR e - 1 then wR e ⟨i.val, hk⟩ ℓ else (η e).2 ℓ)).trace) := by
    intro wM wL wR
    dsimp only [stepTerm, eIdx, Equiv.coe_fn_symm_mk]
    rw [kron_finProd_local, ← Matrix.mul_kronecker_mul, Matrix.one_mul, trace_kron_local, piKronDep_finProd,
      piKronDep_mul, piKronDep_trace, piKronDep_finProd, piKronDep_trace]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun v _ => ?_
      unfold gpVec gpProp pieceProp
      refine congrArg Matrix.trace (congrArg (X v * ·) (finProd_congr fun ℓ => ?_))
      refine congrArg (hermExp (V v).hH τ * ·) (finProd_congr fun k => ?_)
      have harg : restrictAt src dst (fun e => ((η e).1 ℓ, (η e).2 ℓ)) v (gpOrd (Inc src dst v) k) =
          restrictAt src dst η v (gpOrd (Inc src dst v) k) ℓ := by
        unfold restrictAt; cases (gpOrd (Inc src dst v) k).1.2 <;> rfl
      rw [harg]
    · refine Finset.prod_congr rfl fun e _ => ?_
      rw [kron_finProd_local, trace_kron_local]
  simp_rw [htr_term, ← Finset.mul_sum]
  rw [graphBridge_trace_sum_eq_wireMat bL bR hbL hbR x s t η]

/-- **1-Copy Limit Theorem**:
    `contractNet src dst (fun v => gpVec (V v) (X v) s t) (graphWireMat bL bR x s t)`
    converges as `s → ∞` to `Tr((piKronDep X ⊗ₖ 1) · e^{-t H_graph(x)})`! -/
theorem tendsto_graphNet_oneCopy {N mE : ℕ} {src dst : Fin mE → Fin N}
    {ι : Fin N → Type*} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (V : ∀ v : Fin N, GraphPiece (ι v) (Inc src dst v))
    (bL bR : Fin mE → ℕ) (hbL : ∀ e, 1 ≤ bL e) (hbR : ∀ e, 1 ≤ bR e)
    (x : Fin mE → Bool) (X : ∀ v : Fin N, Matrix (ι v) (ι v) ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun s : ℕ =>
      contractNet src dst (fun v => gpVec (V v) (X v) s t) (graphWireMat bL bR x s t))
      atTop
      (nhds (((piKronDep X ⊗ₖ (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) *
        hermExp (graphNetHam_isHermitian V bL bR hbL hbR x) t).trace)) := by
  have hlim := tendsto_trotter_list_mul_trace (graphCellHam_isHermitian V bL bR)
    (graphBondList V bL bR hbL hbR x) (graphNetHam_isHermitian V bL bR hbL hbR x) rfl
    (piKronDep X ⊗ₖ (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) ht
  refine hlim.congr fun s => ?_
  exact graphNet_trotter_oneCopy V bL bR hbL hbR x X s ht

private lemma finProd_eq_list_prod_local {M : Type*} [Monoid M] :
    ∀ {n : ℕ} (f : Fin n → M), finProd f = ((List.finRange n).map f).prod
  | 0, _ => by simp [finProd_zero]
  | n + 1, f => by
    rw [finProd_succ, finProd_eq_list_prod_local (fun i => f i.succ),
      List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    rfl

private lemma finProd_split2_local {M : Type*} [Monoid M] {s : ℕ} (g : Fin (2 * s) → M) :
    finProd (fun ℓ : Fin s => g ⟨ℓ.val, by omega⟩) * finProd (fun ℓ : Fin s => g ⟨s + ℓ.val, by omega⟩) =
    finProd g := by
  rw [finProd_eq_list_prod_local, finProd_eq_list_prod_local, finProd_eq_list_prod_local, ← List.prod_append]
  have h1 : (List.finRange s).map (fun ℓ : Fin s => g ⟨ℓ.val, by omega⟩) =
      ((List.finRange s).map fun ℓ : Fin s => (⟨ℓ.val, by omega⟩ : Fin (2 * s))).map g := by
    rw [List.map_map]; rfl
  have h2 : (List.finRange s).map (fun ℓ : Fin s => g ⟨s + ℓ.val, by omega⟩) =
      ((List.finRange s).map fun ℓ : Fin s => (⟨s + ℓ.val, by omega⟩ : Fin (2 * s))).map g := by
    rw [List.map_map]; rfl
  rw [h1, h2, ← List.map_append]
  congr 1; congr 1
  apply List.ext_getElem
  · simp; omega
  · intro i h1' h2'
    simp only [List.getElem_finRange]
    by_cases hi : i < s
    · rw [List.getElem_append_left (by simp; omega)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
      exact Fin.ext (by dsimp; omega)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 400000 in
/-- **Master 2-Copy Graph Trotter Contraction**:
    At ANY finite Trotter step count `s`,
    `Tr(graphPstep(x, t/s)^s · (piKronDep X ⊗ₖ 1) · graphPstep(x, t/s)^s · (piKronDep X ⊗ₖ 1))`
    equals `NetworkContraction.contractNet src dst (fun v => gpVec2 (V v) (X v) s t) (graphWireMat bL bR x (2 * s) (2 * t))`! -/
theorem graphNet_trotter_twoCopy {N mE : ℕ} {src dst : Fin mE → Fin N}
    {ι : Fin N → Type*} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (V : ∀ v : Fin N, GraphPiece (ι v) (Inc src dst v))
    (bL bR : Fin mE → ℕ) (hbL : ∀ e, 1 ≤ bL e) (hbR : ∀ e, 1 ≤ bR e)
    (x : Fin mE → Bool) (X : ∀ v : Fin N, Matrix (ι v) (ι v) ℂ)
    (s : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let Ps := graphPstep V bL bR hbL hbR x (t / (s : ℝ)) ^ s
    let O := piKronDep X ⊗ₖ (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)
    (Ps * O * Ps * O).trace =
    contractNet src dst (fun v => gpVec2 (V v) (X v) s t) (graphWireMat bL bR x (2 * s) (2 * t)) := by
  intro Ps O
  set τ := t / (s : ℝ)
  have hτ : 0 ≤ τ := div_nonneg ht (Nat.cast_nonneg s)
  have hτ2 : (2 * t) / ((2 * s : ℕ) : ℝ) = τ := by
    dsimp only [τ]; push_cast
    by_cases hs : (s : ℝ) = 0
    · simp [hs]
    · field_simp [hs]
  let StepCfg := (Fin mE → Fin 4 × Fin 4) ×
    (∀ e : Fin mE, MidCode (x e)) ×
    (∀ e : Fin mE, Fin (bL e - 1) → Fin 4) ×
    (∀ e : Fin mE, Fin (bR e - 1) → Fin 4)
  let stepTerm : StepCfg → Matrix (GraphNetIdx ι bL bR) (GraphNetIdx ι bL bR) ℂ := fun cfg =>
    piKronDep (κ := ι) (fun v =>
      hermExp (V v).hH τ *
        finProd (fun k : Fin (Fintype.card (Inc src dst v)) =>
          tipAOp (V v).toTimeRevPiece τ k (restrictAt src dst cfg.1 v (gpOrd (Inc src dst v) k)))) ⊗ₖ
    piKronDep (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) (fun e =>
      chainKron (bL e) (fun i =>
        cellProp τ *
          leftTipA τ (if h0 : i.val = 0 then (cfg.1 e).1 else cfg.2.2.1 e ⟨i.val - 1, by omega⟩) *
          rightTipA τ (if hk : i.val < bL e - 1 then cfg.2.2.1 e ⟨i.val, hk⟩ else midCodeToFin4 (cfg.2.1 e))) ⊗ₖ
      chainKron (bR e) (fun i =>
        cellProp τ *
          leftTipA τ (if h0 : i.val = 0 then midCodeToFin4 (cfg.2.1 e) else cfg.2.2.2 e ⟨i.val - 1, by omega⟩) *
          rightTipA τ (if hk : i.val < bR e - 1 then cfg.2.2.2 e ⟨i.val, hk⟩ else (cfg.1 e).2)))
  have hP : graphPstep V bL bR hbL hbR x τ = ∑ cfg : StepCfg, stepTerm cfg := by
    rw [graphPstep_expand V bL bR hbL hbR x hτ, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun wM _ => ?_
    rw [Fintype.sum_prod_type]
  have hPs : Ps = ∑ f : Fin s → StepCfg, finProd (fun ℓ => stepTerm (f ℓ)) := by
    dsimp only [Ps]; rw [hP, ← finProd_const, ← sum_finProd]
  rw [hPs]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  rw [← Fintype.sum_prod_type (fun p : (Fin s → StepCfg) × (Fin s → StepCfg) =>
    (finProd (fun ℓ : Fin s => stepTerm (p.1 ℓ)) * O *
      finProd (fun ℓ : Fin s => stepTerm (p.2 ℓ)) * O).trace)]
  let eSplit2 : (Fin (2 * s) → StepCfg) ≃ (Fin s → StepCfg) × (Fin s → StepCfg) :=
    { toFun := fun f => (fun ℓ => f ⟨ℓ.val, by omega⟩, fun ℓ => f ⟨s + ℓ.val, by omega⟩)
      invFun := fun ⟨fL, fR⟩ ℓ => if h : ℓ.val < s then fL ⟨ℓ.val, h⟩ else fR ⟨ℓ.val - s, by omega⟩
      left_inv := fun f => by
        funext ℓ; dsimp only; split_ifs with h
        · rfl
        · congr 1; exact Fin.ext (by dsimp; omega)
      right_inv := fun ⟨fL, fR⟩ => by
        apply Prod.ext
        · funext ℓ; simp [ℓ.isLt]
        · funext ℓ; dsimp only; rw [dite_eq_right (by omega)]; congr 1; exact Fin.ext (by dsimp; omega) }
  rw [← eSplit2.sum_comp]
  let eIdx : (Fin (2 * s) → StepCfg) ≃
      (Fin mE → HistIdx (2 * s) × HistIdx (2 * s)) ×
      (∀ e : Fin mE, Fin (2 * s) → MidCode (x e)) ×
      (∀ e : Fin mE, Fin (bL e - 1) → HistIdx (2 * s)) ×
      (∀ e : Fin mE, Fin (bR e - 1) → HistIdx (2 * s)) :=
    { toFun := fun f =>
        (fun e => (fun ℓ => ((f ℓ).1 e).1, fun ℓ => ((f ℓ).1 e).2),
         fun e ℓ => (f ℓ).2.1 e,
         fun e j ℓ => (f ℓ).2.2.1 e j,
         fun e j ℓ => (f ℓ).2.2.2 e j)
      invFun := fun ⟨η, wM, wL, wR⟩ ℓ =>
        (fun e => ((η e).1 ℓ, (η e).2 ℓ),
         fun e => wM e ℓ,
         fun e j => wL e j ℓ,
         fun e j => wR e j ℓ)
      left_inv := fun f => by
        funext ℓ
        exact Prod.ext (by funext e; exact Prod.ext rfl rfl) (Prod.ext rfl (Prod.ext rfl rfl))
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [← eIdx.symm.sum_comp, Fintype.sum_prod_type]
  unfold contractNet
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have htr_term : ∀ wM wL wR,
      let f := eIdx.symm (η, wM, wL, wR)
      (finProd (fun ℓ : Fin s => stepTerm (f ⟨ℓ.val, by omega⟩)) * O *
       finProd (fun ℓ : Fin s => stepTerm (f ⟨s + ℓ.val, by omega⟩)) * O).trace =
      (∏ v : Fin N, gpVec2 (V v) (X v) s t (restrictAt src dst η v)) *
      (∏ e : Fin mE,
        (finProd fun ℓ : Fin (2 * s) =>
          chainKron (bL e) fun i =>
            cellProp τ *
              leftTipA τ (if h0 : i.val = 0 then (η e).1 ℓ else wL e ⟨i.val - 1, by omega⟩ ℓ) *
              rightTipA τ (if hk : i.val < bL e - 1 then wL e ⟨i.val, hk⟩ ℓ else midCodeToFin4 (wM e ℓ))).trace *
        (finProd fun ℓ : Fin (2 * s) =>
          chainKron (bR e) fun i =>
            cellProp τ *
              leftTipA τ (if h0 : i.val = 0 then midCodeToFin4 (wM e ℓ) else wR e ⟨i.val - 1, by omega⟩ ℓ) *
              rightTipA τ (if hk : i.val < bR e - 1 then wR e ⟨i.val, hk⟩ ℓ else (η e).2 ℓ)).trace) := by
    intro wM wL wR f
    dsimp only [O, stepTerm, f, eIdx, Equiv.coe_fn_symm_mk]
    rw [kron_finProd_local, kron_finProd_local, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
      trace_kron_local,
      piKronDep_finProd, piKronDep_finProd, piKronDep_mul, piKronDep_mul, piKronDep_mul,
      piKronDep_trace, piKronDep_finProd, piKronDep_finProd, piKronDep_mul, piKronDep_trace]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun v _ => ?_
      unfold gpVec2 gpProp pieceProp splitHist2
      dsimp only
      refine congrArg Matrix.trace (congrArg (· * X v) (congrArg₂ (· * ·)
        (congrArg (· * X v) (finProd_congr fun ℓ =>
          congrArg (hermExp (V v).hH τ * ·) (finProd_congr fun k => by
            have harg : restrictAt src dst (fun e => ((η e).1 ⟨ℓ.val, by omega⟩, (η e).2 ⟨ℓ.val, by omega⟩)) v
                  (gpOrd (Inc src dst v) k) =
                restrictAt src dst η v (gpOrd (Inc src dst v) k) ⟨ℓ.val, by omega⟩ := by
              unfold restrictAt; cases (gpOrd (Inc src dst v) k).1.2 <;> rfl
            rw [harg])))
        (finProd_congr fun ℓ =>
          congrArg (hermExp (V v).hH τ * ·) (finProd_congr fun k => by
            have harg : restrictAt src dst (fun e => ((η e).1 ⟨s + ℓ.val, by omega⟩, (η e).2 ⟨s + ℓ.val, by omega⟩)) v
                  (gpOrd (Inc src dst v) k) =
                restrictAt src dst η v (gpOrd (Inc src dst v) k) ⟨s + ℓ.val, by omega⟩ := by
              unfold restrictAt; cases (gpOrd (Inc src dst v) k).1.2 <;> rfl
            rw [harg]))))
    · refine Finset.prod_congr rfl fun e _ => ?_
      rw [kron_finProd_local, kron_finProd_local, ← Matrix.mul_kronecker_mul, trace_kron_local]
      refine congrArg₂ (· * ·) ?_ ?_
      · exact congrArg Matrix.trace (finProd_split2_local fun ℓ : Fin (2 * s) =>
          chainKron (bL e) fun i =>
            cellProp τ *
              leftTipA τ (if h0 : i.val = 0 then (η e).1 ℓ else wL e ⟨i.val - 1, by omega⟩ ℓ) *
              rightTipA τ (if hk : i.val < bL e - 1 then wL e ⟨i.val, hk⟩ ℓ else midCodeToFin4 (wM e ℓ)))
      · exact congrArg Matrix.trace (finProd_split2_local fun ℓ : Fin (2 * s) =>
          chainKron (bR e) fun i =>
            cellProp τ *
              leftTipA τ (if h0 : i.val = 0 then midCodeToFin4 (wM e ℓ) else wR e ⟨i.val - 1, by omega⟩ ℓ) *
              rightTipA τ (if hk : i.val < bR e - 1 then wR e ⟨i.val, hk⟩ ℓ else (η e).2 ℓ))
  refine (Finset.sum_congr rfl fun wM _ => Finset.sum_congr rfl fun wL _ =>
    Finset.sum_congr rfl fun wR _ => htr_term wM wL wR).trans ?_
  have hpull_mul : ∀ (c : ℂ),
      (∑ wM : ∀ e : Fin mE, Fin (2 * s) → MidCode (x e),
       ∑ wL : ∀ e : Fin mE, Fin (bL e - 1) → HistIdx (2 * s),
       ∑ wR : ∀ e : Fin mE, Fin (bR e - 1) → HistIdx (2 * s),
        c * ∏ e : Fin mE,
          (finProd fun ℓ : Fin (2 * s) =>
            chainKron (bL e) fun i =>
              cellProp τ *
                leftTipA τ (if h0 : i.val = 0 then (η e).1 ℓ else wL e ⟨i.val - 1, by omega⟩ ℓ) *
                rightTipA τ (if hk : i.val < bL e - 1 then wL e ⟨i.val, hk⟩ ℓ else midCodeToFin4 (wM e ℓ))).trace *
          (finProd fun ℓ : Fin (2 * s) =>
            chainKron (bR e) fun i =>
              cellProp τ *
                leftTipA τ (if h0 : i.val = 0 then midCodeToFin4 (wM e ℓ) else wR e ⟨i.val - 1, by omega⟩ ℓ) *
                rightTipA τ (if hk : i.val < bR e - 1 then wR e ⟨i.val, hk⟩ ℓ else (η e).2 ℓ)).trace) =
      c * (∑ wM : ∀ e : Fin mE, Fin (2 * s) → MidCode (x e),
           ∑ wL : ∀ e : Fin mE, Fin (bL e - 1) → HistIdx (2 * s),
           ∑ wR : ∀ e : Fin mE, Fin (bR e - 1) → HistIdx (2 * s),
            ∏ e : Fin mE,
              (finProd fun ℓ : Fin (2 * s) =>
                chainKron (bL e) fun i =>
                  cellProp τ *
                    leftTipA τ (if h0 : i.val = 0 then (η e).1 ℓ else wL e ⟨i.val - 1, by omega⟩ ℓ) *
                    rightTipA τ (if hk : i.val < bL e - 1 then wL e ⟨i.val, hk⟩ ℓ else midCodeToFin4 (wM e ℓ))).trace *
              (finProd fun ℓ : Fin (2 * s) =>
                chainKron (bR e) fun i =>
                  cellProp τ *
                    leftTipA τ (if h0 : i.val = 0 then midCodeToFin4 (wM e ℓ) else wR e ⟨i.val - 1, by omega⟩ ℓ) *
                    rightTipA τ (if hk : i.val < bR e - 1 then wR e ⟨i.val, hk⟩ ℓ else (η e).2 ℓ)).trace) := by
    intro c; simp_rw [← Finset.mul_sum]
  rw [hpull_mul]
  have hbr := graphBridge_trace_sum_eq_wireMat bL bR hbL hbR x (2 * s) (2 * t) η
  dsimp only at hbr
  rw [hτ2] at hbr
  exact congrArg ((∏ v : Fin N, gpVec2 (V v) (X v) s t (restrictAt src dst η v)) * ·) hbr

/-- **2-Copy Limit Theorem**:
    `contractNet src dst (fun v => gpVec2 (V v) (X v) s t) (graphWireMat bL bR x (2 * s) (2 * t))`
    converges as `s → ∞` to `Tr(e^{-t H_graph(x)} · (piKronDep X ⊗ₖ 1) · e^{-t H_graph(x)} · (piKronDep X ⊗ₖ 1))`! -/
theorem tendsto_graphNet_twoCopy {N mE : ℕ} {src dst : Fin mE → Fin N}
    {ι : Fin N → Type*} [∀ v, Fintype (ι v)] [∀ v, DecidableEq (ι v)]
    (V : ∀ v : Fin N, GraphPiece (ι v) (Inc src dst v))
    (bL bR : Fin mE → ℕ) (hbL : ∀ e, 1 ≤ bL e) (hbR : ∀ e, 1 ≤ bR e)
    (x : Fin mE → Bool) (X : ∀ v : Fin N, Matrix (ι v) (ι v) ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    let E := hermExp (graphNetHam_isHermitian V bL bR hbL hbR x) t
    let O := piKronDep X ⊗ₖ (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)
    Tendsto (fun s : ℕ =>
      contractNet src dst (fun v => gpVec2 (V v) (X v) s t) (graphWireMat bL bR x (2 * s) (2 * t)))
      atTop (nhds ((E * O * E * O).trace)) := by
  have hlim := tendsto_trotter_list_twoCopy_trace (graphCellHam_isHermitian V bL bR)
    (graphBondList V bL bR hbL hbR x) (graphNetHam_isHermitian V bL bR hbL hbR x) rfl
    (piKronDep X ⊗ₖ (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) ht
  refine hlim.congr fun s => ?_
  exact graphNet_trotter_twoCopy V bL bR hbL hbR x X s ht

end GraphTrotter

/-! ## Section 3: Canonical Outward Star (`StarPiece`), `FreeCapPiece`, and Cell-Network Unitary Equivalences -/

section StarGraphEquiv

/-! ### Part 3A: Canonical Outward Star (`StarPiece`) & `FreeCapPiece` -/

/-- Local Hilbert-space index of a canonical outward star with one spin-1/2 center and
    `I`-indexed outward arms of `a` cells each (ordered `0 .. a-1` from the center outward). -/
abbrev StarIdx (I : Type*) (a : ℕ) := Fin 2 × (I → ChainIdx a)

/-- Private helper: `trHalfMat` unitarity and spin-1/2 conjugation. -/
private lemma trHalfMat_mul_conjTranspose_local : trHalfMat * trHalfMatᴴ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [trHalfMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma trHalfMat_conjTranspose_mul_local : trHalfMatᴴ * trHalfMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [trHalfMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma trHalfMat_conj_spinHalf_local (α : Fin 3) :
    trHalfMat * (spinHalfComp α).map (starRingEnd ℂ) * trHalfMatᴴ = -spinHalfComp α := by
  fin_cases α <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [trHalfMat, spinHalfComp, spinHalfX, spinHalfY, spinHalfZ, Matrix.mul_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat])

private lemma map_star_one_local {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℂ).map (starRingEnd ℂ) = 1 := by
  ext i j; simp [Matrix.one_apply]

private lemma map_star_kron_local {ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    (A ⊗ₖ B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) ⊗ₖ B.map (starRingEnd ℂ) := by
  ext ⟨a, b⟩ ⟨a', b'⟩; simp

private lemma trCellMat_conj_leftTipOp_local (α : Fin 3) :
    trCellMat * (leftTipOp α).map (starRingEnd ℂ) * trCellMatᴴ = -leftTipOp α := by
  have htrOne : trOneMat * trOneMatᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [trOneMat, Matrix.mul_apply, Fin.sum_univ_three]
  unfold trCellMat leftTipOp
  rw [map_star_kron_local, map_star_kron_local, map_star_one_local, map_star_one_local,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one, trHalfMat_conj_spinHalf_local α,
    htrOne, trHalfMat_mul_conjTranspose_local]
  ext ⟨a, d, b⟩ ⟨a', d', b'⟩; simp [Matrix.kroneckerMap_apply]

private lemma trCellMat_conj_rightTipOp_local (α : Fin 3) :
    trCellMat * (rightTipOp α).map (starRingEnd ℂ) * trCellMatᴴ = -rightTipOp α := by
  have htrOne : trOneMat * trOneMatᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [trOneMat, Matrix.mul_apply, Fin.sum_univ_three]
  unfold trCellMat rightTipOp
  rw [map_star_kron_local, map_star_kron_local, map_star_one_local, map_star_one_local,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.mul_one, trHalfMat_conj_spinHalf_local α,
    htrOne, trHalfMat_mul_conjTranspose_local]
  ext ⟨a, d, b⟩ ⟨a', d', b'⟩; simp [Matrix.kroneckerMap_apply]

/-- General dependent Kronecker product over an arbitrary `Fintype` index set `I`. -/
def genPiKron {I : Type*} [Fintype I] {κ : I → Type*}
    (f : ∀ r : I, Matrix (κ r) (κ r) ℂ) : Matrix (∀ r, κ r) (∀ r, κ r) ℂ :=
  Matrix.of fun u v => ∏ r : I, f r (u r) (v r)

/-- Single-site operator embedded at `r₀ : I` on `∀ r : I, κ r`. -/
def genPiOpAt {I : Type*} [Fintype I] [DecidableEq I] {κ : I → Type*} [∀ r, DecidableEq (κ r)]
    (r₀ : I) (M : Matrix (κ r₀) (κ r₀) ℂ) : Matrix (∀ r, κ r) (∀ r, κ r) ℂ :=
  Matrix.of fun u v => if ∀ r : I, r ≠ r₀ → u r = v r then M (u r₀) (v r₀) else 0

/-- Sum of single-site operators over an arbitrary `Fintype` index set `I`. -/
def genPiSum {I : Type*} [Fintype I] [DecidableEq I] {κ : I → Type*} [∀ r, DecidableEq (κ r)]
    (f : ∀ r : I, Matrix (κ r) (κ r) ℂ) : Matrix (∀ r, κ r) (∀ r, κ r) ℂ :=
  ∑ r : I, genPiOpAt (κ := κ) r (f r)

lemma genPiOpAt_eq_genPiKron {I : Type*} [Fintype I] [DecidableEq I]
    {κ : I → Type*} [∀ r, DecidableEq (κ r)]
    (r₀ : I) (M : Matrix (κ r₀) (κ r₀) ℂ) :
    genPiOpAt (κ := κ) r₀ M =
      genPiKron (κ := κ) (fun r => if h : r = r₀ then h ▸ M else 1) := by
  ext u v
  simp only [genPiOpAt, genPiKron, Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), dite_eq_left rfl]
  have hprod : ∏ r ∈ Finset.univ.erase r₀,
      ((if h : r = r₀ then h ▸ M else (1 : Matrix (κ r) (κ r) ℂ)) (u r) (v r)) =
      if ∀ r : I, r ≠ r₀ → u r = v r then 1 else 0 := by
    by_cases hall : ∀ r : I, r ≠ r₀ → u r = v r
    · rw [ite_eq_left hall]
      refine Finset.prod_eq_one fun r hr => ?_
      have hne : r ≠ r₀ := Finset.ne_of_mem_erase hr
      rw [dite_eq_right hne, Matrix.one_apply, ite_eq_left (hall r hne)]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨r, hne, hne_uv⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r⟩) ?_
      rw [dite_eq_right hne, Matrix.one_apply, ite_eq_right hne_uv]
  rw [hprod]
  split_ifs <;> simp

lemma genPiKron_one {I : Type*} [Fintype I] {κ : I → Type*} [∀ r, DecidableEq (κ r)] :
    genPiKron (κ := κ) (fun _ => (1 : Matrix _ _ ℂ)) = 1 := by
  ext u v
  simp only [genPiKron, Matrix.of_apply, Matrix.one_apply]
  by_cases h : u = v
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ r : I, u r ≠ v r := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨r, hr⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

lemma genPiKron_mul {I : Type*} [Fintype I] [DecidableEq I] {κ : I → Type*} [∀ r, Fintype (κ r)]
    (f g : ∀ r : I, Matrix (κ r) (κ r) ℂ) :
    genPiKron f * genPiKron g = genPiKron (fun r => f r * g r) := by
  ext u v
  simp only [Matrix.mul_apply, genPiKron, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun r x => f r (u r) x * g r x (v r)).symm

lemma genPiKron_conjTranspose {I : Type*} [Fintype I] {κ : I → Type*}
    (f : ∀ r : I, Matrix (κ r) (κ r) ℂ) :
    (genPiKron f)ᴴ = genPiKron (fun r => (f r)ᴴ) := by
  ext u v; simp [genPiKron, conjTranspose_apply]

lemma genPiOpAt_isHermitian {I : Type*} [Fintype I] [DecidableEq I]
    {κ : I → Type*} [∀ r, DecidableEq (κ r)] (r₀ : I) {M : Matrix (κ r₀) (κ r₀) ℂ}
    (hM : M.IsHermitian) : (genPiOpAt (κ := κ) r₀ M).IsHermitian := by
  ext u v
  simp only [conjTranspose_apply, genPiOpAt, Matrix.of_apply]
  have hiff : (∀ r : I, r ≠ r₀ → v r = u r) ↔ (∀ r : I, r ≠ r₀ → u r = v r) :=
    ⟨fun h r hr => (h r hr).symm, fun h r hr => (h r hr).symm⟩
  by_cases h : ∀ r : I, r ≠ r₀ → u r = v r
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    exact congrFun (congrFun hM.eq (u r₀)) (v r₀)
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h, star_zero]

lemma genPiSum_isHermitian {I : Type*} [Fintype I] [DecidableEq I]
    {κ : I → Type*} [∀ r, DecidableEq (κ r)] (f : ∀ r : I, Matrix (κ r) (κ r) ℂ)
    (hf : ∀ r, (f r).IsHermitian) : (genPiSum f).IsHermitian := by
  unfold genPiSum
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun r _ => (genPiOpAt_isHermitian r (hf r)).eq

lemma genPiOpAt_smul {I : Type*} [Fintype I] [DecidableEq I]
    {κ : I → Type*} [∀ r, DecidableEq (κ r)] (r₀ : I) (c : ℂ) (M : Matrix (κ r₀) (κ r₀) ℂ) :
    genPiOpAt (κ := κ) r₀ (c • M) = c • genPiOpAt (κ := κ) r₀ M := by
  ext u v; simp only [genPiOpAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma map_star_genPiOpAt {I : Type*} [Fintype I] [DecidableEq I]
    {κ : I → Type*} [∀ r, DecidableEq (κ r)] (r₀ : I) (M : Matrix (κ r₀) (κ r₀) ℂ) :
    (genPiOpAt (κ := κ) r₀ M).map (starRingEnd ℂ) = genPiOpAt (κ := κ) r₀ (M.map (starRingEnd ℂ)) := by
  ext u v; simp only [Matrix.map_apply, genPiOpAt, Matrix.of_apply]; split_ifs <;> simp

lemma genPiKron_conj_genPiOpAt {I : Type*} [Fintype I] [DecidableEq I]
    {κ : I → Type*} [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)]
    (U : ∀ r : I, Matrix (κ r) (κ r) ℂ) (hU : ∀ r, U r * (U r)ᴴ = 1)
    (r₀ : I) (M : Matrix (κ r₀) (κ r₀) ℂ) :
    genPiKron U * genPiOpAt (κ := κ) r₀ M * (genPiKron U)ᴴ =
      genPiOpAt (κ := κ) r₀ (U r₀ * M * (U r₀)ᴴ) := by
  rw [genPiKron_conjTranspose, genPiOpAt_eq_genPiKron, genPiOpAt_eq_genPiKron,
    genPiKron_mul, genPiKron_mul]
  congr 1; funext r
  by_cases hr : r = r₀
  · subst hr; simp
  · simp [hr, hU r]

lemma opNormBoundGen_genPiOpAt {I : Type*} [Fintype I] [DecidableEq I]
    {κ : I → Type*} [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)]
    (r₀ : I) {M : Matrix (κ r₀) (κ r₀) ℂ} {c : ℝ} (hM : opNormBoundGen M c) :
    opNormBoundGen (genPiOpAt (κ := κ) r₀ M) c := by
  refine ⟨hM.1, fun v => ?_⟩
  let e : (∀ r : I, κ r) ≃ κ r₀ × (∀ s : {r : I // r ≠ r₀}, κ s.1) :=
    { toFun := fun f => (f r₀, fun s => f s.1)
      invFun := fun ⟨a, g⟩ r => if h : r = r₀ then h.symm ▸ a else g ⟨r, h⟩
      left_inv := fun f => by funext r; dsimp only; split_ifs with h; subst h; rfl; rfl
      right_inv := fun ⟨a, g⟩ => by apply Prod.ext; simp; funext ⟨r, hr⟩; simp [hr] }
  have hact : ∀ (a : κ r₀) (g : ∀ s : {r : I // r ≠ r₀}, κ s.1),
      (genPiOpAt (κ := κ) r₀ M *ᵥ v) (e.symm (a, g)) =
        (M *ᵥ (fun b => v (e.symm (b, g)))) a := fun a g => by
    simp only [Matrix.mulVec, dotProduct]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single g]
    · refine Finset.sum_congr rfl fun b _ => ?_
      have hall : ∀ r, r ≠ r₀ → e.symm (a, g) r = e.symm (b, g) r := fun r hr => by simp [e, hr]
      have ha : e.symm (a, g) r₀ = a := by simp [e]
      have hb : e.symm (b, g) r₀ = b := by simp [e]
      simp only [genPiOpAt, Matrix.of_apply, ite_eq_left hall, ha, hb]
    · intro g' _ hne
      refine Finset.sum_eq_zero fun b _ => ?_
      have hnot : ¬ ∀ r, r ≠ r₀ → e.symm (a, g) r = e.symm (b, g') r := by
        intro h; apply hne; funext ⟨r, hr⟩; simpa [e, hr] using (h r hr).symm
      simp [genPiOpAt, hnot]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hns : ∀ (w : (∀ r : I, κ r) → ℂ),
      normSqG w = ∑ g : ∀ s : {r : I // r ≠ r₀}, κ s.1, normSqG (fun a => w (e.symm (a, g))) := fun w => by
    unfold normSqG
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [hns (genPiOpAt (κ := κ) r₀ M *ᵥ v), hns v, Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  have hfun : (fun a => (genPiOpAt (κ := κ) r₀ M *ᵥ v) (e.symm (a, g))) =
      M *ᵥ (fun b => v (e.symm (b, g))) := funext fun a => hact a g
  rw [hfun]
  exact hM.2 (fun b => v (e.symm (b, g)))

private lemma map_star_cellOpAt_local (m : ℕ) (i : Fin m) (M : Matrix CellIdx CellIdx ℂ) :
    (cellOpAt m i M).map (starRingEnd ℂ) = cellOpAt m i (M.map (starRingEnd ℂ)) := by
  ext u v; simp only [Matrix.map_apply, cellOpAt, Matrix.of_apply]; split_ifs <;> simp

private lemma chainKron_conjTranspose_local (m : ℕ) (f : Fin m → Matrix CellIdx CellIdx ℂ) :
    (chainKron m f)ᴴ = chainKron m (fun i => (f i)ᴴ) := by
  ext u v; simp [chainKron, conjTranspose_apply]

private lemma chainKron_conj_cellOpAt_local (m : ℕ) (U : Matrix CellIdx CellIdx ℂ)
    (hU : U * Uᴴ = 1) (i : Fin m) (M : Matrix CellIdx CellIdx ℂ) :
    chainKron m (fun _ => U) * cellOpAt m i M * (chainKron m (fun _ => U))ᴴ =
      cellOpAt m i (U * M * Uᴴ) := by
  rw [chainKron_conjTranspose_local, cellOpAt_eq_chainKron, cellOpAt_eq_chainKron,
    chainKron_mul, chainKron_mul]
  congr 1; funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, hU]

private lemma opNormBoundGen_cellOpAt_local (m : ℕ) (i : Fin m)
    {M : Matrix CellIdx CellIdx ℂ} {c : ℝ} (hM : opNormBoundGen M c) :
    opNormBoundGen (cellOpAt m i M) c := by
  have heq : cellOpAt m i M = genPiOpAt (κ := fun _ : Fin m => CellIdx) i M := by
    ext u v; simp [cellOpAt, genPiOpAt]
  rw [heq]; exact opNormBoundGen_genPiOpAt i hM

private lemma opNormBoundGen_one_local {ι : Type*} [Fintype ι] [DecidableEq ι] :
    opNormBoundGen (1 : Matrix ι ι ℂ) 1 :=
  ⟨by norm_num, fun v => by simp⟩

private lemma sum_isHermitian_local {α ι : Type*} [Fintype α]
    (f : α → Matrix ι ι ℂ) (hf : ∀ x, (f x).IsHermitian) : (∑ x, f x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun x _ => (hf x).eq

private lemma map_star_sum_local {α ι : Type*} [Fintype α]
    (f : α → Matrix ι ι ℂ) :
    (∑ x, f x).map (starRingEnd ℂ) = ∑ x, (f x).map (starRingEnd ℂ) := by
  ext u v; simp [Matrix.sum_apply]

private lemma map_star_add_local {ι : Type*} (A B : Matrix ι ι ℂ) :
    (A + B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) + B.map (starRingEnd ℂ) := by
  ext u v; simp

private lemma map_star_mul_local {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext u v; simp [Matrix.mul_apply]

/-- Canonical outward star Hamiltonian on `StarIdx I a = Fin 2 × (I → ChainIdx a)`:
    sum of `openChainHam a` on each arm `r : I` plus center-to-cell-0 connector bonds
    `∑_r ∑_β s_center^β ⊗ leftTipOp_0^β`. -/
def starHam (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (ha : 1 ≤ a) :
    Matrix (StarIdx I a) (StarIdx I a) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ genPiSum (κ := fun _ : I => ChainIdx a) (fun _ => openChainHam a) +
  ∑ r : I, ∑ β : Fin 3,
    spinHalfComp β ⊗ₖ genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a ⟨0, ha⟩ (leftTipOp β))

lemma starHam_isHermitian (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (ha : 1 ≤ a) :
    (starHam I a ha).IsHermitian := by
  unfold starHam
  refine (kron_isHermitian_local Matrix.isHermitian_one
    (genPiSum_isHermitian (κ := fun _ : I => ChainIdx a) (fun _ => openChainHam a)
      (fun _ => openChainHam_isHermitian a))).add ?_
  refine sum_isHermitian_local _ fun r => sum_isHermitian_local _ fun β => ?_
  refine kron_isHermitian_local (spinHalfComp_isHermitian β)
    (genPiOpAt_isHermitian r (piOpAt_isHermitian_local (κ := fun _ : Fin a => CellIdx) ⟨0, ha⟩ (leftTipOp_isHermitian β)))

/-- Outer tip operator `rightTipOp β` on the far cell `a - 1` of arm `r : I` of `StarIdx I a`. -/
def starTip (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (ha : 1 ≤ a) (r : I) (β : Fin 3) :
    Matrix (StarIdx I a) (StarIdx I a) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
    genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a ⟨a - 1, by omega⟩ (rightTipOp β))

lemma starTip_isHermitian (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (ha : 1 ≤ a)
    (r : I) (β : Fin 3) : (starTip I a ha r β).IsHermitian :=
  kron_isHermitian_local Matrix.isHermitian_one
    (genPiOpAt_isHermitian r (piOpAt_isHermitian_local (κ := fun _ : Fin a => CellIdx) ⟨a - 1, by omega⟩ (rightTipOp_isHermitian β)))

lemma opNormBoundGen_starTip (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (ha : 1 ≤ a)
    (r : I) (β : Fin 3) : opNormBoundGen (starTip I a ha r β) (1 / 2) := by
  unfold starTip
  have h := opNormBoundGen_kron (opNormBoundGen_one_local (ι := Fin 2))
    (opNormBoundGen_genPiOpAt (κ := fun _ : I => ChainIdx a) r
      (opNormBoundGen_cellOpAt_local a ⟨a - 1, by omega⟩ (opNormBoundGen_rightTipOp β)))
  simpa only [one_mul] using h

/-- Time-reversal unitary `U_TR = trHalfMat ⊗ (⊗_{r : I} ⊗_{i : Fin a} trCellMat)` on `StarIdx I a`. -/
def starTimeRev (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) :
    Matrix (StarIdx I a) (StarIdx I a) ℂ :=
  trHalfMat ⊗ₖ genPiKron (κ := fun _ : I => ChainIdx a) (fun _ => chainKron a (fun _ => trCellMat))

lemma starTimeRev_mul_conjTranspose (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) :
    starTimeRev I a * (starTimeRev I a)ᴴ = 1 := by
  unfold starTimeRev
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, trHalfMat_mul_conjTranspose_local,
    genPiKron_conjTranspose, genPiKron_mul]
  have h1 : (fun _ : I => chainKron a (fun _ => trCellMat) * (chainKron a (fun _ => trCellMat))ᴴ) =
      fun _ : I => (1 : Matrix (ChainIdx a) (ChainIdx a) ℂ) := by
    funext _
    rw [chainKron_conjTranspose_local, chainKron_mul]
    simp_rw [trCellMat_mul_conjTranspose]
    exact chainKron_one a
  rw [h1, genPiKron_one (κ := fun _ : I => ChainIdx a), Matrix.one_kronecker_one]

lemma starTimeRev_conjTranspose_mul (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) :
    (starTimeRev I a)ᴴ * starTimeRev I a = 1 := by
  unfold starTimeRev
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, trHalfMat_conjTranspose_mul_local,
    genPiKron_conjTranspose, genPiKron_mul]
  have h1 : (fun _ : I => (chainKron a (fun _ => trCellMat))ᴴ * chainKron a (fun _ => trCellMat)) =
      fun _ : I => (1 : Matrix (ChainIdx a) (ChainIdx a) ℂ) := by
    funext _
    rw [chainKron_conjTranspose_local, chainKron_mul]
    simp_rw [trCellMat_conjTranspose_mul]
    exact chainKron_one a
  rw [h1, genPiKron_one (κ := fun _ : I => ChainIdx a), Matrix.one_kronecker_one]

private lemma chainTr_conj_openChainHam (a : ℕ) :
    chainKron a (fun _ => trCellMat) * (openChainHam a).map (starRingEnd ℂ) *
      (chainKron a (fun _ => trCellMat))ᴴ = openChainHam a := by
  have hU2 : (chainKron a (fun _ => trCellMat))ᴴ * chainKron a (fun _ => trCellMat) = 1 := by
    rw [chainKron_conjTranspose_local, chainKron_mul]; simp_rw [trCellMat_conjTranspose_mul]; exact chainKron_one a
  unfold openChainHam
  rw [map_star_add_local, Matrix.mul_add, Matrix.add_mul]
  congr 1
  · rw [map_star_sum_local, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_star_cellOpAt_local, chainKron_conj_cellOpAt_local a trCellMat trCellMat_mul_conjTranspose,
      trCellMat_conj_cellHam]
  · rw [map_star_sum_local, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold chainConnector
    rw [map_star_sum_local, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_star_mul_local, map_star_cellOpAt_local, map_star_cellOpAt_local]
    set U := chainKron a (fun _ => trCellMat)
    calc U * (cellOpAt a ⟨j.val, by omega⟩ ((rightTipOp β).map (starRingEnd ℂ)) *
            cellOpAt a ⟨j.val + 1, by omega⟩ ((leftTipOp β).map (starRingEnd ℂ))) * Uᴴ
        = (U * cellOpAt a ⟨j.val, by omega⟩ ((rightTipOp β).map (starRingEnd ℂ)) * Uᴴ) *
          (U * cellOpAt a ⟨j.val + 1, by omega⟩ ((leftTipOp β).map (starRingEnd ℂ)) * Uᴴ) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul]
      _ = cellOpAt a ⟨j.val, by omega⟩ (-rightTipOp β) * cellOpAt a ⟨j.val + 1, by omega⟩ (-leftTipOp β) := by
            rw [chainKron_conj_cellOpAt_local a trCellMat trCellMat_mul_conjTranspose,
                chainKron_conj_cellOpAt_local a trCellMat trCellMat_mul_conjTranspose,
                trCellMat_conj_rightTipOp_local, trCellMat_conj_leftTipOp_local]
      _ = cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β) * cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β) := by
            have hneg : ∀ (i : Fin a) (M : Matrix CellIdx CellIdx ℂ), cellOpAt a i (-M) = -cellOpAt a i M := by
              intro i M; rw [← neg_one_smul ℂ M, cellOpAt_smul_local, neg_one_smul]
            rw [hneg, hneg, neg_mul_neg]

lemma starTimeRev_conj_starHam (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (ha : 1 ≤ a) :
    starTimeRev I a * (starHam I a ha).map (starRingEnd ℂ) * (starTimeRev I a)ᴴ =
      starHam I a ha := by
  have hUarm : ∀ _ : I, chainKron a (fun _ => trCellMat) * (chainKron a (fun _ => trCellMat))ᴴ = 1 := fun _ => by
    rw [chainKron_conjTranspose_local, chainKron_mul]; simp_rw [trCellMat_mul_conjTranspose]; exact chainKron_one a
  unfold starHam starTimeRev
  rw [map_star_add_local, Matrix.mul_add, Matrix.add_mul]
  congr 1
  · rw [map_star_kron_local, map_star_one_local, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, trHalfMat_mul_conjTranspose_local]
    congr 1
    unfold genPiSum
    rw [map_star_sum_local, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_star_genPiOpAt, genPiKron_conj_genPiOpAt (κ := fun _ : I => ChainIdx a) _ hUarm r, chainTr_conj_openChainHam]
  · rw [map_star_sum_local, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_star_sum_local, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_star_kron_local, map_star_genPiOpAt, map_star_cellOpAt_local, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      trHalfMat_conj_spinHalf_local β,
      genPiKron_conj_genPiOpAt (κ := fun _ : I => ChainIdx a) _ hUarm r,
      chainKron_conj_cellOpAt_local a trCellMat trCellMat_mul_conjTranspose,
      trCellMat_conj_leftTipOp_local β]
    have hneg_cell : cellOpAt a ⟨0, ha⟩ (-leftTipOp β) = -cellOpAt a ⟨0, ha⟩ (leftTipOp β) := by
      rw [← neg_one_smul ℂ (leftTipOp β), cellOpAt_smul_local, neg_one_smul]
    have hneg_pi : genPiOpAt (κ := fun _ : I => ChainIdx a) r (-cellOpAt a ⟨0, ha⟩ (leftTipOp β)) =
        -genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a ⟨0, ha⟩ (leftTipOp β)) := by
      rw [← neg_one_smul ℂ (cellOpAt a ⟨0, ha⟩ (leftTipOp β)), genPiOpAt_smul, neg_one_smul]
    rw [hneg_cell, hneg_pi]
    ext ⟨u, v⟩ ⟨u', v'⟩; simp [Matrix.kroneckerMap_apply]

lemma starTimeRev_conj_starTip (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (ha : 1 ≤ a)
    (r : I) (β : Fin 3) :
    starTimeRev I a * (starTip I a ha r β).map (starRingEnd ℂ) * (starTimeRev I a)ᴴ =
      -starTip I a ha r β := by
  have hUarm : ∀ _ : I, chainKron a (fun _ => trCellMat) * (chainKron a (fun _ => trCellMat))ᴴ = 1 := fun _ => by
    rw [chainKron_conjTranspose_local, chainKron_mul]; simp_rw [trCellMat_mul_conjTranspose]; exact chainKron_one a
  unfold starTip starTimeRev
  rw [map_star_kron_local, map_star_one_local, map_star_genPiOpAt, map_star_cellOpAt_local,
    Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, trHalfMat_mul_conjTranspose_local,
    genPiKron_conj_genPiOpAt (κ := fun _ : I => ChainIdx a) _ hUarm r,
    chainKron_conj_cellOpAt_local a trCellMat trCellMat_mul_conjTranspose,
    trCellMat_conj_rightTipOp_local β]
  have hneg_cell : cellOpAt a ⟨a - 1, by omega⟩ (-rightTipOp β) = -cellOpAt a ⟨a - 1, by omega⟩ (rightTipOp β) := by
    rw [← neg_one_smul ℂ (rightTipOp β), cellOpAt_smul_local, neg_one_smul]
  have hneg_pi : genPiOpAt (κ := fun _ : I => ChainIdx a) r (-cellOpAt a ⟨a - 1, by omega⟩ (rightTipOp β)) =
      -genPiOpAt (κ := fun _ : I => ChainIdx a) r (cellOpAt a ⟨a - 1, by omega⟩ (rightTipOp β)) := by
    rw [← neg_one_smul ℂ (cellOpAt a ⟨a - 1, by omega⟩ (rightTipOp β)), genPiOpAt_smul, neg_one_smul]
  rw [hneg_cell, hneg_pi]
  ext ⟨u, v⟩ ⟨u', v'⟩; simp [Matrix.kroneckerMap_apply]

/-- Canonical outward star packaged as a `GraphPiece (StarIdx I a) I`. -/
def starPiece (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (ha : 1 ≤ a) :
    GraphPiece (StarIdx I a) I where
  H := starHam I a ha
  hH := starHam_isHermitian I a ha
  tip := starTip I a ha
  htip := starTip_isHermitian I a ha
  U := starTimeRev I a
  hU1 := starTimeRev_mul_conjTranspose I a
  hU2 := starTimeRev_conjTranspose_mul I a
  hUH := starTimeRev_conj_starHam I a ha
  hUtip := starTimeRev_conj_starTip I a ha

/-- Global axis-`α` half-turn involution on `StarIdx I a`:
    `(2 s^α) ⊗ (⊗_{r : I} ⊗_{i : Fin a} cellHalfTurn α)`. -/
def starHalfTurn (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (α : Fin 3) :
    Matrix (StarIdx I a) (StarIdx I a) ℂ :=
  ((2 : ℂ) • spinHalfComp α) ⊗ₖ
    genPiKron (κ := fun _ : I => ChainIdx a) (fun _ => chainKron a (fun _ => cellHalfTurn α))

private lemma pauliHalf_isHermitian_local (α : Fin 3) :
    ((2 : ℂ) • spinHalfComp α).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (spinHalfComp_isHermitian α).eq]; simp

private lemma pauliHalf_mul_self_local (α : Fin 3) :
    ((2 : ℂ) • spinHalfComp α) * ((2 : ℂ) • spinHalfComp α) = 1 := by
  fin_cases α <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [spinHalfComp, spinHalfX, spinHalfY, spinHalfZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq])

private lemma pauliHalf_conj_spinHalf_local (α β : Fin 3) :
    ((2 : ℂ) • spinHalfComp α) * spinHalfComp β * ((2 : ℂ) • spinHalfComp α) =
      (if α = β then (1 : ℂ) else -1) • spinHalfComp β := by
  fin_cases α <;> fin_cases β <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [spinHalfComp, spinHalfX, spinHalfY, spinHalfZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring)

private lemma cellHalfTurn_isHermitian_local (α : Fin 3) : (cellHalfTurn α).IsHermitian := by
  have h1 : (spin1HalfTurn α).IsHermitian := by
    fin_cases α <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [spin1HalfTurn, spin1RotX])
  unfold cellHalfTurn
  exact kron_isHermitian_local (pauliHalf_isHermitian_local α)
    (kron_isHermitian_local h1 (pauliHalf_isHermitian_local α))

private lemma cellHalfTurn_mul_self_local (α : Fin 3) :
    cellHalfTurn α * cellHalfTurn α = 1 := by
  have h1 : spin1HalfTurn α * spin1HalfTurn α = 1 := by
    fin_cases α <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [spin1HalfTurn, spin1RotX, Matrix.mul_apply, Fin.sum_univ_three])
  unfold cellHalfTurn
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    pauliHalf_mul_self_local, h1, Matrix.one_kronecker_one, Matrix.one_kronecker_one]

private lemma cellHalfTurn_conj_cellHam_local (α : Fin 3) :
    cellHalfTurn α * cellHam * cellHalfTurn α = cellHam := by
  have h1s :
      spin1HalfTurn α * spin1X * spin1HalfTurn α = (if α = 0 then (1 : ℂ) else -1) • spin1X ∧
      spin1HalfTurn α * spin1Y * spin1HalfTurn α = (if α = 1 then (1 : ℂ) else -1) • spin1Y ∧
      spin1HalfTurn α * spin1Z * spin1HalfTurn α = (if α = 2 then (1 : ℂ) else -1) • spin1Z := by
    fin_cases α <;> refine ⟨?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [spin1HalfTurn, spin1RotX, spin1X, spin1Y, spin1Z, Matrix.mul_apply, Fin.sum_univ_three])
  have hkron : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ),
      cellHalfTurn α * (A ⊗ₖ (B ⊗ₖ C)) * cellHalfTurn α =
        (((2 : ℂ) • spinHalfComp α) * A * ((2 : ℂ) • spinHalfComp α)) ⊗ₖ
          ((spin1HalfTurn α * B * spin1HalfTurn α) ⊗ₖ
            (((2 : ℂ) • spinHalfComp α) * C * ((2 : ℂ) • spinHalfComp α))) := fun A B C => by
    unfold cellHalfTurn
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  have h1 : ((2 : ℂ) • spinHalfComp α) * (1 : Matrix (Fin 2) (Fin 2) ℂ) * ((2 : ℂ) • spinHalfComp α) = 1 := by
    rw [Matrix.mul_one, pauliHalf_mul_self_local]
  have hterm : ∀ (β : Fin 3) (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ),
      ((if α = β then (1 : ℂ) else -1) • A) ⊗ₖ (((if α = β then (1 : ℂ) else -1) • B) ⊗ₖ C) = A ⊗ₖ (B ⊗ₖ C) ∧
      A ⊗ₖ (((if α = β then (1 : ℂ) else -1) • B) ⊗ₖ ((if α = β then (1 : ℂ) else -1) • C)) = A ⊗ₖ (B ⊗ₖ C) := by
    intro β A B C
    by_cases h : α = β <;> (constructor <;> ext ⟨a, d, b⟩ ⟨a', d', b'⟩ <;> simp [h, Matrix.kroneckerMap_apply])
  have hX2 : ((2 : ℂ) • spinHalfComp α) * spinHalfX * ((2 : ℂ) • spinHalfComp α) =
      (if α = 0 then (1 : ℂ) else -1) • spinHalfX := pauliHalf_conj_spinHalf_local α 0
  have hY2 : ((2 : ℂ) • spinHalfComp α) * spinHalfY * ((2 : ℂ) • spinHalfComp α) =
      (if α = 1 then (1 : ℂ) else -1) • spinHalfY := pauliHalf_conj_spinHalf_local α 1
  have hZ2 : ((2 : ℂ) • spinHalfComp α) * spinHalfZ * ((2 : ℂ) • spinHalfComp α) =
      (if α = 2 then (1 : ℂ) else -1) • spinHalfZ := pauliHalf_conj_spinHalf_local α 2
  unfold cellHam
  simp only [Matrix.mul_add, Matrix.add_mul, hkron, h1s.1, h1s.2.1, h1s.2.2, hX2, hY2, hZ2, h1]
  rw [(hterm 0 _ _ _).1, (hterm 1 _ _ _).1, (hterm 2 _ _ _).1,
      (hterm 0 _ _ _).2, (hterm 1 _ _ _).2, (hterm 2 _ _ _).2]

private lemma cellHalfTurn_conj_leftTipOp_local (α β : Fin 3) :
    cellHalfTurn α * leftTipOp β * cellHalfTurn α =
      ((axisHalfTurnLabelSign α ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) • leftTipOp β := by
  have h1 : ((2 : ℂ) • spinHalfComp α) * (1 : Matrix (Fin 2) (Fin 2) ℂ) * ((2 : ℂ) • spinHalfComp α) = 1 := by
    rw [Matrix.mul_one, pauliHalf_mul_self_local]
  have h13 : spin1HalfTurn α * (1 : Matrix (Fin 3) (Fin 3) ℂ) * spin1HalfTurn α = 1 := by
    rw [Matrix.mul_one]
    fin_cases α <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [spin1HalfTurn, spin1RotX, Matrix.mul_apply, Fin.sum_univ_three])
  have hsign : ((axisHalfTurnLabelSign α ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) = if α = β then 1 else -1 := by
    fin_cases α <;> fin_cases β <;> simp [axisHalfTurnLabelSign]
  unfold cellHalfTurn leftTipOp
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    pauliHalf_conj_spinHalf_local α β, h13, h1, hsign]
  ext ⟨a, d, b⟩ ⟨a', d', b'⟩; by_cases h : α = β <;> simp [h, Matrix.kroneckerMap_apply]

private lemma cellHalfTurn_conj_rightTipOp_local (α β : Fin 3) :
    cellHalfTurn α * rightTipOp β * cellHalfTurn α =
      ((axisHalfTurnLabelSign α ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) • rightTipOp β := by
  have h1 : ((2 : ℂ) • spinHalfComp α) * (1 : Matrix (Fin 2) (Fin 2) ℂ) * ((2 : ℂ) • spinHalfComp α) = 1 := by
    rw [Matrix.mul_one, pauliHalf_mul_self_local]
  have h13 : spin1HalfTurn α * (1 : Matrix (Fin 3) (Fin 3) ℂ) * spin1HalfTurn α = 1 := by
    rw [Matrix.mul_one]
    fin_cases α <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [spin1HalfTurn, spin1RotX, Matrix.mul_apply, Fin.sum_univ_three])
  have hsign : ((axisHalfTurnLabelSign α ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) = if α = β then 1 else -1 := by
    fin_cases α <;> fin_cases β <;> simp [axisHalfTurnLabelSign]
  unfold cellHalfTurn rightTipOp
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    pauliHalf_conj_spinHalf_local α β, h13, h1, hsign]
  ext ⟨a, d, b⟩ ⟨a', d', b'⟩; by_cases h : α = β <;> simp [h, Matrix.kroneckerMap_apply]

lemma starHalfTurn_isHermitian (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (α : Fin 3) :
    (starHalfTurn I a α).IsHermitian := by
  unfold starHalfTurn
  refine kron_isHermitian_local (pauliHalf_isHermitian_local α) ?_
  rw [Matrix.IsHermitian, genPiKron_conjTranspose]
  congr 1; funext _
  rw [chainKron_conjTranspose_local]
  congr 1; funext _
  exact (cellHalfTurn_isHermitian_local α).eq

lemma starHalfTurn_mul_self (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (α : Fin 3) :
    starHalfTurn I a α * starHalfTurn I a α = 1 := by
  unfold starHalfTurn
  rw [← Matrix.mul_kronecker_mul, pauliHalf_mul_self_local, genPiKron_mul]
  have h1 : (fun _ : I => chainKron a (fun _ => cellHalfTurn α) * chainKron a (fun _ => cellHalfTurn α)) =
      fun _ : I => (1 : Matrix (ChainIdx a) (ChainIdx a) ℂ) := by
    funext _; rw [chainKron_mul]; simp_rw [cellHalfTurn_mul_self_local]; exact chainKron_one a
  rw [h1, genPiKron_one (κ := fun _ : I => ChainIdx a), Matrix.one_kronecker_one]

lemma starHalfTurn_conj_starHam (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (ha : 1 ≤ a)
    (α : Fin 3) :
    starHalfTurn I a α * starHam I a ha * (starHalfTurn I a α)ᴴ = starHam I a ha := by
  rw [(starHalfTurn_isHermitian I a α).eq]
  have hch_H : (chainKron a (fun _ => cellHalfTurn α))ᴴ = chainKron a (fun _ => cellHalfTurn α) := by
    rw [chainKron_conjTranspose_local]; congr 1; funext _; exact (cellHalfTurn_isHermitian_local α).eq
  have hch_1 : chainKron a (fun _ => cellHalfTurn α) * (chainKron a (fun _ => cellHalfTurn α))ᴴ = 1 := by
    rw [hch_H, chainKron_mul]; simp_rw [cellHalfTurn_mul_self_local]; exact chainKron_one a
  have hch_conj : ∀ (i : Fin a) (M : Matrix CellIdx CellIdx ℂ),
      chainKron a (fun _ => cellHalfTurn α) * cellOpAt a i M * chainKron a (fun _ => cellHalfTurn α) =
        cellOpAt a i (cellHalfTurn α * M * cellHalfTurn α) := fun i M => by
    have h := chainKron_conj_cellOpAt_local a (cellHalfTurn α)
      (by rw [(cellHalfTurn_isHermitian_local α).eq]; exact cellHalfTurn_mul_self_local α) i M
    simpa only [hch_H, (cellHalfTurn_isHermitian_local α).eq] using h
  have hopen : chainKron a (fun _ => cellHalfTurn α) * openChainHam a *
      chainKron a (fun _ => cellHalfTurn α) = openChainHam a := by
    set U := chainKron a (fun _ => cellHalfTurn α)
    have hUU : U * U = 1 := by rw [hch_H] at hch_1; exact hch_1
    unfold openChainHam
    rw [Matrix.mul_add, Matrix.add_mul]
    congr 1
    · rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hch_conj, cellHalfTurn_conj_cellHam_local]
    · rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold chainConnector
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      calc U * (cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β) * cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β)) * U
          = (U * cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β) * U) *
            (U * cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β) * U) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U U, hUU, Matrix.one_mul]
        _ = cellOpAt a ⟨j.val, by omega⟩ (((axisHalfTurnLabelSign α ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) • rightTipOp β) *
            cellOpAt a ⟨j.val + 1, by omega⟩ (((axisHalfTurnLabelSign α ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) • leftTipOp β) := by
              rw [hch_conj, hch_conj, cellHalfTurn_conj_rightTipOp_local, cellHalfTurn_conj_leftTipOp_local]
        _ = cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β) * cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β) := by
              rw [cellOpAt_smul_local, cellOpAt_smul_local, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
              have hsq : ((axisHalfTurnLabelSign α ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) *
                  ((axisHalfTurnLabelSign α ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) = 1 := by
                fin_cases α <;> fin_cases β <;> simp [axisHalfTurnLabelSign]
              rw [hsq, one_smul]
  have hpi_H : (genPiKron (κ := fun _ : I => ChainIdx a) (fun _ => chainKron a (fun _ => cellHalfTurn α)))ᴴ =
      genPiKron (κ := fun _ : I => ChainIdx a) (fun _ => chainKron a (fun _ => cellHalfTurn α)) := by
    rw [genPiKron_conjTranspose]; congr 1; funext _; exact hch_H
  unfold starHam starHalfTurn
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, pauliHalf_mul_self_local]
    congr 1
    unfold genPiSum
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h := genPiKron_conj_genPiOpAt (κ := fun _ : I => ChainIdx a)
      (fun _ => chainKron a (fun _ => cellHalfTurn α)) (fun _ => hch_1) r (openChainHam a)
    rw [hpi_H, hch_H, hopen] at h
    exact h
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, pauliHalf_conj_spinHalf_local α β]
    have h := genPiKron_conj_genPiOpAt (κ := fun _ : I => ChainIdx a)
      (fun _ => chainKron a (fun _ => cellHalfTurn α)) (fun _ => hch_1) r
      (cellOpAt a ⟨0, ha⟩ (leftTipOp β))
    rw [hpi_H, hch_H, hch_conj, cellHalfTurn_conj_leftTipOp_local, cellOpAt_smul_local, genPiOpAt_smul] at h
    rw [h, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    have hsq : (if α = β then (1 : ℂ) else -1) *
        ((axisHalfTurnLabelSign α ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) = 1 := by
      fin_cases α <;> fin_cases β <;> simp [axisHalfTurnLabelSign]
    rw [hsq, one_smul]

lemma starHalfTurn_conj_starTip (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (ha : 1 ≤ a)
    (α : Fin 3) (r : I) (β : Fin 3) :
    starHalfTurn I a α * starTip I a ha r β * (starHalfTurn I a α)ᴴ =
      ((axisHalfTurnLabelSign α ⟨β.val + 1, by omega⟩ : ℝ) : ℂ) • starTip I a ha r β := by
  rw [(starHalfTurn_isHermitian I a α).eq]
  have hch_H : (chainKron a (fun _ => cellHalfTurn α))ᴴ = chainKron a (fun _ => cellHalfTurn α) := by
    rw [chainKron_conjTranspose_local]; congr 1; funext _; exact (cellHalfTurn_isHermitian_local α).eq
  have hch_1 : chainKron a (fun _ => cellHalfTurn α) * (chainKron a (fun _ => cellHalfTurn α))ᴴ = 1 := by
    rw [hch_H, chainKron_mul]; simp_rw [cellHalfTurn_mul_self_local]; exact chainKron_one a
  have hpi_H : (genPiKron (κ := fun _ : I => ChainIdx a) (fun _ => chainKron a (fun _ => cellHalfTurn α)))ᴴ =
      genPiKron (κ := fun _ : I => ChainIdx a) (fun _ => chainKron a (fun _ => cellHalfTurn α)) := by
    rw [genPiKron_conjTranspose]; congr 1; funext _; exact hch_H
  unfold starHalfTurn starTip
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, pauliHalf_mul_self_local]
  have h := genPiKron_conj_genPiOpAt (κ := fun _ : I => ChainIdx a)
    (fun _ => chainKron a (fun _ => cellHalfTurn α)) (fun _ => hch_1) r
    (cellOpAt a ⟨a - 1, by omega⟩ (rightTipOp β))
  have hc := chainKron_conj_cellOpAt_local a (cellHalfTurn α)
    (by rw [(cellHalfTurn_isHermitian_local α).eq]; exact cellHalfTurn_mul_self_local α)
    ⟨a - 1, by omega⟩ (rightTipOp β)
  rw [hch_H, (cellHalfTurn_isHermitian_local α).eq, cellHalfTurn_conj_rightTipOp_local,
    cellOpAt_smul_local] at hc
  rw [hpi_H, hch_H, hc, genPiOpAt_smul] at h
  rw [h, Matrix.kronecker_smul]

/-- Center-qubit Pauli operator `pauli1 γ ⊗ 1` on `StarIdx I a` (`γ : Fin 4`: `0=I, 1=X, 2=Y, 3=Z`). -/
def starCenterPauli (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (γ : Fin 4) :
    Matrix (StarIdx I a) (StarIdx I a) ℂ :=
  pauli1 γ ⊗ₖ (1 : Matrix (I → ChainIdx a) (I → ChainIdx a) ℂ)

lemma starCenterPauli_zero (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) :
    starCenterPauli I a 0 = 1 := by
  unfold starCenterPauli; rw [pauli1_zero, Matrix.one_kronecker_one]

lemma starCenterPauli_isHermitian (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (γ : Fin 4) :
    (starCenterPauli I a γ).IsHermitian :=
  kron_isHermitian_local (pauli1_isHermitian γ) Matrix.isHermitian_one

lemma starCenterPauli_mul_self (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (γ : Fin 4) :
    starCenterPauli I a γ * starCenterPauli I a γ = 1 := by
  unfold starCenterPauli
  rw [← Matrix.mul_kronecker_mul, pauli1_mul_self, Matrix.mul_one, Matrix.one_kronecker_one]

lemma opNormBoundGen_starCenterPauli (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (γ : Fin 4) :
    opNormBoundGen (starCenterPauli I a γ) 1 := by
  have h1 : opNormBoundGen (pauli1 γ) 1 := by
    refine ⟨by norm_num, fun v => ?_⟩
    have hns : normSqG (pauli1 γ *ᵥ v) = normSqG v := by
      fin_cases γ <;>
        simp [normSqG, pauli1, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Complex.normSq_neg, Complex.normSq_mul, add_comm]
    rw [hns]; simp
  unfold starCenterPauli
  simpa using opNormBoundGen_kron h1 opNormBoundGen_one_local

lemma starHalfTurn_conj_starCenterPauli (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ)
    (α : Fin 3) (γ : Fin 4) :
    starHalfTurn I a α * starCenterPauli I a γ * (starHalfTurn I a α)ᴴ =
      ((axisHalfTurnLabelSign α γ : ℝ) : ℂ) • starCenterPauli I a γ := by
  rw [(starHalfTurn_isHermitian I a α).eq]
  have hch_1 : chainKron a (fun _ => cellHalfTurn α) * chainKron a (fun _ => cellHalfTurn α) = 1 := by
    rw [chainKron_mul]; simp_rw [cellHalfTurn_mul_self_local]; exact chainKron_one a
  have hpi_1 : genPiKron (κ := fun _ : I => ChainIdx a) (fun _ => chainKron a (fun _ => cellHalfTurn α)) *
      genPiKron (κ := fun _ : I => ChainIdx a) (fun _ => chainKron a (fun _ => cellHalfTurn α)) = 1 := by
    rw [genPiKron_mul]; simp_rw [hch_1]; exact genPiKron_one
  have h2 : ((2 : ℂ) • spinHalfComp α) * pauli1 γ * ((2 : ℂ) • spinHalfComp α) =
      ((axisHalfTurnLabelSign α γ : ℝ) : ℂ) • pauli1 γ := by
    fin_cases α <;> fin_cases γ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [axisHalfTurnLabelSign, spinHalfComp, spinHalfX, spinHalfY, spinHalfZ, pauli1,
          Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq])
  unfold starHalfTurn starCenterPauli
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hpi_1, h2,
    Matrix.smul_kronecker]

/-- **Star Pauli Half-Turn Parity Law**:
    For every axis `α : Fin 3` and center Pauli `γ : Fin 4`, `gpVec (starPiece I a ha) (starCenterPauli I a γ) s t`
    transforms by `axisHalfTurnLabelSign α γ` (`+1` if `γ = 0` or `γ = α + 1`, `-1` otherwise) under
    the joint boundary half-turn `∏ r, histHalfTurnSign s α (u r)`. -/
theorem gpVec_starCenterPauli_halfTurn (I : Type*) [Fintype I] [DecidableEq I] (a : ℕ) (ha : 1 ≤ a)
    (α : Fin 3) (γ : Fin 4) (s : ℕ) (t : ℝ) (u : I → HistIdx s) :
    (∏ r : I, ((histHalfTurnSign s α (u r) : ℝ) : ℂ)) *
      gpVec (starPiece I a ha) (starCenterPauli I a γ) s t u =
    ((axisHalfTurnLabelSign α γ : ℝ) : ℂ) *
      gpVec (starPiece I a ha) (starCenterPauli I a γ) s t u := by
  have hR1 : starHalfTurn I a α * (starHalfTurn I a α)ᴴ = 1 := by
    rw [(starHalfTurn_isHermitian I a α).eq]; exact starHalfTurn_mul_self I a α
  have hR2 : (starHalfTurn I a α)ᴴ * starHalfTurn I a α = 1 := by
    rw [(starHalfTurn_isHermitian I a α).eq]; exact starHalfTurn_mul_self I a α
  exact gpVec_halfTurn (starPiece I a ha) (starCenterPauli I a γ) (starHalfTurn I a α) α
    (axisHalfTurnLabelSign α γ) hR1 hR2
    (starHalfTurn_conj_starHam I a ha α)
    (starHalfTurn_conj_starTip I a ha α)
    (starHalfTurn_conj_starCenterPauli I a α γ) s t u

/-- Trivial 1-dimensional `FreeCapPiece` (`H = 0`, `tip = 0`, `U = 1`): attaching a bridge end to
    `freeCapPiece` adds ZERO junction bonds (leaving the bridge end completely free!) and evaluates
    `gpVec` / `gpVec2` identically to the free-end history vector `freeEndVec`! -/
def freeCapPiece (I : Type*) [Fintype I] [DecidableEq I] : GraphPiece Unit I where
  H := 0
  hH := Matrix.isHermitian_zero
  tip := fun _ _ => 0
  htip := fun _ _ => Matrix.isHermitian_zero
  U := 1
  hU1 := by simp
  hU2 := by simp
  hUH := by ext u v; simp
  hUtip := fun _ _ => by ext u v; simp

lemma gpVec_freeCapPiece {I : Type*} [Fintype I] [DecidableEq I] [Unique I]
    (s : ℕ) (t : ℝ) (u : I → HistIdx s) :
    gpVec (freeCapPiece I) 1 s t u = ((freeEndVec s (u default) : ℝ) : ℂ) := by
  have hcard : Fintype.card I = 1 := Fintype.card_unique
  have hord0 : gpOrd I ⟨0, by omega⟩ = default := Unique.eq_default _
  have hE0 : hermExp (freeCapPiece I).hH (t / (s : ℝ)) = 1 := by
    change hermExp Matrix.isHermitian_zero (t / (s : ℝ)) = 1
    have h0h : (0 : Matrix Unit Unit ℂ).IsHermitian := Matrix.isHermitian_zero
    have h1 : hermFunGen h0h (fun _ => (1 : ℝ)) = 1 := by
      unfold hermFunGen
      have hdiag : Matrix.diagonal (fun _ : Unit => ((1 : ℝ) : ℂ)) = 1 := by ext a b; simp
      rw [hdiag, Matrix.mul_one]
      exact Unitary.coe_mul_star_self h0h.eigenvectorUnitary
    have heig0 : ∀ i : Unit, h0h.eigenvalues i = 0 := fun i => by
      have hray : hermFunGen h0h id = 0 := hermFunGen_id h0h
      have h0 : Matrix.diagonal (fun k : Unit => ((h0h.eigenvalues k : ℝ) : ℂ)) = 0 := by
        set U := h0h.eigenvectorUnitary.1
        have hU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self h0h.eigenvectorUnitary
        calc Matrix.diagonal (fun k : Unit => ((h0h.eigenvalues k : ℝ) : ℂ))
            = Uᴴ * (U * Matrix.diagonal (fun k : Unit => ((h0h.eigenvalues k : ℝ) : ℂ)) * Uᴴ) * U := by
                simp only [Matrix.mul_assoc, hU1, Matrix.mul_one]
                rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
          _ = Uᴴ * (0 : Matrix Unit Unit ℂ) * U := congrArg (fun M => Uᴴ * M * U) hray
          _ = 0 := by simp
      have hi := congrFun (congrFun h0 i) i
      simpa using hi
    have hdiag : Matrix.diagonal (fun i : Unit => ((Real.exp (-(t / (s : ℝ)) * h0h.eigenvalues i) : ℝ) : ℂ)) =
        Matrix.diagonal (fun _ : Unit => ((1 : ℝ) : ℂ)) := by
      congr 1; funext i; simp [heig0 i]
    change hermFunGen h0h (fun x => Real.exp (-(t / (s : ℝ)) * x)) = 1
    exact (congrArg (fun D => h0h.eigenvectorUnitary.1 * D * h0h.eigenvectorUnitary.1ᴴ) hdiag).trans h1
  have htipA : ∀ (k : Fin (Fintype.card I)) (a : Fin 4),
      tipAOp (freeCapPiece I).toTimeRevPiece (t / (s : ℝ)) k a = if a = 0 then 1 else 0 := by
    intro k a; fin_cases a <;> simp [tipAOp, freeCapPiece, GraphPiece.toTimeRevPiece]
  have hstep : ∀ ℓ : Fin s,
      hermExp (freeCapPiece I).hH (t / (s : ℝ)) *
        finProd (fun k : Fin (Fintype.card I) =>
          tipAOp (freeCapPiece I).toTimeRevPiece (t / (s : ℝ)) k (u (gpOrd I k) ℓ)) =
      if u default ℓ = 0 then (1 : Matrix Unit Unit ℂ) else 0 := fun ℓ => by
    rw [hE0, Matrix.one_mul]
    have hfp : ∀ (f : Fin (Fintype.card I) → Matrix Unit Unit ℂ),
        finProd f = f ⟨0, by omega⟩ := fun f => by
      have h1 : ∀ {n : ℕ} (hn : n = 1) (g : Fin n → Matrix Unit Unit ℂ),
          finProd g = g ⟨0, by omega⟩ := by
        intro n hn g; subst hn; rw [finProd_succ, finProd_zero, mul_one]; rfl
      exact h1 hcard f
    rw [hfp, hord0, htipA]
  unfold gpVec gpProp pieceProp
  rw [Matrix.one_mul]
  have hprod_eq : finProd (fun ℓ : Fin s =>
        hermExp (freeCapPiece I).hH (t / (s : ℝ)) *
          finProd (fun k : Fin (Fintype.card I) =>
            tipAOp (freeCapPiece I).toTimeRevPiece (t / (s : ℝ)) k (u (gpOrd I k) ℓ))) =
      if u default = freeHist s then (1 : Matrix Unit Unit ℂ) else 0 := by
    rw [finProd_congr hstep]
    by_cases h : u default = freeHist s
    · rw [ite_eq_left h]
      have h1 : (fun ℓ : Fin s => if u default ℓ = 0 then (1 : Matrix Unit Unit ℂ) else 0) = fun _ => 1 := by
        funext ℓ; rw [h]; simp [freeHist]
      rw [h1, finProd_const, one_pow]
    · rw [ite_eq_right h]
      have hex : ∃ ℓ : Fin s, u default ℓ ≠ 0 := by
        by_contra hall; push Not at hall; exact h (funext hall)
      obtain ⟨ℓ₀, hℓ₀⟩ := hex
      have hzero : ∀ {n : ℕ} (f : Fin n → Matrix Unit Unit ℂ), (∃ j, f j = 0) → finProd f = 0 := by
        intro n; induction n with
        | zero => intro _ ⟨j, _⟩; exact Fin.elim0 j
        | succ n ih =>
          intro f ⟨j, hj⟩
          rw [finProd_succ]
          refine Fin.cases ?_ ?_ j hj
          · intro h0; rw [h0, zero_mul]
          · intro j' hj'; rw [ih (fun i => f i.succ) ⟨j', hj'⟩, mul_zero]
      exact hzero _ ⟨ℓ₀, by simp [hℓ₀]⟩
  change (finProd fun ℓ : Fin s =>
      hermExp (freeCapPiece I).hH (t / (s : ℝ)) *
        finProd (fun k : Fin (Fintype.card I) =>
          tipAOp (freeCapPiece I).toTimeRevPiece (t / (s : ℝ)) k (u (gpOrd I k) ℓ))).trace = _
  rw [hprod_eq]
  by_cases h : u default = freeHist s
  · simp [h, freeEndVec, Matrix.trace]
  · simp [h, freeEndVec]

lemma gpVec2_freeCapPiece {I : Type*} [Fintype I] [DecidableEq I] [Unique I]
    (s : ℕ) (t : ℝ) (u : I → HistIdx (2 * s)) :
    gpVec2 (freeCapPiece I) 1 s t u = ((freeEndVec (2 * s) (u default) : ℝ) : ℂ) := by
  have h1 := gpVec_freeCapPiece (I := I) s t (splitHist2 u).1
  have h2 := gpVec_freeCapPiece (I := I) s t (splitHist2 u).2
  have hmul_u : ∀ A B : Matrix Unit Unit ℂ, (A * B).trace = A.trace * B.trace := fun A B => by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  unfold gpVec2
  dsimp only
  rw [Matrix.mul_one, Matrix.mul_one, hmul_u]
  have hgp1 : (gpProp (freeCapPiece I) s t (splitHist2 u).1).trace =
      ((freeEndVec s ((splitHist2 u).1 default) : ℝ) : ℂ) := by
    simpa [gpVec] using h1
  have hgp2 : (gpProp (freeCapPiece I) s t (splitHist2 u).2).trace =
      ((freeEndVec s ((splitHist2 u).2 default) : ℝ) : ℂ) := by
    simpa [gpVec] using h2
  rw [hgp1, hgp2]
  have hiff : u default = freeHist (2 * s) ↔
      (splitHist2 u).1 default = freeHist s ∧ (splitHist2 u).2 default = freeHist s := by
    constructor
    · intro h
      constructor <;> (funext ℓ; simp [splitHist2, h, freeHist])
    · rintro ⟨hL, hR⟩
      funext ℓ
      by_cases hℓ : ℓ.val < s
      · have := congrFun hL ⟨ℓ.val, hℓ⟩
        simpa [splitHist2, freeHist] using this
      · have := congrFun hR ⟨ℓ.val - s, by omega⟩
        have hidx : (⟨s + (ℓ.val - s), by omega⟩ : Fin (2 * s)) = ℓ := Fin.ext (by dsimp; omega)
        simpa [splitHist2, freeHist, hidx] using this
  by_cases h : u default = freeHist (2 * s)
  · rcases hiff.mp h with ⟨hL, hR⟩
    simp [freeEndVec, h, hL, hR]
  · by_cases hL : (splitHist2 u).1 default = freeHist s
    · have hR : (splitHist2 u).2 default ≠ freeHist s := fun hR => h (hiff.mpr ⟨hL, hR⟩)
      simp [freeEndVec, h, hL, hR]
    · simp [freeEndVec, h, hL]

/-- Permutation unitary on `StarIdx` induced by any arm bijection `e : I₁ ≃ I₂`. -/
def starArmEquivMat {I₁ I₂ : Type*} [Fintype I₁] (e : I₁ ≃ I₂) (a : ℕ) :
    Matrix (StarIdx I₂ a) (StarIdx I₁ a) ℂ :=
  Matrix.of fun ⟨b₂, f₂⟩ ⟨b₁, f₁⟩ =>
    if b₂ = b₁ ∧ ∀ r : I₁, f₂ (e r) = f₁ r then 1 else 0

lemma starArmEquivMat_mul_conjTranspose {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] (e : I₁ ≃ I₂) (a : ℕ) :
    starArmEquivMat e a * (starArmEquivMat e a)ᴴ = 1 := by
  ext ⟨b₂, f₂⟩ ⟨b₂', f₂'⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (b₂, fun r => f₂ (e r))]
  · simp only [starArmEquivMat, Matrix.of_apply, conjTranspose_apply, Matrix.one_apply,
      Prod.mk.injEq, true_and, implies_true, ↓reduceIte, one_mul]
    have hiff : (b₂' = b₂ ∧ ∀ r : I₁, f₂' (e r) = f₂ (e r)) ↔ (b₂ = b₂' ∧ f₂ = f₂') := by
      constructor
      · rintro ⟨hb, hf⟩; exact ⟨hb.symm, funext fun s => by simpa using (hf (e.symm s)).symm⟩
      · rintro ⟨hb, hf⟩; exact ⟨hb.symm, fun r => by rw [hf]⟩
    by_cases h : b₂ = b₂' ∧ f₂ = f₂'
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; simp
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]; simp
  · intro ⟨b₁, f₁⟩ _ hne
    have hnot : ¬ (b₂ = b₁ ∧ ∀ r : I₁, f₂ (e r) = f₁ r) := by
      rintro ⟨hb, hf⟩; apply hne; exact Prod.ext hb.symm (funext fun r => (hf r).symm)
    simp [starArmEquivMat, hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma starArmEquivMat_conjTranspose_mul {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] (e : I₁ ≃ I₂) (a : ℕ) :
    (starArmEquivMat e a)ᴴ * starArmEquivMat e a = 1 := by
  ext ⟨b₁, f₁⟩ ⟨b₁', f₁'⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (b₁, fun s => f₁ (e.symm s))]
  · simp only [starArmEquivMat, Matrix.of_apply, conjTranspose_apply, Matrix.one_apply,
      Prod.mk.injEq, Equiv.symm_apply_apply, true_and, implies_true, ↓reduceIte, star_one, one_mul]
    have hiff : (b₁ = b₁' ∧ ∀ r : I₁, f₁ r = f₁' r) ↔ (b₁ = b₁' ∧ f₁ = f₁') :=
      ⟨fun ⟨hb, hf⟩ => ⟨hb, funext hf⟩, fun ⟨hb, hf⟩ => ⟨hb, fun r => congrFun hf r⟩⟩
    by_cases h : b₁ = b₁' ∧ f₁ = f₁'
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  · intro ⟨b₂, f₂⟩ _ hne
    have hnot : ¬ (b₂ = b₁ ∧ ∀ r : I₁, f₂ (e r) = f₁ r) := by
      rintro ⟨hb, hf⟩; apply hne
      exact Prod.ext hb (funext fun s => by simpa using hf (e.symm s))
    simp [starArmEquivMat, hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma starArmEquivMat_conj_apply {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] (e : I₁ ≃ I₂) (a : ℕ)
    (M : Matrix (StarIdx I₁ a) (StarIdx I₁ a) ℂ) (x y : StarIdx I₂ a) :
    (starArmEquivMat e a * M * (starArmEquivMat e a)ᴴ) x y =
      M (x.1, fun r => x.2 (e r)) (y.1, fun r => y.2 (e r)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y.1, fun r => y.2 (e r))]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (x.1, fun r => x.2 (e r))]
    · simp [starArmEquivMat]
    · intro ⟨b₁, f₁⟩ _ hne
      have hnot : ¬ (x.1 = b₁ ∧ ∀ r : I₁, x.2 (e r) = f₁ r) := by
        rintro ⟨hb, hf⟩; apply hne; exact Prod.ext hb.symm (funext fun r => (hf r).symm)
      simp [starArmEquivMat, hnot]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro ⟨b₁, f₁⟩ _ hne
    have hnot : ¬ (y.1 = b₁ ∧ ∀ r : I₁, y.2 (e r) = f₁ r) := by
      rintro ⟨hb, hf⟩; apply hne; exact Prod.ext hb.symm (funext fun r => (hf r).symm)
    simp [starArmEquivMat, hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma starArmEquivMat_conj_starHam {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] (e : I₁ ≃ I₂) (a : ℕ) (ha : 1 ≤ a) :
    starArmEquivMat e a * starHam I₁ a ha * (starArmEquivMat e a)ᴴ = starHam I₂ a ha := by
  ext ⟨b₂, f₂⟩ ⟨b₂', f₂'⟩
  rw [starArmEquivMat_conj_apply]
  unfold starHam genPiSum
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, genPiOpAt, Matrix.of_apply]
  congr 1
  · congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiff : (∀ r' : I₁, r' ≠ r → f₂ (e r') = f₂' (e r')) ↔
        (∀ s : I₂, s ≠ e r → f₂ s = f₂' s) := by
      constructor
      · intro h s hs
        have hne : e.symm s ≠ r := fun heq => hs (by rw [← heq, e.apply_symm_apply])
        simpa using h (e.symm s) hne
      · intro h r' hr'; exact h (e r') fun heq => hr' (e.injective heq)
    by_cases h : ∀ s : I₂, s ≠ e r → f₂ s = f₂' s
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  · rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun β _ => ?_
    have hiff : (∀ r' : I₁, r' ≠ r → f₂ (e r') = f₂' (e r')) ↔
        (∀ s : I₂, s ≠ e r → f₂ s = f₂' s) := by
      constructor
      · intro h s hs
        have hne : e.symm s ≠ r := fun heq => hs (by rw [← heq, e.apply_symm_apply])
        simpa using h (e.symm s) hne
      · intro h r' hr'; exact h (e r') fun heq => hr' (e.injective heq)
    by_cases h : ∀ s : I₂, s ≠ e r → f₂ s = f₂' s
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

lemma starArmEquivMat_conj_starTip {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] (e : I₁ ≃ I₂) (a : ℕ) (ha : 1 ≤ a) (r : I₁) (β : Fin 3) :
    starArmEquivMat e a * starTip I₁ a ha r β * (starArmEquivMat e a)ᴴ =
      starTip I₂ a ha (e r) β := by
  ext ⟨b₂, f₂⟩ ⟨b₂', f₂'⟩
  rw [starArmEquivMat_conj_apply]
  unfold starTip
  simp only [Matrix.kroneckerMap_apply, genPiOpAt, Matrix.of_apply]
  have hiff : (∀ r' : I₁, r' ≠ r → f₂ (e r') = f₂' (e r')) ↔
      (∀ s : I₂, s ≠ e r → f₂ s = f₂' s) := by
    constructor
    · intro h s hs
      have hne : e.symm s ≠ r := fun heq => hs (by rw [← heq, e.apply_symm_apply])
      simpa using h (e.symm s) hne
    · intro h r' hr'; exact h (e r') fun heq => hr' (e.injective heq)
  by_cases h : ∀ s : I₂, s ≠ e r → f₂ s = f₂' s
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

lemma starArmEquivMat_conj_starCenterPauli {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] (e : I₁ ≃ I₂) (a : ℕ) (γ : Fin 4) :
    starArmEquivMat e a * starCenterPauli I₁ a γ * (starArmEquivMat e a)ᴴ =
      starCenterPauli I₂ a γ := by
  ext ⟨b₂, f₂⟩ ⟨b₂', f₂'⟩
  rw [starArmEquivMat_conj_apply]
  unfold starCenterPauli
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hiff : ((fun r : I₁ => f₂ (e r)) = (fun r : I₁ => f₂' (e r))) ↔ (f₂ = f₂') := by
    constructor
    · intro h; funext s; simpa using congrFun h (e.symm s)
    · intro h; rw [h]
  by_cases h : f₂ = f₂'
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

/-! ### Part 3B: Universal Cell-Network Unitary Equivalence (`NetPort`, `cellNetHamOf`, `cellNetUnitary`) -/

/-- General cell-network Hilbert-space index on center set `V` and diamond-cell set `C`. -/
abbrev CellNetIdx (V C : Type*) := (V → Fin 2) × (C → CellIdx)

/-- Spin-1/2 connector port of a general cell network: either a center spin `v : V`,
    or the left (`C`) or right (`D`) tip of a diamond cell `c : C`. -/
inductive NetPort (V C : Type*) where
  | center (v : V)
  | cellLeft (c : C)
  | cellRight (c : C)
deriving DecidableEq

/-- Spin-1/2 operator `s^β` on port `p : NetPort V C` inside `CellNetIdx V C`. -/
def portSpinOp {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (p : NetPort V C) (β : Fin 3) : Matrix (CellNetIdx V C) (CellNetIdx V C) ℂ :=
  match p with
  | .center v =>
      genPiOpAt (κ := fun _ : V => Fin 2) v (spinHalfComp β) ⊗ₖ (1 : Matrix (C → CellIdx) (C → CellIdx) ℂ)
  | .cellLeft c =>
      (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) ⊗ₖ genPiOpAt (κ := fun _ : C => CellIdx) c (leftTipOp β)
  | .cellRight c =>
      (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) ⊗ₖ genPiOpAt (κ := fun _ : C => CellIdx) c (rightTipOp β)

/-- Heisenberg connector bond `s_{p₁} · s_{p₂}` between two ports of `CellNetIdx V C`. -/
def netBondOp {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (p₁ p₂ : NetPort V C) : Matrix (CellNetIdx V C) (CellNetIdx V C) ℂ :=
  ∑ β : Fin 3, portSpinOp p₁ β * portSpinOp p₂ β

private lemma genPiOpAt_comm_ne_local {I : Type*} [Fintype I] [DecidableEq I]
    {κ : I → Type*} [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)]
    {r₁ r₂ : I} (hne : r₁ ≠ r₂) (A : Matrix (κ r₁) (κ r₁) ℂ) (B : Matrix (κ r₂) (κ r₂) ℂ) :
    genPiOpAt (κ := κ) r₁ A * genPiOpAt (κ := κ) r₂ B =
      genPiOpAt (κ := κ) r₂ B * genPiOpAt (κ := κ) r₁ A := by
  rw [genPiOpAt_eq_genPiKron, genPiOpAt_eq_genPiKron, genPiKron_mul, genPiKron_mul]
  congr 1; funext r
  by_cases h1 : r = r₁
  · subst h1; simp [hne]
  · by_cases h2 : r = r₂
    · subst h2; simp [Ne.symm hne]
    · simp [h1, h2]

private lemma genPiOpAt_mul_same_local {I : Type*} [Fintype I] [DecidableEq I]
    {κ : I → Type*} [∀ r, Fintype (κ r)] [∀ r, DecidableEq (κ r)]
    (r₀ : I) (A B : Matrix (κ r₀) (κ r₀) ℂ) :
    genPiOpAt (κ := κ) r₀ A * genPiOpAt (κ := κ) r₀ B = genPiOpAt (κ := κ) r₀ (A * B) := by
  rw [genPiOpAt_eq_genPiKron, genPiOpAt_eq_genPiKron, genPiOpAt_eq_genPiKron, genPiKron_mul]
  congr 1; funext r
  by_cases h : r = r₀
  · subst h; simp
  · simp [h]

lemma portSpinOp_comm_ne {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {p₁ p₂ : NetPort V C} (hne : p₁ ≠ p₂) (β₁ β₂ : Fin 3) :
    portSpinOp p₁ β₁ * portSpinOp p₂ β₂ = portSpinOp p₂ β₂ * portSpinOp p₁ β₁ := by
  cases p₁ with
  | center v₁ =>
    cases p₂ with
    | center v₂ =>
      have hv : v₁ ≠ v₂ := fun h => hne (by rw [h])
      simp only [portSpinOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one, genPiOpAt_comm_ne_local hv]
    | cellLeft c₂ =>
      simp only [portSpinOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    | cellRight c₂ =>
      simp only [portSpinOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  | cellLeft c₁ =>
    cases p₂ with
    | center v₂ =>
      simp only [portSpinOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    | cellLeft c₂ =>
      have hc : c₁ ≠ c₂ := fun h => hne (by rw [h])
      simp only [portSpinOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one, genPiOpAt_comm_ne_local hc]
    | cellRight c₂ =>
      by_cases hc : c₁ = c₂
      · subst hc
        simp only [portSpinOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
          genPiOpAt_mul_same_local, rightTipOp_comm_leftTipOp]
      · simp only [portSpinOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one, genPiOpAt_comm_ne_local hc]
  | cellRight c₁ =>
    cases p₂ with
    | center v₂ =>
      simp only [portSpinOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    | cellLeft c₂ =>
      by_cases hc : c₁ = c₂
      · subst hc
        simp only [portSpinOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
          genPiOpAt_mul_same_local, rightTipOp_comm_leftTipOp]
      · simp only [portSpinOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one, genPiOpAt_comm_ne_local hc]
    | cellRight c₂ =>
      have hc : c₁ ≠ c₂ := fun h => hne (by rw [h])
      simp only [portSpinOp, ← Matrix.mul_kronecker_mul, Matrix.mul_one, genPiOpAt_comm_ne_local hc]

lemma netBondOp_comm {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {p₁ p₂ : NetPort V C} (hne : p₁ ≠ p₂) :
    netBondOp p₁ p₂ = netBondOp p₂ p₁ :=
  Finset.sum_congr rfl fun β _ => portSpinOp_comm_ne hne β β

/-- Cell-network Hamiltonian on `CellNetIdx V C` determined by a list of port-pair bonds `bs`. -/
def cellNetHamOf (V C : Type*) [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (bs : List (NetPort V C × NetPort V C)) : Matrix (CellNetIdx V C) (CellNetIdx V C) ℂ :=
  (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) ⊗ₖ genPiSum (κ := fun _ : C => CellIdx) (fun _ => cellHam) +
  (bs.map fun b => netBondOp b.1 b.2).sum

/-- Port image under center bijection `eV`, cell bijection `eC`, and per-cell tip-swap mask `flip`. -/
def mapPort {V₁ V₂ C₁ C₂ : Type*} (eV : V₁ ≃ V₂) (eC : C₁ ≃ C₂) (flip : C₁ → Bool) :
    NetPort V₁ C₁ → NetPort V₂ C₂
  | .center v => .center (eV v)
  | .cellLeft c => if flip c then .cellRight (eC c) else .cellLeft (eC c)
  | .cellRight c => if flip c then .cellLeft (eC c) else .cellRight (eC c)

lemma mapPort_injective {V₁ V₂ C₁ C₂ : Type*} (eV : V₁ ≃ V₂) (eC : C₁ ≃ C₂) (flip : C₁ → Bool) :
    Function.Injective (mapPort eV eC flip) := by
  refine Function.LeftInverse.injective (g := mapPort eV.symm eC.symm (fun c₂ => flip (eC.symm c₂))) ?_
  intro p
  cases p with
  | center v => simp [mapPort]
  | cellLeft c => cases h : flip c <;> simp [mapPort, h]
  | cellRight c => cases h : flip c <;> simp [mapPort, h]

/-- Permutation unitary on center-spin configurations `(V₁ → Fin 2) → (V₂ → Fin 2)`. -/
def permCenterMat {V₁ V₂ : Type*} [Fintype V₁] (eV : V₁ ≃ V₂) :
    Matrix (V₂ → Fin 2) (V₁ → Fin 2) ℂ :=
  Matrix.of fun u₂ u₁ => if ∀ v : V₁, u₂ (eV v) = u₁ v then 1 else 0

/-- Single-cell tip-swap operator (`tipSwapMat` if `b = true`, identity `1` if `b = false`). -/
def cellFlipOp (b : Bool) : Matrix CellIdx CellIdx ℂ :=
  if b then tipSwapMat else 1

/-- Permutation + per-cell `tipSwapMat` unitary on cell configurations `(C₁ → CellIdx) → (C₂ → CellIdx)`. -/
def permFlipCellMat {C₁ C₂ : Type*} [Fintype C₁] (eC : C₁ ≃ C₂) (flip : C₁ → Bool) :
    Matrix (C₂ → CellIdx) (C₁ → CellIdx) ℂ :=
  Matrix.of fun w₂ w₁ => ∏ c : C₁, cellFlipOp (flip c) (w₂ (eC c)) (w₁ c)

/-- Product unitary `permCenterMat eV ⊗ₖ permFlipCellMat eC flip` mapping `CellNetIdx V₁ C₁ → CellNetIdx V₂ C₂`. -/
def cellNetUnitary {V₁ V₂ C₁ C₂ : Type*} [Fintype V₁] [Fintype C₁]
    (eV : V₁ ≃ V₂) (eC : C₁ ≃ C₂) (flip : C₁ → Bool) :
    Matrix (CellNetIdx V₂ C₂) (CellNetIdx V₁ C₁) ℂ :=
  permCenterMat eV ⊗ₖ permFlipCellMat eC flip

private lemma tipSwapMat_isHermitian_local : tipSwapMat.IsHermitian := by
  ext ⟨a, d, b⟩ ⟨a', d', b'⟩
  simp only [conjTranspose_apply, tipSwapMat, Matrix.of_apply, tipSwapEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]
  by_cases h1 : a = b' ∧ d = d' ∧ b = a'
  · rcases h1 with ⟨rfl, rfl, rfl⟩; simp
  · have h2 : ¬ (a' = b ∧ d' = d ∧ b' = a) := fun ⟨ha, hd, hb⟩ => h1 ⟨hb.symm, hd.symm, ha.symm⟩
    simp [h1, h2]

private lemma cellFlipOp_isHermitian (b : Bool) : (cellFlipOp b).IsHermitian := by
  cases b
  · exact Matrix.isHermitian_one
  · exact tipSwapMat_isHermitian_local

private lemma cellFlipOp_mul_self (b : Bool) : cellFlipOp b * cellFlipOp b = 1 := by
  cases b
  · exact Matrix.mul_one 1
  · exact tipSwapMat_mul_self

lemma permCenterMat_mul_conjTranspose {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (eV : V₁ ≃ V₂) :
    permCenterMat eV * (permCenterMat eV)ᴴ = 1 := by
  ext u₂ u₂'
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun v => u₂ (eV v))]
  · simp only [permCenterMat, Matrix.of_apply, conjTranspose_apply, Matrix.one_apply,
      implies_true, ↓reduceIte, one_mul]
    have hiff : (∀ v : V₁, u₂' (eV v) = u₂ (eV v)) ↔ u₂ = u₂' := by
      constructor
      · intro h; funext w; simpa using (h (eV.symm w)).symm
      · intro h v; rw [h]
    by_cases h : u₂ = u₂'
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]; simp
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]; simp
  · intro u₁ _ hne
    have hnot : ¬ ∀ v : V₁, u₂ (eV v) = u₁ v := fun h => hne (funext fun v => (h v).symm)
    simp [permCenterMat, hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma permCenterMat_conjTranspose_mul {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (eV : V₁ ≃ V₂) :
    (permCenterMat eV)ᴴ * permCenterMat eV = 1 := by
  ext u₁ u₁'
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun w => u₁ (eV.symm w))]
  · simp only [permCenterMat, Matrix.of_apply, conjTranspose_apply, Matrix.one_apply,
      Equiv.symm_apply_apply, implies_true, ↓reduceIte, star_one, one_mul]
    have hiff : (∀ v : V₁, u₁ v = u₁' v) ↔ u₁ = u₁' := ⟨funext, fun h v => congrFun h v⟩
    by_cases h : u₁ = u₁'
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  · intro u₂ _ hne
    have hnot : ¬ ∀ v : V₁, u₂ (eV v) = u₁ v := fun h =>
      hne (funext fun w => by simpa using h (eV.symm w))
    simp [permCenterMat, hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma permCenterMat_conj_genPiKron {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (eV : V₁ ≃ V₂) (X : V₁ → Matrix (Fin 2) (Fin 2) ℂ) :
    permCenterMat eV * genPiKron (κ := fun _ : V₁ => Fin 2) X * (permCenterMat eV)ᴴ =
      genPiKron (κ := fun _ : V₂ => Fin 2) (fun v₂ => X (eV.symm v₂)) := by
  ext u₂ u₂'
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun v => u₂' (eV v))]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (fun v => u₂ (eV v))]
    · simp only [permCenterMat, Matrix.of_apply, conjTranspose_apply, implies_true, ↓reduceIte,
        one_mul, star_one, mul_one, genPiKron]
      rw [← eV.prod_comp]
      refine Finset.prod_congr rfl fun v _ => by simp
    · intro u₁ _ hne
      have hnot : ¬ ∀ v : V₁, u₂ (eV v) = u₁ v := fun h => hne (funext fun v => (h v).symm)
      simp [permCenterMat, hnot]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro u₁ _ hne
    have hnot : ¬ ∀ v : V₁, u₂' (eV v) = u₁ v := fun h => hne (funext fun v => (h v).symm)
    simp [permCenterMat, hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma permCenterMat_conj_genPiOpAt {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (eV : V₁ ≃ V₂) (v₀ : V₁) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    permCenterMat eV * genPiOpAt (κ := fun _ : V₁ => Fin 2) v₀ M * (permCenterMat eV)ᴴ =
      genPiOpAt (κ := fun _ : V₂ => Fin 2) (eV v₀) M := by
  rw [genPiOpAt_eq_genPiKron, genPiOpAt_eq_genPiKron, permCenterMat_conj_genPiKron]
  congr 1; funext v₂
  by_cases h : v₂ = eV v₀
  · subst h; simp
  · have h' : eV.symm v₂ ≠ v₀ := fun heq => h (by rw [← heq, eV.apply_symm_apply])
    simp [h, h']

lemma permFlipCellMat_mul_conjTranspose {C₁ C₂ : Type*} [Fintype C₁] [DecidableEq C₁]
    [Fintype C₂] [DecidableEq C₂] (eC : C₁ ≃ C₂) (flip : C₁ → Bool) :
    permFlipCellMat eC flip * (permFlipCellMat eC flip)ᴴ = 1 := by
  ext w₂ w₂'
  simp only [Matrix.mul_apply, permFlipCellMat, Matrix.of_apply, conjTranspose_apply, star_prod]
  simp_rw [← Finset.prod_mul_distrib]
  refine (Fintype.prod_sum fun c x =>
    cellFlipOp (flip c) (w₂ (eC c)) x * star (cellFlipOp (flip c) (w₂' (eC c)) x)).symm.trans ?_
  have h1 : ∀ c : C₁,
      (∑ x : CellIdx, cellFlipOp (flip c) (w₂ (eC c)) x * star (cellFlipOp (flip c) (w₂' (eC c)) x)) =
      if w₂ (eC c) = w₂' (eC c) then 1 else 0 := fun c => by
    have hUU : cellFlipOp (flip c) * (cellFlipOp (flip c))ᴴ = 1 := by
      rw [(cellFlipOp_isHermitian (flip c)).eq, cellFlipOp_mul_self]
    have h := congrFun (congrFun hUU (w₂ (eC c))) (w₂' (eC c))
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h
  refine (Finset.prod_congr rfl fun c _ => h1 c).trans ?_
  rw [Matrix.one_apply]
  by_cases h : w₂ = w₂'
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ c : C₁, w₂ (eC c) ≠ w₂' (eC c) := by
      by_contra hall; push Not at hall
      exact h (funext fun c₂ => by simpa using hall (eC.symm c₂))
    obtain ⟨c, hc⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])

lemma permFlipCellMat_conjTranspose_mul {C₁ C₂ : Type*} [Fintype C₁] [DecidableEq C₁]
    [Fintype C₂] [DecidableEq C₂] (eC : C₁ ≃ C₂) (flip : C₁ → Bool) :
    (permFlipCellMat eC flip)ᴴ * permFlipCellMat eC flip = 1 := by
  ext w₁ w₁'
  let eF : (C₂ → CellIdx) ≃ (C₁ → CellIdx) := Equiv.arrowCongr eC.symm (Equiv.refl _)
  simp only [Matrix.mul_apply, permFlipCellMat, Matrix.of_apply, conjTranspose_apply, star_prod]
  rw [← eF.symm.sum_comp]
  have heval : ∀ (w : C₁ → CellIdx) (c : C₁), eF.symm w (eC c) = w c := fun w c => by
    change w (eC.symm (eC c)) = w c; rw [eC.symm_apply_apply]
  simp_rw [heval, ← Finset.prod_mul_distrib]
  refine (Fintype.prod_sum fun c x =>
    star (cellFlipOp (flip c) x (w₁ c)) * cellFlipOp (flip c) x (w₁' c)).symm.trans ?_
  have h1 : ∀ c : C₁,
      (∑ x : CellIdx, star (cellFlipOp (flip c) x (w₁ c)) * cellFlipOp (flip c) x (w₁' c)) =
      if w₁ c = w₁' c then 1 else 0 := fun c => by
    have hUU : (cellFlipOp (flip c))ᴴ * cellFlipOp (flip c) = 1 := by
      rw [(cellFlipOp_isHermitian (flip c)).eq, cellFlipOp_mul_self]
    have h := congrFun (congrFun hUU (w₁ c)) (w₁' c)
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h
  refine (Finset.prod_congr rfl fun c _ => h1 c).trans ?_
  rw [Matrix.one_apply]
  by_cases h : w₁ = w₁'
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ c : C₁, w₁ c ≠ w₁' c := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨c, hc⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])

lemma permFlipCellMat_conj_genPiKron {C₁ C₂ : Type*} [Fintype C₁] [DecidableEq C₁]
    [Fintype C₂] [DecidableEq C₂] (eC : C₁ ≃ C₂) (flip : C₁ → Bool)
    (F : C₁ → Matrix CellIdx CellIdx ℂ) :
    permFlipCellMat eC flip * genPiKron (κ := fun _ : C₁ => CellIdx) F * (permFlipCellMat eC flip)ᴴ =
      genPiKron (κ := fun _ : C₂ => CellIdx) (fun c₂ =>
        let c₁ := eC.symm c₂
        if flip c₁ then tipSwapMat * F c₁ * tipSwapMat else F c₁) := by
  ext w₂ w₂'
  simp only [Matrix.mul_apply, permFlipCellMat, genPiKron, Matrix.of_apply, conjTranspose_apply,
    star_prod, Finset.sum_mul]
  let G : C₁ → CellIdx × CellIdx → ℂ := fun c ab =>
    cellFlipOp (flip c) (w₂ (eC c)) ab.1 * F c ab.1 ab.2 * star (cellFlipOp (flip c) (w₂' (eC c)) ab.2)
  have hterm : ∀ (y x : C₁ → CellIdx),
      (∏ c : C₁, cellFlipOp (flip c) (w₂ (eC c)) (x c)) *
      (∏ c : C₁, F c (x c) (y c)) *
      (∏ c : C₁, star (cellFlipOp (flip c) (w₂' (eC c)) (y c))) =
      ∏ c : C₁, G c (x c, y c) := by
    intro y x; dsimp only [G]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hterm y x).trans ?_
  let eP : (C₁ → CellIdx × CellIdx) ≃ (C₁ → CellIdx) × (C₁ → CellIdx) :=
    { toFun := fun f => (fun c => (f c).2, fun c => (f c).1)
      invFun := fun ⟨y, x⟩ c => (x c, y c)
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hsum : (∑ y : C₁ → CellIdx, ∑ x : C₁ → CellIdx, ∏ c : C₁, G c (x c, y c)) =
      ∏ c : C₁, ∑ ab : CellIdx × CellIdx, G c ab := by
    rw [← Fintype.sum_prod_type (fun p : (C₁ → CellIdx) × (C₁ → CellIdx) => ∏ c : C₁, G c (p.2 c, p.1 c)),
      ← eP.sum_comp]
    exact (Fintype.prod_sum G).symm
  refine hsum.trans ?_
  rw [← eC.prod_comp]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type]
  have hmat : (cellFlipOp (flip c) * F c * (cellFlipOp (flip c))ᴴ) (w₂ (eC c)) (w₂' (eC c)) =
      ∑ a : CellIdx, ∑ b : CellIdx, G c (a, b) := by
    simp only [G, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [← hmat]
  simp only [Equiv.symm_apply_apply]
  cases hfl : flip c
  · simp [cellFlipOp]
  · simp [cellFlipOp, tipSwapMat_isHermitian_local.eq]

lemma permFlipCellMat_conj_genPiOpAt {C₁ C₂ : Type*} [Fintype C₁] [DecidableEq C₁]
    [Fintype C₂] [DecidableEq C₂] (eC : C₁ ≃ C₂) (flip : C₁ → Bool)
    (c₀ : C₁) (M : Matrix CellIdx CellIdx ℂ) :
    permFlipCellMat eC flip * genPiOpAt (κ := fun _ : C₁ => CellIdx) c₀ M * (permFlipCellMat eC flip)ᴴ =
      genPiOpAt (κ := fun _ : C₂ => CellIdx) (eC c₀) (if flip c₀ then tipSwapMat * M * tipSwapMat else M) := by
  rw [genPiOpAt_eq_genPiKron, genPiOpAt_eq_genPiKron, permFlipCellMat_conj_genPiKron]
  congr 1; funext c₂
  by_cases h : c₂ = eC c₀
  · subst h; simp
  · have h' : eC.symm c₂ ≠ c₀ := fun heq => h (by rw [← heq, eC.apply_symm_apply])
    simp only [dite_eq_right h, dite_eq_right h']
    cases flip (eC.symm c₂) <;> simp [tipSwapMat_mul_self]

lemma cellNetUnitary_mul_conjTranspose {V₁ V₂ C₁ C₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    (eV : V₁ ≃ V₂) (eC : C₁ ≃ C₂) (flip : C₁ → Bool) :
    cellNetUnitary eV eC flip * (cellNetUnitary eV eC flip)ᴴ = 1 := by
  unfold cellNetUnitary
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    permCenterMat_mul_conjTranspose, permFlipCellMat_mul_conjTranspose, Matrix.one_kronecker_one]

lemma cellNetUnitary_conjTranspose_mul {V₁ V₂ C₁ C₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    (eV : V₁ ≃ V₂) (eC : C₁ ≃ C₂) (flip : C₁ → Bool) :
    (cellNetUnitary eV eC flip)ᴴ * cellNetUnitary eV eC flip = 1 := by
  unfold cellNetUnitary
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    permCenterMat_conjTranspose_mul, permFlipCellMat_conjTranspose_mul, Matrix.one_kronecker_one]

lemma cellNetUnitary_conj_centerKron {V₁ V₂ C₁ C₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    (eV : V₁ ≃ V₂) (eC : C₁ ≃ C₂) (flip : C₁ → Bool) (X : V₁ → Matrix (Fin 2) (Fin 2) ℂ) :
    cellNetUnitary eV eC flip *
      (genPiKron (κ := fun _ : V₁ => Fin 2) X ⊗ₖ (1 : Matrix (C₁ → CellIdx) (C₁ → CellIdx) ℂ)) *
      (cellNetUnitary eV eC flip)ᴴ =
      genPiKron (κ := fun _ : V₂ => Fin 2) (fun v₂ => X (eV.symm v₂)) ⊗ₖ
        (1 : Matrix (C₂ → CellIdx) (C₂ → CellIdx) ℂ) := by
  unfold cellNetUnitary
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, permCenterMat_conj_genPiKron, permFlipCellMat_mul_conjTranspose]

lemma cellNetUnitary_conj_portSpinOp {V₁ V₂ C₁ C₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    (eV : V₁ ≃ V₂) (eC : C₁ ≃ C₂) (flip : C₁ → Bool) (p : NetPort V₁ C₁) (β : Fin 3) :
    cellNetUnitary eV eC flip * portSpinOp p β * (cellNetUnitary eV eC flip)ᴴ =
      portSpinOp (mapPort eV eC flip p) β := by
  unfold cellNetUnitary
  cases p with
  | center v =>
    simp only [portSpinOp, mapPort, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, permCenterMat_conj_genPiOpAt, permFlipCellMat_mul_conjTranspose]
  | cellLeft c =>
    simp only [portSpinOp, mapPort, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, permCenterMat_mul_conjTranspose, permFlipCellMat_conj_genPiOpAt]
    cases hfl : flip c
    · simp
    · simp [tipSwapMat_conj_leftTipOp]
  | cellRight c =>
    simp only [portSpinOp, mapPort, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, permCenterMat_mul_conjTranspose, permFlipCellMat_conj_genPiOpAt]
    cases hfl : flip c
    · simp
    · simp [tipSwapMat_conj_rightTipOp]

lemma cellNetUnitary_conj_netBondOp {V₁ V₂ C₁ C₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    (eV : V₁ ≃ V₂) (eC : C₁ ≃ C₂) (flip : C₁ → Bool) (p₁ p₂ : NetPort V₁ C₁) :
    cellNetUnitary eV eC flip * netBondOp p₁ p₂ * (cellNetUnitary eV eC flip)ᴴ =
      netBondOp (mapPort eV eC flip p₁) (mapPort eV eC flip p₂) := by
  unfold netBondOp
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  set U := cellNetUnitary eV eC flip
  have hU2 : Uᴴ * U = 1 := cellNetUnitary_conjTranspose_mul eV eC flip
  calc U * (portSpinOp p₁ β * portSpinOp p₂ β) * Uᴴ
      = (U * portSpinOp p₁ β * Uᴴ) * (U * portSpinOp p₂ β * Uᴴ) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul]
    _ = portSpinOp (mapPort eV eC flip p₁) β * portSpinOp (mapPort eV eC flip p₂) β := by
          rw [cellNetUnitary_conj_portSpinOp, cellNetUnitary_conj_portSpinOp]

/-- **Master Cell-Network Unitary Conjugation Theorem**:
    `cellNetUnitary eV eC flip` conjugates `cellNetHamOf V₁ C₁ bs₁` to `cellNetHamOf V₂ C₂ bs₂`
    whenever the mapped bond list matches `bs₂` (as a sum of `netBondOp`s, e.g. up to permutation
    and unordered-pair reversal of distinct ports)! -/
theorem cellNetUnitary_conj_cellNetHamOf {V₁ V₂ C₁ C₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    (eV : V₁ ≃ V₂) (eC : C₁ ≃ C₂) (flip : C₁ → Bool)
    (bs₁ : List (NetPort V₁ C₁ × NetPort V₁ C₁))
    (bs₂ : List (NetPort V₂ C₂ × NetPort V₂ C₂))
    (hbonds : (bs₁.map fun b => netBondOp (mapPort eV eC flip b.1) (mapPort eV eC flip b.2)).sum =
              (bs₂.map fun b => netBondOp b.1 b.2).sum) :
    cellNetUnitary eV eC flip * cellNetHamOf V₁ C₁ bs₁ * (cellNetUnitary eV eC flip)ᴴ =
      cellNetHamOf V₂ C₂ bs₂ := by
  unfold cellNetHamOf
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  · unfold cellNetUnitary genPiSum
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, permCenterMat_mul_conjTranspose]
    congr 1
    rw [Matrix.mul_sum, Matrix.sum_mul, ← eC.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [permFlipCellMat_conj_genPiOpAt]
    cases flip c
    · simp
    · simp [tipSwapMat_conj_cellHam]
  · have hlist : ∀ l : List (NetPort V₁ C₁ × NetPort V₁ C₁),
        cellNetUnitary eV eC flip * (l.map fun b => netBondOp b.1 b.2).sum * (cellNetUnitary eV eC flip)ᴴ =
        (l.map fun b => netBondOp (mapPort eV eC flip b.1) (mapPort eV eC flip b.2)).sum := by
      intro l; induction l with
      | nil => simp
      | cons b tl ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          Matrix.mul_add, Matrix.add_mul, cellNetUnitary_conj_netBondOp, ih]
    rw [hlist bs₁, hbonds]

/-! ### Part 3C: `permEquivMat`, `DWComponent` / `WireSeg` / `StarGraph` Bridges & Disjoint Splitting -/

/-- General permutation unitary matrix induced by any finite-index bijection `e : α ≃ β`. -/
def permEquivMat {α β : Type*} (e : α ≃ β) : Matrix β α ℂ :=
  open Classical in Matrix.of fun b a => if e a = b then 1 else 0

lemma permEquivMat_mul_conjTranspose {α β : Type*} [Fintype α] [DecidableEq β] (e : α ≃ β) :
    permEquivMat e * (permEquivMat e)ᴴ = 1 := by
  ext b₁ b₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm b₁)]
  · simp only [permEquivMat, Matrix.of_apply, conjTranspose_apply, Matrix.one_apply,
      e.apply_symm_apply, ↓reduceIte, one_mul]
    by_cases h : b₁ = b₂
    · subst h; simp
    · simp [h]
  · intro a _ hne
    have hne' : e a ≠ b₁ := fun h => hne (by rw [← h, e.symm_apply_apply])
    simp [permEquivMat, hne']
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma permEquivMat_conjTranspose_mul {α β : Type*} [Fintype β] [DecidableEq α] (e : α ≃ β) :
    (permEquivMat e)ᴴ * permEquivMat e = 1 := by
  ext a₁ a₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (e a₁)]
  · simp only [permEquivMat, Matrix.of_apply, conjTranspose_apply, Matrix.one_apply,
      ↓reduceIte, star_one, one_mul, e.injective.eq_iff, eq_comm]
  · intro b _ hne; simp [permEquivMat, Ne.symm hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma permEquivMat_conj_apply {α β : Type*} [Fintype α]
    (e : α ≃ β) (M : Matrix α α ℂ) (b₁ b₂ : β) :
    (permEquivMat e * M * (permEquivMat e)ᴴ) b₁ b₂ = M (e.symm b₁) (e.symm b₂) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm b₂)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm b₁)]
    · simp [permEquivMat]
    · intro a _ hne
      have hne' : e a ≠ b₁ := fun h => hne (by rw [← h, e.symm_apply_apply])
      simp [permEquivMat, hne']
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro a _ hne
    have hne' : e a ≠ b₂ := fun h => hne (by rw [← h, e.symm_apply_apply])
    simp [permEquivMat, hne']
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Permutation unitary from `CellNetIdx (Fin N) C` to `Fin (2 ^ N) × (C → CellIdx)` via `PauliCluster.bitsEquiv N`. -/
def bitsPermMat (N : ℕ) (C : Type*) :
    Matrix (Fin (2 ^ N) × (C → CellIdx)) (CellNetIdx (Fin N) C) ℂ :=
  permEquivMat ((PauliCluster.bitsEquiv N).symm.prodCongr (Equiv.refl (C → CellIdx)))

lemma bitsPermMat_mul_conjTranspose (N : ℕ) (C : Type*) [Fintype C] [DecidableEq C] :
    bitsPermMat N C * (bitsPermMat N C)ᴴ = 1 :=
  permEquivMat_mul_conjTranspose _

lemma bitsPermMat_conjTranspose_mul (N : ℕ) (C : Type*) [Fintype C] [DecidableEq C] :
    (bitsPermMat N C)ᴴ * bitsPermMat N C = 1 :=
  permEquivMat_conjTranspose_mul _

lemma bitsPermMat_conj_pauliStr (N : ℕ) (C : Type*) [Fintype C] [DecidableEq C]
    (P : Fin N → Fin 4) :
    bitsPermMat N C *
      (genPiKron (κ := fun _ : Fin N => Fin 2) (fun v => pauli1 (P v)) ⊗ₖ
        (1 : Matrix (C → CellIdx) (C → CellIdx) ℂ)) *
      (bitsPermMat N C)ᴴ =
    pauliStr N P ⊗ₖ (1 : Matrix (C → CellIdx) (C → CellIdx) ℂ) := by
  ext ⟨r, w⟩ ⟨c, w'⟩
  unfold bitsPermMat
  rw [permEquivMat_conj_apply]
  simp only [Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
    Matrix.kroneckerMap_apply, genPiKron, pauliStr, tensorBit, Matrix.of_apply]
  rfl

/-- Map a physical non-diagonal qubit site `q : Fin n` to its active-sector `NetPort (Fin p) (Fin M)`
    under site bijection `e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n` (`0=C, 1=A, 2=B, 3=D`). -/
def portOfSite {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n) (q : Fin n) :
    NetPort (Fin p) (Fin M) :=
  match e.symm q with
  | .inl v => .center v
  | .inr (δ, s) => if s.val = 0 then .cellLeft δ else .cellRight δ

lemma actSiteSpinOp_eq_portSpinOp {n p M : ℕ} (e : Fin p ⊕ (Fin M × Fin 4) ≃ Fin n)
    {q : Fin n} (hnd : ∀ δ : Fin M, q ≠ e (.inr (δ, 1)) ∧ q ≠ e (.inr (δ, 2))) (β : Fin 3) :
    actSiteSpinOp e q β = portSpinOp (portOfSite e q) β := by
  unfold actSiteSpinOp portOfSite
  cases h : e.symm q with
  | inl v =>
    ext ⟨u, w⟩ ⟨u', w'⟩
    simp only [actCenterSpinOp, portSpinOp, Matrix.kroneckerMap_apply, piOpAt, genPiOpAt, Matrix.of_apply]
    by_cases hc : ∀ r : Fin p, r ≠ v → u r = u' r <;> simp [hc]
  | inr ds =>
    rcases ds with ⟨δ, s⟩
    have hq : q = e (.inr (δ, s)) := by rw [← h, e.apply_symm_apply]
    have hs1 : s ≠ 1 := fun hs => (hnd δ).1 (by rw [hq, hs])
    have hs2 : s ≠ 2 := fun hs => (hnd δ).2 (by rw [hq, hs])
    fin_cases s
    · ext ⟨u, w⟩ ⟨u', w'⟩
      simp only [actCellOp, portSpinOp, Matrix.kroneckerMap_apply, piOpAt, genPiOpAt, Matrix.of_apply,
        ↓reduceIte]
      by_cases hc : ∀ r : Fin M, r ≠ δ → w r = w' r <;> simp [hc]
    · exact absurd rfl hs1
    · exact absurd rfl hs2
    · ext ⟨u, w⟩ ⟨u', w'⟩
      simp only [actCellOp, portSpinOp, Matrix.kroneckerMap_apply, piOpAt, genPiOpAt, Matrix.of_apply,
        show ¬ (3 = 0) by decide, ↓reduceIte]
      by_cases hc : ∀ r : Fin M, r ≠ δ → w r = w' r <;> simp [hc]

/-- Exact equality `compCellNetHam C e = cellNetHamOf (Fin p) (Fin C.numDiamonds) (...)` for any
    `DWComponent n` whose diagonal sites match `e (.inr (δ, 1))` and `e (.inr (δ, 2))`! -/
theorem compCellNetHam_eq_cellNetHamOf {n p : ℕ} (C : DWComponent n)
    (e : Fin p ⊕ (Fin C.numDiamonds × Fin 4) ≃ Fin n)
    (hdA : ∀ δ, C.dSite δ 0 = e (.inr (δ, 1)))
    (hdB : ∀ δ, C.dSite δ 1 = e (.inr (δ, 2))) :
    compCellNetHam C e =
      cellNetHamOf (Fin p) (Fin C.numDiamonds)
        (C.connBonds.map fun b => (portOfSite e b.1, portOfSite e b.2)) := by
  unfold compCellNetHam cellNetHamOf
  congr 1
  · ext ⟨u, w⟩ ⟨u', w'⟩
    simp only [Matrix.sum_apply, actCellOp, Matrix.kroneckerMap_apply, genPiSum, piOpAt, genPiOpAt,
      Matrix.of_apply, Finset.mul_sum]
  · rw [List.map_map]
    have hlist : ∀ l : List (Fin n × Fin n),
        (∀ b ∈ l, ∀ δ : Fin C.numDiamonds,
          b.1 ≠ e (.inr (δ, 1)) ∧ b.1 ≠ e (.inr (δ, 2)) ∧
          b.2 ≠ e (.inr (δ, 1)) ∧ b.2 ≠ e (.inr (δ, 2))) →
        (l.map fun b => ∑ α : Fin 3, actSiteSpinOp e b.1 α * actSiteSpinOp e b.2 α).sum =
        (l.map fun b => netBondOp (portOfSite e b.1) (portOfSite e b.2)).sum := by
      intro l hl; induction l with
      | nil => rfl
      | cons b tl ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
          ih fun b' hb' => hl b' (List.mem_cons_of_mem _ hb')]
        congr 1
        have hb := hl b List.mem_cons_self
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [actSiteSpinOp_eq_portSpinOp e (fun δ => ⟨(hb δ).1, (hb δ).2.1⟩) α,
            actSiteSpinOp_eq_portSpinOp e (fun δ => ⟨(hb δ).2.2.1, (hb δ).2.2.2⟩) α]
    exact hlist C.connBonds fun b hb δ => by
      have hd := C.conn_disjoint_diag b hb δ
      rw [hdA δ, hdB δ] at hd; exact hd

/-- Port-pair bond list of one `WireSeg` placed at diamond offset `dOff` inside `Fin M`. -/
def segPortBonds (p M dOff : ℕ) (s : WireSeg) (hs : match s with
    | .full u v l => u < p ∧ v < p ∧ u ≠ v ∧ 1 ≤ l
    | .half u l => u < p ∧ 1 ≤ l) (hhi : dOff + s.len ≤ M) :
    List (NetPort (Fin p) (Fin M) × NetPort (Fin p) (Fin M)) :=
  match s, hs, hhi with
  | .full u v l, ⟨hu, hv, _, hl⟩, hhi' =>
    [(.center ⟨u, hu⟩, .cellLeft ⟨dOff, by simp [WireSeg.len] at hhi'; omega⟩)] ++
    ((List.finRange (l - 1)).map fun k =>
      (.cellRight ⟨dOff + k.val, by simp [WireSeg.len] at hhi'; omega⟩,
       .cellLeft ⟨dOff + k.val + 1, by simp [WireSeg.len] at hhi'; omega⟩)) ++
    [(.cellRight ⟨dOff + (l - 1), by simp [WireSeg.len] at hhi'; omega⟩, .center ⟨v, hv⟩)]
  | .half u l, ⟨hu, hl⟩, hhi' =>
    [(.center ⟨u, hu⟩, .cellLeft ⟨dOff, by simp [WireSeg.len] at hhi'; omega⟩)] ++
    ((List.finRange (l - 1)).map fun k =>
      (.cellRight ⟨dOff + k.val, by simp [WireSeg.len] at hhi'; omega⟩,
       .cellLeft ⟨dOff + k.val + 1, by simp [WireSeg.len] at hhi'; omega⟩))

private lemma portOfSite_segs_center (p : ℕ) (segs : List WireSeg) (u : ℕ) (hu : u < p) :
    portOfSite (segsSiteEquiv p segs) ⟨u, by unfold segsNumQubits; omega⟩ =
      NetPort.center ⟨u, hu⟩ := by
  unfold portOfSite segsSiteEquiv
  simp [hu]

private lemma portOfSite_segs_left (p : ℕ) (segs : List WireSeg) (δ : ℕ) (hδ : δ < segsTotalDiamonds segs) :
    portOfSite (segsSiteEquiv p segs) ⟨p + 4 * δ + 2, by unfold segsNumQubits; omega⟩ =
      NetPort.cellLeft ⟨δ, hδ⟩ := by
  have heq : (segsSiteEquiv p segs).symm ⟨p + 4 * δ + 2, by unfold segsNumQubits; omega⟩ =
      .inr (⟨δ, hδ⟩, ⟨0, by omega⟩) := by
    apply (segsSiteEquiv p segs).injective
    rw [(segsSiteEquiv p segs).apply_symm_apply]
    rfl
  unfold portOfSite; rw [heq]; rfl

private lemma portOfSite_segs_right (p : ℕ) (segs : List WireSeg) (δ : ℕ) (hδ : δ < segsTotalDiamonds segs) :
    portOfSite (segsSiteEquiv p segs) ⟨p + 4 * δ + 3, by unfold segsNumQubits; omega⟩ =
      NetPort.cellRight ⟨δ, hδ⟩ := by
  have heq : (segsSiteEquiv p segs).symm ⟨p + 4 * δ + 3, by unfold segsNumQubits; omega⟩ =
      .inr (⟨δ, hδ⟩, ⟨3, by omega⟩) := by
    apply (segsSiteEquiv p segs).injective
    rw [(segsSiteEquiv p segs).apply_symm_apply]
    rfl
  unfold portOfSite; rw [heq]; rfl

private lemma segOffset_go_bounds_local (acc : ℕ) (segs : List WireSeg) :
    ∀ sd ∈ segOffset.go acc segs,
      sd.1 ∈ segs ∧ acc ≤ sd.2 ∧ sd.2 + sd.1.len ≤ acc + segsTotalDiamonds segs := by
  induction segs generalizing acc with
  | nil => intro sd h; simp [segOffset.go] at h
  | cons s rest ih =>
    intro sd h
    simp only [segOffset.go, List.mem_cons] at h
    rcases h with rfl | hrest
    · refine ⟨List.mem_cons_self, le_rfl, ?_⟩
      simp only [segsTotalDiamonds, List.map_cons, List.sum_cons]; omega
    · obtain ⟨hmem, hlo, hhi⟩ := ih (acc + s.len) sd hrest
      refine ⟨List.mem_cons_of_mem _ hmem, by omega, ?_⟩
      unfold segsTotalDiamonds at hhi ⊢
      simp only [List.map_cons, List.sum_cons]; omega

/-- Exact port-bond expansion of `compCellNetHam (componentOfSegs p segs hval) (segsSiteEquiv p segs)`! -/
theorem compSegs_eq_cellNetHamOf (p : ℕ) (segs : List WireSeg) (hval : ValidSegs p segs) :
    compCellNetHam (componentOfSegs p segs hval) (segsSiteEquiv p segs) =
      cellNetHamOf (Fin p) (Fin (segsTotalDiamonds segs))
        ((segOffset segs).attach.flatMap fun ⟨sd, hsd⟩ =>
          have hb := segOffset_go_bounds_local 0 segs sd hsd
          segPortBonds p (segsTotalDiamonds segs) sd.2 sd.1 (hval sd.1 hb.1) (by omega)) := by
  rw [compCellNetHam_eq_cellNetHamOf (componentOfSegs p segs hval) (segsSiteEquiv p segs)
    (fun δ => rfl) (fun δ => rfl)]
  congr 1
  unfold componentOfSegs
  dsimp only
  have hpmap_map : ∀ (l : List (ℕ × ℕ)) (hl : ∀ e ∈ l, e.1 < segsNumQubits p segs ∧ e.2 < segsNumQubits p segs),
      (l.pmap (fun e he => ((⟨e.1, he.1⟩ : Fin _), (⟨e.2, he.2⟩ : Fin _))) hl).map
        (fun b => (portOfSite (segsSiteEquiv p segs) b.1, portOfSite (segsSiteEquiv p segs) b.2)) =
      l.pmap (fun e he =>
        (portOfSite (segsSiteEquiv p segs) ⟨e.1, he.1⟩, portOfSite (segsSiteEquiv p segs) ⟨e.2, he.2⟩)) hl := by
    intro l hl; induction l with
    | nil => rfl
    | cons a tl ih => simp [List.pmap, ih]
  refine (hpmap_map (segsAllConnBonds p segs) _).trans ?_
  unfold segsAllConnBonds
  have hpmap_flat : ∀ (xs : List (WireSeg × ℕ)) (hxs : ∀ sd ∈ xs, sd.1 ∈ segs ∧ sd.2 + sd.1.len ≤ segsTotalDiamonds segs)
      (hl : ∀ e ∈ xs.flatMap (fun sd => segConnBonds p sd.2 sd.1), e.1 < segsNumQubits p segs ∧ e.2 < segsNumQubits p segs),
      (xs.flatMap fun sd => segConnBonds p sd.2 sd.1).pmap
        (fun e he => (portOfSite (segsSiteEquiv p segs) ⟨e.1, he.1⟩, portOfSite (segsSiteEquiv p segs) ⟨e.2, he.2⟩)) hl =
      xs.attach.flatMap fun ⟨sd, hsd⟩ =>
        segPortBonds p (segsTotalDiamonds segs) sd.2 sd.1 (hval sd.1 (hxs sd hsd).1) (hxs sd hsd).2 := by
    intro xs hxs hl
    induction xs with
    | nil => rfl
    | cons sd rest ih =>
      simp only [List.flatMap_cons, List.attach_cons]
      have hpmap_app : ∀ (l₁ l₂ : List (ℕ × ℕ)) (h12 : ∀ e ∈ l₁ ++ l₂, e.1 < segsNumQubits p segs ∧ e.2 < segsNumQubits p segs),
          (l₁ ++ l₂).pmap (fun e he => (portOfSite (segsSiteEquiv p segs) ⟨e.1, he.1⟩, portOfSite (segsSiteEquiv p segs) ⟨e.2, he.2⟩)) h12 =
          l₁.pmap (fun e he => (portOfSite (segsSiteEquiv p segs) ⟨e.1, he.1⟩, portOfSite (segsSiteEquiv p segs) ⟨e.2, he.2⟩))
            (fun e he => h12 e (List.mem_append_left _ he)) ++
          l₂.pmap (fun e he => (portOfSite (segsSiteEquiv p segs) ⟨e.1, he.1⟩, portOfSite (segsSiteEquiv p segs) ⟨e.2, he.2⟩))
            (fun e he => h12 e (List.mem_append_right _ he)) := by
        intro l₁ l₂ h12; induction l₁ with
        | nil => rfl
        | cons a tl ih1 => simp [List.pmap, ih1]
      rw [hpmap_app, ih (fun x hx => hxs x (List.mem_cons_of_mem _ hx))]
      have hflat_map : (rest.attach.map (fun x => ⟨x.1, List.mem_cons_of_mem sd x.2⟩)).flatMap
          (fun x : {y // y ∈ sd :: rest} =>
            segPortBonds p (segsTotalDiamonds segs) x.1.2 x.1.1 (hval x.1.1 (hxs x.1 x.2).1) (hxs x.1 x.2).2) =
          rest.attach.flatMap fun x =>
            segPortBonds p (segsTotalDiamonds segs) x.1.2 x.1.1 (hval x.1.1 (hxs x.1 (List.mem_cons_of_mem _ x.2)).1)
              (hxs x.1 (List.mem_cons_of_mem _ x.2)).2 := by
        rw [List.flatMap_map]
      rw [hflat_map]
      congr 1
      have hsd_b := hxs sd List.mem_cons_self
      have hsd_v := hval sd.1 hsd_b.1
      rcases sd with ⟨seg, dOff⟩
      cases seg with
      | full u v l =>
        rcases hsd_v with ⟨hu, hv, huv, hl1⟩
        have hl0 : l ≠ 0 := by omega
        have hhi' : dOff + l ≤ segsTotalDiamonds segs := hsd_b.2
        simp only [segConnBonds, wireConnBonds, ite_eq_right hl0, segPortBonds]
        rw [hpmap_app, hpmap_app]
        congr 1
        · congr 1
          · simp only [List.pmap]
            congr 1; apply Prod.ext
            · exact portOfSite_segs_center p segs u hu
            · exact portOfSite_segs_left p segs dOff (by omega)
          · apply List.ext_getElem
            · simp
            · intro k hk1 hk2
              simp only [List.getElem_pmap, List.getElem_map, List.getElem_range, List.getElem_finRange]
              have hk : k < l - 1 := by simp at hk2; exact hk2
              apply Prod.ext
              · calc portOfSite (segsSiteEquiv p segs) ⟨p + 4 * dOff + 4 * k + 3, _⟩
                    = portOfSite (segsSiteEquiv p segs) ⟨p + 4 * (dOff + k) + 3, by unfold segsNumQubits; omega⟩ :=
                        congrArg _ (Fin.ext (by dsimp only; omega))
                  _ = NetPort.cellRight ⟨dOff + k, by omega⟩ :=
                        portOfSite_segs_right p segs (dOff + k) (by omega)
                  _ = _ := congrArg NetPort.cellRight (Fin.ext (by simp))
              · calc portOfSite (segsSiteEquiv p segs) ⟨p + 4 * dOff + 4 * (k + 1) + 2, _⟩
                    = portOfSite (segsSiteEquiv p segs) ⟨p + 4 * (dOff + k + 1) + 2, by unfold segsNumQubits; omega⟩ :=
                        congrArg _ (Fin.ext (by dsimp only; omega))
                  _ = NetPort.cellLeft ⟨dOff + k + 1, by omega⟩ :=
                        portOfSite_segs_left p segs (dOff + k + 1) (by omega)
                  _ = _ := congrArg NetPort.cellLeft (Fin.ext (by simp))
        · simp only [List.pmap]
          congr 1; apply Prod.ext
          · calc portOfSite (segsSiteEquiv p segs) ⟨p + 4 * dOff + 4 * (l - 1) + 3, _⟩
                = portOfSite (segsSiteEquiv p segs) ⟨p + 4 * (dOff + (l - 1)) + 3, by unfold segsNumQubits; omega⟩ :=
                    congrArg _ (Fin.ext (by dsimp only; omega))
              _ = NetPort.cellRight ⟨dOff + (l - 1), by omega⟩ :=
                    portOfSite_segs_right p segs (dOff + (l - 1)) (by omega)
          · exact portOfSite_segs_center p segs v hv
      | half u l =>
        rcases hsd_v with ⟨hu, hl1⟩
        have hl0 : l ≠ 0 := by omega
        have hhi' : dOff + l ≤ segsTotalDiamonds segs := hsd_b.2
        simp only [segConnBonds, halfWireConnBonds, ite_eq_right hl0, segPortBonds]
        rw [hpmap_app]
        congr 1
        · simp only [List.pmap]
          congr 1; apply Prod.ext
          · exact portOfSite_segs_center p segs u hu
          · exact portOfSite_segs_left p segs dOff (by omega)
        · apply List.ext_getElem
          · simp
          · intro k hk1 hk2
            simp only [List.getElem_pmap, List.getElem_map, List.getElem_range, List.getElem_finRange]
            have hk : k < l - 1 := by simp at hk2; exact hk2
            apply Prod.ext
            · calc portOfSite (segsSiteEquiv p segs) ⟨p + 4 * dOff + 4 * k + 3, _⟩
                  = portOfSite (segsSiteEquiv p segs) ⟨p + 4 * (dOff + k) + 3, by unfold segsNumQubits; omega⟩ :=
                      congrArg _ (Fin.ext (by dsimp only; omega))
                _ = NetPort.cellRight ⟨dOff + k, by omega⟩ :=
                      portOfSite_segs_right p segs (dOff + k) (by omega)
                _ = _ := congrArg NetPort.cellRight (Fin.ext (by simp))
            · calc portOfSite (segsSiteEquiv p segs) ⟨p + 4 * dOff + 4 * (k + 1) + 2, _⟩
                  = portOfSite (segsSiteEquiv p segs) ⟨p + 4 * (dOff + k + 1) + 2, by unfold segsNumQubits; omega⟩ :=
                      congrArg _ (Fin.ext (by dsimp only; omega))
                _ = NetPort.cellLeft ⟨dOff + k + 1, by omega⟩ :=
                      portOfSite_segs_left p segs (dOff + k + 1) (by omega)
                _ = _ := congrArg NetPort.cellLeft (Fin.ext (by simp))
  exact hpmap_flat (segOffset segs) (fun sd hsd =>
    let hb := segOffset_go_bounds_local 0 segs sd hsd; ⟨hb.1, by omega⟩) _

/-- Lift a `NetPort V₁ C₁` into `NetPort (V₁ ⊕ V₂) (C₁ ⊕ C₂)` via `Sum.inl`. -/
def inlPort {V₁ V₂ C₁ C₂ : Type*} : NetPort V₁ C₁ → NetPort (V₁ ⊕ V₂) (C₁ ⊕ C₂)
  | .center v => .center (.inl v)
  | .cellLeft c => .cellLeft (.inl c)
  | .cellRight c => .cellRight (.inl c)

/-- Lift a `NetPort V₂ C₂` into `NetPort (V₁ ⊕ V₂) (C₁ ⊕ C₂)` via `Sum.inr`. -/
def inrPort {V₁ V₂ C₁ C₂ : Type*} : NetPort V₂ C₂ → NetPort (V₁ ⊕ V₂) (C₁ ⊕ C₂)
  | .center v => .center (.inr v)
  | .cellLeft c => .cellLeft (.inr c)
  | .cellRight c => .cellRight (.inr c)

/-- Canonical bijection `CellNetIdx (V₁ ⊕ V₂) (C₁ ⊕ C₂) ≃ CellNetIdx V₁ C₁ × CellNetIdx V₂ C₂`. -/
def cellNetSumEquiv (V₁ V₂ C₁ C₂ : Type*) :
    CellNetIdx (V₁ ⊕ V₂) (C₁ ⊕ C₂) ≃ CellNetIdx V₁ C₁ × CellNetIdx V₂ C₂ where
  toFun p := ((fun v => p.1 (.inl v), fun c => p.2 (.inl c)),
              (fun v => p.1 (.inr v), fun c => p.2 (.inr c)))
  invFun q := (Sum.elim q.1.1 q.2.1, Sum.elim q.1.2 q.2.2)
  left_inv p := Prod.ext (funext fun x => by cases x <;> rfl) (funext fun x => by cases x <;> rfl)
  right_inv q := rfl

private lemma cellNetSumEquiv_symm_apply {V₁ V₂ C₁ C₂ : Type*}
    (q : CellNetIdx V₁ C₁ × CellNetIdx V₂ C₂) :
    (cellNetSumEquiv V₁ V₂ C₁ C₂).symm q = (Sum.elim q.1.1 q.2.1, Sum.elim q.1.2 q.2.2) := rfl

set_option maxHeartbeats 400000 in
/-- **Disjoint Sum Splitting Theorem**:
    The union of two disjoint cell networks on `(V₁, C₁, bs₁)` and `(V₂, C₂, bs₂)` is unitarily
    equivalent (via `permEquivMat (cellNetSumEquiv ...)`) to `kronSum (cellNetHamOf bs₁) (cellNetHamOf bs₂)`! -/
theorem cellNetHamOf_sum_equiv {V₁ V₂ C₁ C₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    (bs₁ : List (NetPort V₁ C₁ × NetPort V₁ C₁))
    (bs₂ : List (NetPort V₂ C₂ × NetPort V₂ C₂)) :
    let W := permEquivMat (cellNetSumEquiv V₁ V₂ C₁ C₂)
    W * cellNetHamOf (V₁ ⊕ V₂) (C₁ ⊕ C₂)
        ((bs₁.map fun b => (inlPort b.1, inlPort b.2)) ++
         (bs₂.map fun b => (inrPort b.1, inrPort b.2))) * Wᴴ =
      kronSum (cellNetHamOf V₁ C₁ bs₁) (cellNetHamOf V₂ C₂ bs₂) := by
  intro W
  have hW2 : Wᴴ * W = 1 := permEquivMat_conjTranspose_mul _
  have hinl_port : ∀ (p : NetPort V₁ C₁) (β : Fin 3),
      W * portSpinOp (inlPort (V₂ := V₂) (C₂ := C₂) p) β * Wᴴ =
        portSpinOp p β ⊗ₖ (1 : Matrix (CellNetIdx V₂ C₂) (CellNetIdx V₂ C₂) ℂ) := fun p β => by
    ext ⟨⟨u₁, w₁⟩, ⟨u₂, w₂⟩⟩ ⟨⟨u₁', w₁'⟩, ⟨u₂', w₂'⟩⟩
    rw [permEquivMat_conj_apply, cellNetSumEquiv_symm_apply, cellNetSumEquiv_symm_apply]
    cases p with
    | center v =>
      simp only [inlPort, portSpinOp, Matrix.kroneckerMap_apply, genPiOpAt, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq, Sum.elim_inl]
      have hiff1 : (∀ x : V₁ ⊕ V₂, x ≠ .inl v → Sum.elim u₁ u₂ x = Sum.elim u₁' u₂' x) ↔
          (∀ v' : V₁, v' ≠ v → u₁ v' = u₁' v') ∧ u₂ = u₂' := by
        constructor
        · intro h; refine ⟨fun v' hv' => h (.inl v') (by simp [hv']), funext fun v₂ => h (.inr v₂) (by simp)⟩
        · rintro ⟨h1, h2⟩ x hx; cases x with
          | inl v' => exact h1 v' (by simpa using hx)
          | inr v₂ => simp [h2]
      have hiff2 : (Sum.elim w₁ w₂ = Sum.elim w₁' w₂') ↔ (w₁ = w₁' ∧ w₂ = w₂') := by
        constructor
        · intro h; exact ⟨funext fun c => by simpa using congrFun h (.inl c),
                          funext fun c => by simpa using congrFun h (.inr c)⟩
        · rintro ⟨rfl, rfl⟩; rfl
      simp only [hiff1, hiff2]
      by_cases h1 : ∀ v' : V₁, v' ≠ v → u₁ v' = u₁' v' <;>
      by_cases hu2 : u₂ = u₂' <;> by_cases hw1 : w₁ = w₁' <;> by_cases hw2 : w₂ = w₂' <;>
        simp [h1, hu2, hw1, hw2]
    | cellLeft c =>
      simp only [inlPort, portSpinOp, Matrix.kroneckerMap_apply, genPiOpAt, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq, Sum.elim_inl]
      have hiff1 : (Sum.elim u₁ u₂ = Sum.elim u₁' u₂') ↔ (u₁ = u₁' ∧ u₂ = u₂') := by
        constructor
        · intro h; exact ⟨funext fun v => by simpa using congrFun h (.inl v),
                          funext fun v => by simpa using congrFun h (.inr v)⟩
        · rintro ⟨rfl, rfl⟩; rfl
      have hiff2 : (∀ x : C₁ ⊕ C₂, x ≠ .inl c → Sum.elim w₁ w₂ x = Sum.elim w₁' w₂' x) ↔
          (∀ c' : C₁, c' ≠ c → w₁ c' = w₁' c') ∧ w₂ = w₂' := by
        constructor
        · intro h; refine ⟨fun c' hc' => h (.inl c') (by simp [hc']), funext fun c₂ => h (.inr c₂) (by simp)⟩
        · rintro ⟨h1, h2⟩ x hx; cases x with
          | inl c' => exact h1 c' (by simpa using hx)
          | inr c₂ => simp [h2]
      simp only [hiff1, hiff2]
      by_cases hu1 : u₁ = u₁' <;> by_cases hu2 : u₂ = u₂' <;>
      by_cases h2 : ∀ c' : C₁, c' ≠ c → w₁ c' = w₁' c' <;> by_cases hw2 : w₂ = w₂' <;>
        simp [hu1, hu2, h2, hw2]
    | cellRight c =>
      simp only [inlPort, portSpinOp, Matrix.kroneckerMap_apply, genPiOpAt, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq, Sum.elim_inl]
      have hiff1 : (Sum.elim u₁ u₂ = Sum.elim u₁' u₂') ↔ (u₁ = u₁' ∧ u₂ = u₂') := by
        constructor
        · intro h; exact ⟨funext fun v => by simpa using congrFun h (.inl v),
                          funext fun v => by simpa using congrFun h (.inr v)⟩
        · rintro ⟨rfl, rfl⟩; rfl
      have hiff2 : (∀ x : C₁ ⊕ C₂, x ≠ .inl c → Sum.elim w₁ w₂ x = Sum.elim w₁' w₂' x) ↔
          (∀ c' : C₁, c' ≠ c → w₁ c' = w₁' c') ∧ w₂ = w₂' := by
        constructor
        · intro h; refine ⟨fun c' hc' => h (.inl c') (by simp [hc']), funext fun c₂ => h (.inr c₂) (by simp)⟩
        · rintro ⟨h1, h2⟩ x hx; cases x with
          | inl c' => exact h1 c' (by simpa using hx)
          | inr c₂ => simp [h2]
      simp only [hiff1, hiff2]
      by_cases hu1 : u₁ = u₁' <;> by_cases hu2 : u₂ = u₂' <;>
      by_cases h2 : ∀ c' : C₁, c' ≠ c → w₁ c' = w₁' c' <;> by_cases hw2 : w₂ = w₂' <;>
        simp [hu1, hu2, h2, hw2]
  have hinr_port : ∀ (p : NetPort V₂ C₂) (β : Fin 3),
      W * portSpinOp (inrPort (V₁ := V₁) (C₁ := C₁) p) β * Wᴴ =
        (1 : Matrix (CellNetIdx V₁ C₁) (CellNetIdx V₁ C₁) ℂ) ⊗ₖ portSpinOp p β := fun p β => by
    ext ⟨⟨u₁, w₁⟩, ⟨u₂, w₂⟩⟩ ⟨⟨u₁', w₁'⟩, ⟨u₂', w₂'⟩⟩
    rw [permEquivMat_conj_apply, cellNetSumEquiv_symm_apply, cellNetSumEquiv_symm_apply]
    cases p with
    | center v =>
      simp only [inrPort, portSpinOp, Matrix.kroneckerMap_apply, genPiOpAt, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq, Sum.elim_inr]
      have hiff1 : (∀ x : V₁ ⊕ V₂, x ≠ .inr v → Sum.elim u₁ u₂ x = Sum.elim u₁' u₂' x) ↔
          u₁ = u₁' ∧ (∀ v' : V₂, v' ≠ v → u₂ v' = u₂' v') := by
        constructor
        · intro h; refine ⟨funext fun v₁ => h (.inl v₁) (by simp), fun v' hv' => h (.inr v') (by simp [hv'])⟩
        · rintro ⟨h1, h2⟩ x hx; cases x with
          | inl v₁ => simp [h1]
          | inr v' => exact h2 v' (by simpa using hx)
      have hiff2 : (Sum.elim w₁ w₂ = Sum.elim w₁' w₂') ↔ (w₁ = w₁' ∧ w₂ = w₂') := by
        constructor
        · intro h; exact ⟨funext fun c => by simpa using congrFun h (.inl c),
                          funext fun c => by simpa using congrFun h (.inr c)⟩
        · rintro ⟨rfl, rfl⟩; rfl
      simp only [hiff1, hiff2]
      by_cases hu1 : u₁ = u₁' <;> by_cases h2 : ∀ v' : V₂, v' ≠ v → u₂ v' = u₂' v' <;>
      by_cases hw1 : w₁ = w₁' <;> by_cases hw2 : w₂ = w₂' <;>
        simp [hu1, h2, hw1, hw2]
    | cellLeft c =>
      simp only [inrPort, portSpinOp, Matrix.kroneckerMap_apply, genPiOpAt, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq, Sum.elim_inr]
      have hiff1 : (Sum.elim u₁ u₂ = Sum.elim u₁' u₂') ↔ (u₁ = u₁' ∧ u₂ = u₂') := by
        constructor
        · intro h; exact ⟨funext fun v => by simpa using congrFun h (.inl v),
                          funext fun v => by simpa using congrFun h (.inr v)⟩
        · rintro ⟨rfl, rfl⟩; rfl
      have hiff2 : (∀ x : C₁ ⊕ C₂, x ≠ .inr c → Sum.elim w₁ w₂ x = Sum.elim w₁' w₂' x) ↔
          w₁ = w₁' ∧ (∀ c' : C₂, c' ≠ c → w₂ c' = w₂' c') := by
        constructor
        · intro h; refine ⟨funext fun c₁ => h (.inl c₁) (by simp), fun c' hc' => h (.inr c') (by simp [hc'])⟩
        · rintro ⟨h1, h2⟩ x hx; cases x with
          | inl c₁ => simp [h1]
          | inr c' => exact h2 c' (by simpa using hx)
      simp only [hiff1, hiff2]
      by_cases hu1 : u₁ = u₁' <;> by_cases hu2 : u₂ = u₂' <;>
      by_cases hw1 : w₁ = w₁' <;> by_cases h2 : ∀ c' : C₂, c' ≠ c → w₂ c' = w₂' c' <;>
        simp [hu1, hu2, hw1, h2]
    | cellRight c =>
      simp only [inrPort, portSpinOp, Matrix.kroneckerMap_apply, genPiOpAt, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq, Sum.elim_inr]
      have hiff1 : (Sum.elim u₁ u₂ = Sum.elim u₁' u₂') ↔ (u₁ = u₁' ∧ u₂ = u₂') := by
        constructor
        · intro h; exact ⟨funext fun v => by simpa using congrFun h (.inl v),
                          funext fun v => by simpa using congrFun h (.inr v)⟩
        · rintro ⟨rfl, rfl⟩; rfl
      have hiff2 : (∀ x : C₁ ⊕ C₂, x ≠ .inr c → Sum.elim w₁ w₂ x = Sum.elim w₁' w₂' x) ↔
          w₁ = w₁' ∧ (∀ c' : C₂, c' ≠ c → w₂ c' = w₂' c') := by
        constructor
        · intro h; refine ⟨funext fun c₁ => h (.inl c₁) (by simp), fun c' hc' => h (.inr c') (by simp [hc'])⟩
        · rintro ⟨h1, h2⟩ x hx; cases x with
          | inl c₁ => simp [h1]
          | inr c' => exact h2 c' (by simpa using hx)
      simp only [hiff1, hiff2]
      by_cases hu1 : u₁ = u₁' <;> by_cases hu2 : u₂ = u₂' <;>
      by_cases hw1 : w₁ = w₁' <;> by_cases h2 : ∀ c' : C₂, c' ≠ c → w₂ c' = w₂' c' <;>
        simp [hu1, hu2, hw1, h2]
  have hcell_sum :
      W * ((1 : Matrix (V₁ ⊕ V₂ → Fin 2) _ ℂ) ⊗ₖ genPiSum (κ := fun _ : C₁ ⊕ C₂ => CellIdx) (fun _ => cellHam)) * Wᴴ =
      ((1 : Matrix (V₁ → Fin 2) _ ℂ) ⊗ₖ genPiSum (κ := fun _ : C₁ => CellIdx) (fun _ => cellHam)) ⊗ₖ
        (1 : Matrix (CellNetIdx V₂ C₂) _ ℂ) +
      (1 : Matrix (CellNetIdx V₁ C₁) _ ℂ) ⊗ₖ
        ((1 : Matrix (V₂ → Fin 2) _ ℂ) ⊗ₖ genPiSum (κ := fun _ : C₂ => CellIdx) (fun _ => cellHam)) := by
    ext ⟨⟨u₁, w₁⟩, ⟨u₂, w₂⟩⟩ ⟨⟨u₁', w₁'⟩, ⟨u₂', w₂'⟩⟩
    rw [permEquivMat_conj_apply, cellNetSumEquiv_symm_apply, cellNetSumEquiv_symm_apply]
    simp only [Matrix.add_apply, Matrix.kroneckerMap_apply,
      genPiSum, Matrix.sum_apply, genPiOpAt, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have hiff1 : (Sum.elim u₁ u₂ = Sum.elim u₁' u₂') ↔ (u₁ = u₁' ∧ u₂ = u₂') := by
      constructor
      · intro h; exact ⟨funext fun v => by simpa using congrFun h (.inl v),
                        funext fun v => by simpa using congrFun h (.inr v)⟩
      · rintro ⟨rfl, rfl⟩; rfl
    have hL : ∀ c : C₁,
        (∀ x : C₁ ⊕ C₂, x ≠ .inl c → Sum.elim w₁ w₂ x = Sum.elim w₁' w₂' x) ↔
        (∀ c' : C₁, c' ≠ c → w₁ c' = w₁' c') ∧ w₂ = w₂' := fun c => by
      constructor
      · intro h; refine ⟨fun c' hc' => h (.inl c') (by simp [hc']), funext fun c₂ => h (.inr c₂) (by simp)⟩
      · rintro ⟨h1, h2⟩ x hx; cases x with
        | inl c' => exact h1 c' (by simpa using hx)
        | inr c₂ => simp [h2]
    have hR : ∀ c : C₂,
        (∀ x : C₁ ⊕ C₂, x ≠ .inr c → Sum.elim w₁ w₂ x = Sum.elim w₁' w₂' x) ↔
        w₁ = w₁' ∧ (∀ c' : C₂, c' ≠ c → w₂ c' = w₂' c') := fun c => by
      constructor
      · intro h; refine ⟨funext fun c₁ => h (.inl c₁) (by simp), fun c' hc' => h (.inr c') (by simp [hc'])⟩
      · rintro ⟨h1, h2⟩ x hx; cases x with
        | inl c₁ => simp [h1]
        | inr c' => exact h2 c' (by simpa using hx)
    simp only [hiff1]
    by_cases hu1 : u₁ = u₁' <;> by_cases hu2 : u₂ = u₂'
    · subst hu1; subst hu2
      simp only [and_self, ↓reduceIte, one_mul]
      rw [Finset.sum_mul, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => ?_
        simp only [hL c]
        by_cases h2 : w₂ = w₂' <;> by_cases hc : ∀ c' : C₁, c' ≠ c → w₁ c' = w₁' c' <;>
          simp [h2, hc]
      · refine Finset.sum_congr rfl fun c _ => ?_
        simp only [hR c]
        by_cases h1 : w₁ = w₁' <;> by_cases hc : ∀ c' : C₂, c' ≠ c → w₂ c' = w₂' c' <;>
          simp [h1, hc]
    · simp [hu1, hu2]
    · simp [hu1, hu2]
    · simp [hu1, hu2]
  have hlist_inl : ∀ l : List (NetPort V₁ C₁ × NetPort V₁ C₁),
      W * (l.map fun b => netBondOp (inlPort (V₂ := V₂) (C₂ := C₂) b.1) (inlPort b.2)).sum * Wᴴ =
      (l.map fun b => netBondOp b.1 b.2).sum ⊗ₖ (1 : Matrix (CellNetIdx V₂ C₂) (CellNetIdx V₂ C₂) ℂ) := by
    intro l; induction l with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_kronecker]
    | cons b tl ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        Matrix.mul_add, Matrix.add_mul, ih, Matrix.add_kronecker]
      refine congrArg (· + ((tl.map fun b => netBondOp b.1 b.2).sum ⊗ₖ
        (1 : Matrix (CellNetIdx V₂ C₂) (CellNetIdx V₂ C₂) ℂ))) ?_
      unfold netBondOp
      rw [Matrix.mul_sum, Matrix.sum_mul, sum_kronecker_local]
      refine Finset.sum_congr rfl fun β _ => ?_
      calc W * (portSpinOp (inlPort b.1) β * portSpinOp (inlPort b.2) β) * Wᴴ
          = (W * portSpinOp (inlPort b.1) β * Wᴴ) * (W * portSpinOp (inlPort b.2) β * Wᴴ) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hW2, Matrix.one_mul]
        _ = (portSpinOp b.1 β * portSpinOp b.2 β) ⊗ₖ (1 : Matrix (CellNetIdx V₂ C₂) (CellNetIdx V₂ C₂) ℂ) := by
              rw [hinl_port, hinl_port, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hlist_inr : ∀ l : List (NetPort V₂ C₂ × NetPort V₂ C₂),
      W * (l.map fun b => netBondOp (inrPort (V₁ := V₁) (C₁ := C₁) b.1) (inrPort b.2)).sum * Wᴴ =
      (1 : Matrix (CellNetIdx V₁ C₁) (CellNetIdx V₁ C₁) ℂ) ⊗ₖ (l.map fun b => netBondOp b.1 b.2).sum := by
    intro l; induction l with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.kronecker_zero]
    | cons b tl ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        Matrix.mul_add, Matrix.add_mul, ih, Matrix.kronecker_add]
      refine congrArg (· + ((1 : Matrix (CellNetIdx V₁ C₁) (CellNetIdx V₁ C₁) ℂ) ⊗ₖ
        (tl.map fun b => netBondOp b.1 b.2).sum)) ?_
      unfold netBondOp
      rw [Matrix.mul_sum, Matrix.sum_mul, kronecker_sum_local]
      refine Finset.sum_congr rfl fun β _ => ?_
      calc W * (portSpinOp (inrPort b.1) β * portSpinOp (inrPort b.2) β) * Wᴴ
          = (W * portSpinOp (inrPort b.1) β * Wᴴ) * (W * portSpinOp (inrPort b.2) β * Wᴴ) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hW2, Matrix.one_mul]
        _ = (1 : Matrix (CellNetIdx V₁ C₁) (CellNetIdx V₁ C₁) ℂ) ⊗ₖ (portSpinOp b.1 β * portSpinOp b.2 β) := by
              rw [hinr_port, hinr_port, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  unfold cellNetHamOf kronSum
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  simp only [Function.comp_def]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
    hcell_sum, hlist_inl, hlist_inr, Matrix.add_kronecker, Matrix.kronecker_add]
  abel

/-- Total cell index type of a star-graph network with `N` vertices of arm length `a` and
    `mE` split bridges of half-lengths `(bL e, bR e)`. -/
abbrev StarGraphCell {N mE : ℕ} (src dst : Fin mE → Fin N) (a : ℕ) (bL bR : Fin mE → ℕ) :=
  (Σ v : Fin N, Inc src dst v × Fin a) ⊕ (Σ e : Fin mE, Fin (bL e) ⊕ Fin (bR e))

/-- Canonical index bijection `GraphNetIdx (fun v => StarIdx (Inc src dst v) a) bL bR ≃ CellNetIdx (Fin N) (StarGraphCell ...)`. -/
def starGraphIdxEquiv {N mE : ℕ} (src dst : Fin mE → Fin N) (a : ℕ) (bL bR : Fin mE → ℕ) :
    GraphNetIdx (fun v => StarIdx (Inc src dst v) a) bL bR ≃
      CellNetIdx (Fin N) (StarGraphCell src dst a bL bR) where
  toFun uw :=
    (fun v => (uw.1 v).1,
     fun c => match c with
       | .inl ⟨v, r, i⟩ => (uw.1 v).2 r i
       | .inr ⟨e, .inl j⟩ => (uw.2 e).1 j
       | .inr ⟨e, .inr j⟩ => (uw.2 e).2 j)
  invFun cw :=
    (fun v => (cw.1 v, fun r i => cw.2 (.inl ⟨v, r, i⟩)),
     fun e => (fun j => cw.2 (.inr ⟨e, .inl j⟩), fun j => cw.2 (.inr ⟨e, .inr j⟩)))
  left_inv uw := Prod.ext (funext fun _ => Prod.ext rfl rfl) (funext fun _ => Prod.ext rfl rfl)
  right_inv cw := Prod.ext rfl (funext fun c => by rcases c with ⟨_, _, _⟩ | ⟨_, _ | _⟩ <;> rfl)

/-- Complete port-pair bond list of the `starPiece` graph network with cut vector `x`. -/
def starGraphBonds {N mE : ℕ} (src dst : Fin mE → Fin N) (a : ℕ) (ha : 1 ≤ a)
    (bL bR : Fin mE → ℕ) (hbL : ∀ e, 1 ≤ bL e) (hbR : ∀ e, 1 ≤ bR e) (x : Fin mE → Bool) :
    List (NetPort (Fin N) (StarGraphCell src dst a bL bR) ×
          NetPort (Fin N) (StarGraphCell src dst a bL bR)) :=
  -- 1. Star center-to-arm-0 and internal arm bonds
  ((List.finRange N).flatMap fun v =>
    (List.finRange (Fintype.card (Inc src dst v))).flatMap fun k =>
      let r := gpOrd (Inc src dst v) k
      [(.center v, .cellLeft (.inl ⟨v, r, ⟨0, ha⟩⟩))] ++
      ((List.finRange (a - 1)).map fun j =>
        (.cellRight (.inl ⟨v, r, ⟨j.val, by omega⟩⟩),
         .cellLeft (.inl ⟨v, r, ⟨j.val + 1, by omega⟩⟩)))) ++
  -- 2. Star-to-bridge junction bonds
  ((List.finRange N).flatMap fun v =>
    (List.finRange (Fintype.card (Inc src dst v))).map fun k =>
      let r := gpOrd (Inc src dst v) k
      (.cellRight (.inl ⟨v, r, ⟨a - 1, by omega⟩⟩),
       match r.1.2 with
       | false => .cellLeft (.inr ⟨r.1.1, .inl ⟨0, hbL r.1.1⟩⟩)
       | true => .cellRight (.inr ⟨r.1.1, .inr ⟨bR r.1.1 - 1, by have := hbR r.1.1; omega⟩⟩))) ++
  -- 3. Per-edge bridge internal & optional middle bonds
  ((List.finRange mE).flatMap fun e =>
    ((List.finRange (bL e - 1)).map fun j =>
      (.cellRight (.inr ⟨e, .inl ⟨j.val, by omega⟩⟩),
       .cellLeft (.inr ⟨e, .inl ⟨j.val + 1, by omega⟩⟩))) ++
    (if x e then
      [(.cellRight (.inr ⟨e, .inl ⟨bL e - 1, by have := hbL e; omega⟩⟩),
        .cellLeft (.inr ⟨e, .inr ⟨0, hbR e⟩⟩))]
     else []) ++
    ((List.finRange (bR e - 1)).map fun j =>
      (.cellRight (.inr ⟨e, .inr ⟨j.val, by omega⟩⟩),
       .cellLeft (.inr ⟨e, .inr ⟨j.val + 1, by omega⟩⟩))))

private lemma list_finRange_map_sum_local {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Fin n → α) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih (fun i => f i.succ))

private lemma list_flatMap_sum_local {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma piOpAt_sum_local {p : ℕ} {κ : Fin p → Type*} [∀ r, DecidableEq (κ r)]
    {α : Type*} [Fintype α] (r : Fin p) (f : α → Matrix (κ r) (κ r) ℂ) :
    piOpAt (κ := κ) r (∑ x, f x) = ∑ x, piOpAt (κ := κ) r (f x) := by
  ext x y; simp only [piOpAt, Matrix.of_apply, Matrix.sum_apply]; split_ifs <;> simp

private lemma genPiOpAt_sum_local {I : Type*} [Fintype I] [DecidableEq I]
    {κ : I → Type*} [∀ r, DecidableEq (κ r)] {α : Type*} [Fintype α]
    (r : I) (f : α → Matrix (κ r) (κ r) ℂ) :
    genPiOpAt (κ := κ) r (∑ x, f x) = ∑ x, genPiOpAt (κ := κ) r (f x) := by
  ext x y; simp only [genPiOpAt, Matrix.of_apply, Matrix.sum_apply]; split_ifs <;> simp

private lemma starGraphIdxEquiv_symm_apply {N mE : ℕ} (src dst : Fin mE → Fin N)
    (a : ℕ) (bL bR : Fin mE → ℕ) (cw : CellNetIdx (Fin N) (StarGraphCell src dst a bL bR)) :
    (starGraphIdxEquiv src dst a bL bR).symm cw =
      (fun v => (cw.1 v, fun r i => cw.2 (.inl ⟨v, r, i⟩)),
       fun e => (fun j => cw.2 (.inr ⟨e, .inl j⟩), fun j => cw.2 (.inr ⟨e, .inr j⟩))) := rfl

private lemma matrix_one_congr_decEq {α : Type*} (d₁ d₂ : DecidableEq α) :
    @OfNat.ofNat (Matrix α α ℂ) 1 (@One.toOfNat1 _ (@Matrix.one α ℂ d₁ _ _)) =
    @OfNat.ofNat (Matrix α α ℂ) 1 (@One.toOfNat1 _ (@Matrix.one α ℂ d₂ _ _)) := by
  ext x y; by_cases h : x = y <;> simp [h]

open Classical in
/-- **Star-Graph-to-CellNet Equivalence**:
    `permEquivMat (starGraphIdxEquiv ...)` conjugates `graphNetHam` (with `starPiece` vertices)
    EXACTLY onto `cellNetHamOf (Fin N) (StarGraphCell ...) (starGraphBonds ... x)`, AND intertwines
    every center-spin tensor observable `piKronDep (fun v => X v ⊗ₖ 1) ⊗ₖ 1 ↔ genPiKron X ⊗ₖ 1`! -/
theorem starGraphNet_equiv_cellNetHamOf {N mE : ℕ} (src dst : Fin mE → Fin N)
    (a : ℕ) (ha : 1 ≤ a) (bL bR : Fin mE → ℕ) (hbL : ∀ e, 1 ≤ bL e) (hbR : ∀ e, 1 ≤ bR e)
    (x : Fin mE → Bool) :
    let W := permEquivMat (starGraphIdxEquiv src dst a bL bR)
    W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧
    W * graphNetHam (fun v => starPiece (Inc src dst v) a ha) bL bR hbL hbR x * Wᴴ =
      cellNetHamOf (Fin N) (StarGraphCell src dst a bL bR)
        (starGraphBonds src dst a ha bL bR hbL hbR x) ∧
    (∀ X : Fin N → Matrix (Fin 2) (Fin 2) ℂ,
      W * (piKronDep (κ := fun v => StarIdx (Inc src dst v) a) (fun v => X v ⊗ₖ 1) ⊗ₖ
        (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) * Wᴴ =
      genPiKron (κ := fun _ : Fin N => Fin 2) X ⊗ₖ
        (1 : Matrix (StarGraphCell src dst a bL bR → CellIdx) _ ℂ)) := by
  intro W
  have hW1 : W * Wᴴ = 1 := permEquivMat_mul_conjTranspose _
  have hW2 : Wᴴ * W = 1 := permEquivMat_conjTranspose_mul _
  -- Helper: conjugation of any single-cell operator at `c : StarGraphCell`
  have hcell_inl : ∀ (v : Fin N) (r : Inc src dst v) (i : Fin a) (M : Matrix CellIdx CellIdx ℂ),
      W * (piOpAt (κ := fun v => StarIdx (Inc src dst v) a) v
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
              genPiOpAt (κ := fun _ : Inc src dst v => ChainIdx a) r (cellOpAt a i M)) ⊗ₖ
          (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) * Wᴴ =
      (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) ⊗ₖ
        genPiOpAt (κ := fun _ : StarGraphCell src dst a bL bR => CellIdx) (.inl ⟨v, r, i⟩) M := by
    intro v r i M
    ext ⟨u, g⟩ ⟨u', g'⟩
    rw [permEquivMat_conj_apply, starGraphIdxEquiv_symm_apply, starGraphIdxEquiv_symm_apply]
    simp only [Matrix.kroneckerMap_apply, piOpAt, genPiOpAt, cellOpAt, Matrix.of_apply, Matrix.one_apply]
    have hiff :
        ((∀ v' : Fin N, v' ≠ v → (u v', fun r' i' => g (.inl ⟨v', r', i'⟩)) = (u' v', fun r' i' => g' (.inl ⟨v', r', i'⟩))) ∧
         u v = u' v ∧
         (∀ r' : Inc src dst v, r' ≠ r → (fun i' => g (.inl ⟨v, r', i'⟩)) = (fun i' => g' (.inl ⟨v, r', i'⟩))) ∧
         (∀ i' : Fin a, i' ≠ i → g (.inl ⟨v, r, i'⟩) = g' (.inl ⟨v, r, i'⟩)) ∧
         (fun e : Fin mE => (fun j => g (.inr ⟨e, .inl j⟩), fun j => g (.inr ⟨e, .inr j⟩))) =
         (fun e : Fin mE => (fun j => g' (.inr ⟨e, .inl j⟩), fun j => g' (.inr ⟨e, .inr j⟩)))) ↔
        (u = u' ∧ ∀ c : StarGraphCell src dst a bL bR, c ≠ .inl ⟨v, r, i⟩ → g c = g' c) := by
      constructor
      · rintro ⟨hv, huv, hr, hi, hbr⟩
        refine ⟨funext fun v' => if h : v' = v then h ▸ huv else congrArg Prod.fst (hv v' h), fun c hc => ?_⟩
        rcases c with ⟨v', r', i'⟩ | ⟨e, j | j⟩
        · by_cases hv' : v' = v
          · subst hv'
            by_cases hr' : r' = r
            · subst hr'
              exact hi i' fun h => hc (by subst h; rfl)
            · exact congrFun (hr r' hr') i'
          · exact congrFun (congrFun (congrArg Prod.snd (hv v' hv')) r') i'
        · exact congrFun (congrArg Prod.fst (congrFun hbr e)) j
        · exact congrFun (congrArg Prod.snd (congrFun hbr e)) j
      · rintro ⟨rfl, hg⟩
        refine ⟨fun v' hv' => Prod.ext rfl (funext fun r' => funext fun i' => hg (.inl ⟨v', r', i'⟩) (by simp [hv'])),
          rfl,
          fun r' hr' => funext fun i' => hg (.inl ⟨v, r', i'⟩) (by simp [hr']),
          fun i' hi' => hg (.inl ⟨v, r, i'⟩) (by simp [hi']),
          funext fun e => Prod.ext (funext fun j => hg (.inr ⟨e, .inl j⟩) (by simp))
            (funext fun j => hg (.inr ⟨e, .inr j⟩) (by simp))⟩
    by_cases hR : u = u' ∧ ∀ c : StarGraphCell src dst a bL bR, c ≠ .inl ⟨v, r, i⟩ → g c = g' c
    · rcases hiff.mpr hR with ⟨h1, h2, h3, h4, h5⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4, ite_eq_left h5,
        ite_eq_left hR.1, ite_eq_left hR.2]; ring
    · have hRHS : (if u = u' then (1 : ℂ) else 0) *
          (if ∀ r_1 : StarGraphCell src dst a bL bR, r_1 ≠ .inl ⟨v, r, i⟩ → g r_1 = g' r_1 then M (g (.inl ⟨v, r, i⟩)) (g' (.inl ⟨v, r, i⟩)) else 0) = 0 := by
        by_cases hu : u = u'
        · have hg : ¬ ∀ r_1 : StarGraphCell src dst a bL bR, r_1 ≠ .inl ⟨v, r, i⟩ → g r_1 = g' r_1 := fun hg => hR ⟨hu, hg⟩
          rw [ite_eq_left hu, ite_eq_right hg, mul_zero]
        · rw [ite_eq_right hu, zero_mul]
      rw [hRHS]
      split_ifs with h1 h2 h3 h4 h5
      · exact (hR (hiff.mp ⟨h1, h2, h3, h4, h5⟩)).elim
      all_goals ring
  have hcell_inrL : ∀ (e : Fin mE) (j : Fin (bL e)) (M : Matrix CellIdx CellIdx ℂ),
      W * ((1 : Matrix (∀ v : Fin N, StarIdx (Inc src dst v) a) _ ℂ) ⊗ₖ
            piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e
              (cellOpAt (bL e) j M ⊗ₖ (1 : Matrix (ChainIdx (bR e)) _ ℂ))) * Wᴴ =
      (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) ⊗ₖ
        genPiOpAt (κ := fun _ : StarGraphCell src dst a bL bR => CellIdx) (.inr ⟨e, .inl j⟩) M := by
    intro e j M
    ext ⟨u, g⟩ ⟨u', g'⟩
    rw [permEquivMat_conj_apply, starGraphIdxEquiv_symm_apply, starGraphIdxEquiv_symm_apply]
    simp only [Matrix.kroneckerMap_apply, piOpAt, genPiOpAt, cellOpAt, Matrix.of_apply, Matrix.one_apply]
    have hiff :
        ((fun v : Fin N => (u v, fun r i => g (.inl ⟨v, r, i⟩))) = (fun v : Fin N => (u' v, fun r i => g' (.inl ⟨v, r, i⟩))) ∧
         (∀ e' : Fin mE, e' ≠ e → (fun k => g (.inr ⟨e', .inl k⟩), fun k => g (.inr ⟨e', .inr k⟩)) =
           (fun k => g' (.inr ⟨e', .inl k⟩), fun k => g' (.inr ⟨e', .inr k⟩))) ∧
         (∀ j' : Fin (bL e), j' ≠ j → g (.inr ⟨e, .inl j'⟩) = g' (.inr ⟨e, .inl j'⟩)) ∧
         (fun k => g (.inr ⟨e, .inr k⟩)) = (fun k => g' (.inr ⟨e, .inr k⟩))) ↔
        (u = u' ∧ ∀ c : StarGraphCell src dst a bL bR, c ≠ .inr ⟨e, .inl j⟩ → g c = g' c) := by
      constructor
      · rintro ⟨hv, he, hj, hR⟩
        refine ⟨funext fun v => congrArg Prod.fst (congrFun hv v), fun c hc => ?_⟩
        rcases c with ⟨v, r, i⟩ | ⟨e', k | k⟩
        · exact congrFun (congrFun (congrArg Prod.snd (congrFun hv v)) r) i
        · by_cases he' : e' = e
          · subst he'; exact hj k fun h => hc (by subst h; rfl)
          · exact congrFun (congrArg Prod.fst (he e' he')) k
        · by_cases he' : e' = e
          · subst he'; exact congrFun hR k
          · exact congrFun (congrArg Prod.snd (he e' he')) k
      · rintro ⟨rfl, hg⟩
        refine ⟨funext fun v => Prod.ext rfl (funext fun r => funext fun i => hg (.inl ⟨v, r, i⟩) (by simp)),
          fun e' he' => Prod.ext (funext fun k => hg (.inr ⟨e', .inl k⟩) (by simp [he']))
            (funext fun k => hg (.inr ⟨e', .inr k⟩) (by simp [he'])),
          fun j' hj' => hg (.inr ⟨e, .inl j'⟩) (by simp [hj']),
          funext fun k => hg (.inr ⟨e, .inr k⟩) (by simp)⟩
    by_cases hR : u = u' ∧ ∀ c : StarGraphCell src dst a bL bR, c ≠ .inr ⟨e, .inl j⟩ → g c = g' c
    · rcases hiff.mpr hR with ⟨h1, h2, h3, h4⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4,
        ite_eq_left hR.1, ite_eq_left hR.2]; ring
    · have hRHS : (if u = u' then (1 : ℂ) else 0) *
          (if ∀ r_1 : StarGraphCell src dst a bL bR, r_1 ≠ .inr ⟨e, .inl j⟩ → g r_1 = g' r_1 then M (g (.inr ⟨e, .inl j⟩)) (g' (.inr ⟨e, .inl j⟩)) else 0) = 0 := by
        by_cases hu : u = u'
        · have hg : ¬ ∀ r_1 : StarGraphCell src dst a bL bR, r_1 ≠ .inr ⟨e, .inl j⟩ → g r_1 = g' r_1 := fun hg => hR ⟨hu, hg⟩
          rw [ite_eq_left hu, ite_eq_right hg, mul_zero]
        · rw [ite_eq_right hu, zero_mul]
      rw [hRHS]
      split_ifs with h1 h2 h3 h4
      · exact (hR (hiff.mp ⟨h1, h2, h3, h4⟩)).elim
      all_goals ring
  have hcell_inrR : ∀ (e : Fin mE) (j : Fin (bR e)) (M : Matrix CellIdx CellIdx ℂ),
      W * ((1 : Matrix (∀ v : Fin N, StarIdx (Inc src dst v) a) _ ℂ) ⊗ₖ
            piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e
              ((1 : Matrix (ChainIdx (bL e)) _ ℂ) ⊗ₖ cellOpAt (bR e) j M)) * Wᴴ =
      (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) ⊗ₖ
        genPiOpAt (κ := fun _ : StarGraphCell src dst a bL bR => CellIdx) (.inr ⟨e, .inr j⟩) M := by
    intro e j M
    ext ⟨u, g⟩ ⟨u', g'⟩
    rw [permEquivMat_conj_apply, starGraphIdxEquiv_symm_apply, starGraphIdxEquiv_symm_apply]
    simp only [Matrix.kroneckerMap_apply, piOpAt, genPiOpAt, cellOpAt, Matrix.of_apply, Matrix.one_apply]
    have hiff :
        ((fun v : Fin N => (u v, fun r i => g (.inl ⟨v, r, i⟩))) = (fun v : Fin N => (u' v, fun r i => g' (.inl ⟨v, r, i⟩))) ∧
         (∀ e' : Fin mE, e' ≠ e → (fun k => g (.inr ⟨e', .inl k⟩), fun k => g (.inr ⟨e', .inr k⟩)) =
           (fun k => g' (.inr ⟨e', .inl k⟩), fun k => g' (.inr ⟨e', .inr k⟩))) ∧
         (fun k => g (.inr ⟨e, .inl k⟩)) = (fun k => g' (.inr ⟨e, .inl k⟩)) ∧
         (∀ j' : Fin (bR e), j' ≠ j → g (.inr ⟨e, .inr j'⟩) = g' (.inr ⟨e, .inr j'⟩))) ↔
        (u = u' ∧ ∀ c : StarGraphCell src dst a bL bR, c ≠ .inr ⟨e, .inr j⟩ → g c = g' c) := by
      constructor
      · rintro ⟨hv, he, hL, hj⟩
        refine ⟨funext fun v => congrArg Prod.fst (congrFun hv v), fun c hc => ?_⟩
        rcases c with ⟨v, r, i⟩ | ⟨e', k | k⟩
        · exact congrFun (congrFun (congrArg Prod.snd (congrFun hv v)) r) i
        · by_cases he' : e' = e
          · subst he'; exact congrFun hL k
          · exact congrFun (congrArg Prod.fst (he e' he')) k
        · by_cases he' : e' = e
          · subst he'; exact hj k fun h => hc (by subst h; rfl)
          · exact congrFun (congrArg Prod.snd (he e' he')) k
      · rintro ⟨rfl, hg⟩
        refine ⟨funext fun v => Prod.ext rfl (funext fun r => funext fun i => hg (.inl ⟨v, r, i⟩) (by simp)),
          fun e' he' => Prod.ext (funext fun k => hg (.inr ⟨e', .inl k⟩) (by simp [he']))
            (funext fun k => hg (.inr ⟨e', .inr k⟩) (by simp [he'])),
          funext fun k => hg (.inr ⟨e, .inl k⟩) (by simp),
          fun j' hj' => hg (.inr ⟨e, .inr j'⟩) (by simp [hj'])⟩
    by_cases hR : u = u' ∧ ∀ c : StarGraphCell src dst a bL bR, c ≠ .inr ⟨e, .inr j⟩ → g c = g' c
    · rcases hiff.mpr hR with ⟨h1, h2, h3, h4⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4,
        ite_eq_left hR.1, ite_eq_left hR.2]; ring
    · have hRHS : (if u = u' then (1 : ℂ) else 0) *
          (if ∀ r_1 : StarGraphCell src dst a bL bR, r_1 ≠ .inr ⟨e, .inr j⟩ → g r_1 = g' r_1 then M (g (.inr ⟨e, .inr j⟩)) (g' (.inr ⟨e, .inr j⟩)) else 0) = 0 := by
        by_cases hu : u = u'
        · have hg : ¬ ∀ r_1 : StarGraphCell src dst a bL bR, r_1 ≠ .inr ⟨e, .inr j⟩ → g r_1 = g' r_1 := fun hg => hR ⟨hu, hg⟩
          rw [ite_eq_left hu, ite_eq_right hg, mul_zero]
        · rw [ite_eq_right hu, zero_mul]
      rw [hRHS]
      split_ifs with h1 h2 h3 h4
      · exact (hR (hiff.mp ⟨h1, h2, h3, h4⟩)).elim
      all_goals ring
  have hcenter_v : ∀ (v : Fin N) (M : Matrix (Fin 2) (Fin 2) ℂ),
      W * (piOpAt (κ := fun v => StarIdx (Inc src dst v) a) v
            (M ⊗ₖ (1 : Matrix (Inc src dst v → ChainIdx a) _ ℂ)) ⊗ₖ
          (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) * Wᴴ =
      genPiOpAt (κ := fun _ : Fin N => Fin 2) v M ⊗ₖ
        (1 : Matrix (StarGraphCell src dst a bL bR → CellIdx) _ ℂ) := by
    intro v M
    ext ⟨u, g⟩ ⟨u', g'⟩
    rw [permEquivMat_conj_apply, starGraphIdxEquiv_symm_apply, starGraphIdxEquiv_symm_apply]
    simp only [Matrix.kroneckerMap_apply, piOpAt, genPiOpAt, Matrix.of_apply, Matrix.one_apply]
    have hiff :
        ((∀ v' : Fin N, v' ≠ v → (u v', fun r i => g (.inl ⟨v', r, i⟩)) = (u' v', fun r i => g' (.inl ⟨v', r, i⟩))) ∧
         (fun r i => g (.inl ⟨v, r, i⟩)) = (fun r i => g' (.inl ⟨v, r, i⟩)) ∧
         (fun e : Fin mE => (fun j => g (.inr ⟨e, .inl j⟩), fun j => g (.inr ⟨e, .inr j⟩))) =
         (fun e : Fin mE => (fun j => g' (.inr ⟨e, .inl j⟩), fun j => g' (.inr ⟨e, .inr j⟩)))) ↔
        ((∀ v' : Fin N, v' ≠ v → u v' = u' v') ∧ g = g') := by
      constructor
      · rintro ⟨hv, hvg, hbr⟩
        refine ⟨fun v' hv' => congrArg Prod.fst (hv v' hv'), funext fun c => ?_⟩
        rcases c with ⟨v', r', i'⟩ | ⟨e, j | j⟩
        · by_cases hv' : v' = v
          · subst hv'; exact congrFun (congrFun hvg r') i'
          · exact congrFun (congrFun (congrArg Prod.snd (hv v' hv')) r') i'
        · exact congrFun (congrArg Prod.fst (congrFun hbr e)) j
        · exact congrFun (congrArg Prod.snd (congrFun hbr e)) j
      · rintro ⟨hu, rfl⟩
        exact ⟨fun v' hv' => Prod.ext (hu v' hv') rfl, rfl, rfl⟩
    by_cases hR : (∀ v' : Fin N, v' ≠ v → u v' = u' v') ∧ g = g'
    · rcases hiff.mpr hR with ⟨h1, h2, h3⟩
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left hR.1, ite_eq_left hR.2]; ring
    · trans (0 : ℂ)
      · split_ifs with h1 h2 h3
        · exact (hR (hiff.mp ⟨h1, h2, h3⟩)).elim
        all_goals ring
      · symm; split_ifs with hu hg
        · exact (hR ⟨hu, hg⟩).elim
        all_goals ring
  have hk1 : ∀ A B : Matrix (∀ v : Fin N, StarIdx (Inc src dst v) a)
      (∀ v : Fin N, StarIdx (Inc src dst v) a) ℂ,
      (A * B) ⊗ₖ (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) =
      (A ⊗ₖ (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) *
      (B ⊗ₖ (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) :=
    fun A B => by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hk2 : ∀ (I : Matrix (∀ v : Fin N, StarIdx (Inc src dst v) a)
      (∀ v : Fin N, StarIdx (Inc src dst v) a) ℂ), I * I = I →
      ∀ (A B : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ),
      I ⊗ₖ (A * B) = (I ⊗ₖ A) * (I ⊗ₖ B) :=
    fun I hI A B => by rw [← Matrix.mul_kronecker_mul, hI]
  have hconj_mul : ∀ A B : Matrix (GraphNetIdx (fun v => StarIdx (Inc src dst v) a) bL bR) _ ℂ,
      W * (A * B) * Wᴴ = (W * A * Wᴴ) * (W * B * Wᴴ) := fun A B => by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hW2, Matrix.one_mul]
  have hpi_add : ∀ (v : Fin N) (A B : Matrix (StarIdx (Inc src dst v) a) _ ℂ),
      piOpAt (κ := fun v => StarIdx (Inc src dst v) a) v (A + B) =
      piOpAt (κ := fun v => StarIdx (Inc src dst v) a) v A +
      piOpAt (κ := fun v => StarIdx (Inc src dst v) a) v B := fun v A B => by
    ext x y; simp only [piOpAt, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  have hpi_mul_v : ∀ (v : Fin N) (A B : Matrix (StarIdx (Inc src dst v) a) _ ℂ),
      piOpAt (κ := fun v => StarIdx (Inc src dst v) a) v (A * B) =
      piOpAt (κ := fun v => StarIdx (Inc src dst v) a) v A *
      piOpAt (κ := fun v => StarIdx (Inc src dst v) a) v B := fun v A B => by
    rw [piOpAt_eq_piKronDep, piOpAt_eq_piKronDep, piOpAt_eq_piKronDep, piKronDep_mul]
    congr 1; funext v'; by_cases h : v' = v
    · subst h; simp
    · simp [h]
  have hgen_add_r : ∀ (v : Fin N) (r : Inc src dst v) (A B : Matrix (ChainIdx a) (ChainIdx a) ℂ),
      genPiOpAt (κ := fun _ : Inc src dst v => ChainIdx a) r (A + B) =
      genPiOpAt (κ := fun _ : Inc src dst v => ChainIdx a) r A +
      genPiOpAt (κ := fun _ : Inc src dst v => ChainIdx a) r B := fun v r A B => by
    ext x y; simp only [genPiOpAt, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  have hgen_mul_r : ∀ (v : Fin N) (r : Inc src dst v) (A B : Matrix (ChainIdx a) (ChainIdx a) ℂ),
      genPiOpAt (κ := fun _ : Inc src dst v => ChainIdx a) r (A * B) =
      genPiOpAt (κ := fun _ : Inc src dst v => ChainIdx a) r A *
      genPiOpAt (κ := fun _ : Inc src dst v => ChainIdx a) r B := fun v r A B =>
    (genPiOpAt_mul_same_local (κ := fun _ : Inc src dst v => ChainIdx a) r A B).symm
  have hpi_add_e : ∀ (e : Fin mE) (A B : Matrix (ChainIdx (bL e) × ChainIdx (bR e)) _ ℂ),
      piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e (A + B) =
      piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e A +
      piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e B := fun e A B => by
    ext x y; simp only [piOpAt, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  have hpi_mul_e : ∀ (e : Fin mE) (A B : Matrix (ChainIdx (bL e) × ChainIdx (bR e)) _ ℂ),
      piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e (A * B) =
      piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e A *
      piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e B := fun e A B => by
    rw [piOpAt_eq_piKronDep, piOpAt_eq_piKronDep, piOpAt_eq_piKronDep, piKronDep_mul]
    congr 1; funext e'; by_cases h : e' = e
    · subst h; simp
    · simp [h]
  have hI_eq : @OfNat.ofNat (Matrix ((v : Fin N) → StarIdx (Inc src dst v) a)
      ((v : Fin N) → StarIdx (Inc src dst v) a) ℂ) 1
      (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _)) =
      (1 : Matrix ((v : Fin N) → StarIdx (Inc src dst v) a)
        ((v : Fin N) → StarIdx (Inc src dst v) a) ℂ) :=
    matrix_one_congr_decEq _ _
  refine ⟨hW1, hW2, ?_, ?_⟩
  · -- Part 3: exact Hamiltonian conjugation
    -- First decompose `W * graphCellHam * Wᴴ` into `cellHam` sum + star internal bonds!
    have hCell :
        W * graphCellHam (fun v => starPiece (Inc src dst v) a ha) bL bR * Wᴴ =
        ((1 : Matrix (Fin N → Fin 2) _ ℂ) ⊗ₖ
          genPiSum (κ := fun _ : StarGraphCell src dst a bL bR => CellIdx) (fun _ => cellHam)) +
        (((List.finRange N).flatMap fun v =>
          (List.finRange (Fintype.card (Inc src dst v))).flatMap fun k =>
            let r := gpOrd (Inc src dst v) k
            [(.center v, .cellLeft (.inl ⟨v, r, ⟨0, ha⟩⟩))] ++
            ((List.finRange (a - 1)).map fun j =>
              (.cellRight (.inl ⟨v, r, ⟨j.val, by omega⟩⟩),
               .cellLeft (.inl ⟨v, r, ⟨j.val + 1, by omega⟩⟩)))).map
          fun b => netBondOp b.1 b.2).sum := by
      have hgc : graphCellHam (fun v => starPiece (Inc src dst v) a ha) bL bR =
          (piSumDep (κ := fun v => StarIdx (Inc src dst v) a)
            (fun v => (starPiece (Inc src dst v) a ha).H) ⊗ₖ
            (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) +
          ((1 : Matrix ((v : Fin N) → StarIdx (Inc src dst v) a)
            ((v : Fin N) → StarIdx (Inc src dst v) a) ℂ) ⊗ₖ
            piSumDep (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e))
              (fun e => kronSum (cellSumHam (bL e)) (cellSumHam (bR e)))) := by
        ext ⟨u, w⟩ ⟨u', w'⟩
        simp only [graphCellHam, kronSum, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
        by_cases hu : u = u' <;> by_cases hw : w = w' <;> simp [hu, hw]
      rw [hgc]
      unfold piSumDep
      rw [Matrix.mul_add, Matrix.add_mul, sum_kronecker_local, kronecker_sum_local,
        Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
      -- Expand star terms
      have hstar_v : ∀ v : Fin N,
          W * (piOpAt (κ := fun v => StarIdx (Inc src dst v) a) v (starPiece (Inc src dst v) a ha).H ⊗ₖ
            (1 : Matrix (BridgeIdx bL bR) _ ℂ)) * Wᴴ =
          (∑ r : Inc src dst v, ∑ i : Fin a,
            (1 : Matrix (Fin N → Fin 2) _ ℂ) ⊗ₖ
              genPiOpAt (κ := fun _ : StarGraphCell src dst a bL bR => CellIdx) (.inl ⟨v, r, i⟩) cellHam) +
          (∑ r : Inc src dst v,
            (netBondOp (.center v) (.cellLeft (.inl ⟨v, r, ⟨0, ha⟩⟩)) +
             ∑ j : Fin (a - 1), netBondOp (.cellRight (.inl ⟨v, r, ⟨j.val, by omega⟩⟩))
               (.cellLeft (.inl ⟨v, r, ⟨j.val + 1, by omega⟩⟩)))) := fun v => by
        change W * (piOpAt (κ := fun v => StarIdx (Inc src dst v) a) v (starHam (Inc src dst v) a ha) ⊗ₖ 1) * Wᴴ = _
        unfold starHam genPiSum
        rw [hpi_add, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul,
          kronecker_sum_local, piOpAt_sum_local, sum_kronecker_local, Matrix.mul_sum, Matrix.sum_mul,
          piOpAt_sum_local, sum_kronecker_local, Matrix.mul_sum, Matrix.sum_mul]
        have hopen_r : ∀ r : Inc src dst v,
            W * (piOpAt (κ := fun v => StarIdx (Inc src dst v) a) v
                  ((1 : Matrix (Fin 2) _ ℂ) ⊗ₖ genPiOpAt (κ := fun _ : Inc src dst v => ChainIdx a) r (openChainHam a)) ⊗ₖ 1) * Wᴴ =
            (∑ i : Fin a, (1 : Matrix (Fin N → Fin 2) _ ℂ) ⊗ₖ
              genPiOpAt (κ := fun _ : StarGraphCell src dst a bL bR => CellIdx) (.inl ⟨v, r, i⟩) cellHam) +
            (∑ j : Fin (a - 1), netBondOp (.cellRight (.inl ⟨v, r, ⟨j.val, by omega⟩⟩))
              (.cellLeft (.inl ⟨v, r, ⟨j.val + 1, by omega⟩⟩))) := fun r => by
          unfold openChainHam
          rw [hgen_add_r, Matrix.kronecker_add, hpi_add, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]
          congr 1
          · rw [genPiOpAt_sum_local, kronecker_sum_local, piOpAt_sum_local, sum_kronecker_local, Matrix.mul_sum, Matrix.sum_mul]
            exact Finset.sum_congr rfl fun i _ => hcell_inl v r i cellHam
          · rw [genPiOpAt_sum_local, kronecker_sum_local, piOpAt_sum_local, sum_kronecker_local, Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold chainConnector netBondOp
            rw [genPiOpAt_sum_local, kronecker_sum_local, piOpAt_sum_local, sum_kronecker_local, Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [hgen_mul_r, show (1 : Matrix (Fin 2) _ ℂ) ⊗ₖ _ =
                ((1 : Matrix (Fin 2) _ ℂ) ⊗ₖ genPiOpAt (κ := fun _ : Inc src dst v => ChainIdx a) r
                  (cellOpAt a ⟨j.val, by omega⟩ (rightTipOp β))) *
                ((1 : Matrix (Fin 2) _ ℂ) ⊗ₖ genPiOpAt (κ := fun _ : Inc src dst v => ChainIdx a) r
                  (cellOpAt a ⟨j.val + 1, by omega⟩ (leftTipOp β))) by
              rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
              hpi_mul_v, hk1, hconj_mul, hcell_inl, hcell_inl]
            rfl
        have hcent_r : ∀ r : Inc src dst v,
            W * (piOpAt (κ := fun v => StarIdx (Inc src dst v) a) v
                  (∑ β : Fin 3, spinHalfComp β ⊗ₖ
                    genPiOpAt (κ := fun _ : Inc src dst v => ChainIdx a) r (cellOpAt a ⟨0, ha⟩ (leftTipOp β))) ⊗ₖ 1) * Wᴴ =
            netBondOp (.center v) (.cellLeft (.inl ⟨v, r, ⟨0, ha⟩⟩)) := fun r => by
          rw [piOpAt_sum_local, sum_kronecker_local, Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun β _ => ?_
          have hfac : spinHalfComp β ⊗ₖ genPiOpAt (κ := fun _ : Inc src dst v => ChainIdx a) r (cellOpAt a ⟨0, ha⟩ (leftTipOp β)) =
              (spinHalfComp β ⊗ₖ (1 : Matrix (Inc src dst v → ChainIdx a) _ ℂ)) *
              ((1 : Matrix (Fin 2) _ ℂ) ⊗ₖ genPiOpAt (κ := fun _ : Inc src dst v => ChainIdx a) r (cellOpAt a ⟨0, ha⟩ (leftTipOp β))) := by
            rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
          rw [hfac, hpi_mul_v, hk1, hconj_mul, hcenter_v, hcell_inl]
          rfl
        simp_rw [hopen_r, hcent_r, Finset.sum_add_distrib]
        abel
      have hbr_e : ∀ e : Fin mE,
          W * ((1 : Matrix (∀ v : Fin N, StarIdx (Inc src dst v) a) _ ℂ) ⊗ₖ
            piOpAt (κ := fun e' => ChainIdx (bL e') × ChainIdx (bR e')) e
              (kronSum (cellSumHam (bL e)) (cellSumHam (bR e)))) * Wᴴ =
          (∑ j : Fin (bL e), (1 : Matrix (Fin N → Fin 2) _ ℂ) ⊗ₖ
            genPiOpAt (κ := fun _ : StarGraphCell src dst a bL bR => CellIdx) (.inr ⟨e, .inl j⟩) cellHam) +
          (∑ j : Fin (bR e), (1 : Matrix (Fin N → Fin 2) _ ℂ) ⊗ₖ
            genPiOpAt (κ := fun _ : StarGraphCell src dst a bL bR => CellIdx) (.inr ⟨e, .inr j⟩) cellHam) := fun e => by
        unfold kronSum cellSumHam
        rw [hpi_add_e, Matrix.kronecker_add, Matrix.mul_add, Matrix.add_mul,
          sum_kronecker_local, kronecker_sum_local, piOpAt_sum_local, piOpAt_sum_local,
          kronecker_sum_local, kronecker_sum_local, Matrix.mul_sum, Matrix.sum_mul,
          Matrix.mul_sum, Matrix.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => hcell_inrL e j cellHam
        · exact Finset.sum_congr rfl fun j _ => hcell_inrR e j cellHam
      rw [Finset.sum_congr rfl (fun v _ => hstar_v v), Finset.sum_congr rfl (fun e _ => hbr_e e),
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hcell_tot :
          ((1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) ⊗ₖ
            genPiSum (κ := fun _ : StarGraphCell src dst a bL bR => CellIdx) (fun _ => cellHam)) =
          (∑ v : Fin N, ∑ r : Inc src dst v, ∑ i : Fin a,
            (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) ⊗ₖ
              genPiOpAt (κ := fun _ : StarGraphCell src dst a bL bR => CellIdx) (.inl ⟨v, r, i⟩) cellHam) +
          ((∑ e : Fin mE, ∑ j : Fin (bL e),
            (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) ⊗ₖ
              genPiOpAt (κ := fun _ : StarGraphCell src dst a bL bR => CellIdx) (.inr ⟨e, .inl j⟩) cellHam) +
           (∑ e : Fin mE, ∑ j : Fin (bR e),
            (1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) ⊗ₖ
              genPiOpAt (κ := fun _ : StarGraphCell src dst a bL bR => CellIdx) (.inr ⟨e, .inr j⟩) cellHam)) := by
        unfold genPiSum
        rw [kronecker_sum_local, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
        congr 1
        · refine Finset.sum_congr rfl fun v _ => Fintype.sum_prod_type _
        · simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
      have hstar_bonds_eq :
          ((((List.finRange N).flatMap fun v =>
            (List.finRange (Fintype.card (Inc src dst v))).flatMap fun k =>
              let r := gpOrd (Inc src dst v) k
              [(NetPort.center v, NetPort.cellLeft (Sum.inl ⟨v, r, ⟨0, ha⟩⟩))] ++
              ((List.finRange (a - 1)).map fun j =>
                (NetPort.cellRight (Sum.inl ⟨v, r, ⟨j.val, by omega⟩⟩),
                 NetPort.cellLeft (Sum.inl ⟨v, r, ⟨j.val + 1, by omega⟩⟩)))) :
            List (NetPort (Fin N) (StarGraphCell src dst a bL bR) ×
                  NetPort (Fin N) (StarGraphCell src dst a bL bR))).map
            fun b => netBondOp b.1 b.2).sum =
          ∑ v : Fin N, ∑ r : Inc src dst v,
            (netBondOp (NetPort.center v)
              (NetPort.cellLeft (C := StarGraphCell src dst a bL bR) (Sum.inl ⟨v, r, ⟨0, ha⟩⟩)) +
             ∑ j : Fin (a - 1),
              netBondOp (NetPort.cellRight (C := StarGraphCell src dst a bL bR) (Sum.inl ⟨v, r, ⟨j.val, by omega⟩⟩))
                (NetPort.cellLeft (C := StarGraphCell src dst a bL bR) (Sum.inl ⟨v, r, ⟨j.val + 1, by omega⟩⟩))) := by
        rw [List.map_flatMap, list_flatMap_sum_local, list_finRange_map_sum_local]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [List.map_flatMap, list_flatMap_sum_local, list_finRange_map_sum_local,
          ← (gpOrd (Inc src dst v)).sum_comp]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, List.map_map, Function.comp_def, list_finRange_map_sum_local]
      rw [hcell_tot, hstar_bonds_eq]; abel
    -- Second: match `W * (graphBondList ...).sum * Wᴴ` to the remaining two bond sections of `starGraphBonds`!
    have hJunc : ∀ (v : Fin N) (r : Inc src dst v),
        W * graphJuncBond (fun v => starPiece (Inc src dst v) a ha) bL bR hbL hbR v r * Wᴴ =
        netBondOp (.cellRight (.inl ⟨v, r, ⟨a - 1, by omega⟩⟩))
          (match r.1.2 with
           | false => .cellLeft (.inr ⟨r.1.1, .inl ⟨0, hbL r.1.1⟩⟩)
           | true => .cellRight (.inr ⟨r.1.1, .inr ⟨bR r.1.1 - 1, by have := hbR r.1.1; omega⟩⟩)) := fun v r => by
      unfold graphJuncBond netBondOp
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      have hfac : piOpAt (κ := fun v => StarIdx (Inc src dst v) a) v ((starPiece (Inc src dst v) a ha).tip r β) ⊗ₖ
            piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r.1.1
              (bridgeHalfTipOp bL bR hbL hbR r.1.1 r.1.2 β) =
          (piOpAt (κ := fun v => StarIdx (Inc src dst v) a) v (starTip (Inc src dst v) a ha r β) ⊗ₖ 1) *
          ((1 : Matrix (∀ v : Fin N, StarIdx (Inc src dst v) a) _ ℂ) ⊗ₖ
            piOpAt (κ := fun e => ChainIdx (bL e) × ChainIdx (bR e)) r.1.1
              (bridgeHalfTipOp bL bR hbL hbR r.1.1 r.1.2 β)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]; rfl
      rw [hfac, hconj_mul]
      unfold starTip
      rw [hcell_inl]
      cases hb : r.1.2
      · simp only [bridgeHalfTipOp]
        rw [hcell_inrL]; rfl
      · simp only [bridgeHalfTipOp]
        rw [hcell_inrR]; rfl
    have hLbr : ∀ (e : Fin mE) (j : Fin (bL e - 1)),
        W * graphLeftBridgeBond (ι := fun v => StarIdx (Inc src dst v) a) bL bR e j * Wᴴ =
        netBondOp (.cellRight (.inr ⟨e, .inl ⟨j.val, by omega⟩⟩))
          (.cellLeft (.inr ⟨e, .inl ⟨j.val + 1, by omega⟩⟩)) := fun e j => by
      unfold graphLeftBridgeBond chainConnector netBondOp
      rw [hI_eq, sum_kronecker_local, piOpAt_sum_local, kronecker_sum_local, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      have h1 : ∀ (I : Matrix (ChainIdx (bR e)) (ChainIdx (bR e)) ℂ),
          I = (1 : Matrix (ChainIdx (bR e)) (ChainIdx (bR e)) ℂ) →
          (cellOpAt (bL e) ⟨j.val, by omega⟩ (rightTipOp β) *
           cellOpAt (bL e) ⟨j.val + 1, by omega⟩ (leftTipOp β)) ⊗ₖ I =
          (cellOpAt (bL e) ⟨j.val, by omega⟩ (rightTipOp β) ⊗ₖ (1 : Matrix (ChainIdx (bR e)) _ ℂ)) *
          (cellOpAt (bL e) ⟨j.val + 1, by omega⟩ (leftTipOp β) ⊗ₖ (1 : Matrix (ChainIdx (bR e)) _ ℂ)) :=
        fun I hI => by rw [hI, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [h1 _ (matrix_one_congr_decEq _ _), hpi_mul_e, hk2 _ (Matrix.mul_one _), hconj_mul,
        hcell_inrL, hcell_inrL]; rfl
    have hRbr : ∀ (e : Fin mE) (j : Fin (bR e - 1)),
        W * graphRightBridgeBond (ι := fun v => StarIdx (Inc src dst v) a) bL bR e j * Wᴴ =
        netBondOp (.cellRight (.inr ⟨e, .inr ⟨j.val, by omega⟩⟩))
          (.cellLeft (.inr ⟨e, .inr ⟨j.val + 1, by omega⟩⟩)) := fun e j => by
      unfold graphRightBridgeBond chainConnector netBondOp
      rw [hI_eq, kronecker_sum_local, piOpAt_sum_local, kronecker_sum_local, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      have h1 : ∀ (I : Matrix (ChainIdx (bL e)) (ChainIdx (bL e)) ℂ),
          I = (1 : Matrix (ChainIdx (bL e)) (ChainIdx (bL e)) ℂ) →
          I ⊗ₖ (cellOpAt (bR e) ⟨j.val, by omega⟩ (rightTipOp β) *
                cellOpAt (bR e) ⟨j.val + 1, by omega⟩ (leftTipOp β)) =
          ((1 : Matrix (ChainIdx (bL e)) _ ℂ) ⊗ₖ cellOpAt (bR e) ⟨j.val, by omega⟩ (rightTipOp β)) *
          ((1 : Matrix (ChainIdx (bL e)) _ ℂ) ⊗ₖ cellOpAt (bR e) ⟨j.val + 1, by omega⟩ (leftTipOp β)) :=
        fun I hI => by rw [hI, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [h1 _ (matrix_one_congr_decEq _ _), hpi_mul_e, hk2 _ (Matrix.mul_one _), hconj_mul,
        hcell_inrR, hcell_inrR]; rfl
    have hMbr : ∀ e : Fin mE,
        W * graphMidBridgeBond (ι := fun v => StarIdx (Inc src dst v) a) bL bR hbL hbR e * Wᴴ =
        netBondOp (.cellRight (.inr ⟨e, .inl ⟨bL e - 1, by have := hbL e; omega⟩⟩))
          (.cellLeft (.inr ⟨e, .inr ⟨0, hbR e⟩⟩)) := fun e => by
      unfold graphMidBridgeBond netBondOp
      rw [hI_eq, piOpAt_sum_local, kronecker_sum_local, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      have h1 : cellOpAt (bL e) ⟨bL e - 1, by have := hbL e; omega⟩ (rightTipOp β) ⊗ₖ
          cellOpAt (bR e) ⟨0, hbR e⟩ (leftTipOp β) =
          (cellOpAt (bL e) ⟨bL e - 1, by have := hbL e; omega⟩ (rightTipOp β) ⊗ₖ
            (1 : Matrix (ChainIdx (bR e)) _ ℂ)) *
          ((1 : Matrix (ChainIdx (bL e)) _ ℂ) ⊗ₖ cellOpAt (bR e) ⟨0, hbR e⟩ (leftTipOp β)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      rw [h1, hpi_mul_e, hk2 _ (Matrix.mul_one _), hconj_mul, hcell_inrL, hcell_inrR]; rfl
    have hconj_list : ∀ l : List (Matrix (GraphNetIdx (fun v => StarIdx (Inc src dst v) a) bL bR) _ ℂ),
        W * l.sum * Wᴴ = (l.map fun B => W * B * Wᴴ).sum := by
      intro l; induction l with
      | nil => simp
      | cons B tl ih => simp [List.sum_cons, Matrix.mul_add, Matrix.add_mul, ih]
    unfold graphNetHam cellNetHamOf starGraphBonds
    rw [Matrix.mul_add, Matrix.add_mul, hCell, hconj_list, List.map_append, List.map_append,
      List.sum_append, List.sum_append, add_assoc, add_assoc]
    congr 1; congr 1
    unfold graphBondList
    rw [List.map_append, List.sum_append]
    congr 1
    · rw [List.map_flatMap, List.map_flatMap]
      congr 1; congr 1; funext v
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun k _ => hJunc v (gpOrd (Inc src dst v) k)
    · rw [List.map_flatMap, List.map_flatMap]
      congr 1; congr 1; funext e
      simp only [List.map_append, List.map_map]
      congr 1
      · congr 1
        · exact List.map_congr_left fun j _ => hLbr e j
        · cases x e <;> simp [hMbr e]
      · exact List.map_congr_left fun j _ => hRbr e j
  · -- Part 4: center-spin observable conjugation
    intro X
    ext ⟨u, g⟩ ⟨u', g'⟩
    rw [permEquivMat_conj_apply, starGraphIdxEquiv_symm_apply, starGraphIdxEquiv_symm_apply]
    simp only [Matrix.kroneckerMap_apply, piKronDep, genPiKron, Matrix.of_apply, Matrix.one_apply]
    have hprod :
        (∏ v : Fin N, X v (u v) (u' v) *
          if (fun r i => g (.inl ⟨v, r, i⟩)) = (fun r i => g' (.inl ⟨v, r, i⟩)) then (1 : ℂ) else 0) =
        (∏ v : Fin N, X v (u v) (u' v)) *
          (if ∀ v : Fin N, (fun r i => g (.inl ⟨v, r, i⟩)) = (fun r i => g' (.inl ⟨v, r, i⟩)) then (1 : ℂ) else 0) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      by_cases h : ∀ v : Fin N, (fun r i => g (.inl ⟨v, r, i⟩)) = (fun r i => g' (.inl ⟨v, r, i⟩))
      · rw [ite_eq_left h]; exact Finset.prod_eq_one fun v _ => ite_eq_left (h v)
      · rw [ite_eq_right h]; push Not at h; obtain ⟨v, hv⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)
    rw [hprod, mul_assoc]
    congr 1
    have hiff :
        ((∀ v : Fin N, (fun r i => g (.inl ⟨v, r, i⟩)) = (fun r i => g' (.inl ⟨v, r, i⟩))) ∧
         (fun e : Fin mE => (fun j => g (.inr ⟨e, .inl j⟩), fun j => g (.inr ⟨e, .inr j⟩))) =
         (fun e : Fin mE => (fun j => g' (.inr ⟨e, .inl j⟩), fun j => g' (.inr ⟨e, .inr j⟩)))) ↔ g = g' := by
      constructor
      · rintro ⟨hv, hbr⟩; funext c
        rcases c with ⟨v, r, i⟩ | ⟨e, j | j⟩
        · exact congrFun (congrFun (hv v) r) i
        · exact congrFun (congrArg Prod.fst (congrFun hbr e)) j
        · exact congrFun (congrArg Prod.snd (congrFun hbr e)) j
      · rintro rfl; exact ⟨fun _ => rfl, rfl⟩
    by_cases hg : g = g'
    · subst hg; simp
    · rw [ite_eq_right hg]
      split_ifs with h1 h2
      · exact (hg (hiff.mp ⟨h1, h2⟩)).elim
      · simp
      · simp
      · simp

end StarGraphEquiv

/-! ### Part 3D: Exact Unitary Bridge to `subsetSegs`, Disjoint Splitting, `pairSegs`, and `DWNetwork` -/

section SubsetGraphBridge

/-- Unitary conjugation commutes with `hermFunGen` (and hence `hermExp`) across arbitrary index types `α, β`. -/
lemma hermFunGen_conj_unitary {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {H₁ : Matrix α α ℂ} {H₂ : Matrix β β ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (U : Matrix β α ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (hconj : U * H₁ * Uᴴ = H₂)
    (f : ℝ → ℝ) :
    U * hermFunGen hH₁ f * Uᴴ = hermFunGen hH₂ f := by
  set U₁ : Matrix α α ℂ := (hH₁.eigenvectorUnitary : Matrix α α ℂ)
  set U₂ : Matrix β β ℂ := (hH₂.eigenvectorUnitary : Matrix β β ℂ)
  have hU₁1 : U₁ * U₁ᴴ = 1 := Unitary.coe_mul_star_self hH₁.eigenvectorUnitary
  have hU₁2 : U₁ᴴ * U₁ = 1 := Unitary.coe_star_mul_self hH₁.eigenvectorUnitary
  have hU₂1 : U₂ * U₂ᴴ = 1 := Unitary.coe_mul_star_self hH₂.eigenvectorUnitary
  have hU₂2 : U₂ᴴ * U₂ = 1 := Unitary.coe_star_mul_self hH₂.eigenvectorUnitary
  -- Show `H₂ * U * U₁ = U * U₁ * diag(λ₁)`, hence `(U₂ᴴ * U * U₁) j k = 0` whenever `λ₂ j ≠ λ₁ k`!
  have hcomm : Matrix.diagonal (fun j => ((hH₂.eigenvalues j : ℝ) : ℂ)) * (U₂ᴴ * U * U₁) =
      (U₂ᴴ * U * U₁) * Matrix.diagonal (fun k => ((hH₁.eigenvalues k : ℝ) : ℂ)) := by
    have h1 : H₂ * (U * U₁) = (U * U₁) * Matrix.diagonal (fun k => ((hH₁.eigenvalues k : ℝ) : ℂ)) := by
      conv_lhs => rw [← hconj, herm_spectral_decomp hH₁]
      change U * (U₁ * Matrix.diagonal (fun k => ((hH₁.eigenvalues k : ℝ) : ℂ)) * U₁ᴴ) * Uᴴ * (U * U₁) = _
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, hU₁2, Matrix.mul_one]
    have h2 := congrArg (U₂ᴴ * ·) h1
    conv_lhs at h2 => rw [herm_spectral_decomp hH₂]
    change U₂ᴴ * (U₂ * Matrix.diagonal (fun j => ((hH₂.eigenvalues j : ℝ) : ℂ)) * U₂ᴴ * (U * U₁)) =
      U₂ᴴ * (U * U₁ * Matrix.diagonal (fun k => ((hH₁.eigenvalues k : ℝ) : ℂ))) at h2
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U₂ᴴ U₂, hU₂2, Matrix.one_mul] at h2
    simpa only [Matrix.mul_assoc] using h2
  have hcomm_f : Matrix.diagonal (fun j => ((f (hH₂.eigenvalues j) : ℝ) : ℂ)) * (U₂ᴴ * U * U₁) =
      (U₂ᴴ * U * U₁) * Matrix.diagonal (fun k => ((f (hH₁.eigenvalues k) : ℝ) : ℂ)) := by
    ext j k
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hij := congrFun (congrFun hcomm j) k
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    by_cases heq : hH₂.eigenvalues j = hH₁.eigenvalues k
    · rw [heq, mul_comm]
    · have hne : ((hH₂.eigenvalues j : ℝ) : ℂ) - ((hH₁.eigenvalues k : ℝ) : ℂ) ≠ 0 := by
        intro h; exact heq (Complex.ofReal_inj.mp (sub_eq_zero.mp h))
      have hzero : (U₂ᴴ * U * U₁) j k = 0 := by
        have hfac : (((hH₂.eigenvalues j : ℝ) : ℂ) - ((hH₁.eigenvalues k : ℝ) : ℂ)) * (U₂ᴴ * U * U₁) j k = 0 := by
          linear_combination hij
        exact (mul_eq_zero.mp hfac).resolve_left hne
      rw [hzero, mul_zero, zero_mul]
  -- Multiply on left by `U₂` and on right by `U₁ᴴ * Uᴴ`!
  have hfinal := congrArg (fun M => U₂ * M * U₁ᴴ * Uᴴ) hcomm_f
  unfold hermFunGen
  change U * (U₁ * Matrix.diagonal (fun k => ((f (hH₁.eigenvalues k) : ℝ) : ℂ)) * U₁ᴴ) * Uᴴ =
    U₂ * Matrix.diagonal (fun j => ((f (hH₂.eigenvalues j) : ℝ) : ℂ)) * U₂ᴴ
  have hL : U₂ * (Matrix.diagonal (fun j => ((f (hH₂.eigenvalues j) : ℝ) : ℂ)) * (U₂ᴴ * U * U₁)) * U₁ᴴ * Uᴴ =
      U₂ * Matrix.diagonal (fun j => ((f (hH₂.eigenvalues j) : ℝ) : ℂ)) * U₂ᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₁ U₁ᴴ, hU₁1, Matrix.one_mul, hU1, Matrix.mul_one]
  have hR : U₂ * ((U₂ᴴ * U * U₁) * Matrix.diagonal (fun k => ((f (hH₁.eigenvalues k) : ℝ) : ℂ))) * U₁ᴴ * Uᴴ =
      U * (U₁ * Matrix.diagonal (fun k => ((f (hH₁.eigenvalues k) : ℝ) : ℂ)) * U₁ᴴ) * Uᴴ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U₂ U₂ᴴ, hU₂1, Matrix.one_mul]
  rw [hL, hR] at hfinal
  exact hfinal.symm

/-- Unitary conjugation commutes with `hermExp` across arbitrary index types `α, β`. -/
lemma hermExp_conj_unitary {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {H₁ : Matrix α α ℂ} {H₂ : Matrix β β ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (U : Matrix β α ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (hconj : U * H₁ * Uᴴ = H₂) (t : ℝ) :
    U * hermExp hH₁ t * Uᴴ = hermExp hH₂ t :=
  hermFunGen_conj_unitary hH₁ hH₂ U hU1 hU2 hconj (fun x => Real.exp (-t * x))

private lemma hermExp_congr_decEq {α : Type*} [Fintype α] (d₁ d₂ : DecidableEq α)
    {H : Matrix α α ℂ} (hH : H.IsHermitian) (t : ℝ) :
    @hermExp α _ d₁ H hH t = @hermExp α _ d₂ H hH t := by
  let : DecidableEq α := d₂
  let I : Matrix α α ℂ := (1 : Matrix α α ℂ)
  have h1 : I * Iᴴ = (1 : Matrix α α ℂ) := by dsimp [I]; rw [conjTranspose_one, Matrix.mul_one]
  have h2 : Iᴴ * I = @OfNat.ofNat (Matrix α α ℂ) 1 (@One.toOfNat1 _ (@Matrix.one α ℂ d₁ _ _)) := by
    dsimp [I]; rw [conjTranspose_one, Matrix.mul_one]; exact matrix_one_congr_decEq d₂ d₁
  have hc : I * H * Iᴴ = H := by dsimp [I]; rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have h := @hermExp_conj_unitary α α _ d₁ _ d₂ H H hH hH I h1 h2 hc t
  simpa [I, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using h

lemma trace_hermExp_mul_conj_unitary {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {H₁ : Matrix α α ℂ} {H₂ : Matrix β β ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (U : Matrix β α ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (hconj : U * H₁ * Uᴴ = H₂)
    (O₁ : Matrix α α ℂ) (O₂ : Matrix β β ℂ) (hO : U * O₁ * Uᴴ = O₂) (t : ℝ) :
    (hermExp hH₂ t * O₂).trace = (hermExp hH₁ t * O₁).trace := by
  rw [← hermExp_conj_unitary hH₁ hH₂ U hU1 hU2 hconj t, ← hO]
  calc ((U * hermExp hH₁ t * Uᴴ) * (U * O₁ * Uᴴ)).trace
      = (U * (hermExp hH₁ t * O₁) * Uᴴ).trace := by
          congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul]
    _ = (Uᴴ * U * (hermExp hH₁ t * O₁)).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = (hermExp hH₁ t * O₁).trace := by rw [hU2, Matrix.one_mul]

lemma trace_hermExp_twoCopy_conj_unitary {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {H₁ : Matrix α α ℂ} {H₂ : Matrix β β ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (U : Matrix β α ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (hconj : U * H₁ * Uᴴ = H₂)
    (O₁ O₁' : Matrix α α ℂ) (O₂ O₂' : Matrix β β ℂ)
    (hO : U * O₁ * Uᴴ = O₂) (hO' : U * O₁' * Uᴴ = O₂') (t : ℝ) :
    (hermExp hH₂ t * O₂ * hermExp hH₂ t * O₂').trace =
    (hermExp hH₁ t * O₁ * hermExp hH₁ t * O₁').trace := by
  rw [← hermExp_conj_unitary hH₁ hH₂ U hU1 hU2 hconj t, ← hO, ← hO']
  calc ((U * hermExp hH₁ t * Uᴴ) * (U * O₁ * Uᴴ) * (U * hermExp hH₁ t * Uᴴ) * (U * O₁' * Uᴴ)).trace
      = (U * (hermExp hH₁ t * O₁ * hermExp hH₁ t * O₁') * Uᴴ).trace := by
          congr 1; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul,
              ← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul,
              ← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul]
    _ = (Uᴴ * U * (hermExp hH₁ t * O₁ * hermExp hH₁ t * O₁')).trace := by
          rw [Matrix.trace_mul_comm]
          congr 1; simp only [Matrix.mul_assoc]
    _ = (hermExp hH₁ t * O₁ * hermExp hH₁ t * O₁').trace := by rw [hU2, Matrix.one_mul]

/-- Active-sector cell-network Hamiltonian of `(p, segs)` in `Fin (2^p) × (Fin M → CellIdx)`
    basis (via `bitsPermMat p (Fin (segsTotalDiamonds segs))`), matching `PauliCluster` directly! -/
def segsActHam (p : ℕ) (segs : List WireSeg) (hval : ValidSegs p segs) :
    Matrix (Fin (2 ^ p) × (Fin (segsTotalDiamonds segs) → CellIdx))
           (Fin (2 ^ p) × (Fin (segsTotalDiamonds segs) → CellIdx)) ℂ :=
  let H : Matrix (CellNetIdx (Fin p) (Fin (segsTotalDiamonds segs)))
                 (CellNetIdx (Fin p) (Fin (segsTotalDiamonds segs))) ℂ :=
    compCellNetHam (componentOfSegs p segs hval) (segsSiteEquiv p segs)
  bitsPermMat p (Fin (segsTotalDiamonds segs)) * H *
    (bitsPermMat p (Fin (segsTotalDiamonds segs)))ᴴ

lemma compCellNetHam_isHermitian {n p : ℕ} (C : DWComponent n)
    (e : Fin p ⊕ (Fin C.numDiamonds × Fin 4) ≃ Fin n)
    (hdA : ∀ δ, C.dSite δ 0 = e (.inr (δ, 1)))
    (hdB : ∀ δ, C.dSite δ 1 = e (.inr (δ, 2)))
    (hdC : ∀ δ, C.dSite δ 2 = e (.inr (δ, 0)))
    (hdD : ∀ δ, C.dSite δ 3 = e (.inr (δ, 3))) :
    (compCellNetHam C e).IsHermitian := by
  have hconj := (cellNetIso_conj_compHam C e hdA hdB hdC hdD).2.2
  have h1 : ((cellNetIso e)ᴴ * C.ham * cellNetIso e).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      C.ham_isHermitian.eq, Matrix.mul_assoc]
  rw [hconj] at h1
  have h2 : (((C.numDiamonds : ℝ) / 4 : ℝ) : ℂ) •
      (1 : Matrix (ActIdx p C.numDiamonds) (ActIdx p C.numDiamonds) ℂ) =
      ((((C.numDiamonds : ℝ) / 4 : ℝ) : ℂ) •
        (1 : Matrix (ActIdx p C.numDiamonds) (ActIdx p C.numDiamonds) ℂ))ᴴ := by
    rw [conjTranspose_smul, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
  have hsub : compCellNetHam C e =
      ((((C.numDiamonds : ℝ) / 4 : ℝ) : ℂ) •
        (1 : Matrix (ActIdx p C.numDiamonds) (ActIdx p C.numDiamonds) ℂ) + compCellNetHam C e) -
      (((C.numDiamonds : ℝ) / 4 : ℝ) : ℂ) •
        (1 : Matrix (ActIdx p C.numDiamonds) (ActIdx p C.numDiamonds) ℂ) := by abel
  rw [hsub, Matrix.IsHermitian, conjTranspose_sub, h1.eq, ← h2]

set_option backward.isDefEq.respectTransparency false in
lemma segsActHam_isHermitian (p : ℕ) (segs : List WireSeg) (hval : ValidSegs p segs) :
    (segsActHam p segs hval).IsHermitian := by
  unfold segsActHam
  dsimp only
  have hH : (compCellNetHam (componentOfSegs p segs hval) (segsSiteEquiv p segs) :
      Matrix (CellNetIdx (Fin p) (Fin (segsTotalDiamonds segs)))
             (CellNetIdx (Fin p) (Fin (segsTotalDiamonds segs))) ℂ).IsHermitian :=
    compCellNetHam_isHermitian (componentOfSegs p segs hval) (segsSiteEquiv p segs)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hH.eq, Matrix.mul_assoc]

/-! #### Edge-level segment helpers for `subsetSegs` -/

/-- Segments contributed by edge index `eIdx` in `subsetSegs edges verts intact`. -/
def subsetEdgeSegs (edges : List (ℕ × ℕ × ℕ)) (verts intact : List ℕ) (eIdx : ℕ) : List WireSeg :=
  let e := edges.getD eIdx (0, 0, 0)
  let iu := verts.idxOf? e.1
  let iv := verts.idxOf? e.2.1
  if intact.contains eIdx then
    match iu, iv with
    | some i, some j => [.full i j e.2.2]
    | _, _ => []
  else
    (match iu with | some i => [.half i (cutHalfLen e.2.2 true)] | none => []) ++
    (match iv with | some j => [.half j (cutHalfLen e.2.2 false)] | none => [])

lemma subsetSegs_eq_flatMap (edges : List (ℕ × ℕ × ℕ)) (verts intact : List ℕ) :
    subsetSegs edges verts intact = (List.range edges.length).flatMap (subsetEdgeSegs edges verts intact) := rfl

lemma segsTotalDiamonds_append (l₁ l₂ : List WireSeg) :
    segsTotalDiamonds (l₁ ++ l₂) = segsTotalDiamonds l₁ + segsTotalDiamonds l₂ := by
  unfold segsTotalDiamonds; rw [List.map_append, List.sum_append]

lemma segsTotalDiamonds_flatMap {α : Type*} (xs : List α) (f : α → List WireSeg) :
    segsTotalDiamonds (xs.flatMap f) = (xs.map fun x => segsTotalDiamonds (f x)).sum := by
  induction xs with
  | nil => simp [segsTotalDiamonds]
  | cons a tl ih =>
    rw [List.flatMap_cons, segsTotalDiamonds_append, ih, List.map_cons, List.sum_cons]

lemma segOffset_go_append (acc : ℕ) (l₁ l₂ : List WireSeg) :
    segOffset.go acc (l₁ ++ l₂) = segOffset.go acc l₁ ++ segOffset.go (acc + segsTotalDiamonds l₁) l₂ := by
  induction l₁ generalizing acc with
  | nil => simp [segOffset.go, segsTotalDiamonds]
  | cons s rest ih =>
    simp only [List.cons_append, segOffset.go, segsTotalDiamonds, List.map_cons, List.sum_cons]
    congr 1
    rw [ih (acc + s.len), Nat.add_assoc]; rfl

lemma idxOf?_range_of_lt {N u : ℕ} (hu : u < N) : (List.range N).idxOf? u = some u := by
  have hgo : ∀ (k : ℕ) (l : List ℕ), (∀ j (hj : j < l.length), l[j]'hj = k + j) →
      ∀ v, k ≤ v → v < k + l.length → List.findIdx?.go (fun x => x == v) l k = some v := by
    intro k l; induction l generalizing k with
    | nil => intro _ v h1 h2; simp at h2; omega
    | cons a rest ih =>
      intro hget v h1 h2
      have ha : a = k := by
        have h0 := hget 0 (by simp)
        simpa using h0
      rw [ha]
      simp only [List.findIdx?.go]
      by_cases hv : k = v
      · subst hv; simp
      · have hne : (k == v) = false := beq_false_of_ne hv
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ih (k + 1) (fun j hj => by
          have := hget (j + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using this) v (by omega) (by simp at h2; omega)
  unfold List.idxOf? List.findIdx?
  exact hgo 0 (List.range N) (fun j hj => by simp) u (Nat.zero_le u) (by simp [hu])

/-- Cumulative diamond offset before edge index `k` in `lenEdges`. -/
def edgeDiamOffset (lenEdges : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ :=
  ((lenEdges.take k).map fun e => e.2.2).sum

lemma edgeDiamOffset_zero (lenEdges : List (ℕ × ℕ × ℕ)) : edgeDiamOffset lenEdges 0 = 0 := rfl

lemma edgeDiamOffset_succ (lenEdges : List (ℕ × ℕ × ℕ)) {k : ℕ} (hk : k < lenEdges.length) :
    edgeDiamOffset lenEdges (k + 1) = edgeDiamOffset lenEdges k + (lenEdges[k]'hk).2.2 := by
  unfold edgeDiamOffset
  rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

lemma edgeDiamOffset_mono (lenEdges : List (ℕ × ℕ × ℕ)) {i j : ℕ} (hij : i ≤ j) :
    edgeDiamOffset lenEdges i ≤ edgeDiamOffset lenEdges j := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    rw [hi0]
  | succ j ih =>
    by_cases h : i = j + 1
    · rw [h]
    · have hij' : i ≤ j := by omega
      by_cases hj : j < lenEdges.length
      · rw [edgeDiamOffset_succ lenEdges hj]; exact le_trans (ih hij') (Nat.le_add_right _ _)
      · have hstep : edgeDiamOffset lenEdges (j + 1) = edgeDiamOffset lenEdges j := by
          unfold edgeDiamOffset
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        rw [hstep]; exact ih hij'

lemma edgeDiamOffset_add_le_of_lt (lenEdges : List (ℕ × ℕ × ℕ)) {i j : ℕ}
    (hi : i < lenEdges.length) (hij : i < j) :
    edgeDiamOffset lenEdges i + (lenEdges[i]'hi).2.2 ≤ edgeDiamOffset lenEdges j := by
  rw [← edgeDiamOffset_succ lenEdges hi]
  exact edgeDiamOffset_mono lenEdges (by omega)

lemma edgeDiamOffset_length (lenEdges : List (ℕ × ℕ × ℕ)) :
    edgeDiamOffset lenEdges lenEdges.length = (lenEdges.map fun e => e.2.2).sum := by
  unfold edgeDiamOffset; rw [List.take_length]

private lemma fin_sum_split_local {α : Type*} [AddCommMonoid α] (m n : ℕ) (f : Fin (m + n) → α) :
    (∑ k : Fin (m + n), f k) =
      (∑ i : Fin m, f ⟨i.val, by omega⟩) + (∑ j : Fin n, f ⟨m + j.val, by omega⟩) := by
  rw [Fin.sum_univ_add]
  rfl

private lemma fin_sum_rev_local {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Fin n → α) :
    (∑ i : Fin n, f i) = ∑ i : Fin n, f ⟨n - 1 - i.val, by omega⟩ := by
  let rev : Fin n ≃ Fin n :=
    { toFun := fun i => ⟨n - 1 - i.val, by omega⟩
      invFun := fun i => ⟨n - 1 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp only; omega)
      right_inv := fun i => Fin.ext (by dsimp only; omega) }
  exact Fintype.sum_equiv rev f (fun i => f ⟨n - 1 - i.val, by omega⟩)
    (fun i => congrArg f (Fin.ext (by dsimp [rev]; omega)))

private lemma fin_sum_one_local {α : Type*} [AddCommMonoid α] (f : Fin 1 → α) :
    (∑ i : Fin 1, f i) = f ⟨0, by omega⟩ := by
  simp

private lemma fin_sum_split3 {α : Type*} [AddCommMonoid α] {n a b : ℕ} (h : n = a + 1 + b)
    (f : Fin n → α) :
    (∑ k : Fin n, f k) =
      (∑ j : Fin a, f ⟨j.val, by omega⟩) +
      f ⟨a, by omega⟩ +
      (∑ j : Fin b, f ⟨a + 1 + j.val, by omega⟩) := by
  subst h
  rw [fin_sum_split_local (a + 1) b, fin_sum_split_local a 1, fin_sum_one_local]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg f (Fin.ext (Nat.add_zero a)))) rfl

private lemma fin_sum_split7 {α : Type*} [AddCommMonoid α] {n a b c d : ℕ}
    (h : n = a + 1 + b + 1 + c + 1 + d) (f : Fin n → α) :
    (∑ k : Fin n, f k) =
      (∑ j : Fin a, f ⟨j.val, by omega⟩) +
      f ⟨a, by omega⟩ +
      (∑ j : Fin b, f ⟨a + 1 + j.val, by omega⟩) +
      f ⟨a + 1 + b, by omega⟩ +
      (∑ j : Fin c, f ⟨a + 1 + b + 1 + j.val, by omega⟩) +
      f ⟨a + 1 + b + 1 + c, by omega⟩ +
      (∑ j : Fin d, f ⟨a + 1 + b + 1 + c + 1 + j.val, by omega⟩) := by
  subst h
  rw [fin_sum_split3 (a := a + 1 + b + 1 + c) (b := d) rfl,
      fin_sum_split3 (a := a + 1 + b) (b := c) rfl,
      fin_sum_split3 (a := a) (b := b) rfl]

/-- Exact diamond count and offset decomposition of `subsetSegs lenEdges (List.range N) intact`. -/
lemma subsetSegs_range_edge_decomp {N : ℕ} (lenEdges : List (ℕ × ℕ × ℕ))
    (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2)
    (intact : List ℕ) :
    let segs := subsetSegs lenEdges (List.range N) intact
    (∀ (k : ℕ) (hk : k < lenEdges.length),
      let e := lenEdges[k]'hk
      subsetEdgeSegs lenEdges (List.range N) intact k =
        if intact.contains k then [.full e.1 e.2.1 e.2.2]
        else [.half e.1 (cutHalfLen e.2.2 true), .half e.2.1 (cutHalfLen e.2.2 false)]) ∧
    segsTotalDiamonds segs = (lenEdges.map fun e => e.2.2).sum ∧
    segOffset segs = (List.range lenEdges.length).flatMap fun k =>
      segOffset.go (edgeDiamOffset lenEdges k) (subsetEdgeSegs lenEdges (List.range N) intact k) := by
  intro segs
  have hedge : ∀ (k : ℕ) (hk : k < lenEdges.length),
      let e := lenEdges[k]'hk
      subsetEdgeSegs lenEdges (List.range N) intact k =
        if intact.contains k then [.full e.1 e.2.1 e.2.2]
        else [.half e.1 (cutHalfLen e.2.2 true), .half e.2.1 (cutHalfLen e.2.2 false)] := by
    intro k hk
    have hget : lenEdges.getD k (0, 0, 0) = lenEdges[k]'hk := by
      simp [List.getD_eq_getElem?_getD, hk]
    have hv := hvalid (lenEdges[k]'hk) (List.getElem_mem hk)
    unfold subsetEdgeSegs
    simp only [hget, idxOf?_range_of_lt hv.1, idxOf?_range_of_lt hv.2.1]
    split_ifs <;> rfl
  have hedge_diam : ∀ (k : ℕ) (hk : k < lenEdges.length),
      segsTotalDiamonds (subsetEdgeSegs lenEdges (List.range N) intact k) = (lenEdges[k]'hk).2.2 := by
    intro k hk
    rw [hedge k hk]
    split_ifs
    · simp [segsTotalDiamonds, WireSeg.len]
    · simp [segsTotalDiamonds, WireSeg.len, cutHalfLen_add]
  have hpref : ∀ n ≤ lenEdges.length,
      segsTotalDiamonds ((List.range n).flatMap (subsetEdgeSegs lenEdges (List.range N) intact)) =
        edgeDiamOffset lenEdges n ∧
      segOffset.go 0 ((List.range n).flatMap (subsetEdgeSegs lenEdges (List.range N) intact)) =
        (List.range n).flatMap fun k =>
          segOffset.go (edgeDiamOffset lenEdges k) (subsetEdgeSegs lenEdges (List.range N) intact k) := by
    intro n hn
    induction n with
    | zero => simp [segsTotalDiamonds, edgeDiamOffset, segOffset.go]
    | succ n ih =>
      obtain ⟨hd, ho⟩ := ih (by omega)
      have hn' : n < lenEdges.length := by omega
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
        List.flatMap_singleton]
      constructor
      · rw [segsTotalDiamonds_append, hd, hedge_diam n hn', edgeDiamOffset_succ lenEdges hn']
      · rw [segOffset_go_append, ho, zero_add, hd]
  obtain ⟨hd_all, ho_all⟩ := hpref lenEdges.length le_rfl
  exact ⟨hedge, hd_all.trans (edgeDiamOffset_length lenEdges), ho_all⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
open Classical in
/-- **Master Star-Graph-to-`subsetSegs` Unitary Equivalence (`starGraphNet_equiv_subsetSegs`)**:
    For ANY graph `lenEdges` on `N` vertices where every edge has length `≥ 2 * a + 2` (`1 ≤ a`),
    and ANY cut vector `x : Fin lenEdges.length → Bool` matching `intact : List ℕ`, there is a
    unitary `U` conjugating `graphNetHam (fun v => starPiece ...) bL bR x` EXACTLY onto
    `segsActHam N (subsetSegs lenEdges (List.range N) intact) hval` AND intertwining every
    center-spin Pauli string `piKronDep (fun v => pauli1 (P v) ⊗ₖ 1) ⊗ₖ 1` onto `pauliStr N P ⊗ₖ 1`! -/
theorem starGraphNet_equiv_subsetSegs {N : ℕ} (lenEdges : List (ℕ × ℕ × ℕ))
    (a : ℕ) (ha : 1 ≤ a)
    (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ 2 * a + 2 ≤ e.2.2)
    (x : Fin lenEdges.length → Bool) (intact : List ℕ)
    (hint : ∀ e : Fin lenEdges.length, intact.contains e.val = x e) :
    let mE := lenEdges.length
    let src : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩
    let dst : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩
    let bL : Fin mE → ℕ := fun e => cutHalfLen (lenEdges[e.val]'e.isLt).2.2 true - a
    let bR : Fin mE → ℕ := fun e => cutHalfLen (lenEdges[e.val]'e.isLt).2.2 false - a
    have hbL : ∀ e, 1 ≤ bL e := fun e => by
      have h := (hvalid _ (List.getElem_mem e.isLt)).2.2.2; dsimp [bL, cutHalfLen]; omega
    have hbR : ∀ e, 1 ≤ bR e := fun e => by
      have h := (hvalid _ (List.getElem_mem e.isLt)).2.2.2; dsimp [bR, cutHalfLen]; omega
    let segs := subsetSegs lenEdges (List.range N) intact
    have hval_segs : ValidSegs N segs := by
      have h := subsetSegs_valid (edges := lenEdges) (verts := List.range N) (intact := intact)
        (fun e he => ⟨(hvalid e he).2.2.1, by have := (hvalid e he).2.2.2; omega⟩)
      simpa [List.length_range] using h
    ∃ U : Matrix (Fin (2 ^ N) × (Fin (segsTotalDiamonds segs) → CellIdx))
                 (GraphNetIdx (fun v => StarIdx (Inc src dst v) a) bL bR) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      U * graphNetHam (fun v => starPiece (Inc src dst v) a ha) bL bR hbL hbR x * Uᴴ =
        segsActHam N segs hval_segs ∧
      (∀ P : Fin N → Fin 4,
        U * (piKronDep (κ := fun v => StarIdx (Inc src dst v) a)
              (fun v => starCenterPauli (Inc src dst v) a (P v)) ⊗ₖ
          (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) * Uᴴ =
        pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
          (Fin (segsTotalDiamonds segs) → CellIdx) ℂ)) := by
  intro mE src dst bL bR hbL hbR segs hval_segs
  have hvalid2 : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2 :=
    fun e he => ⟨(hvalid e he).1, (hvalid e he).2.1, (hvalid e he).2.2.1, by have := (hvalid e he).2.2.2; omega⟩
  obtain ⟨hedge_eq, hM_eq, hoff_eq⟩ := subsetSegs_range_edge_decomp lenEdges hvalid2 intact
  set M := segsTotalDiamonds segs
  have hlen_sum : ∀ e : Fin mE, a + bL e + bR e + a = (lenEdges[e.val]'e.isLt).2.2 := fun e => by
    have h := (hvalid _ (List.getElem_mem e.isLt)).2.2.2
    have hcut := cutHalfLen_add (lenEdges[e.val]'e.isLt).2.2
    dsimp [bL, bR, cutHalfLen] at *; omega
  -- Step 1: Build cell bijection `eCell : StarGraphCell src dst a bL bR ≃ Fin M` via edge slots!
  let e1 : StarGraphCell src dst a bL bR ≃ Σ e : Fin mE, Fin (lenEdges[e.val]'e.isLt).2.2 :=
    { toFun := fun c => match c with
        | .inl ⟨_, ⟨(e, false), _⟩, i⟩ => ⟨e, ⟨i.val, by have := hlen_sum e; omega⟩⟩
        | .inl ⟨_, ⟨(e, true), _⟩, i⟩ =>
            ⟨e, ⟨if x e then (lenEdges[e.val]'e.isLt).2.2 - 1 - i.val else a + bL e + i.val, by
              split_ifs <;> (have := hlen_sum e; omega)⟩⟩
        | .inr ⟨e, .inl j⟩ => ⟨e, ⟨a + j.val, by have := hlen_sum e; omega⟩⟩
        | .inr ⟨e, .inr j⟩ =>
            ⟨e, ⟨if x e then a + bL e + j.val else (lenEdges[e.val]'e.isLt).2.2 - 1 - j.val, by
              split_ifs <;> (have := hlen_sum e; omega)⟩⟩
      invFun := fun ⟨e, k⟩ =>
        if h1 : k.val < a then .inl ⟨src e, ⟨(e, false), rfl⟩, ⟨k.val, h1⟩⟩
        else if h2 : k.val < a + bL e then .inr ⟨e, .inl ⟨k.val - a, by omega⟩⟩
        else match x e with
          | true =>
            if h3 : k.val < a + bL e + bR e then .inr ⟨e, .inr ⟨k.val - (a + bL e), by omega⟩⟩
            else .inl ⟨dst e, ⟨(e, true), rfl⟩, ⟨(lenEdges[e.val]'e.isLt).2.2 - 1 - k.val, by have := hlen_sum e; omega⟩⟩
          | false =>
            if h3 : k.val < a + bL e + a then .inl ⟨dst e, ⟨(e, true), rfl⟩, ⟨k.val - (a + bL e), by omega⟩⟩
            else .inr ⟨e, .inr ⟨(lenEdges[e.val]'e.isLt).2.2 - 1 - k.val, by have := hlen_sum e; omega⟩⟩
      left_inv := fun c => by
        rcases c with ⟨v, ⟨⟨e, side⟩, hv⟩, i⟩ | ⟨e, j | j⟩
        · cases side
          · have hv' : v = src e := hv.symm; subst hv'
            simp [i.isLt]
          · have hv' : v = dst e := hv.symm; subst hv'
            have hs := hlen_sum e; have hbLe := hbL e; have hbRe := hbR e
            dsimp only
            cases hx : x e
            · simp only [Bool.false_eq_true, ite_false]
              have h1 : ¬ (a + bL e + i.val < a) := by omega
              have h2 : ¬ (a + bL e + i.val < a + bL e) := by omega
              have h3 : a + bL e + i.val < a + bL e + a := by omega
              rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
              exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext (by dsimp; omega)))))
            · simp only [ite_true]
              have h1 : ¬ ((lenEdges[e.val]'e.isLt).2.2 - 1 - i.val < a) := by omega
              have h2 : ¬ ((lenEdges[e.val]'e.isLt).2.2 - 1 - i.val < a + bL e) := by omega
              have h3 : ¬ ((lenEdges[e.val]'e.isLt).2.2 - 1 - i.val < a + bL e + bR e) := by omega
              rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
              exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Fin.ext (by dsimp; omega)))))
        · have h1 : ¬ (a + j.val < a) := by omega
          have h2 : a + j.val < a + bL e := by omega
          dsimp only; rw [dite_eq_right h1, dite_eq_left h2]
          exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (congrArg Sum.inl (Fin.ext (by dsimp; omega)))))
        · have hs := hlen_sum e; have hbLe := hbL e; have hbRe := hbR e
          dsimp only
          cases hx : x e
          · simp only [Bool.false_eq_true, ite_false]
            have h1 : ¬ ((lenEdges[e.val]'e.isLt).2.2 - 1 - j.val < a) := by omega
            have h2 : ¬ ((lenEdges[e.val]'e.isLt).2.2 - 1 - j.val < a + bL e) := by omega
            have h3 : ¬ ((lenEdges[e.val]'e.isLt).2.2 - 1 - j.val < a + bL e + a) := by omega
            rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
            exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (congrArg Sum.inr (Fin.ext (by dsimp; omega)))))
          · simp only [ite_true]
            have h1 : ¬ (a + bL e + j.val < a) := by omega
            have h2 : ¬ (a + bL e + j.val < a + bL e) := by omega
            have h3 : a + bL e + j.val < a + bL e + bR e := by omega
            rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3]
            exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (congrArg Sum.inr (Fin.ext (by dsimp; omega)))))
      right_inv := fun ⟨e, k⟩ => by
        have hs := hlen_sum e; have hk := k.isLt
        dsimp only
        by_cases h1 : k.val < a
        · rw [dite_eq_left h1]
        · rw [dite_eq_right h1]
          by_cases h2 : k.val < a + bL e
          · rw [dite_eq_left h2]; exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
          · rw [dite_eq_right h2]
            cases hx : x e
            · dsimp only
              by_cases h3 : k.val < a + bL e + a
              · rw [dite_eq_left h3]; dsimp only; simp only [hx, Bool.false_eq_true, ite_false]
                exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
              · rw [dite_eq_right h3]; dsimp only; simp only [hx, Bool.false_eq_true, ite_false]
                exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
            · dsimp only
              by_cases h3 : k.val < a + bL e + bR e
              · rw [dite_eq_left h3]; dsimp only; simp only [hx, ite_true]
                exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
              · rw [dite_eq_right h3]; dsimp only; simp only [hx, ite_true]
                exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega))) }
  let toFin : (Σ e : Fin mE, Fin (lenEdges[e.val]'e.isLt).2.2) → Fin M := fun ⟨e, k⟩ =>
    ⟨edgeDiamOffset lenEdges e.val + k.val, by
      have hle := edgeDiamOffset_add_le_of_lt lenEdges e.isLt e.isLt
      have hlen_eq : edgeDiamOffset lenEdges mE = M := (edgeDiamOffset_length lenEdges).trans hM_eq.symm
      omega⟩
  have htoFin_inj : Function.Injective toFin := by
    rintro ⟨e₁, k₁⟩ ⟨e₂, k₂⟩ heq
    have hv : edgeDiamOffset lenEdges e₁.val + k₁.val = edgeDiamOffset lenEdges e₂.val + k₂.val :=
      congrArg Fin.val heq
    have he_eq : e₁ = e₂ := by
      rcases lt_trichotomy e₁.val e₂.val with hlt | heqv | hgt
      · have := edgeDiamOffset_add_le_of_lt lenEdges e₁.isLt hlt; omega
      · exact Fin.ext heqv
      · have := edgeDiamOffset_add_le_of_lt lenEdges e₂.isLt hgt; omega
    subst he_eq
    have hk_eq : k₁.val = k₂.val := Nat.add_left_cancel hv
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hk_eq))
  have hcard_eq : Fintype.card (Σ e : Fin mE, Fin (lenEdges[e.val]'e.isLt).2.2) = Fintype.card (Fin M) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp_rw [Fintype.card_fin]
    rw [hM_eq, ← list_finRange_map_sum_local]
    congr 1
    apply List.ext_getElem (by simp [mE])
    intro i hi1 hi2; simp
  let e2 : (Σ e : Fin mE, Fin (lenEdges[e.val]'e.isLt).2.2) ≃ Fin M :=
    Equiv.ofBijective toFin ((Fintype.bijective_iff_injective_and_card toFin).mpr ⟨htoFin_inj, hcard_eq⟩)
  let eCell : StarGraphCell src dst a bL bR ≃ Fin M := e1.trans e2
  let fl : StarGraphCell src dst a bL bR → Bool := fun c => match c with
    | .inl ⟨_, ⟨(e, true), _⟩, _⟩ => x e
    | .inr ⟨e, .inr _⟩ => !(x e)
    | _ => false
  -- Step 2: Compose the three unitaries: `bitsPermMat * cellNetUnitary (Equiv.refl _) eCell fl * permEquivMat (starGraphIdxEquiv ...)`!
  let W₁ := permEquivMat (starGraphIdxEquiv src dst a bL bR)
  let W₂ := cellNetUnitary (Equiv.refl (Fin N)) eCell fl
  let W₃ := bitsPermMat N (Fin M)
  let U := W₃ * W₂ * W₁
  obtain ⟨hW₁1, hW₁2, hW₁H, hW₁X⟩ := starGraphNet_equiv_cellNetHamOf src dst a ha bL bR hbL hbR x
  have hW₂1 : W₂ * W₂ᴴ = 1 := cellNetUnitary_mul_conjTranspose _ _ _
  have hW₂2 : W₂ᴴ * W₂ = 1 := cellNetUnitary_conjTranspose_mul _ _ _
  have hW₃1 : W₃ * W₃ᴴ = 1 := bitsPermMat_mul_conjTranspose N (Fin M)
  have hW₃2 : W₃ᴴ * W₃ = 1 := bitsPermMat_conjTranspose_mul N (Fin M)
  have hU1 : U * Uᴴ = 1 := by
    dsimp only [U]; rw [conjTranspose_mul, conjTranspose_mul]
    calc W₃ * W₂ * W₁ * (W₁ᴴ * (W₂ᴴ * W₃ᴴ))
        = W₃ * (W₂ * ((W₁ * W₁ᴴ) * W₂ᴴ)) * W₃ᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW₁1, Matrix.one_mul, hW₂1, Matrix.mul_one, hW₃1]
  have hU2 : Uᴴ * U = 1 := by
    dsimp only [U]; rw [conjTranspose_mul, conjTranspose_mul]
    calc W₁ᴴ * (W₂ᴴ * W₃ᴴ) * (W₃ * W₂ * W₁)
        = W₁ᴴ * (W₂ᴴ * ((W₃ᴴ * W₃) * W₂)) * W₁ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hW₃2, Matrix.one_mul, hW₂2, Matrix.mul_one, hW₁2]
  -- Step 3: Verify bond sum equality `mapPort (Equiv.refl _) eCell fl (starGraphBonds ...)` = `compSegs_eq_cellNetHamOf`!
  have hbond_eq :
      ((starGraphBonds src dst a ha bL bR hbL hbR x).map fun b =>
        netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl b.1) (mapPort (Equiv.refl (Fin N)) eCell fl b.2)).sum =
      (((segOffset segs).attach.flatMap fun ⟨sd, hsd⟩ =>
        have hb := segOffset_go_bounds_local 0 segs sd hsd
        segPortBonds N M sd.2 sd.1 (hval_segs sd.1 hb.1) (by omega)).map
        fun b => netBondOp b.1 b.2).sum := by
    -- Helper: abbreviate `cellAt e k` for `⟨edgeDiamOffset lenEdges e.val + k, _⟩ : Fin M`
    have hM_ge : ∀ (e : Fin mE) (k : ℕ), k < (lenEdges[e.val]'e.isLt).2.2 →
        edgeDiamOffset lenEdges e.val + k < M := fun e k hk => by
      have hle := edgeDiamOffset_add_le_of_lt lenEdges e.isLt e.isLt
      have hlen_eq : edgeDiamOffset lenEdges mE = M := (edgeDiamOffset_length lenEdges).trans hM_eq.symm
      omega
    -- Bijection `Σ v : Fin N, Inc src dst v ≃ Fin mE × Bool`
    let eInc : (Σ v : Fin N, Inc src dst v) ≃ Fin mE × Bool :=
      { toFun := fun ⟨_, r⟩ => r.1
        invFun := fun p => ⟨endVertex src dst p, ⟨p, rfl⟩⟩
        left_inv := fun ⟨v, ⟨p, hp⟩⟩ => by subst hp; rfl
        right_inv := fun _ => rfl }
    -- Evaluate LHS by collapsing the three sections of `starGraphBonds` into `∑ e : Fin mE, ...`
    have hLHS :
        ((starGraphBonds src dst a ha bL bR hbL hbR x).map fun b =>
          netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl b.1) (mapPort (Equiv.refl (Fin N)) eCell fl b.2)).sum =
        ∑ e : Fin mE,
          -- src arm (center + a-1 internal + junction)
          ((netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.center (src e)))
            (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inl ⟨src e, ⟨(e, false), rfl⟩, ⟨0, ha⟩⟩))) +
           (∑ j : Fin (a - 1),
             netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inl ⟨src e, ⟨(e, false), rfl⟩, ⟨j.val, by omega⟩⟩)))
               (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inl ⟨src e, ⟨(e, false), rfl⟩, ⟨j.val + 1, by omega⟩⟩)))) +
           netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inl ⟨src e, ⟨(e, false), rfl⟩, ⟨a - 1, by omega⟩⟩)))
             (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inr ⟨e, .inl ⟨0, hbL e⟩⟩)))) +
          -- dst arm (center + a-1 internal + junction)
          (netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.center (dst e)))
            (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inl ⟨dst e, ⟨(e, true), rfl⟩, ⟨0, ha⟩⟩))) +
           (∑ j : Fin (a - 1),
             netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inl ⟨dst e, ⟨(e, true), rfl⟩, ⟨j.val, by omega⟩⟩)))
               (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inl ⟨dst e, ⟨(e, true), rfl⟩, ⟨j.val + 1, by omega⟩⟩)))) +
           netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inl ⟨dst e, ⟨(e, true), rfl⟩, ⟨a - 1, by omega⟩⟩)))
             (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inr ⟨e, .inr ⟨bR e - 1, by have := hbR e; omega⟩⟩)))) +
          -- bridge (bL-1 + optional mid + bR-1)
          ((∑ j : Fin (bL e - 1),
             netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inr ⟨e, .inl ⟨j.val, by omega⟩⟩)))
               (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inr ⟨e, .inl ⟨j.val + 1, by omega⟩⟩)))) +
           (if x e then
             netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inr ⟨e, .inl ⟨bL e - 1, by have := hbL e; omega⟩⟩)))
               (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inr ⟨e, .inr ⟨0, hbR e⟩⟩)))
            else 0) +
           (∑ j : Fin (bR e - 1),
             netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inr ⟨e, .inr ⟨j.val, by omega⟩⟩)))
               (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inr ⟨e, .inr ⟨j.val + 1, by omega⟩⟩)))))) := by
      unfold starGraphBonds
      rw [List.map_append, List.map_append, List.sum_append, List.sum_append]
      have hsec1 :
          (((List.finRange N).flatMap fun v =>
            (List.finRange (Fintype.card (Inc src dst v))).flatMap fun k =>
              let r := gpOrd (Inc src dst v) k
              [(.center v, .cellLeft (.inl ⟨v, r, ⟨0, ha⟩⟩))] ++
              ((List.finRange (a - 1)).map fun j =>
                (.cellRight (.inl ⟨v, r, ⟨j.val, by omega⟩⟩),
                 .cellLeft (.inl ⟨v, r, ⟨j.val + 1, by omega⟩⟩)))).map fun b =>
            netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl b.1) (mapPort (Equiv.refl (Fin N)) eCell fl b.2)).sum =
          ∑ e : Fin mE,
            ((netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.center (src e)))
                (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inl ⟨src e, ⟨(e, false), rfl⟩, ⟨0, ha⟩⟩))) +
              ∑ j : Fin (a - 1),
                netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inl ⟨src e, ⟨(e, false), rfl⟩, ⟨j.val, by omega⟩⟩)))
                  (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inl ⟨src e, ⟨(e, false), rfl⟩, ⟨j.val + 1, by omega⟩⟩)))) +
             (netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.center (dst e)))
                (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inl ⟨dst e, ⟨(e, true), rfl⟩, ⟨0, ha⟩⟩))) +
              ∑ j : Fin (a - 1),
                netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inl ⟨dst e, ⟨(e, true), rfl⟩, ⟨j.val, by omega⟩⟩)))
                  (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inl ⟨dst e, ⟨(e, true), rfl⟩, ⟨j.val + 1, by omega⟩⟩))))) := by
        rw [List.map_flatMap, list_flatMap_sum_local, list_finRange_map_sum_local]
        have hstep : ∀ v : Fin N,
            (((List.finRange (Fintype.card (Inc src dst v))).flatMap fun k =>
              let r := gpOrd (Inc src dst v) k
              [(.center v, .cellLeft (.inl ⟨v, r, ⟨0, ha⟩⟩))] ++
              ((List.finRange (a - 1)).map fun j =>
                (.cellRight (.inl ⟨v, r, ⟨j.val, by omega⟩⟩),
                 .cellLeft (.inl ⟨v, r, ⟨j.val + 1, by omega⟩⟩)))).map fun b =>
              netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl b.1) (mapPort (Equiv.refl (Fin N)) eCell fl b.2)).sum =
            ∑ r : Inc src dst v,
              (netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.center v))
                (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inl ⟨v, r, ⟨0, ha⟩⟩))) +
               ∑ j : Fin (a - 1),
                netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inl ⟨v, r, ⟨j.val, by omega⟩⟩)))
                  (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inl ⟨v, r, ⟨j.val + 1, by omega⟩⟩)))) := fun v => by
          rw [List.map_flatMap, list_flatMap_sum_local, list_finRange_map_sum_local, ← (gpOrd (Inc src dst v)).sum_comp]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, List.map_map, Function.comp_def, list_finRange_map_sum_local]
        rw [Finset.sum_congr rfl fun v _ => hstep v, ← Fintype.sum_sigma',
          ← eInc.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Fintype.sum_bool, add_comm]; rfl
      have hsec2 :
          (((List.finRange N).flatMap fun v =>
            (List.finRange (Fintype.card (Inc src dst v))).map fun k =>
              let r := gpOrd (Inc src dst v) k
              (.cellRight (.inl ⟨v, r, ⟨a - 1, by omega⟩⟩),
               match r.1.2 with
               | false => .cellLeft (.inr ⟨r.1.1, .inl ⟨0, hbL r.1.1⟩⟩)
               | true => .cellRight (.inr ⟨r.1.1, .inr ⟨bR r.1.1 - 1, by have := hbR r.1.1; omega⟩⟩))).map fun b =>
            netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl b.1) (mapPort (Equiv.refl (Fin N)) eCell fl b.2)).sum =
          ∑ e : Fin mE,
            (netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inl ⟨src e, ⟨(e, false), rfl⟩, ⟨a - 1, by omega⟩⟩)))
               (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inr ⟨e, .inl ⟨0, hbL e⟩⟩))) +
             netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inl ⟨dst e, ⟨(e, true), rfl⟩, ⟨a - 1, by omega⟩⟩)))
               (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inr ⟨e, .inr ⟨bR e - 1, by have := hbR e; omega⟩⟩)))) := by
        rw [List.map_flatMap, list_flatMap_sum_local, list_finRange_map_sum_local]
        have hstep : ∀ v : Fin N,
            (((List.finRange (Fintype.card (Inc src dst v))).map fun k =>
              let r := gpOrd (Inc src dst v) k
              (.cellRight (.inl ⟨v, r, ⟨a - 1, by omega⟩⟩),
               match r.1.2 with
               | false => .cellLeft (.inr ⟨r.1.1, .inl ⟨0, hbL r.1.1⟩⟩)
               | true => .cellRight (.inr ⟨r.1.1, .inr ⟨bR r.1.1 - 1, by have := hbR r.1.1; omega⟩⟩))).map fun b =>
              netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl b.1) (mapPort (Equiv.refl (Fin N)) eCell fl b.2)).sum =
            ∑ r : Inc src dst v,
              netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inl ⟨v, r, ⟨a - 1, by omega⟩⟩)))
                (mapPort (Equiv.refl (Fin N)) eCell fl (match r.1.2 with
                 | false => .cellLeft (.inr ⟨r.1.1, .inl ⟨0, hbL r.1.1⟩⟩)
                 | true => .cellRight (.inr ⟨r.1.1, .inr ⟨bR r.1.1 - 1, by have := hbR r.1.1; omega⟩⟩))) := fun v => by
          rw [List.map_map, list_finRange_map_sum_local, ← (gpOrd (Inc src dst v)).sum_comp]
          rfl
        rw [Finset.sum_congr rfl fun v _ => hstep v, ← Fintype.sum_sigma',
          ← eInc.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Fintype.sum_bool, add_comm]; rfl
      have hsec3 :
          (((List.finRange mE).flatMap fun e =>
            ((List.finRange (bL e - 1)).map fun j =>
              (.cellRight (.inr ⟨e, .inl ⟨j.val, by omega⟩⟩),
               .cellLeft (.inr ⟨e, .inl ⟨j.val + 1, by omega⟩⟩))) ++
            (if x e then
              [(.cellRight (.inr ⟨e, .inl ⟨bL e - 1, by have := hbL e; omega⟩⟩),
                .cellLeft (.inr ⟨e, .inr ⟨0, hbR e⟩⟩))]
             else []) ++
            ((List.finRange (bR e - 1)).map fun j =>
              (.cellRight (.inr ⟨e, .inr ⟨j.val, by omega⟩⟩),
               .cellLeft (.inr ⟨e, .inr ⟨j.val + 1, by omega⟩⟩)))).map fun b =>
            netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl b.1) (mapPort (Equiv.refl (Fin N)) eCell fl b.2)).sum =
          ∑ e : Fin mE,
            ((∑ j : Fin (bL e - 1),
               netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inr ⟨e, .inl ⟨j.val, by omega⟩⟩)))
                 (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inr ⟨e, .inl ⟨j.val + 1, by omega⟩⟩)))) +
             (if x e then
               netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inr ⟨e, .inl ⟨bL e - 1, by have := hbL e; omega⟩⟩)))
                 (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inr ⟨e, .inr ⟨0, hbR e⟩⟩)))
              else 0) +
             (∑ j : Fin (bR e - 1),
               netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inr ⟨e, .inr ⟨j.val, by omega⟩⟩)))
                 (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inr ⟨e, .inr ⟨j.val + 1, by omega⟩⟩))))) := by
        rw [List.map_flatMap, list_flatMap_sum_local, list_finRange_map_sum_local]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, list_finRange_map_sum_local]
        congr 1; congr 1
        cases x e <;> simp
      rw [hsec1, hsec2, hsec3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by abel
    -- Evaluate RHS by decomposing `segOffset segs` per edge `e : Fin mE`
    have hRHS :
        (((segOffset segs).attach.flatMap fun ⟨sd, hsd⟩ =>
          have hb := segOffset_go_bounds_local 0 segs sd hsd
          segPortBonds N M sd.2 sd.1 (hval_segs sd.1 hb.1) (by omega)).map
          fun b => netBondOp b.1 b.2).sum =
        ∑ e : Fin mE,
          let off := edgeDiamOffset lenEdges e.val
          let m := (lenEdges[e.val]'e.isLt).2.2
          if x e then
            netBondOp (.center (src e)) (.cellLeft ⟨off, hM_ge e 0 (by have := hlen_sum e; omega)⟩) +
            (∑ k : Fin (m - 1),
              netBondOp (.cellRight ⟨off + k.val, hM_ge e k.val (by omega)⟩)
                (.cellLeft ⟨off + k.val + 1, hM_ge e (k.val + 1) (by omega)⟩)) +
            netBondOp (.cellRight ⟨off + (m - 1), hM_ge e (m - 1) (by have := hlen_sum e; omega)⟩) (.center (dst e))
          else
            (netBondOp (.center (src e)) (.cellLeft ⟨off, hM_ge e 0 (by have := hlen_sum e; omega)⟩) +
             ∑ k : Fin (a + bL e - 1),
               netBondOp (.cellRight ⟨off + k.val, hM_ge e k.val (by have := hlen_sum e; omega)⟩)
                 (.cellLeft ⟨off + k.val + 1, hM_ge e (k.val + 1) (by have := hlen_sum e; omega)⟩)) +
            (netBondOp (.center (dst e)) (.cellLeft ⟨off + (a + bL e), hM_ge e (a + bL e) (by have := hlen_sum e; omega)⟩) +
             ∑ k : Fin (a + bR e - 1),
               netBondOp (.cellRight ⟨off + (a + bL e) + k.val, by have := hM_ge e (a + bL e + k.val) (by have := hlen_sum e; omega); omega⟩)
                 (.cellLeft ⟨off + (a + bL e) + k.val + 1, by have := hM_ge e (a + bL e + k.val + 1) (by have := hlen_sum e; omega); omega⟩)) := by
      have hseg_eq : ∀ (xs : List (WireSeg × ℕ))
          (hxs : ∀ sd ∈ xs, sd.1 ∈ segs ∧ sd.2 + sd.1.len ≤ M),
          ((xs.attach.flatMap fun ⟨sd, hsd⟩ =>
            segPortBonds N M sd.2 sd.1 (hval_segs sd.1 (hxs sd hsd).1) (hxs sd hsd).2).map
            fun b => netBondOp b.1 b.2).sum =
          (xs.attach.map fun ⟨sd, hsd⟩ =>
            ((segPortBonds N M sd.2 sd.1 (hval_segs sd.1 (hxs sd hsd).1) (hxs sd hsd).2).map
              fun b => netBondOp b.1 b.2).sum).sum := fun xs hxs => by
        rw [List.map_flatMap, list_flatMap_sum_local]
      rw [hseg_eq (segOffset segs) (fun sd hsd => let hb := segOffset_go_bounds_local 0 segs sd hsd; ⟨hb.1, by omega⟩)]
      -- Rewrite `segOffset segs` using `hoff_eq` via a general list-sum equality on `segPortBonds`
      have h_unattach : ∀ (xs : List (WireSeg × ℕ)) (hxs : ∀ sd ∈ xs, sd.1 ∈ segs ∧ sd.2 + sd.1.len ≤ M),
          (xs.attach.map fun ⟨sd, hsd⟩ =>
            ((segPortBonds N M sd.2 sd.1 (hval_segs sd.1 (hxs sd hsd).1) (hxs sd hsd).2).map
              fun b => netBondOp b.1 b.2).sum).sum =
          (xs.map fun sd =>
            if h : sd.1 ∈ segs ∧ sd.2 + sd.1.len ≤ M then
              ((segPortBonds N M sd.2 sd.1 (hval_segs sd.1 h.1) h.2).map fun b => netBondOp b.1 b.2).sum
            else 0).sum := fun xs hxs => by
        induction xs with
        | nil => rfl
        | cons sd rest ih =>
          simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
          rw [dite_eq_left (hxs sd List.mem_cons_self)]
          congr 1
          exact ih fun x hx => hxs x (List.mem_cons_of_mem _ hx)
      rw [h_unattach (segOffset segs) (fun sd hsd => let hb := segOffset_go_bounds_local 0 segs sd hsd; ⟨hb.1, by omega⟩),
        hoff_eq, List.map_flatMap, list_flatMap_sum_local]
      have hrange_fin : (List.range mE).map (fun k =>
          ((segOffset.go (edgeDiamOffset lenEdges k) (subsetEdgeSegs lenEdges (List.range N) intact k)).map fun sd =>
            if h : sd.1 ∈ segs ∧ sd.2 + sd.1.len ≤ M then
              ((segPortBonds N M sd.2 sd.1 (hval_segs sd.1 h.1) h.2).map fun b => netBondOp b.1 b.2).sum
            else 0).sum) =
          (List.finRange mE).map fun e =>
          ((segOffset.go (edgeDiamOffset lenEdges e.val) (subsetEdgeSegs lenEdges (List.range N) intact e.val)).map fun sd =>
            if h : sd.1 ∈ segs ∧ sd.2 + sd.1.len ≤ M then
              ((segPortBonds N M sd.2 sd.1 (hval_segs sd.1 h.1) h.2).map fun b => netBondOp b.1 b.2).sum
            else 0).sum := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2; simp
      rw [hrange_fin, list_finRange_map_sum_local]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hhs := hedge_eq e.val e.isLt
      rw [hint e] at hhs
      have hmem_seg : ∀ s ∈ subsetEdgeSegs lenEdges (List.range N) intact e.val, s ∈ segs := fun s hs =>
        List.mem_flatMap.mpr ⟨e.val, List.mem_range.mpr e.isLt, hs⟩
      have hlen_e := hlen_sum e
      have hbLe := hbL e; have hbRe := hbR e
      cases hx : x e
      · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hhs ⊢
        have hc1 : cutHalfLen (lenEdges[e.val]'e.isLt).2.2 true = a + bL e := by
          dsimp [bL, cutHalfLen]; have := (hvalid _ (List.getElem_mem e.isLt)).2.2.2; omega
        have hc2 : cutHalfLen (lenEdges[e.val]'e.isLt).2.2 false = a + bR e := by
          dsimp [bR, cutHalfLen]; have := (hvalid _ (List.getElem_mem e.isLt)).2.2.2; omega
        rw [hc1, hc2] at hhs
        have hmem1 : WireSeg.half (lenEdges[e.val]'e.isLt).1 (a + bL e) ∈ segs :=
          hmem_seg _ (by rw [hhs]; exact List.mem_cons_self)
        have hmem2 : WireSeg.half (lenEdges[e.val]'e.isLt).2.1 (a + bR e) ∈ segs :=
          hmem_seg _ (by rw [hhs]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        have hbd1 : edgeDiamOffset lenEdges e.val + (a + bL e) ≤ M := by
          have := hM_ge e (a + bL e - 1) (by omega); omega
        have hbd2 : edgeDiamOffset lenEdges e.val + (a + bL e) + (a + bR e) ≤ M := by
          have := hM_ge e ((lenEdges[e.val]'e.isLt).2.2 - 1) (by omega); omega
        rw [hhs]
        simp only [segOffset.go, WireSeg.len, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [dite_eq_left (And.intro hmem1 hbd1), dite_eq_left (And.intro hmem2 hbd2)]
        simp only [segPortBonds, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, List.map_map, Function.comp_def, list_finRange_map_sum_local]
        rfl
      · simp only [hx, ↓reduceIte] at hhs ⊢
        have hmem1 : WireSeg.full (lenEdges[e.val]'e.isLt).1 (lenEdges[e.val]'e.isLt).2.1 (lenEdges[e.val]'e.isLt).2.2 ∈ segs :=
          hmem_seg _ (by rw [hhs]; exact List.mem_cons_self)
        have hbd1 : edgeDiamOffset lenEdges e.val + (lenEdges[e.val]'e.isLt).2.2 ≤ M := by
          have := hM_ge e ((lenEdges[e.val]'e.isLt).2.2 - 1) (by omega); omega
        rw [hhs]
        simp only [segOffset.go, WireSeg.len, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [dite_eq_left (And.intro hmem1 hbd1)]
        simp only [segPortBonds, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, List.map_map, Function.comp_def, list_finRange_map_sum_local]
        rfl
    -- Now compare LHS and RHS edge by edge!
    rw [hLHS, hRHS]
    refine Finset.sum_congr rfl fun e _ => ?_
    set off := edgeDiamOffset lenEdges e.val
    set m := (lenEdges[e.val]'e.isLt).2.2
    have hlen_e : a + bL e + bR e + a = m := hlen_sum e
    have hbLe := hbL e; have hbRe := hbR e
    -- Helper: `netBondOp (.cellLeft c₁) (.cellRight c₂) = netBondOp (.cellRight c₂) (.cellLeft c₁)`
    have hcomm_LR : ∀ c₁ c₂ : Fin M,
        netBondOp (NetPort.cellLeft (V := Fin N) c₁) (NetPort.cellRight c₂) =
        netBondOp (NetPort.cellRight c₂) (NetPort.cellLeft c₁) :=
      fun c₁ c₂ => netBondOp_comm (by simp)
    have hcomm_CR : ∀ (v : Fin N) (c : Fin M),
        netBondOp (NetPort.center v) (NetPort.cellRight c) =
        netBondOp (NetPort.cellRight c) (NetPort.center v) :=
      fun v c => netBondOp_comm (by simp)
    -- Helper: simplify `eCell` and `fl` on each of the 4 cell kinds of edge `e`:
    have heSrc : ∀ i : Fin a, eCell (.inl ⟨src e, ⟨(e, false), rfl⟩, i⟩) = ⟨off + i.val, hM_ge e i.val (by omega)⟩ :=
      fun _ => rfl
    have hflSrc : ∀ i : Fin a, fl (.inl ⟨src e, ⟨(e, false), rfl⟩, i⟩) = false := fun _ => rfl
    have heBL : ∀ j : Fin (bL e), eCell (.inr ⟨e, .inl j⟩) = ⟨off + (a + j.val), hM_ge e (a + j.val) (by omega)⟩ :=
      fun _ => rfl
    have hflBL : ∀ j : Fin (bL e), fl (.inr ⟨e, .inl j⟩) = false := fun _ => rfl
    cases hx : x e
    · -- Cut edge (`x e = false`): `dst` arm is unflipped at `off + a + bL ..`, `bR` is flipped & reversed!
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have heDst : ∀ i : Fin a, eCell (.inl ⟨dst e, ⟨(e, true), rfl⟩, i⟩) =
          ⟨off + (a + bL e + i.val), hM_ge e (a + bL e + i.val) (by omega)⟩ :=
        fun i => by simp only [eCell, Equiv.trans_apply, e1, e2, Equiv.coe_fn_mk, Equiv.ofBijective_apply, toFin, hx, Bool.false_eq_true, ↓reduceIte]; rfl
      have hflDst : ∀ i : Fin a, fl (.inl ⟨dst e, ⟨(e, true), rfl⟩, i⟩) = false :=
        fun i => by dsimp only [fl]; exact hx
      have heBR : ∀ j : Fin (bR e), eCell (.inr ⟨e, .inr j⟩) =
          ⟨off + (m - 1 - j.val), hM_ge e (m - 1 - j.val) (by omega)⟩ :=
        fun j => by simp only [eCell, Equiv.trans_apply, e1, e2, Equiv.coe_fn_mk, Equiv.ofBijective_apply, toFin, hx, Bool.false_eq_true, ↓reduceIte]; rfl
      have hflBR : ∀ j : Fin (bR e), fl (.inr ⟨e, .inr j⟩) = true :=
        fun j => by dsimp only [fl]; simp [hx]
      -- Simplify `mapPort` on all 8 pieces of LHS
      have h1 : netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.center (src e)))
          (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inl ⟨src e, ⟨(e, false), rfl⟩, ⟨0, ha⟩⟩))) =
          netBondOp (.center (src e)) (.cellLeft ⟨off, hM_ge e 0 (by omega)⟩) := by
        simp [mapPort, heSrc, hflSrc]
      have h2 : (∑ j : Fin (a - 1),
          netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inl ⟨src e, ⟨(e, false), rfl⟩, ⟨j.val, by omega⟩⟩)))
            (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inl ⟨src e, ⟨(e, false), rfl⟩, ⟨j.val + 1, by omega⟩⟩)))) =
          ∑ j : Fin (a - 1),
            netBondOp (.cellRight ⟨off + j.val, hM_ge e j.val (by omega)⟩)
              (.cellLeft ⟨off + j.val + 1, hM_ge e (j.val + 1) (by omega)⟩) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [mapPort, heSrc, hflSrc, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc]
      have h3 : netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inl ⟨src e, ⟨(e, false), rfl⟩, ⟨a - 1, by omega⟩⟩)))
          (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inr ⟨e, .inl ⟨0, hbL e⟩⟩))) =
          netBondOp (.cellRight ⟨off + (a - 1), hM_ge e (a - 1) (by omega)⟩)
            (.cellLeft ⟨off + (a - 1) + 1, hM_ge e (a - 1 + 1) (by omega)⟩) := by
        simp only [mapPort, heSrc, hflSrc, heBL, hflBL, Bool.false_eq_true, ↓reduceIte]
        congr 2; exact Fin.ext (by dsimp; omega)
      have h4 : (∑ j : Fin (bL e - 1),
          netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inr ⟨e, .inl ⟨j.val, by omega⟩⟩)))
            (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inr ⟨e, .inl ⟨j.val + 1, by omega⟩⟩)))) =
          ∑ j : Fin (bL e - 1),
            netBondOp (.cellRight ⟨off + (a + j.val), hM_ge e (a + j.val) (by omega)⟩)
              (.cellLeft ⟨off + (a + j.val) + 1, hM_ge e (a + j.val + 1) (by omega)⟩) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [mapPort, heBL, hflBL, Bool.false_eq_true, ↓reduceIte]
        exact congrArg (netBondOp _) (congrArg NetPort.cellLeft (Fin.ext (by dsimp; omega)))
      have h5 : netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.center (dst e)))
          (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inl ⟨dst e, ⟨(e, true), rfl⟩, ⟨0, ha⟩⟩))) =
          netBondOp (.center (dst e)) (.cellLeft ⟨off + (a + bL e), hM_ge e (a + bL e) (by omega)⟩) := by
        simp only [mapPort, heDst, hflDst, Bool.false_eq_true, ↓reduceIte, Equiv.refl_apply, add_zero]
      have h6 : (∑ j : Fin (a - 1),
          netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inl ⟨dst e, ⟨(e, true), rfl⟩, ⟨j.val, by omega⟩⟩)))
            (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inl ⟨dst e, ⟨(e, true), rfl⟩, ⟨j.val + 1, by omega⟩⟩)))) =
          ∑ j : Fin (a - 1),
            netBondOp (.cellRight ⟨off + (a + bL e) + j.val, by have := hM_ge e (a + bL e + j.val) (by omega); omega⟩)
              (.cellLeft ⟨off + (a + bL e) + j.val + 1, by have := hM_ge e (a + bL e + j.val + 1) (by omega); omega⟩) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [mapPort, heDst, hflDst, Bool.false_eq_true, ↓reduceIte]
        congr 1
        · congr 1; exact Fin.ext (by dsimp; omega)
        · congr 1; exact Fin.ext (by dsimp; omega)
      have h7 : netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inl ⟨dst e, ⟨(e, true), rfl⟩, ⟨a - 1, by omega⟩⟩)))
          (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inr ⟨e, .inr ⟨bR e - 1, by omega⟩⟩))) =
          netBondOp (.cellRight ⟨off + (a + bL e) + (a - 1), by have := hM_ge e (a + bL e + (a - 1)) (by omega); omega⟩)
            (.cellLeft ⟨off + (a + bL e) + (a - 1) + 1, by have := hM_ge e (a + bL e + (a - 1) + 1) (by omega); omega⟩) := by
        simp only [mapPort, heDst, hflDst, heBR, hflBR, Bool.false_eq_true, ↓reduceIte]
        congr 1
        · congr 1; exact Fin.ext (by dsimp; omega)
        · congr 1; exact Fin.ext (by dsimp; omega)
      have h8 : (∑ j : Fin (bR e - 1),
          netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inr ⟨e, .inr ⟨j.val, by omega⟩⟩)))
            (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inr ⟨e, .inr ⟨j.val + 1, by omega⟩⟩)))) =
          ∑ j : Fin (bR e - 1),
            netBondOp (.cellRight ⟨off + (a + bL e) + (a + j.val), by have := hM_ge e (a + bL e + (a + j.val)) (by omega); omega⟩)
              (.cellLeft ⟨off + (a + bL e) + (a + j.val) + 1, by have := hM_ge e (a + bL e + (a + j.val) + 1) (by omega); omega⟩) := by
        rw [fin_sum_rev_local (bR e - 1)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [mapPort, heBR, hflBR, ↓reduceIte]
        rw [hcomm_LR]
        congr 1
        · congr 1; exact Fin.ext (by dsimp; omega)
        · congr 1; exact Fin.ext (by dsimp; omega)
      rw [h1, h2, h3, h4, h5, h6, h7, h8]
      -- Split the two RHS `Fin` sums at `a - 1` and `1`
      have hsplitL : (∑ k : Fin (a + bL e - 1),
          netBondOp (NetPort.cellRight (V := Fin N) (C := Fin M) ⟨off + k.val, hM_ge e k.val (by omega)⟩)
            (NetPort.cellLeft (V := Fin N) (C := Fin M) ⟨off + k.val + 1, hM_ge e (k.val + 1) (by omega)⟩)) =
          (∑ j : Fin (a - 1),
            netBondOp (NetPort.cellRight (V := Fin N) (C := Fin M) ⟨off + j.val, hM_ge e j.val (by omega)⟩)
              (NetPort.cellLeft (V := Fin N) (C := Fin M) ⟨off + j.val + 1, hM_ge e (j.val + 1) (by omega)⟩)) +
          netBondOp (NetPort.cellRight (V := Fin N) (C := Fin M) ⟨off + (a - 1), hM_ge e (a - 1) (by omega)⟩)
            (NetPort.cellLeft (V := Fin N) (C := Fin M) ⟨off + (a - 1) + 1, hM_ge e (a - 1 + 1) (by omega)⟩) +
          (∑ j : Fin (bL e - 1),
            netBondOp (NetPort.cellRight (V := Fin N) (C := Fin M) ⟨off + (a + j.val), hM_ge e (a + j.val) (by omega)⟩)
              (NetPort.cellLeft (V := Fin N) (C := Fin M) ⟨off + (a + j.val) + 1, hM_ge e (a + j.val + 1) (by omega)⟩)) := by
        have hlenL : a + bL e - 1 = (a - 1) + 1 + (bL e - 1) := by omega
        let f : Fin (a + bL e - 1) → Matrix (CellNetIdx (Fin N) (Fin M)) _ ℂ := fun k =>
          netBondOp (.cellRight ⟨off + k.val, hM_ge e k.val (by omega)⟩)
            (.cellLeft ⟨off + k.val + 1, hM_ge e (k.val + 1) (by omega)⟩)
        change ∑ k : Fin (a + bL e - 1), f k = _
        rw [fin_sum_split3 hlenL f]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl rfl) (Finset.sum_congr rfl fun j _ => ?_)
        exact congrArg₂ netBondOp
          (congrArg NetPort.cellRight (Fin.ext (by dsimp; omega)))
          (congrArg NetPort.cellLeft (Fin.ext (by dsimp; omega)))
      have hsplitR : (∑ k : Fin (a + bR e - 1),
          netBondOp (NetPort.cellRight (V := Fin N) (C := Fin M) ⟨off + (a + bL e) + k.val, by have := hM_ge e (a + bL e + k.val) (by omega); omega⟩)
            (NetPort.cellLeft (V := Fin N) (C := Fin M) ⟨off + (a + bL e) + k.val + 1, by have := hM_ge e (a + bL e + k.val + 1) (by omega); omega⟩)) =
          (∑ j : Fin (a - 1),
            netBondOp (NetPort.cellRight (V := Fin N) (C := Fin M) ⟨off + (a + bL e) + j.val, by have := hM_ge e (a + bL e + j.val) (by omega); omega⟩)
              (NetPort.cellLeft (V := Fin N) (C := Fin M) ⟨off + (a + bL e) + j.val + 1, by have := hM_ge e (a + bL e + j.val + 1) (by omega); omega⟩)) +
          netBondOp (NetPort.cellRight (V := Fin N) (C := Fin M) ⟨off + (a + bL e) + (a - 1), by have := hM_ge e (a + bL e + (a - 1)) (by omega); omega⟩)
            (NetPort.cellLeft (V := Fin N) (C := Fin M) ⟨off + (a + bL e) + (a - 1) + 1, by have := hM_ge e (a + bL e + (a - 1) + 1) (by omega); omega⟩) +
          (∑ j : Fin (bR e - 1),
            netBondOp (NetPort.cellRight (V := Fin N) (C := Fin M) ⟨off + (a + bL e) + (a + j.val), by have := hM_ge e (a + bL e + (a + j.val)) (by omega); omega⟩)
              (NetPort.cellLeft (V := Fin N) (C := Fin M) ⟨off + (a + bL e) + (a + j.val) + 1, by have := hM_ge e (a + bL e + (a + j.val) + 1) (by omega); omega⟩)) := by
        have hlenR : a + bR e - 1 = (a - 1) + 1 + (bR e - 1) := by omega
        let f : Fin (a + bR e - 1) → Matrix (CellNetIdx (Fin N) (Fin M)) _ ℂ := fun k =>
          netBondOp (.cellRight ⟨off + (a + bL e) + k.val, by have := hM_ge e (a + bL e + k.val) (by omega); omega⟩)
            (.cellLeft ⟨off + (a + bL e) + k.val + 1, by have := hM_ge e (a + bL e + k.val + 1) (by omega); omega⟩)
        change ∑ k : Fin (a + bR e - 1), f k = _
        rw [fin_sum_split3 hlenR f]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl rfl) (Finset.sum_congr rfl fun j _ => ?_)
        exact congrArg₂ netBondOp
          (congrArg NetPort.cellRight (Fin.ext (by dsimp; omega)))
          (congrArg NetPort.cellLeft (Fin.ext (by dsimp; omega)))
      rw [hsplitL, hsplitR]; abel
    · -- Intact edge (`x e = true`): `bR` is unflipped at `off + a + bL ..`, `dst` arm is flipped & reversed!
      simp only [↓reduceIte]
      have heDst : ∀ i : Fin a, eCell (.inl ⟨dst e, ⟨(e, true), rfl⟩, i⟩) =
          ⟨off + (m - 1 - i.val), hM_ge e (m - 1 - i.val) (by omega)⟩ :=
        fun i => by simp only [eCell, Equiv.trans_apply, e1, e2, Equiv.coe_fn_mk, Equiv.ofBijective_apply, toFin, hx, ↓reduceIte]; rfl
      have hflDst : ∀ i : Fin a, fl (.inl ⟨dst e, ⟨(e, true), rfl⟩, i⟩) = true :=
        fun i => by dsimp only [fl]; exact hx
      have heBR : ∀ j : Fin (bR e), eCell (.inr ⟨e, .inr j⟩) =
          ⟨off + (a + bL e + j.val), hM_ge e (a + bL e + j.val) (by omega)⟩ :=
        fun j => by simp only [eCell, Equiv.trans_apply, e1, e2, Equiv.coe_fn_mk, Equiv.ofBijective_apply, toFin, hx, ↓reduceIte]; rfl
      have hflBR : ∀ j : Fin (bR e), fl (.inr ⟨e, .inr j⟩) = false :=
        fun j => by dsimp only [fl]; simp [hx]
      have h1 : netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.center (src e)))
          (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inl ⟨src e, ⟨(e, false), rfl⟩, ⟨0, ha⟩⟩))) =
          netBondOp (.center (src e)) (.cellLeft ⟨off, hM_ge e 0 (by omega)⟩) := by
        simp [mapPort, heSrc, hflSrc]
      have h2 : (∑ j : Fin (a - 1),
          netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inl ⟨src e, ⟨(e, false), rfl⟩, ⟨j.val, by omega⟩⟩)))
            (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inl ⟨src e, ⟨(e, false), rfl⟩, ⟨j.val + 1, by omega⟩⟩)))) =
          ∑ j : Fin (a - 1),
            netBondOp (.cellRight ⟨off + j.val, hM_ge e j.val (by omega)⟩)
              (.cellLeft ⟨off + j.val + 1, hM_ge e (j.val + 1) (by omega)⟩) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [mapPort, heSrc, hflSrc, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc]
      have h3 : netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inl ⟨src e, ⟨(e, false), rfl⟩, ⟨a - 1, by omega⟩⟩)))
          (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inr ⟨e, .inl ⟨0, hbL e⟩⟩))) =
          netBondOp (.cellRight ⟨off + (a - 1), hM_ge e (a - 1) (by omega)⟩)
            (.cellLeft ⟨off + (a - 1) + 1, hM_ge e (a - 1 + 1) (by omega)⟩) := by
        simp only [mapPort, heSrc, hflSrc, heBL, hflBL, Bool.false_eq_true, ↓reduceIte]
        congr 2; exact Fin.ext (by dsimp; omega)
      have h4 : (∑ j : Fin (bL e - 1),
          netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inr ⟨e, .inl ⟨j.val, by omega⟩⟩)))
            (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inr ⟨e, .inl ⟨j.val + 1, by omega⟩⟩)))) =
          ∑ j : Fin (bL e - 1),
            netBondOp (.cellRight ⟨off + (a + j.val), hM_ge e (a + j.val) (by omega)⟩)
              (.cellLeft ⟨off + (a + j.val) + 1, hM_ge e (a + j.val + 1) (by omega)⟩) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [mapPort, heBL, hflBL, Bool.false_eq_true, ↓reduceIte]
        exact congrArg (netBondOp _) (congrArg NetPort.cellLeft (Fin.ext (by dsimp; omega)))
      have hmid : netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inr ⟨e, .inl ⟨bL e - 1, by omega⟩⟩)))
          (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inr ⟨e, .inr ⟨0, hbR e⟩⟩))) =
          netBondOp (.cellRight ⟨off + (a + bL e - 1), hM_ge e (a + bL e - 1) (by omega)⟩)
            (.cellLeft ⟨off + (a + bL e - 1) + 1, hM_ge e (a + bL e - 1 + 1) (by omega)⟩) := by
        simp only [mapPort, heBL, hflBL, heBR, hflBR, Bool.false_eq_true, ↓reduceIte]
        congr 1
        · congr 1; exact Fin.ext (by dsimp; omega)
        · congr 1; exact Fin.ext (by dsimp; omega)
      have h6 : (∑ j : Fin (bR e - 1),
          netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inr ⟨e, .inr ⟨j.val, by omega⟩⟩)))
            (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inr ⟨e, .inr ⟨j.val + 1, by omega⟩⟩)))) =
          ∑ j : Fin (bR e - 1),
            netBondOp (.cellRight ⟨off + (a + bL e + j.val), hM_ge e (a + bL e + j.val) (by omega)⟩)
              (.cellLeft ⟨off + (a + bL e + j.val) + 1, hM_ge e (a + bL e + j.val + 1) (by omega)⟩) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [mapPort, heBR, hflBR, Bool.false_eq_true, ↓reduceIte]
        exact congrArg (netBondOp _) (congrArg NetPort.cellLeft (Fin.ext (by dsimp; omega)))
      have h7 : netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inl ⟨dst e, ⟨(e, true), rfl⟩, ⟨a - 1, by omega⟩⟩)))
          (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inr ⟨e, .inr ⟨bR e - 1, by omega⟩⟩))) =
          netBondOp (.cellRight ⟨off + (a + bL e + bR e - 1), hM_ge e (a + bL e + bR e - 1) (by omega)⟩)
            (.cellLeft ⟨off + (a + bL e + bR e - 1) + 1, hM_ge e (a + bL e + bR e - 1 + 1) (by omega)⟩) := by
        simp only [mapPort, heDst, hflDst, heBR, hflBR, Bool.false_eq_true, ↓reduceIte]
        rw [hcomm_LR]
        congr 1
        · congr 1; exact Fin.ext (by dsimp; omega)
        · congr 1; exact Fin.ext (by dsimp; omega)
      have h8 : (∑ j : Fin (a - 1),
          netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.cellRight (.inl ⟨dst e, ⟨(e, true), rfl⟩, ⟨j.val, by omega⟩⟩)))
            (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inl ⟨dst e, ⟨(e, true), rfl⟩, ⟨j.val + 1, by omega⟩⟩)))) =
          ∑ j : Fin (a - 1),
            netBondOp (.cellRight ⟨off + (a + bL e + bR e + j.val), hM_ge e (a + bL e + bR e + j.val) (by omega)⟩)
              (.cellLeft ⟨off + (a + bL e + bR e + j.val) + 1, hM_ge e (a + bL e + bR e + j.val + 1) (by omega)⟩) := by
        rw [fin_sum_rev_local (a - 1)]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [mapPort, heDst, hflDst, ↓reduceIte]
        rw [hcomm_LR]
        congr 1
        · congr 1; exact Fin.ext (by dsimp; omega)
        · congr 1; exact Fin.ext (by dsimp; omega)
      have h9 : netBondOp (mapPort (Equiv.refl (Fin N)) eCell fl (.center (dst e)))
          (mapPort (Equiv.refl (Fin N)) eCell fl (.cellLeft (.inl ⟨dst e, ⟨(e, true), rfl⟩, ⟨0, ha⟩⟩))) =
          netBondOp (.cellRight ⟨off + (m - 1), hM_ge e (m - 1) (by omega)⟩) (.center (dst e)) := by
        simp only [mapPort, heDst, hflDst, ↓reduceIte, Equiv.refl_apply, Nat.sub_zero]
        exact hcomm_CR _ _
      rw [h1, h2, h3, h4, hmid, h6, h7, h8, h9]
      -- Split `∑ k : Fin (m - 1)` into `(a - 1) + 1 + (bL e - 1) + 1 + (bR e - 1) + 1 + (a - 1)`!
      have hsplit : (∑ k : Fin (m - 1),
          netBondOp (NetPort.cellRight (V := Fin N) (C := Fin M) ⟨off + k.val, hM_ge e k.val (by omega)⟩)
            (NetPort.cellLeft (V := Fin N) (C := Fin M) ⟨off + k.val + 1, hM_ge e (k.val + 1) (by omega)⟩)) =
          (∑ j : Fin (a - 1),
            netBondOp (NetPort.cellRight (V := Fin N) (C := Fin M) ⟨off + j.val, hM_ge e j.val (by omega)⟩)
              (NetPort.cellLeft (V := Fin N) (C := Fin M) ⟨off + j.val + 1, hM_ge e (j.val + 1) (by omega)⟩)) +
          netBondOp (NetPort.cellRight (V := Fin N) (C := Fin M) ⟨off + (a - 1), hM_ge e (a - 1) (by omega)⟩)
            (NetPort.cellLeft (V := Fin N) (C := Fin M) ⟨off + (a - 1) + 1, hM_ge e (a - 1 + 1) (by omega)⟩) +
          (∑ j : Fin (bL e - 1),
            netBondOp (NetPort.cellRight (V := Fin N) (C := Fin M) ⟨off + (a + j.val), hM_ge e (a + j.val) (by omega)⟩)
              (NetPort.cellLeft (V := Fin N) (C := Fin M) ⟨off + (a + j.val) + 1, hM_ge e (a + j.val + 1) (by omega)⟩)) +
          netBondOp (NetPort.cellRight (V := Fin N) (C := Fin M) ⟨off + (a + bL e - 1), hM_ge e (a + bL e - 1) (by omega)⟩)
            (NetPort.cellLeft (V := Fin N) (C := Fin M) ⟨off + (a + bL e - 1) + 1, hM_ge e (a + bL e - 1 + 1) (by omega)⟩) +
          (∑ j : Fin (bR e - 1),
            netBondOp (NetPort.cellRight (V := Fin N) (C := Fin M) ⟨off + (a + bL e + j.val), hM_ge e (a + bL e + j.val) (by omega)⟩)
              (NetPort.cellLeft (V := Fin N) (C := Fin M) ⟨off + (a + bL e + j.val) + 1, hM_ge e (a + bL e + j.val + 1) (by omega)⟩)) +
          netBondOp (NetPort.cellRight (V := Fin N) (C := Fin M) ⟨off + (a + bL e + bR e - 1), hM_ge e (a + bL e + bR e - 1) (by omega)⟩)
            (NetPort.cellLeft (V := Fin N) (C := Fin M) ⟨off + (a + bL e + bR e - 1) + 1, hM_ge e (a + bL e + bR e - 1 + 1) (by omega)⟩) +
          (∑ j : Fin (a - 1),
            netBondOp (NetPort.cellRight (V := Fin N) (C := Fin M) ⟨off + (a + bL e + bR e + j.val), hM_ge e (a + bL e + bR e + j.val) (by omega)⟩)
              (NetPort.cellLeft (V := Fin N) (C := Fin M) ⟨off + (a + bL e + bR e + j.val) + 1, hM_ge e (a + bL e + bR e + j.val + 1) (by omega)⟩)) := by
        have hlen_m : m - 1 = (a - 1) + 1 + (bL e - 1) + 1 + (bR e - 1) + 1 + (a - 1) := by omega
        let f : Fin (m - 1) → Matrix (CellNetIdx (Fin N) (Fin M)) _ ℂ := fun k =>
          netBondOp (.cellRight ⟨off + k.val, hM_ge e k.val (by omega)⟩)
            (.cellLeft ⟨off + k.val + 1, hM_ge e (k.val + 1) (by omega)⟩)
        change ∑ k : Fin (m - 1), f k = _
        rw [fin_sum_split7 hlen_m f]
        refine congrArg₂ (· + ·)
          (congrArg₂ (· + ·)
            (congrArg₂ (· + ·)
              (congrArg₂ (· + ·)
                (congrArg₂ (· + ·)
                  (congrArg₂ (· + ·) rfl rfl)
                  (Finset.sum_congr rfl fun j _ =>
                    congrArg₂ netBondOp (congrArg NetPort.cellRight (Fin.ext (by dsimp; omega)))
                      (congrArg NetPort.cellLeft (Fin.ext (by dsimp; omega)))))
                (congrArg₂ netBondOp (congrArg NetPort.cellRight (Fin.ext (by dsimp; omega)))
                  (congrArg NetPort.cellLeft (Fin.ext (by dsimp; omega)))))
              (Finset.sum_congr rfl fun j _ =>
                congrArg₂ netBondOp (congrArg NetPort.cellRight (Fin.ext (by dsimp; omega)))
                  (congrArg NetPort.cellLeft (Fin.ext (by dsimp; omega)))))
            (congrArg₂ netBondOp (congrArg NetPort.cellRight (Fin.ext (by dsimp; omega)))
              (congrArg NetPort.cellLeft (Fin.ext (by dsimp; omega)))))
          (Finset.sum_congr rfl fun j _ =>
            congrArg₂ netBondOp (congrArg NetPort.cellRight (Fin.ext (by dsimp; omega)))
              (congrArg NetPort.cellLeft (Fin.ext (by dsimp; omega))))
      rw [hsplit]; abel
  -- Step 4: Conclude Hamiltonian & Pauli-string conjugation!
  refine ⟨U, hU1, hU2, ?_, ?_⟩
  · have hW₂H : W₂ * cellNetHamOf (Fin N) (StarGraphCell src dst a bL bR)
        (starGraphBonds src dst a ha bL bR hbL hbR x) * W₂ᴴ =
        (compCellNetHam (componentOfSegs N segs hval_segs) (segsSiteEquiv N segs) :
          Matrix (CellNetIdx (Fin N) (Fin M)) (CellNetIdx (Fin N) (Fin M)) ℂ) := by
      have hcs : (compCellNetHam (componentOfSegs N segs hval_segs) (segsSiteEquiv N segs) :
          Matrix (CellNetIdx (Fin N) (Fin M)) (CellNetIdx (Fin N) (Fin M)) ℂ) =
          cellNetHamOf (Fin N) (Fin M)
            ((segOffset segs).attach.flatMap fun ⟨sd, hsd⟩ =>
              have hb := segOffset_go_bounds_local 0 segs sd hsd
              segPortBonds N M sd.2 sd.1 (hval_segs sd.1 hb.1) (by omega)) :=
        compSegs_eq_cellNetHamOf N segs hval_segs
      exact (cellNetUnitary_conj_cellNetHamOf (Equiv.refl (Fin N)) eCell fl _ _ hbond_eq).trans hcs.symm
    dsimp only [U, segsActHam]
    rw [conjTranspose_mul, conjTranspose_mul]
    set H_comp : Matrix (CellNetIdx (Fin N) (Fin M)) (CellNetIdx (Fin N) (Fin M)) ℂ :=
      compCellNetHam (componentOfSegs N segs hval_segs) (segsSiteEquiv N segs)
    calc W₃ * W₂ * W₁ * graphNetHam (fun v => starPiece (Inc src dst v) a ha) bL bR hbL hbR x * (W₁ᴴ * (W₂ᴴ * W₃ᴴ))
        = W₃ * (W₂ * (W₁ * graphNetHam (fun v => starPiece (Inc src dst v) a ha) bL bR hbL hbR x * W₁ᴴ) * W₂ᴴ) * W₃ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = W₃ * H_comp * W₃ᴴ := by
            rw [hW₁H, hW₂H]
  · intro P
    dsimp only [U, starCenterPauli]
    rw [conjTranspose_mul, conjTranspose_mul]
    calc W₃ * W₂ * W₁ *
            (piKronDep (κ := fun v => StarIdx (Inc src dst v) a) (fun v => pauli1 (P v) ⊗ₖ 1) ⊗ₖ
              (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) * (W₁ᴴ * (W₂ᴴ * W₃ᴴ))
        = W₃ * (W₂ * (W₁ * (piKronDep (κ := fun v => StarIdx (Inc src dst v) a) (fun v => pauli1 (P v) ⊗ₖ 1) ⊗ₖ
              (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ)) * W₁ᴴ) * W₂ᴴ) * W₃ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = W₃ * (genPiKron (κ := fun _ : Fin N => Fin 2) (fun v => pauli1 (P v)) ⊗ₖ
            (1 : Matrix (Fin M → CellIdx) (Fin M → CellIdx) ℂ)) * W₃ᴴ := by
            rw [hW₁X (fun v => pauli1 (P v)), cellNetUnitary_conj_centerKron]; rfl
      _ = pauliStr N P ⊗ₖ (1 : Matrix (Fin M → CellIdx) (Fin M → CellIdx) ℂ) :=
            bitsPermMat_conj_pauliStr N (Fin M) P

open Classical in
/-- **Direct One-Copy & Two-Copy Contraction Limits for `segsActHam` of `subsetSegs`**:
    Combines `starGraphNet_equiv_subsetSegs` with `tendsto_graphNet_oneCopy` / `tendsto_graphNet_twoCopy`
    and `trace_hermExp_mul_conj_unitary` / `trace_hermExp_twoCopy_conj_unitary`! -/
theorem tendsto_subsetSegs_full {N : ℕ} (lenEdges : List (ℕ × ℕ × ℕ))
    (a : ℕ) (ha : 1 ≤ a)
    (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ 2 * a + 2 ≤ e.2.2)
    (x : Fin lenEdges.length → Bool) (intact : List ℕ)
    (hint : ∀ e : Fin lenEdges.length, intact.contains e.val = x e)
    (t : ℝ) (ht : 0 ≤ t) :
    let mE := lenEdges.length
    let src : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩
    let dst : Fin mE → Fin N := fun e => ⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩
    let bL : Fin mE → ℕ := fun e => cutHalfLen (lenEdges[e.val]'e.isLt).2.2 true - a
    let bR : Fin mE → ℕ := fun e => cutHalfLen (lenEdges[e.val]'e.isLt).2.2 false - a
    let segs := subsetSegs lenEdges (List.range N) intact
    have hval_segs : ValidSegs N segs := by
      have h := subsetSegs_valid (edges := lenEdges) (verts := List.range N) (intact := intact)
        (fun e he => ⟨(hvalid e he).2.2.1, by have := (hvalid e he).2.2.2; omega⟩)
      simpa [List.length_range] using h
    let H := segsActHam N segs hval_segs
    have hH : H.IsHermitian := segsActHam_isHermitian N segs hval_segs
    (∀ P : Fin N → Fin 4,
      Filter.Tendsto (fun s : ℕ =>
        NetworkContraction.contractNet src dst
          (fun v => gpVec (starPiece (Inc src dst v) a ha) (starCenterPauli (Inc src dst v) a (P v)) s t)
          (graphWireMat bL bR x s t))
        Filter.atTop
        (nhds ((hermExp hH t *
          (pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
            (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))).trace))) ∧
    (∀ P : Fin N → Fin 4,
      Filter.Tendsto (fun s : ℕ =>
        NetworkContraction.contractNet src dst
          (fun v => gpVec2 (starPiece (Inc src dst v) a ha) (starCenterPauli (Inc src dst v) a (P v)) s t)
          (graphWireMat bL bR x (2 * s) (2 * t)))
        Filter.atTop
        (nhds ((hermExp hH t *
          (pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
            (Fin (segsTotalDiamonds segs) → CellIdx) ℂ)) *
          hermExp hH t *
          (pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
            (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))).trace))) := by
  intro mE src dst bL bR segs hval_segs H hH
  have hbL : ∀ e, 1 ≤ bL e := fun e => by
    have h := (hvalid _ (List.getElem_mem e.isLt)).2.2.2; dsimp [bL, cutHalfLen]; omega
  have hbR : ∀ e, 1 ≤ bR e := fun e => by
    have h := (hvalid _ (List.getElem_mem e.isLt)).2.2.2; dsimp [bR, cutHalfLen]; omega
  obtain ⟨U, hU1, hU2, hUH, hUP⟩ := starGraphNet_equiv_subsetSegs lenEdges a ha hvalid x intact hint
  have hHg := graphNetHam_isHermitian (fun v => starPiece (Inc src dst v) a ha) bL bR hbL hbR x
  have h1_br : @OfNat.ofNat (Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) 1
      (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _)) =
      (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) := matrix_one_congr_decEq _ _
  have hE := hermExp_congr_decEq
    (Classical.decEq (GraphNetIdx (fun v => StarIdx (Inc src dst v) a) bL bR))
    (@instDecidableEqProd _ _ Fintype.decidablePiFintype Fintype.decidablePiFintype) hHg t
  constructor
  · intro P
    have ht1 := tendsto_graphNet_oneCopy (fun v => starPiece (Inc src dst v) a ha) bL bR hbL hbR x
      (fun v => starCenterPauli (Inc src dst v) a (P v)) ht
    have heq := trace_hermExp_mul_conj_unitary hHg hH U hU1 hU2 hUH
      (piKronDep (κ := fun v => StarIdx (Inc src dst v) a) (fun v => starCenterPauli (Inc src dst v) a (P v)) ⊗ₖ
        (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ))
      (pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
        (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))
      (hUP P) t
    have htr :
        (hermExp hH t *
          (pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
            (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))).trace =
        ((piKronDep (κ := fun v => StarIdx (Inc src dst v) a) (fun v => starCenterPauli (Inc src dst v) a (P v)) ⊗ₖ
          @OfNat.ofNat (Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) 1
            (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _))) *
          @hermExp (GraphNetIdx (fun v => StarIdx (Inc src dst v) a) bL bR) _
            (@instDecidableEqProd _ _ Fintype.decidablePiFintype Fintype.decidablePiFintype) _ hHg t).trace := by
      rw [heq, Matrix.trace_mul_comm]
      exact congrArg Matrix.trace (congrArg₂ (· * ·) (congrArg (_ ⊗ₖ ·) h1_br.symm) hE)
    rw [htr]
    exact ht1
  · intro P
    have ht2 := tendsto_graphNet_twoCopy (fun v => starPiece (Inc src dst v) a ha) bL bR hbL hbR x
      (fun v => starCenterPauli (Inc src dst v) a (P v)) ht
    have heq := trace_hermExp_twoCopy_conj_unitary hHg hH U hU1 hU2 hUH
      (piKronDep (κ := fun v => StarIdx (Inc src dst v) a) (fun v => starCenterPauli (Inc src dst v) a (P v)) ⊗ₖ
        (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ))
      (piKronDep (κ := fun v => StarIdx (Inc src dst v) a) (fun v => starCenterPauli (Inc src dst v) a (P v)) ⊗ₖ
        (1 : Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ))
      (pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
        (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))
      (pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
        (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))
      (hUP P) (hUP P) t
    have htr :
        (hermExp hH t *
          (pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
            (Fin (segsTotalDiamonds segs) → CellIdx) ℂ)) *
          hermExp hH t *
          (pauliStr N P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs) → CellIdx)
            (Fin (segsTotalDiamonds segs) → CellIdx) ℂ))).trace =
        (@hermExp (GraphNetIdx (fun v => StarIdx (Inc src dst v) a) bL bR) _
            (@instDecidableEqProd _ _ Fintype.decidablePiFintype Fintype.decidablePiFintype) _ hHg t *
          (piKronDep (κ := fun v => StarIdx (Inc src dst v) a) (fun v => starCenterPauli (Inc src dst v) a (P v)) ⊗ₖ
            @OfNat.ofNat (Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) 1
              (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _))) *
          @hermExp (GraphNetIdx (fun v => StarIdx (Inc src dst v) a) bL bR) _
            (@instDecidableEqProd _ _ Fintype.decidablePiFintype Fintype.decidablePiFintype) _ hHg t *
          (piKronDep (κ := fun v => StarIdx (Inc src dst v) a) (fun v => starCenterPauli (Inc src dst v) a (P v)) ⊗ₖ
            @OfNat.ofNat (Matrix (BridgeIdx bL bR) (BridgeIdx bL bR) ℂ) 1
              (@One.toOfNat1 _ (@Matrix.one _ ℂ Fintype.decidablePiFintype _ _)))).trace := by
      rw [heq]
      exact congrArg Matrix.trace
        (congrArg₂ (· * ·)
          (congrArg₂ (· * ·)
            (congrArg₂ (· * ·) hE (congrArg (_ ⊗ₖ ·) h1_br.symm)) hE)
          (congrArg (_ ⊗ₖ ·) h1_br.symm))
    rw [htr]
    exact ht2

/-! ### Part 3D Block 2: Spectral Unitary/Kronecker Corollaries, `subsetSegs` Permutation & Disjoint Splitting, `pairSegs`, and `DWNetwork` Ground-Energy Bridge -/

private lemma star_mulVec_local {γ δ : Type*} [Fintype γ] [Fintype δ]
    (M : Matrix δ γ ℂ) (v : γ → ℂ) :
    star (M *ᵥ v) = star v ᵥ* Mᴴ := by
  ext j; simp [vecMul, mulVec, dotProduct, conjTranspose_apply, mul_comm]

private lemma trace_kronecker_local {γ δ : Type*} [Fintype γ] [Fintype δ]
    (A : Matrix γ γ ℂ) (B : Matrix δ δ ℂ) :
    (A ⊗ₖ B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]

/-- Functional calculus of a real diagonal matrix is diagonal with `f` applied entrywise. -/
lemma hermFunGen_diagonal {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℝ) (f : ℝ → ℝ) :
    have hD : (Matrix.diagonal (fun i => ((d i : ℝ) : ℂ))).IsHermitian := by
      ext i j; by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    hermFunGen hD f = Matrix.diagonal (fun i => ((f (d i) : ℝ) : ℂ)) := by
  intro hD
  set U : Matrix α α ℂ := (hD.eigenvectorUnitary : Matrix α α ℂ)
  have hU1 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hD.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hD.eigenvectorUnitary
  have hcomm : Matrix.diagonal (fun j => ((hD.eigenvalues j : ℝ) : ℂ)) * Uᴴ =
      Uᴴ * Matrix.diagonal (fun k => ((d k : ℝ) : ℂ)) := by
    have h1 := congrArg (Uᴴ * ·) (herm_spectral_decomp hD)
    change Uᴴ * Matrix.diagonal (fun k => ((d k : ℝ) : ℂ)) =
      Uᴴ * (U * Matrix.diagonal (fun j => ((hD.eigenvalues j : ℝ) : ℂ)) * Uᴴ) at h1
    simp only [← Matrix.mul_assoc, hU2, Matrix.one_mul] at h1
    exact h1.symm
  have hcomm_f : Matrix.diagonal (fun j => ((f (hD.eigenvalues j) : ℝ) : ℂ)) * Uᴴ =
      Uᴴ * Matrix.diagonal (fun k => ((f (d k) : ℝ) : ℂ)) := by
    ext j k
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hij := congrFun (congrFun hcomm j) k
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    by_cases heq : hD.eigenvalues j = d k
    · rw [heq, mul_comm]
    · have hne : ((hD.eigenvalues j : ℝ) : ℂ) - ((d k : ℝ) : ℂ) ≠ 0 := by
        intro h; exact heq (Complex.ofReal_inj.mp (sub_eq_zero.mp h))
      have hzero : Uᴴ j k = 0 := by
        have hfac : (((hD.eigenvalues j : ℝ) : ℂ) - ((d k : ℝ) : ℂ)) * Uᴴ j k = 0 := by
          linear_combination hij
        exact (mul_eq_zero.mp hfac).resolve_left hne
      rw [hzero, mul_zero, zero_mul]
  unfold hermFunGen
  change U * Matrix.diagonal (fun j => ((f (hD.eigenvalues j) : ℝ) : ℂ)) * Uᴴ = _
  rw [Matrix.mul_assoc, hcomm_f, ← Matrix.mul_assoc, hU1, Matrix.one_mul]

/-- Unitary conjugation preserves `hermGroundEnergy`. -/
lemma hermGroundEnergy_conj_unitary {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {H₁ : Matrix α α ℂ} {H₂ : Matrix β β ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (U : Matrix β α ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (hconj : U * H₁ * Uᴴ = H₂) :
    hermGroundEnergy hH₂ = hermGroundEnergy hH₁ := by
  have hnorm_U : ∀ v : α → ℂ, normSqG (U *ᵥ v) = normSqG v := fun v => by
    rw [← normSqG_eq_dotProduct_re, ← normSqG_eq_dotProduct_re]
    have hdot : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
      rw [star_mulVec_local, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
    exact congrArg Complex.re hdot
  have hnorm_Uh : ∀ w : β → ℂ, normSqG (Uᴴ *ᵥ w) = normSqG w := fun w => by
    rw [← normSqG_eq_dotProduct_re, ← normSqG_eq_dotProduct_re]
    have hdot : star (Uᴴ *ᵥ w) ⬝ᵥ (Uᴴ *ᵥ w) = star w ⬝ᵥ w := by
      rw [star_mulVec_local, conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        hU1, Matrix.one_mulVec]
    exact congrArg Complex.re hdot
  have hUhH : Uᴴ * H₂ * U = H₁ := by
    rw [← hconj, Matrix.mul_assoc, Matrix.mul_assoc, hU2, Matrix.mul_one, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  have hray_U : ∀ v : α → ℂ, rayleighG H₂ (U *ᵥ v) = rayleighG H₁ v := fun v => by
    unfold rayleighG
    have hdot : star (U *ᵥ v) ⬝ᵥ (H₂ *ᵥ (U *ᵥ v)) = star v ⬝ᵥ (H₁ *ᵥ v) := by
      rw [star_mulVec_local, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUhH]
    exact congrArg Complex.re hdot
  have hray_Uh : ∀ w : β → ℂ, rayleighG H₁ (Uᴴ *ᵥ w) = rayleighG H₂ w := fun w => by
    unfold rayleighG
    have hdot : star (Uᴴ *ᵥ w) ⬝ᵥ (H₁ *ᵥ (Uᴴ *ᵥ w)) = star w ⬝ᵥ (H₂ *ᵥ w) := by
      rw [star_mulVec_local, conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hconj]
    exact congrArg Complex.re hdot
  apply le_antisymm
  · obtain ⟨v, hv, _, hray⟩ := exists_ground_unit_vec hH₁
    calc hermGroundEnergy hH₂ ≤ rayleighG H₂ (U *ᵥ v) := hermGroundEnergy_le_rayleighG hH₂ (by rw [hnorm_U, hv])
      _ = rayleighG H₁ v := hray_U v
      _ = hermGroundEnergy hH₁ := hray
  · obtain ⟨w, hw, _, hray⟩ := exists_ground_unit_vec hH₂
    calc hermGroundEnergy hH₁ ≤ rayleighG H₁ (Uᴴ *ᵥ w) := hermGroundEnergy_le_rayleighG hH₁ (by rw [hnorm_Uh, hw])
      _ = rayleighG H₂ w := hray_Uh w
      _ = hermGroundEnergy hH₂ := hray

/-- Unitary conjugation preserves `Tr(f(H))` and `Tr(f(H) H)` for every `f : ℝ → ℝ`. -/
lemma hermFunGen_trace_conj_unitary {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {H₁ : Matrix α α ℂ} {H₂ : Matrix β β ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (U : Matrix β α ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (hconj : U * H₁ * Uᴴ = H₂)
    (f : ℝ → ℝ) :
    (hermFunGen hH₂ f).trace = (hermFunGen hH₁ f).trace ∧
    (hermFunGen hH₂ f * H₂).trace = (hermFunGen hH₁ f * H₁).trace := by
  have hf := hermFunGen_conj_unitary hH₁ hH₂ U hU1 hU2 hconj f
  constructor
  · rw [← hf, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  · rw [← hf, ← hconj]
    calc (U * hermFunGen hH₁ f * Uᴴ * (U * H₁ * Uᴴ)).trace
        = (U * (hermFunGen hH₁ f * H₁) * Uᴴ).trace := by
            congr 1; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul]
      _ = (Uᴴ * U * (hermFunGen hH₁ f * H₁)).trace := by rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (hermFunGen hH₁ f * H₁).trace := by rw [hU2, Matrix.one_mul]

/-- Exact spectral functional calculus of `kronSum H₁ H₂` via `U₁ ⊗ₖ U₂`. -/
lemma hermFunGen_kronSum_diag {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {H₁ : Matrix ι₁ ι₁ ℂ} {H₂ : Matrix ι₂ ι₂ ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (f : ℝ → ℝ) :
    let U₁ : Matrix ι₁ ι₁ ℂ := (h₁.eigenvectorUnitary : Matrix ι₁ ι₁ ℂ)
    let U₂ : Matrix ι₂ ι₂ ℂ := (h₂.eigenvectorUnitary : Matrix ι₂ ι₂ ℂ)
    hermFunGen (kronSum_isHermitian h₁ h₂) f =
      (U₁ ⊗ₖ U₂) *
        Matrix.diagonal (fun p : ι₁ × ι₂ => ((f (h₁.eigenvalues p.1 + h₂.eigenvalues p.2) : ℝ) : ℂ)) *
        (U₁ ⊗ₖ U₂)ᴴ := by
  intro U₁ U₂
  have hU₁1 : U₁ * U₁ᴴ = 1 := Unitary.coe_mul_star_self h₁.eigenvectorUnitary
  have hU₁2 : U₁ᴴ * U₁ = 1 := Unitary.coe_star_mul_self h₁.eigenvectorUnitary
  have hU₂1 : U₂ * U₂ᴴ = 1 := Unitary.coe_mul_star_self h₂.eigenvectorUnitary
  have hU₂2 : U₂ᴴ * U₂ = 1 := Unitary.coe_star_mul_self h₂.eigenvectorUnitary
  set V : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ := U₁ ⊗ₖ U₂
  have hVh : Vᴴ = U₁ᴴ ⊗ₖ U₂ᴴ := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [V, conjTranspose_apply, Matrix.kroneckerMap_apply]
  have hV1 : V * Vᴴ = 1 := by
    rw [hVh]; dsimp only [V]; rw [← Matrix.mul_kronecker_mul, hU₁1, hU₂1, Matrix.one_kronecker_one]
  have hV2 : Vᴴ * V = 1 := by
    rw [hVh]; dsimp only [V]; rw [← Matrix.mul_kronecker_mul, hU₁2, hU₂2, Matrix.one_kronecker_one]
  set d : ι₁ × ι₂ → ℝ := fun p => h₁.eigenvalues p.1 + h₂.eigenvalues p.2
  set D : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ := Matrix.diagonal (fun p => ((d p : ℝ) : ℂ))
  have hD : D.IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp [D]
    · simp [D, h, Ne.symm h]
  have hD_split : D = Matrix.diagonal (fun i => ((h₁.eigenvalues i : ℝ) : ℂ)) ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ) +
      (1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ Matrix.diagonal (fun j => ((h₂.eigenvalues j : ℝ) : ℂ)) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [D, d, Matrix.diagonal_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq, Complex.ofReal_add]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
  have hconj : V * D * Vᴴ = kronSum H₁ H₂ := by
    rw [hD_split, Matrix.mul_add, Matrix.add_mul, hVh]
    dsimp only [V]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.mul_one, hU₁1, hU₂1]
    have h1s : U₁ * Matrix.diagonal (fun i => ((h₁.eigenvalues i : ℝ) : ℂ)) * U₁ᴴ = H₁ :=
      (herm_spectral_decomp h₁).symm
    have h2s : U₂ * Matrix.diagonal (fun j => ((h₂.eigenvalues j : ℝ) : ℂ)) * U₂ᴴ = H₂ :=
      (herm_spectral_decomp h₂).symm
    rw [h1s, h2s]; rfl
  rw [← hermFunGen_conj_unitary hD (kronSum_isHermitian h₁ h₂) V hV1 hV2 hconj f]
  have hfd := hermFunGen_diagonal d f
  exact congrArg (fun M => V * M * Vᴴ) hfd

/-- Every eigenvalue of `kronSum H₁ H₂` is a sum `λ₁ i + λ₂ j` of eigenvalues of `H₁` and `H₂`. -/
lemma kronSum_eigenvalue_mem {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {H₁ : Matrix ι₁ ι₁ ℂ} {H₂ : Matrix ι₂ ι₂ ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (p : ι₁ × ι₂) :
    ∃ i : ι₁, ∃ j : ι₂, (kronSum_isHermitian h₁ h₂).eigenvalues p = h₁.eigenvalues i + h₂.eigenvalues j := by
  set lam0 := (kronSum_isHermitian h₁ h₂).eigenvalues p
  let f : ℝ → ℝ := fun x => if x = lam0 then 1 else 0
  have htr_eq : (hermFunGen (kronSum_isHermitian h₁ h₂) f).trace =
      ((∑ q : ι₁ × ι₂, f (h₁.eigenvalues q.1 + h₂.eigenvalues q.2) : ℝ) : ℂ) := by
    rw [hermFunGen_kronSum_diag h₁ h₂ f]
    set V : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
      (h₁.eigenvectorUnitary : Matrix ι₁ ι₁ ℂ) ⊗ₖ (h₂.eigenvectorUnitary : Matrix ι₂ ι₂ ℂ)
    have hV2 : Vᴴ * V = 1 := by
      have hVh : Vᴴ = (h₁.eigenvectorUnitary : Matrix ι₁ ι₁ ℂ)ᴴ ⊗ₖ (h₂.eigenvectorUnitary : Matrix ι₂ ι₂ ℂ)ᴴ := by
        ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [V, conjTranspose_apply, Matrix.kroneckerMap_apply]
      have h1u : (h₁.eigenvectorUnitary : Matrix ι₁ ι₁ ℂ)ᴴ * (h₁.eigenvectorUnitary : Matrix ι₁ ι₁ ℂ) = 1 :=
        Unitary.coe_star_mul_self h₁.eigenvectorUnitary
      have h2u : (h₂.eigenvectorUnitary : Matrix ι₂ ι₂ ℂ)ᴴ * (h₂.eigenvectorUnitary : Matrix ι₂ ι₂ ℂ) = 1 :=
        Unitary.coe_star_mul_self h₂.eigenvectorUnitary
      rw [hVh]; dsimp only [V]
      rw [← Matrix.mul_kronecker_mul, h1u, h2u, Matrix.one_kronecker_one]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV2, Matrix.one_mul, Matrix.trace_diagonal, Complex.ofReal_sum]
  rw [hermFunGen_trace] at htr_eq
  have hreal : ∑ q : ι₁ × ι₂, f ((kronSum_isHermitian h₁ h₂).eigenvalues q) =
      ∑ q : ι₁ × ι₂, f (h₁.eigenvalues q.1 + h₂.eigenvalues q.2) :=
    Complex.ofReal_inj.mp (by simpa only [Complex.ofReal_sum] using htr_eq)
  have hpos : 0 < ∑ q : ι₁ × ι₂, f ((kronSum_isHermitian h₁ h₂).eigenvalues q) := by
    have hterm : f ((kronSum_isHermitian h₁ h₂).eigenvalues p) = 1 := by simp [f, lam0]
    have hle : f ((kronSum_isHermitian h₁ h₂).eigenvalues p) ≤
        ∑ q : ι₁ × ι₂, f ((kronSum_isHermitian h₁ h₂).eigenvalues q) :=
      Finset.single_le_sum (f := fun q => f ((kronSum_isHermitian h₁ h₂).eigenvalues q))
        (fun q _ => by dsimp [f]; split_ifs <;> norm_num) (Finset.mem_univ p)
    linarith
  rw [hreal] at hpos
  by_contra hnone
  push Not at hnone
  have hzero : ∑ q : ι₁ × ι₂, f (h₁.eigenvalues q.1 + h₂.eigenvalues q.2) = 0 :=
    Finset.sum_eq_zero fun q _ => by
      have hne : h₁.eigenvalues q.1 + h₂.eigenvalues q.2 ≠ lam0 := fun h => hnone q.1 q.2 h.symm
      simp [f, hne]
  linarith

/-- Low-energy spectral cluster product rule for `kronSum H₁ H₂`:
    if `H₁` and `H₂` have gapped low clusters `[E₁, E₁ + ε₁]` and `[E₂, E₂ + ε₂]` with gap `g`
    and `ε₁ + ε₂ < g / 2`, then `kronSum H₁ H₂` has low cluster `[E₁ + E₂, E₁ + E₂ + ε₁ + ε₂]`,
    gap `g`, rank `r₁ * r₂`, and exact low-cluster mean `z₁ + z₂`! -/
theorem kronSum_lowCluster_spec {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    {H₁ : Matrix ι₁ ι₁ ℂ} {H₂ : Matrix ι₂ ι₂ ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    {E₁ E₂ ε₁ ε₂ g r₁ r₂ z₁ z₂ : ℝ}
    (hE₁ : hermGroundEnergy h₁ = E₁) (hE₂ : hermGroundEnergy h₂ = E₂)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hg_gap : ε₁ + ε₂ < g / 2)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hspec₁ : ∀ i : ι₁, h₁.eigenvalues i ≤ E₁ + ε₁ ∨ E₁ + g ≤ h₁.eigenvalues i)
    (hspec₂ : ∀ j : ι₂, h₂.eigenvalues j ≤ E₂ + ε₂ ∨ E₂ + g ≤ h₂.eigenvalues j)
    (hrank₁ : ((hermFunGen h₁ (fun x => if x < E₁ + g / 2 then 1 else 0)).trace).re = r₁)
    (hrank₂ : ((hermFunGen h₂ (fun x => if x < E₂ + g / 2 then 1 else 0)).trace).re = r₂)
    (hmean₁ : ((hermFunGen h₁ (fun x => if x < E₁ + g / 2 then 1 else 0) * H₁).trace).re / r₁ = z₁)
    (hmean₂ : ((hermFunGen h₂ (fun x => if x < E₂ + g / 2 then 1 else 0) * H₂).trace).re / r₂ = z₂) :
    let h12 := kronSum_isHermitian h₁ h₂
    let P12 := hermFunGen h12 (fun x => if x < E₁ + E₂ + g / 2 then 1 else 0)
    hermGroundEnergy h12 = E₁ + E₂ ∧
    (∀ p : ι₁ × ι₂, h12.eigenvalues p ≤ E₁ + E₂ + (ε₁ + ε₂) ∨ E₁ + E₂ + g ≤ h12.eigenvalues p) ∧
    (P12.trace).re = r₁ * r₂ ∧
    ((P12 * kronSum H₁ H₂).trace).re / (r₁ * r₂) = z₁ + z₂ := by
  intro h12 P12
  have hE12 : hermGroundEnergy h12 = E₁ + E₂ := by
    rw [hermGroundEnergy_kronSum h₁ h₂, hE₁, hE₂]
  have hspec12 : ∀ p : ι₁ × ι₂,
      h12.eigenvalues p ≤ E₁ + E₂ + (ε₁ + ε₂) ∨ E₁ + E₂ + g ≤ h12.eigenvalues p := by
    intro p
    obtain ⟨i, j, hij⟩ := kronSum_eigenvalue_mem h₁ h₂ p
    have hge1 : E₁ ≤ h₁.eigenvalues i := hE₁ ▸ hermGroundEnergy_le_eigenvalues h₁ i
    have hge2 : E₂ ≤ h₂.eigenvalues j := hE₂ ▸ hermGroundEnergy_le_eigenvalues h₂ j
    rcases hspec₁ i with hi | hi <;> rcases hspec₂ j with hj | hj
    · left; linarith
    · right; linarith
    · right; linarith
    · right; linarith
  have hP_kron : P12 = hermFunGen h₁ (fun x => if x < E₁ + g / 2 then 1 else 0) ⊗ₖ
      hermFunGen h₂ (fun x => if x < E₂ + g / 2 then 1 else 0) := by
    dsimp only [P12]
    rw [hermFunGen_kronSum_diag h₁ h₂]
    set U₁ : Matrix ι₁ ι₁ ℂ := (h₁.eigenvectorUnitary : Matrix ι₁ ι₁ ℂ)
    set U₂ : Matrix ι₂ ι₂ ℂ := (h₂.eigenvectorUnitary : Matrix ι₂ ι₂ ℂ)
    have hVh : (U₁ ⊗ₖ U₂)ᴴ = U₁ᴴ ⊗ₖ U₂ᴴ := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [conjTranspose_apply, Matrix.kroneckerMap_apply]
    have hdiag_eq :
        Matrix.diagonal (fun p : ι₁ × ι₂ =>
          (((if h₁.eigenvalues p.1 + h₂.eigenvalues p.2 < E₁ + E₂ + g / 2 then (1 : ℝ) else 0) : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (((if h₁.eigenvalues i < E₁ + g / 2 then (1 : ℝ) else 0) : ℝ) : ℂ)) ⊗ₖ
        Matrix.diagonal (fun j => (((if h₂.eigenvalues j < E₂ + g / 2 then (1 : ℝ) else 0) : ℝ) : ℂ)) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.diagonal_apply, Matrix.kroneckerMap_apply, Prod.mk.injEq]
      by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂
      · subst h1; subst h2
        simp only [and_self, ↓reduceIte]
        have hge1 : E₁ ≤ h₁.eigenvalues i₁ := hE₁ ▸ hermGroundEnergy_le_eigenvalues h₁ i₁
        have hge2 : E₂ ≤ h₂.eigenvalues i₂ := hE₂ ▸ hermGroundEnergy_le_eigenvalues h₂ i₂
        rcases hspec₁ i₁ with hi | hi <;> rcases hspec₂ i₂ with hj | hj
        · have c1 : h₁.eigenvalues i₁ + h₂.eigenvalues i₂ < E₁ + E₂ + g / 2 := by linarith
          have c2 : h₁.eigenvalues i₁ < E₁ + g / 2 := by linarith
          have c3 : h₂.eigenvalues i₂ < E₂ + g / 2 := by linarith
          simp [c1, c2, c3]
        · have c1 : ¬ h₁.eigenvalues i₁ + h₂.eigenvalues i₂ < E₁ + E₂ + g / 2 := by linarith
          have c3 : ¬ h₂.eigenvalues i₂ < E₂ + g / 2 := by linarith
          simp [c1, c3]
        · have c1 : ¬ h₁.eigenvalues i₁ + h₂.eigenvalues i₂ < E₁ + E₂ + g / 2 := by linarith
          have c2 : ¬ h₁.eigenvalues i₁ < E₁ + g / 2 := by linarith
          simp [c1, c2]
        · have c1 : ¬ h₁.eigenvalues i₁ + h₂.eigenvalues i₂ < E₁ + E₂ + g / 2 := by linarith
          have c2 : ¬ h₁.eigenvalues i₁ < E₁ + g / 2 := by linarith
          simp [c1, c2]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hdiag_eq, hVh, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rfl
  set P₁ := hermFunGen h₁ (fun x => if x < E₁ + g / 2 then 1 else 0)
  set P₂ := hermFunGen h₂ (fun x => if x < E₂ + g / 2 then 1 else 0)
  have hP1_tr_im : (P₁.trace).im = 0 := by
    dsimp only [P₁]; rw [hermFunGen_trace, ← Complex.ofReal_sum, Complex.ofReal_im]
  have hP2_tr_im : (P₂.trace).im = 0 := by
    dsimp only [P₂]; rw [hermFunGen_trace, ← Complex.ofReal_sum, Complex.ofReal_im]
  have hP1H1_im : ((P₁ * H₁).trace).im = 0 := by
    have hmul : P₁ * H₁ = hermFunGen h₁ (fun x => (if x < E₁ + g / 2 then 1 else 0) * x) := by
      have hid := (hermFunGen_id h₁).symm
      calc P₁ * H₁ = hermFunGen h₁ (fun x => if x < E₁ + g / 2 then 1 else 0) * hermFunGen h₁ id := by
              rw [← hid]
        _ = hermFunGen h₁ (fun x => (if x < E₁ + g / 2 then 1 else 0) * x) := by
              unfold hermFunGen
              set U₁ : Matrix ι₁ ι₁ ℂ := (h₁.eigenvectorUnitary : Matrix ι₁ ι₁ ℂ)
              have hU₁2 : U₁ᴴ * U₁ = 1 := Unitary.coe_star_mul_self h₁.eigenvectorUnitary
              calc U₁ * Matrix.diagonal (fun i => ((if h₁.eigenvalues i < E₁ + g / 2 then (1 : ℝ) else 0 : ℝ) : ℂ)) * U₁ᴴ *
                    (U₁ * Matrix.diagonal (fun i => ((id (h₁.eigenvalues i) : ℝ) : ℂ)) * U₁ᴴ)
                  = U₁ * (Matrix.diagonal (fun i => ((if h₁.eigenvalues i < E₁ + g / 2 then (1 : ℝ) else 0 : ℝ) : ℂ)) *
                    Matrix.diagonal (fun i => ((h₁.eigenvalues i : ℝ) : ℂ))) * U₁ᴴ := by
                      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U₁ᴴ U₁, hU₁2, Matrix.one_mul]; rfl
                _ = _ := by
                      rw [Matrix.diagonal_mul_diagonal]
                      exact congrArg (fun M => U₁ * M * U₁ᴴ)
                        (congrArg Matrix.diagonal (funext fun i => (Complex.ofReal_mul _ _).symm))
    rw [hmul, hermFunGen_trace, ← Complex.ofReal_sum, Complex.ofReal_im]
  have hP2H2_im : ((P₂ * H₂).trace).im = 0 := by
    have hmul : P₂ * H₂ = hermFunGen h₂ (fun x => (if x < E₂ + g / 2 then 1 else 0) * x) := by
      have hid := (hermFunGen_id h₂).symm
      calc P₂ * H₂ = hermFunGen h₂ (fun x => if x < E₂ + g / 2 then 1 else 0) * hermFunGen h₂ id := by
              rw [← hid]
        _ = hermFunGen h₂ (fun x => (if x < E₂ + g / 2 then 1 else 0) * x) := by
              unfold hermFunGen
              set U₂ : Matrix ι₂ ι₂ ℂ := (h₂.eigenvectorUnitary : Matrix ι₂ ι₂ ℂ)
              have hU₂2 : U₂ᴴ * U₂ = 1 := Unitary.coe_star_mul_self h₂.eigenvectorUnitary
              calc U₂ * Matrix.diagonal (fun j => ((if h₂.eigenvalues j < E₂ + g / 2 then (1 : ℝ) else 0 : ℝ) : ℂ)) * U₂ᴴ *
                    (U₂ * Matrix.diagonal (fun j => ((id (h₂.eigenvalues j) : ℝ) : ℂ)) * U₂ᴴ)
                  = U₂ * (Matrix.diagonal (fun j => ((if h₂.eigenvalues j < E₂ + g / 2 then (1 : ℝ) else 0 : ℝ) : ℂ)) *
                    Matrix.diagonal (fun j => ((h₂.eigenvalues j : ℝ) : ℂ))) * U₂ᴴ := by
                      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U₂ᴴ U₂, hU₂2, Matrix.one_mul]; rfl
                _ = _ := by
                      rw [Matrix.diagonal_mul_diagonal]
                      exact congrArg (fun M => U₂ * M * U₂ᴴ)
                        (congrArg Matrix.diagonal (funext fun j => (Complex.ofReal_mul _ _).symm))
    rw [hmul, hermFunGen_trace, ← Complex.ofReal_sum, Complex.ofReal_im]
  have hrank12 : (P12.trace).re = r₁ * r₂ := by
    rw [hP_kron, trace_kronecker_local, Complex.mul_re, hP1_tr_im, hP2_tr_im, mul_zero, sub_zero, hrank₁, hrank₂]
  have hmean12 : ((P12 * kronSum H₁ H₂).trace).re / (r₁ * r₂) = z₁ + z₂ := by
    have hexp : P12 * kronSum H₁ H₂ = (P₁ * H₁) ⊗ₖ P₂ + P₁ ⊗ₖ (P₂ * H₂) := by
      rw [hP_kron]; unfold kronSum
      rw [Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
    rw [hexp, Matrix.trace_add, trace_kronecker_local, trace_kronecker_local, Complex.add_re,
      Complex.mul_re, Complex.mul_re,
      hP1H1_im, hP2_tr_im, hP1_tr_im, hP2H2_im, hrank₁, hrank₂]
    simp only [mul_zero, sub_zero]
    have hm1 : ((P₁ * H₁).trace).re = z₁ * r₁ := by
      rw [← hmean₁, div_mul_cancel₀ _ hr₁.ne']
    have hm2 : ((P₂ * H₂).trace).re = z₂ * r₂ := by
      rw [← hmean₂, div_mul_cancel₀ _ hr₂.ne']
    rw [hm1, hm2]
    field_simp [hr₁.ne', hr₂.ne']
  exact ⟨hE12, hspec12, hrank12, hmean12⟩

/-! #### Recursive Port-Bond Sum, Segment Map/Permutation, and Disjoint Splitting -/

private lemma segsTotalDiamonds_cons (s : WireSeg) (rest : List WireSeg) :
    segsTotalDiamonds (s :: rest) = s.len + segsTotalDiamonds rest := rfl

/-- Recursive bond sum of a segment list `segs` starting at diamond offset `dOff` in `CellNetIdx (Fin p) (Fin M)`. -/
private def segsPortBondSum (p M : ℕ) : (dOff : ℕ) → (segs : List WireSeg) →
    ValidSegs p segs → dOff + segsTotalDiamonds segs ≤ M →
    Matrix (CellNetIdx (Fin p) (Fin M)) (CellNetIdx (Fin p) (Fin M)) ℂ
  | _, [], _, _ => 0
  | dOff, s :: rest, hval, hhi =>
      ((segPortBonds p M dOff s (hval s List.mem_cons_self)
        (by rw [segsTotalDiamonds_cons] at hhi; omega)).map
        fun b => netBondOp b.1 b.2).sum +
      segsPortBondSum p M (dOff + s.len) rest
        (fun x hx => hval x (List.mem_cons_of_mem _ hx))
        (by rw [segsTotalDiamonds_cons] at hhi; omega)

private lemma segsPortBondSum_eq_attach (p M dOff : ℕ) (segs : List WireSeg)
    (hval : ValidSegs p segs) (hhi : dOff + segsTotalDiamonds segs ≤ M) :
    segsPortBondSum p M dOff segs hval hhi =
      (((segOffset.go dOff segs).attach.flatMap fun ⟨sd, hsd⟩ =>
        have hb := segOffset_go_bounds_local dOff segs sd hsd
        segPortBonds p M sd.2 sd.1 (hval sd.1 hb.1) (by omega)).map
        fun b => netBondOp b.1 b.2).sum := by
  induction segs generalizing dOff with
  | nil => simp [segsPortBondSum, segOffset.go]
  | cons s rest ih =>
    have hhi2 : (dOff + s.len) + segsTotalDiamonds rest ≤ M := by
      rw [segsTotalDiamonds_cons] at hhi; omega
    have hval_r : ValidSegs p rest := fun x hx => hval x (List.mem_cons_of_mem _ hx)
    simp only [segsPortBondSum, segOffset.go, List.attach_cons, List.flatMap_cons,
      List.map_append, List.sum_append]
    rw [ih (dOff + s.len) hval_r hhi2]
    refine congrArg₂ (· + ·) rfl ?_
    rw [List.flatMap_map]

private lemma compSegs_eq_segsPortBondSum (p : ℕ) (segs : List WireSeg) (hval : ValidSegs p segs) :
    (compCellNetHam (componentOfSegs p segs hval) (segsSiteEquiv p segs) :
      Matrix (CellNetIdx (Fin p) (Fin (segsTotalDiamonds segs)))
             (CellNetIdx (Fin p) (Fin (segsTotalDiamonds segs))) ℂ) =
      ((1 : Matrix (Fin p → Fin 2) (Fin p → Fin 2) ℂ) ⊗ₖ
        genPiSum (κ := fun _ : Fin (segsTotalDiamonds segs) => CellIdx) (fun _ => cellHam)) +
      segsPortBondSum p (segsTotalDiamonds segs) 0 segs hval (by omega) := by
  rw [compSegs_eq_cellNetHamOf p segs hval]
  unfold cellNetHamOf
  rw [segsPortBondSum_eq_attach p (segsTotalDiamonds segs) 0 segs hval (by omega)]
  rfl

/-- Relabel center indices of a `WireSeg` along `f : Fin p₁ → Fin p₂`. -/
def mapWireSeg {p₁ p₂ : ℕ} (f : Fin p₁ → Fin p₂) : WireSeg → WireSeg
  | .full u v l =>
      if hu : u < p₁ then if hv : v < p₁ then .full (f ⟨u, hu⟩).val (f ⟨v, hv⟩).val l
      else .full u v l else .full u v l
  | .half u l =>
      if hu : u < p₁ then .half (f ⟨u, hu⟩).val l else .half u l

/-- Shift center indices of a `WireSeg` upward by `k`. -/
def shiftWireSeg (k : ℕ) : WireSeg → WireSeg
  | .full u v l => .full (k + u) (k + v) l
  | .half u l => .half (k + u) l

lemma mapWireSeg_len {p₁ p₂ : ℕ} (f : Fin p₁ → Fin p₂) (s : WireSeg) :
    (mapWireSeg f s).len = s.len := by
  cases s with
  | full u v l => unfold mapWireSeg; dsimp only; split_ifs <;> rfl
  | half u l => unfold mapWireSeg; dsimp only; split_ifs <;> rfl

lemma shiftWireSeg_len (k : ℕ) (s : WireSeg) : (shiftWireSeg k s).len = s.len := by
  cases s <;> rfl

lemma segsTotalDiamonds_mapWireSeg {p₁ p₂ : ℕ} (f : Fin p₁ → Fin p₂) (segs : List WireSeg) :
    segsTotalDiamonds (segs.map (mapWireSeg f)) = segsTotalDiamonds segs := by
  unfold segsTotalDiamonds; rw [List.map_map]; congr 1
  exact List.map_congr_left fun s _ => mapWireSeg_len f s

lemma segsTotalDiamonds_shiftWireSeg (k : ℕ) (segs : List WireSeg) :
    segsTotalDiamonds (segs.map (shiftWireSeg k)) = segsTotalDiamonds segs := by
  unfold segsTotalDiamonds; rw [List.map_map]; congr 1
  exact List.map_congr_left fun s _ => shiftWireSeg_len k s

lemma validSegs_mapWireSeg {p₁ p₂ : ℕ} (f : Fin p₁ ≃ Fin p₂) {segs : List WireSeg}
    (hval : ValidSegs p₁ segs) : ValidSegs p₂ (segs.map (mapWireSeg f)) := by
  intro s hs
  rcases List.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
  have hv := hval s₀ hs₀
  cases s₀ with
  | full u v l =>
    rcases hv with ⟨hu, hv', hne, hl⟩
    simp only [mapWireSeg, hu, hv', ↓reduceDIte]
    exact ⟨(f ⟨u, hu⟩).isLt, (f ⟨v, hv'⟩).isLt, fun h => hne (by
      have := f.injective (Fin.ext h); exact congrArg Fin.val this), hl⟩
  | half u l =>
    rcases hv with ⟨hu, hl⟩
    simp only [mapWireSeg, hu, ↓reduceDIte]
    exact ⟨(f ⟨u, hu⟩).isLt, hl⟩

lemma validSegs_shiftWireSeg {p₁ p₂ : ℕ} {segs : List WireSeg} (hval : ValidSegs p₂ segs) :
    ValidSegs (p₁ + p₂) (segs.map (shiftWireSeg p₁)) := by
  intro s hs
  rcases List.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩
  have hv := hval s₀ hs₀
  cases s₀ with
  | full u v l =>
    rcases hv with ⟨hu, hv', hne, hl⟩
    exact ⟨by omega, by omega, by omega, hl⟩
  | half u l =>
    rcases hv with ⟨hu, hl⟩
    exact ⟨by omega, hl⟩

private lemma segPortBonds_mapPort_single {p₁ p₂ M₁ M₂ dOff₁ dOff₂ : ℕ}
    (eV : Fin p₁ ≃ Fin p₂) (eC : Fin M₁ ≃ Fin M₂)
    (s : WireSeg) (hs₁ : ValidSegs p₁ [s]) (hs₂ : ValidSegs p₂ [mapWireSeg eV s])
    (hhi₁ : dOff₁ + s.len ≤ M₁) (hhi₂ : dOff₂ + (mapWireSeg eV s).len ≤ M₂)
    (hcell : ∀ (k : ℕ) (hk : k < s.len), (eC ⟨dOff₁ + k, by omega⟩).val = dOff₂ + k) :
    (segPortBonds p₁ M₁ dOff₁ s (hs₁ s List.mem_cons_self) hhi₁).map
        (fun b => (mapPort eV eC (fun _ => false) b.1, mapPort eV eC (fun _ => false) b.2)) =
      segPortBonds p₂ M₂ dOff₂ (mapWireSeg eV s) (hs₂ _ List.mem_cons_self) hhi₂ := by
  cases s with
  | full u v l =>
    have hv := hs₁ (.full u v l) List.mem_cons_self
    rcases hv with ⟨hu, hv', hne, hl⟩
    have hm : mapWireSeg eV (.full u v l) = .full (eV ⟨u, hu⟩).val (eV ⟨v, hv'⟩).val l := by
      simp [mapWireSeg, hu, hv']
    revert hs₂ hhi₂
    rw [hm]
    intro hs₂ hhi₂
    simp only [WireSeg.len] at hhi₁ hhi₂ hcell
    simp only [segPortBonds, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def]
    congr 1
    · congr 1
      · congr 1; apply Prod.ext
        · simp [mapPort]
        · simp only [mapPort, Bool.false_eq_true, ↓reduceIte]
          exact congrArg NetPort.cellLeft (Fin.ext (by simpa using hcell 0 hl))
      · refine List.map_congr_left fun j _ => ?_
        simp only [mapPort, Bool.false_eq_true, ↓reduceIte]
        apply Prod.ext
        · exact congrArg NetPort.cellRight (Fin.ext (hcell j.val (by omega)))
        · exact congrArg NetPort.cellLeft (Fin.ext (by simpa [Nat.add_assoc] using hcell (j.val + 1) (by omega)))
    · congr 1; apply Prod.ext
      · simp only [mapPort, Bool.false_eq_true, ↓reduceIte]
        exact congrArg NetPort.cellRight (Fin.ext (hcell (l - 1) (by omega)))
      · simp [mapPort]
  | half u l =>
    have hv := hs₁ (.half u l) List.mem_cons_self
    rcases hv with ⟨hu, hl⟩
    have hm : mapWireSeg eV (.half u l) = .half (eV ⟨u, hu⟩).val l := by
      simp [mapWireSeg, hu]
    revert hs₂ hhi₂
    rw [hm]
    intro hs₂ hhi₂
    simp only [WireSeg.len] at hhi₁ hhi₂ hcell
    simp only [segPortBonds, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def]
    congr 1
    · congr 1; apply Prod.ext
      · simp [mapPort]
      · simp only [mapPort, Bool.false_eq_true, ↓reduceIte]
        exact congrArg NetPort.cellLeft (Fin.ext (by simpa using hcell 0 hl))
    · refine List.map_congr_left fun j _ => ?_
      simp only [mapPort, Bool.false_eq_true, ↓reduceIte]
      apply Prod.ext
      · exact congrArg NetPort.cellRight (Fin.ext (hcell j.val (by omega)))
      · exact congrArg NetPort.cellLeft (Fin.ext (by simpa [Nat.add_assoc] using hcell (j.val + 1) (by omega)))

private lemma segsPortBondSum_conj_unitary {p₁ p₂ M₁ M₂ dOff₁ dOff₂ : ℕ}
    (eV : Fin p₁ ≃ Fin p₂) (eC : Fin M₁ ≃ Fin M₂)
    (segs : List WireSeg) (hv₁ : ValidSegs p₁ segs) (hv₂ : ValidSegs p₂ (segs.map (mapWireSeg eV)))
    (hhi₁ : dOff₁ + segsTotalDiamonds segs ≤ M₁)
    (hhi₂ : dOff₂ + segsTotalDiamonds (segs.map (mapWireSeg eV)) ≤ M₂)
    (hcell : ∀ (k : ℕ) (hk : k < segsTotalDiamonds segs), (eC ⟨dOff₁ + k, by omega⟩).val = dOff₂ + k) :
    let U := cellNetUnitary eV eC (fun _ => false)
    U * segsPortBondSum p₁ M₁ dOff₁ segs hv₁ hhi₁ * Uᴴ =
      segsPortBondSum p₂ M₂ dOff₂ (segs.map (mapWireSeg eV)) hv₂ hhi₂ := by
  intro U
  induction segs generalizing dOff₁ dOff₂ with
  | nil => change U * 0 * Uᴴ = 0; simp
  | cons s rest ih =>
    have hvr₁ : ValidSegs p₁ rest := fun x hx => hv₁ x (List.mem_cons_of_mem _ hx)
    have hvr₂ : ValidSegs p₂ (rest.map (mapWireSeg eV)) := fun x hx => hv₂ x (List.mem_cons_of_mem _ hx)
    have hhi₁_s : dOff₁ + s.len ≤ M₁ := by rw [segsTotalDiamonds_cons] at hhi₁; omega
    have hhi₂_s : dOff₂ + (mapWireSeg eV s).len ≤ M₂ := by
      rw [List.map_cons, segsTotalDiamonds_cons] at hhi₂; omega
    have hhi₁_r : (dOff₁ + s.len) + segsTotalDiamonds rest ≤ M₁ := by
      rw [segsTotalDiamonds_cons] at hhi₁; omega
    have hhi₂_r : (dOff₂ + (mapWireSeg eV s).len) + segsTotalDiamonds (rest.map (mapWireSeg eV)) ≤ M₂ := by
      rw [List.map_cons, segsTotalDiamonds_cons] at hhi₂; omega
    simp only [segsPortBondSum, Matrix.mul_add, Matrix.add_mul]
    have hlist_conj : ∀ bs : List (NetPort (Fin p₁) (Fin M₁) × NetPort (Fin p₁) (Fin M₁)),
        U * (bs.map fun b => netBondOp b.1 b.2).sum * Uᴴ =
        ((bs.map fun b => (mapPort eV eC (fun _ => false) b.1, mapPort eV eC (fun _ => false) b.2)).map
          fun b => netBondOp b.1 b.2).sum := by
      intro bs
      induction bs with
      | nil => simp
      | cons b tl ihb =>
        simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.add_mul, ihb]
        refine congrArg (· + _) ?_
        have hW2 : Uᴴ * U = 1 := cellNetUnitary_conjTranspose_mul eV eC (fun _ => false)
        unfold netBondOp
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun β _ => ?_
        calc U * (portSpinOp b.1 β * portSpinOp b.2 β) * Uᴴ
            = (U * portSpinOp b.1 β * Uᴴ) * (U * portSpinOp b.2 β * Uᴴ) := by
                simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hW2, Matrix.one_mul]
          _ = portSpinOp (mapPort eV eC (fun _ => false) b.1) β *
              portSpinOp (mapPort eV eC (fun _ => false) b.2) β := by
                rw [cellNetUnitary_conj_portSpinOp, cellNetUnitary_conj_portSpinOp]
    have hhead := hlist_conj (segPortBonds p₁ M₁ dOff₁ s (hv₁ s List.mem_cons_self) hhi₁_s)
    have hs_eq := segPortBonds_mapPort_single eV eC s
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hv₁ s List.mem_cons_self)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact hv₂ _ List.mem_cons_self)
      hhi₁_s hhi₂_s
      (fun k hk => hcell k (by rw [segsTotalDiamonds_cons]; omega))
    rw [hhead, hs_eq]
    have htail := ih (dOff₁ := dOff₁ + s.len) (dOff₂ := dOff₂ + (mapWireSeg eV s).len) hvr₁ hvr₂
      hhi₁_r hhi₂_r
      (fun k hk => by
        have h := hcell (s.len + k) (by rw [segsTotalDiamonds_cons]; omega)
        have hlen : (mapWireSeg eV s).len = s.len := mapWireSeg_len eV s
        have hfin : (⟨dOff₁ + s.len + k, by omega⟩ : Fin M₁) = ⟨dOff₁ + (s.len + k), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfin, h, hlen]; omega)
    exact congrArg₂ (· + ·) rfl htail

set_option backward.isDefEq.respectTransparency false in
/-- **Center-Relabeling Unitary Equivalence (`segs_map_equiv`)**:
    Relabeling centers by `eV : Fin p₁ ≃ Fin p₂` conjugates `segsActHam p₁ segs` onto
    `segsActHam p₂ (segs.map (mapWireSeg eV))`! -/
theorem segs_map_equiv {p₁ p₂ : ℕ} (eV : Fin p₁ ≃ Fin p₂) (segs : List WireSeg)
    (hv₁ : ValidSegs p₁ segs) :
    let segs₂ := segs.map (mapWireSeg eV)
    have hv₂ : ValidSegs p₂ segs₂ := validSegs_mapWireSeg eV hv₁
    ∃ U : Matrix (Fin (2 ^ p₂) × (Fin (segsTotalDiamonds segs₂) → CellIdx))
                 (Fin (2 ^ p₁) × (Fin (segsTotalDiamonds segs) → CellIdx)) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      U * segsActHam p₁ segs hv₁ * Uᴴ = segsActHam p₂ segs₂ hv₂ := by
  intro segs₂ hv₂
  let M₁ := segsTotalDiamonds segs
  let M₂ := segsTotalDiamonds segs₂
  have hM : M₁ = M₂ := (segsTotalDiamonds_mapWireSeg eV segs).symm
  let eC : Fin M₁ ≃ Fin M₂ := finCongr hM
  let W₁ := bitsPermMat p₁ (Fin M₁)
  let W₂ := bitsPermMat p₂ (Fin M₂)
  let U₀ := cellNetUnitary eV eC (fun _ => false)
  let U := W₂ * U₀ * W₁ᴴ
  have hW₁1 : W₁ * W₁ᴴ = 1 := permEquivMat_mul_conjTranspose _
  have hW₁2 : W₁ᴴ * W₁ = 1 := permEquivMat_conjTranspose_mul _
  have hW₂1 : W₂ * W₂ᴴ = 1 := permEquivMat_mul_conjTranspose _
  have hW₂2 : W₂ᴴ * W₂ = 1 := permEquivMat_conjTranspose_mul _
  have hU₀1 : U₀ * U₀ᴴ = 1 := cellNetUnitary_mul_conjTranspose _ _ _
  have hU₀2 : U₀ᴴ * U₀ = 1 := cellNetUnitary_conjTranspose_mul _ _ _
  have hU1 : U * Uᴴ = 1 := by
    dsimp only [U]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W₁ᴴ W₁, hW₁2, Matrix.one_mul, ← Matrix.mul_assoc U₀ U₀ᴴ, hU₀1, Matrix.one_mul, hW₂1]
  have hU2 : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W₂ᴴ W₂, hW₂2, Matrix.one_mul, ← Matrix.mul_assoc U₀ᴴ U₀, hU₀2, Matrix.one_mul, hW₁1]
  refine ⟨U, hU1, hU2, ?_⟩
  let H₁ : Matrix (CellNetIdx (Fin p₁) (Fin M₁)) (CellNetIdx (Fin p₁) (Fin M₁)) ℂ :=
    compCellNetHam (componentOfSegs p₁ segs hv₁) (segsSiteEquiv p₁ segs)
  let H₂ : Matrix (CellNetIdx (Fin p₂) (Fin M₂)) (CellNetIdx (Fin p₂) (Fin M₂)) ℂ :=
    compCellNetHam (componentOfSegs p₂ segs₂ hv₂) (segsSiteEquiv p₂ segs₂)
  have hU₀_ham : U₀ * H₁ * U₀ᴴ = H₂ := by
    dsimp only [H₁, H₂]
    rw [compSegs_eq_segsPortBondSum p₁ segs hv₁, compSegs_eq_segsPortBondSum p₂ segs₂ hv₂,
      Matrix.mul_add, Matrix.add_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · have hc := cellNetUnitary_conj_cellNetHamOf eV eC (fun _ => false) [] [] (by simp)
      simpa [cellNetHamOf] using hc
    · exact segsPortBondSum_conj_unitary eV eC segs hv₁ hv₂ (by omega)
        (by dsimp only [M₂, segs₂]; omega)
        (fun k hk => by simp [eC, finCongr])
  dsimp only [U, segsActHam]
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc W₂ * U₀ * W₁ᴴ * (W₁ * H₁ * W₁ᴴ) * (W₁ * (U₀ᴴ * W₂ᴴ))
      = W₂ * (U₀ * ((W₁ᴴ * W₁) * H₁ * (W₁ᴴ * W₁)) * U₀ᴴ) * W₂ᴴ := by simp only [Matrix.mul_assoc]
    _ = W₂ * (U₀ * H₁ * U₀ᴴ) * W₂ᴴ := by rw [hW₁2, Matrix.one_mul, Matrix.mul_one]
    _ = W₂ * H₂ * W₂ᴴ := by rw [hU₀_ham]

private lemma mapWireSeg_refl (p : ℕ) (s : WireSeg) (hs : ValidSegs p [s]) :
    mapWireSeg (Equiv.refl (Fin p)) s = s := by
  have hv := hs s List.mem_cons_self
  cases s with
  | full u v l => rcases hv with ⟨hu, hv', _, _⟩; simp [mapWireSeg, hu, hv']
  | half u l => rcases hv with ⟨hu, _⟩; simp [mapWireSeg, hu]

private lemma list_map_mapWireSeg_refl (p : ℕ) (segs : List WireSeg) (hval : ValidSegs p segs) :
    segs.map (mapWireSeg (Equiv.refl (Fin p))) = segs := by
  induction segs with
  | nil => rfl
  | cons s rest ih =>
    rw [List.map_cons, mapWireSeg_refl p s (fun x hx => by rw [List.mem_singleton.mp hx]; exact hval s List.mem_cons_self),
      ih (fun x hx => hval x (List.mem_cons_of_mem _ hx))]

private lemma segsPortBondSum_eq_of_eq {p M dOff : ℕ} {l₁ l₂ : List WireSeg} (hl : l₁ = l₂)
    (hv₁ : ValidSegs p l₁) (hv₂ : ValidSegs p l₂)
    (hhi₁ : dOff + segsTotalDiamonds l₁ ≤ M) (hhi₂ : dOff + segsTotalDiamonds l₂ ≤ M) :
    segsPortBondSum p M dOff l₁ hv₁ hhi₁ = segsPortBondSum p M dOff l₂ hv₂ hhi₂ := by
  subst hl; rfl

private lemma segsPortBondSum_perm_equiv {p : ℕ} {l₁ l₂ : List WireSeg} (hperm : l₁.Perm l₂) :
    ∀ (M dOff : ℕ) (h1 : ValidSegs p l₁) (h2 : ValidSegs p l₂)
      (hhi₁ : dOff + segsTotalDiamonds l₁ ≤ M) (hhi₂ : dOff + segsTotalDiamonds l₂ ≤ M),
    ∃ eC : Fin M ≃ Fin M,
      (∀ c : Fin M, (c.val < dOff ∨ dOff + segsTotalDiamonds l₁ ≤ c.val) → eC c = c) ∧
      let U₀ := cellNetUnitary (Equiv.refl (Fin p)) eC (fun _ => false)
      U₀ * segsPortBondSum p M dOff l₁ h1 hhi₁ * U₀ᴴ = segsPortBondSum p M dOff l₂ h2 hhi₂ := by
  induction hperm with
  | nil =>
    intro M dOff h1 h2 hhi₁ hhi₂
    refine ⟨Equiv.refl (Fin M), fun _ _ => rfl, ?_⟩
    simp [segsPortBondSum]
  | cons s hp ih =>
    rename_i l₁ l₂
    intro M dOff h1 h2 hhi₁ hhi₂
    have hr1 : ValidSegs p l₁ := fun x hx => h1 x (List.mem_cons_of_mem _ hx)
    have hr2 : ValidSegs p l₂ := fun x hx => h2 x (List.mem_cons_of_mem _ hx)
    have hhi₁' : (dOff + s.len) + segsTotalDiamonds l₁ ≤ M := by
      rw [segsTotalDiamonds_cons] at hhi₁; omega
    have hhi₂' : (dOff + s.len) + segsTotalDiamonds l₂ ≤ M := by
      rw [segsTotalDiamonds_cons] at hhi₂; omega
    obtain ⟨eC, hfix, hconj⟩ := ih M (dOff + s.len) hr1 hr2 hhi₁' hhi₂'
    refine ⟨eC, fun c hc => hfix c (by rw [segsTotalDiamonds_cons] at hc; omega), ?_⟩
    have hmap1 := list_map_mapWireSeg_refl p [s] (fun x hx => by rw [List.mem_singleton.mp hx]; exact h1 s List.mem_cons_self)
    have hhead0 := segsPortBondSum_conj_unitary (Equiv.refl (Fin p)) eC [s]
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact h1 s List.mem_cons_self)
      (by rw [hmap1]; exact fun x hx => by rw [List.mem_singleton.mp hx]; exact h2 s List.mem_cons_self)
      (dOff₁ := dOff) (dOff₂ := dOff)
      (by simp [segsTotalDiamonds]; rw [segsTotalDiamonds_cons] at hhi₁; omega)
      (by rw [segsTotalDiamonds_mapWireSeg]; simp [segsTotalDiamonds]; rw [segsTotalDiamonds_cons] at hhi₂; omega)
      (fun k hk => by
        simp [segsTotalDiamonds] at hk
        exact congrArg Fin.val (hfix ⟨dOff + k, by omega⟩ (Or.inl (by dsimp; omega))))
    have hhead : cellNetUnitary (Equiv.refl (Fin p)) eC (fun _ => false) *
        segsPortBondSum p M dOff [s]
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact h1 s List.mem_cons_self)
          (by simp [segsTotalDiamonds]; rw [segsTotalDiamonds_cons] at hhi₁; omega) *
        (cellNetUnitary (Equiv.refl (Fin p)) eC (fun _ => false))ᴴ =
        segsPortBondSum p M dOff [s]
          (fun x hx => by rw [List.mem_singleton.mp hx]; exact h2 s List.mem_cons_self)
          (by simp [segsTotalDiamonds]; rw [segsTotalDiamonds_cons] at hhi₂; omega) :=
      hhead0.trans (segsPortBondSum_eq_of_eq hmap1 _ _ _ _)
    simp only [segsPortBondSum, add_zero] at hhead
    simp only [segsPortBondSum, Matrix.mul_add, Matrix.add_mul]
    exact congrArg₂ (· + ·) hhead hconj
  | swap s₂ s₁ l =>
    intro M dOff h1 h2 hhi₁ hhi₂
    have hlen1 : segsTotalDiamonds (s₁ :: s₂ :: l) = s₁.len + s₂.len + segsTotalDiamonds l := by
      rw [segsTotalDiamonds_cons, segsTotalDiamonds_cons]; omega
    let eC : Fin M ≃ Fin M :=
      { toFun := fun c =>
          if h0 : c.val < dOff then c
          else if hA : c.val < dOff + s₁.len then ⟨c.val + s₂.len, by omega⟩
          else if hB : c.val < dOff + s₁.len + s₂.len then ⟨c.val - s₁.len, by omega⟩
          else c
        invFun := fun c =>
          if h0 : c.val < dOff then c
          else if hA : c.val < dOff + s₂.len then ⟨c.val + s₁.len, by omega⟩
          else if hB : c.val < dOff + s₂.len + s₁.len then ⟨c.val - s₂.len, by omega⟩
          else c
        left_inv := fun c => by
          dsimp only
          by_cases h0 : c.val < dOff
          · rw [dite_eq_left h0, dite_eq_left h0]
          · rw [dite_eq_right h0]
            by_cases hA : c.val < dOff + s₁.len
            · rw [dite_eq_left hA]
              have g0 : ¬ (c.val + s₂.len < dOff) := by omega
              have g1 : ¬ (c.val + s₂.len < dOff + s₂.len) := by omega
              have g2 : c.val + s₂.len < dOff + s₂.len + s₁.len := by omega
              rw [dite_eq_right g0, dite_eq_right g1, dite_eq_left g2]; exact Fin.ext (by dsimp; omega)
            · rw [dite_eq_right hA]
              by_cases hB : c.val < dOff + s₁.len + s₂.len
              · rw [dite_eq_left hB]
                have g0 : ¬ (c.val - s₁.len < dOff) := by omega
                have g1 : c.val - s₁.len < dOff + s₂.len := by omega
                rw [dite_eq_right g0, dite_eq_left g1]; exact Fin.ext (by dsimp; omega)
              · rw [dite_eq_right hB]
                have g1 : ¬ (c.val < dOff + s₂.len) := by omega
                have g2 : ¬ (c.val < dOff + s₂.len + s₁.len) := by omega
                rw [dite_eq_right h0, dite_eq_right g1, dite_eq_right g2]
        right_inv := fun c => by
          dsimp only
          by_cases h0 : c.val < dOff
          · rw [dite_eq_left h0, dite_eq_left h0]
          · rw [dite_eq_right h0]
            by_cases hA : c.val < dOff + s₂.len
            · rw [dite_eq_left hA]
              have g0 : ¬ (c.val + s₁.len < dOff) := by omega
              have g1 : ¬ (c.val + s₁.len < dOff + s₁.len) := by omega
              have g2 : c.val + s₁.len < dOff + s₁.len + s₂.len := by omega
              rw [dite_eq_right g0, dite_eq_right g1, dite_eq_left g2]; exact Fin.ext (by dsimp; omega)
            · rw [dite_eq_right hA]
              by_cases hB : c.val < dOff + s₂.len + s₁.len
              · rw [dite_eq_left hB]
                have g0 : ¬ (c.val - s₂.len < dOff) := by omega
                have g1 : c.val - s₂.len < dOff + s₁.len := by omega
                rw [dite_eq_right g0, dite_eq_left g1]; exact Fin.ext (by dsimp; omega)
              · rw [dite_eq_right hB]
                have g1 : ¬ (c.val < dOff + s₁.len) := by omega
                have g2 : ¬ (c.val < dOff + s₁.len + s₂.len) := by omega
                rw [dite_eq_right h0, dite_eq_right g1, dite_eq_right g2] }
    refine ⟨eC, fun c hc => ?_, ?_⟩
    · rcases hc with hlt | hge
      · simp [eC, hlt]
      · have g0 : ¬ (c.val < dOff) := by omega
        have g1 : ¬ (c.val < dOff + s₁.len) := by omega
        have g2 : ¬ (c.val < dOff + s₁.len + s₂.len) := by omega
        simp [eC, g0, g1, g2]
    · have hvl : ValidSegs p l := fun x hx => h1 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
      have hm1 := list_map_mapWireSeg_refl p [s₁] (fun x hx => by rw [List.mem_singleton.mp hx]; exact h1 s₁ List.mem_cons_self)
      have hm2 := list_map_mapWireSeg_refl p [s₂] (fun x hx => by rw [List.mem_singleton.mp hx]; exact h1 s₂ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hml := list_map_mapWireSeg_refl p l hvl
      have hs1_0 := segsPortBondSum_conj_unitary (Equiv.refl (Fin p)) eC [s₁]
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact h1 s₁ List.mem_cons_self)
        (by rw [hm1]; exact fun x hx => by rw [List.mem_singleton.mp hx]; exact h2 s₁ (List.mem_cons_of_mem _ List.mem_cons_self))
        (dOff₁ := dOff) (dOff₂ := dOff + s₂.len)
        (by simp [segsTotalDiamonds]; omega)
        (by rw [segsTotalDiamonds_mapWireSeg]; simp [segsTotalDiamonds]; omega)
        (fun k hk => by
          simp [segsTotalDiamonds] at hk
          have g0 : ¬ (dOff + k < dOff) := by omega
          have g1 : dOff + k < dOff + s₁.len := by omega
          simp only [eC, Equiv.coe_fn_mk, g0, ↓reduceDIte, g1]; omega)
      have hs2_0 := segsPortBondSum_conj_unitary (Equiv.refl (Fin p)) eC [s₂]
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact h1 s₂ (List.mem_cons_of_mem _ List.mem_cons_self))
        (by rw [hm2]; exact fun x hx => by rw [List.mem_singleton.mp hx]; exact h2 s₂ List.mem_cons_self)
        (dOff₁ := dOff + s₁.len) (dOff₂ := dOff)
        (by simp [segsTotalDiamonds]; omega)
        (by rw [segsTotalDiamonds_mapWireSeg]; simp [segsTotalDiamonds]; omega)
        (fun k hk => by
          simp [segsTotalDiamonds] at hk
          have g0 : ¬ (dOff + s₁.len + k < dOff) := by omega
          have g1 : ¬ (dOff + s₁.len + k < dOff + s₁.len) := by omega
          have g2 : dOff + s₁.len + k < dOff + s₁.len + s₂.len := by omega
          simp only [eC, Equiv.coe_fn_mk, g0, ↓reduceDIte, g1, g2]; omega)
      have hl_0 := segsPortBondSum_conj_unitary (Equiv.refl (Fin p)) eC l hvl
        (by rw [hml]; exact hvl)
        (dOff₁ := dOff + s₁.len + s₂.len) (dOff₂ := dOff + s₂.len + s₁.len)
        (by omega) (by rw [segsTotalDiamonds_mapWireSeg]; omega)
        (fun k hk => by
          have g0 : ¬ (dOff + s₁.len + s₂.len + k < dOff) := by omega
          have g1 : ¬ (dOff + s₁.len + s₂.len + k < dOff + s₁.len) := by omega
          have g2 : ¬ (dOff + s₁.len + s₂.len + k < dOff + s₁.len + s₂.len) := by omega
          simp only [eC, Equiv.coe_fn_mk, g0, ↓reduceDIte, g1, g2]; omega)
      have hs1_eq := hs1_0.trans (segsPortBondSum_eq_of_eq hm1 _
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact h2 s₁ (List.mem_cons_of_mem _ List.mem_cons_self))
        _ (by simp [segsTotalDiamonds]; omega))
      have hs2_eq := hs2_0.trans (segsPortBondSum_eq_of_eq hm2 _
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact h2 s₂ List.mem_cons_self)
        _ (by simp [segsTotalDiamonds]; omega))
      have hl_eq := hl_0.trans (segsPortBondSum_eq_of_eq hml _ hvl _ (by omega))
      simp only [segsPortBondSum, add_zero] at hs1_eq hs2_eq
      simp only [segsPortBondSum, Matrix.mul_add, Matrix.add_mul]
      rw [hs1_eq, hs2_eq, hl_eq]; abel
  | trans hp1 hp2 ih1 ih2 =>
    rename_i l₁ l_mid l₂
    intro M dOff h1 h2 hhi₁ hhi₂
    have hmid_val : ValidSegs p l_mid := fun x hx => h1 x (hp1.symm.subset hx)
    have hmid_diam : segsTotalDiamonds l₁ = segsTotalDiamonds l_mid := by
      unfold segsTotalDiamonds; exact (hp1.map WireSeg.len).sum_eq
    have hhi_m : dOff + segsTotalDiamonds l_mid ≤ M := by omega
    obtain ⟨eC₁, hfix₁, he₁⟩ := ih1 M dOff h1 hmid_val hhi₁ hhi_m
    obtain ⟨eC₂, hfix₂, he₂⟩ := ih2 M dOff hmid_val h2 hhi_m hhi₂
    refine ⟨eC₁.trans eC₂, fun c hc => ?_, ?_⟩
    · simp only [Equiv.trans_apply, hfix₁ c hc, hfix₂ c (by omega)]
    · have hcomp : cellNetUnitary (Equiv.refl (Fin p)) (eC₁.trans eC₂) (fun _ => false) =
          cellNetUnitary (Equiv.refl (Fin p)) eC₂ (fun _ => false) *
          cellNetUnitary (Equiv.refl (Fin p)) eC₁ (fun _ => false) := by
        unfold cellNetUnitary
        rw [← Matrix.mul_kronecker_mul]
        congr 1
        · have h1c : permCenterMat (Equiv.refl (Fin p)) = 1 := by
            ext u₁ u₂
            by_cases h : u₁ = u₂
            · subst h; simp [permCenterMat]
            · have hnot : ¬ ∀ v : Fin p, u₁ v = u₂ v := fun h' => h (funext h')
              simp [permCenterMat, h, hnot]
          rw [h1c, Matrix.mul_one]
        · ext g₂ g₁
          rw [Matrix.mul_apply, Finset.sum_eq_single (fun c => g₁ (eC₁.symm c))]
          · simp only [permFlipCellMat, Matrix.of_apply, cellFlipOp, Bool.false_eq_true, ↓reduceIte,
              Matrix.one_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Finset.prod_const_one, mul_one]
            exact Fintype.prod_equiv eC₁
              (fun c => if g₂ (eC₂ (eC₁ c)) = g₁ c then (1 : ℂ) else 0)
              (fun c' => if g₂ (eC₂ c') = g₁ (eC₁.symm c') then (1 : ℂ) else 0)
              (fun c => by simp)
          · intro gm _ hne
            simp only [permFlipCellMat, Matrix.of_apply, cellFlipOp, Bool.false_eq_true, ↓reduceIte,
              Matrix.one_apply]
            have hex : ∃ c, gm (eC₁ c) ≠ g₁ c := by
              by_contra hall; push Not at hall; apply hne
              funext c'; simpa using hall (eC₁.symm c')
            obtain ⟨c, hc⟩ := hex
            have hp0 : (∏ c : Fin M, if gm (eC₁ c) = g₁ c then (1 : ℂ) else 0) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])
            rw [hp0, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
      dsimp only
      rw [hcomp, conjTranspose_mul]
      calc cellNetUnitary (Equiv.refl (Fin p)) eC₂ (fun _ => false) *
              cellNetUnitary (Equiv.refl (Fin p)) eC₁ (fun _ => false) *
              segsPortBondSum p M dOff l₁ h1 hhi₁ *
              ((cellNetUnitary (Equiv.refl (Fin p)) eC₁ (fun _ => false))ᴴ *
               (cellNetUnitary (Equiv.refl (Fin p)) eC₂ (fun _ => false))ᴴ)
          = cellNetUnitary (Equiv.refl (Fin p)) eC₂ (fun _ => false) *
              (cellNetUnitary (Equiv.refl (Fin p)) eC₁ (fun _ => false) *
                segsPortBondSum p M dOff l₁ h1 hhi₁ *
                (cellNetUnitary (Equiv.refl (Fin p)) eC₁ (fun _ => false))ᴴ) *
              (cellNetUnitary (Equiv.refl (Fin p)) eC₂ (fun _ => false))ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [he₁, he₂]

set_option backward.isDefEq.respectTransparency false in
/-- **Segment-Permutation Unitary Equivalence (`segs_perm_unitary`)**:
    Permuting the list `segs` conjugates `segsActHam p segs₁` onto `segsActHam p segs₂`
    while fixing ALL center-spin Pauli strings `pauliStr p P ⊗ₖ 1`! -/
theorem segs_perm_unitary {p : ℕ} {segs₁ segs₂ : List WireSeg} (hperm : segs₁.Perm segs₂)
    (hv₁ : ValidSegs p segs₁) :
    have hv₂ : ValidSegs p segs₂ := fun s hs => hv₁ s (hperm.symm.subset hs)
    ∃ U : Matrix (Fin (2 ^ p) × (Fin (segsTotalDiamonds segs₂) → CellIdx))
                 (Fin (2 ^ p) × (Fin (segsTotalDiamonds segs₁) → CellIdx)) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      U * segsActHam p segs₁ hv₁ * Uᴴ = segsActHam p segs₂ hv₂ ∧
      (∀ P : Fin p → Fin 4,
        U * (pauliStr p P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs₁) → CellIdx) _ ℂ)) * Uᴴ =
        pauliStr p P ⊗ₖ (1 : Matrix (Fin (segsTotalDiamonds segs₂) → CellIdx) _ ℂ)) := by
  intro hv₂
  let M₁ := segsTotalDiamonds segs₁
  let M₂ := segsTotalDiamonds segs₂
  have hM : M₁ = M₂ := by unfold M₁ M₂ segsTotalDiamonds; exact (hperm.map WireSeg.len).sum_eq
  obtain ⟨eC0, _, heC0⟩ := segsPortBondSum_perm_equiv hperm M₁ 0 hv₁ hv₂ (by omega) (by omega)
  let eC : Fin M₁ ≃ Fin M₂ := eC0.trans (finCongr hM)
  let W₁ := bitsPermMat p (Fin M₁)
  let W₂ := bitsPermMat p (Fin M₂)
  let U₀ := cellNetUnitary (Equiv.refl (Fin p)) eC (fun _ => false)
  let U := W₂ * U₀ * W₁ᴴ
  have hW₁1 : W₁ * W₁ᴴ = 1 := permEquivMat_mul_conjTranspose _
  have hW₁2 : W₁ᴴ * W₁ = 1 := permEquivMat_conjTranspose_mul _
  have hW₂1 : W₂ * W₂ᴴ = 1 := permEquivMat_mul_conjTranspose _
  have hW₂2 : W₂ᴴ * W₂ = 1 := permEquivMat_conjTranspose_mul _
  have hU₀1 : U₀ * U₀ᴴ = 1 := cellNetUnitary_mul_conjTranspose _ _ _
  have hU₀2 : U₀ᴴ * U₀ = 1 := cellNetUnitary_conjTranspose_mul _ _ _
  have hU1 : U * Uᴴ = 1 := by
    dsimp only [U]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W₁ᴴ W₁, hW₁2, Matrix.one_mul, ← Matrix.mul_assoc U₀ U₀ᴴ, hU₀1, Matrix.one_mul, hW₂1]
  have hU2 : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W₂ᴴ W₂, hW₂2, Matrix.one_mul, ← Matrix.mul_assoc U₀ᴴ U₀, hU₀2, Matrix.one_mul, hW₁1]
  refine ⟨U, hU1, hU2, ?_, ?_⟩
  · have hcast : ∀ (m : ℕ) (hm : M₁ = m) (h2 : ValidSegs p segs₂) (hhi2 : 0 + segsTotalDiamonds segs₂ ≤ m),
        let eC' : Fin M₁ ≃ Fin m := eC0.trans (finCongr hm)
        let U' := cellNetUnitary (Equiv.refl (Fin p)) eC' (fun _ => false)
        U' * segsPortBondSum p M₁ 0 segs₁ hv₁ (by omega) * U'ᴴ =
          segsPortBondSum p m 0 segs₂ h2 hhi2 := by
      rintro _ rfl h2 hhi2
      exact heC0
    have heC : U₀ * segsPortBondSum p M₁ 0 segs₁ hv₁ (by omega) * U₀ᴴ =
        segsPortBondSum p M₂ 0 segs₂ hv₂ (by omega) := hcast M₂ hM hv₂ (by omega)
    let H₁ : Matrix (CellNetIdx (Fin p) (Fin M₁)) (CellNetIdx (Fin p) (Fin M₁)) ℂ :=
      compCellNetHam (componentOfSegs p segs₁ hv₁) (segsSiteEquiv p segs₁)
    let H₂ : Matrix (CellNetIdx (Fin p) (Fin M₂)) (CellNetIdx (Fin p) (Fin M₂)) ℂ :=
      compCellNetHam (componentOfSegs p segs₂ hv₂) (segsSiteEquiv p segs₂)
    have hU₀_ham : U₀ * H₁ * U₀ᴴ = H₂ := by
      dsimp only [H₁, H₂]
      rw [compSegs_eq_segsPortBondSum p segs₁ hv₁, compSegs_eq_segsPortBondSum p segs₂ hv₂,
        Matrix.mul_add, Matrix.add_mul]
      refine congrArg₂ (· + ·) ?_ heC
      have hc := cellNetUnitary_conj_cellNetHamOf (Equiv.refl (Fin p)) eC (fun _ => false) [] [] (by simp)
      simpa [cellNetHamOf] using hc
    dsimp only [U, segsActHam]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    calc W₂ * U₀ * W₁ᴴ * (W₁ * H₁ * W₁ᴴ) * (W₁ * (U₀ᴴ * W₂ᴴ))
        = W₂ * (U₀ * ((W₁ᴴ * W₁) * H₁ * (W₁ᴴ * W₁)) * U₀ᴴ) * W₂ᴴ := by simp only [Matrix.mul_assoc]
      _ = W₂ * (U₀ * H₁ * U₀ᴴ) * W₂ᴴ := by rw [hW₁2, Matrix.one_mul, Matrix.mul_one]
      _ = W₂ * H₂ * W₂ᴴ := by rw [hU₀_ham]
  · intro P
    have hP1 := bitsPermMat_conj_pauliStr p (Fin M₁) P
    have hP2 := bitsPermMat_conj_pauliStr p (Fin M₂) P
    have hU₀P := cellNetUnitary_conj_centerKron (Equiv.refl (Fin p)) eC (fun _ => false) (fun v => pauli1 (P v))
    dsimp only [U]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← hP1]
    calc W₂ * U₀ * W₁ᴴ * (W₁ * (genPiKron (κ := fun _ : Fin p => Fin 2) (fun v => pauli1 (P v)) ⊗ₖ
            (1 : Matrix (Fin M₁ → CellIdx) (Fin M₁ → CellIdx) ℂ)) * W₁ᴴ) * (W₁ * (U₀ᴴ * W₂ᴴ))
        = W₂ * (U₀ * ((W₁ᴴ * W₁) * (genPiKron (κ := fun _ : Fin p => Fin 2) (fun v => pauli1 (P v)) ⊗ₖ
            (1 : Matrix (Fin M₁ → CellIdx) (Fin M₁ → CellIdx) ℂ)) * (W₁ᴴ * W₁)) * U₀ᴴ) * W₂ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = W₂ * (U₀ * (genPiKron (κ := fun _ : Fin p => Fin 2) (fun v => pauli1 (P v)) ⊗ₖ
            (1 : Matrix (Fin M₁ → CellIdx) (Fin M₁ → CellIdx) ℂ)) * U₀ᴴ) * W₂ᴴ := by
            rw [hW₁2, Matrix.one_mul, Matrix.mul_one]
      _ = W₂ * (genPiKron (κ := fun _ : Fin p => Fin 2) (fun v => pauli1 (P v)) ⊗ₖ
            (1 : Matrix (Fin M₂ → CellIdx) (Fin M₂ → CellIdx) ℂ)) * W₂ᴴ := by
            rw [hU₀P]; rfl
      _ = pauliStr p P ⊗ₖ (1 : Matrix (Fin M₂ → CellIdx) (Fin M₂ → CellIdx) ℂ) := hP2

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **Disjoint Append Splitting Theorem (`segs_append_disjoint_split`)**:
    For any `ValidSegs p₁ segs₁` and `ValidSegs p₂ segs₂`, the union
    `segs := segs₁ ++ segs₂.map (shiftWireSeg p₁)` on `p₁ + p₂` centers is unitarily equivalent
    to `kronSum (segsActHam p₁ segs₁) (segsActHam p₂ segs₂)`! -/
theorem segs_append_disjoint_split {p₁ p₂ : ℕ} (segs₁ segs₂ : List WireSeg)
    (hv₁ : ValidSegs p₁ segs₁) (hv₂ : ValidSegs p₂ segs₂) :
    let segs := segs₁ ++ segs₂.map (shiftWireSeg p₁)
    have hval : ValidSegs (p₁ + p₂) segs := by
      intro s hs
      rcases List.mem_append.mp hs with h1 | h2
      · have hv := hv₁ s h1
        cases s with
        | full u v l => exact ⟨by omega, by omega, hv.2.2.1, hv.2.2.2⟩
        | half u l => exact ⟨by omega, hv.2⟩
      · exact validSegs_shiftWireSeg hv₂ s h2
    ∃ U : Matrix ((Fin (2 ^ p₁) × (Fin (segsTotalDiamonds segs₁) → CellIdx)) ×
                  (Fin (2 ^ p₂) × (Fin (segsTotalDiamonds segs₂) → CellIdx)))
                 (Fin (2 ^ (p₁ + p₂)) × (Fin (segsTotalDiamonds segs) → CellIdx)) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      U * segsActHam (p₁ + p₂) segs hval * Uᴴ =
        kronSum (segsActHam p₁ segs₁ hv₁) (segsActHam p₂ segs₂ hv₂) := by
  intro segs hval
  let M₁ := segsTotalDiamonds segs₁
  let M₂ := segsTotalDiamonds segs₂
  let M := segsTotalDiamonds segs
  have hM : M = M₁ + M₂ := by
    dsimp only [M, segs]; rw [segsTotalDiamonds_append, segsTotalDiamonds_shiftWireSeg]
  let eV : Fin (p₁ + p₂) ≃ Fin p₁ ⊕ Fin p₂ := finSumFinEquiv.symm
  let eC : Fin M ≃ Fin M₁ ⊕ Fin M₂ := (finCongr hM).trans finSumFinEquiv.symm
  let U₀ := cellNetUnitary eV eC (fun _ => false)
  let U_sum := permEquivMat (cellNetSumEquiv (Fin p₁) (Fin p₂) (Fin M₁) (Fin M₂))
  let W := bitsPermMat (p₁ + p₂) (Fin M)
  let W₁ := bitsPermMat p₁ (Fin M₁)
  let W₂ := bitsPermMat p₂ (Fin M₂)
  let W12 := W₁ ⊗ₖ W₂
  let U := W12 * U_sum * U₀ * Wᴴ
  have hW1 : W * Wᴴ = 1 := permEquivMat_mul_conjTranspose _
  have hW2 : Wᴴ * W = 1 := permEquivMat_conjTranspose_mul _
  have hW₁1 : W₁ * W₁ᴴ = 1 := permEquivMat_mul_conjTranspose _
  have hW₁2 : W₁ᴴ * W₁ = 1 := permEquivMat_conjTranspose_mul _
  have hW₂1 : W₂ * W₂ᴴ = 1 := permEquivMat_mul_conjTranspose _
  have hW₂2 : W₂ᴴ * W₂ = 1 := permEquivMat_conjTranspose_mul _
  have hW12h : W12ᴴ = W₁ᴴ ⊗ₖ W₂ᴴ := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [W12, conjTranspose_apply, Matrix.kroneckerMap_apply]
  have hW12_1 : W12 * W12ᴴ = 1 := by
    rw [hW12h]; dsimp only [W12]; rw [← Matrix.mul_kronecker_mul, hW₁1, hW₂1, Matrix.one_kronecker_one]
    exact matrix_one_congr_decEq _ _
  have hW12_2 : W12ᴴ * W12 = 1 := by
    rw [hW12h]; dsimp only [W12]; rw [← Matrix.mul_kronecker_mul, hW₁2, hW₂2, Matrix.one_kronecker_one]
    exact matrix_one_congr_decEq _ _
  have hU₀1 : U₀ * U₀ᴴ = 1 := cellNetUnitary_mul_conjTranspose _ _ _
  have hU₀2 : U₀ᴴ * U₀ = 1 := cellNetUnitary_conjTranspose_mul _ _ _
  have hUs1 : U_sum * U_sumᴴ = 1 := permEquivMat_mul_conjTranspose _
  have hUs2 : U_sumᴴ * U_sum = 1 := permEquivMat_conjTranspose_mul _
  have hU1 : U * Uᴴ = 1 := by
    dsimp only [U]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hW2, Matrix.one_mul, ← Matrix.mul_assoc U₀ U₀ᴴ, hU₀1, Matrix.one_mul,
      ← Matrix.mul_assoc U_sum U_sumᴴ, hUs1, Matrix.one_mul, hW12_1]
  have hU2 : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W12ᴴ W12, hW12_2, Matrix.one_mul, ← Matrix.mul_assoc U_sumᴴ U_sum, hUs2, Matrix.one_mul,
      ← Matrix.mul_assoc U₀ᴴ U₀, hU₀2, Matrix.one_mul, hW1]
  refine ⟨U, hU1, hU2, ?_⟩
  -- Compare port-bond lists of `segs` mapped by `(eV, eC)` with `bs₁.map inlPort ++ bs₂.map inrPort`!
  let bs := (segOffset segs).attach.flatMap fun ⟨sd, hsd⟩ =>
    have hb := segOffset_go_bounds_local 0 segs sd hsd
    segPortBonds (p₁ + p₂) M sd.2 sd.1 (hval sd.1 hb.1) (by omega)
  let bs₁ := (segOffset segs₁).attach.flatMap fun ⟨sd, hsd⟩ =>
    have hb := segOffset_go_bounds_local 0 segs₁ sd hsd
    segPortBonds p₁ M₁ sd.2 sd.1 (hv₁ sd.1 hb.1) (by omega)
  let bs₂ := (segOffset segs₂).attach.flatMap fun ⟨sd, hsd⟩ =>
    have hb := segOffset_go_bounds_local 0 segs₂ sd hsd
    segPortBonds p₂ M₂ sd.2 sd.1 (hv₂ sd.1 hb.1) (by omega)
  have heV_inl : ∀ (u : ℕ) (hu : u < p₁), eV ⟨u, by omega⟩ = .inl ⟨u, hu⟩ := fun u hu => by
    apply finSumFinEquiv.injective
    apply Fin.ext
    simp [eV, finSumFinEquiv_apply_left]
  have heV_inr : ∀ (u : ℕ) (hu : u < p₂), eV ⟨p₁ + u, by omega⟩ = .inr ⟨u, hu⟩ := fun u hu => by
    apply finSumFinEquiv.injective
    apply Fin.ext
    simp [eV, finSumFinEquiv_apply_right]
  have heC_inl : ∀ (k : ℕ) (hk : k < M₁), eC ⟨k, by omega⟩ = .inl ⟨k, hk⟩ := fun k hk => by
    apply finSumFinEquiv.injective
    apply Fin.ext
    simp [eC, finSumFinEquiv_apply_left]
  have heC_inr : ∀ (k : ℕ) (hk : k < M₂), eC ⟨M₁ + k, by omega⟩ = .inr ⟨k, hk⟩ := fun k hk => by
    apply finSumFinEquiv.injective
    apply Fin.ext
    simp [eC, finSumFinEquiv_apply_right]
  have hbond_eq :
      (bs.map fun b => netBondOp (mapPort eV eC (fun _ => false) b.1) (mapPort eV eC (fun _ => false) b.2)).sum =
      (((bs₁.map fun (b : NetPort (Fin p₁) (Fin M₁) × NetPort (Fin p₁) (Fin M₁)) =>
          (inlPort (V₂ := Fin p₂) (C₂ := Fin M₂) b.1, inlPort b.2)) ++
        (bs₂.map fun (b : NetPort (Fin p₂) (Fin M₂) × NetPort (Fin p₂) (Fin M₂)) =>
          (inrPort (V₁ := Fin p₁) (C₁ := Fin M₁) b.1, inrPort b.2))).map
        fun (b : NetPort (Fin p₁ ⊕ Fin p₂) (Fin M₁ ⊕ Fin M₂) × NetPort (Fin p₁ ⊕ Fin p₂) (Fin M₁ ⊕ Fin M₂)) =>
          netBondOp b.1 b.2).sum := by
    let f : WireSeg × ℕ → List (NetPort (Fin (p₁ + p₂)) (Fin M) × NetPort (Fin (p₁ + p₂)) (Fin M)) :=
      fun sd => if h : ValidSegs (p₁ + p₂) [sd.1] ∧ sd.2 + sd.1.len ≤ M then
        segPortBonds (p₁ + p₂) M sd.2 sd.1 (h.1 sd.1 List.mem_cons_self) h.2 else []
    let f₁ : WireSeg × ℕ → List (NetPort (Fin p₁) (Fin M₁) × NetPort (Fin p₁) (Fin M₁)) :=
      fun sd => if h : ValidSegs p₁ [sd.1] ∧ sd.2 + sd.1.len ≤ M₁ then
        segPortBonds p₁ M₁ sd.2 sd.1 (h.1 sd.1 List.mem_cons_self) h.2 else []
    let f₂ : WireSeg × ℕ → List (NetPort (Fin p₂) (Fin M₂) × NetPort (Fin p₂) (Fin M₂)) :=
      fun sd => if h : ValidSegs p₂ [sd.1] ∧ sd.2 + sd.1.len ≤ M₂ then
        segPortBonds p₂ M₂ sd.2 sd.1 (h.1 sd.1 List.mem_cons_self) h.2 else []
    have ha_gen : ∀ (p0 M0 : ℕ) (l : List (WireSeg × ℕ))
        (P : ∀ sd ∈ l, ValidSegs p0 [sd.1] ∧ sd.2 + sd.1.len ≤ M0),
        (l.attach.flatMap fun ⟨sd, hsd⟩ =>
          segPortBonds p0 M0 sd.2 sd.1 ((P sd hsd).1 sd.1 List.mem_cons_self) (P sd hsd).2) =
        l.flatMap fun sd => if h : ValidSegs p0 [sd.1] ∧ sd.2 + sd.1.len ≤ M0 then
          segPortBonds p0 M0 sd.2 sd.1 (h.1 sd.1 List.mem_cons_self) h.2 else [] := by
      intro p0 M0 l P
      induction l with
      | nil => rfl
      | cons sd tl ih =>
        simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
        congr 1
        · rw [dite_eq_left (P sd List.mem_cons_self)]
        · exact ih fun x hx => P x (List.mem_cons_of_mem _ hx)
    have hbs_f : bs = (segOffset segs).flatMap f :=
      ha_gen (p₁ + p₂) M (segOffset segs) fun sd hsd =>
        let hb := segOffset_go_bounds_local 0 segs sd hsd
        ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact hval sd.1 hb.1, by omega⟩
    have hbs1_f : bs₁ = (segOffset segs₁).flatMap f₁ :=
      ha_gen p₁ M₁ (segOffset segs₁) fun sd hsd =>
        let hb := segOffset_go_bounds_local 0 segs₁ sd hsd
        ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact hv₁ sd.1 hb.1, by omega⟩
    have hbs2_f : bs₂ = (segOffset segs₂).flatMap f₂ :=
      ha_gen p₂ M₂ (segOffset segs₂) fun sd hsd =>
        let hb := segOffset_go_bounds_local 0 segs₂ sd hsd
        ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact hv₂ sd.1 hb.1, by omega⟩
    have h1_list : ∀ (l : List WireSeg) (dOff : ℕ) (hvl : ValidSegs p₁ l) (hhi : dOff + segsTotalDiamonds l ≤ M₁),
        ((segOffset.go dOff l).flatMap f).map
          (fun b => (mapPort eV eC (fun _ => false) b.1, mapPort eV eC (fun _ => false) b.2)) =
        ((segOffset.go dOff l).flatMap f₁).map
          (fun (b : NetPort (Fin p₁) (Fin M₁) × NetPort (Fin p₁) (Fin M₁)) =>
            (inlPort (V₂ := Fin p₂) (C₂ := Fin M₂) b.1, inlPort b.2)) := by
      intro l dOff hvl hhi
      induction l generalizing dOff with
      | nil => simp [segOffset.go]
      | cons s tl ih =>
        have hvt : ValidSegs p₁ tl := fun x hx => hvl x (List.mem_cons_of_mem _ hx)
        have hhi_s : dOff + s.len ≤ M₁ := by rw [segsTotalDiamonds_cons] at hhi; omega
        have hhi_t : (dOff + s.len) + segsTotalDiamonds tl ≤ M₁ := by rw [segsTotalDiamonds_cons] at hhi; omega
        have hvs1 : ValidSegs p₁ [s] := fun x hx => by rw [List.mem_singleton.mp hx]; exact hvl s List.mem_cons_self
        have hvs : ValidSegs (p₁ + p₂) [s] := fun x hx => by
          rw [List.mem_singleton.mp hx]
          have hv := hvl s List.mem_cons_self
          cases s with
          | full u v l0 => exact ⟨by omega, by omega, hv.2.2.1, hv.2.2.2⟩
          | half u l0 => exact ⟨by omega, hv.2⟩
        simp only [segOffset.go, List.flatMap_cons, List.map_append]
        refine congrArg₂ (· ++ ·) ?_ (ih (dOff + s.len) hvt hhi_t)
        dsimp only [f, f₁]
        rw [dite_eq_left ⟨hvs, by omega⟩, dite_eq_left ⟨hvs1, hhi_s⟩]
        have hv := hvl s List.mem_cons_self
        cases s with
        | full u v l0 =>
          rcases hv with ⟨hu, hv', _, hl0⟩
          simp only [WireSeg.len] at hhi_s
          simp only [segPortBonds, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def]
          congr 1
          · congr 1
            · congr 1; apply Prod.ext
              · simp [mapPort, inlPort, heV_inl u hu]
              · simp [mapPort, inlPort, heC_inl dOff (by omega)]
            · refine List.map_congr_left fun j _ => ?_
              apply Prod.ext
              · simp [mapPort, inlPort, heC_inl (dOff + j.val) (by omega)]
              · simp [mapPort, inlPort, heC_inl (dOff + j.val + 1) (by omega)]
          · congr 1; apply Prod.ext
            · simp [mapPort, inlPort, heC_inl (dOff + (l0 - 1)) (by omega)]
            · simp [mapPort, inlPort, heV_inl v hv']
        | half u l0 =>
          rcases hv with ⟨hu, hl0⟩
          simp only [WireSeg.len] at hhi_s
          simp only [segPortBonds, List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def]
          congr 1
          · congr 1; apply Prod.ext
            · simp [mapPort, inlPort, heV_inl u hu]
            · simp [mapPort, inlPort, heC_inl dOff (by omega)]
          · refine List.map_congr_left fun j _ => ?_
            apply Prod.ext
            · simp [mapPort, inlPort, heC_inl (dOff + j.val) (by omega)]
            · simp [mapPort, inlPort, heC_inl (dOff + j.val + 1) (by omega)]
    have h2_list : ∀ (l : List WireSeg) (dOff : ℕ) (hvl : ValidSegs p₂ l) (hhi : dOff + segsTotalDiamonds l ≤ M₂),
        ((segOffset.go (M₁ + dOff) (l.map (shiftWireSeg p₁))).flatMap f).map
          (fun b => (mapPort eV eC (fun _ => false) b.1, mapPort eV eC (fun _ => false) b.2)) =
        ((segOffset.go dOff l).flatMap f₂).map
          (fun (b : NetPort (Fin p₂) (Fin M₂) × NetPort (Fin p₂) (Fin M₂)) =>
            (inrPort (V₁ := Fin p₁) (C₁ := Fin M₁) b.1, inrPort b.2)) := by
      intro l dOff hvl hhi
      induction l generalizing dOff with
      | nil => simp [segOffset.go]
      | cons s tl ih =>
        have hvt : ValidSegs p₂ tl := fun x hx => hvl x (List.mem_cons_of_mem _ hx)
        have hhi_s : dOff + s.len ≤ M₂ := by rw [segsTotalDiamonds_cons] at hhi; omega
        have hhi_t : (dOff + s.len) + segsTotalDiamonds tl ≤ M₂ := by rw [segsTotalDiamonds_cons] at hhi; omega
        have hvs2 : ValidSegs p₂ [s] := fun x hx => by rw [List.mem_singleton.mp hx]; exact hvl s List.mem_cons_self
        have hvs : ValidSegs (p₁ + p₂) [shiftWireSeg p₁ s] := by
          simpa using validSegs_shiftWireSeg (p₁ := p₁) hvs2
        simp only [List.map_cons, segOffset.go, List.flatMap_cons, List.map_append, shiftWireSeg_len]
        have htail : ((segOffset.go (M₁ + dOff + s.len) (tl.map (shiftWireSeg p₁))).flatMap f).map
            (fun b => (mapPort eV eC (fun _ => false) b.1, mapPort eV eC (fun _ => false) b.2)) =
            ((segOffset.go (dOff + s.len) tl).flatMap f₂).map
              (fun (b : NetPort (Fin p₂) (Fin M₂) × NetPort (Fin p₂) (Fin M₂)) =>
                (inrPort (V₁ := Fin p₁) (C₁ := Fin M₁) b.1, inrPort b.2)) := by
          rw [show M₁ + dOff + s.len = M₁ + (dOff + s.len) by omega]
          exact ih (dOff + s.len) hvt hhi_t
        refine congrArg₂ (· ++ ·) ?_ htail
        dsimp only [f, f₂]
        rw [dite_eq_left ⟨hvs, by rw [shiftWireSeg_len]; omega⟩, dite_eq_left ⟨hvs2, hhi_s⟩]
        have hv := hvl s List.mem_cons_self
        cases s with
        | full u v l0 =>
          rcases hv with ⟨hu, hv', _, hl0⟩
          simp only [WireSeg.len] at hhi_s
          simp only [shiftWireSeg, segPortBonds, List.map_append, List.map_cons, List.map_nil,
            List.map_map, Function.comp_def]
          congr 1
          · congr 1
            · congr 1; apply Prod.ext
              · simp [mapPort, inrPort, heV_inr u hu]
              · simp [mapPort, inrPort, heC_inr dOff (by omega)]
            · refine List.map_congr_left fun j _ => ?_
              apply Prod.ext
              · simp only [mapPort, inrPort, Bool.false_eq_true, ↓reduceIte]
                rw [show (⟨M₁ + dOff + j.val, _⟩ : Fin M) = ⟨M₁ + (dOff + j.val), by omega⟩ from Fin.ext (by dsimp; omega),
                  heC_inr (dOff + j.val) (by omega)]
              · simp only [mapPort, inrPort, Bool.false_eq_true, ↓reduceIte]
                rw [show (⟨M₁ + dOff + j.val + 1, _⟩ : Fin M) = ⟨M₁ + (dOff + j.val + 1), by omega⟩ from Fin.ext (by dsimp; omega),
                  heC_inr (dOff + j.val + 1) (by omega)]
          · congr 1; apply Prod.ext
            · simp only [mapPort, inrPort, Bool.false_eq_true, ↓reduceIte]
              rw [show (⟨M₁ + dOff + (l0 - 1), _⟩ : Fin M) = ⟨M₁ + (dOff + (l0 - 1)), by omega⟩ from Fin.ext (by dsimp; omega),
                heC_inr (dOff + (l0 - 1)) (by omega)]
            · simp [mapPort, inrPort, heV_inr v hv']
        | half u l0 =>
          rcases hv with ⟨hu, hl0⟩
          simp only [WireSeg.len] at hhi_s
          simp only [shiftWireSeg, segPortBonds, List.map_append, List.map_cons, List.map_nil,
            List.map_map, Function.comp_def]
          congr 1
          · congr 1; apply Prod.ext
            · simp [mapPort, inrPort, heV_inr u hu]
            · simp [mapPort, inrPort, heC_inr dOff (by omega)]
          · refine List.map_congr_left fun j _ => ?_
            apply Prod.ext
            · simp only [mapPort, inrPort, Bool.false_eq_true, ↓reduceIte]
              rw [show (⟨M₁ + dOff + j.val, _⟩ : Fin M) = ⟨M₁ + (dOff + j.val), by omega⟩ from Fin.ext (by dsimp; omega),
                heC_inr (dOff + j.val) (by omega)]
            · simp only [mapPort, inrPort, Bool.false_eq_true, ↓reduceIte]
              rw [show (⟨M₁ + dOff + j.val + 1, _⟩ : Fin M) = ⟨M₁ + (dOff + j.val + 1), by omega⟩ from Fin.ext (by dsimp; omega),
                heC_inr (dOff + j.val + 1) (by omega)]
    have hsplit_off : segOffset segs = segOffset.go 0 segs₁ ++ segOffset.go M₁ (segs₂.map (shiftWireSeg p₁)) := by
      unfold segOffset; rw [segOffset_go_append, zero_add]
    have hlist_eq :
        bs.map (fun b => (mapPort eV eC (fun _ => false) b.1, mapPort eV eC (fun _ => false) b.2)) =
        (bs₁.map fun (b : NetPort (Fin p₁) (Fin M₁) × NetPort (Fin p₁) (Fin M₁)) =>
          (inlPort (V₂ := Fin p₂) (C₂ := Fin M₂) b.1, inlPort b.2)) ++
        (bs₂.map fun (b : NetPort (Fin p₂) (Fin M₂) × NetPort (Fin p₂) (Fin M₂)) =>
          (inrPort (V₁ := Fin p₁) (C₁ := Fin M₁) b.1, inrPort b.2)) := by
      rw [hbs_f, hbs1_f, hbs2_f, hsplit_off, List.flatMap_append, List.map_append]
      refine congrArg₂ (· ++ ·) (h1_list segs₁ 0 hv₁ (by omega)) ?_
      have h2 := h2_list segs₂ 0 hv₂ (by omega)
      unfold segOffset
      simpa only [add_zero] using h2
    have hcon := congrArg
      (fun (xs : List (NetPort (Fin p₁ ⊕ Fin p₂) (Fin M₁ ⊕ Fin M₂) × NetPort (Fin p₁ ⊕ Fin p₂) (Fin M₁ ⊕ Fin M₂))) =>
        (xs.map fun b => netBondOp b.1 b.2).sum) hlist_eq
    simpa only [List.map_map, Function.comp_def] using hcon
  have hU₀_conj := cellNetUnitary_conj_cellNetHamOf eV eC (fun _ => false) bs
    ((bs₁.map fun (b : NetPort (Fin p₁) (Fin M₁) × NetPort (Fin p₁) (Fin M₁)) =>
        (inlPort (V₂ := Fin p₂) (C₂ := Fin M₂) b.1, inlPort b.2)) ++
     (bs₂.map fun (b : NetPort (Fin p₂) (Fin M₂) × NetPort (Fin p₂) (Fin M₂)) =>
        (inrPort (V₁ := Fin p₁) (C₁ := Fin M₁) b.1, inrPort b.2)))
    hbond_eq
  have hsum_conj := cellNetHamOf_sum_equiv bs₁ bs₂
  have hcs := compSegs_eq_cellNetHamOf (p₁ + p₂) segs hval
  have hcs1 := compSegs_eq_cellNetHamOf p₁ segs₁ hv₁
  have hcs2 := compSegs_eq_cellNetHamOf p₂ segs₂ hv₂
  have hW12_kron : W12 * kronSum (cellNetHamOf (Fin p₁) (Fin M₁) bs₁) (cellNetHamOf (Fin p₂) (Fin M₂) bs₂) * W12ᴴ =
      kronSum (segsActHam p₁ segs₁ hv₁) (segsActHam p₂ segs₂ hv₂) := by
    unfold kronSum segsActHam
    rw [hW12h]; dsimp only [W12]
    rw [Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one, hW₁1, hW₂1, ← hcs1, ← hcs2]
  dsimp only [U, segsActHam]
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  set Hc : Matrix (CellNetIdx (Fin (p₁ + p₂)) (Fin M)) (CellNetIdx (Fin (p₁ + p₂)) (Fin M)) ℂ :=
    compCellNetHam (componentOfSegs (p₁ + p₂) segs hval) (segsSiteEquiv (p₁ + p₂) segs)
  calc W12 * U_sum * U₀ * Wᴴ * (W * Hc * Wᴴ) * (W * (U₀ᴴ * (U_sumᴴ * W12ᴴ)))
      = W12 * (U_sum * (U₀ * ((Wᴴ * W) * Hc * (Wᴴ * W)) * U₀ᴴ) * U_sumᴴ) * W12ᴴ := by
          simp only [Matrix.mul_assoc]
    _ = W12 * (U_sum * (U₀ * Hc * U₀ᴴ) * U_sumᴴ) * W12ᴴ := by
          rw [hW2, Matrix.one_mul, Matrix.mul_one]
    _ = W12 * (U_sum * (U₀ * cellNetHamOf (Fin (p₁ + p₂)) (Fin M) bs * U₀ᴴ) * U_sumᴴ) * W12ᴴ := by
          rw [hcs]
    _ = W12 * kronSum (cellNetHamOf (Fin p₁) (Fin M₁) bs₁) (cellNetHamOf (Fin p₂) (Fin M₂) bs₂) * W12ᴴ := by
          rw [hU₀_conj, hsum_conj]
    _ = kronSum (segsActHam p₁ segs₁ hv₁) (segsActHam p₂ segs₂ hv₂) := hW12_kron

/-! #### `subsetSegs` Permutation, Disjoint Splitting, `pairSegs`, and `DWNetwork` Ground-Energy Bridge -/

private lemma idxOf?_eq_some_iff_of_nodup {α : Type*} [BEq α] [LawfulBEq α]
    {l : List α} (hnd : l.Nodup) (a : α) (i : ℕ) :
    l.idxOf? a = some i ↔ ∃ hi : i < l.length, l[i]'hi = a := by
  induction l generalizing i with
  | nil => simp [List.idxOf?, List.findIdx?, List.findIdx?.go]
  | cons x rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.idxOf?, List.findIdx?_cons]
    by_cases hxa : x = a
    · subst hxa
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨Nat.zero_lt_succ _, rfl⟩
      · rintro ⟨hi, hget⟩
        cases i with
        | zero => rfl
        | succ i' =>
          simp only [List.getElem_cons_succ] at hget
          exact absurd (hget ▸ List.getElem_mem (by simp at hi; omega)) hnd.1
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨hjl, hget⟩ := (ih hnd.2 j).mp hj
        exact ⟨Nat.succ_lt_succ hjl, hget⟩
      · rintro ⟨hi, hget⟩
        cases i with
        | zero => exact absurd hget hxa
        | succ i' =>
          simp only [List.getElem_cons_succ] at hget
          exact ⟨i', (ih hnd.2 i').mpr ⟨by simp at hi; omega, hget⟩, rfl⟩

private lemma idxOf?_eq_none_iff_not_mem {α : Type*} [BEq α] [LawfulBEq α]
    (l : List α) (a : α) : l.idxOf? a = none ↔ a ∉ l := by
  induction l with
  | nil => simp [List.idxOf?, List.findIdx?, List.findIdx?.go]
  | cons x rest ih =>
    simp only [List.idxOf?, List.findIdx?_cons, List.mem_cons, not_or]
    by_cases hxa : x = a
    · subst hxa; simp
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff]
      change rest.idxOf? a = none ↔ _
      rw [ih]; exact ⟨fun h => ⟨Ne.symm hxa, h⟩, fun h => h.2⟩

private lemma idxOf?_append_left {α : Type*} [BEq α] [LawfulBEq α]
    (l₁ l₂ : List α) (a : α) (ha : a ∈ l₁) :
    (l₁ ++ l₂).idxOf? a = l₁.idxOf? a := by
  induction l₁ with
  | nil => simp at ha
  | cons x rest ih =>
    simp only [List.cons_append, List.idxOf?, List.findIdx?_cons]
    by_cases hxa : x = a
    · subst hxa; simp
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have ha' : a ∈ rest := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      exact congrArg (Option.map Nat.succ) (ih ha')

private lemma idxOf?_append_right {α : Type*} [BEq α] [LawfulBEq α]
    (l₁ l₂ : List α) (a : α) (ha : a ∉ l₁) :
    (l₁ ++ l₂).idxOf? a = (l₂.idxOf? a).map (l₁.length + ·) := by
  induction l₁ with
  | nil => simp
  | cons x rest ih =>
    simp only [List.mem_cons, not_or] at ha
    have hbeq : (x == a) = false := beq_false_of_ne (Ne.symm ha.1)
    simp only [List.cons_append, List.idxOf?, List.findIdx?_cons, hbeq, Bool.false_eq_true, ↓reduceIte,
      List.length_cons]
    change Option.map (· + 1) ((rest ++ l₂).idxOf? a) = Option.map (rest.length + 1 + ·) (l₂.idxOf? a)
    rw [ih ha.2, Option.map_map]
    congr 1; funext k; dsimp; omega

open Classical in
/-- **Vertex-Permutation Invariance of `subsetSegs` (`subsetSegs_perm_verts`)**:
    Permuting the `Nodup` vertex list `verts₁ ~ verts₂` yields a unitary equivalence between
    `segsActHam verts₁.length (subsetSegs lenEdges verts₁ intact)` and
    `segsActHam verts₂.length (subsetSegs lenEdges verts₂ intact)`! -/
theorem subsetSegs_perm_verts (lenEdges : List (ℕ × ℕ × ℕ)) (intact : List ℕ)
    {verts₁ verts₂ : List ℕ} (hnd₁ : verts₁.Nodup) (hnd₂ : verts₂.Nodup)
    (hperm : verts₁.Perm verts₂)
    (hvalid : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2) :
    let segs₁ := subsetSegs lenEdges verts₁ intact
    let segs₂ := subsetSegs lenEdges verts₂ intact
    have hv₁ : ValidSegs verts₁.length segs₁ := subsetSegs_valid hvalid
    have hv₂ : ValidSegs verts₂.length segs₂ := subsetSegs_valid hvalid
    ∃ U : Matrix (Fin (2 ^ verts₂.length) × (Fin (segsTotalDiamonds segs₂) → CellIdx))
                 (Fin (2 ^ verts₁.length) × (Fin (segsTotalDiamonds segs₁) → CellIdx)) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      U * segsActHam verts₁.length segs₁ hv₁ * Uᴴ = segsActHam verts₂.length segs₂ hv₂ := by
  intro segs₁ segs₂ hv₁ hv₂
  have hlen : verts₁.length = verts₂.length := hperm.length_eq
  have hex : ∀ i : Fin verts₁.length, ∃ j : Fin verts₂.length, verts₂[j.val] = verts₁[i.val] := fun i => by
    have hmem : verts₁[i.val] ∈ verts₂ := hperm.subset (List.getElem_mem i.isLt)
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    exact ⟨⟨j, hj⟩, hget⟩
  let f : Fin verts₁.length → Fin verts₂.length := fun i => (hex i).choose
  have hf_get : ∀ i : Fin verts₁.length, verts₂[(f i).val] = verts₁[i.val] := fun i => (hex i).choose_spec
  have hf_inj : Function.Injective f := fun i₁ i₂ heq => by
    have h1 : verts₁[i₁.val] = verts₁[i₂.val] := by
      rw [← hf_get i₁, ← hf_get i₂]
      exact congrArg (fun j : Fin verts₂.length => verts₂[j.val]) heq
    exact List.nodup_iff_injective_getElem.mp hnd₁ h1
  let eV : Fin verts₁.length ≃ Fin verts₂.length :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [hlen]⟩)
  have heV_get : ∀ i : Fin verts₁.length, verts₂[(eV i).val] = verts₁[i.val] := fun i => hf_get i
  have hidx_map : ∀ a : ℕ, verts₂.idxOf? a = (verts₁.idxOf? a).map (fun i =>
      if hi : i < verts₁.length then (eV ⟨i, hi⟩).val else 0) := by
    intro a
    cases h1 : verts₁.idxOf? a with
    | none =>
      have hna : a ∉ verts₁ := (idxOf?_eq_none_iff_not_mem verts₁ a).mp h1
      have hna2 : a ∉ verts₂ := fun h => hna (hperm.symm.subset h)
      rw [(idxOf?_eq_none_iff_not_mem verts₂ a).mpr hna2]; rfl
    | some i =>
      obtain ⟨hi, hget⟩ := (idxOf?_eq_some_iff_of_nodup hnd₁ a i).mp h1
      simp only [Option.map_some, hi, ↓reduceDIte]
      exact (idxOf?_eq_some_iff_of_nodup hnd₂ a (eV ⟨i, hi⟩).val).mpr
        ⟨(eV ⟨i, hi⟩).isLt, (heV_get ⟨i, hi⟩).trans hget⟩
  have hsegs_eq : segs₂ = segs₁.map (mapWireSeg eV) := by
    dsimp only [segs₁, segs₂]
    rw [subsetSegs_eq_flatMap, subsetSegs_eq_flatMap, List.map_flatMap]
    congr 1; funext k
    unfold subsetEdgeSegs
    dsimp only
    set e := lenEdges.getD k (0, 0, 0)
    rw [hidx_map e.1, hidx_map e.2.1]
    split_ifs
    · cases h1 : verts₁.idxOf? e.1 with
      | none => simp
      | some i =>
        obtain ⟨hi, _⟩ := (idxOf?_eq_some_iff_of_nodup hnd₁ e.1 i).mp h1
        cases h2 : verts₁.idxOf? e.2.1 with
        | none => simp
        | some j =>
          obtain ⟨hj, _⟩ := (idxOf?_eq_some_iff_of_nodup hnd₁ e.2.1 j).mp h2
          simp [mapWireSeg, hi, hj]
    · rw [List.map_append]
      congr 1
      · cases h1 : verts₁.idxOf? e.1 with
        | none => simp
        | some i =>
          obtain ⟨hi, _⟩ := (idxOf?_eq_some_iff_of_nodup hnd₁ e.1 i).mp h1
          simp [mapWireSeg, hi]
      · cases h2 : verts₁.idxOf? e.2.1 with
        | none => simp
        | some j =>
          obtain ⟨hj, _⟩ := (idxOf?_eq_some_iff_of_nodup hnd₁ e.2.1 j).mp h2
          simp [mapWireSeg, hj]
  have htr : ∀ (l : List WireSeg) (hl : l = segs₁.map (mapWireSeg eV)) (hvl : ValidSegs verts₂.length l),
      ∃ U : Matrix (Fin (2 ^ verts₂.length) × (Fin (segsTotalDiamonds l) → CellIdx))
                   (Fin (2 ^ verts₁.length) × (Fin (segsTotalDiamonds segs₁) → CellIdx)) ℂ,
        U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
        U * segsActHam verts₁.length segs₁ hv₁ * Uᴴ = segsActHam verts₂.length l hvl := by
    rintro _ rfl _; exact segs_map_equiv eV segs₁ hv₁
  exact htr segs₂ hsegs_eq hv₂

private lemma list_perm_flatMap_local {α β : Type*} (l : List α) (f g : α → List β)
    (h : ∀ x ∈ l, (f x).Perm (g x)) :
    (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private lemma list_flatMap_append_perm_local {α β : Type*} (l : List α) (f g : α → List β) :
    (l.flatMap fun x => f x ++ g x).Perm (l.flatMap f ++ l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons]
    have h1 : ((f a ++ g a) ++ tl.flatMap fun x => f x ++ g x).Perm
        ((f a ++ g a) ++ (tl.flatMap f ++ tl.flatMap g)) := List.Perm.append_left _ ih
    have h2 : (f a ++ (g a ++ tl.flatMap f) ++ tl.flatMap g).Perm
        (f a ++ (tl.flatMap f ++ g a) ++ tl.flatMap g) :=
      (List.Perm.append_left _ List.perm_append_comm).append_right _
    have ha1 : (f a ++ g a) ++ (tl.flatMap f ++ tl.flatMap g) = f a ++ (g a ++ tl.flatMap f) ++ tl.flatMap g := by
      simp only [List.append_assoc]
    have ha2 : f a ++ (tl.flatMap f ++ g a) ++ tl.flatMap g = (f a ++ tl.flatMap f) ++ (g a ++ tl.flatMap g) := by
      simp only [List.append_assoc]
    exact h1.trans (ha1 ▸ ha2 ▸ h2)

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- **Disjoint Splitting Theorem for `subsetSegs` (`subsetSegs_split_disjoint`)**:
    If `verts₁, verts₂` are disjoint `Nodup` vertex lists and no edge in `intact` touches `verts₂`,
    then `segsActHam (verts₁ ++ verts₂).length (subsetSegs lenEdges (verts₁ ++ verts₂) intact)` is
    unitarily equivalent to `kronSum (segsActHam verts₁.length (subsetSegs lenEdges verts₁ intact))
    (segsActHam verts₂.length (subsetSegs lenEdges verts₂ []))`! -/
theorem subsetSegs_split_disjoint (lenEdges : List (ℕ × ℕ × ℕ)) (intact : List ℕ)
    {verts₁ verts₂ : List ℕ} (hdisj : ∀ v ∈ verts₁, v ∉ verts₂)
    (hvalid : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2)
    (havoid : ∀ (k : ℕ) (hk : k < lenEdges.length), intact.contains k = true →
      (lenEdges[k]'hk).1 ∉ verts₂ ∧ (lenEdges[k]'hk).2.1 ∉ verts₂) :
    let segs := subsetSegs lenEdges (verts₁ ++ verts₂) intact
    let segs₁ := subsetSegs lenEdges verts₁ intact
    let segs₂ := subsetSegs lenEdges verts₂ []
    have hv : ValidSegs (verts₁ ++ verts₂).length segs := subsetSegs_valid hvalid
    have hv₁ : ValidSegs verts₁.length segs₁ := subsetSegs_valid hvalid
    have hv₂ : ValidSegs verts₂.length segs₂ := subsetSegs_valid hvalid
    segsTotalDiamonds segs = segsTotalDiamonds segs₁ + segsTotalDiamonds segs₂ ∧
    ∃ U : Matrix ((Fin (2 ^ verts₁.length) × (Fin (segsTotalDiamonds segs₁) → CellIdx)) ×
                  (Fin (2 ^ verts₂.length) × (Fin (segsTotalDiamonds segs₂) → CellIdx)))
                 (Fin (2 ^ (verts₁ ++ verts₂).length) × (Fin (segsTotalDiamonds segs) → CellIdx)) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      U * segsActHam (verts₁ ++ verts₂).length segs hv * Uᴴ =
        kronSum (segsActHam verts₁.length segs₁ hv₁) (segsActHam verts₂.length segs₂ hv₂) := by
  intro segs segs₁ segs₂ hv hv₁ hv₂
  let p₁ := verts₁.length
  let p₂ := verts₂.length
  have hperm_segs : segs.Perm (segs₁ ++ segs₂.map (shiftWireSeg p₁)) := by
    have hper_k : ∀ k ∈ List.range lenEdges.length,
        (subsetEdgeSegs lenEdges (verts₁ ++ verts₂) intact k).Perm
          (subsetEdgeSegs lenEdges verts₁ intact k ++
            (subsetEdgeSegs lenEdges verts₂ [] k).map (shiftWireSeg p₁)) := by
      intro k hk
      have hklt : k < lenEdges.length := List.mem_range.mp hk
      have hget : lenEdges.getD k (0, 0, 0) = lenEdges[k]'hklt := by
        simp [List.getD_eq_getElem?_getD, hklt]
      set e := lenEdges[k]'hklt
      unfold subsetEdgeSegs
      dsimp only
      rw [hget]
      by_cases hint : intact.contains k = true
      · have hav := havoid k hklt hint
        have hnone1 : verts₂.idxOf? e.1 = none := (idxOf?_eq_none_iff_not_mem verts₂ e.1).mpr hav.1
        have hnone2 : verts₂.idxOf? e.2.1 = none := (idxOf?_eq_none_iff_not_mem verts₂ e.2.1).mpr hav.2
        have hidx1 : (verts₁ ++ verts₂).idxOf? e.1 = verts₁.idxOf? e.1 := by
          by_cases hm : e.1 ∈ verts₁
          · exact idxOf?_append_left verts₁ verts₂ e.1 hm
          · rw [idxOf?_append_right verts₁ verts₂ e.1 hm, hnone1,
                (idxOf?_eq_none_iff_not_mem verts₁ e.1).mpr hm]; rfl
        have hidx2 : (verts₁ ++ verts₂).idxOf? e.2.1 = verts₁.idxOf? e.2.1 := by
          by_cases hm : e.2.1 ∈ verts₁
          · exact idxOf?_append_left verts₁ verts₂ e.2.1 hm
          · rw [idxOf?_append_right verts₁ verts₂ e.2.1 hm, hnone2,
                (idxOf?_eq_none_iff_not_mem verts₁ e.2.1).mpr hm]; rfl
        simp only [hint, ↓reduceIte, List.contains_nil, Bool.false_eq_true, hnone1, hnone2,
          List.append_nil, List.map_nil, hidx1, hidx2]
        exact List.Perm.refl _
      · simp only [hint, ↓reduceIte, List.contains_nil, Bool.false_eq_true, List.map_append]
        have hpt : ∀ (a : ℕ) (len : ℕ),
            (match (verts₁ ++ verts₂).idxOf? a with | some i => [WireSeg.half i len] | none => []) =
            (match verts₁.idxOf? a with | some i => [WireSeg.half i len] | none => []) ++
            (match verts₂.idxOf? a with | some i => [WireSeg.half i len] | none => []).map (shiftWireSeg p₁) := by
          intro a len
          by_cases hm1 : a ∈ verts₁
          · have hm2 : a ∉ verts₂ := hdisj a hm1
            rw [idxOf?_append_left verts₁ verts₂ a hm1, (idxOf?_eq_none_iff_not_mem verts₂ a).mpr hm2]
            simp
          · rw [idxOf?_append_right verts₁ verts₂ a hm1, (idxOf?_eq_none_iff_not_mem verts₁ a).mpr hm1]
            cases verts₂.idxOf? a with
            | none => simp
            | some j => simp [shiftWireSeg, p₁]
        rw [hpt e.1 (cutHalfLen e.2.2 true), hpt e.2.1 (cutHalfLen e.2.2 false)]
        set A₁ := match verts₁.idxOf? e.1 with | some i => [WireSeg.half i (cutHalfLen e.2.2 true)] | none => []
        set B₁ := (match verts₂.idxOf? e.1 with | some i => [WireSeg.half i (cutHalfLen e.2.2 true)] | none => []).map (shiftWireSeg p₁)
        set A₂ := match verts₁.idxOf? e.2.1 with | some i => [WireSeg.half i (cutHalfLen e.2.2 false)] | none => []
        set B₂ := (match verts₂.idxOf? e.2.1 with | some i => [WireSeg.half i (cutHalfLen e.2.2 false)] | none => []).map (shiftWireSeg p₁)
        have hmid : (A₁ ++ (B₁ ++ A₂) ++ B₂).Perm (A₁ ++ (A₂ ++ B₁) ++ B₂) :=
          (List.Perm.append_left _ List.perm_append_comm).append_right _
        have ha1 : (A₁ ++ B₁) ++ (A₂ ++ B₂) = A₁ ++ (B₁ ++ A₂) ++ B₂ := by simp only [List.append_assoc]
        have ha2 : A₁ ++ (A₂ ++ B₁) ++ B₂ = (A₁ ++ A₂) ++ (B₁ ++ B₂) := by simp only [List.append_assoc]
        rw [ha1, ← ha2]; exact hmid
    have hp1 : segs.Perm ((List.range lenEdges.length).flatMap fun k =>
        subsetEdgeSegs lenEdges verts₁ intact k ++
        (subsetEdgeSegs lenEdges verts₂ [] k).map (shiftWireSeg p₁)) :=
      list_perm_flatMap_local _ _ _ hper_k
    have hp2 : ((List.range lenEdges.length).flatMap fun k =>
        subsetEdgeSegs lenEdges verts₁ intact k ++
        (subsetEdgeSegs lenEdges verts₂ [] k).map (shiftWireSeg p₁)).Perm
        (segs₁ ++ (List.range lenEdges.length).flatMap fun k =>
          (subsetEdgeSegs lenEdges verts₂ [] k).map (shiftWireSeg p₁)) :=
      list_flatMap_append_perm_local _ _ _
    have heq3 : segs₁ ++ (List.range lenEdges.length).flatMap (fun k =>
        (subsetEdgeSegs lenEdges verts₂ [] k).map (shiftWireSeg p₁)) =
        segs₁ ++ segs₂.map (shiftWireSeg p₁) := by
      congr 1; exact (List.map_flatMap ..).symm
    exact hp1.trans (heq3 ▸ hp2)
  have hM : segsTotalDiamonds segs = segsTotalDiamonds segs₁ + segsTotalDiamonds segs₂ := by
    calc segsTotalDiamonds segs
        = segsTotalDiamonds (segs₁ ++ segs₂.map (shiftWireSeg p₁)) := by
            unfold segsTotalDiamonds; exact (hperm_segs.map WireSeg.len).sum_eq
      _ = segsTotalDiamonds segs₁ + segsTotalDiamonds segs₂ := by
            rw [segsTotalDiamonds_append, segsTotalDiamonds_shiftWireSeg]
  refine ⟨hM, ?_⟩
  have hlen_app : (verts₁ ++ verts₂).length = p₁ + p₂ := List.length_append
  obtain ⟨U_p, hUp1, hUp2, hUpH, _⟩ := segs_perm_unitary (p := (verts₁ ++ verts₂).length) hperm_segs hv
  obtain ⟨U_s, hUs1, hUs2, hUsH⟩ := segs_append_disjoint_split (p₁ := p₁) (p₂ := p₂) segs₁ segs₂ hv₁ hv₂
  -- Cast `(verts₁ ++ verts₂).length` to `p₁ + p₂` cleanly by `subst`-style `cast`!
  have hcast_eq : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂) (l : List WireSeg) (h1 : ValidSegs q₁ l) (h2 : ValidSegs q₂ l),
      ∃ V : Matrix (Fin (2 ^ q₂) × (Fin (segsTotalDiamonds l) → CellIdx))
                   (Fin (2 ^ q₁) × (Fin (segsTotalDiamonds l) → CellIdx)) ℂ,
        V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧ V * segsActHam q₁ l h1 * Vᴴ = segsActHam q₂ l h2 := by
    intro q₁ q₂ hq l h1 h2; subst hq
    exact ⟨1, by simp, by simp, by simp⟩
  obtain ⟨V, hV1, hV2, hVH⟩ := hcast_eq hlen_app (segs₁ ++ segs₂.map (shiftWireSeg p₁))
    (fun s hs => hv s (hperm_segs.symm.subset hs))
    (by intro s hs; rcases List.mem_append.mp hs with h1 | h2
        · have h := hv₁ s h1; cases s with
          | full u v l => exact ⟨by omega, by omega, h.2.2.1, h.2.2.2⟩
          | half u l => exact ⟨by omega, h.2⟩
        · exact validSegs_shiftWireSeg hv₂ s h2)
  let U := U_s * V * U_p
  refine ⟨U, ?_, ?_, ?_⟩
  · dsimp only [U]
    rw [conjTranspose_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U_p U_pᴴ, hUp1, Matrix.one_mul, ← Matrix.mul_assoc V Vᴴ, hV1, Matrix.one_mul, hUs1]
  · dsimp only [U]
    rw [conjTranspose_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U_sᴴ U_s, hUs2, Matrix.one_mul, ← Matrix.mul_assoc Vᴴ V, hV2, Matrix.one_mul, hUp2]
  · dsimp only [U]
    rw [conjTranspose_mul, conjTranspose_mul]
    calc U_s * V * U_p * segsActHam (verts₁ ++ verts₂).length segs hv * (U_pᴴ * (Vᴴ * U_sᴴ))
        = U_s * (V * (U_p * segsActHam (verts₁ ++ verts₂).length segs hv * U_pᴴ) * Vᴴ) * U_sᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U_s * (V * segsActHam (verts₁ ++ verts₂).length (segs₁ ++ segs₂.map (shiftWireSeg p₁)) _ * Vᴴ) * U_sᴴ := by
            rw [hUpH]
      _ = U_s * segsActHam (p₁ + p₂) (segs₁ ++ segs₂.map (shiftWireSeg p₁)) _ * U_sᴴ := by
            rw [hVH]
      _ = kronSum (segsActHam p₁ segs₁ hv₁) (segsActHam p₂ segs₂ hv₂) := hUsH

open Classical in
/-- Trace & ground-energy splitting corollary of `subsetSegs_split_disjoint`. -/
theorem subsetSegs_split_trace_and_groundEnergy (lenEdges : List (ℕ × ℕ × ℕ)) (intact : List ℕ)
    {verts₁ verts₂ : List ℕ} (hdisj : ∀ v ∈ verts₁, v ∉ verts₂)
    (hvalid : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2)
    (havoid : ∀ (k : ℕ) (hk : k < lenEdges.length), intact.contains k = true →
      (lenEdges[k]'hk).1 ∉ verts₂ ∧ (lenEdges[k]'hk).2.1 ∉ verts₂) :
    let segs := subsetSegs lenEdges (verts₁ ++ verts₂) intact
    let segs₁ := subsetSegs lenEdges verts₁ intact
    let segs₂ := subsetSegs lenEdges verts₂ []
    have hv : ValidSegs (verts₁ ++ verts₂).length segs := subsetSegs_valid hvalid
    have hv₁ : ValidSegs verts₁.length segs₁ := subsetSegs_valid hvalid
    have hv₂ : ValidSegs verts₂.length segs₂ := subsetSegs_valid hvalid
    have hH := segsActHam_isHermitian (verts₁ ++ verts₂).length segs hv
    have hH₁ := segsActHam_isHermitian verts₁.length segs₁ hv₁
    have hH₂ := segsActHam_isHermitian verts₂.length segs₂ hv₂
    hermGroundEnergy hH = hermGroundEnergy hH₁ + hermGroundEnergy hH₂ ∧
    (∀ t : ℝ, (hermExp hH t).trace = (hermExp hH₁ t).trace * (hermExp hH₂ t).trace) := by
  intro segs segs₁ segs₂ hv hv₁ hv₂ hH hH₁ hH₂
  obtain ⟨_, U, hU1, hU2, hUH⟩ := subsetSegs_split_disjoint lenEdges intact hdisj hvalid havoid
  let h12 := kronSum_isHermitian hH₁ hH₂
  constructor
  · have hge := hermGroundEnergy_conj_unitary hH h12 U hU1 hU2 hUH
    rw [← hge]
    exact hermGroundEnergy_kronSum hH₁ hH₂
  · intro t
    have htr := (hermFunGen_trace_conj_unitary hH h12 U hU1 hU2 hUH (fun x => Real.exp (-t * x))).1
    change (hermExp h12 t).trace = (hermExp hH t).trace at htr
    have hexp := hermExp_kronSum hH₁ hH₂ t
    have htr1 : (hermExp hH t).trace = (hermExp hH₁ t ⊗ₖ hermExp hH₂ t).trace := by
      rw [← htr]
      exact congrArg Matrix.trace ((hermExp_congr_decEq _ _ h12 t).trans hexp)
    rw [htr1]
    exact trace_kronecker_local _ _

open Classical in
set_option backward.isDefEq.respectTransparency false in
/-- All-cut `subsetSegs lenEdges verts []` splits into the product of `verts.length` isolated stars
    `subsetSegs lenEdges [v] []` (`v ∈ verts`), both in diamond count, ground energy, and partition function! -/
theorem subsetSegs_cut_split_stars (lenEdges : List (ℕ × ℕ × ℕ))
    (verts : List ℕ) (hnd : verts.Nodup)
    (hvalid : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2) :
    let segs := subsetSegs lenEdges verts []
    have hv : ValidSegs verts.length segs := subsetSegs_valid hvalid
    have hH := segsActHam_isHermitian verts.length segs hv
    segsTotalDiamonds segs = (verts.map fun v => segsTotalDiamonds (subsetSegs lenEdges [v] [])).sum ∧
    hermGroundEnergy hH =
      (verts.map fun v => hermGroundEnergy (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid))).sum ∧
    (∀ t : ℝ, (hermExp hH t).trace =
      (verts.map fun v => (hermExp (segsActHam_isHermitian 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hvalid)) t).trace).prod) := by
  induction verts with
  | nil =>
    have hnil : subsetSegs lenEdges [] [] = [] := by
      unfold subsetSegs
      rw [List.flatMap_eq_nil_iff]
      intro k _; simp [List.idxOf?, List.findIdx?, List.findIdx?.go]
    have hzero_case : ∀ (l : List WireSeg) (hl : l = []) (hvl : ValidSegs 0 l),
        let hHl := segsActHam_isHermitian 0 l hvl
        segsTotalDiamonds l = 0 ∧ hermGroundEnergy hHl = 0 ∧ ∀ t : ℝ, (hermExp hHl t).trace = 1 := by
      rintro _ rfl hvl
      intro hHl
      have hH0 : segsActHam 0 [] hvl = 0 := by
        have hc : (compCellNetHam (componentOfSegs 0 [] hvl) (segsSiteEquiv 0 []) :
            Matrix (CellNetIdx (Fin 0) (Fin (segsTotalDiamonds []))) _ ℂ) = 0 := by
          rw [compSegs_eq_segsPortBondSum 0 [] hvl]
          have h1 : genPiSum (κ := fun _ : Fin (segsTotalDiamonds []) => CellIdx) (fun _ => cellHam) = 0 := by
            unfold genPiSum; apply Finset.sum_eq_zero; intro i; exact Fin.elim0 i
          rw [h1, Matrix.kronecker_zero, zero_add]; rfl
        let B := bitsPermMat 0 (Fin (segsTotalDiamonds []))
        let H0 : Matrix (CellNetIdx (Fin 0) (Fin (segsTotalDiamonds [])))
                        (CellNetIdx (Fin 0) (Fin (segsTotalDiamonds []))) ℂ :=
          compCellNetHam (componentOfSegs 0 [] hvl) (segsSiteEquiv 0 [])
        change B * H0 * Bᴴ = 0
        rw [show H0 = 0 from hc, Matrix.mul_zero, Matrix.zero_mul]
      have hE0 : hermGroundEnergy hHl = 0 := by
        obtain ⟨v, _, _, hray⟩ := exists_ground_unit_vec hHl
        rw [← hray]; unfold rayleighG; rw [hH0]; simp
      refine ⟨rfl, hE0, fun t => ?_⟩
      have hcard : Fintype.card (Fin (2 ^ 0) × (Fin (segsTotalDiamonds []) → CellIdx)) = 1 := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]; rfl
      have hE_all : ∀ i, hHl.eigenvalues i = 0 := fun i => by
        set U : Matrix (Fin (2 ^ 0) × (Fin (segsTotalDiamonds []) → CellIdx))
                       (Fin (2 ^ 0) × (Fin (segsTotalDiamonds []) → CellIdx)) ℂ :=
          hHl.eigenvectorUnitary.1
        have hU2 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hHl.eigenvectorUnitary
        have hspec : (0 : Matrix _ _ ℂ) =
            U * Matrix.diagonal (fun k => ((hHl.eigenvalues k : ℝ) : ℂ)) * Uᴴ :=
          hH0.symm.trans (herm_spectral_decomp hHl)
        have hD : Matrix.diagonal (fun k => ((hHl.eigenvalues k : ℝ) : ℂ)) = 0 := by
          have h1 := congrArg (fun M => Uᴴ * M * U) hspec.symm
          simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, Matrix.mul_one] at h1
          exact h1
        exact Complex.ofReal_inj.mp (by simpa [Matrix.diagonal_apply] using congrFun (congrFun hD i) i)
      simp only [hermExp, hermFunGen_trace, hE_all, mul_zero, Real.exp_zero, Complex.ofReal_one,
        Finset.sum_const, Finset.card_univ, hcard, one_smul]
    intro segs hv hH
    simpa only [List.length_nil, List.map_nil, List.sum_nil, List.prod_nil] using
      hzero_case segs hnil hv
  | cons v rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hM_r, hE_r, hT_r⟩ := ih hnd.2
    have hdisj : ∀ x ∈ ([v] : List ℕ), x ∉ rest := fun x hx => by
      rw [List.mem_singleton.mp hx]; exact hnd.1
    have hsplit_M := (subsetSegs_split_disjoint lenEdges [] hdisj hvalid (fun _ _ h => by simp at h)).1
    obtain ⟨hsplit_E, hsplit_T⟩ := subsetSegs_split_trace_and_groundEnergy lenEdges [] hdisj hvalid
      (fun _ _ h => by simp at h)
    intro segs hv hH
    refine ⟨?_, ?_, fun t => ?_⟩
    · simpa only [List.singleton_append, List.map_cons, List.sum_cons, hM_r] using hsplit_M
    · simpa only [List.singleton_append, List.map_cons, List.sum_cons, hE_r] using hsplit_E
    · simpa only [List.singleton_append, List.map_cons, List.prod_cons, hT_r t] using hsplit_T t

/-- Canonical extended edge list realizing `pairSegs m d1 d2 halfLen` as `subsetSegs _ [0, 1] [0]`! -/
def pairExtEdges (m d1 d2 halfLen : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(0, 1, m)] ++
  (List.range (d1 - 1)).map (fun i => (0, 2 + i, 2 * halfLen)) ++
  (List.range (d2 - 1)).map (fun j => (1, 2 + (d1 - 1) + j, 2 * halfLen))

/-- Exact list equality `subsetSegs (pairExtEdges m d1 d2 halfLen) [0, 1] [0] = pairSegs m d1 d2 halfLen`! -/
theorem pairSegs_eq_subsetSegs_pairExt (m d1 d2 halfLen : ℕ) :
    subsetSegs (pairExtEdges m d1 d2 halfLen) [0, 1] [0] = pairSegs m d1 d2 halfLen := by
  let es := pairExtEdges m d1 d2 halfLen
  have hlen : es.length = 1 + (d1 - 1) + (d2 - 1) := by
    simp [es, pairExtEdges]; omega
  have hidx0 : ([0, 1] : List ℕ).idxOf? 0 = some 0 := rfl
  have hidx1 : ([0, 1] : List ℕ).idxOf? 1 = some 1 := rfl
  have hidx_ge2 : ∀ u, 2 ≤ u → ([0, 1] : List ℕ).idxOf? u = none := fun u hu =>
    (idxOf?_eq_none_iff_not_mem [0, 1] u).mpr (by simp; omega)
  have hget0 : es.getD 0 (0, 0, 0) = (0, 1, m) := by simp [es, pairExtEdges]
  have hget_L : ∀ i < d1 - 1, es.getD (1 + i) (0, 0, 0) = (0, 2 + i, 2 * halfLen) := fun i hi => by
    dsimp only [es, pairExtEdges]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
    simp [show 1 + i - 1 = i by omega]
  have hget_R : ∀ j < d2 - 1, es.getD (1 + (d1 - 1) + j) (0, 0, 0) = (1, 2 + (d1 - 1) + j, 2 * halfLen) := fun j hj => by
    dsimp only [es, pairExtEdges]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      List.getElem_append_right (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range, List.length_append, List.length_cons,
      List.length_nil, List.length_map, List.length_range]
    congr 1; congr 1; omega
  have hcut : cutHalfLen (2 * halfLen) true = halfLen := by unfold cutHalfLen; simp
  have hrange_split : ∀ a b : ℕ, List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := fun a b => by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
        List.map_singleton, List.append_assoc]
  have hmap : ∀ (n : ℕ) (f : ℕ → List WireSeg) (x : WireSeg),
      (∀ i < n, f i = [x]) → (List.range n).flatMap f = List.replicate n x := fun n f x hf => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)), hf n (Nat.lt_succ_self n), List.replicate_succ']
  rw [subsetSegs_eq_flatMap]
  change (List.range es.length).flatMap (subsetEdgeSegs es [0, 1] [0]) = pairSegs m d1 d2 halfLen
  rw [hlen, hrange_split (1 + (d1 - 1)) (d2 - 1), hrange_split 1 (d1 - 1),
    List.flatMap_append, List.flatMap_append]
  have h0 : (List.range 1).flatMap (subsetEdgeSegs es [0, 1] [0]) = [.full 0 1 m] := by
    rw [List.range_one, List.flatMap_singleton]
    unfold subsetEdgeSegs
    simp only [hget0, hidx0, hidx1]
    rfl
  rw [h0, List.singleton_append]
  unfold pairSegs
  refine congrArg₂ (· ++ ·) (congrArg (WireSeg.full 0 1 m :: ·) ?_) ?_
  · rw [List.flatMap_map]
    refine hmap (d1 - 1) _ _ fun i hi => ?_
    have hne : ([0] : List ℕ).contains (1 + i) = false := by simp
    simp only [subsetEdgeSegs, hget_L i hi, hidx0, hidx_ge2 (2 + i) (by omega),
      hne, Bool.false_eq_true, ↓reduceIte, List.append_nil, hcut]
  · rw [List.flatMap_map]
    refine hmap (d2 - 1) _ _ fun j hj => ?_
    have hne : ([0] : List ℕ).contains (1 + (d1 - 1) + j) = false := by simp
    simp only [subsetEdgeSegs, hget_R j hj, hidx1,
      hidx_ge2 (2 + (d1 - 1) + j) (by omega), hne, Bool.false_eq_true, ↓reduceIte, List.append_nil, hcut]

/-- `groundEnergy H = hermGroundEnergy hH` for any Hermitian `H : Matrix (Fin d) (Fin d) ℂ` (`0 < d`). -/
lemma groundEnergy_eq_hermGroundEnergy {d : ℕ} (hd : 0 < d) {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) :
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    QMC.Reduction.groundEnergy H = hermGroundEnergy hH := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  apply le_antisymm
  · obtain ⟨v, hnv, _, hray⟩ := exists_ground_unit_vec hH
    rw [← hray]
    exact QMC.Reduction.groundEnergy_le_rayleigh H hnv
  · rw [QMC.Reduction.le_groundEnergy_iff hd]
    intro v hv
    exact hermGroundEnergy_le_rayleighG hH hv

open Classical in
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Master Active-Sector Ground-Energy Bridge for `DWNetwork` (`dwNetwork_active_groundEnergy_eq`)**:
    For ANY `dwNet : DWNetwork n` with `dwNet.extEdges = []` matching `lenEdges` on `N` centers via
    a site bijection `eSite : Fin N ⊕ (Fin M × Fin 4) ≃ Fin n`,
    `groundEnergy dwNet.ham = (M : ℝ) / 4 + hermGroundEnergy (segsActHam_isHermitian N segs hval)`
    where `segs := subsetSegs lenEdges (List.range N) (List.range lenEdges.length)`! -/
theorem dwNetwork_active_groundEnergy_eq {n N : ℕ} (dwNet : DWNetwork n)
    (lenEdges : List (ℕ × ℕ × ℕ))
    (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2)
    (hext : dwNet.extEdges = [])
    (hw_len : dwNet.numWires = lenEdges.length)
    (hwire_len : ∀ w : Fin dwNet.numWires, dwNet.len w = (lenEdges[w.val]'(hw_len ▸ w.isLt)).2.2)
    (eSite : Fin N ⊕ (Fin (segsTotalDiamonds (subsetSegs lenEdges (List.range N) (List.range lenEdges.length))) × Fin 4) ≃ Fin n)
    (hleft : ∀ w : Fin dwNet.numWires,
      dwNet.leftEnd w = eSite (.inl ⟨(lenEdges[w.val]'(hw_len ▸ w.isLt)).1, (hvalid _ (List.getElem_mem _)).1⟩))
    (hright : ∀ w : Fin dwNet.numWires,
      dwNet.rightEnd w = eSite (.inl ⟨(lenEdges[w.val]'(hw_len ▸ w.isLt)).2.1, (hvalid _ (List.getElem_mem _)).2.1⟩))
    (hM_ge : ∀ (w : Fin dwNet.numWires) (d : Fin (dwNet.len w)),
      edgeDiamOffset lenEdges w.val + d.val <
        segsTotalDiamonds (subsetSegs lenEdges (List.range N) (List.range lenEdges.length)))
    (hdA : ∀ (w : Fin dwNet.numWires) (d : Fin (dwNet.len w)),
      dwNet.diagA w d = eSite (.inr (⟨edgeDiamOffset lenEdges w.val + d.val, hM_ge w d⟩, 1)))
    (hdB : ∀ (w : Fin dwNet.numWires) (d : Fin (dwNet.len w)),
      dwNet.diagB w d = eSite (.inr (⟨edgeDiamOffset lenEdges w.val + d.val, hM_ge w d⟩, 2)))
    (hdC : ∀ (w : Fin dwNet.numWires) (d : Fin (dwNet.len w)),
      dwNet.tipC w d = eSite (.inr (⟨edgeDiamOffset lenEdges w.val + d.val, hM_ge w d⟩, 0)))
    (hdD : ∀ (w : Fin dwNet.numWires) (d : Fin (dwNet.len w)),
      dwNet.tipD w d = eSite (.inr (⟨edgeDiamOffset lenEdges w.val + d.val, hM_ge w d⟩, 3))) :
    let segs := subsetSegs lenEdges (List.range N) (List.range lenEdges.length)
    have hval : ValidSegs N segs := by
      have h := subsetSegs_valid (edges := lenEdges) (verts := List.range N) (intact := List.range lenEdges.length)
        (fun e he => ⟨(hvalid e he).2.2.1, (hvalid e he).2.2.2⟩)
      simpa [List.length_range] using h
    QMC.Reduction.groundEnergy dwNet.ham =
      ((segsTotalDiamonds segs : ℝ) / 4) +
      hermGroundEnergy (segsActHam_isHermitian N segs hval) := by
  intro segs hval
  let M := segsTotalDiamonds segs
  obtain ⟨hedge_eq, hM_eq, hoff_eq⟩ := subsetSegs_range_edge_decomp lenEdges hvalid (List.range lenEdges.length)
  -- Step 1: Bijection `eD : dwNet.DIdx ≃ Fin M` mapping `(w, d) ↦ edgeDiamOffset lenEdges w + d`
  let toFin : dwNet.DIdx → Fin M := fun δ => ⟨edgeDiamOffset lenEdges δ.1.val + δ.2.val, hM_ge δ.1 δ.2⟩
  have htoFin_inj : Function.Injective toFin := by
    rintro ⟨w₁, d₁⟩ ⟨w₂, d₂⟩ heq
    have hv : edgeDiamOffset lenEdges w₁.val + d₁.val = edgeDiamOffset lenEdges w₂.val + d₂.val :=
      congrArg Fin.val heq
    have hw_eq : w₁ = w₂ := by
      rcases lt_trichotomy w₁.val w₂.val with hlt | heqv | hgt
      · have h1 := edgeDiamOffset_add_le_of_lt lenEdges (hw_len ▸ w₁.isLt) hlt
        have hd1 : d₁.val < (lenEdges[w₁.val]'(hw_len ▸ w₁.isLt)).2.2 := by rw [← hwire_len w₁]; exact d₁.isLt
        omega
      · exact Fin.ext heqv
      · have h1 := edgeDiamOffset_add_le_of_lt lenEdges (hw_len ▸ w₂.isLt) hgt
        have hd2 : d₂.val < (lenEdges[w₂.val]'(hw_len ▸ w₂.isLt)).2.2 := by rw [← hwire_len w₂]; exact d₂.isLt
        omega
    subst hw_eq
    have hd_eq : d₁.val = d₂.val := Nat.add_left_cancel hv
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hd_eq))
  have hcard_D : Fintype.card dwNet.DIdx = Fintype.card (Fin M) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    have hsum : (∑ w : Fin dwNet.numWires, Fintype.card (Fin (dwNet.len w))) =
        ∑ k : Fin lenEdges.length, (lenEdges[k.val]'k.isLt).2.2 := by
      refine Fintype.sum_equiv (finCongr hw_len) _ _ fun w => ?_
      simp [hwire_len w, finCongr]
    rw [hsum]
    dsimp only [M, segs]
    rw [hM_eq]
    clear hsum toFin htoFin_inj
    have hlist : ∀ (l : List (ℕ × ℕ × ℕ)), (∑ k : Fin l.length, (l[k.val]'k.isLt).2.2) = (l.map fun e => e.2.2).sum := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons]
        change (∑ k : Fin (tl.length + 1), ((a :: tl)[k.val]'k.isLt).2.2) = _
        rw [Fin.sum_univ_succ]; simp [ih]
    exact hlist lenEdges
  let eD : dwNet.DIdx ≃ Fin M :=
    Equiv.ofBijective toFin ((Fintype.bijective_iff_injective_and_card toFin).mpr ⟨htoFin_inj, hcard_D⟩)
  -- Step 2: Exact conjugation `(cellNetIso eSite)ᴴ * dwNet.ham * cellNetIso eSite = (M/4)•1 + compCellNetHam`!
  let H_comp : Matrix (ActIdx N M) (ActIdx N M) ℂ :=
    compCellNetHam (componentOfSegs N segs hval) (segsSiteEquiv N segs)
  have hconj_ham :
      (cellNetIso eSite)ᴴ * dwNet.ham * cellNetIso eSite =
        (((M : ℝ) / 4 : ℝ) : ℂ) • (1 : Matrix (ActIdx N M) (ActIdx N M) ℂ) + H_comp := by
    have hcomp_eq := compSegs_eq_cellNetHamOf N segs hval
    have hext0 : dwNet.extHam = 0 := by unfold DWNetwork.extHam; rw [hext]; simp
    unfold DWNetwork.ham
    rw [hext0, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.sum_mul]
    -- Diamond sum
    have hdiag_sum :
        (∑ δ : dwNet.DIdx, (cellNetIso eSite)ᴴ * dwNet.diamondHam δ * cellNetIso eSite) =
        (((M : ℝ) / 4 : ℝ) : ℂ) • (1 : Matrix (ActIdx N M) (ActIdx N M) ℂ) +
        ((1 : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) ⊗ₖ
          genPiSum (κ := fun _ : Fin M => CellIdx) (fun _ => cellHam)) := by
      rw [Fintype.sum_equiv eD _ (fun δ' : Fin M => ((4 : ℂ)⁻¹) • (1 : Matrix (ActIdx N M) (ActIdx N M) ℂ) +
            actCellOp N M δ' cellHam) (fun δ => by
          unfold DWNetwork.diamondHam
          have he : eD δ = ⟨edgeDiamOffset lenEdges δ.1.val + δ.2.val, hM_ge δ.1 δ.2⟩ := rfl
          rw [hdA δ.1 δ.2, hdB δ.1 δ.2, hdC δ.1 δ.2, hdD δ.1 δ.2, he]
          exact cellNetIso_conj_diamond eSite (eD δ))]
      rw [Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        congr 1; push_cast; ring
      · unfold genPiSum actCellOp
        rw [kronecker_sum_local]
        refine Finset.sum_congr rfl fun δ _ => ?_
        congr 1; ext c₁ c₂; simp [piOpAt, genPiOpAt]
    -- Wire connector sum
    have hnd_center : ∀ (v : Fin N) (δ : Fin M), eSite (.inl v) ≠ eSite (.inr (δ, 1)) ∧
        eSite (.inl v) ≠ eSite (.inr (δ, 2)) := fun v δ =>
      ⟨fun h => (by cases eSite.injective h), fun h => (by cases eSite.injective h)⟩
    have hnd_tipC : ∀ (δ₀ δ : Fin M), eSite (.inr (δ₀, 0)) ≠ eSite (.inr (δ, 1)) ∧
        eSite (.inr (δ₀, 0)) ≠ eSite (.inr (δ, 2)) := fun δ₀ δ =>
      ⟨fun h => by have := (Prod.mk.inj (Sum.inr.inj (eSite.injective h))).2; exact absurd this (by decide),
       fun h => by have := (Prod.mk.inj (Sum.inr.inj (eSite.injective h))).2; exact absurd this (by decide)⟩
    have hnd_tipD : ∀ (δ₀ δ : Fin M), eSite (.inr (δ₀, 3)) ≠ eSite (.inr (δ, 1)) ∧
        eSite (.inr (δ₀, 3)) ≠ eSite (.inr (δ, 2)) := fun δ₀ δ =>
      ⟨fun h => by have := (Prod.mk.inj (Sum.inr.inj (eSite.injective h))).2; exact absurd this (by decide),
       fun h => by have := (Prod.mk.inj (Sum.inr.inj (eSite.injective h))).2; exact absurd this (by decide)⟩
    have hact_eq_port : ∀ (k : Fin n) (hnd : ∀ δ : Fin M, k ≠ eSite (.inr (δ, 1)) ∧ k ≠ eSite (.inr (δ, 2))) (α : Fin 3),
        actSiteSpinOp eSite k α = portSpinOp (portOfSite eSite k) α := fun k hnd α => by
      unfold actSiteSpinOp portOfSite
      cases hs : eSite.symm k with
      | inl v =>
        unfold actCenterSpinOp portSpinOp
        congr 1; ext x y; simp [piOpAt, genPiOpAt]
      | inr q =>
        rcases q with ⟨δ, s⟩
        have hk : k = eSite (.inr (δ, s)) := by rw [← hs, eSite.apply_symm_apply]
        have hs1 : s ≠ 1 := fun h => (hnd δ).1 (hk.trans (by rw [h]))
        have hs2 : s ≠ 2 := fun h => (hnd δ).2 (hk.trans (by rw [h]))
        fin_cases s
        · change actCellOp N M δ (leftTipOp α) = portSpinOp (.cellLeft δ) α
          unfold actCellOp portSpinOp; congr 1; ext x y
          simp only [piOpAt, genPiOpAt, Matrix.of_apply]
          dsimp only [M, segs]
          by_cases h : ∀ j : Fin (segsTotalDiamonds (subsetSegs lenEdges (List.range N) (List.range lenEdges.length))), j ≠ δ → x j = y j
          · rw [ite_eq_left h, ite_eq_left h]
          · rw [ite_eq_right h, ite_eq_right h]
        · exact (hs1 rfl).elim
        · exact (hs2 rfl).elim
        · change actCellOp N M δ (rightTipOp α) = portSpinOp (.cellRight δ) α
          unfold actCellOp portSpinOp; congr 1; ext x y
          simp only [piOpAt, genPiOpAt, Matrix.of_apply]
          dsimp only [M, segs]
          by_cases h : ∀ j : Fin (segsTotalDiamonds (subsetSegs lenEdges (List.range N) (List.range lenEdges.length))), j ≠ δ → x j = y j
          · rw [ite_eq_left h, ite_eq_left h]
          · rw [ite_eq_right h, ite_eq_right h]
    have hwire_conn : ∀ w : Fin dwNet.numWires,
        let hk : w.val < lenEdges.length := hw_len ▸ w.isLt
        let e := lenEdges[w.val]'hk
        let hv_e := hvalid e (List.getElem_mem hk)
        (cellNetIso eSite)ᴴ * dwNet.wireConnHam w * cellNetIso eSite =
        ((segPortBonds N M (edgeDiamOffset lenEdges w.val) (.full e.1 e.2.1 e.2.2)
          ⟨hv_e.1, hv_e.2.1, hv_e.2.2.1, by omega⟩
          (by have := edgeDiamOffset_add_le_of_lt lenEdges hk hk
              have hlen_M : edgeDiamOffset lenEdges lenEdges.length = M := (edgeDiamOffset_length lenEdges).trans hM_eq.symm
              dsimp only [e]; simp only [WireSeg.len]; omega)).map fun b => netBondOp b.1 b.2).sum := by
      intro w hk e hv_e
      have hm_eq : dwNet.len w = e.2.2 := hwire_len w
      have hm_ge2 : 2 ≤ e.2.2 := hv_e.2.2.2
      unfold DWNetwork.wireConnHam
      rw [Matrix.mul_sum, Matrix.sum_mul]
      have hlen_split : dwNet.len w + 1 = 0 + 1 + ((e.2.2 - 1) + 1) := by omega
      have hsplit_all :
          (∑ j : Fin (dwNet.len w + 1),
            (cellNetIso eSite)ᴴ * spinDot n (dwNet.connLeft w j) (dwNet.connRight w j) * cellNetIso eSite) =
          (cellNetIso eSite)ᴴ * spinDot n (dwNet.leftEnd w) (dwNet.tipC w ⟨0, by omega⟩) * cellNetIso eSite +
          (∑ k : Fin (e.2.2 - 1),
            (cellNetIso eSite)ᴴ * spinDot n (dwNet.tipD w ⟨k.val, by omega⟩) (dwNet.tipC w ⟨k.val + 1, by omega⟩) * cellNetIso eSite) +
          (cellNetIso eSite)ᴴ * spinDot n (dwNet.tipD w ⟨e.2.2 - 1, by omega⟩) (dwNet.rightEnd w) * cellNetIso eSite := by
        let g : Fin (dwNet.len w + 1) → Matrix (ActIdx N M) (ActIdx N M) ℂ := fun j =>
          (cellNetIso eSite)ᴴ * spinDot n (dwNet.connLeft w j) (dwNet.connRight w j) * cellNetIso eSite
        change ∑ j : Fin (dwNet.len w + 1), g j = _
        have h1 : dwNet.len w + 1 = 1 + (e.2.2 - 1) + 1 := by omega
        rw [Fintype.sum_equiv (finCongr h1) g (g ∘ (finCongr h1).symm) (fun _ => by simp),
          fin_sum_split_local (1 + (e.2.2 - 1)) 1, fin_sum_split_local 1 (e.2.2 - 1),
          fin_sum_one_local, fin_sum_one_local]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
        · dsimp [g, finCongr, DWNetwork.connLeft, DWNetwork.connRight]
          have hlt0 : 0 < dwNet.len w := by omega
          rw [dite_eq_left hlt0]
        · refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [g, finCongr, DWNetwork.connLeft, DWNetwork.connRight]
          have hne0 : 1 + k.val ≠ 0 := by omega
          have hlt : 1 + k.val < dwNet.len w := by omega
          rw [dite_eq_right hne0, dite_eq_left hlt]
          congr 2; congr 1
          · congr 1; exact Fin.ext (by dsimp; omega)
          · congr 1; exact Fin.ext (by dsimp; omega)
        · dsimp [g, finCongr, DWNetwork.connLeft, DWNetwork.connRight]
          have hne0 : 1 + (e.2.2 - 1) ≠ 0 := by omega
          have hnot : ¬ (1 + (e.2.2 - 1) < dwNet.len w) := by omega
          rw [dite_eq_right hne0, dite_eq_right hnot]
          congr 2; congr 1; congr 1; exact Fin.ext (by dsimp; omega)
      rw [hsplit_all]
      simp only [segPortBonds, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.map_map, Function.comp_def, list_finRange_map_sum_local]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · rw [hleft w, hdC w ⟨0, by omega⟩, cellNetIso_conj_connBond eSite (hnd_center _) (hnd_tipC _)]
        unfold netBondOp
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [hact_eq_port _ (hnd_center _) α, hact_eq_port _ (hnd_tipC _) α]
        simp only [portOfSite, Equiv.symm_apply_apply, show ((0 : Fin 4) : ℕ) = 0 from rfl, ↓reduceIte]
        rfl
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [hdD w ⟨k.val, by omega⟩, hdC w ⟨k.val + 1, by omega⟩,
          cellNetIso_conj_connBond eSite (hnd_tipD _) (hnd_tipC _)]
        unfold netBondOp
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [hact_eq_port _ (hnd_tipD _) α, hact_eq_port _ (hnd_tipC _) α]
        simp only [portOfSite, Equiv.symm_apply_apply,
          show ((0 : Fin 4) : ℕ) = 0 from rfl, show ((3 : Fin 4) : ℕ) ≠ 0 from by decide, ↓reduceIte]
        rfl
      · rw [hdD w ⟨e.2.2 - 1, by omega⟩, hright w, cellNetIso_conj_connBond eSite (hnd_tipD _) (hnd_center _)]
        unfold netBondOp
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [hact_eq_port _ (hnd_tipD _) α, hact_eq_port _ (hnd_center _) α]
        simp only [portOfSite, Equiv.symm_apply_apply,
          show ((3 : Fin 4) : ℕ) ≠ 0 from by decide, ↓reduceIte]
        rfl
    -- Assemble RHS bond sum from `hoff_eq`
    have hconn_sum :
        (∑ w : Fin dwNet.numWires, (cellNetIso eSite)ᴴ * dwNet.wireConnHam w * cellNetIso eSite) =
        (((segOffset segs).attach.flatMap fun ⟨sd, hsd⟩ =>
          have hb := segOffset_go_bounds_local 0 segs sd hsd
          segPortBonds N M sd.2 sd.1 (hval sd.1 hb.1) (by omega)).map
          fun b => netBondOp b.1 b.2).sum := by
      have hrhs :
          (((segOffset segs).attach.flatMap fun ⟨sd, hsd⟩ =>
            have hb := segOffset_go_bounds_local 0 segs sd hsd
            segPortBonds N M sd.2 sd.1 (hval sd.1 hb.1) (by omega)).map
            fun b => netBondOp b.1 b.2).sum =
          ∑ k : Fin lenEdges.length,
            let e := lenEdges[k.val]'k.isLt
            let hv_e := hvalid e (List.getElem_mem k.isLt)
            ((segPortBonds N M (edgeDiamOffset lenEdges k.val) (.full e.1 e.2.1 e.2.2)
              ⟨hv_e.1, hv_e.2.1, hv_e.2.2.1, by omega⟩
              (by have := edgeDiamOffset_add_le_of_lt lenEdges k.isLt k.isLt
                  have hlen_M : edgeDiamOffset lenEdges lenEdges.length = M := (edgeDiamOffset_length lenEdges).trans hM_eq.symm
                  dsimp only [e]; simp only [WireSeg.len]; omega)).map fun b => netBondOp b.1 b.2).sum := by
        let f : WireSeg × ℕ → List (NetPort (Fin N) (Fin M) × NetPort (Fin N) (Fin M)) :=
          fun sd => if h : ValidSegs N [sd.1] ∧ sd.2 + sd.1.len ≤ M then
            segPortBonds N M sd.2 sd.1 (h.1 sd.1 List.mem_cons_self) h.2 else []
        have h_un : ((segOffset segs).attach.flatMap fun ⟨sd, hsd⟩ =>
              have hb := segOffset_go_bounds_local 0 segs sd hsd
              segPortBonds N M sd.2 sd.1 (hval sd.1 hb.1) (by omega)) =
            (segOffset segs).flatMap f := by
          have ha : ∀ (l : List (WireSeg × ℕ)) (P : ∀ sd ∈ l, ValidSegs N [sd.1] ∧ sd.2 + sd.1.len ≤ M),
              (l.attach.flatMap fun ⟨sd, hsd⟩ =>
                segPortBonds N M sd.2 sd.1 ((P sd hsd).1 sd.1 List.mem_cons_self) (P sd hsd).2) =
              l.flatMap f := by
            intro l P; induction l with
            | nil => rfl
            | cons sd tl ih =>
              simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
              congr 1
              · dsimp only [f]; rw [dite_eq_left (P sd List.mem_cons_self)]
              · exact ih fun x hx => P x (List.mem_cons_of_mem _ hx)
          exact ha (segOffset segs) fun sd hsd =>
            let hb := segOffset_go_bounds_local 0 segs sd hsd
            ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact hval sd.1 hb.1, by omega⟩
        rw [h_un, hoff_eq, List.flatMap_assoc, List.map_flatMap, list_flatMap_sum_local]
        have hrange : List.range lenEdges.length = (List.finRange lenEdges.length).map Fin.val := by
          apply List.ext_getElem (by simp); intro i hi _; simp
        let termFn : ℕ → Matrix (ActIdx N M) (ActIdx N M) ℂ := fun k =>
          (((segOffset.go (edgeDiamOffset lenEdges k)
              (subsetEdgeSegs lenEdges (List.range N) (List.range lenEdges.length) k)).flatMap f).map
            fun b => netBondOp b.1 b.2).sum
        change ((List.range lenEdges.length).map termFn).sum = _
        have hstep : ((List.range lenEdges.length).map termFn).sum =
            (((List.finRange lenEdges.length).map Fin.val).map termFn).sum :=
          congrArg (fun l => (l.map termFn).sum) hrange
        rw [hstep, List.map_map, list_finRange_map_sum_local]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcont : (List.range lenEdges.length).contains k.val = true := by
          simp [List.mem_range, k.isLt]
        dsimp only [termFn, Function.comp_apply]
        rw [hedge_eq k.val k.isLt, ite_eq_left hcont]
        simp only [segOffset.go, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hv_e := hvalid (lenEdges[k.val]'k.isLt) (List.getElem_mem k.isLt)
        have hcond : ValidSegs N [.full (lenEdges[k.val]'k.isLt).1 (lenEdges[k.val]'k.isLt).2.1 (lenEdges[k.val]'k.isLt).2.2] ∧
            edgeDiamOffset lenEdges k.val + (WireSeg.full (lenEdges[k.val]'k.isLt).1 (lenEdges[k.val]'k.isLt).2.1 (lenEdges[k.val]'k.isLt).2.2).len ≤ M :=
          ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact ⟨hv_e.1, hv_e.2.1, hv_e.2.2.1, by omega⟩,
           by have := edgeDiamOffset_add_le_of_lt lenEdges k.isLt k.isLt
              have hlen_M : edgeDiamOffset lenEdges lenEdges.length = M := (edgeDiamOffset_length lenEdges).trans hM_eq.symm
              simp only [WireSeg.len]; omega⟩
        dsimp only [f]
        rw [dite_eq_left hcond]
      rw [hrhs]
      refine Fintype.sum_equiv (finCongr hw_len) _ _ fun w => ?_
      simpa only [finCongr_apply, Fin.val_cast] using hwire_conn w
    dsimp only [H_comp]
    rw [hdiag_sum, hconn_sum, hcomp_eq]
    unfold cellNetHamOf
    rw [add_assoc]
  -- Step 3: Apply `DWNetwork.groundEnergy_eq_active` + `hermGroundEnergy_conj_unitary`!
  set d_act := Fintype.card (ActIdx N M)
  have hd_pos : 0 < d_act := Fintype.card_pos
  let eqF : ActIdx N M ≃ Fin d_act := Fintype.equivFin _
  let V : Matrix (Fin (2 ^ n)) (Fin d_act) ℂ := Matrix.of fun x j => cellNetIso eSite x (eqF.symm j)
  have hV_iso : Vᴴ * V = 1 := by
    ext j₁ j₂
    have h1 := congrFun (congrFun (cellNetIso_isometry eSite) (eqF.symm j₁)) (eqF.symm j₂)
    simpa [V, Matrix.mul_apply, Matrix.one_apply, conjTranspose_apply, eqF.symm.injective.eq_iff] using h1
  have hV_range : ∀ w, dwNet.IsAllActive w ↔ ∃ u : Fin d_act → ℂ, V *ᵥ u = w := fun w => by
    have hact_iff : dwNet.IsAllActive w ↔ ∀ δ : Fin M,
        swapOp n (eSite (.inr (δ, 1))) (eSite (.inr (δ, 2))) *ᵥ w = w := by
      unfold DWNetwork.IsAllActive
      constructor
      · intro h δ
        have hδ := h (eD.symm δ)
        have hA := hdA (eD.symm δ).1 (eD.symm δ).2
        have hB := hdB (eD.symm δ).1 (eD.symm δ).2
        have hvalD : (⟨edgeDiamOffset lenEdges (eD.symm δ).1.val + (eD.symm δ).2.val, hM_ge (eD.symm δ).1 (eD.symm δ).2⟩ : Fin M) = δ :=
          eD.apply_symm_apply δ
        rw [hA, hB, hvalD] at hδ; exact hδ
      · intro h δ
        rw [hdA δ.1 δ.2, hdB δ.1 δ.2]
        exact h (eD δ)
    rw [hact_iff, cellNetIso_range eSite w]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨fun j => u (eqF.symm j), ?_⟩
      ext x; simp only [Matrix.mulVec, dotProduct, V, Matrix.of_apply]
      exact Fintype.sum_equiv eqF.symm (fun i => cellNetIso eSite x (eqF.symm i) * u (eqF.symm i))
        (fun a => cellNetIso eSite x a * u a) fun _ => rfl
    · rintro ⟨u, rfl⟩
      refine ⟨fun a => u (eqF a), ?_⟩
      ext x; simp only [Matrix.mulVec, dotProduct, V, Matrix.of_apply]
      exact Fintype.sum_equiv eqF (fun a => cellNetIso eSite x a * u (eqF a))
        (fun i => cellNetIso eSite x (eqF.symm i) * u i) fun a => by simp
  rw [dwNet.groundEnergy_eq_active hd_pos V hV_iso hV_range]
  set H_fin : Matrix (Fin d_act) (Fin d_act) ℂ := Vᴴ * dwNet.ham * V
  have hFin_herm : H_fin.IsHermitian := by
    unfold H_fin Matrix.IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      dwNet.ham_isHermitian.eq, ← Matrix.mul_assoc]
  rw [groundEnergy_eq_hermGroundEnergy hd_pos hFin_herm]
  let W := bitsPermMat N (Fin M)
  let P_eq := permEquivMat eqF
  have hW1 : W * Wᴴ = 1 := permEquivMat_mul_conjTranspose _
  have hW2 : Wᴴ * W = 1 := permEquivMat_conjTranspose_mul _
  have hP1 : P_eq * P_eqᴴ = 1 := permEquivMat_mul_conjTranspose _
  have hP2 : P_eqᴴ * P_eq = 1 := permEquivMat_conjTranspose_mul _
  let U_fin := P_eq * Wᴴ
  have hUf1 : U_fin * U_finᴴ = 1 := by
    dsimp only [U_fin]
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Wᴴ W, hW2, Matrix.one_mul, hP1]
  have hUf2 : U_finᴴ * U_fin = 1 := by
    dsimp only [U_fin]
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc P_eqᴴ P_eq, hP2, Matrix.one_mul, hW1]
  set H_shift : Matrix (Fin (2 ^ N) × (Fin M → CellIdx)) (Fin (2 ^ N) × (Fin M → CellIdx)) ℂ :=
    (((M : ℝ) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ N) × (Fin M → CellIdx)) _ ℂ) + segsActHam N segs hval
  have hShift_herm : H_shift.IsHermitian := by
    have h1 : ((((M : ℝ) / 4 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ N) × (Fin M → CellIdx)) _ ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one]; simp
    exact h1.add (segsActHam_isHermitian N segs hval)
  have hU_conj : U_fin * H_shift * U_finᴴ = H_fin := by
    have hP_conj : P_eq * ((cellNetIso eSite)ᴴ * dwNet.ham * cellNetIso eSite) * P_eqᴴ = H_fin := by
      ext j₁ j₂
      rw [permEquivMat_conj_apply]
      simp [H_fin, V, Matrix.mul_apply, conjTranspose_apply]
    rw [← hP_conj, hconj_ham]
    dsimp only [U_fin, H_shift, segsActHam]
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc P_eq * Wᴴ * ((((M : ℝ) / 4 : ℝ) : ℂ) • 1 + W * H_comp * Wᴴ) * (W * P_eqᴴ)
        = P_eq * (Wᴴ * ((((M : ℝ) / 4 : ℝ) : ℂ) • 1 + W * H_comp * Wᴴ) * W) * P_eqᴴ := by
            simp only [Matrix.mul_assoc]
      _ = P_eq * ((((M : ℝ) / 4 : ℝ) : ℂ) • 1 + H_comp) * P_eqᴴ := by
            congr 2
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW2]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Wᴴ W, hW2, Matrix.one_mul, Matrix.mul_one]
  rw [hermGroundEnergy_conj_unitary hShift_herm hFin_herm U_fin hUf1 hUf2 hU_conj]
  have hshift_E : hermGroundEnergy hShift_herm = (M : ℝ) / 4 + hermGroundEnergy (segsActHam_isHermitian N segs hval) := by
    have hray_s : ∀ v : Fin (2 ^ N) × (Fin M → CellIdx) → ℂ,
        rayleighG H_shift v = ((M : ℝ) / 4) * normSqG v + rayleighG (segsActHam N segs hval) v := fun v => by
      dsimp only [H_shift]
      rw [rayleighG_add]
      congr 1
      unfold rayleighG
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, normSqG_eq_dotProduct_re]
    apply le_antisymm
    · obtain ⟨v, hv, _, hray⟩ := exists_ground_unit_vec (segsActHam_isHermitian N segs hval)
      calc hermGroundEnergy hShift_herm
          ≤ rayleighG H_shift v := hermGroundEnergy_le_rayleighG hShift_herm hv
        _ = (M : ℝ) / 4 + hermGroundEnergy (segsActHam_isHermitian N segs hval) := by
            rw [hray_s v, hv, mul_one, hray]
    · refine le_hermGroundEnergy_of_forall_rayleighG hShift_herm fun v hv => ?_
      rw [hray_s v, hv, mul_one]
      linarith [hermGroundEnergy_le_rayleighG (segsActHam_isHermitian N segs hval) hv]
  exact hshift_E

end SubsetGraphBridge

end

end QMC.DiamondWires.WireTrotter
