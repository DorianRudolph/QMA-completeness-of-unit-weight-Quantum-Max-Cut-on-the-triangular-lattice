import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic
import QMC.QMA.Sec8MatRAM
import QMC.DiamondWires.SpinCell
import QMC.DiamondWires.MatrixAnalysis
import QMC.DiamondWires.ActiveSector

/-!
# Diamond-Wire Component Spectral Evaluator & Verified `PolyRAM` Subroutine (`DWCompEval.lean`)

Provides the exact mathematical and `PolyRAM` computational bridge for evaluating:
1. Low-energy mean `z̄_C = (1 / 2^p) Tr(Π_low H_C)` of ANY finite diamond-wire component `C`
   (isolated stars, connected subsets `T ⊆ S` with `|S| ≤ k_cut`, and isolated pairs), and
2. Pair coupling `J_m = E_t - E_s` (for `F_f`, `J`, and `W`) directly from `(E_0, z̄)` using
   the known sign `(-1)^m`.

Reuses the verified `PolyRAM` engine from `QMC.QMA.SpectralApprox` and `QMC.QMA.Sec8MatRAM`
(`progMatZero`, `progAddHeisBond`, `progBisectGroundEnergy`, `progApproxSpectralProj`,
`progMatFrobInner`) with ZERO new numerical algorithms to verify!

## Active-Sector Penalty Trick
For any component with `M` diamond cells, adding `+100` per inactive diagonal singlet
`P_pen = 100 • ∑_δ ((1/4) • 1 - s_{A_δ} · s_{B_δ})` commutes with every diagonal swap,
vanishes identically on the all-active triplet sector, and shifts EVERY inactive-sector
eigenvalue strictly above `E_0(active) + 99.5` (for arbitrary wire/half-wire lengths,
including cut free ends!). Multiplying by `4` gives:
`4 • (H_C + P_pen) = (∑ non-diag bonds (+1) • heisBond) + (∑ diag bonds (-99) • heisBond) + 100 M • 1`,
which is built directly in `PolyRAM` by `progAddHeisBond`!
-/

namespace QMC.DiamondWires.DWCompEval

open Matrix BigOperators Finset
open QMC.Spin QMC.Reduction QMC.Preconditions.BDL QMC.QMA.PolyRAM QMC.QMA.SpectralApprox QMC.QMA.Sec8MatRAM
open QMC.DiamondWires QMC.DiamondWires.ActiveSector

/-! ## Section 1: Exact Bridge Between `intMatAddHeisBond` and `4 • spinDot` -/

section BondMatrixBridge

/-- Pure fixed-point `IntMat (2 ^ n)` built from a list of integer-weighted Heisenberg bonds
    `(u, v, c)` scaled by `2^L`: represents `∑_e (4 * c_e) • spinDot n u_e v_e`. -/
def intMatOfBonds (L n : ℕ) (bonds : List (ℕ × ℕ × ℤ)) : IntMat (2 ^ n) :=
  bonds.foldl (fun A e => intMatAddHeisBond n e.1 e.2.1 (e.2.2 * (2 : ℤ) ^ L) A) (intMatZero (2 ^ n))

/-- Exact complex matrix of a single `heisBondEntry` matches `4 • spinDot n u v = heisenberg n u v`. -/
lemma heisBondEntry_eq_four_spinDot {n : ℕ} {u v : Fin n} (huv : u ≠ v) (i j : Fin (2 ^ n)) :
    ((heisBondEntry u.val v.val i.val j.val : ℤ) : ℂ) = (4 : ℂ) * spinDot n u v i j := by
  have h4 : (4 : ℂ) * spinDot n u v i j = heisenberg n u v i j := by
    have h := congrFun (congrFun (four_smul_spinDot n u v) i) j
    simpa [Matrix.smul_apply, smul_eq_mul] using h
  rw [h4, heisenberg_eq_two_swap_sub_one n huv]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, swapOp, Matrix.of_apply,
    Matrix.one_apply, heisBondEntry]
  have hbit_eq : i.val.testBit u.val = i.val.testBit v.val ↔ bitSwap n u v i = i := by
    constructor
    · intro h
      apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
      rw [bitSwap_testBit]
      by_cases hku : k = u.val
      · rw [ite_eq_left hku, ← h, hku]
      · rw [ite_eq_right hku]
        by_cases hkv : k = v.val
        · rw [ite_eq_left hkv, h, hkv]
        · rw [ite_eq_right hkv]
    · intro h
      have h1 := congrArg (fun x : Fin (2 ^ n) => x.val.testBit u.val) h
      rw [bitSwap_testBit, ite_eq_left rfl] at h1
      exact h1.symm
  have hxor_eq : i.val.testBit u.val ≠ i.val.testBit v.val →
      (bitSwap n u v i).val = (i.val ^^^ 2 ^ u.val) ^^^ 2 ^ v.val := by
    intro hne
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [bitSwap_testBit, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases hku : k = u.val
    · have hkv : k ≠ v.val := fun h => huv (Fin.ext (hku.symm.trans h))
      rw [ite_eq_left hku, decide_eq_true hku.symm, decide_eq_false hkv.symm]
      cases hu : i.val.testBit u.val <;> cases hv : i.val.testBit v.val <;> simp_all
    · rw [ite_eq_right hku, decide_eq_false (Ne.symm hku)]
      by_cases hkv : k = v.val
      · rw [ite_eq_left hkv, decide_eq_true hkv.symm]
        cases hu : i.val.testBit u.val <;> cases hv : i.val.testBit v.val <;> simp_all
      · rw [ite_eq_right hkv, decide_eq_false (Ne.symm hkv)]
        simp
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl]
    by_cases htb : i.val.testBit u.val = i.val.testBit v.val
    · rw [ite_eq_left htb, ite_eq_left (hbit_eq.mp htb).symm]; norm_num
    · have hne : i ≠ bitSwap n u v i := fun h => htb (hbit_eq.mpr h.symm)
      rw [ite_eq_right htb, ite_eq_right hne]; norm_num
  · have hij_v : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rw [ite_eq_right hij_v, ite_eq_right hij, sub_zero]
    by_cases htb : i.val.testBit u.val = i.val.testBit v.val
    · have hne1 : ¬ (i.val.testBit u.val ≠ i.val.testBit v.val ∧ j.val = (i.val ^^^ 2 ^ u.val) ^^^ 2 ^ v.val) :=
        fun h => h.1 htb
      have hne2 : i ≠ bitSwap n u v j := by
        intro h
        have hsw := congrArg (bitSwap n u v) h
        rw [bitSwap_bitSwap] at hsw
        rw [hbit_eq.mp htb] at hsw
        exact hij hsw
      rw [ite_eq_right hne1, ite_eq_right hne2]; norm_num
    · have hxor := hxor_eq htb
      by_cases hjeq : j.val = (i.val ^^^ 2 ^ u.val) ^^^ 2 ^ v.val
      · have hsw_j : i = bitSwap n u v j := by
          have hj_bs : j = bitSwap n u v i := Fin.ext (hjeq.trans hxor.symm)
          rw [hj_bs, bitSwap_bitSwap]
        rw [ite_eq_left ⟨htb, hjeq⟩, ite_eq_left hsw_j]; norm_num
      · have hne1 : ¬ (i.val.testBit u.val ≠ i.val.testBit v.val ∧ j.val = (i.val ^^^ 2 ^ u.val) ^^^ 2 ^ v.val) :=
          fun h => hjeq h.2
        have hne2 : i ≠ bitSwap n u v j := by
          intro h
          have hj_bs : j = bitSwap n u v i := by
            have := congrArg (bitSwap n u v) h
            rw [bitSwap_bitSwap] at this; exact this.symm
          exact hjeq (by rw [hj_bs, hxor])
        rw [ite_eq_right hne1, ite_eq_right hne2]; norm_num

lemma toComplexMat_intMatAddHeisBond {L n : ℕ} {u v : Fin n} (huv : u ≠ v) (c : ℤ)
    (A : IntMat (2 ^ n)) :
    toComplexMat L (intMatAddHeisBond n u.val v.val (c * (2 : ℤ) ^ L) A) =
      toComplexMat L A + ((4 * (c : ℝ) : ℝ) : ℂ) • spinDot n u v := by
  ext i j
  simp only [toComplexMat, intMatAddHeisBond, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  have h2L : ((2 : ℝ) ^ L) ≠ 0 := by positivity
  have h2L_c : (((2 : ℝ) ^ L : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2L
  have hstep : (((A i j + c * (2 : ℤ) ^ L * heisBondEntry u.val v.val i.val j.val : ℤ) : ℝ) /
      (2 : ℝ) ^ L : ℝ) =
      ((A i j : ℝ) / (2 : ℝ) ^ L) + (c : ℝ) * (heisBondEntry u.val v.val i.val j.val : ℝ) := by
    push_cast; field_simp [h2L]
  rw [hstep, Complex.ofReal_add, Complex.ofReal_mul]
  congr 1
  have hcast : ((heisBondEntry u.val v.val i.val j.val : ℝ) : ℂ) =
      ((heisBondEntry u.val v.val i.val j.val : ℤ) : ℂ) := by norm_cast
  rw [hcast, heisBondEntry_eq_four_spinDot huv i j]
  push_cast; ring

/-- Complex Hamiltonian represented by a syntactic bond list `bonds`. -/
noncomputable def bondListHam (n : ℕ) (bonds : List (ℕ × ℕ × ℤ)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (bonds.map fun e =>
    if hu : e.1 < n then
      if hv : e.2.1 < n then ((4 * (e.2.2 : ℝ) : ℝ) : ℂ) • spinDot n ⟨e.1, hu⟩ ⟨e.2.1, hv⟩
      else 0
    else 0).sum

/-- Well-formedness of a bond list on `n` qubits: valid distinct endpoints. -/
def ValidBonds (n : ℕ) (bonds : List (ℕ × ℕ × ℤ)) : Prop :=
  ∀ e ∈ bonds, e.1 < n ∧ e.2.1 < n ∧ e.1 ≠ e.2.1

/-- Total absolute integer bond weight `∑_e |c_e|`. -/
def bondsAbsWeight (bonds : List (ℕ × ℕ × ℤ)) : ℕ :=
  (bonds.map fun e => e.2.2.natAbs).sum

lemma toComplexMat_intMatOfBonds {L n : ℕ} (bonds : List (ℕ × ℕ × ℤ))
    (hval : ValidBonds n bonds) :
    toComplexMat L (intMatOfBonds L n bonds) = bondListHam n bonds := by
  have hgen : ∀ (A : IntMat (2 ^ n)) (bs : List (ℕ × ℕ × ℤ)), ValidBonds n bs →
      toComplexMat L (bs.foldl (fun M e => intMatAddHeisBond n e.1 e.2.1 (e.2.2 * (2 : ℤ) ^ L) M) A) =
        toComplexMat L A + bondListHam n bs := by
    intro A bs
    induction bs generalizing A with
    | nil => intro _; simp [bondListHam]
    | cons e rest ih =>
      intro hv
      have he := hv e List.mem_cons_self
      have hrest : ValidBonds n rest := fun e' he' => hv e' (List.mem_cons_of_mem _ he')
      simp only [List.foldl_cons, bondListHam, List.map_cons, List.sum_cons]
      rw [ih _ hrest]
      have hstep := toComplexMat_intMatAddHeisBond (L := L)
        (u := ⟨e.1, he.1⟩) (v := ⟨e.2.1, he.2.1⟩) (fun h => he.2.2 (congrArg Fin.val h)) e.2.2 A
      rw [hstep, dite_eq_left he.1, dite_eq_left he.2.1, add_assoc]
      rfl
  unfold intMatOfBonds
  rw [hgen _ bonds hval, toComplexMat_zero, zero_add]

lemma heisBondEntry_symm (u v i j : ℕ) :
    heisBondEntry u v j i = heisBondEntry u v i j := by
  unfold heisBondEntry
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    rw [ite_eq_right hji, ite_eq_right hij]
    by_cases h1 : i.testBit u ≠ i.testBit v ∧ j = (i ^^^ 2 ^ u) ^^^ 2 ^ v
    · have h2 : j.testBit u ≠ j.testBit v ∧ i = (j ^^^ 2 ^ u) ^^^ 2 ^ v := by
        have hinv : (j ^^^ 2 ^ u) ^^^ 2 ^ v = i := by
          rw [h1.2]
          refine Nat.eq_of_testBit_eq fun k => ?_
          simp only [Nat.testBit_xor]
          cases i.testBit k <;> cases (2 ^ u).testBit k <;> cases (2 ^ v).testBit k <;> decide
        have htb : j.testBit u ≠ j.testBit v := by
          rw [h1.2]
          by_cases huv : u = v
          · subst huv; exact absurd rfl h1.1
          · simp only [Nat.testBit_xor, Nat.testBit_two_pow, decide_true,
              decide_eq_false huv, decide_eq_false (Ne.symm huv)]
            cases hu : i.testBit u <;> cases hv : i.testBit v <;> simp_all
        exact ⟨htb, hinv.symm⟩
      rw [ite_eq_left h2, ite_eq_left h1]
    · rw [ite_eq_right h1]
      have h2 : ¬ (j.testBit u ≠ j.testBit v ∧ i = (j ^^^ 2 ^ u) ^^^ 2 ^ v) := by
        intro hc; apply h1
        have hinv : (i ^^^ 2 ^ u) ^^^ 2 ^ v = j := by
          rw [hc.2]
          refine Nat.eq_of_testBit_eq fun k => ?_
          simp only [Nat.testBit_xor]
          cases j.testBit k <;> cases (2 ^ u).testBit k <;> cases (2 ^ v).testBit k <;> decide
        have htb : i.testBit u ≠ i.testBit v := by
          rw [hc.2]
          by_cases huv : u = v
          · subst huv; exact absurd rfl hc.1
          · simp only [Nat.testBit_xor, Nat.testBit_two_pow, decide_true,
              decide_eq_false huv, decide_eq_false (Ne.symm huv)]
            cases hu : j.testBit u <;> cases hv : j.testBit v <;> simp_all
        exact ⟨htb, hinv.symm⟩
      rw [ite_eq_right h2]

lemma intMatOfBonds_isSymm (L n : ℕ) (bonds : List (ℕ × ℕ × ℤ)) :
    IsSymmIntMat (intMatOfBonds L n bonds) := by
  have hgen : ∀ (A : IntMat (2 ^ n)) (bs : List (ℕ × ℕ × ℤ)), IsSymmIntMat A →
      IsSymmIntMat (bs.foldl (fun M e => intMatAddHeisBond n e.1 e.2.1 (e.2.2 * (2 : ℤ) ^ L) M) A) := by
    intro A bs
    induction bs generalizing A with
    | nil => intro h; exact h
    | cons e rest ih =>
      intro hA
      refine ih _ (fun i j => ?_)
      simp only [intMatAddHeisBond, hA i j, heisBondEntry_symm]
  exact hgen _ bonds (fun _ _ => rfl)

lemma intMatOfBonds_natAbs_le (L n : ℕ) (bonds : List (ℕ × ℕ × ℤ)) (i j : Fin (2 ^ n)) :
    (intMatOfBonds L n bonds i j).natAbs ≤ 2 * bondsAbsWeight bonds * 2 ^ L := by
  have hhb : ∀ u v a b : ℕ, (heisBondEntry u v a b).natAbs ≤ 2 := fun u v a b => by
    unfold heisBondEntry; split_ifs <;> decide
  have hgen : ∀ (A : IntMat (2 ^ n)) (V : ℕ) (bs : List (ℕ × ℕ × ℤ)),
      (∀ r c, (A r c).natAbs ≤ V) →
      ∀ r c, (bs.foldl (fun M e => intMatAddHeisBond n e.1 e.2.1 (e.2.2 * (2 : ℤ) ^ L) M) A r c).natAbs ≤
        V + 2 * bondsAbsWeight bs * 2 ^ L := by
    intro A V bs
    induction bs generalizing A V with
    | nil => intro hA r c; simpa [bondsAbsWeight] using hA r c
    | cons e rest ih =>
      intro hA r c
      simp only [List.foldl_cons, bondsAbsWeight, List.map_cons, List.sum_cons]
      have hstep : ∀ a b, (intMatAddHeisBond n e.1 e.2.1 (e.2.2 * (2 : ℤ) ^ L) A a b).natAbs ≤
          V + 2 * e.2.2.natAbs * 2 ^ L := fun a b => by
        unfold intMatAddHeisBond
        calc (A a b + e.2.2 * (2 : ℤ) ^ L * heisBondEntry e.1 e.2.1 a.val b.val).natAbs
            ≤ (A a b).natAbs + (e.2.2 * (2 : ℤ) ^ L * heisBondEntry e.1 e.2.1 a.val b.val).natAbs :=
              Int.natAbs_add_le _ _
          _ = (A a b).natAbs + e.2.2.natAbs * (2 ^ L) * (heisBondEntry e.1 e.2.1 a.val b.val).natAbs := by
              rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]; rfl
          _ ≤ V + e.2.2.natAbs * (2 ^ L) * 2 :=
              Nat.add_le_add (hA a b) (Nat.mul_le_mul_left _ (hhb _ _ _ _))
          _ = V + 2 * e.2.2.natAbs * 2 ^ L := by ring
      have hrec := ih _ (V + 2 * e.2.2.natAbs * 2 ^ L) hstep r c
      calc _ ≤ V + 2 * e.2.2.natAbs * 2 ^ L + 2 * bondsAbsWeight rest * 2 ^ L := hrec
        _ = V + 2 * (e.2.2.natAbs + bondsAbsWeight rest) * 2 ^ L := by ring
  simpa [intMatOfBonds] using hgen (intMatZero (2 ^ n)) 0 bonds (fun _ _ => by simp [intMatZero]) i j

lemma opNormBound_intMatOfBonds {L n : ℕ} (bonds : List (ℕ × ℕ × ℤ))
    (hval : ValidBonds n bonds) :
    opNormBound (toComplexMat L (intMatOfBonds L n bonds)) (3 * (bondsAbsWeight bonds : ℝ)) := by
  rw [toComplexMat_intMatOfBonds bonds hval]
  induction bonds with
  | nil =>
    simp only [bondListHam, bondsAbsWeight, List.map_nil, List.sum_nil, Nat.cast_zero, mul_zero]
    exact opNormBound_zero
  | cons e rest ih =>
    have he := hval e List.mem_cons_self
    have hrest : ValidBonds n rest := fun e' he' => hval e' (List.mem_cons_of_mem _ he')
    simp only [bondListHam, bondsAbsWeight, List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    rw [dite_eq_left he.1, dite_eq_left he.2.1]
    have hsd : opNormBound (spinDot n ⟨e.1, he.1⟩ ⟨e.2.1, he.2.1⟩) (3 / 4) := by
      have h1 := opNormBound_spinDot n (i := ⟨e.1, he.1⟩) (j := ⟨e.2.1, he.2.1⟩)
        (fun h => he.2.2 (congrArg Fin.val h))
      refine ⟨by norm_num, fun v => ?_⟩
      simpa [vNormSq, normSq] using h1.2 v
    have hterm : opNormBound (((4 * (e.2.2 : ℝ) : ℝ) : ℂ) • spinDot n ⟨e.1, he.1⟩ ⟨e.2.1, he.2.1⟩)
        (3 * (e.2.2.natAbs : ℝ)) := by
      have hsc := opNormBound_smul_real_abs (4 * (e.2.2 : ℝ)) hsd
      have heq : |4 * (e.2.2 : ℝ)| * (3 / 4) = 3 * (e.2.2.natAbs : ℝ) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have hab : |(e.2.2 : ℝ)| = (e.2.2.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hab]; ring
      rwa [heq] at hsc
    exact opNormBound_add hterm (ih hrest)

end BondMatrixBridge

/-! ## Section 2: Active-Sector Penalty Spectrum Theorem (Arbitrary Components & Free Ends) -/

section ActivePenalty

/-- A finite diamond-wire component on `n` qubits with `numDiamonds` disjoint diamond cells
    `(A_δ, B_δ, C_δ, D_δ)` and a list of external/connector bonds `connBonds` disjoint from
    every diagonal pair `{A_δ, B_δ}`, with at most `2` connectors touching each diamond's tips. -/
structure DWComponent (n : ℕ) where
  numDiamonds : ℕ
  dSite : Fin numDiamonds → Fin 4 → Fin n
  dSite_inj : Function.Injective (fun p : Fin numDiamonds × Fin 4 => dSite p.1 p.2)
  connBonds : List (Fin n × Fin n)
  conn_ne : ∀ e ∈ connBonds, e.1 ≠ e.2
  conn_disjoint_diag : ∀ e ∈ connBonds, ∀ δ : Fin numDiamonds,
    e.1 ≠ dSite δ 0 ∧ e.1 ≠ dSite δ 1 ∧ e.2 ≠ dSite δ 0 ∧ e.2 ≠ dSite δ 1
  /-- Each diamond's tips `{C_δ, D_δ}` participate in at most 2 connector bonds total. -/
  tip_deg_le_two : ∀ δ : Fin numDiamonds,
    (connBonds.filter fun e =>
      e.1 = dSite δ 2 ∨ e.1 = dSite δ 3 ∨ e.2 = dSite δ 2 ∨ e.2 = dSite δ 3).length ≤ 2

namespace DWComponent

variable {n : ℕ} (C : DWComponent n)

/-- Physical spin-unit Hamiltonian of component `C`. -/
noncomputable def ham : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (∑ δ : Fin C.numDiamonds,
    (spinDot n (C.dSite δ 0) (C.dSite δ 1) +
     spinDot n (C.dSite δ 0) (C.dSite δ 2) +
     spinDot n (C.dSite δ 1) (C.dSite δ 2) +
     spinDot n (C.dSite δ 0) (C.dSite δ 3) +
     spinDot n (C.dSite δ 1) (C.dSite δ 3))) +
  (C.connBonds.map fun e => spinDot n e.1 e.2).sum

/-- Diagonal-singlet penalty `+100 • ∑_δ P_sing(A_δ, B_δ)` (vanishes on all-active triplet sector). -/
noncomputable def penalty : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ∑ δ : Fin C.numDiamonds,
    ((100 : ℝ) : ℂ) • singletProj n (C.dSite δ 0) (C.dSite δ 1)

/-- Penalized spin-unit Hamiltonian `H_pen = H_phys + 100 • ∑_δ P_sing(A_δ, B_δ)`. -/
noncomputable def penHam : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  C.ham + C.penalty

/-- Syntactic integer-weighted bond list whose `toComplexMat L` equals `4 • penHam - 100 M • 1`! -/
def compBonds : List (ℕ × ℕ × ℤ) :=
  ((List.finRange C.numDiamonds).flatMap fun δ =>
    [((C.dSite δ 0).val, (C.dSite δ 1).val, (-99 : ℤ)),
     ((C.dSite δ 0).val, (C.dSite δ 2).val, (1 : ℤ)),
     ((C.dSite δ 1).val, (C.dSite δ 2).val, (1 : ℤ)),
     ((C.dSite δ 0).val, (C.dSite δ 3).val, (1 : ℤ)),
     ((C.dSite δ 1).val, (C.dSite δ 3).val, (1 : ℤ))]) ++
  (C.connBonds.map fun e => (e.1.val, e.2.val, (1 : ℤ)))

lemma dSite_ne {δ₁ δ₂ : Fin C.numDiamonds} {s₁ s₂ : Fin 4}
    (h : (δ₁, s₁) ≠ (δ₂, s₂)) : C.dSite δ₁ s₁ ≠ C.dSite δ₂ s₂ :=
  fun heq => h (C.dSite_inj heq)

lemma compBonds_valid : ValidBonds n C.compBonds := by
  intro e he
  unfold compBonds at he
  rcases List.mem_append.mp he with h1 | h2
  · rcases List.mem_flatMap.mp h1 with ⟨δ, _, hmem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨(C.dSite δ 0).isLt, (C.dSite δ 1).isLt, fun h => C.dSite_ne (by simp) (Fin.ext h)⟩
    · exact ⟨(C.dSite δ 0).isLt, (C.dSite δ 2).isLt, fun h => C.dSite_ne (by simp) (Fin.ext h)⟩
    · exact ⟨(C.dSite δ 1).isLt, (C.dSite δ 2).isLt, fun h => C.dSite_ne (by simp) (Fin.ext h)⟩
    · exact ⟨(C.dSite δ 0).isLt, (C.dSite δ 3).isLt, fun h => C.dSite_ne (by simp) (Fin.ext h)⟩
    · exact ⟨(C.dSite δ 1).isLt, (C.dSite δ 3).isLt, fun h => C.dSite_ne (by simp) (Fin.ext h)⟩
  · rcases List.mem_map.mp h2 with ⟨e₀, he₀, rfl⟩
    exact ⟨e₀.1.isLt, e₀.2.isLt, fun h => C.conn_ne e₀ he₀ (Fin.ext h)⟩

/-- Exact matrix identity: `toComplexMat L (intMatOfBonds L n C.compBonds) + (100 M) • 1 = 4 • C.penHam`! -/
theorem toComplexMat_compBonds_eq (L : ℕ) :
    toComplexMat L (intMatOfBonds L n C.compBonds) +
      ((100 * (C.numDiamonds : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      (4 : ℂ) • C.penHam := by
  rw [toComplexMat_intMatOfBonds C.compBonds C.compBonds_valid]
  unfold bondListHam compBonds penHam ham penalty
  rw [List.map_append, List.sum_append, smul_add, smul_add]
  have hconn : (List.map (fun e : ℕ × ℕ × ℤ =>
        if hu : e.1 < n then
          if hv : e.2.1 < n then ((4 * (e.2.2 : ℝ) : ℝ) : ℂ) • spinDot n ⟨e.1, hu⟩ ⟨e.2.1, hv⟩
          else 0
        else 0) (C.connBonds.map fun e => (e.1.val, e.2.val, (1 : ℤ)))).sum =
      (4 : ℂ) • (C.connBonds.map fun e => spinDot n e.1 e.2).sum := by
    induction C.connBonds with
    | nil => simp
    | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons, smul_add, dite_eq_left e.1.isLt, dite_eq_left e.2.isLt]
      rw [ih]; congr 1
      have h4 : ((4 * ((1 : ℤ) : ℝ) : ℝ) : ℂ) = (4 : ℂ) := by norm_num
      rw [h4]
  have hdiam : (List.map (fun e : ℕ × ℕ × ℤ =>
        if hu : e.1 < n then
          if hv : e.2.1 < n then ((4 * (e.2.2 : ℝ) : ℝ) : ℂ) • spinDot n ⟨e.1, hu⟩ ⟨e.2.1, hv⟩
          else 0
        else 0) ((List.finRange C.numDiamonds).flatMap fun δ =>
          [((C.dSite δ 0).val, (C.dSite δ 1).val, (-99 : ℤ)),
           ((C.dSite δ 0).val, (C.dSite δ 2).val, (1 : ℤ)),
           ((C.dSite δ 1).val, (C.dSite δ 2).val, (1 : ℤ)),
           ((C.dSite δ 0).val, (C.dSite δ 3).val, (1 : ℤ)),
           ((C.dSite δ 1).val, (C.dSite δ 3).val, (1 : ℤ))])).sum +
      ((100 * (C.numDiamonds : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      (4 : ℂ) • (∑ δ : Fin C.numDiamonds,
        (spinDot n (C.dSite δ 0) (C.dSite δ 1) +
         spinDot n (C.dSite δ 0) (C.dSite δ 2) +
         spinDot n (C.dSite δ 1) (C.dSite δ 2) +
         spinDot n (C.dSite δ 0) (C.dSite δ 3) +
         spinDot n (C.dSite δ 1) (C.dSite δ 3))) +
      (4 : ℂ) • (∑ δ : Fin C.numDiamonds,
        ((100 : ℝ) : ℂ) • singletProj n (C.dSite δ 0) (C.dSite δ 1)) := by
    have hflat_sum : ∀ (l : List (Fin C.numDiamonds))
        (f : Fin C.numDiamonds → List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)),
        (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
      intro l f
      induction l with
      | nil => simp
      | cons a t ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
    rw [List.map_flatMap, hflat_sum]
    have hsum_fin : ∀ f : Fin C.numDiamonds → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        ((List.finRange C.numDiamonds).map f).sum = ∑ δ : Fin C.numDiamonds, f δ := fun f => by
      rw [← Fin.sum_univ_def]
    rw [hsum_fin]
    have h100 : ((100 * (C.numDiamonds : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
        ∑ _δ : Fin C.numDiamonds, (100 : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_natCast]
      ring
    rw [h100, ← Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun δ _ => ?_
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      dite_eq_left (C.dSite δ 0).isLt, dite_eq_left (C.dSite δ 1).isLt,
      dite_eq_left (C.dSite δ 2).isLt, dite_eq_left (C.dSite δ 3).isLt]
    rw [singletProj_eq_quarter_sub_spinDot n (C.dSite_ne (by simp))]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [hconn]
  calc _ = ((List.map _ _).sum + ((100 * (C.numDiamonds : ℝ) : ℝ) : ℂ) • 1) +
            (4 : ℂ) • (C.connBonds.map fun e => spinDot n e.1 e.2).sum := by abel
    _ = _ := by rw [hdiam]; abel

/-- All-active triplet sector predicate on component `C`. -/
def IsAllActive (v : Fin (2 ^ n) → ℂ) : Prop :=
  ∀ δ : Fin C.numDiamonds, swapOp n (C.dSite δ 0) (C.dSite δ 1) *ᵥ v = v

/-- Sector predicate `σ : Fin C.numDiamonds → Bool` (`true` = triplet, `false` = singlet). -/
def IsInSector (σ : Fin C.numDiamonds → Bool) (v : Fin (2 ^ n) → ℂ) : Prop :=
  ∀ δ : Fin C.numDiamonds, swapOp n (C.dSite δ 0) (C.dSite δ 1) *ᵥ v = (if σ δ then (1 : ℂ) else -1) • v

lemma ham_isHermitian : C.ham.IsHermitian := by
  unfold ham
  have h1 : (∑ δ : Fin C.numDiamonds,
      (spinDot n (C.dSite δ 0) (C.dSite δ 1) +
       spinDot n (C.dSite δ 0) (C.dSite δ 2) +
       spinDot n (C.dSite δ 1) (C.dSite δ 2) +
       spinDot n (C.dSite δ 0) (C.dSite δ 3) +
       spinDot n (C.dSite δ 1) (C.dSite δ 3))).IsHermitian := by
    ext r c; simp only [conjTranspose_apply, Matrix.sum_apply, star_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    have h := ((((spinDot_isHermitian n (C.dSite δ 0) (C.dSite δ 1)).add
      (spinDot_isHermitian n (C.dSite δ 0) (C.dSite δ 2))).add
      (spinDot_isHermitian n (C.dSite δ 1) (C.dSite δ 2))).add
      (spinDot_isHermitian n (C.dSite δ 0) (C.dSite δ 3))).add
      (spinDot_isHermitian n (C.dSite δ 1) (C.dSite δ 3))
    exact congrFun (congrFun h.eq r) c
  have h2 : (C.connBonds.map fun e => spinDot n e.1 e.2).sum.IsHermitian := by
    induction C.connBonds with
    | nil => exact Matrix.isHermitian_zero
    | cons e rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (spinDot_isHermitian n e.1 e.2).add ih
  exact h1.add h2

lemma penalty_isHermitian : C.penalty.IsHermitian := by
  unfold penalty
  ext r c; simp only [conjTranspose_apply, Matrix.sum_apply, star_sum]
  refine Finset.sum_congr rfl fun δ _ => ?_
  have h1 : (((100 : ℝ) : ℂ) • singletProj n (C.dSite δ 0) (C.dSite δ 1)).IsHermitian := by
    rw [singletProj_eq_quarter_sub_spinDot n (C.dSite_ne (by simp))]
    have hq : (((4 : ℂ)⁻¹) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) -
        spinDot n (C.dSite δ 0) (C.dSite δ 1)).IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
        (spinDot_isHermitian n _ _).eq]
      simp
    rw [Matrix.IsHermitian, conjTranspose_smul, hq.eq]; simp
  exact congrFun (congrFun h1.eq r) c

lemma penHam_isHermitian : C.penHam.IsHermitian :=
  C.ham_isHermitian.add C.penalty_isHermitian

/-- On any all-active vector `v`, `C.penalty *ᵥ v = 0` and `C.penHam *ᵥ v = C.ham *ᵥ v`! -/
lemma penalty_mulVec_of_allActive {v : Fin (2 ^ n) → ℂ} (hv : C.IsAllActive v) :
    C.penalty *ᵥ v = 0 := by
  unfold penalty
  rw [Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun δ _ => ?_
  rw [Matrix.smul_mulVec, singletProj_eq_quarter_sub_spinDot n (C.dSite_ne (by simp)),
    spinDot_eq_half_swap_sub_quarter n (C.dSite_ne (by simp))]
  have hsimp : ((4 : ℂ)⁻¹ • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) -
      ((2 : ℂ)⁻¹ • swapOp n (C.dSite δ 0) (C.dSite δ 1) - (4 : ℂ)⁻¹ • 1)) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      one_mulVec, hv δ]
    ext s; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
  rw [hsimp, smul_zero]

/-- On any pure sector `σ`, `C.penalty *ᵥ v = (100 * (# inactive in σ)) • v`! -/
lemma penalty_mulVec_of_sector {σ : Fin C.numDiamonds → Bool} {v : Fin (2 ^ n) → ℂ}
    (hv : C.IsInSector σ v) :
    C.penalty *ᵥ v = ((100 * ((Finset.univ.filter fun δ => σ δ = false).card : ℝ) : ℝ) : ℂ) • v := by
  unfold penalty
  rw [Matrix.sum_mulVec]
  have hterm : ∀ δ : Fin C.numDiamonds,
      (((100 : ℝ) : ℂ) • singletProj n (C.dSite δ 0) (C.dSite δ 1)) *ᵥ v =
        (if σ δ = false then ((100 : ℝ) : ℂ) else 0) • v := fun δ => by
    rw [Matrix.smul_mulVec, singletProj_eq_quarter_sub_spinDot n (C.dSite_ne (by simp)),
      spinDot_eq_half_swap_sub_quarter n (C.dSite_ne (by simp)),
      Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      one_mulVec, hv δ]
    cases hσ : σ δ
    · ext s; simp only [↓reduceIte, Bool.false_eq_true, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    · ext s; simp only [Bool.true_eq_false, ↓reduceIte, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  simp_rw [hterm, ← Finset.sum_smul]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  push_cast; ring

/-- **Single-Diamond Activation Drop Bound (Works for ANY Length & Free Ends!)**:
    In any pure sector `σ` with an inactive diamond `δ₀` (`σ δ₀ = false`), replacing `δ₀` by
    `cellSinglet4` activates `δ₀` (preserving every other diamond's sector!) while increasing
    `rayleigh C.ham` by AT MOST `1 * normSq v` (`-1` inside diamond `δ₀`, at most `+2` across
    the at most 2 touching connector bonds).
    Therefore `rayleigh C.penHam` drops STRICTLY by at least `99 * normSq v`!! -/
theorem activate_one_diamond_penHam_drop {σ : Fin C.numDiamonds → Bool}
    (δ₀ : Fin C.numDiamonds) (hδ₀ : σ δ₀ = false)
    {v : Fin (2 ^ n) → ℂ} (hv : 0 < normSq v) (hsec : C.IsInSector σ v) :
    ∃ w : Fin (2 ^ n) → ℂ,
      normSq w = normSq v ∧
      C.IsInSector (Function.update σ δ₀ true) w ∧
      rayleigh C.penHam w + (99 : ℝ) * normSq v ≤ rayleigh C.penHam v := by
  let q : Fin 4 → Fin n := C.dSite δ₀
  have hq : Function.Injective q := fun a b h => (Prod.ext_iff.mp (@C.dSite_inj (δ₀, a) (δ₀, b) h)).2
  let χ : Fin (2 ^ 4) → Fin (2 ^ n) → ℂ := fun x s =>
    cellSinglet4 (extractBits q s) * v (insertBits q (x, clearBits q s))
  -- Exact normSq sum: `∑ x, normSq (χ x) = normSq v`
  have hinner : ∀ r₁ r₂ : RestBits q,
      ∑ x : Fin (2 ^ 4), ∑ y : Fin (2 ^ 4),
        star (χ x (insertBits q (y, r₁))) * χ x (insertBits q (y, r₂)) =
      (1 : ℂ) * ∑ y : Fin (2 ^ 4),
        star (v (insertBits q (y, r₁))) * v (insertBits q (y, r₂)) := by
    intro r₁ r₂
    have hcs1 : ∑ y : Fin (2 ^ 4), star (cellSinglet4 y) * cellSinglet4 y = 1 := by
      have hdot : star cellSinglet4 ⬝ᵥ cellSinglet4 =
          ∑ y : Fin (2 ^ 4), star (cellSinglet4 y) * cellSinglet4 y := rfl
      rw [← hdot]
      apply Complex.ext
      · rw [normSq_eq_dotProduct_re, cellSinglet4_normSq]; simp
      · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.one_im]
        refine Finset.sum_eq_zero fun y _ => ?_
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_im]
    have hterm : ∀ x y : Fin (2 ^ 4),
        star (χ x (insertBits q (y, r₁))) * χ x (insertBits q (y, r₂)) =
        (star (cellSinglet4 y) * cellSinglet4 y) *
          (star (v (insertBits q (x, r₁))) * v (insertBits q (x, r₂))) := fun x y => by
      dsimp only [χ]
      rw [extractBits_insertBits hq, clearBits_insertBits hq,
        extractBits_insertBits hq, clearBits_insertBits hq, star_mul]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, hcs1]
  have hns_sum : ∑ x : Fin (2 ^ 4), normSq (χ x) = normSq v := by
    have hdot : ∑ x : Fin (2 ^ 4), star (χ x) ⬝ᵥ χ x = (1 : ℂ) * (star v ⬝ᵥ v) := by
      simp only [dotProduct, Pi.star_apply]
      have hre : ∀ f : Fin (2 ^ n) → ℂ,
          ∑ s : Fin (2 ^ n), star (f s) * f s =
            ∑ r : RestBits q, ∑ y : Fin (2 ^ 4),
              star (f (insertBits q (y, r))) * f (insertBits q (y, r)) := fun f => by
        rw [← Equiv.sum_comp (bitSplitEquiv q hq).symm]
        simp only [bitSplitEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
      simp_rw [hre]
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => hinner r r
    have hre := congrArg Complex.re hdot
    rw [Complex.re_sum, one_mul, normSq_eq_dotProduct_re] at hre
    simpa only [normSq_eq_dotProduct_re] using hre
  -- Exterior bond preservation (any bond disjoint from `δ₀`):
  have hext : ∀ u w : Fin n, u ≠ w → (∀ s : Fin 4, q s ≠ u) → (∀ s : Fin 4, q s ≠ w) →
      ∑ x : Fin (2 ^ 4), rayleigh (spinDot n u w) (χ x) = rayleigh (spinDot n u w) v := by
    intro u w huw hu hw
    have h := rayleigh_spinDot_eq_of_slice_inner hq u w huw hu hw 1 v χ hinner
    simpa using h
  -- Sector of each `χ x` is `Function.update σ δ₀ true`:
  have hχ_sec : ∀ x : Fin (2 ^ 4), C.IsInSector (Function.update σ δ₀ true) (χ x) := by
    intro x δ
    by_cases hδ : δ = δ₀
    · subst hδ
      simp only [Function.update_self, ↓reduceIte, one_smul]
      ext s
      rw [swapOp_mulVec_apply]
      obtain ⟨⟨y, r⟩, rfl⟩ := (bitSplitEquiv q hq).symm.surjective s
      simp only [bitSplitEquiv, Equiv.coe_fn_symm_mk]
      change χ x (bitSwap n (q ⟨0, by decide⟩) (q ⟨1, by decide⟩) (insertBits q (y, r))) = _
      rw [insertBits_bitSwap_in hq ⟨0, by decide⟩ ⟨1, by decide⟩ y r]
      dsimp only [χ]
      rw [extractBits_insertBits hq, clearBits_insertBits hq,
        extractBits_insertBits hq, clearBits_insertBits hq]
      have htr := congr_fun cellSinglet4_triplet y
      rw [swapOp_mulVec_apply] at htr
      rw [htr]
    · rw [Function.update_of_ne hδ]
      ext s
      rw [swapOp_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      obtain ⟨⟨y, r⟩, rfl⟩ := (bitSplitEquiv q hq).symm.surjective s
      simp only [bitSplitEquiv, Equiv.coe_fn_symm_mk]
      have houtA : ∀ i : Fin 4, q i ≠ C.dSite δ 0 := fun i => C.dSite_ne (by simp [Ne.symm hδ])
      have houtB : ∀ i : Fin 4, q i ≠ C.dSite δ 1 := fun i => C.dSite_ne (by simp [Ne.symm hδ])
      rw [insertBits_bitSwap_out hq _ _ houtA houtB]
      dsimp only [χ]
      rw [extractBits_insertBits hq, clearBits_insertBits hq,
        extractBits_insertBits hq, clearBits_insertBits hq,
        ← insertBits_bitSwap_out hq _ _ houtA houtB,
        ← swapOp_mulVec_apply n (C.dSite δ 0) (C.dSite δ 1) v, hsec δ,
        Pi.smul_apply, smul_eq_mul]
      ring
  have hray_add : ∀ (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (u : Fin (2 ^ n) → ℂ),
      rayleigh (A + B) u = rayleigh A u + rayleigh B u := fun A B u => by
    unfold rayleigh; rw [add_mulVec, dotProduct_add, Complex.add_re]
  have hray_finset_sum : ∀ (s : Finset (Fin C.numDiamonds))
      (f : Fin C.numDiamonds → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (u : Fin (2 ^ n) → ℂ), rayleigh (∑ i ∈ s, f i) u = ∑ i ∈ s, rayleigh (f i) u := by
    intro s f u
    classical
    induction s using Finset.induction_on with
    | empty => simp [rayleigh]
    | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hray_add, ih]
  have hray_list_sum : ∀ (l : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) (u : Fin (2 ^ n) → ℂ),
      rayleigh l.sum u = (l.map fun A => rayleigh A u).sum := by
    intro l u
    induction l with
    | nil => simp [rayleigh]
    | cons A rest ih => simp only [List.sum_cons, List.map_cons, hray_add, ih]
  -- (a) Diamond `δ₀`: in `χ x`, `-7/4 * normSq (χ x)`; in `v` (inactive!), `-3/4 * normSq v`!
  have hχ_d0 : ∀ x, rayleigh (spinDot n (q 0) (q 1) + spinDot n (q 0) (q 2) +
      spinDot n (q 1) (q 2) + spinDot n (q 0) (q 3) + spinDot n (q 1) (q 3)) (χ x) =
      -(7 : ℝ) / 4 * normSq (χ x) := by
    intro x
    let φ : RestBits q → ℂ := fun r => v (insertBits q (x, r))
    have hns_fac : normSq (χ x) = ∑ r : RestBits q, Complex.normSq (φ r) := by
      have hdot : normSq (χ x) = ∑ r : RestBits q, ∑ y : Fin (2 ^ 4),
          Complex.normSq (cellSinglet4 y * φ r) := by
        unfold normSq
        rw [← Equiv.sum_comp (bitSplitEquiv q hq).symm]
        simp only [bitSplitEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => ?_
        dsimp only [χ, φ]
        rw [extractBits_insertBits hq, clearBits_insertBits hq]
      rw [hdot]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp_rw [map_mul, ← Finset.sum_mul]
      change normSq cellSinglet4 * Complex.normSq (φ r) = Complex.normSq (φ r)
      rw [cellSinglet4_normSq, one_mul]
    have hbond : ∀ (a b : Fin 4), a ≠ b →
        rayleigh (spinDot n (q a) (q b)) (χ x) =
          rayleigh (spinDot 4 a b) cellSinglet4 * normSq (χ x) := by
      intro a b hab
      rw [rayleigh_spinDot_in hq hab]
      have hslice : ∀ r : RestBits q,
          (fun y : Fin (2 ^ 4) => χ x (insertBits q (y, r))) = (φ r) • cellSinglet4 := fun r => by
        ext y; dsimp only [χ, φ]; rw [extractBits_insertBits hq, clearBits_insertBits hq, Pi.smul_apply, smul_eq_mul, mul_comm]
      simp_rw [hslice]
      have hray_smul : ∀ (c : ℂ), rayleigh (spinDot 4 a b) (c • cellSinglet4) =
          Complex.normSq c * rayleigh (spinDot 4 a b) cellSinglet4 := fun c => by
        unfold rayleigh
        rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, RCLike.star_def, mul_comm (starRingEnd ℂ c) c,
          Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      simp_rw [hray_smul, ← Finset.sum_mul, hns_fac, mul_comm]
    rw [hray_add, hray_add, hray_add, hray_add,
      hbond 0 1 (by decide), hbond 0 2 (by decide), hbond 1 2 (by decide),
      hbond 0 3 (by decide), hbond 1 3 (by decide)]
    have h4add : rayleigh (spinDot 4 0 1) cellSinglet4 + rayleigh (spinDot 4 0 2) cellSinglet4 +
        rayleigh (spinDot 4 1 2) cellSinglet4 + rayleigh (spinDot 4 0 3) cellSinglet4 +
        rayleigh (spinDot 4 1 3) cellSinglet4 = -(7 : ℝ) / 4 := by
      have h := cellSinglet4_rayleigh_diamond
      unfold diamondHam4 at h
      have hadd4 : ∀ A B : Matrix (Fin 16) (Fin 16) ℂ,
          rayleigh (A + B) cellSinglet4 = rayleigh A cellSinglet4 + rayleigh B cellSinglet4 := fun A B => by
        unfold rayleigh; rw [add_mulVec, dotProduct_add, Complex.add_re]
      rw [hadd4, hadd4, hadd4, hadd4] at h
      exact h
    linear_combination normSq (χ x) * h4add
  have hv_d0 : rayleigh (spinDot n (q 0) (q 1) + spinDot n (q 0) (q 2) +
      spinDot n (q 1) (q 2) + spinDot n (q 0) (q 3) + spinDot n (q 1) (q 3)) v =
      -(3 : ℝ) / 4 * normSq v := by
    have hneg : swapOp n (q 0) (q 1) *ᵥ v = -v := by
      have h := hsec δ₀; rw [hδ₀, ite_eq_right (by decide), neg_one_smul] at h; exact h
    have hsplit : spinDot n (q 0) (q 1) + spinDot n (q 0) (q 2) + spinDot n (q 1) (q 2) +
        spinDot n (q 0) (q 3) + spinDot n (q 1) (q 3) =
        spinDot n (q 0) (q 1) +
        (spinDot n (q 0) (q 2) + spinDot n (q 1) (q 2)) +
        (spinDot n (q 0) (q 3) + spinDot n (q 1) (q 3)) := by abel
    rw [hsplit, hray_add, hray_add,
      rayleigh_spinDot_of_swap_neg (hq.ne (by decide : (0 : Fin 4) ≠ 1)) v hneg,
      rayleigh_tip_bonds_inactive (hq.ne (by decide)) (hq.ne (by decide)) (hq.ne (by decide)) v hneg,
      rayleigh_tip_bonds_inactive (hq.ne (by decide)) (hq.ne (by decide)) (hq.ne (by decide)) v hneg,
      add_zero, add_zero]
  -- (b) Other diamonds `δ ≠ δ₀`: completely unchanged!
  have hdiam_other : ∀ δ : Fin C.numDiamonds, δ ≠ δ₀ →
      ∑ x : Fin (2 ^ 4), rayleigh (spinDot n (C.dSite δ 0) (C.dSite δ 1) +
        spinDot n (C.dSite δ 0) (C.dSite δ 2) + spinDot n (C.dSite δ 1) (C.dSite δ 2) +
        spinDot n (C.dSite δ 0) (C.dSite δ 3) + spinDot n (C.dSite δ 1) (C.dSite δ 3)) (χ x) =
      rayleigh (spinDot n (C.dSite δ 0) (C.dSite δ 1) +
        spinDot n (C.dSite δ 0) (C.dSite δ 2) + spinDot n (C.dSite δ 1) (C.dSite δ 2) +
        spinDot n (C.dSite δ 0) (C.dSite δ 3) + spinDot n (C.dSite δ 1) (C.dSite δ 3)) v := by
    intro δ hδ
    have hout : ∀ (t : Fin 4) (s : Fin 4), q s ≠ C.dSite δ t := fun t s =>
      C.dSite_ne (by simp [Ne.symm hδ])
    simp_rw [hray_add, Finset.sum_add_distrib]
    rw [hext _ _ (C.dSite_ne (by simp)) (hout 0) (hout 1),
      hext _ _ (C.dSite_ne (by simp)) (hout 0) (hout 2),
      hext _ _ (C.dSite_ne (by simp)) (hout 1) (hout 2),
      hext _ _ (C.dSite_ne (by simp)) (hout 0) (hout 3),
      hext _ _ (C.dSite_ne (by simp)) (hout 1) (hout 3)]
  -- (c) Connector bonds: touching `{q 2, q 3}` (at most 2!) change by at most `1 * normSq v`;
  --     all others match identically!
  have hconn_diff :
      ∑ x : Fin (2 ^ 4), (C.connBonds.map fun e => rayleigh (spinDot n e.1 e.2) (χ x)).sum ≤
      (C.connBonds.map fun e => rayleigh (spinDot n e.1 e.2) v).sum + (2 : ℝ) * normSq v := by
    have hsd_bnds : ∀ (u w : Fin n) (_ : u ≠ w) (z : Fin (2 ^ n) → ℂ),
        -(3 / 4 : ℝ) * normSq z ≤ rayleigh (spinDot n u w) z ∧
          rayleigh (spinDot n u w) z ≤ (1 / 4 : ℝ) * normSq z := by
      intro u w huw z
      by_cases hz : 0 < normSq z
      · let c : ℝ := (Real.sqrt (normSq z))⁻¹
        have hc_sq : c ^ 2 = (normSq z)⁻¹ := by
          dsimp only [c]; rw [inv_pow, Real.sq_sqrt (le_of_lt hz)]
        have hunit : normSq ((c : ℂ) • z) = 1 := by
          have h1 : normSq ((c : ℂ) • z) = c ^ 2 * normSq z := by
            unfold normSq
            simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum, sq]
          rw [h1, hc_sq, inv_mul_cancel₀ (ne_of_gt hz)]
        have hray_sc : rayleigh (spinDot n u w) ((c : ℂ) • z) = (normSq z)⁻¹ * rayleigh (spinDot n u w) z := by
          unfold rayleigh
          rw [Matrix.mulVec_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
            smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
            ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, ← sq, hc_sq]
        have hb := rayleigh_spinDot_bounds n huw hunit
        rw [hray_sc] at hb
        constructor
        · have h1 := mul_le_mul_of_nonneg_left hb.1 (le_of_lt hz)
          rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hz), one_mul, mul_comm] at h1
        · have h2 := mul_le_mul_of_nonneg_left hb.2 (le_of_lt hz)
          rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hz), one_mul, mul_comm] at h2
      · have hz0 : normSq z = 0 := le_antisymm (le_of_not_gt hz) (normSq_nonneg _)
        have hzz : z = 0 := by
          ext s
          have hle : Complex.normSq (z s) ≤ normSq z :=
            Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ s)
          exact Complex.normSq_eq_zero.mp (le_antisymm (by linarith only [hle, hz0]) (Complex.normSq_nonneg _))
        rw [hz0, hzz]; simp [rayleigh]
    have hper : ∀ e ∈ C.connBonds,
        (∑ x : Fin (2 ^ 4), rayleigh (spinDot n e.1 e.2) (χ x)) - rayleigh (spinDot n e.1 e.2) v ≤
        if (e.1 = q 2 ∨ e.1 = q 3 ∨ e.2 = q 2 ∨ e.2 = q 3) then normSq v else 0 := by
      intro e he
      have hdisj := C.conn_disjoint_diag e he δ₀
      by_cases htouch : e.1 = q 2 ∨ e.1 = q 3 ∨ e.2 = q 2 ∨ e.2 = q 3
      · rw [ite_eq_left htouch]
        have hlo := (hsd_bnds e.1 e.2 (C.conn_ne e he) v).1
        have hhi : ∑ x : Fin (2 ^ 4), rayleigh (spinDot n e.1 e.2) (χ x) ≤
            (1 / 4 : ℝ) * normSq v := by
          calc ∑ x : Fin (2 ^ 4), rayleigh (spinDot n e.1 e.2) (χ x)
              ≤ ∑ x : Fin (2 ^ 4), (1 / 4 : ℝ) * normSq (χ x) :=
                Finset.sum_le_sum fun x _ => (hsd_bnds e.1 e.2 (C.conn_ne e he) (χ x)).2
            _ = (1 / 4 : ℝ) * ∑ x : Fin (2 ^ 4), normSq (χ x) := by rw [← Finset.mul_sum]
            _ = (1 / 4 : ℝ) * normSq v := by rw [hns_sum]
        linarith only [hlo, hhi]
      · rw [ite_eq_right htouch]
        have hout1 : ∀ s : Fin 4, q s ≠ e.1 := by
          intro s hs; fin_cases s
          · exact hdisj.1 hs.symm
          · exact hdisj.2.1 hs.symm
          · exact htouch (Or.inl hs.symm)
          · exact htouch (Or.inr (Or.inl hs.symm))
        have hout2 : ∀ s : Fin 4, q s ≠ e.2 := by
          intro s hs; fin_cases s
          · exact hdisj.2.2.1 hs.symm
          · exact hdisj.2.2.2 hs.symm
          · exact htouch (Or.inr (Or.inr (Or.inl hs.symm)))
          · exact htouch (Or.inr (Or.inr (Or.inr hs.symm)))
        rw [hext e.1 e.2 (C.conn_ne e he) hout1 hout2, sub_self]
    have hlist_comm : ∀ (bs : List (Fin n × Fin n)),
        (∑ x : Fin (2 ^ 4), (bs.map fun e => rayleigh (spinDot n e.1 e.2) (χ x)).sum) -
          (bs.map fun e => rayleigh (spinDot n e.1 e.2) v).sum =
        (bs.map fun e => (∑ x : Fin (2 ^ 4), rayleigh (spinDot n e.1 e.2) (χ x)) -
          rayleigh (spinDot n e.1 e.2) v).sum := by
      intro bs
      induction bs with
      | nil => simp
      | cons e rest ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
        linarith only [ih]
    have hlist_le : ∀ (bs : List (Fin n × Fin n)),
        (∀ e ∈ bs, (∑ x : Fin (2 ^ 4), rayleigh (spinDot n e.1 e.2) (χ x)) -
          rayleigh (spinDot n e.1 e.2) v ≤
          if (e.1 = q 2 ∨ e.1 = q 3 ∨ e.2 = q 2 ∨ e.2 = q 3) then normSq v else 0) →
        (bs.map fun e => (∑ x : Fin (2 ^ 4), rayleigh (spinDot n e.1 e.2) (χ x)) -
          rayleigh (spinDot n e.1 e.2) v).sum ≤
        ((bs.filter fun e => decide (e.1 = q 2 ∨ e.1 = q 3 ∨ e.2 = q 2 ∨ e.2 = q 3)).length : ℝ) *
          normSq v := by
      intro bs
      induction bs with
      | nil => intro _; simp
      | cons e rest ih =>
        intro hb
        have he := hb e List.mem_cons_self
        have hrest := ih (fun e' he' => hb e' (List.mem_cons_of_mem _ he'))
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases ht : e.1 = q 2 ∨ e.1 = q 3 ∨ e.2 = q 2 ∨ e.2 = q 3
        · rw [ite_eq_left ht] at he
          simp only [decide_eq_true ht, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith only [he, hrest]
        · rw [ite_eq_right ht] at he
          simp only [decide_eq_false ht, Bool.false_eq_true, ↓reduceIte]
          linarith only [he, hrest]
    have hdeg : ((C.connBonds.filter fun e =>
        decide (e.1 = q 2 ∨ e.1 = q 3 ∨ e.2 = q 2 ∨ e.2 = q 3)).length : ℝ) ≤ 2 := by
      exact_mod_cast C.tip_deg_le_two δ₀
    have hle := hlist_le C.connBonds hper
    rw [← hlist_comm C.connBonds] at hle
    have hmul : ((C.connBonds.filter fun e =>
        decide (e.1 = q 2 ∨ e.1 = q 3 ∨ e.2 = q 2 ∨ e.2 = q 3)).length : ℝ) * normSq v ≤
        2 * normSq v := mul_le_mul_of_nonneg_right hdeg (le_of_lt hv)
    linarith only [hle, hmul]
  -- (d) Penalty drop: exactly `-100 * normSq v`!
  have hpen_v : rayleigh C.penalty v =
      100 * ((Finset.univ.filter fun δ => σ δ = false).card : ℝ) * normSq v := by
    unfold rayleigh
    rw [C.penalty_mulVec_of_sector hsec, dotProduct_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← normSq_eq_dotProduct_re]
  have hpen_χ : ∀ x : Fin (2 ^ 4), rayleigh C.penalty (χ x) =
      100 * (((Finset.univ.filter fun δ => σ δ = false).card : ℝ) - 1) * normSq (χ x) := by
    intro x
    unfold rayleigh
    rw [C.penalty_mulVec_of_sector (hχ_sec x), dotProduct_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← normSq_eq_dotProduct_re]
    have hcard : (Finset.univ.filter fun δ => Function.update σ δ₀ true δ = false).card + 1 =
        (Finset.univ.filter fun δ => σ δ = false).card := by
      have hmem : δ₀ ∈ Finset.univ.filter fun δ => σ δ = false := by simp [hδ₀]
      have herase : Finset.univ.filter (fun δ => Function.update σ δ₀ true δ = false) =
          (Finset.univ.filter fun δ => σ δ = false).erase δ₀ := by
        ext δ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases h : δ = δ₀
        · subst h; simp
        · simp [h, Function.update_of_ne]
      rw [herase, Finset.card_erase_add_one hmem]
    have hcard_r : ((Finset.univ.filter fun δ => Function.update σ δ₀ true δ = false).card : ℝ) =
        ((Finset.univ.filter fun δ => σ δ = false).card : ℝ) - 1 := by
      have : ((Finset.univ.filter fun δ => Function.update σ δ₀ true δ = false).card : ℝ) + 1 =
          ((Finset.univ.filter fun δ => σ δ = false).card : ℝ) := by exact_mod_cast hcard
      linarith only [this]
    rw [hcard_r]
  -- (e) Combine total `rayleigh C.penHam` over `x : Fin (2^4)`:
  have htot : ∑ x : Fin (2 ^ 4), rayleigh C.penHam (χ x) + 99 * normSq v ≤ rayleigh C.penHam v := by
    have hpenHam_sum : ∀ u : Fin (2 ^ n) → ℂ,
        rayleigh C.penHam u =
          (∑ δ : Fin C.numDiamonds, rayleigh (spinDot n (C.dSite δ 0) (C.dSite δ 1) +
            spinDot n (C.dSite δ 0) (C.dSite δ 2) + spinDot n (C.dSite δ 1) (C.dSite δ 2) +
            spinDot n (C.dSite δ 0) (C.dSite δ 3) + spinDot n (C.dSite δ 1) (C.dSite δ 3)) u) +
          (C.connBonds.map fun e => rayleigh (spinDot n e.1 e.2) u).sum +
          rayleigh C.penalty u := fun u => by
      unfold penHam ham
      rw [hray_add, hray_add, hray_finset_sum, hray_list_sum, List.map_map]
      rfl
    simp_rw [hpenHam_sum]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hdiam_sum :
        ∑ x : Fin (2 ^ 4), ∑ δ : Fin C.numDiamonds, rayleigh (spinDot n (C.dSite δ 0) (C.dSite δ 1) +
          spinDot n (C.dSite δ 0) (C.dSite δ 2) + spinDot n (C.dSite δ 1) (C.dSite δ 2) +
          spinDot n (C.dSite δ 0) (C.dSite δ 3) + spinDot n (C.dSite δ 1) (C.dSite δ 3)) (χ x) =
        (∑ δ : Fin C.numDiamonds, rayleigh (spinDot n (C.dSite δ 0) (C.dSite δ 1) +
          spinDot n (C.dSite δ 0) (C.dSite δ 2) + spinDot n (C.dSite δ 1) (C.dSite δ 2) +
          spinDot n (C.dSite δ 0) (C.dSite δ 3) + spinDot n (C.dSite δ 1) (C.dSite δ 3)) v) -
          normSq v := by
      rw [Finset.sum_comm]
      have hsplit1 := Finset.add_sum_erase Finset.univ
        (fun δ : Fin C.numDiamonds => ∑ x : Fin (2 ^ 4), rayleigh (spinDot n (C.dSite δ 0) (C.dSite δ 1) +
          spinDot n (C.dSite δ 0) (C.dSite δ 2) + spinDot n (C.dSite δ 1) (C.dSite δ 2) +
          spinDot n (C.dSite δ 0) (C.dSite δ 3) + spinDot n (C.dSite δ 1) (C.dSite δ 3)) (χ x))
        (Finset.mem_univ δ₀)
      have hsplit2 := Finset.add_sum_erase Finset.univ
        (fun δ : Fin C.numDiamonds => rayleigh (spinDot n (C.dSite δ 0) (C.dSite δ 1) +
          spinDot n (C.dSite δ 0) (C.dSite δ 2) + spinDot n (C.dSite δ 1) (C.dSite δ 2) +
          spinDot n (C.dSite δ 0) (C.dSite δ 3) + spinDot n (C.dSite δ 1) (C.dSite δ 3)) v)
        (Finset.mem_univ δ₀)
      rw [← hsplit1, ← hsplit2]
      have her : ∑ δ ∈ Finset.univ.erase δ₀, ∑ x : Fin (2 ^ 4),
          rayleigh (spinDot n (C.dSite δ 0) (C.dSite δ 1) +
            spinDot n (C.dSite δ 0) (C.dSite δ 2) + spinDot n (C.dSite δ 1) (C.dSite δ 2) +
            spinDot n (C.dSite δ 0) (C.dSite δ 3) + spinDot n (C.dSite δ 1) (C.dSite δ 3)) (χ x) =
          ∑ δ ∈ Finset.univ.erase δ₀, rayleigh (spinDot n (C.dSite δ 0) (C.dSite δ 1) +
            spinDot n (C.dSite δ 0) (C.dSite δ 2) + spinDot n (C.dSite δ 1) (C.dSite δ 2) +
            spinDot n (C.dSite δ 0) (C.dSite δ 3) + spinDot n (C.dSite δ 1) (C.dSite δ 3)) v :=
        Finset.sum_congr rfl fun δ hδ => hdiam_other δ (Finset.ne_of_mem_erase hδ)
      rw [her]
      have hd0_χ : ∑ x : Fin (2 ^ 4), rayleigh (spinDot n (q 0) (q 1) +
          spinDot n (q 0) (q 2) + spinDot n (q 1) (q 2) +
          spinDot n (q 0) (q 3) + spinDot n (q 1) (q 3)) (χ x) = -(7 : ℝ) / 4 * normSq v := by
        simp_rw [hχ_d0, ← Finset.mul_sum, hns_sum]
      change (∑ x : Fin (2 ^ 4), rayleigh (spinDot n (q 0) (q 1) + spinDot n (q 0) (q 2) +
          spinDot n (q 1) (q 2) + spinDot n (q 0) (q 3) + spinDot n (q 1) (q 3)) (χ x)) + _ =
        (rayleigh (spinDot n (q 0) (q 1) + spinDot n (q 0) (q 2) + spinDot n (q 1) (q 2) +
          spinDot n (q 0) (q 3) + spinDot n (q 1) (q 3)) v + _) - normSq v
      rw [hd0_χ, hv_d0]; ring
    have hpen_sum : ∑ x : Fin (2 ^ 4), rayleigh C.penalty (χ x) =
        rayleigh C.penalty v - 100 * normSq v := by
      simp_rw [hpen_χ, ← Finset.mul_sum, hns_sum, hpen_v]; ring
    rw [hdiam_sum, hpen_sum]
    linarith only [hconn_diff]
  -- (f) Averaging: pick `x₀` with `0 < normSq (χ x₀)` and `rayleigh C.penHam (χ x₀) / normSq (χ x₀) ≤ ...`
  let α : ℝ := (rayleigh C.penHam v - 99 * normSq v) / normSq v
  have hex : ∃ x : Fin (2 ^ 4), 0 < normSq (χ x) ∧ rayleigh C.penHam (χ x) ≤ α * normSq (χ x) := by
    by_contra hall
    push Not at hall
    have hge : ∀ x : Fin (2 ^ 4), α * normSq (χ x) ≤ rayleigh C.penHam (χ x) := fun x => by
      by_cases hx : 0 < normSq (χ x)
      · exact le_of_lt (hall x hx)
      · have hx0 : normSq (χ x) = 0 := le_antisymm (le_of_not_gt hx) (normSq_nonneg _)
        have hzero : χ x = 0 := by
          ext s
          have hle : Complex.normSq (χ x s) ≤ normSq (χ x) :=
            Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ s)
          have h0 : Complex.normSq (χ x s) = 0 := le_antisymm (by linarith only [hle, hx0]) (Complex.normSq_nonneg _)
          exact Complex.normSq_eq_zero.mp h0
        rw [hx0, mul_zero, hzero]; simp [rayleigh]
    have hpos_ex : ∃ x : Fin (2 ^ 4), 0 < normSq (χ x) := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ x : Fin (2 ^ 4), normSq (χ x) ≤ 0 := Finset.sum_nonpos fun x _ => hnone x
      linarith only [h0, hns_sum, hv]
    obtain ⟨x₀, hx₀⟩ := hpos_ex
    have hstrict : ∑ x : Fin (2 ^ 4), α * normSq (χ x) < ∑ x : Fin (2 ^ 4), rayleigh C.penHam (χ x) :=
      Finset.sum_lt_sum (fun x _ => hge x) ⟨x₀, Finset.mem_univ x₀, hall x₀ hx₀⟩
    rw [← Finset.mul_sum, hns_sum] at hstrict
    have hα_mul : α * normSq v = rayleigh C.penHam v - 99 * normSq v :=
      div_mul_cancel₀ _ (ne_of_gt hv)
    linarith only [hstrict, hα_mul, htot]
  obtain ⟨x₀, hx₀_pos, hx₀_le⟩ := hex
  let c : ℝ := Real.sqrt (normSq v / normSq (χ x₀))
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hv hx₀_pos)
  have hc_sq : c ^ 2 = normSq v / normSq (χ x₀) := Real.sq_sqrt (le_of_lt (div_pos hv hx₀_pos))
  refine ⟨(c : ℂ) • χ x₀, ?_, ?_, ?_⟩
  · have hns_sc : normSq ((c : ℂ) • χ x₀) = c ^ 2 * normSq (χ x₀) := by
      unfold normSq
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum, sq]
    rw [hns_sc, hc_sq, div_mul_cancel₀ _ (ne_of_gt hx₀_pos)]
  · intro δ
    rw [Matrix.mulVec_smul, hχ_sec x₀ δ, smul_comm]
  · have hray_sc : rayleigh C.penHam ((c : ℂ) • χ x₀) = c ^ 2 * rayleigh C.penHam (χ x₀) := by
      unfold rayleigh
      rw [Matrix.mulVec_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, sq]
    rw [hray_sc, hc_sq]
    have h1 : (normSq v / normSq (χ x₀)) * rayleigh C.penHam (χ x₀) ≤
        (normSq v / normSq (χ x₀)) * (α * normSq (χ x₀)) :=
      mul_le_mul_of_nonneg_left hx₀_le (le_of_lt (div_pos hv hx₀_pos))
    have h2 : (normSq v / normSq (χ x₀)) * (α * normSq (χ x₀)) = rayleigh C.penHam v - 99 * normSq v := by
      dsimp only [α]
      field_simp [ne_of_gt hv, ne_of_gt hx₀_pos]
    linarith only [h1, h2]

lemma swapOp_comm_penHam (δ : Fin C.numDiamonds) :
    swapOp n (C.dSite δ 0) (C.dSite δ 1) * C.penHam =
      C.penHam * swapOp n (C.dSite δ 0) (C.dSite δ 1) := by
  have hcomm_sum : ∀ (s : Finset (Fin C.numDiamonds))
      (f : Fin C.numDiamonds → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      (∀ i ∈ s, swapOp n (C.dSite δ 0) (C.dSite δ 1) * f i =
        f i * swapOp n (C.dSite δ 0) (C.dSite δ 1)) →
      swapOp n (C.dSite δ 0) (C.dSite δ 1) * (∑ i ∈ s, f i) =
        (∑ i ∈ s, f i) * swapOp n (C.dSite δ 0) (C.dSite δ 1) := by
    intro s f hf
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl hf
  have hcomm_list : ∀ (l : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)),
      (∀ A ∈ l, swapOp n (C.dSite δ 0) (C.dSite δ 1) * A =
        A * swapOp n (C.dSite δ 0) (C.dSite δ 1)) →
      swapOp n (C.dSite δ 0) (C.dSite δ 1) * l.sum =
        l.sum * swapOp n (C.dSite δ 0) (C.dSite δ 1) := by
    intro l hl
    induction l with
    | nil => simp
    | cons A rest ih =>
      simp only [List.sum_cons, Matrix.mul_add, Matrix.add_mul]
      rw [hl A List.mem_cons_self, ih (fun B hB => hl B (List.mem_cons_of_mem _ hB))]
  have hcomm_diam : swapOp n (C.dSite δ 0) (C.dSite δ 1) *
      (∑ δ' : Fin C.numDiamonds,
        (spinDot n (C.dSite δ' 0) (C.dSite δ' 1) + spinDot n (C.dSite δ' 0) (C.dSite δ' 2) +
         spinDot n (C.dSite δ' 1) (C.dSite δ' 2) + spinDot n (C.dSite δ' 0) (C.dSite δ' 3) +
         spinDot n (C.dSite δ' 1) (C.dSite δ' 3))) =
      (∑ δ' : Fin C.numDiamonds,
        (spinDot n (C.dSite δ' 0) (C.dSite δ' 1) + spinDot n (C.dSite δ' 0) (C.dSite δ' 2) +
         spinDot n (C.dSite δ' 1) (C.dSite δ' 2) + spinDot n (C.dSite δ' 0) (C.dSite δ' 3) +
         spinDot n (C.dSite δ' 1) (C.dSite δ' 3))) * swapOp n (C.dSite δ 0) (C.dSite δ 1) := by
    refine hcomm_sum Finset.univ _ fun δ' _ => ?_
    by_cases h : δ' = δ
    · rw [h]
      have h01 : C.dSite δ 0 ≠ C.dSite δ 1 := C.dSite_ne (by simp)
      have h02 : C.dSite δ 0 ≠ C.dSite δ 2 := C.dSite_ne (by simp)
      have h12 : C.dSite δ 1 ≠ C.dSite δ 2 := C.dSite_ne (by simp)
      have h03 : C.dSite δ 0 ≠ C.dSite δ 3 := C.dSite_ne (by simp)
      have h13 : C.dSite δ 1 ≠ C.dSite δ 3 := C.dSite_ne (by simp)
      have hsplit : spinDot n (C.dSite δ 0) (C.dSite δ 1) + spinDot n (C.dSite δ 0) (C.dSite δ 2) +
          spinDot n (C.dSite δ 1) (C.dSite δ 2) + spinDot n (C.dSite δ 0) (C.dSite δ 3) +
          spinDot n (C.dSite δ 1) (C.dSite δ 3) =
          spinDot n (C.dSite δ 0) (C.dSite δ 1) +
          (spinDot n (C.dSite δ 0) (C.dSite δ 2) + spinDot n (C.dSite δ 1) (C.dSite δ 2)) +
          (spinDot n (C.dSite δ 0) (C.dSite δ 3) + spinDot n (C.dSite δ 1) (C.dSite δ 3)) := by abel
      rw [hsplit, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
        swapOp_comm_spinDot_self h01,
        swapOp_comm_spinDot_add h01 h02 h12,
        swapOp_comm_spinDot_add h01 h03 h13]
    · have hne : ∀ (a b : Fin 4), C.dSite δ a ≠ C.dSite δ' b := fun a b =>
        C.dSite_ne (by simp [Ne.symm h])
      have h01' : C.dSite δ' 0 ≠ C.dSite δ' 1 := C.dSite_ne (by simp)
      have h02' : C.dSite δ' 0 ≠ C.dSite δ' 2 := C.dSite_ne (by simp)
      have h12' : C.dSite δ' 1 ≠ C.dSite δ' 2 := C.dSite_ne (by simp)
      have h03' : C.dSite δ' 0 ≠ C.dSite δ' 3 := C.dSite_ne (by simp)
      have h13' : C.dSite δ' 1 ≠ C.dSite δ' 3 := C.dSite_ne (by simp)
      simp only [Matrix.mul_add, Matrix.add_mul]
      rw [swapOp_comm_spinDot_disjoint h01' (hne 0 0) (hne 0 1) (hne 1 0) (hne 1 1),
        swapOp_comm_spinDot_disjoint h02' (hne 0 0) (hne 0 2) (hne 1 0) (hne 1 2),
        swapOp_comm_spinDot_disjoint h12' (hne 0 1) (hne 0 2) (hne 1 1) (hne 1 2),
        swapOp_comm_spinDot_disjoint h03' (hne 0 0) (hne 0 3) (hne 1 0) (hne 1 3),
        swapOp_comm_spinDot_disjoint h13' (hne 0 1) (hne 0 3) (hne 1 1) (hne 1 3)]
  have hcomm_conn : swapOp n (C.dSite δ 0) (C.dSite δ 1) *
      (C.connBonds.map fun e => spinDot n e.1 e.2).sum =
      (C.connBonds.map fun e => spinDot n e.1 e.2).sum * swapOp n (C.dSite δ 0) (C.dSite δ 1) := by
    refine hcomm_list _ fun A hA => ?_
    rcases List.mem_map.mp hA with ⟨e, he, rfl⟩
    have hd := C.conn_disjoint_diag e he δ
    exact swapOp_comm_spinDot_disjoint (C.conn_ne e he) hd.1.symm hd.2.2.1.symm hd.2.1.symm hd.2.2.2.symm
  have hcomm_pen : swapOp n (C.dSite δ 0) (C.dSite δ 1) * C.penalty =
      C.penalty * swapOp n (C.dSite δ 0) (C.dSite δ 1) := by
    unfold penalty
    refine hcomm_sum Finset.univ _ fun δ' _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul,
      singletProj_eq_quarter_sub_spinDot n (C.dSite_ne (by simp)),
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    congr 2
    by_cases h : δ' = δ
    · subst h; exact swapOp_comm_spinDot_self (C.dSite_ne (by simp))
    · have hne : ∀ (a b : Fin 4), C.dSite δ a ≠ C.dSite δ' b := fun a b =>
        C.dSite_ne (by simp [Ne.symm h])
      exact swapOp_comm_spinDot_disjoint (C.dSite_ne (by simp)) (hne 0 0) (hne 0 1) (hne 1 0) (hne 1 1)
  unfold penHam ham
  simp only [Matrix.mul_add, Matrix.add_mul, hcomm_diam, hcomm_conn, hcomm_pen]

/-- Iterated activation: any nonzero state in an inactive pure sector `σ` (`∃ δ, σ δ = false`)
    has an all-active state `w` of equal norm with `rayleigh C.penHam w + 99 * normSq v ≤ rayleigh C.penHam v`! -/
theorem exists_allActive_drop_of_sector {σ : Fin C.numDiamonds → Bool}
    (hinact : ∃ δ : Fin C.numDiamonds, σ δ = false)
    {v : Fin (2 ^ n) → ℂ} (hv : 0 < normSq v) (hsec : C.IsInSector σ v) :
    ∃ w : Fin (2 ^ n) → ℂ,
      normSq w = normSq v ∧ C.IsAllActive w ∧
      rayleigh C.penHam w + (99 : ℝ) * normSq v ≤ rayleigh C.penHam v := by
  -- Induction on number of inactive diamonds in `σ` (first step drops by 99, subsequent steps also drop by ≥ 0):
  have hgen : ∀ (k : ℕ) (σ : Fin C.numDiamonds → Bool),
      (Finset.univ.filter fun δ => σ δ = false).card = k →
      ∀ (v : Fin (2 ^ n) → ℂ), 0 < normSq v → C.IsInSector σ v →
      ∃ w : Fin (2 ^ n) → ℂ,
        normSq w = normSq v ∧ C.IsAllActive w ∧
        rayleigh C.penHam w + (if 0 < k then (99 : ℝ) * normSq v else 0) ≤ rayleigh C.penHam v := by
    intro k
    induction k with
    | zero =>
      intro σ hcard v _ hsec
      refine ⟨v, rfl, ?_, by simp⟩
      intro δ
      have htrue : σ δ = true := by
        cases h : σ δ
        · have hmem : δ ∈ Finset.univ.filter fun d => σ d = false := by simp [h]
          have hpos : 0 < (Finset.univ.filter fun d => σ d = false).card := Finset.card_pos.mpr ⟨δ, hmem⟩
          omega
        · rfl
      have hs := hsec δ; rw [htrue] at hs; simpa using hs
    | succ k ih =>
      intro σ hcard v hv hsec
      have hne : (Finset.univ.filter fun δ => σ δ = false).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨δ₀, hδ₀_mem⟩ := hne
      have hδ₀ : σ δ₀ = false := (Finset.mem_filter.mp hδ₀_mem).2
      obtain ⟨u, hu_ns, hu_sec, hu_drop⟩ := C.activate_one_diamond_penHam_drop δ₀ hδ₀ hv hsec
      have hcard' : (Finset.univ.filter fun δ => Function.update σ δ₀ true δ = false).card = k := by
        have herase : Finset.univ.filter (fun δ => Function.update σ δ₀ true δ = false) =
            (Finset.univ.filter fun δ => σ δ = false).erase δ₀ := by
          ext δ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases h : δ = δ₀
          · subst h; simp
          · simp [h, Function.update_of_ne]
        rw [herase, Finset.card_erase_of_mem hδ₀_mem, hcard]; omega
      obtain ⟨w, hw_ns, hw_act, hw_drop⟩ := ih _ hcard' u (by linarith only [hu_ns, hv]) hu_sec
      refine ⟨w, by linarith only [hw_ns, hu_ns], hw_act, ?_⟩
      simp only [Nat.succ_pos, ↓reduceIte]
      have hnonneg : 0 ≤ (if 0 < k then (99 : ℝ) * normSq u else 0) := by
        split_ifs <;> linarith only [hu_ns, hv]
      linarith only [hw_drop, hu_drop, hnonneg]
  obtain ⟨δ₀, hδ₀⟩ := hinact
  have hpos : 0 < (Finset.univ.filter fun δ => σ δ = false).card :=
    Finset.card_pos.mpr ⟨δ₀, by simp [hδ₀]⟩
  obtain ⟨w, hw_ns, hw_act, hw_drop⟩ := hgen _ σ rfl v hv hsec
  rw [ite_eq_left hpos] at hw_drop
  exact ⟨w, hw_ns, hw_act, hw_drop⟩

private def compDiagList : List (Fin n × Fin n) :=
  (List.finRange C.numDiamonds).map fun δ => (C.dSite δ 0, C.dSite δ 1)

private lemma mem_compDiagList_iff (p : Fin n × Fin n) :
    p ∈ C.compDiagList ↔ ∃ δ : Fin C.numDiamonds, p = (C.dSite δ 0, C.dSite δ 1) := by
  simp [compDiagList, eq_comm]

private lemma compDiagList_comm_penHam :
    ∀ p ∈ C.compDiagList, swapOp n p.1 p.2 * C.penHam = C.penHam * swapOp n p.1 p.2 := by
  intro p hp
  obtain ⟨δ, rfl⟩ := (C.mem_compDiagList_iff p).mp hp
  exact C.swapOp_comm_penHam δ

private lemma compDiagList_pair_comm :
    ∀ p ∈ C.compDiagList, ∀ q ∈ C.compDiagList,
      swapOp n p.1 p.2 * swapOp n q.1 q.2 = swapOp n q.1 q.2 * swapOp n p.1 p.2 := by
  intro p hp q hq
  obtain ⟨δ₁, rfl⟩ := (C.mem_compDiagList_iff p).mp hp
  obtain ⟨δ₂, rfl⟩ := (C.mem_compDiagList_iff q).mp hq
  by_cases h : δ₁ = δ₂
  · subst h; rfl
  · exact swapOp_comm_swapOp_disjoint
      (C.dSite_ne (by simp [h])) (C.dSite_ne (by simp [h]))
      (C.dSite_ne (by simp [h])) (C.dSite_ne (by simp [h]))

private lemma exists_pureSector_of_eig {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hH : H.IsHermitian) {μ : ℝ} (done : List (Fin n × Fin n × ℂ)) :
    ∀ (diags : List (Fin n × Fin n)),
      (∀ p ∈ diags, swapOp n p.1 p.2 * H = H * swapOp n p.1 p.2) →
      (∀ p ∈ diags, ∀ q ∈ diags, swapOp n p.1 p.2 * swapOp n q.1 q.2 = swapOp n q.1 q.2 * swapOp n p.1 p.2) →
      (∀ d ∈ done, ∀ p ∈ diags, swapOp n d.1 d.2.1 * swapOp n p.1 p.2 = swapOp n p.1 p.2 * swapOp n d.1 d.2.1) →
      ∀ (v : Fin (2 ^ n) → ℂ), 0 < normSq v → H *ᵥ v = (μ : ℂ) • v →
      (∀ d ∈ done, swapOp n d.1 d.2.1 *ᵥ v = d.2.2 • v) →
      ∃ u : Fin (2 ^ n) → ℂ,
        0 < normSq u ∧ H *ᵥ u = (μ : ℂ) • u ∧
        (∀ d ∈ done, swapOp n d.1 d.2.1 *ᵥ u = d.2.2 • u) ∧
        (∀ p ∈ diags, swapOp n p.1 p.2 *ᵥ u = u ∨ swapOp n p.1 p.2 *ᵥ u = -u) := by
  intro diags
  induction diags generalizing done with
  | nil => intro _ _ _ v hv heig hdone; exact ⟨v, hv, heig, hdone, fun _ h => absurd h (by simp)⟩
  | cons p rest ih =>
    intro hcomm hpair hdone_comm v hv heig hdone_v
    have hp_comm : swapOp n p.1 p.2 * H = H * swapOp n p.1 p.2 := hcomm p List.mem_cons_self
    obtain ⟨_, hSp, hSm, hns, _, hpres⟩ := sectorSplit_step hH hp_comm v
    set vp : Fin (2 ^ n) → ℂ := ((2 : ℂ)⁻¹) • (v + swapOp n p.1 p.2 *ᵥ v)
    set vm : Fin (2 ^ n) → ℂ := ((2 : ℂ)⁻¹) • (v - swapOp n p.1 p.2 *ᵥ v)
    have hH_vp : H *ᵥ vp = (μ : ℂ) • vp := by
      dsimp only [vp]
      rw [Matrix.mulVec_smul, mulVec_add, heig, Matrix.mulVec_mulVec, ← hp_comm,
        ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, ← smul_add, smul_comm]
    have hH_vm : H *ᵥ vm = (μ : ℂ) • vm := by
      dsimp only [vm]
      rw [Matrix.mulVec_smul, mulVec_sub, heig, Matrix.mulVec_mulVec, ← hp_comm,
        ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, ← smul_sub, smul_comm]
    have hdone_pm : ∀ d ∈ done,
        swapOp n d.1 d.2.1 *ᵥ vp = d.2.2 • vp ∧ swapOp n d.1 d.2.1 *ᵥ vm = d.2.2 • vm := fun d hd =>
      hpres d.1 d.2.1 d.2.2 (hdone_comm d hd p List.mem_cons_self) (hdone_v d hd)
    have hrest_comm : ∀ q ∈ rest, swapOp n q.1 q.2 * H = H * swapOp n q.1 q.2 :=
      fun q hq => hcomm q (List.mem_cons_of_mem _ hq)
    have hrest_pair : ∀ q ∈ rest, ∀ r ∈ rest,
        swapOp n q.1 q.2 * swapOp n r.1 r.2 = swapOp n r.1 r.2 * swapOp n q.1 q.2 :=
      fun q hq r hr => hpair q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr)
    by_cases hvp : 0 < normSq vp
    · obtain ⟨u, hu_pos, hu_eig, hu_done, hu_rest⟩ :=
        ih ((p.1, p.2, (1 : ℂ)) :: done) hrest_comm hrest_pair
          (fun d hd q hq => by
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact hpair p List.mem_cons_self q (List.mem_cons_of_mem _ hq)
            · exact hdone_comm d hd' q (List.mem_cons_of_mem _ hq))
          vp hvp hH_vp
          (fun d hd => by
            rcases List.mem_cons.mp hd with rfl | hd'
            · simpa using hSp
            · exact (hdone_pm d hd').1)
      refine ⟨u, hu_pos, hu_eig, fun d hd => hu_done d (List.mem_cons_of_mem _ hd), fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inl (by simpa using hu_done (q.1, q.2, 1) List.mem_cons_self)
      · exact hu_rest q hq'
    · have hvm : 0 < normSq vm := by
        have hvp0 : normSq vp ≤ 0 := le_of_not_gt hvp
        linarith only [hns, hv, hvp0]
      obtain ⟨u, hu_pos, hu_eig, hu_done, hu_rest⟩ :=
        ih ((p.1, p.2, (-1 : ℂ)) :: done) hrest_comm hrest_pair
          (fun d hd q hq => by
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact hpair p List.mem_cons_self q (List.mem_cons_of_mem _ hq)
            · exact hdone_comm d hd' q (List.mem_cons_of_mem _ hq))
          vm hvm hH_vm
          (fun d hd => by
            rcases List.mem_cons.mp hd with rfl | hd'
            · simpa using hSm
            · exact (hdone_pm d hd').2)
      refine ⟨u, hu_pos, hu_eig, fun d hd => hu_done d (List.mem_cons_of_mem _ hd), fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inr (by simpa using hu_done (q.1, q.2, -1) List.mem_cons_self)
      · exact hu_rest q hq'

/-- Eigenvector splitting: if `H *ᵥ v = μ • v` and `¬ ∀ p ∈ diags, S_p v = v`, then there exists
    a nonzero pure-sector eigenvector `u` with the SAME eigenvalue `μ` and at least one inactive
    diagonal `S_{p₀} u = -u`! -/
private lemma exists_inactive_pureSector_of_eig {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hH : H.IsHermitian) {μ : ℝ} (done : List (Fin n × Fin n × ℂ)) :
    ∀ (diags : List (Fin n × Fin n)),
      (∀ p ∈ diags, swapOp n p.1 p.2 * H = H * swapOp n p.1 p.2) →
      (∀ p ∈ diags, ∀ q ∈ diags, swapOp n p.1 p.2 * swapOp n q.1 q.2 = swapOp n q.1 q.2 * swapOp n p.1 p.2) →
      (∀ d ∈ done, ∀ p ∈ diags, swapOp n d.1 d.2.1 * swapOp n p.1 p.2 = swapOp n p.1 p.2 * swapOp n d.1 d.2.1) →
      ∀ (v : Fin (2 ^ n) → ℂ), 0 < normSq v → H *ᵥ v = (μ : ℂ) • v →
      (∀ d ∈ done, swapOp n d.1 d.2.1 *ᵥ v = d.2.2 • v) →
      (¬ ∀ p ∈ diags, swapOp n p.1 p.2 *ᵥ v = v) →
      ∃ u : Fin (2 ^ n) → ℂ,
        0 < normSq u ∧ H *ᵥ u = (μ : ℂ) • u ∧
        (∀ d ∈ done, swapOp n d.1 d.2.1 *ᵥ u = d.2.2 • u) ∧
        (∀ p ∈ diags, swapOp n p.1 p.2 *ᵥ u = u ∨ swapOp n p.1 p.2 *ᵥ u = -u) ∧
        (∃ p₀ ∈ diags, swapOp n p₀.1 p₀.2 *ᵥ u = -u) := by
  intro diags
  induction diags generalizing done with
  | nil => intro _ _ _ _ _ _ _ hnot; exact absurd (fun _ h => absurd h (by simp)) hnot
  | cons p rest ih =>
    intro hcomm hpair hdone_comm v hv heig hdone_v hnot
    have hp_comm : swapOp n p.1 p.2 * H = H * swapOp n p.1 p.2 := hcomm p List.mem_cons_self
    obtain ⟨hsum, hSp, hSm, hns, _, hpres⟩ := sectorSplit_step hH hp_comm v
    set vp : Fin (2 ^ n) → ℂ := ((2 : ℂ)⁻¹) • (v + swapOp n p.1 p.2 *ᵥ v)
    set vm : Fin (2 ^ n) → ℂ := ((2 : ℂ)⁻¹) • (v - swapOp n p.1 p.2 *ᵥ v)
    have hH_vp : H *ᵥ vp = (μ : ℂ) • vp := by
      dsimp only [vp]
      rw [Matrix.mulVec_smul, mulVec_add, heig, Matrix.mulVec_mulVec, ← hp_comm,
        ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, ← smul_add, smul_comm]
    have hH_vm : H *ᵥ vm = (μ : ℂ) • vm := by
      dsimp only [vm]
      rw [Matrix.mulVec_smul, mulVec_sub, heig, Matrix.mulVec_mulVec, ← hp_comm,
        ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, ← smul_sub, smul_comm]
    have hdone_pm : ∀ d ∈ done,
        swapOp n d.1 d.2.1 *ᵥ vp = d.2.2 • vp ∧ swapOp n d.1 d.2.1 *ᵥ vm = d.2.2 • vm := fun d hd =>
      hpres d.1 d.2.1 d.2.2 (hdone_comm d hd p List.mem_cons_self) (hdone_v d hd)
    have hrest_comm : ∀ q ∈ rest, swapOp n q.1 q.2 * H = H * swapOp n q.1 q.2 :=
      fun q hq => hcomm q (List.mem_cons_of_mem _ hq)
    have hrest_pair : ∀ q ∈ rest, ∀ r ∈ rest,
        swapOp n q.1 q.2 * swapOp n r.1 r.2 = swapOp n r.1 r.2 * swapOp n q.1 q.2 :=
      fun q hq r hr => hpair q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr)
    by_cases hvm : 0 < normSq vm
    · obtain ⟨u, hu_pos, hu_eig, hu_done, hu_rest⟩ :=
        exists_pureSector_of_eig hH ((p.1, p.2, (-1 : ℂ)) :: done) rest
          hrest_comm hrest_pair
          (fun d hd q hq => by
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact hpair p List.mem_cons_self q (List.mem_cons_of_mem _ hq)
            · exact hdone_comm d hd' q (List.mem_cons_of_mem _ hq))
          vm hvm hH_vm
          (fun d hd => by
            rcases List.mem_cons.mp hd with rfl | hd'
            · simpa using hSm
            · exact (hdone_pm d hd').2)
      have hu_p : swapOp n p.1 p.2 *ᵥ u = -u := by
        simpa using hu_done (p.1, p.2, -1) List.mem_cons_self
      refine ⟨u, hu_pos, hu_eig, fun d hd => hu_done d (List.mem_cons_of_mem _ hd), ?_,
        ⟨p, List.mem_cons_self, hu_p⟩⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inr hu_p
      · exact hu_rest q hq'
    · have hvm0 : normSq vm = 0 := le_antisymm (le_of_not_gt hvm) (normSq_nonneg _)
      have hvm_z : vm = 0 := by
        ext s
        have hle : Complex.normSq (vm s) ≤ normSq vm :=
          Finset.single_le_sum (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ s)
        exact Complex.normSq_eq_zero.mp (le_antisymm (by linarith only [hle, hvm0]) (Complex.normSq_nonneg _))
      have hvp_eq : vp = v := by rw [← hsum, hvm_z, add_zero]
      have hSp_v : swapOp n p.1 p.2 *ᵥ v = v := by rw [← hvp_eq]; exact hSp
      have hnot_rest : ¬ ∀ q ∈ rest, swapOp n q.1 q.2 *ᵥ v = v := by
        intro hrest_all; apply hnot
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hSp_v
        · exact hrest_all q hq'
      obtain ⟨u, hu_pos, hu_eig, hu_done, hu_rest, ⟨p₀, hp₀, hu_neg⟩⟩ :=
        ih ((p.1, p.2, (1 : ℂ)) :: done) hrest_comm hrest_pair
          (fun d hd q hq => by
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact hpair p List.mem_cons_self q (List.mem_cons_of_mem _ hq)
            · exact hdone_comm d hd' q (List.mem_cons_of_mem _ hq))
          v hv heig
          (fun d hd => by
            rcases List.mem_cons.mp hd with rfl | hd'
            · simpa using hSp_v
            · exact hdone_v d hd')
          hnot_rest
      have hu_p : swapOp n p.1 p.2 *ᵥ u = u := by
        simpa using hu_done (p.1, p.2, 1) List.mem_cons_self
      refine ⟨u, hu_pos, hu_eig, fun d hd => hu_done d (List.mem_cons_of_mem _ hd), ?_,
        ⟨p₀, List.mem_cons_of_mem _ hp₀, hu_neg⟩⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inl hu_p
      · exact hu_rest q hq'

/-- **Every low-energy eigenvector of `C.penHam` (`μ < matGroundEnergy H_act + 99`) is ALL-ACTIVE!** -/
theorem penHam_eig_allActive_of_lt {d_act : ℕ} (_hd : 0 < d_act)
    (V : Matrix (Fin (2 ^ n)) (Fin d_act) ℂ) (hV : Vᴴ * V = 1)
    (hV_range : ∀ w : Fin (2 ^ n) → ℂ, C.IsAllActive w ↔ ∃ u : Fin d_act → ℂ, V *ᵥ u = w)
    {μ : ℝ} {v : Fin (2 ^ n) → ℂ} (hv : 0 < normSq v) (heig : C.penHam *ᵥ v = (μ : ℂ) • v)
    (hlt : μ < matGroundEnergy (Vᴴ * C.ham * V) + 99) :
    C.IsAllActive v := by
  by_contra hnot
  have hnot_list : ¬ ∀ p ∈ C.compDiagList, swapOp n p.1 p.2 *ᵥ v = v := by
    intro hall; apply hnot; intro δ
    exact hall (C.dSite δ 0, C.dSite δ 1) ((C.mem_compDiagList_iff _).mpr ⟨δ, rfl⟩)
  obtain ⟨u, hu_pos, hu_eig, _, hu_pure, ⟨p₀, hp₀, hu_neg⟩⟩ :=
    exists_inactive_pureSector_of_eig C.penHam_isHermitian [] C.compDiagList
      C.compDiagList_comm_penHam C.compDiagList_pair_comm (by simp) v hv heig (by simp) hnot_list
  classical
  let σ : Fin C.numDiamonds → Bool := fun δ =>
    decide (swapOp n (C.dSite δ 0) (C.dSite δ 1) *ᵥ u = u)
  have hu_sec : C.IsInSector σ u := by
    intro δ
    have hmem : (C.dSite δ 0, C.dSite δ 1) ∈ C.compDiagList :=
      (C.mem_compDiagList_iff _).mpr ⟨δ, rfl⟩
    rcases hu_pure _ hmem with hpos | hneg
    · simp only [σ, hpos, decide_true, ↓reduceIte, one_smul]
    · have hne : swapOp n (C.dSite δ 0) (C.dSite δ 1) *ᵥ u ≠ u := by
        intro heq
        have hz : u = 0 := by
          ext s
          have h1 := congr_fun hneg s; have h2 := congr_fun heq s
          simp only [Pi.neg_apply] at h1
          have h2u : (2 : ℂ) * u s = 0 := by linear_combination h1 - h2
          exact (mul_eq_zero.mp h2u).resolve_left (by norm_num)
        have hz_ns : normSq u = 0 := by rw [hz]; simp [normSq]
        linarith only [hu_pos, hz_ns]
      have hσf : σ δ = false := by simp [σ, hne]
      rw [ite_eq_right (by rw [hσf]; decide), neg_one_smul]
      exact hneg
  obtain ⟨δ₀, hδ₀_eq⟩ := (C.mem_compDiagList_iff p₀).mp hp₀
  have hinact : ∃ δ : Fin C.numDiamonds, σ δ = false := by
    refine ⟨δ₀, ?_⟩
    rw [hδ₀_eq] at hu_neg
    have hne : swapOp n (C.dSite δ₀ 0) (C.dSite δ₀ 1) *ᵥ u ≠ u := by
      intro heq
      have hz : u = 0 := by
        ext s
        have h1 := congr_fun hu_neg s; have h2 := congr_fun heq s
        simp only [Pi.neg_apply] at h1
        have h2u : (2 : ℂ) * u s = 0 := by linear_combination h1 - h2
        exact (mul_eq_zero.mp h2u).resolve_left (by norm_num)
      have hz_ns : normSq u = 0 := by rw [hz]; simp [normSq]
      linarith only [hu_pos, hz_ns]
    simp [σ, hne]
  obtain ⟨w, hw_ns, hw_act, hw_drop⟩ := C.exists_allActive_drop_of_sector hinact hu_pos hu_sec
  obtain ⟨x, rfl⟩ := (hV_range w).mp hw_act
  have hAct_herm : (Vᴴ * C.ham * V).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      C.ham_isHermitian.eq, ← Matrix.mul_assoc]
  have hx_ns : vNormSq x = normSq u := by
    have h1 : normSq (V *ᵥ x) = normSq x := by
      have hdot : star (V *ᵥ x) ⬝ᵥ (V *ᵥ x) = star x ⬝ᵥ x := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV, vecMul_one]
      have hre := congrArg Complex.re hdot
      simpa only [normSq_eq_dotProduct_re] using hre
    have h2 : vNormSq x = normSq x := rfl
    linarith only [h1, h2, hw_ns]
  have hray_pen_w : rayleigh C.penHam (V *ᵥ x) = rayleigh (Vᴴ * C.ham * V) x := by
    have hpen_eq : C.penHam *ᵥ (V *ᵥ x) = C.ham *ᵥ (V *ᵥ x) := by
      unfold penHam; rw [add_mulVec, C.penalty_mulVec_of_allActive hw_act, add_zero]
    unfold rayleigh
    rw [hpen_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hray_act_ge : matGroundEnergy (Vᴴ * C.ham * V) * normSq u ≤ rayleigh (Vᴴ * C.ham * V) x := by
    have hge := hermFun_rayleigh_ge hAct_herm (f := id) (c := matGroundEnergy (Vᴴ * C.ham * V))
      (fun j => matGroundEnergy_le_eigenvalue hAct_herm j) x
    rw [hermFun_id hAct_herm, hx_ns] at hge
    exact hge
  have hray_u : rayleigh C.penHam u = μ * normSq u := by
    unfold rayleigh
    rw [hu_eig, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← normSq_eq_dotProduct_re]
  have hmul_le : (matGroundEnergy (Vᴴ * C.ham * V) + 99) * normSq u ≤ μ * normSq u := by
    linarith only [hw_drop, hray_pen_w, hray_act_ge, hray_u]
  nlinarith only [hmul_le, hu_pos, hlt]

/-- `C.penHam` maps the all-active subspace into itself: `C.penHam * V = V * (Vᴴ * C.ham * V)`. -/
lemma penHam_mul_isometry {d_act : ℕ}
    (V : Matrix (Fin (2 ^ n)) (Fin d_act) ℂ) (hV : Vᴴ * V = 1)
    (hV_range : ∀ w : Fin (2 ^ n) → ℂ, C.IsAllActive w ↔ ∃ u : Fin d_act → ℂ, V *ᵥ u = w) :
    C.penHam * V = V * (Vᴴ * C.ham * V) := by
  have hcol : ∀ u : Fin d_act → ℂ, (C.penHam * V) *ᵥ u = (V * (Vᴴ * C.ham * V)) *ᵥ u := by
    intro u
    have hVu_act : C.IsAllActive (V *ᵥ u) := (hV_range (V *ᵥ u)).mpr ⟨u, rfl⟩
    have hHV_act : C.IsAllActive (C.penHam *ᵥ (V *ᵥ u)) := by
      intro δ
      rw [Matrix.mulVec_mulVec, C.swapOp_comm_penHam δ, ← Matrix.mulVec_mulVec, hVu_act δ]
    obtain ⟨y, hy⟩ := (hV_range _).mp hHV_act
    have hy_eq : y = Vᴴ *ᵥ (C.ham *ᵥ (V *ᵥ u)) := by
      have hpen : C.penHam *ᵥ (V *ᵥ u) = C.ham *ᵥ (V *ᵥ u) := by
        unfold penHam; rw [add_mulVec, C.penalty_mulVec_of_allActive hVu_act, add_zero]
      calc y = (1 : Matrix (Fin d_act) (Fin d_act) ℂ) *ᵥ y := (one_mulVec y).symm
        _ = (Vᴴ * V) *ᵥ y := by rw [hV]
        _ = Vᴴ *ᵥ (V *ᵥ y) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = Vᴴ *ᵥ (C.ham *ᵥ (V *ᵥ u)) := by rw [hy, hpen]
    rw [← Matrix.mulVec_mulVec, ← hy, hy_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  ext i j
  have h := congr_fun (hcol (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using h

/-- **Exact Ground-Energy Equality**: `matGroundEnergy C.penHam = matGroundEnergy (Vᴴ * C.ham * V)`. -/
theorem penHam_groundEnergy_eq {d_act : ℕ} (hd : 0 < d_act)
    (V : Matrix (Fin (2 ^ n)) (Fin d_act) ℂ) (hV : Vᴴ * V = 1)
    (hV_range : ∀ w : Fin (2 ^ n) → ℂ, C.IsAllActive w ↔ ∃ u : Fin d_act → ℂ, V *ᵥ u = w) :
    matGroundEnergy C.penHam = matGroundEnergy (Vᴴ * C.ham * V) := by
  set H_act := Vᴴ * C.ham * V
  have hAct_herm : H_act.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      C.ham_isHermitian.eq, ← Matrix.mul_assoc]
  obtain ⟨j₀, hj₀⟩ := exists_eigenvalue_eq_matGroundEnergy hd hAct_herm
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_matGroundEnergy (by positivity : 0 < 2 ^ n) C.penHam_isHermitian
  apply le_antisymm
  · -- `E0(penHam) ≤ E0(H_act)`: push ground eigenvector `u₀` of `H_act` through `V`
    let u₀ : Fin d_act → ℂ := ⇑(hAct_herm.eigenvectorBasis j₀)
    have hu₀_ns : vNormSq u₀ = 1 := vNormSq_eigenvectorBasis hAct_herm j₀
    have hVu₀_ns : vNormSq (V *ᵥ u₀) = 1 := by
      have hdot : star (V *ᵥ u₀) ⬝ᵥ (V *ᵥ u₀) = star u₀ ⬝ᵥ u₀ := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV, vecMul_one]
      rw [vNormSq_eq_re_dot, hdot, ← vNormSq_eq_re_dot, hu₀_ns]
    have hVu₀_eig : C.penHam *ᵥ (V *ᵥ u₀) = ((matGroundEnergy H_act : ℝ) : ℂ) • (V *ᵥ u₀) := by
      rw [Matrix.mulVec_mulVec, C.penHam_mul_isometry V hV hV_range, ← Matrix.mulVec_mulVec,
        show H_act *ᵥ u₀ = ((hAct_herm.eigenvalues j₀ : ℝ) : ℂ) • u₀ from by
          simpa [u₀, RCLike.real_smul_eq_coe_smul] using hAct_herm.mulVec_eigenvectorBasis j₀,
        hj₀, Matrix.mulVec_smul]
    have hray : (star (V *ᵥ u₀) ⬝ᵥ (C.penHam *ᵥ (V *ᵥ u₀))).re = matGroundEnergy H_act := by
      rw [hVu₀_eig, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, ← vNormSq_eq_re_dot, hVu₀_ns, mul_one]
    have hge := hermFun_rayleigh_ge C.penHam_isHermitian (f := id) (c := matGroundEnergy C.penHam)
      (fun i => matGroundEnergy_le_eigenvalue C.penHam_isHermitian i) (V *ᵥ u₀)
    rw [hermFun_id C.penHam_isHermitian, hVu₀_ns, mul_one, hray] at hge
    exact hge
  · -- `E0(H_act) ≤ E0(penHam)`: by `penHam_eig_allActive_of_lt`, ground eigenvector of `penHam` is all-active!
    by_contra hlt_neg
    have hlt : matGroundEnergy C.penHam < matGroundEnergy H_act := lt_of_not_ge hlt_neg
    let v₀ : Fin (2 ^ n) → ℂ := ⇑(C.penHam_isHermitian.eigenvectorBasis i₀)
    have hv₀_ns : normSq v₀ = 1 := vNormSq_eigenvectorBasis C.penHam_isHermitian i₀
    have hv₀_eig : C.penHam *ᵥ v₀ = ((matGroundEnergy C.penHam : ℝ) : ℂ) • v₀ := by
      rw [← hi₀]
      simpa [v₀, RCLike.real_smul_eq_coe_smul] using C.penHam_isHermitian.mulVec_eigenvectorBasis i₀
    have hv₀_act : C.IsAllActive v₀ :=
      C.penHam_eig_allActive_of_lt hd V hV hV_range (by linarith only [hv₀_ns]) hv₀_eig
        (by linarith only [hlt])
    obtain ⟨x, hx⟩ := (hV_range v₀).mp hv₀_act
    have hx_ns : vNormSq x = 1 := by
      have hdot : star (V *ᵥ x) ⬝ᵥ (V *ᵥ x) = star x ⬝ᵥ x := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV, vecMul_one]
      have hv1 : vNormSq v₀ = 1 := hv₀_ns
      rw [vNormSq_eq_re_dot, ← hdot, hx, ← vNormSq_eq_re_dot, hv1]
    have hge := hermFun_rayleigh_ge hAct_herm (f := id) (c := matGroundEnergy H_act)
      (fun j => matGroundEnergy_le_eigenvalue hAct_herm j) x
    rw [hermFun_id hAct_herm, hx_ns, mul_one] at hge
    have hVx_act : C.IsAllActive (V *ᵥ x) := by rwa [hx]
    have hray_eq : (star x ⬝ᵥ (H_act *ᵥ x)).re = matGroundEnergy C.penHam := by
      have hpen : C.penHam *ᵥ (V *ᵥ x) = C.ham *ᵥ (V *ᵥ x) := by
        unfold penHam; rw [add_mulVec, C.penalty_mulVec_of_allActive hVx_act, add_zero]
      have h1 : star x ⬝ᵥ (H_act *ᵥ x) = star (V *ᵥ x) ⬝ᵥ (C.penHam *ᵥ (V *ᵥ x)) := by
        rw [hpen, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec]
      rw [h1, hx, hv₀_eig, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, ← vNormSq_eq_re_dot, show vNormSq v₀ = 1 from hv₀_ns, mul_one]
    linarith only [hge, hray_eq, hlt]

/-- **Exact Low-Energy Spectral Projector & Gap Preservation Theorem**:
    For ANY threshold `τ < matGroundEnergy H_act + 99`:
    1. `spectralProj C.penHam_isHermitian τ = V * spectralProj hAct τ * Vᴴ`,
    2. `((spectralProj C.penHam_isHermitian τ * C.penHam).trace).re = ((spectralProj hAct τ * H_act).trace).re`,
    3. Every eigenvalue `λ` of `C.penHam` satisfies either `∃ j, λ = hAct.eigenvalues j` or
       `matGroundEnergy H_act + 99 ≤ λ`! -/
theorem penHam_spectralProj_eq {d_act : ℕ} (hd : 0 < d_act)
    (V : Matrix (Fin (2 ^ n)) (Fin d_act) ℂ) (hV : Vᴴ * V = 1)
    (hV_range : ∀ w : Fin (2 ^ n) → ℂ, C.IsAllActive w ↔ ∃ u : Fin d_act → ℂ, V *ᵥ u = w)
    (τ : ℝ) (hτ : τ < matGroundEnergy (Vᴴ * C.ham * V) + 99) :
    let H_act := Vᴴ * C.ham * V
    let hAct : H_act.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        C.ham_isHermitian.eq, ← Matrix.mul_assoc]
    spectralProj C.penHam_isHermitian τ = V * spectralProj hAct τ * Vᴴ ∧
    ((spectralProj C.penHam_isHermitian τ * C.penHam).trace).re =
      ((spectralProj hAct τ * H_act).trace).re ∧
    (∀ i : Fin (2 ^ n),
      (∃ j : Fin d_act, C.penHam_isHermitian.eigenvalues i = hAct.eigenvalues j) ∨
      matGroundEnergy H_act + 99 ≤ C.penHam_isHermitian.eigenvalues i) := by
  intro H_act hAct
  have hPV : C.penHam * V = V * H_act := C.penHam_mul_isometry V hV hV_range
  -- (3) Eigenvalue classification:
  have heig_class : ∀ i : Fin (2 ^ n),
      (∃ j : Fin d_act, C.penHam_isHermitian.eigenvalues i = hAct.eigenvalues j) ∨
      matGroundEnergy H_act + 99 ≤ C.penHam_isHermitian.eigenvalues i := by
    intro i
    by_cases hlt : C.penHam_isHermitian.eigenvalues i < matGroundEnergy H_act + 99
    · left
      let v : Fin (2 ^ n) → ℂ := ⇑(C.penHam_isHermitian.eigenvectorBasis i)
      have hv_ns : normSq v = 1 := vNormSq_eigenvectorBasis C.penHam_isHermitian i
      have hv_eig : C.penHam *ᵥ v = ((C.penHam_isHermitian.eigenvalues i : ℝ) : ℂ) • v := by
        simpa [v, RCLike.real_smul_eq_coe_smul] using C.penHam_isHermitian.mulVec_eigenvectorBasis i
      have hv_act : C.IsAllActive v :=
        C.penHam_eig_allActive_of_lt hd V hV hV_range (by linarith only [hv_ns]) hv_eig hlt
      obtain ⟨x, hx⟩ := (hV_range v).mp hv_act
      have hx_eig : H_act *ᵥ x = ((C.penHam_isHermitian.eigenvalues i : ℝ) : ℂ) • x := by
        have h1 : V *ᵥ (H_act *ᵥ x) = V *ᵥ (((C.penHam_isHermitian.eigenvalues i : ℝ) : ℂ) • x) := by
          rw [Matrix.mulVec_mulVec, ← hPV, ← Matrix.mulVec_mulVec, hx, hv_eig, Matrix.mulVec_smul, hx]
        have h2 := congrArg (Vᴴ *ᵥ ·) h1
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hV,
          Matrix.one_mul, one_mulVec] at h2
      have hx_ne : x ≠ 0 := by
        intro h0; rw [h0, mulVec_zero] at hx
        have : normSq v = 0 := by rw [← hx]; simp [normSq]
        linarith only [hv_ns, this]
      -- Expand `x` in `hAct.eigenvectorBasis`: at least one coefficient is nonzero, and that eigenvalue equals `μ`!
      by_contra hnone
      push Not at hnone
      have hzero_coeff : ∀ j : Fin d_act, star (⇑(hAct.eigenvectorBasis j)) ⬝ᵥ x = 0 := by
        intro j
        let u : Fin d_act → ℂ := ⇑(hAct.eigenvectorBasis j)
        have hu_eig : H_act *ᵥ u = ((hAct.eigenvalues j : ℝ) : ℂ) • u := by
          simpa [u, RCLike.real_smul_eq_coe_smul] using hAct.mulVec_eigenvectorBasis j
        have h1 : ((hAct.eigenvalues j : ℝ) : ℂ) * (star u ⬝ᵥ x) =
            ((C.penHam_isHermitian.eigenvalues i : ℝ) : ℂ) * (star u ⬝ᵥ x) := by
          calc ((hAct.eigenvalues j : ℝ) : ℂ) * (star u ⬝ᵥ x)
              = star (((hAct.eigenvalues j : ℝ) : ℂ) • u) ⬝ᵥ x := by
                  rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul]
            _ = star (H_act *ᵥ u) ⬝ᵥ x := by rw [hu_eig]
            _ = (star u ᵥ* H_actᴴ) ⬝ᵥ x := by rw [Matrix.star_mulVec]
            _ = star u ⬝ᵥ (H_act *ᵥ x) := by rw [hAct.eq, Matrix.dotProduct_mulVec]
            _ = ((C.penHam_isHermitian.eigenvalues i : ℝ) : ℂ) * (star u ⬝ᵥ x) := by
                  rw [hx_eig, dotProduct_smul, smul_eq_mul]
        have hdiff : (((hAct.eigenvalues j : ℝ) : ℂ) - ((C.penHam_isHermitian.eigenvalues i : ℝ) : ℂ)) *
            (star u ⬝ᵥ x) = 0 := by linear_combination h1
        have hne_c : ((hAct.eigenvalues j : ℝ) : ℂ) - ((C.penHam_isHermitian.eigenvalues i : ℝ) : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]
          exact Ne.symm (hnone j)
        exact (mul_eq_zero.mp hdiff).resolve_left hne_c
      have hU_mul : ((hAct.eigenvectorUnitary : Matrix (Fin d_act) (Fin d_act) ℂ)ᴴ *ᵥ x) = 0 := by
        ext j
        simpa [Matrix.mulVec, dotProduct, conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply]
          using hzero_coeff j
      have hx0 : x = 0 := by
        calc x = (1 : Matrix (Fin d_act) (Fin d_act) ℂ) *ᵥ x := (one_mulVec x).symm
          _ = ((hAct.eigenvectorUnitary : Matrix (Fin d_act) (Fin d_act) ℂ) *
              (hAct.eigenvectorUnitary : Matrix (Fin d_act) (Fin d_act) ℂ)ᴴ) *ᵥ x := by
                rw [eigUnitary_mul_star hAct]
          _ = _ := by rw [← Matrix.mulVec_mulVec, hU_mul, mulVec_zero]
      exact hx_ne hx0
    · exact Or.inr (le_of_not_gt hlt)
  -- (1) Exact spectral projector equality `P_pen = V * P_act * Vᴴ`:
  -- Helper: action of `hermFun hA f` on any eigenvector `A *ᵥ w = (μ : ℂ) • w` is `(f μ : ℂ) • w`!
  have hhermFun_eig : ∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
      (f : ℝ → ℝ) (μ : ℝ) (w : Fin d → ℂ), A *ᵥ w = (μ : ℂ) • w →
      hermFun hA f *ᵥ w = ((f μ : ℝ) : ℂ) • w := by
    intro d A hA f μ w hw
    unfold hermFun
    set U := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    have hcoeff : ∀ i : Fin d, ((hA.eigenvalues i : ℝ) : ℂ) * (Uᴴ *ᵥ w) i = (μ : ℂ) * (Uᴴ *ᵥ w) i := by
      intro i
      let u : Fin d → ℂ := ⇑(hA.eigenvectorBasis i)
      have hu_eig : A *ᵥ u = ((hA.eigenvalues i : ℝ) : ℂ) • u := by
        simpa [u, RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis i
      have hUi : (Uᴴ *ᵥ w) i = star u ⬝ᵥ w := by
        simp [U, u, Matrix.mulVec, dotProduct, conjTranspose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply]
      rw [hUi]
      calc ((hA.eigenvalues i : ℝ) : ℂ) * (star u ⬝ᵥ w)
          = star (((hA.eigenvalues i : ℝ) : ℂ) • u) ⬝ᵥ w := by
              rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul]
        _ = star (A *ᵥ u) ⬝ᵥ w := by rw [hu_eig]
        _ = (star u ᵥ* Aᴴ) ⬝ᵥ w := by rw [Matrix.star_mulVec]
        _ = star u ⬝ᵥ (A *ᵥ w) := by rw [hA.eq, Matrix.dotProduct_mulVec]
        _ = (μ : ℂ) * (star u ⬝ᵥ w) := by rw [hw, dotProduct_smul, smul_eq_mul]
    have hdiag : Matrix.diagonal (fun i : Fin d => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *ᵥ (Uᴴ *ᵥ w) =
        ((f μ : ℝ) : ℂ) • (Uᴴ *ᵥ w) := by
      ext i
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases heq : hA.eigenvalues i = μ
      · rw [heq]
      · have hzero : (Uᴴ *ᵥ w) i = 0 := by
          have hd : (((hA.eigenvalues i : ℝ) : ℂ) - (μ : ℂ)) * (Uᴴ *ᵥ w) i = 0 := by
            linear_combination hcoeff i
          have hne : ((hA.eigenvalues i : ℝ) : ℂ) - (μ : ℂ) ≠ 0 := by
            rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]; exact heq
          exact (mul_eq_zero.mp hd).resolve_left hne
        rw [hzero, mul_zero, mul_zero]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, eigUnitary_mul_star hA, one_mulVec]
  have hproj_eq : spectralProj C.penHam_isHermitian τ = V * spectralProj hAct τ * Vᴴ := by
    -- Verify action on every vector `w = V *ᵥ (Vᴴ *ᵥ w) + (w - V *ᵥ (Vᴴ *ᵥ w))`!
    have hact_on_V : ∀ j : Fin d_act,
        spectralProj C.penHam_isHermitian τ *ᵥ (V *ᵥ ⇑(hAct.eigenvectorBasis j)) =
        (V * spectralProj hAct τ * Vᴴ) *ᵥ (V *ᵥ ⇑(hAct.eigenvectorBasis j)) := by
      intro j
      let u : Fin d_act → ℂ := ⇑(hAct.eigenvectorBasis j)
      have hu_eig : H_act *ᵥ u = ((hAct.eigenvalues j : ℝ) : ℂ) • u := by
        simpa [u, RCLike.real_smul_eq_coe_smul] using hAct.mulVec_eigenvectorBasis j
      have hVu_eig : C.penHam *ᵥ (V *ᵥ u) = ((hAct.eigenvalues j : ℝ) : ℂ) • (V *ᵥ u) := by
        rw [Matrix.mulVec_mulVec, hPV, ← Matrix.mulVec_mulVec, hu_eig, Matrix.mulVec_smul]
      have hVV : Vᴴ *ᵥ (V *ᵥ u) = u := by rw [Matrix.mulVec_mulVec, hV, one_mulVec]
      rw [spectralProj, hhermFun_eig C.penHam_isHermitian _ _ _ hVu_eig]
      change _ = (V * spectralProj hAct τ * Vᴴ) *ᵥ (V *ᵥ u)
      rw [← Matrix.mulVec_mulVec, hVV, ← Matrix.mulVec_mulVec, spectralProj,
        hhermFun_eig hAct _ _ _ hu_eig, Matrix.mulVec_smul]
    have hact_on_range : ∀ x : Fin d_act → ℂ,
        spectralProj C.penHam_isHermitian τ *ᵥ (V *ᵥ x) =
        (V * spectralProj hAct τ * Vᴴ) *ᵥ (V *ᵥ x) := by
      intro x
      -- Expand `x = ∑ j, c j • u_j` using `U * Uᴴ = 1`!
      set U := (hAct.eigenvectorUnitary : Matrix (Fin d_act) (Fin d_act) ℂ)
      have hx_exp : x = ∑ j : Fin d_act, ((Uᴴ *ᵥ x) j) • ⇑(hAct.eigenvectorBasis j) := by
        ext k
        have h1 : x k = ((U * Uᴴ) *ᵥ x) k := by rw [eigUnitary_mul_star hAct, one_mulVec]
        rw [h1, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U,
          Matrix.IsHermitian.eigenvectorUnitary_apply]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hx_exp, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hact_on_V j]
    have hact_on_orth : ∀ z : Fin (2 ^ n) → ℂ, Vᴴ *ᵥ z = 0 →
        spectralProj C.penHam_isHermitian τ *ᵥ z = 0 := by
      intro z hz
      unfold spectralProj hermFun
      set U := (C.penHam_isHermitian.eigenvectorUnitary : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      have hdz : Matrix.diagonal (fun i : Fin (2 ^ n) =>
          ((if C.penHam_isHermitian.eigenvalues i < τ then (1 : ℝ) else 0 : ℝ) : ℂ)) *ᵥ (Uᴴ *ᵥ z) = 0 := by
        ext i
        simp only [Matrix.mulVec_diagonal, Pi.zero_apply]
        by_cases hlt : C.penHam_isHermitian.eigenvalues i < τ
        · have hv_act : C.IsAllActive ⇑(C.penHam_isHermitian.eigenvectorBasis i) :=
            C.penHam_eig_allActive_of_lt hd V hV hV_range
              (by rw [show normSq ⇑(C.penHam_isHermitian.eigenvectorBasis i) = 1 from
                vNormSq_eigenvectorBasis C.penHam_isHermitian i]; norm_num)
              (by simpa [RCLike.real_smul_eq_coe_smul] using C.penHam_isHermitian.mulVec_eigenvectorBasis i)
              (lt_trans hlt hτ)
          obtain ⟨x, hx⟩ := (hV_range _).mp hv_act
          have hUi : (Uᴴ *ᵥ z) i = 0 := by
            have h1 : (Uᴴ *ᵥ z) i = star (⇑(C.penHam_isHermitian.eigenvectorBasis i)) ⬝ᵥ z := by
              simp [U, Matrix.mulVec, dotProduct, conjTranspose_apply,
                Matrix.IsHermitian.eigenvectorUnitary_apply]
            rw [h1, ← hx, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hz, dotProduct_zero]
          rw [hUi, mul_zero]
        · simp [hlt]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdz, mulVec_zero]
    have hall : ∀ w : Fin (2 ^ n) → ℂ,
        spectralProj C.penHam_isHermitian τ *ᵥ w = (V * spectralProj hAct τ * Vᴴ) *ᵥ w := by
      intro w
      let w1 : Fin (2 ^ n) → ℂ := V *ᵥ (Vᴴ *ᵥ w)
      let w2 : Fin (2 ^ n) → ℂ := w - w1
      have hw : w = w1 + w2 := by ext k; simp [w2]
      have hw2_orth : Vᴴ *ᵥ w2 = 0 := by
        dsimp only [w2, w1]
        rw [mulVec_sub, Matrix.mulVec_mulVec, hV, one_mulVec, sub_self]
      rw [hw, mulVec_add, mulVec_add, hact_on_range (Vᴴ *ᵥ w), hact_on_orth w2 hw2_orth]
      have hr2 : (V * spectralProj hAct τ * Vᴴ) *ᵥ w2 = 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hw2_orth,
          mulVec_zero, mulVec_zero]
      rw [hr2]
    ext i j
    have h := congr_fun (hall (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using h
  -- (2) Trace identity: `Tr((V P_act Vᴴ) H_pen) = Tr(P_act (Vᴴ H_pen V)) = Tr(P_act H_act)`!
  have htr_eq : ((spectralProj C.penHam_isHermitian τ * C.penHam).trace).re =
      ((spectralProj hAct τ * H_act).trace).re := by
    rw [hproj_eq]
    have htr : ((V * spectralProj hAct τ * Vᴴ) * C.penHam).trace =
        (spectralProj hAct τ * H_act).trace := by
      calc ((V * spectralProj hAct τ * Vᴴ) * C.penHam).trace
          = (V * (spectralProj hAct τ * Vᴴ * C.penHam)).trace := by simp only [Matrix.mul_assoc]
        _ = ((spectralProj hAct τ * Vᴴ * C.penHam) * V).trace := Matrix.trace_mul_comm _ _
        _ = (spectralProj hAct τ * (Vᴴ * (C.penHam * V))).trace := by simp only [Matrix.mul_assoc]
        _ = (spectralProj hAct τ * (Vᴴ * (V * H_act))).trace := by rw [hPV]
        _ = (spectralProj hAct τ * ((Vᴴ * V) * H_act)).trace := by simp only [Matrix.mul_assoc]
        _ = (spectralProj hAct τ * H_act).trace := by rw [hV, Matrix.one_mul]
    rw [htr]
  exact ⟨hproj_eq, htr_eq, heig_class⟩

/-- **Exact Bridge to `intMatOfBonds L n C.compBonds`** (`H_raw = 4 • C.penHam - 100 M • 1`):
    Connects the exact spectrum, ground energy, low-energy spectral projector, and `Tr(Π H)`
    of the fixed-point matrix `H_int = intMatOfBonds L n C.compBonds` directly to `H_act`! -/
theorem compBonds_spectral_bridge {d_act : ℕ} (hd : 0 < d_act) (L : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin d_act) ℂ) (hV : Vᴴ * V = 1)
    (hV_range : ∀ w : Fin (2 ^ n) → ℂ, C.IsAllActive w ↔ ∃ u : Fin d_act → ℂ, V *ᵥ u = w)
    (τ_act : ℝ) (hτ : τ_act < matGroundEnergy (Vᴴ * C.ham * V) + 99) :
    let H_act := Vᴴ * C.ham * V
    let hAct : H_act.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        C.ham_isHermitian.eq, ← Matrix.mul_assoc]
    let H_int := intMatOfBonds L n C.compBonds
    let H_raw := toComplexMat L H_int
    let hRaw : H_raw.IsHermitian := toComplexMat_isHermitian L (intMatOfBonds_isSymm L n C.compBonds)
    let τ_raw : ℝ := 4 * τ_act - 100 * (C.numDiamonds : ℝ)
    matGroundEnergy H_raw = 4 * matGroundEnergy H_act - 100 * (C.numDiamonds : ℝ) ∧
    spectralProj hRaw τ_raw = V * spectralProj hAct τ_act * Vᴴ ∧
    ((spectralProj hRaw τ_raw * H_raw).trace).re =
      4 * ((spectralProj hAct τ_act * H_act).trace).re -
      100 * (C.numDiamonds : ℝ) * ((spectralProj hAct τ_act).trace).re ∧
    (∀ i : Fin (2 ^ n),
      (∃ j : Fin d_act, hRaw.eigenvalues i = 4 * hAct.eigenvalues j - 100 * (C.numDiamonds : ℝ)) ∨
      4 * (matGroundEnergy H_act + 99) - 100 * (C.numDiamonds : ℝ) ≤ hRaw.eigenvalues i) := by
  intro H_act hAct H_int H_raw hRaw τ_raw
  set cM : ℝ := 100 * (C.numDiamonds : ℝ)
  have hRaw_eq : H_raw = (4 : ℂ) • C.penHam - (cM : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
    have h := C.toComplexMat_compBonds_eq L
    exact eq_sub_of_add_eq h
  obtain ⟨hP_pen, hTr_pen, hEig_pen⟩ := C.penHam_spectralProj_eq hd V hV hV_range τ_act hτ
  -- Eigenvalue correspondence between `H_raw` and `C.penHam` via `H_raw = 4 • penHam - cM • 1`:
  have hRaw_eig_of_pen : ∀ (μ : ℝ) (w : Fin (2 ^ n) → ℂ),
      C.penHam *ᵥ w = (μ : ℂ) • w ↔ H_raw *ᵥ w = ((4 * μ - cM : ℝ) : ℂ) • w := fun μ w => by
    rw [hRaw_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_mulVec]
    constructor
    · intro h; rw [h]; ext s; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    · intro h
      ext s
      have hs := congr_fun h s
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs
      have h4 : (4 : ℂ) * ((C.penHam *ᵥ w) s - (μ : ℂ) * w s) = 0 := by
        push_cast at hs; linear_combination hs
      have h0 := (mul_eq_zero.mp h4).resolve_left (by norm_num)
      exact sub_eq_zero.mp h0
  -- (a) Ground energy:
  have hE0 : matGroundEnergy H_raw = 4 * matGroundEnergy H_act - cM := by
    rw [← C.penHam_groundEnergy_eq hd V hV hV_range]
    have hray : ∀ v : Fin (2 ^ n) → ℂ, vNormSq v = 1 →
        (star v ⬝ᵥ (H_raw *ᵥ v)).re = 4 * (star v ⬝ᵥ (C.penHam *ᵥ v)).re - cM := fun v hv1 => by
      rw [hRaw_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        Complex.sub_re, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← vNormSq_eq_re_dot, hv1, mul_one]
    obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_matGroundEnergy (by positivity : 0 < 2 ^ n) hRaw
    obtain ⟨j₀, hj₀⟩ := exists_eigenvalue_eq_matGroundEnergy (by positivity : 0 < 2 ^ n) C.penHam_isHermitian
    apply le_antisymm
    · let u : Fin (2 ^ n) → ℂ := ⇑(C.penHam_isHermitian.eigenvectorBasis j₀)
      have hu1 : vNormSq u = 1 := vNormSq_eigenvectorBasis C.penHam_isHermitian j₀
      have hge := hermFun_rayleigh_ge hRaw (f := id) (c := matGroundEnergy H_raw)
        (fun i => matGroundEnergy_le_eigenvalue hRaw i) u
      rw [hermFun_id hRaw, hu1, mul_one, hray u hu1] at hge
      have hue : (star u ⬝ᵥ (C.penHam *ᵥ u)).re = matGroundEnergy C.penHam := by
        have he : C.penHam *ᵥ u = ((C.penHam_isHermitian.eigenvalues j₀ : ℝ) : ℂ) • u := by
          simpa [u, RCLike.real_smul_eq_coe_smul] using C.penHam_isHermitian.mulVec_eigenvectorBasis j₀
        rw [he, hj₀, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, ← vNormSq_eq_re_dot, hu1, mul_one]
      linarith only [hge, hue]
    · let v : Fin (2 ^ n) → ℂ := ⇑(hRaw.eigenvectorBasis i₀)
      have hv1 : vNormSq v = 1 := vNormSq_eigenvectorBasis hRaw i₀
      have hge := hermFun_rayleigh_ge C.penHam_isHermitian (f := id) (c := matGroundEnergy C.penHam)
        (fun j => matGroundEnergy_le_eigenvalue C.penHam_isHermitian j) v
      rw [hermFun_id C.penHam_isHermitian, hv1, mul_one] at hge
      have hve : (star v ⬝ᵥ (H_raw *ᵥ v)).re = matGroundEnergy H_raw := by
        have he : H_raw *ᵥ v = ((hRaw.eigenvalues i₀ : ℝ) : ℂ) • v := by
          simpa [v, RCLike.real_smul_eq_coe_smul] using hRaw.mulVec_eigenvectorBasis i₀
        rw [he, hi₀, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, ← vNormSq_eq_re_dot, hv1, mul_one]
      have hr := hray v hv1
      linarith only [hge, hve, hr]
  -- (b) Every eigenvalue `λ_i` of `H_raw` equals `4 * μ_k - cM` for some eigenvalue `μ_k` of `C.penHam`:
  have hRaw_eig_match : ∀ i : Fin (2 ^ n), ∃ k : Fin (2 ^ n),
      hRaw.eigenvalues i = 4 * C.penHam_isHermitian.eigenvalues k - cM := by
    intro i
    let v : Fin (2 ^ n) → ℂ := ⇑(hRaw.eigenvectorBasis i)
    have hv_ns : vNormSq v = 1 := vNormSq_eigenvectorBasis hRaw i
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0] at hv_ns; simp [vNormSq] at hv_ns
    have hv_eig : H_raw *ᵥ v = ((hRaw.eigenvalues i : ℝ) : ℂ) • v := by
      simpa [v, RCLike.real_smul_eq_coe_smul] using hRaw.mulVec_eigenvectorBasis i
    let μ : ℝ := (hRaw.eigenvalues i + cM) / 4
    have hv_pen : C.penHam *ᵥ v = (μ : ℂ) • v := by
      rw [hRaw_eig_of_pen μ v]
      have hμ : 4 * μ - cM = hRaw.eigenvalues i := by dsimp only [μ]; ring
      rwa [hμ]
    by_contra hnone
    push Not at hnone
    have hzero : ∀ k : Fin (2 ^ n), star (⇑(C.penHam_isHermitian.eigenvectorBasis k)) ⬝ᵥ v = 0 := by
      intro k
      let u : Fin (2 ^ n) → ℂ := ⇑(C.penHam_isHermitian.eigenvectorBasis k)
      have hu_eig : C.penHam *ᵥ u = ((C.penHam_isHermitian.eigenvalues k : ℝ) : ℂ) • u := by
        simpa [u, RCLike.real_smul_eq_coe_smul] using C.penHam_isHermitian.mulVec_eigenvectorBasis k
      have h1 : ((C.penHam_isHermitian.eigenvalues k : ℝ) : ℂ) * (star u ⬝ᵥ v) =
          (μ : ℂ) * (star u ⬝ᵥ v) := by
        calc ((C.penHam_isHermitian.eigenvalues k : ℝ) : ℂ) * (star u ⬝ᵥ v)
            = star (((C.penHam_isHermitian.eigenvalues k : ℝ) : ℂ) • u) ⬝ᵥ v := by
                rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul]
          _ = star (C.penHam *ᵥ u) ⬝ᵥ v := by rw [hu_eig]
          _ = (star u ᵥ* C.penHamᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
          _ = star u ⬝ᵥ (C.penHam *ᵥ v) := by rw [C.penHam_isHermitian.eq, Matrix.dotProduct_mulVec]
          _ = (μ : ℂ) * (star u ⬝ᵥ v) := by rw [hv_pen, dotProduct_smul, smul_eq_mul]
      have hne_r : C.penHam_isHermitian.eigenvalues k ≠ μ := by
        intro heq; apply hnone k; rw [heq]; dsimp only [μ]; ring
      have hdiff : (((C.penHam_isHermitian.eigenvalues k : ℝ) : ℂ) - (μ : ℂ)) * (star u ⬝ᵥ v) = 0 := by
        linear_combination h1
      have hne_c : ((C.penHam_isHermitian.eigenvalues k : ℝ) : ℂ) - (μ : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]; exact hne_r
      exact (mul_eq_zero.mp hdiff).resolve_left hne_c
    set U := (C.penHam_isHermitian.eigenvectorUnitary : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    have hUv : Uᴴ *ᵥ v = 0 := by
      ext k
      simpa [U, Matrix.mulVec, dotProduct, conjTranspose_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply] using hzero k
    have hv0 : v = 0 := by
      calc v = (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *ᵥ v := (one_mulVec v).symm
        _ = (U * Uᴴ) *ᵥ v := by rw [eigUnitary_mul_star C.penHam_isHermitian]
        _ = 0 := by rw [← Matrix.mulVec_mulVec, hUv, mulVec_zero]
    exact hv_ne hv0
  -- (c) Spectral projector equality `spectralProj hRaw τ_raw = spectralProj C.penHam_isHermitian τ_act`:
  have hP_raw_eq : spectralProj hRaw τ_raw = spectralProj C.penHam_isHermitian τ_act := by
    -- Verify action on every eigenvector `u_k` of `C.penHam_isHermitian`:
    have hhermFun_eig : ∀ {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
        (f : ℝ → ℝ) (μ : ℝ) (w : Fin d → ℂ), A *ᵥ w = (μ : ℂ) • w →
        hermFun hA f *ᵥ w = ((f μ : ℝ) : ℂ) • w := by
      intro d A hA f μ w hw
      unfold hermFun
      set U := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
      have hcoeff : ∀ i : Fin d, ((hA.eigenvalues i : ℝ) : ℂ) * (Uᴴ *ᵥ w) i = (μ : ℂ) * (Uᴴ *ᵥ w) i := by
        intro i
        let u : Fin d → ℂ := ⇑(hA.eigenvectorBasis i)
        have hu_eig : A *ᵥ u = ((hA.eigenvalues i : ℝ) : ℂ) • u := by
          simpa [u, RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis i
        have hUi : (Uᴴ *ᵥ w) i = star u ⬝ᵥ w := by
          simp [U, u, Matrix.mulVec, dotProduct, conjTranspose_apply,
            Matrix.IsHermitian.eigenvectorUnitary_apply]
        rw [hUi]
        calc ((hA.eigenvalues i : ℝ) : ℂ) * (star u ⬝ᵥ w)
            = star (((hA.eigenvalues i : ℝ) : ℂ) • u) ⬝ᵥ w := by
                rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul]
          _ = star (A *ᵥ u) ⬝ᵥ w := by rw [hu_eig]
          _ = (star u ᵥ* Aᴴ) ⬝ᵥ w := by rw [Matrix.star_mulVec]
          _ = star u ⬝ᵥ (A *ᵥ w) := by rw [hA.eq, Matrix.dotProduct_mulVec]
          _ = (μ : ℂ) * (star u ⬝ᵥ w) := by rw [hw, dotProduct_smul, smul_eq_mul]
      have hdiag : Matrix.diagonal (fun i : Fin d => ((f (hA.eigenvalues i) : ℝ) : ℂ)) *ᵥ (Uᴴ *ᵥ w) =
          ((f μ : ℝ) : ℂ) • (Uᴴ *ᵥ w) := by
        ext i
        simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
        by_cases heq : hA.eigenvalues i = μ
        · rw [heq]
        · have hzero : (Uᴴ *ᵥ w) i = 0 := by
            have hd : (((hA.eigenvalues i : ℝ) : ℂ) - (μ : ℂ)) * (Uᴴ *ᵥ w) i = 0 := by
              linear_combination hcoeff i
            have hne : ((hA.eigenvalues i : ℝ) : ℂ) - (μ : ℂ) ≠ 0 := by
              rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]; exact heq
            exact (mul_eq_zero.mp hd).resolve_left hne
          rw [hzero, mul_zero, mul_zero]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec, eigUnitary_mul_star hA, one_mulVec]
    have hon_eig : ∀ k : Fin (2 ^ n),
        spectralProj hRaw τ_raw *ᵥ ⇑(C.penHam_isHermitian.eigenvectorBasis k) =
        spectralProj C.penHam_isHermitian τ_act *ᵥ ⇑(C.penHam_isHermitian.eigenvectorBasis k) := by
      intro k
      let u : Fin (2 ^ n) → ℂ := ⇑(C.penHam_isHermitian.eigenvectorBasis k)
      have hu_pen : C.penHam *ᵥ u = ((C.penHam_isHermitian.eigenvalues k : ℝ) : ℂ) • u := by
        simpa [u, RCLike.real_smul_eq_coe_smul] using C.penHam_isHermitian.mulVec_eigenvectorBasis k
      have hu_raw : H_raw *ᵥ u = ((4 * C.penHam_isHermitian.eigenvalues k - cM : ℝ) : ℂ) • u :=
        (hRaw_eig_of_pen _ u).mp hu_pen
      rw [spectralProj, spectralProj, hhermFun_eig hRaw _ _ u hu_raw,
        hhermFun_eig C.penHam_isHermitian _ _ u hu_pen]
      have hiff : 4 * C.penHam_isHermitian.eigenvalues k - cM < τ_raw ↔
          C.penHam_isHermitian.eigenvalues k < τ_act := by
        dsimp only [τ_raw, cM]; constructor <;> intro h <;> linarith only [h]
      simp only [hiff]
    set U := (C.penHam_isHermitian.eigenvectorUnitary : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    have hall : ∀ w : Fin (2 ^ n) → ℂ,
        spectralProj hRaw τ_raw *ᵥ w = spectralProj C.penHam_isHermitian τ_act *ᵥ w := by
      intro w
      have hw_exp : w = ∑ k : Fin (2 ^ n), ((Uᴴ *ᵥ w) k) • ⇑(C.penHam_isHermitian.eigenvectorBasis k) := by
        ext r
        have h1 : w r = ((U * Uᴴ) *ᵥ w) r := by rw [eigUnitary_mul_star C.penHam_isHermitian, one_mulVec]
        rw [h1, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U,
          Matrix.IsHermitian.eigenvectorUnitary_apply]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hw_exp, Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hon_eig k]
    ext i j
    have h := congr_fun (hall (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using h
  -- (d) Trace identity:
  have hTr_raw : ((spectralProj hRaw τ_raw * H_raw).trace).re =
      4 * ((spectralProj hAct τ_act * H_act).trace).re - cM * ((spectralProj hAct τ_act).trace).re := by
    rw [hP_raw_eq, hRaw_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      Complex.sub_re, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hTr_pen]
    have htrP : (spectralProj C.penHam_isHermitian τ_act).trace = (spectralProj hAct τ_act).trace := by
      rw [hP_pen, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
    rw [htrP]
  -- (e) Eigenvalues of `H_raw`:
  have hEig_raw : ∀ i : Fin (2 ^ n),
      (∃ j : Fin d_act, hRaw.eigenvalues i = 4 * hAct.eigenvalues j - cM) ∨
      4 * (matGroundEnergy H_act + 99) - cM ≤ hRaw.eigenvalues i := by
    intro i
    obtain ⟨k, hk⟩ := hRaw_eig_match i
    rcases hEig_pen k with ⟨j, hj⟩ | hge
    · exact Or.inl ⟨j, by rw [hk, hj]⟩
    · exact Or.inr (by linarith only [hk, hge])
  exact ⟨hE0, hP_raw_eq.trans hP_pen, hTr_raw, hEig_raw⟩

end DWComponent

end ActivePenalty

/-! ## Section 3: Pure Fixed-Point Component Evaluator & Spectral Error Bounds -/

section PureEval

/-- Pure fixed-point spectral evaluator for a bond list on `n` qubits:
    returns `(e0_raw, trHP_raw)` where:
    - `e0_raw = bisectGroundEnergy L p S_b T M_nat δ_int H_int` (at scale `2^L`),
    - `τ_int = e0_raw + τ_off_int`,
    - `P_int = approxSpectralProj L p S_p τ_int H_int`,
    - `trHP_raw = intMatFrobInner P_int H_int` (at scale `2^{2L}`). -/
def evalCompRaw (L p S_b S_p T M_nat δ_int : ℕ) (τ_off_int : ℤ) (n : ℕ)
    (bonds : List (ℕ × ℕ × ℤ)) : ℤ × ℤ :=
  let H_int := intMatOfBonds L n bonds
  let e0_raw := bisectGroundEnergy L p S_b T M_nat δ_int H_int
  let τ_int := e0_raw + τ_off_int
  let P_int := approxSpectralProj L p S_p τ_int H_int
  let trHP_raw := intMatFrobInner P_int H_int
  (e0_raw, trHP_raw)

/-- **Uniform `nsIter` Entry Bound Helper** for both bisection and projector stages:
    Whenever `opNormBound (H - τ I) (2^p)` and `6^S * (4 d / 2^L) ≤ 1/2`, every Newton–Schulz
    iterate `j ≤ S` has all integer entries bounded by `2 * 2^L`! -/
lemma shifted_nsIter_natAbs_le {d : ℕ} (L p S : ℕ) (τ_int : ℤ) {H_int : IntMat d}
    (hH_sym : IsSymmIntMat H_int)
    (hscale : opNormBound
      (toComplexMat L H_int - (((τ_int : ℝ) / (2 : ℝ) ^ L : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
      ((2 : ℝ) ^ p))
    (hL_small : (6 : ℝ) ^ S * (4 * (d : ℝ) / (2 : ℝ) ^ L) ≤ 1 / 2) :
    ∀ j ≤ S, ∀ i k : Fin d,
      (nsIter L j (intMatShift p (intMatSub H_int (intMatScalar d τ_int))) i k).natAbs ≤ 2 * 2 ^ L := by
  have hH := toComplexMat_isHermitian L hH_sym
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := pow_pos (by norm_num) p
  set τ : ℝ := (τ_int : ℝ) / (2 : ℝ) ^ L
  set A : Matrix (Fin d) (Fin d) ℂ :=
    Complex.ofReal ((2 : ℝ) ^ p)⁻¹ • (toComplexMat L H_int - (τ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
  have hAh : A.IsHermitian := by
    dsimp only [A]
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sub, hH.eq, conjTranspose_smul,
      conjTranspose_one]
    simp only [RCLike.star_def, Complex.conj_ofReal]
  have hA1 : opNormBound A 1 := by
    have h := opNormBound_smul_real_abs (((2 : ℝ) ^ p)⁻¹) hscale
    rw [abs_of_pos (inv_pos.mpr h2p_pos), inv_mul_cancel₀ (ne_of_gt h2p_pos)] at h
    exact h
  set A_int := intMatShift p (intMatSub H_int (intMatScalar d τ_int))
  have hA_int_sym : IsSymmIntMat A_int :=
    isSymm_intMatShift p (isSymm_intMatSub hH_sym (isSymm_intMatScalar τ_int))
  have hA_int_err : opNormBound (toComplexMat L A_int - A) ((d : ℝ) / (2 : ℝ) ^ L) := by
    have hsub : toComplexMat L (intMatSub H_int (intMatScalar d τ_int)) =
        toComplexMat L H_int - (τ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [toComplexMat_sub, toComplexMat_scalar]
    have h := opNormBound_intMatShift L p (intMatSub H_int (intMatScalar d τ_int))
    rwa [hsub] at h
  have hsmall : (6 : ℝ) ^ S * ((d : ℝ) / (2 : ℝ) ^ L + 3 * (d : ℝ) / (2 : ℝ) ^ L) ≤ 1 / 2 := by
    have heq : (d : ℝ) / (2 : ℝ) ^ L + 3 * (d : ℝ) / (2 : ℝ) ^ L = 4 * (d : ℝ) / (2 : ℝ) ^ L := by ring
    rwa [heq]
  exact nsIter_entry_bound L S hAh hA1 hA_int_sym hA_int_err hsmall

/-- **Master Component Spectral Approximation Theorem (`evalCompRaw_spec`)**:
    Given ANY diamond-wire component `C : DWComponent n` with all-active restriction
    `H_act = Vᴴ * C.ham * V` having:
    - ground energy `E₀ = matGroundEnergy H_act`,
    - low-energy cluster of dimension `r_low > 0` inside `[E₀, E₀ + ε_low]`,
    - spectral gap `g` (`0 < g ≤ 99`) above `E₀` (`∀ j, μ_j ≤ E₀ + ε_low ∨ E₀ + g ≤ μ_j`),
    `evalCompRaw` approximates BOTH `E₀` and the low-energy mean
    `z̄ = ((spectralProj hAct (E₀ + g / 2) * H_act).trace).re / r_low` with unconditional
    explicit error bounds, AND establishes the `nsIter` entry bounds needed by `progEvalCompSpec`! -/
theorem evalCompRaw_spec {n d_act : ℕ} (hd_act : 0 < d_act) (C : DWComponent n)
    (V : Matrix (Fin (2 ^ n)) (Fin d_act) ℂ) (hV : Vᴴ * V = 1)
    (hV_range : ∀ w : Fin (2 ^ n) → ℂ, C.IsAllActive w ↔ ∃ u : Fin d_act → ℂ, V *ᵥ u = w)
    {ε_low g : ℝ} (hε_nn : 0 ≤ ε_low) (hε_lt : ε_low < g / 2) (hg_le : g ≤ 99)
    {r_low : ℕ} (hr_pos : 0 < r_low)
    (L p k_gap_b S₂_b B_tr T k_gap_p S₂_p B_proj M_nat δ_int : ℕ) (τ_off_int : ℤ)
    (hAct_spec :
      let H_act := Vᴴ * C.ham * V
      let hAct : H_act.IsHermitian := by
        rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          C.ham_isHermitian.eq, ← Matrix.mul_assoc]
      (∀ j : Fin d_act, hAct.eigenvalues j ≤ matGroundEnergy H_act + ε_low ∨
        matGroundEnergy H_act + g ≤ hAct.eigenvalues j) ∧
      ((spectralProj hAct (matGroundEnergy H_act + g / 2)).trace).re = (r_low : ℝ))
    (hM : 3 * bondsAbsWeight C.compBonds ≤ M_nat)
    (hp : 4 * (M_nat : ℝ) ≤ (2 : ℝ) ^ p)
    (hτ_off_abs : |(τ_off_int : ℝ) / (2 : ℝ) ^ L| ≤ (M_nat : ℝ))
    -- Bisection hypotheses:
    (hgap_b : (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_gap_b ≤ (δ_int : ℝ) / (2 : ℝ) ^ L)
    (hS₂_b : 3 * B_tr ≤ 2 ^ S₂_b)
    (hB_tr : ((2 ^ n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ B_tr ≤ 1 / 4)
    (hL_b : ((2 ^ n : ℕ) : ℝ) *
      ((6 : ℝ) ^ (4 * k_gap_b + S₂_b) * (4 * ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ L)) ≤ 1 / 4)
    -- Projector hypotheses:
    (hS₂_p : 3 * (B_proj + 2) ≤ 2 ^ S₂_p)
    (hL_p1 : (6 : ℝ) ^ (4 * k_gap_p + S₂_p) * (4 * ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ L) ≤
      (2 : ℝ)⁻¹ ^ (B_proj + 1))
    (hL_p2 : ((2 ^ n : ℕ) : ℝ) / (2 : ℝ) ^ L ≤ (2 : ℝ)⁻¹ ^ (B_proj + 2))
    -- Gap clearance for shifted threshold `τ_int = e0_raw + τ_off_int`:
    (hτ_lo : 4 * ε_low +
      4 * ((M_nat : ℝ) / (2 : ℝ) ^ T + ((δ_int : ℝ) + 2) / (2 : ℝ) ^ L) +
      (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_gap_p ≤ (τ_off_int : ℝ) / (2 : ℝ) ^ L)
    (hτ_hi : (τ_off_int : ℝ) / (2 : ℝ) ^ L +
      4 * ((M_nat : ℝ) / (2 : ℝ) ^ T + ((δ_int : ℝ) + 2) / (2 : ℝ) ^ L) +
      (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_gap_p ≤ 4 * g) :
    let H_act := Vᴴ * C.ham * V
    let hAct : H_act.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        C.ham_isHermitian.eq, ← Matrix.mul_assoc]
    let E₀ := matGroundEnergy H_act
    let z_bar := ((spectralProj hAct (E₀ + g / 2) * H_act).trace).re / (r_low : ℝ)
    let res := evalCompRaw L p (4 * k_gap_b + S₂_b) (4 * k_gap_p + S₂_p) T M_nat δ_int τ_off_int n C.compBonds
    let η_b := (M_nat : ℝ) / (2 : ℝ) ^ T + ((δ_int : ℝ) + 2) / (2 : ℝ) ^ L
    |((res.1 : ℝ) / (2 : ℝ) ^ L + 100 * (C.numDiamonds : ℝ)) / 4 - E₀| ≤ η_b / 4 ∧
    |((res.2 : ℝ) / ((2 : ℝ) ^ (2 * L) * (r_low : ℝ)) + 100 * (C.numDiamonds : ℝ)) / 4 - z_bar| ≤
      ((2 ^ n : ℕ) : ℝ) * (M_nat : ℝ) * (2 : ℝ)⁻¹ ^ B_proj / (4 * (r_low : ℝ)) ∧
    |((res.1 : ℝ) / (2 : ℝ) ^ L) - (4 * E₀ - 100 * (C.numDiamonds : ℝ))| ≤ η_b ∧
    |((res.2 : ℝ) / ((2 : ℝ) ^ (2 * L) * (r_low : ℝ))) - (4 * z_bar - 100 * (C.numDiamonds : ℝ))| ≤
      ((2 ^ n : ℕ) : ℝ) * (M_nat : ℝ) * (2 : ℝ)⁻¹ ^ B_proj / (r_low : ℝ) := by
  intro H_act hAct E₀ z_bar res η_b
  have hd_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := pow_pos (by norm_num) L
  have hr_rpos : (0 : ℝ) < (r_low : ℝ) := Nat.cast_pos.mpr hr_pos
  set H_int := intMatOfBonds L n C.compBonds
  set H_raw := toComplexMat L H_int
  have hH_sym : IsSymmIntMat H_int := intMatOfBonds_isSymm L n C.compBonds
  have hRaw : H_raw.IsHermitian := toComplexMat_isHermitian L hH_sym
  have hH_bound : opNormBound H_raw (M_nat : ℝ) :=
    opNormBound_mono (opNormBound_intMatOfBonds C.compBonds C.compBonds_valid) (by exact_mod_cast hM)
  have hM_nn : (0 : ℝ) ≤ (M_nat : ℝ) := Nat.cast_nonneg M_nat
  have hp2 : 2 * (M_nat : ℝ) ≤ (2 : ℝ) ^ p := by linarith only [hp, hM_nn]
  -- 1. Bisection accuracy on `H_raw`:
  set S_b := 4 * k_gap_b + S₂_b
  set S_p := 4 * k_gap_p + S₂_p
  set e0_raw := bisectGroundEnergy L p S_b T M_nat δ_int H_int
  have hbis := bisectGroundEnergy_error hd_pos L p k_gap_b S₂_b B_tr T M_nat δ_int hH_sym
    hH_bound hp2 hgap_b hS₂_b hB_tr hL_b
  -- 2. Connect `matGroundEnergy H_raw` to `4 * E₀ - 100 * M`:
  set τ_int : ℤ := e0_raw + τ_off_int
  set τ_raw : ℝ := (τ_int : ℝ) / (2 : ℝ) ^ L
  set cM : ℝ := 100 * (C.numDiamonds : ℝ)
  set τ_act : ℝ := (τ_raw + cM) / 4
  have hη_nn : 0 ≤ η_b := by dsimp only [η_b]; positivity
  have hgap_p_pos : (0 : ℝ) < (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_gap_p := by positivity
  -- First get `E_0(H_raw) = 4 * E_0 - cM` (using dummy `τ_act = E_0` < `E_0 + 99`):
  have hE0_raw : matGroundEnergy H_raw = 4 * E₀ - cM :=
    (C.compBonds_spectral_bridge hd_act L V hV hV_range E₀ (by linarith)).1
  have he0_err : |(e0_raw : ℝ) / (2 : ℝ) ^ L - (4 * E₀ - cM)| ≤ η_b := by
    rw [← hE0_raw]; exact hbis
  have hτ_raw_eq : τ_raw = (e0_raw : ℝ) / (2 : ℝ) ^ L + (τ_off_int : ℝ) / (2 : ℝ) ^ L := by
    dsimp only [τ_raw, τ_int]; push_cast; ring
  have hτ_act_lo : E₀ + ε_low + (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_gap_p / 4 ≤ τ_act := by
    have h1 := (abs_le.mp he0_err).1
    dsimp only [τ_act]; rw [hτ_raw_eq]; linarith only [h1, hτ_lo, hη_nn]
  have hτ_act_hi : τ_act + (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_gap_p / 4 ≤ E₀ + g := by
    have h2 := (abs_le.mp he0_err).2
    dsimp only [τ_act]; rw [hτ_raw_eq]; linarith only [h2, hτ_hi, hη_nn]
  have hτ_lt99 : τ_act < E₀ + 99 := by linarith only [hτ_act_hi, hg_le, hgap_p_pos]
  -- 3. Apply `compBonds_spectral_bridge` at `τ_act`:
  obtain ⟨_, hP_eq, hTr_eq, hEig_raw⟩ := C.compBonds_spectral_bridge hd_act L V hV hV_range τ_act hτ_lt99
  have hτ_raw_4 : 4 * τ_act - cM = τ_raw := by dsimp only [τ_act]; ring
  rw [hτ_raw_4] at hP_eq hTr_eq
  -- 4. Spectral projector of `H_act` is identical at `τ_act` and `E₀ + g / 2`:
  have hP_act_eq : spectralProj hAct τ_act = spectralProj hAct (E₀ + g / 2) := by
    unfold spectralProj
    refine hermFun_congr hAct fun j => ?_
    rcases hAct_spec.1 j with hlo | hhi
    · have h1 : hAct.eigenvalues j < τ_act := by linarith only [hlo, hτ_act_lo, hgap_p_pos]
      have h2 : hAct.eigenvalues j < E₀ + g / 2 := by linarith only [hlo, hε_lt]
      simp [h1, h2]
    · have h1 : ¬ hAct.eigenvalues j < τ_act := by linarith only [hhi, hτ_act_hi, hgap_p_pos]
      have h2 : ¬ hAct.eigenvalues j < E₀ + g / 2 := by linarith only [hhi, hε_lt, hε_nn]
      simp [h1, h2]
  -- 5. Verify hypotheses of `opNormBound_approxSpectralProj` for `H_int`, `τ_int`:
  have he0_abs : |(e0_raw : ℝ) / (2 : ℝ) ^ L| ≤ (M_nat : ℝ) := by
    have hbr := bisectGroundEnergyBracket_natAbs_le L p S_b T M_nat δ_int H_int
    have hmid_na : e0_raw.natAbs ≤ M_nat * 2 ^ L := by
      dsimp only [e0_raw, bisectGroundEnergy, bisectGroundEnergyBracket]
      rw [div2Pow_one_natAbs_le]
      have hsum := Int.natAbs_add_le
        ((bisectStep L p S_b δ_int H_int)^[T] (-((M_nat : ℤ) * (2 : ℤ) ^ L), (M_nat : ℤ) * (2 : ℤ) ^ L)).1
        ((bisectStep L p S_b δ_int H_int)^[T] (-((M_nat : ℤ) * (2 : ℤ) ^ L), (M_nat : ℤ) * (2 : ℤ) ^ L)).2
      omega
    have hmid_r : |(e0_raw : ℝ)| ≤ (M_nat : ℝ) * (2 : ℝ) ^ L := by
      have h1 : (e0_raw.natAbs : ℝ) ≤ ((M_nat * 2 ^ L : ℕ) : ℝ) := by exact_mod_cast hmid_na
      have h2 : |(e0_raw : ℝ)| = (e0_raw.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [h2]; simpa [Nat.cast_mul, Nat.cast_pow] using h1
    rw [abs_div, abs_of_pos h2L_pos, div_le_iff₀ h2L_pos]; exact hmid_r
  have hscale_p : opNormBound (H_raw - (τ_raw : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
      ((2 : ℝ) ^ p) := by
    have hτ_abs : |τ_raw| ≤ 2 * (M_nat : ℝ) := by
      rw [hτ_raw_eq]
      exact (abs_add_le _ _).trans (by linarith only [he0_abs, hτ_off_abs])
    have hτ_op : opNormBound ((τ_raw : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) (2 * (M_nat : ℝ)) := by
      have h1 : opNormBound (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) 1 := ⟨zero_le_one, fun v => by simp⟩
      have h2 := opNormBound_smul_real_abs τ_raw h1
      rw [mul_one] at h2
      exact opNormBound_mono h2 hτ_abs
    have hneg : opNormBound (-((τ_raw : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))) (2 * (M_nat : ℝ)) := by
      refine ⟨by linarith only [hM_nn], fun v => ?_⟩
      have h := hτ_op.2 v
      simpa [Matrix.neg_mulVec, vNormSq] using h
    rw [sub_eq_add_neg]
    exact opNormBound_mono (opNormBound_add hH_bound hneg) (by linarith only [hp, hM_nn])
  have hgap_raw : ∀ i : Fin (2 ^ n),
      (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_gap_p ≤ |hRaw.eigenvalues i - τ_raw| := by
    intro i
    rcases hEig_raw i with ⟨j, hj⟩ | hge99
    · rcases hAct_spec.1 j with hlo | hhi
      · have hle : hRaw.eigenvalues i ≤ τ_raw - (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_gap_p := by
          dsimp only [τ_act] at hτ_act_lo; linarith only [hj, hlo, hτ_act_lo]
        rw [abs_of_neg (by linarith only [hle, hgap_p_pos])]; linarith only [hle]
      · have hge : τ_raw + (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_gap_p ≤ hRaw.eigenvalues i := by
          dsimp only [τ_act] at hτ_act_hi; linarith only [hj, hhi, hτ_act_hi]
        rw [abs_of_pos (by linarith only [hge, hgap_p_pos])]; linarith only [hge]
    · have hge : τ_raw + (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_gap_p ≤ hRaw.eigenvalues i := by
        dsimp only [τ_act] at hτ_act_hi; linarith only [hge99, hτ_act_hi, hg_le]
      rw [abs_of_pos (by linarith only [hge, hgap_p_pos])]; linarith only [hge]
  have hP_approx := opNormBound_approxSpectralProj L p k_gap_p S₂_p B_proj τ_int hH_sym
    hscale_p hgap_raw hS₂_p hL_p1 hL_p2
  -- 6. Bound `|trHP_raw / 2^{2L} - ((spectralProj hRaw τ_raw * H_raw).trace).re|`:
  set P_int := approxSpectralProj L p S_p τ_int H_int
  have hprod_err : opNormBound ((toComplexMat L P_int - spectralProj hRaw τ_raw) * H_raw)
      ((2 : ℝ)⁻¹ ^ B_proj * (M_nat : ℝ)) :=
    opNormBound_mul hP_approx hH_bound
  have htr_err : |((intMatFrobInner P_int H_int : ℝ) / (2 : ℝ) ^ (2 * L)) -
      ((spectralProj hRaw τ_raw * H_raw).trace).re| ≤
      ((2 ^ n : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ B_proj * (M_nat : ℝ)) := by
    rw [intMatFrobInner_eq L P_int H_int]
    have hdiff : ((toComplexMat L P_int * H_raw).trace).re - ((spectralProj hRaw τ_raw * H_raw).trace).re =
        (((toComplexMat L P_int - spectralProj hRaw τ_raw) * H_raw).trace).re := by
      rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    rw [hdiff]
    exact trace_re_abs_le_of_opNormBound hprod_err
  -- 7. Translate `((spectralProj hRaw τ_raw * H_raw).trace).re` to `r_low * (4 * z_bar - cM)`:
  have hTr_exact : ((spectralProj hRaw τ_raw * H_raw).trace).re =
      (r_low : ℝ) * (4 * z_bar - cM) := by
    rw [hTr_eq, hP_act_eq, hAct_spec.2]
    dsimp only [z_bar, H_act, cM]
    field_simp [ne_of_gt hr_rpos]
  have htr_div : |((intMatFrobInner P_int H_int : ℝ) / ((2 : ℝ) ^ (2 * L) * (r_low : ℝ))) -
      (4 * z_bar - cM)| ≤
      ((2 ^ n : ℕ) : ℝ) * (M_nat : ℝ) * (2 : ℝ)⁻¹ ^ B_proj / (r_low : ℝ) := by
    have hlhs : ((intMatFrobInner P_int H_int : ℝ) / ((2 : ℝ) ^ (2 * L) * (r_low : ℝ))) - (4 * z_bar - cM) =
        (((intMatFrobInner P_int H_int : ℝ) / (2 : ℝ) ^ (2 * L)) -
          ((spectralProj hRaw τ_raw * H_raw).trace).re) / (r_low : ℝ) := by
      rw [hTr_exact]; field_simp [ne_of_gt hr_rpos]
    rw [hlhs, abs_div, abs_of_pos hr_rpos]
    have h1 := div_le_div_of_nonneg_right htr_err (le_of_lt hr_rpos)
    have h2 : ((2 ^ n : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ B_proj * (M_nat : ℝ)) / (r_low : ℝ) =
        ((2 ^ n : ℕ) : ℝ) * (M_nat : ℝ) * (2 : ℝ)⁻¹ ^ B_proj / (r_low : ℝ) := by ring
    rwa [h2] at h1
  -- 8. Package all four output inequalities!
  change |((e0_raw : ℝ) / (2 : ℝ) ^ L + cM) / 4 - E₀| ≤ η_b / 4 ∧
    |((intMatFrobInner P_int H_int : ℝ) / ((2 : ℝ) ^ (2 * L) * (r_low : ℝ)) + cM) / 4 - z_bar| ≤
      ((2 ^ n : ℕ) : ℝ) * (M_nat : ℝ) * (2 : ℝ)⁻¹ ^ B_proj / (4 * (r_low : ℝ)) ∧
    |((e0_raw : ℝ) / (2 : ℝ) ^ L) - (4 * E₀ - cM)| ≤ η_b ∧
    |((intMatFrobInner P_int H_int : ℝ) / ((2 : ℝ) ^ (2 * L) * (r_low : ℝ))) - (4 * z_bar - cM)| ≤
      ((2 ^ n : ℕ) : ℝ) * (M_nat : ℝ) * (2 : ℝ)⁻¹ ^ B_proj / (r_low : ℝ)
  refine ⟨?_, ?_, he0_err, htr_div⟩
  · have h1 : ((e0_raw : ℝ) / (2 : ℝ) ^ L + cM) / 4 - E₀ =
        ((e0_raw : ℝ) / (2 : ℝ) ^ L - (4 * E₀ - cM)) / 4 := by ring
    rw [h1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right he0_err (by norm_num)
  · have h2 : ((intMatFrobInner P_int H_int : ℝ) / ((2 : ℝ) ^ (2 * L) * (r_low : ℝ)) + cM) / 4 - z_bar =
        (((intMatFrobInner P_int H_int : ℝ) / ((2 : ℝ) ^ (2 * L) * (r_low : ℝ))) - (4 * z_bar - cM)) / 4 := by ring
    rw [h2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hdiv := div_le_div_of_nonneg_right htr_div (by norm_num : (0 : ℝ) ≤ 4)
    have hmul : ((2 ^ n : ℕ) : ℝ) * (M_nat : ℝ) * (2 : ℝ)⁻¹ ^ B_proj / (r_low : ℝ) / 4 =
        ((2 ^ n : ℕ) : ℝ) * (M_nat : ℝ) * (2 : ℝ)⁻¹ ^ B_proj / (4 * (r_low : ℝ)) := by ring
    rwa [hmul] at hdiv

/-- **Isolated-Pair Coupling Extraction (`evalPairCoupling_spec`)**:
    For an isolated pair (`r_low = 4`) whose 4 low states consist of 1 singlet `E_s` and
    3 degenerate triplets `E_t`, with coupling `J = E_t - E_s`:
    - `E₀ = min E_s E_t` and `z_bar = (E_s + 3 * E_t) / 4`;
    - If `0 ≤ J` (`m` even): `J = (4 * (z_bar - E₀)) / 3`, extracted directly from `(e0_raw, trHP_raw)`
      with the `100 M` offset cancelling identically!
    - If `J ≤ 0` (`m` odd): `J = 4 * (E₀ - z_bar)`, extracted directly from `(e0_raw, trHP_raw)`! -/
theorem evalPairCoupling_bounds {e0_r tr4_r cM E_s E_t err_e err_z : ℝ}
    (he0 : |e0_r - (4 * min E_s E_t - cM)| ≤ err_e)
    (hz : |tr4_r - (4 * ((E_s + 3 * E_t) / 4) - cM)| ≤ err_z) :
    (0 ≤ E_t - E_s → |(tr4_r - e0_r) / 3 - (E_t - E_s)| ≤ (err_z + err_e) / 3) ∧
    (E_t - E_s ≤ 0 → |(e0_r - tr4_r) - (E_t - E_s)| ≤ err_e + err_z) := by
  constructor
  · intro hge
    have hmin : min E_s E_t = E_s := min_eq_left (by linarith only [hge])
    rw [hmin] at he0
    have hsub : (tr4_r - e0_r) / 3 - (E_t - E_s) =
        ((tr4_r - (4 * ((E_s + 3 * E_t) / 4) - cM)) - (e0_r - (4 * E_s - cM))) / 3 := by ring
    rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hz he0)) (by norm_num)
  · intro hle
    have hmin : min E_s E_t = E_t := min_eq_right (by linarith only [hle])
    rw [hmin] at he0
    have hsub : (e0_r - tr4_r) - (E_t - E_s) =
        (e0_r - (4 * E_t - cM)) - (tr4_r - (4 * ((E_s + 3 * E_t) / 4) - cM)) := by ring
    rw [hsub]
    exact (abs_sub _ _).trans (add_le_add he0 hz)

end PureEval

/-! ## Section 4: Verified Dynamic `PolyRAM` Subroutines (`progBuildBondMat`, `progEvalCompSpec`) -/

section CompEvalRAM

private lemma le_28_36_dw : 28 ≤ 36 := by decide
private lemma le_28_53_dw : 28 ≤ 53 := by decide
private lemma le_31_53_dw : 31 ≤ 53 := by decide
private lemma le_36_53_dw : 36 ≤ 53 := by decide
private lemma le_48_53_dw : 48 ≤ 53 := by decide

abbrev emb28_36_dw : Fin 28 → Fin 36 := embCast le_28_36_dw
abbrev emb28_53_dw : Fin 28 → Fin 53 := embCast le_28_53_dw
abbrev emb31_53_dw : Fin 31 → Fin 53 := embCast le_31_53_dw
abbrev emb36_53_dw : Fin 36 → Fin 53 := embCast le_36_53_dw
abbrev emb48_53_dw : Fin 48 → Fin 53 := embCast le_48_53_dw

/-! ### Part 4a: Dynamic Bond-List Matrix Builder (`progBuildBondMat : RAMProg 36`) -/

/-- Memory representation of a bond list `bonds` starting at `baseBonds` (3 words per bond:
    `2^{u_k}`, `2^{v_k}`, `encInt (c_k * 2^L)`). -/
def BondsAt (mem : List ℕ) (baseBonds L : ℕ) (bonds : List (ℕ × ℕ × ℤ)) : Prop :=
  ∀ (k : ℕ) (hk : k < bonds.length),
    let e := bonds[k]'hk
    memRead mem (baseBonds + 3 * k) = 2 ^ e.1 ∧
    memRead mem (baseBonds + 3 * k + 1) = 2 ^ e.2.1 ∧
    memRead mem (baseBonds + 3 * k + 2) = encInt (e.2.2 * (2 : ℤ) ^ L)

abbrev rBM_NumBonds : Fin 36 := 28
abbrev rBM_Idx : Fin 36 := 29
abbrev rBM_Cond : Fin 36 := 30
abbrev rBM_Ptr : Fin 36 := 31
abbrev rBM_One : Fin 36 := 32

/-- Single fixed `RAMProg 36` building `intMatOfBonds L n bonds` at `baseH` from a dynamic array
    of `numBonds` bonds stored at `rBM_Ptr = baseBonds`:
    Entry registers:
    - `emb28_36_dw rD = 2^n`, `emb28_36_dw rBaseOut = baseH`,
    - `rBM_NumBonds = bonds.length`, `rBM_Ptr = baseBonds`. -/
def progBuildBondMat : RAMProg 36 :=
  seqList [
    mapRegs emb28_36_dw progMatZero,
    .setConst rBM_One 1,
    forLoop rBM_Idx rBM_NumBonds rBM_Cond (seqList [
      .loadArr rBM_Ptr (emb28_36_dw rPow),
      .add rBM_Ptr rBM_One rBM_Ptr,
      .loadArr rBM_Ptr (emb28_36_dw rBaseA),
      .add rBM_Ptr rBM_One rBM_Ptr,
      .loadArr rBM_Ptr (emb28_36_dw rScale),
      .add rBM_Ptr rBM_One rBM_Ptr,
      mapRegs emb28_36_dw progAddHeisBond
    ])
  ]

/-- Verified execution of `progBuildBondMat` in `O(d² + m * d)` RAM steps. -/
theorem progBuildBondMat_execIn {L n baseH baseBonds B M : ℕ}
    {bonds : List (ℕ × ℕ × ℤ)} {s : RAMState 36}
    (hval : ValidBonds n bonds)
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B)
    (hdB : (bitsOfNat (2 ^ n)).length ≤ B)
    (hmB : (bitsOfNat bonds.length).length ≤ B)
    (hD : s.regs (emb28_36_dw rD) = 2 ^ n)
    (hBH : s.regs (emb28_36_dw rBaseOut) = baseH)
    (hNum : s.regs rBM_NumBonds = bonds.length)
    (hPtr : s.regs rBM_Ptr = baseBonds)
    (hBonds : BondsAt s.mem baseBonds L bonds)
    (hdisj : baseH + 2 ^ n * 2 ^ n ≤ baseBonds ∨ baseBonds + 3 * bonds.length ≤ baseH)
    (hHB : baseH + 2 ^ n * 2 ^ n < 2 ^ B) (hHM : baseH + 2 ^ n * 2 ^ n ≤ M)
    (hPtrB : baseBonds + 3 * bonds.length < 2 ^ B)
    (hVB : 2 * (2 * bondsAbsWeight bonds * 2 ^ L) + 1 < 2 ^ B) :
    let d := 2 ^ n
    let totSteps := (d * (d * 9 + 7) + 3) + 1 + (bonds.length * ((d * 84 + 9) + 4) + 3)
    ∃ s' : RAMState 36,
      progBuildBondMat.ExecIn s s' totSteps B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseH (2 ^ n) (intMatOfBonds L n bonds) ∧
      MemAgreeOutside s.mem s'.mem baseH (baseH + 2 ^ n * 2 ^ n) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro d totSteps
  -- 1. Zero out `baseH`:
  obtain ⟨m0, hm0_ex, bdm0, hm0_zero, hm0_ag, hm0_lo, hm0_in, hm0_ou⟩ :=
    progMatZero_execIn (projCast_bounded le_28_36_dw hs_bd) (by omega) hdB hD hBH hHB hHM
  obtain ⟨s0, hs0_ex, bds0, hs0_lo, hs0_hi, hs0_m, hs0_i, hs0_o⟩ :=
    mapRegs_execIn_cast_ex le_28_36_dw hs_bd bdm0 hm0_ex
  have h1_len : (bitsOfNat 1).length ≤ B := by simp [bitsOfNat]; omega
  let s1 := s0.setReg rBM_One 1
  have hs1_ex : (RAMProg.setConst rBM_One 1).ExecIn s0 s1 1 B M := execIn_setConst bds0 h1_len
  have bds1 : s1.Bounded B M := bds0.setReg h1_len
  -- 2. Loop over `k = 0 .. bonds.length - 1`:
  let prefixMat : ℕ → IntMat (2 ^ n) := fun k =>
    (bonds.take k).foldl (fun A e => intMatAddHeisBond n e.1 e.2.1 (e.2.2 * (2 : ℤ) ^ L) A)
      (intMatZero (2 ^ n))
  have htake_wt : ∀ k ≤ bonds.length, bondsAbsWeight (bonds.take k) ≤ bondsAbsWeight bonds := by
    intro k hk
    have hsplit : bonds = bonds.take k ++ bonds.drop k := (List.take_append_drop k bonds).symm
    have hsum : bondsAbsWeight bonds = bondsAbsWeight (bonds.take k) + bondsAbsWeight (bonds.drop k) := by
      conv_lhs => rw [hsplit]
      simp [bondsAbsWeight]
    omega
  have hprefix_V : ∀ k ≤ bonds.length, ∀ i j : Fin (2 ^ n),
      (prefixMat k i j).natAbs ≤ 2 * bondsAbsWeight (bonds.take k) * 2 ^ L := fun k _ i j =>
    intMatOfBonds_natAbs_le L n (bonds.take k) i j
  let Inv : ℕ → RAMState 36 → Prop := fun k u =>
    u.Bounded B M ∧
    u.regs rBM_Idx = k ∧ u.regs rBM_NumBonds = bonds.length ∧
    u.regs rBM_Cond = (if k < bonds.length then 1 else 0) ∧
    u.regs rBM_Ptr = baseBonds + 3 * k ∧ u.regs rBM_One = 1 ∧
    u.regs (emb28_36_dw rD) = 2 ^ n ∧ u.regs (emb28_36_dw rBaseOut) = baseH ∧
    MatAt u.mem baseH (2 ^ n) (prefixMat k) ∧
    MemAgreeOutside s.mem u.mem baseH (baseH + 2 ^ n * 2 ^ n) ∧
    u.inp = s.inp ∧ u.out = s.out
  have hloop := forLoop_execIn rBM_Idx rBM_NumBonds rBM_Cond (by decide) (by decide) (by decide)
    (seqList [
      .loadArr rBM_Ptr (emb28_36_dw rPow),
      .add rBM_Ptr rBM_One rBM_Ptr,
      .loadArr rBM_Ptr (emb28_36_dw rBaseA),
      .add rBM_Ptr rBM_One rBM_Ptr,
      .loadArr rBM_Ptr (emb28_36_dw rScale),
      .add rBM_Ptr rBM_One rBM_Ptr,
      mapRegs emb28_36_dw progAddHeisBond
    ])
    bonds.length (d * 84 + 9) B M (by omega) hmB Inv
    (by
      intro k hk u hU
      obtain ⟨ubd, uIdx, uNum, uCond, uPtr, uOne, uD, uBH, uMat, uAg, uIn, uOu⟩ := hU
      refine ⟨ubd, uIdx, uNum, by simp [uCond, hk], ?_⟩
      let e := bonds[k]'hk
      have he_mem : e ∈ bonds := List.getElem_mem hk
      have he_val := hval e he_mem
      have hB_mem : ∀ off < 3, memRead u.mem (baseBonds + 3 * k + off) =
          memRead s.mem (baseBonds + 3 * k + off) := fun off hoff => by
        refine uAg (baseBonds + 3 * k + off) ?_
        rcases hdisj with h1 | h2
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
      have hB0 : memRead u.mem (baseBonds + 3 * k) = 2 ^ e.1 := by
        have h := hB_mem 0 (by omega); simp only [add_zero] at h; rw [h]; exact (hBonds k hk).1
      have hB1 : memRead u.mem (baseBonds + 3 * k + 1) = 2 ^ e.2.1 := by
        rw [hB_mem 1 (by omega)]; exact (hBonds k hk).2.1
      have hB2 : memRead u.mem (baseBonds + 3 * k + 2) = encInt (e.2.2 * (2 : ℤ) ^ L) := by
        rw [hB_mem 2 (by omega)]; exact (hBonds k hk).2.2
      -- Step through 3 loads + 3 increments:
      let t1 := u.setReg (emb28_36_dw rPow) (2 ^ e.1)
      have ht1 : (RAMProg.loadArr rBM_Ptr (emb28_36_dw rPow)).ExecIn u t1 1 B M := by
        have h := execIn_loadArr (addr := rBM_Ptr) (dst := emb28_36_dw rPow) ubd
        rwa [uPtr, hB0] at h
      have bt1 : t1.Bounded B M := (ht1.choose_spec.2.invariants).2.1
      let t2 := t1.setReg rBM_Ptr (baseBonds + 3 * k + 1)
      have ht2 : (RAMProg.add rBM_Ptr rBM_One rBM_Ptr).ExecIn t1 t2 1 B M := by
        have h := execIn_add (a := rBM_Ptr) (b := rBM_One) (dst := rBM_Ptr) bt1
          (by simp [t1, uPtr, uOne]; exact bitsLen_of_lt (by omega))
        simpa [t1, uPtr, uOne] using h
      have bt2 : t2.Bounded B M := bt1.setReg (bitsLen_of_lt (by omega))
      let t3 := t2.setReg (emb28_36_dw rBaseA) (2 ^ e.2.1)
      have ht3 : (RAMProg.loadArr rBM_Ptr (emb28_36_dw rBaseA)).ExecIn t2 t3 1 B M := by
        have h := execIn_loadArr (addr := rBM_Ptr) (dst := emb28_36_dw rBaseA) bt2
        simpa [t2, t1, hB1] using h
      have bt3 : t3.Bounded B M := (ht3.choose_spec.2.invariants).2.1
      let t4 := t3.setReg rBM_Ptr (baseBonds + 3 * k + 2)
      have ht4 : (RAMProg.add rBM_Ptr rBM_One rBM_Ptr).ExecIn t3 t4 1 B M := by
        have h := execIn_add (a := rBM_Ptr) (b := rBM_One) (dst := rBM_Ptr) bt3
          (by simp [t3, t2, t1, uOne]; exact bitsLen_of_lt (by omega))
        simpa [t3, t2, t1, uOne] using h
      have bt4 : t4.Bounded B M := bt3.setReg (bitsLen_of_lt (by omega))
      let t5 := t4.setReg (emb28_36_dw rScale) (encInt (e.2.2 * (2 : ℤ) ^ L))
      have ht5 : (RAMProg.loadArr rBM_Ptr (emb28_36_dw rScale)).ExecIn t4 t5 1 B M := by
        have h := execIn_loadArr (addr := rBM_Ptr) (dst := emb28_36_dw rScale) bt4
        simpa [t4, t3, t2, t1, hB2] using h
      have bt5 : t5.Bounded B M := (ht5.choose_spec.2.invariants).2.1
      let t6 := t5.setReg rBM_Ptr (baseBonds + 3 * (k + 1))
      have ht6 : (RAMProg.add rBM_Ptr rBM_One rBM_Ptr).ExecIn t5 t6 1 B M := by
        have h := execIn_add (a := rBM_Ptr) (b := rBM_One) (dst := rBM_Ptr) bt5
          (by simp [t5, t4, t3, t2, t1, uOne]; exact bitsLen_of_lt (by omega))
        have h3 : baseBonds + 3 * k + 2 + 1 = baseBonds + 3 * (k + 1) := by omega
        simpa [t5, t4, t3, t2, t1, uOne, h3] using h
      have bt6 : t6.Bounded B M := bt5.setReg (bitsLen_of_lt (by omega))
      -- Bound `(prefixMat k)` entries + `2 * |c_k * 2^L|`:
      have hwt_succ : bondsAbsWeight (bonds.take k) + e.2.2.natAbs ≤ bondsAbsWeight bonds := by
        have htk : bonds.take (k + 1) = bonds.take k ++ [e] := List.take_succ_eq_append_getElem hk
        have h1 : bondsAbsWeight (bonds.take (k + 1)) = bondsAbsWeight (bonds.take k) + e.2.2.natAbs := by
          rw [htk]; simp [bondsAbsWeight]
        have h2 := htake_wt (k + 1) (by omega)
        omega
      have hc_na : (e.2.2 * (2 : ℤ) ^ L).natAbs = e.2.2.natAbs * 2 ^ L := by
        rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
      have hVB_k : 2 * (2 * bondsAbsWeight (bonds.take k) * 2 ^ L + 2 * (e.2.2 * (2 : ℤ) ^ L).natAbs) + 1 < 2 ^ B := by
        rw [hc_na]
        have h1 : 2 * bondsAbsWeight (bonds.take k) * 2 ^ L + 2 * (e.2.2.natAbs * 2 ^ L) =
            2 * (bondsAbsWeight (bonds.take k) + e.2.2.natAbs) * 2 ^ L := by ring
        rw [h1]
        have h2 : 2 * (bondsAbsWeight (bonds.take k) + e.2.2.natAbs) * 2 ^ L ≤
            2 * bondsAbsWeight bonds * 2 ^ L :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hwt_succ)
        omega
      obtain ⟨m7, hm7_ex, bdm7, hm7_mat, hm7_ag, hm7_lo, hm7_in, hm7_ou⟩ :=
        progAddHeisBond_execIn (n := n) (u := e.1) (v := e.2.1) (baseOut := baseH)
          (V := 2 * bondsAbsWeight (bonds.take k) * 2 ^ L) (c_int := e.2.2 * (2 : ℤ) ^ L)
          (A := prefixMat k) (s := projCast le_28_36_dw t6)
          he_val.1 he_val.2.1 he_val.2.2 (projCast_bounded _ bt6) hB hdB
          (by simp [projCast, t6, t5, t4, t3, t2, t1, uD])
          (by simp [projCast, t6, t5, t4, t3, t2, t1])
          (by simp [projCast, t6, t5, t4, t3, t2, t1])
          (by simp [projCast, t6, t5, t4, t3, t2, t1, uBH])
          (by simp [projCast, t6, t5, t4, t3, t2, t1])
          hHB hHM uMat (hprefix_V k (by omega)) hVB_k
      obtain ⟨t7, ht7_ex, bt7, ht7_lo, ht7_hi, ht7_m, ht7_i, ht7_o⟩ :=
        mapRegs_execIn_cast_ex le_28_36_dw bt6 bdm7 hm7_ex
      have hprefix_next : intMatAddHeisBond n e.1 e.2.1 (e.2.2 * (2 : ℤ) ^ L) (prefixMat k) =
          prefixMat (k + 1) := by
        dsimp only [prefixMat]
        rw [List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h4_le_2B : 4 ≤ 2 ^ B := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
      have hk1_len : (bitsOfNat (k + 1)).length ≤ B :=
        le_trans (bitsOfNat_length_mono (by omega : k + 1 ≤ bonds.length)) hmB
      refine ⟨t7, (ht1.seq (ht2.seq (ht3.seq (ht4.seq (ht5.seq (ht6.seq ht7_ex)))))).mono
        (by dsimp only [d]; omega) le_rfl le_rfl,
        bt7,
        by rw [ht7_hi rBM_Idx (by decide)]; simp [t6, t5, t4, t3, t2, t1, uIdx],
        by rw [ht7_hi rBM_NumBonds (by decide)]; simp [t6, t5, t4, t3, t2, t1, uNum],
        ⟨(bt7.setReg h1_len).setReg hk1_len |>.setReg (bitsLen_of_lt (by split_ifs <;> omega)),
         by simp,
         by simp [ht7_hi rBM_NumBonds (by decide), t6, t5, t4, t3, t2, t1, uNum],
         by simp,
         by simp [ht7_hi rBM_Ptr (by decide), t6],
         by simp [ht7_hi rBM_One (by decide), t6, t5, t4, t3, t2, t1, uOne],
         by simp [ht7_lo rD, hm7_lo rD (by decide), projCast, t6, t5, t4, t3, t2, t1, uD],
         by simp [ht7_lo rBaseOut, hm7_lo rBaseOut (by decide), projCast, t6, t5, t4, t3, t2, t1, uBH],
         by simpa [ht7_m, hprefix_next] using hm7_mat,
         fun addr haddr => by
           change memRead t7.mem addr = memRead s.mem addr
           rw [ht7_m, hm7_ag addr haddr]
           exact uAg addr haddr,
         by simp [ht7_i, hm7_in, projCast, t6, t5, t4, t3, t2, t1, uIn],
         by simp [ht7_o, hm7_ou, projCast, t6, t5, t4, t3, t2, t1, uOu]⟩⟩)
    (fun u hU => ⟨hU.1, by simp [hU.2.2.2.1]⟩)
    bds1
    (by simp [s1, hs0_hi rBM_NumBonds (by decide), hNum])
    (by
      have h4_le_2B : 4 ≤ 2 ^ B := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
      refine ⟨(bds1.setReg (by simp [bitsOfNat])).setReg (bitsLen_of_lt (by split_ifs <;> omega)),
        by simp,
        by simp [s1, hs0_hi rBM_NumBonds (by decide), hNum],
        by simp,
        by simp [s1, hs0_hi rBM_Ptr (by decide), hPtr],
        by simp [s1],
        by simp [s1, hs0_lo rD, hm0_lo rD (by decide), projCast, hD],
        by simp [s1, hs0_lo rBaseOut, hm0_lo rBaseOut (by decide), projCast, hBH],
        by
          change MatAt s0.mem baseH (2 ^ n) (fun _ _ => 0)
          rw [hs0_m]; exact hm0_zero,
        fun addr haddr => by
          change memRead s0.mem addr = memRead s.mem addr
          rw [hs0_m, hm0_ag addr haddr]; rfl,
        by simp [s1, hs0_i, hm0_in, projCast],
        by simp [s1, hs0_o, hm0_ou, projCast]⟩)
  obtain ⟨s_fin, hInv_fin, hloop_ex⟩ := hloop
  have hprefix_all : prefixMat bonds.length = intMatOfBonds L n bonds := by
    simp [prefixMat, intMatOfBonds]
  refine ⟨s_fin, (hs0_ex.seq (hs1_ex.seq hloop_ex)).mono (by dsimp only [totSteps, d]; omega) le_rfl le_rfl,
    hInv_fin.1, by simpa [hprefix_all] using hInv_fin.2.2.2.2.2.2.2.2.1,
    hInv_fin.2.2.2.2.2.2.2.2.2.1, hInv_fin.2.2.2.2.2.2.2.2.2.2.1,
    hInv_fin.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ### Part 4b: Dynamic Component Spectral Evaluator (`progEvalCompSpec : RAMProg 53`) -/

abbrev rEC_Sp : Fin 53 := 48
abbrev rEC_TauOff : Fin 53 := 49
abbrev rEC_OutE0 : Fin 53 := 50
abbrev rEC_OutTrHP : Fin 53 := 51
abbrev rEC_SaveD : Fin 53 := 52

/-- Single fixed `RAMProg 53` computing `(encInt e0_raw, encInt trHP_raw)` from any dynamic
    symmetric matrix `H_int` stored at `baseH`:
    Entry registers:
    - `emb48_53_dw rBG_D = d`, `emb48_53_dw rBG_PowL = 2^L`, `emb48_53_dw rBG_PowP = 2^p`,
    - `emb48_53_dw rBG_S = S_b`, `emb48_53_dw rBG_T = T`, `emb48_53_dw rBG_M = M_nat`,
      `emb48_53_dw rBG_Delta = δ_int`,
    - `emb48_53_dw rBG_BaseH = baseH`, `emb48_53_dw rBG_BaseW = baseW`,
      `emb48_53_dw rBG_BaseOut = baseOut`, `emb48_53_dw rBG_BaseT1 = baseT1`,
      `emb48_53_dw rBG_BaseT2 = baseT2`,
    - `rEC_Sp = S_p`, `rEC_TauOff = encInt τ_off_int`.
    Exit registers:
    - `rEC_OutE0 = encInt e0_raw`, `rEC_OutTrHP = encInt trHP_raw`. -/
def progEvalCompSpec : RAMProg 53 :=
  seqList [
    -- Stage 1: Ground energy bisection -> `emb48_53_dw rBG_Res = encInt e0_raw`
    mapRegs emb48_53_dw progBisectGroundEnergy,
    -- Stage 2: Save `e0_raw` and `d`, compute `τ_int = e0_raw + τ_off_int` into `rScale`
    seqList [
      .copy (emb48_53_dw rBG_Res) rEC_OutE0,
      .copy (emb48_53_dw rBG_D) rEC_SaveD,
      .copy (emb48_53_dw rBG_Res) (emb28_53_dw rValA),
      .copy rEC_TauOff (emb28_53_dw rValB),
      mapRegs emb28_53_dw (progZAdd rValA rValB rScale)
    ],
    -- Stage 3: Load inputs for `progApproxSpectralProj` and run -> writes `P_int` at `baseOut`
    seqList [
      .copy (emb48_53_dw rBG_D) (emb28_53_dw rD),
      .copy (emb48_53_dw rBG_PowL) (emb28_53_dw rPow),
      .copy (emb48_53_dw rBG_PowP) (emb36_53_dw rSP_PowP),
      .copy rEC_Sp (emb31_53_dw rIterBound),
      .copy (emb48_53_dw rBG_BaseH) (emb28_53_dw rBaseA),
      .copy (emb48_53_dw rBG_BaseW) (emb28_53_dw rBaseB),
      .copy (emb48_53_dw rBG_BaseOut) (emb28_53_dw rBaseOut),
      .copy (emb48_53_dw rBG_BaseT1) (emb28_53_dw rBaseT1),
      .copy (emb48_53_dw rBG_BaseT2) (emb28_53_dw rBaseT2),
      mapRegs emb36_53_dw progApproxSpectralProj
    ],
    -- Stage 4: Compute `trHP_raw = intMatFrobInner P_int H_int` -> `rEC_OutTrHP`
    seqList [
      .copy rEC_SaveD (emb28_53_dw rD),
      .copy (emb48_53_dw rBG_BaseOut) (emb28_53_dw rBaseA),
      .copy (emb48_53_dw rBG_BaseH) (emb28_53_dw rBaseB),
      mapRegs emb28_53_dw progMatFrobInner,
      .copy (emb28_53_dw rAcc) rEC_OutTrHP
    ]
  ]

/-- **Verified Execution of `progEvalCompSpec` (`progEvalCompSpec_execIn`)**:
    Runs in `O((T * S_b + S_p + 1) * d³)` RAM steps, leaves `baseH` and memory outside
    `{baseOut, baseW, baseT1, baseT2}` completely untouched, and writes exact
    `(encInt e0_raw, encInt trHP_raw)` into `(rEC_OutE0, rEC_OutTrHP)`! -/
theorem progEvalCompSpec_execIn
    {d baseH baseW baseOut baseT1 baseT2 L p S_b S_p T M_nat δ_int V B M : ℕ}
    {τ_off_int : ℤ} {H_int : IntMat d} {s : RAMState 53}
    (hd : 1 ≤ d) (hs_bd : s.Bounded B M) (hB : 3 ≤ B)
    (hdB : (bitsOfNat d).length ≤ B) (hSbB : (bitsOfNat S_b).length ≤ B)
    (hSpB : (bitsOfNat S_p).length ≤ B) (hTB : (bitsOfNat T).length ≤ B)
    (hD : s.regs (emb48_53_dw rBG_D) = d)
    (hPowL : s.regs (emb48_53_dw rBG_PowL) = 2 ^ L)
    (hPowP : s.regs (emb48_53_dw rBG_PowP) = 2 ^ p)
    (hSb : s.regs (emb48_53_dw rBG_S) = S_b)
    (hSp : s.regs rEC_Sp = S_p)
    (hT : s.regs (emb48_53_dw rBG_T) = T)
    (hM : s.regs (emb48_53_dw rBG_M) = M_nat)
    (hDelta : s.regs (emb48_53_dw rBG_Delta) = δ_int)
    (hTauOff : s.regs rEC_TauOff = encInt τ_off_int)
    (hBH : s.regs (emb48_53_dw rBG_BaseH) = baseH)
    (hBW : s.regs (emb48_53_dw rBG_BaseW) = baseW)
    (hBO : s.regs (emb48_53_dw rBG_BaseOut) = baseOut)
    (hBT1 : s.regs (emb48_53_dw rBG_BaseT1) = baseT1)
    (hBT2 : s.regs (emb48_53_dw rBG_BaseT2) = baseT2)
    (hd_HW : baseH + d * d ≤ baseW ∨ baseW + d * d ≤ baseH)
    (hd_HO : baseH + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseH)
    (hd_HT1 : baseH + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseH)
    (hd_HT2 : baseH + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseH)
    (hd_WO : baseW + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseW)
    (hd_WT1 : baseW + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseW)
    (hd_WT2 : baseW + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseW)
    (hd_OT1 : baseOut + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseOut)
    (hd_OT2 : baseOut + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseOut)
    (hd_T12 : baseT1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseT1)
    (hHB : baseH + d * d < 2 ^ B) (hWB : baseW + d * d < 2 ^ B)
    (hOB : baseOut + d * d < 2 ^ B) (hT1B : baseT1 + d * d < 2 ^ B)
    (hT2B : baseT2 + d * d < 2 ^ B)
    (hWM : baseW + d * d ≤ M) (hOM : baseOut + d * d ≤ M)
    (hT1M : baseT1 + d * d ≤ M) (hT2M : baseT2 + d * d ≤ M)
    (hH : MatAt s.mem baseH d H_int)
    (hHV : ∀ i j : Fin d, (H_int i j).natAbs ≤ V)
    (h2L_le_V : 2 ^ L ≤ V)
    (hMD_le_V : M_nat * 2 ^ L + δ_int ≤ V)
    (hTau_le_V : M_nat * 2 ^ L + τ_off_int.natAbs ≤ V)
    (hIterVb : ∀ t < T,
      let br := (bisectStep L p S_b δ_int H_int)^[t] (-((M_nat : ℤ) * (2 : ℤ) ^ L), (M_nat : ℤ) * (2 : ℤ) ^ L)
      let mid := div2Pow (br.1 + br.2) 1
      ∀ j ≤ S_b, ∀ i k : Fin d,
        (nsIter L j (intMatShift p (intMatSub H_int (intMatScalar d mid))) i k).natAbs ≤ V)
    (hIterVp :
      let e0_raw := bisectGroundEnergy L p S_b T M_nat δ_int H_int
      ∀ j ≤ S_p, ∀ i k : Fin d,
        (nsIter L j (intMatShift p (intMatSub H_int (intMatScalar d (e0_raw + τ_off_int)))) i k).natAbs ≤ V)
    (hV_bound : 4 * (d * ((3 * V + d * V * V) * (3 * V + d * V * V))) + 1 < 2 ^ B) :
    let e0_raw := bisectGroundEnergy L p S_b T M_nat δ_int H_int
    let P_int := approxSpectralProj L p S_p (e0_raw + τ_off_int) H_int
    let trHP_raw := intMatFrobInner P_int H_int
    let nsStepCost := 2 * (d * (d * (d * 42 + 20) + 7) + 3) + d * (d * 105 + 28) + 40
    let bisStepCost := 30 +
      ((d * (d * 11 + 7) + 3) + (d * (d * 38 + 7) + 3) + (d * (d * 20 + 7) + 3) +
        ((d * (d * 12 + 7) + 3) + (S_b * (nsStepCost + 4) + 3)) + 16) +
      (d * 26 + 115)
    let bisSteps := 6 + (T * (bisStepCost + 4) + 3) + 30
    let spSteps := (d * (d * 12 + 7) + 3) + (S_p * (nsStepCost + 4) + 3) +
      2 * (d * (d * 11 + 7) + 3) + 2 * (d * (d * 38 + 7) + 3) + 2 * (d * (d * 20 + 7) + 3) + 28
    let totSteps := bisSteps + spSteps + (d * (d * 42 + 7) + 4) + 45
    ∃ s' : RAMState 53,
      progEvalCompSpec.ExecIn s s' totSteps B M ∧
      s'.Bounded B M ∧
      s'.regs rEC_OutE0 = encInt e0_raw ∧
      s'.regs rEC_OutTrHP = encInt trHP_raw ∧
      MatAt s'.mem baseH d H_int ∧
      (∀ addr : ℕ,
        (addr < baseOut ∨ baseOut + d * d ≤ addr) →
        (addr < baseW ∨ baseW + d * d ≤ addr) →
        (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
        (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
        memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro e0_raw P_int trHP_raw nsStepCost bisStepCost bisSteps spSteps totSteps
  have hV1 : 1 ≤ V := le_trans Nat.one_le_two_pow h2L_le_V
  -- Bound `e0_raw.natAbs ≤ M_nat * 2^L` and `(e0_raw + τ_off_int).natAbs ≤ V`:
  have he0_na : e0_raw.natAbs ≤ M_nat * 2 ^ L := by
    have hbr := bisectGroundEnergyBracket_natAbs_le L p S_b T M_nat δ_int H_int
    dsimp only [e0_raw, bisectGroundEnergy, bisectGroundEnergyBracket]
    rw [div2Pow_one_natAbs_le]
    have hsum := Int.natAbs_add_le
      ((bisectStep L p S_b δ_int H_int)^[T] (-((M_nat : ℤ) * (2 : ℤ) ^ L), (M_nat : ℤ) * (2 : ℤ) ^ L)).1
      ((bisectStep L p S_b δ_int H_int)^[T] (-((M_nat : ℤ) * (2 : ℤ) ^ L), (M_nat : ℤ) * (2 : ℤ) ^ L)).2
    omega
  have hτ_na : (e0_raw + τ_off_int).natAbs ≤ V :=
    (Int.natAbs_add_le e0_raw τ_off_int).trans (by omega)
  have h2V_lt : 2 * (e0_raw.natAbs + τ_off_int.natAbs) + 1 < 2 ^ B := by
    have h1 : V ≤ 3 * V + d * V * V := by omega
    have h2 : V ≤ (3 * V + d * V * V) * (3 * V + d * V * V) :=
      h1.trans (Nat.le_mul_of_pos_right _ (by omega))
    have h3 : (3 * V + d * V * V) * (3 * V + d * V * V) ≤
        d * ((3 * V + d * V * V) * (3 * V + d * V * V)) := Nat.le_mul_of_pos_left _ hd
    omega
  -- Stage 1: Bisect ground energy
  obtain ⟨m1, hm1_ex, bdm1, hm1_res, hm1_H, hm1_in31, hm1_ag, hm1_in, hm1_ou⟩ :=
    progBisectGroundEnergy_execIn hd (projCast_bounded le_48_53_dw hs_bd) hB hdB hSbB hTB
      hD hPowL hPowP hSb hT hM hDelta hBH hBW hBO hBT1 hBT2
      hd_HW hd_HO hd_HT1 hd_HT2 hd_WO hd_WT1 hd_WT2 hd_OT1 hd_OT2 hd_T12
      hHB hWB hOB hT1B hT2B hWM hOM hT1M hT2M hH hHV h2L_le_V hMD_le_V hIterVb hV_bound
  obtain ⟨s1, hs1_ex, bds1, hs1_lo, hs1_hi, hs1_m, hs1_i, hs1_o⟩ :=
    mapRegs_execIn_cast_ex le_48_53_dw hs_bd bdm1 hm1_ex
  have hs1_in31 : ∀ r : Fin 48, 31 ≤ r.val → r.val ≤ 42 → s1.regs (emb48_53_dw r) = s.regs (emb48_53_dw r) :=
    fun r h1 h2 => by rw [hs1_lo r, hm1_in31 r h1 h2]; rfl
  have hs1_res : s1.regs (emb48_53_dw rBG_Res) = encInt e0_raw := by rw [hs1_lo rBG_Res, hm1_res]
  have hs1_Sp : s1.regs rEC_Sp = S_p := by rw [hs1_hi rEC_Sp (by decide), hSp]
  have hs1_TauOff : s1.regs rEC_TauOff = encInt τ_off_int := by rw [hs1_hi rEC_TauOff (by decide), hTauOff]
  -- Stage 2: Save `e0_raw` & `d`, compute `τ_int = e0_raw + τ_off_int`
  let s2 := s1.setReg rEC_OutE0 (s1.regs (emb48_53_dw rBG_Res))
  let s3 := s2.setReg rEC_SaveD (s2.regs (emb48_53_dw rBG_D))
  let s4 := s3.setReg (emb28_53_dw rValA) (s3.regs (emb48_53_dw rBG_Res))
  let s5 := s4.setReg (emb28_53_dw rValB) (s4.regs rEC_TauOff)
  have hs2_ex : (RAMProg.copy (emb48_53_dw rBG_Res) rEC_OutE0).ExecIn s1 s2 1 B M := execIn_copy bds1
  have bds2 : s2.Bounded B M := bds1.setReg (bds1.1 _)
  have hs3_ex : (RAMProg.copy (emb48_53_dw rBG_D) rEC_SaveD).ExecIn s2 s3 1 B M := execIn_copy bds2
  have bds3 : s3.Bounded B M := bds2.setReg (bds2.1 _)
  have hs4_ex : (RAMProg.copy (emb48_53_dw rBG_Res) (emb28_53_dw rValA)).ExecIn s3 s4 1 B M := execIn_copy bds3
  have bds4 : s4.Bounded B M := bds3.setReg (bds3.1 _)
  have hs5_ex : (RAMProg.copy rEC_TauOff (emb28_53_dw rValB)).ExecIn s4 s5 1 B M := execIn_copy bds4
  have bds5 : s5.Bounded B M := bds4.setReg (bds4.1 _)
  obtain ⟨m6, hm6_ex, bdm6, hm6_sc, _, hm6_m, hm6_i, hm6_o⟩ :=
    progZAdd_execIn rValA rValB rScale (by decide) (by decide) (by decide)
      (projCast_bounded le_28_53_dw bds5) (by omega)
      (by simp [projCast, s5, s4, s3, s2, hs1_res])
      (by simp [projCast, s5, s4, s3, s2, hs1_TauOff])
      h2V_lt
  obtain ⟨s6, hs6_ex, bds6, hs6_lo, hs6_hi, hs6_m, hs6_i, hs6_o⟩ :=
    mapRegs_execIn_cast_ex le_28_53_dw bds5 bdm6 hm6_ex
  -- Stage 3: Load inputs for `progApproxSpectralProj` and run
  let c1 := s6.setReg (emb28_53_dw rD) (s6.regs (emb48_53_dw rBG_D))
  let c2 := c1.setReg (emb28_53_dw rPow) (c1.regs (emb48_53_dw rBG_PowL))
  let c3 := c2.setReg (emb36_53_dw rSP_PowP) (c2.regs (emb48_53_dw rBG_PowP))
  let c4 := c3.setReg (emb31_53_dw rIterBound) (c3.regs rEC_Sp)
  let c5 := c4.setReg (emb28_53_dw rBaseA) (c4.regs (emb48_53_dw rBG_BaseH))
  let c6 := c5.setReg (emb28_53_dw rBaseB) (c5.regs (emb48_53_dw rBG_BaseW))
  let c7 := c6.setReg (emb28_53_dw rBaseOut) (c6.regs (emb48_53_dw rBG_BaseOut))
  let c8 := c7.setReg (emb28_53_dw rBaseT1) (c7.regs (emb48_53_dw rBG_BaseT1))
  let c9 := c8.setReg (emb28_53_dw rBaseT2) (c8.regs (emb48_53_dw rBG_BaseT2))
  have hc1_ex : (RAMProg.copy (emb48_53_dw rBG_D) (emb28_53_dw rD)).ExecIn s6 c1 1 B M := execIn_copy bds6
  have bdc1 : c1.Bounded B M := bds6.setReg (bds6.1 _)
  have hc2_ex : (RAMProg.copy (emb48_53_dw rBG_PowL) (emb28_53_dw rPow)).ExecIn c1 c2 1 B M := execIn_copy bdc1
  have bdc2 : c2.Bounded B M := bdc1.setReg (bdc1.1 _)
  have hc3_ex : (RAMProg.copy (emb48_53_dw rBG_PowP) (emb36_53_dw rSP_PowP)).ExecIn c2 c3 1 B M := execIn_copy bdc2
  have bdc3 : c3.Bounded B M := bdc2.setReg (bdc2.1 _)
  have hc4_ex : (RAMProg.copy rEC_Sp (emb31_53_dw rIterBound)).ExecIn c3 c4 1 B M := execIn_copy bdc3
  have bdc4 : c4.Bounded B M := bdc3.setReg (bdc3.1 _)
  have hc5_ex : (RAMProg.copy (emb48_53_dw rBG_BaseH) (emb28_53_dw rBaseA)).ExecIn c4 c5 1 B M := execIn_copy bdc4
  have bdc5 : c5.Bounded B M := bdc4.setReg (bdc4.1 _)
  have hc6_ex : (RAMProg.copy (emb48_53_dw rBG_BaseW) (emb28_53_dw rBaseB)).ExecIn c5 c6 1 B M := execIn_copy bdc5
  have bdc6 : c6.Bounded B M := bdc5.setReg (bdc5.1 _)
  have hc7_ex : (RAMProg.copy (emb48_53_dw rBG_BaseOut) (emb28_53_dw rBaseOut)).ExecIn c6 c7 1 B M := execIn_copy bdc6
  have bdc7 : c7.Bounded B M := bdc6.setReg (bdc6.1 _)
  have hc8_ex : (RAMProg.copy (emb48_53_dw rBG_BaseT1) (emb28_53_dw rBaseT1)).ExecIn c7 c8 1 B M := execIn_copy bdc7
  have bdc8 : c8.Bounded B M := bdc7.setReg (bdc7.1 _)
  have hc9_ex : (RAMProg.copy (emb48_53_dw rBG_BaseT2) (emb28_53_dw rBaseT2)).ExecIn c8 c9 1 B M := execIn_copy bdc8
  have bdc9 : c9.Bounded B M := bdc8.setReg (bdc8.1 _)
  have hc9_mem : c9.mem = s1.mem := by
    change s6.mem = s1.mem; rw [hs6_m, hm6_m]; rfl
  have hs6_31 : ∀ r : Fin 48, 31 ≤ r.val → r.val ≤ 42 → s6.regs (emb48_53_dw r) = s.regs (emb48_53_dw r) :=
    fun r h1 h2 => by
      rw [hs6_hi (emb48_53_dw r) (by simp; omega)]
      have hne1 : emb48_53_dw r ≠ emb28_53_dw rValB := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hne2 : emb48_53_dw r ≠ emb28_53_dw rValA := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hne3 : emb48_53_dw r ≠ rEC_SaveD := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hne4 : emb48_53_dw r ≠ rEC_OutE0 := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp only [s5, s4, s3, s2, RAMState.setReg, Function.update_of_ne hne1,
        Function.update_of_ne hne2, Function.update_of_ne hne3, Function.update_of_ne hne4]
      exact hs1_in31 r h1 h2
  obtain ⟨m7, hm7_ex, bdm7, hm7_H, hm7_P, hm7_ag, hm7_in, hm7_ou⟩ :=
    progApproxSpectralProj_execIn hd (projCast_bounded le_36_53_dw bdc9) hB hdB hSpB
      (by change c9.regs (emb28_53_dw rD) = d
          simp [c9, c8, c7, c6, c5, c4, c3, c2, c1, hs6_31 rBG_D (by decide) (by decide), hD])
      (by change c9.regs (emb28_53_dw rPow) = 2 ^ L
          simp [c9, c8, c7, c6, c5, c4, c3, c2, c1, hs6_31 rBG_PowL (by decide) (by decide), hPowL])
      (by change c9.regs (emb36_53_dw rSP_PowP) = 2 ^ p
          simp [c9, c8, c7, c6, c5, c4, c3, c2, c1, hs6_31 rBG_PowP (by decide) (by decide), hPowP])
      (by change c9.regs (emb31_53_dw rIterBound) = S_p
          simp [c9, c8, c7, c6, c5, c4, c3, c2, c1, hs6_hi rEC_Sp (by decide), s5, s4, s3, s2, hs1_Sp])
      (by change c9.regs (emb28_53_dw rScale) = encInt (e0_raw + τ_off_int)
          simp [c9, c8, c7, c6, c5, c4, c3, c2, c1, hs6_lo rScale, hm6_sc])
      (by change c9.regs (emb28_53_dw rBaseA) = baseH
          simp [c9, c8, c7, c6, c5, c4, c3, c2, c1, hs6_31 rBG_BaseH (by decide) (by decide), hBH])
      (by change c9.regs (emb28_53_dw rBaseB) = baseW
          simp [c9, c8, c7, c6, c5, c4, c3, c2, c1, hs6_31 rBG_BaseW (by decide) (by decide), hBW])
      (by change c9.regs (emb28_53_dw rBaseOut) = baseOut
          simp [c9, c8, c7, c6, c5, c4, c3, c2, c1, hs6_31 rBG_BaseOut (by decide) (by decide), hBO])
      (by change c9.regs (emb28_53_dw rBaseT1) = baseT1
          simp [c9, c8, c7, c6, c5, c4, c3, c2, c1, hs6_31 rBG_BaseT1 (by decide) (by decide), hBT1])
      (by change c9.regs (emb28_53_dw rBaseT2) = baseT2
          simp [c9, c8, c7, c6, c5, c4, c3, c2, c1, hs6_31 rBG_BaseT2 (by decide) (by decide), hBT2])
      hd_HW hd_HO hd_HT1 hd_HT2 hd_WO hd_WT1 hd_WT2 hd_OT1 hd_OT2 hd_T12
      hHB hWB hOB hT1B hT2B hWM hOM hT1M hT2M
      (by rw [projCast_mem, hc9_mem, hs1_m]; exact hm1_H)
      hHV hτ_na h2L_le_V hIterVp hV_bound
  obtain ⟨s7, hs7_ex, bds7, _, hs7_hi, hs7_m, hs7_i, hs7_o⟩ :=
    mapRegs_execIn_cast_ex le_36_53_dw bdc9 bdm7 hm7_ex
  -- Stage 4: Frobenius inner product `intMatFrobInner P_int H_int`
  let f1 := s7.setReg (emb28_53_dw rD) (s7.regs rEC_SaveD)
  let f2 := f1.setReg (emb28_53_dw rBaseA) (f1.regs (emb48_53_dw rBG_BaseOut))
  let f3 := f2.setReg (emb28_53_dw rBaseB) (f2.regs (emb48_53_dw rBG_BaseH))
  have hf1_ex : (RAMProg.copy rEC_SaveD (emb28_53_dw rD)).ExecIn s7 f1 1 B M := execIn_copy bds7
  have bdf1 : f1.Bounded B M := bds7.setReg (bds7.1 _)
  have hf2_ex : (RAMProg.copy (emb48_53_dw rBG_BaseOut) (emb28_53_dw rBaseA)).ExecIn f1 f2 1 B M := execIn_copy bdf1
  have bdf2 : f2.Bounded B M := bdf1.setReg (bdf1.1 _)
  have hf3_ex : (RAMProg.copy (emb48_53_dw rBG_BaseH) (emb28_53_dw rBaseB)).ExecIn f2 f3 1 B M := execIn_copy bdf2
  have bdf3 : f3.Bounded B M := bdf2.setReg (bdf2.1 _)
  -- Bound `P_int` entries by `V`: `P_int = div2Pow (I - X_{S_p}) 1`, so `|P_int i j| ≤ (2^L + V) / 2 ≤ V`!
  have hPV : ∀ i j : Fin d, (P_int i j).natAbs ≤ V := fun i j => by
    dsimp only [P_int, approxSpectralProj, intMatShift, intMatSub, intMatId, intMatScalar]
    rw [div2Pow_one_natAbs_le]
    have hX : (nsIter L S_p (intMatShift p (intMatSub H_int (intMatScalar d (e0_raw + τ_off_int)))) i j).natAbs ≤ V :=
      hIterVp S_p le_rfl i j
    have h1 := Int.natAbs_sub_le (if i = j then (2 : ℤ) ^ L else 0)
      (nsIter L S_p (intMatShift p (intMatSub H_int (intMatScalar d (e0_raw + τ_off_int)))) i j)
    have hI : (if i = j then (2 : ℤ) ^ L else 0).natAbs ≤ 2 ^ L := by
      split_ifs
      · rw [Int.natAbs_pow]; rfl
      · exact Nat.zero_le _
    omega
  have hfrobB : 2 * (d * d * (V * V)) + 1 < 2 ^ B := by
    have h1 : d * (V * V) ≤ 3 * V + d * V * V := by
      have : d * (V * V) = d * V * V := by ring
      omega
    have h2 : d * (V * V) ≤ (3 * V + d * V * V) * (3 * V + d * V * V) :=
      h1.trans (Nat.le_mul_of_pos_right _ (by omega))
    have h3 : d * d * (V * V) ≤ d * ((3 * V + d * V * V) * (3 * V + d * V * V)) := by
      calc d * d * (V * V) = d * (d * (V * V)) := by ring
        _ ≤ d * ((3 * V + d * V * V) * (3 * V + d * V * V)) := Nat.mul_le_mul_left d h2
    omega
  have hs7_SaveD : s7.regs rEC_SaveD = d := by
    rw [hs7_hi rEC_SaveD (by decide)]
    simp [c9, c8, c7, c6, c5, c4, c3, c2, c1, hs6_hi rEC_SaveD (by decide), s5, s4, s3, s2,
      hs1_in31 rBG_D (by decide) (by decide), hD]
  have hs7_BO : s7.regs (emb48_53_dw rBG_BaseOut) = baseOut := by
    rw [hs7_hi (emb48_53_dw rBG_BaseOut) (by decide)]
    simp [c9, c8, c7, c6, c5, c4, c3, c2, c1, hs6_31 rBG_BaseOut (by decide) (by decide), hBO]
  have hs7_BH : s7.regs (emb48_53_dw rBG_BaseH) = baseH := by
    rw [hs7_hi (emb48_53_dw rBG_BaseH) (by decide)]
    simp [c9, c8, c7, c6, c5, c4, c3, c2, c1, hs6_31 rBG_BaseH (by decide) (by decide), hBH]
  have hs7_E0 : s7.regs rEC_OutE0 = encInt e0_raw := by
    rw [hs7_hi rEC_OutE0 (by decide)]
    simp [c9, c8, c7, c6, c5, c4, c3, c2, c1, hs6_hi rEC_OutE0 (by decide), s5, s4, s3, s2, hs1_res]
  obtain ⟨m8, hm8_ex, bdm8, hm8_acc, _, hm8_m, hm8_i, hm8_o⟩ :=
    progMatFrobInner_execIn (projCast_bounded le_28_53_dw bdf3) (by omega) hdB
      (by simp [projCast, f3, f2, f1, hs7_SaveD])
      (by simp [projCast, f3, f2, f1, hs7_BO])
      (by simp [projCast, f3, f2, f1, hs7_BH])
      (by simpa [projCast, f3, f2, f1, hs7_m] using hm7_P)
      (by simpa [projCast, f3, f2, f1, hs7_m] using hm7_H)
      hOB hHB hPV hHV hfrobB
  obtain ⟨s8, hs8_ex, bds8, hs8_lo, hs8_hi, hs8_m, hs8_i, hs8_o⟩ :=
    mapRegs_execIn_cast_ex le_28_53_dw bdf3 bdm8 hm8_ex
  let s9 := s8.setReg rEC_OutTrHP (s8.regs (emb28_53_dw rAcc))
  have hs9_ex : (RAMProg.copy (emb28_53_dw rAcc) rEC_OutTrHP).ExecIn s8 s9 1 B M := execIn_copy bds8
  have bds9 : s9.Bounded B M := bds8.setReg (bds8.1 _)
  -- Group execution into 4 flat chains to avoid deep `.seq` nesting:
  have hCh1 : (seqList [
      .copy (emb48_53_dw rBG_Res) rEC_OutE0,
      .copy (emb48_53_dw rBG_D) rEC_SaveD,
      .copy (emb48_53_dw rBG_Res) (emb28_53_dw rValA),
      .copy rEC_TauOff (emb28_53_dw rValB),
      mapRegs emb28_53_dw (progZAdd rValA rValB rScale)]).ExecIn s1 s6 (1 + (1 + (1 + (1 + 18)))) B M :=
    hs2_ex.seq (hs3_ex.seq (hs4_ex.seq (hs5_ex.seq hs6_ex)))
  have hCh2 : (seqList [
      .copy (emb48_53_dw rBG_D) (emb28_53_dw rD),
      .copy (emb48_53_dw rBG_PowL) (emb28_53_dw rPow),
      .copy (emb48_53_dw rBG_PowP) (emb36_53_dw rSP_PowP),
      .copy rEC_Sp (emb31_53_dw rIterBound),
      .copy (emb48_53_dw rBG_BaseH) (emb28_53_dw rBaseA),
      .copy (emb48_53_dw rBG_BaseW) (emb28_53_dw rBaseB),
      .copy (emb48_53_dw rBG_BaseOut) (emb28_53_dw rBaseOut),
      .copy (emb48_53_dw rBG_BaseT1) (emb28_53_dw rBaseT1),
      .copy (emb48_53_dw rBG_BaseT2) (emb28_53_dw rBaseT2),
      mapRegs emb36_53_dw progApproxSpectralProj]).ExecIn s6 s7
      (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + spSteps))))))))) B M :=
    hc1_ex.seq (hc2_ex.seq (hc3_ex.seq (hc4_ex.seq (hc5_ex.seq
      (hc6_ex.seq (hc7_ex.seq (hc8_ex.seq (hc9_ex.seq hs7_ex))))))))
  have hCh3 : (seqList [
      .copy rEC_SaveD (emb28_53_dw rD),
      .copy (emb48_53_dw rBG_BaseOut) (emb28_53_dw rBaseA),
      .copy (emb48_53_dw rBG_BaseH) (emb28_53_dw rBaseB),
      mapRegs emb28_53_dw progMatFrobInner,
      .copy (emb28_53_dw rAcc) rEC_OutTrHP]).ExecIn s7 s9
      (1 + (1 + (1 + ((d * (d * 42 + 7) + 4) + 1)))) B M :=
    hf1_ex.seq (hf2_ex.seq (hf3_ex.seq (hs8_ex.seq hs9_ex)))
  have hExec : progEvalCompSpec.ExecIn s s9 totSteps B M := by
    have hsteps : bisSteps + ((1 + (1 + (1 + (1 + 18)))) +
        ((1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + spSteps))))))))) +
        (1 + (1 + (1 + ((d * (d * 42 + 7) + 4) + 1)))))) ≤ totSteps := by
      dsimp only [totSteps]; omega
    exact (hs1_ex.seq (hCh1.seq (hCh2.seq hCh3))).mono hsteps le_rfl le_rfl
  refine ⟨s9, hExec, bds9,
    by simp [s9, hs8_hi rEC_OutE0 (by decide), f3, f2, f1, hs7_E0],
    by simp [s9, hs8_lo rAcc, hm8_acc]; rfl,
    by simpa [s9, hs8_m, hm8_m, projCast, f3, f2, f1, hs7_m] using hm7_H,
    fun addr hO hW hT1 hT2 => by
      change memRead s8.mem addr = memRead s.mem addr
      rw [hs8_m, hm8_m]; change memRead s7.mem addr = memRead s.mem addr
      rw [hs7_m, hm7_ag addr hO hW hT1 hT2, projCast_mem, hc9_mem, hs1_m, hm1_ag addr hO hW hT1 hT2]; rfl,
    by change s8.inp = s.inp; rw [hs8_i, hm8_i]; change s7.inp = s.inp; rw [hs7_i, hm7_in]
       change s6.inp = s.inp; rw [hs6_i, hm6_i]; change s1.inp = s.inp; rw [hs1_i, hm1_in]; rfl,
    by change s8.out = s.out; rw [hs8_o, hm8_o]; change s7.out = s.out; rw [hs7_o, hm7_ou]
       change s6.out = s.out; rw [hs6_o, hm6_o]; change s1.out = s.out; rw [hs1_o, hm1_ou]; rfl⟩

end CompEvalRAM

end QMC.DiamondWires.DWCompEval
