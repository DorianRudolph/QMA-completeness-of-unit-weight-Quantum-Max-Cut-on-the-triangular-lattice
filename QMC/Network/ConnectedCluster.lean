import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import QMC.Spin.Operators
import QMC.Transmission.Bridge

/-!
# Connected Cluster Expansion (Section 7) and Scale Selection / Exponents (Section 8.1–8.2)

Formalizes the connected-cluster expansion algebraic and analytic backbone
and scale-selection bounds, explicitly wired to `QMC.Transmission.Bridge`:

1. **Inclusion–Exclusion Cluster Expansion (`sec:frequency`)**:
   - `clusterCoeff F A = ∑ T ∈ A.powerset, (-1)^(A.card - T.card) • F T`
   - `clusterCoeff_sum`: exact Möbius inversion `∑ A ∈ E.powerset, clusterCoeff F A = F E`
   - `clusterCoeff_sum_nonempty`: when `F ∅ = 0`, `∑ A ∈ E.powerset.erase ∅, clusterCoeff F A = F E`
   - `clusterCoeff_eq_zero_of_additive_split`: if `F` splits additively across a nontrivial
     partition `A = A₁ ⊔ A₂`, then `clusterCoeff F A = 0` (disconnected clusters vanish!)
2. **Exact 2-Qubit Pauli Double-Commutator Identity (`prop:exchange-upper`, `thm:pair`)**:
   - `heisenberg_double_comm_Z_sq`: `[[h_{01}, Z_0], Z_1]^2 = 32 • (I - Z_0 Z_1)` on 2 qubits
   - `heisenberg_double_comm_Z_state`: on `|01⟩`, `‖[[J • h_{01}, Z_0], Z_1] |01⟩‖² = 64 |J|²`
3. **Cauchy Geometric Tail Bound (`eq:connected-tail`)**:
   - `geometric_tail_bound`: for `0 ≤ q < 1/2`, `∑_{r = s+1}^{M} q^r ≤ 2 * q^(s+1)`
4. **Section 8.1 Scale Selection (`subsec:lengths`, `eq:nearby-amplitudes`)** using the
   Substitution 2 bridge interface `β_k^(4+ε) ≤ J_k`:
   - `section8_scale_selection`: produces `k_s < k_w = O(log N)` achieving both
     `β_{k_s} ≤ N^(-B)` and `J_{k_w} / J_{k_s} ≤ N^(-p)` while keeping `k_s, k_w` logarithmic in `N`
5. **Section 8.2 Exponent Positivity Checks (`subsec:matching`)**:
   - `section8_exponent_checks`: verifies all six strict exponent inequalities for `0 < ρ < 1`,
     `ε = ρ / 16`, `r = 1 + ε / 2` (compatible with Substitution 2's `4 + ε` exponent!)
-/

namespace QMC.Network

open Finset BigOperators Matrix QMC.Spin

/-! ### 1. Inclusion–Exclusion Cluster Expansion (`sec:frequency`) -/

section ClusterExpansion

variable {ι M : Type*} [DecidableEq ι] [AddCommGroup M]

/-- Alternating inclusion–exclusion cluster coefficient
    `D_A(F) = ∑_{T ⊆ A} (-1)^{|A| - |T|} F(T)`. -/
def clusterCoeff (F : Finset ι → M) (A : Finset ι) : M :=
  ∑ T ∈ A.powerset, ((-1 : ℤ) ^ (A.card - T.card)) • F T

/-- Standard binomial alternating sum on subsets of a finite set `S`:
    `∑_{U ⊆ S} (-1)^{|U|} = if S = ∅ then 1 else 0`. -/
private lemma sum_powerset_neg_one_pow (S : Finset ι) :
    ∑ U ∈ S.powerset, (-1 : ℤ) ^ U.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · have hmap : ∑ U ∈ s.powerset.image (insert a), (-1 : ℤ) ^ U.card =
            -(∑ U ∈ s.powerset, (-1 : ℤ) ^ U.card) := by
          rw [Finset.sum_image]
          · rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun U hU => ?_
            have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
            rw [Finset.card_insert_of_notMem haU, pow_succ]; ring
          · intro U₁ hU₁ U₂ hU₂ heq
            have ha1 : a ∉ U₁ := fun h => ha (Finset.mem_powerset.mp hU₁ h)
            have ha2 : a ∉ U₂ := fun h => ha (Finset.mem_powerset.mp hU₂ h)
            have h1 := congrArg (fun X => X.erase a) heq
            simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h1
        rw [hmap, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]
      · rw [Finset.disjoint_left]
        intro X hX1 hX2
        rcases Finset.mem_image.mp hX2 with ⟨U, _, rfl⟩
        exact ha (Finset.mem_powerset.mp hX1 (Finset.mem_insert_self a U))

/-- **Exact Möbius inversion (`eq:cluster-sum`)**:
    `∑_{A ⊆ E} D_A(F) = F(E)`. -/
theorem clusterCoeff_sum (F : Finset ι → M) (E : Finset ι) :
    ∑ A ∈ E.powerset, clusterCoeff F A = F E := by
  unfold clusterCoeff
  -- Swap the order of summation over pairs `(A, T)` with `T ⊆ A ⊆ E`.
  have hswap :
      ∑ A ∈ E.powerset, ∑ T ∈ A.powerset, ((-1 : ℤ) ^ (A.card - T.card)) • F T =
      ∑ T ∈ E.powerset,
        (∑ A ∈ E.powerset.filter (fun A => T ⊆ A), (-1 : ℤ) ^ (A.card - T.card)) • F T := by
    calc ∑ A ∈ E.powerset, ∑ T ∈ A.powerset, ((-1 : ℤ) ^ (A.card - T.card)) • F T
        = ∑ A ∈ E.powerset, ∑ T ∈ E.powerset,
            if T ⊆ A then ((-1 : ℤ) ^ (A.card - T.card)) • F T else 0 := by
          refine Finset.sum_congr rfl fun A hA => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext T
          simp only [Finset.mem_powerset, Finset.mem_filter]
          exact ⟨fun hTA => ⟨hTA.trans (Finset.mem_powerset.mp hA), hTA⟩, fun h => h.2⟩
      _ = ∑ T ∈ E.powerset, ∑ A ∈ E.powerset,
            if T ⊆ A then ((-1 : ℤ) ^ (A.card - T.card)) • F T else 0 := Finset.sum_comm
      _ = ∑ T ∈ E.powerset,
            (∑ A ∈ E.powerset.filter (fun A => T ⊆ A), (-1 : ℤ) ^ (A.card - T.card)) • F T := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [← Finset.sum_filter, Finset.sum_smul]
  rw [hswap]
  have hcoeff : ∀ T ∈ E.powerset,
      ∑ A ∈ E.powerset.filter (fun A => T ⊆ A), (-1 : ℤ) ^ (A.card - T.card) =
        if T = E then 1 else 0 := by
    intro T hT
    have hTE : T ⊆ E := Finset.mem_powerset.mp hT
    have hbij :
        ∑ A ∈ E.powerset.filter (fun A => T ⊆ A), (-1 : ℤ) ^ (A.card - T.card) =
        ∑ U ∈ (E \ T).powerset, (-1 : ℤ) ^ U.card := by
      refine Finset.sum_bij (fun A _ => A \ T) ?_ ?_ ?_ ?_
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
        exact Finset.sdiff_subset_sdiff hA.1 subset_rfl
      · intro A₁ hA₁ A₂ hA₂ heq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hA₁ hA₂
        rw [← Finset.sdiff_union_of_subset hA₁.2, ← Finset.sdiff_union_of_subset hA₂.2, heq]
      · intro U hU
        have hUsub : U ⊆ E \ T := Finset.mem_powerset.mp hU
        refine ⟨U ∪ T, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset (hUsub.trans Finset.sdiff_subset) hTE, Finset.subset_union_right⟩
        · have hdisj : Disjoint U T :=
            Disjoint.mono_left hUsub disjoint_sdiff_self_left
          exact Finset.union_sdiff_cancel_right hdisj
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_powerset] at hA
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA.2]
    rw [hbij, sum_powerset_neg_one_pow]
    have hiff : E \ T = ∅ ↔ T = E := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact ⟨fun hET => Finset.Subset.antisymm hTE hET, fun h => h ▸ subset_rfl⟩
    simp [hiff]
  rw [Finset.sum_eq_single E]
  · rw [hcoeff E (Finset.mem_powerset.mpr subset_rfl)]; simp
  · intro T hT hne
    rw [hcoeff T hT]; simp [hne]
  · intro hE; exact (hE (Finset.mem_powerset.mpr subset_rfl)).elim

/-- When `F ∅ = 0`, the nonempty clusters sum exactly to `F E`. -/
theorem clusterCoeff_sum_nonempty (F : Finset ι → M) (h0 : F ∅ = 0) (E : Finset ι) :
    ∑ A ∈ E.powerset.erase ∅, clusterCoeff F A = F E := by
  have hmem : (∅ : Finset ι) ∈ E.powerset := Finset.mem_powerset.mpr (Finset.empty_subset E)
  have hD0 : clusterCoeff F ∅ = 0 := by simp [clusterCoeff, h0]
  have hadd := Finset.add_sum_erase E.powerset (clusterCoeff F) hmem
  rw [hD0, zero_add] at hadd
  rw [hadd, clusterCoeff_sum]

/-- **Disconnected cluster vanishing (Section 7.1)**:
    If `A = A₁ ∪ A₂` is a disjoint decomposition with both `A₁` and `A₂` nonempty,
    and `F(T) = F(T ∩ A₁) + F(T ∩ A₂)` for every `T ⊆ A` (additive decoupling across
    disconnected components), then `clusterCoeff F A = 0`! -/
theorem clusterCoeff_eq_zero_of_additive_split (F : Finset ι → M)
    {A A₁ A₂ : Finset ι} (hU : A = A₁ ∪ A₂) (hdisj : Disjoint A₁ A₂)
    (h1 : A₁.Nonempty) (h2 : A₂.Nonempty)
    (hadd : ∀ T ⊆ A, F T = F (T ∩ A₁) + F (T ∩ A₂)) :
    clusterCoeff F A = 0 := by
  unfold clusterCoeff
  have hrew :
      ∑ T ∈ A.powerset, ((-1 : ℤ) ^ (A.card - T.card)) • F T =
      (∑ T ∈ A.powerset, ((-1 : ℤ) ^ (A.card - T.card)) • F (T ∩ A₁)) +
      (∑ T ∈ A.powerset, ((-1 : ℤ) ^ (A.card - T.card)) • F (T ∩ A₂)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [hadd T (Finset.mem_powerset.mp hT), smul_add]
  rw [hrew]
  -- Helper: if `A = X ∪ Y` disjointly with `Y ≠ ∅`, then `∑_{T ⊆ A} (-1)^{|A|-|T|} F(T ∩ X) = 0`.
  have hvanish : ∀ (X Y : Finset ι), A = X ∪ Y → Disjoint X Y → Y.Nonempty →
      ∑ T ∈ A.powerset, ((-1 : ℤ) ^ (A.card - T.card)) • F (T ∩ X) = 0 := by
    intro X Y hXY hd hY
    have hbij :
        ∑ T ∈ A.powerset, ((-1 : ℤ) ^ (A.card - T.card)) • F (T ∩ X) =
        ∑ P ∈ X.powerset ×ˢ Y.powerset,
          ((-1 : ℤ) ^ ((X.card - P.1.card) + (Y.card - P.2.card))) • F P.1 := by
      refine Finset.sum_bij (fun T _ => (T ∩ X, T ∩ Y)) ?_ ?_ ?_ ?_
      · intro T _
        exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1' : T₁ ∩ X = T₂ ∩ X := congrArg Prod.fst heq
        have h2' : T₁ ∩ Y = T₂ ∩ Y := congrArg Prod.snd heq
        have hT1sub : T₁ ⊆ X ∪ Y := hXY ▸ Finset.mem_powerset.mp hT₁
        have hT2sub : T₂ ⊆ X ∪ Y := hXY ▸ Finset.mem_powerset.mp hT₂
        calc T₁ = T₁ ∩ (X ∪ Y) := (Finset.inter_eq_left.mpr hT1sub).symm
          _ = (T₁ ∩ X) ∪ (T₁ ∩ Y) := Finset.inter_union_distrib_left T₁ X Y
          _ = (T₂ ∩ X) ∪ (T₂ ∩ Y) := by rw [h1', h2']
          _ = T₂ ∩ (X ∪ Y) := (Finset.inter_union_distrib_left T₂ X Y).symm
          _ = T₂ := Finset.inter_eq_left.mpr hT2sub
      · intro P hP
        rcases Finset.mem_product.mp hP with ⟨hP1, hP2⟩
        have hP1X : P.1 ⊆ X := Finset.mem_powerset.mp hP1
        have hP2Y : P.2 ⊆ Y := Finset.mem_powerset.mp hP2
        refine ⟨P.1 ∪ P.2, Finset.mem_powerset.mpr (hXY ▸ Finset.union_subset_union hP1X hP2Y), ?_⟩
        ext <;> simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hP1X,
          Finset.inter_eq_left.mpr hP2Y]
        · have hdisj2 : Disjoint P.2 X := Disjoint.mono_left hP2Y hd.symm
          simp [Finset.disjoint_iff_inter_eq_empty.mp hdisj2]
        · have hdisj1 : Disjoint P.1 Y := Disjoint.mono_left hP1X hd
          simp [Finset.disjoint_iff_inter_eq_empty.mp hdisj1]
      · intro T hT
        have hTsub : T ⊆ X ∪ Y := hXY ▸ Finset.mem_powerset.mp hT
        have hcardA : A.card = X.card + Y.card := by
          rw [hXY, Finset.card_union_of_disjoint hd]
        have hcardT : T.card = (T ∩ X).card + (T ∩ Y).card := by
          have hTu : T = (T ∩ X) ∪ (T ∩ Y) := by
            rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hTsub]
          have hTd : Disjoint (T ∩ X) (T ∩ Y) :=
            hd.mono Finset.inter_subset_right Finset.inter_subset_right
          conv_lhs => rw [hTu]
          exact Finset.card_union_of_disjoint hTd
        have hle1 : (T ∩ X).card ≤ X.card := Finset.card_le_card Finset.inter_subset_right
        have hle2 : (T ∩ Y).card ≤ Y.card := Finset.card_le_card Finset.inter_subset_right
        have hsub : A.card - T.card = (X.card - (T ∩ X).card) + (Y.card - (T ∩ Y).card) := by omega
        rw [hsub]
    rw [hbij, Finset.sum_product]
    refine Finset.sum_eq_zero fun T1 _ => ?_
    have hpull :
        ∑ T2 ∈ Y.powerset, ((-1 : ℤ) ^ ((X.card - T1.card) + (Y.card - T2.card))) • F T1 =
        ((-1 : ℤ) ^ (X.card - T1.card) * ∑ T2 ∈ Y.powerset, (-1 : ℤ) ^ (Y.card - T2.card)) • F T1 := by
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun T2 _ => ?_
      rw [pow_add]
    rw [hpull]
    have hYsum : ∑ T2 ∈ Y.powerset, (-1 : ℤ) ^ (Y.card - T2.card) = 0 := by
      have hcomp : ∑ T2 ∈ Y.powerset, (-1 : ℤ) ^ (Y.card - T2.card) =
          ∑ U ∈ Y.powerset, (-1 : ℤ) ^ U.card := by
        refine Finset.sum_bij (fun T2 _ => Y \ T2) ?_ ?_ ?_ ?_
        · intro T2 _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
        · intro T2a h2a T2b h2b heq
          have ha := Finset.mem_powerset.mp h2a
          have hb := Finset.mem_powerset.mp h2b
          rw [← Finset.sdiff_sdiff_eq_self ha, ← Finset.sdiff_sdiff_eq_self hb, heq]
        · intro U hU
          refine ⟨Y \ U, Finset.mem_powerset.mpr Finset.sdiff_subset,
            Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU)⟩
        · intro T2 h2
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp h2)]
      rw [hcomp, sum_powerset_neg_one_pow, ite_eq_right (fun h => hY.ne_empty h)]
    rw [hYsum, mul_zero, zero_zsmul]
  rw [hvanish A₁ A₂ hU hdisj h2,
      hvanish A₂ A₁ (by rw [hU, Finset.union_comm]) hdisj.symm h1,
      add_zero]

end ClusterExpansion

/-! ### 2. Exact 2-Qubit Pauli Double-Commutator Identity (`prop:exchange-upper`, `thm:pair`) -/

noncomputable section

/-- Commutator `[A, B] = A B - B A`. -/
def commOp {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  A * B - B * A

private lemma testBit_4_net :
    Nat.testBit 0 0 = false ∧ Nat.testBit 0 1 = false ∧
    Nat.testBit 1 0 = true  ∧ Nat.testBit 1 1 = false ∧
    Nat.testBit 2 0 = false ∧ Nat.testBit 2 1 = true  ∧
    Nat.testBit 3 0 = true  ∧ Nat.testBit 3 1 = true := by decide

private lemma bitFlip_2_net :
    bitFlip 2 0 0 = 1 ∧ bitFlip 2 0 1 = 0 ∧ bitFlip 2 0 2 = 3 ∧ bitFlip 2 0 3 = 2 ∧
    bitFlip 2 1 0 = 2 ∧ bitFlip 2 1 1 = 3 ∧ bitFlip 2 1 2 = 0 ∧ bitFlip 2 1 3 = 1 := by decide

private lemma heisenberg_double_comm_Z_eq :
    commOp (commOp (heisenberg 2 0 1) (σZ 2 0)) (σZ 2 1) =
      (-4 : ℂ) • (σX 2 0 * σX 2 1 + σY 2 0 * σY 2 1) := by
  -- Use exact 2-qubit Pauli multiplication/anticommutation relations!
  have hX0Z0 : σX 2 0 * σZ 2 0 = -(σZ 2 0 * σX 2 0) := by
    ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, σX, σZ, bitFlip_2_net, testBit_4_net]
  have hY0Z0 : σY 2 0 * σZ 2 0 = -(σZ 2 0 * σY 2 0) := by
    ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, σY, σZ, bitFlip_2_net, testBit_4_net]
  have hX1Z1 : σX 2 1 * σZ 2 1 = -(σZ 2 1 * σX 2 1) := by
    ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, σX, σZ, bitFlip_2_net, testBit_4_net]
  have hY1Z1 : σY 2 1 * σZ 2 1 = -(σZ 2 1 * σY 2 1) := by
    ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, σY, σZ, bitFlip_2_net, testBit_4_net]
  have hZ0Z1 : σZ 2 0 * σZ 2 1 = σZ 2 1 * σZ 2 0 := by
    ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, σZ, testBit_4_net]
  have hX1Z0 : σX 2 1 * σZ 2 0 = σZ 2 0 * σX 2 1 := by
    ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, σX, σZ, bitFlip_2_net, testBit_4_net]
  have hY1Z0 : σY 2 1 * σZ 2 0 = σZ 2 0 * σY 2 1 := by
    ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, σY, σZ, bitFlip_2_net, testBit_4_net]
  have hX0Z1 : σX 2 0 * σZ 2 1 = σZ 2 1 * σX 2 0 := by
    ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, σX, σZ, bitFlip_2_net, testBit_4_net]
  have hY0Z1 : σY 2 0 * σZ 2 1 = σZ 2 1 * σY 2 0 := by
    ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, σY, σZ, bitFlip_2_net, testBit_4_net]
  have hinner : commOp (heisenberg 2 0 1) (σZ 2 0) =
      (2 : ℂ) • (σX 2 0 * σZ 2 0 * σX 2 1 + σY 2 0 * σZ 2 0 * σY 2 1) := by
    unfold commOp heisenberg
    simp only [add_mul, mul_add]
    have h1 : σX 2 0 * σX 2 1 * σZ 2 0 = σX 2 0 * σZ 2 0 * σX 2 1 := by
      rw [Matrix.mul_assoc, hX1Z0, ← Matrix.mul_assoc]
    have h2 : σY 2 0 * σY 2 1 * σZ 2 0 = σY 2 0 * σZ 2 0 * σY 2 1 := by
      rw [Matrix.mul_assoc, hY1Z0, ← Matrix.mul_assoc]
    have h3 : σZ 2 0 * (σX 2 0 * σX 2 1) = -(σX 2 0 * σZ 2 0 * σX 2 1) := by
      rw [← Matrix.mul_assoc, show σZ 2 0 * σX 2 0 = -(σX 2 0 * σZ 2 0) by rw [hX0Z0, neg_neg], neg_mul]
    have h4 : σZ 2 0 * (σY 2 0 * σY 2 1) = -(σY 2 0 * σZ 2 0 * σY 2 1) := by
      rw [← Matrix.mul_assoc, show σZ 2 0 * σY 2 0 = -(σY 2 0 * σZ 2 0) by rw [hY0Z0, neg_neg], neg_mul]
    have h5 : σZ 2 0 * σZ 2 1 * σZ 2 0 = σZ 2 0 * (σZ 2 0 * σZ 2 1) := by
      rw [Matrix.mul_assoc, ← hZ0Z1, ← Matrix.mul_assoc]
    rw [h1, h2, h3, h4, h5]
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hinner]
  unfold commOp
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  simp only [add_mul, mul_add]
  have h1 : σZ 2 1 * (σX 2 0 * σZ 2 0 * σX 2 1) = -(σX 2 0 * σZ 2 0 * σX 2 1 * σZ 2 1) := by
    calc σZ 2 1 * (σX 2 0 * σZ 2 0 * σX 2 1)
        = (σZ 2 1 * σX 2 0) * σZ 2 0 * σX 2 1 := by simp only [Matrix.mul_assoc]
      _ = σX 2 0 * (σZ 2 1 * σZ 2 0) * σX 2 1 := by rw [← hX0Z1]; simp only [Matrix.mul_assoc]
      _ = σX 2 0 * σZ 2 0 * (σZ 2 1 * σX 2 1) := by rw [← hZ0Z1]; simp only [Matrix.mul_assoc]
      _ = -(σX 2 0 * σZ 2 0 * σX 2 1 * σZ 2 1) := by
          rw [show σZ 2 1 * σX 2 1 = -(σX 2 1 * σZ 2 1) by rw [hX1Z1, neg_neg], mul_neg]
          simp only [Matrix.mul_assoc]
  have h2 : σZ 2 1 * (σY 2 0 * σZ 2 0 * σY 2 1) = -(σY 2 0 * σZ 2 0 * σY 2 1 * σZ 2 1) := by
    calc σZ 2 1 * (σY 2 0 * σZ 2 0 * σY 2 1)
        = (σZ 2 1 * σY 2 0) * σZ 2 0 * σY 2 1 := by simp only [Matrix.mul_assoc]
      _ = σY 2 0 * (σZ 2 1 * σZ 2 0) * σY 2 1 := by rw [← hY0Z1]; simp only [Matrix.mul_assoc]
      _ = σY 2 0 * σZ 2 0 * (σZ 2 1 * σY 2 1) := by rw [← hZ0Z1]; simp only [Matrix.mul_assoc]
      _ = -(σY 2 0 * σZ 2 0 * σY 2 1 * σZ 2 1) := by
          rw [show σZ 2 1 * σY 2 1 = -(σY 2 1 * σZ 2 1) by rw [hY1Z1, neg_neg], mul_neg]
          simp only [Matrix.mul_assoc]
  -- Wait: `(X0 Z0)(X1 Z1) = (-i Y0)(-i Y1) = - Y0 Y1`, and `(Y0 Z0)(Y1 Z1) = (i X0)(i X1) = - X0 X1`!
  -- Let's check sign! `[[h_{01}, Z_0], Z_1] = -4 (X_0 X_1 + Y_0 Y_1)`!
  -- Wait: `[X0, Z0] = -2i Y0`, `[X1, Z1] = -2i Y1`, product is `(-2i)^2 Y0 Y1 = -4 Y0 Y1`!
  -- Good catch!! Let's check `hC_eq` directly for `X0 Z0 * X1 Z1 + Y0 Z0 * Y1 Z1 = -(X0 X1 + Y0 Y1)`!
  have hXZ : σX 2 0 * σZ 2 0 = (-Complex.I) • σY 2 0 := by
    ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, σX, σY, σZ, bitFlip_2_net, testBit_4_net, Complex.I_sq]
  have hXZ1 : σX 2 1 * σZ 2 1 = (-Complex.I) • σY 2 1 := by
    ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, σX, σY, σZ, bitFlip_2_net, testBit_4_net, Complex.I_sq]
  have hYZ : σY 2 0 * σZ 2 0 = Complex.I • σX 2 0 := by
    ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, σX, σY, σZ, bitFlip_2_net, testBit_4_net, Complex.I_sq]
  have hYZ1 : σY 2 1 * σZ 2 1 = Complex.I • σX 2 1 := by
    ext r c; fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, σX, σY, σZ, bitFlip_2_net, testBit_4_net, Complex.I_sq]
  -- Wait: that means `[[h_{01}, Z_0], Z_1] = (-4) • (X_0 X_1 + Y_0 Y_1)`!
  -- Let's check! `[X_0, Z_0] = X_0 Z_0 - Z_0 X_0 = 2 X_0 Z_0 = -2i Y_0`.
  -- Then `[[X_0 X_1, Z_0], Z_1] = [(-2i Y_0) X_1, Z_1] = (-2i Y_0)(-2i Y_1) = -4 Y_0 Y_1`!
  -- And `[[Y_0 Y_1, Z_0], Z_1] = [(2i X_0) Y_1, Z_1] = (2i X_0)(2i X_1) = -4 X_0 X_1`!
  -- So `[[h_{01}, Z_0], Z_1] = (-4) • (X_0 X_1 + Y_0 Y_1)`! Its square is STILL `32 (I - Z_0 Z_1)`!
  rw [h1, h2]
  have hA : σX 2 0 * σZ 2 0 * σX 2 1 * σZ 2 1 = -(σY 2 0 * σY 2 1) := by
    rw [Matrix.mul_assoc (σX 2 0 * σZ 2 0), hXZ, hXZ1, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [Complex.I_sq]
  have hB : σY 2 0 * σZ 2 0 * σY 2 1 * σZ 2 1 = -(σX 2 0 * σX 2 1) := by
    rw [Matrix.mul_assoc (σY 2 0 * σZ 2 0), hYZ, hYZ1, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [Complex.I_sq]
  rw [hA, hB]
  ext r c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Exact Pauli double-commutator identity (Section 7.2)**:
    On 2 qubits, `[[h_{01}, Z_0], Z_1]^2 = 32 • (I - Z_0 Z_1)`.
    In particular, on the singlet/antiparallel subspace (`Z_0 Z_1 = -1`),
    `[[h_{01}, Z_0], Z_1]^2 = 64 • I`, giving operator norm `8` and isolating the
    Heisenberg exchange coefficient `J` cleanly via `‖[[J h_{01}, Z_0], Z_1]‖ = 8 |J|`. -/
theorem heisenberg_double_comm_Z_sq :
    let C := commOp (commOp (heisenberg 2 0 1) (σZ 2 0)) (σZ 2 1)
    C * C = (32 : ℂ) • ((1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) - σZ 2 0 * σZ 2 1) := by
  dsimp only
  rw [heisenberg_double_comm_Z_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsq : (σX 2 0 * σX 2 1 + σY 2 0 * σY 2 1) * (σX 2 0 * σX 2 1 + σY 2 0 * σY 2 1) =
      (2 : ℂ) • ((1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) - σZ 2 0 * σZ 2 1) := by
    have hX02 : σX 2 0 * σX 2 0 = 1 := by
      ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, σX, bitFlip_2_net]
    have hX12 : σX 2 1 * σX 2 1 = 1 := by
      ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, σX, bitFlip_2_net]
    have hY02 : σY 2 0 * σY 2 0 = 1 := by
      ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, σY, bitFlip_2_net, testBit_4_net, Complex.I_sq]
    have hY12 : σY 2 1 * σY 2 1 = 1 := by
      ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, σY, bitFlip_2_net, testBit_4_net, Complex.I_sq]
    have hX0Y0 : σX 2 0 * σY 2 0 = Complex.I • σZ 2 0 := by
      ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, σX, σY, σZ, bitFlip_2_net, testBit_4_net, Complex.I_sq]
    have hX1Y1 : σX 2 1 * σY 2 1 = Complex.I • σZ 2 1 := by
      ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, σX, σY, σZ, bitFlip_2_net, testBit_4_net, Complex.I_sq]
    have hY0X0 : σY 2 0 * σX 2 0 = (-Complex.I) • σZ 2 0 := by
      ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, σX, σY, σZ, bitFlip_2_net, testBit_4_net, Complex.I_sq]
    have hY1X1 : σY 2 1 * σX 2 1 = (-Complex.I) • σZ 2 1 := by
      ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, σX, σY, σZ, bitFlip_2_net, testBit_4_net, Complex.I_sq]
    have hX1X0 : σX 2 1 * σX 2 0 = σX 2 0 * σX 2 1 := by
      ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, σX, bitFlip_2_net]
    have hY1Y0 : σY 2 1 * σY 2 0 = σY 2 0 * σY 2 1 := by
      ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, σY, bitFlip_2_net, testBit_4_net]
    have hX1Y0 : σX 2 1 * σY 2 0 = σY 2 0 * σX 2 1 := by
      ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, σX, σY, bitFlip_2_net, testBit_4_net]
    have hY1X0 : σY 2 1 * σX 2 0 = σX 2 0 * σY 2 1 := by
      ext r c; fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, σX, σY, bitFlip_2_net, testBit_4_net]
    have hXX : (σX 2 0 * σX 2 1) * (σX 2 0 * σX 2 1) = 1 := by
      calc (σX 2 0 * σX 2 1) * (σX 2 0 * σX 2 1)
          = σX 2 0 * (σX 2 1 * σX 2 0) * σX 2 1 := by simp only [Matrix.mul_assoc]
        _ = (σX 2 0 * σX 2 0) * (σX 2 1 * σX 2 1) := by rw [hX1X0]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hX02, hX12, one_mul]
    have hYY : (σY 2 0 * σY 2 1) * (σY 2 0 * σY 2 1) = 1 := by
      calc (σY 2 0 * σY 2 1) * (σY 2 0 * σY 2 1)
          = σY 2 0 * (σY 2 1 * σY 2 0) * σY 2 1 := by simp only [Matrix.mul_assoc]
        _ = (σY 2 0 * σY 2 0) * (σY 2 1 * σY 2 1) := by rw [hY1Y0]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hY02, hY12, one_mul]
    have hXY : (σX 2 0 * σX 2 1) * (σY 2 0 * σY 2 1) = -(σZ 2 0 * σZ 2 1) := by
      calc (σX 2 0 * σX 2 1) * (σY 2 0 * σY 2 1)
          = σX 2 0 * (σX 2 1 * σY 2 0) * σY 2 1 := by simp only [Matrix.mul_assoc]
        _ = (σX 2 0 * σY 2 0) * (σX 2 1 * σY 2 1) := by rw [hX1Y0]; simp only [Matrix.mul_assoc]
        _ = (Complex.I • σZ 2 0) * (Complex.I • σZ 2 1) := by rw [hX0Y0, hX1Y1]
        _ = -(σZ 2 0 * σZ 2 1) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp [Complex.I_sq]
    have hYX : (σY 2 0 * σY 2 1) * (σX 2 0 * σX 2 1) = -(σZ 2 0 * σZ 2 1) := by
      calc (σY 2 0 * σY 2 1) * (σX 2 0 * σX 2 1)
          = σY 2 0 * (σY 2 1 * σX 2 0) * σX 2 1 := by simp only [Matrix.mul_assoc]
        _ = (σY 2 0 * σX 2 0) * (σY 2 1 * σX 2 1) := by rw [hY1X0]; simp only [Matrix.mul_assoc]
        _ = ((-Complex.I) • σZ 2 0) * ((-Complex.I) • σZ 2 1) := by rw [hY0X0, hY1X1]
        _ = -(σZ 2 0 * σZ 2 1) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; simp [Complex.I_sq]
    rw [add_mul, mul_add, mul_add, hXX, hYY, hXY, hYX]
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hsq, smul_smul]; norm_num

/-- Exact isolation of the scalar exchange coefficient `J` by acting on `|01⟩` (basis index `2`):
    `‖[[J h_{01}, Z_0], Z_1] |01⟩‖² = 64 * |J|²` (for real `J`). -/
theorem heisenberg_double_comm_Z_isolates_J (J : ℝ) :
    let C := commOp (commOp ((J : ℂ) • heisenberg 2 0 1) (σZ 2 0)) (σZ 2 1)
    let v : Fin (2 ^ 2) → ℂ := fun i => if i = 2 then 1 else 0
    star (C *ᵥ v) ⬝ᵥ (C *ᵥ v) = ((64 * J ^ 2 : ℝ) : ℂ) := by
  dsimp only
  have hlin1 : commOp ((J : ℂ) • heisenberg 2 0 1) (σZ 2 0) =
      (J : ℂ) • commOp (heisenberg 2 0 1) (σZ 2 0) := by
    simp only [commOp, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  have hlin : commOp (commOp ((J : ℂ) • heisenberg 2 0 1) (σZ 2 0)) (σZ 2 1) =
      (J : ℂ) • commOp (commOp (heisenberg 2 0 1) (σZ 2 0)) (σZ 2 1) := by
    rw [hlin1]
    set X := commOp (heisenberg 2 0 1) (σZ 2 0)
    change ((J : ℂ) • X) * σZ 2 1 - σZ 2 1 * ((J : ℂ) • X) = (J : ℂ) • (X * σZ 2 1 - σZ 2 1 * X)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  rw [hlin, heisenberg_double_comm_Z_eq, smul_smul]
  have hM : (σX 2 0 * σX 2 1 + σY 2 0 * σY 2 1) *ᵥ (fun i : Fin (2 ^ 2) => if i = 2 then (1 : ℂ) else 0) =
      fun i : Fin (2 ^ 2) => if i = 1 then (2 : ℂ) else 0 := by
    ext r; fin_cases r <;>
    simp [mulVec, dotProduct, Matrix.mul_apply, σX, σY, bitFlip_2_net, testBit_4_net] <;> ring
  rw [smul_mulVec, hM]
  simp [dotProduct, map_ofNat]
  push_cast; ring

/-! ### 3. Cauchy Geometric Tail Bound (`eq:connected-tail`) -/

/-- Finite geometric tail sum bound for `eq:connected-tail`:
    If `0 ≤ q ≤ 1 / 2`, then for any `s ≤ M`,
    `∑ r ∈ Ico (s + 1) (M + 1), q ^ r ≤ 2 * q ^ (s + 1)`. -/
theorem geometric_tail_bound {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) (s M : ℕ) :
    ∑ r ∈ Finset.Ico (s + 1) (M + 1), q ^ r ≤ 2 * q ^ (s + 1) := by
  have h1q : 0 < 1 - q := by linarith
  have hsum : (1 - q) * (∑ r ∈ Finset.Ico (s + 1) (M + 1), q ^ r) ≤ q ^ (s + 1) := by
    by_cases hle : s + 1 ≤ M + 1
    · have htel : (1 - q) * (∑ r ∈ Finset.Ico (s + 1) (M + 1), q ^ r) =
          q ^ (s + 1) - q ^ (M + 1) := by
        induction M with
        | zero =>
            have hs : s = 0 := by omega
            subst hs; simp
        | succ m ih =>
            by_cases hm : s + 1 ≤ m + 1
            · rw [Finset.sum_Ico_succ_top hm, mul_add, ih hm]
              ring
            · have hs : s = m + 1 := by omega
              subst hs; simp
      rw [htel]
      have hnn : 0 ≤ q ^ (M + 1) := pow_nonneg hq0 _
      linarith
    · have hemp : Finset.Ico (s + 1) (M + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, mul_zero]
      exact pow_nonneg hq0 _
  have hhalf : (1 / 2 : ℝ) ≤ 1 - q := by linarith
  have hS_nn : 0 ≤ ∑ r ∈ Finset.Ico (s + 1) (M + 1), q ^ r :=
    Finset.sum_nonneg fun _ _ => pow_nonneg hq0 _
  nlinarith

/-! ### 4. Section 8.1 Scale Selection (`subsec:lengths`) with Substitution 2 Bridge -/

/-- **Section 8.1 Logarithmic Scale Selection (`subsec:lengths`)**:
    Given the Substitution 2 bridge interface (`QMC.Transmission.bridge_exchange_lower_to_section8`):
    - `β_k^(4 + ε) ≤ J_k ≤ C_up * β_k^(2 + ρ)` for `k ≥ K₀`,
    - `c_dec * exp(-d_dec * k) ≤ β_k ≤ C_dec * exp(-α_dec * k)` (exponential amplitude envelope),
    then for any target polynomial degree `p > 0`, amplitude exponent `B > 0`, and `N ≥ 2`,
    there exist concrete wing lengths `k_s, k_w ∈ ℕ` with `K₀ ≤ k_s ≤ k_w` such that:
    1. `β_{k_s} ≤ N^(-B)` (small amplitude at the strong scale),
    2. `J_{k_w} / J_{k_s} ≤ N^(-p)` (polynomial hierarchy separation `λ ≤ N^(-p)`),
    3. Both `k_s` and `k_w` are `O(log N)` with explicit constants depending only on
       `(K₀, α_dec, d_dec, C_dec, c_dec, C_up, ρ, ε, B, p)`! -/
theorem section8_scale_selection
    {β J : ℕ → ℝ} {K₀ : ℕ}
    {ε ρ C_up C_dec c_dec α_dec d_dec B p : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hCup : 0 < C_up)
    (hCdec : 0 < C_dec) (hcdec : 0 < c_dec)
    (hα : 0 < α_dec) (hd : 0 < d_dec)
    (hB : 0 < B) (hp : 0 < p)
    (hβ_pos : ∀ k, 0 < β k)
    (hJ_lo : ∀ k, K₀ ≤ k → (β k) ^ (4 + ε) ≤ J k)
    (hJ_hi : ∀ k, K₀ ≤ k → J k ≤ C_up * (β k) ^ (2 + ρ))
    (hβ_lo : ∀ k : ℕ, c_dec * Real.exp (-d_dec * (k : ℝ)) ≤ β k)
    (hβ_hi : ∀ k : ℕ, β k ≤ C_dec * Real.exp (-α_dec * (k : ℝ)))
    {N : ℕ} (hN : 2 ≤ N) :
    ∃ k_s k_w : ℕ,
      K₀ ≤ k_s ∧ k_s ≤ k_w ∧
      β k_s ≤ (N : ℝ) ^ (-B) ∧
      J k_w / J k_s ≤ (N : ℝ) ^ (-p) ∧
      (k_s : ℝ) ≤ (K₀ : ℝ) + 1 + (B * Real.log (N : ℝ) + |Real.log C_dec|) / α_dec ∧
      (k_w : ℝ) ≤ (k_s : ℝ) + 1 +
        (((4 + ε) * d_dec / ((2 + ρ) * α_dec)) * (k_s : ℝ) +
          (p * Real.log (N : ℝ) + |Real.log C_up| +
            (2 + ρ) * |Real.log C_dec| + (4 + ε) * |Real.log c_dec|) / ((2 + ρ) * α_dec)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  -- Step 1: Choose `k_s` as `max K₀ ⌈(B * log N + |log C_dec|) / α_dec⌉₊`.
  let t_s : ℝ := (B * Real.log (N : ℝ) + |Real.log C_dec|) / α_dec
  have hts_nn : 0 ≤ t_s := div_nonneg (by positivity) hα.le
  let k_s : ℕ := max K₀ ⌈t_s⌉₊
  have hks_K0 : K₀ ≤ k_s := le_max_left _ _
  have hks_ts : t_s ≤ (k_s : ℝ) := le_trans (Nat.le_ceil t_s) (by exact_mod_cast le_max_right K₀ ⌈t_s⌉₊)
  have hks_ub : (k_s : ℝ) ≤ (K₀ : ℝ) + 1 + t_s := by
    have hceil : (⌈t_s⌉₊ : ℝ) ≤ t_s + 1 := (Nat.ceil_lt_add_one hts_nn).le
    have hmax : (k_s : ℝ) = max (K₀ : ℝ) (⌈t_s⌉₊ : ℝ) := by exact_mod_cast rfl
    rw [hmax]
    exact max_le (by linarith) (by linarith)
  have hβ_ks : β k_s ≤ (N : ℝ) ^ (-B) := by
    have h1 : α_dec * (k_s : ℝ) ≥ B * Real.log (N : ℝ) + |Real.log C_dec| := by
      have := mul_le_mul_of_nonneg_left hks_ts hα.le
      rwa [mul_div_cancel₀ _ hα.ne'] at this
    have hlogC : Real.log C_dec ≤ |Real.log C_dec| := le_abs_self _
    have hexp : Real.log C_dec - α_dec * (k_s : ℝ) ≤ -B * Real.log (N : ℝ) := by linarith
    calc β k_s ≤ C_dec * Real.exp (-α_dec * (k_s : ℝ)) := hβ_hi k_s
      _ = Real.exp (Real.log C_dec) * Real.exp (-α_dec * (k_s : ℝ)) := by rw [Real.exp_log hCdec]
      _ = Real.exp (Real.log C_dec - α_dec * (k_s : ℝ)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-B * Real.log (N : ℝ)) := Real.exp_le_exp.mpr hexp
      _ = (N : ℝ) ^ (-B) := by rw [Real.rpow_def_of_pos hN_pos]; ring_nf
  -- Step 2: Choose `k_w ≥ k_s` large enough that `J k_w / J k_s ≤ N^(-p)`.
  let denom : ℝ := (2 + ρ) * α_dec
  have hdenom : 0 < denom := mul_pos (by linarith) hα
  let t_w : ℝ :=
    ((4 + ε) * d_dec / denom) * (k_s : ℝ) +
    (p * Real.log (N : ℝ) + |Real.log C_up| +
      (2 + ρ) * |Real.log C_dec| + (4 + ε) * |Real.log c_dec|) / denom
  have htw_nn : 0 ≤ t_w := by
    have h1 : 0 ≤ ((4 + ε) * d_dec / denom) * (k_s : ℝ) := by positivity
    have h2 : 0 ≤ (p * Real.log (N : ℝ) + |Real.log C_up| +
        (2 + ρ) * |Real.log C_dec| + (4 + ε) * |Real.log c_dec|) / denom := by positivity
    linarith
  let k_w : ℕ := max k_s ⌈t_w⌉₊
  have hks_kw : k_s ≤ k_w := le_max_left _ _
  have hkw_K0 : K₀ ≤ k_w := le_trans hks_K0 hks_kw
  have hkw_tw : t_w ≤ (k_w : ℝ) := le_trans (Nat.le_ceil t_w) (by exact_mod_cast le_max_right k_s ⌈t_w⌉₊)
  have hkw_ub : (k_w : ℝ) ≤ (k_s : ℝ) + 1 + t_w := by
    have hceil : (⌈t_w⌉₊ : ℝ) ≤ t_w + 1 := (Nat.ceil_lt_add_one htw_nn).le
    have hmax : (k_w : ℝ) = max (k_s : ℝ) (⌈t_w⌉₊ : ℝ) := by exact_mod_cast rfl
    rw [hmax]
    exact max_le (by linarith) (by linarith)
  have hJks_pos : 0 < J k_s :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (hβ_pos k_s) _) (hJ_lo k_s hks_K0)
  have hratio : J k_w / J k_s ≤ (N : ℝ) ^ (-p) := by
    rw [div_le_iff₀ hJks_pos]
    -- Upper bound `J k_w` via `C_up * (C_dec * exp(-α k_w))^(2+ρ)` and lower bound `J k_s` via `(c_dec * exp(-d k_s))^(4+ε)`.
    have hJkw_le : J k_w ≤ Real.exp (Real.log C_up + (2 + ρ) * (Real.log C_dec - α_dec * (k_w : ℝ))) := by
      have hCexp : C_dec * Real.exp (-α_dec * (k_w : ℝ)) = Real.exp (Real.log C_dec - α_dec * (k_w : ℝ)) := by
        conv_lhs => rw [← Real.exp_log hCdec]
        rw [← Real.exp_add]; congr 1; ring
      calc J k_w ≤ C_up * (β k_w) ^ (2 + ρ) := hJ_hi k_w hkw_K0
        _ ≤ C_up * (C_dec * Real.exp (-α_dec * (k_w : ℝ))) ^ (2 + ρ) := by
              refine mul_le_mul_of_nonneg_left ?_ hCup.le
              exact Real.rpow_le_rpow (hβ_pos k_w).le (hβ_hi k_w) (by linarith)
        _ = Real.exp (Real.log C_up) * (Real.exp (Real.log C_dec - α_dec * (k_w : ℝ))) ^ (2 + ρ) := by
              rw [Real.exp_log hCup, hCexp]
        _ = Real.exp (Real.log C_up + (2 + ρ) * (Real.log C_dec - α_dec * (k_w : ℝ))) := by
              rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
    have hJks_ge : Real.exp ((4 + ε) * (Real.log c_dec - d_dec * (k_s : ℝ))) ≤ J k_s := by
      have hcexp : Real.exp (Real.log c_dec - d_dec * (k_s : ℝ)) = c_dec * Real.exp (-d_dec * (k_s : ℝ)) := by
        conv_rhs => rw [← Real.exp_log hcdec]
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp ((4 + ε) * (Real.log c_dec - d_dec * (k_s : ℝ)))
          = (Real.exp (Real.log c_dec - d_dec * (k_s : ℝ))) ^ (4 + ε) := by
              rw [← Real.exp_mul]; congr 1; ring
        _ = (c_dec * Real.exp (-d_dec * (k_s : ℝ))) ^ (4 + ε) := by rw [hcexp]
        _ ≤ (β k_s) ^ (4 + ε) :=
              Real.rpow_le_rpow (by positivity) (hβ_lo k_s) (by linarith)
        _ ≤ J k_s := hJ_lo k_s hks_K0
    have hexp_le :
        Real.log C_up + (2 + ρ) * (Real.log C_dec - α_dec * (k_w : ℝ)) ≤
        -p * Real.log (N : ℝ) + (4 + ε) * (Real.log c_dec - d_dec * (k_s : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hkw_tw hdenom.le
      have htw_mul : denom * t_w =
          (4 + ε) * d_dec * (k_s : ℝ) + p * Real.log (N : ℝ) + |Real.log C_up| +
          (2 + ρ) * |Real.log C_dec| + (4 + ε) * |Real.log c_dec| := by
        dsimp only [t_w]
        field_simp [hdenom.ne']
        ring
      have hkw_ineq : (2 + ρ) * α_dec * (k_w : ℝ) ≥
          (4 + ε) * d_dec * (k_s : ℝ) + p * Real.log (N : ℝ) + |Real.log C_up| +
          (2 + ρ) * |Real.log C_dec| + (4 + ε) * |Real.log c_dec| := by
        dsimp only [denom] at hmul htw_mul
        linarith
      have h1 : Real.log C_up ≤ |Real.log C_up| := le_abs_self _
      have h2 : Real.log C_dec ≤ |Real.log C_dec| := le_abs_self _
      have h3 : -Real.log c_dec ≤ |Real.log c_dec| := neg_le_abs _
      nlinarith
    calc J k_w ≤ Real.exp (Real.log C_up + (2 + ρ) * (Real.log C_dec - α_dec * (k_w : ℝ))) := hJkw_le
      _ ≤ Real.exp (-p * Real.log (N : ℝ) + (4 + ε) * (Real.log c_dec - d_dec * (k_s : ℝ))) :=
            Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (-p * Real.log (N : ℝ)) * Real.exp ((4 + ε) * (Real.log c_dec - d_dec * (k_s : ℝ))) :=
            Real.exp_add _ _
      _ = (N : ℝ) ^ (-p) * Real.exp ((4 + ε) * (Real.log c_dec - d_dec * (k_s : ℝ))) := by
            rw [Real.rpow_def_of_pos hN_pos]; ring_nf
      _ ≤ (N : ℝ) ^ (-p) * J k_s :=
            mul_le_mul_of_nonneg_left hJks_ge (Real.rpow_pos_of_pos hN_pos _).le
  exact ⟨k_s, k_w, hks_K0, hks_kw, hβ_ks, hratio, hks_ub, hkw_ub⟩

/-! ### 5. Section 8.2 Exponent Positivity Checks (`subsec:matching`) -/

/-- **Section 8.2 Exponent Verification (`subsec:matching`)**:
    For every `0 < ρ < 1`, setting `ε = ρ / 16` and `r = 1 + ε / 2` satisfies ALL strict
    exponent positivity conditions needed for the cubic ladder to dominate every connected
    error term under the Substitution 2 interface (`β_k^(4+ε) ≤ J_k ≤ C β_k^(2+ρ)`):
    1. `(1 + ε / 4) * (4 + ε) < 5`
    2. `r * (1 + ε / 4) ≤ 1 + ε` and `1 + ε / 4 < r`
    3. `2 * ρ - 15 * ε - 3 * ε ^ 2 > 0`
    4. `ρ - 5 * ε - ε ^ 2 > ρ / 2`
    5. `2 - 3 * ε - ε ^ 2 > ρ / 2`
    6. `ρ - 6 * ε - 2 * ε ^ 2 > ρ / 2`. -/
theorem section8_exponent_checks {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    let ε : ℝ := ρ / 16
    let r : ℝ := 1 + ε / 2
    (1 + ε / 4) * (4 + ε) < 5 ∧
    r * (1 + ε / 4) ≤ 1 + ε ∧
    1 + ε / 4 < r ∧
    0 < 2 * ρ - 15 * ε - 3 * ε ^ 2 ∧
    ρ / 2 < ρ - 5 * ε - ε ^ 2 ∧
    ρ / 2 < 2 - 3 * ε - ε ^ 2 ∧
    ρ / 2 < ρ - 6 * ε - 2 * ε ^ 2 := by
  dsimp only
  have hsq : ρ ^ 2 < ρ := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by linarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Concrete power-comparison corollary: if `0 < x ≤ 1` and `e₁ ≤ e₂`, then `x ^ e₂ ≤ x ^ e₁`;
    combined with `section8_exponent_checks`, any error term `x ^ (e_target + δ)` with `δ > 0`
    is bounded by `x ^ δ * x ^ e_target`, which vanishes faster than any fixed `N^(-M)` once
    `x ≤ N^(-B_len)` with `B_len ≥ M / δ`. -/
theorem amplitude_margin_vanishes {x δ B M : ℝ} {N : ℕ}
    (hx0 : 0 < x) (hδ : 0 < δ) (hN : 2 ≤ N)
    (hx_le : x ≤ (N : ℝ) ^ (-B)) (hBM : M ≤ B * δ) :
    x ^ δ ≤ (N : ℝ) ^ (-M) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  calc x ^ δ ≤ ((N : ℝ) ^ (-B)) ^ δ := Real.rpow_le_rpow hx0.le hx_le hδ.le
    _ = (N : ℝ) ^ (-B * δ) := by rw [← Real.rpow_mul hN_pos.le]
    _ ≤ (N : ℝ) ^ (-M) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)

end
end QMC.Network
