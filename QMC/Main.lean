import Mathlib.Tactic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import QMC.Statement
import QMC.Reduction.CslibMain

/-!
# Proof of `QMC.Statement.TriangularQMCIsQMAComplete`

Unconditionally proves `triangularQMC_QMAComplete : QMC.Statement.TriangularQMCIsQMAComplete`,
bridging the minimal standalone specification in `QMC/Statement.lean` to our verified
`cslib-frontier` `PromiseQMA (2/3) (1/3)` hardness and verifier infrastructure.
-/

set_option maxHeartbeats 800000

namespace QMC.Main

open scoped BigOperators
open Matrix Finset
open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM
open QMC.Statement QMC.Spin QMC.Routing QMC.Reduction
open QMC.QMA QMC.QMA.CslibHardness QMC.QMA.CslibMembership QMC.QMA.CslibVerifier

/-! ## Section 1: Exact Equivalence Between `QMC.Statement.qmcHam` and `InducedTriangularGraph.qmcOp` -/

lemma triAdj_iff_routing (u v : ℤ × ℤ) :
    QMC.Statement.triAdj u v = true ↔ QMC.Routing.triAdj u v := by
  simp [QMC.Statement.triAdj, QMC.Routing.triAdj, QMC.Routing.ptSub, QMC.Routing.dirList]

lemma triDeg_eq (G : InducedTriangularGraph) (i : Fin G.numQubits) :
    (G.sites.filter (QMC.Statement.triAdj G.sites[i.val])).length = G.deg i := by
  unfold InducedTriangularGraph.deg
  have hmap : G.sites = (List.finRange G.numQubits).map (fun j : Fin G.numQubits => G.sites[j.val]) := by
    apply List.ext_getElem (by simp [InducedTriangularGraph.numQubits])
    intro k hk1 hk2
    simp
  have hlen : (G.sites.filter (QMC.Statement.triAdj G.sites[i.val])).length =
      (((List.finRange G.numQubits).map (fun j : Fin G.numQubits => G.sites[j.val])).filter
        (QMC.Statement.triAdj G.sites[i.val])).length :=
    congrArg (fun l => (l.filter (QMC.Statement.triAdj G.sites[i.val])).length) hmap
  rw [hlen, List.filter_map, List.length_map]
  have hnodup : ((List.finRange G.numQubits).filter
      (QMC.Statement.triAdj G.sites[i.val] ∘ fun j : Fin G.numQubits => G.sites[j.val])).Nodup :=
    (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext j
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
    Function.comp_apply, Finset.mem_filter, Finset.mem_univ, triAdj_iff_routing]

lemma maxDegLeThree_iff_filter (G : InducedTriangularGraph) :
    (∀ u ∈ G.sites, (G.sites.filter (QMC.Statement.triAdj u)).length ≤ 3) ↔ G.MaxDegLeThree := by
  constructor
  · intro h i
    rw [← triDeg_eq G i]
    exact h G.sites[i.val] (List.getElem_mem i.isLt)
  · intro h u hu
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
    have := h ⟨k, hk⟩
    rwa [← triDeg_eq G ⟨k, hk⟩] at this

private lemma pauliSingletTerm_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j) (y z : Fin n → Bool) :
    let X (k : Fin n) := pauliXPow (Pi.single k true)
    let Z (k : Fin n) := pauliZPow (Pi.single k true)
    let Y (k : Fin n) := Complex.I • (X k * Z k)
    ((4 : ℂ)⁻¹ • (1 - X i * X j - Y i * Y j - Z i * Z j)) y z =
      (2 : ℂ)⁻¹ * ((if y = z then (1 : ℂ) else 0) - if y = z ∘ Equiv.swap i j then 1 else 0) := by
  intro X Z Y
  have hXmul : X i * X j = pauliXPow (Pi.single i true + Pi.single j true) :=
    pauliXPow_mul _ _
  have hZmul : Z i * Z j = pauliZPow (Pi.single i true + Pi.single j true) :=
    pauliZPow_mul _ _
  have hdot0 : (Pi.single j true : Fin n → Bool) ⬝ᵥ (Pi.single i true : Fin n → Bool) = false := by
    change ∑ k : Fin n, Pi.single j true k * Pi.single i true k = (0 : Bool)
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Pi.single_apply]
    by_cases hkj : k = j
    · subst hkj; simp [Ne.symm hij]
    · simp [hkj]
  have hZX : Z i * X j = X j * Z i := by
    dsimp only [X, Z]
    rw [pauliZPow_mul_pauliXPow, hdot0]
    simp [Cslib.BitString.signVal]
  have hYmul : Y i * Y j = -(pauliXPow (Pi.single i true + Pi.single j true) *
      pauliZPow (Pi.single i true + Pi.single j true)) := by
    dsimp only [Y]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    congr 1
    calc X i * Z i * (X j * Z j)
        = X i * (Z i * X j) * Z j := by simp only [Matrix.mul_assoc]
      _ = X i * (X j * Z i) * Z j := by rw [hZX]
      _ = (X i * X j) * (Z i * Z j) := by simp only [Matrix.mul_assoc]
      _ = pauliXPow (Pi.single i true + Pi.single j true) *
          pauliZPow (Pi.single i true + Pi.single j true) := by rw [hXmul, hZmul]
  rw [hXmul, hZmul, hYmul, sub_neg_eq_add]
  set e : Fin n → Bool := Pi.single i true + Pi.single j true
  have he_dot (w : Fin n → Bool) : e ⬝ᵥ w = xor (w i) (w j) := by
    simp only [e, dotProduct, Pi.add_apply, Pi.single_apply]
    have hsum : ∀ k : Fin n, ((if k = i then true else (0 : Bool)) + (if k = j then true else (0 : Bool))) * w k =
        if k = i then w i else if k = j then w j else (0 : Bool) := by
      intro k
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte, hij]; cases w k <;> decide
      · by_cases hkj : k = j
        · subst hkj; simp only [hki, ↓reduceIte]; cases w k <;> decide
        · simp only [hki, hkj, ↓reduceIte]; cases w k <;> decide
    rw [Finset.sum_congr rfl fun k _ => hsum k]
    have hsplit : (∑ k : Fin n, if k = i then w i else if k = j then w j else (0 : Bool)) =
        w i + w j := by
      rw [Finset.sum_eq_add i j hij
        (fun k _ ⟨hki, hkj⟩ => by rw [ite_eq_right hki, ite_eq_right hkj])
        (fun h => absurd (Finset.mem_univ i) h)
        (fun h => absurd (Finset.mem_univ j) h)]
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hij), ite_eq_left rfl]
    rw [hsplit]
    cases w i <;> cases w j <;> decide
  have hXZ_apply : (pauliXPow e * pauliZPow e) y z =
      if z = y + e then (Cslib.BitString.signVal (e ⬝ᵥ z) : ℂ) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · simp [pauliXPow, pauliZPow]
    · intro k _ hkz; simp [pauliZPow, hkz]
    · intro h; exact absurd (Finset.mem_univ z) h
  have hZ_apply : (pauliZPow e) y z =
      if y = z then (Cslib.BitString.signVal (e ⬝ᵥ z) : ℂ) else 0 := by
    by_cases hyz : y = z
    · subst hyz; simp [pauliZPow]
    · simp [pauliZPow, hyz]
  have hX_apply : (pauliXPow e) y z = if z = y + e then 1 else 0 := rfl
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
    hX_apply, hZ_apply, hXZ_apply, smul_eq_mul, he_dot]
  have hswap_eq (hne : z i ≠ z j) : (z = y + e) ↔ (y = z ∘ Equiv.swap i j) := by
    have hinv : z + e = z ∘ Equiv.swap i j := by
      funext k
      simp only [Pi.add_apply, e, Pi.single_apply, Function.comp_apply]
      by_cases hki : k = i
      · rw [hki, Equiv.swap_apply_left]; simp only [↓reduceIte, hij]
        cases hzi : z i <;> cases hzj : z j <;> simp_all <;> decide
      · by_cases hkj : k = j
        · rw [hkj, Equiv.swap_apply_right]; simp only [↓reduceIte]
          cases hzi : z i <;> cases hzj : z j <;> simp_all <;> decide
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]; simp [hki, hkj]
    rw [← hinv]
    constructor
    · intro h; subst h; funext k; simp only [Pi.add_apply]; cases y k <;> cases e k <;> decide
    · intro h; subst h; funext k; simp only [Pi.add_apply]; cases z k <;> cases e k <;> decide
  cases hzi : z i <;> cases hzj : z j
  · have hsw : z ∘ Equiv.swap i j = z := by
      funext k
      by_cases hki : k = i
      · rw [hki]; simp [hzi, hzj]
      · by_cases hkj : k = j
        · rw [hkj]; simp [hzi, hzj]
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
    rw [hsw]
    simp [Cslib.BitString.signVal]
  · have hne : z i ≠ z j := by rw [hzi, hzj]; decide
    have hs : (Cslib.BitString.signVal (xor false true) : ℂ) = -1 := by simp [Cslib.BitString.signVal]
    simp only [hswap_eq hne, hs]
    split_ifs <;> ring
  · have hne : z i ≠ z j := by rw [hzi, hzj]; decide
    have hs : (Cslib.BitString.signVal (xor true false) : ℂ) = -1 := by simp [Cslib.BitString.signVal]
    simp only [hswap_eq hne, hs]
    split_ifs <;> ring
  · have hsw : z ∘ Equiv.swap i j = z := by
      funext k
      by_cases hki : k = i
      · rw [hki]; simp [hzi, hzj]
      · by_cases hkj : k = j
        · rw [hkj]; simp [hzi, hzj]
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
    rw [hsw]
    simp [Cslib.BitString.signVal]

private lemma bitsFinEquiv_comp_swap {n : ℕ} (i j : Fin n) (z : Fin n → Bool) :
    bitsFinEquiv n (z ∘ Equiv.swap i j) = bitSwap n i j (bitsFinEquiv n z) := by
  apply (bitsFinEquiv n).symm.injective
  rw [Equiv.symm_apply_apply]
  funext k
  change (z ∘ Equiv.swap i j) k = (bitSwap n i j (bitsFinEquiv n z)).val.testBit k.val
  rw [bitSwap_testBit]
  have htb (m : Fin n) : (bitsFinEquiv n z).val.testBit m.val = z m := by
    change (bitsFinEquiv n).symm (bitsFinEquiv n z) m = z m
    rw [Equiv.symm_apply_apply]
  rw [htb i, htb j, htb k]
  by_cases hki : k = i
  · subst hki; simp
  · by_cases hkj : k = j
    · subst hkj
      have hne : k.val ≠ i.val := fun h => hki (Fin.ext h)
      simp [hne]
    · have h1 : k.val ≠ i.val := fun h => hki (Fin.ext h)
      have h2 : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      simp [h1, h2, Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Exact entrywise congruence between `QMC.Statement.qmcHam G.sites` and `G.qmcOp`. -/
lemma qmcHam_apply_eq_qmcOp (G : InducedTriangularGraph) (y z : Fin G.numQubits → Bool) :
    QMC.Statement.qmcHam G.sites y z =
      G.qmcOp (bitsFinEquiv G.numQubits y) (bitsFinEquiv G.numQubits z) := by
  unfold InducedTriangularGraph.qmcOp InducedTriangularGraph.edges
  conv_rhs => rw [Matrix.sum_apply, Finset.sum_filter, Fintype.sum_prod_type]
  unfold QMC.Statement.qmcHam
  dsimp only [InducedTriangularGraph.numQubits] at y z ⊢
  rw [Matrix.sum_apply]
  simp_rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hcond : (i < j ∧ QMC.Statement.triAdj G.sites[i] G.sites[j] = true) ↔
      (i.val < j.val ∧ QMC.Routing.triAdj G.sites[i.val] G.sites[j.val]) := by
    rw [triAdj_iff_routing]; rfl
  by_cases h1 : i < j ∧ QMC.Statement.triAdj G.sites[i] G.sites[j] = true
  · have h2 := hcond.mp h1
    rw [ite_eq_left h1, ite_eq_left h2]
    have hij : i ≠ j := ne_of_lt h1.1
    rw [pauliSingletTerm_apply hij]
    unfold singletProj swapOp
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    have hsw : bitSwap G.sites.length i j (bitsFinEquiv G.sites.length z) =
        bitsFinEquiv G.sites.length (z ∘ Equiv.swap i j) := (bitsFinEquiv_comp_swap i j z).symm
    change (2 : ℂ)⁻¹ * ((if y = z then (1 : ℂ) else 0) - if y = z ∘ Equiv.swap i j then 1 else 0) =
      (2 : ℂ)⁻¹ * ((if bitsFinEquiv G.sites.length y = bitsFinEquiv G.sites.length z then 1 else 0) -
        if bitsFinEquiv G.sites.length y = bitSwap G.sites.length i j (bitsFinEquiv G.sites.length z) then 1 else 0)
    rw [hsw]
    simp only [(bitsFinEquiv G.sites.length).injective.eq_iff]
  · have h2 : ¬(i.val < j.val ∧ QMC.Routing.triAdj G.sites[i.val] G.sites[j.val]) :=
      fun h => h1 (hcond.mpr h)
    rw [ite_eq_right h1, ite_eq_right h2]; simp

/-- Exact Rayleigh-quotient equality between `QMC.Statement.qmcHam G.sites` and `G.qmcOp`. -/
lemma rayleigh_qmcHam_eq_qmcOp (G : InducedTriangularGraph) (ψ : Qubits G.numQubits) :
    (star ψ.ofLp ⬝ᵥ (QMC.Statement.qmcHam G.sites *ᵥ ψ.ofLp)).re =
      rayleigh G.qmcOp (fun s => ψ.ofLp ((bitsFinEquiv G.numQubits).symm s)) := by
  unfold rayleigh
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  change ∑ y : Fin G.numQubits → Bool, star (ψ.ofLp y) * ∑ z : Fin G.numQubits → Bool,
      QMC.Statement.qmcHam G.sites y z * ψ.ofLp z = _
  rw [← (bitsFinEquiv G.numQubits).sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Equiv.symm_apply_apply]
  congr 1
  rw [← (bitsFinEquiv G.numQubits).sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp only
  rw [Equiv.symm_apply_apply, qmcHam_apply_eq_qmcOp G y z]

lemma normSq_bitsFinEquiv_eq_norm_sq {m : ℕ} (ψ : Qubits m) :
    normSq (fun s => ψ.ofLp ((bitsFinEquiv m).symm s)) = ‖ψ‖ ^ 2 := by
  unfold normSq
  rw [EuclideanSpace.norm_sq_eq, ← (bitsFinEquiv m).sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [Equiv.symm_apply_apply, Complex.normSq_eq_norm_sq]

/-! ## Section 2: Compactness Attainment of `maxEigenvalue` & `PromiseQMA`-Hardness -/

private lemma exists_maxEigenvalue_attained {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ v : Fin d → ℂ, normSq v = 1 ∧ rayleigh A v = maxEigenvalue A := by
  let S : Set (Fin d → ℂ) := { v | normSq v = 1 }
  have hcont_norm : Continuous (normSq (d := d)) := by
    unfold normSq; fun_prop
  have hclosed : IsClosed S := isClosed_eq hcont_norm continuous_const
  have hbound : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    have hle : Complex.normSq (v x) ≤ normSq v :=
      Finset.single_le_sum (fun y _ => Complex.normSq_nonneg (v y)) (Finset.mem_univ x)
    rw [hv, Complex.normSq_eq_norm_sq] at hle
    nlinarith [norm_nonneg (v x)]
  have hcomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbound
  have hne : S.Nonempty := by
    let e0 : Fin d → ℂ := fun x => if x = ⟨0, hd⟩ then 1 else 0
    refine ⟨e0, ?_⟩
    show normSq e0 = 1
    unfold normSq
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp [e0]
    · intro x _ hx; simp [e0, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcont_ray : Continuous (rayleigh A) := by
    unfold rayleigh
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def]
    fun_prop
  obtain ⟨v0, hv0_mem, hv0_max⟩ := hcomp.exists_isMaxOn hne hcont_ray.continuousOn
  refine ⟨v0, hv0_mem, ?_⟩
  apply le_antisymm
  · refine le_csSup ?_ ⟨v0, hv0_mem, rfl⟩
    refine ⟨rayleigh A v0, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    exact hv0_max hv
  · refine csSup_le ⟨rayleigh A v0, v0, hv0_mem, rfl⟩ ?_
    rintro r ⟨v, hv, rfl⟩
    exact hv0_max hv

/-- Polynomial-time map from `RawTriInstance` to `List (ℤ × ℤ) × ℚ × ℚ × ℕ`. -/
def rawToTri (inst : RawTriInstance) : List (ℤ × ℤ) × ℚ × ℚ × ℕ :=
  let V := inst.sites.map fun p => ((p.1 : ℤ), (p.2 : ℤ))
  let aZ : ℤ := if inst.aSign then -(inst.aNum : ℤ) else (inst.aNum : ℤ)
  let bZ : ℤ := if inst.bSign then -(inst.bNum : ℤ) else (inst.bNum : ℤ)
  (V, Rat.divInt aZ inst.denom, Rat.divInt bZ inst.denom, inst.denom)

private lemma computableInPolyTime_rawToTri :
    ComputableInPolyTime rawToTri encRawTriInstance encTriQMC := by
  let rawTupleToTri : ((Bool × ℕ) × (Bool × ℕ) × ℕ) × List (ℕ × ℕ) → List (ℤ × ℤ) × ℚ × ℚ × ℕ :=
    fun t =>
      let V := t.2.map fun p => ((p.1 : ℤ), (p.2 : ℤ))
      let aZ : ℤ := if t.1.1.1 then -(t.1.1.2 : ℤ) else (t.1.1.2 : ℤ)
      let bZ : ℤ := if t.1.2.1.1 then -(t.1.2.1.2 : ℤ) else (t.1.2.1.2 : ℤ)
      (V, Rat.divInt aZ t.1.2.2, Rat.divInt bZ t.1.2.2, t.1.2.2)
  have hmap : ComputableInPolyTime (fun ps : List (ℕ × ℕ) => ps.map fun p => ((p.1 : ℤ), (p.2 : ℤ)))
      (encList (encPair encUnary encUnary)) (encList (encPair encIntBin encIntBin)) := by
    have hp : ComputableInPolyTime (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ)))
        (encPair encUnary encUnary) (encPair encIntBin encIntBin) :=
      (ComputableInPolyTime.intBin_natCast_unary.comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.intBin_natCast_unary.comp (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.map hp
  have h1 : ComputableInPolyTime rawTupleToTri encRawTuple encTriQMC := by
    have hV : ComputableInPolyTime (fun t : ((Bool × ℕ) × (Bool × ℕ) × ℕ) × List (ℕ × ℕ) =>
        t.2.map fun p => ((p.1 : ℤ), (p.2 : ℤ))) encRawTuple (encList (encPair encIntBin encIntBin)) :=
      hmap.comp (ComputableInPolyTime.snd _ _)
    have ht1 : ComputableInPolyTime (fun t : ((Bool × ℕ) × (Bool × ℕ) × ℕ) × List (ℕ × ℕ) => t.1)
        encRawTuple (encPair (encPair encBool encUnary) (encPair (encPair encBool encUnary) encUnary)) :=
      ComputableInPolyTime.fst _ _
    have haS := ht1.fst'.fst'
    have haN : ComputableInPolyTime (fun t : ((Bool × ℕ) × (Bool × ℕ) × ℕ) × List (ℕ × ℕ) =>
        (t.1.1.2 : ℤ)) encRawTuple encIntBin :=
      ComputableInPolyTime.intBin_natCast_unary.comp ht1.fst'.snd'
    have hbS := ht1.snd'.fst'.fst'
    have hbN : ComputableInPolyTime (fun t : ((Bool × ℕ) × (Bool × ℕ) × ℕ) × List (ℕ × ℕ) =>
        (t.1.2.1.2 : ℤ)) encRawTuple encIntBin :=
      ComputableInPolyTime.intBin_natCast_unary.comp ht1.snd'.fst'.snd'
    have hdU := ht1.snd'.snd'
    have hdZ : ComputableInPolyTime (fun t : ((Bool × ℕ) × (Bool × ℕ) × ℕ) × List (ℕ × ℕ) =>
        (t.1.2.2 : ℤ)) encRawTuple encIntBin :=
      ComputableInPolyTime.intBin_natCast_unary.comp hdU
    have haZ := ComputableInPolyTime.ite' haS (ComputableInPolyTime.intBin_neg.comp haN) haN
    have hbZ := ComputableInPolyTime.ite' hbS (ComputableInPolyTime.intBin_neg.comp hbN) hbN
    have haQ := ComputableInPolyTime.rat_divInt' haZ hdZ
    have hbQ := ComputableInPolyTime.rat_divInt' hbZ hdZ
    exact hV.prod (haQ.prod (hbQ.prod hdU))
  have hparse : ComputableInPolyTime (fun inst : RawTriInstance => parseRawTuple (encRawTriInstance inst))
      encRawTriInstance encRawTuple :=
    computableInPolyTime_parseRawTuple.comp (ComputableInPolyTime.of_eq fun _ => rfl)
  refine (h1.comp hparse).of_enc_eq fun inst => ?_
  have hp : parseRawTuple (encRawTriInstance inst) =
      (((inst.aSign, inst.aNum), (inst.bSign, inst.bNum), inst.denom), inst.sites) :=
    parseRawTuple_encode inst
  dsimp only [Function.comp_apply]
  rw [hp]; rfl

private lemma rawToTri_gap (inst : RawTriInstance) (hwf : inst.WellFormed) :
    ((Rat.divInt (if inst.aSign then -(inst.aNum : ℤ) else (inst.aNum : ℤ)) inst.denom : ℚ) : ℝ) +
      (inst.denom : ℝ)⁻¹ ≤
      ((Rat.divInt (if inst.bSign then -(inst.bNum : ℤ) else (inst.bNum : ℤ)) inst.denom : ℚ) : ℝ) := by
  have ha_cast : ((Rat.divInt (if inst.aSign then -(inst.aNum : ℤ) else (inst.aNum : ℤ)) inst.denom : ℚ) : ℝ) =
      signedRatR inst.aSign inst.aNum inst.denom := by
    rw [Rat.cast_divInt]; unfold signedRatR; cases inst.aSign <;> simp
  have hb_cast : ((Rat.divInt (if inst.bSign then -(inst.bNum : ℤ) else (inst.bNum : ℤ)) inst.denom : ℚ) : ℝ) =
      signedRatR inst.bSign inst.bNum inst.denom := by
    rw [Rat.cast_divInt]; unfold signedRatR; cases inst.bSign <;> simp
  rw [ha_cast, hb_cast]
  have hdpos : (0 : ℝ) < (inst.denom : ℝ) := Nat.cast_pos.mpr hwf.2.2.1
  have hlt := hwf.2.2.2
  unfold signedRatR at hlt ⊢
  let aZ : ℤ := if inst.aSign then -(inst.aNum : ℤ) else (inst.aNum : ℤ)
  let bZ : ℤ := if inst.bSign then -(inst.bNum : ℤ) else (inst.bNum : ℤ)
  have haZ : (aZ : ℝ) = if inst.aSign then -(inst.aNum : ℝ) else (inst.aNum : ℝ) := by
    dsimp [aZ]; cases inst.aSign <;> simp
  have hbZ : (bZ : ℝ) = if inst.bSign then -(inst.bNum : ℝ) else (inst.bNum : ℝ) := by
    dsimp [bZ]; cases inst.bSign <;> simp
  rw [← haZ, ← hbZ] at hlt ⊢
  have hltZ : aZ < bZ := by
    have hltR : (aZ : ℝ) < (bZ : ℝ) := (div_lt_div_iff_of_pos_right hdpos).mp hlt
    exact_mod_cast hltR
  have hleZ : (aZ : ℝ) + 1 ≤ (bZ : ℝ) := by exact_mod_cast (show aZ + 1 ≤ bZ by omega)
  rw [inv_eq_one_div, ← add_div]
  exact (div_le_div_iff_of_pos_right hdpos).mpr hleZ

/-- Polynomial-time Karp reduction from `unitInducedQMCCslib` to `triangularQMC`. -/
theorem unitInducedQMCCslib_reducible_triangularQMC :
    Cslib.Complexity.PromiseProblem.PolyTimeReducible encRawTriInstance encTriQMC
      unitInducedQMCCslib triangularQMC := by
  refine ⟨rawToTri, computableInPolyTime_rawToTri, ?_, ?_⟩
  · intro inst hyes
    obtain ⟨hge, hwf⟩ := hyes
    have hwf' : inst.WellFormed := hwf
    have hge' : signedRatR inst.bSign inst.bNum inst.denom ≤ maxEigenvalue (inst.toGraph hwf').qmcOp := by
      change signedRatR inst.bSign inst.bNum inst.denom ≤
        (@dite _ inst.WellFormed (Classical.propDecidable _)
          (fun h => maxEigenvalue (inst.toGraph h).qmcOp) (fun _ => 0)) at hge
      rwa [dite_eq_left hwf'] at hge
    let G := inst.toGraph hwf'
    have hb_cast : ((Rat.divInt (if inst.bSign then -(inst.bNum : ℤ) else (inst.bNum : ℤ)) inst.denom : ℚ) : ℝ) =
        signedRatR inst.bSign inst.bNum inst.denom := by
      rw [Rat.cast_divInt]; unfold signedRatR; cases inst.bSign <;> simp
    obtain ⟨v0, hv0_norm, hv0_max⟩ := exists_maxEigenvalue_attained (by positivity : 0 < 2 ^ G.numQubits) G.qmcOp
    let ψ : Qubits G.numQubits := WithLp.toLp 2 (fun y => v0 (bitsFinEquiv G.numQubits y))
    have hψ_norm : ‖ψ‖ = 1 := by
      have hsq : ‖ψ‖ ^ 2 = 1 := by
        rw [← normSq_bitsFinEquiv_eq_norm_sq ψ]
        have hfun : (fun s => ψ.ofLp ((bitsFinEquiv G.numQubits).symm s)) = v0 := by
          funext s; simp [ψ]
        rw [hfun, hv0_norm]
      nlinarith [norm_nonneg ψ]
    have hψ_ray : (star ψ.ofLp ⬝ᵥ (QMC.Statement.qmcHam G.sites *ᵥ ψ.ofLp)).re = maxEigenvalue G.qmcOp := by
      rw [rayleigh_qmcHam_eq_qmcOp G ψ, ← hv0_max]
      congr 1; funext s; simp [ψ]
    refine ⟨hwf'.1, (maxDegLeThree_iff_filter G).mpr (hwf'.2.1 hwf'.1), hwf'.2.2.1,
      rawToTri_gap inst hwf', ψ, hψ_norm, ?_⟩
    rw [hb_cast]
    change signedRatR inst.bSign inst.bNum inst.denom ≤
      (star ψ.ofLp ⬝ᵥ (QMC.Statement.qmcHam G.sites *ᵥ ψ.ofLp)).re
    rw [hψ_ray]; exact hge'
  · intro inst hno
    obtain ⟨⟨hle, _⟩, hwf⟩ := hno
    have hwf' : inst.WellFormed := hwf
    have hle' : maxEigenvalue (inst.toGraph hwf').qmcOp ≤ signedRatR inst.aSign inst.aNum inst.denom := by
      change (@dite _ inst.WellFormed (Classical.propDecidable _)
          (fun h => maxEigenvalue (inst.toGraph h).qmcOp) (fun _ => 0)) ≤ _ at hle
      rwa [dite_eq_left hwf'] at hle
    let G := inst.toGraph hwf'
    have ha_cast : ((Rat.divInt (if inst.aSign then -(inst.aNum : ℤ) else (inst.aNum : ℤ)) inst.denom : ℚ) : ℝ) =
        signedRatR inst.aSign inst.aNum inst.denom := by
      rw [Rat.cast_divInt]; unfold signedRatR; cases inst.aSign <;> simp
    refine ⟨hwf'.1, (maxDegLeThree_iff_filter G).mpr (hwf'.2.1 hwf'.1), hwf'.2.2.1,
      rawToTri_gap inst hwf', fun ψ hψ => ?_⟩
    rw [ha_cast]
    let ψG : Qubits G.numQubits := ψ
    have hψG : ‖ψG‖ = 1 := hψ
    change (star ψG.ofLp ⬝ᵥ (QMC.Statement.qmcHam G.sites *ᵥ ψG.ofLp)).re ≤
      signedRatR inst.aSign inst.aNum inst.denom
    rw [rayleigh_qmcHam_eq_qmcOp G ψG]
    have hnorm : normSq (fun s => ψG.ofLp ((bitsFinEquiv G.numQubits).symm s)) = 1 := by
      rw [normSq_bitsFinEquiv_eq_norm_sq, hψG, one_pow]
    have hbdd : BddAbove { r : ℝ | ∃ v : Fin (2 ^ G.numQubits) → ℂ, normSq v = 1 ∧ rayleigh G.qmcOp v = r } := by
      refine ⟨(2 ^ G.numQubits : ℝ) * (∑ x : Fin (2 ^ G.numQubits), ∑ y : Fin (2 ^ G.numQubits), ‖G.qmcOp x y‖), ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      unfold rayleigh
      have hcomp : ∀ x : Fin (2 ^ G.numQubits), ‖w x‖ ≤ 1 := fun x => by
        have h1 : Complex.normSq (w x) ≤ normSq w :=
          Finset.single_le_sum (fun y _ => Complex.normSq_nonneg (w y)) (Finset.mem_univ x)
        rw [hw, Complex.normSq_eq_norm_sq] at h1
        nlinarith [norm_nonneg (w x)]
      calc (star w ⬝ᵥ (G.qmcOp *ᵥ w)).re
          ≤ ‖star w ⬝ᵥ (G.qmcOp *ᵥ w)‖ := Complex.re_le_norm _
        _ ≤ ∑ x, ‖star (w x) * ∑ y, G.qmcOp x y * w y‖ := norm_sum_le _ _
        _ ≤ ∑ x, ∑ y, ‖G.qmcOp x y‖ := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [norm_mul, RCLike.star_def, Complex.norm_conj]
            calc ‖w x‖ * ‖∑ y, G.qmcOp x y * w y‖
                ≤ 1 * ∑ y, ‖G.qmcOp x y * w y‖ :=
                  mul_le_mul (hcomp x) (norm_sum_le _ _) (norm_nonneg _) zero_le_one
              _ = ∑ y, ‖G.qmcOp x y‖ * ‖w y‖ := by simp only [one_mul, norm_mul]
              _ ≤ ∑ y, ‖G.qmcOp x y‖ := Finset.sum_le_sum fun y _ =>
                  mul_le_of_le_one_right (norm_nonneg _) (hcomp y)
        _ ≤ (2 ^ G.numQubits : ℝ) * ∑ x, ∑ y, ‖G.qmcOp x y‖ := by
            have hnn : 0 ≤ ∑ x : Fin (2 ^ G.numQubits), ∑ y : Fin (2 ^ G.numQubits), ‖G.qmcOp x y‖ :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
            have h1 : (1 : ℝ) ≤ (2 ^ G.numQubits : ℝ) := by exact_mod_cast Nat.one_le_two_pow
            nlinarith
    have hle_max : rayleigh G.qmcOp (fun s => ψG.ofLp ((bitsFinEquiv G.numQubits).symm s)) ≤
        maxEigenvalue G.qmcOp :=
      le_csSup hbdd ⟨_, hnorm, rfl⟩
    exact le_trans hle_max hle'

/-- **`PromiseQMA`-Hardness for `QMC.Statement.triangularQMC`**. -/
theorem triangularQMC_QMAHard
    {α : Type} (enc : α ↪ List Bool) (P : Cslib.Complexity.PromiseProblem α)
    (hP : P ∈ PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) enc) :
    Cslib.Complexity.PromiseProblem.PolyTimeReducible enc encTriQMC P triangularQMC :=
  (unitInducedQMCCslib_QMAHard enc P hP).trans unitInducedQMCCslib_reducible_triangularQMC

/-! ## Section 3: `PromiseQMA (2/3) (1/3)` Membership for `QMC.Statement.triangularQMC` -/

abbrev TriInst := List (ℤ × ℤ) × ℚ × ℚ × ℕ

/-- Enumerate all ordered induced edges `(i, j)` with `i < j < V.length` and `triAdj V[i] V[j]`. -/
def triEdges (V : List (ℤ × ℤ)) : List (ℕ × ℕ) :=
  (List.range V.length).flatMap fun i =>
    (List.range V.length).flatMap fun j =>
      if decide (i < j) && QMC.Statement.triAdj (V.getD i (0, 0)) (V.getD j (0, 0)) then [(i, j)] else []

private lemma mem_triEdges_iff {V : List (ℤ × ℤ)} {e : ℕ × ℕ} :
    e ∈ triEdges V ↔
      ∃ (hi : e.1 < V.length) (hj : e.2 < V.length),
        e.1 < e.2 ∧ QMC.Statement.triAdj V[e.1] V[e.2] = true := by
  unfold triEdges
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, hmem⟩
    split_ifs at hmem with hcond
    · simp only [List.mem_singleton] at hmem; subst hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      refine ⟨hi, hj, hcond.1, ?_⟩
      have h2 := hcond.2
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at h2
      exact h2
    · cases hmem
  · rintro ⟨hi, hj, hlt, hadj⟩
    refine ⟨e.1, hi, e.2, hj, ?_⟩
    have hcond : (decide (e.1 < e.2) && QMC.Statement.triAdj (V.getD e.1 (0, 0)) (V.getD e.2 (0, 0))) = true := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
      simp [hlt, hadj]
    rw [ite_eq_left hcond]; simp

private lemma triEdges_nodup (V : List (ℤ × ℤ)) : (triEdges V).Nodup := by
  unfold triEdges
  refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun j _ => ?_, ?_⟩
    · split_ifs <;> simp
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab e he1 he2
      dsimp only at he1 he2
      split_ifs at he1 <;> split_ifs at he2 <;> simp_all
  · rw [List.pairwise_iff_getElem]
    intro a b ha hb hab e he1 he2
    simp only [List.mem_flatMap, List.mem_range] at he1 he2
    obtain ⟨j1, _, h1⟩ := he1
    obtain ⟨j2, _, h2⟩ := he2
    split_ifs at h1 <;> split_ifs at h2 <;> simp_all

private lemma triEdges_length_le_sq (V : List (ℤ × ℤ)) :
    (triEdges V).length ≤ V.length * V.length := by
  have hsub : (triEdges V).toFinset ⊆ (Finset.range V.length ×ˢ Finset.range V.length) := by
    intro e he
    rw [List.mem_toFinset, mem_triEdges_iff] at he
    obtain ⟨hi, hj, _, _⟩ := he
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (triEdges_nodup V), Finset.card_product, Finset.card_range] at hcard
  exact hcard

private lemma length_le_encTriQMC (inst : TriInst) :
    inst.1.length ≤ (encTriQMC inst).length ∧ inst.2.2.2 ≤ (encTriQMC inst).length := by
  rcases inst with ⟨V, a, b, k⟩
  have hV_len : V.length ≤ (encList (encPair encIntBin encIntBin) V).length := by
    induction V with
    | nil => simp
    | cons p ps ih =>
      rw [encList_cons, List.length_append, Turing.MultiTapeTM.length_frame]
      simp only [List.length_cons]
      omega
  have h1 : (encList (encPair encIntBin encIntBin) V).length ≤ (encTriQMC (V, a, b, k)).length :=
    length_le_encPair_left (encList (encPair encIntBin encIntBin))
      (encPair encRat (encPair encRat encUnary)) (V, a, b, k)
  have hk_len : k ≤ (encTriQMC (V, a, b, k)).length := by
    have h2 : (encPair encRat (encPair encRat encUnary) (a, b, k)).length ≤ (encTriQMC (V, a, b, k)).length :=
      length_le_encPair_right (encList (encPair encIntBin encIntBin))
        (encPair encRat (encPair encRat encUnary)) (V, a, b, k)
    have h3 : (encPair encRat encUnary (b, k)).length ≤ (encPair encRat (encPair encRat encUnary) (a, b, k)).length :=
      length_le_encPair_right encRat (encPair encRat encUnary) (a, b, k)
    have h4 : (encUnary k).length ≤ (encPair encRat encUnary (b, k)).length :=
      length_le_encPair_right encRat encUnary (b, k)
    have h5 : (encUnary k).length = k := by simp
    omega
  exact ⟨le_trans hV_len h1, hk_len⟩

/-- Mode classification for `triangularQMC`:
    `0` = trivial reject (`b > |E|`), `1` = trivial accept (`a < 0` or `|E| = 0 ∧ b ≤ 0`),
    `2` = non-trivial spectral test (`0 < |E|`, `0 ≤ a`, `b ≤ |E|`). -/
def triClassify (E : ℕ) (a b : ℚ) : ℕ :=
  if E = 0 then (if b ≤ 0 then 1 else 0)
  else if a < 0 then 1
  else if (E : ℚ) < b then 0
  else 2

/-- Bias acceptance threshold `K = ⌊(1 - (a + b) / (2 * M)) * L⌋₊`, where `M = 2 ^ hLog n` and `L = 2 ^ kLog n`. -/
def triBiasCount (n : ℕ) (a b : ℚ) : ℕ :=
  let M : ℕ := 2 ^ hLog n
  let L : ℕ := 2 ^ kLog n
  (((1 : ℚ) - (a + b) / (2 * (M : ℚ))) * (L : ℚ)).floor.toNat

def triDoTestTyped (p : TriInst × List Bool) : Bool :=
  let n := (encTriQMC p.1).length
  let edges := triEdges p.1.1
  let mode := triClassify edges.length p.1.2.1 p.1.2.2.1
  let coin := p.2.getD 0 false
  let rIdx := ofBits ((p.2.drop 1).take (hLog n))
  decide (mode = 2) && !coin && decide (rIdx < edges.length)

def triBiasAccTyped (p : TriInst × List Bool) : Bool :=
  let n := (encTriQMC p.1).length
  let edges := triEdges p.1.1
  let mode := triClassify edges.length p.1.2.1 p.1.2.2.1
  let coin := p.2.getD 0 false
  let sIdx := ofBits ((p.2.drop 1).take (kLog n))
  if mode = 1 then true
  else if mode = 2 then coin && decide (sIdx < triBiasCount n p.1.2.1 p.1.2.2.1)
  else false

def triEndpointTyped (p : TriInst × List Bool) : Bool :=
  let n := (encTriQMC p.1).length
  let edges := triEdges p.1.1
  let mode := triClassify edges.length p.1.2.1 p.1.2.2.1
  let isV := p.2.getD 0 false
  let coin := p.2.getD 1 false
  let rest := p.2.drop 2
  let rIdx := ofBits ((rest.take (kLog n)).take (hLog n))
  let idx := (rest.drop (kLog n)).count true
  let e := edges.getD rIdx (0, 0)
  decide (mode = 2) && !coin && decide (rIdx < edges.length) &&
    decide (idx = if isV then e.2 else e.1)

private lemma computableInPolyTime_triAdj :
    ComputableInPolyTime (fun p : (ℤ × ℤ) × (ℤ × ℤ) => QMC.Statement.triAdj p.1 p.2)
      (encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin)) encBool := by
  let E := encPair (encPair encIntBin encIntBin) (encPair encIntBin encIntBin)
  have hdx : ComputableInPolyTime (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2.1 - p.1.1) E encIntBin :=
    ComputableInPolyTime.intBin_sub' ((ComputableInPolyTime.snd _ _).fst') ((ComputableInPolyTime.fst _ _).fst')
  have hdy : ComputableInPolyTime (fun p : (ℤ × ℤ) × (ℤ × ℤ) => p.2.2 - p.1.2) E encIntBin :=
    ComputableInPolyTime.intBin_sub' ((ComputableInPolyTime.snd _ _).snd') ((ComputableInPolyTime.fst _ _).snd')
  have heq (dx dy : ℤ) : ComputableInPolyTime (fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
      decide (p.2.1 - p.1.1 = dx) && decide (p.2.2 - p.1.2 = dy)) E encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.decide_eq' hdx (ComputableInPolyTime.const dx)).prod
       (ComputableInPolyTime.decide_eq' hdy (ComputableInPolyTime.const dy)))
  have hor {f g : (ℤ × ℤ) × (ℤ × ℤ) → Bool}
      (hf : ComputableInPolyTime f E encBool) (hg : ComputableInPolyTime g E encBool) :
      ComputableInPolyTime (fun p => f p || g p) E encBool :=
    ComputableInPolyTime.bool_or.comp (hf.prod hg)
  have hall :=
    hor (heq 1 0) (hor (heq 0 1) (hor (heq (-1) 1) (hor (heq (-1) 0) (hor (heq 0 (-1)) (heq 1 (-1))))))
  exact hall.of_enc_eq fun p => congrArg encBool (by
    simp only [QMC.Statement.triAdj, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      Bool.decide_or, Bool.decide_and])

private lemma computableInPolyTime_triEdges :
    ComputableInPolyTime triEdges (encList (encPair encIntBin encIntBin))
      (encList (encPair encUnary encUnary)) := by
  unfold triEdges
  have hpred : ComputableInPolyTime
      (fun q : (List (ℤ × ℤ) × ℕ) × ℕ =>
        decide (q.1.2 < q.2) &&
          QMC.Statement.triAdj (q.1.1.getD q.1.2 (0, 0)) (q.1.1.getD q.2 (0, 0)))
      (encPair (encPair (encList (encPair encIntBin encIntBin)) encUnary) encUnary) encBool := by
    let E := encPair (encPair (encList (encPair encIntBin encIntBin)) encUnary) encUnary
    have hl : ComputableInPolyTime (fun q : (List (ℤ × ℤ) × ℕ) × ℕ => q.1.1) E
        (encList (encPair encIntBin encIntBin)) := (ComputableInPolyTime.fst _ _).fst'
    have hi : ComputableInPolyTime (fun q : (List (ℤ × ℤ) × ℕ) × ℕ => q.1.2) E encUnary :=
      (ComputableInPolyTime.fst _ _).snd'
    have hj : ComputableInPolyTime (fun q : (List (ℤ × ℤ) × ℕ) × ℕ => q.2) E encUnary :=
      ComputableInPolyTime.snd _ _
    have hgi := (computableInPolyTime_listGetD (encPair encIntBin encIntBin) (0, 0)).comp (hl.prod hi)
    have hgj := (computableInPolyTime_listGetD (encPair encIntBin encIntBin) (0, 0)).comp (hl.prod hj)
    have hadj := computableInPolyTime_triAdj.comp (hgi.prod hgj)
    have hlt := ComputableInPolyTime.unary_lt' hi hj
    exact ComputableInPolyTime.bool_and.comp (hlt.prod hadj)
  fun_prop

private lemma computableInPolyTime_triClassify :
    ComputableInPolyTime (fun p : TriInst × List Bool =>
        triClassify (triEdges p.1.1).length p.1.2.1 p.1.2.2.1)
      (encPair encTriQMC encBits) encUnary := by
  let E := encPair encTriQMC encBits
  have hp1 : ComputableInPolyTime (fun p : TriInst × List Bool => p.1) E encTriQMC :=
    ComputableInPolyTime.fst _ _
  have hV := hp1.fst'
  have ha := hp1.snd'.fst'
  have hb := hp1.snd'.snd'.fst'
  have hE : ComputableInPolyTime (fun p : TriInst × List Bool => (triEdges p.1.1).length) E encUnary :=
    (ComputableInPolyTime.length (encPair encUnary encUnary)).comp (computableInPolyTime_triEdges.comp hV)
  have hEQ : ComputableInPolyTime (fun p : TriInst × List Bool => ((triEdges p.1.1).length : ℚ)) E encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hE)
  have hE0 := ComputableInPolyTime.decide_eq' hE (ComputableInPolyTime.const (0 : ℕ))
  have hb0 := ComputableInPolyTime.rat_le' hb (ComputableInPolyTime.const (0 : ℚ))
  have ha0 := ComputableInPolyTime.rat_lt' ha (ComputableInPolyTime.const (0 : ℚ))
  have hEb := ComputableInPolyTime.rat_lt' hEQ hb
  have hres : ComputableInPolyTime (fun p : TriInst × List Bool =>
      if decide ((triEdges p.1.1).length = 0) then
        if decide (p.1.2.2.1 ≤ 0) then (1 : ℕ) else 0
      else if decide (p.1.2.1 < 0) then 1
      else if decide (((triEdges p.1.1).length : ℚ) < p.1.2.2.1) then 0 else 2) E encUnary :=
    ComputableInPolyTime.ite' hE0
      (ComputableInPolyTime.ite' hb0 (ComputableInPolyTime.const (1 : ℕ)) (ComputableInPolyTime.const (0 : ℕ)))
      (ComputableInPolyTime.ite' ha0 (ComputableInPolyTime.const (1 : ℕ))
        (ComputableInPolyTime.ite' hEb (ComputableInPolyTime.const (0 : ℕ)) (ComputableInPolyTime.const (2 : ℕ))))
  exact hres.of_enc_eq fun p => congrArg encUnary (by unfold triClassify; simp)

private lemma computableInPolyTime_triDoTestTyped :
    ComputableInPolyTime triDoTestTyped (encPair encTriQMC encBits) encBool := by
  let E := encPair encTriQMC encBits
  have hp1 : ComputableInPolyTime (fun p : TriInst × List Bool => p.1) E encTriQMC :=
    ComputableInPolyTime.fst _ _
  have hp2 : ComputableInPolyTime (fun p : TriInst × List Bool => p.2) E encBits :=
    ComputableInPolyTime.snd _ _
  have hn : ComputableInPolyTime (fun p : TriInst × List Bool => (encTriQMC p.1).length) E encUnary :=
    (ComputableInPolyTime.encoding_length encTriQMC).comp hp1
  have hh := computableInPolyTime_hLog.comp hn
  have hE : ComputableInPolyTime (fun p : TriInst × List Bool => (triEdges p.1.1).length) E encUnary :=
    (ComputableInPolyTime.length (encPair encUnary encUnary)).comp (computableInPolyTime_triEdges.comp hp1.fst')
  have hm2 := ComputableInPolyTime.decide_eq' computableInPolyTime_triClassify (ComputableInPolyTime.const (2 : ℕ))
  have hc0 : ComputableInPolyTime (fun p : TriInst × List Bool => !(p.2.getD 0 false)) E encBool :=
    ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.bitsGetD false).comp (hp2.prod (ComputableInPolyTime.const 0)))
  have hdrop1 := ComputableInPolyTime.bitsDropWithInput hp2 (ComputableInPolyTime.const 1)
  have hrIdx : ComputableInPolyTime
      (fun p : TriInst × List Bool => ofBits ((p.2.drop 1).take (hLog (encTriQMC p.1).length))) E encNat :=
    ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.bitsTakeWithInput hdrop1 hh)
  have hrlt := ComputableInPolyTime.binary_lt' hrIdx (ComputableInPolyTime.unary_to_binary.comp hE)
  exact (ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (hm2.prod hc0)).prod hrlt)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_triBiasAccTyped :
    ComputableInPolyTime triBiasAccTyped (encPair encTriQMC encBits) encBool := by
  let E := encPair encTriQMC encBits
  have hp1 : ComputableInPolyTime (fun p : TriInst × List Bool => p.1) E encTriQMC :=
    ComputableInPolyTime.fst _ _
  have hp2 : ComputableInPolyTime (fun p : TriInst × List Bool => p.2) E encBits :=
    ComputableInPolyTime.snd _ _
  have hn : ComputableInPolyTime (fun p : TriInst × List Bool => (encTriQMC p.1).length) E encUnary :=
    (ComputableInPolyTime.encoding_length encTriQMC).comp hp1
  have hh := computableInPolyTime_hLog.comp hn
  have hk := computableInPolyTime_kLog.comp hn
  have ha := hp1.snd'.fst'
  have hb := hp1.snd'.snd'.fst'
  have hM : ComputableInPolyTime (fun p : TriInst × List Bool => 2 ^ hLog (encTriQMC p.1).length) E encNat :=
    ComputableInPolyTime.binary_two_pow.comp hh
  have hL : ComputableInPolyTime (fun p : TriInst × List Bool => 2 ^ kLog (encTriQMC p.1).length) E encNat :=
    ComputableInPolyTime.binary_two_pow.comp hk
  have hMQ : ComputableInPolyTime (fun p : TriInst × List Bool => ((2 ^ hLog (encTriQMC p.1).length : ℕ) : ℚ)) E encRat :=
    ComputableInPolyTime.rat_natCast.comp hM
  have hLQ : ComputableInPolyTime (fun p : TriInst × List Bool => ((2 ^ kLog (encTriQMC p.1).length : ℕ) : ℚ)) E encRat :=
    ComputableInPolyTime.rat_natCast.comp hL
  have hbias : ComputableInPolyTime (fun p : TriInst × List Bool =>
      triBiasCount (encTriQMC p.1).length p.1.2.1 p.1.2.2.1) E encNat := by
    unfold triBiasCount
    have hq : ComputableInPolyTime (fun p : TriInst × List Bool =>
        ((1 : ℚ) - (p.1.2.1 + p.1.2.2.1) / (2 * ((2 ^ hLog (encTriQMC p.1).length : ℕ) : ℚ))) *
          ((2 ^ kLog (encTriQMC p.1).length : ℕ) : ℚ)) E encRat := by
      have hab := ComputableInPolyTime.rat_add' ha hb
      have h2M := ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (2 : ℚ)) hMQ
      have hdiv := ComputableInPolyTime.rat_div' hab h2M
      have hsub := ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const (1 : ℚ)) hdiv
      exact ComputableInPolyTime.rat_mul' hsub hLQ
    exact ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.rat_floor.comp hq)
  have hm1 := ComputableInPolyTime.decide_eq' computableInPolyTime_triClassify (ComputableInPolyTime.const (1 : ℕ))
  have hm2 := ComputableInPolyTime.decide_eq' computableInPolyTime_triClassify (ComputableInPolyTime.const (2 : ℕ))
  have hc0 : ComputableInPolyTime (fun p : TriInst × List Bool => p.2.getD 0 false) E encBool :=
    (ComputableInPolyTime.bitsGetD false).comp (hp2.prod (ComputableInPolyTime.const 0))
  have hdrop1 := ComputableInPolyTime.bitsDropWithInput hp2 (ComputableInPolyTime.const 1)
  have hsIdx : ComputableInPolyTime
      (fun p : TriInst × List Bool => ofBits ((p.2.drop 1).take (kLog (encTriQMC p.1).length))) E encNat :=
    ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.bitsTakeWithInput hdrop1 hk)
  have hlt := ComputableInPolyTime.binary_lt' hsIdx hbias
  have hbranch2 := ComputableInPolyTime.bool_and.comp (hc0.prod hlt)
  exact (ComputableInPolyTime.ite' hm1 (ComputableInPolyTime.const true)
    (ComputableInPolyTime.ite' hm2 hbranch2 (ComputableInPolyTime.const false))).of_enc_eq fun p =>
    congrArg encBool (by unfold triBiasAccTyped; simp)

private lemma computableInPolyTime_triEndpointTyped :
    ComputableInPolyTime triEndpointTyped (encPair encTriQMC encBits) encBool := by
  let E := encPair encTriQMC encBits
  have hp1 : ComputableInPolyTime (fun p : TriInst × List Bool => p.1) E encTriQMC :=
    ComputableInPolyTime.fst _ _
  have hp2 : ComputableInPolyTime (fun p : TriInst × List Bool => p.2) E encBits :=
    ComputableInPolyTime.snd _ _
  have hn : ComputableInPolyTime (fun p : TriInst × List Bool => (encTriQMC p.1).length) E encUnary :=
    (ComputableInPolyTime.encoding_length encTriQMC).comp hp1
  have hh := computableInPolyTime_hLog.comp hn
  have hk := computableInPolyTime_kLog.comp hn
  have hedges := computableInPolyTime_triEdges.comp hp1.fst'
  have hE : ComputableInPolyTime (fun p : TriInst × List Bool => (triEdges p.1.1).length) E encUnary :=
    (ComputableInPolyTime.length (encPair encUnary encUnary)).comp hedges
  have hm2 := ComputableInPolyTime.decide_eq' computableInPolyTime_triClassify (ComputableInPolyTime.const (2 : ℕ))
  have hisV : ComputableInPolyTime (fun p : TriInst × List Bool => p.2.getD 0 false) E encBool :=
    (ComputableInPolyTime.bitsGetD false).comp (hp2.prod (ComputableInPolyTime.const 0))
  have hc1 : ComputableInPolyTime (fun p : TriInst × List Bool => !(p.2.getD 1 false)) E encBool :=
    ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.bitsGetD false).comp (hp2.prod (ComputableInPolyTime.const 1)))
  have hrest := ComputableInPolyTime.bitsDropWithInput hp2 (ComputableInPolyTime.const 2)
  have hrBits := ComputableInPolyTime.bitsTakeWithInput hrest hk
  have hrIdxBin : ComputableInPolyTime
      (fun p : TriInst × List Bool => ofBits (((p.2.drop 2).take (kLog (encTriQMC p.1).length)).take (hLog (encTriQMC p.1).length)))
      E encNat :=
    ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.bitsTakeWithInput hrBits hh)
  have hEbin := ComputableInPolyTime.unary_to_binary.comp hE
  have hrlt := ComputableInPolyTime.binary_lt' hrIdxBin hEbin
  have hrMinU := ComputableInPolyTime.binary_min_unary' hE hrIdxBin
  have hedge := (computableInPolyTime_listGetD (encPair encUnary encUnary) (0, 0)).comp (hedges.prod hrMinU)
  have htarget := ComputableInPolyTime.ite' hisV hedge.snd' hedge.fst'
  have hcount : ComputableInPolyTime (fun l : List Bool => l.count true) encBits encUnary := by
    have : (fun l : List Bool => l.count true) = (fun l : List Bool => (l.filter fun b => b).length) := by
      funext l; induction l with
      | nil => simp
      | cons b l ih => cases b <;> simp [ih]
    rw [this]; fun_prop
  have hidx : ComputableInPolyTime
      (fun p : TriInst × List Bool => ((p.2.drop 2).drop (kLog (encTriQMC p.1).length)).count true) E encUnary :=
    hcount.comp (ComputableInPolyTime.bitsDropWithInput hrest hk)
  have heq := ComputableInPolyTime.decide_eq' hidx htarget
  have hall := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hm2.prod hc1)).prod hrlt)).prod heq)
  refine hall.of_enc_eq fun p => congrArg encBool ?_
  unfold triEndpointTyped
  dsimp only
  by_cases hlt : ofBits (((p.2.drop 2).take (kLog (encTriQMC p.1).length)).take (hLog (encTriQMC p.1).length)) <
      (triEdges p.1.1).length
  · simp [hlt, Nat.min_eq_right hlt.le]
  · simp [hlt]

/-- Total bitstring oracle for `triangularQMC` obtained via `exists_pair_bool_extension`. -/
noncomputable def triQMCOracle : VerifierOracle where
  doTest := (ComputableInPolyTime.exists_pair_bool_extension computableInPolyTime_triDoTestTyped).choose
  biasAcc := (ComputableInPolyTime.exists_pair_bool_extension computableInPolyTime_triBiasAccTyped).choose
  endpoint := (ComputableInPolyTime.exists_pair_bool_extension computableInPolyTime_triEndpointTyped).choose
  hDoTest := (ComputableInPolyTime.exists_pair_bool_extension computableInPolyTime_triDoTestTyped).choose_spec.1
  hBiasAcc := (ComputableInPolyTime.exists_pair_bool_extension computableInPolyTime_triBiasAccTyped).choose_spec.1
  hEndpoint := (ComputableInPolyTime.exists_pair_bool_extension computableInPolyTime_triEndpointTyped).choose_spec.1

private lemma triQMCOracle_doTest_eq (inst : TriInst) (w : List Bool) :
    triQMCOracle.doTest (encTriQMC inst, w) = triDoTestTyped (inst, w) :=
  (ComputableInPolyTime.exists_pair_bool_extension computableInPolyTime_triDoTestTyped).choose_spec.2 inst w

private lemma triQMCOracle_biasAcc_eq (inst : TriInst) (w : List Bool) :
    triQMCOracle.biasAcc (encTriQMC inst, w) = triBiasAccTyped (inst, w) :=
  (ComputableInPolyTime.exists_pair_bool_extension computableInPolyTime_triBiasAccTyped).choose_spec.2 inst w

private lemma triQMCOracle_endpoint_eq (inst : TriInst) (w : List Bool) :
    triQMCOracle.endpoint (encTriQMC inst, w) = triEndpointTyped (inst, w) :=
  (ComputableInPolyTime.exists_pair_bool_extension computableInPolyTime_triEndpointTyped).choose_spec.2 inst w

private lemma sum_triEdges_singletExpect (inst : TriInst) (hnd : inst.1.Nodup)
    (ψ : Qubits (encTriQMC inst).length) :
    let n := (encTriQMC inst).length
    let G : InducedTriangularGraph := ⟨inst.1, hnd⟩
    let hmn : G.numQubits ≤ n := (length_le_encTriQMC inst).1
    (∑ r ∈ Finset.range (triEdges inst.1).length,
      if hr : r < (triEdges inst.1).length then
        let e := (triEdges inst.1).getD r (0, 0)
        have hmem := mem_triEdges_iff.mp (by
          dsimp only [e]; rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr)
        singletExpect n ⟨e.1, lt_of_lt_of_le hmem.1 hmn⟩ ⟨e.2, lt_of_lt_of_le hmem.2.1 hmn⟩ ψ
      else 0) =
    ∑ z : Fin (n - G.numQubits) → Bool,
      rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
        if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
        else z ⟨i.val - G.numQubits, by omega⟩) := by
  intro n G hmn
  have hbij : (∑ r ∈ Finset.range (triEdges inst.1).length,
      if hr : r < (triEdges inst.1).length then
        let e := (triEdges inst.1).getD r (0, 0)
        have hmem := mem_triEdges_iff.mp (by
          dsimp only [e]; rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr)
        singletExpect n ⟨e.1, lt_of_lt_of_le hmem.1 hmn⟩ ⟨e.2, lt_of_lt_of_le hmem.2.1 hmn⟩ ψ
      else 0) =
      ∑ e ∈ G.edges, singletExpect n ⟨e.1.val, lt_of_lt_of_le e.1.isLt hmn⟩
        ⟨e.2.val, lt_of_lt_of_le e.2.isLt hmn⟩ ψ := by
    refine Finset.sum_bij (fun r hr =>
      let hr' := Finset.mem_range.mp hr
      let e := (triEdges inst.1)[r]'hr'
      have hmem := mem_triEdges_iff.mp (List.getElem_mem hr')
      (⟨e.1, hmem.1⟩, ⟨e.2, hmem.2.1⟩)) ?_ ?_ ?_ ?_
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      have hmem := mem_triEdges_iff.mp (List.getElem_mem hr')
      simp only [InducedTriangularGraph.edges, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hmem.2.2.1, (triAdj_iff_routing _ _).mp hmem.2.2.2⟩
    · intro r1 hr1 r2 hr2 heq
      have h1 := Finset.mem_range.mp hr1
      have h2 := Finset.mem_range.mp hr2
      have hp : (triEdges inst.1)[r1]'h1 = (triEdges inst.1)[r2]'h2 := by
        rcases Prod.mk.inj heq with ⟨ha, hb⟩
        exact Prod.ext (congrArg Fin.val ha) (congrArg Fin.val hb)
      exact (List.Nodup.getElem_inj_iff (triEdges_nodup inst.1)).mp hp
    · rintro ⟨a, b⟩ hab
      simp only [InducedTriangularGraph.edges, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      have hmem : (a.val, b.val) ∈ triEdges inst.1 :=
        mem_triEdges_iff.mpr ⟨a.isLt, b.isLt, hab.1, (triAdj_iff_routing _ _).mpr hab.2⟩
      obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨r, Finset.mem_range.mpr hr, ?_⟩
      apply Prod.ext <;> apply Fin.ext <;> simp [hget]
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      simp [hr']
  rw [hbij]
  have hstep : ∀ e ∈ G.edges,
      singletExpect n ⟨e.1.val, lt_of_lt_of_le e.1.isLt hmn⟩ ⟨e.2.val, lt_of_lt_of_le e.2.isLt hmn⟩ ψ =
      ∑ z : Fin (n - G.numQubits) → Bool,
        rayleigh (singletProj G.numQubits e.1 e.2) (fun s => ψ.ofLp fun i =>
          if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
          else z ⟨i.val - G.numQubits, by omega⟩) := by
    intro e he
    have hlt := (Finset.mem_filter.mp he).2.1
    exact singletExpect_eq_sum_rayleigh hmn (fun h => by have := congrArg Fin.val h; omega) ψ
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold InducedTriangularGraph.qmcOp
  rw [rayleigh_sum]

private lemma triQMC_endpoint_eval (inst : TriInst) (cr : Fin (1 + kLog (encTriQMC inst).length) → Bool)
    (hdt : triDoTestTyped (inst, List.ofFn cr) = true) (isV : Bool) (i : ℕ) :
    let n := (encTriQMC inst).length
    let edges := triEdges inst.1
    let rIdx := ofBits (((List.ofFn cr).drop 1).take (hLog n))
    let e := edges.getD rIdx (0, 0)
    triEndpointTyped (inst, isV :: (List.ofFn cr ++ (List.replicate i true ++ List.replicate (n - i) false))) =
      decide (i = if isV then e.2 else e.1) := by
  intro n edges rIdx e
  unfold triDoTestTyped at hdt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdt
  have hmode : triClassify edges.length inst.2.1 inst.2.2.1 = 2 := hdt.1.1
  have hcf : (List.ofFn cr).getD 0 false = false := by
    cases h0 : (List.ofFn cr).getD 0 false <;> simp_all
  have hrlt : rIdx < edges.length := hdt.2
  have hlen_drop : ((List.ofFn cr).drop 1).length = kLog n := by simp [n]
  have hdrop2 : (isV :: (List.ofFn cr ++ (List.replicate i true ++ List.replicate (n - i) false))).drop 2 =
      (List.ofFn cr).drop 1 ++ (List.replicate i true ++ List.replicate (n - i) false) := by
    cases hcr_l : List.ofFn cr with
    | nil => have := congrArg List.length hcr_l; simp at this
    | cons c0 rs => simp
  have htakek : ((List.ofFn cr).drop 1 ++ (List.replicate i true ++ List.replicate (n - i) false)).take (kLog n) =
      (List.ofFn cr).drop 1 := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdropk : ((List.ofFn cr).drop 1 ++ (List.replicate i true ++ List.replicate (n - i) false)).drop (kLog n) =
      List.replicate i true ++ List.replicate (n - i) false := by
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  have hcnt : (List.replicate i true ++ List.replicate (n - i) false).count true = i := by
    simp [List.count_append, List.count_replicate]
  have hg1 : (isV :: (List.ofFn cr ++ (List.replicate i true ++ List.replicate (n - i) false))).getD 1 false =
      (List.ofFn cr).getD 0 false := by
    rw [List.getD_cons_succ, List.getD_append _ _ _ _ (by simp)]
  unfold triEndpointTyped
  dsimp only
  rw [hdrop2, htakek, hdropk, hcnt, hg1, List.getD_cons_zero]
  change (decide (triClassify edges.length inst.2.1 inst.2.2.1 = 2) &&
    !(List.ofFn cr).getD 0 false &&
    decide (rIdx < edges.length) &&
    decide (i = if isV then e.2 else e.1)) = _
  rw [hmode, hcf]
  simp [hrlt]

private lemma triQMC_mutex (inst : TriInst) (cr : Fin (1 + kLog (encTriQMC inst).length) → Bool) :
    ¬(triQMCOracle.biasAcc (encTriQMC inst, List.ofFn cr) = true ∧
      triQMCOracle.doTest (encTriQMC inst, List.ofFn cr) = true) := by
  rw [triQMCOracle_biasAcc_eq, triQMCOracle_doTest_eq]
  rintro ⟨hb, hd⟩
  unfold triDoTestTyped at hd; unfold triBiasAccTyped at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  have hcf : (List.ofFn cr).getD 0 false = false := by
    cases h0 : (List.ofFn cr).getD 0 false <;> simp_all
  have hcr0 : cr 0 = false := by
    rw [List.getD_eq_getElem _ _ (by simp)] at hcf
    simpa using hcf
  dsimp only at hb
  rw [hd.1.1] at hb
  simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Bool.and_eq_true] at hb
  rw [List.getD_eq_getElem _ _ (by simp)] at hb
  simp [hcr0] at hb

private lemma triQMC_edge_spec (inst : TriInst) (cr : Fin (1 + kLog (encTriQMC inst).length) → Bool)
    (hdt : triQMCOracle.doTest (encTriQMC inst, List.ofFn cr) = true) :
    let n := (encTriQMC inst).length
    let edges := triEdges inst.1
    let e := edges.getD (ofBits (((List.ofFn cr).drop 1).take (hLog n))) (0, 0)
    e.1 < e.2 ∧ e.2 < n ∧
    ∀ (isV : Bool) (i : ℕ), i < n →
      triQMCOracle.endpoint (encTriQMC inst,
        isV :: (List.ofFn cr ++ (List.replicate i true ++ List.replicate (n - i) false))) =
        decide (i = if isV then e.2 else e.1) := by
  intro n edges e
  rw [triQMCOracle_doTest_eq] at hdt
  have hdt' := hdt
  unfold triDoTestTyped at hdt'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdt'
  have hrlt : ofBits (((List.ofFn cr).drop 1).take (hLog n)) < edges.length := hdt'.2
  have hmem := mem_triEdges_iff.mp (by
    show edges.getD (ofBits (((List.ofFn cr).drop 1).take (hLog n))) (0, 0) ∈ triEdges inst.1
    rw [List.getD_eq_getElem _ _ hrlt]; exact List.getElem_mem hrlt)
  refine ⟨hmem.2.2.1, lt_of_lt_of_le hmem.2.1 (length_le_encTriQMC inst).1, fun isV i _ => ?_⟩
  rw [triQMCOracle_endpoint_eq]
  exact triQMC_endpoint_eval inst cr hdt isV i

private lemma triDoTestTyped_lt (inst : TriInst) (cr : List Bool)
    (hdt : triDoTestTyped (inst, cr) = true) :
    ofBits ((cr.drop 1).take (hLog (encTriQMC inst).length)) < (triEdges inst.1).length := by
  unfold triDoTestTyped at hdt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdt
  exact hdt.2

private lemma triQMC_acceptProb_eq (inst : TriInst)
    (ψ : Qubits (encTriQMC inst).length) (hψ : ‖ψ‖ = 1) :
    let x := encTriQMC inst
    let n := x.length
    let edges := triEdges inst.1
    let hmn : inst.1.length ≤ n := (length_le_encTriQMC inst).1
    (singleVerifierOf triQMCOracle).acceptProb x ψ =
      (1 / 2 ^ (1 + kLog n) : ℝ) *
        ∑ cr : Fin (1 + kLog n) → Bool,
          if triBiasAccTyped (inst, List.ofFn cr) then (1 : ℝ)
          else if hdt : triDoTestTyped (inst, List.ofFn cr) then
            let rIdx := ofBits (((List.ofFn cr).drop 1).take (hLog n))
            let e := edges.getD rIdx (0, 0)
            have hrlt : rIdx < edges.length := triDoTestTyped_lt inst (List.ofFn cr) hdt
            have hmem := mem_triEdges_iff.mp (by
              dsimp only [e]; rw [List.getD_eq_getElem _ _ hrlt]; exact List.getElem_mem hrlt)
            singletExpect n ⟨e.1, lt_of_lt_of_le hmem.1 hmn⟩ ⟨e.2, lt_of_lt_of_le hmem.2.1 hmn⟩ ψ
          else 0 := by
  intro x n edges hmn
  have h1 := singleVerifierOf_acceptProb_eq triQMCOracle x
    (fun cr => edges.getD (ofBits (((List.ofFn cr).drop 1).take (hLog n))) (0, 0))
    (triQMC_mutex inst) (triQMC_edge_spec inst) ψ hψ
  refine h1.trans (congrArg ((1 / 2 ^ (1 + kLog n) : ℝ) * ·) ?_)
  refine Finset.sum_congr rfl fun cr _ => ?_
  by_cases hba : triBiasAccTyped (inst, List.ofFn cr) = true
  · have hba' : triQMCOracle.biasAcc (x, List.ofFn cr) = true := by
      rw [triQMCOracle_biasAcc_eq]; exact hba
    rw [ite_eq_left hba', ite_eq_left hba]
  · have hba' : ¬(triQMCOracle.biasAcc (x, List.ofFn cr) = true) := by
      rw [triQMCOracle_biasAcc_eq]; exact hba
    rw [ite_eq_right hba', ite_eq_right hba]
    by_cases hdt : triDoTestTyped (inst, List.ofFn cr) = true
    · have hdt' : triQMCOracle.doTest (x, List.ofFn cr) = true := by
        rw [triQMCOracle_doTest_eq]; exact hdt
      rw [dite_eq_left hdt', dite_eq_left hdt]
    · have hdt' : ¬(triQMCOracle.doTest (x, List.ofFn cr) = true) := by
        rw [triQMCOracle_doTest_eq]; exact hdt
      rw [dite_eq_right hdt', dite_eq_right hdt]

private lemma triQMC_qmcHam_bounds (V : List (ℤ × ℤ)) (hnd : V.Nodup) (ψ0 : Qubits V.length) (hψ0 : ‖ψ0‖ = 1) :
    0 ≤ (star ψ0.ofLp ⬝ᵥ (QMC.Statement.qmcHam V *ᵥ ψ0.ofLp)).re ∧
    (star ψ0.ofLp ⬝ᵥ (QMC.Statement.qmcHam V *ᵥ ψ0.ofLp)).re ≤ ((triEdges V).length : ℝ) := by
  let G : InducedTriangularGraph := ⟨V, hnd⟩
  let ψG : Qubits G.numQubits := ψ0
  have hψG : ‖ψG‖ = 1 := hψ0
  change 0 ≤ (star ψG.ofLp ⬝ᵥ (QMC.Statement.qmcHam G.sites *ᵥ ψG.ofLp)).re ∧
    (star ψG.ofLp ⬝ᵥ (QMC.Statement.qmcHam G.sites *ᵥ ψG.ofLp)).re ≤ ((triEdges V).length : ℝ)
  rw [rayleigh_qmcHam_eq_qmcOp G ψG]
  let φ : Fin (2 ^ G.numQubits) → ℂ := fun s => ψG.ofLp ((bitsFinEquiv G.numQubits).symm s)
  have hφ_norm : normSq φ = 1 := by
    dsimp only [φ]
    rw [normSq_bitsFinEquiv_eq_norm_sq, hψG, one_pow]
  unfold InducedTriangularGraph.qmcOp
  rw [rayleigh_sum]
  have hEcard : G.edges.card = (triEdges V).length := by
    rw [← List.toFinset_card_of_nodup (triEdges_nodup V)]
    refine Finset.card_bij (fun e _ => (e.1.val, e.2.val)) ?_ ?_ ?_
    · intro e he
      simp only [InducedTriangularGraph.edges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact List.mem_toFinset.mpr (mem_triEdges_iff.mpr ⟨e.1.isLt, e.2.isLt, he.1, (triAdj_iff_routing _ _).mpr he.2⟩)
    · intro e1 _ e2 _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · intro p hp
      rw [List.mem_toFinset, mem_triEdges_iff] at hp
      obtain ⟨hi, hj, hlt, hadj⟩ := hp
      exact ⟨(⟨p.1, hi⟩, ⟨p.2, hj⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, (triAdj_iff_routing _ _).mp hadj⟩, rfl⟩
  constructor
  · refine Finset.sum_nonneg fun e he => ?_
    have hne : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp he).2.1
    rw [rayleigh_singletProj_eq_sum hne φ]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · rw [← hEcard]
    calc ∑ e ∈ G.edges, rayleigh (singletProj G.numQubits e.1 e.2) φ
        ≤ ∑ _e ∈ G.edges, (1 : ℝ) := by
          refine Finset.sum_le_sum fun e he => ?_
          have hne : e.1 ≠ e.2 := ne_of_lt (Finset.mem_filter.mp he).2.1
          rw [rayleigh_singletProj_eq_sum hne φ]
          have h1 : ∀ s : Fin (2 ^ G.numQubits),
              ‖φ s - φ (bitSwap G.numQubits e.1 e.2 s)‖ ^ 2 ≤
                2 * (‖φ s‖ ^ 2 + ‖φ (bitSwap G.numQubits e.1 e.2 s)‖ ^ 2) := fun s => by
            have htri := norm_sub_le (φ s) (φ (bitSwap G.numQubits e.1 e.2 s))
            nlinarith [sq_nonneg (‖φ s‖ - ‖φ (bitSwap G.numQubits e.1 e.2 s)‖),
              norm_nonneg (φ s - φ (bitSwap G.numQubits e.1 e.2 s))]
          let S01 := Finset.univ.filter fun s : Fin (2 ^ G.numQubits) =>
            s.val.testBit e.1.val = false ∧ s.val.testBit e.2.val = true
          let S10 := Finset.univ.filter fun s : Fin (2 ^ G.numQubits) =>
            s.val.testBit e.1.val = true ∧ s.val.testBit e.2.val = false
          have hdisj : Disjoint S01 S10 := by
            rw [Finset.disjoint_left]; intro s h1' h2'
            simp only [S01, S10, Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
            rw [h1'.1] at h2'; exact Bool.noConfusion h2'.1
          have hS10 : ∑ s ∈ S01, ‖φ (bitSwap G.numQubits e.1 e.2 s)‖ ^ 2 = ∑ s ∈ S10, ‖φ s‖ ^ 2 := by
            refine Finset.sum_bij (fun s _ => bitSwap G.numQubits e.1 e.2 s) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro s hs
              simp only [S01, S10, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
              have hne' : e.1.val ≠ e.2.val := fun h => hne (Fin.ext h)
              rw [bitSwap_testBit, bitSwap_testBit]; simp [Ne.symm hne', hs.1, hs.2]
            · intro s1 _ s2 _ h; simpa [bitSwap_bitSwap] using congrArg (bitSwap G.numQubits e.1 e.2) h
            · intro s hs
              refine ⟨bitSwap G.numQubits e.1 e.2 s, ?_, bitSwap_bitSwap G.numQubits e.1 e.2 s⟩
              simp only [S01, S10, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
              have hne' : e.1.val ≠ e.2.val := fun h => hne (Fin.ext h)
              rw [bitSwap_testBit, bitSwap_testBit]; simp [Ne.symm hne', hs.1, hs.2]
          have hsum_le : ∑ s ∈ S01, ‖φ s - φ (bitSwap G.numQubits e.1 e.2 s)‖ ^ 2 ≤ 2 * normSq φ := by
            calc ∑ s ∈ S01, ‖φ s - φ (bitSwap G.numQubits e.1 e.2 s)‖ ^ 2
                ≤ ∑ s ∈ S01, 2 * (‖φ s‖ ^ 2 + ‖φ (bitSwap G.numQubits e.1 e.2 s)‖ ^ 2) :=
                  Finset.sum_le_sum fun s _ => h1 s
              _ = 2 * ((∑ s ∈ S01, ‖φ s‖ ^ 2) + ∑ s ∈ S10, ‖φ s‖ ^ 2) := by
                  rw [← Finset.mul_sum, Finset.sum_add_distrib, hS10]
              _ = 2 * ∑ s ∈ S01 ∪ S10, ‖φ s‖ ^ 2 := by rw [Finset.sum_union hdisj]
              _ ≤ 2 * ∑ s : Fin (2 ^ G.numQubits), ‖φ s‖ ^ 2 :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
                    (by norm_num)
              _ = 2 * normSq φ := by
                  congr 1; unfold normSq; refine Finset.sum_congr rfl fun s _ => (Complex.normSq_eq_norm_sq _).symm
          rw [hφ_norm] at hsum_le; linarith
      _ = (G.edges.card : ℝ) := by simp

private lemma triQMC_mode2_prob (inst : TriInst) (hnd : inst.1.Nodup)
    (hmode2 : triClassify (triEdges inst.1).length inst.2.1 inst.2.2.1 = 2)
    (hK_le_L : triBiasCount (encTriQMC inst).length inst.2.1 inst.2.2.1 ≤ 2 ^ kLog (encTriQMC inst).length)
    (ψ : Qubits (encTriQMC inst).length) (hψ : ‖ψ‖ = 1) :
    let x := encTriQMC inst
    let n := x.length
    let G : InducedTriangularGraph := ⟨inst.1, hnd⟩
    let M : ℕ := 2 ^ hLog n
    let L : ℕ := 2 ^ kLog n
    let K : ℕ := triBiasCount n inst.2.1 inst.2.2.1
    (singleVerifierOf triQMCOracle).acceptProb x ψ =
      (1 / 2 : ℝ) * ((1 / (M : ℝ)) *
        (∑ z : Fin (n - G.numQubits) → Bool,
          rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
            if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
            else z ⟨i.val - G.numQubits, by have := i.isLt; dsimp only [n, x]; omega⟩)) +
        (K : ℝ) / (L : ℝ)) := by
  intro x n G M L K
  let edges := triEdges inst.1
  have hmn : inst.1.length ≤ n := (length_le_encTriQMC inst).1
  have hE_lt_M : edges.length < M := by
    have h1 : inst.1.length * inst.1.length ≤ n * n := Nat.mul_le_mul hmn hmn
    have h2 : n * n + 2 < M := lt_two_pow_hLog n
    have h3 : edges.length ≤ inst.1.length * inst.1.length := triEdges_length_le_sq inst.1
    omega
  rw [triQMC_acceptProb_eq inst ψ hψ]
  let eCR : (Fin (1 + kLog n) → Bool) ≃ Bool × (Fin (kLog n) → Bool) :=
    { toFun := fun cr => (cr ⟨0, by omega⟩, fun j => cr ⟨1 + j.val, by omega⟩)
      invFun := fun p i => if hi : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩
      left_inv := fun cr => by
        funext i; by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext hi.symm
        · simp only [hi, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
      right_inv := fun ⟨c, r⟩ => by
        apply Prod.ext
        · simp
        · funext j; simp }
  have hdrop1_eq (c : Bool) (r : Fin (kLog n) → Bool) :
      (List.ofFn (eCR.symm (c, r))).drop 1 = List.ofFn r := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp [eCR]
  have hget0_eq (c : Bool) (r : Fin (kLog n) → Bool) :
      (List.ofFn (eCR.symm (c, r))).getD 0 false = c := by
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp [eCR]
  rw [← eCR.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  have htrue : (∑ r : Fin (kLog n) → Bool,
      if triBiasAccTyped (inst, List.ofFn (eCR.symm (true, r))) then (1 : ℝ)
      else if hdt : triDoTestTyped (inst, List.ofFn (eCR.symm (true, r))) then
        let rIdx := ofBits (((List.ofFn (eCR.symm (true, r))).drop 1).take (hLog n))
        let e := edges.getD rIdx (0, 0)
        have hrlt : rIdx < edges.length := by
          unfold triDoTestTyped at hdt; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdt; exact hdt.2
        have hmem := mem_triEdges_iff.mp (by
          dsimp only [e]; rw [List.getD_eq_getElem _ _ hrlt]; exact List.getElem_mem hrlt)
        singletExpect n ⟨e.1, lt_of_lt_of_le hmem.1 hmn⟩ ⟨e.2, lt_of_lt_of_le hmem.2.1 hmn⟩ ψ
      else 0) = (K : ℝ) := by
    have hterm : ∀ r : Fin (kLog n) → Bool,
        (if triBiasAccTyped (inst, List.ofFn (eCR.symm (true, r))) then (1 : ℝ)
        else if hdt : triDoTestTyped (inst, List.ofFn (eCR.symm (true, r))) then
          let rIdx := ofBits (((List.ofFn (eCR.symm (true, r))).drop 1).take (hLog n))
          let e := edges.getD rIdx (0, 0)
          have hrlt : rIdx < edges.length := by
            unfold triDoTestTyped at hdt; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdt; exact hdt.2
          have hmem := mem_triEdges_iff.mp (by
            dsimp only [e]; rw [List.getD_eq_getElem _ _ hrlt]; exact List.getElem_mem hrlt)
          singletExpect n ⟨e.1, lt_of_lt_of_le hmem.1 hmn⟩ ⟨e.2, lt_of_lt_of_le hmem.2.1 hmn⟩ ψ
        else 0) = if ofBits (List.ofFn r) < K then 1 else 0 := fun r => by
      have hba : triBiasAccTyped (inst, List.ofFn (eCR.symm (true, r))) = decide (ofBits (List.ofFn r) < K) := by
        unfold triBiasAccTyped
        dsimp only
        rw [hget0_eq, hdrop1_eq, List.take_of_length_le (by simp [n, x])]
        change (if triClassify edges.length inst.2.1 inst.2.2.1 = 1 then true
          else if triClassify edges.length inst.2.1 inst.2.2.1 = 2 then true && decide (ofBits (List.ofFn r) < K)
          else false) = _
        rw [hmode2]; simp
      have hdtf : triDoTestTyped (inst, List.ofFn (eCR.symm (true, r))) = false := by
        unfold triDoTestTyped; dsimp only; rw [hget0_eq]; simp
      by_cases hlt : ofBits (List.ofFn r) < K
      · have hba_t : triBiasAccTyped (inst, List.ofFn (eCR.symm (true, r))) = true := by
          rw [hba, decide_eq_true hlt]
        rw [ite_eq_left hba_t, ite_eq_left hlt]
      · have hba_f : ¬(triBiasAccTyped (inst, List.ofFn (eCR.symm (true, r))) = true) := by
          rw [hba]; simp [hlt]
        have hdt_f : ¬(triDoTestTyped (inst, List.ofFn (eCR.symm (true, r))) = true) := by
          rw [hdtf]; decide
        rw [ite_eq_right hba_f, dite_eq_right hdt_f, ite_eq_right hlt]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun r : Fin (kLog n) → Bool => ofBits (List.ofFn r) < K).card = K := by
      have h1 : (Finset.univ.filter fun r : Fin (kLog n) → Bool => ofBits (List.ofFn r) < K).card =
          ((Finset.range L).filter fun s => s < K).card := by
        refine Finset.card_bij (fun r _ => (bitsFinEquiv (kLog n) r).val) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hr ⊢
          exact ⟨(bitsFinEquiv (kLog n) r).isLt, hr⟩
        · intro r1 _ r2 _ h
          exact (bitsFinEquiv (kLog n)).injective (Fin.ext h)
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_range] at hs
          refine ⟨(bitsFinEquiv (kLog n)).symm ⟨s, hs.1⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change (bitsFinEquiv (kLog n) ((bitsFinEquiv (kLog n)).symm ⟨s, hs.1⟩)).val < K
            rw [Equiv.apply_symm_apply]; exact hs.2
          · rw [Equiv.apply_symm_apply]
      rw [h1]
      have hKL : K ≤ L := hK_le_L
      have h2 : (Finset.range L).filter (fun s => s < K) = Finset.range K := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [h2, Finset.card_range]
    exact_mod_cast hcard
  have hfalse : (∑ r : Fin (kLog n) → Bool,
      if triBiasAccTyped (inst, List.ofFn (eCR.symm (false, r))) then (1 : ℝ)
      else if hdt : triDoTestTyped (inst, List.ofFn (eCR.symm (false, r))) then
        let rIdx := ofBits (((List.ofFn (eCR.symm (false, r))).drop 1).take (hLog n))
        let e := edges.getD rIdx (0, 0)
        have hrlt : rIdx < edges.length := by
          unfold triDoTestTyped at hdt; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdt; exact hdt.2
        have hmem := mem_triEdges_iff.mp (by
          dsimp only [e]; rw [List.getD_eq_getElem _ _ hrlt]; exact List.getElem_mem hrlt)
        singletExpect n ⟨e.1, lt_of_lt_of_le hmem.1 hmn⟩ ⟨e.2, lt_of_lt_of_le hmem.2.1 hmn⟩ ψ
      else 0) =
      ((2 ^ (kLog n - hLog n) : ℕ) : ℝ) *
        ∑ z : Fin (n - G.numQubits) → Bool,
          rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
            if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
            else z ⟨i.val - G.numQubits, by have := i.isLt; dsimp only [n, x]; omega⟩) := by
    have hhk : hLog n ≤ kLog n := hLog_le_kLog n
    let eSplitR : (Fin (kLog n) → Bool) ≃ (Fin (hLog n) → Bool) × (Fin (kLog n - hLog n) → Bool) :=
      { toFun := fun r => (fun i => r ⟨i.val, lt_of_lt_of_le i.isLt hhk⟩,
                           fun j => r ⟨hLog n + j.val, by omega⟩)
        invFun := fun p i => if hi : i.val < hLog n then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - hLog n, by omega⟩
        left_inv := fun r => by
          funext i; by_cases hi : i.val < hLog n
          · simp [hi]
          · simp only [hi, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
        right_inv := fun ⟨r1, r2⟩ => by
          apply Prod.ext
          · funext i; simp [i.isLt]
          · funext j; simp [show ¬(hLog n + j.val < hLog n) by omega] }
    have htake_eq (r1 : Fin (hLog n) → Bool) (r2 : Fin (kLog n - hLog n) → Bool) :
        (List.ofFn (eSplitR.symm (r1, r2))).take (hLog n) = List.ofFn r1 := by
      apply List.ext_getElem (by simp [Nat.min_eq_left hhk])
      intro i hi1 hi2
      have hi : i < hLog n := by simpa using hi2
      simp [eSplitR, hi]
    rw [← eSplitR.symm.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ (r1 : Fin (hLog n) → Bool) (r2 : Fin (kLog n - hLog n) → Bool),
        (if triBiasAccTyped (inst, List.ofFn (eCR.symm (false, eSplitR.symm (r1, r2)))) then (1 : ℝ)
        else if hdt : triDoTestTyped (inst, List.ofFn (eCR.symm (false, eSplitR.symm (r1, r2)))) then
          let rIdx := ofBits (((List.ofFn (eCR.symm (false, eSplitR.symm (r1, r2)))).drop 1).take (hLog n))
          let e := edges.getD rIdx (0, 0)
          have hrlt : rIdx < edges.length := by
            unfold triDoTestTyped at hdt; simp only [Bool.and_eq_true, decide_eq_true_eq] at hdt; exact hdt.2
          have hmem := mem_triEdges_iff.mp (by
            dsimp only [e]; rw [List.getD_eq_getElem _ _ hrlt]; exact List.getElem_mem hrlt)
          singletExpect n ⟨e.1, lt_of_lt_of_le hmem.1 hmn⟩ ⟨e.2, lt_of_lt_of_le hmem.2.1 hmn⟩ ψ
        else 0) =
        if hr : ofBits (List.ofFn r1) < edges.length then
          let e := edges.getD (ofBits (List.ofFn r1)) (0, 0)
          have hmem := mem_triEdges_iff.mp (by
            dsimp only [e]; rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr)
          singletExpect n ⟨e.1, lt_of_lt_of_le hmem.1 hmn⟩ ⟨e.2, lt_of_lt_of_le hmem.2.1 hmn⟩ ψ
        else 0 := fun r1 r2 => by
      have hba : triBiasAccTyped (inst, List.ofFn (eCR.symm (false, eSplitR.symm (r1, r2)))) = false := by
        unfold triBiasAccTyped; dsimp only; rw [hget0_eq]
        change (if triClassify edges.length inst.2.1 inst.2.2.1 = 1 then true
          else if triClassify edges.length inst.2.1 inst.2.2.1 = 2 then false && _ else false) = false
        rw [hmode2]; simp
      have hdt_eq : triDoTestTyped (inst, List.ofFn (eCR.symm (false, eSplitR.symm (r1, r2)))) =
          decide (ofBits (List.ofFn r1) < edges.length) := by
        unfold triDoTestTyped; dsimp only; rw [hget0_eq, hdrop1_eq, htake_eq]
        change (decide (triClassify edges.length inst.2.1 inst.2.2.1 = 2) && !false &&
          decide (ofBits (List.ofFn r1) < edges.length)) = _
        rw [hmode2]; simp
      have hba_f : ¬(triBiasAccTyped (inst, List.ofFn (eCR.symm (false, eSplitR.symm (r1, r2)))) = true) := by
        rw [hba]; decide
      refine (ite_eq_right hba_f).trans ?_
      by_cases hr : ofBits (List.ofFn r1) < edges.length
      · have hdt' : triDoTestTyped (inst, List.ofFn (eCR.symm (false, eSplitR.symm (r1, r2)))) = true := by
          rw [hdt_eq, decide_eq_true hr]
        refine (dite_eq_left hdt').trans (Eq.trans ?_ (dite_eq_left hr).symm)
        have hidx_eq : ofBits (((List.ofFn (eCR.symm (false, eSplitR.symm (r1, r2)))).drop 1).take (hLog n)) =
            ofBits (List.ofFn r1) := by rw [hdrop1_eq, htake_eq]
        have he_eq : edges.getD (ofBits (((List.ofFn (eCR.symm (false, eSplitR.symm (r1, r2)))).drop 1).take (hLog n))) (0, 0) =
            edges.getD (ofBits (List.ofFn r1)) (0, 0) :=
          congrArg (fun idx => edges.getD idx (0, 0)) hidx_eq
        exact congrArg₂ (fun u v => singletExpect n u v ψ)
          (Fin.ext (congrArg Prod.fst he_eq)) (Fin.ext (congrArg Prod.snd he_eq))
      · have hdt' : ¬(triDoTestTyped (inst, List.ofFn (eCR.symm (false, eSplitR.symm (r1, r2)))) = true) := by
          rw [hdt_eq]; simp [hr]
        refine (dite_eq_right hdt').trans ?_
        rw [dite_eq_right hr]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    congr 1
    rw [← sum_triEdges_singletExpect inst hnd ψ]
    refine Finset.sum_bij_ne_zero (fun r1 _ _ => ofBits (List.ofFn r1)) ?_ ?_ ?_ ?_
    · intro r1 _ hnz
      by_cases hr : ofBits (List.ofFn r1) < edges.length
      · exact Finset.mem_range.mpr hr
      · simp [hr] at hnz
    · intro r1 _ _ r2 _ _ h
      exact (bitsFinEquiv (hLog n)).injective (Fin.ext h)
    · intro r hr hnz
      have hr' := Finset.mem_range.mp hr
      have hrM : r < 2 ^ hLog n := lt_trans hr' hE_lt_M
      refine ⟨(bitsFinEquiv (hLog n)).symm ⟨r, hrM⟩, Finset.mem_univ _, ?_, ?_⟩
      · have hval : ofBits (List.ofFn ((bitsFinEquiv (hLog n)).symm ⟨r, hrM⟩)) = r := by
          change (bitsFinEquiv (hLog n) ((bitsFinEquiv (hLog n)).symm ⟨r, hrM⟩)).val = r
          rw [Equiv.apply_symm_apply]
        intro h0
        rw [hval] at h0
        exact hnz h0
      · change (bitsFinEquiv (hLog n) ((bitsFinEquiv (hLog n)).symm ⟨r, hrM⟩)).val = r
        rw [Equiv.apply_symm_apply]
    · intro r1 _ _; rfl
  rw [htrue, hfalse, add_comm]
  have hhk : hLog n ≤ kLog n := hLog_le_kLog n
  have hpow : (2 : ℝ) ^ (kLog n - hLog n) * (2 : ℝ) ^ hLog n = (2 : ℝ) ^ kLog n := by
    rw [← pow_add, Nat.sub_add_cancel hhk]
  have hpow1 : (2 : ℝ) ^ (kLog (encTriQMC inst).length + 1) = 2 * (2 : ℝ) ^ kLog n := by
    rw [pow_succ, mul_comm]
  have hMcast : (M : ℝ) = (2 : ℝ) ^ hLog n := by dsimp [M]; push_cast; rfl
  have hLcast : (L : ℝ) = (2 : ℝ) ^ kLog n := by dsimp [L]; push_cast; rfl
  rw [hpow1, hMcast, hLcast]
  push_cast
  have h2h : (2 : ℝ) ^ hLog n ≠ 0 := by positivity
  have h2k : (2 : ℝ) ^ kLog n ≠ 0 := by positivity
  field_simp
  rw [← hpow]
  ring

private lemma triQMC_single_gap (inst : TriInst)
    (hnd : inst.1.Nodup) (hk : 0 < inst.2.2.2)
    (hgap : (inst.2.1 : ℝ) + (inst.2.2.2 : ℝ)⁻¹ ≤ (inst.2.2.1 : ℝ)) :
    let x := encTriQMC inst
    let n := x.length
    ((∃ ψ0 : Qubits inst.1.length, ‖ψ0‖ = 1 ∧
        (inst.2.2.1 : ℝ) ≤ (star ψ0.ofLp ⬝ᵥ (QMC.Statement.qmcHam inst.1 *ᵥ ψ0.ofLp)).re) →
      ∃ ψ : Qubits n, ‖ψ‖ = 1 ∧ 1 / 2 + 1 / (gapDenom n : ℝ) ≤ (singleVerifierOf triQMCOracle).acceptProb x ψ) ∧
    ((∀ ψ0 : Qubits inst.1.length, ‖ψ0‖ = 1 →
        (star ψ0.ofLp ⬝ᵥ (QMC.Statement.qmcHam inst.1 *ᵥ ψ0.ofLp)).re ≤ (inst.2.1 : ℝ)) →
      ∀ ψ : Qubits n, ‖ψ‖ = 1 → (singleVerifierOf triQMCOracle).acceptProb x ψ ≤ 1 / 2 - 1 / (gapDenom n : ℝ)) := by
  intro x n
  let V := inst.1
  let a := inst.2.1
  let b := inst.2.2.1
  let k := inst.2.2.2
  let G : InducedTriangularGraph := ⟨V, hnd⟩
  let edges := triEdges V
  let M : ℕ := 2 ^ hLog n
  let L : ℕ := 2 ^ kLog n
  have hmn : V.length ≤ n := (length_le_encTriQMC inst).1
  have hkn : k ≤ n := (length_le_encTriQMC inst).2
  have hE_lt_M : edges.length < M := by
    have h1 : V.length * V.length ≤ n * n := Nat.mul_le_mul hmn hmn
    have h2 : n * n + 2 < M := lt_two_pow_hLog n
    have h3 : edges.length ≤ V.length * V.length := triEdges_length_le_sq V
    omega
  have hM_le : M ≤ 2 * (n * n + 2) := two_pow_hLog_le n
  have hL_gt : gapDenom n < L := lt_two_pow_kLog n
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hqpos : (0 : ℝ) < (gapDenom n : ℝ) := by unfold gapDenom; positivity
  have hq2 : (2 : ℝ) ≤ (gapDenom n : ℝ) := by exact_mod_cast two_le_gapDenom n
  have hinv_le_half : 1 / (gapDenom n : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hqpos (by norm_num)]; linarith
  have hkposR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkInvPos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr hkposR
  by_cases hmode1 : triClassify edges.length a b = 1
  · constructor
    · intro _
      refine ⟨ket default, norm_ket _, ?_⟩
      rw [triQMC_acceptProb_eq inst (ket default) (norm_ket _)]
      have hall : ∀ cr : Fin (1 + kLog n) → Bool, triBiasAccTyped (inst, List.ofFn cr) = true := fun cr => by
        unfold triBiasAccTyped; simp [hmode1, edges, a, b, V]
      simp only [hall, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
        Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 + kLog n) := by positivity
      have h1 : (1 / (2 : ℝ) ^ (1 + kLog n)) * (2 : ℝ) ^ (1 + kLog n) = 1 := by field_simp
      change 1 / 2 + 1 / (gapDenom n : ℝ) ≤ (1 / (2 : ℝ) ^ (1 + kLog n)) * (2 : ℝ) ^ (1 + kLog n)
      rw [h1]; linarith
    · intro hno
      exfalso
      have h0 : 0 ≤ (star (ket (default : Fin V.length → Bool)).ofLp ⬝ᵥ
          (QMC.Statement.qmcHam V *ᵥ (ket (default : Fin V.length → Bool)).ofLp)).re :=
        (triQMC_qmcHam_bounds V hnd (ket default) (norm_ket _)).1
      have hle_a := hno (ket default) (norm_ket _)
      unfold triClassify at hmode1
      by_cases hE0 : edges.length = 0
      · rw [ite_eq_left hE0] at hmode1
        by_cases hb0 : b ≤ 0
        · have hbR : (b : ℝ) ≤ 0 := by exact_mod_cast hb0
          linarith
        · rw [ite_eq_right hb0] at hmode1; omega
      · rw [ite_eq_right hE0] at hmode1
        by_cases ha0 : a < 0
        · have haR : (a : ℝ) < 0 := by exact_mod_cast ha0
          linarith
        · rw [ite_eq_right ha0] at hmode1
          by_cases hEb : (edges.length : ℚ) < b
          · rw [ite_eq_left hEb] at hmode1; omega
          · rw [ite_eq_right hEb] at hmode1; omega
  · by_cases hmode0 : triClassify edges.length a b = 0
    · constructor
      · rintro ⟨ψ0, hψ0, hge⟩
        exfalso
        have hle_E := (triQMC_qmcHam_bounds V hnd ψ0 hψ0).2
        unfold triClassify at hmode0
        by_cases hE0 : edges.length = 0
        · rw [ite_eq_left hE0] at hmode0
          by_cases hb0 : b ≤ 0
          · rw [ite_eq_left hb0] at hmode0; omega
          · have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (not_le.mp hb0)
            rw [hE0] at hle_E; norm_num at hle_E; linarith
        · rw [ite_eq_right hE0] at hmode0
          by_cases ha0 : a < 0
          · rw [ite_eq_left ha0] at hmode0; omega
          · rw [ite_eq_right ha0] at hmode0
            by_cases hEb : (edges.length : ℚ) < b
            · have hEbR : (edges.length : ℝ) < (b : ℝ) := by exact_mod_cast hEb
              linarith
            · rw [ite_eq_right hEb] at hmode0; omega
      · intro _ ψ hψ
        rw [triQMC_acceptProb_eq inst ψ hψ]
        have hnone : ∀ cr : Fin (1 + kLog n) → Bool,
            triBiasAccTyped (inst, List.ofFn cr) = false ∧ triDoTestTyped (inst, List.ofFn cr) = false := fun cr => by
          unfold triBiasAccTyped triDoTestTyped; simp [hmode0, edges, a, b, V]
        simp only [fun cr => (hnone cr).1, fun cr => (hnone cr).2, Bool.false_eq_true, ↓reduceIte,
          ↓reduceDIte, Finset.sum_const_zero, mul_zero]
        linarith
    · have hmode2 : triClassify edges.length a b = 2 := by
        unfold triClassify at hmode1 hmode0 ⊢
        by_cases hE0 : edges.length = 0
        · rw [ite_eq_left hE0] at hmode1 hmode0 ⊢
          by_cases hb0 : b ≤ 0 <;> simp_all
        · rw [ite_eq_right hE0] at hmode1 hmode0 ⊢
          by_cases ha0 : a < 0
          · rw [ite_eq_left ha0] at hmode1; omega
          · rw [ite_eq_right ha0] at hmode0 ⊢
            by_cases hEb : (edges.length : ℚ) < b
            · rw [ite_eq_left hEb] at hmode0; omega
            · rw [ite_eq_right hEb]
      have hmode2_facts : 0 < edges.length ∧ (0 : ℝ) ≤ (a : ℝ) ∧ (b : ℝ) ≤ (edges.length : ℝ) := by
        unfold triClassify at hmode2
        by_cases hE0 : edges.length = 0
        · rw [ite_eq_left hE0] at hmode2
          by_cases hb0 : b ≤ 0 <;> simp_all
        · rw [ite_eq_right hE0] at hmode2
          by_cases ha0 : a < 0
          · rw [ite_eq_left ha0] at hmode2; omega
          · rw [ite_eq_right ha0] at hmode2
            by_cases hEb : (edges.length : ℚ) < b
            · rw [ite_eq_left hEb] at hmode2; omega
            · exact ⟨Nat.pos_of_ne_zero hE0, by exact_mod_cast not_lt.mp ha0, by exact_mod_cast not_lt.mp hEb⟩
      set K : ℕ := triBiasCount n a b
      have hq_range : (0 : ℚ) ≤ (1 : ℚ) - (a + b) / (2 * (M : ℚ)) ∧
          (1 : ℚ) - (a + b) / (2 * (M : ℚ)) ≤ 1 := by
        have haQ : (0 : ℚ) ≤ a := by exact_mod_cast hmode2_facts.2.1
        have hbQ : b ≤ (edges.length : ℚ) := by exact_mod_cast hmode2_facts.2.2
        have hEMQ : (edges.length : ℚ) < (M : ℚ) := by exact_mod_cast hE_lt_M
        have hab_lt : a < b := by
          have : (a : ℝ) < (b : ℝ) := by linarith
          exact_mod_cast this
        constructor
        · rw [sub_nonneg, div_le_one (by positivity)]; linarith
        · rw [sub_le_self_iff]; exact div_nonneg (by linarith) (by positivity)
      have hK_le_L : K ≤ L := by
        unfold K triBiasCount
        dsimp only
        change (((1 : ℚ) - (a + b) / (2 * (M : ℚ))) * (L : ℚ)).floor.toNat ≤ L
        have hle : ((1 : ℚ) - (a + b) / (2 * (M : ℚ))) * (L : ℚ) ≤ (L : ℚ) :=
          mul_le_of_le_one_left (by positivity) hq_range.2
        have hfl : (((1 : ℚ) - (a + b) / (2 * (M : ℚ))) * (L : ℚ)).floor ≤ (L : ℤ) :=
          Int.floor_le_iff.mpr (by
            change ((1 : ℚ) - (a + b) / (2 * (M : ℚ))) * (L : ℚ) < ((L : ℤ) : ℚ) + 1
            rw [Int.cast_natCast]; linarith)
        omega
      have hK_bounds :
          1 - ((a : ℝ) + (b : ℝ)) / (2 * (M : ℝ)) - 1 / (L : ℝ) < (K : ℝ) / (L : ℝ) ∧
          (K : ℝ) / (L : ℝ) ≤ 1 - ((a : ℝ) + (b : ℝ)) / (2 * (M : ℝ)) := by
        set qR : ℝ := (1 - ((a : ℝ) + (b : ℝ)) / (2 * (M : ℝ))) * (L : ℝ)
        have hq_cast : ((((1 : ℚ) - (a + b) / (2 * (M : ℚ))) * (L : ℚ) : ℚ) : ℝ) = qR := by
          dsimp only [qR]; push_cast; ring
        have hq_nn : (0 : ℚ) ≤ ((1 : ℚ) - (a + b) / (2 * (M : ℚ))) * (L : ℚ) :=
          mul_nonneg hq_range.1 (by positivity)
        have hfl_nn : (0 : ℤ) ≤ (((1 : ℚ) - (a + b) / (2 * (M : ℚ))) * (L : ℚ)).floor :=
          Int.floor_nonneg.mpr hq_nn
        have hK_cast : (K : ℝ) = ((((1 : ℚ) - (a + b) / (2 * (M : ℚ))) * (L : ℚ)).floor : ℝ) := by
          unfold K triBiasCount
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl_nn]
        have hfl_le : (K : ℝ) ≤ qR := by
          rw [hK_cast, ← hq_cast]
          exact_mod_cast Int.floor_le (((1 : ℚ) - (a + b) / (2 * (M : ℚ))) * (L : ℚ))
        have hlt_fl : qR - 1 < (K : ℝ) := by
          rw [hK_cast, ← hq_cast]
          exact_mod_cast Int.sub_one_lt_floor (((1 : ℚ) - (a + b) / (2 * (M : ℚ))) * (L : ℚ))
        constructor
        · rw [lt_div_iff₀ hLpos]
          calc (1 - ((a : ℝ) + (b : ℝ)) / (2 * (M : ℝ)) - 1 / (L : ℝ)) * (L : ℝ)
              = qR - 1 := by dsimp only [qR]; field_simp
            _ < (K : ℝ) := hlt_fl
        · rw [div_le_iff₀ hLpos]; exact hfl_le
      have h4kM : 4 * (k : ℝ) * (M : ℝ) ≤ (gapDenom n : ℝ) / 4 := by
        have h1 : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        have h2 : (M : ℝ) ≤ 2 * ((n : ℝ) * (n : ℝ) + 2) := by exact_mod_cast hM_le
        have h3 : (gapDenom n : ℝ) = 32 * ((n : ℝ) + 1) * (2 * ((n : ℝ) * (n : ℝ) + 2)) := by
          unfold gapDenom; push_cast; ring
        nlinarith
      have hgap_4M : 4 / (gapDenom n : ℝ) ≤ ((b : ℝ) - (a : ℝ)) / (4 * (M : ℝ)) := by
        have h1 : 1 / (4 * (k : ℝ) * (M : ℝ)) ≤ ((b : ℝ) - (a : ℝ)) / (4 * (M : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : 1 ≤ ((b : ℝ) - (a : ℝ)) * (k : ℝ) := by
            have := mul_le_mul_of_nonneg_right hgap (le_of_lt hkposR)
            rw [add_mul, inv_mul_cancel₀ (ne_of_gt hkposR)] at this
            linarith
          nlinarith
        have h2 : 4 / (gapDenom n : ℝ) ≤ 1 / (4 * (k : ℝ) * (M : ℝ)) := by
          rw [div_le_div_iff₀ hqpos (by positivity)]; linarith
        exact le_trans h2 h1
      have h2L : 1 / (2 * (L : ℝ)) ≤ 1 / (2 * (gapDenom n : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (gapDenom n : ℝ) < (L : ℝ) := by exact_mod_cast hL_gt
        linarith
      constructor
      · rintro ⟨ψ0, hψ0, hge⟩
        let ψ : Qubits n := WithLp.toLp 2 (fun w =>
          if ∀ j : Fin n, V.length ≤ j.val → w j = false then
            ψ0.ofLp (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩)
          else 0)
        have hψ_norm : ‖ψ‖ = 1 := by
          have hsq : ‖ψ‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            let emb : (Fin V.length → Bool) → (Fin n → Bool) :=
              fun y i => if hi : i.val < V.length then y ⟨i.val, hi⟩ else false
            have hemb_inj : Function.Injective emb := by
              intro y1 y2 h; funext i
              have := congrFun h ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
              simpa [emb, i.isLt] using this
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
            · rw [Finset.sum_image (fun y1 _ y2 _ h => hemb_inj h)]
              have hterm : ∀ y : Fin V.length → Bool, ‖ψ.ofLp (emb y)‖ ^ 2 = ‖ψ0.ofLp y‖ ^ 2 := fun y => by
                have hzero : ∀ j : Fin n, V.length ≤ j.val → emb y j = false := fun j hj => by
                  simp [emb, show ¬(j.val < V.length) by omega]
                have harg : (fun i : Fin V.length => emb y ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) = y := by
                  funext i; simp [emb, i.isLt]
                change ‖if ∀ j : Fin n, V.length ≤ j.val → emb y j = false then
                  ψ0.ofLp (fun i => emb y ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) else 0‖ ^ 2 = ‖ψ0.ofLp y‖ ^ 2
                rw [ite_eq_left hzero, harg]
              simp_rw [hterm, ← EuclideanSpace.norm_sq_eq, hψ0, one_pow]
            · intro w _ hw
              have hnot : ¬(∀ j : Fin n, V.length ≤ j.val → w j = false) := by
                intro hall
                apply hw
                refine Finset.mem_image.mpr ⟨fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩, Finset.mem_univ _, ?_⟩
                funext j
                by_cases hj : j.val < V.length
                · simp [emb, hj]
                · simp [emb, hj, (hall j (by omega)).symm]
              simp [ψ, hnot]
          nlinarith [norm_nonneg ψ]
        refine ⟨ψ, hψ_norm, ?_⟩
        rw [triQMC_mode2_prob inst hnd hmode2 hK_le_L ψ hψ_norm]
        have hslice_sum : (∑ z : Fin (n - G.numQubits) → Bool,
            rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
              if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
              else z ⟨i.val - G.numQubits, by have hi' : i.val < n := i.isLt; omega⟩)) =
            (star ψ0.ofLp ⬝ᵥ (QMC.Statement.qmcHam V *ᵥ ψ0.ofLp)).re := by
          rw [Finset.sum_eq_single (fun _ => false)]
          · let ψ0G : Qubits G.numQubits := ψ0
            change rayleigh G.qmcOp _ = (star ψ0G.ofLp ⬝ᵥ (QMC.Statement.qmcHam G.sites *ᵥ ψ0G.ofLp)).re
            rw [rayleigh_qmcHam_eq_qmcOp G ψ0G]
            congr 1; funext s
            have hzero : ∀ j : Fin n, V.length ≤ j.val →
                (if hi : j.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨j.val, hi⟩ else false) = false :=
              fun j hj => by simp [G, InducedTriangularGraph.numQubits, show ¬(j.val < V.length) by omega]
            change (if ∀ j : Fin n, V.length ≤ j.val →
                (if hi : j.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨j.val, hi⟩ else false) = false then
                ψ0G.ofLp (fun i => if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩ else false)
              else 0) = ψ0G.ofLp ((bitsFinEquiv G.numQubits).symm s)
            rw [ite_eq_left hzero]
            exact congrArg ψ0G.ofLp (funext fun i => by simp [i.isLt])
          · intro z _ hz
            have hex : ∃ j : Fin (n - G.numQubits), z j = true := by
              by_contra hall; push Not at hall
              apply hz; funext j; exact Bool.eq_false_iff.mpr (hall j)
            obtain ⟨j0, hj0⟩ := hex
            have hzero_vec : (fun s => ψ.ofLp fun i =>
                if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
                else z ⟨i.val - G.numQubits, by have hi' : i.val < n := i.isLt; omega⟩) = 0 := by
              funext s
              have hnot : ¬(∀ j : Fin n, V.length ≤ j.val →
                  (if hi : j.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨j.val, hi⟩
                  else z ⟨j.val - G.numQubits, by have hi' : j.val < n := j.isLt; omega⟩) = false) := by
                intro hall
                have h := hall ⟨G.numQubits + j0.val, by omega⟩ (by simp [G, InducedTriangularGraph.numQubits])
                simp only [show ¬(G.numQubits + j0.val < G.numQubits) by omega, ↓reduceDIte] at h
                have heq : (⟨G.numQubits + j0.val - G.numQubits, by omega⟩ : Fin (n - G.numQubits)) = j0 := by
                  apply Fin.ext; dsimp; omega
                rw [heq, hj0] at h; exact Bool.noConfusion h
              simp [ψ, hnot]
            rw [hzero_vec]; unfold rayleigh; simp
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hslice_sum]
        have hQ_lo : (b : ℝ) / (2 * (M : ℝ)) ≤
            (1 / 2 : ℝ) * ((1 / (M : ℝ)) * (star ψ0.ofLp ⬝ᵥ (QMC.Statement.qmcHam V *ᵥ ψ0.ofLp)).re) := by
          have : (1 / 2 : ℝ) * ((1 / (M : ℝ)) * (star ψ0.ofLp ⬝ᵥ (QMC.Statement.qmcHam V *ᵥ ψ0.ofLp)).re) =
              (star ψ0.ofLp ⬝ᵥ (QMC.Statement.qmcHam V *ᵥ ψ0.ofLp)).re / (2 * (M : ℝ)) := by field_simp
          rw [this, div_le_div_iff_of_pos_right (by positivity)]; exact hge
        have halg : (b : ℝ) / (2 * (M : ℝ)) +
            (1 / 2 : ℝ) * (1 - ((a : ℝ) + (b : ℝ)) / (2 * (M : ℝ)) - 1 / (L : ℝ)) =
            1 / 2 + ((b : ℝ) - (a : ℝ)) / (4 * (M : ℝ)) - 1 / (2 * (L : ℝ)) := by field_simp; ring
        have hK_half := mul_lt_mul_of_pos_left hK_bounds.1 (by norm_num : (0 : ℝ) < 1 / 2)
        have h4q : (4 : ℝ) / (gapDenom n : ℝ) = 4 * (1 / (gapDenom n : ℝ)) := by ring
        have hhalfq : (1 : ℝ) / (2 * (gapDenom n : ℝ)) = (1 / 2 : ℝ) * (1 / (gapDenom n : ℝ)) := by ring
        have hinv_pos : (0 : ℝ) < 1 / (gapDenom n : ℝ) := by positivity
        rw [mul_add]; linarith
      · intro hno ψ hψ
        rw [triQMC_mode2_prob inst hnd hmode2 hK_le_L ψ hψ]
        have hslice_le : ∀ z : Fin (n - G.numQubits) → Bool,
            let φz : Qubits G.numQubits := WithLp.toLp 2 (fun y => ψ.ofLp fun i =>
              if hi : i.val < G.numQubits then y ⟨i.val, hi⟩
              else z ⟨i.val - G.numQubits, by have hi' : i.val < n := i.isLt; omega⟩)
            rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
              if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
              else z ⟨i.val - G.numQubits, by have hi' : i.val < n := i.isLt; omega⟩) ≤ (a : ℝ) * ‖φz‖ ^ 2 := by
          intro z φz
          have heq : rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
              if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
              else z ⟨i.val - G.numQubits, by have hi' : i.val < n := i.isLt; omega⟩) =
              (star φz.ofLp ⬝ᵥ (QMC.Statement.qmcHam G.sites *ᵥ φz.ofLp)).re := by
            rw [rayleigh_qmcHam_eq_qmcOp G φz]
          rw [heq]
          by_cases hz0 : ‖φz‖ = 0
          · have hφ0 : φz = 0 := norm_eq_zero.mp hz0
            rw [hφ0]; simp
          · have hpos : 0 < ‖φz‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
            let u : Qubits G.numQubits := ((‖φz‖⁻¹ : ℝ) : ℂ) • φz
            have hu_norm : ‖u‖ = 1 := by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
                inv_mul_cancel₀ hz0]
            have hu_le : (star u.ofLp ⬝ᵥ (QMC.Statement.qmcHam G.sites *ᵥ u.ofLp)).re ≤ (a : ℝ) :=
              hno u hu_norm
            have hφu : φz.ofLp = ((‖φz‖ : ℝ) : ℂ) • u.ofLp := by
              ext y
              simp only [u, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
                ← Complex.ofReal_mul, mul_inv_cancel₀ hz0, Complex.ofReal_one, one_mul]
            have hstar_u : star (((‖φz‖ : ℝ) : ℂ) • u.ofLp) = ((‖φz‖ : ℝ) : ℂ) • star u.ofLp := by
              ext y; simp
            have hscale : (star φz.ofLp ⬝ᵥ (QMC.Statement.qmcHam G.sites *ᵥ φz.ofLp)).re =
                ‖φz‖ ^ 2 * (star u.ofLp ⬝ᵥ (QMC.Statement.qmcHam G.sites *ᵥ u.ofLp)).re := by
              let φz' : Qubits G.sites.length := φz
              let u' : Qubits G.sites.length := u
              have hφu' : φz'.ofLp = ((‖φz‖ : ℝ) : ℂ) • u'.ofLp := hφu
              have hstar_u' : star (((‖φz‖ : ℝ) : ℂ) • u'.ofLp) = ((‖φz‖ : ℝ) : ℂ) • star u'.ofLp := hstar_u
              change (star φz'.ofLp ⬝ᵥ (QMC.Statement.qmcHam G.sites *ᵥ φz'.ofLp)).re =
                ‖φz‖ ^ 2 * (star u'.ofLp ⬝ᵥ (QMC.Statement.qmcHam G.sites *ᵥ u'.ofLp)).re
              rw [hφu', Matrix.mulVec_smul, hstar_u', dotProduct_smul, smul_dotProduct,
                smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul]
            rw [hscale]
            nlinarith [sq_nonneg ‖φz‖]
        have hsum_norms : (∑ z : Fin (n - G.numQubits) → Bool,
            ‖(WithLp.toLp 2 (fun y : Fin G.numQubits → Bool => ψ.ofLp fun i =>
              if hi : i.val < G.numQubits then y ⟨i.val, hi⟩
              else z ⟨i.val - G.numQubits, by have hi' : i.val < n := i.isLt; omega⟩) : Qubits G.numQubits)‖ ^ 2) = 1 := by
          simp_rw [EuclideanSpace.norm_sq_eq]
          let eSplitW : (Fin n → Bool) ≃ (Fin G.numQubits → Bool) × (Fin (n - G.numQubits) → Bool) :=
            { toFun := fun w => (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩,
                                 fun j => w ⟨G.numQubits + j.val, by omega⟩)
              invFun := fun p i => if hi : i.val < G.numQubits then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - G.numQubits, by omega⟩
              left_inv := fun w => by
                funext i; by_cases hi : i.val < G.numQubits
                · simp [hi]
                · simp only [hi, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
              right_inv := fun ⟨y, z⟩ => by
                apply Prod.ext
                · funext i; simp [i.isLt]
                · funext j; simp [show ¬(G.numQubits + j.val < G.numQubits) by omega] }
          trans (∑ z : Fin (n - G.numQubits) → Bool, ∑ y : Fin G.numQubits → Bool,
              ‖ψ.ofLp (eSplitW.symm (y, z))‖ ^ 2)
          · rfl
          · rw [← Fintype.sum_prod_type_right (f := fun p => ‖ψ.ofLp (eSplitW.symm p)‖ ^ 2),
              eSplitW.symm.sum_comp (fun w => ‖ψ.ofLp w‖ ^ 2), ← EuclideanSpace.norm_sq_eq, hψ, one_pow]
        have hsum_le : (∑ z : Fin (n - G.numQubits) → Bool,
            rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
              if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
              else z ⟨i.val - G.numQubits, by have hi' : i.val < n := i.isLt; omega⟩)) ≤ (a : ℝ) := by
          calc _ ≤ ∑ z : Fin (n - G.numQubits) → Bool,
                (a : ℝ) * ‖(WithLp.toLp 2 (fun y : Fin G.numQubits → Bool => ψ.ofLp fun i =>
                  if hi : i.val < G.numQubits then y ⟨i.val, hi⟩
                  else z ⟨i.val - G.numQubits, by have hi' : i.val < n := i.isLt; omega⟩) : Qubits G.numQubits)‖ ^ 2 :=
                Finset.sum_le_sum fun z _ => hslice_le z
            _ = (a : ℝ) * 1 := by rw [← Finset.mul_sum, hsum_norms]
            _ = (a : ℝ) := mul_one _
        have hQ_hi : (1 / 2 : ℝ) * ((1 / (M : ℝ)) *
            (∑ z : Fin (n - G.numQubits) → Bool,
              rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
                if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
                else z ⟨i.val - G.numQubits, by have hi' : i.val < n := i.isLt; omega⟩))) ≤ (a : ℝ) / (2 * (M : ℝ)) := by
          have : (1 / 2 : ℝ) * ((1 / (M : ℝ)) *
              (∑ z : Fin (n - G.numQubits) → Bool,
                rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
                  if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
                  else z ⟨i.val - G.numQubits, by have hi' : i.val < n := i.isLt; omega⟩))) =
              (∑ z : Fin (n - G.numQubits) → Bool,
                rayleigh G.qmcOp (fun s => ψ.ofLp fun i =>
                  if hi : i.val < G.numQubits then (bitsFinEquiv G.numQubits).symm s ⟨i.val, hi⟩
                  else z ⟨i.val - G.numQubits, by have hi' : i.val < n := i.isLt; omega⟩)) / (2 * (M : ℝ)) := by field_simp
          rw [this, div_le_div_iff_of_pos_right (by positivity)]; exact hsum_le
        have halg : (a : ℝ) / (2 * (M : ℝ)) +
            (1 / 2 : ℝ) * (1 - ((a : ℝ) + (b : ℝ)) / (2 * (M : ℝ))) =
            1 / 2 - ((b : ℝ) - (a : ℝ)) / (4 * (M : ℝ)) := by field_simp; ring
        have hK_half := mul_le_mul_of_nonneg_left hK_bounds.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h4q : (4 : ℝ) / (gapDenom n : ℝ) = 4 * (1 / (gapDenom n : ℝ)) := by ring
        have hinv_pos : (0 : ℝ) < 1 / (gapDenom n : ℝ) := by positivity
        rw [mul_add]; linarith

/-- Amplified length-uniform verifier for `QMC.Statement.triangularQMC`. -/
noncomputable def triangularQMCVerifier : UniformVerifierFamily :=
  (singleVerifierOf triQMCOracle).amplify ampReps computableInPolyTime_ampReps

/-- **`PromiseQMA (2/3) (1/3)` Membership for `QMC.Statement.triangularQMC`**. -/
theorem triangularQMC_mem_PromiseQMA :
    triangularQMC ∈ PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) encTriQMC := by
  refine ⟨triangularQMCVerifier, fun inst => ⟨?_, ?_⟩⟩
  · rintro ⟨hnd, _, hk, hgap, ψ0, hψ0, hge⟩
    obtain ⟨ψ, hψ, hacc⟩ := (triQMC_single_gap inst hnd hk hgap).1 ⟨ψ0, hψ0, hge⟩
    exact exists_two_thirds_le_acceptProb_amplify_of_gap (singleVerifierOf triQMCOracle)
      computableInPolyTime_ampReps (two_le_gapDenom _) le_rfl hψ hacc
  · rintro ⟨hnd, _, hk, hgap, hno⟩ Ψ hΨ
    exact acceptProb_amplify_le_of_gap (singleVerifierOf triQMCOracle)
      computableInPolyTime_ampReps (two_le_gapDenom _) le_rfl
      ((triQMC_single_gap inst hnd hk hgap).2 hno) Ψ hΨ

/-! ## Section 4: Main Theorem -/

/-- **Main Theorem**: Unit-weight Quantum Max Cut on vertex-induced subgraphs of the triangular
    lattice (max degree ≤ 3) is `PromiseQMA (2/3) (1/3)`-complete in `cslib-frontier`. -/
theorem triangularQMC_QMAComplete : TriangularQMCIsQMAComplete :=
  ⟨triangularQMC_mem_PromiseQMA, fun enc P hP => triangularQMC_QMAHard enc P hP⟩

end QMC.Main
