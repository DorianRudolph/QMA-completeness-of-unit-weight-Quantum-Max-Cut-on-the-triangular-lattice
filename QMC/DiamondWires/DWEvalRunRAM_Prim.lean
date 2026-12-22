import Mathlib.Tactic
import QMC.DiamondWires.DWEvalRAM_Subs
import QMC.DiamondWires.DWEvalJobFmt
import QMC.QMA.Sec8Stage2RAM_Prim

set_option backward.isDefEq.respectTransparency false

/-!
# Stage 2B Primitives, Unconditional Output Bounds & Validator (`DWEvalRunRAM_Prim.lean`)

Provides the modular verified building blocks for Stage 2B (`DWEvalRunRAM.lean`):
1. **Exact Weight & Bond-Count Identities**:
   - `bondsAbsWeight_segsCompBonds_eq`: exact linear formula `103 * M_d + ∑ (len + [full])`
     matching our single-pass RAM validator without materializing bonds.
   - `segsCompBonds_length_le_bondsAbsWeight`: guarantees `nb ≤ dwMaxBondsWt`.
2. **Unconditional Polynomial Output & Word-Width Bounds**:
   - `evalJobsFold_natAbs_bounds`: bounds every intermediate accumulator `(F, J, W, Z0)` and
     proves `q_a.natAbs, q_b.natAbs` are **unconditionally polynomial in `L`** (exact cancellation
     of `s² * 2^{2 L_prec + k_cut + 2}` even on adversarial inputs!).
3. **Verified `RAMProg 80` Primitives**:
   - Parameter-block accessors `progDR_loadPar`, `progDR_storePar`, `progDR_max`, `progDR_ztdiv`,
     `progDR_log2`, `progDR_pow2`, `progDR_zAdd`, `progDR_zSub`, `progDR_zMul`.
   - `progDR_validateHeaderAndPts`, `progDR_computeSchedule`, `progDR_validateAllJobs`.

- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace QMC.DiamondWires.DWEvalRunRAM

open QMC.QMA QMC.QMA.PolyRAM QMC.QMA.RoutingRAM QMC.QMA.RoutingCompile
open QMC.QMA.SpectralApprox QMC.QMA.Sec8MatRAM QMC.QMA.Sec8Stage2RAM
open QMC.DiamondWires.LatticeEmbedding QMC.DiamondWires.DWCompEval
open QMC.DiamondWires.DWEvalPure QMC.DiamondWires.DWEvalSpec
open QMC.DiamondWires.DWEvalRAMSubs QMC.DiamondWires.DWEvalJobFmt

/-! ## Section 1: Exact Weight/Bond Identities & Unconditional Output Magnitude Bounds -/

lemma bondsAbsWeight_append (b₁ b₂ : List (ℕ × ℕ × ℤ)) :
    bondsAbsWeight (b₁ ++ b₂) = bondsAbsWeight b₁ + bondsAbsWeight b₂ := by
  unfold bondsAbsWeight
  rw [List.map_append, List.sum_append]

lemma bondsAbsWeight_chainDiamondBonds (p M_d : ℕ) :
    bondsAbsWeight (chainDiamondBonds p M_d) = 103 * M_d := by
  induction M_d with
  | zero => simp [chainDiamondBonds, bondsAbsWeight]
  | succ k ih =>
    have hsp : chainDiamondBonds p (k + 1) = chainDiamondBonds p k ++ diamondBondsAt p k := by
      unfold chainDiamondBonds; rw [List.range_succ, List.flatMap_append]; simp
    rw [hsp, bondsAbsWeight_append, ih]
    have hd : bondsAbsWeight (diamondBondsAt p k) = 103 := by
      simp [diamondBondsAt, bondsAbsWeight]
    rw [hd]; omega

lemma segsAllConnBonds_length_eq {p : ℕ} {segs : List WireSeg} (hval : ValidSegs p segs) :
    (segsAllConnBonds p segs).length =
      (segs.map fun s => s.len + if segKindTag s = 0 then 1 else 0).sum := by
  have hgen : ∀ (l : List WireSeg) (off : ℕ),
      (∀ s ∈ l, 1 ≤ s.len) →
      ((segOffset.go off l).flatMap fun x => segConnBonds p x.2 x.1).length =
        (l.map fun s => s.len + if segKindTag s = 0 then 1 else 0).sum := by
    intro l
    induction l with
    | nil => intro _ _; simp [segOffset.go]
    | cons s rest ih =>
      intro off hl
      have hs1 : 1 ≤ s.len := hl s List.mem_cons_self
      have hrest := ih (off + s.len) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      simp only [segOffset.go, List.flatMap_cons, List.length_append, hrest, List.map_cons, List.sum_cons]
      have hsc : (segConnBonds p off s).length = s.len + if segKindTag s = 0 then 1 else 0 := by
        cases s with
        | full u v len =>
          have hne : len ≠ 0 := by simp [WireSeg.len] at hs1; omega
          simp [segConnBonds, wireConnBonds, segKindTag, WireSeg.len, hne]; omega
        | half u len =>
          have hne : len ≠ 0 := by simp [WireSeg.len] at hs1; omega
          simp [segConnBonds, halfWireConnBonds, segKindTag, WireSeg.len, hne]; omega
      rw [hsc]
  exact hgen segs 0 fun s hs => by
    have hv := hval s hs
    cases s with
    | full _ _ l => exact hv.2.2.2
    | half _ l => exact hv.2

/-- Exact linear weight identity used by `progDR_validateAllJobs` to validate
    `bondsAbsWeight (segsCompBonds p segs) ≤ dwMaxBondsWt` in a single pass over `segs`. -/
theorem bondsAbsWeight_segsCompBonds_eq {p : ℕ} {segs : List WireSeg} (hval : ValidSegs p segs) :
    bondsAbsWeight (segsCompBonds p segs) =
      103 * segsTotalDiamonds segs +
        (segs.map fun s => s.len + if segKindTag s = 0 then 1 else 0).sum := by
  unfold segsCompBonds
  rw [bondsAbsWeight_append, bondsAbsWeight_chainDiamondBonds]
  have hconn : bondsAbsWeight ((segsAllConnBonds p segs).map fun e => (e.1, e.2, (1 : ℤ))) =
      (segsAllConnBonds p segs).length := by
    unfold bondsAbsWeight
    rw [List.map_map]
    have h1 : ∀ (l : List (ℕ × ℕ)), (l.map ((fun b : ℕ × ℕ × ℤ => b.2.2.natAbs) ∘
        fun e => (e.1, e.2, (1 : ℤ)))).sum = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons _ rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; change 1 + rest.length = _; omega
    exact h1 _
  rw [hconn, segsAllConnBonds_length_eq hval]

/-- Every bond in `segsCompBonds` has weight `≥ 1`, so bond count `≤ bondsAbsWeight`. -/
theorem segsCompBonds_length_le_bondsAbsWeight (p : ℕ) (segs : List WireSeg) :
    (segsCompBonds p segs).length ≤ bondsAbsWeight (segsCompBonds p segs) := by
  have hgen : ∀ (bs : List (ℕ × ℕ × ℤ)), (∀ b ∈ bs, 1 ≤ b.2.2.natAbs) → bs.length ≤ bondsAbsWeight bs := by
    intro bs hbs
    induction bs with
    | nil => simp [bondsAbsWeight]
    | cons b rest ih =>
      have hb1 := hbs b List.mem_cons_self
      have hr := ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
      simp only [bondsAbsWeight, List.map_cons, List.sum_cons, List.length_cons] at hr ⊢
      omega
  refine hgen _ fun b hb => ?_
  unfold segsCompBonds at hb
  rw [List.mem_append] at hb
  rcases hb with hb | hb
  · unfold chainDiamondBonds at hb
    rw [List.mem_flatMap] at hb
    rcases hb with ⟨δ, _, hb⟩
    simp [diamondBondsAt] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [List.mem_map] at hb
    rcases hb with ⟨e, _, rfl⟩
    simp

/-- Exponential upper bound on `2 ^ (c * (Nat.log2 (n + 2) + 1) + c0)` as a polynomial in `n`! -/
lemma two_pow_linear_log2_le (c c0 n : ℕ) :
    2 ^ (c * (Nat.log2 (n + 2) + 1) + c0) ≤ 2 ^ c0 * (2 * (n + 2)) ^ c := by
  have hlog : 2 ^ (Nat.log2 (n + 2) + 1) ≤ 2 * (n + 2) := by
    have h1 : 2 ^ Nat.log2 (n + 2) ≤ n + 2 := Nat.log2_self_le (by omega)
    rw [pow_succ]; omega
  calc 2 ^ (c * (Nat.log2 (n + 2) + 1) + c0)
      = 2 ^ c0 * (2 ^ (Nat.log2 (n + 2) + 1)) ^ c := by
        rw [pow_add, mul_comm c, pow_mul, mul_comm]
    _ ≤ 2 ^ c0 * (2 * (n + 2)) ^ c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog c)

/-- Unconditional magnitude bounds for every prefix of `evalJobsFold` on valid jobs. -/
theorem evalJobsFold_prefix_natAbs_bounds {L h k_cut B_acc g_inv bJobs : ℕ}
    {jobs : List DWJob}
    (hvalid : ∀ j ∈ jobs, ValidJob L h k_cut bJobs j) :
    let sc := dwSchedule L h k_cut B_acc g_inv
    let D_max := 2 ^ dwMaxQubits L h k_cut
    let P_u := 4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut + 4 * sc.M_nat
    ∀ k ≤ jobs.length,
      let acc := evalJobsFold sc k_cut (jobs.take k)
      acc.1.natAbs ≤ k * bJobs * P_u * 2 ^ (2 * sc.L_prec) ∧
      acc.2.1.natAbs ≤ P_u * 2 ^ (2 * sc.L_prec) ∧
      acc.2.2.1.natAbs ≤ P_u * 2 ^ (2 * sc.L_prec) ∧
      acc.2.2.2.natAbs ≤ k * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := by
  intro sc D_max P_u k
  induction k with
  | zero => intro _; simp [evalJobsFold]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have htake : jobs.take (k + 1) = jobs.take k ++ [jobs[k]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    set j := jobs[k]'(by omega)
    have hj_val : ValidJob L h k_cut bJobs j := hvalid j (List.getElem_mem (by omega))
    have hns := segsCompBonds_nsIter_bounds (B_acc := B_acc) (g_inv := g_inv)
      hj_val.2.2.2.2.2.1 hj_val.2.2.2.2.2.2.1 hj_val.2.2.2.2.2.2.2
    set r := evalSegsWith sc j.p j.segs
    have hr1 : r.1.natAbs ≤ sc.M_nat * 2 ^ sc.L_prec := hns.2.2.2.1
    have hd_le : 2 ^ segsNumQubits j.p j.segs ≤ D_max :=
      Nat.pow_le_pow_right (by omega) hj_val.2.2.2.2.2.2.1
    have hr2 : r.2.natAbs ≤ 4 * D_max * D_max * sc.M_nat * 2 ^ (2 * sc.L_prec) := by
      have h0 : r.2.natAbs ≤ 2 ^ segsNumQubits j.p j.segs * 2 ^ segsNumQubits j.p j.segs *
          (2 * 2 ^ sc.L_prec) * (2 * sc.M_nat * 2 ^ sc.L_prec) := hns.2.2.2.2.2
      have hdd : 2 ^ segsNumQubits j.p j.segs * 2 ^ segsNumQubits j.p j.segs ≤ D_max * D_max :=
        Nat.mul_le_mul hd_le hd_le
      have hpow : 2 ^ sc.L_prec * 2 ^ sc.L_prec = 2 ^ (2 * sc.L_prec) := by
        rw [← pow_add, two_mul]
      calc r.2.natAbs
          ≤ D_max * D_max * (2 * 2 ^ sc.L_prec) * (2 * sc.M_nat * 2 ^ sc.L_prec) :=
            le_trans h0 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdd))
        _ = 4 * D_max * D_max * sc.M_nat * (2 ^ sc.L_prec * 2 ^ sc.L_prec) := by ring
        _ = 4 * D_max * D_max * sc.M_nat * 2 ^ (2 * sc.L_prec) := by rw [hpow]
    have hdiff : (r.2 - 4 * (2 : ℤ) ^ sc.L_prec * r.1).natAbs ≤ P_u * 2 ^ (2 * sc.L_prec) := by
      have hsub := Int.natAbs_sub_le r.2 (4 * (2 : ℤ) ^ sc.L_prec * r.1)
      have hmul : (4 * (2 : ℤ) ^ sc.L_prec * r.1).natAbs ≤ 4 * sc.M_nat * 2 ^ (2 * sc.L_prec) := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
        have hpow : 2 ^ sc.L_prec * 2 ^ sc.L_prec = 2 ^ (2 * sc.L_prec) := by
          rw [← pow_add, two_mul]
        calc (4 : ℤ).natAbs * 2 ^ sc.L_prec * r.1.natAbs
            ≤ 4 * 2 ^ sc.L_prec * (sc.M_nat * 2 ^ sc.L_prec) := Nat.mul_le_mul_left _ hr1
          _ = 4 * sc.M_nat * (2 ^ sc.L_prec * 2 ^ sc.L_prec) := by ring
          _ = 4 * sc.M_nat * 2 ^ (2 * sc.L_prec) := by rw [hpow]
      have hsum : 4 * D_max * D_max * sc.M_nat * 2 ^ (2 * sc.L_prec) +
          4 * sc.M_nat * 2 ^ (2 * sc.L_prec) ≤ P_u * 2 ^ (2 * sc.L_prec) := by
        have : 4 * D_max * D_max * sc.M_nat + 4 * sc.M_nat ≤ P_u := by dsimp only [P_u]; omega
        calc _ = (4 * D_max * D_max * sc.M_nat + 4 * sc.M_nat) * 2 ^ (2 * sc.L_prec) := by ring
          _ ≤ P_u * 2 ^ (2 * sc.L_prec) := Nat.mul_le_mul_right _ this
      omega
    have hMd_le : segsTotalDiamonds j.segs ≤ dwMaxQubits L h k_cut := by
      have hq := hj_val.2.2.2.2.2.2.1
      unfold segsNumQubits at hq; omega
    have hstep_eq : evalJobsFold sc k_cut (jobs.take (k + 1)) =
        stepJobAcc sc k_cut (evalJobsFold sc k_cut (jobs.take k)) j := by
      unfold evalJobsFold; rw [htake, List.foldl_append]; rfl
    rw [hstep_eq]
    set acc := evalJobsFold sc k_cut (jobs.take k)
    have hgrowF : acc.1.natAbs ≤ (k + 1) * bJobs * P_u * 2 ^ (2 * sc.L_prec) := by
      have : k * bJobs * P_u * 2 ^ (2 * sc.L_prec) ≤ (k + 1) * bJobs * P_u * 2 ^ (2 * sc.L_prec) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
      exact le_trans hprev.1 this
    have hgrowZ : acc.2.2.2.natAbs ≤ (k + 1) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := by
      have : k * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) ≤ (k + 1) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      exact le_trans hprev.2.2.2 this
    unfold stepJobAcc
    dsimp only
    split_ifs with h0 h1 h2 h3 h4
    · -- tag = 0
      refine ⟨?_, hprev.2.1, hprev.2.2.1, hgrowZ⟩
      have ha := Int.natAbs_add_le acc.1 ((j.aux : ℤ) * (r.2 - 4 * (2 : ℤ) ^ sc.L_prec * r.1))
      have hmul : ((j.aux : ℤ) * (r.2 - 4 * (2 : ℤ) ^ sc.L_prec * r.1)).natAbs ≤
          bJobs * P_u * 2 ^ (2 * sc.L_prec) := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        calc j.aux * (r.2 - 4 * (2 : ℤ) ^ sc.L_prec * r.1).natAbs
            ≤ bJobs * (P_u * 2 ^ (2 * sc.L_prec)) := Nat.mul_le_mul hj_val.2.1 hdiff
          _ = bJobs * P_u * 2 ^ (2 * sc.L_prec) := by ring
      have hring : (k + 1) * bJobs * P_u * 2 ^ (2 * sc.L_prec) =
          k * bJobs * P_u * 2 ^ (2 * sc.L_prec) + bJobs * P_u * 2 ^ (2 * sc.L_prec) := by ring
      have hp1 : acc.1.natAbs ≤ k * bJobs * P_u * 2 ^ (2 * sc.L_prec) := hprev.1
      change (acc.1 + (j.aux : ℤ) * (r.2 - 4 * (2 : ℤ) ^ sc.L_prec * r.1)).natAbs ≤ _
      omega
    · -- tag = 1
      exact ⟨hgrowF, hdiff, hprev.2.2.1, hgrowZ⟩
    · -- tag = 2
      exact ⟨hgrowF, hprev.2.1, hdiff, hgrowZ⟩
    · -- tag = 3 (star)
      refine ⟨hgrowF, hprev.2.1, hprev.2.2.1, ?_⟩
      have ha := Int.natAbs_add_le acc.2.2.2
        (r.2 * (2 : ℤ) ^ k_cut + 100 * (segsTotalDiamonds j.segs : ℤ) * (2 : ℤ) ^ (2 * sc.L_prec + k_cut + 1))
      have hb := Int.natAbs_add_le (r.2 * (2 : ℤ) ^ k_cut)
        (100 * (segsTotalDiamonds j.segs : ℤ) * (2 : ℤ) ^ (2 * sc.L_prec + k_cut + 1))
      have ht1 : (r.2 * (2 : ℤ) ^ k_cut).natAbs ≤ 4 * D_max * D_max * sc.M_nat * 2 ^ (2 * sc.L_prec + k_cut + 1) := by
        rw [Int.natAbs_mul, Int.natAbs_pow]
        have hpow : 2 ^ (2 * sc.L_prec) * 2 ^ k_cut ≤ 2 ^ (2 * sc.L_prec + k_cut + 1) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
        calc r.2.natAbs * 2 ^ k_cut
            ≤ (4 * D_max * D_max * sc.M_nat * 2 ^ (2 * sc.L_prec)) * 2 ^ k_cut := Nat.mul_le_mul_right _ hr2
          _ = 4 * D_max * D_max * sc.M_nat * (2 ^ (2 * sc.L_prec) * 2 ^ k_cut) := by ring
          _ ≤ 4 * D_max * D_max * sc.M_nat * 2 ^ (2 * sc.L_prec + k_cut + 1) := Nat.mul_le_mul_left _ hpow
      have ht2 : (100 * (segsTotalDiamonds j.segs : ℤ) * (2 : ℤ) ^ (2 * sc.L_prec + k_cut + 1)).natAbs ≤
          200 * dwMaxQubits L h k_cut * 2 ^ (2 * sc.L_prec + k_cut + 1) := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
        have : (100 : ℤ).natAbs * segsTotalDiamonds j.segs ≤ 200 * dwMaxQubits L h k_cut := by
          change 100 * segsTotalDiamonds j.segs ≤ _; omega
        exact Nat.mul_le_mul_right _ this
      have htot : (r.2 * (2 : ℤ) ^ k_cut + 100 * (segsTotalDiamonds j.segs : ℤ) *
          (2 : ℤ) ^ (2 * sc.L_prec + k_cut + 1)).natAbs ≤ P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := by
        have : (4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut) * 2 ^ (2 * sc.L_prec + k_cut + 1) ≤
            P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) :=
          Nat.mul_le_mul_right _ (by dsimp only [P_u]; omega)
        have hring : 4 * D_max * D_max * sc.M_nat * 2 ^ (2 * sc.L_prec + k_cut + 1) +
            200 * dwMaxQubits L h k_cut * 2 ^ (2 * sc.L_prec + k_cut + 1) =
            (4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut) * 2 ^ (2 * sc.L_prec + k_cut + 1) := by ring
        omega
      have hring : (k + 1) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) =
          k * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) + P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := by ring
      have hp4 : acc.2.2.2.natAbs ≤ k * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := hprev.2.2.2
      change (acc.2.2.2 + (r.2 * (2 : ℤ) ^ k_cut + 100 * (segsTotalDiamonds j.segs : ℤ) *
        (2 : ℤ) ^ (2 * sc.L_prec + k_cut + 1))).natAbs ≤ _
      omega
    · -- tag = 4 (+Mobius)
      refine ⟨hgrowF, hprev.2.1, hprev.2.2.1, ?_⟩
      have haux_le : j.aux ≤ k_cut := hj_val.2.2.1 (Or.inl h4)
      have ha := Int.natAbs_add_le acc.2.2.2 (r.2 * (2 : ℤ) ^ j.aux)
      have ht1 : (r.2 * (2 : ℤ) ^ j.aux).natAbs ≤ P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := by
        rw [Int.natAbs_mul, Int.natAbs_pow]
        have hpow : 2 ^ (2 * sc.L_prec) * 2 ^ j.aux ≤ 2 ^ (2 * sc.L_prec + k_cut + 1) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
        calc r.2.natAbs * 2 ^ j.aux
            ≤ (4 * D_max * D_max * sc.M_nat * 2 ^ (2 * sc.L_prec)) * 2 ^ j.aux := Nat.mul_le_mul_right _ hr2
          _ = 4 * D_max * D_max * sc.M_nat * (2 ^ (2 * sc.L_prec) * 2 ^ j.aux) := by ring
          _ ≤ P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := Nat.mul_le_mul (by dsimp only [P_u]; omega) hpow
      have hring : (k + 1) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) =
          k * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) + P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := by ring
      have hp4 : acc.2.2.2.natAbs ≤ k * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := hprev.2.2.2
      change (acc.2.2.2 + r.2 * (2 : ℤ) ^ j.aux).natAbs ≤ _
      omega
    · -- tag = 5 (-Mobius)
      refine ⟨hgrowF, hprev.2.1, hprev.2.2.1, ?_⟩
      have h5 : j.tag = 5 := by have := hj_val.1; omega
      have haux_le : j.aux ≤ k_cut := hj_val.2.2.1 (Or.inr h5)
      have ha := Int.natAbs_sub_le acc.2.2.2 (r.2 * (2 : ℤ) ^ j.aux)
      have ht1 : (r.2 * (2 : ℤ) ^ j.aux).natAbs ≤ P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := by
        rw [Int.natAbs_mul, Int.natAbs_pow]
        have hpow : 2 ^ (2 * sc.L_prec) * 2 ^ j.aux ≤ 2 ^ (2 * sc.L_prec + k_cut + 1) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
        calc r.2.natAbs * 2 ^ j.aux
            ≤ (4 * D_max * D_max * sc.M_nat * 2 ^ (2 * sc.L_prec)) * 2 ^ j.aux := Nat.mul_le_mul_right _ hr2
          _ = 4 * D_max * D_max * sc.M_nat * (2 ^ (2 * sc.L_prec) * 2 ^ j.aux) := by ring
          _ ≤ P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := Nat.mul_le_mul (by dsimp only [P_u]; omega) hpow
      have hring : (k + 1) * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) =
          k * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) + P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := by ring
      have hp4 : acc.2.2.2.natAbs ≤ k * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1) := hprev.2.2.2
      change (acc.2.2.2 - r.2 * (2 : ℤ) ^ j.aux).natAbs ≤ _
      omega

/-- Exact cancellation of `s² * 2^{2 L_prec + k_cut + 2}` in `Int.tdiv (N_a * denom) D_tot`,
    yielding an **unconditional polynomial bound** on `aNum` and `bNum`! -/
theorem tdiv_threshold_natAbs_poly_bound
    {nS q L h k_cut B_acc g_inv bJobs aZ bZ denom : ℕ}
    {jobs : List DWJob}
    (hq : 1 ≤ q)
    (hvalid : ∀ j ∈ jobs, ValidJob L h k_cut bJobs j) :
    let sc := dwSchedule L h k_cut B_acc g_inv
    let acc := evalJobsFold sc k_cut jobs
    let s := 6 * q - 5
    let D_tot : ℕ := 108 * s * s * 2 ^ (2 * sc.L_prec + k_cut + 2)
    let N_z0 : ℤ := 216 * (s : ℤ) * (s : ℤ) * acc.2.2.2
    let N_F : ℤ := 27 * (s : ℤ) * (s : ℤ) * (2 : ℤ) ^ (k_cut + 2) * acc.1
    let N_J : ℤ := 9 * (s : ℤ) * ((s : ℤ) + 2) * (nS : ℤ) * (2 : ℤ) ^ (k_cut + 2) * acc.2.1
    let N_Lam : ℤ := ((s : ℤ) + 2) * ((s : ℤ) + 2) * (2 : ℤ) ^ (k_cut + 2) * acc.2.2.1
    let N_z' : ℤ := N_z0 - N_F - N_J
    let N_a : ℤ := N_z' + N_Lam * (zDec aZ + 1)
    let N_b : ℤ := N_z' + N_Lam * (zDec bZ - 1)
    let D_max := 2 ^ dwMaxQubits L h k_cut
    let P_u := 4 * D_max * D_max * sc.M_nat + 200 * dwMaxQubits L h k_cut + 4 * sc.M_nat
    let K_pol := P_u * (jobs.length * (1 + bJobs) + nS + max aZ bZ + 2)
    N_a.natAbs ≤ D_tot * K_pol ∧
    N_b.natAbs ≤ D_tot * K_pol ∧
    (Int.tdiv (N_a * (denom : ℤ)) (D_tot : ℤ)).natAbs ≤ denom * K_pol ∧
    (Int.tdiv (N_b * (denom : ℤ)) (D_tot : ℤ)).natAbs ≤ denom * K_pol := by
  intro sc acc s D_tot N_z0 N_F N_J N_Lam N_z' N_a N_b D_max P_u K_pol
  have hs1 : 1 ≤ s := by dsimp only [s]; omega
  have hs2 : s + 2 ≤ 3 * s := by omega
  have hacc := evalJobsFold_prefix_natAbs_bounds (B_acc := B_acc) (g_inv := g_inv) hvalid jobs.length le_rfl
  rw [List.take_length] at hacc
  set U := 2 ^ (2 * sc.L_prec + k_cut + 2)
  have hD_eq : D_tot = 108 * (s * s) * U := by dsimp only [D_tot, U]; ring
  have hD_pos : 0 < D_tot := by
    rw [hD_eq]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hs1 hs1)) (Nat.two_pow_pos _)
  have hpow_half : 2 * 2 ^ (2 * sc.L_prec + k_cut + 1) = U := by
    dsimp only [U]; rw [pow_succ]; ring
  have hpow_split : 2 ^ (k_cut + 2) * 2 ^ (2 * sc.L_prec) = U := by
    dsimp only [U]; rw [← pow_add]; congr 1; omega
  have hNz0 : N_z0.natAbs ≤ 108 * (s * s) * U * (jobs.length * P_u) := by
    dsimp only [N_z0]
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
    change 216 * s * s * acc.2.2.2.natAbs ≤ _
    calc 216 * s * s * acc.2.2.2.natAbs
        ≤ 216 * s * s * (jobs.length * P_u * 2 ^ (2 * sc.L_prec + k_cut + 1)) :=
          Nat.mul_le_mul_left _ hacc.2.2.2
      _ = 108 * (s * s) * (2 * 2 ^ (2 * sc.L_prec + k_cut + 1)) * (jobs.length * P_u) := by ring
      _ = 108 * (s * s) * U * (jobs.length * P_u) := by rw [hpow_half]
  have hNF : N_F.natAbs ≤ 108 * (s * s) * U * (jobs.length * bJobs * P_u) := by
    dsimp only [N_F]
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
    change 27 * s * s * 2 ^ (k_cut + 2) * acc.1.natAbs ≤ _
    calc 27 * s * s * 2 ^ (k_cut + 2) * acc.1.natAbs
        ≤ 27 * s * s * 2 ^ (k_cut + 2) * (jobs.length * bJobs * P_u * 2 ^ (2 * sc.L_prec)) :=
          Nat.mul_le_mul_left _ hacc.1
      _ = 27 * (s * s) * (2 ^ (k_cut + 2) * 2 ^ (2 * sc.L_prec)) * (jobs.length * bJobs * P_u) := by ring
      _ = 27 * (s * s) * U * (jobs.length * bJobs * P_u) := by rw [hpow_split]
      _ ≤ 108 * (s * s) * U * (jobs.length * bJobs * P_u) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hNJ : N_J.natAbs ≤ 108 * (s * s) * U * (nS * P_u) := by
    dsimp only [N_J]
    have hsp2 : ((s : ℤ) + 2).natAbs = s + 2 := by exact_mod_cast Int.natAbs_natCast (s + 2)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,
        Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_pow, hsp2]
    change 9 * s * (s + 2) * nS * 2 ^ (k_cut + 2) * acc.2.1.natAbs ≤ _
    have hss : 9 * s * (s + 2) ≤ 108 * (s * s) := by
      have h1 : s * (s + 2) ≤ 3 * (s * s) := by
        calc s * (s + 2) ≤ s * (3 * s) := Nat.mul_le_mul_left s hs2
          _ = 3 * (s * s) := by ring
      calc 9 * s * (s + 2) = 9 * (s * (s + 2)) := by ring
        _ ≤ 9 * (3 * (s * s)) := Nat.mul_le_mul_left 9 h1
        _ ≤ 108 * (s * s) := by omega
    calc 9 * s * (s + 2) * nS * 2 ^ (k_cut + 2) * acc.2.1.natAbs
        ≤ 108 * (s * s) * nS * 2 ^ (k_cut + 2) * (P_u * 2 ^ (2 * sc.L_prec)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hss)) hacc.2.1
      _ = 108 * (s * s) * (2 ^ (k_cut + 2) * 2 ^ (2 * sc.L_prec)) * (nS * P_u) := by ring
      _ = 108 * (s * s) * U * (nS * P_u) := by rw [hpow_split]
  have hNLam : N_Lam.natAbs ≤ 108 * (s * s) * U * P_u := by
    dsimp only [N_Lam]
    have hsp2 : ((s : ℤ) + 2).natAbs = s + 2 := by exact_mod_cast Int.natAbs_natCast (s + 2)
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, hsp2]
    change (s + 2) * (s + 2) * 2 ^ (k_cut + 2) * acc.2.2.1.natAbs ≤ _
    have hss : (s + 2) * (s + 2) ≤ 108 * (s * s) := by
      have : (s + 2) * (s + 2) ≤ (3 * s) * (3 * s) := Nat.mul_le_mul hs2 hs2
      have : (3 * s) * (3 * s) = 9 * (s * s) := by ring
      omega
    calc (s + 2) * (s + 2) * 2 ^ (k_cut + 2) * acc.2.2.1.natAbs
        ≤ 108 * (s * s) * 2 ^ (k_cut + 2) * (P_u * 2 ^ (2 * sc.L_prec)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hss) hacc.2.2.1
      _ = 108 * (s * s) * (2 ^ (k_cut + 2) * 2 ^ (2 * sc.L_prec)) * P_u := by ring
      _ = 108 * (s * s) * U * P_u := by rw [hpow_split]
  have hz_le : ∀ z : ℕ, (zDec z).natAbs ≤ z := fun z => by
    unfold zDec; split_ifs <;> simp <;> omega
  have hα1 : (zDec aZ + 1).natAbs ≤ max aZ bZ + 2 := by
    have := Int.natAbs_add_le (zDec aZ) 1; have := hz_le aZ; omega
  have hβ1 : (zDec bZ - 1).natAbs ≤ max aZ bZ + 2 := by
    have := Int.natAbs_sub_le (zDec bZ) 1; have := hz_le bZ; omega
  have hNa : N_a.natAbs ≤ D_tot * K_pol := by
    have h1 := Int.natAbs_add_le N_z' (N_Lam * (zDec aZ + 1))
    have h2 := Int.natAbs_sub_le (N_z0 - N_F) N_J
    have h3 := Int.natAbs_sub_le N_z0 N_F
    have h4 : (N_Lam * (zDec aZ + 1)).natAbs ≤ 108 * (s * s) * U * P_u * (max aZ bZ + 2) := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hNLam hα1
    have hring : D_tot * K_pol =
        108 * (s * s) * U * (jobs.length * P_u) +
        108 * (s * s) * U * (jobs.length * bJobs * P_u) +
        108 * (s * s) * U * (nS * P_u) +
        108 * (s * s) * U * P_u * (max aZ bZ + 2) := by
      rw [hD_eq]; dsimp only [K_pol]; ring
    omega
  have hNb : N_b.natAbs ≤ D_tot * K_pol := by
    have h1 := Int.natAbs_add_le N_z' (N_Lam * (zDec bZ - 1))
    have h2 := Int.natAbs_sub_le (N_z0 - N_F) N_J
    have h3 := Int.natAbs_sub_le N_z0 N_F
    have h4 : (N_Lam * (zDec bZ - 1)).natAbs ≤ 108 * (s * s) * U * P_u * (max aZ bZ + 2) := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hNLam hβ1
    have hring : D_tot * K_pol =
        108 * (s * s) * U * (jobs.length * P_u) +
        108 * (s * s) * U * (jobs.length * bJobs * P_u) +
        108 * (s * s) * U * (nS * P_u) +
        108 * (s * s) * U * P_u * (max aZ bZ + 2) := by
      rw [hD_eq]; dsimp only [K_pol]; ring
    omega
  have htdiv_le : ∀ (X : ℤ), X.natAbs ≤ D_tot * K_pol →
      (Int.tdiv (X * (denom : ℤ)) (D_tot : ℤ)).natAbs ≤ denom * K_pol := fun X hX => by
    rw [Int.natAbs_tdiv, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    have hmul : X.natAbs * denom ≤ D_tot * (denom * K_pol) := by
      calc X.natAbs * denom ≤ (D_tot * K_pol) * denom := Nat.mul_le_mul_right denom hX
        _ = D_tot * (denom * K_pol) := by ring
    exact Nat.div_le_of_le_mul hmul
  exact ⟨hNa, hNb, htdiv_le N_a hNa, htdiv_le N_b hNb⟩

/-! ## Section 2: `RAMProg 80` Register Map, Parameter Block & Core Primitives -/

lemma le_28_80_dr : 28 ≤ 80 := by decide
lemma le_32_80_dr : 32 ≤ 80 := by decide
lemma le_66_80_dr : 66 ≤ 80 := by decide

abbrev emb28_80_dr : Fin 28 → Fin 80 := embCast le_28_80_dr
abbrev emb32_80_dr : Fin 32 → Fin 80 := embCast le_32_80_dr
abbrev emb66_80_dr : Fin 66 → Fin 80 := embCast le_66_80_dr

-- Caller-saved control & scratch registers `66..79` (untouched by `emb66_80_dr progEvalSegs`!)
abbrev rDR_Par : Fin 80 := 66
abbrev rDR_Cur : Fin 80 := 67
abbrev rDR_Idx : Fin 80 := 68
abbrev rDR_Lim : Fin 80 := 69
abbrev rDR_Cond : Fin 80 := 70
abbrev rDR_Ok : Fin 80 := 71
abbrev rDR_Tag : Fin 80 := 72
abbrev rDR_Aux : Fin 80 := 73
abbrev rDR_P : Fin 80 := 74
abbrev rDR_NumSegs : Fin 80 := 75
abbrev rDR_T1 : Fin 80 := 76
abbrev rDR_T2 : Fin 80 := 77
abbrev rDR_T3 : Fin 80 := 78
abbrev rDR_T4 : Fin 80 := 79

-- Fixed 45-word parameter/accumulator block offsets at `bp = xs.length`:
abbrev pBJobs : ℕ := 0
abbrev pLen : ℕ := 1
abbrev pBIn : ℕ := 2
abbrev pNS : ℕ := 3
abbrev pQ : ℕ := 4
abbrev pT : ℕ := 5
abbrev pH : ℕ := 6
abbrev pAZ : ℕ := 7
abbrev pBZ : ℕ := 8
abbrev pN : ℕ := 9
abbrev pNumPts : ℕ := 10
abbrev pNumJobs : ℕ := 11
abbrev pJobsLen : ℕ := 12
abbrev pL : ℕ := 13
abbrev pMaxDiam : ℕ := 14
abbrev pMaxQ : ℕ := 15
abbrev pMaxWt : ℕ := 16
abbrev pBAcc : ℕ := 17
abbrev pBDenom : ℕ := 18
abbrev pDenom : ℕ := 19
abbrev pScL : ℕ := 20
abbrev pScP : ℕ := 21
abbrev pScSb : ℕ := 22
abbrev pScSp : ℕ := 23
abbrev pScT : ℕ := 24
abbrev pScM : ℕ := 25
abbrev pScDelta : ℕ := 26
abbrev pScTauOff : ℕ := 27
abbrev pPowL : ℕ := 28
abbrev pPowP : ℕ := 29
abbrev pCNeg99 : ℕ := 30
abbrev pCPos1 : ℕ := 31
abbrev pPowK : ℕ := 32
abbrev pPow2LK1 : ℕ := 33
abbrev pOutBase : ℕ := 34
abbrev pBaseBonds : ℕ := 35
abbrev pBaseH : ℕ := 36
abbrev pBaseW : ℕ := 37
abbrev pBaseOut : ℕ := 38
abbrev pBaseT1 : ℕ := 39
abbrev pBaseT2 : ℕ := 40
abbrev pAccF : ℕ := 41
abbrev pAccJ : ℕ := 42
abbrev pAccW : ℕ := 43
abbrev pAccZ0 : ℕ := 44

/-- Load `mem[rDR_Par + off]` into `dst` (clobbers only `dst` and `rDR_T4`). -/
def progDR_loadPar (off : ℕ) (dst : Fin 80) : RAMProg 80 :=
  seqList [.setConst rDR_T4 off, .add rDR_Par rDR_T4 rDR_T4, .loadArr rDR_T4 dst]

theorem progDR_loadPar_execIn (off : ℕ) (dst : Fin 80) (_hd : dst ≠ rDR_T4)
    {bp B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hPar : s.regs rDR_Par = bp)
    (hoffB : bp + off < 2 ^ B) :
    ∃ s' : RAMState 80,
      (progDR_loadPar off dst).ExecIn s s' 3 B M ∧
      s'.Bounded B M ∧
      s'.regs dst = memRead s.mem (bp + off) ∧
      (∀ r : Fin 80, r ≠ dst → r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  have h1B : (bitsOfNat off).length ≤ B := bitsLen_of_lt (by omega)
  have h2B : (bitsOfNat (bp + off)).length ≤ B := bitsLen_of_lt hoffB
  let s1 := s.setReg rDR_T4 off
  have hs1 : (RAMProg.setConst rDR_T4 off).ExecIn s s1 1 B M := execIn_setConst hs_bd h1B
  have bs1 : s1.Bounded B M := hs_bd.setReg h1B
  let s2 := s1.setReg rDR_T4 (bp + off)
  have hs2 : (RAMProg.add rDR_Par rDR_T4 rDR_T4).ExecIn s1 s2 1 B M := by
    simpa [s2, s1, RAMState.setReg, Fin.ext_iff, hPar] using
      execIn_add (a := rDR_Par) (b := rDR_T4) (dst := rDR_T4) bs1
        (by simp [s1, RAMState.setReg, Fin.ext_iff, hPar]; exact h2B)
  have bs2 : s2.Bounded B M := bs1.setReg h2B
  let s3 := s2.setReg dst (memRead s.mem (bp + off))
  have hs3 : (RAMProg.loadArr rDR_T4 dst).ExecIn s2 s3 1 B M := by
    simpa [s3, s2, s1, RAMState.setReg, Fin.ext_iff] using
      execIn_loadArr (addr := rDR_T4) (dst := dst) bs2
  have bs3 : s3.Bounded B M := (hs3.choose_spec.2.invariants).2.1
  exact ⟨s3, (hs1.seq (hs2.seq hs3)).mono (by omega) le_rfl le_rfl, bs3,
    by simp [s3, RAMState.setReg],
    fun r h1 h2 => by simp [s3, s2, s1, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h2],
    rfl, rfl, rfl⟩

/-- Store `src` into `mem[rDR_Par + off]` (clobbers only `rDR_T4` and `mem[bp + off]`). -/
def progDR_storePar (off : ℕ) (src : Fin 80) : RAMProg 80 :=
  seqList [.setConst rDR_T4 off, .add rDR_Par rDR_T4 rDR_T4, .storeArr rDR_T4 src]

theorem progDR_storePar_execIn (off : ℕ) (src : Fin 80) (hs : src ≠ rDR_T4)
    {bp B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hPar : s.regs rDR_Par = bp)
    (hoffB : bp + off < 2 ^ B) (hoffM : bp + off < M) :
    ∃ s' : RAMState 80,
      (progDR_storePar off src).ExecIn s s' 3 B M ∧
      s'.Bounded B M ∧
      memRead s'.mem (bp + off) = s.regs src ∧
      (∀ addr, addr ≠ bp + off → memRead s'.mem addr = memRead s.mem addr) ∧
      (∀ r : Fin 80, r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  set v := s.regs src
  have h1B : (bitsOfNat off).length ≤ B := bitsLen_of_lt (by omega)
  have h2B : (bitsOfNat (bp + off)).length ≤ B := bitsLen_of_lt hoffB
  let s1 := s.setReg rDR_T4 off
  have hs1 : (RAMProg.setConst rDR_T4 off).ExecIn s s1 1 B M := execIn_setConst hs_bd h1B
  have bs1 : s1.Bounded B M := hs_bd.setReg h1B
  let s2 := s1.setReg rDR_T4 (bp + off)
  have hs2 : (RAMProg.add rDR_Par rDR_T4 rDR_T4).ExecIn s1 s2 1 B M := by
    simpa [s2, s1, RAMState.setReg, Fin.ext_iff, hPar] using
      execIn_add (a := rDR_Par) (b := rDR_T4) (dst := rDR_T4) bs1
        (by simp [s1, RAMState.setReg, Fin.ext_iff, hPar]; exact h2B)
  have bs2 : s2.Bounded B M := bs1.setReg h2B
  let s3 : RAMState 80 := { s2 with mem := memWrite s2.mem (bp + off) v }
  have hs3 : (RAMProg.storeArr rDR_T4 src).ExecIn s2 s3 1 B M := by
    have hs2_src : s2.regs src = v := by
      simp [s2, s1, RAMState.setReg, Function.update_of_ne hs, v]
    have h := execIn_storeArr (addr := rDR_T4) (val := src) bs2 (by simp [s2, RAMState.setReg]; exact hoffM)
    rw [hs2_src] at h
    simpa [s3, s2, RAMState.setReg] using h
  have bs3 : s3.Bounded B M := (hs3.choose_spec.2.invariants).2.1
  refine ⟨s3, (hs1.seq (hs2.seq hs3)).mono (by omega) le_rfl le_rfl, bs3,
    by change memRead (memWrite s.mem (bp + off) v) (bp + off) = v; simp [memRead_memWrite],
    fun addr hne => by change memRead (memWrite s.mem (bp + off) v) addr = memRead s.mem addr
                       simp [memRead_memWrite, hne],
    fun r hr => by change s2.regs r = s.regs r; simp [s2, s1, RAMState.setReg, Function.update_of_ne hr],
    rfl, rfl⟩

/-- Compute `dst := max (s.regs a) (s.regs b)` (clobbers only `dst` and `rDR_T4`, memory untouched). -/
def progDR_max (a b dst : Fin 80) : RAMProg 80 :=
  seqList [.lt a b rDR_T4, .ifNz rDR_T4 (.copy b dst) (.copy a dst)]

theorem progDR_max_execIn (a b dst : Fin 80) (ha : a ≠ rDR_T4) (hb : b ≠ rDR_T4)
    {B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 1 ≤ B) :
    ∃ s' : RAMState 80,
      (progDR_max a b dst).ExecIn s s' 3 B M ∧
      s'.Bounded B M ∧
      s'.regs dst = max (s.regs a) (s.regs b) ∧
      (∀ r : Fin 80, r ≠ dst → r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  set va := s.regs a; set vb := s.regs b
  let c := if va < vb then 1 else 0
  let s1 := s.setReg rDR_T4 c
  have hs1 : (RAMProg.lt a b rDR_T4).ExecIn s s1 1 B M := by
    simpa [s1, c, va, vb] using execIn_lt (a := a) (b := b) (dst := rDR_T4) hs_bd hB
  have bs1 : s1.Bounded B M := (hs1.choose_spec.2.invariants).2.1
  by_cases hlt : va < vb
  · let s2 := s1.setReg dst vb
    have hs2 : (RAMProg.copy b dst).ExecIn s1 s2 1 B M := by
      simpa [s2, s1, RAMState.setReg, Function.update_of_ne hb, vb] using execIn_copy (src := b) (dst := dst) bs1
    have bs2 : s2.Bounded B M := (hs2.choose_spec.2.invariants).2.1
    have hif := execIn_ifNz_true (cond := rDR_T4) (els := .copy a dst) (by simp [s1, c, hlt]) hs2
    exact ⟨s2, (hs1.seq hif).mono (by omega) le_rfl le_rfl, bs2,
      by simp [s2, RAMState.setReg, Nat.max_eq_right (Nat.le_of_lt hlt)],
      fun r h1 h2 => by simp [s2, s1, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h2],
      rfl, rfl, rfl⟩
  · let s2 := s1.setReg dst va
    have hs2 : (RAMProg.copy a dst).ExecIn s1 s2 1 B M := by
      simpa [s2, s1, RAMState.setReg, Function.update_of_ne ha, va] using execIn_copy (src := a) (dst := dst) bs1
    have bs2 : s2.Bounded B M := (hs2.choose_spec.2.invariants).2.1
    have hif := execIn_ifNz_false (cond := rDR_T4) (thn := .copy b dst) (by simp [s1, c, hlt]) hs2
    exact ⟨s2, (hs1.seq hif).mono (by omega) le_rfl le_rfl, bs2,
      by simp [s2, RAMState.setReg, Nat.max_eq_left (Nat.le_of_not_lt hlt)],
      fun r h1 h2 => by simp [s2, s1, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h2],
      rfl, rfl, rfl⟩

/-- Exact `intToSignMag (Int.tdiv z D)` on `encInt z` and positive `D : ℕ` in 7 RAM steps!
    Inputs: `rN = encInt z`, `rD = D` (`0 < D`).
    Outputs: `rSign = if (intToSignMag (Int.tdiv z D)).1 then 1 else 0`,
             `rMag = (intToSignMag (Int.tdiv z D)).2`.
    Uses scratch `rDR_T3, rDR_T4` (must be distinct from `rN, rD, rSign, rMag`; `rSign ≠ rMag`). -/
def progDR_ztdiv (rN rD rSign rMag : Fin 80) : RAMProg 80 :=
  seqList [
    .setConst rDR_T3 2,
    .mod rN rDR_T3 rDR_T4,
    .div rN rDR_T3 rMag,
    .div rMag rD rMag,
    .ifNz rMag (.copy rDR_T4 rSign) (.setConst rSign 0)
  ]

theorem progDR_ztdiv_execIn (rN rD rSign rMag : Fin 80)
    (hSM : rSign ≠ rMag) (hNT3 : rN ≠ rDR_T3) (hNT4 : rN ≠ rDR_T4)
    (hDT3 : rD ≠ rDR_T3) (hDT4 : rD ≠ rDR_T4) (hDM : rD ≠ rMag)
    (_hMT3 : rMag ≠ rDR_T3) (hMT4 : rMag ≠ rDR_T4) (_hST4 : rSign ≠ rDR_T4)
    {z : ℤ} {D B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B)
    (hN : s.regs rN = encInt z) (hD : s.regs rD = D) :
    let sm := intToSignMag (Int.tdiv z (D : ℤ))
    ∃ s' : RAMState 80,
      (progDR_ztdiv rN rD rSign rMag).ExecIn s s' 7 B M ∧
      s'.Bounded B M ∧
      s'.regs rSign = (if sm.1 then 1 else 0) ∧
      s'.regs rMag = sm.2 ∧
      (∀ r : Fin 80, r ≠ rSign → r ≠ rMag → r ≠ rDR_T3 → r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  intro sm
  have h2B : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 2 ^ 2 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega)
  have h0B : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
  have hdiv2 : encInt z / 2 = z.natAbs := by unfold encInt; split_ifs <;> omega
  have hmod2 : encInt z % 2 = if z < 0 then 1 else 0 := by unfold encInt; split_ifs <;> omega
  have hsm_mag : sm.2 = z.natAbs / D := by
    dsimp only [sm, intToSignMag]
    rw [Int.natAbs_tdiv, Int.natAbs_natCast]; rfl
  have hsm_sign : (if sm.1 then 1 else 0) = if z.natAbs / D = 0 then 0 else (if z < 0 then 1 else 0) := by
    dsimp only [sm, intToSignMag]
    have hq_abs : (Int.tdiv z (D : ℤ)).natAbs = z.natAbs / D := by
      rw [Int.natAbs_tdiv, Int.natAbs_natCast]; rfl
    by_cases hq0 : z.natAbs / D = 0
    · have ht0 : Int.tdiv z (D : ℤ) = 0 := Int.natAbs_eq_zero.mp (hq_abs.trans hq0)
      simp [hq0, ht0]
    · simp only [hq0, ↓reduceIte]
      by_cases hz : z < 0
      · have hneg : Int.tdiv z (D : ℤ) < 0 := by
          have hle : Int.tdiv z (D : ℤ) ≤ 0 := by
            cases z with
            | ofNat n => exact absurd hz (by simp)
            | negSucc n => simp [Int.tdiv]; positivity
          have hne : Int.tdiv z (D : ℤ) ≠ 0 := fun h => hq0 (hq_abs ▸ by simp [h])
          omega
        simp [hz, hneg]
      · have hnn : 0 ≤ Int.tdiv z (D : ℤ) := Int.tdiv_nonneg (not_lt.mp hz) (by positivity)
        have hnot : ¬ Int.tdiv z (D : ℤ) < 0 := not_lt.mpr hnn
        simp [hz, hnot]
  let s1 := s.setReg rDR_T3 2
  have hs1 : (RAMProg.setConst rDR_T3 2).ExecIn s s1 1 B M := execIn_setConst hs_bd h2B
  have bs1 : s1.Bounded B M := hs_bd.setReg h2B
  let s2 := s1.setReg rDR_T4 (if z < 0 then 1 else 0)
  have hs2 : (RAMProg.mod rN rDR_T3 rDR_T4).ExecIn s1 s2 1 B M := by
    simpa [s2, s1, RAMState.setReg, Function.update_of_ne hNT3, hN, hmod2] using
      execIn_mod (a := rN) (b := rDR_T3) (dst := rDR_T4) bs1
  have bs2 : s2.Bounded B M := (hs2.choose_spec.2.invariants).2.1
  let s3 := s2.setReg rMag z.natAbs
  have hs3 : (RAMProg.div rN rDR_T3 rMag).ExecIn s2 s3 1 B M := by
    have h2N : s2.regs rN = encInt z := by
      simp [s2, s1, RAMState.setReg, Function.update_of_ne hNT4, Function.update_of_ne hNT3, hN]
    have h2T3 : s2.regs rDR_T3 = 2 := by
      simp [s2, s1, RAMState.setReg, Fin.ext_iff]
    simpa [s3, h2N, h2T3, hdiv2] using execIn_div (a := rN) (b := rDR_T3) (dst := rMag) bs2
  have bs3 : s3.Bounded B M := (hs3.choose_spec.2.invariants).2.1
  let s4 := s3.setReg rMag (z.natAbs / D)
  have hs4 : (RAMProg.div rMag rD rMag).ExecIn s3 s4 1 B M := by
    have h3M : s3.regs rMag = z.natAbs := by simp [s3, RAMState.setReg]
    have h3D : s3.regs rD = D := by
      simp [s3, s2, s1, RAMState.setReg, Function.update_of_ne hDM, Function.update_of_ne hDT4,
        Function.update_of_ne hDT3, hD]
    simpa [s4, h3M, h3D] using execIn_div (a := rMag) (b := rD) (dst := rMag) bs3
  have bs4 : s4.Bounded B M := (hs4.choose_spec.2.invariants).2.1
  have h4M : s4.regs rMag = z.natAbs / D := by simp [s4, RAMState.setReg]
  have h4T4 : s4.regs rDR_T4 = if z < 0 then 1 else 0 := by
    simp [s4, s3, s2, RAMState.setReg, Function.update_of_ne hMT4.symm]
  by_cases hq0 : z.natAbs / D = 0
  · let s5 := s4.setReg rSign 0
    have hs5 : (RAMProg.setConst rSign 0).ExecIn s4 s5 1 B M := execIn_setConst bs4 h0B
    have bs5 : s5.Bounded B M := bs4.setReg h0B
    have hif := execIn_ifNz_false (thn := .copy rDR_T4 rSign) (by rw [h4M, hq0]) hs5
    exact ⟨s5, (hs1.seq (hs2.seq (hs3.seq (hs4.seq hif)))).mono (by omega) le_rfl le_rfl, bs5,
      by simp [s5, RAMState.setReg, hsm_sign, hq0],
      by simp [s5, s4, RAMState.setReg, Function.update_of_ne hSM.symm, hsm_mag],
      fun r h1 h2 h3 h4 => by
        simp [s5, s4, s3, s2, s1, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h4, Function.update_of_ne h3],
      rfl, rfl, rfl⟩
  · let s5 := s4.setReg rSign (if z < 0 then 1 else 0)
    have hs5 : (RAMProg.copy rDR_T4 rSign).ExecIn s4 s5 1 B M := by
      simpa [s5, h4T4] using execIn_copy (src := rDR_T4) (dst := rSign) bs4
    have bs5 : s5.Bounded B M := (hs5.choose_spec.2.invariants).2.1
    have hif := execIn_ifNz_true (els := .setConst rSign 0) (by rw [h4M]; exact hq0) hs5
    exact ⟨s5, (hs1.seq (hs2.seq (hs3.seq (hs4.seq hif)))).mono (by omega) le_rfl le_rfl, bs5,
      by simp [s5, RAMState.setReg, hsm_sign, hq0],
      by simp [s5, s4, RAMState.setReg, Function.update_of_ne hSM.symm, hsm_mag],
      fun r h1 h2 h3 h4 => by
        simp [s5, s4, s3, s2, s1, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h4, Function.update_of_ne h3],
      rfl, rfl, rfl⟩

/-- Wrapper: compute `dst := Nat.log2 (s.regs src)` inside `RAMProg 80`, touching only `0..27` and `dst`. -/
def progDR_log2 (src dst : Fin 80) : RAMProg 80 :=
  seqList [
    .copy src (emb28_80_dr rValA),
    mapRegs emb28_80_dr (progLog2 rValA rValB),
    .copy (emb28_80_dr rValB) dst
  ]

theorem progDR_log2_execIn (src dst : Fin 80)
    {B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) :
    ∃ s' : RAMState 80,
      (progDR_log2 src dst).ExecIn s s' (4 * s.regs src + 9) B M ∧
      s'.Bounded B M ∧
      s'.regs dst = Nat.log2 (s.regs src) ∧
      (∀ r : Fin 80, 28 ≤ r.val → r ≠ dst → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  set n := s.regs src
  let s1 := s.setReg (emb28_80_dr rValA) n
  have hs1 : (RAMProg.copy src (emb28_80_dr rValA)).ExecIn s s1 1 B M := by
    simpa [s1, n] using execIn_copy (src := src) (dst := emb28_80_dr rValA) hs_bd
  have bs1 : s1.Bounded B M := (hs1.choose_spec.2.invariants).2.1
  obtain ⟨m2, hm2, bm2, hm2_dst, _, hm2_m, hm2_i, hm2_o⟩ :=
    progLog2_execIn (n := n) rValA rValB (by decide) (by decide) (projCast_bounded le_28_80_dr bs1) hB
      (by simp [projCast, s1, RAMState.setReg])
  obtain ⟨s2, hs2, bs2, hs2_lo, hs2_hi, hs2_m, hs2_i, hs2_o⟩ :=
    mapRegs_execIn_cast_ex le_28_80_dr bs1 bm2 hm2
  let s3 := s2.setReg dst (Nat.log2 n)
  have hs3 : (RAMProg.copy (emb28_80_dr rValB) dst).ExecIn s2 s3 1 B M := by
    simpa [s3, hs2_lo rValB, hm2_dst] using execIn_copy (src := emb28_80_dr rValB) (dst := dst) bs2
  have bs3 : s3.Bounded B M := (hs3.choose_spec.2.invariants).2.1
  exact ⟨s3, (hs1.seq (hs2.seq hs3)).mono (by omega) le_rfl le_rfl, bs3,
    by simp [s3, RAMState.setReg],
    fun r hr hne => by
      simp only [s3, RAMState.setReg, Function.update_of_ne hne]
      rw [hs2_hi r hr]
      have hneA : r ≠ emb28_80_dr rValA := fun h => by have := congrArg Fin.val h; simp at this; omega
      simp [s1, RAMState.setReg, Function.update_of_ne hneA],
    by change s2.mem = s.mem; rw [hs2_m, hm2_m]; rfl,
    by change s2.inp = s.inp; rw [hs2_i, hm2_i]; rfl,
    by change s2.out = s.out; rw [hs2_o, hm2_o]; rfl⟩

/-- Wrapper: compute `dst := 2 ^ (s.regs src)` inside `RAMProg 80`, touching only `0..27` and `dst`. -/
def progDR_pow2 (src dst : Fin 80) : RAMProg 80 :=
  seqList [
    .copy src (emb28_80_dr rValA),
    progPow2 (emb28_80_dr rValA) (emb28_80_dr rValB) (emb28_80_dr rZ0) (emb28_80_dr rZ1) (emb28_80_dr rZ2),
    .copy (emb28_80_dr rValB) dst
  ]

theorem progDR_pow2_execIn (src dst : Fin 80)
    {B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (h2eB : 2 ^ (s.regs src) < 2 ^ B) :
    ∃ s' : RAMState 80,
      (progDR_pow2 src dst).ExecIn s s' (5 * s.regs src + 7) B M ∧
      s'.Bounded B M ∧
      s'.regs dst = 2 ^ (s.regs src) ∧
      (∀ r : Fin 80, 28 ≤ r.val → r ≠ dst → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  set e := s.regs src
  let s1 := s.setReg (emb28_80_dr rValA) e
  have hs1 : (RAMProg.copy src (emb28_80_dr rValA)).ExecIn s s1 1 B M := by
    simpa [s1, e] using execIn_copy (src := src) (dst := emb28_80_dr rValA) hs_bd
  have bs1 : s1.Bounded B M := (hs1.choose_spec.2.invariants).2.1
  have heB : (bitsOfNat e).length ≤ B := hs_bd.1 src
  obtain ⟨s2, hs2, bs2, hs2_dst, hs2_oth, hs2_m, hs2_i, hs2_o⟩ :=
    progPow2_execIn (rExp := emb28_80_dr rValA) (rDst := emb28_80_dr rValB)
      (rIdx := emb28_80_dr rZ0) (rCond := emb28_80_dr rZ1) (rTwo := emb28_80_dr rZ2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      bs1 hB (by simp [s1, RAMState.setReg]) heB h2eB
  let s3 := s2.setReg dst (2 ^ e)
  have hs3 : (RAMProg.copy (emb28_80_dr rValB) dst).ExecIn s2 s3 1 B M := by
    simpa [s3, hs2_dst] using execIn_copy (src := emb28_80_dr rValB) (dst := dst) bs2
  have bs3 : s3.Bounded B M := (hs3.choose_spec.2.invariants).2.1
  exact ⟨s3, (hs1.seq (hs2.seq hs3)).mono (by omega) le_rfl le_rfl, bs3,
    by simp [s3, RAMState.setReg],
    fun r hr hne => by
      simp only [s3, RAMState.setReg, Function.update_of_ne hne]
      have hne_lt : ∀ x : Fin 28, r ≠ emb28_80_dr x := fun x h => by
        have := congrArg Fin.val h; simp at this; omega
      rw [hs2_oth r (hne_lt rValB) (hne_lt rZ0) (hne_lt rZ1) (hne_lt rZ2)]
      simp [s1, RAMState.setReg, Function.update_of_ne (hne_lt rValA)],
    hs2_m, hs2_i, hs2_o⟩

/-- Wrapper for `progZAdd` inside `RAMProg 80`, touching only `0..27` and `dst`. -/
def progDR_zAdd (a b dst : Fin 80) : RAMProg 80 :=
  seqList [
    .copy a (emb28_80_dr rValA),
    .copy b (emb28_80_dr rValB),
    mapRegs emb28_80_dr (progZAdd rValA rValB rAcc),
    .copy (emb28_80_dr rAcc) dst
  ]

theorem progDR_zAdd_execIn (a b dst : Fin 80) (hb : 28 ≤ b.val)
    {x y : ℤ} {B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B)
    (hA : s.regs a = encInt x) (hB' : s.regs b = encInt y)
    (hsumB : 2 * (x.natAbs + y.natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 80,
      (progDR_zAdd a b dst).ExecIn s s' 21 B M ∧
      s'.Bounded B M ∧
      s'.regs dst = encInt (x + y) ∧
      (∀ r : Fin 80, 28 ≤ r.val → r ≠ dst → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  let s1 := s.setReg (emb28_80_dr rValA) (encInt x)
  have hs1 : (RAMProg.copy a (emb28_80_dr rValA)).ExecIn s s1 1 B M := by
    simpa [s1, hA] using execIn_copy (src := a) (dst := emb28_80_dr rValA) hs_bd
  have bs1 : s1.Bounded B M := (hs1.choose_spec.2.invariants).2.1
  have hb_neA : b ≠ emb28_80_dr rValA := fun h => by
    have h1 := congrArg Fin.val h; have h2 : (emb28_80_dr rValA).val < 28 := rValA.isLt; omega
  let s2 := s1.setReg (emb28_80_dr rValB) (encInt y)
  have hs2 : (RAMProg.copy b (emb28_80_dr rValB)).ExecIn s1 s2 1 B M := by
    simpa [s2, s1, RAMState.setReg, Function.update_of_ne hb_neA, hB'] using
      execIn_copy (src := b) (dst := emb28_80_dr rValB) bs1
  have bs2 : s2.Bounded B M := (hs2.choose_spec.2.invariants).2.1
  obtain ⟨m3, hm3, bm3, hm3_acc, _, hm3_m, hm3_i, hm3_o⟩ :=
    progZAdd_execIn rValA rValB rAcc (by decide) (by decide) (by decide)
      (projCast_bounded le_28_80_dr bs2) hB
      (by simp [projCast, s2, s1, RAMState.setReg, Fin.ext_iff])
      (by simp [projCast, s2, RAMState.setReg]) hsumB
  obtain ⟨s3, hs3, bs3, hs3_lo, hs3_hi, hs3_m, hs3_i, hs3_o⟩ :=
    mapRegs_execIn_cast_ex le_28_80_dr bs2 bm3 hm3
  let s4 := s3.setReg dst (encInt (x + y))
  have hs4 : (RAMProg.copy (emb28_80_dr rAcc) dst).ExecIn s3 s4 1 B M := by
    simpa [s4, hs3_lo rAcc, hm3_acc] using execIn_copy (src := emb28_80_dr rAcc) (dst := dst) bs3
  have bs4 : s4.Bounded B M := (hs4.choose_spec.2.invariants).2.1
  exact ⟨s4, (hs1.seq (hs2.seq (hs3.seq hs4))).mono (by omega) le_rfl le_rfl, bs4,
    by simp [s4, RAMState.setReg],
    fun r hr hne => by
      simp only [s4, RAMState.setReg, Function.update_of_ne hne]
      rw [hs3_hi r hr]
      have hne_lt : ∀ u : Fin 28, r ≠ emb28_80_dr u := fun u h => by
        have := congrArg Fin.val h; simp at this; omega
      simp [s2, s1, RAMState.setReg, Function.update_of_ne (hne_lt rValB), Function.update_of_ne (hne_lt rValA)],
    by change s3.mem = s.mem; rw [hs3_m, hm3_m]; rfl,
    by change s3.inp = s.inp; rw [hs3_i, hm3_i]; rfl,
    by change s3.out = s.out; rw [hs3_o, hm3_o]; rfl⟩

/-- Wrapper for `progZSub` inside `RAMProg 80`, touching only `0..27` and `dst`. -/
def progDR_zSub (a b dst : Fin 80) : RAMProg 80 :=
  seqList [
    .copy a (emb28_80_dr rValA),
    .copy b (emb28_80_dr rValB),
    mapRegs emb28_80_dr (progZSub rValA rValB rAcc),
    .copy (emb28_80_dr rAcc) dst
  ]

theorem progDR_zSub_execIn (a b dst : Fin 80) (hb : 28 ≤ b.val)
    {x y : ℤ} {B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B)
    (hA : s.regs a = encInt x) (hB' : s.regs b = encInt y)
    (hsumB : 2 * (x.natAbs + y.natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 80,
      (progDR_zSub a b dst).ExecIn s s' 26 B M ∧
      s'.Bounded B M ∧
      s'.regs dst = encInt (x - y) ∧
      (∀ r : Fin 80, 28 ≤ r.val → r ≠ dst → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  let s1 := s.setReg (emb28_80_dr rValA) (encInt x)
  have hs1 : (RAMProg.copy a (emb28_80_dr rValA)).ExecIn s s1 1 B M := by
    simpa [s1, hA] using execIn_copy (src := a) (dst := emb28_80_dr rValA) hs_bd
  have bs1 : s1.Bounded B M := (hs1.choose_spec.2.invariants).2.1
  have hb_neA : b ≠ emb28_80_dr rValA := fun h => by
    have h1 := congrArg Fin.val h; have h2 : (emb28_80_dr rValA).val < 28 := rValA.isLt; omega
  let s2 := s1.setReg (emb28_80_dr rValB) (encInt y)
  have hs2 : (RAMProg.copy b (emb28_80_dr rValB)).ExecIn s1 s2 1 B M := by
    simpa [s2, s1, RAMState.setReg, Function.update_of_ne hb_neA, hB'] using
      execIn_copy (src := b) (dst := emb28_80_dr rValB) bs1
  have bs2 : s2.Bounded B M := (hs2.choose_spec.2.invariants).2.1
  obtain ⟨m3, hm3, bm3, hm3_acc, _, hm3_m, hm3_i, hm3_o⟩ :=
    progZSub_execIn rValA rValB rAcc (by decide) (by decide) (by decide)
      (projCast_bounded le_28_80_dr bs2) hB
      (by simp [projCast, s2, s1, RAMState.setReg, Fin.ext_iff])
      (by simp [projCast, s2, RAMState.setReg]) hsumB
  obtain ⟨s3, hs3, bs3, hs3_lo, hs3_hi, hs3_m, hs3_i, hs3_o⟩ :=
    mapRegs_execIn_cast_ex le_28_80_dr bs2 bm3 hm3
  let s4 := s3.setReg dst (encInt (x - y))
  have hs4 : (RAMProg.copy (emb28_80_dr rAcc) dst).ExecIn s3 s4 1 B M := by
    simpa [s4, hs3_lo rAcc, hm3_acc] using execIn_copy (src := emb28_80_dr rAcc) (dst := dst) bs3
  have bs4 : s4.Bounded B M := (hs4.choose_spec.2.invariants).2.1
  exact ⟨s4, (hs1.seq (hs2.seq (hs3.seq hs4))).mono (by omega) le_rfl le_rfl, bs4,
    by simp [s4, RAMState.setReg],
    fun r hr hne => by
      simp only [s4, RAMState.setReg, Function.update_of_ne hne]
      rw [hs3_hi r hr]
      have hne_lt : ∀ u : Fin 28, r ≠ emb28_80_dr u := fun u h => by
        have := congrArg Fin.val h; simp at this; omega
      simp [s2, s1, RAMState.setReg, Function.update_of_ne (hne_lt rValB), Function.update_of_ne (hne_lt rValA)],
    by change s3.mem = s.mem; rw [hs3_m, hm3_m]; rfl,
    by change s3.inp = s.inp; rw [hs3_i, hm3_i]; rfl,
    by change s3.out = s.out; rw [hs3_o, hm3_o]; rfl⟩

/-- Wrapper for `progZMul` inside `RAMProg 80`, touching only `0..27` and `dst`. -/
def progDR_zMul (a b dst : Fin 80) : RAMProg 80 :=
  seqList [
    .copy a (emb28_80_dr rValA),
    .copy b (emb28_80_dr rValB),
    mapRegs emb28_80_dr (progZMul rValA rValB rAcc),
    .copy (emb28_80_dr rAcc) dst
  ]

theorem progDR_zMul_execIn (a b dst : Fin 80) (hb : 28 ≤ b.val)
    {x y : ℤ} {B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B)
    (hA : s.regs a = encInt x) (hB' : s.regs b = encInt y)
    (hprodB : 2 * (x.natAbs * y.natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 80,
      (progDR_zMul a b dst).ExecIn s s' 25 B M ∧
      s'.Bounded B M ∧
      s'.regs dst = encInt (x * y) ∧
      (∀ r : Fin 80, 28 ≤ r.val → r ≠ dst → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  let s1 := s.setReg (emb28_80_dr rValA) (encInt x)
  have hs1 : (RAMProg.copy a (emb28_80_dr rValA)).ExecIn s s1 1 B M := by
    simpa [s1, hA] using execIn_copy (src := a) (dst := emb28_80_dr rValA) hs_bd
  have bs1 : s1.Bounded B M := (hs1.choose_spec.2.invariants).2.1
  have hb_neA : b ≠ emb28_80_dr rValA := fun h => by
    have h1 := congrArg Fin.val h; have h2 : (emb28_80_dr rValA).val < 28 := rValA.isLt; omega
  let s2 := s1.setReg (emb28_80_dr rValB) (encInt y)
  have hs2 : (RAMProg.copy b (emb28_80_dr rValB)).ExecIn s1 s2 1 B M := by
    simpa [s2, s1, RAMState.setReg, Function.update_of_ne hb_neA, hB'] using
      execIn_copy (src := b) (dst := emb28_80_dr rValB) bs1
  have bs2 : s2.Bounded B M := (hs2.choose_spec.2.invariants).2.1
  obtain ⟨m3, hm3, bm3, hm3_acc, _, hm3_m, hm3_i, hm3_o⟩ :=
    progZMul_execIn rValA rValB rAcc (by decide) (by decide) (by decide)
      (projCast_bounded le_28_80_dr bs2) hB
      (by simp [projCast, s2, s1, RAMState.setReg, Fin.ext_iff])
      (by simp [projCast, s2, RAMState.setReg]) hprodB
  obtain ⟨s3, hs3, bs3, hs3_lo, hs3_hi, hs3_m, hs3_i, hs3_o⟩ :=
    mapRegs_execIn_cast_ex le_28_80_dr bs2 bm3 hm3
  let s4 := s3.setReg dst (encInt (x * y))
  have hs4 : (RAMProg.copy (emb28_80_dr rAcc) dst).ExecIn s3 s4 1 B M := by
    simpa [s4, hs3_lo rAcc, hm3_acc] using execIn_copy (src := emb28_80_dr rAcc) (dst := dst) bs3
  have bs4 : s4.Bounded B M := (hs4.choose_spec.2.invariants).2.1
  exact ⟨s4, (hs1.seq (hs2.seq (hs3.seq hs4))).mono (by omega) le_rfl le_rfl, bs4,
    by simp [s4, RAMState.setReg],
    fun r hr hne => by
      simp only [s4, RAMState.setReg, Function.update_of_ne hne]
      rw [hs3_hi r hr]
      have hne_lt : ∀ u : Fin 28, r ≠ emb28_80_dr u := fun u h => by
        have := congrArg Fin.val h; simp at this; omega
      simp [s2, s1, RAMState.setReg, Function.update_of_ne (hne_lt rValB), Function.update_of_ne (hne_lt rValA)],
    by change s3.mem = s.mem; rw [hs3_m, hm3_m]; rfl,
    by change s3.inp = s.inp; rw [hs3_i, hm3_i]; rfl,
    by change s3.out = s.out; rw [hs3_o, hm3_o]; rfl⟩

/-! ## Section 3: Guard Helpers, Header/Points Validator & Schedule Computer -/

/-- Guard: `rDR_Ok := if s.regs a < s.regs b then rDR_Ok else 0` (2 steps, memory untouched). -/
def progDR_andLt (a b : Fin 80) : RAMProg 80 :=
  seqList [.lt a b rDR_T4, .mul rDR_Ok rDR_T4 rDR_Ok]

theorem progDR_andLt_execIn (a b : Fin 80) {B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (hok01 : s.regs rDR_Ok ≤ 1) :
    ∃ s' : RAMState 80,
      (progDR_andLt a b).ExecIn s s' 2 B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Ok = (if s.regs a < s.regs b then s.regs rDR_Ok else 0) ∧
      (∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  set va := s.regs a; set vb := s.regs b; set ok := s.regs rDR_Ok
  let c := if va < vb then 1 else 0
  let s1 := s.setReg rDR_T4 c
  have hs1 : (RAMProg.lt a b rDR_T4).ExecIn s s1 1 B M := by
    simpa [s1, c, va, vb] using execIn_lt (a := a) (b := b) (dst := rDR_T4) hs_bd (by omega)
  have bs1 : s1.Bounded B M := (hs1.choose_spec.2.invariants).2.1
  have hmul_eq : ok * c = if va < vb then ok else 0 := by dsimp only [c]; split_ifs <;> omega
  have h1B : (bitsOfNat (if va < vb then ok else 0)).length ≤ B := bitsLen_of_lt (by
    have : 2 ^ 2 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; split_ifs <;> omega)
  let s2 := s1.setReg rDR_Ok (if va < vb then ok else 0)
  have hs2 : (RAMProg.mul rDR_Ok rDR_T4 rDR_Ok).ExecIn s1 s2 1 B M := by
    have h1Ok : s1.regs rDR_Ok = ok := by simp [s1, RAMState.setReg, Fin.ext_iff, ok]
    have h1T4 : s1.regs rDR_T4 = c := by simp [s1, RAMState.setReg]
    simpa [s2, h1Ok, h1T4, hmul_eq] using
      execIn_mul (a := rDR_Ok) (b := rDR_T4) (dst := rDR_Ok) bs1 (by rw [h1Ok, h1T4, hmul_eq]; exact h1B)
  have bs2 : s2.Bounded B M := bs1.setReg h1B
  exact ⟨s2, (hs1.seq hs2).mono (by omega) le_rfl le_rfl, bs2, by simp [s2, RAMState.setReg],
    fun r h1 h2 => by simp [s2, s1, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h2],
    rfl, rfl, rfl⟩

/-- Guard: `rDR_Ok := if s.regs a ≤ s.regs b then rDR_Ok else 0` (3 steps, memory untouched). -/
def progDR_andLe (a b : Fin 80) : RAMProg 80 :=
  seqList [.lt b a rDR_T4, .ifNz rDR_T4 (.setConst rDR_Ok 0) .skip]

theorem progDR_andLe_execIn (a b : Fin 80) {B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 1 ≤ B) :
    ∃ s' : RAMState 80,
      (progDR_andLe a b).ExecIn s s' 3 B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Ok = (if s.regs a ≤ s.regs b then s.regs rDR_Ok else 0) ∧
      (∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  set va := s.regs a; set vb := s.regs b; set ok := s.regs rDR_Ok
  let c := if vb < va then 1 else 0
  let s1 := s.setReg rDR_T4 c
  have hs1 : (RAMProg.lt b a rDR_T4).ExecIn s s1 1 B M := by
    simpa [s1, c, va, vb] using execIn_lt (a := b) (b := a) (dst := rDR_T4) hs_bd hB
  have bs1 : s1.Bounded B M := (hs1.choose_spec.2.invariants).2.1
  by_cases hle : va ≤ vb
  · have hnot : ¬ vb < va := by omega
    have hif := execIn_ifNz_false (cond := rDR_T4) (thn := .setConst rDR_Ok 0)
      (by simp [s1, c, hnot]) (execIn_skip bs1)
    exact ⟨s1, (hs1.seq hif).mono (by omega) le_rfl le_rfl, bs1,
      by simp [s1, RAMState.setReg, Fin.ext_iff, ok, hle],
      fun r _ h2 => by simp [s1, RAMState.setReg, Function.update_of_ne h2], rfl, rfl, rfl⟩
  · have hlt : vb < va := by omega
    have h0B : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
    let s2 := s1.setReg rDR_Ok 0
    have hs2 : (RAMProg.setConst rDR_Ok 0).ExecIn s1 s2 1 B M := execIn_setConst bs1 h0B
    have bs2 : s2.Bounded B M := bs1.setReg h0B
    have hif := execIn_ifNz_true (cond := rDR_T4) (els := .skip) (by simp [s1, c, hlt]) hs2
    exact ⟨s2, (hs1.seq hif).mono (by omega) le_rfl le_rfl, bs2,
      by simp [s2, RAMState.setReg, hle],
      fun r h1 h2 => by simp [s2, s1, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h2],
      rfl, rfl, rfl⟩

/-- Guard: `rDR_Ok := if s.regs a = s.regs b then rDR_Ok else 0` (6 steps, memory untouched). -/
def progDR_andEq (a b : Fin 80) : RAMProg 80 :=
  seqList [progDR_andLe a b, progDR_andLe b a]

theorem progDR_andEq_execIn (a b : Fin 80) (ha : a ≠ rDR_Ok) (ha4 : a ≠ rDR_T4)
    (hb : b ≠ rDR_Ok) (hb4 : b ≠ rDR_T4) {B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 1 ≤ B) :
    ∃ s' : RAMState 80,
      (progDR_andEq a b).ExecIn s s' 6 B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Ok = (if s.regs a = s.regs b then s.regs rDR_Ok else 0) ∧
      (∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  obtain ⟨s1, hs1, bs1, h1Ok, h1Oth, h1m, h1i, h1o⟩ := progDR_andLe_execIn a b hs_bd hB
  obtain ⟨s2, hs2, bs2, h2Ok, h2Oth, h2m, h2i, h2o⟩ := progDR_andLe_execIn b a bs1 hB
  exact ⟨s2, (hs1.seq hs2).mono (by omega) le_rfl le_rfl, bs2,
    by rw [h2Ok, h1Oth b hb hb4, h1Oth a ha ha4, h1Ok]; by_cases heq : s.regs a = s.regs b <;> split_ifs <;> omega,
    fun r h1 h2 => by rw [h2Oth r h1 h2, h1Oth r h1 h2],
    h2m.trans h1m, h2i.trans h1i, h2o.trans h1o⟩

/-- Guard: `rDR_Ok := if s.regs a ≠ s.regs b then rDR_Ok else 0` (4 steps, memory untouched). -/
def progDR_andNe (a b : Fin 80) : RAMProg 80 :=
  seqList [.lt a b rDR_T3, .lt b a rDR_T4, .add rDR_T3 rDR_T4 rDR_T4, .mul rDR_Ok rDR_T4 rDR_Ok]

theorem progDR_andNe_execIn (a b : Fin 80) (ha3 : a ≠ rDR_T3) (hb3 : b ≠ rDR_T3)
    {B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (hok01 : s.regs rDR_Ok ≤ 1) :
    ∃ s' : RAMState 80,
      (progDR_andNe a b).ExecIn s s' 4 B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Ok = (if s.regs a ≠ s.regs b then s.regs rDR_Ok else 0) ∧
      (∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_T3 → r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  set va := s.regs a; set vb := s.regs b; set ok := s.regs rDR_Ok
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by
    have : 2 ^ 2 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega)
  have h0B : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
  let c1 := if va < vb then 1 else 0
  let c2 := if vb < va then 1 else 0
  let s1 := s.setReg rDR_T3 c1
  have hs1 : (RAMProg.lt a b rDR_T3).ExecIn s s1 1 B M := by
    simpa [s1, c1, va, vb] using execIn_lt (a := a) (b := b) (dst := rDR_T3) hs_bd (by omega)
  have bs1 : s1.Bounded B M := (hs1.choose_spec.2.invariants).2.1
  let s2 := s1.setReg rDR_T4 c2
  have hs2 : (RAMProg.lt b a rDR_T4).ExecIn s1 s2 1 B M := by
    have h1A : s1.regs a = va := by simp [s1, RAMState.setReg, Function.update_of_ne ha3, va]
    have h1B' : s1.regs b = vb := by simp [s1, RAMState.setReg, Function.update_of_ne hb3, vb]
    simpa [s2, c2, h1A, h1B'] using execIn_lt (a := b) (b := a) (dst := rDR_T4) bs1 (by omega)
  have bs2 : s2.Bounded B M := (hs2.choose_spec.2.invariants).2.1
  have hne_eq : c1 + c2 = if va ≠ vb then 1 else 0 := by dsimp only [c1, c2]; split_ifs <;> omega
  have hsumB : (bitsOfNat (if va ≠ vb then 1 else 0)).length ≤ B := by split_ifs <;> assumption
  let s3 := s2.setReg rDR_T4 (if va ≠ vb then 1 else 0)
  have hs3 : (RAMProg.add rDR_T3 rDR_T4 rDR_T4).ExecIn s2 s3 1 B M := by
    have h23 : s2.regs rDR_T3 = c1 := by simp [s2, s1, RAMState.setReg, Fin.ext_iff]
    have h24 : s2.regs rDR_T4 = c2 := by simp [s2, RAMState.setReg]
    simpa [s3, h23, h24, hne_eq] using
      execIn_add (a := rDR_T3) (b := rDR_T4) (dst := rDR_T4) bs2 (by rw [h23, h24, hne_eq]; exact hsumB)
  have bs3 : s3.Bounded B M := bs2.setReg hsumB
  have hmul_eq : ok * (if va ≠ vb then 1 else 0) = if va ≠ vb then ok else 0 := by split_ifs <;> omega
  have hmulB : (bitsOfNat (if va ≠ vb then ok else 0)).length ≤ B := by
    split_ifs
    · exact le_trans (bitsOfNat_length_mono hok01) h1B
    · exact h0B
  let s4 := s3.setReg rDR_Ok (if va ≠ vb then ok else 0)
  have hs4 : (RAMProg.mul rDR_Ok rDR_T4 rDR_Ok).ExecIn s3 s4 1 B M := by
    have h3Ok : s3.regs rDR_Ok = ok := by simp [s3, s2, s1, RAMState.setReg, Fin.ext_iff, ok]
    have h34 : s3.regs rDR_T4 = if va ≠ vb then 1 else 0 := by simp [s3, RAMState.setReg]
    simpa [s4, h3Ok, h34, hmul_eq] using
      execIn_mul (a := rDR_Ok) (b := rDR_T4) (dst := rDR_Ok) bs3 (by rw [h3Ok, h34, hmul_eq]; exact hmulB)
  have bs4 : s4.Bounded B M := bs3.setReg hmulB
  exact ⟨s4, (hs1.seq (hs2.seq (hs3.seq hs4))).mono (by omega) le_rfl le_rfl, bs4,
    by simp [s4, RAMState.setReg],
    fun r h1 h2 h3 => by
      simp [s4, s3, s2, s1, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h3,
        Function.update_of_ne h2],
    rfl, rfl, rfl⟩

/-- Parameter-block header invariant (`mem[bp + 0 .. bp + 12]`) populated by `progDR_validateHeaderAndPts`. -/
def DRHeaderAt (mem : List ℕ) (bp bJobs len bIn nS q t h aZ bZ N numPts numJobs jobsLen : ℕ) : Prop :=
  memRead mem (bp + pBJobs) = bJobs ∧
  memRead mem (bp + pLen) = len ∧
  memRead mem (bp + pBIn) = bIn ∧
  memRead mem (bp + pNS) = nS ∧
  memRead mem (bp + pQ) = q ∧
  memRead mem (bp + pT) = t ∧
  memRead mem (bp + pH) = h ∧
  memRead mem (bp + pAZ) = aZ ∧
  memRead mem (bp + pBZ) = bZ ∧
  memRead mem (bp + pN) = N ∧
  memRead mem (bp + pNumPts) = numPts ∧
  memRead mem (bp + pNumJobs) = numJobs ∧
  memRead mem (bp + pJobsLen) = jobsLen

/-- Complete schedule + memory-layout invariant (`mem[bp + 13 .. bp + 40]`) populated by `progDR_computeSchedule`. -/
def DRSchedAt (k_cut c_B c_B0 c_den c_den0 g_inv : ℕ) (mem : List ℕ)
    (bp t h aZ bZ N numPts : ℕ) : Prop :=
  let L := 8 * t + 2
  let maxDiam := dwMaxDiamonds L h k_cut
  let maxQ := dwMaxQubits L h k_cut
  let maxWt := dwMaxBondsWt L h k_cut
  let B_acc := dwParamBAcc c_B c_B0 N aZ bZ
  let B_denom := dwParamBDenom c_den c_den0 N
  let sc := dwSchedule L h k_cut B_acc g_inv
  let S_b := 4 * sc.k_gap_b + sc.S₂_b
  let S_p := 4 * sc.k_gap_p + sc.S₂_p
  let outBase := bp + 48
  let baseBonds := outBase + 6 + 2 * numPts
  let maxD2 := 2 ^ maxQ * 2 ^ maxQ
  let baseH := baseBonds + 3 * maxWt
  let baseW := baseH + maxD2
  let baseOut := baseW + maxD2
  let baseT1 := baseOut + maxD2
  let baseT2 := baseT1 + maxD2
  memRead mem (bp + pL) = L ∧
  memRead mem (bp + pMaxDiam) = maxDiam ∧
  memRead mem (bp + pMaxQ) = maxQ ∧
  memRead mem (bp + pMaxWt) = maxWt ∧
  memRead mem (bp + pBAcc) = B_acc ∧
  memRead mem (bp + pBDenom) = B_denom ∧
  memRead mem (bp + pDenom) = 2 ^ B_denom ∧
  memRead mem (bp + pScL) = sc.L_prec ∧
  memRead mem (bp + pScP) = sc.p ∧
  memRead mem (bp + pScSb) = S_b ∧
  memRead mem (bp + pScSp) = S_p ∧
  memRead mem (bp + pScT) = sc.T ∧
  memRead mem (bp + pScM) = sc.M_nat ∧
  memRead mem (bp + pScDelta) = sc.δ_int ∧
  memRead mem (bp + pScTauOff) = encInt sc.τ_off_int ∧
  memRead mem (bp + pPowL) = 2 ^ sc.L_prec ∧
  memRead mem (bp + pPowP) = 2 ^ sc.p ∧
  memRead mem (bp + pCNeg99) = encInt ((-99 : ℤ) * (2 : ℤ) ^ sc.L_prec) ∧
  memRead mem (bp + pCPos1) = encInt ((1 : ℤ) * (2 : ℤ) ^ sc.L_prec) ∧
  memRead mem (bp + pPowK) = 2 ^ k_cut ∧
  memRead mem (bp + pPow2LK1) = 2 ^ (2 * sc.L_prec + k_cut + 1) ∧
  memRead mem (bp + pOutBase) = outBase ∧
  memRead mem (bp + pBaseBonds) = baseBonds ∧
  memRead mem (bp + pBaseH) = baseH ∧
  memRead mem (bp + pBaseW) = baseW ∧
  memRead mem (bp + pBaseOut) = baseOut ∧
  memRead mem (bp + pBaseT1) = baseT1 ∧
  memRead mem (bp + pBaseT2) = baseT2

/-- Total scratch memory footprint required by Stage 2B for input length `len`, `numPts`, `maxQ`, `maxWt`. -/
def drTotalMem (len numPts maxQ maxWt : ℕ) : ℕ :=
  len + 48 + 6 + 2 * numPts + 3 * maxWt + 5 * (2 ^ maxQ * 2 ^ maxQ)

/-- Stage 2B Step 1: Validate input header (`11 ≤ len`, all bounds, `N = nS * tileSize q`,
    `t ≤ dwGuardT c_t_g c_t0_g bIn`) and all `2 * numPts` point words `≤ 2 * bIn + 1`, storing
    `(bJobs, len, bIn, nS, q, t, h, aZ, bZ, N, numPts, numJobs, jobsLen)` into `par[0..12]`
    and setting `rDR_Ok := 1` iff valid.
    Entry: `emb32_80_dr (uReg 0) = bJobs`, `emb32_80_dr (uReg 1) = len`, `rDR_Par = len`. -/
private lemma tileSize_ge_self (q : ℕ) (hq : 1 ≤ q) : q ≤ tileSize q := by
  unfold tileSize; omega

private lemma tileSize_pos (q : ℕ) (hq : 1 ≤ q) : 1 ≤ tileSize q :=
  le_trans hq (tileSize_ge_self q hq)

private lemma tileSize_eq_nat (q : ℕ) : tileSize q = 12 * q - 11 := rfl

private lemma ite_and_ok {P Q : Prop} [Decidable P] [Decidable Q] (ok : ℕ) :
    (if Q then (if P then ok else 0) else 0) = if P ∧ Q then ok else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma ite_eq_ite_of_iff {α : Type*} {P Q : Prop} [Decidable P] [Decidable Q]
    (a b : α) (h : P ↔ Q) : (if P then a else b) = (if Q then a else b) := by
  by_cases hP : P
  · have hQ : Q := h.mp hP
    simp only [hP, hQ, ↓reduceIte]
  · have hQ : ¬ Q := mt h.mpr hP
    simp only [hP, hQ, ↓reduceIte]

/-- Subprogram 1A: Basic header inequalities (using `DRHeaderAt`, keeping memory untouched). -/
def progDR_hdrBasic (g_inv : ℕ) : RAMProg 80 :=
  seqList [
    seqList [
      .setConst rDR_T1 1,
      .setConst rDR_T2 g_inv,
      progDR_andLe rDR_T1 rDR_T2,
      seqList [progDR_loadPar pBIn rDR_T1, progDR_loadPar pBJobs rDR_T2, progDR_andLe rDR_T1 rDR_T2],
      .setConst rDR_T1 1,
      progDR_loadPar pNS rDR_T2,
      progDR_andLe rDR_T1 rDR_T2,
      progDR_loadPar pQ rDR_T2,
      progDR_andLe rDR_T1 rDR_T2,
      .setConst rDR_T1 12,
      progDR_loadPar pT rDR_T2,
      progDR_andLe rDR_T1 rDR_T2,
      .setConst rDR_T1 3,
      progDR_loadPar pH rDR_T3,
      .mul rDR_T1 rDR_T3 rDR_T1,
      progDR_andLe rDR_T1 rDR_T2
    ],
    seqList [
      progDR_loadPar pBIn rDR_T2,
      seqList [progDR_loadPar pN rDR_T1, progDR_andLe rDR_T1 rDR_T2],
      seqList [progDR_loadPar pNS rDR_T1, progDR_andLe rDR_T1 rDR_T2],
      seqList [progDR_loadPar pQ rDR_T1, progDR_andLe rDR_T1 rDR_T2],
      seqList [progDR_loadPar pNumPts rDR_T1, progDR_andLe rDR_T1 rDR_T2],
      seqList [progDR_loadPar pAZ rDR_T1, progDR_andLe rDR_T1 rDR_T2],
      seqList [progDR_loadPar pBZ rDR_T1, progDR_andLe rDR_T1 rDR_T2]
    ],
    seqList [
      progDR_loadPar pNumPts rDR_T1,
      .setConst rDR_T2 2,
      .mul rDR_T2 rDR_T1 rDR_T1,
      progDR_loadPar pJobsLen rDR_T2,
      .add rDR_T1 rDR_T2 rDR_T1,
      .setConst rDR_T2 11,
      .add rDR_T1 rDR_T2 rDR_T1,
      progDR_loadPar pLen rDR_T2,
      progDR_andEq rDR_T2 rDR_T1
    ]
  ]

private theorem progDR_hdrBasic_execIn (g_inv : ℕ)
    {bp bJobs len bIn nS q t h aZ bZ N numPts numJobs jobsLen B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B)
    (hPar : s.regs rDR_Par = bp) (hOk : s.regs rDR_Ok = 1)
    (hHdr : DRHeaderAt s.mem bp bJobs len bIn nS q t h aZ bZ N numPts numJobs jobsLen)
    (hbpB : bp + 48 < 2 ^ B) (hgB : g_inv < 2 ^ B)
    (h3hB : 3 * h < 2 ^ B) (hsumB : 11 + jobsLen + 2 * numPts < 2 ^ B) :
    let okBasic : Prop :=
      1 ≤ g_inv ∧ bIn ≤ bJobs ∧ 1 ≤ nS ∧ 1 ≤ q ∧ 12 ≤ t ∧ 3 * h ≤ t ∧
      N ≤ bIn ∧ nS ≤ bIn ∧ q ≤ bIn ∧ numPts ≤ bIn ∧ aZ ≤ bIn ∧ bZ ≤ bIn ∧
      len = 11 + jobsLen + 2 * numPts
    ∃ s' : RAMState 80,
      (progDR_hdrBasic g_inv).ExecIn s s' 120 B M ∧
      s'.Bounded B M ∧ s'.mem = s.mem ∧ s'.regs rDR_Par = bp ∧
      s'.regs rDR_Ok = (if okBasic then 1 else 0) ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  classical
  intro okBasic
  have hpowB : 64 < 2 ^ B := by
    have : 2 ^ 16 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
  have h2B : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by omega)
  have h3B : (bitsOfNat 3).length ≤ B := bitsLen_of_lt (by omega)
  have h11B : (bitsOfNat 11).length ≤ B := bitsLen_of_lt (by omega)
  have h12B : (bitsOfNat 12).length ≤ B := bitsLen_of_lt (by omega)
  have hbp : ∀ off ≤ 48, bp + off < 2 ^ B := fun off hoff => by omega
  have hpar_le : ∀ (u : RAMState 80) (o1 o2 v1 v2 ok0 : ℕ),
      u.Bounded B M → u.mem = s.mem → u.regs rDR_Par = bp → u.regs rDR_Ok = ok0 →
      o1 ≤ 12 → o2 ≤ 12 → memRead s.mem (bp + o1) = v1 → memRead s.mem (bp + o2) = v2 →
      ∃ u' : RAMState 80,
        (seqList [progDR_loadPar o1 rDR_T1, progDR_loadPar o2 rDR_T2, progDR_andLe rDR_T1 rDR_T2]).ExecIn u u' 9 B M ∧
        u'.Bounded B M ∧ u'.mem = s.mem ∧ u'.regs rDR_Par = bp ∧
        u'.regs rDR_Ok = (if v1 ≤ v2 then ok0 else 0) ∧ u'.inp = u.inp ∧ u'.out = u.out := by
    intro u o1 o2 v1 v2 ok0 ubd um uP uOk ho1 ho2 hv1 hv2
    obtain ⟨u1, h1, b1, h1T1, h1o, h1m, h1i, h1ou⟩ :=
      progDR_loadPar_execIn o1 rDR_T1 (by decide) ubd uP (hbp o1 (by omega))
    obtain ⟨u2, h2, b2, h2T2, h2o, h2m, h2i, h2ou⟩ :=
      progDR_loadPar_execIn o2 rDR_T2 (by decide) b1 (by rw [h1o rDR_Par (by decide) (by decide), uP]) (hbp o2 (by omega))
    obtain ⟨u3, h3, b3, h3Ok, h3o, h3m, h3i, h3ou⟩ :=
      progDR_andLe_execIn rDR_T1 rDR_T2 b2 (by omega)
    rw [h2o rDR_T1 (by decide) (by decide), h1T1, um, hv1,
        h2T2, h1m, um, hv2,
        h2o rDR_Ok (by decide) (by decide), h1o rDR_Ok (by decide) (by decide), uOk] at h3Ok
    exact ⟨u3, (h1.seq (h2.seq h3)).mono (by omega) le_rfl le_rfl, b3,
      h3m.trans (h2m.trans (h1m.trans um)),
      by rw [h3o rDR_Par (by decide) (by decide), h2o rDR_Par (by decide) (by decide),
          h1o rDR_Par (by decide) (by decide), uP],
      h3Ok, h3i.trans (h2i.trans h1i), h3ou.trans (h2ou.trans h1ou)⟩
  -- Block 1: `1 ≤ g_inv`, `bIn ≤ bJobs`, `1 ≤ nS`, `1 ≤ q`, `12 ≤ t`, `3 * h ≤ t`
  let g1 := s.setReg rDR_T1 1
  let g2 := g1.setReg rDR_T2 g_inv
  have hg1 : (RAMProg.setConst rDR_T1 1).ExecIn s g1 1 B M := execIn_setConst hs_bd h1B
  have bg1 : g1.Bounded B M := hs_bd.setReg h1B
  have hg2 : (RAMProg.setConst rDR_T2 g_inv).ExecIn g1 g2 1 B M := execIn_setConst bg1 (bitsLen_of_lt hgB)
  have bg2 : g2.Bounded B M := bg1.setReg (bitsLen_of_lt hgB)
  obtain ⟨g3, hg3, bg3, hg3_ok, hg3_o, hg3_m, hg3_i, hg3_ou⟩ :=
    progDR_andLe_execIn rDR_T1 rDR_T2 bg2 (by omega)
  have hg3_ok' : g3.regs rDR_Ok = if 1 ≤ g_inv then 1 else 0 := by
    simpa [g2, g1, RAMState.setReg, Fin.ext_iff, hOk] using hg3_ok
  have hg3_par : g3.regs rDR_Par = bp := by
    rw [hg3_o rDR_Par (by decide) (by decide)]; simp [g2, g1, RAMState.setReg, Fin.ext_iff, hPar]
  obtain ⟨g4, hg4, bg4, hg4_m, hg4_par, hg4_ok, hg4_i, hg4_ou⟩ :=
    hpar_le g3 pBIn pBJobs bIn bJobs _ bg3 hg3_m hg3_par hg3_ok' (by decide) (by decide) hHdr.2.2.1 hHdr.1
  let g5 := g4.setReg rDR_T1 1
  have hg5 : (RAMProg.setConst rDR_T1 1).ExecIn g4 g5 1 B M := execIn_setConst bg4 h1B
  have bg5 : g5.Bounded B M := bg4.setReg h1B
  obtain ⟨g6, hg6, bg6, hg6_T2, hg6_o, hg6_m, hg6_i, hg6_ou⟩ :=
    progDR_loadPar_execIn pNS rDR_T2 (by decide) bg5 (by simp [g5, RAMState.setReg, Fin.ext_iff, hg4_par]) (hbp pNS (by decide))
  obtain ⟨g7, hg7, bg7, hg7_ok, hg7_o, hg7_m, hg7_i, hg7_ou⟩ :=
    progDR_andLe_execIn rDR_T1 rDR_T2 bg6 (by omega)
  have hg7_ok' : g7.regs rDR_Ok = if 1 ≤ nS then g4.regs rDR_Ok else 0 := by
    rw [hg7_ok, hg6_o rDR_T1 (by decide) (by decide), hg6_T2, hg6_o rDR_Ok (by decide) (by decide)]
    change (if g5.regs rDR_T1 ≤ memRead g4.mem (bp + pNS) then g5.regs rDR_Ok else 0) = _
    rw [hg4_m, hHdr.2.2.2.1]; simp [g5, RAMState.setReg, Fin.ext_iff]
  obtain ⟨g8, hg8, bg8, hg8_T2, hg8_o, hg8_m, hg8_i, hg8_ou⟩ :=
    progDR_loadPar_execIn pQ rDR_T2 (by decide) bg7
      (by rw [hg7_o rDR_Par (by decide) (by decide), hg6_o rDR_Par (by decide) (by decide)]; simp [g5, RAMState.setReg, Fin.ext_iff, hg4_par])
      (hbp pQ (by decide))
  obtain ⟨g9, hg9, bg9, hg9_ok, hg9_o, hg9_m, hg9_i, hg9_ou⟩ :=
    progDR_andLe_execIn rDR_T1 rDR_T2 bg8 (by omega)
  have hg9_ok' : g9.regs rDR_Ok = if 1 ≤ q then g7.regs rDR_Ok else 0 := by
    rw [hg9_ok, hg8_o rDR_T1 (by decide) (by decide), hg7_o rDR_T1 (by decide) (by decide),
        hg6_o rDR_T1 (by decide) (by decide), hg8_T2, hg7_m, hg6_m, hg8_o rDR_Ok (by decide) (by decide)]
    change (if g5.regs rDR_T1 ≤ memRead g4.mem (bp + pQ) then g7.regs rDR_Ok else 0) = _
    rw [hg4_m, hHdr.2.2.2.2.1]; simp [g5, RAMState.setReg]
  let g10 := g9.setReg rDR_T1 12
  have hg10 : (RAMProg.setConst rDR_T1 12).ExecIn g9 g10 1 B M := execIn_setConst bg9 h12B
  have bg10 : g10.Bounded B M := bg9.setReg h12B
  have hg9_par : g9.regs rDR_Par = bp := by
    rw [hg9_o rDR_Par (by decide) (by decide), hg8_o rDR_Par (by decide) (by decide),
        hg7_o rDR_Par (by decide) (by decide), hg6_o rDR_Par (by decide) (by decide)]
    simp [g5, RAMState.setReg, Fin.ext_iff, hg4_par]
  have hg9_m : g9.mem = s.mem := by rw [hg9_m, hg8_m, hg7_m, hg6_m]; exact hg4_m
  obtain ⟨g11, hg11, bg11, hg11_T2, hg11_o, hg11_m, hg11_i, hg11_ou⟩ :=
    progDR_loadPar_execIn pT rDR_T2 (by decide) bg10 (by simp [g10, RAMState.setReg, Fin.ext_iff, hg9_par]) (hbp pT (by decide))
  obtain ⟨g12, hg12, bg12, hg12_ok, hg12_o, hg12_m, hg12_i, hg12_ou⟩ :=
    progDR_andLe_execIn rDR_T1 rDR_T2 bg11 (by omega)
  have hg12_ok' : g12.regs rDR_Ok = if 12 ≤ t then g9.regs rDR_Ok else 0 := by
    rw [hg12_ok, hg11_o rDR_T1 (by decide) (by decide), hg11_T2, hg11_o rDR_Ok (by decide) (by decide)]
    change (if g10.regs rDR_T1 ≤ memRead g9.mem (bp + pT) then g10.regs rDR_Ok else 0) = _
    rw [hg9_m, hHdr.2.2.2.2.2.1]; simp [g10, RAMState.setReg, Fin.ext_iff]
  let g13 := g12.setReg rDR_T1 3
  have hg13 : (RAMProg.setConst rDR_T1 3).ExecIn g12 g13 1 B M := execIn_setConst bg12 h3B
  have bg13 : g13.Bounded B M := bg12.setReg h3B
  have hg12_par : g12.regs rDR_Par = bp := by
    rw [hg12_o rDR_Par (by decide) (by decide), hg11_o rDR_Par (by decide) (by decide)]
    simp [g10, RAMState.setReg, Fin.ext_iff, hg9_par]
  have hg12_m : g12.mem = s.mem := by rw [hg12_m, hg11_m]; exact hg9_m
  have hg12_T2 : g12.regs rDR_T2 = t := by
    rw [hg12_o rDR_T2 (by decide) (by decide), hg11_T2]; change memRead g9.mem _ = t; rw [hg9_m]; exact hHdr.2.2.2.2.2.1
  obtain ⟨g14, hg14, bg14, hg14_T3, hg14_o, hg14_m, hg14_i, hg14_ou⟩ :=
    progDR_loadPar_execIn pH rDR_T3 (by decide) bg13 (by simp [g13, RAMState.setReg, Fin.ext_iff, hg12_par]) (hbp pH (by decide))
  let g15 := g14.setReg rDR_T1 (3 * h)
  have hg15 : (RAMProg.mul rDR_T1 rDR_T3 rDR_T1).ExecIn g14 g15 1 B M := by
    have h1 : g14.regs rDR_T1 = 3 := by rw [hg14_o rDR_T1 (by decide) (by decide)]; simp [g13, RAMState.setReg]
    have h2 : g14.regs rDR_T3 = h := by rw [hg14_T3]; change memRead g12.mem _ = h; rw [hg12_m]; exact hHdr.2.2.2.2.2.2.1
    simpa [g15, h1, h2] using execIn_mul (a := rDR_T1) (b := rDR_T3) (dst := rDR_T1) bg14
      (by rw [h1, h2]; exact bitsLen_of_lt h3hB)
  have bg15 : g15.Bounded B M := bg14.setReg (bitsLen_of_lt h3hB)
  obtain ⟨g16, hg16, bg16, hg16_ok, hg16_o, hg16_m, hg16_i, hg16_ou⟩ :=
    progDR_andLe_execIn rDR_T1 rDR_T2 bg15 (by omega)
  have hg16_ok' : g16.regs rDR_Ok = if 3 * h ≤ t then g12.regs rDR_Ok else 0 := by
    rw [hg16_ok]; simp only [g15, RAMState.setReg, Function.update_self,
      Function.update_of_ne (by decide : rDR_T2 ≠ rDR_T1), Function.update_of_ne (by decide : rDR_Ok ≠ rDR_T1),
      hg14_o rDR_T2 (by decide) (by decide), hg14_o rDR_Ok (by decide) (by decide)]
    simp [g13, RAMState.setReg, Fin.ext_iff, hg12_T2]
  have hg16_par : g16.regs rDR_Par = bp := by
    rw [hg16_o rDR_Par (by decide) (by decide)]; simp [g15, RAMState.setReg, Fin.ext_iff, hg14_o rDR_Par (by decide) (by decide), g13, hg12_par]
  have hg16_m : g16.mem = s.mem := by rw [hg16_m]; change g14.mem = s.mem; rw [hg14_m]; exact hg12_m
  -- Block 2: `N, nS, q, numPts, aZ, bZ ≤ bIn`
  obtain ⟨g17, hg17, bg17, hg17_T2, hg17_o, hg17_m, hg17_i, hg17_ou⟩ :=
    progDR_loadPar_execIn pBIn rDR_T2 (by decide) bg16 hg16_par (hbp pBIn (by decide))
  have hpar_le_T2 : ∀ (u : RAMState 80) (off v ok0 : ℕ),
      u.Bounded B M → u.mem = s.mem → u.regs rDR_Par = bp → u.regs rDR_T2 = bIn → u.regs rDR_Ok = ok0 →
      off ≤ 12 → memRead s.mem (bp + off) = v →
      ∃ u' : RAMState 80,
        (seqList [progDR_loadPar off rDR_T1, progDR_andLe rDR_T1 rDR_T2]).ExecIn u u' 6 B M ∧
        u'.Bounded B M ∧ u'.mem = s.mem ∧ u'.regs rDR_Par = bp ∧ u'.regs rDR_T2 = bIn ∧
        u'.regs rDR_Ok = (if v ≤ bIn then ok0 else 0) ∧ u'.inp = u.inp ∧ u'.out = u.out := by
    intro u off v ok0 ubd um uP uT2 uOk hoff hv
    obtain ⟨u1, h1, b1, h1T1, h1o, h1m, h1i, h1ou⟩ :=
      progDR_loadPar_execIn off rDR_T1 (by decide) ubd uP (hbp off (by omega))
    obtain ⟨u2, h2, b2, h2Ok, h2o, h2m, h2i, h2ou⟩ :=
      progDR_andLe_execIn rDR_T1 rDR_T2 b1 (by omega)
    rw [h1T1, um, hv, h1o rDR_T2 (by decide) (by decide), uT2, h1o rDR_Ok (by decide) (by decide), uOk] at h2Ok
    exact ⟨u2, (h1.seq h2).mono (by omega) le_rfl le_rfl, b2, h2m.trans (h1m.trans um),
      by rw [h2o rDR_Par (by decide) (by decide), h1o rDR_Par (by decide) (by decide), uP],
      by rw [h2o rDR_T2 (by decide) (by decide), h1o rDR_T2 (by decide) (by decide), uT2],
      h2Ok, h2i.trans h1i, h2ou.trans h1ou⟩
  obtain ⟨g18, hg18, bg18, hg18_m, hg18_par, hg18_T2, hg18_ok, hg18_i, hg18_ou⟩ :=
    hpar_le_T2 g17 pN N _ bg17 (hg17_m.trans hg16_m) (by rw [hg17_o rDR_Par (by decide) (by decide), hg16_par])
      (by rw [hg17_T2, hg16_m]; exact hHdr.2.2.1) (by rw [hg17_o rDR_Ok (by decide) (by decide), hg16_ok'])
      (by decide) hHdr.2.2.2.2.2.2.2.2.2.1
  obtain ⟨g19, hg19, bg19, hg19_m, hg19_par, hg19_T2, hg19_ok, hg19_i, hg19_ou⟩ :=
    hpar_le_T2 g18 pNS nS _ bg18 hg18_m hg18_par hg18_T2 hg18_ok (by decide) hHdr.2.2.2.1
  obtain ⟨g20, hg20, bg20, hg20_m, hg20_par, hg20_T2, hg20_ok, hg20_i, hg20_ou⟩ :=
    hpar_le_T2 g19 pQ q _ bg19 hg19_m hg19_par hg19_T2 hg19_ok (by decide) hHdr.2.2.2.2.1
  obtain ⟨g21, hg21, bg21, hg21_m, hg21_par, hg21_T2, hg21_ok, hg21_i, hg21_ou⟩ :=
    hpar_le_T2 g20 pNumPts numPts _ bg20 hg20_m hg20_par hg20_T2 hg20_ok (by decide) hHdr.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨g22, hg22, bg22, hg22_m, hg22_par, hg22_T2, hg22_ok, hg22_i, hg22_ou⟩ :=
    hpar_le_T2 g21 pAZ aZ _ bg21 hg21_m hg21_par hg21_T2 hg21_ok (by decide) hHdr.2.2.2.2.2.2.2.1
  obtain ⟨g23, hg23, bg23, hg23_m, hg23_par, _, hg23_ok, hg23_i, hg23_ou⟩ :=
    hpar_le_T2 g22 pBZ bZ _ bg22 hg22_m hg22_par hg22_T2 hg22_ok (by decide) hHdr.2.2.2.2.2.2.2.2.1
  -- Block 3: `len = 11 + jobsLen + 2 * numPts`
  obtain ⟨g24, hg24, bg24, hg24_T1, hg24_o, hg24_m, hg24_i, hg24_ou⟩ :=
    progDR_loadPar_execIn pNumPts rDR_T1 (by decide) bg23 hg23_par (hbp pNumPts (by decide))
  let g25 := g24.setReg rDR_T2 2
  have hg25 : (RAMProg.setConst rDR_T2 2).ExecIn g24 g25 1 B M := execIn_setConst bg24 h2B
  have bg25 : g25.Bounded B M := bg24.setReg h2B
  let g26 := g25.setReg rDR_T1 (2 * numPts)
  have hg26 : (RAMProg.mul rDR_T2 rDR_T1 rDR_T1).ExecIn g25 g26 1 B M := by
    have h1 : g25.regs rDR_T1 = numPts := by simp [g25, RAMState.setReg, Fin.ext_iff, hg24_T1, hg23_m, hHdr.2.2.2.2.2.2.2.2.2.2.1]
    have h2 : g25.regs rDR_T2 = 2 := by simp [g25, RAMState.setReg]
    simpa [g26, h1, h2] using execIn_mul (a := rDR_T2) (b := rDR_T1) (dst := rDR_T1) bg25
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bg26 : g26.Bounded B M := bg25.setReg (bitsLen_of_lt (by omega))
  have hg26_par : g26.regs rDR_Par = bp := by
    simp [g26, g25, RAMState.setReg, Fin.ext_iff, hg24_o rDR_Par (by decide) (by decide), hg23_par]
  have hg26_m : g26.mem = s.mem := hg24_m.trans hg23_m
  obtain ⟨g27, hg27, bg27, hg27_T2, hg27_o, hg27_m, hg27_i, hg27_ou⟩ :=
    progDR_loadPar_execIn pJobsLen rDR_T2 (by decide) bg26 hg26_par (hbp pJobsLen (by decide))
  let g28 := g27.setReg rDR_T1 (2 * numPts + jobsLen)
  have hg28 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn g27 g28 1 B M := by
    have h1 : g27.regs rDR_T1 = 2 * numPts := by rw [hg27_o rDR_T1 (by decide) (by decide)]; simp [g26, RAMState.setReg]
    have h2 : g27.regs rDR_T2 = jobsLen := by rw [hg27_T2, hg26_m]; exact hHdr.2.2.2.2.2.2.2.2.2.2.2.2
    simpa [g28, h1, h2] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bg27
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bg28 : g28.Bounded B M := bg27.setReg (bitsLen_of_lt (by omega))
  let g29 := g28.setReg rDR_T2 11
  have hg29 : (RAMProg.setConst rDR_T2 11).ExecIn g28 g29 1 B M := execIn_setConst bg28 h11B
  have bg29 : g29.Bounded B M := bg28.setReg h11B
  let g30 := g29.setReg rDR_T1 (11 + jobsLen + 2 * numPts)
  have hg30 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn g29 g30 1 B M := by
    have h1 : g29.regs rDR_T1 = 2 * numPts + jobsLen := by simp [g29, g28, RAMState.setReg, Fin.ext_iff]
    have h2 : g29.regs rDR_T2 = 11 := by simp [g29, RAMState.setReg]
    have hsum : 2 * numPts + jobsLen + 11 = 11 + jobsLen + 2 * numPts := by omega
    simpa [g30, h1, h2, hsum] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bg29
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bg30 : g30.Bounded B M := bg29.setReg (bitsLen_of_lt (by omega))
  have hg30_par : g30.regs rDR_Par = bp := by
    simp [g30, g29, g28, RAMState.setReg, Fin.ext_iff, hg27_o rDR_Par (by decide) (by decide), hg26_par]
  have hg30_m : g30.mem = s.mem := hg27_m.trans hg26_m
  obtain ⟨g31, hg31, bg31, hg31_T2, hg31_o, hg31_m, hg31_i, hg31_ou⟩ :=
    progDR_loadPar_execIn pLen rDR_T2 (by decide) bg30 hg30_par (hbp pLen (by decide))
  obtain ⟨g32, hg32, bg32, hg32_ok, hg32_o, hg32_m, hg32_i, hg32_ou⟩ :=
    progDR_andEq_execIn rDR_T2 rDR_T1 (by decide) (by decide) (by decide) (by decide) bg31 (by omega)
  have hg32_ok_eq : g32.regs rDR_Ok = if okBasic then 1 else 0 := by
    rw [hg32_ok, hg31_T2, hg30_m, hHdr.2.1, hg31_o rDR_T1 (by decide) (by decide),
        hg31_o rDR_Ok (by decide) (by decide)]
    simp only [g30, g29, g28, RAMState.setReg, Function.update_self,
      Function.update_of_ne (by decide : rDR_Ok ≠ rDR_T1), Function.update_of_ne (by decide : rDR_Ok ≠ rDR_T2),
      hg27_o rDR_Ok (by decide) (by decide), g26, g25, hg24_o rDR_Ok (by decide) (by decide)]
    rw [hg23_ok, hg12_ok', hg9_ok', hg7_ok', hg4_ok]
    simp only [ite_and_ok]
    exact ite_eq_ite_of_iff 1 0 (by dsimp only [okBasic]; tauto)
  have hblk1 := hg1.seq (hg2.seq (hg3.seq (hg4.seq (hg5.seq (hg6.seq (hg7.seq (hg8.seq (hg9.seq
    (hg10.seq (hg11.seq (hg12.seq (hg13.seq (hg14.seq (hg15.seq hg16))))))))))))))
  have hblk2 := hg17.seq (hg18.seq (hg19.seq (hg20.seq (hg21.seq (hg22.seq hg23)))))
  have hblk3 := hg24.seq (hg25.seq (hg26.seq (hg27.seq (hg28.seq (hg29.seq (hg30.seq (hg31.seq hg32)))))))
  refine ⟨g32, (hblk1.seq (hblk2.seq hblk3)).mono (by decide) le_rfl le_rfl, bg32,
    hg32_m.trans (hg31_m.trans hg30_m),
    by rw [hg32_o rDR_Par (by decide) (by decide), hg31_o rDR_Par (by decide) (by decide), hg30_par],
    hg32_ok_eq,
    hg32_i.trans (hg31_i.trans (hg27_i.trans (hg24_i.trans (hg23_i.trans (hg22_i.trans (hg21_i.trans
      (hg20_i.trans (hg19_i.trans (hg18_i.trans (hg17_i.trans (hg16_i.trans (hg14_i.trans (hg12_i.trans
      (hg11_i.trans (hg9_i.trans (hg8_i.trans (hg7_i.trans (hg6_i.trans (hg4_i.trans hg3_i))))))))))))))))))),
    hg32_ou.trans (hg31_ou.trans (hg27_ou.trans (hg24_ou.trans (hg23_ou.trans (hg22_ou.trans (hg21_ou.trans
      (hg20_ou.trans (hg19_ou.trans (hg18_ou.trans (hg17_ou.trans (hg16_ou.trans (hg14_ou.trans (hg12_ou.trans
      (hg11_ou.trans (hg9_ou.trans (hg8_ou.trans (hg7_ou.trans (hg6_ou.trans (hg4_ou.trans hg3_ou)))))))))))))))))))⟩

/-- Subprogram 1B-i: Check `N = nS * (12 * q - 11)`. -/
def progDR_hdrCheckN : RAMProg 80 :=
  seqList [
    progDR_loadPar pQ rDR_T1, .setConst rDR_T2 12, .mul rDR_T2 rDR_T1 rDR_T2,
    .setConst rDR_T1 11, .sub rDR_T2 rDR_T1 rDR_T2, progDR_loadPar pNS rDR_T1,
    .mul rDR_T1 rDR_T2 rDR_T2, progDR_loadPar pN rDR_T1, progDR_andEq rDR_T1 rDR_T2
  ]

/-- Subprogram 1B-ii: Check `t ≤ c_t_g * (Nat.log2 (bIn + 2) + 1) + c_t0_g`. -/
def progDR_hdrCheckT (c_t_g c_t0_g : ℕ) : RAMProg 80 :=
  seqList [
    progDR_loadPar pBIn rDR_T1, .setConst rDR_T2 2, .add rDR_T1 rDR_T2 rDR_T1,
    progDR_log2 rDR_T1 rDR_T1, .setConst rDR_T2 1, .add rDR_T1 rDR_T2 rDR_T1,
    .setConst rDR_T2 c_t_g, .mul rDR_T2 rDR_T1 rDR_T1, .setConst rDR_T2 c_t0_g,
    .add rDR_T1 rDR_T2 rDR_T1, progDR_loadPar pT rDR_T2, progDR_andLe rDR_T2 rDR_T1
  ]

/-- Subprogram 1B-iii: Check `∀ j < 2 * numPts, mem[11 + jobsLen + j] ≤ 2 * bIn + 1`. -/
def progDR_hdrCheckPts : RAMProg 80 :=
  seqList [
    progDR_loadPar pJobsLen rDR_Cur, .setConst rDR_T1 11, .add rDR_Cur rDR_T1 rDR_Cur,
    progDR_loadPar pNumPts rDR_Lim, .setConst rDR_T1 2, .mul rDR_T1 rDR_Lim rDR_Lim,
    progDR_loadPar pBIn rDR_T2, .mul rDR_T1 rDR_T2 rDR_T2, .setConst rDR_T1 1,
    .add rDR_T2 rDR_T1 rDR_T2,
    forLoop rDR_Idx rDR_Lim rDR_Cond (seqList [
      .add rDR_Cur rDR_Idx rDR_T1, .loadArr rDR_T1 rDR_T1, progDR_andLe rDR_T1 rDR_T2
    ])
  ]

/-- Subprogram 1B: Guarded header & points checks (`N = nS * tileSize q`, `t ≤ dwGuardT`, `okPts`),
    executed only after `okBasic` holds! -/
def progDR_hdrGuarded (c_t_g c_t0_g : ℕ) : RAMProg 80 :=
  seqList [progDR_hdrCheckN, progDR_hdrCheckT c_t_g c_t0_g, progDR_hdrCheckPts]

private theorem progDR_hdrCheckN_execIn
    {L_in bJobs bIn nS q t h aZ bZ N numPts numJobs jobsLen B M : ℕ}
    {xs : List ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B)
    (hlen_L : xs.length ≤ L_in) (hnS_L : nS ≤ L_in) (hq_L : q ≤ L_in)
    (hB_val : 4 * (L_in + 1) ^ 3 + 64 < 2 ^ B)
    (hPar : s.regs rDR_Par = xs.length) (hOk : s.regs rDR_Ok = 1)
    (hHdr : DRHeaderAt s.mem xs.length bJobs xs.length bIn nS q t h aZ bZ N numPts numJobs jobsLen) :
    ∃ s' : RAMState 80,
      progDR_hdrCheckN.ExecIn s s' 24 B M ∧
      s'.Bounded B M ∧ s'.mem = s.mem ∧ s'.regs rDR_Par = xs.length ∧
      s'.regs rDR_Ok = (if N = nS * tileSize q then 1 else 0) ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  set len := xs.length
  have hpowB : 64 < 2 ^ B := by have : 2 ^ 16 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega
  have h11B : (bitsOfNat 11).length ≤ B := bitsLen_of_lt (by omega)
  have h12B : (bitsOfNat 12).length ≤ B := bitsLen_of_lt (by omega)
  have hcube : (L_in + 1) ^ 3 = L_in * L_in * L_in + 3 * L_in * L_in + 3 * L_in + 1 := by ring
  have hL_cube : 12 * L_in * L_in + 12 * L_in + 48 < 4 * (L_in + 1) ^ 3 + 64 := by rw [hcube]; nlinarith
  have hbpB : ∀ off ≤ 48, len + off < 2 ^ B := fun off hoff => by omega
  have h12q_B : 12 * q < 2 ^ B := by omega
  have hN_mul_B : nS * tileSize q < 2 ^ B := by
    have hts : tileSize q ≤ 12 * L_in := by rw [tileSize_eq_nat]; omega
    have h1 : nS * tileSize q ≤ L_in * (12 * L_in) := Nat.mul_le_mul hnS_L hts
    have h2 : L_in * (12 * L_in) = 12 * L_in * L_in := by ring
    omega
  obtain ⟨k1, hk1, bk1, hk1_T1, hk1_o, hk1_m, hk1_i, hk1_ou⟩ :=
    progDR_loadPar_execIn pQ rDR_T1 (by decide) hs_bd hPar (hbpB pQ (by decide))
  have hk1_q : k1.regs rDR_T1 = q := by rw [hk1_T1]; exact hHdr.2.2.2.2.1
  let k2 := k1.setReg rDR_T2 12
  have hk2 : (RAMProg.setConst rDR_T2 12).ExecIn k1 k2 1 B M := execIn_setConst bk1 h12B
  have bk2 : k2.Bounded B M := bk1.setReg h12B
  let k3 := k2.setReg rDR_T2 (12 * q)
  have hk3 : (RAMProg.mul rDR_T2 rDR_T1 rDR_T2).ExecIn k2 k3 1 B M := by
    have h1 : k2.regs rDR_T2 = 12 := by simp [k2, RAMState.setReg]
    have h2 : k2.regs rDR_T1 = q := by simp [k2, RAMState.setReg, Fin.ext_iff, hk1_q]
    simpa [k3, h1, h2] using execIn_mul (a := rDR_T2) (b := rDR_T1) (dst := rDR_T2) bk2
      (by rw [h1, h2]; exact bitsLen_of_lt h12q_B)
  have bk3 : k3.Bounded B M := bk2.setReg (bitsLen_of_lt h12q_B)
  let k4 := k3.setReg rDR_T1 11
  have hk4 : (RAMProg.setConst rDR_T1 11).ExecIn k3 k4 1 B M := execIn_setConst bk3 h11B
  have bk4 : k4.Bounded B M := bk3.setReg h11B
  let k5 := k4.setReg rDR_T2 (tileSize q)
  have hk5 : (RAMProg.sub rDR_T2 rDR_T1 rDR_T2).ExecIn k4 k5 1 B M := by
    have h1 : k4.regs rDR_T2 = 12 * q := by simp [k4, k3, RAMState.setReg, Fin.ext_iff]
    have h2 : k4.regs rDR_T1 = 11 := by simp [k4, RAMState.setReg]
    simpa [k5, h1, h2, tileSize_eq_nat] using execIn_sub (a := rDR_T2) (b := rDR_T1) (dst := rDR_T2) bk4
  have bk5 : k5.Bounded B M := (hk5.choose_spec.2.invariants).2.1
  have hk5_par : k5.regs rDR_Par = len := by
    simp [k5, k4, k3, k2, RAMState.setReg, Fin.ext_iff, hk1_o rDR_Par (by decide) (by decide), hPar]
  have hk5_m : k5.mem = s.mem := hk1_m
  obtain ⟨k9, hk9, bk9, hk9_T1, hk9_o, hk9_m, hk9_i, hk9_ou⟩ :=
    progDR_loadPar_execIn pNS rDR_T1 (by decide) bk5 hk5_par (hbpB pNS (by decide))
  let k10 := k9.setReg rDR_T2 (nS * tileSize q)
  have hk10 : (RAMProg.mul rDR_T1 rDR_T2 rDR_T2).ExecIn k9 k10 1 B M := by
    have h1 : k9.regs rDR_T1 = nS := by rw [hk9_T1, hk5_m]; exact hHdr.2.2.2.1
    have h2 : k9.regs rDR_T2 = tileSize q := by rw [hk9_o rDR_T2 (by decide) (by decide)]; simp [k5, RAMState.setReg]
    simpa [k10, h1, h2] using execIn_mul (a := rDR_T1) (b := rDR_T2) (dst := rDR_T2) bk9
      (by rw [h1, h2]; exact bitsLen_of_lt hN_mul_B)
  have bk10 : k10.Bounded B M := bk9.setReg (bitsLen_of_lt hN_mul_B)
  have hk10_par : k10.regs rDR_Par = len := by
    simp [k10, RAMState.setReg, Fin.ext_iff, hk9_o rDR_Par (by decide) (by decide), hk5_par]
  have hk10_m : k10.mem = s.mem := hk9_m.trans hk5_m
  obtain ⟨k11, hk11, bk11, hk11_T1, hk11_o, hk11_m, hk11_i, hk11_ou⟩ :=
    progDR_loadPar_execIn pN rDR_T1 (by decide) bk10 hk10_par (hbpB pN (by decide))
  obtain ⟨k12, hk12, bk12, hk12_ok, hk12_o, hk12_m, hk12_i, hk12_ou⟩ :=
    progDR_andEq_execIn rDR_T1 rDR_T2 (by decide) (by decide) (by decide) (by decide) bk11 (by omega)
  have hk12_ok' : k12.regs rDR_Ok = if N = nS * tileSize q then 1 else 0 := by
    rw [hk12_ok, hk11_T1, hk10_m, hHdr.2.2.2.2.2.2.2.2.2.1, hk11_o rDR_T2 (by decide) (by decide),
        hk11_o rDR_Ok (by decide) (by decide)]
    simp [k10, RAMState.setReg, Fin.ext_iff, hk9_o rDR_Ok (by decide) (by decide),
      k5, k4, k3, k2, hk1_o rDR_Ok (by decide) (by decide), hOk]
  have hch := hk1.seq (hk2.seq (hk3.seq (hk4.seq (hk5.seq (hk9.seq (hk10.seq (hk11.seq hk12)))))))
  exact ⟨k12, hch.mono (by decide) le_rfl le_rfl, bk12, hk12_m.trans (hk11_m.trans hk10_m),
    by rw [hk12_o rDR_Par (by decide) (by decide), hk11_o rDR_Par (by decide) (by decide), hk10_par],
    hk12_ok', hk12_i.trans (hk11_i.trans (hk9_i.trans hk1_i)),
    hk12_ou.trans (hk11_ou.trans (hk9_ou.trans hk1_ou))⟩

private theorem progDR_hdrCheckT_execIn (c_t_g c_t0_g : ℕ)
    {L_in bJobs bIn nS q t h aZ bZ N numPts numJobs jobsLen ok0 B M : ℕ}
    {xs : List ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B)
    (hlen_L : xs.length ≤ L_in) (hbIn_L : bIn ≤ L_in)
    (hB_val : 4 * (L_in + 1) ^ 3 + c_t_g * (L_in + 3) + c_t0_g + 64 < 2 ^ B)
    (hPar : s.regs rDR_Par = xs.length) (hOk : s.regs rDR_Ok = ok0)
    (hHdr : DRHeaderAt s.mem xs.length bJobs xs.length bIn nS q t h aZ bZ N numPts numJobs jobsLen) :
    ∃ s' : RAMState 80,
      (progDR_hdrCheckT c_t_g c_t0_g).ExecIn s s' (4 * L_in + 45) B M ∧
      s'.Bounded B M ∧ s'.mem = s.mem ∧ s'.regs rDR_Par = xs.length ∧
      s'.regs rDR_Ok = (if t ≤ dwGuardT c_t_g c_t0_g bIn then ok0 else 0) ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  set len := xs.length
  have hpowB : 64 < 2 ^ B := by have : 2 ^ 16 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
  have h2B : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by omega)
  have hctB : (bitsOfNat c_t_g).length ≤ B := bitsLen_of_lt (by
    have : c_t_g ≤ c_t_g * (L_in + 3) := Nat.le_mul_of_pos_right _ (by omega); omega)
  have hct0B : (bitsOfNat c_t0_g).length ≤ B := bitsLen_of_lt (by omega)
  have hcube : (L_in + 1) ^ 3 = L_in * L_in * L_in + 3 * L_in * L_in + 3 * L_in + 1 := by ring
  have hL_cube : 12 * L_in + 48 < 4 * (L_in + 1) ^ 3 + 64 := by rw [hcube]; nlinarith
  have hbpB : ∀ off ≤ 48, len + off < 2 ^ B := fun off hoff => by omega
  obtain ⟨m1, hm1, bm1, hm1_T1, hm1_o, hm1_m, hm1_i, hm1_ou⟩ :=
    progDR_loadPar_execIn pBIn rDR_T1 (by decide) hs_bd hPar (hbpB pBIn (by decide))
  let m2 := m1.setReg rDR_T2 2
  have hm2 : (RAMProg.setConst rDR_T2 2).ExecIn m1 m2 1 B M := execIn_setConst bm1 h2B
  have bm2 : m2.Bounded B M := bm1.setReg h2B
  let m3 := m2.setReg rDR_T1 (bIn + 2)
  have hm3 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn m2 m3 1 B M := by
    have h1 : m2.regs rDR_T1 = bIn := by simp [m2, RAMState.setReg, Fin.ext_iff, hm1_T1, hHdr.2.2.1]
    have h2 : m2.regs rDR_T2 = 2 := by simp [m2, RAMState.setReg]
    simpa [m3, h1, h2] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bm2
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bm3 : m3.Bounded B M := bm2.setReg (bitsLen_of_lt (by omega))
  obtain ⟨m4, hm4, bm4, hm4_T1, hm4_o, hm4_m, hm4_i, hm4_ou⟩ := progDR_log2_execIn rDR_T1 rDR_T1 bm3 (by omega)
  have hm3_T1 : m3.regs rDR_T1 = bIn + 2 := by simp [m3, RAMState.setReg]
  rw [hm3_T1] at hm4 hm4_T1
  have hlog_le : Nat.log2 (bIn + 2) ≤ bIn + 2 := Nat.log2_le_self _
  have hguard_lt : dwGuardT c_t_g c_t0_g bIn < 2 ^ B := by
    unfold dwGuardT
    have : c_t_g * (Nat.log2 (bIn + 2) + 1) ≤ c_t_g * (L_in + 3) := Nat.mul_le_mul_left _ (by omega)
    omega
  let m5 := m4.setReg rDR_T2 1
  have hm5 : (RAMProg.setConst rDR_T2 1).ExecIn m4 m5 1 B M := execIn_setConst bm4 h1B
  have bm5 : m5.Bounded B M := bm4.setReg h1B
  let m6 := m5.setReg rDR_T1 (Nat.log2 (bIn + 2) + 1)
  have hm6 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn m5 m6 1 B M := by
    have h1 : m5.regs rDR_T1 = Nat.log2 (bIn + 2) := by simp [m5, RAMState.setReg, Fin.ext_iff, hm4_T1]
    have h2 : m5.regs rDR_T2 = 1 := by simp [m5, RAMState.setReg]
    simpa [m6, h1, h2] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bm5
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bm6 : m6.Bounded B M := bm5.setReg (bitsLen_of_lt (by omega))
  let m7 := m6.setReg rDR_T2 c_t_g
  have hm7 : (RAMProg.setConst rDR_T2 c_t_g).ExecIn m6 m7 1 B M := execIn_setConst bm6 hctB
  have bm7 : m7.Bounded B M := bm6.setReg hctB
  let m8 := m7.setReg rDR_T1 (c_t_g * (Nat.log2 (bIn + 2) + 1))
  have hm8 : (RAMProg.mul rDR_T2 rDR_T1 rDR_T1).ExecIn m7 m8 1 B M := by
    have h1 : m7.regs rDR_T2 = c_t_g := by simp [m7, RAMState.setReg]
    have h2 : m7.regs rDR_T1 = Nat.log2 (bIn + 2) + 1 := by simp [m7, m6, RAMState.setReg, Fin.ext_iff]
    simpa [m8, h1, h2] using execIn_mul (a := rDR_T2) (b := rDR_T1) (dst := rDR_T1) bm7
      (by rw [h1, h2]; exact bitsLen_of_lt (by unfold dwGuardT at hguard_lt; omega))
  have bm8 : m8.Bounded B M := bm7.setReg (bitsLen_of_lt (by unfold dwGuardT at hguard_lt; omega))
  let m9 := m8.setReg rDR_T2 c_t0_g
  have hm9 : (RAMProg.setConst rDR_T2 c_t0_g).ExecIn m8 m9 1 B M := execIn_setConst bm8 hct0B
  have bm9 : m9.Bounded B M := bm8.setReg hct0B
  let m10 := m9.setReg rDR_T1 (dwGuardT c_t_g c_t0_g bIn)
  have hm10 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn m9 m10 1 B M := by
    have h1 : m9.regs rDR_T1 = c_t_g * (Nat.log2 (bIn + 2) + 1) := by simp [m9, m8, RAMState.setReg, Fin.ext_iff]
    have h2 : m9.regs rDR_T2 = c_t0_g := by simp [m9, RAMState.setReg]
    simpa [m10, h1, h2, dwGuardT] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bm9
      (by rw [h1, h2]; exact bitsLen_of_lt hguard_lt)
  have bm10 : m10.Bounded B M := bm9.setReg (bitsLen_of_lt hguard_lt)
  have hm10_par : m10.regs rDR_Par = len := by
    simp [m10, m9, m8, m7, m6, m5, RAMState.setReg, Fin.ext_iff, hm4_o rDR_Par (by decide) (by decide),
      m3, m2, hm1_o rDR_Par (by decide) (by decide), hPar]
  have hm10_m : m10.mem = s.mem := hm4_m.trans hm1_m
  obtain ⟨m11, hm11, bm11, hm11_T2, hm11_o, hm11_m, hm11_i, hm11_ou⟩ :=
    progDR_loadPar_execIn pT rDR_T2 (by decide) bm10 hm10_par (hbpB pT (by decide))
  obtain ⟨m12, hm12, bm12, hm12_ok, hm12_o, hm12_m, hm12_i, hm12_ou⟩ :=
    progDR_andLe_execIn rDR_T2 rDR_T1 bm11 (by omega)
  have hm12_ok' : m12.regs rDR_Ok = if t ≤ dwGuardT c_t_g c_t0_g bIn then ok0 else 0 := by
    rw [hm12_ok, hm11_T2, hm10_m, hHdr.2.2.2.2.2.1, hm11_o rDR_T1 (by decide) (by decide),
        hm11_o rDR_Ok (by decide) (by decide)]
    simp [m10, m9, m8, m7, m6, m5, RAMState.setReg, Fin.ext_iff, hm4_o rDR_Ok (by decide) (by decide),
      m3, m2, hm1_o rDR_Ok (by decide) (by decide), hOk]
  have hch := hm1.seq (hm2.seq (hm3.seq (hm4.seq (hm5.seq (hm6.seq (hm7.seq (hm8.seq (hm9.seq (hm10.seq (hm11.seq hm12))))))))))
  exact ⟨m12, hch.mono (by omega) le_rfl le_rfl, bm12, hm12_m.trans (hm11_m.trans hm10_m),
    by rw [hm12_o rDR_Par (by decide) (by decide), hm11_o rDR_Par (by decide) (by decide), hm10_par],
    hm12_ok', hm12_i.trans (hm11_i.trans (hm4_i.trans hm1_i)),
    hm12_ou.trans (hm11_ou.trans (hm4_ou.trans hm1_ou))⟩

private theorem progDR_hdrCheckPts_execIn
    {L_in bJobs bIn nS q t h aZ bZ N numPts numJobs jobsLen ok0 B M : ℕ}
    {xs : List ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B)
    (hlen_L : xs.length ≤ L_in) (hbIn_L : bIn ≤ L_in) (hP_L : numPts ≤ L_in)
    (hlen_eq : xs.length = 11 + jobsLen + 2 * numPts)
    (hB_val : 4 * (L_in + 1) ^ 3 + 64 < 2 ^ B)
    (hPar : s.regs rDR_Par = xs.length) (hOk : s.regs rDR_Ok = ok0)
    (hHdr : DRHeaderAt s.mem xs.length bJobs xs.length bIn nS q t h aZ bZ N numPts numJobs jobsLen)
    (hMemIn : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j]) :
    ∃ s' : RAMState 80,
      progDR_hdrCheckPts.ExecIn s s' (20 * L_in + 35) B M ∧
      s'.Bounded B M ∧ s'.mem = s.mem ∧ s'.regs rDR_Par = xs.length ∧
      s'.regs rDR_Ok = (if ((List.range (2 * numPts)).all fun j => decide (xs.getD (11 + jobsLen + j) 0 ≤ 2 * bIn + 1)) = true
        then ok0 else 0) ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  set len := xs.length
  have hpowB : 64 < 2 ^ B := by have : 2 ^ 16 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
  have h2B : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by omega)
  have h11B : (bitsOfNat 11).length ≤ B := bitsLen_of_lt (by omega)
  have hcube : (L_in + 1) ^ 3 = L_in * L_in * L_in + 3 * L_in * L_in + 3 * L_in + 1 := by ring
  have hL_cube : 12 * L_in + 48 < 4 * (L_in + 1) ^ 3 + 64 := by rw [hcube]; nlinarith
  have hbpB : ∀ off ≤ 48, len + off < 2 ^ B := fun off hoff => by omega
  obtain ⟨p1, hp1, bp1, hp1_Cur, hp1_o, hp1_m, hp1_i, hp1_ou⟩ :=
    progDR_loadPar_execIn pJobsLen rDR_Cur (by decide) hs_bd hPar (hbpB pJobsLen (by decide))
  let p2 := p1.setReg rDR_T1 11
  have hp2 : (RAMProg.setConst rDR_T1 11).ExecIn p1 p2 1 B M := execIn_setConst bp1 h11B
  have bp2 : p2.Bounded B M := bp1.setReg h11B
  let p3 := p2.setReg rDR_Cur (11 + jobsLen)
  have hp3 : (RAMProg.add rDR_Cur rDR_T1 rDR_Cur).ExecIn p2 p3 1 B M := by
    have h1 : p2.regs rDR_Cur = jobsLen := by simp [p2, RAMState.setReg, Fin.ext_iff, hp1_Cur, hHdr.2.2.2.2.2.2.2.2.2.2.2.2]
    have h2 : p2.regs rDR_T1 = 11 := by simp [p2, RAMState.setReg]
    have hsum : jobsLen + 11 = 11 + jobsLen := by omega
    simpa [p3, h1, h2, hsum] using execIn_add (a := rDR_Cur) (b := rDR_T1) (dst := rDR_Cur) bp2
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bp3 : p3.Bounded B M := bp2.setReg (bitsLen_of_lt (by omega))
  have hp3_par : p3.regs rDR_Par = len := by
    simp [p3, p2, RAMState.setReg, Fin.ext_iff, hp1_o rDR_Par (by decide) (by decide), hPar]
  have hp3_m : p3.mem = s.mem := hp1_m
  obtain ⟨p4, hp4, bp4, hp4_Lim, hp4_o, hp4_m, hp4_i, hp4_ou⟩ :=
    progDR_loadPar_execIn pNumPts rDR_Lim (by decide) bp3 hp3_par (hbpB pNumPts (by decide))
  let p5 := p4.setReg rDR_T1 2
  have hp5 : (RAMProg.setConst rDR_T1 2).ExecIn p4 p5 1 B M := execIn_setConst bp4 h2B
  have bp5 : p5.Bounded B M := bp4.setReg h2B
  let p6 := p5.setReg rDR_Lim (2 * numPts)
  have hp6 : (RAMProg.mul rDR_T1 rDR_Lim rDR_Lim).ExecIn p5 p6 1 B M := by
    have h1 : p5.regs rDR_T1 = 2 := by simp [p5, RAMState.setReg]
    have h2 : p5.regs rDR_Lim = numPts := by simp [p5, RAMState.setReg, Fin.ext_iff, hp4_Lim, hp3_m, hHdr.2.2.2.2.2.2.2.2.2.2.1]
    simpa [p6, h1, h2] using execIn_mul (a := rDR_T1) (b := rDR_Lim) (dst := rDR_Lim) bp5
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bp6 : p6.Bounded B M := bp5.setReg (bitsLen_of_lt (by omega))
  have hp6_par : p6.regs rDR_Par = len := by
    simp [p6, p5, RAMState.setReg, Fin.ext_iff, hp4_o rDR_Par (by decide) (by decide), hp3_par]
  have hp6_m : p6.mem = s.mem := hp4_m.trans hp3_m
  obtain ⟨p7, hp7, bp7, hp7_T2, hp7_o, hp7_m, hp7_i, hp7_ou⟩ :=
    progDR_loadPar_execIn pBIn rDR_T2 (by decide) bp6 hp6_par (hbpB pBIn (by decide))
  let p8 := p7.setReg rDR_T2 (2 * bIn)
  have hp8 : (RAMProg.mul rDR_T1 rDR_T2 rDR_T2).ExecIn p7 p8 1 B M := by
    have h1 : p7.regs rDR_T1 = 2 := by rw [hp7_o rDR_T1 (by decide) (by decide)]; simp [p6, p5, RAMState.setReg, Fin.ext_iff]
    have h2 : p7.regs rDR_T2 = bIn := by rw [hp7_T2, hp6_m]; exact hHdr.2.2.1
    simpa [p8, h1, h2] using execIn_mul (a := rDR_T1) (b := rDR_T2) (dst := rDR_T2) bp7
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bp8 : p8.Bounded B M := bp7.setReg (bitsLen_of_lt (by omega))
  let p9 := p8.setReg rDR_T1 1
  have hp9 : (RAMProg.setConst rDR_T1 1).ExecIn p8 p9 1 B M := execIn_setConst bp8 h1B
  have bp9 : p9.Bounded B M := bp8.setReg h1B
  let p10 := p9.setReg rDR_T2 (2 * bIn + 1)
  have hp10 : (RAMProg.add rDR_T2 rDR_T1 rDR_T2).ExecIn p9 p10 1 B M := by
    have h1 : p9.regs rDR_T2 = 2 * bIn := by simp [p9, p8, RAMState.setReg, Fin.ext_iff]
    have h2 : p9.regs rDR_T1 = 1 := by simp [p9, RAMState.setReg]
    simpa [p10, h1, h2] using execIn_add (a := rDR_T2) (b := rDR_T1) (dst := rDR_T2) bp9
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bp10 : p10.Bounded B M := bp9.setReg (bitsLen_of_lt (by omega))
  let InvPts : ℕ → RAMState 80 → Prop := fun j u =>
    u.Bounded B M ∧ u.regs rDR_Idx = j ∧ u.regs rDR_Lim = 2 * numPts ∧
    u.regs rDR_Cond = (if j < 2 * numPts then 1 else 0) ∧
    u.regs rDR_Par = len ∧ u.regs rDR_Cur = 11 + jobsLen ∧ u.regs rDR_T2 = 2 * bIn + 1 ∧
    u.regs rDR_Ok = (if ((List.range j).all fun i => decide (xs.getD (11 + jobsLen + i) 0 ≤ 2 * bIn + 1)) = true
      then ok0 else 0) ∧
    u.mem = s.mem ∧ u.inp = p10.inp ∧ u.out = p10.out
  have hpts_loop := forLoop_execIn rDR_Idx rDR_Lim rDR_Cond (by decide) (by decide) (by decide)
    (seqList [.add rDR_Cur rDR_Idx rDR_T1, .loadArr rDR_T1 rDR_T1, progDR_andLe rDR_T1 rDR_T2])
    (2 * numPts) 5 B M (by omega) (bitsLen_of_lt (by omega)) InvPts
    (fun j hj u hu => by
      obtain ⟨ubd, uI, uL, uC, uP, uCur, uT2, uOk, uM, uIn, uOu⟩ := hu
      refine ⟨ubd, uI, uL, by simp [uC, hj], ?_⟩
      have haddr_lt : 11 + jobsLen + j < len := by omega
      have hread : memRead u.mem (11 + jobsLen + j) = xs.getD (11 + jobsLen + j) 0 := by
        rw [uM, hMemIn _ haddr_lt, List.getD_eq_getElem _ _ haddr_lt]
      let q1 := u.setReg rDR_T1 (11 + jobsLen + j)
      have hq1_ex : (RAMProg.add rDR_Cur rDR_Idx rDR_T1).ExecIn u q1 1 B M := by
        have hlt : 11 + jobsLen + j < 2 ^ B := by have := hbpB 0 (by decide); omega
        simpa [q1, uCur, uI] using execIn_add (a := rDR_Cur) (b := rDR_Idx) (dst := rDR_T1) ubd
          (by rw [uCur, uI]; exact bitsLen_of_lt hlt)
      have bq1 : q1.Bounded B M := ubd.setReg (bitsLen_of_lt (by have := hbpB 0 (by decide); omega))
      let q2 := q1.setReg rDR_T1 (xs.getD (11 + jobsLen + j) 0)
      have hq2_ex : (RAMProg.loadArr rDR_T1 rDR_T1).ExecIn q1 q2 1 B M := by
        simpa [q2, q1, RAMState.setReg, hread] using execIn_loadArr (addr := rDR_T1) (dst := rDR_T1) bq1
      have bq2 : q2.Bounded B M := (hq2_ex.choose_spec.2.invariants).2.1
      obtain ⟨q3, hq3_ex, bq3, hq3_ok, hq3_o, hq3_m, hq3_i, hq3_ou⟩ := progDR_andLe_execIn rDR_T1 rDR_T2 bq2 (by omega)
      have hq3_ok' : q3.regs rDR_Ok = if xs.getD (11 + jobsLen + j) 0 ≤ 2 * bIn + 1 then u.regs rDR_Ok else 0 := by
        simpa [q2, q1, RAMState.setReg, Fin.ext_iff, uT2] using hq3_ok
      have hj1B : (bitsOfNat (j + 1)).length ≤ B := bitsLen_of_lt (by omega)
      have hiteJ : (bitsOfNat (if j + 1 < 2 * numPts then 1 else 0)).length ≤ B := by
        split_ifs <;> exact bitsLen_of_lt (by omega)
      have hall_succ : ((List.range (j + 1)).all fun i => decide (xs.getD (11 + jobsLen + i) 0 ≤ 2 * bIn + 1)) =
          (((List.range j).all fun i => decide (xs.getD (11 + jobsLen + i) 0 ≤ 2 * bIn + 1)) &&
            decide (xs.getD (11 + jobsLen + j) 0 ≤ 2 * bIn + 1)) := by
        rw [List.range_succ, List.all_append]; simp
      refine ⟨q3, (hq1_ex.seq (hq2_ex.seq hq3_ex)).mono (by omega) le_rfl le_rfl, bq3,
        by rw [hq3_o rDR_Idx (by decide) (by decide)]; simp [q2, q1, RAMState.setReg, Fin.ext_iff, uI],
        by rw [hq3_o rDR_Lim (by decide) (by decide)]; simp [q2, q1, RAMState.setReg, Fin.ext_iff, uL], ?_⟩
      exact ⟨((bq3.setReg h1B).setReg hj1B).setReg hiteJ,
        by simp [RAMState.setReg, Fin.ext_iff],
        by simp [RAMState.setReg, Fin.ext_iff, hq3_o rDR_Lim (by decide) (by decide), q2, q1, uL],
        by simp [RAMState.setReg],
        by simp [RAMState.setReg, Fin.ext_iff, hq3_o rDR_Par (by decide) (by decide), q2, q1, uP],
        by simp [RAMState.setReg, Fin.ext_iff, hq3_o rDR_Cur (by decide) (by decide), q2, q1, uCur],
        by simp [RAMState.setReg, Fin.ext_iff, hq3_o rDR_T2 (by decide) (by decide), q2, q1, uT2],
        by simp only [RAMState.setReg, Function.update_of_ne (by decide : rDR_Ok ≠ rDR_Cond),
             Function.update_of_ne (by decide : rDR_Ok ≠ rDR_Idx), hq3_ok', uOk, hall_succ]
           cases ((List.range j).all fun i => decide (xs.getD (11 + jobsLen + i) 0 ≤ 2 * bIn + 1)) <;>
           by_cases hle : xs.getD (11 + jobsLen + j) 0 ≤ 2 * bIn + 1 <;> simp,
        hq3_m.trans uM, hq3_i.trans uIn, hq3_ou.trans uOu⟩)
    (fun u hu => ⟨hu.1, by simp [hu.2.2.2.1]⟩)
    bp10 (by simp [p10, p9, p8, RAMState.setReg, Fin.ext_iff, hp7_o rDR_Lim (by decide) (by decide), p6])
    (by
      have h0B : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
      have hite0 : (bitsOfNat (if 0 < 2 * numPts then 1 else 0)).length ≤ B := by
        split_ifs <;> exact bitsLen_of_lt (by omega)
      exact ⟨(bp10.setReg h0B).setReg hite0,
        by simp [RAMState.setReg, Fin.ext_iff],
        by simp [p10, p9, p8, RAMState.setReg, Fin.ext_iff, hp7_o rDR_Lim (by decide) (by decide), p6],
        by simp [RAMState.setReg],
        by simp [p10, p9, p8, RAMState.setReg, Fin.ext_iff, hp7_o rDR_Par (by decide) (by decide), hp6_par],
        by simp [p10, p9, p8, RAMState.setReg, Fin.ext_iff, hp7_o rDR_Cur (by decide) (by decide), p6, p5,
          hp4_o rDR_Cur (by decide) (by decide), p3],
        by simp [p10, RAMState.setReg, Fin.ext_iff],
        by simp [p10, p9, p8, RAMState.setReg, Fin.ext_iff, hp7_o rDR_Ok (by decide) (by decide), p6, p5,
          hp4_o rDR_Ok (by decide) (by decide), p3, p2, hp1_o rDR_Ok (by decide) (by decide), hOk],
        hp7_m.trans hp6_m, rfl, rfl⟩)
  obtain ⟨p11, ⟨bp11, _, _, _, hp11_par, _, _, hp11_ok, hp11_m, hp11_in, hp11_ou⟩, hp11_ex⟩ := hpts_loop
  have hch := hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq (hp7.seq (hp8.seq (hp9.seq (hp10.seq hp11_ex)))))))))
  exact ⟨p11, hch.mono (by omega) le_rfl le_rfl, bp11, hp11_m, hp11_par, hp11_ok,
    hp11_in.trans (hp7_i.trans (hp4_i.trans hp1_i)),
    hp11_ou.trans (hp7_ou.trans (hp4_ou.trans hp1_ou))⟩

private theorem progDR_hdrGuarded_execIn (c_t_g c_t0_g : ℕ)
    {L_in bJobs bIn nS q t h aZ bZ N numPts numJobs jobsLen B M : ℕ}
    {xs : List ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B)
    (hlen_L : xs.length ≤ L_in)
    (hbIn_L : bIn ≤ L_in) (hnS_L : nS ≤ L_in) (hq_L : q ≤ L_in) (hP_L : numPts ≤ L_in)
    (hlen_eq : xs.length = 11 + jobsLen + 2 * numPts)
    (hB_val : 4 * (L_in + 1) ^ 3 + c_t_g * (L_in + 3) + c_t0_g + 64 < 2 ^ B)
    (hPar : s.regs rDR_Par = xs.length) (hOk : s.regs rDR_Ok = 1)
    (hHdr : DRHeaderAt s.mem xs.length bJobs xs.length bIn nS q t h aZ bZ N numPts numJobs jobsLen)
    (hMemIn : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j]) :
    let okG : Prop :=
      N = nS * tileSize q ∧ t ≤ dwGuardT c_t_g c_t0_g bIn ∧
      ((List.range (2 * numPts)).all fun j => decide (xs.getD (11 + jobsLen + j) 0 ≤ 2 * bIn + 1)) = true
    ∃ s' : RAMState 80,
      (progDR_hdrGuarded c_t_g c_t0_g).ExecIn s s' (25 * L_in + 120) B M ∧
      s'.Bounded B M ∧ s'.mem = s.mem ∧ s'.regs rDR_Par = xs.length ∧
      s'.regs rDR_Ok = (if okG then 1 else 0) ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  classical
  intro okG
  obtain ⟨s1, hs1, bs1, h1m, h1par, h1ok, h1i, h1o⟩ :=
    progDR_hdrCheckN_execIn hs_bd hB hlen_L hnS_L hq_L (by omega) hPar hOk hHdr
  obtain ⟨s2, hs2, bs2, h2m, h2par, h2ok, h2i, h2o⟩ :=
    progDR_hdrCheckT_execIn c_t_g c_t0_g bs1 hB hlen_L hbIn_L hB_val h1par h1ok (by rw [h1m]; exact hHdr)
  obtain ⟨s3, hs3, bs3, h3m, h3par, h3ok, h3i, h3o⟩ :=
    progDR_hdrCheckPts_execIn bs2 hB hlen_L hbIn_L hP_L hlen_eq (by omega) h2par h2ok
      (by rw [h2m, h1m]; exact hHdr) (fun j hj => by rw [h2m, h1m]; exact hMemIn j hj)
  have hok_eq : s3.regs rDR_Ok = if okG then 1 else 0 := by
    rw [h3ok]; simp only [ite_and_ok]
    exact ite_eq_ite_of_iff 1 0 (by dsimp only [okG]; exact and_assoc)
  exact ⟨s3, (hs1.seq (hs2.seq hs3)).mono (by omega) le_rfl le_rfl, bs3,
    h3m.trans (h2m.trans h1m), h3par, hok_eq, h3i.trans (h2i.trans h1i), h3o.trans (h2o.trans h1o)⟩

/-- Stage 2B Step 1: Validate input header (`11 ≤ len`, all bounds, `N = nS * tileSize q`,
    `t ≤ dwGuardT c_t_g c_t0_g bIn`) and all `2 * numPts` point words `≤ 2 * bIn + 1`, storing
    `(bJobs, len, bIn, nS, q, t, h, aZ, bZ, N, numPts, numJobs, jobsLen)` into `par[0..12]`
    and setting `rDR_Ok := 1` iff valid.
    Entry: `emb32_80_dr (uReg 0) = bJobs`, `emb32_80_dr (uReg 1) = len`, `rDR_Par = len`. -/
def progDR_validateHeaderAndPts (c_t_g c_t0_g g_inv : ℕ) : RAMProg 80 :=
  seqList [
    .setConst rDR_Ok 1,
    progDR_storePar pBJobs (emb32_80_dr (uReg 0)),
    progDR_storePar pLen (emb32_80_dr (uReg 1)),
    .setConst rDR_T1 11,
    progDR_andLe rDR_T1 (emb32_80_dr (uReg 1)),
    .ifNz rDR_Ok (seqList [
      .setConst rDR_Lim 11,
      forLoop rDR_Idx rDR_Lim rDR_Cond (seqList [
        .loadArr rDR_Idx rDR_T1,
        .setConst rDR_T2 2,
        .add rDR_Par rDR_T2 rDR_T2,
        .add rDR_T2 rDR_Idx rDR_T2,
        .storeArr rDR_T2 rDR_T1
      ]),
      progDR_hdrBasic g_inv,
      .ifNz rDR_Ok (progDR_hdrGuarded c_t_g c_t0_g) .skip
    ]) .skip
  ]

/-- Stage 2B Step 1 execution spec: exact equivalence with all header + points guards of `dwRunStageRaw`! -/
theorem progDR_validateHeaderAndPts_execIn (c_t_g c_t0_g g_inv : ℕ)
    {L_in bJobs B M : ℕ} {xs : List ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B)
    (hb_L : bJobs ≤ L_in) (hlen_L : xs.length ≤ L_in)
    (hxs_lt : ∀ x ∈ xs, x < 2 ^ (L_in / 2))
    (hB_val : 4 * (L_in + 1) ^ 3 + 3 * (2 ^ (L_in / 2)) + c_t_g * (L_in + 3) + c_t0_g + g_inv + 64 < 2 ^ B)
    (hM_val : xs.length + 48 ≤ M)
    (hR0 : s.regs (emb32_80_dr (uReg 0)) = bJobs)
    (hR1 : s.regs (emb32_80_dr (uReg 1)) = xs.length)
    (hPar : s.regs rDR_Par = xs.length)
    (hMemIn : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j]) :
    let okHdr : Prop :=
      11 ≤ xs.length ∧
      let bIn := xs.getD 0 0; let nS := xs.getD 1 0; let q := xs.getD 2 0
      let t := xs.getD 3 0; let h := xs.getD 4 0; let aZ := xs.getD 5 0
      let bZ := xs.getD 6 0; let N := xs.getD 7 0; let numPts := xs.getD 8 0
      let jobsLen := xs.getD 10 0
      xs.length = 11 + jobsLen + 2 * numPts ∧
      1 ≤ g_inv ∧ bIn ≤ bJobs ∧ 1 ≤ nS ∧ 1 ≤ q ∧ 12 ≤ t ∧ 3 * h ≤ t ∧
      N = nS * tileSize q ∧ N ≤ bIn ∧ numPts ≤ bIn ∧ aZ ≤ bIn ∧ bZ ≤ bIn ∧
      t ≤ dwGuardT c_t_g c_t0_g bIn ∧
      ((List.range (2 * numPts)).all fun j => decide (xs.getD (11 + jobsLen + j) 0 ≤ 2 * bIn + 1)) = true
    ∃ s' : RAMState 80,
      (progDR_validateHeaderAndPts c_t_g c_t0_g g_inv).ExecIn s s' (25 * L_in + 380) B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Par = xs.length ∧
      s'.regs rDR_Ok = (if okHdr then 1 else 0) ∧
      (okHdr → DRHeaderAt s'.mem xs.length bJobs xs.length
        (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) (xs.getD 3 0) (xs.getD 4 0)
        (xs.getD 5 0) (xs.getD 6 0) (xs.getD 7 0) (xs.getD 8 0) (xs.getD 9 0) (xs.getD 10 0)) ∧
      (∀ addr, addr < xs.length ∨ xs.length + 13 ≤ addr → memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  classical
  intro okHdr
  set len := xs.length
  have hpowB : 64 < 2 ^ B := by
    have : 2 ^ 16 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
  have h2B : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by omega)
  have h11B : (bitsOfNat 11).length ≤ B := bitsLen_of_lt (by omega)
  have hbpB : ∀ off ≤ 48, len + off < 2 ^ B := fun off hoff => by
    have hL3 : L_in ≤ (L_in + 1) ^ 3 := by
      calc L_in ≤ L_in + 1 := by omega
        _ = (L_in + 1) ^ 1 := (pow_one _).symm
        _ ≤ (L_in + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  -- Prologue: `rDR_Ok := 1`, store `pBJobs`, `pLen`, check `11 ≤ len`
  let s1 := s.setReg rDR_Ok 1
  have hs1 : (RAMProg.setConst rDR_Ok 1).ExecIn s s1 1 B M := execIn_setConst hs_bd h1B
  have bs1 : s1.Bounded B M := hs_bd.setReg h1B
  obtain ⟨s2, hs2, bs2, hm2_0, hm2_ag, hr2_o, hi2, ho2⟩ :=
    progDR_storePar_execIn pBJobs (emb32_80_dr (uReg 0)) (by decide) bs1
      (by simp [s1, RAMState.setReg, Fin.ext_iff, hPar]) (hbpB pBJobs (by decide)) (by dsimp only [pBJobs]; omega)
  have hm2_0' : memRead s2.mem (len + pBJobs) = bJobs := by
    rw [hm2_0]; simp [s1, RAMState.setReg, Function.update_of_ne (by decide : emb32_80_dr (uReg 0) ≠ rDR_Ok), hR0]
  obtain ⟨s3, hs3, bs3, hm3_1, hm3_ag, hr3_o, hi3, ho3⟩ :=
    progDR_storePar_execIn pLen (emb32_80_dr (uReg 1)) (by decide) bs2
      (by rw [hr2_o rDR_Par (by decide)]; simp [s1, RAMState.setReg, Fin.ext_iff, hPar])
      (hbpB pLen (by decide)) (by dsimp only [pLen]; omega)
  have hm3_1' : memRead s3.mem (len + pLen) = len := by
    rw [hm3_1, hr2_o (emb32_80_dr (uReg 1)) (by decide)]
    simp [s1, RAMState.setReg, Function.update_of_ne (by decide : emb32_80_dr (uReg 1) ≠ rDR_Ok), hR1]
  let s4 := s3.setReg rDR_T1 11
  have hs4 : (RAMProg.setConst rDR_T1 11).ExecIn s3 s4 1 B M := execIn_setConst bs3 h11B
  have bs4 : s4.Bounded B M := bs3.setReg h11B
  obtain ⟨s5, hs5, bs5, h5_ok, h5_o, h5_m, h5_i, h5_o'⟩ :=
    progDR_andLe_execIn rDR_T1 (emb32_80_dr (uReg 1)) bs4 (by omega)
  have h5_ok' : s5.regs rDR_Ok = if 11 ≤ len then 1 else 0 := by
    have h4_1 : s4.regs (emb32_80_dr (uReg 1)) = len := by
      simp only [s4, RAMState.setReg, Function.update_of_ne (by decide : emb32_80_dr (uReg 1) ≠ rDR_T1)]
      rw [hr3_o (emb32_80_dr (uReg 1)) (by decide), hr2_o (emb32_80_dr (uReg 1)) (by decide)]
      simp [s1, RAMState.setReg, Function.update_of_ne (by decide : emb32_80_dr (uReg 1) ≠ rDR_Ok), hR1]
    have h4_Ok : s4.regs rDR_Ok = 1 := by
      simp only [s4, RAMState.setReg, Function.update_of_ne (by decide : rDR_Ok ≠ rDR_T1)]
      rw [hr3_o rDR_Ok (by decide), hr2_o rDR_Ok (by decide)]
      simp [s1, RAMState.setReg]
    rw [h5_ok, h4_1, h4_Ok]; simp [s4, RAMState.setReg]
  have h5_par : s5.regs rDR_Par = len := by
    rw [h5_o rDR_Par (by decide) (by decide)]
    simp [s4, RAMState.setReg, Fin.ext_iff, hr3_o rDR_Par (by decide), hr2_o rDR_Par (by decide), s1, hPar]
  have h5_mem_in : ∀ j (hj : j < len), memRead s5.mem j = xs[j] := fun j hj => by
    rw [h5_m]; change memRead s3.mem j = xs[j]
    rw [hm3_ag j (by dsimp only [pLen]; omega), hm2_ag j (by dsimp only [pBJobs]; omega)]; exact hMemIn j hj
  have h5_mem_ag : ∀ addr, addr < len ∨ len + 2 ≤ addr → memRead s5.mem addr = memRead s.mem addr := fun addr h => by
    rw [h5_m]; change memRead s3.mem addr = memRead s.mem addr
    rw [hm3_ag addr (by dsimp only [pLen]; omega), hm2_ag addr (by dsimp only [pBJobs]; omega)]; rfl
  have h5_m0 : memRead s5.mem (len + pBJobs) = bJobs := by
    rw [h5_m]; change memRead s3.mem (len + pBJobs) = bJobs
    rw [hm3_ag (len + pBJobs) (by dsimp only [pBJobs, pLen]; omega)]; exact hm2_0'
  have h5_m1 : memRead s5.mem (len + pLen) = len := by rw [h5_m]; exact hm3_1'
  by_cases h11 : 11 ≤ len
  · have h5_ok1 : s5.regs rDR_Ok = 1 := by simp [h5_ok', h11]
    -- Copy loop `k = 0 .. 10`
    let c0 := s5.setReg rDR_Lim 11
    have hc0 : (RAMProg.setConst rDR_Lim 11).ExecIn s5 c0 1 B M := execIn_setConst bs5 h11B
    have bc0 : c0.Bounded B M := bs5.setReg h11B
    let InvCp : ℕ → RAMState 80 → Prop := fun k u =>
      u.Bounded B M ∧ u.regs rDR_Idx = k ∧ u.regs rDR_Lim = 11 ∧
      u.regs rDR_Cond = (if k < 11 then 1 else 0) ∧
      u.regs rDR_Par = len ∧ u.regs rDR_Ok = 1 ∧
      (∀ j < k, memRead u.mem (len + 2 + j) = xs.getD j 0) ∧
      (∀ addr, addr < len + 2 ∨ len + 2 + k ≤ addr → memRead u.mem addr = memRead s5.mem addr) ∧
      u.inp = s5.inp ∧ u.out = s5.out
    have hcp := forLoop_execIn rDR_Idx rDR_Lim rDR_Cond (by decide) (by decide) (by decide)
      (seqList [.loadArr rDR_Idx rDR_T1, .setConst rDR_T2 2, .add rDR_Par rDR_T2 rDR_T2,
        .add rDR_T2 rDR_Idx rDR_T2, .storeArr rDR_T2 rDR_T1]) 11 5 B M (by omega) h11B InvCp
      (fun k hk u hu => by
        obtain ⟨ubd, uI, uL, uC, uP, uO, uCp, uAg, uIn, uOu⟩ := hu
        refine ⟨ubd, uI, uL, by simp [uC, hk], ?_⟩
        have hk_len : k < len := by omega
        have hread : memRead u.mem k = xs.getD k 0 := by
          rw [uAg k (Or.inl (by omega)), h5_mem_in k hk_len, List.getD_eq_getElem _ _ hk_len]
        let t1 := u.setReg rDR_T1 (xs.getD k 0)
        have ht1 : (RAMProg.loadArr rDR_Idx rDR_T1).ExecIn u t1 1 B M := by
          simpa [t1, uI, hread] using execIn_loadArr (addr := rDR_Idx) (dst := rDR_T1) ubd
        have bt1 : t1.Bounded B M := (ht1.choose_spec.2.invariants).2.1
        let t2 := t1.setReg rDR_T2 2
        have ht2 : (RAMProg.setConst rDR_T2 2).ExecIn t1 t2 1 B M := execIn_setConst bt1 h2B
        have bt2 : t2.Bounded B M := bt1.setReg h2B
        let t3 := t2.setReg rDR_T2 (len + 2)
        have ht3 : (RAMProg.add rDR_Par rDR_T2 rDR_T2).ExecIn t2 t3 1 B M := by
          simpa [t3, t2, t1, RAMState.setReg, Fin.ext_iff, uP] using
            execIn_add (a := rDR_Par) (b := rDR_T2) (dst := rDR_T2) bt2
              (by simp [t2, t1, RAMState.setReg, Fin.ext_iff, uP]; exact bitsLen_of_lt (hbpB 2 (by omega)))
        have bt3 : t3.Bounded B M := bt2.setReg (bitsLen_of_lt (hbpB 2 (by omega)))
        let t4 := t3.setReg rDR_T2 (len + 2 + k)
        have hlen2k : len + 2 + k < 2 ^ B := by have := hbpB (2 + k) (by omega); omega
        have ht4 : (RAMProg.add rDR_T2 rDR_Idx rDR_T2).ExecIn t3 t4 1 B M := by
          simpa [t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uI] using
            execIn_add (a := rDR_T2) (b := rDR_Idx) (dst := rDR_T2) bt3
              (by simp [t3, t2, t1, RAMState.setReg, Fin.ext_iff, uI]; exact bitsLen_of_lt hlen2k)
        have bt4 : t4.Bounded B M := bt3.setReg (bitsLen_of_lt hlen2k)
        let t5 : RAMState 80 := { t4 with mem := memWrite t4.mem (len + 2 + k) (xs.getD k 0) }
        have ht5 : (RAMProg.storeArr rDR_T2 rDR_T1).ExecIn t4 t5 1 B M := by
          have h4T1 : t4.regs rDR_T1 = xs.getD k 0 := by simp [t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff]
          have h4T2 : t4.regs rDR_T2 = len + 2 + k := by simp [t4, RAMState.setReg]
          have h := execIn_storeArr (addr := rDR_T2) (val := rDR_T1) bt4 (by rw [h4T2]; omega)
          rw [h4T1, h4T2] at h; exact h
        have bt5 : t5.Bounded B M := (ht5.choose_spec.2.invariants).2.1
        have hk1B : (bitsOfNat (k + 1)).length ≤ B := bitsLen_of_lt (by omega)
        have hiteB : (bitsOfNat (if k + 1 < 11 then 1 else 0)).length ≤ B := by
          split_ifs <;> exact bitsLen_of_lt (by omega)
        refine ⟨t5, (ht1.seq (ht2.seq (ht3.seq (ht4.seq ht5)))).mono (by omega) le_rfl le_rfl, bt5,
          by change t4.regs rDR_Idx = k; simp [t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uI],
          by change t4.regs rDR_Lim = 11; simp [t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uL], ?_⟩
        exact ⟨((bt5.setReg h1B).setReg hk1B).setReg hiteB,
          by simp [RAMState.setReg, Fin.ext_iff],
          by simp [t5, t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uL],
          by simp [RAMState.setReg],
          by simp [t5, t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uP],
          by simp [t5, t4, t3, t2, t1, RAMState.setReg, Fin.ext_iff, uO],
          fun j hj => by
            change memRead (memWrite u.mem (len + 2 + k) (xs.getD k 0)) (len + 2 + j) = xs.getD j 0
            rw [memRead_memWrite]
            by_cases hjk : j = k
            · subst hjk; simp
            · simp [hjk, uCp j (by omega)],
          fun addr ha => by
            change memRead (memWrite u.mem (len + 2 + k) (xs.getD k 0)) addr = memRead s5.mem addr
            rw [memRead_memWrite, ite_eq_right_iff.mpr (fun h => by omega)]
            exact uAg addr (by omega),
          uIn, uOu⟩)
      (fun u hu => ⟨hu.1, by simp [hu.2.2.2.1]⟩)
      bc0 (by simp [c0, RAMState.setReg])
      (by
        have h0B : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
        exact ⟨(bc0.setReg h0B).setReg h1B, by simp [RAMState.setReg, Fin.ext_iff],
          by simp [c0, RAMState.setReg, Fin.ext_iff], by simp [RAMState.setReg],
          by simp [c0, RAMState.setReg, Fin.ext_iff, h5_par],
          by simp [c0, RAMState.setReg, Fin.ext_iff, h5_ok1],
          fun j hj => by omega, fun addr _ => rfl, rfl, rfl⟩)
    obtain ⟨c1, ⟨bc1, _, _, _, hc1_par, hc1_ok, hc1_cp, hc1_ag, hc1_in, hc1_ou⟩, hc1_ex⟩ := hcp
    set bIn := xs.getD 0 0; set nS := xs.getD 1 0; set q := xs.getD 2 0
    set t := xs.getD 3 0; set h := xs.getD 4 0; set aZ := xs.getD 5 0
    set bZ := xs.getD 6 0; set N := xs.getD 7 0; set numPts := xs.getD 8 0
    set numJobs := xs.getD 9 0; set jobsLen := xs.getD 10 0
    have hHdr : DRHeaderAt c1.mem len bJobs len bIn nS q t h aZ bZ N numPts numJobs jobsLen :=
      ⟨by rw [hc1_ag (len + pBJobs) (Or.inl (by dsimp only [pBJobs]; omega))]; exact h5_m0,
       by rw [hc1_ag (len + pLen) (Or.inl (by dsimp only [pLen]; omega))]; exact h5_m1,
       hc1_cp 0 (by omega), hc1_cp 1 (by omega), hc1_cp 2 (by omega), hc1_cp 3 (by omega),
       hc1_cp 4 (by omega), hc1_cp 5 (by omega), hc1_cp 6 (by omega), hc1_cp 7 (by omega),
       hc1_cp 8 (by omega), hc1_cp 9 (by omega), hc1_cp 10 (by omega)⟩
    have hx_lt_half : ∀ i < 11, xs.getD i 0 < 2 ^ (L_in / 2) := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hxs_lt _ (List.getElem_mem _)
    have hh_lt : h < 2 ^ (L_in / 2) := hx_lt_half 4 (by omega)
    have hpts_lt : numPts < 2 ^ (L_in / 2) := hx_lt_half 8 (by omega)
    have hjl_lt : jobsLen < 2 ^ (L_in / 2) := hx_lt_half 10 (by omega)
    obtain ⟨g1, hg1_ex, bg1, hg1_m, hg1_par, hg1_ok, hg1_in, hg1_ou⟩ :=
      progDR_hdrBasic_execIn g_inv bc1 hB hc1_par hc1_ok hHdr (hbpB 48 (by omega))
        (by omega) (by omega) (by omega)
    let okBasic : Prop :=
      1 ≤ g_inv ∧ bIn ≤ bJobs ∧ 1 ≤ nS ∧ 1 ≤ q ∧ 12 ≤ t ∧ 3 * h ≤ t ∧
      N ≤ bIn ∧ nS ≤ bIn ∧ q ≤ bIn ∧ numPts ≤ bIn ∧ aZ ≤ bIn ∧ bZ ≤ bIn ∧
      len = 11 + jobsLen + 2 * numPts
    have hg2_ex : ∃ g2 : RAMState 80,
        (RAMProg.ifNz rDR_Ok (progDR_hdrGuarded c_t_g c_t0_g) .skip).ExecIn g1 g2 (25 * L_in + 122) B M ∧
        g2.Bounded B M ∧ g2.mem = c1.mem ∧ g2.regs rDR_Par = len ∧
        g2.regs rDR_Ok = (if okHdr then 1 else 0) ∧ g2.inp = g1.inp ∧ g2.out = g1.out := by
      by_cases hbas : okBasic
      · have ⟨hg1', hbIn_bJ, hnS1, hq1, ht12, hh3, hN_bIn, hnS_bIn, hq_bIn, hP_bIn, haZ_bIn, hbZ_bIn, hlen_eq⟩ := hbas
        have hbIn_L : bIn ≤ L_in := le_trans hbIn_bJ hb_L
        have hg1_ok1 : g1.regs rDR_Ok = 1 := by simp [hg1_ok, okBasic, hbas]
        obtain ⟨g2, hg2, bg2, hg2_m, hg2_par, hg2_ok, hg2_in, hg2_ou⟩ :=
          progDR_hdrGuarded_execIn c_t_g c_t0_g bg1 hB hlen_L hbIn_L
            (le_trans hnS_bIn hbIn_L) (le_trans hq_bIn hbIn_L) (le_trans hP_bIn hbIn_L) hlen_eq
            (by omega) hg1_par hg1_ok1 (by rw [hg1_m]; exact hHdr)
            (fun j hj => by rw [hg1_m, hc1_ag j (Or.inl (by omega))]; exact h5_mem_in j hj)
        have hif := execIn_ifNz_true (cond := rDR_Ok) (els := .skip) (by rw [hg1_ok1]; omega) hg2
        have hok_eq : g2.regs rDR_Ok = if okHdr then 1 else 0 := by
          rw [hg2_ok]
          exact ite_eq_ite_of_iff 1 0 (by dsimp only [okHdr]; tauto)
        exact ⟨g2, hif.mono (by omega) le_rfl le_rfl, bg2, hg2_m.trans hg1_m, hg2_par, hok_eq, hg2_in, hg2_ou⟩
      · have hg1_ok0 : g1.regs rDR_Ok = 0 := by simp [hg1_ok, okBasic, hbas]
        have hnot_hdr : ¬ okHdr := by
          intro hH; apply hbas
          obtain ⟨_, hlen', hg1', hbIn', hnS', hq', ht', hh', hNeq, hNle, hPle, haZ', hbZ', _, _⟩ := hH
          have hq_le_N : q ≤ N := by
            have := tileSize_ge_self q hq'
            calc q ≤ 1 * tileSize q := by omega
              _ ≤ nS * tileSize q := Nat.mul_le_mul_right _ hnS'
              _ = N := hNeq.symm
          have hnS_le_N : nS ≤ N := by
            have := tileSize_pos q hq'
            calc nS = nS * 1 := (Nat.mul_one _).symm
              _ ≤ nS * tileSize q := Nat.mul_le_mul_left _ this
              _ = N := hNeq.symm
          exact ⟨hg1', hbIn', hnS', hq', ht', hh', hNle, le_trans hnS_le_N hNle, le_trans hq_le_N hNle,
            hPle, haZ', hbZ', hlen'⟩
        have hif := execIn_ifNz_false (cond := rDR_Ok) (thn := progDR_hdrGuarded c_t_g c_t0_g) hg1_ok0 (execIn_skip bg1)
        exact ⟨g1, hif.mono (by omega) le_rfl le_rfl, bg1, hg1_m, hg1_par, by simp [hg1_ok0, hnot_hdr], rfl, rfl⟩
    obtain ⟨g2, hg2_ex', bg2, hg2_m, hg2_par, hg2_ok, hg2_in, hg2_ou⟩ := hg2_ex
    have hch1 := hc0.seq (hc1_ex.seq (hg1_ex.seq hg2_ex'))
    have hif1 := execIn_ifNz_true (cond := rDR_Ok) (els := .skip) (by rw [h5_ok1]; omega) hch1
    refine ⟨g2, (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq hif1))))).mono (by omega) le_rfl le_rfl,
      bg2, hg2_par, hg2_ok, fun _ => by rw [hg2_m]; exact hHdr,
      fun addr haddr => by
        rw [hg2_m]
        rcases haddr with hlt | hge
        · rw [hc1_ag addr (Or.inl (by omega)), h5_mem_ag addr (Or.inl hlt)]
        · rw [hc1_ag addr (Or.inr (by omega)), h5_mem_ag addr (Or.inr (by omega))],
      hg2_in.trans (hg1_in.trans (hc1_in.trans (h5_i.trans (hi3.trans hi2)))),
      hg2_ou.trans (hg1_ou.trans (hc1_ou.trans (h5_o'.trans (ho3.trans ho2))))⟩
  · have h5_ok0 : s5.regs rDR_Ok = 0 := by simp [h5_ok', h11]
    have hnot_hdr : ¬ okHdr := fun hH => h11 hH.1
    exact ⟨s5, (hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq
        (execIn_ifNz_false (cond := rDR_Ok) h5_ok0 (execIn_skip bs5))))))).mono (by omega) le_rfl le_rfl,
      bs5, h5_par, by simp [h5_ok0, hnot_hdr], fun hH => absurd hH hnot_hdr,
      fun addr haddr => h5_mem_ag addr (by omega),
      h5_i.trans (hi3.trans hi2), h5_o'.trans (ho3.trans ho2)⟩

/-! ## Section 4: Schedule & Memory-Layout Computer (`progDR_computeSchedule`) -/

-- Dedicated scratch registers `40..55` for `progDR_computeSchedule` (untouched by `0..27` and `rDR_T1..T4`)
abbrev rS_L : Fin 80 := 40
abbrev rS_MaxDiam : Fin 80 := 41
abbrev rS_MaxQ : Fin 80 := 42
abbrev rS_MaxWt : Fin 80 := 43
abbrev rS_BAcc : Fin 80 := 44
abbrev rS_M : Fin 80 := 45
abbrev rS_P : Fin 80 := 46
abbrev rS_Kgp : Fin 80 := 47
abbrev rS_Kgb : Fin 80 := 48
abbrev rS_BProj : Fin 80 := 49
abbrev rS_Sb : Fin 80 := 50
abbrev rS_Sp : Fin 80 := 51
abbrev rS_LPrec : Fin 80 := 52
abbrev rS_PowL : Fin 80 := 53
abbrev rS_MaxD2 : Fin 80 := 54
abbrev rS_Addr : Fin 80 := 55

private lemma encInt_natCast_eq (n : ℕ) : encInt (n : ℤ) = 2 * n := by
  unfold encInt; simp

private lemma encInt_neg99_pow2 (L : ℕ) :
    encInt ((-99 : ℤ) * (2 : ℤ) ^ L) = 198 * 2 ^ L + 1 := by
  have hpos : (0 : ℤ) < (2 : ℤ) ^ L := by positivity
  have hneg : (-99 : ℤ) * (2 : ℤ) ^ L < 0 := by linarith
  have hnot : ¬ (0 : ℤ) ≤ (-99 : ℤ) * (2 : ℤ) ^ L := not_le.mpr hneg
  have habs : ((-99 : ℤ) * (2 : ℤ) ^ L).natAbs = 99 * 2 ^ L := by
    rw [Int.natAbs_mul, show (-99 : ℤ).natAbs = 99 by decide, Int.natAbs_pow]; simp
  unfold encInt
  simp only [hnot, ↓reduceIte, habs]
  omega

private lemma encInt_pos1_pow2 (L : ℕ) :
    encInt ((1 : ℤ) * (2 : ℤ) ^ L) = 2 * 2 ^ L := by
  rw [one_mul]
  exact_mod_cast encInt_natCast_eq (2 ^ L)

private lemma pow2_two_mul_add_succ (L k : ℕ) :
    2 ^ (2 * L + k + 1) = (2 ^ L * 2 ^ L) * 2 ^ (k + 1) := by
  rw [← pow_add, ← pow_add]; congr 1; omega

/-- Subprogram 2A: Compute & store `par[13..19]` (`L, maxDiam, maxQ, maxWt, B_acc, B_denom, denom`),
    leaving `rS_L, rS_MaxDiam, rS_MaxQ, rS_MaxWt, rS_BAcc` populated. -/
def progDR_schedPart1 (k_cut c_B c_B0 c_den c_den0 : ℕ) : RAMProg 80 :=
  seqList [
    -- `L := 8 * t + 2`
    seqList [
      progDR_loadPar pT rDR_T1, .setConst rDR_T2 8, .mul rDR_T2 rDR_T1 rDR_T1,
      .setConst rDR_T2 2, .add rDR_T1 rDR_T2 rS_L, progDR_storePar pL rS_L
    ],
    -- `maxDiam := dwMaxDiamonds L h k_cut`, `maxQ`, `maxWt`
    seqList [
      progDR_loadPar pH rDR_T1, .setConst rDR_T2 3, .mul rDR_T2 rDR_T1 rDR_T1,
      .add rS_L rDR_T1 rDR_T1, .setConst rDR_T2 1, .add rDR_T1 rDR_T2 rDR_T3,
      .setConst rDR_T2 2, .div rS_L rDR_T2 rDR_T1, .setConst rDR_T2 4, .mul rDR_T2 rDR_T1 rDR_T1,
      .add rDR_T3 rDR_T1 rDR_T1, .setConst rDR_T2 (3 * (k_cut + 1)), .mul rDR_T2 rDR_T3 rDR_T2,
      progDR_max rDR_T1 rDR_T2 rS_MaxDiam, progDR_storePar pMaxDiam rS_MaxDiam,
      .setConst rDR_T1 4, .mul rDR_T1 rS_MaxDiam rDR_T1, .setConst rDR_T2 (max 2 (k_cut + 1)),
      .add rDR_T2 rDR_T1 rS_MaxQ, progDR_storePar pMaxQ rS_MaxQ,
      .setConst rDR_T1 104, .mul rDR_T1 rS_MaxDiam rDR_T1, .setConst rDR_T2 (max 5 (3 * (k_cut + 1))),
      .add rDR_T1 rDR_T2 rS_MaxWt, progDR_storePar pMaxWt rS_MaxWt
    ],
    -- `B_acc := dwParamBAcc c_B c_B0 N aZ bZ`
    seqList [
      progDR_loadPar pN rDR_T1, progDR_loadPar pAZ rDR_T2, .add rDR_T1 rDR_T2 rDR_T1,
      progDR_loadPar pBZ rDR_T2, .add rDR_T1 rDR_T2 rDR_T1, .setConst rDR_T2 2, .add rDR_T1 rDR_T2 rDR_T1,
      progDR_log2 rDR_T1 rDR_T1, .setConst rDR_T2 1, .add rDR_T1 rDR_T2 rDR_T1,
      .setConst rDR_T2 c_B, .mul rDR_T2 rDR_T1 rDR_T1, .setConst rDR_T2 c_B0,
      .add rDR_T1 rDR_T2 rS_BAcc, progDR_storePar pBAcc rS_BAcc
    ],
    -- `B_denom := dwParamBDenom c_den c_den0 N`, `denom := 2 ^ B_denom`
    seqList [
      progDR_loadPar pN rDR_T1, .setConst rDR_T2 2, .add rDR_T1 rDR_T2 rDR_T1,
      progDR_log2 rDR_T1 rDR_T1, .setConst rDR_T2 1, .add rDR_T1 rDR_T2 rDR_T1,
      .setConst rDR_T2 c_den, .mul rDR_T2 rDR_T1 rDR_T1, .setConst rDR_T2 c_den0,
      .add rDR_T1 rDR_T2 rDR_T1, progDR_storePar pBDenom rDR_T1,
      progDR_pow2 rDR_T1 rDR_T1, progDR_storePar pDenom rDR_T1
    ]
  ]

private theorem progDR_schedPart1_execIn (k_cut c_B c_B0 c_den c_den0 : ℕ)
    {bp bJobs len bIn nS q t h aZ bZ N numPts numJobs jobsLen B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B) (hPar : s.regs rDR_Par = bp)
    (hHdr : DRHeaderAt s.mem bp bJobs len bIn nS q t h aZ bZ N numPts numJobs jobsLen)
    (hM_val : bp + 48 ≤ M)
    (hB_val :
      bp + 48 + dwMaxBondsWt (8 * t + 2) h k_cut + (N + aZ + bZ + 2) +
        dwParamBAcc c_B c_B0 N aZ bZ + 2 ^ dwParamBDenom c_den c_den0 N +
        c_B + c_B0 + c_den + c_den0 + 128 < 2 ^ B) :
    let L := 8 * t + 2
    let maxDiam := dwMaxDiamonds L h k_cut
    let maxQ := dwMaxQubits L h k_cut
    let maxWt := dwMaxBondsWt L h k_cut
    let B_acc := dwParamBAcc c_B c_B0 N aZ bZ
    let B_denom := dwParamBDenom c_den c_den0 N
    ∃ s' : RAMState 80,
      (progDR_schedPart1 k_cut c_B c_B0 c_den c_den0).ExecIn s s'
        (4 * (N + aZ + bZ) + 4 * N + 5 * B_denom + 150) B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Par = bp ∧
      s'.regs rS_L = L ∧ s'.regs rS_MaxDiam = maxDiam ∧ s'.regs rS_MaxQ = maxQ ∧
      s'.regs rS_MaxWt = maxWt ∧ s'.regs rS_BAcc = B_acc ∧
      memRead s'.mem (bp + pL) = L ∧
      memRead s'.mem (bp + pMaxDiam) = maxDiam ∧
      memRead s'.mem (bp + pMaxQ) = maxQ ∧
      memRead s'.mem (bp + pMaxWt) = maxWt ∧
      memRead s'.mem (bp + pBAcc) = B_acc ∧
      memRead s'.mem (bp + pBDenom) = B_denom ∧
      memRead s'.mem (bp + pDenom) = 2 ^ B_denom ∧
      (∀ addr, addr < bp + 13 ∨ bp + 20 ≤ addr → memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro L maxDiam maxQ maxWt B_acc B_denom
  change bp + 48 + maxWt + (N + aZ + bZ + 2) + B_acc + 2 ^ B_denom +
      c_B + c_B0 + c_den + c_den0 + 128 < 2 ^ B at hB_val
  have h2den_pos : 1 ≤ 2 ^ B_denom := Nat.one_le_two_pow
  have hpowB : 128 < 2 ^ B := by
    have : 2 ^ 16 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega
  have hbpB : ∀ off ≤ 48, bp + off < 2 ^ B := fun off hoff => by omega
  have hbpM : ∀ off ≤ 40, bp + off < M := fun off hoff => by omega
  have hL_eq : 8 * t + 2 = L := rfl
  have hL_le_wt : L + 3 * h + 1 + 4 * (L / 2) ≤ maxWt ∧
      3 * (k_cut + 1) * (L + 3 * h + 1) ≤ maxWt ∧
      maxQ ≤ maxWt ∧ maxDiam ≤ maxWt ∧
      max 2 (k_cut + 1) ≤ maxWt ∧ max 5 (3 * (k_cut + 1)) ≤ maxWt := by
    have h1 : L + 3 * h + 1 + 4 * (L / 2) ≤ maxDiam := le_max_left _ _
    have h2 : 3 * (k_cut + 1) * (L + 3 * h + 1) ≤ maxDiam := le_max_right _ _
    have h3 : max 2 (k_cut + 1) ≤ max 5 (3 * (k_cut + 1)) := by omega
    dsimp only [maxWt, maxQ, dwMaxBondsWt, dwMaxQubits]
    omega
  have hBden_lt : B_denom < 2 ^ B_denom := Nat.lt_two_pow_self
  have hlog1_le : Nat.log2 (N + aZ + bZ + 2) ≤ N + aZ + bZ + 2 := Nat.log2_le_self _
  have hlog2_le : Nat.log2 (N + 2) ≤ N + 2 := Nat.log2_le_self _
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
  have h2B : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by omega)
  have h3B : (bitsOfNat 3).length ≤ B := bitsLen_of_lt (by omega)
  have h4B : (bitsOfNat 4).length ≤ B := bitsLen_of_lt (by omega)
  have h8B : (bitsOfNat 8).length ≤ B := bitsLen_of_lt (by omega)
  have h104B : (bitsOfNat 104).length ≤ B := bitsLen_of_lt (by omega)
  -- Block 1: `L := 8 * t + 2`
  have hBlk1 : ∃ u1 : RAMState 80,
      (seqList [progDR_loadPar pT rDR_T1, .setConst rDR_T2 8, .mul rDR_T2 rDR_T1 rDR_T1,
        .setConst rDR_T2 2, .add rDR_T1 rDR_T2 rS_L, progDR_storePar pL rS_L]).ExecIn s u1 10 B M ∧
      u1.Bounded B M ∧ u1.regs rDR_Par = bp ∧ u1.regs rS_L = L ∧
      memRead u1.mem (bp + pL) = L ∧
      (∀ addr, addr ≠ bp + pL → memRead u1.mem addr = memRead s.mem addr) ∧
      u1.inp = s.inp ∧ u1.out = s.out := by
    obtain ⟨a1, ha1, ba1, ha1_T1, ha1_o, ha1_m, ha1_i, ha1_ou⟩ :=
      progDR_loadPar_execIn pT rDR_T1 (by decide) hs_bd hPar (hbpB pT (by decide))
    let a2 := a1.setReg rDR_T2 8
    have ha2 : (RAMProg.setConst rDR_T2 8).ExecIn a1 a2 1 B M := execIn_setConst ba1 h8B
    have ba2 : a2.Bounded B M := ba1.setReg h8B
    let a3 := a2.setReg rDR_T1 (8 * t)
    have ha3 : (RAMProg.mul rDR_T2 rDR_T1 rDR_T1).ExecIn a2 a3 1 B M := by
      have h1 : a2.regs rDR_T2 = 8 := by simp [a2, RAMState.setReg]
      have h2 : a2.regs rDR_T1 = t := by simp [a2, RAMState.setReg, Fin.ext_iff, ha1_T1, hHdr.2.2.2.2.2.1]
      simpa [a3, h1, h2] using execIn_mul (a := rDR_T2) (b := rDR_T1) (dst := rDR_T1) ba2
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have ba3 : a3.Bounded B M := ba2.setReg (bitsLen_of_lt (by omega))
    let a4 := a3.setReg rDR_T2 2
    have ha4 : (RAMProg.setConst rDR_T2 2).ExecIn a3 a4 1 B M := execIn_setConst ba3 h2B
    have ba4 : a4.Bounded B M := ba3.setReg h2B
    let a5 := a4.setReg rS_L L
    have ha5 : (RAMProg.add rDR_T1 rDR_T2 rS_L).ExecIn a4 a5 1 B M := by
      have h1 : a4.regs rDR_T1 = 8 * t := by simp [a4, a3, RAMState.setReg, Fin.ext_iff]
      have h2 : a4.regs rDR_T2 = 2 := by simp [a4, RAMState.setReg]
      simpa [a5, h1, h2, L] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rS_L) ba4
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have ba5 : a5.Bounded B M := ba4.setReg (bitsLen_of_lt (by omega))
    have ha5_par : a5.regs rDR_Par = bp := by
      simp [a5, a4, a3, a2, RAMState.setReg, Fin.ext_iff, ha1_o rDR_Par (by decide) (by decide), hPar]
    obtain ⟨a6, ha6, ba6, ha6_m0, ha6_ag, ha6_o, ha6_i, ha6_ou⟩ :=
      progDR_storePar_execIn pL rS_L (by decide) ba5 ha5_par (hbpB pL (by decide)) (hbpM pL (by decide))
    exact ⟨a6, (ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq ha6))))).mono (by decide) le_rfl le_rfl,
      ba6, by rw [ha6_o rDR_Par (by decide), ha5_par],
      by rw [ha6_o rS_L (by decide)]; simp [a5, RAMState.setReg],
      by rw [ha6_m0]; simp [a5, RAMState.setReg],
      fun addr hne => by rw [ha6_ag addr hne]; exact congrArg (fun m => memRead m addr) ha1_m,
      ha6_i.trans ha1_i, ha6_ou.trans ha1_ou⟩
  obtain ⟨u1, hu1_ex, bu1, hu1_par, hu1_L, hu1_mL, hu1_ag, hu1_in, hu1_ou⟩ := hBlk1
  -- Block 2: `maxDiam`, `maxQ`, `maxWt`
  have hBlk2 : ∃ u2 : RAMState 80,
      (seqList [
        progDR_loadPar pH rDR_T1, .setConst rDR_T2 3, .mul rDR_T2 rDR_T1 rDR_T1,
        .add rS_L rDR_T1 rDR_T1, .setConst rDR_T2 1, .add rDR_T1 rDR_T2 rDR_T3,
        .setConst rDR_T2 2, .div rS_L rDR_T2 rDR_T1, .setConst rDR_T2 4, .mul rDR_T2 rDR_T1 rDR_T1,
        .add rDR_T3 rDR_T1 rDR_T1, .setConst rDR_T2 (3 * (k_cut + 1)), .mul rDR_T2 rDR_T3 rDR_T2,
        progDR_max rDR_T1 rDR_T2 rS_MaxDiam, progDR_storePar pMaxDiam rS_MaxDiam,
        .setConst rDR_T1 4, .mul rDR_T1 rS_MaxDiam rDR_T1, .setConst rDR_T2 (max 2 (k_cut + 1)),
        .add rDR_T2 rDR_T1 rS_MaxQ, progDR_storePar pMaxQ rS_MaxQ,
        .setConst rDR_T1 104, .mul rDR_T1 rS_MaxDiam rDR_T1, .setConst rDR_T2 (max 5 (3 * (k_cut + 1))),
        .add rDR_T1 rDR_T2 rS_MaxWt, progDR_storePar pMaxWt rS_MaxWt
      ]).ExecIn u1 u2 40 B M ∧
      u2.Bounded B M ∧ u2.regs rDR_Par = bp ∧ u2.regs rS_L = L ∧
      u2.regs rS_MaxDiam = maxDiam ∧ u2.regs rS_MaxQ = maxQ ∧ u2.regs rS_MaxWt = maxWt ∧
      memRead u2.mem (bp + pMaxDiam) = maxDiam ∧ memRead u2.mem (bp + pMaxQ) = maxQ ∧
      memRead u2.mem (bp + pMaxWt) = maxWt ∧
      (∀ addr, addr < bp + 14 ∨ bp + 17 ≤ addr → memRead u2.mem addr = memRead u1.mem addr) ∧
      u2.inp = u1.inp ∧ u2.out = u1.out := by
    have hu1_h : memRead u1.mem (bp + pH) = h := by
      rw [hu1_ag (bp + pH) (by dsimp only [pH, pL]; omega)]; exact hHdr.2.2.2.2.2.2.1
    obtain ⟨b1, hb1, bb1, hb1_T1, hb1_o, hb1_m, hb1_i, hb1_ou⟩ :=
      progDR_loadPar_execIn pH rDR_T1 (by decide) bu1 hu1_par (hbpB pH (by decide))
    let b2 := b1.setReg rDR_T2 3
    have hb2 : (RAMProg.setConst rDR_T2 3).ExecIn b1 b2 1 B M := execIn_setConst bb1 h3B
    have bb2 : b2.Bounded B M := bb1.setReg h3B
    let b3 := b2.setReg rDR_T1 (3 * h)
    have hb3 : (RAMProg.mul rDR_T2 rDR_T1 rDR_T1).ExecIn b2 b3 1 B M := by
      have h1 : b2.regs rDR_T2 = 3 := by simp [b2, RAMState.setReg]
      have h2 : b2.regs rDR_T1 = h := by simp [b2, RAMState.setReg, Fin.ext_iff, hb1_T1, hu1_h]
      simpa [b3, h1, h2] using execIn_mul (a := rDR_T2) (b := rDR_T1) (dst := rDR_T1) bb2
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have bb3 : b3.Bounded B M := bb2.setReg (bitsLen_of_lt (by omega))
    have hb3_L : b3.regs rS_L = L := by
      simp [b3, b2, RAMState.setReg, Fin.ext_iff, hb1_o rS_L (by decide) (by decide), hu1_L]
    let b4 := b3.setReg rDR_T1 (L + 3 * h)
    have hb4 : (RAMProg.add rS_L rDR_T1 rDR_T1).ExecIn b3 b4 1 B M := by
      have h2 : b3.regs rDR_T1 = 3 * h := by simp [b3, RAMState.setReg]
      simpa [b4, hb3_L, h2] using execIn_add (a := rS_L) (b := rDR_T1) (dst := rDR_T1) bb3
        (by rw [hb3_L, h2]; exact bitsLen_of_lt (by omega))
    have bb4 : b4.Bounded B M := bb3.setReg (bitsLen_of_lt (by omega))
    let b5 := b4.setReg rDR_T2 1
    have hb5 : (RAMProg.setConst rDR_T2 1).ExecIn b4 b5 1 B M := execIn_setConst bb4 h1B
    have bb5 : b5.Bounded B M := bb4.setReg h1B
    let b6 := b5.setReg rDR_T3 (L + 3 * h + 1)
    have hb6 : (RAMProg.add rDR_T1 rDR_T2 rDR_T3).ExecIn b5 b6 1 B M := by
      have h1 : b5.regs rDR_T1 = L + 3 * h := by simp [b5, b4, RAMState.setReg, Fin.ext_iff]
      have h2 : b5.regs rDR_T2 = 1 := by simp [b5, RAMState.setReg]
      simpa [b6, h1, h2] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T3) bb5
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have bb6 : b6.Bounded B M := bb5.setReg (bitsLen_of_lt (by omega))
    let b7 := b6.setReg rDR_T2 2
    have hb7 : (RAMProg.setConst rDR_T2 2).ExecIn b6 b7 1 B M := execIn_setConst bb6 h2B
    have bb7 : b7.Bounded B M := bb6.setReg h2B
    let b8 := b7.setReg rDR_T1 (L / 2)
    have hb8 : (RAMProg.div rS_L rDR_T2 rDR_T1).ExecIn b7 b8 1 B M := by
      have h1 : b7.regs rS_L = L := by simp [b7, b6, b5, b4, RAMState.setReg, Fin.ext_iff, hb3_L]
      have h2 : b7.regs rDR_T2 = 2 := by simp [b7, RAMState.setReg]
      simpa [b8, h1, h2] using execIn_div (a := rS_L) (b := rDR_T2) (dst := rDR_T1) bb7
    have bb8 : b8.Bounded B M := (hb8.choose_spec.2.invariants).2.1
    let b9 := b8.setReg rDR_T2 4
    have hb9 : (RAMProg.setConst rDR_T2 4).ExecIn b8 b9 1 B M := execIn_setConst bb8 h4B
    have bb9 : b9.Bounded B M := bb8.setReg h4B
    let b10 := b9.setReg rDR_T1 (4 * (L / 2))
    have hb10 : (RAMProg.mul rDR_T2 rDR_T1 rDR_T1).ExecIn b9 b10 1 B M := by
      have h1 : b9.regs rDR_T2 = 4 := by simp [b9, RAMState.setReg]
      have h2 : b9.regs rDR_T1 = L / 2 := by simp [b9, b8, RAMState.setReg, Fin.ext_iff]
      simpa [b10, h1, h2] using execIn_mul (a := rDR_T2) (b := rDR_T1) (dst := rDR_T1) bb9
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have bb10 : b10.Bounded B M := bb9.setReg (bitsLen_of_lt (by omega))
    let b11 := b10.setReg rDR_T1 (L + 3 * h + 1 + 4 * (L / 2))
    have hb11 : (RAMProg.add rDR_T3 rDR_T1 rDR_T1).ExecIn b10 b11 1 B M := by
      have h1 : b10.regs rDR_T3 = L + 3 * h + 1 := by simp [b10, b9, b8, b7, b6, RAMState.setReg, Fin.ext_iff]
      have h2 : b10.regs rDR_T1 = 4 * (L / 2) := by simp [b10, RAMState.setReg]
      simpa [b11, h1, h2] using execIn_add (a := rDR_T3) (b := rDR_T1) (dst := rDR_T1) bb10
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have bb11 : b11.Bounded B M := bb10.setReg (bitsLen_of_lt (by omega))
    have h3kB : (bitsOfNat (3 * (k_cut + 1))).length ≤ B := bitsLen_of_lt (by omega)
    let b12 := b11.setReg rDR_T2 (3 * (k_cut + 1))
    have hb12 : (RAMProg.setConst rDR_T2 (3 * (k_cut + 1))).ExecIn b11 b12 1 B M := execIn_setConst bb11 h3kB
    have bb12 : b12.Bounded B M := bb11.setReg h3kB
    let b13 := b12.setReg rDR_T2 (3 * (k_cut + 1) * (L + 3 * h + 1))
    have hb13 : (RAMProg.mul rDR_T2 rDR_T3 rDR_T2).ExecIn b12 b13 1 B M := by
      have h1 : b12.regs rDR_T2 = 3 * (k_cut + 1) := by simp [b12, RAMState.setReg]
      have h2 : b12.regs rDR_T3 = L + 3 * h + 1 := by simp [b12, b11, b10, b9, b8, b7, b6, RAMState.setReg, Fin.ext_iff]
      simpa [b13, h1, h2] using execIn_mul (a := rDR_T2) (b := rDR_T3) (dst := rDR_T2) bb12
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have bb13 : b13.Bounded B M := bb12.setReg (bitsLen_of_lt (by omega))
    obtain ⟨b14, hb14, bb14, hb14_MD, hb14_o, hb14_m, hb14_i, hb14_ou⟩ :=
      progDR_max_execIn rDR_T1 rDR_T2 rS_MaxDiam (by decide) (by decide) bb13 (by omega)
    have hb14_MD' : b14.regs rS_MaxDiam = maxDiam := by
      rw [hb14_MD]; simp [b13, b12, b11, RAMState.setReg, Fin.ext_iff, maxDiam, dwMaxDiamonds]
    have hb14_par : b14.regs rDR_Par = bp := by
      rw [hb14_o rDR_Par (by decide) (by decide)]
      simp [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, RAMState.setReg, Fin.ext_iff,
        hb1_o rDR_Par (by decide) (by decide), hu1_par]
    have hb14_L : b14.regs rS_L = L := by
      rw [hb14_o rS_L (by decide) (by decide)]
      simp [b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, RAMState.setReg, Fin.ext_iff, hb3_L]
    obtain ⟨b15, hb15, bb15, hb15_mD, hb15_ag, hb15_o, hb15_i, hb15_ou⟩ :=
      progDR_storePar_execIn pMaxDiam rS_MaxDiam (by decide) bb14 hb14_par (hbpB pMaxDiam (by decide)) (hbpM pMaxDiam (by decide))
    let b16 := b15.setReg rDR_T1 4
    have hb16 : (RAMProg.setConst rDR_T1 4).ExecIn b15 b16 1 B M := execIn_setConst bb15 h4B
    have bb16 : b16.Bounded B M := bb15.setReg h4B
    have hb15_MD : b15.regs rS_MaxDiam = maxDiam := by rw [hb15_o rS_MaxDiam (by decide), hb14_MD']
    let b17 := b16.setReg rDR_T1 (4 * maxDiam)
    have hb17 : (RAMProg.mul rDR_T1 rS_MaxDiam rDR_T1).ExecIn b16 b17 1 B M := by
      have h1 : b16.regs rDR_T1 = 4 := by simp [b16, RAMState.setReg]
      have h2 : b16.regs rS_MaxDiam = maxDiam := by simp [b16, RAMState.setReg, Fin.ext_iff, hb15_MD]
      simpa [b17, h1, h2] using execIn_mul (a := rDR_T1) (b := rS_MaxDiam) (dst := rDR_T1) bb16
        (by rw [h1, h2]; exact bitsLen_of_lt (by dsimp only [maxQ, dwMaxQubits] at hL_le_wt; omega))
    have bb17 : b17.Bounded B M := bb16.setReg (bitsLen_of_lt (by dsimp only [maxQ, dwMaxQubits] at hL_le_wt; omega))
    have hmk2B : (bitsOfNat (max 2 (k_cut + 1))).length ≤ B := bitsLen_of_lt (by omega)
    let b18 := b17.setReg rDR_T2 (max 2 (k_cut + 1))
    have hb18 : (RAMProg.setConst rDR_T2 (max 2 (k_cut + 1))).ExecIn b17 b18 1 B M := execIn_setConst bb17 hmk2B
    have bb18 : b18.Bounded B M := bb17.setReg hmk2B
    let b19 := b18.setReg rS_MaxQ maxQ
    have hb19 : (RAMProg.add rDR_T2 rDR_T1 rS_MaxQ).ExecIn b18 b19 1 B M := by
      have h1 : b18.regs rDR_T2 = max 2 (k_cut + 1) := by simp [b18, RAMState.setReg]
      have h2 : b18.regs rDR_T1 = 4 * maxDiam := by simp [b18, b17, RAMState.setReg, Fin.ext_iff]
      simpa [b19, h1, h2, maxQ, dwMaxQubits] using execIn_add (a := rDR_T2) (b := rDR_T1) (dst := rS_MaxQ) bb18
        (by rw [h1, h2]; exact bitsLen_of_lt (by dsimp only [maxQ, dwMaxQubits] at hL_le_wt; omega))
    have bb19 : b19.Bounded B M := bb18.setReg (bitsLen_of_lt (by omega))
    have hb19_par : b19.regs rDR_Par = bp := by
      simp [b19, b18, b17, b16, RAMState.setReg, Fin.ext_iff, hb15_o rDR_Par (by decide), hb14_par]
    obtain ⟨b20, hb20, bb20, hb20_mQ, hb20_ag, hb20_o, hb20_i, hb20_ou⟩ :=
      progDR_storePar_execIn pMaxQ rS_MaxQ (by decide) bb19 hb19_par (hbpB pMaxQ (by decide)) (hbpM pMaxQ (by decide))
    let b21 := b20.setReg rDR_T1 104
    have hb21 : (RAMProg.setConst rDR_T1 104).ExecIn b20 b21 1 B M := execIn_setConst bb20 h104B
    have bb21 : b21.Bounded B M := bb20.setReg h104B
    have hb20_MD : b20.regs rS_MaxDiam = maxDiam := by
      rw [hb20_o rS_MaxDiam (by decide)]; simp [b19, b18, b17, b16, RAMState.setReg, Fin.ext_iff, hb15_MD]
    let b22 := b21.setReg rDR_T1 (104 * maxDiam)
    have hb22 : (RAMProg.mul rDR_T1 rS_MaxDiam rDR_T1).ExecIn b21 b22 1 B M := by
      have h1 : b21.regs rDR_T1 = 104 := by simp [b21, RAMState.setReg]
      have h2 : b21.regs rS_MaxDiam = maxDiam := by simp [b21, RAMState.setReg, Fin.ext_iff, hb20_MD]
      simpa [b22, h1, h2] using execIn_mul (a := rDR_T1) (b := rS_MaxDiam) (dst := rDR_T1) bb21
        (by rw [h1, h2]; exact bitsLen_of_lt (by dsimp only [maxWt, dwMaxBondsWt] at hB_val; omega))
    have bb22 : b22.Bounded B M := bb21.setReg (bitsLen_of_lt (by dsimp only [maxWt, dwMaxBondsWt] at hB_val; omega))
    have hmk5B : (bitsOfNat (max 5 (3 * (k_cut + 1)))).length ≤ B := bitsLen_of_lt (by omega)
    let b23 := b22.setReg rDR_T2 (max 5 (3 * (k_cut + 1)))
    have hb23 : (RAMProg.setConst rDR_T2 (max 5 (3 * (k_cut + 1)))).ExecIn b22 b23 1 B M := execIn_setConst bb22 hmk5B
    have bb23 : b23.Bounded B M := bb22.setReg hmk5B
    let b24 := b23.setReg rS_MaxWt maxWt
    have hb24 : (RAMProg.add rDR_T1 rDR_T2 rS_MaxWt).ExecIn b23 b24 1 B M := by
      have h1 : b23.regs rDR_T1 = 104 * maxDiam := by simp [b23, b22, RAMState.setReg, Fin.ext_iff]
      have h2 : b23.regs rDR_T2 = max 5 (3 * (k_cut + 1)) := by simp [b23, RAMState.setReg]
      simpa [b24, h1, h2, maxWt, dwMaxBondsWt] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rS_MaxWt) bb23
        (by rw [h1, h2]; exact bitsLen_of_lt (by dsimp only [maxWt, dwMaxBondsWt] at hB_val; omega))
    have bb24 : b24.Bounded B M := bb23.setReg (bitsLen_of_lt (by omega))
    have hb24_par : b24.regs rDR_Par = bp := by
      simp [b24, b23, b22, b21, RAMState.setReg, Fin.ext_iff, hb20_o rDR_Par (by decide), hb19_par]
    obtain ⟨b25, hb25, bb25, hb25_mW, hb25_ag, hb25_o, hb25_i, hb25_ou⟩ :=
      progDR_storePar_execIn pMaxWt rS_MaxWt (by decide) bb24 hb24_par (hbpB pMaxWt (by decide)) (hbpM pMaxWt (by decide))
    have hch := hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq (hb6.seq (hb7.seq (hb8.seq (hb9.seq (hb10.seq
      (hb11.seq (hb12.seq (hb13.seq (hb14.seq (hb15.seq (hb16.seq (hb17.seq (hb18.seq (hb19.seq (hb20.seq
      (hb21.seq (hb22.seq (hb23.seq (hb24.seq hb25)))))))))))))))))))))))
    refine ⟨b25, hch.mono (by decide) le_rfl le_rfl, bb25,
      by rw [hb25_o rDR_Par (by decide), hb24_par],
      by rw [hb25_o rS_L (by decide)]; simp [b24, b23, b22, b21, RAMState.setReg, Fin.ext_iff,
           hb20_o rS_L (by decide), b19, b18, b17, b16, hb15_o rS_L (by decide), hb14_L],
      by rw [hb25_o rS_MaxDiam (by decide)]; simp [b24, b23, b22, b21, RAMState.setReg, Fin.ext_iff, hb20_MD],
      by rw [hb25_o rS_MaxQ (by decide)]; simp [b24, b23, b22, b21, RAMState.setReg, Fin.ext_iff,
           hb20_o rS_MaxQ (by decide), b19],
      by rw [hb25_o rS_MaxWt (by decide)]; simp [b24, RAMState.setReg],
      by rw [hb25_ag (bp + pMaxDiam) (by dsimp only [pMaxDiam, pMaxWt]; omega)]
         change memRead b20.mem (bp + pMaxDiam) = maxDiam
         rw [hb20_ag (bp + pMaxDiam) (by dsimp only [pMaxDiam, pMaxQ]; omega)]
         change memRead b15.mem (bp + pMaxDiam) = maxDiam
         rw [hb15_mD, hb14_MD'],
      by rw [hb25_ag (bp + pMaxQ) (by dsimp only [pMaxQ, pMaxWt]; omega)]
         change memRead b20.mem (bp + pMaxQ) = maxQ
         rw [hb20_mQ]; simp [b19, RAMState.setReg],
      by rw [hb25_mW]; simp [b24, RAMState.setReg],
      fun addr ha => by
        rw [hb25_ag addr (by dsimp only [pMaxWt]; omega)]
        change memRead b20.mem addr = memRead u1.mem addr
        rw [hb20_ag addr (by dsimp only [pMaxQ]; omega)]
        change memRead b15.mem addr = memRead u1.mem addr
        rw [hb15_ag addr (by dsimp only [pMaxDiam]; omega)]
        rw [hb14_m]; exact congrArg (fun m => memRead m addr) hb1_m,
      hb25_i.trans (hb20_i.trans (hb15_i.trans (hb14_i.trans hb1_i))),
      hb25_ou.trans (hb20_ou.trans (hb15_ou.trans (hb14_ou.trans hb1_ou)))⟩
  obtain ⟨u2, hu2_ex, bu2, hu2_par, hu2_L, hu2_MD, hu2_MQ, hu2_MW, hu2_mD, hu2_mQ, hu2_mW, hu2_ag, hu2_in, hu2_ou⟩ := hBlk2
  have hu2_hdr : ∀ off ≤ 12, memRead u2.mem (bp + off) = memRead s.mem (bp + off) := fun off ho => by
    rw [hu2_ag (bp + off) (Or.inl (by omega)), hu1_ag (bp + off) (by dsimp only [pL]; omega)]
  -- Block 3: `B_acc := dwParamBAcc c_B c_B0 N aZ bZ`
  have hBlk3 : ∃ u3 : RAMState 80,
      (seqList [
        progDR_loadPar pN rDR_T1, progDR_loadPar pAZ rDR_T2, .add rDR_T1 rDR_T2 rDR_T1,
        progDR_loadPar pBZ rDR_T2, .add rDR_T1 rDR_T2 rDR_T1, .setConst rDR_T2 2, .add rDR_T1 rDR_T2 rDR_T1,
        progDR_log2 rDR_T1 rDR_T1, .setConst rDR_T2 1, .add rDR_T1 rDR_T2 rDR_T1,
        .setConst rDR_T2 c_B, .mul rDR_T2 rDR_T1 rDR_T1, .setConst rDR_T2 c_B0,
        .add rDR_T1 rDR_T2 rS_BAcc, progDR_storePar pBAcc rS_BAcc
      ]).ExecIn u2 u3 (4 * (N + aZ + bZ) + 45) B M ∧
      u3.Bounded B M ∧ u3.regs rDR_Par = bp ∧ u3.regs rS_L = L ∧
      u3.regs rS_MaxDiam = maxDiam ∧ u3.regs rS_MaxQ = maxQ ∧ u3.regs rS_MaxWt = maxWt ∧
      u3.regs rS_BAcc = B_acc ∧ memRead u3.mem (bp + pBAcc) = B_acc ∧
      (∀ addr, addr ≠ bp + pBAcc → memRead u3.mem addr = memRead u2.mem addr) ∧
      u3.inp = u2.inp ∧ u3.out = u2.out := by
    obtain ⟨c1, hc1, bc1, hc1_T1, hc1_o, hc1_m, hc1_i, hc1_ou⟩ :=
      progDR_loadPar_execIn pN rDR_T1 (by decide) bu2 hu2_par (hbpB pN (by decide))
    obtain ⟨c2, hc2, bc2, hc2_T2, hc2_o, hc2_m, hc2_i, hc2_ou⟩ :=
      progDR_loadPar_execIn pAZ rDR_T2 (by decide) bc1 (by rw [hc1_o rDR_Par (by decide) (by decide), hu2_par]) (hbpB pAZ (by decide))
    let c3 := c2.setReg rDR_T1 (N + aZ)
    have hc3 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn c2 c3 1 B M := by
      have h1 : c2.regs rDR_T1 = N := by rw [hc2_o rDR_T1 (by decide) (by decide), hc1_T1, hu2_hdr pN (by decide)]; exact hHdr.2.2.2.2.2.2.2.2.2.1
      have h2 : c2.regs rDR_T2 = aZ := by rw [hc2_T2, hc1_m, hu2_hdr pAZ (by decide)]; exact hHdr.2.2.2.2.2.2.2.1
      simpa [c3, h1, h2] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bc2
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have bc3 : c3.Bounded B M := bc2.setReg (bitsLen_of_lt (by omega))
    have hc3_par : c3.regs rDR_Par = bp := by
      simp [c3, RAMState.setReg, Fin.ext_iff, hc2_o rDR_Par (by decide) (by decide), hc1_o rDR_Par (by decide) (by decide), hu2_par]
    obtain ⟨c4, hc4, bc4, hc4_T2, hc4_o, hc4_m, hc4_i, hc4_ou⟩ :=
      progDR_loadPar_execIn pBZ rDR_T2 (by decide) bc3 hc3_par (hbpB pBZ (by decide))
    let c5 := c4.setReg rDR_T1 (N + aZ + bZ)
    have hc5 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn c4 c5 1 B M := by
      have h1 : c4.regs rDR_T1 = N + aZ := by rw [hc4_o rDR_T1 (by decide) (by decide)]; simp [c3, RAMState.setReg]
      have h2 : c4.regs rDR_T2 = bZ := by rw [hc4_T2]; change memRead c2.mem _ = bZ; rw [hc2_m, hc1_m, hu2_hdr pBZ (by decide)]; exact hHdr.2.2.2.2.2.2.2.2.1
      simpa [c5, h1, h2] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bc4
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have bc5 : c5.Bounded B M := bc4.setReg (bitsLen_of_lt (by omega))
    let c6 := c5.setReg rDR_T2 2
    have hc6 : (RAMProg.setConst rDR_T2 2).ExecIn c5 c6 1 B M := execIn_setConst bc5 h2B
    have bc6 : c6.Bounded B M := bc5.setReg h2B
    let c7 := c6.setReg rDR_T1 (N + aZ + bZ + 2)
    have hc7 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn c6 c7 1 B M := by
      have h1 : c6.regs rDR_T1 = N + aZ + bZ := by simp [c6, c5, RAMState.setReg, Fin.ext_iff]
      have h2 : c6.regs rDR_T2 = 2 := by simp [c6, RAMState.setReg]
      simpa [c7, h1, h2] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bc6
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have bc7 : c7.Bounded B M := bc6.setReg (bitsLen_of_lt (by omega))
    obtain ⟨c8, hc8, bc8, hc8_T1, hc8_o, hc8_m, hc8_i, hc8_ou⟩ :=
      progDR_log2_execIn rDR_T1 rDR_T1 bc7 (by omega)
    have hc7_T1 : c7.regs rDR_T1 = N + aZ + bZ + 2 := by simp [c7, RAMState.setReg]
    rw [hc7_T1] at hc8 hc8_T1
    let c9 := c8.setReg rDR_T2 1
    have hc9 : (RAMProg.setConst rDR_T2 1).ExecIn c8 c9 1 B M := execIn_setConst bc8 h1B
    have bc9 : c9.Bounded B M := bc8.setReg h1B
    let c10 := c9.setReg rDR_T1 (Nat.log2 (N + aZ + bZ + 2) + 1)
    have hc10 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn c9 c10 1 B M := by
      have h1 : c9.regs rDR_T1 = Nat.log2 (N + aZ + bZ + 2) := by simp [c9, RAMState.setReg, Fin.ext_iff, hc8_T1]
      have h2 : c9.regs rDR_T2 = 1 := by simp [c9, RAMState.setReg]
      simpa [c10, h1, h2] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bc9
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have bc10 : c10.Bounded B M := bc9.setReg (bitsLen_of_lt (by omega))
    let c11 := c10.setReg rDR_T2 c_B
    have hc11 : (RAMProg.setConst rDR_T2 c_B).ExecIn c10 c11 1 B M := execIn_setConst bc10 (bitsLen_of_lt (by omega))
    have bc11 : c11.Bounded B M := bc10.setReg (bitsLen_of_lt (by omega))
    let c12 := c11.setReg rDR_T1 (c_B * (Nat.log2 (N + aZ + bZ + 2) + 1))
    have hc12 : (RAMProg.mul rDR_T2 rDR_T1 rDR_T1).ExecIn c11 c12 1 B M := by
      have h1 : c11.regs rDR_T2 = c_B := by simp [c11, RAMState.setReg]
      have h2 : c11.regs rDR_T1 = Nat.log2 (N + aZ + bZ + 2) + 1 := by simp [c11, c10, RAMState.setReg, Fin.ext_iff]
      simpa [c12, h1, h2] using execIn_mul (a := rDR_T2) (b := rDR_T1) (dst := rDR_T1) bc11
        (by rw [h1, h2]; exact bitsLen_of_lt (by dsimp only [B_acc, dwParamBAcc] at hB_val; omega))
    have bc12 : c12.Bounded B M := bc11.setReg (bitsLen_of_lt (by dsimp only [B_acc, dwParamBAcc] at hB_val; omega))
    let c13 := c12.setReg rDR_T2 c_B0
    have hc13 : (RAMProg.setConst rDR_T2 c_B0).ExecIn c12 c13 1 B M := execIn_setConst bc12 (bitsLen_of_lt (by omega))
    have bc13 : c13.Bounded B M := bc12.setReg (bitsLen_of_lt (by omega))
    let c14 := c13.setReg rS_BAcc B_acc
    have hc14 : (RAMProg.add rDR_T1 rDR_T2 rS_BAcc).ExecIn c13 c14 1 B M := by
      have h1 : c13.regs rDR_T1 = c_B * (Nat.log2 (N + aZ + bZ + 2) + 1) := by simp [c13, c12, RAMState.setReg, Fin.ext_iff]
      have h2 : c13.regs rDR_T2 = c_B0 := by simp [c13, RAMState.setReg]
      simpa [c14, h1, h2, B_acc, dwParamBAcc] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rS_BAcc) bc13
        (by rw [h1, h2]; exact bitsLen_of_lt (by dsimp only [B_acc, dwParamBAcc] at hB_val; omega))
    have bc14 : c14.Bounded B M := bc13.setReg (bitsLen_of_lt (by omega))
    have hc14_pres : ∀ r : Fin 80, 28 ≤ r.val → r ≠ rDR_T1 → r ≠ rDR_T2 → r ≠ rDR_T4 → r ≠ rS_BAcc →
        c14.regs r = u2.regs r := fun r hr h1 h2 h4 h5 => by
      simp only [c14, c13, c12, c11, c10, c9, RAMState.setReg,
        Function.update_of_ne h5, Function.update_of_ne h2, Function.update_of_ne h1]
      rw [hc8_o r hr h1]
      simp only [c7, c6, c5, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h2]
      rw [hc4_o r h2 h4]
      simp only [c3, RAMState.setReg, Function.update_of_ne h1]
      rw [hc2_o r h2 h4, hc1_o r h1 h4]
    obtain ⟨c15, hc15, bc15, hc15_m, hc15_ag, hc15_o, hc15_i, hc15_ou⟩ :=
      progDR_storePar_execIn pBAcc rS_BAcc (by decide) bc14
        (by rw [hc14_pres rDR_Par (by decide) (by decide) (by decide) (by decide) (by decide), hu2_par])
        (hbpB pBAcc (by decide)) (hbpM pBAcc (by decide))
    have hch := hc1.seq (hc2.seq (hc3.seq (hc4.seq (hc5.seq (hc6.seq (hc7.seq (hc8.seq (hc9.seq
      (hc10.seq (hc11.seq (hc12.seq (hc13.seq (hc14.seq hc15)))))))))))))
    refine ⟨c15, hch.mono (by omega) le_rfl le_rfl, bc15,
      by rw [hc15_o rDR_Par (by decide), hc14_pres rDR_Par (by decide) (by decide) (by decide) (by decide) (by decide), hu2_par],
      by rw [hc15_o rS_L (by decide), hc14_pres rS_L (by decide) (by decide) (by decide) (by decide) (by decide), hu2_L],
      by rw [hc15_o rS_MaxDiam (by decide), hc14_pres rS_MaxDiam (by decide) (by decide) (by decide) (by decide) (by decide), hu2_MD],
      by rw [hc15_o rS_MaxQ (by decide), hc14_pres rS_MaxQ (by decide) (by decide) (by decide) (by decide) (by decide), hu2_MQ],
      by rw [hc15_o rS_MaxWt (by decide), hc14_pres rS_MaxWt (by decide) (by decide) (by decide) (by decide) (by decide), hu2_MW],
      by rw [hc15_o rS_BAcc (by decide)]; simp [c14, RAMState.setReg],
      by rw [hc15_m]; simp [c14, RAMState.setReg],
      fun addr hne => by
        rw [hc15_ag addr hne]
        change memRead c8.mem addr = memRead u2.mem addr
        rw [hc8_m]; change memRead c4.mem addr = memRead u2.mem addr
        rw [hc4_m]; change memRead c2.mem addr = memRead u2.mem addr
        rw [hc2_m, hc1_m],
      hc15_i.trans (hc8_i.trans (hc4_i.trans (hc2_i.trans hc1_i))),
      hc15_ou.trans (hc8_ou.trans (hc4_ou.trans (hc2_ou.trans hc1_ou)))⟩
  obtain ⟨u3, hu3_ex, bu3, hu3_par, hu3_L, hu3_MD, hu3_MQ, hu3_MW, hu3_BA, hu3_mBA, hu3_ag, hu3_in, hu3_ou⟩ := hBlk3
  -- Block 4: `B_denom := dwParamBDenom c_den c_den0 N`, `denom := 2 ^ B_denom`
  have hBlk4 : ∃ u4 : RAMState 80,
      (seqList [
        progDR_loadPar pN rDR_T1, .setConst rDR_T2 2, .add rDR_T1 rDR_T2 rDR_T1,
        progDR_log2 rDR_T1 rDR_T1, .setConst rDR_T2 1, .add rDR_T1 rDR_T2 rDR_T1,
        .setConst rDR_T2 c_den, .mul rDR_T2 rDR_T1 rDR_T1, .setConst rDR_T2 c_den0,
        .add rDR_T1 rDR_T2 rDR_T1, progDR_storePar pBDenom rDR_T1,
        progDR_pow2 rDR_T1 rDR_T1, progDR_storePar pDenom rDR_T1
      ]).ExecIn u3 u4 (4 * N + 5 * B_denom + 45) B M ∧
      u4.Bounded B M ∧ u4.regs rDR_Par = bp ∧ u4.regs rS_L = L ∧
      u4.regs rS_MaxDiam = maxDiam ∧ u4.regs rS_MaxQ = maxQ ∧ u4.regs rS_MaxWt = maxWt ∧
      u4.regs rS_BAcc = B_acc ∧
      memRead u4.mem (bp + pBDenom) = B_denom ∧ memRead u4.mem (bp + pDenom) = 2 ^ B_denom ∧
      (∀ addr, addr < bp + 18 ∨ bp + 20 ≤ addr → memRead u4.mem addr = memRead u3.mem addr) ∧
      u4.inp = u3.inp ∧ u4.out = u3.out := by
    have hu3_N : memRead u3.mem (bp + pN) = N := by
      rw [hu3_ag (bp + pN) (by dsimp only [pN, pBAcc]; omega), hu2_hdr pN (by decide)]
      exact hHdr.2.2.2.2.2.2.2.2.2.1
    obtain ⟨d1, hd1, bd1, hd1_T1, hd1_o, hd1_m, hd1_i, hd1_ou⟩ :=
      progDR_loadPar_execIn pN rDR_T1 (by decide) bu3 hu3_par (hbpB pN (by decide))
    let d2 := d1.setReg rDR_T2 2
    have hd2 : (RAMProg.setConst rDR_T2 2).ExecIn d1 d2 1 B M := execIn_setConst bd1 h2B
    have bd2 : d2.Bounded B M := bd1.setReg h2B
    let d3 := d2.setReg rDR_T1 (N + 2)
    have hd3 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn d2 d3 1 B M := by
      have h1 : d2.regs rDR_T1 = N := by simp [d2, RAMState.setReg, Fin.ext_iff, hd1_T1, hu3_N]
      have h2 : d2.regs rDR_T2 = 2 := by simp [d2, RAMState.setReg]
      simpa [d3, h1, h2] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bd2
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have bd3 : d3.Bounded B M := bd2.setReg (bitsLen_of_lt (by omega))
    obtain ⟨d4, hd4, bd4, hd4_T1, hd4_o, hd4_m, hd4_i, hd4_ou⟩ :=
      progDR_log2_execIn rDR_T1 rDR_T1 bd3 (by omega)
    have hd3_T1 : d3.regs rDR_T1 = N + 2 := by simp [d3, RAMState.setReg]
    rw [hd3_T1] at hd4 hd4_T1
    let d5 := d4.setReg rDR_T2 1
    have hd5 : (RAMProg.setConst rDR_T2 1).ExecIn d4 d5 1 B M := execIn_setConst bd4 h1B
    have bd5 : d5.Bounded B M := bd4.setReg h1B
    let d6 := d5.setReg rDR_T1 (Nat.log2 (N + 2) + 1)
    have hd6 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn d5 d6 1 B M := by
      have h1 : d5.regs rDR_T1 = Nat.log2 (N + 2) := by simp [d5, RAMState.setReg, Fin.ext_iff, hd4_T1]
      have h2 : d5.regs rDR_T2 = 1 := by simp [d5, RAMState.setReg]
      simpa [d6, h1, h2] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bd5
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have bd6 : d6.Bounded B M := bd5.setReg (bitsLen_of_lt (by omega))
    let d7 := d6.setReg rDR_T2 c_den
    have hd7 : (RAMProg.setConst rDR_T2 c_den).ExecIn d6 d7 1 B M := execIn_setConst bd6 (bitsLen_of_lt (by omega))
    have bd7 : d7.Bounded B M := bd6.setReg (bitsLen_of_lt (by omega))
    have hcden_mul : c_den * (Nat.log2 (N + 2) + 1) ≤ B_denom := by dsimp only [B_denom, dwParamBDenom]; omega
    let d8 := d7.setReg rDR_T1 (c_den * (Nat.log2 (N + 2) + 1))
    have hd8 : (RAMProg.mul rDR_T2 rDR_T1 rDR_T1).ExecIn d7 d8 1 B M := by
      have h1 : d7.regs rDR_T2 = c_den := by simp [d7, RAMState.setReg]
      have h2 : d7.regs rDR_T1 = Nat.log2 (N + 2) + 1 := by simp [d7, d6, RAMState.setReg, Fin.ext_iff]
      simpa [d8, h1, h2] using execIn_mul (a := rDR_T2) (b := rDR_T1) (dst := rDR_T1) bd7
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have bd8 : d8.Bounded B M := bd7.setReg (bitsLen_of_lt (by omega))
    let d9 := d8.setReg rDR_T2 c_den0
    have hd9 : (RAMProg.setConst rDR_T2 c_den0).ExecIn d8 d9 1 B M := execIn_setConst bd8 (bitsLen_of_lt (by omega))
    have bd9 : d9.Bounded B M := bd8.setReg (bitsLen_of_lt (by omega))
    let d10 := d9.setReg rDR_T1 B_denom
    have hd10 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn d9 d10 1 B M := by
      have h1 : d9.regs rDR_T1 = c_den * (Nat.log2 (N + 2) + 1) := by simp [d9, d8, RAMState.setReg, Fin.ext_iff]
      have h2 : d9.regs rDR_T2 = c_den0 := by simp [d9, RAMState.setReg]
      simpa [d10, h1, h2, B_denom, dwParamBDenom] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bd9
        (by rw [h1, h2]; exact bitsLen_of_lt (by have : c_den * (Nat.log2 (N + 2) + 1) + c_den0 = B_denom := rfl; omega))
    have bd10 : d10.Bounded B M := bd9.setReg (bitsLen_of_lt (by omega))
    have hd10_pres : ∀ r : Fin 80, 28 ≤ r.val → r ≠ rDR_T1 → r ≠ rDR_T2 → r ≠ rDR_T4 →
        d10.regs r = u3.regs r := fun r hr h1 h2 h4 => by
      simp only [d10, d9, d8, d7, d6, d5, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h2]
      rw [hd4_o r hr h1]
      simp only [d3, d2, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h2]
      rw [hd1_o r h1 h4]
    obtain ⟨d11, hd11, bd11, hd11_m, hd11_ag, hd11_o, hd11_i, hd11_ou⟩ :=
      progDR_storePar_execIn pBDenom rDR_T1 (by decide) bd10
        (by rw [hd10_pres rDR_Par (by decide) (by decide) (by decide) (by decide), hu3_par])
        (hbpB pBDenom (by decide)) (hbpM pBDenom (by decide))
    have hd11_T1 : d11.regs rDR_T1 = B_denom := by rw [hd11_o rDR_T1 (by decide)]; simp [d10, RAMState.setReg]
    obtain ⟨d12, hd12, bd12, hd12_T1, hd12_o, hd12_m, hd12_i, hd12_ou⟩ :=
      progDR_pow2_execIn rDR_T1 rDR_T1 bd11 (by omega) (by rw [hd11_T1]; omega)
    rw [hd11_T1] at hd12 hd12_T1
    have hd12_pres : ∀ r : Fin 80, 28 ≤ r.val → r ≠ rDR_T1 → r ≠ rDR_T2 → r ≠ rDR_T4 →
        d12.regs r = u3.regs r := fun r hr h1 h2 h4 => by
      rw [hd12_o r hr h1, hd11_o r h4, hd10_pres r hr h1 h2 h4]
    obtain ⟨d13, hd13, bd13, hd13_m, hd13_ag, hd13_o, hd13_i, hd13_ou⟩ :=
      progDR_storePar_execIn pDenom rDR_T1 (by decide) bd12
        (by rw [hd12_pres rDR_Par (by decide) (by decide) (by decide) (by decide), hu3_par])
        (hbpB pDenom (by decide)) (hbpM pDenom (by decide))
    have hch := hd1.seq (hd2.seq (hd3.seq (hd4.seq (hd5.seq (hd6.seq (hd7.seq (hd8.seq (hd9.seq
      (hd10.seq (hd11.seq (hd12.seq hd13)))))))))))
    refine ⟨d13, hch.mono (by omega) le_rfl le_rfl, bd13,
      by rw [hd13_o rDR_Par (by decide), hd12_pres rDR_Par (by decide) (by decide) (by decide) (by decide), hu3_par],
      by rw [hd13_o rS_L (by decide), hd12_pres rS_L (by decide) (by decide) (by decide) (by decide), hu3_L],
      by rw [hd13_o rS_MaxDiam (by decide), hd12_pres rS_MaxDiam (by decide) (by decide) (by decide) (by decide), hu3_MD],
      by rw [hd13_o rS_MaxQ (by decide), hd12_pres rS_MaxQ (by decide) (by decide) (by decide) (by decide), hu3_MQ],
      by rw [hd13_o rS_MaxWt (by decide), hd12_pres rS_MaxWt (by decide) (by decide) (by decide) (by decide), hu3_MW],
      by rw [hd13_o rS_BAcc (by decide), hd12_pres rS_BAcc (by decide) (by decide) (by decide) (by decide), hu3_BA],
      by rw [hd13_ag (bp + pBDenom) (by dsimp only [pBDenom, pDenom]; omega), hd12_m, hd11_m]; simp [d10, RAMState.setReg],
      by rw [hd13_m, hd12_T1],
      fun addr ha => by
        rw [hd13_ag addr (by dsimp only [pDenom]; omega), hd12_m, hd11_ag addr (by dsimp only [pBDenom]; omega)]
        change memRead d4.mem addr = memRead u3.mem addr
        rw [hd4_m]; exact congrArg (fun m => memRead m addr) hd1_m,
      hd13_i.trans (hd12_i.trans (hd11_i.trans (hd4_i.trans hd1_i))),
      hd13_ou.trans (hd12_ou.trans (hd11_ou.trans (hd4_ou.trans hd1_ou)))⟩
  obtain ⟨u4, hu4_ex, bu4, hu4_par, hu4_L, hu4_MD, hu4_MQ, hu4_MW, hu4_BA, hu4_mBD, hu4_mDen, hu4_ag, hu4_in, hu4_ou⟩ := hBlk4
  refine ⟨u4, (hu1_ex.seq (hu2_ex.seq (hu3_ex.seq hu4_ex))).mono (by omega) le_rfl le_rfl, bu4,
    hu4_par, hu4_L, hu4_MD, hu4_MQ, hu4_MW, hu4_BA,
    by rw [hu4_ag (bp + pL) (Or.inl (by dsimp only [pL]; omega)),
           hu3_ag (bp + pL) (by dsimp only [pL, pBAcc]; omega),
           hu2_ag (bp + pL) (Or.inl (by dsimp only [pL]; omega)), hu1_mL],
    by rw [hu4_ag (bp + pMaxDiam) (Or.inl (by dsimp only [pMaxDiam]; omega)),
           hu3_ag (bp + pMaxDiam) (by dsimp only [pMaxDiam, pBAcc]; omega), hu2_mD],
    by rw [hu4_ag (bp + pMaxQ) (Or.inl (by dsimp only [pMaxQ]; omega)),
           hu3_ag (bp + pMaxQ) (by dsimp only [pMaxQ, pBAcc]; omega), hu2_mQ],
    by rw [hu4_ag (bp + pMaxWt) (Or.inl (by dsimp only [pMaxWt]; omega)),
           hu3_ag (bp + pMaxWt) (by dsimp only [pMaxWt, pBAcc]; omega), hu2_mW],
    by rw [hu4_ag (bp + pBAcc) (Or.inl (by dsimp only [pBAcc]; omega)), hu3_mBA],
    hu4_mBD, hu4_mDen,
    fun addr ha => by
      rcases ha with hlt | hge
      · rw [hu4_ag addr (Or.inl (by omega)), hu3_ag addr (by dsimp only [pBAcc]; omega),
            hu2_ag addr (Or.inl (by omega)), hu1_ag addr (by dsimp only [pL]; omega)]
      · rw [hu4_ag addr (Or.inr hge), hu3_ag addr (by dsimp only [pBAcc]; omega),
            hu2_ag addr (Or.inr (by omega)), hu1_ag addr (by dsimp only [pL]; omega)],
    hu4_in.trans (hu3_in.trans (hu2_in.trans hu1_in)),
    hu4_ou.trans (hu3_ou.trans (hu2_ou.trans hu1_ou))⟩

/-- Subprogram 2B-1: `M_nat`, `p`, `k_gap_p`, `k_gap_b (= T)`. -/
def progDR_sched2A (g_inv : ℕ) : RAMProg 80 :=
  let logG := Nat.log2 (16 * g_inv) + 1
  seqList [
    .setConst rDR_T1 2, .setConst rDR_T2 3, .mul rDR_T2 rS_MaxWt rDR_T2,
    progDR_max rDR_T1 rDR_T2 rS_M, progDR_storePar pScM rS_M,
    .setConst rDR_T1 4, .mul rDR_T1 rS_M rDR_T1, progDR_log2 rDR_T1 rDR_T1,
    .setConst rDR_T2 1, .add rDR_T1 rDR_T2 rS_P, progDR_storePar pScP rS_P,
    .setConst rDR_T1 (logG + 2), .add rS_P rDR_T1 rS_Kgp,
    .add rS_P rS_BAcc rDR_T1, .setConst rDR_T2 (logG + 3), .add rDR_T1 rDR_T2 rS_Kgb,
    progDR_storePar pScT rS_Kgb
  ]

/-- Subprogram 2B-2a: `S_b`. -/
def progDR_sched2B_Sb : RAMProg 80 :=
  seqList [
    .setConst rDR_T1 3, .add rS_MaxQ rDR_T1 rDR_T1, .setConst rDR_T2 3, .mul rDR_T2 rDR_T1 rDR_T1,
    .setConst rDR_T2 1, .add rDR_T1 rDR_T2 rDR_T1, progDR_log2 rDR_T1 rDR_T1,
    .setConst rDR_T2 1, .add rDR_T1 rDR_T2 rDR_T1, .setConst rDR_T2 4, .mul rDR_T2 rS_Kgb rDR_T2,
    .add rDR_T2 rDR_T1 rS_Sb, progDR_storePar pScSb rS_Sb
  ]

/-- Subprogram 2B-2b: `B_proj` and `S_p`. -/
def progDR_sched2B_Sp : RAMProg 80 :=
  seqList [
    .add rS_BAcc rS_MaxQ rDR_T1, .add rDR_T1 rS_P rDR_T1, .setConst rDR_T2 4, .add rDR_T1 rDR_T2 rS_BProj,
    .setConst rDR_T1 2, .add rS_BProj rDR_T1 rDR_T1, .setConst rDR_T2 3, .mul rDR_T2 rDR_T1 rDR_T1,
    .setConst rDR_T2 1, .add rDR_T1 rDR_T2 rDR_T1, progDR_log2 rDR_T1 rDR_T1,
    .setConst rDR_T2 1, .add rDR_T1 rDR_T2 rDR_T1, .setConst rDR_T2 4, .mul rDR_T2 rS_Kgp rDR_T2,
    .add rDR_T2 rDR_T1 rS_Sp, progDR_storePar pScSp rS_Sp
  ]

/-- Subprogram 2B-2c: `L_prec`. -/
def progDR_sched2B_L : RAMProg 80 :=
  seqList [
    progDR_max rS_Sb rS_Sp rDR_T1, .setConst rDR_T2 3, .mul rDR_T2 rDR_T1 rDR_T1,
    .add rDR_T1 rS_BProj rDR_T1, .setConst rDR_T2 2, .mul rDR_T2 rS_MaxQ rDR_T2,
    .add rDR_T1 rDR_T2 rDR_T1, .setConst rDR_T2 10, .add rDR_T1 rDR_T2 rS_LPrec,
    progDR_storePar pScL rS_LPrec
  ]

/-- Subprogram 2B-3a: `δ_int`, `powL`, `powP`. -/
def progDR_sched2C_pows : RAMProg 80 :=
  seqList [
    .add rS_LPrec rS_P rDR_T1, .sub rDR_T1 rS_Kgb rDR_T1, progDR_pow2 rDR_T1 rDR_T1,
    progDR_storePar pScDelta rDR_T1,
    progDR_pow2 rS_LPrec rS_PowL, progDR_storePar pPowL rS_PowL,
    progDR_pow2 rS_P rDR_T1, progDR_storePar pPowP rDR_T1
  ]

/-- Subprogram 2B-3b: `τ_off_int`, `cNeg99`, `cPos1`, `powK`, `pow2LK1`. -/
def progDR_sched2C_consts (k_cut g_inv : ℕ) : RAMProg 80 :=
  seqList [
    .setConst rDR_T1 2, .mul rDR_T1 rS_PowL rDR_T2, .setConst rDR_T3 g_inv,
    .div rDR_T2 rDR_T3 rDR_T2, .mul rDR_T1 rDR_T2 rDR_T2, progDR_storePar pScTauOff rDR_T2,
    .setConst rDR_T1 198, .mul rDR_T1 rS_PowL rDR_T1, .setConst rDR_T2 1, .add rDR_T1 rDR_T2 rDR_T1,
    progDR_storePar pCNeg99 rDR_T1,
    .setConst rDR_T1 2, .mul rDR_T1 rS_PowL rDR_T1, progDR_storePar pCPos1 rDR_T1,
    .setConst rDR_T1 (2 ^ k_cut), progDR_storePar pPowK rDR_T1,
    .mul rS_PowL rS_PowL rDR_T1, .setConst rDR_T2 (2 ^ (k_cut + 1)), .mul rDR_T1 rDR_T2 rDR_T1,
    progDR_storePar pPow2LK1 rDR_T1
  ]

/-- Subprogram 2B: Compute & store `par[20..33]` (`sc.*`, `powL`, `powP`, `cNeg99`, `cPos1`,
    `powK`, `pow2LK1`) from `rS_MaxQ`, `rS_MaxWt`, `rS_BAcc`. -/
def progDR_schedPart2 (k_cut g_inv : ℕ) : RAMProg 80 :=
  seqList [
    progDR_sched2A g_inv, progDR_sched2B_Sb, progDR_sched2B_Sp, progDR_sched2B_L,
    progDR_sched2C_pows, progDR_sched2C_consts k_cut g_inv
  ]

private lemma sc_basic_bounds (maxQ maxWt B_acc g_inv : ℕ) :
    let sc := mkSpectralSchedule maxQ maxWt B_acc g_inv
    let S_b := 4 * sc.k_gap_b + sc.S₂_b
    let S_p := 4 * sc.k_gap_p + sc.S₂_p
    sc.p ≤ sc.k_gap_b ∧ sc.k_gap_p ≤ sc.L_prec ∧ sc.k_gap_b ≤ sc.L_prec ∧
    maxQ ≤ sc.L_prec ∧ B_acc ≤ sc.L_prec ∧ sc.B_proj ≤ sc.L_prec ∧
    S_b ≤ sc.L_prec ∧ S_p ≤ sc.L_prec ∧ 3 * maxWt ≤ sc.M_nat ∧
    sc.L_prec < 2 ^ sc.L_prec := by
  intro sc S_b S_p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_max_right _ _, Nat.lt_two_pow_self⟩ <;>
    (dsimp only [sc, S_b, S_p, mkSpectralSchedule]; omega)

private theorem progDR_sched2A_execIn (g_inv : ℕ)
    {bp maxQ maxWt B_acc B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B)
    (hPar : s.regs rDR_Par = bp) (hMQ : s.regs rS_MaxQ = maxQ)
    (hMW : s.regs rS_MaxWt = maxWt) (hBA : s.regs rS_BAcc = B_acc)
    (hM_val : bp + 48 ≤ M)
    (hbp_lt : bp + 48 < 2 ^ B)
    (h4M_lt : 4 * (mkSpectralSchedule maxQ maxWt B_acc g_inv).M_nat < 2 ^ B)
    (hL_lt : 20 * (mkSpectralSchedule maxQ maxWt B_acc g_inv).L_prec + 16 * g_inv + 64 < 2 ^ B) :
    let sc := mkSpectralSchedule maxQ maxWt B_acc g_inv
    ∃ s' : RAMState 80,
      (progDR_sched2A g_inv).ExecIn s s' (16 * sc.M_nat + 45) B M ∧
      s'.Bounded B M ∧ s'.regs rDR_Par = bp ∧ s'.regs rS_MaxQ = maxQ ∧ s'.regs rS_MaxWt = maxWt ∧
      s'.regs rS_BAcc = B_acc ∧ s'.regs rS_P = sc.p ∧
      s'.regs rS_Kgp = sc.k_gap_p ∧ s'.regs rS_Kgb = sc.k_gap_b ∧
      memRead s'.mem (bp + pScM) = sc.M_nat ∧ memRead s'.mem (bp + pScP) = sc.p ∧
      memRead s'.mem (bp + pScT) = sc.T ∧
      (∀ addr, addr ≠ bp + pScM → addr ≠ bp + pScP → addr ≠ bp + pScT →
        memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro sc
  have hL_ge := sc_basic_bounds maxQ maxWt B_acc g_inv
  change sc.p ≤ sc.k_gap_b ∧ sc.k_gap_p ≤ sc.L_prec ∧ sc.k_gap_b ≤ sc.L_prec ∧
    maxQ ≤ sc.L_prec ∧ B_acc ≤ sc.L_prec ∧ sc.B_proj ≤ sc.L_prec ∧
    4 * sc.k_gap_b + sc.S₂_b ≤ sc.L_prec ∧ 4 * sc.k_gap_p + sc.S₂_p ≤ sc.L_prec ∧
    3 * maxWt ≤ sc.M_nat ∧ sc.L_prec < 2 ^ sc.L_prec at hL_ge
  change 4 * sc.M_nat < 2 ^ B at h4M_lt
  change 20 * sc.L_prec + 16 * g_inv + 64 < 2 ^ B at hL_lt
  set logG := Nat.log2 (16 * g_inv) + 1
  have hlogG_le : logG ≤ 16 * g_inv + 1 := by have := Nat.log2_le_self (16 * g_inv); dsimp only [logG]; omega
  have hpowB : 64 < 2 ^ B := by have : 2 ^ 16 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega
  have hbpB : ∀ off ≤ 48, bp + off < 2 ^ B := fun off hoff => by omega
  have hbpM : ∀ off ≤ 40, bp + off < M := fun off hoff => by omega
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
  have h2B : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by omega)
  have h3B : (bitsOfNat 3).length ≤ B := bitsLen_of_lt (by omega)
  have h4B : (bitsOfNat 4).length ≤ B := bitsLen_of_lt (by omega)
  let a1 := s.setReg rDR_T1 2
  have ha1 : (RAMProg.setConst rDR_T1 2).ExecIn s a1 1 B M := execIn_setConst hs_bd h2B
  have ba1 : a1.Bounded B M := hs_bd.setReg h2B
  let a2 := a1.setReg rDR_T2 3
  have ha2 : (RAMProg.setConst rDR_T2 3).ExecIn a1 a2 1 B M := execIn_setConst ba1 h3B
  have ba2 : a2.Bounded B M := ba1.setReg h3B
  let a3 := a2.setReg rDR_T2 (3 * maxWt)
  have ha3 : (RAMProg.mul rDR_T2 rS_MaxWt rDR_T2).ExecIn a2 a3 1 B M := by
    have h1 : a2.regs rDR_T2 = 3 := by simp [a2, RAMState.setReg]
    have h2 : a2.regs rS_MaxWt = maxWt := by simp [a2, a1, RAMState.setReg, Fin.ext_iff, hMW]
    simpa [a3, h1, h2] using execIn_mul (a := rDR_T2) (b := rS_MaxWt) (dst := rDR_T2) ba2
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have ba3 : a3.Bounded B M := ba2.setReg (bitsLen_of_lt (by omega))
  obtain ⟨a4, ha4, ba4, ha4_M, ha4_o, ha4_m, ha4_i, ha4_ou⟩ :=
    progDR_max_execIn rDR_T1 rDR_T2 rS_M (by decide) (by decide) ba3 (by omega)
  have ha4_M' : a4.regs rS_M = sc.M_nat := by
    rw [ha4_M]; simp [a3, a2, a1, RAMState.setReg, Fin.ext_iff, sc, mkSpectralSchedule]
  have ha4_par : a4.regs rDR_Par = bp := by
    rw [ha4_o rDR_Par (by decide) (by decide)]; simp [a3, a2, a1, RAMState.setReg, Fin.ext_iff, hPar]
  obtain ⟨a5, ha5, ba5, ha5_mM, ha5_ag, ha5_o, ha5_i, ha5_ou⟩ :=
    progDR_storePar_execIn pScM rS_M (by decide) ba4 ha4_par (hbpB pScM (by decide)) (hbpM pScM (by decide))
  let a6 := a5.setReg rDR_T1 4
  have ha6 : (RAMProg.setConst rDR_T1 4).ExecIn a5 a6 1 B M := execIn_setConst ba5 h4B
  have ba6 : a6.Bounded B M := ba5.setReg h4B
  have ha5_M : a5.regs rS_M = sc.M_nat := by rw [ha5_o rS_M (by decide), ha4_M']
  let a7 := a6.setReg rDR_T1 (4 * sc.M_nat)
  have ha7 : (RAMProg.mul rDR_T1 rS_M rDR_T1).ExecIn a6 a7 1 B M := by
    have h1 : a6.regs rDR_T1 = 4 := by simp [a6, RAMState.setReg]
    have h2 : a6.regs rS_M = sc.M_nat := by simp [a6, RAMState.setReg, Fin.ext_iff, ha5_M]
    simpa [a7, h1, h2] using execIn_mul (a := rDR_T1) (b := rS_M) (dst := rDR_T1) ba6
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have ba7 : a7.Bounded B M := ba6.setReg (bitsLen_of_lt (by omega))
  obtain ⟨a8, ha8, ba8, ha8_T1, ha8_o, ha8_m, ha8_i, ha8_ou⟩ := progDR_log2_execIn rDR_T1 rDR_T1 ba7 (by omega)
  have ha7_T1 : a7.regs rDR_T1 = 4 * sc.M_nat := by simp [a7, RAMState.setReg]
  rw [ha7_T1] at ha8 ha8_T1
  let a9 := a8.setReg rDR_T2 1
  have ha9 : (RAMProg.setConst rDR_T2 1).ExecIn a8 a9 1 B M := execIn_setConst ba8 h1B
  have ba9 : a9.Bounded B M := ba8.setReg h1B
  let a10 := a9.setReg rS_P sc.p
  have ha10 : (RAMProg.add rDR_T1 rDR_T2 rS_P).ExecIn a9 a10 1 B M := by
    have h1 : a9.regs rDR_T1 = Nat.log2 (4 * sc.M_nat) := by simp [a9, RAMState.setReg, Fin.ext_iff, ha8_T1]
    have h2 : a9.regs rDR_T2 = 1 := by simp [a9, RAMState.setReg]
    have hp : Nat.log2 (4 * sc.M_nat) + 1 = sc.p := rfl
    simpa [a10, h1, h2, hp] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rS_P) ba9
      (by rw [h1, h2, hp]; exact bitsLen_of_lt (by omega))
  have ba10 : a10.Bounded B M := ba9.setReg (bitsLen_of_lt (by omega))
  have ha10_par : a10.regs rDR_Par = bp := by
    simp [a10, a9, RAMState.setReg, Fin.ext_iff]
    rw [ha8_o rDR_Par (by decide) (by decide)]
    simp [a7, a6, RAMState.setReg, Fin.ext_iff, ha5_o rDR_Par (by decide), ha4_par]
  obtain ⟨a11, ha11, ba11, ha11_mP, ha11_ag, ha11_o, ha11_i, ha11_ou⟩ :=
    progDR_storePar_execIn pScP rS_P (by decide) ba10 ha10_par (hbpB pScP (by decide)) (hbpM pScP (by decide))
  have ha11_P : a11.regs rS_P = sc.p := by rw [ha11_o rS_P (by decide)]; simp [a10, RAMState.setReg]
  let a12 := a11.setReg rDR_T1 (logG + 2)
  have ha12 : (RAMProg.setConst rDR_T1 (logG + 2)).ExecIn a11 a12 1 B M := execIn_setConst ba11 (bitsLen_of_lt (by omega))
  have ba12 : a12.Bounded B M := ba11.setReg (bitsLen_of_lt (by omega))
  let a13 := a12.setReg rS_Kgp sc.k_gap_p
  have ha13 : (RAMProg.add rS_P rDR_T1 rS_Kgp).ExecIn a12 a13 1 B M := by
    have h1 : a12.regs rS_P = sc.p := by simp [a12, RAMState.setReg, Fin.ext_iff, ha11_P]
    have h2 : a12.regs rDR_T1 = logG + 2 := by simp [a12, RAMState.setReg]
    have hkgp : sc.p + (logG + 2) = sc.k_gap_p := by dsimp only [sc, mkSpectralSchedule, logG]; omega
    simpa [a13, h1, h2, hkgp] using execIn_add (a := rS_P) (b := rDR_T1) (dst := rS_Kgp) ba12
      (by rw [h1, h2, hkgp]; exact bitsLen_of_lt (by omega))
  have ba13 : a13.Bounded B M := ba12.setReg (bitsLen_of_lt (by omega))
  have ha13_pres : ∀ r : Fin 80, 28 ≤ r.val → r ≠ rDR_T1 → r ≠ rDR_T2 → r ≠ rDR_T4 →
      r ≠ rS_M → r ≠ rS_P → r ≠ rS_Kgp → a13.regs r = s.regs r := fun r hr h1 h2 h4 hM hP hK => by
    simp only [a13, a12, RAMState.setReg, Function.update_of_ne hK, Function.update_of_ne h1]
    rw [ha11_o r h4]
    simp only [a10, a9, RAMState.setReg, Function.update_of_ne hP, Function.update_of_ne h2]
    rw [ha8_o r hr h1]
    simp only [a7, a6, RAMState.setReg, Function.update_of_ne h1]
    rw [ha5_o r h4, ha4_o r hM h4]
    simp only [a3, a2, a1, RAMState.setReg, Function.update_of_ne h2, Function.update_of_ne h1]
  let a14 := a13.setReg rDR_T1 (sc.p + B_acc)
  have ha14 : (RAMProg.add rS_P rS_BAcc rDR_T1).ExecIn a13 a14 1 B M := by
    have h1 : a13.regs rS_P = sc.p := by simp [a13, a12, RAMState.setReg, Fin.ext_iff, ha11_P]
    have h2 : a13.regs rS_BAcc = B_acc := by
      rw [ha13_pres rS_BAcc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hBA]
    simpa [a14, h1, h2] using execIn_add (a := rS_P) (b := rS_BAcc) (dst := rDR_T1) ba13
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have ba14 : a14.Bounded B M := ba13.setReg (bitsLen_of_lt (by omega))
  let a15 := a14.setReg rDR_T2 (logG + 3)
  have ha15 : (RAMProg.setConst rDR_T2 (logG + 3)).ExecIn a14 a15 1 B M := execIn_setConst ba14 (bitsLen_of_lt (by omega))
  have ba15 : a15.Bounded B M := ba14.setReg (bitsLen_of_lt (by omega))
  let a16 := a15.setReg rS_Kgb sc.k_gap_b
  have ha16 : (RAMProg.add rDR_T1 rDR_T2 rS_Kgb).ExecIn a15 a16 1 B M := by
    have h1 : a15.regs rDR_T1 = sc.p + B_acc := by simp [a15, a14, RAMState.setReg, Fin.ext_iff]
    have h2 : a15.regs rDR_T2 = logG + 3 := by simp [a15, RAMState.setReg]
    have hkgb : sc.p + B_acc + (logG + 3) = sc.k_gap_b := by dsimp only [sc, mkSpectralSchedule, logG]; omega
    simpa [a16, h1, h2, hkgb] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rS_Kgb) ba15
      (by rw [h1, h2, hkgb]; exact bitsLen_of_lt (by omega))
  have ba16 : a16.Bounded B M := ba15.setReg (bitsLen_of_lt (by omega))
  have ha16_par : a16.regs rDR_Par = bp := by
    simp [a16, a15, a14, RAMState.setReg, Fin.ext_iff]
    rw [ha13_pres rDR_Par (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hPar]
  obtain ⟨a17, ha17, ba17, ha17_mT, ha17_ag, ha17_o, ha17_i, ha17_ou⟩ :=
    progDR_storePar_execIn pScT rS_Kgb (by decide) ba16 ha16_par (hbpB pScT (by decide)) (hbpM pScT (by decide))
  have hch := ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq (ha7.seq (ha8.seq (ha9.seq
    (ha10.seq (ha11.seq (ha12.seq (ha13.seq (ha14.seq (ha15.seq (ha16.seq ha17)))))))))))))))
  refine ⟨a17, hch.mono (by omega) le_rfl le_rfl, ba17,
    by rw [ha17_o rDR_Par (by decide), ha16_par],
    by rw [ha17_o rS_MaxQ (by decide)]; simp [a16, a15, a14, RAMState.setReg, Fin.ext_iff]
       rw [ha13_pres rS_MaxQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMQ],
    by rw [ha17_o rS_MaxWt (by decide)]; simp [a16, a15, a14, RAMState.setReg, Fin.ext_iff]
       rw [ha13_pres rS_MaxWt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMW],
    by rw [ha17_o rS_BAcc (by decide)]; simp [a16, a15, a14, RAMState.setReg, Fin.ext_iff]
       rw [ha13_pres rS_BAcc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hBA],
    by rw [ha17_o rS_P (by decide)]; simp [a16, a15, a14, a13, a12, RAMState.setReg, Fin.ext_iff, ha11_P],
    by rw [ha17_o rS_Kgp (by decide)]; simp [a16, a15, a14, a13, RAMState.setReg, Fin.ext_iff],
    by rw [ha17_o rS_Kgb (by decide)]; simp [a16, RAMState.setReg],
    by rw [ha17_ag (bp + pScM) (by dsimp only [pScM, pScT]; omega)]
       change memRead a11.mem (bp + pScM) = sc.M_nat
       rw [ha11_ag (bp + pScM) (by dsimp only [pScM, pScP]; omega)]
       change memRead a8.mem (bp + pScM) = sc.M_nat
       rw [ha8_m]; change memRead a5.mem (bp + pScM) = sc.M_nat; rw [ha5_mM, ha4_M'],
    by rw [ha17_ag (bp + pScP) (by dsimp only [pScP, pScT]; omega)]
       change memRead a11.mem (bp + pScP) = sc.p; rw [ha11_mP]; simp [a10, RAMState.setReg],
    by rw [ha17_mT]; simp [a16, RAMState.setReg, sc, mkSpectralSchedule],
    fun addr h1 h2 h3 => by
      rw [ha17_ag addr h3]; change memRead a11.mem addr = memRead s.mem addr
      rw [ha11_ag addr h2]; change memRead a8.mem addr = memRead s.mem addr
      rw [ha8_m]; change memRead a5.mem addr = memRead s.mem addr
      rw [ha5_ag addr h1, ha4_m]; rfl,
    ha17_i.trans (ha11_i.trans (ha8_i.trans (ha5_i.trans ha4_i))),
    ha17_ou.trans (ha11_ou.trans (ha8_ou.trans (ha5_ou.trans ha4_ou)))⟩

private theorem progDR_sched2B_Sb_execIn
    {bp maxQ maxWt B_acc g_inv B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B)
    (hPar : s.regs rDR_Par = bp) (hMQ : s.regs rS_MaxQ = maxQ)
    (hKgb : s.regs rS_Kgb = (mkSpectralSchedule maxQ maxWt B_acc g_inv).k_gap_b)
    (hM_val : bp + 48 ≤ M) (hbp_lt : bp + 48 < 2 ^ B)
    (hL_lt : 20 * (mkSpectralSchedule maxQ maxWt B_acc g_inv).L_prec + 64 < 2 ^ B) :
    let sc := mkSpectralSchedule maxQ maxWt B_acc g_inv
    let S_b := 4 * sc.k_gap_b + sc.S₂_b
    ∃ s' : RAMState 80,
      progDR_sched2B_Sb.ExecIn s s' (12 * maxQ + 65) B M ∧
      s'.Bounded B M ∧ s'.regs rS_Sb = S_b ∧ memRead s'.mem (bp + pScSb) = S_b ∧
      (∀ r : Fin 80, 28 ≤ r.val → r ≠ rDR_T1 → r ≠ rDR_T2 → r ≠ rDR_T4 → r ≠ rS_Sb → s'.regs r = s.regs r) ∧
      (∀ addr, addr ≠ bp + pScSb → memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro sc S_b
  change s.regs rS_Kgb = sc.k_gap_b at hKgb
  have hL_ge := sc_basic_bounds maxQ maxWt B_acc g_inv
  change sc.p ≤ sc.k_gap_b ∧ sc.k_gap_p ≤ sc.L_prec ∧ sc.k_gap_b ≤ sc.L_prec ∧
    maxQ ≤ sc.L_prec ∧ B_acc ≤ sc.L_prec ∧ sc.B_proj ≤ sc.L_prec ∧
    S_b ≤ sc.L_prec ∧ 4 * sc.k_gap_p + sc.S₂_p ≤ sc.L_prec ∧
    3 * maxWt ≤ sc.M_nat ∧ sc.L_prec < 2 ^ sc.L_prec at hL_ge
  change 20 * sc.L_prec + 64 < 2 ^ B at hL_lt
  have hpowB : 64 < 2 ^ B := by have : 2 ^ 16 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
  have h3B : (bitsOfNat 3).length ≤ B := bitsLen_of_lt (by omega)
  have h4B : (bitsOfNat 4).length ≤ B := bitsLen_of_lt (by omega)
  have hlogB_le : Nat.log2 (3 * (maxQ + 3) + 1) ≤ 3 * (maxQ + 3) + 1 := Nat.log2_le_self _
  let b1 := s.setReg rDR_T1 3
  have hb1 : (RAMProg.setConst rDR_T1 3).ExecIn s b1 1 B M := execIn_setConst hs_bd h3B
  have bb1 : b1.Bounded B M := hs_bd.setReg h3B
  let b2 := b1.setReg rDR_T1 (maxQ + 3)
  have hb2 : (RAMProg.add rS_MaxQ rDR_T1 rDR_T1).ExecIn b1 b2 1 B M := by
    have h1 : b1.regs rS_MaxQ = maxQ := by simp [b1, RAMState.setReg, Fin.ext_iff, hMQ]
    have h2 : b1.regs rDR_T1 = 3 := by simp [b1, RAMState.setReg]
    simpa [b2, h1, h2] using execIn_add (a := rS_MaxQ) (b := rDR_T1) (dst := rDR_T1) bb1
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bb2 : b2.Bounded B M := bb1.setReg (bitsLen_of_lt (by omega))
  let b3 := b2.setReg rDR_T2 3
  have hb3 : (RAMProg.setConst rDR_T2 3).ExecIn b2 b3 1 B M := execIn_setConst bb2 h3B
  have bb3 : b3.Bounded B M := bb2.setReg h3B
  let b4 := b3.setReg rDR_T1 (3 * (maxQ + 3))
  have hb4 : (RAMProg.mul rDR_T2 rDR_T1 rDR_T1).ExecIn b3 b4 1 B M := by
    have h1 : b3.regs rDR_T2 = 3 := by simp [b3, RAMState.setReg]
    have h2 : b3.regs rDR_T1 = maxQ + 3 := by simp [b3, b2, RAMState.setReg, Fin.ext_iff]
    simpa [b4, h1, h2] using execIn_mul (a := rDR_T2) (b := rDR_T1) (dst := rDR_T1) bb3
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bb4 : b4.Bounded B M := bb3.setReg (bitsLen_of_lt (by omega))
  let b5 := b4.setReg rDR_T2 1
  have hb5 : (RAMProg.setConst rDR_T2 1).ExecIn b4 b5 1 B M := execIn_setConst bb4 h1B
  have bb5 : b5.Bounded B M := bb4.setReg h1B
  let b6 := b5.setReg rDR_T1 (3 * (maxQ + 3) + 1)
  have hb6 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn b5 b6 1 B M := by
    have h1 : b5.regs rDR_T1 = 3 * (maxQ + 3) := by simp [b5, b4, RAMState.setReg, Fin.ext_iff]
    have h2 : b5.regs rDR_T2 = 1 := by simp [b5, RAMState.setReg]
    simpa [b6, h1, h2] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bb5
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bb6 : b6.Bounded B M := bb5.setReg (bitsLen_of_lt (by omega))
  obtain ⟨b7, hb7, bb7, hb7_T1, hb7_o, hb7_m, hb7_i, hb7_ou⟩ := progDR_log2_execIn rDR_T1 rDR_T1 bb6 (by omega)
  have hb6_T1 : b6.regs rDR_T1 = 3 * (maxQ + 3) + 1 := by simp [b6, RAMState.setReg]
  rw [hb6_T1] at hb7 hb7_T1
  let b8 := b7.setReg rDR_T2 1
  have hb8 : (RAMProg.setConst rDR_T2 1).ExecIn b7 b8 1 B M := execIn_setConst bb7 h1B
  have bb8 : b8.Bounded B M := bb7.setReg h1B
  let b9 := b8.setReg rDR_T1 sc.S₂_b
  have hb9 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn b8 b9 1 B M := by
    have h1 : b8.regs rDR_T1 = Nat.log2 (3 * (maxQ + 3) + 1) := by simp [b8, RAMState.setReg, Fin.ext_iff, hb7_T1]
    have h2 : b8.regs rDR_T2 = 1 := by simp [b8, RAMState.setReg]
    have hs2 : Nat.log2 (3 * (maxQ + 3) + 1) + 1 = sc.S₂_b := rfl
    simpa [b9, h1, h2, hs2] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bb8
      (by rw [h1, h2, hs2]; exact bitsLen_of_lt (by dsimp only [S_b] at hL_ge; omega))
  have bb9 : b9.Bounded B M := bb8.setReg (bitsLen_of_lt (by dsimp only [S_b] at hL_ge; omega))
  let b10 := b9.setReg rDR_T2 4
  have hb10 : (RAMProg.setConst rDR_T2 4).ExecIn b9 b10 1 B M := execIn_setConst bb9 h4B
  have bb10 : b10.Bounded B M := bb9.setReg h4B
  have hb10_Kgb : b10.regs rS_Kgb = sc.k_gap_b := by
    simp [b10, b9, b8, RAMState.setReg, Fin.ext_iff]
    rw [hb7_o rS_Kgb (by decide) (by decide)]
    simp [b6, b5, b4, b3, b2, b1, RAMState.setReg, Fin.ext_iff, hKgb]
  let b11 := b10.setReg rDR_T2 (4 * sc.k_gap_b)
  have hb11 : (RAMProg.mul rDR_T2 rS_Kgb rDR_T2).ExecIn b10 b11 1 B M := by
    have h1 : b10.regs rDR_T2 = 4 := by simp [b10, RAMState.setReg]
    simpa [b11, h1, hb10_Kgb] using execIn_mul (a := rDR_T2) (b := rS_Kgb) (dst := rDR_T2) bb10
      (by rw [h1, hb10_Kgb]; exact bitsLen_of_lt (by omega))
  have bb11 : b11.Bounded B M := bb10.setReg (bitsLen_of_lt (by omega))
  let b12 := b11.setReg rS_Sb S_b
  have hb12 : (RAMProg.add rDR_T2 rDR_T1 rS_Sb).ExecIn b11 b12 1 B M := by
    have h1 : b11.regs rDR_T2 = 4 * sc.k_gap_b := by simp [b11, RAMState.setReg]
    have h2 : b11.regs rDR_T1 = sc.S₂_b := by simp [b11, b10, b9, RAMState.setReg, Fin.ext_iff]
    simpa [b12, h1, h2, S_b] using execIn_add (a := rDR_T2) (b := rDR_T1) (dst := rS_Sb) bb11
      (by rw [h1, h2]; exact bitsLen_of_lt (by dsimp only [S_b] at hL_ge; omega))
  have bb12 : b12.Bounded B M := bb11.setReg (bitsLen_of_lt (by omega))
  have hb12_pres : ∀ r : Fin 80, 28 ≤ r.val → r ≠ rDR_T1 → r ≠ rDR_T2 → r ≠ rS_Sb →
      b12.regs r = s.regs r := fun r hr h1 h2 hS => by
    simp only [b12, b11, b10, b9, b8, RAMState.setReg, Function.update_of_ne hS,
      Function.update_of_ne h2, Function.update_of_ne h1]
    rw [hb7_o r hr h1]
    simp only [b6, b5, b4, b3, b2, b1, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h2]
  obtain ⟨b13, hb13, bb13, hb13_mSb, hb13_ag, hb13_o, hb13_i, hb13_ou⟩ :=
    progDR_storePar_execIn pScSb rS_Sb (by decide) bb12
      (by rw [hb12_pres rDR_Par (by decide) (by decide) (by decide) (by decide), hPar])
      (by dsimp only [pScSb]; omega) (by dsimp only [pScSb]; omega)
  have hch := hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq (hb6.seq (hb7.seq (hb8.seq (hb9.seq (hb10.seq
    (hb11.seq (hb12.seq hb13)))))))))))
  exact ⟨b13, hch.mono (by omega) le_rfl le_rfl, bb13,
    by rw [hb13_o rS_Sb (by decide)]; simp [b12, RAMState.setReg],
    by rw [hb13_mSb]; simp [b12, RAMState.setReg],
    fun r hr h1 h2 h4 hS => by rw [hb13_o r h4, hb12_pres r hr h1 h2 hS],
    fun addr hne => by rw [hb13_ag addr hne]; change memRead b7.mem addr = memRead s.mem addr; rw [hb7_m]; rfl,
    hb13_i.trans hb7_i, hb13_ou.trans hb7_ou⟩

private theorem progDR_sched2B_Sp_execIn
    {bp maxQ maxWt B_acc g_inv B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B)
    (hPar : s.regs rDR_Par = bp) (hMQ : s.regs rS_MaxQ = maxQ) (hBA : s.regs rS_BAcc = B_acc)
    (hP : s.regs rS_P = (mkSpectralSchedule maxQ maxWt B_acc g_inv).p)
    (hKgp : s.regs rS_Kgp = (mkSpectralSchedule maxQ maxWt B_acc g_inv).k_gap_p)
    (hM_val : bp + 48 ≤ M) (hbp_lt : bp + 48 < 2 ^ B)
    (hL_lt : 20 * (mkSpectralSchedule maxQ maxWt B_acc g_inv).L_prec + 64 < 2 ^ B) :
    let sc := mkSpectralSchedule maxQ maxWt B_acc g_inv
    let S_p := 4 * sc.k_gap_p + sc.S₂_p
    ∃ s' : RAMState 80,
      progDR_sched2B_Sp.ExecIn s s' (12 * sc.B_proj + 65) B M ∧
      s'.Bounded B M ∧ s'.regs rS_BProj = sc.B_proj ∧ s'.regs rS_Sp = S_p ∧
      memRead s'.mem (bp + pScSp) = S_p ∧
      (∀ r : Fin 80, 28 ≤ r.val → r ≠ rDR_T1 → r ≠ rDR_T2 → r ≠ rDR_T4 → r ≠ rS_BProj → r ≠ rS_Sp →
        s'.regs r = s.regs r) ∧
      (∀ addr, addr ≠ bp + pScSp → memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro sc S_p
  change s.regs rS_P = sc.p at hP
  change s.regs rS_Kgp = sc.k_gap_p at hKgp
  have hL_ge := sc_basic_bounds maxQ maxWt B_acc g_inv
  change sc.p ≤ sc.k_gap_b ∧ sc.k_gap_p ≤ sc.L_prec ∧ sc.k_gap_b ≤ sc.L_prec ∧
    maxQ ≤ sc.L_prec ∧ B_acc ≤ sc.L_prec ∧ sc.B_proj ≤ sc.L_prec ∧
    4 * sc.k_gap_b + sc.S₂_b ≤ sc.L_prec ∧ S_p ≤ sc.L_prec ∧
    3 * maxWt ≤ sc.M_nat ∧ sc.L_prec < 2 ^ sc.L_prec at hL_ge
  change 20 * sc.L_prec + 64 < 2 ^ B at hL_lt
  have hpowB : 64 < 2 ^ B := by have : 2 ^ 16 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
  have h2B : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by omega)
  have h3B : (bitsOfNat 3).length ≤ B := bitsLen_of_lt (by omega)
  have h4B : (bitsOfNat 4).length ≤ B := bitsLen_of_lt (by omega)
  let b14 := s.setReg rDR_T1 (B_acc + maxQ)
  have hb14 : (RAMProg.add rS_BAcc rS_MaxQ rDR_T1).ExecIn s b14 1 B M := by
    simpa [b14, hBA, hMQ] using execIn_add (a := rS_BAcc) (b := rS_MaxQ) (dst := rDR_T1) hs_bd
      (by rw [hBA, hMQ]; exact bitsLen_of_lt (by omega))
  have bb14 : b14.Bounded B M := hs_bd.setReg (bitsLen_of_lt (by omega))
  let b15 := b14.setReg rDR_T1 (B_acc + maxQ + sc.p)
  have hb15 : (RAMProg.add rDR_T1 rS_P rDR_T1).ExecIn b14 b15 1 B M := by
    have h1 : b14.regs rDR_T1 = B_acc + maxQ := by simp [b14, RAMState.setReg]
    have h2 : b14.regs rS_P = sc.p := by simp [b14, RAMState.setReg, Fin.ext_iff, hP]
    simpa [b15, h1, h2] using execIn_add (a := rDR_T1) (b := rS_P) (dst := rDR_T1) bb14
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bb15 : b15.Bounded B M := bb14.setReg (bitsLen_of_lt (by omega))
  let b16 := b15.setReg rDR_T2 4
  have hb16 : (RAMProg.setConst rDR_T2 4).ExecIn b15 b16 1 B M := execIn_setConst bb15 h4B
  have bb16 : b16.Bounded B M := bb15.setReg h4B
  let b17 := b16.setReg rS_BProj sc.B_proj
  have hb17 : (RAMProg.add rDR_T1 rDR_T2 rS_BProj).ExecIn b16 b17 1 B M := by
    have h1 : b16.regs rDR_T1 = B_acc + maxQ + sc.p := by simp [b16, b15, RAMState.setReg, Fin.ext_iff]
    have h2 : b16.regs rDR_T2 = 4 := by simp [b16, RAMState.setReg]
    have hbp : B_acc + maxQ + sc.p + 4 = sc.B_proj := rfl
    simpa [b17, h1, h2, hbp] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rS_BProj) bb16
      (by rw [h1, h2, hbp]; exact bitsLen_of_lt (by omega))
  have bb17 : b17.Bounded B M := bb16.setReg (bitsLen_of_lt (by omega))
  let b18 := b17.setReg rDR_T1 2
  have hb18 : (RAMProg.setConst rDR_T1 2).ExecIn b17 b18 1 B M := execIn_setConst bb17 h2B
  have bb18 : b18.Bounded B M := bb17.setReg h2B
  let b19 := b18.setReg rDR_T1 (sc.B_proj + 2)
  have hb19 : (RAMProg.add rS_BProj rDR_T1 rDR_T1).ExecIn b18 b19 1 B M := by
    have h1 : b18.regs rS_BProj = sc.B_proj := by simp [b18, b17, RAMState.setReg, Fin.ext_iff]
    have h2 : b18.regs rDR_T1 = 2 := by simp [b18, RAMState.setReg]
    simpa [b19, h1, h2] using execIn_add (a := rS_BProj) (b := rDR_T1) (dst := rDR_T1) bb18
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bb19 : b19.Bounded B M := bb18.setReg (bitsLen_of_lt (by omega))
  let b20 := b19.setReg rDR_T2 3
  have hb20 : (RAMProg.setConst rDR_T2 3).ExecIn b19 b20 1 B M := execIn_setConst bb19 h3B
  have bb20 : b20.Bounded B M := bb19.setReg h3B
  let b21 := b20.setReg rDR_T1 (3 * (sc.B_proj + 2))
  have hb21 : (RAMProg.mul rDR_T2 rDR_T1 rDR_T1).ExecIn b20 b21 1 B M := by
    have h1 : b20.regs rDR_T2 = 3 := by simp [b20, RAMState.setReg]
    have h2 : b20.regs rDR_T1 = sc.B_proj + 2 := by simp [b20, b19, RAMState.setReg, Fin.ext_iff]
    simpa [b21, h1, h2] using execIn_mul (a := rDR_T2) (b := rDR_T1) (dst := rDR_T1) bb20
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bb21 : b21.Bounded B M := bb20.setReg (bitsLen_of_lt (by omega))
  let b22 := b21.setReg rDR_T2 1
  have hb22 : (RAMProg.setConst rDR_T2 1).ExecIn b21 b22 1 B M := execIn_setConst bb21 h1B
  have bb22 : b22.Bounded B M := bb21.setReg h1B
  let b23 := b22.setReg rDR_T1 (3 * (sc.B_proj + 2) + 1)
  have hb23 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn b22 b23 1 B M := by
    have h1 : b22.regs rDR_T1 = 3 * (sc.B_proj + 2) := by simp [b22, b21, RAMState.setReg, Fin.ext_iff]
    have h2 : b22.regs rDR_T2 = 1 := by simp [b22, RAMState.setReg]
    simpa [b23, h1, h2] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bb22
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bb23 : b23.Bounded B M := bb22.setReg (bitsLen_of_lt (by omega))
  obtain ⟨b24, hb24, bb24, hb24_T1, hb24_o, hb24_m, hb24_i, hb24_ou⟩ := progDR_log2_execIn rDR_T1 rDR_T1 bb23 (by omega)
  have hb23_T1 : b23.regs rDR_T1 = 3 * (sc.B_proj + 2) + 1 := by simp [b23, RAMState.setReg]
  rw [hb23_T1] at hb24 hb24_T1
  let b25 := b24.setReg rDR_T2 1
  have hb25 : (RAMProg.setConst rDR_T2 1).ExecIn b24 b25 1 B M := execIn_setConst bb24 h1B
  have bb25 : b25.Bounded B M := bb24.setReg h1B
  let b26 := b25.setReg rDR_T1 sc.S₂_p
  have hb26 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn b25 b26 1 B M := by
    have h1 : b25.regs rDR_T1 = Nat.log2 (3 * (sc.B_proj + 2) + 1) := by simp [b25, RAMState.setReg, Fin.ext_iff, hb24_T1]
    have h2 : b25.regs rDR_T2 = 1 := by simp [b25, RAMState.setReg]
    have hs2p : Nat.log2 (3 * (sc.B_proj + 2) + 1) + 1 = sc.S₂_p := rfl
    simpa [b26, h1, h2, hs2p] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bb25
      (by rw [h1, h2, hs2p]; exact bitsLen_of_lt (by dsimp only [S_p] at hL_ge; omega))
  have bb26 : b26.Bounded B M := bb25.setReg (bitsLen_of_lt (by dsimp only [S_p] at hL_ge; omega))
  let b27 := b26.setReg rDR_T2 4
  have hb27 : (RAMProg.setConst rDR_T2 4).ExecIn b26 b27 1 B M := execIn_setConst bb26 h4B
  have bb27 : b27.Bounded B M := bb26.setReg h4B
  have hb27_pres : ∀ r : Fin 80, 28 ≤ r.val → r ≠ rDR_T1 → r ≠ rDR_T2 → r ≠ rS_BProj →
      b27.regs r = s.regs r := fun r hr h1 h2 hBP => by
    simp only [b27, b26, b25, RAMState.setReg, Function.update_of_ne h2, Function.update_of_ne h1]
    rw [hb24_o r hr h1]
    simp only [b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, RAMState.setReg,
      Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne hBP]
  let b28 := b27.setReg rDR_T2 (4 * sc.k_gap_p)
  have hb28 : (RAMProg.mul rDR_T2 rS_Kgp rDR_T2).ExecIn b27 b28 1 B M := by
    have h1 : b27.regs rDR_T2 = 4 := by simp [b27, RAMState.setReg]
    have h2 : b27.regs rS_Kgp = sc.k_gap_p := by
      rw [hb27_pres rS_Kgp (by decide) (by decide) (by decide) (by decide), hKgp]
    simpa [b28, h1, h2] using execIn_mul (a := rDR_T2) (b := rS_Kgp) (dst := rDR_T2) bb27
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bb28 : b28.Bounded B M := bb27.setReg (bitsLen_of_lt (by omega))
  let b29 := b28.setReg rS_Sp S_p
  have hb29 : (RAMProg.add rDR_T2 rDR_T1 rS_Sp).ExecIn b28 b29 1 B M := by
    have h1 : b28.regs rDR_T2 = 4 * sc.k_gap_p := by simp [b28, RAMState.setReg]
    have h2 : b28.regs rDR_T1 = sc.S₂_p := by simp [b28, b27, b26, RAMState.setReg, Fin.ext_iff]
    simpa [b29, h1, h2, S_p] using execIn_add (a := rDR_T2) (b := rDR_T1) (dst := rS_Sp) bb28
      (by rw [h1, h2]; exact bitsLen_of_lt (by dsimp only [S_p] at hL_ge; omega))
  have bb29 : b29.Bounded B M := bb28.setReg (bitsLen_of_lt (by omega))
  have hb29_par : b29.regs rDR_Par = bp := by
    simp [b29, b28, RAMState.setReg, Fin.ext_iff]
    rw [hb27_pres rDR_Par (by decide) (by decide) (by decide) (by decide), hPar]
  obtain ⟨b30, hb30, bb30, hb30_mSp, hb30_ag, hb30_o, hb30_i, hb30_ou⟩ :=
    progDR_storePar_execIn pScSp rS_Sp (by decide) bb29 hb29_par
      (by dsimp only [pScSp]; omega) (by dsimp only [pScSp]; omega)
  have hch := hb14.seq (hb15.seq (hb16.seq (hb17.seq (hb18.seq (hb19.seq (hb20.seq (hb21.seq (hb22.seq
    (hb23.seq (hb24.seq (hb25.seq (hb26.seq (hb27.seq (hb28.seq (hb29.seq hb30)))))))))))))))
  exact ⟨b30, hch.mono (by omega) le_rfl le_rfl, bb30,
    by rw [hb30_o rS_BProj (by decide)]; simp [b29, b28, b27, b26, b25, RAMState.setReg, Fin.ext_iff]
       rw [hb24_o rS_BProj (by decide) (by decide)]; simp [b23, b22, b21, b20, b19, b18, b17, RAMState.setReg, Fin.ext_iff],
    by rw [hb30_o rS_Sp (by decide)]; simp [b29, RAMState.setReg],
    by rw [hb30_mSp]; simp [b29, RAMState.setReg],
    fun r hr h1 h2 h4 hBP hSp => by
      rw [hb30_o r h4]; simp only [b29, b28, RAMState.setReg, Function.update_of_ne hSp, Function.update_of_ne h2]
      exact hb27_pres r hr h1 h2 hBP,
    fun addr hne => by rw [hb30_ag addr hne]; change memRead b24.mem addr = memRead s.mem addr; rw [hb24_m]; rfl,
    hb30_i.trans hb24_i, hb30_ou.trans hb24_ou⟩

private theorem progDR_sched2B_L_execIn
    {bp maxQ maxWt B_acc g_inv B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B)
    (hPar : s.regs rDR_Par = bp) (hMQ : s.regs rS_MaxQ = maxQ)
    (hSb : s.regs rS_Sb = 4 * (mkSpectralSchedule maxQ maxWt B_acc g_inv).k_gap_b + (mkSpectralSchedule maxQ maxWt B_acc g_inv).S₂_b)
    (hSp : s.regs rS_Sp = 4 * (mkSpectralSchedule maxQ maxWt B_acc g_inv).k_gap_p + (mkSpectralSchedule maxQ maxWt B_acc g_inv).S₂_p)
    (hBP : s.regs rS_BProj = (mkSpectralSchedule maxQ maxWt B_acc g_inv).B_proj)
    (hM_val : bp + 48 ≤ M) (hbp_lt : bp + 48 < 2 ^ B)
    (hL_lt : 20 * (mkSpectralSchedule maxQ maxWt B_acc g_inv).L_prec + 64 < 2 ^ B) :
    let sc := mkSpectralSchedule maxQ maxWt B_acc g_inv
    ∃ s' : RAMState 80,
      progDR_sched2B_L.ExecIn s s' 20 B M ∧
      s'.Bounded B M ∧ s'.regs rS_LPrec = sc.L_prec ∧ memRead s'.mem (bp + pScL) = sc.L_prec ∧
      (∀ r : Fin 80, r ≠ rDR_T1 → r ≠ rDR_T2 → r ≠ rDR_T4 → r ≠ rS_LPrec → s'.regs r = s.regs r) ∧
      (∀ addr, addr ≠ bp + pScL → memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro sc
  set S_b := 4 * sc.k_gap_b + sc.S₂_b
  set S_p := 4 * sc.k_gap_p + sc.S₂_p
  change s.regs rS_Sb = S_b at hSb
  change s.regs rS_Sp = S_p at hSp
  change s.regs rS_BProj = sc.B_proj at hBP
  have hL_ge := sc_basic_bounds maxQ maxWt B_acc g_inv
  change sc.p ≤ sc.k_gap_b ∧ sc.k_gap_p ≤ sc.L_prec ∧ sc.k_gap_b ≤ sc.L_prec ∧
    maxQ ≤ sc.L_prec ∧ B_acc ≤ sc.L_prec ∧ sc.B_proj ≤ sc.L_prec ∧
    S_b ≤ sc.L_prec ∧ S_p ≤ sc.L_prec ∧ 3 * maxWt ≤ sc.M_nat ∧ sc.L_prec < 2 ^ sc.L_prec at hL_ge
  change 20 * sc.L_prec + 64 < 2 ^ B at hL_lt
  have hpowB : 64 < 2 ^ B := by have : 2 ^ 16 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega
  have h2B : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by omega)
  have h3B : (bitsOfNat 3).length ≤ B := bitsLen_of_lt (by omega)
  have h10B : (bitsOfNat 10).length ≤ B := bitsLen_of_lt (by omega)
  obtain ⟨b31, hb31, bb31, hb31_T1, hb31_o, hb31_m, hb31_i, hb31_ou⟩ :=
    progDR_max_execIn rS_Sb rS_Sp rDR_T1 (by decide) (by decide) hs_bd (by omega)
  rw [hSb, hSp] at hb31_T1
  let b32 := b31.setReg rDR_T2 3
  have hb32 : (RAMProg.setConst rDR_T2 3).ExecIn b31 b32 1 B M := execIn_setConst bb31 h3B
  have bb32 : b32.Bounded B M := bb31.setReg h3B
  let b33 := b32.setReg rDR_T1 (3 * max S_b S_p)
  have hb33 : (RAMProg.mul rDR_T2 rDR_T1 rDR_T1).ExecIn b32 b33 1 B M := by
    have h1 : b32.regs rDR_T2 = 3 := by simp [b32, RAMState.setReg]
    have h2 : b32.regs rDR_T1 = max S_b S_p := by simp [b32, RAMState.setReg, Fin.ext_iff, hb31_T1]
    simpa [b33, h1, h2] using execIn_mul (a := rDR_T2) (b := rDR_T1) (dst := rDR_T1) bb32
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bb33 : b33.Bounded B M := bb32.setReg (bitsLen_of_lt (by omega))
  let b34 := b33.setReg rDR_T1 (3 * max S_b S_p + sc.B_proj)
  have hb34 : (RAMProg.add rDR_T1 rS_BProj rDR_T1).ExecIn b33 b34 1 B M := by
    have h1 : b33.regs rDR_T1 = 3 * max S_b S_p := by simp [b33, RAMState.setReg]
    have h2 : b33.regs rS_BProj = sc.B_proj := by
      simp [b33, b32, RAMState.setReg, Fin.ext_iff, hb31_o rS_BProj (by decide) (by decide), hBP]
    simpa [b34, h1, h2] using execIn_add (a := rDR_T1) (b := rS_BProj) (dst := rDR_T1) bb33
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bb34 : b34.Bounded B M := bb33.setReg (bitsLen_of_lt (by omega))
  let b35 := b34.setReg rDR_T2 2
  have hb35 : (RAMProg.setConst rDR_T2 2).ExecIn b34 b35 1 B M := execIn_setConst bb34 h2B
  have bb35 : b35.Bounded B M := bb34.setReg h2B
  let b36 := b35.setReg rDR_T2 (2 * maxQ)
  have hb36 : (RAMProg.mul rDR_T2 rS_MaxQ rDR_T2).ExecIn b35 b36 1 B M := by
    have h1 : b35.regs rDR_T2 = 2 := by simp [b35, RAMState.setReg]
    have h2 : b35.regs rS_MaxQ = maxQ := by
      simp [b35, b34, b33, b32, RAMState.setReg, Fin.ext_iff, hb31_o rS_MaxQ (by decide) (by decide), hMQ]
    simpa [b36, h1, h2] using execIn_mul (a := rDR_T2) (b := rS_MaxQ) (dst := rDR_T2) bb35
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bb36 : b36.Bounded B M := bb35.setReg (bitsLen_of_lt (by omega))
  let b37 := b36.setReg rDR_T1 (3 * max S_b S_p + sc.B_proj + 2 * maxQ)
  have hb37 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn b36 b37 1 B M := by
    have h1 : b36.regs rDR_T1 = 3 * max S_b S_p + sc.B_proj := by simp [b36, b35, b34, RAMState.setReg, Fin.ext_iff]
    have h2 : b36.regs rDR_T2 = 2 * maxQ := by simp [b36, RAMState.setReg]
    simpa [b37, h1, h2] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bb36
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bb37 : b37.Bounded B M := bb36.setReg (bitsLen_of_lt (by omega))
  let b38 := b37.setReg rDR_T2 10
  have hb38 : (RAMProg.setConst rDR_T2 10).ExecIn b37 b38 1 B M := execIn_setConst bb37 h10B
  have bb38 : b38.Bounded B M := bb37.setReg h10B
  let b39 := b38.setReg rS_LPrec sc.L_prec
  have hb39 : (RAMProg.add rDR_T1 rDR_T2 rS_LPrec).ExecIn b38 b39 1 B M := by
    have h1 : b38.regs rDR_T1 = 3 * max S_b S_p + sc.B_proj + 2 * maxQ := by simp [b38, b37, RAMState.setReg, Fin.ext_iff]
    have h2 : b38.regs rDR_T2 = 10 := by simp [b38, RAMState.setReg]
    have hl : 3 * max S_b S_p + sc.B_proj + 2 * maxQ + 10 = sc.L_prec := rfl
    simpa [b39, h1, h2, hl] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rS_LPrec) bb38
      (by rw [h1, h2, hl]; exact bitsLen_of_lt (by omega))
  have bb39 : b39.Bounded B M := bb38.setReg (bitsLen_of_lt (by omega))
  have hb39_pres : ∀ r : Fin 80, r ≠ rDR_T1 → r ≠ rDR_T2 → r ≠ rDR_T4 → r ≠ rS_LPrec →
      b39.regs r = s.regs r := fun r h1 h2 h4 hL => by
    simp only [b39, b38, b37, b36, b35, b34, b33, b32, RAMState.setReg,
      Function.update_of_ne hL, Function.update_of_ne h2, Function.update_of_ne h1]
    exact hb31_o r h1 h4
  obtain ⟨b40, hb40, bb40, hb40_mL, hb40_ag, hb40_o, hb40_i, hb40_ou⟩ :=
    progDR_storePar_execIn pScL rS_LPrec (by decide) bb39
      (by rw [hb39_pres rDR_Par (by decide) (by decide) (by decide) (by decide), hPar])
      (by dsimp only [pScL]; omega) (by dsimp only [pScL]; omega)
  have hch := hb31.seq (hb32.seq (hb33.seq (hb34.seq (hb35.seq (hb36.seq (hb37.seq (hb38.seq (hb39.seq hb40))))))))
  exact ⟨b40, hch.mono (by decide) le_rfl le_rfl, bb40,
    by rw [hb40_o rS_LPrec (by decide)]; simp [b39, RAMState.setReg],
    by rw [hb40_mL]; simp [b39, RAMState.setReg],
    fun r h1 h2 h4 hL => by rw [hb40_o r h4, hb39_pres r h1 h2 h4 hL],
    fun addr hne => by rw [hb40_ag addr hne]; change memRead b31.mem addr = memRead s.mem addr; rw [hb31_m],
    hb40_i.trans hb31_i, hb40_ou.trans hb31_ou⟩

private theorem progDR_sched2C_pows_execIn
    {bp maxQ maxWt B_acc g_inv B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B)
    (hPar : s.regs rDR_Par = bp)
    (hP : s.regs rS_P = (mkSpectralSchedule maxQ maxWt B_acc g_inv).p)
    (hKgb : s.regs rS_Kgb = (mkSpectralSchedule maxQ maxWt B_acc g_inv).k_gap_b)
    (hLP : s.regs rS_LPrec = (mkSpectralSchedule maxQ maxWt B_acc g_inv).L_prec)
    (hM_val : bp + 48 ≤ M) (hbp_lt : bp + 48 < 2 ^ B)
    (h2L_lt : 2 * 2 ^ (mkSpectralSchedule maxQ maxWt B_acc g_inv).L_prec + 64 < 2 ^ B) :
    let sc := mkSpectralSchedule maxQ maxWt B_acc g_inv
    ∃ s' : RAMState 80,
      progDR_sched2C_pows.ExecIn s s' (15 * sc.L_prec + 45) B M ∧
      s'.Bounded B M ∧ s'.regs rS_PowL = 2 ^ sc.L_prec ∧
      memRead s'.mem (bp + pScDelta) = sc.δ_int ∧
      memRead s'.mem (bp + pPowL) = 2 ^ sc.L_prec ∧
      memRead s'.mem (bp + pPowP) = 2 ^ sc.p ∧
      (∀ r : Fin 80, 28 ≤ r.val → r ≠ rDR_T1 → r ≠ rDR_T4 → r ≠ rS_PowL → s'.regs r = s.regs r) ∧
      (∀ addr, addr ≠ bp + pScDelta → addr ≠ bp + pPowL → addr ≠ bp + pPowP →
        memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro sc
  change s.regs rS_P = sc.p at hP
  change s.regs rS_Kgb = sc.k_gap_b at hKgb
  change s.regs rS_LPrec = sc.L_prec at hLP
  have hL_ge := sc_basic_bounds maxQ maxWt B_acc g_inv
  change sc.p ≤ sc.k_gap_b ∧ sc.k_gap_p ≤ sc.L_prec ∧ sc.k_gap_b ≤ sc.L_prec ∧
    maxQ ≤ sc.L_prec ∧ B_acc ≤ sc.L_prec ∧ sc.B_proj ≤ sc.L_prec ∧
    4 * sc.k_gap_b + sc.S₂_b ≤ sc.L_prec ∧ 4 * sc.k_gap_p + sc.S₂_p ≤ sc.L_prec ∧
    3 * maxWt ≤ sc.M_nat ∧ sc.L_prec < 2 ^ sc.L_prec at hL_ge
  change 2 * 2 ^ sc.L_prec + 64 < 2 ^ B at h2L_lt
  have h2L_pos : 1 ≤ 2 ^ sc.L_prec := Nat.one_le_two_pow
  have hδ_le : 2 ^ (sc.L_prec + sc.p - sc.k_gap_b) ≤ 2 ^ sc.L_prec := Nat.pow_le_pow_right (by omega) (by omega)
  have hp_le : 2 ^ sc.p ≤ 2 ^ sc.L_prec := Nat.pow_le_pow_right (by omega) (by omega)
  let c1 := s.setReg rDR_T1 (sc.L_prec + sc.p)
  have hc1 : (RAMProg.add rS_LPrec rS_P rDR_T1).ExecIn s c1 1 B M := by
    simpa [c1, hLP, hP] using execIn_add (a := rS_LPrec) (b := rS_P) (dst := rDR_T1) hs_bd
      (by rw [hLP, hP]; exact bitsLen_of_lt (by omega))
  have bc1 : c1.Bounded B M := hs_bd.setReg (bitsLen_of_lt (by omega))
  let c2 := c1.setReg rDR_T1 (sc.L_prec + sc.p - sc.k_gap_b)
  have hc2 : (RAMProg.sub rDR_T1 rS_Kgb rDR_T1).ExecIn c1 c2 1 B M := by
    have h1 : c1.regs rDR_T1 = sc.L_prec + sc.p := by simp [c1, RAMState.setReg]
    have h2 : c1.regs rS_Kgb = sc.k_gap_b := by simp [c1, RAMState.setReg, Fin.ext_iff, hKgb]
    simpa [c2, h1, h2] using execIn_sub (a := rDR_T1) (b := rS_Kgb) (dst := rDR_T1) bc1
  have bc2 : c2.Bounded B M := (hc2.choose_spec.2.invariants).2.1
  have hc2_T1 : c2.regs rDR_T1 = sc.L_prec + sc.p - sc.k_gap_b := by simp [c2, RAMState.setReg]
  obtain ⟨c3, hc3, bc3, hc3_T1, hc3_o, hc3_m, hc3_i, hc3_ou⟩ :=
    progDR_pow2_execIn rDR_T1 rDR_T1 bc2 (by omega) (by rw [hc2_T1]; omega)
  rw [hc2_T1] at hc3 hc3_T1
  have hc3_par : c3.regs rDR_Par = bp := by
    rw [hc3_o rDR_Par (by decide) (by decide)]; simp [c2, c1, RAMState.setReg, Fin.ext_iff, hPar]
  obtain ⟨c4, hc4, bc4, hc4_mDel, hc4_ag, hc4_o, hc4_i, hc4_ou⟩ :=
    progDR_storePar_execIn pScDelta rDR_T1 (by decide) bc3 hc3_par
      (by dsimp only [pScDelta]; omega) (by dsimp only [pScDelta]; omega)
  have hc4_LP : c4.regs rS_LPrec = sc.L_prec := by
    rw [hc4_o rS_LPrec (by decide), hc3_o rS_LPrec (by decide) (by decide)]
    simp [c2, c1, RAMState.setReg, Fin.ext_iff, hLP]
  obtain ⟨c5, hc5, bc5, hc5_PowL, hc5_o, hc5_m, hc5_i, hc5_ou⟩ :=
    progDR_pow2_execIn rS_LPrec rS_PowL bc4 (by omega) (by rw [hc4_LP]; omega)
  rw [hc4_LP] at hc5 hc5_PowL
  have hc5_par : c5.regs rDR_Par = bp := by rw [hc5_o rDR_Par (by decide) (by decide), hc4_o rDR_Par (by decide), hc3_par]
  obtain ⟨c6, hc6, bc6, hc6_mPL, hc6_ag, hc6_o, hc6_i, hc6_ou⟩ :=
    progDR_storePar_execIn pPowL rS_PowL (by decide) bc5 hc5_par
      (by dsimp only [pPowL]; omega) (by dsimp only [pPowL]; omega)
  have hc6_P : c6.regs rS_P = sc.p := by
    rw [hc6_o rS_P (by decide), hc5_o rS_P (by decide) (by decide), hc4_o rS_P (by decide),
        hc3_o rS_P (by decide) (by decide)]
    simp [c2, c1, RAMState.setReg, Fin.ext_iff, hP]
  obtain ⟨c7, hc7, bc7, hc7_T1, hc7_o, hc7_m, hc7_i, hc7_ou⟩ :=
    progDR_pow2_execIn rS_P rDR_T1 bc6 (by omega) (by rw [hc6_P]; omega)
  rw [hc6_P] at hc7 hc7_T1
  have hc7_par : c7.regs rDR_Par = bp := by rw [hc7_o rDR_Par (by decide) (by decide), hc6_o rDR_Par (by decide), hc5_par]
  obtain ⟨c8, hc8, bc8, hc8_mPP, hc8_ag, hc8_o, hc8_i, hc8_ou⟩ :=
    progDR_storePar_execIn pPowP rDR_T1 (by decide) bc7 hc7_par
      (by dsimp only [pPowP]; omega) (by dsimp only [pPowP]; omega)
  have hch := hc1.seq (hc2.seq (hc3.seq (hc4.seq (hc5.seq (hc6.seq (hc7.seq hc8))))))
  exact ⟨c8, hch.mono (by omega) le_rfl le_rfl, bc8,
    by rw [hc8_o rS_PowL (by decide), hc7_o rS_PowL (by decide) (by decide), hc6_o rS_PowL (by decide), hc5_PowL],
    by rw [hc8_ag (bp + pScDelta) (by dsimp only [pScDelta, pPowP]; omega), hc7_m,
           hc6_ag (bp + pScDelta) (by dsimp only [pScDelta, pPowL]; omega), hc5_m, hc4_mDel, hc3_T1]; rfl,
    by rw [hc8_ag (bp + pPowL) (by dsimp only [pPowL, pPowP]; omega), hc7_m, hc6_mPL, hc5_PowL],
    by rw [hc8_mPP, hc7_T1],
    fun r hr h1 h4 hPL => by
      rw [hc8_o r h4, hc7_o r hr h1, hc6_o r h4, hc5_o r hr hPL, hc4_o r h4, hc3_o r hr h1]
      simp only [c2, c1, RAMState.setReg, Function.update_of_ne h1],
    fun addr h1 h2 h3 => by
      rw [hc8_ag addr h3, hc7_m, hc6_ag addr h2, hc5_m, hc4_ag addr h1, hc3_m]; rfl,
    hc8_i.trans (hc7_i.trans (hc6_i.trans (hc5_i.trans (hc4_i.trans hc3_i)))),
    hc8_ou.trans (hc7_ou.trans (hc6_ou.trans (hc5_ou.trans (hc4_ou.trans hc3_ou))))⟩

private theorem progDR_sched2C_consts_execIn (k_cut g_inv : ℕ)
    {bp L_prec B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B) (hg1 : 1 ≤ g_inv)
    (hPar : s.regs rDR_Par = bp) (hPowL : s.regs rS_PowL = 2 ^ L_prec)
    (hM_val : bp + 48 ≤ M) (hbp_lt : bp + 48 < 2 ^ B)
    (hB_val : 200 * 2 ^ L_prec + 2 ^ (2 * L_prec + k_cut + 1) + 16 * g_inv + 2 ^ (k_cut + 1) + 256 < 2 ^ B) :
    ∃ s' : RAMState 80,
      (progDR_sched2C_consts k_cut g_inv).ExecIn s s' 45 B M ∧
      s'.Bounded B M ∧
      memRead s'.mem (bp + pScTauOff) = encInt (((2 * 2 ^ L_prec) / max 1 g_inv : ℕ) : ℤ) ∧
      memRead s'.mem (bp + pCNeg99) = encInt ((-99 : ℤ) * (2 : ℤ) ^ L_prec) ∧
      memRead s'.mem (bp + pCPos1) = encInt ((1 : ℤ) * (2 : ℤ) ^ L_prec) ∧
      memRead s'.mem (bp + pPowK) = 2 ^ k_cut ∧
      memRead s'.mem (bp + pPow2LK1) = 2 ^ (2 * L_prec + k_cut + 1) ∧
      (∀ r : Fin 80, r ≠ rDR_T1 → r ≠ rDR_T2 → r ≠ rDR_T3 → r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      (∀ addr, addr ≠ bp + pScTauOff → addr ≠ bp + pCNeg99 → addr ≠ bp + pCPos1 →
        addr ≠ bp + pPowK → addr ≠ bp + pPow2LK1 → memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  have h2L_pos : 1 ≤ 2 ^ L_prec := Nat.one_le_two_pow
  have h2LK_pos : 1 ≤ 2 ^ (2 * L_prec + k_cut + 1) := Nat.one_le_two_pow
  have h2k1_pos : 1 ≤ 2 ^ (k_cut + 1) := Nat.one_le_two_pow
  have hpowB : 256 < 2 ^ B := by have : 2 ^ 16 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
  have h2B : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by omega)
  have h198B : (bitsOfNat 198).length ≤ B := bitsLen_of_lt (by omega)
  have h2L2_le : 2 ^ L_prec * 2 ^ L_prec ≤ 2 ^ (2 * L_prec + k_cut + 1) := by
    rw [pow2_two_mul_add_succ]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have h2k_le : 2 ^ k_cut ≤ 2 ^ (k_cut + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hdiv_le : (2 * 2 ^ L_prec) / g_inv ≤ 2 * 2 ^ L_prec := Nat.div_le_self _ _
  let c9 := s.setReg rDR_T1 2
  have hc9 : (RAMProg.setConst rDR_T1 2).ExecIn s c9 1 B M := execIn_setConst hs_bd h2B
  have bc9 : c9.Bounded B M := hs_bd.setReg h2B
  let c10 := c9.setReg rDR_T2 (2 * 2 ^ L_prec)
  have hc10 : (RAMProg.mul rDR_T1 rS_PowL rDR_T2).ExecIn c9 c10 1 B M := by
    have h1 : c9.regs rDR_T1 = 2 := by simp [c9, RAMState.setReg]
    have h2 : c9.regs rS_PowL = 2 ^ L_prec := by simp [c9, RAMState.setReg, Fin.ext_iff, hPowL]
    simpa [c10, h1, h2] using execIn_mul (a := rDR_T1) (b := rS_PowL) (dst := rDR_T2) bc9
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bc10 : c10.Bounded B M := bc9.setReg (bitsLen_of_lt (by omega))
  let c11 := c10.setReg rDR_T3 g_inv
  have hc11 : (RAMProg.setConst rDR_T3 g_inv).ExecIn c10 c11 1 B M := execIn_setConst bc10 (bitsLen_of_lt (by omega))
  have bc11 : c11.Bounded B M := bc10.setReg (bitsLen_of_lt (by omega))
  let c12 := c11.setReg rDR_T2 ((2 * 2 ^ L_prec) / g_inv)
  have hc12 : (RAMProg.div rDR_T2 rDR_T3 rDR_T2).ExecIn c11 c12 1 B M := by
    have h1 : c11.regs rDR_T2 = 2 * 2 ^ L_prec := by simp [c11, c10, RAMState.setReg, Fin.ext_iff]
    have h2 : c11.regs rDR_T3 = g_inv := by simp [c11, RAMState.setReg]
    simpa [c12, h1, h2] using execIn_div (a := rDR_T2) (b := rDR_T3) (dst := rDR_T2) bc11
  have bc12 : c12.Bounded B M := (hc12.choose_spec.2.invariants).2.1
  let c13 := c12.setReg rDR_T2 (2 * ((2 * 2 ^ L_prec) / g_inv))
  have hc13 : (RAMProg.mul rDR_T1 rDR_T2 rDR_T2).ExecIn c12 c13 1 B M := by
    have h1 : c12.regs rDR_T1 = 2 := by simp [c12, c11, c10, c9, RAMState.setReg, Fin.ext_iff]
    have h2 : c12.regs rDR_T2 = (2 * 2 ^ L_prec) / g_inv := by simp [c12, RAMState.setReg]
    simpa [c13, h1, h2] using execIn_mul (a := rDR_T1) (b := rDR_T2) (dst := rDR_T2) bc12
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bc13 : c13.Bounded B M := bc12.setReg (bitsLen_of_lt (by omega))
  have hc13_par : c13.regs rDR_Par = bp := by simp [c13, c12, c11, c10, c9, RAMState.setReg, Fin.ext_iff, hPar]
  obtain ⟨c14, hc14, bc14, hc14_mTau, hc14_ag, hc14_o, hc14_i, hc14_ou⟩ :=
    progDR_storePar_execIn pScTauOff rDR_T2 (by decide) bc13 hc13_par
      (by dsimp only [pScTauOff]; omega) (by dsimp only [pScTauOff]; omega)
  have htau_enc : 2 * ((2 * 2 ^ L_prec) / g_inv) = encInt (((2 * 2 ^ L_prec) / max 1 g_inv : ℕ) : ℤ) := by
    rw [max_eq_right hg1, encInt_natCast_eq]
  have hc14_PowL : c14.regs rS_PowL = 2 ^ L_prec := by
    rw [hc14_o rS_PowL (by decide)]; simp [c13, c12, c11, c10, c9, RAMState.setReg, Fin.ext_iff, hPowL]
  let c15 := c14.setReg rDR_T1 198
  have hc15 : (RAMProg.setConst rDR_T1 198).ExecIn c14 c15 1 B M := execIn_setConst bc14 h198B
  have bc15 : c15.Bounded B M := bc14.setReg h198B
  let c16 := c15.setReg rDR_T1 (198 * 2 ^ L_prec)
  have hc16 : (RAMProg.mul rDR_T1 rS_PowL rDR_T1).ExecIn c15 c16 1 B M := by
    have h1 : c15.regs rDR_T1 = 198 := by simp [c15, RAMState.setReg]
    have h2 : c15.regs rS_PowL = 2 ^ L_prec := by simp [c15, RAMState.setReg, Fin.ext_iff, hc14_PowL]
    simpa [c16, h1, h2] using execIn_mul (a := rDR_T1) (b := rS_PowL) (dst := rDR_T1) bc15
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bc16 : c16.Bounded B M := bc15.setReg (bitsLen_of_lt (by omega))
  let c17 := c16.setReg rDR_T2 1
  have hc17 : (RAMProg.setConst rDR_T2 1).ExecIn c16 c17 1 B M := execIn_setConst bc16 h1B
  have bc17 : c17.Bounded B M := bc16.setReg h1B
  let c18 := c17.setReg rDR_T1 (198 * 2 ^ L_prec + 1)
  have hc18 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn c17 c18 1 B M := by
    have h1 : c17.regs rDR_T1 = 198 * 2 ^ L_prec := by simp [c17, c16, RAMState.setReg, Fin.ext_iff]
    have h2 : c17.regs rDR_T2 = 1 := by simp [c17, RAMState.setReg]
    simpa [c18, h1, h2] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bc17
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bc18 : c18.Bounded B M := bc17.setReg (bitsLen_of_lt (by omega))
  have hc18_par : c18.regs rDR_Par = bp := by
    simp [c18, c17, c16, c15, RAMState.setReg, Fin.ext_iff, hc14_o rDR_Par (by decide), hc13_par]
  obtain ⟨c19, hc19, bc19, hc19_m99, hc19_ag, hc19_o, hc19_i, hc19_ou⟩ :=
    progDR_storePar_execIn pCNeg99 rDR_T1 (by decide) bc18 hc18_par
      (by dsimp only [pCNeg99]; omega) (by dsimp only [pCNeg99]; omega)
  have hc19_PowL : c19.regs rS_PowL = 2 ^ L_prec := by
    rw [hc19_o rS_PowL (by decide)]; simp [c18, c17, c16, c15, RAMState.setReg, Fin.ext_iff, hc14_PowL]
  let c20 := c19.setReg rDR_T1 2
  have hc20 : (RAMProg.setConst rDR_T1 2).ExecIn c19 c20 1 B M := execIn_setConst bc19 h2B
  have bc20 : c20.Bounded B M := bc19.setReg h2B
  let c21 := c20.setReg rDR_T1 (2 * 2 ^ L_prec)
  have hc21 : (RAMProg.mul rDR_T1 rS_PowL rDR_T1).ExecIn c20 c21 1 B M := by
    have h1 : c20.regs rDR_T1 = 2 := by simp [c20, RAMState.setReg]
    have h2 : c20.regs rS_PowL = 2 ^ L_prec := by simp [c20, RAMState.setReg, Fin.ext_iff, hc19_PowL]
    simpa [c21, h1, h2] using execIn_mul (a := rDR_T1) (b := rS_PowL) (dst := rDR_T1) bc20
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bc21 : c21.Bounded B M := bc20.setReg (bitsLen_of_lt (by omega))
  have hc21_par : c21.regs rDR_Par = bp := by
    simp [c21, c20, RAMState.setReg, Fin.ext_iff, hc19_o rDR_Par (by decide), hc18_par]
  obtain ⟨c22, hc22, bc22, hc22_mP1, hc22_ag, hc22_o, hc22_i, hc22_ou⟩ :=
    progDR_storePar_execIn pCPos1 rDR_T1 (by decide) bc21 hc21_par
      (by dsimp only [pCPos1]; omega) (by dsimp only [pCPos1]; omega)
  let c23 := c22.setReg rDR_T1 (2 ^ k_cut)
  have hc23 : (RAMProg.setConst rDR_T1 (2 ^ k_cut)).ExecIn c22 c23 1 B M := execIn_setConst bc22 (bitsLen_of_lt (by omega))
  have bc23 : c23.Bounded B M := bc22.setReg (bitsLen_of_lt (by omega))
  have hc23_par : c23.regs rDR_Par = bp := by
    simp [c23, RAMState.setReg, Fin.ext_iff, hc22_o rDR_Par (by decide), hc21_par]
  obtain ⟨c24, hc24, bc24, hc24_mPK, hc24_ag, hc24_o, hc24_i, hc24_ou⟩ :=
    progDR_storePar_execIn pPowK rDR_T1 (by decide) bc23 hc23_par
      (by dsimp only [pPowK]; omega) (by dsimp only [pPowK]; omega)
  have hc24_PowL : c24.regs rS_PowL = 2 ^ L_prec := by
    rw [hc24_o rS_PowL (by decide)]; simp [c23, RAMState.setReg, Fin.ext_iff, hc22_o rS_PowL (by decide), c21, c20, hc19_PowL]
  let c25 := c24.setReg rDR_T1 (2 ^ L_prec * 2 ^ L_prec)
  have hc25 : (RAMProg.mul rS_PowL rS_PowL rDR_T1).ExecIn c24 c25 1 B M := by
    simpa [c25, hc24_PowL] using execIn_mul (a := rS_PowL) (b := rS_PowL) (dst := rDR_T1) bc24
      (by rw [hc24_PowL]; exact bitsLen_of_lt (by omega))
  have bc25 : c25.Bounded B M := bc24.setReg (bitsLen_of_lt (by omega))
  let c26 := c25.setReg rDR_T2 (2 ^ (k_cut + 1))
  have hc26 : (RAMProg.setConst rDR_T2 (2 ^ (k_cut + 1))).ExecIn c25 c26 1 B M :=
    execIn_setConst bc25 (bitsLen_of_lt (by omega))
  have bc26 : c26.Bounded B M := bc25.setReg (bitsLen_of_lt (by omega))
  let c27 := c26.setReg rDR_T1 (2 ^ (2 * L_prec + k_cut + 1))
  have hc27 : (RAMProg.mul rDR_T1 rDR_T2 rDR_T1).ExecIn c26 c27 1 B M := by
    have h1 : c26.regs rDR_T1 = 2 ^ L_prec * 2 ^ L_prec := by simp [c26, c25, RAMState.setReg, Fin.ext_iff]
    have h2 : c26.regs rDR_T2 = 2 ^ (k_cut + 1) := by simp [c26, RAMState.setReg]
    simpa [c27, h1, h2, ← pow2_two_mul_add_succ] using execIn_mul (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) bc26
      (by rw [h1, h2, ← pow2_two_mul_add_succ]; exact bitsLen_of_lt (by omega))
  have bc27 : c27.Bounded B M := bc26.setReg (bitsLen_of_lt (by omega))
  have hc27_par : c27.regs rDR_Par = bp := by
    simp [c27, c26, c25, RAMState.setReg, Fin.ext_iff, hc24_o rDR_Par (by decide), hc23_par]
  obtain ⟨c28, hc28, bc28, hc28_m2LK, hc28_ag, hc28_o, hc28_i, hc28_ou⟩ :=
    progDR_storePar_execIn pPow2LK1 rDR_T1 (by decide) bc27 hc27_par
      (by dsimp only [pPow2LK1]; omega) (by dsimp only [pPow2LK1]; omega)
  have hch := hc9.seq (hc10.seq (hc11.seq (hc12.seq (hc13.seq (hc14.seq (hc15.seq (hc16.seq (hc17.seq
    (hc18.seq (hc19.seq (hc20.seq (hc21.seq (hc22.seq (hc23.seq (hc24.seq (hc25.seq (hc26.seq (hc27.seq hc28))))))))))))))))))
  refine ⟨c28, hch.mono (by decide) le_rfl le_rfl, bc28,
    by rw [hc28_ag (bp + pScTauOff) (by dsimp only [pScTauOff, pPow2LK1]; omega)]
       change memRead c24.mem _ = _; rw [hc24_ag (bp + pScTauOff) (by dsimp only [pScTauOff, pPowK]; omega)]
       change memRead c22.mem _ = _; rw [hc22_ag (bp + pScTauOff) (by dsimp only [pScTauOff, pCPos1]; omega)]
       change memRead c19.mem _ = _; rw [hc19_ag (bp + pScTauOff) (by dsimp only [pScTauOff, pCNeg99]; omega)]
       change memRead c14.mem _ = _; rw [hc14_mTau]; simp [c13, RAMState.setReg, htau_enc],
    by rw [hc28_ag (bp + pCNeg99) (by dsimp only [pCNeg99, pPow2LK1]; omega)]
       change memRead c24.mem _ = _; rw [hc24_ag (bp + pCNeg99) (by dsimp only [pCNeg99, pPowK]; omega)]
       change memRead c22.mem _ = _; rw [hc22_ag (bp + pCNeg99) (by dsimp only [pCNeg99, pCPos1]; omega)]
       change memRead c19.mem _ = _; rw [hc19_m99, encInt_neg99_pow2]; simp [c18, RAMState.setReg],
    by rw [hc28_ag (bp + pCPos1) (by dsimp only [pCPos1, pPow2LK1]; omega)]
       change memRead c24.mem _ = _; rw [hc24_ag (bp + pCPos1) (by dsimp only [pCPos1, pPowK]; omega)]
       change memRead c22.mem _ = _; rw [hc22_mP1, encInt_pos1_pow2]; simp [c21, RAMState.setReg],
    by rw [hc28_ag (bp + pPowK) (by dsimp only [pPowK, pPow2LK1]; omega)]
       change memRead c24.mem _ = _; rw [hc24_mPK]; simp [c23, RAMState.setReg],
    by rw [hc28_m2LK]; simp [c27, RAMState.setReg],
    fun r h1 h2 h3 h4 => by
      rw [hc28_o r h4]; simp only [c27, c26, c25, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h2]
      rw [hc24_o r h4]; simp only [c23, RAMState.setReg, Function.update_of_ne h1]
      rw [hc22_o r h4]; simp only [c21, c20, RAMState.setReg, Function.update_of_ne h1]
      rw [hc19_o r h4]; simp only [c18, c17, c16, c15, RAMState.setReg, Function.update_of_ne h1, Function.update_of_ne h2]
      rw [hc14_o r h4]; simp only [c13, c12, c11, c10, c9, RAMState.setReg,
        Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h1],
    fun addr h1 h2 h3 h4 h5 => by
      rw [hc28_ag addr h5]
      change memRead c24.mem addr = memRead s.mem addr
      rw [hc24_ag addr h4]
      change memRead c22.mem addr = memRead s.mem addr
      rw [hc22_ag addr h3]
      change memRead c19.mem addr = memRead s.mem addr
      rw [hc19_ag addr h2]
      change memRead c14.mem addr = memRead s.mem addr
      rw [hc14_ag addr h1]; rfl,
    hc28_i.trans (hc24_i.trans (hc22_i.trans (hc19_i.trans hc14_i))),
    hc28_ou.trans (hc24_ou.trans (hc22_ou.trans (hc19_ou.trans hc14_ou)))⟩

private theorem progDR_schedPart2_execIn (k_cut g_inv : ℕ)
    {bp maxQ maxWt B_acc B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B) (hg1 : 1 ≤ g_inv)
    (hPar : s.regs rDR_Par = bp) (hMQ : s.regs rS_MaxQ = maxQ)
    (hMW : s.regs rS_MaxWt = maxWt) (hBA : s.regs rS_BAcc = B_acc)
    (hM_val : bp + 48 ≤ M)
    (hB_val :
      let sc := mkSpectralSchedule maxQ maxWt B_acc g_inv
      bp + 48 + 4 * sc.M_nat + 200 * 2 ^ sc.L_prec + 2 ^ (2 * sc.L_prec + k_cut + 1) +
        16 * g_inv + 2 ^ (k_cut + 1) + 256 < 2 ^ B) :
    let sc := mkSpectralSchedule maxQ maxWt B_acc g_inv
    let S_b := 4 * sc.k_gap_b + sc.S₂_b
    let S_p := 4 * sc.k_gap_p + sc.S₂_p
    ∃ s' : RAMState 80,
      (progDR_schedPart2 k_cut g_inv).ExecIn s s'
        (16 * sc.M_nat + 12 * maxQ + 12 * sc.B_proj + 15 * sc.L_prec + 285) B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Par = bp ∧ s'.regs rS_MaxQ = maxQ ∧ s'.regs rS_MaxWt = maxWt ∧
      memRead s'.mem (bp + pScL) = sc.L_prec ∧
      memRead s'.mem (bp + pScP) = sc.p ∧
      memRead s'.mem (bp + pScSb) = S_b ∧
      memRead s'.mem (bp + pScSp) = S_p ∧
      memRead s'.mem (bp + pScT) = sc.T ∧
      memRead s'.mem (bp + pScM) = sc.M_nat ∧
      memRead s'.mem (bp + pScDelta) = sc.δ_int ∧
      memRead s'.mem (bp + pScTauOff) = encInt sc.τ_off_int ∧
      memRead s'.mem (bp + pPowL) = 2 ^ sc.L_prec ∧
      memRead s'.mem (bp + pPowP) = 2 ^ sc.p ∧
      memRead s'.mem (bp + pCNeg99) = encInt ((-99 : ℤ) * (2 : ℤ) ^ sc.L_prec) ∧
      memRead s'.mem (bp + pCPos1) = encInt ((1 : ℤ) * (2 : ℤ) ^ sc.L_prec) ∧
      memRead s'.mem (bp + pPowK) = 2 ^ k_cut ∧
      memRead s'.mem (bp + pPow2LK1) = 2 ^ (2 * sc.L_prec + k_cut + 1) ∧
      (∀ addr, addr < bp + 20 ∨ bp + 34 ≤ addr → memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro sc S_b S_p
  change bp + 48 + 4 * sc.M_nat + 200 * 2 ^ sc.L_prec + 2 ^ (2 * sc.L_prec + k_cut + 1) +
      16 * g_inv + 2 ^ (k_cut + 1) + 256 < 2 ^ B at hB_val
  have h2L_pos : 1 ≤ 2 ^ sc.L_prec := Nat.one_le_two_pow
  have h2LK_pos : 1 ≤ 2 ^ (2 * sc.L_prec + k_cut + 1) := Nat.one_le_two_pow
  have h2k1_pos : 1 ≤ 2 ^ (k_cut + 1) := Nat.one_le_two_pow
  have hL_lt_2L : sc.L_prec < 2 ^ sc.L_prec := Nat.lt_two_pow_self
  have hbp_lt : bp + 48 < 2 ^ B := by omega
  have hM4_lt : 4 * sc.M_nat < 2 ^ B := by omega
  have hL20_lt : 20 * sc.L_prec + 64 < 2 ^ B := by omega
  have hL20g_lt : 20 * sc.L_prec + 16 * g_inv + 64 < 2 ^ B := by omega
  have h2L_lt : 2 * 2 ^ sc.L_prec + 64 < 2 ^ B := by omega
  have h2C_lt : 200 * 2 ^ sc.L_prec + 2 ^ (2 * sc.L_prec + k_cut + 1) + 16 * g_inv + 2 ^ (k_cut + 1) + 256 < 2 ^ B := by omega
  obtain ⟨u1, hu1, bu1, h1par, h1MQ, h1MW, h1BA, h1P, h1Kgp, h1Kgb, h1mM, h1mP, h1mT, h1ag, h1i, h1o⟩ :=
    progDR_sched2A_execIn g_inv hs_bd hB hPar hMQ hMW hBA hM_val hbp_lt hM4_lt hL20g_lt
  obtain ⟨u2, hu2, bu2, h2Sb, h2mSb, h2pres, h2ag, h2i, h2o⟩ :=
    progDR_sched2B_Sb_execIn bu1 hB h1par h1MQ h1Kgb hM_val hbp_lt hL20_lt
  obtain ⟨u3, hu3, bu3, h3BP, h3Sp, h3mSp, h3pres, h3ag, h3i, h3o⟩ :=
    progDR_sched2B_Sp_execIn bu2 hB
      (by rw [h2pres rDR_Par (by decide) (by decide) (by decide) (by decide) (by decide), h1par])
      (by rw [h2pres rS_MaxQ (by decide) (by decide) (by decide) (by decide) (by decide), h1MQ])
      (by rw [h2pres rS_BAcc (by decide) (by decide) (by decide) (by decide) (by decide), h1BA])
      (by rw [h2pres rS_P (by decide) (by decide) (by decide) (by decide) (by decide), h1P])
      (by rw [h2pres rS_Kgp (by decide) (by decide) (by decide) (by decide) (by decide), h1Kgp])
      hM_val hbp_lt hL20_lt
  obtain ⟨u4, hu4, bu4, h4LP, h4mL, h4pres, h4ag, h4i, h4o⟩ :=
    progDR_sched2B_L_execIn bu3 hB
      (by rw [h3pres rDR_Par (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              h2pres rDR_Par (by decide) (by decide) (by decide) (by decide) (by decide), h1par])
      (by rw [h3pres rS_MaxQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              h2pres rS_MaxQ (by decide) (by decide) (by decide) (by decide) (by decide), h1MQ])
      (by rw [h3pres rS_Sb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h2Sb])
      h3Sp h3BP hM_val hbp_lt hL20_lt
  obtain ⟨u5, hu5, bu5, h5PowL, h5mDel, h5mPL, h5mPP, h5pres, h5ag, h5i, h5o⟩ :=
    progDR_sched2C_pows_execIn bu4 hB
      (by rw [h4pres rDR_Par (by decide) (by decide) (by decide) (by decide),
              h3pres rDR_Par (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              h2pres rDR_Par (by decide) (by decide) (by decide) (by decide) (by decide), h1par])
      (by rw [h4pres rS_P (by decide) (by decide) (by decide) (by decide),
              h3pres rS_P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              h2pres rS_P (by decide) (by decide) (by decide) (by decide) (by decide), h1P])
      (by rw [h4pres rS_Kgb (by decide) (by decide) (by decide) (by decide),
              h3pres rS_Kgb (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              h2pres rS_Kgb (by decide) (by decide) (by decide) (by decide) (by decide), h1Kgb])
      h4LP hM_val hbp_lt h2L_lt
  obtain ⟨u6, hu6, bu6, h6mTau, h6m99, h6mP1, h6mPK, h6m2LK, h6pres, h6ag, h6i, h6o⟩ :=
    progDR_sched2C_consts_execIn k_cut g_inv bu5 hB hg1
      (by rw [h5pres rDR_Par (by decide) (by decide) (by decide) (by decide),
              h4pres rDR_Par (by decide) (by decide) (by decide) (by decide),
              h3pres rDR_Par (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              h2pres rDR_Par (by decide) (by decide) (by decide) (by decide) (by decide), h1par])
      h5PowL hM_val hbp_lt h2C_lt
  have hch : (progDR_schedPart2 k_cut g_inv).ExecIn s u6
      ((16 * sc.M_nat + 45) + ((12 * maxQ + 65) + ((12 * sc.B_proj + 65) +
        (20 + ((15 * sc.L_prec + 45) + 45))))) B M :=
    hu1.seq (hu2.seq (hu3.seq (hu4.seq (hu5.seq hu6))))
  have hsteps : (16 * sc.M_nat + 45) + ((12 * maxQ + 65) + ((12 * sc.B_proj + 65) +
      (20 + ((15 * sc.L_prec + 45) + 45)))) ≤
      16 * sc.M_nat + 12 * maxQ + 12 * sc.B_proj + 15 * sc.L_prec + 285 := by omega
  have h6ag' : ∀ addr, addr ≠ bp + pScTauOff → addr ≠ bp + pCNeg99 → addr ≠ bp + pCPos1 →
      addr ≠ bp + pPowK → addr ≠ bp + pPow2LK1 → memRead u6.mem addr = memRead u5.mem addr := h6ag
  have h6ag_off : ∀ off, off ≠ pScTauOff → off ≠ pCNeg99 → off ≠ pCPos1 →
      off ≠ pPowK → off ≠ pPow2LK1 → memRead u6.mem (bp + off) = memRead u5.mem (bp + off) :=
    fun off h1 h2 h3 h4 h5 => h6ag' (bp + off) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨u6, hch.mono hsteps le_rfl le_rfl, bu6,
    by rw [h6pres rDR_Par (by decide) (by decide) (by decide) (by decide),
           h5pres rDR_Par (by decide) (by decide) (by decide) (by decide),
           h4pres rDR_Par (by decide) (by decide) (by decide) (by decide),
           h3pres rDR_Par (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           h2pres rDR_Par (by decide) (by decide) (by decide) (by decide) (by decide), h1par],
    by rw [h6pres rS_MaxQ (by decide) (by decide) (by decide) (by decide),
           h5pres rS_MaxQ (by decide) (by decide) (by decide) (by decide),
           h4pres rS_MaxQ (by decide) (by decide) (by decide) (by decide),
           h3pres rS_MaxQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           h2pres rS_MaxQ (by decide) (by decide) (by decide) (by decide) (by decide), h1MQ],
    by rw [h6pres rS_MaxWt (by decide) (by decide) (by decide) (by decide),
           h5pres rS_MaxWt (by decide) (by decide) (by decide) (by decide),
           h4pres rS_MaxWt (by decide) (by decide) (by decide) (by decide),
           h3pres rS_MaxWt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
           h2pres rS_MaxWt (by decide) (by decide) (by decide) (by decide) (by decide), h1MW],
    by rw [h6ag_off pScL (by decide) (by decide) (by decide) (by decide) (by decide),
           h5ag (bp + pScL) (by dsimp only [pScL, pScDelta]; omega) (by dsimp only [pScL, pPowL]; omega) (by dsimp only [pScL, pPowP]; omega),
           h4mL],
    by rw [h6ag_off pScP (by decide) (by decide) (by decide) (by decide) (by decide),
           h5ag (bp + pScP) (by dsimp only [pScP, pScDelta]; omega) (by dsimp only [pScP, pPowL]; omega) (by dsimp only [pScP, pPowP]; omega),
           h4ag (bp + pScP) (by dsimp only [pScP, pScL]; omega),
           h3ag (bp + pScP) (by dsimp only [pScP, pScSp]; omega),
           h2ag (bp + pScP) (by dsimp only [pScP, pScSb]; omega), h1mP],
    by rw [h6ag_off pScSb (by decide) (by decide) (by decide) (by decide) (by decide),
           h5ag (bp + pScSb) (by dsimp only [pScSb, pScDelta]; omega) (by dsimp only [pScSb, pPowL]; omega) (by dsimp only [pScSb, pPowP]; omega),
           h4ag (bp + pScSb) (by dsimp only [pScSb, pScL]; omega),
           h3ag (bp + pScSb) (by dsimp only [pScSb, pScSp]; omega), h2mSb],
    by rw [h6ag_off pScSp (by decide) (by decide) (by decide) (by decide) (by decide),
           h5ag (bp + pScSp) (by dsimp only [pScSp, pScDelta]; omega) (by dsimp only [pScSp, pPowL]; omega) (by dsimp only [pScSp, pPowP]; omega),
           h4ag (bp + pScSp) (by dsimp only [pScSp, pScL]; omega), h3mSp],
    by rw [h6ag_off pScT (by decide) (by decide) (by decide) (by decide) (by decide),
           h5ag (bp + pScT) (by dsimp only [pScT, pScDelta]; omega) (by dsimp only [pScT, pPowL]; omega) (by dsimp only [pScT, pPowP]; omega),
           h4ag (bp + pScT) (by dsimp only [pScT, pScL]; omega),
           h3ag (bp + pScT) (by dsimp only [pScT, pScSp]; omega),
           h2ag (bp + pScT) (by dsimp only [pScT, pScSb]; omega), h1mT],
    by rw [h6ag_off pScM (by decide) (by decide) (by decide) (by decide) (by decide),
           h5ag (bp + pScM) (by dsimp only [pScM, pScDelta]; omega) (by dsimp only [pScM, pPowL]; omega) (by dsimp only [pScM, pPowP]; omega),
           h4ag (bp + pScM) (by dsimp only [pScM, pScL]; omega),
           h3ag (bp + pScM) (by dsimp only [pScM, pScSp]; omega),
           h2ag (bp + pScM) (by dsimp only [pScM, pScSb]; omega), h1mM],
    by rw [h6ag_off pScDelta (by decide) (by decide) (by decide) (by decide) (by decide), h5mDel],
    h6mTau,
    by rw [h6ag_off pPowL (by decide) (by decide) (by decide) (by decide) (by decide), h5mPL],
    by rw [h6ag_off pPowP (by decide) (by decide) (by decide) (by decide) (by decide), h5mPP],
    h6m99, h6mP1, h6mPK, h6m2LK,
    fun addr ha => by
      have h6a : memRead u6.mem addr = memRead u5.mem addr :=
        h6ag' addr (by dsimp only [pScTauOff]; omega) (by dsimp only [pCNeg99]; omega)
          (by dsimp only [pCPos1]; omega) (by dsimp only [pPowK]; omega) (by dsimp only [pPow2LK1]; omega)
      rw [h6a,
          h5ag addr (by dsimp only [pScDelta]; omega) (by dsimp only [pPowL]; omega) (by dsimp only [pPowP]; omega),
          h4ag addr (by dsimp only [pScL]; omega), h3ag addr (by dsimp only [pScSp]; omega),
          h2ag addr (by dsimp only [pScSb]; omega),
          h1ag addr (by dsimp only [pScM]; omega) (by dsimp only [pScP]; omega) (by dsimp only [pScT]; omega)],
    h6i.trans (h5i.trans (h4i.trans (h3i.trans (h2i.trans h1i)))),
    h6o.trans (h5o.trans (h4o.trans (h3o.trans (h2o.trans h1o))))⟩

/-- Subprogram 2C-1: Compute & store `pOutBase`, `pBaseBonds`, `pBaseH`. -/
def progDR_sched3A : RAMProg 80 :=
  seqList [
    .setConst rDR_T1 48, .add rDR_Par rDR_T1 rS_Addr, progDR_storePar pOutBase rS_Addr,
    progDR_loadPar pNumPts rDR_T1, .setConst rDR_T2 2, .mul rDR_T2 rDR_T1 rDR_T1,
    .setConst rDR_T2 6, .add rDR_T1 rDR_T2 rDR_T1, .add rS_Addr rDR_T1 rS_Addr,
    progDR_storePar pBaseBonds rS_Addr,
    .setConst rDR_T1 3, .mul rDR_T1 rS_MaxWt rDR_T1, .add rS_Addr rDR_T1 rS_Addr,
    progDR_storePar pBaseH rS_Addr
  ]

/-- Subprogram 2C-2: Compute `maxD2 = 2^maxQ * 2^maxQ` and store `pBaseW..pBaseT2`. -/
def progDR_sched3B : RAMProg 80 :=
  seqList [
    progDR_pow2 rS_MaxQ rDR_T1, .mul rDR_T1 rDR_T1 rS_MaxD2,
    seqList [.add rS_Addr rS_MaxD2 rS_Addr, progDR_storePar pBaseW rS_Addr],
    seqList [.add rS_Addr rS_MaxD2 rS_Addr, progDR_storePar pBaseOut rS_Addr],
    seqList [.add rS_Addr rS_MaxD2 rS_Addr, progDR_storePar pBaseT1 rS_Addr],
    seqList [.add rS_Addr rS_MaxD2 rS_Addr, progDR_storePar pBaseT2 rS_Addr]
  ]

/-- Subprogram 2C: Compute & store memory-layout bases `par[34..40]` (`pOutBase..pBaseT2`). -/
def progDR_schedPart3 : RAMProg 80 :=
  seqList [progDR_sched3A, progDR_sched3B]

private theorem progDR_sched3A_execIn
    {bp numPts maxQ maxWt B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B)
    (hPar : s.regs rDR_Par = bp) (hMQ : s.regs rS_MaxQ = maxQ) (hMW : s.regs rS_MaxWt = maxWt)
    (hNumPts : memRead s.mem (bp + pNumPts) = numPts)
    (hM_val : bp + 48 ≤ M)
    (hB_val : drTotalMem bp numPts maxQ maxWt < 2 ^ B) :
    let outBase := bp + 48
    let baseBonds := outBase + 6 + 2 * numPts
    let baseH := baseBonds + 3 * maxWt
    ∃ s' : RAMState 80,
      progDR_sched3A.ExecIn s s' 28 B M ∧
      s'.Bounded B M ∧ s'.regs rDR_Par = bp ∧ s'.regs rS_MaxQ = maxQ ∧ s'.regs rS_Addr = baseH ∧
      memRead s'.mem (bp + pOutBase) = outBase ∧
      memRead s'.mem (bp + pBaseBonds) = baseBonds ∧
      memRead s'.mem (bp + pBaseH) = baseH ∧
      (∀ addr, addr < bp + 34 ∨ bp + 37 ≤ addr → memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro outBase baseBonds baseH
  have h2Q_pos : 1 ≤ 2 ^ maxQ := Nat.one_le_two_pow
  have hD2_pos : 1 ≤ 2 ^ maxQ * 2 ^ maxQ := Nat.mul_pos h2Q_pos h2Q_pos
  have hpowB : 64 < 2 ^ B := by have : 2 ^ 16 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega
  have hbpB : ∀ off ≤ 48, bp + off < 2 ^ B := fun off hoff => by dsimp only [drTotalMem] at hB_val; omega
  have hbpM : ∀ off ≤ 40, bp + off < M := fun off hoff => by omega
  let a1 := s.setReg rDR_T1 48
  have ha1 : (RAMProg.setConst rDR_T1 48).ExecIn s a1 1 B M := execIn_setConst hs_bd (bitsLen_of_lt (by omega))
  have ba1 : a1.Bounded B M := hs_bd.setReg (bitsLen_of_lt (by omega))
  let a2 := a1.setReg rS_Addr outBase
  have ha2 : (RAMProg.add rDR_Par rDR_T1 rS_Addr).ExecIn a1 a2 1 B M := by
    have h1 : a1.regs rDR_Par = bp := by simp [a1, RAMState.setReg, Fin.ext_iff, hPar]
    have h2 : a1.regs rDR_T1 = 48 := by simp [a1, RAMState.setReg]
    simpa [a2, h1, h2, outBase] using execIn_add (a := rDR_Par) (b := rDR_T1) (dst := rS_Addr) ba1
      (by rw [h1, h2]; exact bitsLen_of_lt (hbpB 48 (by omega)))
  have ba2 : a2.Bounded B M := ba1.setReg (bitsLen_of_lt (hbpB 48 (by omega)))
  have ha2_par : a2.regs rDR_Par = bp := by simp [a2, a1, RAMState.setReg, Fin.ext_iff, hPar]
  obtain ⟨a3, ha3, ba3, ha3_m0, ha3_ag, ha3_o, ha3_i, ha3_ou⟩ :=
    progDR_storePar_execIn pOutBase rS_Addr (by decide) ba2 ha2_par (hbpB pOutBase (by decide)) (hbpM pOutBase (by decide))
  obtain ⟨a4, ha4, ba4, ha4_T1, ha4_o, ha4_m, ha4_i, ha4_ou⟩ :=
    progDR_loadPar_execIn pNumPts rDR_T1 (by decide) ba3 (by rw [ha3_o rDR_Par (by decide), ha2_par]) (hbpB pNumPts (by decide))
  have ha4_NP : a4.regs rDR_T1 = numPts := by
    rw [ha4_T1, ha3_ag (bp + pNumPts) (by dsimp only [pNumPts, pOutBase]; omega)]; exact hNumPts
  let a5 := a4.setReg rDR_T2 2
  have ha5 : (RAMProg.setConst rDR_T2 2).ExecIn a4 a5 1 B M := execIn_setConst ba4 (bitsLen_of_lt (by omega))
  have ba5 : a5.Bounded B M := ba4.setReg (bitsLen_of_lt (by omega))
  let a6 := a5.setReg rDR_T1 (2 * numPts)
  have ha6 : (RAMProg.mul rDR_T2 rDR_T1 rDR_T1).ExecIn a5 a6 1 B M := by
    have h1 : a5.regs rDR_T2 = 2 := by simp [a5, RAMState.setReg]
    have h2 : a5.regs rDR_T1 = numPts := by simp [a5, RAMState.setReg, Fin.ext_iff, ha4_NP]
    simpa [a6, h1, h2] using execIn_mul (a := rDR_T2) (b := rDR_T1) (dst := rDR_T1) ba5
      (by rw [h1, h2]; exact bitsLen_of_lt (by dsimp only [drTotalMem] at hB_val; omega))
  have ba6 : a6.Bounded B M := ba5.setReg (bitsLen_of_lt (by dsimp only [drTotalMem] at hB_val; omega))
  let a7 := a6.setReg rDR_T2 6
  have ha7 : (RAMProg.setConst rDR_T2 6).ExecIn a6 a7 1 B M := execIn_setConst ba6 (bitsLen_of_lt (by omega))
  have ba7 : a7.Bounded B M := ba6.setReg (bitsLen_of_lt (by omega))
  let a8 := a7.setReg rDR_T1 (2 * numPts + 6)
  have ha8 : (RAMProg.add rDR_T1 rDR_T2 rDR_T1).ExecIn a7 a8 1 B M := by
    have h1 : a7.regs rDR_T1 = 2 * numPts := by simp [a7, a6, RAMState.setReg, Fin.ext_iff]
    have h2 : a7.regs rDR_T2 = 6 := by simp [a7, RAMState.setReg]
    simpa [a8, h1, h2] using execIn_add (a := rDR_T1) (b := rDR_T2) (dst := rDR_T1) ba7
      (by rw [h1, h2]; exact bitsLen_of_lt (by dsimp only [drTotalMem] at hB_val; omega))
  have ba8 : a8.Bounded B M := ba7.setReg (bitsLen_of_lt (by dsimp only [drTotalMem] at hB_val; omega))
  let a9 := a8.setReg rS_Addr baseBonds
  have ha9 : (RAMProg.add rS_Addr rDR_T1 rS_Addr).ExecIn a8 a9 1 B M := by
    have h1 : a8.regs rS_Addr = outBase := by
      simp [a8, a7, a6, a5, RAMState.setReg, Fin.ext_iff]
      rw [ha4_o rS_Addr (by decide) (by decide), ha3_o rS_Addr (by decide)]; simp [a2, RAMState.setReg]
    have h2 : a8.regs rDR_T1 = 2 * numPts + 6 := by simp [a8, RAMState.setReg]
    have hsum : outBase + (2 * numPts + 6) = baseBonds := by dsimp only [baseBonds]; omega
    simpa [a9, h1, h2, hsum] using execIn_add (a := rS_Addr) (b := rDR_T1) (dst := rS_Addr) ba8
      (by rw [h1, h2, hsum]; exact bitsLen_of_lt (by dsimp only [baseBonds, outBase, drTotalMem] at hB_val ⊢; omega))
  have ba9 : a9.Bounded B M := ba8.setReg (bitsLen_of_lt (by dsimp only [baseBonds, outBase, drTotalMem] at hB_val ⊢; omega))
  have ha9_par : a9.regs rDR_Par = bp := by
    simp [a9, a8, a7, a6, a5, RAMState.setReg, Fin.ext_iff]
    rw [ha4_o rDR_Par (by decide) (by decide), ha3_o rDR_Par (by decide), ha2_par]
  obtain ⟨a10, ha10, ba10, ha10_mB, ha10_ag, ha10_o, ha10_i, ha10_ou⟩ :=
    progDR_storePar_execIn pBaseBonds rS_Addr (by decide) ba9 ha9_par (hbpB pBaseBonds (by decide)) (hbpM pBaseBonds (by decide))
  let a11 := a10.setReg rDR_T1 3
  have ha11 : (RAMProg.setConst rDR_T1 3).ExecIn a10 a11 1 B M := execIn_setConst ba10 (bitsLen_of_lt (by omega))
  have ba11 : a11.Bounded B M := ba10.setReg (bitsLen_of_lt (by omega))
  have ha11_MW : a11.regs rS_MaxWt = maxWt := by
    simp [a11, RAMState.setReg, Fin.ext_iff]
    rw [ha10_o rS_MaxWt (by decide)]; simp [a9, a8, a7, a6, a5, RAMState.setReg, Fin.ext_iff]
    rw [ha4_o rS_MaxWt (by decide) (by decide), ha3_o rS_MaxWt (by decide)]
    simp [a2, a1, RAMState.setReg, Fin.ext_iff, hMW]
  let a12 := a11.setReg rDR_T1 (3 * maxWt)
  have ha12 : (RAMProg.mul rDR_T1 rS_MaxWt rDR_T1).ExecIn a11 a12 1 B M := by
    have h1 : a11.regs rDR_T1 = 3 := by simp [a11, RAMState.setReg]
    simpa [a12, h1, ha11_MW] using execIn_mul (a := rDR_T1) (b := rS_MaxWt) (dst := rDR_T1) ba11
      (by rw [h1, ha11_MW]; exact bitsLen_of_lt (by dsimp only [drTotalMem] at hB_val; omega))
  have ba12 : a12.Bounded B M := ba11.setReg (bitsLen_of_lt (by dsimp only [drTotalMem] at hB_val; omega))
  let a13 := a12.setReg rS_Addr baseH
  have ha13 : (RAMProg.add rS_Addr rDR_T1 rS_Addr).ExecIn a12 a13 1 B M := by
    have h1 : a12.regs rS_Addr = baseBonds := by
      simp [a12, a11, RAMState.setReg, Fin.ext_iff]; rw [ha10_o rS_Addr (by decide)]; simp [a9, RAMState.setReg]
    have h2 : a12.regs rDR_T1 = 3 * maxWt := by simp [a12, RAMState.setReg]
    simpa [a13, h1, h2, baseH] using execIn_add (a := rS_Addr) (b := rDR_T1) (dst := rS_Addr) ba12
      (by rw [h1, h2]; exact bitsLen_of_lt (by dsimp only [baseH, baseBonds, outBase, drTotalMem] at hB_val ⊢; omega))
  have ba13 : a13.Bounded B M := ba12.setReg (bitsLen_of_lt (by dsimp only [baseH, baseBonds, outBase, drTotalMem] at hB_val ⊢; omega))
  have ha13_par : a13.regs rDR_Par = bp := by
    simp [a13, a12, a11, RAMState.setReg, Fin.ext_iff]; rw [ha10_o rDR_Par (by decide), ha9_par]
  obtain ⟨a14, ha14, ba14, ha14_mH, ha14_ag, ha14_o, ha14_i, ha14_ou⟩ :=
    progDR_storePar_execIn pBaseH rS_Addr (by decide) ba13 ha13_par (hbpB pBaseH (by decide)) (hbpM pBaseH (by decide))
  have hch := ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq (ha7.seq (ha8.seq (ha9.seq
    (ha10.seq (ha11.seq (ha12.seq (ha13.seq ha14))))))))))))
  exact ⟨a14, hch.mono (by decide) le_rfl le_rfl, ba14,
    by rw [ha14_o rDR_Par (by decide), ha13_par],
    by rw [ha14_o rS_MaxQ (by decide)]; simp [a13, a12, a11, RAMState.setReg, Fin.ext_iff]
       rw [ha10_o rS_MaxQ (by decide)]; simp [a9, a8, a7, a6, a5, RAMState.setReg, Fin.ext_iff]
       rw [ha4_o rS_MaxQ (by decide) (by decide), ha3_o rS_MaxQ (by decide)]
       simp [a2, a1, RAMState.setReg, Fin.ext_iff, hMQ],
    by rw [ha14_o rS_Addr (by decide)]; simp [a13, RAMState.setReg],
    by rw [ha14_ag (bp + pOutBase) (by dsimp only [pOutBase, pBaseH]; omega)]
       change memRead a10.mem _ = _; rw [ha10_ag (bp + pOutBase) (by dsimp only [pOutBase, pBaseBonds]; omega)]
       change memRead a4.mem _ = _; rw [ha4_m, ha3_m0]; simp [a2, RAMState.setReg],
    by rw [ha14_ag (bp + pBaseBonds) (by dsimp only [pBaseBonds, pBaseH]; omega)]
       change memRead a10.mem _ = _; rw [ha10_mB]; simp [a9, RAMState.setReg],
    by rw [ha14_mH]; simp [a13, RAMState.setReg],
    fun addr ha => by
      rw [ha14_ag addr (by dsimp only [pBaseH]; omega)]
      change memRead a10.mem addr = memRead s.mem addr
      rw [ha10_ag addr (by dsimp only [pBaseBonds]; omega)]
      change memRead a4.mem addr = memRead s.mem addr
      rw [ha4_m, ha3_ag addr (by dsimp only [pOutBase]; omega)]; rfl,
    ha14_i.trans (ha10_i.trans (ha4_i.trans ha3_i)),
    ha14_ou.trans (ha10_ou.trans (ha4_ou.trans ha3_ou))⟩

private theorem progDR_sched3B_step_execIn (off : ℕ)
    {bp cur maxD2 B M : ℕ} {u : RAMState 80}
    (ubd : u.Bounded B M) (uP : u.regs rDR_Par = bp)
    (uA : u.regs rS_Addr = cur) (uD : u.regs rS_MaxD2 = maxD2)
    (hbpB : bp + off < 2 ^ B) (hbpM : bp + off < M) (hlt : cur + maxD2 < 2 ^ B) :
    ∃ u' : RAMState 80,
      (seqList [.add rS_Addr rS_MaxD2 rS_Addr, progDR_storePar off rS_Addr]).ExecIn u u' 4 B M ∧
      u'.Bounded B M ∧ u'.regs rDR_Par = bp ∧ u'.regs rS_Addr = cur + maxD2 ∧
      u'.regs rS_MaxD2 = maxD2 ∧ memRead u'.mem (bp + off) = cur + maxD2 ∧
      (∀ addr, addr ≠ bp + off → memRead u'.mem addr = memRead u.mem addr) ∧
      u'.inp = u.inp ∧ u'.out = u.out := by
  let v1 := u.setReg rS_Addr (cur + maxD2)
  have hv1 : (RAMProg.add rS_Addr rS_MaxD2 rS_Addr).ExecIn u v1 1 B M := by
    simpa [v1, uA, uD] using execIn_add (a := rS_Addr) (b := rS_MaxD2) (dst := rS_Addr) ubd
      (by rw [uA, uD]; exact bitsLen_of_lt hlt)
  have bv1 : v1.Bounded B M := ubd.setReg (bitsLen_of_lt hlt)
  obtain ⟨v2, hv2, bv2, hv2_m, hv2_ag, hv2_o, hv2_i, hv2_ou⟩ :=
    progDR_storePar_execIn off rS_Addr (by decide) bv1
      (by simp [v1, RAMState.setReg, Fin.ext_iff, uP]) hbpB hbpM
  exact ⟨v2, (hv1.seq hv2).mono (by decide) le_rfl le_rfl, bv2,
    by rw [hv2_o rDR_Par (by decide)]; simp [v1, RAMState.setReg, Fin.ext_iff, uP],
    by rw [hv2_o rS_Addr (by decide)]; simp [v1, RAMState.setReg],
    by rw [hv2_o rS_MaxD2 (by decide)]; simp [v1, RAMState.setReg, Fin.ext_iff, uD],
    by rw [hv2_m]; simp [v1, RAMState.setReg],
    hv2_ag, hv2_i, hv2_ou⟩

private lemma addr_ne_add_of_out {addr bp lo hi off : ℕ}
    (ha : addr < bp + lo ∨ bp + hi ≤ addr) (h1 : lo ≤ off) (h2 : off < hi) :
    addr ≠ bp + off := by
  rcases ha with h | h <;> omega

private lemma add_ne_add_of_ne {bp a b : ℕ} (h : a ≠ b) : bp + a ≠ bp + b := by omega

private theorem progDR_sched3B_execIn
    {bp numPts maxQ maxWt B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B)
    (hPar : s.regs rDR_Par = bp) (hMQ : s.regs rS_MaxQ = maxQ)
    (hAddr : s.regs rS_Addr = bp + 48 + 6 + 2 * numPts + 3 * maxWt)
    (hM_val : bp + 48 ≤ M)
    (hB_val : drTotalMem bp numPts maxQ maxWt < 2 ^ B) :
    let baseH := bp + 48 + 6 + 2 * numPts + 3 * maxWt
    let maxD2 := 2 ^ maxQ * 2 ^ maxQ
    let baseW := baseH + maxD2
    let baseOut := baseW + maxD2
    let baseT1 := baseOut + maxD2
    let baseT2 := baseT1 + maxD2
    ∃ s' : RAMState 80,
      progDR_sched3B.ExecIn s s' (5 * maxQ + 30) B M ∧
      s'.Bounded B M ∧ s'.regs rDR_Par = bp ∧
      memRead s'.mem (bp + pBaseW) = baseW ∧
      memRead s'.mem (bp + pBaseOut) = baseOut ∧
      memRead s'.mem (bp + pBaseT1) = baseT1 ∧
      memRead s'.mem (bp + pBaseT2) = baseT2 ∧
      (∀ addr, addr < bp + 37 ∨ bp + 41 ≤ addr → memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro baseH maxD2 baseW baseOut baseT1 baseT2
  change s.regs rS_Addr = baseH at hAddr
  have h2Q_pos : 1 ≤ 2 ^ maxQ := Nat.one_le_two_pow
  have hD2_pos : 1 ≤ maxD2 := Nat.mul_pos h2Q_pos h2Q_pos
  have h2Q_le : 2 ^ maxQ ≤ maxD2 := Nat.le_mul_of_pos_right _ (by positivity)
  have htot : drTotalMem bp numPts maxQ maxWt = baseT2 + maxD2 := by
    dsimp only [drTotalMem, baseH, maxD2, baseW, baseOut, baseT1, baseT2]; omega
  have h2Q_lt : 2 ^ maxQ < 2 ^ B := by dsimp only [baseW, baseOut, baseT1, baseT2] at htot; omega
  have hD2_lt : maxD2 < 2 ^ B := by dsimp only [baseW, baseOut, baseT1, baseT2] at htot; omega
  have hW_lt : baseH + maxD2 < 2 ^ B := by dsimp only [baseW, baseOut, baseT1, baseT2] at htot; omega
  have hO_lt : baseW + maxD2 < 2 ^ B := by dsimp only [baseOut, baseT1, baseT2] at htot; omega
  have hT1_lt : baseOut + maxD2 < 2 ^ B := by dsimp only [baseT1, baseT2] at htot; omega
  have hT2_lt : baseT1 + maxD2 < 2 ^ B := by dsimp only [baseT2] at htot; omega
  have hbpB : ∀ off ≤ 48, bp + off < 2 ^ B := fun off hoff => by dsimp only [drTotalMem] at hB_val; omega
  have hbpM : ∀ off ≤ 40, bp + off < M := fun off hoff => by omega
  obtain ⟨a15, ha15, ba15, ha15_T1, ha15_o, ha15_m, ha15_i, ha15_ou⟩ :=
    progDR_pow2_execIn rS_MaxQ rDR_T1 hs_bd (by omega) (by rw [hMQ]; exact h2Q_lt)
  rw [hMQ] at ha15 ha15_T1
  let a16 := a15.setReg rS_MaxD2 maxD2
  have ha16 : (RAMProg.mul rDR_T1 rDR_T1 rS_MaxD2).ExecIn a15 a16 1 B M := by
    simpa [a16, ha15_T1, maxD2] using execIn_mul (a := rDR_T1) (b := rDR_T1) (dst := rS_MaxD2) ba15
      (by rw [ha15_T1]; exact bitsLen_of_lt hD2_lt)
  have ba16 : a16.Bounded B M := ba15.setReg (bitsLen_of_lt hD2_lt)
  have ha16_par : a16.regs rDR_Par = bp := by
    simp [a16, RAMState.setReg, Fin.ext_iff, ha15_o rDR_Par (by decide) (by decide), hPar]
  have ha16_addr : a16.regs rS_Addr = baseH := by
    simp [a16, RAMState.setReg, Fin.ext_iff, ha15_o rS_Addr (by decide) (by decide), hAddr]
  have ha16_D2 : a16.regs rS_MaxD2 = maxD2 := by simp [a16, RAMState.setReg]
  obtain ⟨a17, ha17, ba17, ha17_par, ha17_addr, ha17_D2, ha17_mW, ha17_ag, ha17_i, ha17_ou⟩ :=
    progDR_sched3B_step_execIn pBaseW ba16 ha16_par ha16_addr ha16_D2
      (hbpB pBaseW (by decide)) (hbpM pBaseW (by decide)) hW_lt
  obtain ⟨a18, ha18, ba18, ha18_par, ha18_addr, ha18_D2, ha18_mO, ha18_ag, ha18_i, ha18_ou⟩ :=
    progDR_sched3B_step_execIn pBaseOut ba17 ha17_par ha17_addr ha17_D2
      (hbpB pBaseOut (by decide)) (hbpM pBaseOut (by decide)) hO_lt
  obtain ⟨a19, ha19, ba19, ha19_par, ha19_addr, ha19_D2, ha19_mT1, ha19_ag, ha19_i, ha19_ou⟩ :=
    progDR_sched3B_step_execIn pBaseT1 ba18 ha18_par ha18_addr ha18_D2
      (hbpB pBaseT1 (by decide)) (hbpM pBaseT1 (by decide)) hT1_lt
  obtain ⟨a20, ha20, ba20, ha20_par, _, _, ha20_mT2, ha20_ag, ha20_i, ha20_ou⟩ :=
    progDR_sched3B_step_execIn pBaseT2 ba19 ha19_par ha19_addr ha19_D2
      (hbpB pBaseT2 (by decide)) (hbpM pBaseT2 (by decide)) hT2_lt
  have hch : progDR_sched3B.ExecIn s a20 ((5 * maxQ + 7) + (1 + (4 + (4 + (4 + 4))))) B M :=
    ha15.seq (ha16.seq (ha17.seq (ha18.seq (ha19.seq ha20))))
  have hst : (5 * maxQ + 7) + (1 + (4 + (4 + (4 + 4)))) ≤ 5 * maxQ + 30 := by
    exact Nat.add_le_add_left (by decide : 7 + (1 + (4 + (4 + (4 + 4)))) ≤ 30) (5 * maxQ)
  exact ⟨a20, hch.mono hst le_rfl le_rfl, ba20, ha20_par,
    by rw [ha20_ag (bp + pBaseW) (add_ne_add_of_ne (by decide)),
           ha19_ag (bp + pBaseW) (add_ne_add_of_ne (by decide)),
           ha18_ag (bp + pBaseW) (add_ne_add_of_ne (by decide)), ha17_mW],
    by rw [ha20_ag (bp + pBaseOut) (add_ne_add_of_ne (by decide)),
           ha19_ag (bp + pBaseOut) (add_ne_add_of_ne (by decide)), ha18_mO],
    by rw [ha20_ag (bp + pBaseT1) (add_ne_add_of_ne (by decide)), ha19_mT1],
    ha20_mT2,
    fun addr ha => by
      rw [ha20_ag addr (addr_ne_add_of_out ha (by decide) (by decide)),
          ha19_ag addr (addr_ne_add_of_out ha (by decide) (by decide)),
          ha18_ag addr (addr_ne_add_of_out ha (by decide) (by decide)),
          ha17_ag addr (addr_ne_add_of_out ha (by decide) (by decide))]
      change memRead a15.mem addr = memRead s.mem addr; rw [ha15_m],
    ha20_i.trans (ha19_i.trans (ha18_i.trans (ha17_i.trans ha15_i))),
    ha20_ou.trans (ha19_ou.trans (ha18_ou.trans (ha17_ou.trans ha15_ou)))⟩

private theorem progDR_schedPart3_execIn
    {bp numPts maxQ maxWt B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B)
    (hPar : s.regs rDR_Par = bp) (hMQ : s.regs rS_MaxQ = maxQ) (hMW : s.regs rS_MaxWt = maxWt)
    (hNumPts : memRead s.mem (bp + pNumPts) = numPts)
    (hM_val : bp + 48 ≤ M)
    (hB_val : drTotalMem bp numPts maxQ maxWt < 2 ^ B) :
    let outBase := bp + 48
    let baseBonds := outBase + 6 + 2 * numPts
    let maxD2 := 2 ^ maxQ * 2 ^ maxQ
    let baseH := baseBonds + 3 * maxWt
    let baseW := baseH + maxD2
    let baseOut := baseW + maxD2
    let baseT1 := baseOut + maxD2
    let baseT2 := baseT1 + maxD2
    ∃ s' : RAMState 80,
      progDR_schedPart3.ExecIn s s' (5 * maxQ + 60) B M ∧
      s'.Bounded B M ∧ s'.regs rDR_Par = bp ∧
      memRead s'.mem (bp + pOutBase) = outBase ∧
      memRead s'.mem (bp + pBaseBonds) = baseBonds ∧
      memRead s'.mem (bp + pBaseH) = baseH ∧
      memRead s'.mem (bp + pBaseW) = baseW ∧
      memRead s'.mem (bp + pBaseOut) = baseOut ∧
      memRead s'.mem (bp + pBaseT1) = baseT1 ∧
      memRead s'.mem (bp + pBaseT2) = baseT2 ∧
      (∀ addr, addr < bp + 34 ∨ bp + 41 ≤ addr → memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro outBase baseBonds maxD2 baseH baseW baseOut baseT1 baseT2
  obtain ⟨u1, hu1, bu1, h1par, h1MQ, h1Addr, h1mOut, h1mBB, h1mBH, h1ag, h1i, h1o⟩ :=
    progDR_sched3A_execIn hs_bd hB hPar hMQ hMW hNumPts hM_val hB_val
  obtain ⟨u2, hu2, bu2, h2par, h2mBW, h2mBO, h2mBT1, h2mBT2, h2ag, h2i, h2o⟩ :=
    progDR_sched3B_execIn bu1 hB h1par h1MQ h1Addr hM_val hB_val
  exact ⟨u2, (hu1.seq hu2).mono (by omega) le_rfl le_rfl, bu2, h2par,
    by rw [h2ag (bp + pOutBase) (Or.inl (by dsimp only [pOutBase]; omega)), h1mOut],
    by rw [h2ag (bp + pBaseBonds) (Or.inl (by dsimp only [pBaseBonds]; omega)), h1mBB],
    by rw [h2ag (bp + pBaseH) (Or.inl (by dsimp only [pBaseH]; omega)), h1mBH],
    h2mBW, h2mBO, h2mBT1, h2mBT2,
    fun addr ha => by
      rcases ha with hlt | hge
      · rw [h2ag addr (Or.inl (by omega)), h1ag addr (Or.inl hlt)]
      · rw [h2ag addr (Or.inr hge), h1ag addr (Or.inr (by omega))],
    h2i.trans h1i, h2o.trans h1o⟩

/-- Stage 2B Step 2: Populate all 28 schedule & memory-layout words `par[13..40]` = `DRSchedAt`. -/
def progDR_computeSchedule (k_cut c_B c_B0 c_den c_den0 g_inv : ℕ) : RAMProg 80 :=
  seqList [
    progDR_schedPart1 k_cut c_B c_B0 c_den c_den0,
    progDR_schedPart2 k_cut g_inv,
    progDR_schedPart3
  ]

/-- Stage 2B Step 2 execution spec: populates `DRSchedAt` in `par[13..40]` without touching `0..bp+12`. -/
theorem progDR_computeSchedule_execIn (k_cut c_B c_B0 c_den c_den0 g_inv : ℕ)
    {bp bJobs len bIn nS q t h aZ bZ N numPts numJobs jobsLen B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B) (hg1 : 1 ≤ g_inv)
    (hPar : s.regs rDR_Par = bp)
    (hHdr : DRHeaderAt s.mem bp bJobs len bIn nS q t h aZ bZ N numPts numJobs jobsLen)
    (hM_val : bp + 48 ≤ M)
    (hB_val :
      let L := 8 * t + 2
      let maxQ := dwMaxQubits L h k_cut
      let maxWt := dwMaxBondsWt L h k_cut
      let B_acc := dwParamBAcc c_B c_B0 N aZ bZ
      let B_denom := dwParamBDenom c_den c_den0 N
      let sc := dwSchedule L h k_cut B_acc g_inv
      drTotalMem bp numPts maxQ maxWt + (N + aZ + bZ + 2) + B_acc + 2 ^ B_denom +
        4 * sc.M_nat + 200 * 2 ^ sc.L_prec + 2 ^ (2 * sc.L_prec + k_cut + 1) +
        c_B + c_B0 + c_den + c_den0 + 16 * g_inv + 2 ^ (k_cut + 1) + 256 < 2 ^ B) :
    let L := 8 * t + 2
    let maxQ := dwMaxQubits L h k_cut
    let B_acc := dwParamBAcc c_B c_B0 N aZ bZ
    let B_denom := dwParamBDenom c_den c_den0 N
    let sc := dwSchedule L h k_cut B_acc g_inv
    ∃ s' : RAMState 80,
      (progDR_computeSchedule k_cut c_B c_B0 c_den c_den0 g_inv).ExecIn s s'
        (4 * (N + aZ + bZ) + 4 * N + 5 * B_denom + 16 * sc.M_nat + 17 * maxQ +
          12 * sc.B_proj + 15 * sc.L_prec + 505) B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Par = bp ∧
      DRSchedAt k_cut c_B c_B0 c_den c_den0 g_inv s'.mem bp t h aZ bZ N numPts ∧
      (∀ addr, addr < bp + 13 ∨ bp + 41 ≤ addr → memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro L maxQ B_acc B_denom sc
  set maxWt := dwMaxBondsWt L h k_cut
  change drTotalMem bp numPts maxQ maxWt + (N + aZ + bZ + 2) + B_acc + 2 ^ B_denom +
      4 * sc.M_nat + 200 * 2 ^ sc.L_prec + 2 ^ (2 * sc.L_prec + k_cut + 1) +
      c_B + c_B0 + c_den + c_den0 + 16 * g_inv + 2 ^ (k_cut + 1) + 256 < 2 ^ B at hB_val
  have h2d_pos : 1 ≤ 2 ^ B_denom := Nat.one_le_two_pow
  have h2L_pos : 1 ≤ 2 ^ sc.L_prec := Nat.one_le_two_pow
  have h2LK_pos : 1 ≤ 2 ^ (2 * sc.L_prec + k_cut + 1) := Nat.one_le_two_pow
  have h2k1_pos : 1 ≤ 2 ^ (k_cut + 1) := Nat.one_le_two_pow
  have hwt_le_tot : bp + 48 + maxWt ≤ drTotalMem bp numPts maxQ maxWt := by
    dsimp only [drTotalMem]; omega
  obtain ⟨s1, hs1, bs1, h1_par, _, _, h1_MQ, h1_MW, h1_BA,
    h1_mL, h1_mD, h1_mQ, h1_mW, h1_mBA, h1_mBD, h1_mDen, h1_ag, h1_i, h1_o⟩ :=
    progDR_schedPart1_execIn k_cut c_B c_B0 c_den c_den0 hs_bd hB hPar hHdr hM_val
      (by show bp + 48 + maxWt + (N + aZ + bZ + 2) + B_acc + 2 ^ B_denom +
            c_B + c_B0 + c_den + c_den0 + 128 < 2 ^ B; omega)
  obtain ⟨s2, hs2, bs2, h2_par, h2_MQ, h2_MW,
    h2_mL, h2_mP, h2_mSb, h2_mSp, h2_mT, h2_mM, h2_mDel, h2_mTau,
    h2_mPL, h2_mPP, h2_m99, h2_mP1, h2_mPK, h2_m2LK, h2_ag, h2_i, h2_o⟩ :=
    progDR_schedPart2_execIn k_cut g_inv bs1 hB hg1 h1_par h1_MQ h1_MW h1_BA hM_val
      (by show bp + 48 + 4 * sc.M_nat + 200 * 2 ^ sc.L_prec + 2 ^ (2 * sc.L_prec + k_cut + 1) +
            16 * g_inv + 2 ^ (k_cut + 1) + 256 < 2 ^ B; omega)
  have h2_numPts : memRead s2.mem (bp + pNumPts) = numPts := by
    rw [h2_ag (bp + pNumPts) (Or.inl (by dsimp only [pNumPts]; omega)),
        h1_ag (bp + pNumPts) (Or.inl (by dsimp only [pNumPts]; omega))]
    exact hHdr.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨s3, hs3, bs3, h3_par,
    h3_mOut, h3_mBB, h3_mBH, h3_mBW, h3_mBO, h3_mBT1, h3_mBT2, h3_ag, h3_i, h3_o⟩ :=
    progDR_schedPart3_execIn bs2 hB h2_par h2_MQ h2_MW h2_numPts hM_val
      (by show drTotalMem bp numPts maxQ maxWt < 2 ^ B; omega)
  have hpres1 : ∀ off, 13 ≤ off → off < 20 → memRead s3.mem (bp + off) = memRead s1.mem (bp + off) := fun off hlo hhi => by
    rw [h3_ag (bp + off) (Or.inl (by omega)), h2_ag (bp + off) (Or.inl (by omega))]
  have hpres2 : ∀ off, 20 ≤ off → off < 34 → memRead s3.mem (bp + off) = memRead s2.mem (bp + off) := fun off hlo hhi => by
    rw [h3_ag (bp + off) (Or.inl (by omega))]
  have hsteps : (4 * (N + aZ + bZ) + 4 * N + 5 * B_denom + 150) +
      ((16 * sc.M_nat + 12 * maxQ + 12 * sc.B_proj + 15 * sc.L_prec + 285) + (5 * maxQ + 60)) ≤
      4 * (N + aZ + bZ) + 4 * N + 5 * B_denom + 16 * sc.M_nat + 17 * maxQ +
        12 * sc.B_proj + 15 * sc.L_prec + 505 := by omega
  refine ⟨s3, (hs1.seq (hs2.seq hs3)).mono hsteps le_rfl le_rfl, bs3, h3_par,
    ⟨by rw [hpres1 pL (by decide) (by decide), h1_mL],
     by rw [hpres1 pMaxDiam (by decide) (by decide), h1_mD],
     by rw [hpres1 pMaxQ (by decide) (by decide), h1_mQ],
     by rw [hpres1 pMaxWt (by decide) (by decide), h1_mW],
     by rw [hpres1 pBAcc (by decide) (by decide), h1_mBA],
     by rw [hpres1 pBDenom (by decide) (by decide), h1_mBD],
     by rw [hpres1 pDenom (by decide) (by decide), h1_mDen],
     by rw [hpres2 pScL (by decide) (by decide), h2_mL],
     by rw [hpres2 pScP (by decide) (by decide), h2_mP],
     by rw [hpres2 pScSb (by decide) (by decide), h2_mSb],
     by rw [hpres2 pScSp (by decide) (by decide), h2_mSp],
     by rw [hpres2 pScT (by decide) (by decide), h2_mT],
     by rw [hpres2 pScM (by decide) (by decide), h2_mM],
     by rw [hpres2 pScDelta (by decide) (by decide), h2_mDel],
     by rw [hpres2 pScTauOff (by decide) (by decide), h2_mTau],
     by rw [hpres2 pPowL (by decide) (by decide), h2_mPL],
     by rw [hpres2 pPowP (by decide) (by decide), h2_mPP],
     by rw [hpres2 pCNeg99 (by decide) (by decide), h2_m99],
     by rw [hpres2 pCPos1 (by decide) (by decide), h2_mP1],
     by rw [hpres2 pPowK (by decide) (by decide), h2_mPK],
     by rw [hpres2 pPow2LK1 (by decide) (by decide), h2_m2LK],
     h3_mOut, h3_mBB, h3_mBH, h3_mBW, h3_mBO, h3_mBT1, h3_mBT2⟩,
    fun addr ha => by
      rcases ha with hlt | hge
      · rw [h3_ag addr (Or.inl (by omega)), h2_ag addr (Or.inl (by omega)), h1_ag addr (Or.inl hlt)]
      · rw [h3_ag addr (Or.inr hge), h2_ag addr (Or.inr (by omega)), h1_ag addr (Or.inr (by omega))],
    h3_i.trans (h2_i.trans h1_i), h3_o.trans (h2_o.trans h1_o)⟩

/-! ## Section 5: Linear-Pass Job-List Validator (`progDR_validateAllJobs`) -/

/-- Scratch registers (`40..58`) used solely by `progDR_validateAllJobs`, disjoint from `rDR_*`. -/
abbrev rV_End     : Fin 80 := ⟨40, by decide⟩
abbrev rV_BJobs   : Fin 80 := ⟨41, by decide⟩
abbrev rV_MaxQ    : Fin 80 := ⟨42, by decide⟩
abbrev rV_MaxWt   : Fin 80 := ⟨43, by decide⟩
abbrev rV_P       : Fin 80 := ⟨44, by decide⟩
abbrev rV_NSegs   : Fin 80 := ⟨45, by decide⟩
abbrev rV_Md      : Fin 80 := ⟨46, by decide⟩
abbrev rV_Conn    : Fin 80 := ⟨47, by decide⟩
abbrev rV_SegIdx  : Fin 80 := ⟨48, by decide⟩
abbrev rV_SegCond : Fin 80 := ⟨49, by decide⟩
abbrev rV_Kind    : Fin 80 := ⟨50, by decide⟩
abbrev rV_U       : Fin 80 := ⟨51, by decide⟩
abbrev rV_V       : Fin 80 := ⟨52, by decide⟩
abbrev rV_SLen    : Fin 80 := ⟨53, by decide⟩
abbrev rV_JIdx    : Fin 80 := ⟨54, by decide⟩
abbrev rV_JLim    : Fin 80 := ⟨55, by decide⟩
abbrev rV_JCond   : Fin 80 := ⟨56, by decide⟩
abbrev rV_Tag     : Fin 80 := ⟨57, by decide⟩
abbrev rV_Aux     : Fin 80 := ⟨58, by decide⟩

/-- Pure helper: connection-bond weight sum `∑ (len + [full])` for a segment list. -/
private def segsConnWt (segs : List WireSeg) : ℕ :=
  (segs.map fun s => s.len + if segKindTag s = 0 then 1 else 0).sum

private lemma segsConnWt_nil : segsConnWt [] = 0 := rfl

private lemma segsConnWt_append (s1 s2 : List WireSeg) :
    segsConnWt (s1 ++ s2) = segsConnWt s1 + segsConnWt s2 := by
  simp [segsConnWt]

private lemma segsTotalDiamonds_append (s1 s2 : List WireSeg) :
    segsTotalDiamonds (s1 ++ s2) = segsTotalDiamonds s1 + segsTotalDiamonds s2 := by
  simp [segsTotalDiamonds]

private lemma seg_len_le_maxQ_of_numQubits_le {p maxQ : ℕ} {segs : List WireSeg}
    (hq : segsNumQubits p segs ≤ maxQ) : ∀ seg ∈ segs, seg.len ≤ maxQ := by
  intro seg hmem
  have h1 : seg.len ≤ segsTotalDiamonds segs :=
    List.le_sum_of_mem (List.mem_map_of_mem hmem)
  unfold segsNumQubits at hq
  omega

lemma decodeSegsAux_pos_eq {arr : List ℕ} {k pos : ℕ} {segs : List WireSeg} {pos' : ℕ}
    (hpos : pos ≤ arr.length) (h : decodeSegsAux arr k pos = some (segs, pos')) :
    pos' = pos + 4 * k ∧ pos' ≤ arr.length ∧ segs.length = k := by
  induction k generalizing pos segs with
  | zero =>
    simp only [decodeSegsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by omega, hpos, rfl⟩
  | succ k ih =>
    unfold decodeSegsAux at h
    dsimp only at h
    split_ifs at h with hle hk0 hk1
    · cases hrec : decodeSegsAux arr k (pos + 4) with
      | none => simp [hrec] at h
      | some rp =>
        rcases rp with ⟨rest, p1⟩
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hp1, hle1, hlen1⟩ := ih hle hrec
        exact ⟨by omega, hle1, by simp [hlen1]⟩
    · cases hrec : decodeSegsAux arr k (pos + 4) with
      | none => simp [hrec] at h
      | some rp =>
        rcases rp with ⟨rest, p1⟩
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hp1, hle1, hlen1⟩ := ih hle hrec
        exact ⟨by omega, hle1, by simp [hlen1]⟩

lemma decodeSegsAux_succ (arr : List ℕ) (k pos : ℕ) :
    decodeSegsAux arr (k + 1) pos =
      if pos + 4 ≤ arr.length then
        let kind := arr.getD pos 0
        let u := arr.getD (pos + 1) 0
        let v := arr.getD (pos + 2) 0
        let len := arr.getD (pos + 3) 0
        if kind = 0 then
          match decodeSegsAux arr k (pos + 4) with
          | none => none
          | some (rest, pos') => some (.full u v len :: rest, pos')
        else if kind = 1 ∧ v = 0 then
          match decodeSegsAux arr k (pos + 4) with
          | none => none
          | some (rest, pos') => some (.half u len :: rest, pos')
        else none
      else none := rfl

lemma decodeSegsAux_add (arr : List ℕ) (a b pos : ℕ) :
    decodeSegsAux arr (a + b) pos =
      match decodeSegsAux arr a pos with
      | none => none
      | some (s1, p1) =>
        match decodeSegsAux arr b p1 with
        | none => none
        | some (s2, p2) => some (s1 ++ s2, p2) := by
  induction a generalizing pos with
  | zero =>
    simp only [zero_add, decodeSegsAux]
    cases decodeSegsAux arr b pos <;> simp
  | succ a ih =>
    rw [Nat.succ_add, decodeSegsAux_succ arr (a + b) pos, decodeSegsAux_succ arr a pos]
    dsimp only
    split_ifs with hle hk0 hk1
    · rw [ih (pos + 4)]
      cases decodeSegsAux arr a (pos + 4) with
      | none => rfl
      | some rp =>
        rcases rp with ⟨s1, p1⟩
        dsimp only
        cases decodeSegsAux arr b p1 with
        | none => rfl
        | some rp2 => rcases rp2 with ⟨s2, p2⟩; rfl
    · rw [ih (pos + 4)]
      cases decodeSegsAux arr a (pos + 4) with
      | none => rfl
      | some rp =>
        rcases rp with ⟨s1, p1⟩
        dsimp only
        cases decodeSegsAux arr b p1 with
        | none => rfl
        | some rp2 => rcases rp2 with ⟨s2, p2⟩; rfl
    · rfl
    · rfl

lemma decodeJobsAux_succ (arr : List ℕ) (n pos : ℕ) :
    decodeJobsAux arr (n + 1) pos =
      if pos + 4 ≤ arr.length then
        let tag := arr.getD pos 0
        let aux := arr.getD (pos + 1) 0
        let p := arr.getD (pos + 2) 0
        let numSegs := arr.getD (pos + 3) 0
        match decodeSegsAux arr numSegs (pos + 4) with
        | none => none
        | some (segs, pos1) =>
          match decodeJobsAux arr n pos1 with
          | none => none
          | some (rest, pos2) => some ({ tag, aux, p, segs } :: rest, pos2)
      else none := rfl

lemma decodeJobsAux_pos_ge {arr : List ℕ} {n pos : ℕ} {jobs : List DWJob} {pos' : ℕ}
    (hpos : pos ≤ arr.length) (h : decodeJobsAux arr n pos = some (jobs, pos')) :
    pos + 4 * n ≤ pos' ∧ pos' ≤ arr.length ∧ jobs.length = n := by
  induction n generalizing pos jobs with
  | zero =>
    simp only [decodeJobsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by omega, hpos, rfl⟩
  | succ n ih =>
    rw [decodeJobsAux_succ] at h
    dsimp only at h
    split_ifs at h with hle
    · cases hs : decodeSegsAux arr (arr.getD (pos + 3) 0) (pos + 4) with
      | none => simp only [hs] at h; cases h
      | some sp =>
        rcases sp with ⟨segs, pos1⟩
        simp only [hs] at h
        obtain ⟨hp1, hle1, _⟩ := decodeSegsAux_pos_eq hle hs
        cases hj : decodeJobsAux arr n pos1 with
        | none => simp only [hj] at h; cases h
        | some jp =>
          rcases jp with ⟨rest, pos2⟩
          simp only [hj, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hge2, hle2, hlen2⟩ := ih hle1 hj
          exact ⟨by omega, hle2, by simp [hlen2]⟩

lemma decodeJobsAux_add (arr : List ℕ) (a b pos : ℕ) :
    decodeJobsAux arr (a + b) pos =
      match decodeJobsAux arr a pos with
      | none => none
      | some (j1, p1) =>
        match decodeJobsAux arr b p1 with
        | none => none
        | some (j2, p2) => some (j1 ++ j2, p2) := by
  induction a generalizing pos with
  | zero =>
    simp only [zero_add, decodeJobsAux]
    cases decodeJobsAux arr b pos <;> simp
  | succ a ih =>
    rw [Nat.succ_add, decodeJobsAux_succ arr (a + b) pos, decodeJobsAux_succ arr a pos]
    dsimp only
    split_ifs with hle
    · cases hs : decodeSegsAux arr (arr.getD (pos + 3) 0) (pos + 4) with
      | none => rfl
      | some sp =>
        rcases sp with ⟨segs, pos1⟩
        dsimp only
        rw [ih pos1]
        cases decodeJobsAux arr a pos1 with
        | none => rfl
        | some jp1 =>
          rcases jp1 with ⟨j1, p1⟩
          dsimp only
          cases decodeJobsAux arr b p1 with
          | none => rfl
          | some jp2 => rcases jp2 with ⟨j2, p2⟩; rfl
    · rfl

lemma decodeJobsAux_one_eq {arr : List ℕ} {pos : ℕ} (hle : pos + 4 ≤ arr.length) :
    decodeJobsAux arr 1 pos =
      match decodeSegsAux arr (arr.getD (pos + 3) 0) (pos + 4) with
      | none => none
      | some (segs, pos1) =>
        some ([{ tag := arr.getD pos 0, aux := arr.getD (pos + 1) 0,
                 p := arr.getD (pos + 2) 0, segs }], pos1) := by
  rw [decodeJobsAux_succ]; dsimp only; simp only [hle, ↓reduceIte]
  cases decodeSegsAux arr (arr.getD (pos + 3) 0) (pos + 4) with
  | none => rfl
  | some sp => rcases sp with ⟨segs, pos1⟩; rfl

lemma decodeJobsAux_one_iff (arr : List ℕ) (pos : ℕ) (job : DWJob) (pos' : ℕ) :
    decodeJobsAux arr 1 pos = some ([job], pos') ↔
      pos + 4 ≤ arr.length ∧
      job = { tag := arr.getD pos 0, aux := arr.getD (pos + 1) 0,
              p := arr.getD (pos + 2) 0, segs := job.segs } ∧
      decodeSegsAux arr (arr.getD (pos + 3) 0) (pos + 4) = some (job.segs, pos') ∧
      pos' = pos + 4 + 4 * arr.getD (pos + 3) 0 := by
  constructor
  · intro h
    rw [decodeJobsAux_succ] at h; dsimp only at h
    split_ifs at h with hle
    · cases hds : decodeSegsAux arr (arr.getD (pos + 3) 0) (pos + 4) with
      | none => simp only [hds] at h; exact absurd h.symm (Option.some_ne_none _)
      | some sp =>
        rcases sp with ⟨segs, p1⟩
        simp only [hds, decodeJobsAux, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hp1, _, _⟩ := decodeSegsAux_pos_eq hle hds
        exact ⟨hle, rfl, rfl, hp1⟩
  · rintro ⟨hle, hjob, hds, _⟩
    rw [decodeJobsAux_one_eq hle, hds]
    simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true]
    exact hjob.symm

/-- Raw syntactic validity of a single encoded segment `[kind, u, v, slen]`. -/
private abbrev ValidOneSegRaw (p maxQ kind u v slen : ℕ) : Prop :=
  u < p ∧ 1 ≤ slen ∧ slen ≤ maxQ ∧ ((kind = 0 ∧ v < p ∧ u ≠ v) ∨ (kind = 1 ∧ v = 0))

private lemma decodeSegsAux_one_iff {arr : List ℕ} {p maxQ pos : ℕ} (hle : pos + 4 ≤ arr.length) :
    let kind := arr.getD pos 0
    let u := arr.getD (pos + 1) 0
    let v := arr.getD (pos + 2) 0
    let slen := arr.getD (pos + 3) 0
    ValidOneSegRaw p maxQ kind u v slen ↔
      ∃ seg, decodeSegsAux arr 1 pos = some ([seg], pos + 4) ∧ ValidSegs p [seg] ∧ seg.len ≤ maxQ := by
  intro kind u v slen
  constructor
  · rintro ⟨hu, hsl1, hslQ, ⟨hk0, hv, huv⟩ | ⟨hk1, hv0⟩⟩
    · refine ⟨.full u v slen, ?_, ?_, hslQ⟩
      · rw [decodeSegsAux_succ]; dsimp only; simp only [hle, ↓reduceIte]
        have hk0' : arr.getD pos 0 = 0 := hk0
        simp only [hk0', ↓reduceIte, decodeSegsAux]; rfl
      · intro s hs; simp at hs; subst hs; exact ⟨hu, hv, huv, hsl1⟩
    · refine ⟨.half u slen, ?_, ?_, hslQ⟩
      · rw [decodeSegsAux_succ]; dsimp only; simp only [hle, ↓reduceIte]
        have hk1' : arr.getD pos 0 = 1 := hk1
        have hv0' : arr.getD (pos + 2) 0 = 0 := hv0
        simp only [hk1', hv0', Nat.one_ne_zero, and_self, ↓reduceIte, decodeSegsAux]; rfl
      · intro s hs; simp at hs; subst hs; exact ⟨hu, hsl1⟩
  · rintro ⟨seg, hdec, hval, hlen⟩
    rw [decodeSegsAux_succ] at hdec
    dsimp only at hdec
    simp only [hle, ↓reduceIte] at hdec
    split_ifs at hdec with hk0 hk1
    · simp only [decodeSegsAux, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hdec
      rcases hdec with ⟨rfl, _⟩
      have hv := hval (.full u v slen) List.mem_cons_self
      exact ⟨hv.1, hv.2.2.2, hlen, Or.inl ⟨hk0, hv.2.1, hv.2.2.1⟩⟩
    · simp only [decodeSegsAux, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hdec
      rcases hdec with ⟨rfl, _⟩
      have hv := hval (.half u slen) List.mem_cons_self
      exact ⟨hv.1, hv.2, hlen, Or.inr hk1⟩

private lemma decodeSegsAux_one_weights {arr : List ℕ} {pos : ℕ} {seg : WireSeg}
    (hle : pos + 4 ≤ arr.length)
    (hdec : decodeSegsAux arr 1 pos = some ([seg], pos + 4)) :
    seg.len = arr.getD (pos + 3) 0 ∧
    (if segKindTag seg = 0 then 1 else 0) = (if arr.getD pos 0 = 0 then 1 else 0) := by
  rw [decodeSegsAux_succ] at hdec
  dsimp only at hdec
  simp only [hle, ↓reduceIte] at hdec
  split_ifs at hdec with hk0 hk1
  · simp only [decodeSegsAux, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hdec
    rcases hdec with ⟨rfl, _⟩
    simp only [WireSeg.len, segKindTag, hk0, ↓reduceIte, and_self]
  · simp only [decodeSegsAux, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at hdec
    rcases hdec with ⟨rfl, _⟩
    simp only [WireSeg.len, segKindTag, Nat.one_ne_zero, hk0, ↓reduceIte, and_self]

lemma arr_getD_eq_memRead {xs : List ℕ} {mem : List ℕ} {jobsLen numPts i : ℕ}
    (hlen : xs.length = 11 + jobsLen + 2 * numPts)
    (hMemIn : ∀ j (hj : j < xs.length), memRead mem j = xs[j])
    (hi : i < jobsLen) :
    memRead mem (11 + i) = ((xs.drop 11).take jobsLen).getD i 0 := by
  have h1 : 11 + i < xs.length := by omega
  have hlen_arr : ((xs.drop 11).take jobsLen).length = jobsLen := by simp; omega
  have hi' : i < ((xs.drop 11).take jobsLen).length := by omega
  rw [hMemIn (11 + i) h1, List.getD_eq_getElem _ _ hi', List.getElem_take, List.getElem_drop]

/-! ### Subprogram 5.1: Single-segment validator (`progDR_valOneSeg`) -/

def progDR_valOneSeg_load : RAMProg 80 :=
  seqList [
    .setConst rDR_T1 1,
    .loadArr rDR_Cur rV_Kind, .add rDR_Cur rDR_T1 rDR_Cur,
    .loadArr rDR_Cur rV_U,    .add rDR_Cur rDR_T1 rDR_Cur,
    .loadArr rDR_Cur rV_V,    .add rDR_Cur rDR_T1 rDR_Cur,
    .loadArr rDR_Cur rV_SLen, .add rDR_Cur rDR_T1 rDR_Cur
  ]

def progDR_valOneSeg_chk : RAMProg 80 :=
  seqList [
    progDR_andLt rV_U rV_P,
    .setConst rDR_T1 1,
    progDR_andLe rDR_T1 rV_SLen,
    progDR_andLe rV_SLen rV_MaxQ,
    .ifNz rV_Kind
      (seqList [.setConst rDR_T1 1, progDR_andEq rV_Kind rDR_T1, .setConst rDR_T1 0, progDR_andEq rV_V rDR_T1])
      (seqList [progDR_andLt rV_V rV_P, progDR_andNe rV_U rV_V])
  ]

def progDR_valOneSeg_acc : RAMProg 80 :=
  .ifNz rDR_Ok (seqList [
    .add rV_Md rV_SLen rV_Md,
    .add rV_Conn rV_SLen rV_Conn,
    .ifNz rV_Kind .skip (seqList [.setConst rDR_T1 1, .add rV_Conn rDR_T1 rV_Conn])
  ]) .skip

def progDR_valOneSeg : RAMProg 80 :=
  .ifNz rDR_Ok (seqList [progDR_valOneSeg_load, progDR_valOneSeg_chk, progDR_valOneSeg_acc]) .skip

private theorem progDR_valOneSeg_load_execIn
    {cur B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B)
    (hCur : s.regs rDR_Cur = cur) (hcurB : cur + 4 < 2 ^ B) :
    ∃ s' : RAMState 80,
      progDR_valOneSeg_load.ExecIn s s' 9 B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Cur = cur + 4 ∧
      s'.regs rV_Kind = memRead s.mem cur ∧
      s'.regs rV_U = memRead s.mem (cur + 1) ∧
      s'.regs rV_V = memRead s.mem (cur + 2) ∧
      s'.regs rV_SLen = memRead s.mem (cur + 3) ∧
      (∀ r : Fin 80, r ≠ rDR_Cur → r ≠ rDR_T1 → r ≠ rV_Kind → r ≠ rV_U → r ≠ rV_V → r ≠ rV_SLen →
        s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by
    have : 2 ^ 2 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega)
  let s1 := s.setReg rDR_T1 1
  have hs1 : (RAMProg.setConst rDR_T1 1).ExecIn s s1 1 B M := execIn_setConst hs_bd h1B
  have bs1 : s1.Bounded B M := hs_bd.setReg h1B
  let s2 := s1.setReg rV_Kind (memRead s.mem cur)
  have hs2 : (RAMProg.loadArr rDR_Cur rV_Kind).ExecIn s1 s2 1 B M := by
    have h1 : s1.regs rDR_Cur = cur := by simp [s1, RAMState.setReg, Fin.ext_iff, hCur]
    have h := execIn_loadArr (addr := rDR_Cur) (dst := rV_Kind) bs1
    rw [h1] at h; exact h
  have bs2 : s2.Bounded B M := (hs2.choose_spec.2.invariants).2.1
  let s3 := s2.setReg rDR_Cur (cur + 1)
  have hs3 : (RAMProg.add rDR_Cur rDR_T1 rDR_Cur).ExecIn s2 s3 1 B M := by
    have h1 : s2.regs rDR_Cur = cur := by simp [s2, s1, RAMState.setReg, Fin.ext_iff, hCur]
    have h2 : s2.regs rDR_T1 = 1 := by simp [s2, s1, RAMState.setReg, Fin.ext_iff]
    simpa [s3, h1, h2] using execIn_add (a := rDR_Cur) (b := rDR_T1) (dst := rDR_Cur) bs2
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bs3 : s3.Bounded B M := bs2.setReg (bitsLen_of_lt (by omega))
  let s4 := s3.setReg rV_U (memRead s.mem (cur + 1))
  have hs4 : (RAMProg.loadArr rDR_Cur rV_U).ExecIn s3 s4 1 B M := by
    have h1 : s3.regs rDR_Cur = cur + 1 := by simp [s3, RAMState.setReg]
    have h := execIn_loadArr (addr := rDR_Cur) (dst := rV_U) bs3
    rw [h1] at h; exact h
  have bs4 : s4.Bounded B M := (hs4.choose_spec.2.invariants).2.1
  let s5 := s4.setReg rDR_Cur (cur + 2)
  have hs5 : (RAMProg.add rDR_Cur rDR_T1 rDR_Cur).ExecIn s4 s5 1 B M := by
    have h1 : s4.regs rDR_Cur = cur + 1 := by simp [s4, s3, RAMState.setReg, Fin.ext_iff]
    have h2 : s4.regs rDR_T1 = 1 := by simp [s4, s3, s2, s1, RAMState.setReg, Fin.ext_iff]
    simpa [s5, h1, h2] using execIn_add (a := rDR_Cur) (b := rDR_T1) (dst := rDR_Cur) bs4
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bs5 : s5.Bounded B M := bs4.setReg (bitsLen_of_lt (by omega))
  let s6 := s5.setReg rV_V (memRead s.mem (cur + 2))
  have hs6 : (RAMProg.loadArr rDR_Cur rV_V).ExecIn s5 s6 1 B M := by
    have h1 : s5.regs rDR_Cur = cur + 2 := by simp [s5, RAMState.setReg]
    have h := execIn_loadArr (addr := rDR_Cur) (dst := rV_V) bs5
    rw [h1] at h; exact h
  have bs6 : s6.Bounded B M := (hs6.choose_spec.2.invariants).2.1
  let s7 := s6.setReg rDR_Cur (cur + 3)
  have hs7 : (RAMProg.add rDR_Cur rDR_T1 rDR_Cur).ExecIn s6 s7 1 B M := by
    have h1 : s6.regs rDR_Cur = cur + 2 := by simp [s6, s5, RAMState.setReg, Fin.ext_iff]
    have h2 : s6.regs rDR_T1 = 1 := by simp [s6, s5, s4, s3, s2, s1, RAMState.setReg, Fin.ext_iff]
    simpa [s7, h1, h2] using execIn_add (a := rDR_Cur) (b := rDR_T1) (dst := rDR_Cur) bs6
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bs7 : s7.Bounded B M := bs6.setReg (bitsLen_of_lt (by omega))
  let s8 := s7.setReg rV_SLen (memRead s.mem (cur + 3))
  have hs8 : (RAMProg.loadArr rDR_Cur rV_SLen).ExecIn s7 s8 1 B M := by
    have h1 : s7.regs rDR_Cur = cur + 3 := by simp [s7, RAMState.setReg]
    have h := execIn_loadArr (addr := rDR_Cur) (dst := rV_SLen) bs7
    rw [h1] at h; exact h
  have bs8 : s8.Bounded B M := (hs8.choose_spec.2.invariants).2.1
  let s9 := s8.setReg rDR_Cur (cur + 4)
  have hs9 : (RAMProg.add rDR_Cur rDR_T1 rDR_Cur).ExecIn s8 s9 1 B M := by
    have h1 : s8.regs rDR_Cur = cur + 3 := by simp [s8, s7, RAMState.setReg, Fin.ext_iff]
    have h2 : s8.regs rDR_T1 = 1 := by simp [s8, s7, s6, s5, s4, s3, s2, s1, RAMState.setReg, Fin.ext_iff]
    simpa [s9, h1, h2] using execIn_add (a := rDR_Cur) (b := rDR_T1) (dst := rDR_Cur) bs8
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bs9 : s9.Bounded B M := bs8.setReg (bitsLen_of_lt (by omega))
  have hch := hs1.seq (hs2.seq (hs3.seq (hs4.seq (hs5.seq (hs6.seq (hs7.seq (hs8.seq hs9)))))))
  exact ⟨s9, hch.mono (by decide) le_rfl le_rfl, bs9,
    by simp [s9, RAMState.setReg],
    by simp [s9, s8, s7, s6, s5, s4, s3, s2, RAMState.setReg, Fin.ext_iff],
    by simp [s9, s8, s7, s6, s5, s4, RAMState.setReg, Fin.ext_iff],
    by simp [s9, s8, s7, s6, RAMState.setReg, Fin.ext_iff],
    by simp [s9, s8, RAMState.setReg, Fin.ext_iff],
    fun r hC h1 hK hU hV hL => by
      simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, RAMState.setReg,
        Function.update_of_ne hC, Function.update_of_ne hL, Function.update_of_ne hV,
        Function.update_of_ne hU, Function.update_of_ne hK, Function.update_of_ne h1],
    rfl, rfl, rfl⟩

private theorem progDR_valOneSeg_chk_execIn
    {p maxQ kind u v slen B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B)
    (hOk : s.regs rDR_Ok = 1)
    (hP : s.regs rV_P = p) (hMQ : s.regs rV_MaxQ = maxQ)
    (hK : s.regs rV_Kind = kind) (hU : s.regs rV_U = u)
    (hV : s.regs rV_V = v) (hL : s.regs rV_SLen = slen) :
    ∃ s' : RAMState 80,
      progDR_valOneSeg_chk.ExecIn s s' 26 B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Ok = (if ValidOneSegRaw p maxQ kind u v slen then 1 else 0) ∧
      (∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_T1 → r ≠ rDR_T3 → r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by
    have : 2 ^ 2 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega)
  have h0B : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
  obtain ⟨c1, hc1, bc1, hc1_ok, hc1_o, hc1_m, hc1_i, hc1_ou⟩ :=
    progDR_andLt_execIn rV_U rV_P hs_bd hB (by omega)
  rw [hU, hP, hOk] at hc1_ok
  let c2 := c1.setReg rDR_T1 1
  have hc2 : (RAMProg.setConst rDR_T1 1).ExecIn c1 c2 1 B M := execIn_setConst bc1 h1B
  have bc2 : c2.Bounded B M := bc1.setReg h1B
  obtain ⟨c3, hc3, bc3, hc3_ok, hc3_o, hc3_m, hc3_i, hc3_ou⟩ :=
    progDR_andLe_execIn rDR_T1 rV_SLen bc2 (by omega)
  have hc3_ok' : c3.regs rDR_Ok = if u < p ∧ 1 ≤ slen then 1 else 0 := by
    rw [hc3_ok]
    have h1 : c2.regs rDR_T1 = 1 := by simp [c2, RAMState.setReg]
    have h2 : c2.regs rV_SLen = slen := by simp [c2, RAMState.setReg, Fin.ext_iff, hc1_o rV_SLen (by decide) (by decide), hL]
    have h3 : c2.regs rDR_Ok = if u < p then 1 else 0 := by simp [c2, RAMState.setReg, Fin.ext_iff, hc1_ok]
    rw [h1, h2, h3, ite_and_ok]
  obtain ⟨c4, hc4, bc4, hc4_ok, hc4_o, hc4_m, hc4_i, hc4_ou⟩ :=
    progDR_andLe_execIn rV_SLen rV_MaxQ bc3 (by omega)
  have hc4_pres : ∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_T1 → r ≠ rDR_T4 → c4.regs r = s.regs r := fun r h1 h2 h4 => by
    rw [hc4_o r h1 h4, hc3_o r h1 h4]; simp [c2, RAMState.setReg, Function.update_of_ne h2, hc1_o r h1 h4]
  have hc4_ok' : c4.regs rDR_Ok = if (u < p ∧ 1 ≤ slen) ∧ slen ≤ maxQ then 1 else 0 := by
    rw [hc4_ok, hc3_o rV_SLen (by decide) (by decide), hc3_o rV_MaxQ (by decide) (by decide)]
    have h1 : c2.regs rV_SLen = slen := by simp [c2, RAMState.setReg, Fin.ext_iff, hc1_o rV_SLen (by decide) (by decide), hL]
    have h2 : c2.regs rV_MaxQ = maxQ := by simp [c2, RAMState.setReg, Fin.ext_iff, hc1_o rV_MaxQ (by decide) (by decide), hMQ]
    rw [h1, h2, hc3_ok', ite_and_ok]
  have hc4_K : c4.regs rV_Kind = kind := by rw [hc4_pres rV_Kind (by decide) (by decide) (by decide), hK]
  have hc4_U : c4.regs rV_U = u := by rw [hc4_pres rV_U (by decide) (by decide) (by decide), hU]
  have hc4_V : c4.regs rV_V = v := by rw [hc4_pres rV_V (by decide) (by decide) (by decide), hV]
  have hc4_P : c4.regs rV_P = p := by rw [hc4_pres rV_P (by decide) (by decide) (by decide), hP]
  have hbranch : ∃ c5 : RAMState 80,
      (RAMProg.ifNz rV_Kind
        (seqList [.setConst rDR_T1 1, progDR_andEq rV_Kind rDR_T1, .setConst rDR_T1 0, progDR_andEq rV_V rDR_T1])
        (seqList [progDR_andLt rV_V rV_P, progDR_andNe rV_U rV_V])).ExecIn c4 c5 16 B M ∧
      c5.Bounded B M ∧
      c5.regs rDR_Ok = (if ValidOneSegRaw p maxQ kind u v slen then 1 else 0) ∧
      (∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_T1 → r ≠ rDR_T3 → r ≠ rDR_T4 → c5.regs r = c4.regs r) ∧
      c5.mem = c4.mem ∧ c5.inp = c4.inp ∧ c5.out = c4.out := by
    by_cases hk : kind = 0
    · obtain ⟨e1, he1, be1, he1_ok, he1_o, he1_m, he1_i, he1_ou⟩ :=
        progDR_andLt_execIn rV_V rV_P bc4 hB (by rw [hc4_ok']; split_ifs <;> omega)
      rw [hc4_V, hc4_P, hc4_ok', ite_and_ok] at he1_ok
      obtain ⟨e2, he2, be2, he2_ok, he2_o, he2_m, he2_i, he2_ou⟩ :=
        progDR_andNe_execIn rV_U rV_V (by decide) (by decide) be1 hB (by rw [he1_ok]; split_ifs <;> omega)
      rw [he1_o rV_U (by decide) (by decide), he1_o rV_V (by decide) (by decide), hc4_U, hc4_V, he1_ok, ite_and_ok] at he2_ok
      have hif := execIn_ifNz_false (cond := rV_Kind)
        (thn := seqList [.setConst rDR_T1 1, progDR_andEq rV_Kind rDR_T1, .setConst rDR_T1 0, progDR_andEq rV_V rDR_T1])
        (by rw [hc4_K, hk]) (he1.seq he2)
      refine ⟨e2, hif.mono (by decide) le_rfl le_rfl, be2, ?_,
        fun r h1 _ h3 h4 => by rw [he2_o r h1 h3 h4, he1_o r h1 h4],
        he2_m.trans he1_m, he2_i.trans he1_i, he2_ou.trans he1_ou⟩
      rw [he2_ok]
      exact ite_eq_ite_of_iff 1 0 (by unfold ValidOneSegRaw; constructor <;> intro h <;> omega)
    · let t1 := c4.setReg rDR_T1 1
      have ht1 : (RAMProg.setConst rDR_T1 1).ExecIn c4 t1 1 B M := execIn_setConst bc4 h1B
      have bt1 : t1.Bounded B M := bc4.setReg h1B
      obtain ⟨t2, ht2, bt2, ht2_ok, ht2_o, ht2_m, ht2_i, ht2_ou⟩ :=
        progDR_andEq_execIn rV_Kind rDR_T1 (by decide) (by decide) (by decide) (by decide) bt1 (by omega)
      have ht2_ok' : t2.regs rDR_Ok = if ((u < p ∧ 1 ≤ slen) ∧ slen ≤ maxQ) ∧ kind = 1 then 1 else 0 := by
        rw [ht2_ok]
        have h1 : t1.regs rV_Kind = kind := by simp [t1, RAMState.setReg, Fin.ext_iff, hc4_K]
        have h2 : t1.regs rDR_T1 = 1 := by simp [t1, RAMState.setReg]
        have h3 : t1.regs rDR_Ok = c4.regs rDR_Ok := by simp [t1, RAMState.setReg, Fin.ext_iff]
        rw [h1, h2, h3, hc4_ok', ite_and_ok]
      let t3 := t2.setReg rDR_T1 0
      have ht3 : (RAMProg.setConst rDR_T1 0).ExecIn t2 t3 1 B M := execIn_setConst bt2 h0B
      have bt3 : t3.Bounded B M := bt2.setReg h0B
      obtain ⟨t4, ht4, bt4, ht4_ok, ht4_o, ht4_m, ht4_i, ht4_ou⟩ :=
        progDR_andEq_execIn rV_V rDR_T1 (by decide) (by decide) (by decide) (by decide) bt3 (by omega)
      have ht4_ok' : t4.regs rDR_Ok = if (((u < p ∧ 1 ≤ slen) ∧ slen ≤ maxQ) ∧ kind = 1) ∧ v = 0 then 1 else 0 := by
        rw [ht4_ok]
        have h1 : t3.regs rV_V = v := by simp [t3, RAMState.setReg, Fin.ext_iff, ht2_o rV_V (by decide) (by decide), t1, hc4_V]
        have h2 : t3.regs rDR_T1 = 0 := by simp [t3, RAMState.setReg]
        have h3 : t3.regs rDR_Ok = t2.regs rDR_Ok := by simp [t3, RAMState.setReg, Fin.ext_iff]
        rw [h1, h2, h3, ht2_ok', ite_and_ok]
      have hif := execIn_ifNz_true (cond := rV_Kind)
        (els := seqList [progDR_andLt rV_V rV_P, progDR_andNe rV_U rV_V])
        (by rw [hc4_K]; exact hk) (ht1.seq (ht2.seq (ht3.seq ht4)))
      refine ⟨t4, hif.mono (by decide) le_rfl le_rfl, bt4, ?_,
        fun r h1 h2 _ h4 => by
          rw [ht4_o r h1 h4]; simp only [t3, RAMState.setReg, Function.update_of_ne h2]
          rw [ht2_o r h1 h4]; simp only [t1, RAMState.setReg, Function.update_of_ne h2],
        ht4_m.trans ht2_m, ht4_i.trans ht2_i, ht4_ou.trans ht2_ou⟩
      rw [ht4_ok']
      exact ite_eq_ite_of_iff 1 0 (by unfold ValidOneSegRaw; constructor <;> intro h <;> omega)
  obtain ⟨c5, hc5, bc5, hc5_ok, hc5_o, hc5_m, hc5_i, hc5_ou⟩ := hbranch
  have hch := hc1.seq (hc2.seq (hc3.seq (hc4.seq hc5)))
  exact ⟨c5, hch.mono (by decide) le_rfl le_rfl, bc5, hc5_ok,
    fun r h1 h2 h3 h4 => by rw [hc5_o r h1 h2 h3 h4, hc4_pres r h1 h2 h4],
    hc5_m.trans (hc4_m.trans (hc3_m.trans hc1_m)),
    hc5_i.trans (hc4_i.trans (hc3_i.trans hc1_i)),
    hc5_ou.trans (hc4_ou.trans (hc3_ou.trans hc1_ou))⟩

private theorem progDR_valOneSeg_acc_execIn
    {ok kind slen md conn B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B)
    (hOk : s.regs rDR_Ok = ok) (hK : s.regs rV_Kind = kind) (hL : s.regs rV_SLen = slen)
    (hMd : s.regs rV_Md = md) (hConn : s.regs rV_Conn = conn)
    (hmdB : ok ≠ 0 → md + slen < 2 ^ B)
    (hconnB : ok ≠ 0 → conn + slen + 1 < 2 ^ B) :
    ∃ s' : RAMState 80,
      progDR_valOneSeg_acc.ExecIn s s' 8 B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Ok = ok ∧
      s'.regs rV_Md = (if ok ≠ 0 then md + slen else md) ∧
      s'.regs rV_Conn = (if ok ≠ 0 then conn + slen + (if kind = 0 then 1 else 0) else conn) ∧
      (∀ r : Fin 80, r ≠ rV_Md → r ≠ rV_Conn → r ≠ rDR_T1 → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  by_cases hok0 : ok = 0
  · have hif := execIn_ifNz_false (cond := rDR_Ok)
      (thn := seqList [.add rV_Md rV_SLen rV_Md, .add rV_Conn rV_SLen rV_Conn,
        .ifNz rV_Kind .skip (seqList [.setConst rDR_T1 1, .add rV_Conn rDR_T1 rV_Conn])])
      (by rw [hOk, hok0]) (execIn_skip hs_bd)
    exact ⟨s, hif.mono (by decide) le_rfl le_rfl, hs_bd, hOk, by simp [hok0, hMd],
      by simp [hok0, hConn], fun _ _ _ _ => rfl, rfl, rfl, rfl⟩
  · have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by
      have : 2 ^ 2 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega)
    have hmd_lt := hmdB hok0
    have hco_lt := hconnB hok0
    let a1 := s.setReg rV_Md (md + slen)
    have ha1 : (RAMProg.add rV_Md rV_SLen rV_Md).ExecIn s a1 1 B M := by
      simpa [a1, hMd, hL] using execIn_add (a := rV_Md) (b := rV_SLen) (dst := rV_Md) hs_bd
        (by rw [hMd, hL]; exact bitsLen_of_lt hmd_lt)
    have ba1 : a1.Bounded B M := hs_bd.setReg (bitsLen_of_lt hmd_lt)
    let a2 := a1.setReg rV_Conn (conn + slen)
    have ha2 : (RAMProg.add rV_Conn rV_SLen rV_Conn).ExecIn a1 a2 1 B M := by
      have h1 : a1.regs rV_Conn = conn := by simp [a1, RAMState.setReg, Fin.ext_iff, hConn]
      have h2 : a1.regs rV_SLen = slen := by simp [a1, RAMState.setReg, Fin.ext_iff, hL]
      simpa [a2, h1, h2] using execIn_add (a := rV_Conn) (b := rV_SLen) (dst := rV_Conn) ba1
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have ba2 : a2.Bounded B M := ba1.setReg (bitsLen_of_lt (by omega))
    have ha2_K : a2.regs rV_Kind = kind := by simp [a2, a1, RAMState.setReg, Fin.ext_iff, hK]
    by_cases hk0 : kind = 0
    · let a3 := a2.setReg rDR_T1 1
      have ha3 : (RAMProg.setConst rDR_T1 1).ExecIn a2 a3 1 B M := execIn_setConst ba2 h1B
      have ba3 : a3.Bounded B M := ba2.setReg h1B
      let a4 := a3.setReg rV_Conn (conn + slen + 1)
      have ha4 : (RAMProg.add rV_Conn rDR_T1 rV_Conn).ExecIn a3 a4 1 B M := by
        have h1 : a3.regs rV_Conn = conn + slen := by simp [a3, a2, RAMState.setReg, Fin.ext_iff]
        have h2 : a3.regs rDR_T1 = 1 := by simp [a3, RAMState.setReg]
        simpa [a4, h1, h2] using execIn_add (a := rV_Conn) (b := rDR_T1) (dst := rV_Conn) ba3
          (by rw [h1, h2]; exact bitsLen_of_lt hco_lt)
      have ba4 : a4.Bounded B M := ba3.setReg (bitsLen_of_lt hco_lt)
      have hifK := execIn_ifNz_false (cond := rV_Kind) (thn := .skip) (by rw [ha2_K, hk0]) (ha3.seq ha4)
      have hifOk := execIn_ifNz_true (cond := rDR_Ok) (els := .skip) (by rw [hOk]; exact hok0)
        (ha1.seq (ha2.seq hifK))
      exact ⟨a4, hifOk.mono (by decide) le_rfl le_rfl, ba4,
        by simp [a4, a3, a2, a1, RAMState.setReg, Fin.ext_iff, hOk],
        by simp [a4, a3, a2, a1, RAMState.setReg, Fin.ext_iff, hok0],
        by simp [a4, RAMState.setReg, hok0, hk0],
        fun r h1 h2 h3 => by
          simp only [a4, a3, a2, a1, RAMState.setReg,
            Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h1],
        rfl, rfl, rfl⟩
    · have hifK := execIn_ifNz_true (cond := rV_Kind)
        (els := seqList [.setConst rDR_T1 1, .add rV_Conn rDR_T1 rV_Conn])
        (by rw [ha2_K]; exact hk0) (execIn_skip ba2)
      have hifOk := execIn_ifNz_true (cond := rDR_Ok) (els := .skip) (by rw [hOk]; exact hok0)
        (ha1.seq (ha2.seq hifK))
      exact ⟨a2, hifOk.mono (by decide) le_rfl le_rfl, ba2,
        by simp [a2, a1, RAMState.setReg, Fin.ext_iff, hOk],
        by simp [a2, a1, RAMState.setReg, Fin.ext_iff, hok0],
        by simp [a2, RAMState.setReg, hok0, hk0],
        fun r h1 h2 _ => by
          simp only [a2, a1, RAMState.setReg, Function.update_of_ne h2, Function.update_of_ne h1],
        rfl, rfl, rfl⟩

/-! ### Subprogram 5.2: Single-job header validator (`progDR_valJobHdr`) -/

def progDR_valJobHdr_load : RAMProg 80 :=
  seqList [
    .setConst rDR_T1 4, .add rDR_Cur rDR_T1 rDR_T1, progDR_andLe rDR_T1 rV_End,
    .ifNz rDR_Ok (seqList [
      .setConst rDR_T1 1,
      .loadArr rDR_Cur rV_Tag,   .add rDR_Cur rDR_T1 rDR_Cur,
      .loadArr rDR_Cur rV_Aux,   .add rDR_Cur rDR_T1 rDR_Cur,
      .loadArr rDR_Cur rV_P,     .add rDR_Cur rDR_T1 rDR_Cur,
      .loadArr rDR_Cur rV_NSegs, .add rDR_Cur rDR_T1 rDR_Cur
    ]) .skip
  ]

def progDR_valJobHdr_chk1 (k_cut : ℕ) : RAMProg 80 :=
  .ifNz rDR_Ok (seqList [
    .setConst rDR_T1 5, progDR_andLe rV_Tag rDR_T1,
    progDR_andLe rV_Aux rV_BJobs,
    .setConst rDR_T1 3, .lt rDR_T1 rV_Tag rDR_T1,
    .ifNz rDR_T1 (seqList [.setConst rDR_T1 k_cut, progDR_andLe rV_Aux rDR_T1]) .skip
  ]) .skip

def progDR_valJobHdr_chk2 (k_cut : ℕ) : RAMProg 80 :=
  .ifNz rDR_Ok (seqList [
    .setConst rDR_T1 1, progDR_andLe rDR_T1 rV_P,
    .setConst rDR_T1 (max 2 (k_cut + 1)), progDR_andLe rV_P rDR_T1,
    progDR_andLe rV_NSegs rV_End,
    .ifNz rDR_Ok (seqList [
      .setConst rDR_T1 4, .mul rDR_T1 rV_NSegs rDR_T1,
      .add rDR_Cur rDR_T1 rDR_T1, progDR_andLe rDR_T1 rV_End
    ]) .skip
  ]) .skip

def progDR_valJobHdr (k_cut : ℕ) : RAMProg 80 :=
  seqList [progDR_valJobHdr_load, progDR_valJobHdr_chk1 k_cut, progDR_valJobHdr_chk2 k_cut]

private theorem progDR_valJobHdr_load_execIn
    {cur jobsEnd B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 4 ≤ B)
    (hOk : s.regs rDR_Ok = 1) (hCur : s.regs rDR_Cur = cur) (hEnd : s.regs rV_End = jobsEnd)
    (hcurB : cur + 4 < 2 ^ B) :
    ∃ s' : RAMState 80,
      progDR_valJobHdr_load.ExecIn s s' 16 B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Ok = (if cur + 4 ≤ jobsEnd then 1 else 0) ∧
      s'.regs rDR_Cur = (if cur + 4 ≤ jobsEnd then cur + 4 else cur) ∧
      (cur + 4 ≤ jobsEnd →
        s'.regs rV_Tag = memRead s.mem cur ∧
        s'.regs rV_Aux = memRead s.mem (cur + 1) ∧
        s'.regs rV_P = memRead s.mem (cur + 2) ∧
        s'.regs rV_NSegs = memRead s.mem (cur + 3)) ∧
      (∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_Cur → r ≠ rDR_T1 → r ≠ rDR_T4 →
        r ≠ rV_Tag → r ≠ rV_Aux → r ≠ rV_P → r ≠ rV_NSegs → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  have hpowB : 16 ≤ 2 ^ B := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB; omega
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
  have h4B : (bitsOfNat 4).length ≤ B := bitsLen_of_lt (by omega)
  let a1 := s.setReg rDR_T1 4
  have ha1 : (RAMProg.setConst rDR_T1 4).ExecIn s a1 1 B M := execIn_setConst hs_bd h4B
  have ba1 : a1.Bounded B M := hs_bd.setReg h4B
  let a2 := a1.setReg rDR_T1 (cur + 4)
  have ha2 : (RAMProg.add rDR_Cur rDR_T1 rDR_T1).ExecIn a1 a2 1 B M := by
    have h1 : a1.regs rDR_Cur = cur := by simp [a1, RAMState.setReg, Fin.ext_iff, hCur]
    have h2 : a1.regs rDR_T1 = 4 := by simp [a1, RAMState.setReg]
    simpa [a2, h1, h2] using execIn_add (a := rDR_Cur) (b := rDR_T1) (dst := rDR_T1) ba1
      (by rw [h1, h2]; exact bitsLen_of_lt hcurB)
  have ba2 : a2.Bounded B M := ba1.setReg (bitsLen_of_lt hcurB)
  obtain ⟨a3, ha3, ba3, ha3_ok, ha3_o, ha3_m, ha3_i, ha3_ou⟩ :=
    progDR_andLe_execIn rDR_T1 rV_End ba2 (by omega)
  have ha3_ok' : a3.regs rDR_Ok = if cur + 4 ≤ jobsEnd then 1 else 0 := by
    rw [ha3_ok]
    have h1 : a2.regs rDR_T1 = cur + 4 := by simp [a2, RAMState.setReg]
    have h2 : a2.regs rV_End = jobsEnd := by simp [a2, a1, RAMState.setReg, Fin.ext_iff, hEnd]
    have h3 : a2.regs rDR_Ok = 1 := by simp [a2, a1, RAMState.setReg, Fin.ext_iff, hOk]
    rw [h1, h2, h3]
  have ha3_cur : a3.regs rDR_Cur = cur := by
    rw [ha3_o rDR_Cur (by decide) (by decide)]; simp [a2, a1, RAMState.setReg, Fin.ext_iff, hCur]
  by_cases hle : cur + 4 ≤ jobsEnd
  · let b1 := a3.setReg rDR_T1 1
    have hb1 : (RAMProg.setConst rDR_T1 1).ExecIn a3 b1 1 B M := execIn_setConst ba3 h1B
    have bb1 : b1.Bounded B M := ba3.setReg h1B
    let b2 := b1.setReg rV_Tag (memRead s.mem cur)
    have hb2 : (RAMProg.loadArr rDR_Cur rV_Tag).ExecIn b1 b2 1 B M := by
      have h1 : b1.regs rDR_Cur = cur := by simp [b1, RAMState.setReg, Fin.ext_iff, ha3_cur]
      have h := execIn_loadArr (addr := rDR_Cur) (dst := rV_Tag) bb1
      rw [h1] at h; change (RAMProg.loadArr rDR_Cur rV_Tag).ExecIn b1 (b1.setReg rV_Tag (memRead a3.mem cur)) 1 B M at h
      rw [ha3_m] at h; exact h
    have bb2 : b2.Bounded B M := (hb2.choose_spec.2.invariants).2.1
    let b3 := b2.setReg rDR_Cur (cur + 1)
    have hb3 : (RAMProg.add rDR_Cur rDR_T1 rDR_Cur).ExecIn b2 b3 1 B M := by
      have h1 : b2.regs rDR_Cur = cur := by simp [b2, b1, RAMState.setReg, Fin.ext_iff, ha3_cur]
      have h2 : b2.regs rDR_T1 = 1 := by simp [b2, b1, RAMState.setReg, Fin.ext_iff]
      simpa [b3, h1, h2] using execIn_add (a := rDR_Cur) (b := rDR_T1) (dst := rDR_Cur) bb2
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have bb3 : b3.Bounded B M := bb2.setReg (bitsLen_of_lt (by omega))
    let b4 := b3.setReg rV_Aux (memRead s.mem (cur + 1))
    have hb4 : (RAMProg.loadArr rDR_Cur rV_Aux).ExecIn b3 b4 1 B M := by
      have h1 : b3.regs rDR_Cur = cur + 1 := by simp [b3, RAMState.setReg]
      have h := execIn_loadArr (addr := rDR_Cur) (dst := rV_Aux) bb3
      rw [h1] at h; change (RAMProg.loadArr rDR_Cur rV_Aux).ExecIn b3 (b3.setReg rV_Aux (memRead a3.mem (cur + 1))) 1 B M at h
      rw [ha3_m] at h; exact h
    have bb4 : b4.Bounded B M := (hb4.choose_spec.2.invariants).2.1
    let b5 := b4.setReg rDR_Cur (cur + 2)
    have hb5 : (RAMProg.add rDR_Cur rDR_T1 rDR_Cur).ExecIn b4 b5 1 B M := by
      have h1 : b4.regs rDR_Cur = cur + 1 := by simp [b4, b3, RAMState.setReg, Fin.ext_iff]
      have h2 : b4.regs rDR_T1 = 1 := by simp [b4, b3, b2, b1, RAMState.setReg, Fin.ext_iff]
      simpa [b5, h1, h2] using execIn_add (a := rDR_Cur) (b := rDR_T1) (dst := rDR_Cur) bb4
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have bb5 : b5.Bounded B M := bb4.setReg (bitsLen_of_lt (by omega))
    let b6 := b5.setReg rV_P (memRead s.mem (cur + 2))
    have hb6 : (RAMProg.loadArr rDR_Cur rV_P).ExecIn b5 b6 1 B M := by
      have h1 : b5.regs rDR_Cur = cur + 2 := by simp [b5, RAMState.setReg]
      have h := execIn_loadArr (addr := rDR_Cur) (dst := rV_P) bb5
      rw [h1] at h; change (RAMProg.loadArr rDR_Cur rV_P).ExecIn b5 (b5.setReg rV_P (memRead a3.mem (cur + 2))) 1 B M at h
      rw [ha3_m] at h; exact h
    have bb6 : b6.Bounded B M := (hb6.choose_spec.2.invariants).2.1
    let b7 := b6.setReg rDR_Cur (cur + 3)
    have hb7 : (RAMProg.add rDR_Cur rDR_T1 rDR_Cur).ExecIn b6 b7 1 B M := by
      have h1 : b6.regs rDR_Cur = cur + 2 := by simp [b6, b5, RAMState.setReg, Fin.ext_iff]
      have h2 : b6.regs rDR_T1 = 1 := by simp [b6, b5, b4, b3, b2, b1, RAMState.setReg, Fin.ext_iff]
      simpa [b7, h1, h2] using execIn_add (a := rDR_Cur) (b := rDR_T1) (dst := rDR_Cur) bb6
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have bb7 : b7.Bounded B M := bb6.setReg (bitsLen_of_lt (by omega))
    let b8 := b7.setReg rV_NSegs (memRead s.mem (cur + 3))
    have hb8 : (RAMProg.loadArr rDR_Cur rV_NSegs).ExecIn b7 b8 1 B M := by
      have h1 : b7.regs rDR_Cur = cur + 3 := by simp [b7, RAMState.setReg]
      have h := execIn_loadArr (addr := rDR_Cur) (dst := rV_NSegs) bb7
      rw [h1] at h; change (RAMProg.loadArr rDR_Cur rV_NSegs).ExecIn b7 (b7.setReg rV_NSegs (memRead a3.mem (cur + 3))) 1 B M at h
      rw [ha3_m] at h; exact h
    have bb8 : b8.Bounded B M := (hb8.choose_spec.2.invariants).2.1
    let b9 := b8.setReg rDR_Cur (cur + 4)
    have hb9 : (RAMProg.add rDR_Cur rDR_T1 rDR_Cur).ExecIn b8 b9 1 B M := by
      have h1 : b8.regs rDR_Cur = cur + 3 := by simp [b8, b7, RAMState.setReg, Fin.ext_iff]
      have h2 : b8.regs rDR_T1 = 1 := by simp [b8, b7, b6, b5, b4, b3, b2, b1, RAMState.setReg, Fin.ext_iff]
      simpa [b9, h1, h2] using execIn_add (a := rDR_Cur) (b := rDR_T1) (dst := rDR_Cur) bb8
        (by rw [h1, h2]; exact bitsLen_of_lt hcurB)
    have bb9 : b9.Bounded B M := bb8.setReg (bitsLen_of_lt hcurB)
    have hif := execIn_ifNz_true (cond := rDR_Ok) (els := .skip)
      (by rw [ha3_ok']; simp [hle])
      (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq (hb6.seq (hb7.seq (hb8.seq hb9))))))))
    exact ⟨b9, (ha1.seq (ha2.seq (ha3.seq hif))).mono (by decide) le_rfl le_rfl, bb9,
      by simp [b9, b8, b7, b6, b5, b4, b3, b2, b1, RAMState.setReg, Fin.ext_iff, ha3_ok', hle],
      by simp [b9, RAMState.setReg, hle],
      fun _ => ⟨by simp [b9, b8, b7, b6, b5, b4, b3, b2, RAMState.setReg, Fin.ext_iff],
        by simp [b9, b8, b7, b6, b5, b4, RAMState.setReg, Fin.ext_iff],
        by simp [b9, b8, b7, b6, RAMState.setReg, Fin.ext_iff],
        by simp [b9, b8, RAMState.setReg, Fin.ext_iff]⟩,
      fun r h1 hC hT1 hT4 hTag hAux hP hN => by
        simp only [b9, b8, b7, b6, b5, b4, b3, b2, b1, RAMState.setReg,
          Function.update_of_ne hC, Function.update_of_ne hN, Function.update_of_ne hP,
          Function.update_of_ne hAux, Function.update_of_ne hTag, Function.update_of_ne hT1]
        rw [ha3_o r h1 hT4]; simp only [a2, a1, RAMState.setReg, Function.update_of_ne hT1],
      ha3_m, ha3_i, ha3_ou⟩
  · have hif := execIn_ifNz_false (cond := rDR_Ok)
      (thn := seqList [.setConst rDR_T1 1,
        .loadArr rDR_Cur rV_Tag,   .add rDR_Cur rDR_T1 rDR_Cur,
        .loadArr rDR_Cur rV_Aux,   .add rDR_Cur rDR_T1 rDR_Cur,
        .loadArr rDR_Cur rV_P,     .add rDR_Cur rDR_T1 rDR_Cur,
        .loadArr rDR_Cur rV_NSegs, .add rDR_Cur rDR_T1 rDR_Cur])
      (by rw [ha3_ok']; simp [hle]) (execIn_skip ba3)
    exact ⟨a3, (ha1.seq (ha2.seq (ha3.seq hif))).mono (by decide) le_rfl le_rfl, ba3,
      ha3_ok', by simp [ha3_cur, hle], fun h => absurd h hle,
      fun r h1 _ hT1 hT4 _ _ _ _ => by
        rw [ha3_o r h1 hT4]; simp only [a2, a1, RAMState.setReg, Function.update_of_ne hT1],
      ha3_m, ha3_i, ha3_ou⟩

private theorem progDR_valJobHdr_chk1_execIn (k_cut : ℕ)
    {ok tag aux bJobs B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 4 ≤ B) (hkB : k_cut < 2 ^ B)
    (hOk : s.regs rDR_Ok = ok) (hok01 : ok ≤ 1)
    (hTag : s.regs rV_Tag = tag) (hAux : s.regs rV_Aux = aux) (hBJ : s.regs rV_BJobs = bJobs) :
    ∃ s' : RAMState 80,
      (progDR_valJobHdr_chk1 k_cut).ExecIn s s' 20 B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Ok = (if ok = 1 ∧ tag ≤ 5 ∧ aux ≤ bJobs ∧ (tag = 4 ∨ tag = 5 → aux ≤ k_cut) then 1 else 0) ∧
      (∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_T1 → r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  by_cases hok1 : ok = 1
  · have hpowB : 16 ≤ 2 ^ B := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB; omega
    have h3B : (bitsOfNat 3).length ≤ B := bitsLen_of_lt (by omega)
    have h5B : (bitsOfNat 5).length ≤ B := bitsLen_of_lt (by omega)
    have hk_len : (bitsOfNat k_cut).length ≤ B := bitsLen_of_lt hkB
    let c1 := s.setReg rDR_T1 5
    have hc1 : (RAMProg.setConst rDR_T1 5).ExecIn s c1 1 B M := execIn_setConst hs_bd h5B
    have bc1 : c1.Bounded B M := hs_bd.setReg h5B
    obtain ⟨c2, hc2, bc2, hc2_ok, hc2_o, hc2_m, hc2_i, hc2_ou⟩ := progDR_andLe_execIn rV_Tag rDR_T1 bc1 (by omega)
    have hc2_ok' : c2.regs rDR_Ok = if tag ≤ 5 then 1 else 0 := by
      rw [hc2_ok]; simp [c1, RAMState.setReg, Fin.ext_iff, hTag, hOk, hok1]
    obtain ⟨c3, hc3, bc3, hc3_ok, hc3_o, hc3_m, hc3_i, hc3_ou⟩ := progDR_andLe_execIn rV_Aux rV_BJobs bc2 (by omega)
    have hc3_pres : ∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_T1 → r ≠ rDR_T4 → c3.regs r = s.regs r := fun r h1 h2 h4 => by
      rw [hc3_o r h1 h4, hc2_o r h1 h4]; simp [c1, RAMState.setReg, Function.update_of_ne h2]
    have hc3_ok' : c3.regs rDR_Ok = if tag ≤ 5 ∧ aux ≤ bJobs then 1 else 0 := by
      rw [hc3_ok, hc2_o rV_Aux (by decide) (by decide), hc2_o rV_BJobs (by decide) (by decide)]
      simp [c1, RAMState.setReg, Fin.ext_iff, hAux, hBJ, hc2_ok', ite_and_ok]
    let c4 := c3.setReg rDR_T1 3
    have hc4 : (RAMProg.setConst rDR_T1 3).ExecIn c3 c4 1 B M := execIn_setConst bc3 h3B
    have bc4 : c4.Bounded B M := bc3.setReg h3B
    let c5 := c4.setReg rDR_T1 (if 3 < tag then 1 else 0)
    have hc5 : (RAMProg.lt rDR_T1 rV_Tag rDR_T1).ExecIn c4 c5 1 B M := by
      have h1 : c4.regs rDR_T1 = 3 := by simp [c4, RAMState.setReg]
      have h2 : c4.regs rV_Tag = tag := by simp [c4, RAMState.setReg, Fin.ext_iff, hc3_pres rV_Tag (by decide) (by decide) (by decide), hTag]
      simpa [c5, h1, h2] using execIn_lt (a := rDR_T1) (b := rV_Tag) (dst := rDR_T1) bc4 (by omega)
    have bc5 : c5.Bounded B M := (hc5.choose_spec.2.invariants).2.1
    have hbr : ∃ c6 : RAMState 80,
        (RAMProg.ifNz rDR_T1 (seqList [.setConst rDR_T1 k_cut, progDR_andLe rV_Aux rDR_T1]) .skip).ExecIn c5 c6 6 B M ∧
        c6.Bounded B M ∧
        c6.regs rDR_Ok = (if ok = 1 ∧ tag ≤ 5 ∧ aux ≤ bJobs ∧ (tag = 4 ∨ tag = 5 → aux ≤ k_cut) then 1 else 0) ∧
        (∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_T1 → r ≠ rDR_T4 → c6.regs r = c5.regs r) ∧
        c6.mem = c5.mem ∧ c6.inp = c5.inp ∧ c6.out = c5.out := by
      by_cases hgt3 : 3 < tag
      · let d1 := c5.setReg rDR_T1 k_cut
        have hd1 : (RAMProg.setConst rDR_T1 k_cut).ExecIn c5 d1 1 B M := execIn_setConst bc5 hk_len
        have bd1 : d1.Bounded B M := bc5.setReg hk_len
        obtain ⟨d2, hd2, bd2, hd2_ok, hd2_o, hd2_m, hd2_i, hd2_ou⟩ := progDR_andLe_execIn rV_Aux rDR_T1 bd1 (by omega)
        have hif := execIn_ifNz_true (cond := rDR_T1) (els := .skip) (by simp [c5, RAMState.setReg, hgt3]) (hd1.seq hd2)
        refine ⟨d2, hif.mono (by decide) le_rfl le_rfl, bd2, ?_,
          fun r h1 h2 h4 => by rw [hd2_o r h1 h4]; simp [d1, RAMState.setReg, Function.update_of_ne h2],
          hd2_m, hd2_i, hd2_ou⟩
        rw [hd2_ok]
        have h1 : d1.regs rV_Aux = aux := by simp [d1, c5, c4, RAMState.setReg, Fin.ext_iff, hc3_pres rV_Aux (by decide) (by decide) (by decide), hAux]
        have h2 : d1.regs rDR_T1 = k_cut := by simp [d1, RAMState.setReg]
        have h3 : d1.regs rDR_Ok = c3.regs rDR_Ok := by simp [d1, c5, c4, RAMState.setReg, Fin.ext_iff]
        rw [h1, h2, h3, hc3_ok', ite_and_ok]
        exact ite_eq_ite_of_iff 1 0 (by constructor <;> intro h <;> omega)
      · have hif := execIn_ifNz_false (cond := rDR_T1)
          (thn := seqList [.setConst rDR_T1 k_cut, progDR_andLe rV_Aux rDR_T1])
          (by simp [c5, RAMState.setReg, hgt3]) (execIn_skip bc5)
        refine ⟨c5, hif.mono (by decide) le_rfl le_rfl, bc5, ?_, fun _ _ _ _ => rfl, rfl, rfl, rfl⟩
        have h1 : c5.regs rDR_Ok = c3.regs rDR_Ok := by simp [c5, c4, RAMState.setReg, Fin.ext_iff]
        rw [h1, hc3_ok']
        exact ite_eq_ite_of_iff 1 0 (by constructor <;> intro h <;> omega)
    obtain ⟨c6, hc6, bc6, hc6_ok, hc6_o, hc6_m, hc6_i, hc6_ou⟩ := hbr
    have hif := execIn_ifNz_true (cond := rDR_Ok) (els := .skip) (by rw [hOk, hok1]; omega)
      (hc1.seq (hc2.seq (hc3.seq (hc4.seq (hc5.seq hc6)))))
    exact ⟨c6, hif.mono (by decide) le_rfl le_rfl, bc6, hc6_ok,
      fun r h1 h2 h4 => by
        rw [hc6_o r h1 h2 h4]; simp only [c5, c4, RAMState.setReg, Function.update_of_ne h2]
        exact hc3_pres r h1 h2 h4,
      hc6_m.trans (hc3_m.trans hc2_m), hc6_i.trans (hc3_i.trans hc2_i), hc6_ou.trans (hc3_ou.trans hc2_ou)⟩
  · have hok0 : ok = 0 := by omega
    have hif := execIn_ifNz_false (cond := rDR_Ok)
      (thn := seqList [.setConst rDR_T1 5, progDR_andLe rV_Tag rDR_T1,
        progDR_andLe rV_Aux rV_BJobs, .setConst rDR_T1 3, .lt rDR_T1 rV_Tag rDR_T1,
        .ifNz rDR_T1 (seqList [.setConst rDR_T1 k_cut, progDR_andLe rV_Aux rDR_T1]) .skip])
      (by rw [hOk, hok0]) (execIn_skip hs_bd)
    exact ⟨s, hif.mono (by decide) le_rfl le_rfl, hs_bd, by simp [hOk, hok0], fun _ _ _ _ => rfl, rfl, rfl, rfl⟩

private theorem progDR_valJobHdr_chk2_execIn (k_cut : ℕ)
    {ok cur jobsEnd p numSegs B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 4 ≤ B)
    (hOk : s.regs rDR_Ok = ok) (hok01 : ok ≤ 1)
    (hCur : s.regs rDR_Cur = cur) (hEnd : s.regs rV_End = jobsEnd)
    (hP : s.regs rV_P = p) (hNS : s.regs rV_NSegs = numSegs)
    (hkB : max 2 (k_cut + 1) < 2 ^ B)
    (hcurB : cur + 4 * jobsEnd < 2 ^ B) :
    ∃ s' : RAMState 80,
      (progDR_valJobHdr_chk2 k_cut).ExecIn s s' 24 B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Ok = (if ok = 1 ∧ 1 ≤ p ∧ p ≤ max 2 (k_cut + 1) ∧ cur + 4 * numSegs ≤ jobsEnd then 1 else 0) ∧
      (∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_T1 → r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  by_cases hok1 : ok = 1
  · have hpowB : 16 ≤ 2 ^ B := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB; omega
    have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
    have h4B : (bitsOfNat 4).length ≤ B := bitsLen_of_lt (by omega)
    have hmkB : (bitsOfNat (max 2 (k_cut + 1))).length ≤ B := bitsLen_of_lt hkB
    let c1 := s.setReg rDR_T1 1
    have hc1 : (RAMProg.setConst rDR_T1 1).ExecIn s c1 1 B M := execIn_setConst hs_bd h1B
    have bc1 : c1.Bounded B M := hs_bd.setReg h1B
    obtain ⟨c2, hc2, bc2, hc2_ok, hc2_o, hc2_m, hc2_i, hc2_ou⟩ := progDR_andLe_execIn rDR_T1 rV_P bc1 (by omega)
    have hc2_ok' : c2.regs rDR_Ok = if 1 ≤ p then 1 else 0 := by
      rw [hc2_ok]; simp [c1, RAMState.setReg, Fin.ext_iff, hP, hOk, hok1]
    let c3 := c2.setReg rDR_T1 (max 2 (k_cut + 1))
    have hc3 : (RAMProg.setConst rDR_T1 (max 2 (k_cut + 1))).ExecIn c2 c3 1 B M := execIn_setConst bc2 hmkB
    have bc3 : c3.Bounded B M := bc2.setReg hmkB
    obtain ⟨c4, hc4, bc4, hc4_ok, hc4_o, hc4_m, hc4_i, hc4_ou⟩ := progDR_andLe_execIn rV_P rDR_T1 bc3 (by omega)
    have hc4_ok' : c4.regs rDR_Ok = if 1 ≤ p ∧ p ≤ max 2 (k_cut + 1) then 1 else 0 := by
      rw [hc4_ok]
      have h1 : c3.regs rV_P = p := by simp [c3, RAMState.setReg, Fin.ext_iff, hc2_o rV_P (by decide) (by decide), c1, hP]
      have h2 : c3.regs rDR_T1 = max 2 (k_cut + 1) := by simp [c3, RAMState.setReg]
      have h3 : c3.regs rDR_Ok = c2.regs rDR_Ok := by simp [c3, RAMState.setReg, Fin.ext_iff]
      rw [h1, h2, h3, hc2_ok', ite_and_ok]
    obtain ⟨c5, hc5, bc5, hc5_ok, hc5_o, hc5_m, hc5_i, hc5_ou⟩ := progDR_andLe_execIn rV_NSegs rV_End bc4 (by omega)
    have hc5_pres : ∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_T1 → r ≠ rDR_T4 → c5.regs r = s.regs r := fun r h1 h2 h4 => by
      rw [hc5_o r h1 h4, hc4_o r h1 h4]; simp only [c3, RAMState.setReg, Function.update_of_ne h2]
      rw [hc2_o r h1 h4]; simp only [c1, RAMState.setReg, Function.update_of_ne h2]
    have hc5_ok' : c5.regs rDR_Ok = if (1 ≤ p ∧ p ≤ max 2 (k_cut + 1)) ∧ numSegs ≤ jobsEnd then 1 else 0 := by
      rw [hc5_ok]
      have h1 : c4.regs rV_NSegs = numSegs := by
        rw [hc4_o rV_NSegs (by decide) (by decide)]; simp [c3, RAMState.setReg, Fin.ext_iff, hc2_o rV_NSegs (by decide) (by decide), c1, hNS]
      have h2 : c4.regs rV_End = jobsEnd := by
        rw [hc4_o rV_End (by decide) (by decide)]; simp [c3, RAMState.setReg, Fin.ext_iff, hc2_o rV_End (by decide) (by decide), c1, hEnd]
      rw [h1, h2, hc4_ok', ite_and_ok]
    have hbr : ∃ c6 : RAMState 80,
        (RAMProg.ifNz rDR_Ok (seqList [.setConst rDR_T1 4, .mul rDR_T1 rV_NSegs rDR_T1,
          .add rDR_Cur rDR_T1 rDR_T1, progDR_andLe rDR_T1 rV_End]) .skip).ExecIn c5 c6 8 B M ∧
        c6.Bounded B M ∧
        c6.regs rDR_Ok = (if ok = 1 ∧ 1 ≤ p ∧ p ≤ max 2 (k_cut + 1) ∧ cur + 4 * numSegs ≤ jobsEnd then 1 else 0) ∧
        (∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_T1 → r ≠ rDR_T4 → c6.regs r = c5.regs r) ∧
        c6.mem = c5.mem ∧ c6.inp = c5.inp ∧ c6.out = c5.out := by
      by_cases hmid : (1 ≤ p ∧ p ≤ max 2 (k_cut + 1)) ∧ numSegs ≤ jobsEnd
      · have hns_le : numSegs ≤ jobsEnd := hmid.2
        let d1 := c5.setReg rDR_T1 4
        have hd1 : (RAMProg.setConst rDR_T1 4).ExecIn c5 d1 1 B M := execIn_setConst bc5 h4B
        have bd1 : d1.Bounded B M := bc5.setReg h4B
        let d2 := d1.setReg rDR_T1 (4 * numSegs)
        have hd2 : (RAMProg.mul rDR_T1 rV_NSegs rDR_T1).ExecIn d1 d2 1 B M := by
          have h1 : d1.regs rDR_T1 = 4 := by simp [d1, RAMState.setReg]
          have h2 : d1.regs rV_NSegs = numSegs := by simp [d1, RAMState.setReg, Fin.ext_iff, hc5_pres rV_NSegs (by decide) (by decide) (by decide), hNS]
          simpa [d2, h1, h2] using execIn_mul (a := rDR_T1) (b := rV_NSegs) (dst := rDR_T1) bd1
            (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
        have bd2 : d2.Bounded B M := bd1.setReg (bitsLen_of_lt (by omega))
        let d3 := d2.setReg rDR_T1 (cur + 4 * numSegs)
        have hd3 : (RAMProg.add rDR_Cur rDR_T1 rDR_T1).ExecIn d2 d3 1 B M := by
          have h1 : d2.regs rDR_Cur = cur := by simp [d2, d1, RAMState.setReg, Fin.ext_iff, hc5_pres rDR_Cur (by decide) (by decide) (by decide), hCur]
          have h2 : d2.regs rDR_T1 = 4 * numSegs := by simp [d2, RAMState.setReg]
          simpa [d3, h1, h2] using execIn_add (a := rDR_Cur) (b := rDR_T1) (dst := rDR_T1) bd2
            (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
        have bd3 : d3.Bounded B M := bd2.setReg (bitsLen_of_lt (by omega))
        obtain ⟨d4, hd4, bd4, hd4_ok, hd4_o, hd4_m, hd4_i, hd4_ou⟩ := progDR_andLe_execIn rDR_T1 rV_End bd3 (by omega)
        have hif := execIn_ifNz_true (cond := rDR_Ok) (els := .skip)
          (by rw [hc5_ok']; simp [hmid]) (hd1.seq (hd2.seq (hd3.seq hd4)))
        refine ⟨d4, hif.mono (by decide) le_rfl le_rfl, bd4, ?_,
          fun r h1 h2 h4 => by rw [hd4_o r h1 h4]; simp [d3, d2, d1, RAMState.setReg, Function.update_of_ne h2],
          hd4_m, hd4_i, hd4_ou⟩
        rw [hd4_ok]
        have h1 : d3.regs rDR_T1 = cur + 4 * numSegs := by simp [d3, RAMState.setReg]
        have h2 : d3.regs rV_End = jobsEnd := by simp [d3, d2, d1, RAMState.setReg, Fin.ext_iff, hc5_pres rV_End (by decide) (by decide) (by decide), hEnd]
        have h3 : d3.regs rDR_Ok = 1 := by simp [d3, d2, d1, RAMState.setReg, Fin.ext_iff, hc5_ok', hmid]
        rw [h1, h2, h3]
        exact ite_eq_ite_of_iff 1 0 (by constructor <;> intro h <;> omega)
      · have hif := execIn_ifNz_false (cond := rDR_Ok)
          (thn := seqList [.setConst rDR_T1 4, .mul rDR_T1 rV_NSegs rDR_T1,
            .add rDR_Cur rDR_T1 rDR_T1, progDR_andLe rDR_T1 rV_End])
          (by rw [hc5_ok']; simp only [hmid, ↓reduceIte]) (execIn_skip bc5)
        refine ⟨c5, hif.mono (by decide) le_rfl le_rfl, bc5, ?_, fun _ _ _ _ => rfl, rfl, rfl, rfl⟩
        rw [hc5_ok']; simp only [hmid, ↓reduceIte]
        have hfalse : ¬ (ok = 1 ∧ 1 ≤ p ∧ p ≤ max 2 (k_cut + 1) ∧ cur + 4 * numSegs ≤ jobsEnd) := by omega
        simp only [hfalse, ↓reduceIte]
    obtain ⟨c6, hc6, bc6, hc6_ok, hc6_o, hc6_m, hc6_i, hc6_ou⟩ := hbr
    have hif := execIn_ifNz_true (cond := rDR_Ok) (els := .skip) (by rw [hOk, hok1]; omega)
      (hc1.seq (hc2.seq (hc3.seq (hc4.seq (hc5.seq hc6)))))
    exact ⟨c6, hif.mono (by decide) le_rfl le_rfl, bc6, hc6_ok,
      fun r h1 h2 h4 => by rw [hc6_o r h1 h2 h4, hc5_pres r h1 h2 h4],
      hc6_m.trans (hc5_m.trans (hc4_m.trans hc2_m)),
      hc6_i.trans (hc5_i.trans (hc4_i.trans hc2_i)),
      hc6_ou.trans (hc5_ou.trans (hc4_ou.trans hc2_ou))⟩
  · have hok0 : ok = 0 := by omega
    have hif := execIn_ifNz_false (cond := rDR_Ok)
      (thn := seqList [.setConst rDR_T1 1, progDR_andLe rDR_T1 rV_P,
        .setConst rDR_T1 (max 2 (k_cut + 1)), progDR_andLe rV_P rDR_T1,
        progDR_andLe rV_NSegs rV_End,
        .ifNz rDR_Ok (seqList [.setConst rDR_T1 4, .mul rDR_T1 rV_NSegs rDR_T1,
          .add rDR_Cur rDR_T1 rDR_T1, progDR_andLe rDR_T1 rV_End]) .skip])
      (by rw [hOk, hok0]) (execIn_skip hs_bd)
    exact ⟨s, hif.mono (by decide) le_rfl le_rfl, hs_bd, by simp [hOk, hok0], fun _ _ _ _ => rfl, rfl, rfl, rfl⟩

/-! ### Subprogram 5.3: Job segments inner loop & final weight check (`progDR_valJobSegs`) -/

def progDR_valJobSegs_fin : RAMProg 80 :=
  .ifNz rDR_Ok (seqList [
    .setConst rDR_T1 4, .mul rDR_T1 rV_Md rDR_T1, .add rV_P rDR_T1 rDR_T1,
    progDR_andLe rDR_T1 rV_MaxQ,
    .setConst rDR_T1 103, .mul rDR_T1 rV_Md rDR_T1, .add rDR_T1 rV_Conn rDR_T1,
    progDR_andLe rDR_T1 rV_MaxWt
  ]) .skip

def progDR_valJobSegs : RAMProg 80 :=
  .ifNz rDR_Ok (seqList [
    .setConst rV_Md 0, .setConst rV_Conn 0,
    forLoop rV_SegIdx rV_NSegs rV_SegCond progDR_valOneSeg,
    progDR_valJobSegs_fin
  ]) .skip

private theorem progDR_valJobSegs_fin_execIn
    {ok p md conn maxQ maxWt B M : ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 8 ≤ B)
    (hOk : s.regs rDR_Ok = ok) (hok01 : ok ≤ 1)
    (hP : s.regs rV_P = p) (hMd : s.regs rV_Md = md) (hConn : s.regs rV_Conn = conn)
    (hMQ : s.regs rV_MaxQ = maxQ) (hMW : s.regs rV_MaxWt = maxWt)
    (hpB : p + 4 * md < 2 ^ B) (hwB : 103 * md + conn < 2 ^ B) :
    ∃ s' : RAMState 80,
      progDR_valJobSegs_fin.ExecIn s s' 16 B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Ok = (if ok = 1 ∧ p + 4 * md ≤ maxQ ∧ 103 * md + conn ≤ maxWt then 1 else 0) ∧
      (∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_T1 → r ≠ rDR_T4 → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  by_cases hok1 : ok = 1
  · have hpowB : 256 ≤ 2 ^ B := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hB; omega
    have h4B : (bitsOfNat 4).length ≤ B := bitsLen_of_lt (by omega)
    have h103B : (bitsOfNat 103).length ≤ B := bitsLen_of_lt (by omega)
    let f1 := s.setReg rDR_T1 4
    have hf1 : (RAMProg.setConst rDR_T1 4).ExecIn s f1 1 B M := execIn_setConst hs_bd h4B
    have bf1 : f1.Bounded B M := hs_bd.setReg h4B
    let f2 := f1.setReg rDR_T1 (4 * md)
    have hf2 : (RAMProg.mul rDR_T1 rV_Md rDR_T1).ExecIn f1 f2 1 B M := by
      have h1 : f1.regs rDR_T1 = 4 := by simp [f1, RAMState.setReg]
      have h2 : f1.regs rV_Md = md := by simp [f1, RAMState.setReg, Fin.ext_iff, hMd]
      simpa [f2, h1, h2] using execIn_mul (a := rDR_T1) (b := rV_Md) (dst := rDR_T1) bf1
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have bf2 : f2.Bounded B M := bf1.setReg (bitsLen_of_lt (by omega))
    let f3 := f2.setReg rDR_T1 (p + 4 * md)
    have hf3 : (RAMProg.add rV_P rDR_T1 rDR_T1).ExecIn f2 f3 1 B M := by
      have h1 : f2.regs rV_P = p := by simp [f2, f1, RAMState.setReg, Fin.ext_iff, hP]
      have h2 : f2.regs rDR_T1 = 4 * md := by simp [f2, RAMState.setReg]
      simpa [f3, h1, h2] using execIn_add (a := rV_P) (b := rDR_T1) (dst := rDR_T1) bf2
        (by rw [h1, h2]; exact bitsLen_of_lt hpB)
    have bf3 : f3.Bounded B M := bf2.setReg (bitsLen_of_lt hpB)
    obtain ⟨f4, hf4, bf4, hf4_ok, hf4_o, hf4_m, hf4_i, hf4_ou⟩ := progDR_andLe_execIn rDR_T1 rV_MaxQ bf3 (by omega)
    have hf4_ok' : f4.regs rDR_Ok = if p + 4 * md ≤ maxQ then 1 else 0 := by
      rw [hf4_ok]
      have h1 : f3.regs rDR_T1 = p + 4 * md := by simp [f3, RAMState.setReg]
      have h2 : f3.regs rV_MaxQ = maxQ := by simp [f3, f2, f1, RAMState.setReg, Fin.ext_iff, hMQ]
      have h3 : f3.regs rDR_Ok = 1 := by simp [f3, f2, f1, RAMState.setReg, Fin.ext_iff, hOk, hok1]
      rw [h1, h2, h3]
    let f5 := f4.setReg rDR_T1 103
    have hf5 : (RAMProg.setConst rDR_T1 103).ExecIn f4 f5 1 B M := execIn_setConst bf4 h103B
    have bf5 : f5.Bounded B M := bf4.setReg h103B
    let f6 := f5.setReg rDR_T1 (103 * md)
    have hf6 : (RAMProg.mul rDR_T1 rV_Md rDR_T1).ExecIn f5 f6 1 B M := by
      have h1 : f5.regs rDR_T1 = 103 := by simp [f5, RAMState.setReg]
      have h2 : f5.regs rV_Md = md := by
        simp [f5, RAMState.setReg, Fin.ext_iff, hf4_o rV_Md (by decide) (by decide), f3, f2, f1, hMd]
      simpa [f6, h1, h2] using execIn_mul (a := rDR_T1) (b := rV_Md) (dst := rDR_T1) bf5
        (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    have bf6 : f6.Bounded B M := bf5.setReg (bitsLen_of_lt (by omega))
    let f7 := f6.setReg rDR_T1 (103 * md + conn)
    have hf7 : (RAMProg.add rDR_T1 rV_Conn rDR_T1).ExecIn f6 f7 1 B M := by
      have h1 : f6.regs rDR_T1 = 103 * md := by simp [f6, RAMState.setReg]
      have h2 : f6.regs rV_Conn = conn := by
        simp [f6, f5, RAMState.setReg, Fin.ext_iff, hf4_o rV_Conn (by decide) (by decide), f3, f2, f1, hConn]
      simpa [f7, h1, h2] using execIn_add (a := rDR_T1) (b := rV_Conn) (dst := rDR_T1) bf6
        (by rw [h1, h2]; exact bitsLen_of_lt hwB)
    have bf7 : f7.Bounded B M := bf6.setReg (bitsLen_of_lt hwB)
    obtain ⟨f8, hf8, bf8, hf8_ok, hf8_o, hf8_m, hf8_i, hf8_ou⟩ := progDR_andLe_execIn rDR_T1 rV_MaxWt bf7 (by omega)
    have hf8_ok' : f8.regs rDR_Ok = if ok = 1 ∧ p + 4 * md ≤ maxQ ∧ 103 * md + conn ≤ maxWt then 1 else 0 := by
      rw [hf8_ok]
      have h1 : f7.regs rDR_T1 = 103 * md + conn := by simp [f7, RAMState.setReg]
      have h2 : f7.regs rV_MaxWt = maxWt := by
        simp [f7, f6, f5, RAMState.setReg, Fin.ext_iff, hf4_o rV_MaxWt (by decide) (by decide), f3, f2, f1, hMW]
      have h3 : f7.regs rDR_Ok = f4.regs rDR_Ok := by simp [f7, f6, f5, RAMState.setReg, Fin.ext_iff]
      rw [h1, h2, h3, hf4_ok', ite_and_ok]
      exact ite_eq_ite_of_iff 1 0 (by simp [hok1])
    have hif := execIn_ifNz_true (cond := rDR_Ok) (els := .skip) (by rw [hOk, hok1]; omega)
      (hf1.seq (hf2.seq (hf3.seq (hf4.seq (hf5.seq (hf6.seq (hf7.seq hf8)))))))
    exact ⟨f8, hif.mono (by decide) le_rfl le_rfl, bf8, hf8_ok',
      fun r h1 h2 h4 => by
        rw [hf8_o r h1 h4]; simp only [f7, f6, f5, RAMState.setReg, Function.update_of_ne h2]
        rw [hf4_o r h1 h4]; simp only [f3, f2, f1, RAMState.setReg, Function.update_of_ne h2],
      hf8_m.trans hf4_m, hf8_i.trans hf4_i, hf8_ou.trans hf4_ou⟩
  · have hok0 : ok = 0 := by omega
    have hif := execIn_ifNz_false (cond := rDR_Ok)
      (thn := seqList [.setConst rDR_T1 4, .mul rDR_T1 rV_Md rDR_T1, .add rV_P rDR_T1 rDR_T1,
        progDR_andLe rDR_T1 rV_MaxQ, .setConst rDR_T1 103, .mul rDR_T1 rV_Md rDR_T1,
        .add rDR_T1 rV_Conn rDR_T1, progDR_andLe rDR_T1 rV_MaxWt])
      (by rw [hOk, hok0]) (execIn_skip hs_bd)
    exact ⟨s, hif.mono (by decide) le_rfl le_rfl, hs_bd, by simp [hOk, hok0], fun _ _ _ _ => rfl, rfl, rfl, rfl⟩

private theorem progDR_valJobSegs_execIn
    {L_in jobsLen numPts start p numSegs maxQ maxWt B M : ℕ}
    {xs : List ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B)
    (hlen_eq : xs.length = 11 + jobsLen + 2 * numPts) (hlen_L : xs.length ≤ L_in)
    (hMemIn : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j])
    (hOk : s.regs rDR_Ok = 1)
    (hCur : s.regs rDR_Cur = 11 + start)
    (hP : s.regs rV_P = p) (hNS : s.regs rV_NSegs = numSegs)
    (hMQ : s.regs rV_MaxQ = maxQ) (hMW : s.regs rV_MaxWt = maxWt)
    (hSpan : start + 4 * numSegs ≤ jobsLen)
    (hB_val : p + 110 * L_in * maxQ + 10 * L_in + 64 < 2 ^ B) :
    let arr := (xs.drop 11).take jobsLen
    ∃ s' : RAMState 80,
      progDR_valJobSegs.ExecIn s s' (50 * L_in + 30) B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Ok ≤ 1 ∧
      (s'.regs rDR_Ok = 1 ↔
        ∃ segs, decodeSegsAux arr numSegs start = some (segs, start + 4 * numSegs) ∧
          ValidSegs p segs ∧ segsNumQubits p segs ≤ maxQ ∧
          bondsAbsWeight (segsCompBonds p segs) ≤ maxWt) ∧
      (s'.regs rDR_Ok = 1 → s'.regs rDR_Cur = 11 + start + 4 * numSegs) ∧
      s'.regs rDR_Cur ≤ 11 + jobsLen ∧
      (∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_Cur → r ≠ rDR_T1 → r ≠ rDR_T3 → r ≠ rDR_T4 →
        r ≠ rV_Md → r ≠ rV_Conn → r ≠ rV_SegIdx → r ≠ rV_SegCond →
        r ≠ rV_Kind → r ≠ rV_U → r ≠ rV_V → r ≠ rV_SLen → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  intro arr
  have h110_eq : 110 * L_in * maxQ = 110 * (L_in * maxQ) := by ring
  have hpowB : 64 < 2 ^ B := by have : 2 ^ 16 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega
  have h0B : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
  have hns_L : numSegs ≤ L_in := by omega
  have harr_len : arr.length = jobsLen := by dsimp only [arr]; simp; omega
  let a1 := s.setReg rV_Md 0
  have ha1 : (RAMProg.setConst rV_Md 0).ExecIn s a1 1 B M := execIn_setConst hs_bd h0B
  have ba1 : a1.Bounded B M := hs_bd.setReg h0B
  let a2 := a1.setReg rV_Conn 0
  have ha2 : (RAMProg.setConst rV_Conn 0).ExecIn a1 a2 1 B M := execIn_setConst ba1 h0B
  have ba2 : a2.Bounded B M := ba1.setReg h0B
  let InvSeg : ℕ → RAMState 80 → Prop := fun i u =>
    u.Bounded B M ∧
    u.regs rV_SegIdx = i ∧ u.regs rV_NSegs = numSegs ∧
    u.regs rV_SegCond = (if i < numSegs then 1 else 0) ∧
    u.regs rDR_Ok ≤ 1 ∧
    (u.regs rDR_Ok = 1 ↔
      ∃ segs, decodeSegsAux arr i start = some (segs, start + 4 * i) ∧
        ValidSegs p segs ∧ ∀ seg ∈ segs, seg.len ≤ maxQ) ∧
    (u.regs rDR_Ok = 1 →
      u.regs rDR_Cur = 11 + start + 4 * i ∧
      ∀ segs, decodeSegsAux arr i start = some (segs, start + 4 * i) →
        u.regs rV_Md = segsTotalDiamonds segs ∧ u.regs rV_Conn = segsConnWt segs) ∧
    u.regs rDR_Cur ≤ 11 + jobsLen ∧
    u.regs rV_Md ≤ i * maxQ ∧ u.regs rV_Conn ≤ i * (maxQ + 1) ∧
    (∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_Cur → r ≠ rDR_T1 → r ≠ rDR_T3 → r ≠ rDR_T4 →
      r ≠ rV_Md → r ≠ rV_Conn → r ≠ rV_SegIdx → r ≠ rV_SegCond →
      r ≠ rV_Kind → r ≠ rV_U → r ≠ rV_V → r ≠ rV_SLen → u.regs r = s.regs r) ∧
    u.mem = s.mem ∧ u.inp = s.inp ∧ u.out = s.out
  have hloop := forLoop_execIn rV_SegIdx rV_NSegs rV_SegCond (by decide) (by decide) (by decide)
    progDR_valOneSeg numSegs 45 B M (by omega) (bitsLen_of_lt (by omega)) InvSeg
    (fun i hi u hu => by
      obtain ⟨ubd, uI, uL, uC, uOk01, uOkIff, uOkVal, uCurLe, uMdLe, uConnLe, uPres, uM, uIn, uOu⟩ := hu
      refine ⟨ubd, uI, uL, by simp [uC, hi], ?_⟩
      have hi_L : i + 1 ≤ L_in := by omega
      have him_mul : (i + 1) * maxQ ≤ L_in * maxQ := Nat.mul_le_mul_right maxQ hi_L
      have hic_mul : (i + 1) * (maxQ + 1) ≤ L_in * maxQ + L_in := by
        have h1 : (i + 1) * (maxQ + 1) = (i + 1) * maxQ + (i + 1) := by ring
        omega
      have hi1B : (bitsOfNat (i + 1)).length ≤ B := bitsLen_of_lt (by omega)
      have hiteI : (bitsOfNat (if i + 1 < numSegs then 1 else 0)).length ≤ B := by
        split_ifs <;> exact bitsLen_of_lt (by omega)
      have hstep : ∃ u' : RAMState 80,
          progDR_valOneSeg.ExecIn u u' 45 B M ∧ u'.Bounded B M ∧
          u'.regs rDR_Ok ≤ 1 ∧
          (u'.regs rDR_Ok = 1 ↔
            ∃ segs, decodeSegsAux arr (i + 1) start = some (segs, start + 4 * (i + 1)) ∧
              ValidSegs p segs ∧ ∀ seg ∈ segs, seg.len ≤ maxQ) ∧
          (u'.regs rDR_Ok = 1 →
            u'.regs rDR_Cur = 11 + start + 4 * (i + 1) ∧
            ∀ segs, decodeSegsAux arr (i + 1) start = some (segs, start + 4 * (i + 1)) →
              u'.regs rV_Md = segsTotalDiamonds segs ∧ u'.regs rV_Conn = segsConnWt segs) ∧
          u'.regs rDR_Cur ≤ 11 + jobsLen ∧
          u'.regs rV_Md ≤ (i + 1) * maxQ ∧ u'.regs rV_Conn ≤ (i + 1) * (maxQ + 1) ∧
          (∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_Cur → r ≠ rDR_T1 → r ≠ rDR_T3 → r ≠ rDR_T4 →
            r ≠ rV_Md → r ≠ rV_Conn → r ≠ rV_Kind → r ≠ rV_U → r ≠ rV_V → r ≠ rV_SLen →
            u'.regs r = u.regs r) ∧
          u'.mem = u.mem ∧ u'.inp = u.inp ∧ u'.out = u.out := by
        by_cases hok1 : u.regs rDR_Ok = 1
        · obtain ⟨hCur_eq, hWt_eq⟩ := uOkVal hok1
          obtain ⟨segs0, hdec0, hval0, hlen0⟩ := uOkIff.mp hok1
          obtain ⟨hMd_eq, hConn_eq⟩ := hWt_eq segs0 hdec0
          have hpos_le : start + 4 * i + 4 ≤ arr.length := by rw [harr_len]; omega
          have hcurB : (11 + start + 4 * i) + 4 < 2 ^ B := by omega
          obtain ⟨w1, hw1, bw1, hw1_cur, hw1_K, hw1_U, hw1_V, hw1_L, hw1_o, hw1_m, hw1_i, hw1_ou⟩ :=
            progDR_valOneSeg_load_execIn ubd (by omega) hCur_eq hcurB
          have hget0 : memRead u.mem (11 + start + 4 * i) = arr.getD (start + 4 * i) 0 := by
            rw [uM, show 11 + start + 4 * i = 11 + (start + 4 * i) by omega]
            exact arr_getD_eq_memRead hlen_eq hMemIn (by omega)
          have hget1 : memRead u.mem (11 + start + 4 * i + 1) = arr.getD (start + 4 * i + 1) 0 := by
            rw [uM, show 11 + start + 4 * i + 1 = 11 + (start + 4 * i + 1) by omega]
            exact arr_getD_eq_memRead hlen_eq hMemIn (by omega)
          have hget2 : memRead u.mem (11 + start + 4 * i + 2) = arr.getD (start + 4 * i + 2) 0 := by
            rw [uM, show 11 + start + 4 * i + 2 = 11 + (start + 4 * i + 2) by omega]
            exact arr_getD_eq_memRead hlen_eq hMemIn (by omega)
          have hget3 : memRead u.mem (11 + start + 4 * i + 3) = arr.getD (start + 4 * i + 3) 0 := by
            rw [uM, show 11 + start + 4 * i + 3 = 11 + (start + 4 * i + 3) by omega]
            exact arr_getD_eq_memRead hlen_eq hMemIn (by omega)
          rw [hget0] at hw1_K; rw [hget1] at hw1_U; rw [hget2] at hw1_V; rw [hget3] at hw1_L
          set kind := arr.getD (start + 4 * i) 0
          set uu := arr.getD (start + 4 * i + 1) 0
          set vv := arr.getD (start + 4 * i + 2) 0
          set slen := arr.getD (start + 4 * i + 3) 0
          obtain ⟨w2, hw2, bw2, hw2_ok, hw2_o, hw2_m, hw2_i, hw2_ou⟩ :=
            progDR_valOneSeg_chk_execIn bw1 (by omega)
              (by rw [hw1_o rDR_Ok (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hok1])
              (by rw [hw1_o rV_P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                      uPres rV_P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hP])
              (by rw [hw1_o rV_MaxQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                      uPres rV_MaxQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMQ])
              hw1_K hw1_U hw1_V hw1_L
          have hw2_K : w2.regs rV_Kind = kind := by rw [hw2_o rV_Kind (by decide) (by decide) (by decide) (by decide), hw1_K]
          have hw2_L : w2.regs rV_SLen = slen := by rw [hw2_o rV_SLen (by decide) (by decide) (by decide) (by decide), hw1_L]
          have hw2_Md : w2.regs rV_Md = u.regs rV_Md := by
            rw [hw2_o rV_Md (by decide) (by decide) (by decide) (by decide),
                hw1_o rV_Md (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
          have hw2_Conn : w2.regs rV_Conn = u.regs rV_Conn := by
            rw [hw2_o rV_Conn (by decide) (by decide) (by decide) (by decide),
                hw1_o rV_Conn (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
          have hmd_add_lt : (if ValidOneSegRaw p maxQ kind uu vv slen then 1 else 0) ≠ 0 →
              u.regs rV_Md + slen < 2 ^ B := fun hnz => by
            have hvr : ValidOneSegRaw p maxQ kind uu vv slen := by by_contra hc; simp [hc] at hnz
            have hslQ : slen ≤ maxQ := hvr.2.2.1
            have : u.regs rV_Md + slen ≤ (i + 1) * maxQ := by rw [Nat.succ_mul]; omega
            omega
          have hconn_add_lt : (if ValidOneSegRaw p maxQ kind uu vv slen then 1 else 0) ≠ 0 →
              u.regs rV_Conn + slen + 1 < 2 ^ B := fun hnz => by
            have hvr : ValidOneSegRaw p maxQ kind uu vv slen := by by_contra hc; simp [hc] at hnz
            have hslQ : slen ≤ maxQ := hvr.2.2.1
            have : u.regs rV_Conn + slen + 1 ≤ (i + 1) * (maxQ + 1) := by rw [Nat.succ_mul]; omega
            omega
          obtain ⟨w3, hw3, bw3, hw3_ok, hw3_Md, hw3_Conn, hw3_o, hw3_m, hw3_i, hw3_ou⟩ :=
            progDR_valOneSeg_acc_execIn bw2 (by omega) hw2_ok hw2_K hw2_L hw2_Md hw2_Conn hmd_add_lt hconn_add_lt
          have hif := execIn_ifNz_true (cond := rDR_Ok) (els := .skip) (by omega) (hw1.seq (hw2.seq hw3))
          have hw3_cur : w3.regs rDR_Cur = 11 + start + 4 * (i + 1) := by
            rw [hw3_o rDR_Cur (by decide) (by decide) (by decide),
                hw2_o rDR_Cur (by decide) (by decide) (by decide) (by decide), hw1_cur]; omega
          refine ⟨w3, hif.mono (by decide) le_rfl le_rfl, bw3, by rw [hw3_ok]; split_ifs <;> omega, ?_, ?_,
            by omega, ?_, ?_,
            fun r h1 hC hT1 hT3 hT4 hM hCo hK hU hV hL => by
              rw [hw3_o r hM hCo hT1, hw2_o r h1 hT1 hT3 hT4, hw1_o r hC hT1 hK hU hV hL],
            hw3_m.trans (hw2_m.trans hw1_m), hw3_i.trans (hw2_i.trans hw1_i), hw3_ou.trans (hw2_ou.trans hw1_ou)⟩
          · constructor
            · intro hw1_eq
              have hvr : ValidOneSegRaw p maxQ kind uu vv slen := by
                rw [hw3_ok] at hw1_eq; by_contra hc; simp only [hc, ↓reduceIte] at hw1_eq; omega
              obtain ⟨seg1, hdec1, hval1, hlen1⟩ := (decodeSegsAux_one_iff hpos_le).mp hvr
              refine ⟨segs0 ++ [seg1], ?_, ?_, ?_⟩
              · rw [decodeSegsAux_add arr i 1 start, hdec0]
                simp only [hdec1]
                exact congrArg some (Prod.ext rfl (by omega))
              · intro seg hs; rw [List.mem_append] at hs
                rcases hs with hs | hs
                · exact hval0 seg hs
                · exact hval1 seg hs
              · intro seg hs; rw [List.mem_append] at hs
                rcases hs with hs | hs
                · exact hlen0 seg hs
                · simp at hs; subst hs; exact hlen1
            · rintro ⟨segs, hdec, hval, hlen⟩
              rw [decodeSegsAux_add arr i 1 start, hdec0] at hdec
              cases h1 : decodeSegsAux arr 1 (start + 4 * i) with
              | none => simp [h1] at hdec
              | some rp =>
                rcases rp with ⟨s2, p2⟩
                simp only [h1, Option.some.injEq, Prod.mk.injEq] at hdec
                rcases hdec with ⟨rfl, rfl⟩
                obtain ⟨hp2, _, hs2len⟩ := decodeSegsAux_pos_eq (by rw [harr_len]; omega) h1
                rcases List.length_eq_one_iff.mp hs2len with ⟨seg1, rfl⟩
                rw [hp2] at h1
                have hvr : ValidOneSegRaw p maxQ kind uu vv slen := (decodeSegsAux_one_iff hpos_le).mpr
                  ⟨seg1, h1, fun s hs => hval s (List.mem_append_right _ hs),
                    hlen seg1 (List.mem_append_right _ List.mem_cons_self)⟩
                rw [hw3_ok]; exact ite_eq_left_iff.mpr fun hc => absurd hvr hc
          · intro hw1_eq
            have hvr : ValidOneSegRaw p maxQ kind uu vv slen := by
              rw [hw3_ok] at hw1_eq; by_contra hc; simp only [hc, ↓reduceIte] at hw1_eq; omega
            have hite1 : (if ValidOneSegRaw p maxQ kind uu vv slen then 1 else 0) = 1 :=
              ite_eq_left_iff.mpr fun hc => absurd hvr hc
            refine ⟨hw3_cur, fun segs hdec => ?_⟩
            rw [decodeSegsAux_add arr i 1 start, hdec0] at hdec
            cases h1 : decodeSegsAux arr 1 (start + 4 * i) with
            | none => simp [h1] at hdec
            | some rp =>
              rcases rp with ⟨s2, p2⟩
              simp only [h1, Option.some.injEq, Prod.mk.injEq] at hdec
              rcases hdec with ⟨rfl, rfl⟩
              obtain ⟨hp2, _, hs2len⟩ := decodeSegsAux_pos_eq (by rw [harr_len]; omega) h1
              rcases List.length_eq_one_iff.mp hs2len with ⟨seg1, rfl⟩
              rw [hp2] at h1
              obtain ⟨hseg_l, hseg_k⟩ := decodeSegsAux_one_weights hpos_le h1
              constructor
              · rw [hw3_Md, hite1]
                simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, hMd_eq, segsTotalDiamonds_append]
                simp [segsTotalDiamonds, hseg_l, slen]
              · rw [hw3_Conn, hite1]
                simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, hConn_eq, segsConnWt_append]
                simp [segsConnWt, hseg_l, hseg_k, slen, kind]; omega
          · rw [hw3_Md]
            by_cases hvr : ValidOneSegRaw p maxQ kind uu vv slen
            · have hite1 : (if ValidOneSegRaw p maxQ kind uu vv slen then 1 else 0) = 1 :=
                ite_eq_left_iff.mpr fun hc => absurd hvr hc
              rw [hite1]; simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
              have : slen ≤ maxQ := hvr.2.2.1
              rw [Nat.succ_mul]; omega
            · have hite0 : (if ValidOneSegRaw p maxQ kind uu vv slen then 1 else 0) = 0 :=
                ite_eq_right_iff.mpr fun h => absurd h hvr
              rw [hite0]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
              rw [Nat.succ_mul]; omega
          · rw [hw3_Conn]
            by_cases hvr : ValidOneSegRaw p maxQ kind uu vv slen
            · have hite1 : (if ValidOneSegRaw p maxQ kind uu vv slen then 1 else 0) = 1 :=
                ite_eq_left_iff.mpr fun hc => absurd hvr hc
              rw [hite1]; simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
              have : slen ≤ maxQ := hvr.2.2.1
              rw [Nat.succ_mul]; split_ifs <;> omega
            · have hite0 : (if ValidOneSegRaw p maxQ kind uu vv slen then 1 else 0) = 0 :=
                ite_eq_right_iff.mpr fun h => absurd h hvr
              rw [hite0]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
              rw [Nat.succ_mul]; omega
        · have hok0 : u.regs rDR_Ok = 0 := by omega
          have hif := execIn_ifNz_false (cond := rDR_Ok)
            (thn := seqList [progDR_valOneSeg_load, progDR_valOneSeg_chk, progDR_valOneSeg_acc])
            hok0 (execIn_skip ubd)
          refine ⟨u, hif.mono (by decide) le_rfl le_rfl, ubd, by omega, ?_,
            fun h => by omega, uCurLe,
            by rw [Nat.succ_mul]; omega, by rw [Nat.succ_mul]; omega,
            fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, rfl, rfl, rfl⟩
          constructor
          · intro h; omega
          · rintro ⟨segs, hdec, hval, hlen⟩
            rw [decodeSegsAux_add arr i 1 start] at hdec
            cases h0 : decodeSegsAux arr i start with
            | none => simp [h0] at hdec
            | some rp0 =>
              rcases rp0 with ⟨s0, p0⟩
              simp only [h0] at hdec
              obtain ⟨hp0, _, _⟩ := decodeSegsAux_pos_eq (by rw [harr_len]; omega) h0
              cases h1 : decodeSegsAux arr 1 p0 with
              | none => simp [h1] at hdec
              | some rp1 =>
                rcases rp1 with ⟨s1, p1⟩
                simp only [h1, Option.some.injEq, Prod.mk.injEq] at hdec
                rcases hdec with ⟨rfl, _⟩
                have : u.regs rDR_Ok = 1 := uOkIff.mpr ⟨s0, hp0 ▸ h0,
                  fun seg hs => hval seg (List.mem_append_left _ hs),
                  fun seg hs => hlen seg (List.mem_append_left _ hs)⟩
                omega
      obtain ⟨u', hu', bu', h'Ok01, h'OkIff, h'OkVal, h'CurLe, h'MdLe, h'ConnLe, h'Pres, h'M, h'In, h'Ou⟩ := hstep
      refine ⟨u', hu', bu',
        by rw [h'Pres rV_SegIdx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                 (by decide) (by decide) (by decide) (by decide), uI],
        by rw [h'Pres rV_NSegs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                 (by decide) (by decide) (by decide) (by decide), uL], ?_⟩
      refine ⟨((bu'.setReg h1B).setReg hi1B).setReg hiteI,
        by simp [RAMState.setReg, Fin.ext_iff],
        by simp [RAMState.setReg, Fin.ext_iff,
             h'Pres rV_NSegs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
               (by decide) (by decide) (by decide) (by decide), uL],
        by simp [RAMState.setReg],
        by simpa [RAMState.setReg, Fin.ext_iff] using h'Ok01,
        by simpa [RAMState.setReg, Fin.ext_iff] using h'OkIff,
        by simpa [RAMState.setReg, Fin.ext_iff] using h'OkVal,
        by simpa [RAMState.setReg, Fin.ext_iff] using h'CurLe,
        by simpa [RAMState.setReg, Fin.ext_iff] using h'MdLe,
        by simpa [RAMState.setReg, Fin.ext_iff] using h'ConnLe,
        fun r h1 hC hT1 hT3 hT4 hMd hCo hSI hSC hK hU hV hL => by
          simp only [RAMState.setReg, Function.update_of_ne hSC, Function.update_of_ne hSI]
          rw [h'Pres r h1 hC hT1 hT3 hT4 hMd hCo hK hU hV hL,
              uPres r h1 hC hT1 hT3 hT4 hMd hCo hSI hSC hK hU hV hL],
        h'M.trans uM, h'In.trans uIn, h'Ou.trans uOu⟩)
    (fun u hu => ⟨hu.1, by simp [hu.2.2.2.1]⟩)
    ba2 (by simp [a2, a1, RAMState.setReg, Fin.ext_iff, hNS])
    (by
      have hite0 : (bitsOfNat (if 0 < numSegs then 1 else 0)).length ≤ B := by
        split_ifs <;> exact bitsLen_of_lt (by omega)
      refine ⟨(ba2.setReg h0B).setReg hite0,
        by simp [RAMState.setReg, Fin.ext_iff],
        by simp [a2, a1, RAMState.setReg, Fin.ext_iff, hNS],
        by simp [RAMState.setReg],
        by simp [a2, a1, RAMState.setReg, Fin.ext_iff, hOk],
        by simp [a2, a1, RAMState.setReg, Fin.ext_iff, hOk, decodeSegsAux, ValidSegs],
        fun _ => ⟨by simp [a2, a1, RAMState.setReg, Fin.ext_iff, hCur],
          fun segs hdec => by
            simp [decodeSegsAux] at hdec; rcases hdec with rfl
            simp [a2, a1, RAMState.setReg, Fin.ext_iff, segsTotalDiamonds, segsConnWt]⟩,
        by simp [a2, a1, RAMState.setReg, Fin.ext_iff, hCur]; omega,
        by simp [a2, a1, RAMState.setReg, Fin.ext_iff],
        by simp [a2, a1, RAMState.setReg, Fin.ext_iff],
        fun r _ _ _ _ _ hMd hCo hSI hSC _ _ _ _ => by
          simp only [a2, a1, RAMState.setReg, Function.update_of_ne hSC, Function.update_of_ne hSI,
            Function.update_of_ne hCo, Function.update_of_ne hMd],
        rfl, rfl, rfl⟩)
  obtain ⟨a3, ⟨ba3, _, _, _, ha3_ok01, ha3_okIff, ha3_okVal, ha3_curLe, ha3_mdLe, ha3_connLe, ha3_pres, ha3_m, ha3_i, ha3_ou⟩, ha3_ex⟩ := hloop
  have hns_m_le : numSegs * maxQ ≤ L_in * maxQ := Nat.mul_le_mul_right maxQ hns_L
  have hns_c_le : numSegs * (maxQ + 1) ≤ L_in * maxQ + L_in := by
    have : numSegs * (maxQ + 1) = numSegs * maxQ + numSegs := by ring
    omega
  obtain ⟨a4, ha4, ba4, ha4_ok, ha4_o, ha4_m, ha4_i, ha4_ou⟩ :=
    progDR_valJobSegs_fin_execIn ba3 (by omega) rfl ha3_ok01
      (by rw [ha3_pres rV_P (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hP])
      rfl rfl
      (by rw [ha3_pres rV_MaxQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMQ])
      (by rw [ha3_pres rV_MaxWt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hMW])
      (by omega) (by omega)
  have hif := execIn_ifNz_true (cond := rDR_Ok) (els := .skip) (by omega)
    (ha1.seq (ha2.seq (ha3_ex.seq ha4)))
  have hsteps : 1 + (1 + (numSegs * (45 + 4) + 3 + 16)) + 1 ≤ 50 * L_in + 30 := by omega
  refine ⟨a4, hif.mono hsteps le_rfl le_rfl, ba4, by rw [ha4_ok]; split_ifs <;> omega, ?_, ?_,
    by rw [ha4_o rDR_Cur (by decide) (by decide) (by decide)]; exact ha3_curLe,
    fun r h1 hC hT1 hT3 hT4 hMd hCo hSI hSC hK hU hV hL => by
      rw [ha4_o r h1 hT1 hT4, ha3_pres r h1 hC hT1 hT3 hT4 hMd hCo hSI hSC hK hU hV hL],
    ha4_m.trans ha3_m, ha4_i.trans ha3_i, ha4_ou.trans ha3_ou⟩
  · constructor
    · intro h4_1
      have hcond : a3.regs rDR_Ok = 1 ∧ p + 4 * a3.regs rV_Md ≤ maxQ ∧
          103 * a3.regs rV_Md + a3.regs rV_Conn ≤ maxWt := by
        rw [ha4_ok] at h4_1; by_contra hc; simp [hc] at h4_1
      obtain ⟨segs, hdec, hval, _⟩ := ha3_okIff.mp hcond.1
      obtain ⟨_, hwt⟩ := ha3_okVal hcond.1
      obtain ⟨hmd_eq, hconn_eq⟩ := hwt segs hdec
      refine ⟨segs, hdec, hval, ?_, ?_⟩
      · unfold segsNumQubits; rw [← hmd_eq]; exact hcond.2.1
      · rw [bondsAbsWeight_segsCompBonds_eq hval]; change 103 * segsTotalDiamonds segs + segsConnWt segs ≤ maxWt
        rw [← hmd_eq, ← hconn_eq]; exact hcond.2.2
    · rintro ⟨segs, hdec, hval, hq, hw⟩
      have h3_1 : a3.regs rDR_Ok = 1 := ha3_okIff.mpr ⟨segs, hdec, hval, seg_len_le_maxQ_of_numQubits_le hq⟩
      obtain ⟨_, hwt⟩ := ha3_okVal h3_1
      obtain ⟨hmd_eq, hconn_eq⟩ := hwt segs hdec
      rw [bondsAbsWeight_segsCompBonds_eq hval] at hw
      change 103 * segsTotalDiamonds segs + segsConnWt segs ≤ maxWt at hw
      unfold segsNumQubits at hq
      rw [ha4_ok]; simp [h3_1, hmd_eq, hconn_eq, hq, hw]
  · intro h4_1
    have h3_1 : a3.regs rDR_Ok = 1 := by
      rw [ha4_ok] at h4_1; by_contra hc; simp [hc] at h4_1
    rw [ha4_o rDR_Cur (by decide) (by decide) (by decide)]
    exact (ha3_okVal h3_1).1

/-! ### Subprogram 5.4 & 5.5: Single-job validator & full linear-pass job-list validator -/

def progDR_valOneJob (k_cut : ℕ) : RAMProg 80 :=
  .ifNz rDR_Ok (seqList [progDR_valJobHdr k_cut, progDR_valJobSegs]) .skip

def progDR_validateAllJobs_init : RAMProg 80 :=
  seqList [
    progDR_loadPar pJobsLen rV_End,
    .setConst rDR_Cur 11,
    .add rV_End rDR_Cur rV_End,
    progDR_loadPar pBJobs rV_BJobs,
    progDR_loadPar pMaxQ rV_MaxQ,
    progDR_loadPar pMaxWt rV_MaxWt,
    progDR_loadPar pNumJobs rV_JLim,
    progDR_loadPar pJobsLen rDR_T1,
    progDR_andLe rV_JLim rDR_T1,
    .ifNz rDR_Ok (seqList [
      .setConst rDR_T2 4, .mul rDR_T2 rV_JLim rDR_T2,
      progDR_andLe rDR_T2 rDR_T1
    ]) .skip
  ]

/-- Stage 2B Step 3: Validate the entire encoded job list in `mem[11 .. 11 + jobsLen - 1]`.
    Leaves memory untouched and sets `rDR_Ok = 1` iff `decodeJobsExact` succeeds and every job
    satisfies `isValidJobBool L h k_cut bJobs = true`. -/
def progDR_validateAllJobs (k_cut : ℕ) : RAMProg 80 :=
  seqList [
    progDR_validateAllJobs_init,
    .ifNz rDR_Ok (seqList [
      forLoop rV_JIdx rV_JLim rV_JCond (progDR_valOneJob k_cut),
      progDR_andEq rDR_Cur rV_End
    ]) .skip
  ]

private theorem progDR_valOneJob_execIn (k_cut : ℕ)
    {L_in jobsLen numPts bJobs L h pos B M : ℕ}
    {xs : List ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B)
    (hlen_eq : xs.length = 11 + jobsLen + 2 * numPts) (hlen_L : xs.length ≤ L_in)
    (hMemIn : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j])
    (hOk01 : s.regs rDR_Ok ≤ 1)
    (hCur : s.regs rDR_Ok = 1 → s.regs rDR_Cur = 11 + pos)
    (hCurLe : s.regs rDR_Cur ≤ 11 + jobsLen) (hpos_le : pos ≤ jobsLen)
    (hEnd : s.regs rV_End = 11 + jobsLen)
    (hBJ : s.regs rV_BJobs = bJobs)
    (hMQ : s.regs rV_MaxQ = dwMaxQubits L h k_cut)
    (hMW : s.regs rV_MaxWt = dwMaxBondsWt L h k_cut)
    (hB_val : 110 * L_in * dwMaxQubits L h k_cut + 10 * L_in + max 2 (k_cut + 1) + 64 < 2 ^ B) :
    let arr := (xs.drop 11).take jobsLen
    ∃ s' : RAMState 80,
      (progDR_valOneJob k_cut).ExecIn s s' (50 * L_in + 95) B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Ok ≤ 1 ∧
      (s'.regs rDR_Ok = 1 ↔
        s.regs rDR_Ok = 1 ∧
        ∃ job pos', decodeJobsAux arr 1 pos = some ([job], pos') ∧ ValidJob L h k_cut bJobs job) ∧
      (s'.regs rDR_Ok = 1 → ∀ job pos', decodeJobsAux arr 1 pos = some ([job], pos') →
        s'.regs rDR_Cur = 11 + pos') ∧
      s'.regs rDR_Cur ≤ 11 + jobsLen ∧
      (∀ r : Fin 80, r = rDR_Par ∨ r = rV_End ∨ r = rV_BJobs ∨ r = rV_MaxQ ∨ r = rV_MaxWt ∨
        r = rV_JIdx ∨ r = rV_JLim ∨ r = rV_JCond → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  intro arr
  set maxQ := dwMaxQubits L h k_cut
  set maxWt := dwMaxBondsWt L h k_cut
  have harr_len : arr.length = jobsLen := by dsimp only [arr]; simp; omega
  by_cases hok1 : s.regs rDR_Ok = 1
  · have hCur_eq : s.regs rDR_Cur = 11 + pos := hCur hok1
    obtain ⟨h1, hh1, bh1, h1_ok, h1_cur, h1_vals, h1_o, h1_m, h1_i, h1_ou⟩ :=
      progDR_valJobHdr_load_execIn hs_bd (by omega) hok1 hCur_eq hEnd (by omega)
    obtain ⟨h2, hh2, bh2, h2_ok, h2_o, h2_m, h2_i, h2_ou⟩ :=
      progDR_valJobHdr_chk1_execIn k_cut bh1 (by omega) (by omega) rfl
        (by rw [h1_ok]; split_ifs <;> omega) rfl rfl
        (by rw [h1_o rV_BJobs (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hBJ])
    have h2_cur : h2.regs rDR_Cur = h1.regs rDR_Cur := h2_o rDR_Cur (by decide) (by decide) (by decide)
    have h2_cur_le : h2.regs rDR_Cur ≤ 11 + jobsLen := by
      rw [h2_cur, h1_cur]; split_ifs <;> omega
    have h2_end : h2.regs rV_End = 11 + jobsLen := by
      rw [h2_o rV_End (by decide) (by decide) (by decide),
          h1_o rV_End (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hEnd]
    obtain ⟨h3, hh3, bh3, h3_ok, h3_o, h3_m, h3_i, h3_ou⟩ :=
      progDR_valJobHdr_chk2_execIn k_cut bh2 (by omega) rfl
        (by rw [h2_ok]; split_ifs <;> omega) rfl h2_end rfl rfl (by omega) (by omega)
    have h3_cur : h3.regs rDR_Cur = h1.regs rDR_Cur := by
      rw [h3_o rDR_Cur (by decide) (by decide) (by decide), h2_cur]
    have h3_pres : ∀ r : Fin 80, r = rDR_Par ∨ r = rV_End ∨ r = rV_BJobs ∨ r = rV_MaxQ ∨ r = rV_MaxWt ∨
        r = rV_JIdx ∨ r = rV_JLim ∨ r = rV_JCond → h3.regs r = s.regs r := fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [h3_o _ (by decide) (by decide) (by decide), h2_o _ (by decide) (by decide) (by decide),
            h1_o _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have h3_m_s : h3.mem = s.mem := h3_m.trans (h2_m.trans h1_m)
    have h3_ok_iff : h3.regs rDR_Ok = 1 ↔
        pos + 4 ≤ jobsLen ∧
        let tag := arr.getD pos 0
        let aux := arr.getD (pos + 1) 0
        let p := arr.getD (pos + 2) 0
        let nS := arr.getD (pos + 3) 0
        tag ≤ 5 ∧ aux ≤ bJobs ∧ (tag = 4 ∨ tag = 5 → aux ≤ k_cut) ∧
        1 ≤ p ∧ p ≤ max 2 (k_cut + 1) ∧ pos + 4 + 4 * nS ≤ jobsLen := by
      have h2_p : h2.regs rV_P = h1.regs rV_P := h2_o rV_P (by decide) (by decide) (by decide)
      have h2_ns : h2.regs rV_NSegs = h1.regs rV_NSegs := h2_o rV_NSegs (by decide) (by decide) (by decide)
      rw [h3_ok, h2_ok, h1_ok, h2_cur, h1_cur, h2_p, h2_ns]
      by_cases hle : pos + 4 ≤ jobsLen
      · have hle' : 11 + pos + 4 ≤ 11 + jobsLen := by omega
        obtain ⟨hvT, hvA, hvP, hvN⟩ := h1_vals hle'
        have hT : h1.regs rV_Tag = arr.getD pos 0 := by rw [hvT]; exact arr_getD_eq_memRead hlen_eq hMemIn (by omega)
        have hA : h1.regs rV_Aux = arr.getD (pos + 1) 0 := by
          rw [hvA, show 11 + pos + 1 = 11 + (pos + 1) by omega]; exact arr_getD_eq_memRead hlen_eq hMemIn (by omega)
        have hP' : h1.regs rV_P = arr.getD (pos + 2) 0 := by
          rw [hvP, show 11 + pos + 2 = 11 + (pos + 2) by omega]; exact arr_getD_eq_memRead hlen_eq hMemIn (by omega)
        have hN : h1.regs rV_NSegs = arr.getD (pos + 3) 0 := by
          rw [hvN, show 11 + pos + 3 = 11 + (pos + 3) by omega]; exact arr_getD_eq_memRead hlen_eq hMemIn (by omega)
        have hite1 : ∀ (P : Prop) [Decidable P], ((if P then (1 : ℕ) else 0) = 1) ↔ P := fun P _ => by
          by_cases hP : P <;> simp [hP]
        simp only [hle', ↓reduceIte, hT, hA, hP', hN, hle, true_and, hite1]
        constructor
        · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩; exact ⟨h1, h2, h3, h4, h5, by omega⟩
        · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨⟨h1, h2, h3⟩, h4, h5, by omega⟩
      · have hle' : ¬ (11 + pos + 4 ≤ 11 + jobsLen) := by omega
        simp [hle', hle]
    have hsegs : ∃ h4 : RAMState 80,
        progDR_valJobSegs.ExecIn h3 h4 (50 * L_in + 30) B M ∧
        h4.Bounded B M ∧ h4.regs rDR_Ok ≤ 1 ∧
        (h4.regs rDR_Ok = 1 ↔
          ∃ job pos', decodeJobsAux arr 1 pos = some ([job], pos') ∧ ValidJob L h k_cut bJobs job) ∧
        (h4.regs rDR_Ok = 1 → ∀ job pos', decodeJobsAux arr 1 pos = some ([job], pos') →
          h4.regs rDR_Cur = 11 + pos') ∧
        h4.regs rDR_Cur ≤ 11 + jobsLen ∧
        (∀ r : Fin 80, r = rDR_Par ∨ r = rV_End ∨ r = rV_BJobs ∨ r = rV_MaxQ ∨ r = rV_MaxWt ∨
          r = rV_JIdx ∨ r = rV_JLim ∨ r = rV_JCond → h4.regs r = h3.regs r) ∧
        h4.mem = h3.mem ∧ h4.inp = h3.inp ∧ h4.out = h3.out := by
      by_cases h3ok : h3.regs rDR_Ok = 1
      · obtain ⟨hle, htag, haux, hauxk, hp1, hp2, hspan⟩ := h3_ok_iff.mp h3ok
        have hle' : 11 + pos + 4 ≤ 11 + jobsLen := by omega
        obtain ⟨hvT, hvA, hvP, hvN⟩ := h1_vals hle'
        set tag := arr.getD pos 0
        set aux := arr.getD (pos + 1) 0
        set p := arr.getD (pos + 2) 0
        set nS := arr.getD (pos + 3) 0
        have h3_P : h3.regs rV_P = p := by
          rw [h3_o rV_P (by decide) (by decide) (by decide), h2_o rV_P (by decide) (by decide) (by decide), hvP,
              show 11 + pos + 2 = 11 + (pos + 2) by omega]
          exact arr_getD_eq_memRead hlen_eq hMemIn (by omega)
        have h3_NS : h3.regs rV_NSegs = nS := by
          rw [h3_o rV_NSegs (by decide) (by decide) (by decide), h2_o rV_NSegs (by decide) (by decide) (by decide), hvN,
              show 11 + pos + 3 = 11 + (pos + 3) by omega]
          exact arr_getD_eq_memRead hlen_eq hMemIn (by omega)
        have h3_cur_eq : h3.regs rDR_Cur = 11 + (pos + 4) := by rw [h3_cur, h1_cur]; simp only [hle', ↓reduceIte]; omega
        obtain ⟨h4, hh4, bh4, h4_ok01, h4_okIff, h4_cur_ok, h4_curLe, h4_o, h4_m, h4_i, h4_ou⟩ :=
          progDR_valJobSegs_execIn bh3 hB hlen_eq hlen_L
            (fun j hj => by rw [h3_m_s]; exact hMemIn j hj) h3ok h3_cur_eq h3_P h3_NS
            (by rw [h3_pres rV_MaxQ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hMQ])
            (by rw [h3_pres rV_MaxWt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hMW])
            hspan (by omega)
        have hle_arr : pos + 4 ≤ arr.length := by rw [harr_len]; exact hle
        refine ⟨h4, hh4, bh4, h4_ok01, ?_, ?_, h4_curLe,
          fun r hr => by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact h4_o _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h4_m, h4_i, h4_ou⟩
        · constructor
          · intro h4_1
            obtain ⟨segs, hdecS, hvalS, hqS, hwS⟩ := h4_okIff.mp h4_1
            refine ⟨{ tag, aux, p, segs }, pos + 4 + 4 * nS, ?_,
              ⟨htag, haux, hauxk, hp1, hp2, hvalS, hqS, hwS⟩⟩
            exact (decodeJobsAux_one_iff arr pos { tag, aux, p, segs } (pos + 4 + 4 * nS)).mpr
              ⟨hle_arr, rfl, hdecS, rfl⟩
          · rintro ⟨job, pos', hdecJ, hvJ⟩
            obtain ⟨_, hjob, hds, hp1⟩ := (decodeJobsAux_one_iff arr pos job pos').mp hdecJ
            rw [hp1] at hds
            have hp_eq : job.p = p := by rw [hjob]
            have hv_val : ValidSegs p job.segs := hp_eq ▸ hvJ.2.2.2.2.2.1
            have hv_q : segsNumQubits p job.segs ≤ maxQ := hp_eq ▸ hvJ.2.2.2.2.2.2.1
            have hv_w : bondsAbsWeight (segsCompBonds p job.segs) ≤ maxWt := hp_eq ▸ hvJ.2.2.2.2.2.2.2
            exact h4_okIff.mpr ⟨job.segs, hds, hv_val, hv_q, hv_w⟩
        · intro h4_1 job pos' hdecJ
          obtain ⟨_, _, _, hp1⟩ := (decodeJobsAux_one_iff arr pos job pos').mp hdecJ
          have hcur4 := h4_cur_ok h4_1
          rw [hcur4, hp1]; exact Nat.add_assoc 11 (pos + 4) (4 * nS)
      · have h3ok0 : h3.regs rDR_Ok = 0 := by rw [h3_ok] at h3ok ⊢; split_ifs at h3ok ⊢ <;> omega
        have hif := execIn_ifNz_false (cond := rDR_Ok)
          (thn := seqList [.setConst rV_Md 0, .setConst rV_Conn 0,
            forLoop rV_SegIdx rV_NSegs rV_SegCond progDR_valOneSeg, progDR_valJobSegs_fin])
          h3ok0 (execIn_skip bh3)
        refine ⟨h3, hif.mono (by omega) le_rfl le_rfl, bh3, by omega, ?_, fun h => by omega,
          by rw [h3_cur, h1_cur]; split_ifs <;> omega, fun _ _ => rfl, rfl, rfl, rfl⟩
        constructor
        · intro h; omega
        · rintro ⟨job, pos', hdecJ, hvJ⟩
          obtain ⟨hle_arr, hjob, hds, hp1⟩ := (decodeJobsAux_one_iff arr pos job pos').mp hdecJ
          obtain ⟨_, hle1, _⟩ := decodeSegsAux_pos_eq hle_arr hds
          have htg : job.tag = arr.getD pos 0 := by rw [hjob]
          have hax : job.aux = arr.getD (pos + 1) 0 := by rw [hjob]
          have hpp : job.p = arr.getD (pos + 2) 0 := by rw [hjob]
          have h3_1 : h3.regs rDR_Ok = 1 := h3_ok_iff.mpr
            ⟨by rw [harr_len] at hle_arr; exact hle_arr,
             htg ▸ hvJ.1, hax ▸ hvJ.2.1, fun h45 => hax ▸ hvJ.2.2.1 (by rwa [htg]),
             hpp ▸ hvJ.2.2.2.1, hpp ▸ hvJ.2.2.2.2.1, by rw [harr_len] at hle1; omega⟩
          omega
    obtain ⟨h4, hh4, bh4, h4_ok01, h4_okIff, h4_cur_ok, h4_curLe, h4_pres, h4_m, h4_i, h4_ou⟩ := hsegs
    have hhdr_ex : (progDR_valJobHdr k_cut).ExecIn s h3 60 B M :=
      (hh1.seq (hh2.seq hh3)).mono (by decide) le_rfl le_rfl
    have hif := execIn_ifNz_true (cond := rDR_Ok) (els := .skip) (by omega) (hhdr_ex.seq hh4)
    exact ⟨h4, hif.mono (by omega) le_rfl le_rfl, bh4, h4_ok01,
      by simp [hok1, h4_okIff], h4_cur_ok, h4_curLe,
      fun r hr => by rw [h4_pres r hr, h3_pres r hr],
      h4_m.trans h3_m_s, h4_i.trans (h3_i.trans (h2_i.trans h1_i)),
      h4_ou.trans (h3_ou.trans (h2_ou.trans h1_ou))⟩
  · have hok0 : s.regs rDR_Ok = 0 := by omega
    have hif := execIn_ifNz_false (cond := rDR_Ok)
      (thn := seqList [progDR_valJobHdr k_cut, progDR_valJobSegs]) hok0 (execIn_skip hs_bd)
    exact ⟨s, hif.mono (by omega) le_rfl le_rfl, hs_bd, by omega,
      by simp [hok0], fun h => by omega, hCurLe, fun _ _ => rfl, rfl, rfl, rfl⟩

private theorem progDR_validateAllJobs_init_execIn (k_cut c_B c_B0 c_den c_den0 g_inv : ℕ)
    {L_in bp bJobs len bIn nS q t h aZ bZ N numPts numJobs jobsLen B M : ℕ}
    {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B)
    (hPar : s.regs rDR_Par = bp) (hOk : s.regs rDR_Ok = 1)
    (hHdr : DRHeaderAt s.mem bp bJobs len bIn nS q t h aZ bZ N numPts numJobs jobsLen)
    (hSched : DRSchedAt k_cut c_B c_B0 c_den c_den0 g_inv s.mem bp t h aZ bZ N numPts)
    (hjl_L : jobsLen ≤ L_in)
    (hB_val : bp + 48 + 4 * L_in + 64 < 2 ^ B) :
    let L := 8 * t + 2
    ∃ s' : RAMState 80,
      progDR_validateAllJobs_init.ExecIn s s' 35 B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Par = bp ∧
      s'.regs rDR_Cur = 11 ∧
      s'.regs rV_End = 11 + jobsLen ∧
      s'.regs rV_BJobs = bJobs ∧
      s'.regs rV_MaxQ = dwMaxQubits L h k_cut ∧
      s'.regs rV_MaxWt = dwMaxBondsWt L h k_cut ∧
      s'.regs rV_JLim = numJobs ∧
      s'.regs rDR_Ok = (if 4 * numJobs ≤ jobsLen then 1 else 0) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  intro L
  have hpowB : 64 < 2 ^ B := by have : 2 ^ 16 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega
  have h4B : (bitsOfNat 4).length ≤ B := bitsLen_of_lt (by omega)
  have h11B : (bitsOfNat 11).length ≤ B := bitsLen_of_lt (by omega)
  have hbpB : ∀ off ≤ 48, bp + off < 2 ^ B := fun off hoff => by omega
  obtain ⟨u1, hu1, bu1, h1E, h1o, h1m, h1i, h1ou⟩ :=
    progDR_loadPar_execIn pJobsLen rV_End (by decide) hs_bd hPar (hbpB pJobsLen (by decide))
  rw [hHdr.2.2.2.2.2.2.2.2.2.2.2.2] at h1E
  let u2 := u1.setReg rDR_Cur 11
  have hu2 : (RAMProg.setConst rDR_Cur 11).ExecIn u1 u2 1 B M := execIn_setConst bu1 h11B
  have bu2 : u2.Bounded B M := bu1.setReg h11B
  let u3 := u2.setReg rV_End (11 + jobsLen)
  have hu3 : (RAMProg.add rV_End rDR_Cur rV_End).ExecIn u2 u3 1 B M := by
    have h1 : u2.regs rV_End = jobsLen := by simp [u2, RAMState.setReg, Fin.ext_iff, h1E]
    have h2 : u2.regs rDR_Cur = 11 := by simp [u2, RAMState.setReg]
    have hsum : jobsLen + 11 = 11 + jobsLen := by omega
    simpa [u3, h1, h2, hsum] using execIn_add (a := rV_End) (b := rDR_Cur) (dst := rV_End) bu2
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
  have bu3 : u3.Bounded B M := bu2.setReg (bitsLen_of_lt (by omega))
  have h3par : u3.regs rDR_Par = bp := by
    simp [u3, u2, RAMState.setReg, Fin.ext_iff, h1o rDR_Par (by decide) (by decide), hPar]
  obtain ⟨u4, hu4, bu4, h4BJ, h4o, h4m, h4i, h4ou⟩ :=
    progDR_loadPar_execIn pBJobs rV_BJobs (by decide) bu3 h3par (hbpB pBJobs (by decide))
  have h4par : u4.regs rDR_Par = bp := by rw [h4o rDR_Par (by decide) (by decide), h3par]
  obtain ⟨u5, hu5, bu5, h5Q, h5o, h5m, h5i, h5ou⟩ :=
    progDR_loadPar_execIn pMaxQ rV_MaxQ (by decide) bu4 h4par (hbpB pMaxQ (by decide))
  have h5par : u5.regs rDR_Par = bp := by rw [h5o rDR_Par (by decide) (by decide), h4par]
  obtain ⟨u6, hu6, bu6, h6W, h6o, h6m, h6i, h6ou⟩ :=
    progDR_loadPar_execIn pMaxWt rV_MaxWt (by decide) bu5 h5par (hbpB pMaxWt (by decide))
  have h6par : u6.regs rDR_Par = bp := by rw [h6o rDR_Par (by decide) (by decide), h5par]
  obtain ⟨u7, hu7, bu7, h7N, h7o, h7m, h7i, h7ou⟩ :=
    progDR_loadPar_execIn pNumJobs rV_JLim (by decide) bu6 h6par (hbpB pNumJobs (by decide))
  have h7par : u7.regs rDR_Par = bp := by rw [h7o rDR_Par (by decide) (by decide), h6par]
  obtain ⟨u8, hu8, bu8, h8L, h8o, h8m, h8i, h8ou⟩ :=
    progDR_loadPar_execIn pJobsLen rDR_T1 (by decide) bu7 h7par (hbpB pJobsLen (by decide))
  have h8m_s : u8.mem = s.mem := h8m.trans (h7m.trans (h6m.trans (h5m.trans (h4m.trans h1m))))
  have h4m_s : u4.mem = s.mem := h4m.trans h1m
  have h5m_s : u5.mem = s.mem := h5m.trans h4m_s
  have h6m_s : u6.mem = s.mem := h6m.trans h5m_s
  have h7m_s : u7.mem = s.mem := h7m.trans h6m_s
  have h8par : u8.regs rDR_Par = bp := by rw [h8o rDR_Par (by decide) (by decide), h7par]
  have h8cur : u8.regs rDR_Cur = 11 := by
    rw [h8o rDR_Cur (by decide) (by decide), h7o rDR_Cur (by decide) (by decide),
        h6o rDR_Cur (by decide) (by decide), h5o rDR_Cur (by decide) (by decide),
        h4o rDR_Cur (by decide) (by decide)]; simp [u3, u2, RAMState.setReg, Fin.ext_iff]
  have h8end : u8.regs rV_End = 11 + jobsLen := by
    rw [h8o rV_End (by decide) (by decide), h7o rV_End (by decide) (by decide),
        h6o rV_End (by decide) (by decide), h5o rV_End (by decide) (by decide),
        h4o rV_End (by decide) (by decide)]; simp [u3, RAMState.setReg]
  have h8bj : u8.regs rV_BJobs = bJobs := by
    rw [h8o rV_BJobs (by decide) (by decide), h7o rV_BJobs (by decide) (by decide),
        h6o rV_BJobs (by decide) (by decide), h5o rV_BJobs (by decide) (by decide), h4BJ]
    change memRead u1.mem (bp + pBJobs) = bJobs; rw [h1m]; exact hHdr.1
  have h8mq : u8.regs rV_MaxQ = dwMaxQubits L h k_cut := by
    rw [h8o rV_MaxQ (by decide) (by decide), h7o rV_MaxQ (by decide) (by decide),
        h6o rV_MaxQ (by decide) (by decide), h5Q, h4m_s]; exact hSched.2.2.1
  have h8mw : u8.regs rV_MaxWt = dwMaxBondsWt L h k_cut := by
    rw [h8o rV_MaxWt (by decide) (by decide), h7o rV_MaxWt (by decide) (by decide), h6W, h5m_s]; exact hSched.2.2.2.1
  have h8jl : u8.regs rV_JLim = numJobs := by
    rw [h8o rV_JLim (by decide) (by decide), h7N, h6m_s]; exact hHdr.2.2.2.2.2.2.2.2.2.2.2.1
  have h8t1 : u8.regs rDR_T1 = jobsLen := by rw [h8L, h7m_s]; exact hHdr.2.2.2.2.2.2.2.2.2.2.2.2
  have h8ok : u8.regs rDR_Ok = 1 := by
    rw [h8o rDR_Ok (by decide) (by decide), h7o rDR_Ok (by decide) (by decide),
        h6o rDR_Ok (by decide) (by decide), h5o rDR_Ok (by decide) (by decide),
        h4o rDR_Ok (by decide) (by decide)]
    simp [u3, u2, RAMState.setReg, Fin.ext_iff, h1o rDR_Ok (by decide) (by decide), hOk]
  obtain ⟨u9, hu9, bu9, h9ok, h9o, h9m, h9i, h9ou⟩ := progDR_andLe_execIn rV_JLim rDR_T1 bu8 (by omega)
  rw [h8jl, h8t1, h8ok] at h9ok
  have hbr : ∃ u10 : RAMState 80,
      (RAMProg.ifNz rDR_Ok (seqList [.setConst rDR_T2 4, .mul rDR_T2 rV_JLim rDR_T2,
        progDR_andLe rDR_T2 rDR_T1]) .skip).ExecIn u9 u10 6 B M ∧
      u10.Bounded B M ∧
      u10.regs rDR_Ok = (if 4 * numJobs ≤ jobsLen then 1 else 0) ∧
      (∀ r : Fin 80, r ≠ rDR_Ok → r ≠ rDR_T2 → r ≠ rDR_T4 → u10.regs r = u9.regs r) ∧
      u10.mem = u9.mem ∧ u10.inp = u9.inp ∧ u10.out = u9.out := by
    by_cases hle : numJobs ≤ jobsLen
    · let d1 := u9.setReg rDR_T2 4
      have hd1 : (RAMProg.setConst rDR_T2 4).ExecIn u9 d1 1 B M := execIn_setConst bu9 h4B
      have bd1 : d1.Bounded B M := bu9.setReg h4B
      let d2 := d1.setReg rDR_T2 (4 * numJobs)
      have hd2 : (RAMProg.mul rDR_T2 rV_JLim rDR_T2).ExecIn d1 d2 1 B M := by
        have h1 : d1.regs rDR_T2 = 4 := by simp [d1, RAMState.setReg]
        have h2 : d1.regs rV_JLim = numJobs := by simp [d1, RAMState.setReg, Fin.ext_iff, h9o rV_JLim (by decide) (by decide), h8jl]
        simpa [d2, h1, h2] using execIn_mul (a := rDR_T2) (b := rV_JLim) (dst := rDR_T2) bd1
          (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
      have bd2 : d2.Bounded B M := bd1.setReg (bitsLen_of_lt (by omega))
      obtain ⟨d3, hd3, bd3, hd3_ok, hd3_o, hd3_m, hd3_i, hd3_ou⟩ := progDR_andLe_execIn rDR_T2 rDR_T1 bd2 (by omega)
      have hif := execIn_ifNz_true (cond := rDR_Ok) (els := .skip)
        (by rw [h9ok]; simp [hle]) (hd1.seq (hd2.seq hd3))
      refine ⟨d3, hif.mono (by decide) le_rfl le_rfl, bd3, ?_,
        fun r h1 h2 h4 => by rw [hd3_o r h1 h4]; simp [d2, d1, RAMState.setReg, Function.update_of_ne h2],
        hd3_m, hd3_i, hd3_ou⟩
      rw [hd3_ok]
      have h1 : d2.regs rDR_T2 = 4 * numJobs := by simp [d2, RAMState.setReg]
      have h2 : d2.regs rDR_T1 = jobsLen := by simp [d2, d1, RAMState.setReg, Fin.ext_iff, h9o rDR_T1 (by decide) (by decide), h8t1]
      have h3 : d2.regs rDR_Ok = 1 := by simp [d2, d1, RAMState.setReg, Fin.ext_iff, h9ok, hle]
      rw [h1, h2, h3]
    · have hif := execIn_ifNz_false (cond := rDR_Ok)
        (thn := seqList [.setConst rDR_T2 4, .mul rDR_T2 rV_JLim rDR_T2, progDR_andLe rDR_T2 rDR_T1])
        (by rw [h9ok]; simp [hle]) (execIn_skip bu9)
      have hnot4 : ¬ (4 * numJobs ≤ jobsLen) := by omega
      exact ⟨u9, hif.mono (by decide) le_rfl le_rfl, bu9, by rw [h9ok]; simp [hle, hnot4],
        fun _ _ _ _ => rfl, rfl, rfl, rfl⟩
  obtain ⟨u10, hu10, bu10, h10ok, h10o, h10m, h10i, h10ou⟩ := hbr
  have hch := hu1.seq (hu2.seq (hu3.seq (hu4.seq (hu5.seq (hu6.seq (hu7.seq (hu8.seq (hu9.seq hu10))))))))
  exact ⟨u10, hch.mono (by decide) le_rfl le_rfl, bu10,
    by rw [h10o rDR_Par (by decide) (by decide) (by decide), h9o rDR_Par (by decide) (by decide), h8par],
    by rw [h10o rDR_Cur (by decide) (by decide) (by decide), h9o rDR_Cur (by decide) (by decide), h8cur],
    by rw [h10o rV_End (by decide) (by decide) (by decide), h9o rV_End (by decide) (by decide), h8end],
    by rw [h10o rV_BJobs (by decide) (by decide) (by decide), h9o rV_BJobs (by decide) (by decide), h8bj],
    by rw [h10o rV_MaxQ (by decide) (by decide) (by decide), h9o rV_MaxQ (by decide) (by decide), h8mq],
    by rw [h10o rV_MaxWt (by decide) (by decide) (by decide), h9o rV_MaxWt (by decide) (by decide), h8mw],
    by rw [h10o rV_JLim (by decide) (by decide) (by decide), h9o rV_JLim (by decide) (by decide), h8jl],
    h10ok,
    h10m.trans (h9m.trans h8m_s),
    h10i.trans (h9i.trans (h8i.trans (h7i.trans (h6i.trans (h5i.trans (h4i.trans h1i)))))),
    h10ou.trans (h9ou.trans (h8ou.trans (h7ou.trans (h6ou.trans (h5ou.trans (h4ou.trans h1ou))))))⟩

/-- Stage 2B Step 3 execution spec: validates the full job array in `O(L_in^2)` steps without modifying memory. -/
theorem progDR_validateAllJobs_execIn (k_cut c_B c_B0 c_den c_den0 g_inv : ℕ)
    {L_in bJobs bIn nS q t h aZ bZ N numPts numJobs jobsLen B M : ℕ}
    {xs : List ℕ} {s : RAMState 80}
    (hs_bd : s.Bounded B M) (hB : 16 ≤ B)
    (hlen_eq : xs.length = 11 + jobsLen + 2 * numPts) (hlen_L : xs.length ≤ L_in)
    (hMemIn : ∀ j (hj : j < xs.length), memRead s.mem j = xs[j])
    (hPar : s.regs rDR_Par = xs.length) (hOk : s.regs rDR_Ok = 1)
    (hHdr : DRHeaderAt s.mem xs.length bJobs xs.length bIn nS q t h aZ bZ N numPts numJobs jobsLen)
    (hSched : DRSchedAt k_cut c_B c_B0 c_den c_den0 g_inv s.mem xs.length t h aZ bZ N numPts)
    (hB_val :
      let L := 8 * t + 2
      xs.length + 48 + 110 * L_in * dwMaxQubits L h k_cut + 10 * L_in + max 2 (k_cut + 1) + 64 < 2 ^ B) :
    let L := 8 * t + 2
    ∃ s' : RAMState 80,
      (progDR_validateAllJobs k_cut).ExecIn s s' (50 * L_in * L_in + 100 * L_in + 50) B M ∧
      s'.Bounded B M ∧
      s'.regs rDR_Par = xs.length ∧
      s'.regs rDR_Ok ≤ 1 ∧
      (s'.regs rDR_Ok = 1 ↔
        ∃ jobs, decodeJobsExact ((xs.drop 11).take jobsLen) numJobs = some jobs ∧
          jobs.all (isValidJobBool L h k_cut bJobs) = true) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  intro L
  change xs.length + 48 + 110 * L_in * dwMaxQubits L h k_cut + 10 * L_in + max 2 (k_cut + 1) + 64 < 2 ^ B at hB_val
  set arr := (xs.drop 11).take jobsLen
  have harr_len : arr.length = jobsLen := by dsimp only [arr]; simp; omega
  have hpowB : 64 < 2 ^ B := by have : 2 ^ 16 ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB; omega
  have h0B : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
  have h1B : (bitsOfNat 1).length ≤ B := bitsLen_of_lt (by omega)
  obtain ⟨u1, hu1, bu1, h1par, h1cur, h1end, h1bj, h1mq, h1mw, h1jl, h1ok, h1m, h1i, h1ou⟩ :=
    progDR_validateAllJobs_init_execIn (L_in := L_in) k_cut c_B c_B0 c_den c_den0 g_inv hs_bd hB hPar hOk hHdr hSched
      (by omega) (by omega)
  change u1.regs rV_MaxQ = dwMaxQubits L h k_cut at h1mq
  change u1.regs rV_MaxWt = dwMaxBondsWt L h k_cut at h1mw
  by_cases h4n : 4 * numJobs ≤ jobsLen
  · have hnj_L : numJobs ≤ L_in := by omega
    have h1ok1 : u1.regs rDR_Ok = 1 := by rw [h1ok]; simp [h4n]
    let InvJob : ℕ → RAMState 80 → Prop := fun j u =>
      u.Bounded B M ∧
      u.regs rV_JIdx = j ∧ u.regs rV_JLim = numJobs ∧
      u.regs rV_JCond = (if j < numJobs then 1 else 0) ∧
      u.regs rDR_Par = xs.length ∧ u.regs rV_End = 11 + jobsLen ∧
      u.regs rV_BJobs = bJobs ∧ u.regs rV_MaxQ = dwMaxQubits L h k_cut ∧
      u.regs rV_MaxWt = dwMaxBondsWt L h k_cut ∧
      u.regs rDR_Ok ≤ 1 ∧
      (u.regs rDR_Ok = 1 ↔
        ∃ jobs pos, decodeJobsAux arr j 0 = some (jobs, pos) ∧
          ∀ job ∈ jobs, ValidJob L h k_cut bJobs job) ∧
      (u.regs rDR_Ok = 1 → ∀ jobs pos, decodeJobsAux arr j 0 = some (jobs, pos) →
        u.regs rDR_Cur = 11 + pos) ∧
      u.regs rDR_Cur ≤ 11 + jobsLen ∧
      u.mem = s.mem ∧ u.inp = u1.inp ∧ u.out = u1.out
    have hloop := forLoop_execIn rV_JIdx rV_JLim rV_JCond (by decide) (by decide) (by decide)
      (progDR_valOneJob k_cut) numJobs (50 * L_in + 95) B M (by omega)
      (bitsLen_of_lt (by omega)) InvJob
      (fun j hj u hu => by
        obtain ⟨ubd, uI, uL, uC, uPar, uEnd, uBJ, uMQ, uMW, uOk01, uOkIff, uOkCur, uCurLe, uM, uIn, uOu⟩ := hu
        refine ⟨ubd, uI, uL, by simp [uC, hj], ?_⟩
        have hj1B : (bitsOfNat (j + 1)).length ≤ B := bitsLen_of_lt (by omega)
        have hiteJ : (bitsOfNat (if j + 1 < numJobs then 1 else 0)).length ≤ B := by
          split_ifs <;> exact bitsLen_of_lt (by omega)
        have hpos_ex : ∃ pos, pos ≤ jobsLen ∧ (u.regs rDR_Ok = 1 → u.regs rDR_Cur = 11 + pos) ∧
            (u.regs rDR_Ok = 1 → ∃ jobs, decodeJobsAux arr j 0 = some (jobs, pos) ∧
              ∀ job ∈ jobs, ValidJob L h k_cut bJobs job) := by
          by_cases hok : u.regs rDR_Ok = 1
          · obtain ⟨jobs, pos, hdec, hval⟩ := uOkIff.mp hok
            obtain ⟨_, hple, _⟩ := decodeJobsAux_pos_ge (Nat.zero_le _) hdec
            exact ⟨pos, by rw [harr_len] at hple; exact hple, fun _ => uOkCur hok jobs pos hdec,
              fun _ => ⟨jobs, hdec, hval⟩⟩
          · exact ⟨0, Nat.zero_le _, fun h => absurd h hok, fun h => absurd h hok⟩
        obtain ⟨pos, hpos_le, hCur_pos, hDec_pos⟩ := hpos_ex
        obtain ⟨u', hu', bu', h'Ok01, h'OkIff, h'CurOk, h'CurLe, h'Pres, h'M, h'In, h'Ou⟩ :=
          progDR_valOneJob_execIn k_cut ubd hB hlen_eq hlen_L
            (fun idx hidx => by rw [uM]; exact hMemIn idx hidx)
            uOk01 hCur_pos uCurLe hpos_le uEnd uBJ uMQ uMW (by omega)
        have h'OkIff_next : u'.regs rDR_Ok = 1 ↔
            ∃ jobs pos', decodeJobsAux arr (j + 1) 0 = some (jobs, pos') ∧
              ∀ job ∈ jobs, ValidJob L h k_cut bJobs job := by
          rw [h'OkIff]
          constructor
          · rintro ⟨hok1, job1, pos', hdec1, hval1⟩
            obtain ⟨jobs0, hdec0, hval0⟩ := hDec_pos hok1
            change decodeJobsAux arr 1 pos = some ([job1], pos') at hdec1
            refine ⟨jobs0 ++ [job1], pos', ?_, ?_⟩
            · rw [decodeJobsAux_add arr j 1 0, hdec0]; simp [hdec1]
            · intro jb hjb; rw [List.mem_append] at hjb
              rcases hjb with hjb | hjb
              · exact hval0 jb hjb
              · simp at hjb; subst hjb; exact hval1
          · rintro ⟨jobs, pos', hdec, hval⟩
            rw [decodeJobsAux_add arr j 1 0] at hdec
            cases h0 : decodeJobsAux arr j 0 with
            | none => simp [h0] at hdec
            | some jp0 =>
              rcases jp0 with ⟨jobs0, pos0⟩
              simp only [h0] at hdec
              cases h1 : decodeJobsAux arr 1 pos0 with
              | none => simp [h1] at hdec
              | some jp1 =>
                rcases jp1 with ⟨jobs1, pos1⟩
                simp only [h1, Option.some.injEq, Prod.mk.injEq] at hdec
                rcases hdec with ⟨rfl, rfl⟩
                have hok1 : u.regs rDR_Ok = 1 :=
                  uOkIff.mpr ⟨jobs0, pos0, h0, fun jb hjb => hval jb (List.mem_append_left _ hjb)⟩
                obtain ⟨jobs0', hdec0', _⟩ := hDec_pos hok1
                rw [h0] at hdec0'
                simp only [Option.some.injEq, Prod.mk.injEq] at hdec0'
                rcases hdec0' with ⟨_, rfl⟩
                obtain ⟨_, hle0, _⟩ := decodeJobsAux_pos_ge (Nat.zero_le _) h0
                obtain ⟨_, _, hj1len⟩ := decodeJobsAux_pos_ge hle0 h1
                rcases List.length_eq_one_iff.mp hj1len with ⟨job1, rfl⟩
                exact ⟨hok1, job1, pos1, h1, hval job1 (List.mem_append_right _ List.mem_cons_self)⟩
        have h'Cur_next : u'.regs rDR_Ok = 1 → ∀ jobs pos', decodeJobsAux arr (j + 1) 0 = some (jobs, pos') →
            u'.regs rDR_Cur = 11 + pos' := by
          intro h'1 jobs pos' hdec
          have hok1 : u.regs rDR_Ok = 1 := (h'OkIff.mp h'1).1
          obtain ⟨jobs0, hdec0, _⟩ := hDec_pos hok1
          rw [decodeJobsAux_add arr j 1 0] at hdec
          simp only [hdec0] at hdec
          cases h1 : decodeJobsAux arr 1 pos with
          | none => simp [h1] at hdec
          | some jp1 =>
            rcases jp1 with ⟨jobs1, pos1⟩
            simp only [h1, Option.some.injEq, Prod.mk.injEq] at hdec
            rcases hdec with ⟨_, rfl⟩
            obtain ⟨_, hle0, _⟩ := decodeJobsAux_pos_ge (Nat.zero_le _) hdec0
            obtain ⟨_, _, hj1len⟩ := decodeJobsAux_pos_ge hle0 h1
            rcases List.length_eq_one_iff.mp hj1len with ⟨job1, rfl⟩
            exact h'CurOk h'1 job1 pos1 h1
        refine ⟨u', hu', bu',
          by rw [h'Pres rV_JIdx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), uI],
          by rw [h'Pres rV_JLim (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), uL], ?_⟩
        exact ⟨((bu'.setReg h1B).setReg hj1B).setReg hiteJ,
          by simp [RAMState.setReg, Fin.ext_iff],
          by simp [RAMState.setReg, Fin.ext_iff,
               h'Pres rV_JLim (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), uL],
          by simp [RAMState.setReg],
          by simp [RAMState.setReg, Fin.ext_iff, h'Pres rDR_Par (Or.inl rfl), uPar],
          by simp [RAMState.setReg, Fin.ext_iff, h'Pres rV_End (Or.inr (Or.inl rfl)), uEnd],
          by simp [RAMState.setReg, Fin.ext_iff, h'Pres rV_BJobs (Or.inr (Or.inr (Or.inl rfl))), uBJ],
          by simp [RAMState.setReg, Fin.ext_iff, h'Pres rV_MaxQ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), uMQ],
          by simp [RAMState.setReg, Fin.ext_iff, h'Pres rV_MaxWt (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), uMW],
          by simpa [RAMState.setReg, Fin.ext_iff] using h'Ok01,
          by simpa [RAMState.setReg, Fin.ext_iff] using h'OkIff_next,
          by simpa [RAMState.setReg, Fin.ext_iff] using h'Cur_next,
          by simpa [RAMState.setReg, Fin.ext_iff] using h'CurLe,
          h'M.trans uM, h'In.trans uIn, h'Ou.trans uOu⟩)
      (fun u hu => ⟨hu.1, by simp [hu.2.2.2.1]⟩)
      bu1 h1jl
      (by
        have hite0 : (bitsOfNat (if 0 < numJobs then 1 else 0)).length ≤ B := by
          split_ifs <;> exact bitsLen_of_lt (by omega)
        exact ⟨(bu1.setReg h0B).setReg hite0,
          by simp [RAMState.setReg, Fin.ext_iff],
          by simp [RAMState.setReg, Fin.ext_iff, h1jl],
          by simp [RAMState.setReg],
          by simp [RAMState.setReg, Fin.ext_iff, h1par],
          by simp [RAMState.setReg, Fin.ext_iff, h1end],
          by simp [RAMState.setReg, Fin.ext_iff, h1bj],
          by simp [RAMState.setReg, Fin.ext_iff, h1mq],
          by simp [RAMState.setReg, Fin.ext_iff, h1mw],
          by simp [RAMState.setReg, Fin.ext_iff, h1ok1],
          by simp [RAMState.setReg, Fin.ext_iff, h1ok1, decodeJobsAux],
          fun _ jobs pos hdec => by
            simp [decodeJobsAux] at hdec; rcases hdec with ⟨rfl, rfl⟩
            simp [RAMState.setReg, Fin.ext_iff, h1cur],
          by simp [RAMState.setReg, Fin.ext_iff, h1cur],
          h1m, rfl, rfl⟩)
    obtain ⟨u2, ⟨bu2, _, _, _, h2par, h2end, _, _, _, h2ok01, h2okIff, h2curOk, _, h2m, h2in, h2ou⟩, hu2_ex⟩ := hloop
    obtain ⟨u3, hu3, bu3, h3ok, h3o, h3m, h3i, h3ou⟩ :=
      progDR_andEq_execIn rDR_Cur rV_End (by decide) (by decide) (by decide) (by decide) bu2 (by omega)
    have hif := execIn_ifNz_true (cond := rDR_Ok) (els := .skip) (by omega) (hu2_ex.seq hu3)
    have hsteps : 35 + (numJobs * (50 * L_in + 95 + 4) + 3 + 6 + 1) ≤
        50 * L_in * L_in + 100 * L_in + 50 := by
      have hmul : numJobs * (50 * L_in + 95 + 4) ≤ L_in * (50 * L_in + 99) :=
        Nat.mul_le_mul hnj_L (by omega)
      have hring : L_in * (50 * L_in + 99) = 50 * L_in * L_in + 99 * L_in := by ring
      omega
    refine ⟨u3, (hu1.seq hif).mono hsteps le_rfl le_rfl, bu3,
      by rw [h3o rDR_Par (by decide) (by decide), h2par],
      by rw [h3ok]; split_ifs <;> omega, ?_, h3m.trans h2m, h3i.trans (h2in.trans h1i), h3ou.trans (h2ou.trans h1ou)⟩
    rw [h3ok, h2end]
    constructor
    · intro h3_1
      have hce : u2.regs rDR_Cur = 11 + jobsLen ∧ u2.regs rDR_Ok = 1 := by
        split_ifs at h3_1 with hc
        · exact ⟨hc, h3_1⟩
      obtain ⟨jobs, pos, hdec, hval⟩ := h2okIff.mp hce.2
      have hcur_eq := h2curOk hce.2 jobs pos hdec
      have hpos_eq : pos = jobsLen := by omega
      refine ⟨jobs, ?_, ?_⟩
      · unfold decodeJobsExact; change (match decodeJobsAux arr numJobs 0 with
          | none => none | some (jobs, pos) => if pos = arr.length then some jobs else none) = some jobs
        simp [hdec, harr_len, hpos_eq]
      · rw [List.all_eq_true]; intro jb hjb; exact (isValidJobBool_iff L h k_cut bJobs jb).mpr (hval jb hjb)
    · rintro ⟨jobs, hdecE, hall⟩
      unfold decodeJobsExact at hdecE
      change (match decodeJobsAux arr numJobs 0 with
        | none => none | some (jobs, pos) => if pos = arr.length then some jobs else none) = some jobs at hdecE
      cases hd : decodeJobsAux arr numJobs 0 with
      | none => simp [hd] at hdecE
      | some jp =>
        rcases jp with ⟨jobs', pos⟩
        simp only [hd] at hdecE
        split_ifs at hdecE with hpeq
        · simp only [Option.some.injEq] at hdecE; subst hdecE
          have hval : ∀ jb ∈ jobs', ValidJob L h k_cut bJobs jb := fun jb hjb =>
            (isValidJobBool_iff L h k_cut bJobs jb).mp (List.all_eq_true.mp hall jb hjb)
          have h2_1 : u2.regs rDR_Ok = 1 := h2okIff.mpr ⟨jobs', pos, hd, hval⟩
          have hcur_eq := h2curOk h2_1 jobs' pos hd
          rw [harr_len] at hpeq
          simp [hcur_eq, hpeq, h2_1]
  · have h1ok0 : u1.regs rDR_Ok = 0 := by rw [h1ok]; simp [h4n]
    have hif := execIn_ifNz_false (cond := rDR_Ok)
      (thn := seqList [forLoop rV_JIdx rV_JLim rV_JCond (progDR_valOneJob k_cut), progDR_andEq rDR_Cur rV_End])
      h1ok0 (execIn_skip bu1)
    refine ⟨u1, (hu1.seq hif).mono (by omega) le_rfl le_rfl, bu1, h1par, by omega, ?_, h1m, h1i, h1ou⟩
    constructor
    · intro h; omega
    · rintro ⟨jobs, hdecE, _⟩
      unfold decodeJobsExact at hdecE
      cases hd : decodeJobsAux arr numJobs 0 with
      | none => rw [hd] at hdecE; simp at hdecE
      | some jp =>
        rcases jp with ⟨jobs', pos⟩
        obtain ⟨hge, hle, _⟩ := decodeJobsAux_pos_ge (Nat.zero_le _) hd
        rw [harr_len] at hle
        omega

end QMC.DiamondWires.DWEvalRunRAM
