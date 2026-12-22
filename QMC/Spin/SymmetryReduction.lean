import QMC.Spin.Operators
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Symmetry and Sector Reductions for Spin-Invariant Operators

This module proves the exact physical symmetry reductions linking reduced sector/orbit
matrices to operator inequalities on the full physical Hilbert space `(ℂ²)^{⊗ n}`:

1. **Ladder reduction to `S^z = 0`** (`posSemidef_of_spinInvariant_zeroSector`):
   For even `n = 2k`, a Hermitian `su(2)`-invariant operator `M` is PSD on `(ℂ²)^{⊗ 2k}`
   if and only if its restriction to the `S^z = 0` sector (`popcount = k`) is PSD.
2. **Zero-sector injectivity** (`eq_zero_of_spinInvariant_zeroSector`):
   For even `n = 2k`, an `su(2)`-invariant operator `A` vanishing on `S^z = 0` is zero
   on the entire space `(ℂ²)^{⊗ 2k}`.
3. **Subspace / orbit-basis reduction** (`posSemidef_of_orbitBasis`):
   For a Hermitian projector `P` commuting with `totalSz`, PSD of `P M P` on sector `k`
   follows from PSD of `Bᴴ (M|_{sector k}) B` whenever `ran(B)` contains `ran(P|_{sector k})`.
4. **Six-to-eight qubit tensor embedding (`embedLeft6`)**:
   `*-algebra` homomorphism `M ↦ M ⊗ I_d`, preserving `su(2)` invariance, commuting with
   `SWAP_{67}`, plus singlet-sector reduction and `(h_{46} + h_{47}) P_{67} = 0`.
-/

namespace QMC.Spin

open Matrix BigOperators
open scoped ComplexOrder

noncomputable section

/-! ### `su(2)` spin-rotation invariance -/

/-- An operator on `n` qubits is `su(2)`-invariant if it commutes with `S^z`, `S^+`, `S^-`. -/
structure IsSpinInvariant (n : ℕ) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop where
  comm_sz : M * totalSz n = totalSz n * M
  comm_sp : M * totalSp n = totalSp n * M
  comm_sm : M * totalSm n = totalSm n * M

namespace IsSpinInvariant

lemma one (n : ℕ) : IsSpinInvariant n 1 :=
  ⟨by simp, by simp, by simp⟩

lemma zero (n : ℕ) : IsSpinInvariant n 0 :=
  ⟨by simp, by simp, by simp⟩

lemma swapOp (n : ℕ) (i j : Fin n) : IsSpinInvariant n (QMC.Spin.swapOp n i j) :=
  ⟨swapOp_comm_totalSz n i j, swapOp_comm_totalSp n i j, swapOp_comm_totalSm n i j⟩

lemma add {n : ℕ} {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hA : IsSpinInvariant n A) (hB : IsSpinInvariant n B) : IsSpinInvariant n (A + B) :=
  ⟨by rw [add_mul, mul_add, hA.comm_sz, hB.comm_sz],
   by rw [add_mul, mul_add, hA.comm_sp, hB.comm_sp],
   by rw [add_mul, mul_add, hA.comm_sm, hB.comm_sm]⟩

lemma sub {n : ℕ} {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hA : IsSpinInvariant n A) (hB : IsSpinInvariant n B) : IsSpinInvariant n (A - B) :=
  ⟨by rw [sub_mul, mul_sub, hA.comm_sz, hB.comm_sz],
   by rw [sub_mul, mul_sub, hA.comm_sp, hB.comm_sp],
   by rw [sub_mul, mul_sub, hA.comm_sm, hB.comm_sm]⟩

lemma smul {n : ℕ} (c : ℂ) {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hA : IsSpinInvariant n A) : IsSpinInvariant n (c • A) :=
  ⟨by rw [Matrix.smul_mul, Matrix.mul_smul, hA.comm_sz],
   by rw [Matrix.smul_mul, Matrix.mul_smul, hA.comm_sp],
   by rw [Matrix.smul_mul, Matrix.mul_smul, hA.comm_sm]⟩

lemma mul {n : ℕ} {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hA : IsSpinInvariant n A) (hB : IsSpinInvariant n B) : IsSpinInvariant n (A * B) :=
  ⟨by rw [Matrix.mul_assoc, hB.comm_sz, ← Matrix.mul_assoc, hA.comm_sz, Matrix.mul_assoc],
   by rw [Matrix.mul_assoc, hB.comm_sp, ← Matrix.mul_assoc, hA.comm_sp, Matrix.mul_assoc],
   by rw [Matrix.mul_assoc, hB.comm_sm, ← Matrix.mul_assoc, hA.comm_sm, Matrix.mul_assoc]⟩

lemma conjTranspose {n : ℕ} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hA : IsSpinInvariant n A) : IsSpinInvariant n Aᴴ := by
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg Matrix.conjTranspose hA.comm_sz
    simp only [conjTranspose_mul, (totalSz_isHermitian n).eq] at h
    exact h.symm
  · have h := congrArg Matrix.conjTranspose hA.comm_sm
    simp only [conjTranspose_mul, totalSm_conjTranspose] at h
    exact h.symm
  · have h := congrArg Matrix.conjTranspose hA.comm_sp
    simp only [conjTranspose_mul, totalSp_conjTranspose] at h
    exact h.symm

lemma sum {ι : Type*} {s : Finset ι} {n : ℕ} {f : ι → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hf : ∀ i ∈ s, IsSpinInvariant n (f i)) : IsSpinInvariant n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero n
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma heisenberg (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    IsSpinInvariant n (QMC.Spin.heisenberg n i j) := by
  rw [heisenberg_eq_two_swap_sub_one n hij]
  exact ((swapOp n i j).smul 2).sub (one n)

lemma singletProj (n : ℕ) (i j : Fin n) : IsSpinInvariant n (QMC.Spin.singletProj n i j) :=
  ((one n).sub (swapOp n i j)).smul _

lemma tripletProj (n : ℕ) (i j : Fin n) : IsSpinInvariant n (QMC.Spin.tripletProj n i j) :=
  ((one n).add (swapOp n i j)).smul _

lemma triangleOp (n : ℕ) {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    IsSpinInvariant n (QMC.Spin.triangleOp n i j l) :=
  ((((one n).smul 3).add (heisenberg n hij)).add (heisenberg n hil)).add (heisenberg n hjl)

lemma totalS2 (n : ℕ) : IsSpinInvariant n (QMC.Spin.totalS2 n) := by
  have h2 := two_mul_totalS2_eq n
  have hsum : IsSpinInvariant n
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), QMC.Spin.heisenberg n i j) := by
    refine sum fun i _ => sum fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact heisenberg n (ne_of_lt hj)
  have h2inv : IsSpinInvariant n ((2 : ℂ) • QMC.Spin.totalS2 n) := by
    rw [h2]
    exact ((one n).smul _).add hsum
  have hinv := h2inv.smul ((2 : ℂ)⁻¹)
  rwa [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] at hinv

/-- An `su(2)`-invariant operator also commutes with `S^x` and `S^y`. -/
lemma comm_sx_sy {n : ℕ} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hM : IsSpinInvariant n M) :
    M * totalSx n = totalSx n * M ∧ M * totalSy n = totalSy n * M := by
  have hSx : totalSx n = ((2 : ℂ)⁻¹) • (totalSp n + totalSm n) := by
    simp only [totalSx, totalSp, totalSm, σPlus_eq, σMinus_eq, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ext r c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hSy : totalSy n = (-(Complex.I / 2)) • (totalSp n - totalSm n) := by
    simp only [totalSy, totalSp, totalSm, σPlus_eq, σMinus_eq, ← Finset.sum_sub_distrib,
      Finset.smul_sum]
    ext r c
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring_nf
    simp [Complex.I_sq]
    ring
  constructor
  · rw [hSx, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, hM.comm_sp, hM.comm_sm]
  · rw [hSy, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, hM.comm_sp, hM.comm_sm]

end IsSpinInvariant

/-! ### Fixed-`popcount` (`S^z`) sectors -/

/-- Index type of computational basis states with fixed `popcount = p`. -/
abbrev SectorIndex (n p : ℕ) := { s : Fin (2 ^ n) // popcount n s = p }

/-- Restriction of an `n`-qubit operator `M` to the `popcount = p` sector. -/
def sectorBlock (n p : ℕ) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (SectorIndex n p) (SectorIndex n p) ℂ :=
  M.submatrix Subtype.val Subtype.val

/-- Embed a vector from sector `p` into the full space by zero-padding. -/
def extendSector (n p : ℕ) (u : SectorIndex n p → ℂ) : Fin (2 ^ n) → ℂ :=
  fun s => if h : popcount n s = p then u ⟨s, h⟩ else 0

/-- Restrict a full-space vector to sector `p`. -/
def restrictSector (n p : ℕ) (v : Fin (2 ^ n) → ℂ) : SectorIndex n p → ℂ :=
  fun s => v s.val

lemma comm_totalSz_entry_zero {n : ℕ} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hsz : M * totalSz n = totalSz n * M) {r c : Fin (2 ^ n)}
    (hne : popcount n r ≠ popcount n c) : M r c = 0 := by
  have h := congr_fun (congr_fun hsz r) c
  rw [Matrix.mul_apply, Matrix.mul_apply] at h
  simp only [totalSz_apply] at h
  rw [Finset.sum_eq_single c, Finset.sum_eq_single r] at h
  · simp only [↓reduceIte] at h
    have hdiff : ((popcount n r : ℂ) - (popcount n c : ℂ)) ≠ 0 := by
      intro heq
      apply hne
      have : (popcount n r : ℂ) = (popcount n c : ℂ) := sub_eq_zero.mp heq
      exact_mod_cast this
    have hmul : M r c * ((popcount n r : ℂ) - (popcount n c : ℂ)) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hmul).resolve_right hdiff
  · intro k _ hk; simp [Ne.symm hk]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro k _ hk; simp [hk]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

lemma sectorBlock_mul {n p : ℕ} {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hA : A * totalSz n = totalSz n * A) :
    sectorBlock n p (A * B) = sectorBlock n p A * sectorBlock n p B := by
  ext r c
  simp only [sectorBlock, submatrix_apply, Matrix.mul_apply]
  have hsum : (∑ k : Fin (2 ^ n), A r.val k * B k c.val) =
      ∑ k ∈ Finset.univ.filter (fun s : Fin (2 ^ n) => popcount n s = p), A r.val k * B k c.val := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hne : popcount n r.val ≠ popcount n k := by rw [r.property]; exact Ne.symm hk
    rw [comm_totalSz_entry_zero hA hne, zero_mul]
  rw [hsum]
  symm
  refine Finset.sum_bij (fun (k : SectorIndex n p) _ => k.val)
    (fun k _ => by simp [k.property])
    (fun k₁ _ k₂ _ h => Subtype.ext h)
    (fun k hk => ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

lemma sectorBlock_isHermitian {n p : ℕ} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hM : M.IsHermitian) : (sectorBlock n p M).IsHermitian :=
  hM.submatrix Subtype.val

lemma popcount_le (n : ℕ) (s : Fin (2 ^ n)) : popcount n s ≤ n := by
  unfold popcount
  calc (Finset.univ.filter fun i : Fin n => s.val.testBit i.val).card
      ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = n := by simp

/-- Block-diagonal PSD criterion across `popcount` sectors. -/
lemma posSemidef_of_forall_sectorBlock {n : ℕ} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hHerm : M.IsHermitian) (hsz : M * totalSz n = totalSz n * M)
    (hsec : ∀ p : ℕ, p ≤ n → (sectorBlock n p M).PosSemidef) : M.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x => ?_⟩
  have hdecomp : star x ⬝ᵥ (M *ᵥ x) =
      ∑ p ∈ Finset.range (n + 1),
        star (restrictSector n p x) ⬝ᵥ (sectorBlock n p M *ᵥ restrictSector n p x) := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, restrictSector, sectorBlock,
      submatrix_apply]
    -- Group `r : Fin (2^n)` by `popcount n r`
    have hfiber : ∀ p ∈ Finset.range (n + 1),
        (∑ r : SectorIndex n p, ∑ c : SectorIndex n p, star (x r.val) * (M r.val c.val * x c.val)) =
        ∑ r ∈ Finset.univ.filter (fun s : Fin (2 ^ n) => popcount n s = p),
          ∑ c : Fin (2 ^ n), star (x r) * (M r c * x c) := by
      intro p _
      refine Finset.sum_bij (fun (r : SectorIndex n p) _ => r.val)
        (fun r _ => by simp [r.property])
        (fun r₁ _ r₂ _ h => Subtype.ext h)
        (fun r hr => ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩) ?_
      intro r _
      have hinner :
          (∑ c : Fin (2 ^ n), star (x r.val) * (M r.val c * x c)) =
          ∑ c ∈ Finset.univ.filter (fun s : Fin (2 ^ n) => popcount n s = p),
            star (x r.val) * (M r.val c * x c) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        have hne : popcount n r.val ≠ popcount n c := by rw [r.property]; exact Ne.symm hc
        rw [comm_totalSz_entry_zero hsz hne, zero_mul, mul_zero]
      rw [hinner]
      refine Finset.sum_bij (fun (c : SectorIndex n p) _ => c.val)
        (fun c _ => by simp [c.property])
        (fun c₁ _ c₂ _ h => Subtype.ext h)
        (fun c hc => ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [Finset.sum_congr rfl hfiber]
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun r _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (popcount_le n r))) _
  rw [hdecomp]
  refine Finset.sum_nonneg fun p hp => ?_
  have hp_le : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hsec p hp_le)).2 (restrictSector n p x)

/-! ### Ladder step lemmas (`S^-` and `S^+`) -/

lemma mulVec_extendSector_eq {n p : ℕ} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hsz : M * totalSz n = totalSz n * M) (u : SectorIndex n p → ℂ) :
    M *ᵥ extendSector n p u = extendSector n p (sectorBlock n p M *ᵥ u) := by
  ext r
  simp only [mulVec, dotProduct, extendSector, sectorBlock, submatrix_apply]
  by_cases hr : popcount n r = p
  · simp only [hr, ↓reduceDIte]
    have hsum : (∑ c : Fin (2 ^ n), M r c * (if h : popcount n c = p then u ⟨c, h⟩ else 0)) =
        ∑ c ∈ Finset.univ.filter (fun s : Fin (2 ^ n) => popcount n s = p),
          M r c * (if h : popcount n c = p then u ⟨c, h⟩ else 0) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun c _ hc => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      simp [hc]
    rw [hsum]
    symm
    refine Finset.sum_bij (fun (c : SectorIndex n p) _ => c.val)
      (fun c _ => by simp [c.property])
      (fun c₁ _ c₂ _ h => Subtype.ext h)
      (fun c hc => ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩)
      (fun c _ => by simp [c.property])
  · simp only [hr, ↓reduceDIte]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : popcount n c = p
    · have hne : popcount n r ≠ popcount n c := by rw [hc]; exact hr
      rw [comm_totalSz_entry_zero hsz hne, zero_mul]
    · simp [hc]

lemma totalSz_mulVec_extendSector {n p : ℕ} (u : SectorIndex n p → ℂ) :
    totalSz n *ᵥ extendSector n p u = (((n : ℂ) / 2 - (p : ℂ))) • extendSector n p u := by
  ext r
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, totalSz_apply]
  rw [Finset.sum_eq_single r]
  · simp only [↓reduceIte, extendSector]
    by_cases hr : popcount n r = p
    · simp [hr]
    · simp [hr]
  · intro c _ hc; simp [Ne.symm hc]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma totalSm_mulVec_support {n p : ℕ} {v : Fin (2 ^ n) → ℂ}
    (hv : ∀ s, popcount n s ≠ p → v s = 0) (r : Fin (2 ^ n)) (hr : popcount n r ≠ p + 1) :
    (totalSm n *ᵥ v) r = 0 := by
  simp only [mulVec, dotProduct, totalSm, Matrix.sum_apply, σMinus, of_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : popcount n c = p
  · suffices h0 : (∑ i : Fin n, if r = bitFlip n i c ∧ c.val.testBit i.val = false then (1 : ℂ) else 0) = 0 by
      rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h
    · exfalso
      have hpop := popcount_bitFlip_of_false n i c h.2
      rw [← h.1, hc] at hpop
      exact hr hpop
    · rfl
  · rw [hv c hc, mul_zero]

lemma totalSp_mulVec_support {n p : ℕ} {v : Fin (2 ^ n) → ℂ}
    (hv : ∀ s, popcount n s ≠ p + 1 → v s = 0) (r : Fin (2 ^ n)) (hr : popcount n r ≠ p) :
    (totalSp n *ᵥ v) r = 0 := by
  simp only [mulVec, dotProduct, totalSp, Matrix.sum_apply, σPlus, of_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : popcount n c = p + 1
  · suffices h0 : (∑ i : Fin n, if r = bitFlip n i c ∧ c.val.testBit i.val = true then (1 : ℂ) else 0) = 0 by
      rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h
    · exfalso
      have hpop := popcount_bitFlip_of_true n i c h.2
      rw [← h.1, hc] at hpop
      exact hr (by omega)
    · rfl
  · rw [hv c hc, mul_zero]

lemma dotProduct_extendSector_eq {n p : ℕ} {v : Fin (2 ^ n) → ℂ}
    (hv : ∀ s, popcount n s ≠ p → v s = 0) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    star v ⬝ᵥ (M *ᵥ v) =
      star (restrictSector n p v) ⬝ᵥ (sectorBlock n p M *ᵥ restrictSector n p v) := by
  have hv_eq : v = extendSector n p (restrictSector n p v) := by
    ext s
    unfold extendSector restrictSector
    split_ifs with hs
    · rfl
    · exact hv s hs
  nth_rw 1 [hv_eq]
  nth_rw 2 [hv_eq]
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, extendSector, restrictSector,
    sectorBlock, submatrix_apply]
  have houter :
      (∑ r : Fin (2 ^ n), ∑ c : Fin (2 ^ n),
        star (if h : popcount n r = p then v r else 0) *
          (M r c * if h : popcount n c = p then v c else 0)) =
      ∑ r ∈ Finset.univ.filter (fun s : Fin (2 ^ n) => popcount n s = p),
        ∑ c ∈ Finset.univ.filter (fun s : Fin (2 ^ n) => popcount n s = p),
          star (v r) * (M r c * v c) := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun s : Fin (2 ^ n) => popcount n s = p) Finset.univ)]
    · refine Finset.sum_congr rfl fun r hr => ?_
      have hrp : popcount n r = p := (Finset.mem_filter.mp hr).2
      rw [← Finset.sum_subset (Finset.filter_subset (fun s : Fin (2 ^ n) => popcount n s = p) Finset.univ)]
      · refine Finset.sum_congr rfl fun c hc => ?_
        have hcp : popcount n c = p := (Finset.mem_filter.mp hc).2
        simp [hrp, hcp]
      · intro c _ hc
        have hcp : popcount n c ≠ p := fun h => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [hcp]
    · intro r _ hr
      have hrp : popcount n r ≠ p := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hrp]
  rw [houter]
  symm
  refine Finset.sum_bij (fun (r : SectorIndex n p) _ => r.val)
    (fun r _ => by simp [r.property])
    (fun r₁ _ r₂ _ h => Subtype.ext h)
    (fun r hr => ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩) ?_
  intro r _
  refine Finset.sum_bij (fun (c : SectorIndex n p) _ => c.val)
    (fun c _ => by simp [c.property])
    (fun c₁ _ c₂ _ h => Subtype.ext h)
    (fun c hc => ⟨⟨c, (Finset.mem_filter.mp hc).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

lemma star_dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (0 : ℂ) ≤ star v ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [RCLike.star_def, Complex.conj_mul']
  exact_mod_cast sq_nonneg ‖v i‖

lemma star_dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℂ} (hv : v ≠ 0) :
    (0 : ℝ) < (star v ⬝ᵥ v).re ∧ (star v ⬝ᵥ v).im = 0 := by
  have hsum : star v ⬝ᵥ v = ((∑ i : ι, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [hsum, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, rfl⟩
  have hex : ∃ i : ι, v i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hpos : 0 < ‖v i₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi₀)
  exact Finset.sum_pos' (fun i _ => sq_nonneg ‖v i‖) ⟨i₀, Finset.mem_univ i₀, hpos⟩

lemma star_mulVec_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℂ) (v : κ → ℂ) (w : ι → ℂ) :
    star (A *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (Aᴴ *ᵥ w) := by
  simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', conjTranspose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Step down in `popcount` (`p < k`): PSD on sector `p + 1` implies PSD on sector `p`. -/
lemma sectorBlock_posSemidef_step_down {k p : ℕ} (hpk : p < k)
    {M : Matrix (Fin (2 ^ (2 * k))) (Fin (2 ^ (2 * k))) ℂ}
    (hHerm : M.IsHermitian) (hinv : IsSpinInvariant (2 * k) M)
    (hnext : (sectorBlock (2 * k) (p + 1) M).PosSemidef) :
    (sectorBlock (2 * k) p M).PosSemidef := by
  have hH : (sectorBlock (2 * k) p M).IsHermitian := sectorBlock_isHermitian hHerm
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  intro idx
  let u : SectorIndex (2 * k) p → ℂ := ⇑(hH.eigenvectorBasis idx)
  have hu_eig : sectorBlock (2 * k) p M *ᵥ u = (hH.eigenvalues idx : ℂ) • u := by
    simpa [u, RCLike.ofReal_real_eq_id] using hH.mulVec_eigenvectorBasis idx
  have hu_ne : u ≠ 0 := by
    intro h0
    have hnorm : ‖hH.eigenvectorBasis idx‖ = 1 := hH.eigenvectorBasis.orthonormal.1 idx
    have hzero : hH.eigenvectorBasis idx = 0 := by
      ext i; exact congr_fun h0 i
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  let v : Fin (2 ^ (2 * k)) → ℂ := extendSector (2 * k) p u
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hu_ne
    ext s
    have := congr_fun h0 s.val
    simpa [v, extendSector, s.property] using this
  have hv_supp : ∀ s, popcount (2 * k) s ≠ p → v s = 0 := fun s hs => by
    simp [v, extendSector, hs]
  have hv_eig : M *ᵥ v = (hH.eigenvalues idx : ℂ) • v := by
    rw [show v = extendSector (2 * k) p u from rfl, mulVec_extendSector_eq hinv.comm_sz, hu_eig]
    ext s; simp only [extendSector, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
  have hv_sz : totalSz (2 * k) *ᵥ v = (((k : ℂ) - (p : ℂ))) • v := by
    have h1 := totalSz_mulVec_extendSector (n := 2 * k) u
    have hcast : (((2 * k : ℕ) : ℂ) / 2 - (p : ℂ)) = (k : ℂ) - (p : ℂ) := by
      push_cast; ring
    simpa [v, hcast] using h1
  let w : Fin (2 ^ (2 * k)) → ℂ := totalSm (2 * k) *ᵥ v
  have hw_supp : ∀ s, popcount (2 * k) s ≠ p + 1 → w s = 0 :=
    totalSm_mulVec_support hv_supp
  have hw_eig : M *ᵥ w = (hH.eigenvalues idx : ℂ) • w := by
    calc M *ᵥ (totalSm (2 * k) *ᵥ v)
        = (M * totalSm (2 * k)) *ᵥ v := by rw [mulVec_mulVec]
      _ = (totalSm (2 * k) * M) *ᵥ v := by rw [hinv.comm_sm]
      _ = totalSm (2 * k) *ᵥ (M *ᵥ v) := by rw [mulVec_mulVec]
      _ = totalSm (2 * k) *ᵥ ((hH.eigenvalues idx : ℂ) • v) := by rw [hv_eig]
      _ = (hH.eigenvalues idx : ℂ) • w := by rw [mulVec_smul]
  -- Compute `‖w‖² = ‖S^+ v‖² + 2(k - p) ‖v‖² > 0`
  have hw_norm_eq :
      star w ⬝ᵥ w =
        star (totalSp (2 * k) *ᵥ v) ⬝ᵥ (totalSp (2 * k) *ᵥ v) +
        (2 * ((k : ℂ) - (p : ℂ))) * (star v ⬝ᵥ v) := by
    have hcomm := comm_totalSp_totalSm (2 * k)
    have hsp_sm : totalSp (2 * k) * totalSm (2 * k) =
        totalSm (2 * k) * totalSp (2 * k) + (2 : ℂ) • totalSz (2 * k) :=
      eq_add_of_sub_eq' hcomm
    calc star w ⬝ᵥ w
        = star v ⬝ᵥ ((totalSm (2 * k))ᴴ *ᵥ (totalSm (2 * k) *ᵥ v)) :=
            star_mulVec_dotProduct _ _ _
      _ = star v ⬝ᵥ ((totalSp (2 * k) * totalSm (2 * k)) *ᵥ v) := by
            rw [totalSm_conjTranspose, mulVec_mulVec]
      _ = star v ⬝ᵥ ((totalSm (2 * k) * totalSp (2 * k) + (2 : ℂ) • totalSz (2 * k)) *ᵥ v) := by
            rw [hsp_sm]
      _ = star v ⬝ᵥ ((totalSm (2 * k) * totalSp (2 * k)) *ᵥ v) +
          star v ⬝ᵥ (((2 : ℂ) • totalSz (2 * k)) *ᵥ v) := by
            rw [add_mulVec, dotProduct_add]
      _ = star (totalSp (2 * k) *ᵥ v) ⬝ᵥ (totalSp (2 * k) *ᵥ v) +
          (2 * ((k : ℂ) - (p : ℂ))) * (star v ⬝ᵥ v) := by
            congr 1
            · rw [← mulVec_mulVec, ← totalSp_conjTranspose, ← star_mulVec_dotProduct]
            · rw [smul_mulVec, hv_sz, smul_smul, dotProduct_smul, smul_eq_mul]
  have hw_pos : (0 : ℝ) < (star w ⬝ᵥ w).re ∧ (star w ⬝ᵥ w).im = 0 := by
    obtain ⟨hv_re, hv_im⟩ := star_dotProduct_self_pos_of_ne_zero hv_ne
    have hsp_nonneg := star_dotProduct_self_nonneg (totalSp (2 * k) *ᵥ v)
    rw [Complex.le_def] at hsp_nonneg
    have hkp : (0 : ℝ) < 2 * ((k : ℝ) - (p : ℝ)) := by
      have : (p : ℝ) < (k : ℝ) := by exact_mod_cast hpk
      linarith
    rw [hw_norm_eq]
    have h2kp : (2 * ((k : ℂ) - (p : ℂ))) = ((2 * ((k : ℝ) - (p : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h2kp]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, hv_im, mul_zero]
    simp only [Complex.zero_re, Complex.zero_im] at hsp_nonneg
    exact ⟨by nlinarith [hsp_nonneg.1], by linarith [hsp_nonneg.2]⟩
  -- Use PSD of `sectorBlock (2*k) (p+1) M` on `w`
  have hw_psd : (0 : ℂ) ≤ star w ⬝ᵥ (M *ᵥ w) := by
    rw [dotProduct_extendSector_eq hw_supp M]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hnext).2 (restrictSector (2 * k) (p + 1) w)
  rw [hw_eig, dotProduct_smul, smul_eq_mul, Complex.le_def] at hw_psd
  have hre : 0 ≤ hH.eigenvalues idx * (star w ⬝ᵥ w).re := by
    simpa [Complex.mul_re, hw_pos.2] using hw_psd.1
  exact nonneg_of_mul_nonneg_left hre hw_pos.1

/-- Step up in `popcount` (`k ≤ p`): PSD on sector `p` implies PSD on sector `p + 1`. -/
lemma sectorBlock_posSemidef_step_up {k p : ℕ} (hkp : k ≤ p)
    {M : Matrix (Fin (2 ^ (2 * k))) (Fin (2 ^ (2 * k))) ℂ}
    (hHerm : M.IsHermitian) (hinv : IsSpinInvariant (2 * k) M)
    (hprev : (sectorBlock (2 * k) p M).PosSemidef) :
    (sectorBlock (2 * k) (p + 1) M).PosSemidef := by
  have hH : (sectorBlock (2 * k) (p + 1) M).IsHermitian := sectorBlock_isHermitian hHerm
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  intro idx
  let u : SectorIndex (2 * k) (p + 1) → ℂ := ⇑(hH.eigenvectorBasis idx)
  have hu_eig : sectorBlock (2 * k) (p + 1) M *ᵥ u = (hH.eigenvalues idx : ℂ) • u := by
    simpa [u, RCLike.ofReal_real_eq_id] using hH.mulVec_eigenvectorBasis idx
  have hu_ne : u ≠ 0 := by
    intro h0
    have hnorm : ‖hH.eigenvectorBasis idx‖ = 1 := hH.eigenvectorBasis.orthonormal.1 idx
    have hzero : hH.eigenvectorBasis idx = 0 := by
      ext i; exact congr_fun h0 i
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  let v : Fin (2 ^ (2 * k)) → ℂ := extendSector (2 * k) (p + 1) u
  have hv_ne : v ≠ 0 := by
    intro h0
    apply hu_ne
    ext s
    have := congr_fun h0 s.val
    simpa [v, extendSector, s.property] using this
  have hv_supp : ∀ s, popcount (2 * k) s ≠ p + 1 → v s = 0 := fun s hs => by
    simp [v, extendSector, hs]
  have hv_eig : M *ᵥ v = (hH.eigenvalues idx : ℂ) • v := by
    rw [show v = extendSector (2 * k) (p + 1) u from rfl,
        mulVec_extendSector_eq hinv.comm_sz, hu_eig]
    ext s; simp only [extendSector, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
  have hv_sz : totalSz (2 * k) *ᵥ v = (((k : ℂ) - ((p + 1 : ℕ) : ℂ))) • v := by
    have h1 := totalSz_mulVec_extendSector (n := 2 * k) u
    have hcast : (((2 * k : ℕ) : ℂ) / 2 - ((p + 1 : ℕ) : ℂ)) = (k : ℂ) - ((p + 1 : ℕ) : ℂ) := by
      push_cast; ring
    simpa [v, hcast] using h1
  let w : Fin (2 ^ (2 * k)) → ℂ := totalSp (2 * k) *ᵥ v
  have hw_supp : ∀ s, popcount (2 * k) s ≠ p → w s = 0 :=
    totalSp_mulVec_support hv_supp
  have hw_eig : M *ᵥ w = (hH.eigenvalues idx : ℂ) • w := by
    calc M *ᵥ (totalSp (2 * k) *ᵥ v)
        = (M * totalSp (2 * k)) *ᵥ v := by rw [mulVec_mulVec]
      _ = (totalSp (2 * k) * M) *ᵥ v := by rw [hinv.comm_sp]
      _ = totalSp (2 * k) *ᵥ (M *ᵥ v) := by rw [mulVec_mulVec]
      _ = totalSp (2 * k) *ᵥ ((hH.eigenvalues idx : ℂ) • v) := by rw [hv_eig]
      _ = (hH.eigenvalues idx : ℂ) • w := by rw [mulVec_smul]
  -- Compute `‖w‖² = ‖S^- v‖² + 2(p + 1 - k) ‖v‖² > 0`
  have hw_norm_eq :
      star w ⬝ᵥ w =
        star (totalSm (2 * k) *ᵥ v) ⬝ᵥ (totalSm (2 * k) *ᵥ v) +
        (2 * (((p + 1 : ℕ) : ℂ) - (k : ℂ))) * (star v ⬝ᵥ v) := by
    have hcomm := comm_totalSp_totalSm (2 * k)
    have hsm_sp : totalSm (2 * k) * totalSp (2 * k) =
        totalSp (2 * k) * totalSm (2 * k) - (2 : ℂ) • totalSz (2 * k) := by
      calc totalSm (2 * k) * totalSp (2 * k)
          = totalSp (2 * k) * totalSm (2 * k) -
            (totalSp (2 * k) * totalSm (2 * k) - totalSm (2 * k) * totalSp (2 * k)) := by abel
        _ = totalSp (2 * k) * totalSm (2 * k) - (2 : ℂ) • totalSz (2 * k) := by rw [hcomm]
    calc star w ⬝ᵥ w
        = star v ⬝ᵥ ((totalSp (2 * k))ᴴ *ᵥ (totalSp (2 * k) *ᵥ v)) :=
            star_mulVec_dotProduct _ _ _
      _ = star v ⬝ᵥ ((totalSm (2 * k) * totalSp (2 * k)) *ᵥ v) := by
            rw [totalSp_conjTranspose, mulVec_mulVec]
      _ = star v ⬝ᵥ ((totalSp (2 * k) * totalSm (2 * k) - (2 : ℂ) • totalSz (2 * k)) *ᵥ v) := by
            rw [hsm_sp]
      _ = star v ⬝ᵥ ((totalSp (2 * k) * totalSm (2 * k)) *ᵥ v) -
          star v ⬝ᵥ (((2 : ℂ) • totalSz (2 * k)) *ᵥ v) := by
            rw [sub_mulVec, dotProduct_sub]
      _ = star (totalSm (2 * k) *ᵥ v) ⬝ᵥ (totalSm (2 * k) *ᵥ v) +
          (2 * (((p + 1 : ℕ) : ℂ) - (k : ℂ))) * (star v ⬝ᵥ v) := by
            have hfirst : star v ⬝ᵥ ((totalSp (2 * k) * totalSm (2 * k)) *ᵥ v) =
                star (totalSm (2 * k) *ᵥ v) ⬝ᵥ (totalSm (2 * k) *ᵥ v) := by
              rw [← mulVec_mulVec, ← totalSm_conjTranspose, ← star_mulVec_dotProduct]
            rw [hfirst, smul_mulVec, hv_sz, smul_smul, dotProduct_smul, smul_eq_mul]
            ring
  have hw_pos : (0 : ℝ) < (star w ⬝ᵥ w).re ∧ (star w ⬝ᵥ w).im = 0 := by
    obtain ⟨hv_re, hv_im⟩ := star_dotProduct_self_pos_of_ne_zero hv_ne
    have hsm_nonneg := star_dotProduct_self_nonneg (totalSm (2 * k) *ᵥ v)
    rw [Complex.le_def] at hsm_nonneg
    have hpk : (0 : ℝ) < 2 * ((((p + 1 : ℕ) : ℝ)) - (k : ℝ)) := by
      have : (k : ℝ) < ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k < p + 1)
      linarith
    rw [hw_norm_eq]
    have h2pk : (2 * (((p + 1 : ℕ) : ℂ) - (k : ℂ))) =
        ((2 * ((((p + 1 : ℕ) : ℝ)) - (k : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h2pk]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, hv_im, mul_zero]
    simp only [Complex.zero_re, Complex.zero_im] at hsm_nonneg
    exact ⟨by nlinarith [hsm_nonneg.1], by linarith [hsm_nonneg.2]⟩
  have hw_psd : (0 : ℂ) ≤ star w ⬝ᵥ (M *ᵥ w) := by
    rw [dotProduct_extendSector_eq hw_supp M]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hprev).2 (restrictSector (2 * k) p w)
  rw [hw_eig, dotProduct_smul, smul_eq_mul, Complex.le_def] at hw_psd
  have hre : 0 ≤ hH.eigenvalues idx * (star w ⬝ᵥ w).re := by
    simpa [Complex.mul_re, hw_pos.2] using hw_psd.1
  exact nonneg_of_mul_nonneg_left hre hw_pos.1

/-- **Main `S^z = 0` reduction theorem**: for even `n = 2k`, a Hermitian `su(2)`-invariant
    operator `M` is positive semidefinite on the full Hilbert space `(ℂ²)^{⊗ 2k}` if its
    restriction to the `S^z = 0` sector (`popcount = k`) is positive semidefinite. -/
theorem posSemidef_of_spinInvariant_zeroSector {k : ℕ}
    {M : Matrix (Fin (2 ^ (2 * k))) (Fin (2 ^ (2 * k))) ℂ}
    (hHerm : M.IsHermitian) (hinv : IsSpinInvariant (2 * k) M)
    (hzero : (sectorBlock (2 * k) k M).PosSemidef) : M.PosSemidef := by
  refine posSemidef_of_forall_sectorBlock hHerm hinv.comm_sz fun p _ => ?_
  by_cases hpk : p ≤ k
  · -- Induction on `d = k - p`
    have hdown : ∀ d : ℕ, d ≤ k → (sectorBlock (2 * k) (k - d) M).PosSemidef := by
      intro d
      induction d with
      | zero => intro _; simpa using hzero
      | succ d ih =>
          intro hd
          have hlt : k - (d + 1) < k := by omega
          have hsucc : k - (d + 1) + 1 = k - d := by omega
          have hprev := ih (by omega)
          rw [← hsucc] at hprev
          exact sectorBlock_posSemidef_step_down hlt hHerm hinv hprev
    have hp_eq : k - (k - p) = p := by omega
    rw [← hp_eq]
    exact hdown (k - p) (by omega)
  · -- Induction on `d = p - k`
    have hup : ∀ d : ℕ, (sectorBlock (2 * k) (k + d) M).PosSemidef := by
      intro d
      induction d with
      | zero => simpa using hzero
      | succ d ih =>
          exact sectorBlock_posSemidef_step_up (Nat.le_add_right k d) hHerm hinv ih
    have hp_eq : k + (p - k) = p := by omega
    rw [← hp_eq]
    exact hup (p - k)

/-- **Zero-sector injectivity theorem**: for even `n = 2k`, ANY `su(2)`-invariant operator `A`
    (not necessarily Hermitian) that vanishes on the `S^z = 0` sector is identically zero on
    the entire space `(ℂ²)^{⊗ 2k}`! -/
theorem eq_zero_of_spinInvariant_zeroSector {k : ℕ}
    {A : Matrix (Fin (2 ^ (2 * k))) (Fin (2 ^ (2 * k))) ℂ}
    (hinv : IsSpinInvariant (2 * k) A)
    (hzero : sectorBlock (2 * k) k A = 0) : A = 0 := by
  have hB_inv : IsSpinInvariant (2 * k) (-(Aᴴ * A)) := by
    simpa using ((hinv.conjTranspose).mul hinv).smul (-1)
  have hB_herm : (-(Aᴴ * A)).IsHermitian := by
    rw [IsHermitian, conjTranspose_neg, conjTranspose_mul, conjTranspose_conjTranspose]
  have hB_zero : sectorBlock (2 * k) k (-(Aᴴ * A)) = 0 := by
    have h1 : sectorBlock (2 * k) k (Aᴴ * A) =
        sectorBlock (2 * k) k Aᴴ * sectorBlock (2 * k) k A :=
      sectorBlock_mul hinv.conjTranspose.comm_sz
    rw [hzero, mul_zero] at h1
    ext r c
    have h2 := congr_fun (congr_fun h1 r) c
    simp only [sectorBlock, submatrix_apply, Matrix.neg_apply, Matrix.zero_apply] at h2 ⊢
    rw [h2, neg_zero]
  have hB_psd : (-(Aᴴ * A)).PosSemidef := by
    refine posSemidef_of_spinInvariant_zeroSector hB_herm hB_inv ?_
    rw [hB_zero]
    exact Matrix.PosSemidef.zero
  -- For every vector `x`, `-(‖A x‖²) ≥ 0` so `A x = 0`, hence `A = 0`!
  ext r c
  let e : Fin (2 ^ (2 * k)) → ℂ := Pi.single c 1
  have hneg := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB_psd).2 e
  have hpos := star_dotProduct_self_nonneg (A *ᵥ e)
  have hneg_eq : star e ⬝ᵥ ((-(Aᴴ * A)) *ᵥ e) = -(star (A *ᵥ e) ⬝ᵥ (A *ᵥ e)) := by
    rw [neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ← star_mulVec_dotProduct]
  rw [hneg_eq] at hneg
  have h0 : star (A *ᵥ e) ⬝ᵥ (A *ᵥ e) = 0 := le_antisymm (neg_nonneg.mp hneg) hpos
  have hAe : A *ᵥ e = 0 := by
    by_contra hne
    have hgt := (star_dotProduct_self_pos_of_ne_zero hne).1
    rw [h0, Complex.zero_re] at hgt
    exact lt_irrefl 0 hgt
  have hrc := congr_fun hAe r
  simpa [e, mulVec, dotProduct, Pi.single_apply] using hrc

/-! ### Subspace / Orbit-Basis PSD Reduction -/

/-- If `P` is a Hermitian projector commuting with `S^z`, and `B` has columns spanning
    `ran(P|_{sector k})`, then PSD of `Bᴴ (M|_{sector k}) B` implies PSD of
    `(P M P)|_{sector k}`. -/
theorem sectorBlock_posSemidef_of_basis {n k d : ℕ}
    {M P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hMHerm : M.IsHermitian) (hPHerm : P.IsHermitian)
    (hMsz : M * totalSz n = totalSz n * M) (hPsz : P * totalSz n = totalSz n * P)
    (B : Matrix (SectorIndex n k) (Fin d) ℂ)
    (hspan : ∀ x : SectorIndex n k → ℂ, ∃ c : Fin d → ℂ, sectorBlock n k P *ᵥ x = B *ᵥ c)
    (hred : (Bᴴ * sectorBlock n k M * B).PosSemidef) :
    (sectorBlock n k (P * M * P)).PosSemidef := by
  have hPMP_herm : (P * M * P).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hPHerm.eq, hMHerm.eq, Matrix.mul_assoc]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨sectorBlock_isHermitian hPMP_herm, fun x => ?_⟩
  have hblk : sectorBlock n k (P * M * P) =
      sectorBlock n k P * sectorBlock n k M * sectorBlock n k P := by
    rw [sectorBlock_mul (by rw [Matrix.mul_assoc, hMsz, ← Matrix.mul_assoc, hPsz, Matrix.mul_assoc]),
        sectorBlock_mul hPsz]
  obtain ⟨c, hc⟩ := hspan x
  have hPh : (sectorBlock n k P)ᴴ = sectorBlock n k P := (sectorBlock_isHermitian hPHerm).eq
  calc (0 : ℂ) ≤ star c ⬝ᵥ ((Bᴴ * sectorBlock n k M * B) *ᵥ c) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hred).2 c
    _ = star (B *ᵥ c) ⬝ᵥ (sectorBlock n k M *ᵥ (B *ᵥ c)) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← star_mulVec_dotProduct]
    _ = star (sectorBlock n k P *ᵥ x) ⬝ᵥ (sectorBlock n k M *ᵥ (sectorBlock n k P *ᵥ x)) := by
        rw [hc]
    _ = star x ⬝ᵥ ((sectorBlock n k P)ᴴ *ᵥ (sectorBlock n k M *ᵥ (sectorBlock n k P *ᵥ x))) := by
        rw [star_mulVec_dotProduct]
    _ = star x ⬝ᵥ (sectorBlock n k (P * M * P) *ᵥ x) := by
        rw [hPh, hblk, mulVec_mulVec, mulVec_mulVec]

/-! ### Tensor Embedding `M ↦ M ⊗ I_d` from 6 Qubits to 8 Qubits -/

/-- Low 6 bits of an 8-qubit basis state `s : Fin 256`. -/
def low6 (s : Fin (2 ^ 8)) : Fin (2 ^ 6) :=
  ⟨s.val % 64, Nat.mod_lt _ (by omega)⟩

/-- High 2 bits of an 8-qubit basis state `s : Fin 256` (qubits 6 and 7). -/
def high2 (s : Fin (2 ^ 8)) : Fin 4 :=
  ⟨s.val / 64, by have := s.isLt; omega⟩

/-- Combine high 2 bits and low 6 bits into an 8-qubit basis state. -/
def join26 (hi : Fin 4) (lo : Fin (2 ^ 6)) : Fin (2 ^ 8) :=
  ⟨hi.val * 64 + lo.val, by have := hi.isLt; have := lo.isLt; omega⟩

@[simp] lemma low6_join26 (hi : Fin 4) (lo : Fin (2 ^ 6)) : low6 (join26 hi lo) = lo := by
  apply Fin.ext; simp only [low6, join26]; have := lo.isLt; omega

@[simp] lemma high2_join26 (hi : Fin 4) (lo : Fin (2 ^ 6)) : high2 (join26 hi lo) = hi := by
  apply Fin.ext; simp only [high2, join26]; have := lo.isLt; omega

@[simp] lemma join26_high2_low6 (s : Fin (2 ^ 8)) : join26 (high2 s) (low6 s) = s := by
  apply Fin.ext; simp only [join26, high2, low6]; omega

/-- Embed a 6-qubit operator `M` onto sites `0..5` of an 8-qubit system (`M ⊗ I_{67}`). -/
def embedLeft6 (M : Matrix (Fin (2 ^ 6)) (Fin (2 ^ 6)) ℂ) :
    Matrix (Fin (2 ^ 8)) (Fin (2 ^ 8)) ℂ :=
  Matrix.of fun r c => if high2 r = high2 c then M (low6 r) (low6 c) else 0

lemma embedLeft6_one : embedLeft6 (1 : Matrix (Fin (2 ^ 6)) (Fin (2 ^ 6)) ℂ) = 1 := by
  ext r c
  simp only [embedLeft6, of_apply, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc; simp
  · by_cases hh : high2 r = high2 c
    · have hl : low6 r ≠ low6 c := by
        intro hl; apply hrc
        rw [← join26_high2_low6 r, ← join26_high2_low6 c, hh, hl]
      simp [hh, hl, hrc]
    · simp [hh, hrc]

lemma embedLeft6_add (A B : Matrix (Fin (2 ^ 6)) (Fin (2 ^ 6)) ℂ) :
    embedLeft6 (A + B) = embedLeft6 A + embedLeft6 B := by
  ext r c
  simp only [embedLeft6, Matrix.add_apply, of_apply]
  split_ifs <;> simp

lemma embedLeft6_sub (A B : Matrix (Fin (2 ^ 6)) (Fin (2 ^ 6)) ℂ) :
    embedLeft6 (A - B) = embedLeft6 A - embedLeft6 B := by
  ext r c
  simp only [embedLeft6, Matrix.sub_apply, of_apply]
  split_ifs <;> simp

lemma embedLeft6_smul (a : ℂ) (A : Matrix (Fin (2 ^ 6)) (Fin (2 ^ 6)) ℂ) :
    embedLeft6 (a • A) = a • embedLeft6 A := by
  ext r c
  simp only [embedLeft6, Matrix.smul_apply, of_apply, smul_eq_mul]
  split_ifs <;> simp

lemma embedLeft6_conjTranspose (A : Matrix (Fin (2 ^ 6)) (Fin (2 ^ 6)) ℂ) :
    embedLeft6 Aᴴ = (embedLeft6 A)ᴴ := by
  ext r c
  simp only [embedLeft6, conjTranspose_apply, of_apply]
  by_cases h : high2 r = high2 c
  · have h' : high2 c = high2 r := h.symm
    rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim), ite_eq_left_iff.mpr (fun hn => (hn h').elim)]
  · have h' : high2 c ≠ high2 r := Ne.symm h
    rw [ite_eq_right_iff.mpr (fun hp => (h hp).elim), ite_eq_right_iff.mpr (fun hp => (h' hp).elim),
        star_zero]

lemma embedLeft6_mul (A B : Matrix (Fin (2 ^ 6)) (Fin (2 ^ 6)) ℂ) :
    embedLeft6 (A * B) = embedLeft6 A * embedLeft6 B := by
  ext r c
  rw [Matrix.mul_apply]
  simp only [embedLeft6, of_apply, Matrix.mul_apply]
  by_cases hh : high2 r = high2 c
  · rw [if_pos hh]
    have hsub3 :
        (∑ k : Fin (2 ^ 8),
          (if high2 r = high2 k then A (low6 r) (low6 k) else 0) *
          (if high2 k = high2 c then B (low6 k) (low6 c) else 0)) =
        ∑ k ∈ Finset.univ.filter (fun s : Fin (2 ^ 8) => high2 s = high2 r),
          A (low6 r) (low6 k) * B (low6 k) (low6 c) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun s : Fin (2 ^ 8) => high2 s = high2 r) Finset.univ)]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkr : high2 k = high2 r := (Finset.mem_filter.mp hk).2
        have hkc : high2 k = high2 c := hkr.trans hh
        rw [if_pos hkr.symm, if_pos hkc]
      · intro k _ hk
        have hkr : high2 k ≠ high2 r := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [if_neg hkr.symm, zero_mul]
    rw [hsub3]
    refine Finset.sum_bij (fun (l : Fin (2 ^ 6)) _ => join26 (high2 r) l)
      (fun l _ => by simp)
      (fun l₁ _ l₂ _ h => by have := congrArg low6 h; simpa using this)
      (fun k hk => ⟨low6 k, Finset.mem_univ _, by
        have hkr : high2 k = high2 r := (Finset.mem_filter.mp hk).2
        rw [← hkr, join26_high2_low6]⟩)
      (fun l _ => by simp)
  · rw [if_neg hh]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : high2 r = high2 k
    · have h2 : high2 k ≠ high2 c := fun h => hh (h1.trans h)
      simp [h2]
    · simp [h1]

lemma testBit_low6 (s : Fin (2 ^ 8)) {k : ℕ} (hk : k < 6) :
    (low6 s).val.testBit k = s.val.testBit k := by
  show (s.val % 2 ^ 6).testBit k = s.val.testBit k
  rw [Nat.testBit_mod_two_pow]
  simp [hk]

lemma embedLeft6_swapOp (i j : Fin 6) :
    embedLeft6 (swapOp 6 i j) = swapOp 8 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
  have hiff : ∀ (r c : Fin (2 ^ 8)),
      (high2 r = high2 c ∧ low6 r = bitSwap 6 i j (low6 c)) ↔
        r = bitSwap 8 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ c := by
    intro r c
    constructor
    · rintro ⟨hh, hl⟩
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro k
      by_cases hk : k < 6
      · rw [← testBit_low6 r hk, hl, bitSwap_testBit, bitSwap_testBit]
        simp only [testBit_low6 c i.isLt, testBit_low6 c j.isLt, testBit_low6 c hk]
      · have hki : k ≠ i.val := by omega
        have hkj : k ≠ j.val := by omega
        rw [bitSwap_testBit, if_neg hki, if_neg hkj]
        have hr_div : r.val / 2 ^ 6 = c.val / 2 ^ 6 := congrArg (Fin.val : Fin 4 → ℕ) hh
        have htb : ∀ x : ℕ, x.testBit k = (x / 2 ^ 6).testBit (k - 6) := by
          intro x
          rw [Nat.testBit_div_two_pow]
          congr 1; omega
        rw [htb r.val, htb c.val, hr_div]
    · intro hrc
      subst hrc
      constructor
      · apply Fin.ext
        show (bitSwap 8 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ c).val / 2 ^ 6 = c.val / 2 ^ 6
        apply Nat.eq_of_testBit_eq
        intro m
        rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, bitSwap_testBit]
        have h1 : m + 6 ≠ i.val := by omega
        have h2 : m + 6 ≠ j.val := by omega
        simp [h1, h2]
      · apply Fin.ext
        apply Nat.eq_of_testBit_eq
        intro k
        by_cases hk : k < 6
        · rw [testBit_low6 _ hk, bitSwap_testBit, bitSwap_testBit]
          simp only [testBit_low6 c i.isLt, testBit_low6 c j.isLt, testBit_low6 c hk]
        · have hlt1 : (low6 (bitSwap 8 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ c)).val < 2 ^ k :=
            lt_of_lt_of_le (low6 _).isLt (Nat.pow_le_pow_right (by omega) (by omega))
          have hlt2 : (bitSwap 6 i j (low6 c)).val < 2 ^ k :=
            lt_of_lt_of_le (bitSwap 6 i j (low6 c)).isLt (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
  ext r c
  simp only [embedLeft6, swapOp, of_apply]
  by_cases h : high2 r = high2 c
  · rw [if_pos h]
    by_cases hl : low6 r = bitSwap 6 i j (low6 c)
    · rw [if_pos hl, if_pos ((hiff r c).mp ⟨h, hl⟩)]
    · have hr : r ≠ bitSwap 8 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ c :=
        fun heq => hl ((hiff r c).mpr heq).2
      rw [if_neg hl, if_neg hr]
  · have hr : r ≠ bitSwap 8 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ c :=
      fun heq => h ((hiff r c).mpr heq).1
    rw [if_neg h, if_neg hr]

lemma embedLeft6_heisenberg (i j : Fin 6) (hij : i ≠ j) :
    embedLeft6 (heisenberg 6 i j) = heisenberg 8 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ := by
  have hij8 : (⟨i.val, by omega⟩ : Fin 8) ≠ ⟨j.val, by omega⟩ :=
    fun h => hij (Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) h))
  rw [heisenberg_eq_two_swap_sub_one 6 hij, heisenberg_eq_two_swap_sub_one 8 hij8,
      embedLeft6_sub, embedLeft6_smul, embedLeft6_swapOp, embedLeft6_one]

lemma embedLeft6_comm_swap67 (M : Matrix (Fin (2 ^ 6)) (Fin (2 ^ 6)) ℂ) :
    embedLeft6 M * swapOp 8 6 7 = swapOp 8 6 7 * embedLeft6 M := by
  have hact : ∀ (hi : Fin 4) (lo : Fin (2 ^ 6)),
      bitSwap 8 6 7 (join26 hi lo) =
        join26 (if hi = 1 then 2 else if hi = 2 then 1 else hi) lo := by decide
  have hlow : ∀ s : Fin (2 ^ 8), low6 (bitSwap 8 6 7 s) = low6 s := fun s => by
    nth_rw 1 [← join26_high2_low6 s]; rw [hact, low6_join26]
  have hhi : ∀ s : Fin (2 ^ 8),
      high2 (bitSwap 8 6 7 s) =
        if high2 s = 1 then 2 else if high2 s = 2 then 1 else high2 s := fun s => by
    nth_rw 1 [← join26_high2_low6 s]; rw [hact, high2_join26]
  have hhigh_iff : ∀ r c : Fin (2 ^ 8),
      high2 r = high2 (bitSwap 8 6 7 c) ↔ high2 (bitSwap 8 6 7 r) = high2 c := fun r c => by
    rw [hhi c, hhi r]
    generalize high2 r = a
    generalize high2 c = b
    fin_cases a <;> fin_cases b <;> decide
  ext r c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [embedLeft6, swapOp, of_apply]
  rw [Finset.sum_eq_single (bitSwap 8 6 7 c)]
  · rw [Finset.sum_eq_single (bitSwap 8 6 7 r)]
    · rw [bitSwap_bitSwap]
      simp only [↓reduceIte, mul_one, one_mul, hlow]
      by_cases h : high2 r = high2 (bitSwap 8 6 7 c)
      · rw [if_pos h, if_pos ((hhigh_iff r c).mp h)]
      · have h' : high2 (bitSwap 8 6 7 r) ≠ high2 c := fun heq => h ((hhigh_iff r c).mpr heq)
        rw [if_neg h, if_neg h']
    · intro k _ hk
      have : r ≠ bitSwap 8 6 7 k := fun heq => hk ((bitSwap_eq_iff 8 6 7 r k).mp heq)
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Attachment interaction `V = h_{46} + h_{47}` annihilates the rung singlet `P_{67}`:
    `(h_{46} + h_{47}) P_{67} = 0`. -/
theorem attachment_mul_singletProj_eq_zero :
    (heisenberg 8 4 6 + heisenberg 8 4 7) * singletProj 8 6 7 = 0 := by
  have h46 : (4 : Fin 8) ≠ 6 := by decide
  have h47 : (4 : Fin 8) ≠ 7 := by decide
  rw [heisenberg_eq_two_swap_sub_one 8 h46, heisenberg_eq_two_swap_sub_one 8 h47, singletProj]
  rw [Matrix.mul_smul]
  suffices h : ((2 : ℂ) • swapOp 8 4 6 - 1 + ((2 : ℂ) • swapOp 8 4 7 - 1)) * (1 - swapOp 8 6 7) = 0 by
    rw [h, smul_zero]
  -- Equivalently `(S_{46} + S_{47} - I) * (I - S_{67}) = 0`, which holds on every basis state!
  have hcore : (swapOp 8 4 6 + swapOp 8 4 7 - 1) * (1 - swapOp 8 6 7) = 0 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, swapOp, of_apply]
    have hsplit : ∀ f : Fin (2 ^ 8) → ℂ,
        (∑ k : Fin (2 ^ 8), f k * ((if k = c then (1 : ℂ) else 0) - if k = bitSwap 8 6 7 c then 1 else 0)) =
        f c - f (bitSwap 8 6 7 c) := by
      intro f
      simp only [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single c]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single (bitSwap 8 6 7 c)]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsplit]
    -- Case split on the 3 bits (4, 6, 7) of `c`
    by_cases h67 : c.val.testBit 6 = c.val.testBit 7
    · have hfix : bitSwap 8 6 7 c = c := by simp [bitSwap, h67]
      rw [hfix]; ring
    · by_cases h46 : c.val.testBit 4 = c.val.testBit 6
      · have hs46 : bitSwap 8 4 6 c = c := by simp [bitSwap, h46]
        have hs46_67 : bitSwap 8 4 6 (bitSwap 8 6 7 c) = bitSwap 8 4 7 c := by
          apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
          simp only [bitSwap_testBit]
          by_cases hk4 : k = 4
          · subst hk4; simp
          · by_cases hk6 : k = 6
            · subst hk6; simp [h46]
            · by_cases hk7 : k = 7
              · subst hk7; simp [h46]
              · simp [hk4, hk6, hk7]
        have hs47_67 : bitSwap 8 4 7 (bitSwap 8 6 7 c) = bitSwap 8 6 7 c := by
          apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
          simp only [bitSwap_testBit]
          by_cases hk4 : k = 4
          · subst hk4; simp [h46]
          · by_cases hk7 : k = 7
            · subst hk7; simp [h46]
            · simp [hk4, hk7]
        rw [hs46, hs46_67, hs47_67]; ring
      · have h47 : c.val.testBit 4 = c.val.testBit 7 := by
          cases h4 : c.val.testBit 4 <;> cases h6 : c.val.testBit 6 <;>
          cases h7 : c.val.testBit 7 <;> simp_all
        have hs47 : bitSwap 8 4 7 c = c := by simp [bitSwap, h47]
        have hs47_67 : bitSwap 8 4 7 (bitSwap 8 6 7 c) = bitSwap 8 4 6 c := by
          apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
          simp only [bitSwap_testBit]
          by_cases hk4 : k = 4
          · subst hk4; simp
          · by_cases hk7 : k = 7
            · subst hk7; simp [h47]
            · by_cases hk6 : k = 6
              · subst hk6; simp [h47]
              · simp [hk4, hk6, hk7]
        have hs46_67 : bitSwap 8 4 6 (bitSwap 8 6 7 c) = bitSwap 8 6 7 c := by
          apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
          simp only [bitSwap_testBit]
          by_cases hk4 : k = 4
          · subst hk4; simp [h47]
          · by_cases hk6 : k = 6
            · subst hk6; simp [h47]
            · simp [hk4, hk6]
        rw [hs47, hs47_67, hs46_67]; ring
  have h2 : ((2 : ℂ) • swapOp 8 4 6 - 1 + ((2 : ℂ) • swapOp 8 4 7 - 1)) =
      (2 : ℂ) • (swapOp 8 4 6 + swapOp 8 4 7 - 1) := by
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [h2, Matrix.smul_mul, hcore, smul_zero]

/-- If `M` is PSD on 6 qubits, then `(embedLeft6 M) * singletProj 8 6 7` is PSD on 8 qubits. -/
theorem embedLeft6_mul_singletProj_posSemidef {M : Matrix (Fin (2 ^ 6)) (Fin (2 ^ 6)) ℂ}
    (hM : M.PosSemidef) : (embedLeft6 M * singletProj 8 6 7).PosSemidef := by
  have hP_herm : (singletProj 8 6 7).IsHermitian := by
    rw [singletProj, IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
        (swapOp_isHermitian 8 6 7).eq]
    have : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [RCLike.star_def, map_inv₀, map_ofNat]
    rw [this]
  have hcomm : embedLeft6 M * singletProj 8 6 7 = singletProj 8 6 7 * embedLeft6 M := by
    rw [singletProj, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_one, one_mul,
        embedLeft6_comm_swap67]
  have hHerm : (embedLeft6 M * singletProj 8 6 7).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, hP_herm.eq, ← embedLeft6_conjTranspose, hM.1.eq, ← hcomm]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x => ?_⟩
  -- For any `x : Fin 256 → ℂ`, define `y : Fin 64 → ℂ` by `y s = x(64 + s) - x(128 + s)`.
  -- Then `xᴴ (embedLeft6 M * singletProj 8 6 7) x = (1/2) * yᴴ M y ≥ 0`!
  let y : Fin (2 ^ 6) → ℂ := fun l => x (join26 1 l) - x (join26 2 l)
  have hid : star x ⬝ᵥ ((embedLeft6 M * singletProj 8 6 7) *ᵥ x) =
      ((2 : ℂ)⁻¹) * (star y ⬝ᵥ (M *ᵥ y)) := by
    -- Compute `(singletProj 8 6 7 *ᵥ x)` explicitly at each `join26 hi lo`
    have hPx : ∀ (hi : Fin 4) (lo : Fin (2 ^ 6)),
        (singletProj 8 6 7 *ᵥ x) (join26 hi lo) =
          if hi = 1 then ((2 : ℂ)⁻¹) * y lo
          else if hi = 2 then -(((2 : ℂ)⁻¹) * y lo)
          else 0 := by
      intro hi lo
      simp only [singletProj, smul_mulVec, Pi.smul_apply, smul_eq_mul, sub_mulVec, one_mulVec,
        Pi.sub_apply]
      have hsw : (swapOp 8 6 7 *ᵥ x) (join26 hi lo) = x (bitSwap 8 6 7 (join26 hi lo)) := by
        simp only [mulVec, dotProduct, swapOp, of_apply]
        rw [Finset.sum_eq_single (bitSwap 8 6 7 (join26 hi lo))]
        · simp
        · intro c _ hc
          have : join26 hi lo ≠ bitSwap 8 6 7 c := fun h => hc ((bitSwap_eq_iff 8 6 7 _ _).mp h)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsw]
      have hact : ∀ (hi : Fin 4) (lo : Fin (2 ^ 6)),
          bitSwap 8 6 7 (join26 hi lo) =
            join26 (if hi = 1 then 2 else if hi = 2 then 1 else hi) lo := by decide
      rw [hact]
      fin_cases hi <;> simp [y] <;> ring
    -- Now expand `star x ⬝ᵥ (embedLeft6 M *ᵥ (singletProj 8 6 7 *ᵥ x))` by summing over `hi : Fin 4`, `lo : Fin 64`
    rw [← mulVec_mulVec]
    have hreidx : ∀ f : Fin (2 ^ 8) → ℂ,
        (∑ s : Fin (2 ^ 8), f s) = ∑ hi : Fin 4, ∑ lo : Fin (2 ^ 6), f (join26 hi lo) := by
      intro f
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij (fun s _ => (high2 s, low6 s))
        (fun _ _ => Finset.mem_univ _)
        (fun s₁ _ s₂ _ h => by
          have h1 : high2 s₁ = high2 s₂ := congrArg Prod.fst h
          have h2 : low6 s₁ = low6 s₂ := congrArg Prod.snd h
          rw [← join26_high2_low6 s₁, ← join26_high2_low6 s₂, h1, h2])
        (fun p _ => ⟨join26 p.1 p.2, Finset.mem_univ _, by simp⟩)
        (fun s _ => by simp)
    simp only [dotProduct, Pi.star_apply]
    rw [hreidx]
    have hinner : ∀ (hi : Fin 4) (lo : Fin (2 ^ 6)),
        (embedLeft6 M *ᵥ (singletProj 8 6 7 *ᵥ x)) (join26 hi lo) =
          if hi = 1 then ((2 : ℂ)⁻¹) * (M *ᵥ y) lo
          else if hi = 2 then -(((2 : ℂ)⁻¹) * (M *ᵥ y) lo)
          else 0 := by
      intro hi lo
      rw [mulVec, dotProduct]
      rw [hreidx]
      simp only [embedLeft6, of_apply, high2_join26, low6_join26]
      rw [Finset.sum_eq_single hi]
      · simp only [↓reduceIte, hPx]
        split_ifs with h1 h2
        · simp only [mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
        · simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun c _ => by ring
        · simp
      · intro hi' _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner]
    rw [Fin.sum_univ_four]
    simp only [show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
      show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide, ↓reduceIte, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun lo _ => ?_
    simp only [y, star_sub]
    ring
  rw [hid]
  have hhalf : (0 : ℂ) ≤ ((2⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  simpa using mul_nonneg hhalf ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 y)

end
end QMC.Spin
