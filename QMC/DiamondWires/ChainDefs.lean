import QMC.DiamondWires.SpinCell
import QMC.DiamondWires.MatrixAnalysis

/-!
# Active Spin-1/2 – Spin-1 – Spin-1/2 Chain Definitions

Shared definitions of the active diamond-wire open chain `B_m` and ring `B_m^ring`
on `ChainIdx m := Fin m → CellIdx` (dimension `12^m`), together with their partition
functions `openPartFn m t = Y_m(t)` and `ringPartFn m hm t = Z_m(t)`.
-/

namespace QMC.DiamondWires

open Matrix BigOperators Finset
open scoped Kronecker

noncomputable section

/-- Index type of an `m`-cell active diamond wire (dimension `12^m`). -/
abbrev ChainIdx (m : ℕ) := Fin m → CellIdx

/-- Spin-1/2 component `s^α` (`α = 0: X, 1: Y, 2: Z`). -/
def spinHalfComp : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => spinHalfX
  | ⟨1, _⟩ => spinHalfY
  | ⟨2, _⟩ => spinHalfZ

lemma spinHalfComp_isHermitian (α : Fin 3) : (spinHalfComp α).IsHermitian := by
  fin_cases α
  · exact spinHalfX_isHermitian
  · exact spinHalfY_isHermitian
  · exact spinHalfZ_isHermitian

/-- Left-tip spin operator `a^α` on `CellIdx = Fin 2 × (Fin 3 × Fin 2)`. -/
def leftTipOp (α : Fin 3) : Matrix CellIdx CellIdx ℂ :=
  spinHalfComp α ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Right-tip spin operator `b^α` on `CellIdx = Fin 2 × (Fin 3 × Fin 2)`. -/
def rightTipOp (α : Fin 3) : Matrix CellIdx CellIdx ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ spinHalfComp α)

lemma leftTipOp_isHermitian (α : Fin 3) : (leftTipOp α).IsHermitian := by
  unfold leftTipOp
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    (spinHalfComp_isHermitian α).eq, Matrix.conjTranspose_one, Matrix.conjTranspose_one]

lemma rightTipOp_isHermitian (α : Fin 3) : (rightTipOp α).IsHermitian := by
  unfold rightTipOp
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    (spinHalfComp_isHermitian α).eq, Matrix.conjTranspose_one, Matrix.conjTranspose_one]

lemma rightTipOp_comm_leftTipOp (α β : Fin 3) :
    rightTipOp α * leftTipOp β = leftTipOp β * rightTipOp α := by
  unfold rightTipOp leftTipOp
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

lemma cellHam_isHermitian : cellHam.IsHermitian := by
  unfold cellHam
  have hterm : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 3) (Fin 3) ℂ)
      (C : Matrix (Fin 2) (Fin 2) ℂ),
      A.IsHermitian → B.IsHermitian → C.IsHermitian →
      (A ⊗ₖ (B ⊗ₖ C)).IsHermitian := fun A B C hA hB hC => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      hA.eq, hB.eq, hC.eq]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := Matrix.isHermitian_one
  exact ((((hterm _ _ _ spinHalfX_isHermitian spin1X_isHermitian h1).add
    (hterm _ _ _ spinHalfY_isHermitian spin1Y_isHermitian h1)).add
    (hterm _ _ _ spinHalfZ_isHermitian spin1Z_isHermitian h1)).add
    (((hterm _ _ _ h1 spin1X_isHermitian spinHalfX_isHermitian).add
    (hterm _ _ _ h1 spin1Y_isHermitian spinHalfY_isHermitian)).add
    (hterm _ _ _ h1 spin1Z_isHermitian spinHalfZ_isHermitian)))

/-- Single-cell operator `M` acting on cell `i : Fin m` of an `m`-cell chain. -/
def cellOpAt (m : ℕ) (i : Fin m) (M : Matrix CellIdx CellIdx ℂ) :
    Matrix (ChainIdx m) (ChainIdx m) ℂ :=
  Matrix.of fun r c => if ∀ j : Fin m, j ≠ i → r j = c j then M (r i) (c i) else 0

lemma cellOpAt_one (m : ℕ) (i : Fin m) :
    cellOpAt m i (1 : Matrix CellIdx CellIdx ℂ) = 1 := by
  ext r c
  simp only [cellOpAt, Matrix.of_apply, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc; simp
  · split_ifs with hall hri
    · exfalso; apply hrc; funext j
      by_cases hj : j = i
      · subst hj; exact hri
      · exact hall j hj
    · rfl
    · rfl

lemma cellOpAt_isHermitian {m : ℕ} {i : Fin m} {M : Matrix CellIdx CellIdx ℂ}
    (hM : M.IsHermitian) : (cellOpAt m i M).IsHermitian := by
  ext r c
  simp only [conjTranspose_apply, cellOpAt, Matrix.of_apply]
  have heq : (∀ j : Fin m, j ≠ i → c j = r j) ↔ (∀ j : Fin m, j ≠ i → r j = c j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  split_ifs with h1 h2 h2
  · exact congr_fun (congr_fun hM.eq (r i)) (c i)
  · exact absurd (heq.mp h1) h2
  · exact absurd (heq.mpr h2) h1
  · exact star_zero ℂ

lemma cellOpAt_mul_same (m : ℕ) (i : Fin m) (A B : Matrix CellIdx CellIdx ℂ) :
    cellOpAt m i A * cellOpAt m i B = cellOpAt m i (A * B) := by
  ext r c
  simp only [Matrix.mul_apply, cellOpAt, Matrix.of_apply]
  by_cases hall : ∀ j : Fin m, j ≠ i → r j = c j
  · rw [ite_eq_left hall]
    have hsplit : ∑ k : ChainIdx m,
        (if ∀ j, j ≠ i → r j = k j then A (r i) (k i) else 0) *
        (if ∀ j, j ≠ i → k j = c j then B (k i) (c i) else 0) =
        ∑ x : CellIdx, A (r i) x * B x (c i) := by
      let emb : CellIdx → ChainIdx m := fun x => Function.update r i x
      have hinj : Function.Injective emb := fun x y hxy => by
        have := congr_fun hxy i; simpa [emb] using this
      have himg : ∑ k ∈ Finset.univ.image emb,
          (if ∀ j, j ≠ i → r j = k j then A (r i) (k i) else 0) *
          (if ∀ j, j ≠ i → k j = c j then B (k i) (c i) else 0) =
          ∑ x : CellIdx, A (r i) x * B x (c i) := by
        rw [Finset.sum_image (by intro a _ b _ h; exact hinj h)]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : ∀ j, j ≠ i → r j = emb x j := fun j hj => by simp [emb, hj]
        have h2 : ∀ j, j ≠ i → emb x j = c j := fun j hj => by simp [emb, hj, hall j hj]
        rw [ite_eq_left h1, ite_eq_left h2]
        simp [emb]
      rw [← himg]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      by_cases h1 : ∀ j, j ≠ i → r j = k j
      · exfalso; apply hk
        refine Finset.mem_image.mpr ⟨k i, Finset.mem_univ _, ?_⟩
        funext j
        by_cases hj : j = i
        · subst hj; simp [emb]
        · simp [emb, hj, h1 j hj]
      · rw [ite_eq_right h1, zero_mul]
    exact hsplit
  · rw [ite_eq_right hall]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : ∀ j, j ≠ i → r j = k j
    · have h2 : ¬ ∀ j, j ≠ i → k j = c j := fun h2 => hall fun j hj => (h1 j hj).trans (h2 j hj)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

lemma cellOpAt_comm_ne {m : ℕ} {i j : Fin m} (hij : i ≠ j)
    (A B : Matrix CellIdx CellIdx ℂ) :
    cellOpAt m i A * cellOpAt m j B = cellOpAt m j B * cellOpAt m i A := by
  have hval : ∀ (p q : Fin m) (hpq : p ≠ q) (X Y : Matrix CellIdx CellIdx ℂ) (r c : ChainIdx m),
      (cellOpAt m p X * cellOpAt m q Y) r c =
        if ∀ t, t ≠ p → t ≠ q → r t = c t then X (r p) (c p) * Y (r q) (c q) else 0 := by
    intro p q hpq X Y r c
    simp only [Matrix.mul_apply, cellOpAt, Matrix.of_apply]
    let k0 : ChainIdx m := Function.update r p (c p)
    by_cases hall : ∀ t, t ≠ p → t ≠ q → r t = c t
    · rw [ite_eq_left hall]
      rw [Finset.sum_eq_single k0]
      · have h1 : ∀ t, t ≠ p → r t = k0 t := fun t ht => by simp [k0, ht]
        have h2 : ∀ t, t ≠ q → k0 t = c t := fun t ht => by
          by_cases htp : t = p
          · subst htp; simp [k0]
          · simp [k0, htp, hall t htp ht]
        have hk0p : k0 p = c p := by simp [k0]
        have hk0q : k0 q = r q := by simp [k0, hpq.symm]
        rw [ite_eq_left h1, ite_eq_left h2, hk0p, hk0q]
      · intro k _ hkne
        by_cases h1 : ∀ t, t ≠ p → r t = k t
        · have h2 : ¬ ∀ t, t ≠ q → k t = c t := by
            intro h2; apply hkne; funext t
            by_cases htp : t = p
            · subst htp; simp [k0]; exact h2 t hpq
            · simp [k0, htp, h1 t htp]
          rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hall]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : ∀ t, t ≠ p → r t = k t
      · have h2 : ¬ ∀ t, t ≠ q → k t = c t :=
          fun h2 => hall fun t htp htq => (h1 t htp).trans (h2 t htq)
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  ext r c
  rw [hval i j hij A B r c, hval j i hij.symm B A r c]
  have heq : (∀ t, t ≠ i → t ≠ j → r t = c t) ↔ (∀ t, t ≠ j → t ≠ i → r t = c t) :=
    ⟨fun h t h1 h2 => h t h2 h1, fun h t h1 h2 => h t h2 h1⟩
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (heq.mp h1) h2
  · exact absurd (heq.mpr h2) h1
  · rfl

/-- Connector Heisenberg bond `b_i · a_j` between right tip of cell `i` and left tip of cell `j`. -/
def chainConnector (m : ℕ) (i j : Fin m) : Matrix (ChainIdx m) (ChainIdx m) ℂ :=
  ∑ α : Fin 3, cellOpAt m i (rightTipOp α) * cellOpAt m j (leftTipOp α)

private lemma isHermitian_sum_finset {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (s : Finset ι) (f : ι → Matrix κ κ ℂ) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  ext r c
  simp only [conjTranspose_apply, Matrix.sum_apply, star_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact congr_fun (congr_fun (hf i hi).eq r) c

lemma chainConnector_isHermitian (m : ℕ) (i j : Fin m) :
    (chainConnector m i j).IsHermitian := by
  unfold chainConnector
  refine isHermitian_sum_finset _ _ fun α _ => ?_
  have h1 := cellOpAt_isHermitian (m := m) (i := i) (rightTipOp_isHermitian α)
  have h2 := cellOpAt_isHermitian (m := m) (i := j) (leftTipOp_isHermitian α)
  rw [Matrix.IsHermitian, conjTranspose_mul, h1.eq, h2.eq]
  by_cases hij : i = j
  · subst hij
    rw [cellOpAt_mul_same, cellOpAt_mul_same, rightTipOp_comm_leftTipOp]
  · exact (cellOpAt_comm_ne hij _ _).symm

/-- Open active diamond-wire Hamiltonian `B_m = ∑_{i=0}^{m-1} D_i·(a_i+b_i) + ∑_{i=0}^{m-2} b_i·a_{i+1}`. -/
def openChainHam (m : ℕ) : Matrix (ChainIdx m) (ChainIdx m) ℂ :=
  (∑ i : Fin m, cellOpAt m i cellHam) +
  ∑ i : Fin (m - 1), chainConnector m ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩

lemma openChainHam_isHermitian (m : ℕ) : (openChainHam m).IsHermitian := by
  unfold openChainHam
  exact (isHermitian_sum_finset _ _ fun i _ => cellOpAt_isHermitian cellHam_isHermitian).add
    (isHermitian_sum_finset _ _ fun i _ => chainConnector_isHermitian m _ _)

/-- Closed ring active diamond-wire Hamiltonian `B_m^ring = B_m + b_{m-1}·a_0` for `m ≥ 1`. -/
def ringChainHam (m : ℕ) (hm : 0 < m) : Matrix (ChainIdx m) (ChainIdx m) ℂ :=
  openChainHam m + chainConnector m ⟨m - 1, by omega⟩ ⟨0, hm⟩

lemma ringChainHam_isHermitian (m : ℕ) (hm : 0 < m) : (ringChainHam m hm).IsHermitian :=
  (openChainHam_isHermitian m).add (chainConnector_isHermitian m _ _)

/-- Open-chain partition function `Y_m(t) = Tr(exp(-t B_m))`. -/
def openPartFn (m : ℕ) (t : ℝ) : ℝ :=
  partFn (openChainHam_isHermitian m) t

/-- Ring partition function `Z_m(t) = Tr(exp(-t B_m^ring))`. -/
def ringPartFn (m : ℕ) (hm : 0 < m) (t : ℝ) : ℝ :=
  partFn (ringChainHam_isHermitian m hm) t

end

end QMC.DiamondWires
