import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
import QMC.Spin.Operators
import QMC.Preconditions.BDL

/-!
# Piddock–Montanaro [2017] & Piddock [2019] Perturbative Gadgets and 3-Spin DFS Encoding

Formalizes the core physical-operator and algebraic theorems underlying Piddock [2019, Theorem 4.16]
and Piddock–Montanaro [2017, arXiv:1506.04014]:

1. **Exact Basic Mediator-Pair Gadget (`pm_basic_gadget_opposite`, `pm_basic_gadget_same`)**
   on the full 4-qubit (`16 × 16`) Hilbert space `(ℂ²)^{⊗ 4}` (`α = β = γ = 1`):
   - Heavy term `H_0 = 2 (I - P_{23}) = (h_{23} + 3 I) / 2` on ancilla pair `(2, 3)` with
     ground projector `P = P_{23}`, excited projector `Q = Q_{23}`, and inverse `H_0⁻¹ = (1/2) Q_{23}`.
   - First-order vanishing: `P (λ h_{0,2} + μ h_{1,3}) P = 0` and `P (λ h_{0,2} + μ h_{1,2}) P = 0`.
   - Opposite ancillas (`V = λ h_{0,2} + μ h_{1,3}`):
     `- P V ((1/2) Q) V P = (-(3/2) (λ² + μ²) I + (λ μ) h_{0,1}) P` (positive `+h_{0,1}`!).
   - Same ancilla (`V = λ h_{0,2} + μ h_{1,2}`):
     `- P V ((1/2) Q) V P = (-(3/2) (λ² + μ²) I - (λ μ) h_{0,1}) P` (negative `-h_{0,1}` from
     purely positive physical bonds!).
2. **Exact Cubitt–Montanaro / Piddock 3-Spin Decoherence-Free Logical Qubit Encoding**
   on the full 3-qubit (`8 × 8`) Hilbert space `(ℂ²)^{⊗ 3}`:
   - `H_tri = h_{01} + h_{02} + h_{12}` has exact ground energy `-3` (4-dim spin-1/2 DFS) and
     excited energy `+3` (4-dim spin-3/2), spectral gap `6`!
   - Explicit orthonormal encoding isometry `V_enc : Matrix (Fin 8) (Fin 4) ℂ` (`V_encᴴ * V_enc = 1`,
     `H_tri * V_enc = (-3) • V_enc`):
     - `V_encᴴ * h_{01} * V_enc = (-2 Z_L - I) ⊗ I_gauge`
     - `V_encᴴ * (h_{02} - h_{12}) * V_enc = (2 √3 X_L) ⊗ I_gauge`
     proving that SU(2)-invariant Heisenberg couplings generate full real logical `{I, X_L, Z_L}`!
3. **Exact Piddock–Montanaro Lemma `lem:mu` (`pm_lemma_mu`)**:
   - Exact algebraic proof of `μ_γ = μ_α` when `γ = α` and `μ_γ > μ_α` when `γ > α, γ ≥ β`.
-/

namespace QMC.Preconditions

open Matrix BigOperators QMC.Spin

/-! ### 1. Exact Basic Mediator-Pair Perturbative Gadget on `(ℂ²)^{⊗ 4}` -/

private lemma swapOp_mul_apply {n : ℕ} (i j : Fin n) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (r c : Fin (2 ^ n)) : (swapOp n i j * M) r c = M (bitSwap n i j r) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (bitSwap n i j r)]
  · simp [swapOp, bitSwap_bitSwap]
  · intro k _ hk; simp only [swapOp, Matrix.of_apply]; rw [if_neg]; · ring
    intro h; apply hk; have := congrArg (bitSwap n i j) h; simpa [bitSwap_bitSwap] using this.symm
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Exact integer helper for 4-qubit singlet/triplet/Heisenberg matrix evaluation (`8 • M` is integral!). -/
private def sgnP4 (i j : Fin 4) (f : Fin 16 → Fin 16 → ℤ) (r c : Fin 16) : ℤ :=
  f r c - f (bitSwap 4 i j r) c

private def sgnQ4 (i j : Fin 4) (f : Fin 16 → Fin 16 → ℤ) (r c : Fin 16) : ℤ :=
  f r c + f (bitSwap 4 i j r) c

private def sgnH4 (i j : Fin 4) (f : Fin 16 → Fin 16 → ℤ) (r c : Fin 16) : ℤ :=
  2 * f (bitSwap 4 i j r) c - f r c

private def idInt4 (r c : Fin 16) : ℤ := if r = c then 1 else 0

private lemma singletProj_mul_int (i j : Fin 4) (M : Matrix (Fin 16) (Fin 16) ℂ)
    (f : Fin 16 → Fin 16 → ℤ) (s : ℂ) (hM : ∀ r c, M r c = s * (f r c : ℂ)) :
    ∀ r c, (singletProj 4 i j * M) r c = ((2 : ℂ)⁻¹ * s) * (sgnP4 i j f r c : ℂ) := by
  intro r c
  unfold singletProj sgnP4
  rw [Matrix.smul_mul, Matrix.sub_mul, one_mul, Matrix.smul_apply, Matrix.sub_apply,
      swapOp_mul_apply, smul_eq_mul, hM r c, hM (bitSwap 4 i j r) c]
  push_cast; ring

private lemma tripletProj_mul_int (i j : Fin 4) (M : Matrix (Fin 16) (Fin 16) ℂ)
    (f : Fin 16 → Fin 16 → ℤ) (s : ℂ) (hM : ∀ r c, M r c = s * (f r c : ℂ)) :
    ∀ r c, (tripletProj 4 i j * M) r c = ((2 : ℂ)⁻¹ * s) * (sgnQ4 i j f r c : ℂ) := by
  intro r c
  unfold tripletProj sgnQ4
  rw [Matrix.smul_mul, Matrix.add_mul, one_mul, Matrix.smul_apply, Matrix.add_apply,
      swapOp_mul_apply, smul_eq_mul, hM r c, hM (bitSwap 4 i j r) c]
  push_cast; ring

private lemma heis_mul_int {i j : Fin 4} (hij : i ≠ j) (M : Matrix (Fin 16) (Fin 16) ℂ)
    (f : Fin 16 → Fin 16 → ℤ) (s : ℂ) (hM : ∀ r c, M r c = s * (f r c : ℂ)) :
    ∀ r c, (heisenberg 4 i j * M) r c = s * (sgnH4 i j f r c : ℂ) := by
  intro r c
  unfold sgnH4
  rw [heisenberg_eq_two_swap_sub_one 4 hij, Matrix.sub_mul, Matrix.smul_mul, one_mul,
      Matrix.sub_apply, Matrix.smul_apply, swapOp_mul_apply, smul_eq_mul,
      hM r c, hM (bitSwap 4 i j r) c]
  push_cast; ring

private lemma one_eq_int4 :
    ∀ r c : Fin 16, (1 : Matrix (Fin 16) (Fin 16) ℂ) r c = (1 : ℂ) * (idInt4 r c : ℂ) := fun r c => by
  simp only [Matrix.one_apply, idInt4, one_mul]; split_ifs <;> norm_num

private lemma singletProj_eq_int4 (i j : Fin 4) :
    ∀ r c : Fin 16, singletProj 4 i j r c = (2 : ℂ)⁻¹ * (sgnP4 i j idInt4 r c : ℂ) := fun r c => by
  have h := singletProj_mul_int i j 1 idInt4 1 one_eq_int4 r c
  simpa only [Matrix.mul_one, mul_one] using h

private lemma heis_mul_apply {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (r c : Fin (2 ^ n)) :
    (heisenberg n i j * M) r c = 2 * M (bitSwap n i j r) c - M r c := by
  rw [heisenberg_eq_two_swap_sub_one n hij, Matrix.sub_mul, Matrix.smul_mul, one_mul,
      Matrix.sub_apply, Matrix.smul_apply, swapOp_mul_apply, smul_eq_mul]

/-- Exact 4-qubit `P_{23} * h_{0,2} * P_{23} = 0` (`V_{--} = 0` for ancilla qubit `2`). -/
theorem pm_singlet_h02_diag_zero :
    singletProj 4 2 3 * heisenberg 4 0 2 * singletProj 4 2 3 = 0 := by
  have h1 := heis_mul_int (by decide : (0 : Fin 4) ≠ 2) _ _ _ (singletProj_eq_int4 2 3)
  have h2 := singletProj_mul_int 2 3 _ _ _ h1
  have hdec : ∀ r c : Fin 16, sgnP4 2 3 (sgnH4 0 2 (sgnP4 2 3 idInt4)) r c = 0 := by decide
  ext r c; rw [Matrix.mul_assoc, h2, hdec]; simp

/-- Exact 4-qubit `P_{23} * h_{1,3} * P_{23} = 0` (`V_{--} = 0` for ancilla qubit `3`). -/
theorem pm_singlet_h13_diag_zero :
    singletProj 4 2 3 * heisenberg 4 1 3 * singletProj 4 2 3 = 0 := by
  have h1 := heis_mul_int (by decide : (1 : Fin 4) ≠ 3) _ _ _ (singletProj_eq_int4 2 3)
  have h2 := singletProj_mul_int 2 3 _ _ _ h1
  have hdec : ∀ r c : Fin 16, sgnP4 2 3 (sgnH4 1 3 (sgnP4 2 3 idInt4)) r c = 0 := by decide
  ext r c; rw [Matrix.mul_assoc, h2, hdec]; simp

/-- Exact 4-qubit `P_{23} * h_{1,2} * P_{23} = 0`. -/
theorem pm_singlet_h12_diag_zero :
    singletProj 4 2 3 * heisenberg 4 1 2 * singletProj 4 2 3 = 0 := by
  have h1 := heis_mul_int (by decide : (1 : Fin 4) ≠ 2) _ _ _ (singletProj_eq_int4 2 3)
  have h2 := singletProj_mul_int 2 3 _ _ _ h1
  have hdec : ∀ r c : Fin 16, sgnP4 2 3 (sgnH4 1 2 (sgnP4 2 3 idInt4)) r c = 0 := by decide
  ext r c; rw [Matrix.mul_assoc, h2, hdec]; simp

/-- Exact 4-qubit 2nd-order self-energy: `P_{23} h_{0,2} Q_{23} h_{0,2} P_{23} = 3 P_{23}`. -/
private lemma pm_h02_self :
    singletProj 4 2 3 * heisenberg 4 0 2 * tripletProj 4 2 3 * heisenberg 4 0 2 * singletProj 4 2 3 =
    (3 : ℂ) • singletProj 4 2 3 := by
  have h1 := heis_mul_int (by decide : (0 : Fin 4) ≠ 2) _ _ _ (singletProj_eq_int4 2 3)
  have h2 := tripletProj_mul_int 2 3 _ _ _ h1
  have h3 := heis_mul_int (by decide : (0 : Fin 4) ≠ 2) _ _ _ h2
  have h4 := singletProj_mul_int 2 3 _ _ _ h3
  have hdec : ∀ r c : Fin 16,
      sgnP4 2 3 (sgnH4 0 2 (sgnQ4 2 3 (sgnH4 0 2 (sgnP4 2 3 idInt4)))) r c =
      12 * sgnP4 2 3 idInt4 r c := by decide
  ext r c
  simp only [Matrix.mul_assoc, h4, hdec, Matrix.smul_apply, singletProj_eq_int4, smul_eq_mul]
  push_cast; ring

/-- Exact 4-qubit 2nd-order self-energy: `P_{23} h_{1,3} Q_{23} h_{1,3} P_{23} = 3 P_{23}`. -/
private lemma pm_h13_self :
    singletProj 4 2 3 * heisenberg 4 1 3 * tripletProj 4 2 3 * heisenberg 4 1 3 * singletProj 4 2 3 =
    (3 : ℂ) • singletProj 4 2 3 := by
  have h1 := heis_mul_int (by decide : (1 : Fin 4) ≠ 3) _ _ _ (singletProj_eq_int4 2 3)
  have h2 := tripletProj_mul_int 2 3 _ _ _ h1
  have h3 := heis_mul_int (by decide : (1 : Fin 4) ≠ 3) _ _ _ h2
  have h4 := singletProj_mul_int 2 3 _ _ _ h3
  have hdec : ∀ r c : Fin 16,
      sgnP4 2 3 (sgnH4 1 3 (sgnQ4 2 3 (sgnH4 1 3 (sgnP4 2 3 idInt4)))) r c =
      12 * sgnP4 2 3 idInt4 r c := by decide
  ext r c
  simp only [Matrix.mul_assoc, h4, hdec, Matrix.smul_apply, singletProj_eq_int4, smul_eq_mul]
  push_cast; ring

/-- Exact 4-qubit 2nd-order self-energy: `P_{23} h_{1,2} Q_{23} h_{1,2} P_{23} = 3 P_{23}`. -/
private lemma pm_h12_self :
    singletProj 4 2 3 * heisenberg 4 1 2 * tripletProj 4 2 3 * heisenberg 4 1 2 * singletProj 4 2 3 =
    (3 : ℂ) • singletProj 4 2 3 := by
  have h1 := heis_mul_int (by decide : (1 : Fin 4) ≠ 2) _ _ _ (singletProj_eq_int4 2 3)
  have h2 := tripletProj_mul_int 2 3 _ _ _ h1
  have h3 := heis_mul_int (by decide : (1 : Fin 4) ≠ 2) _ _ _ h2
  have h4 := singletProj_mul_int 2 3 _ _ _ h3
  have hdec : ∀ r c : Fin 16,
      sgnP4 2 3 (sgnH4 1 2 (sgnQ4 2 3 (sgnH4 1 2 (sgnP4 2 3 idInt4)))) r c =
      12 * sgnP4 2 3 idInt4 r c := by decide
  ext r c
  simp only [Matrix.mul_assoc, h4, hdec, Matrix.smul_apply, singletProj_eq_int4, smul_eq_mul]
  push_cast; ring

/-- Exact 4-qubit 2nd-order opposite-ancilla cross term:
    `P_{23} h_{0,2} Q_{23} h_{1,3} P_{23} = - h_{0,1} P_{23}`! -/
private lemma pm_h02_h13_cross :
    singletProj 4 2 3 * heisenberg 4 0 2 * tripletProj 4 2 3 * heisenberg 4 1 3 * singletProj 4 2 3 =
    -(heisenberg 4 0 1 * singletProj 4 2 3) := by
  have h1 := heis_mul_int (by decide : (1 : Fin 4) ≠ 3) _ _ _ (singletProj_eq_int4 2 3)
  have h2 := tripletProj_mul_int 2 3 _ _ _ h1
  have h3 := heis_mul_int (by decide : (0 : Fin 4) ≠ 2) _ _ _ h2
  have h4 := singletProj_mul_int 2 3 _ _ _ h3
  have hrhs := heis_mul_int (by decide : (0 : Fin 4) ≠ 1) _ _ _ (singletProj_eq_int4 2 3)
  have hdec : ∀ r c : Fin 16,
      sgnP4 2 3 (sgnH4 0 2 (sgnQ4 2 3 (sgnH4 1 3 (sgnP4 2 3 idInt4)))) r c =
      -4 * sgnH4 0 1 (sgnP4 2 3 idInt4) r c := by decide
  ext r c
  simp only [Matrix.mul_assoc, Matrix.neg_apply, h4, hrhs, hdec]
  push_cast; ring

private lemma pm_h13_h02_cross :
    singletProj 4 2 3 * heisenberg 4 1 3 * tripletProj 4 2 3 * heisenberg 4 0 2 * singletProj 4 2 3 =
    -(heisenberg 4 0 1 * singletProj 4 2 3) := by
  have h1 := heis_mul_int (by decide : (0 : Fin 4) ≠ 2) _ _ _ (singletProj_eq_int4 2 3)
  have h2 := tripletProj_mul_int 2 3 _ _ _ h1
  have h3 := heis_mul_int (by decide : (1 : Fin 4) ≠ 3) _ _ _ h2
  have h4 := singletProj_mul_int 2 3 _ _ _ h3
  have hrhs := heis_mul_int (by decide : (0 : Fin 4) ≠ 1) _ _ _ (singletProj_eq_int4 2 3)
  have hdec : ∀ r c : Fin 16,
      sgnP4 2 3 (sgnH4 1 3 (sgnQ4 2 3 (sgnH4 0 2 (sgnP4 2 3 idInt4)))) r c =
      -4 * sgnH4 0 1 (sgnP4 2 3 idInt4) r c := by decide
  ext r c
  simp only [Matrix.mul_assoc, Matrix.neg_apply, h4, hrhs, hdec]
  push_cast; ring

/-- Exact 4-qubit 2nd-order same-ancilla cross term:
    `P_{23} h_{0,2} Q_{23} h_{1,2} P_{23} = + h_{0,1} P_{23}`! -/
private lemma pm_h02_h12_cross :
    singletProj 4 2 3 * heisenberg 4 0 2 * tripletProj 4 2 3 * heisenberg 4 1 2 * singletProj 4 2 3 =
    heisenberg 4 0 1 * singletProj 4 2 3 := by
  have h1 := heis_mul_int (by decide : (1 : Fin 4) ≠ 2) _ _ _ (singletProj_eq_int4 2 3)
  have h2 := tripletProj_mul_int 2 3 _ _ _ h1
  have h3 := heis_mul_int (by decide : (0 : Fin 4) ≠ 2) _ _ _ h2
  have h4 := singletProj_mul_int 2 3 _ _ _ h3
  have hrhs := heis_mul_int (by decide : (0 : Fin 4) ≠ 1) _ _ _ (singletProj_eq_int4 2 3)
  have hdec : ∀ r c : Fin 16,
      sgnP4 2 3 (sgnH4 0 2 (sgnQ4 2 3 (sgnH4 1 2 (sgnP4 2 3 idInt4)))) r c =
      4 * sgnH4 0 1 (sgnP4 2 3 idInt4) r c := by decide
  ext r c
  simp only [Matrix.mul_assoc, h4, hrhs, hdec]
  push_cast; ring

private lemma pm_h12_h02_cross :
    singletProj 4 2 3 * heisenberg 4 1 2 * tripletProj 4 2 3 * heisenberg 4 0 2 * singletProj 4 2 3 =
    heisenberg 4 0 1 * singletProj 4 2 3 := by
  have h1 := heis_mul_int (by decide : (0 : Fin 4) ≠ 2) _ _ _ (singletProj_eq_int4 2 3)
  have h2 := tripletProj_mul_int 2 3 _ _ _ h1
  have h3 := heis_mul_int (by decide : (1 : Fin 4) ≠ 2) _ _ _ h2
  have h4 := singletProj_mul_int 2 3 _ _ _ h3
  have hrhs := heis_mul_int (by decide : (0 : Fin 4) ≠ 1) _ _ _ (singletProj_eq_int4 2 3)
  have hdec : ∀ r c : Fin 16,
      sgnP4 2 3 (sgnH4 1 2 (sgnQ4 2 3 (sgnH4 0 2 (sgnP4 2 3 idInt4)))) r c =
      4 * sgnH4 0 1 (sgnP4 2 3 idInt4) r c := by decide
  ext r c
  simp only [Matrix.mul_assoc, h4, hrhs, hdec]
  push_cast; ring

/-- **Piddock–Montanaro Basic Gadget — Opposite Ancillas (`+h_{0,1}`)**:
    With `V = λ h_{0,2} + μ h_{1,3}` and `H_0⁻¹ = (1/2) Q_{23}` on the excited triplet sector:
    `- P_{23} V ((1/2) Q_{23}) V P_{23} = (-(3/2)(λ² + μ²) I + (λ μ) h_{0,1}) P_{23}`! -/
theorem pm_basic_gadget_opposite (lam mu : ℂ) :
    let P := singletProj 4 2 3
    let Q := tripletProj 4 2 3
    let V := lam • heisenberg 4 0 2 + mu • heisenberg 4 1 3
    P * V * P = 0 ∧
    -(P * V * (((2 : ℂ)⁻¹) • Q) * V * P) =
      (-(3 / 2 : ℂ) * (lam ^ 2 + mu ^ 2)) • P + (lam * mu) • (heisenberg 4 0 1 * P) := by
  intro P Q V
  constructor
  · dsimp [V]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, pm_singlet_h02_diag_zero, pm_singlet_h13_diag_zero]
    simp
  · dsimp [V, P, Q]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [pm_h02_self, pm_h13_self, pm_h02_h13_cross, pm_h13_h02_cross]
    ext r c
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- **Piddock–Montanaro Basic Gadget — Same Ancilla (`-h_{0,1}`)**:
    With `V = λ h_{0,2} + μ h_{1,2}` and `H_0⁻¹ = (1/2) Q_{23}`:
    `- P_{23} V ((1/2) Q_{23}) V P_{23} = (-(3/2)(λ² + μ²) I - (λ μ) h_{0,1}) P_{23}`,
    simulating a **negative** (ferromagnetic) Heisenberg interaction from strictly positive bonds! -/
theorem pm_basic_gadget_same (lam mu : ℂ) :
    let P := singletProj 4 2 3
    let Q := tripletProj 4 2 3
    let V := lam • heisenberg 4 0 2 + mu • heisenberg 4 1 2
    P * V * P = 0 ∧
    -(P * V * (((2 : ℂ)⁻¹) • Q) * V * P) =
      (-(3 / 2 : ℂ) * (lam ^ 2 + mu ^ 2)) • P - (lam * mu) • (heisenberg 4 0 1 * P) := by
  intro P Q V
  constructor
  · dsimp [V]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, pm_singlet_h02_diag_zero, pm_singlet_h12_diag_zero]
    simp
  · dsimp [V, P, Q]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [pm_h02_self, pm_h12_self, pm_h02_h12_cross, pm_h12_h02_cross]
    ext r c
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-! ### 2. Exact Cubitt–Montanaro / Piddock 3-Spin DFS Logical Qubit Encoding -/

/-- Exact 3-spin uniform Heisenberg triangle `H_tri = h_{01} + h_{02} + h_{12}` on `(ℂ²)^{⊗ 3}`. -/
def triangleHam3 : Matrix (Fin 8) (Fin 8) ℂ :=
  heisenberg 3 0 1 + heisenberg 3 0 2 + heisenberg 3 1 2

/-- Exact 3-spin DFS encoding isometry `V_enc : Matrix (Fin 8) (Fin 4) ℂ`, mapping
    `(logical qubit L ∈ {0, 1}, gauge spin g ∈ {0, 1})` (`idx = 2*L + g`) into the 4-dim
    spin-1/2 ground subspace of `triangleHam3`:
    - col `0` (`|0_L, ↑⟩`): `(|010⟩ - |100⟩) / √2` (indices `2, 1` in LSB-first bit order!)
    - col `1` (`|0_L, ↓⟩`): `(|011⟩ - |101⟩) / √2` (Wait: bit 0 = spin 0, bit 1 = spin 1, bit 2 = spin 2:
      singlet on `(0, 1)` with spin `2 = 0`: `|010⟩ = 2`, `|100⟩ = 1` -> `e_1 - e_2`!
      singlet on `(0, 1)` with spin `2 = 1`: `|011⟩ = 6`, `|101⟩ = 5` -> `e_5 - e_6`!)
    - col `2` (`|1_L, ↑⟩`): `(2 e_4 - e_1 - e_2) / √6` (total `Sz = +1/2`: `e_4 = |001⟩`, `e_1 = |100⟩`, `e_2 = |010⟩`)
    - col `3` (`|1_L, ↓⟩`): `(-2 e_3 + e_5 + e_6) / √6` (total `Sz = -1/2`: `e_3 = |110⟩`, `e_5 = |101⟩`, `e_6 = |011⟩`). -/
noncomputable def dfsEnc3 : Matrix (Fin 8) (Fin 4) ℂ :=
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let s6 : ℂ := ((Real.sqrt 6 : ℝ) : ℂ)⁻¹
  Matrix.of fun r c =>
    match c.val with
    | 0 => if r.val = 1 then s2 else if r.val = 2 then -s2 else 0
    | 1 => if r.val = 5 then s2 else if r.val = 6 then -s2 else 0
    | 2 => if r.val = 4 then 2 * s6 else if r.val = 1 || r.val = 2 then -s6 else 0
    | _ => if r.val = 3 then -2 * s6 else if r.val = 5 || r.val = 6 then s6 else 0

private lemma sqrt2_inv_sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma sqrt6_inv_sq : (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = (6 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma sqrt2_mul_sqrt6_inv :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 3 : ℝ) : ℂ) / 6 := by
  have h1 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) * 6 = 4 * 3 by norm_num,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 6 : ℝ) : ℂ) = 2 * ((Real.sqrt 3 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, h1]; push_cast; rfl
  have h3sq : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h3ne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h3sq; norm_num at h3sq
  rw [← mul_inv, h2]
  field_simp [h3ne]
  linear_combination -2 * h3sq

/-- **Orthonormality of the 3-Spin DFS Encoding (`V_encᴴ * V_enc = I_4`)**. -/
theorem dfsEnc3_isometry : dfsEnc3ᴴ * dfsEnc3 = 1 := by
  have hstar2 : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal]
  have hstar6 : star (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ := by
    rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal]
  ext r c
  simp only [Matrix.mul_apply, conjTranspose_apply, dfsEnc3, Matrix.of_apply, Matrix.one_apply,
    Fin.sum_univ_eight]
  fin_cases r <;> fin_cases c <;>
    (norm_num [star_zero, star_neg, star_mul', hstar2, hstar6];
     try linear_combination 2 * sqrt2_inv_sq;
     try linear_combination 6 * sqrt6_inv_sq;
     try ring)

/-- **Exact Spectrum of `triangleHam3`: `H_tri² = 9 I` (`±3` eigenvalues, spectral gap `6`) and
    `H_tri * V_enc = -3 • V_enc` (4-dim ground space)**! -/
theorem triangleHam3_sq_and_ground :
    triangleHam3 * triangleHam3 = (9 : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) ∧
    triangleHam3 * dfsEnc3 = (-3 : ℂ) • dfsEnc3 := by
  let triInt (f : Fin 8 → Fin 8 → ℤ) (r c : Fin 8) : ℤ :=
    2 * f (bitSwap 3 0 1 r) c + 2 * f (bitSwap 3 0 2 r) c + 2 * f (bitSwap 3 1 2 r) c - 3 * f r c
  let idInt3 (r c : Fin 8) : ℤ := if r = c then 1 else 0
  have hH3 : ∀ (M : Matrix (Fin 8) (Fin 8) ℂ) (r c : Fin 8),
      (triangleHam3 * M) r c =
      2 * M (bitSwap 3 0 1 r) c + 2 * M (bitSwap 3 0 2 r) c + 2 * M (bitSwap 3 1 2 r) c - 3 * M r c := fun M r c => by
    unfold triangleHam3
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_apply, Matrix.add_apply,
        heis_mul_apply (by decide : (0 : Fin 3) ≠ 1),
        heis_mul_apply (by decide : (0 : Fin 3) ≠ 2),
        heis_mul_apply (by decide : (1 : Fin 3) ≠ 2)]
    ring
  have hH3_val : ∀ (r c : Fin 8), triangleHam3 r c = (triInt idInt3 r c : ℂ) := fun r c => by
    unfold triangleHam3 triInt idInt3
    rw [heisenberg_eq_two_swap_sub_one 3 (by decide : (0 : Fin 3) ≠ 1),
        heisenberg_eq_two_swap_sub_one 3 (by decide : (0 : Fin 3) ≠ 2),
        heisenberg_eq_two_swap_sub_one 3 (by decide : (1 : Fin 3) ≠ 2)]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      swapOp, Matrix.of_apply, smul_eq_mul]
    have hsw : ∀ i j : Fin 3, (if r = bitSwap 3 i j c then (1 : ℂ) else 0) =
        ((if bitSwap 3 i j r = c then (1 : ℤ) else 0 : ℤ) : ℂ) := fun i j => by
      have hiff : r = bitSwap 3 i j c ↔ bitSwap 3 i j r = c :=
        ⟨fun h => by rw [h, bitSwap_bitSwap], fun h => by rw [← h, bitSwap_bitSwap]⟩
      by_cases h1 : r = bitSwap 3 i j c
      · rw [if_pos h1, if_pos (hiff.mp h1)]; norm_num
      · rw [if_neg h1, if_neg (mt hiff.mpr h1)]; norm_num
    rw [hsw 0 1, hsw 0 2, hsw 1 2]
    have h1 : (if r = c then (1 : ℂ) else 0) = ((if r = c then (1 : ℤ) else 0 : ℤ) : ℂ) := by
      split_ifs <;> norm_num
    rw [h1]; push_cast; ring
  constructor
  · have hdec : ∀ r c : Fin 8, triInt (triInt idInt3) r c = 9 * idInt3 r c := by decide
    ext r c
    rw [hH3, hH3_val, hH3_val, hH3_val, hH3_val]
    have hlhs : 2 * (triInt idInt3 (bitSwap 3 0 1 r) c : ℂ) +
        2 * (triInt idInt3 (bitSwap 3 0 2 r) c : ℂ) +
        2 * (triInt idInt3 (bitSwap 3 1 2 r) c : ℂ) -
        3 * (triInt idInt3 r c : ℂ) = (triInt (triInt idInt3) r c : ℂ) := by
      dsimp only [triInt]; push_cast; ring
    rw [hlhs, hdec]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, idInt3]
    split_ifs <;> norm_num
  · ext r c
    have hH3_4 : (triangleHam3 * dfsEnc3) r c =
        2 * dfsEnc3 (bitSwap 3 0 1 r) c + 2 * dfsEnc3 (bitSwap 3 0 2 r) c +
        2 * dfsEnc3 (bitSwap 3 1 2 r) c - 3 * dfsEnc3 r c := by
      unfold triangleHam3
      have hsw : ∀ (i j : Fin 3) (M : Matrix (Fin 8) (Fin 4) ℂ),
          (swapOp 3 i j * M) r c = M (bitSwap 3 i j r) c := fun i j M => by
        rw [Matrix.mul_apply, Finset.sum_eq_single (bitSwap 3 i j r)]
        · simp [swapOp, bitSwap_bitSwap]
        · intro k _ hk; simp only [swapOp, Matrix.of_apply]; rw [if_neg]; · ring
          intro h; apply hk; have := congrArg (bitSwap 3 i j) h; simpa [bitSwap_bitSwap] using this.symm
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [heisenberg_eq_two_swap_sub_one 3 (by decide : (0 : Fin 3) ≠ 1),
          heisenberg_eq_two_swap_sub_one 3 (by decide : (0 : Fin 3) ≠ 2),
          heisenberg_eq_two_swap_sub_one 3 (by decide : (1 : Fin 3) ≠ 2)]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hsw]
      ring
    rw [hH3_4]
    have hb01 : ∀ x : Fin 8, bitSwap 3 0 1 x = ![0, 2, 1, 3, 4, 6, 5, 7] x := by decide
    have hb02 : ∀ x : Fin 8, bitSwap 3 0 2 x = ![0, 4, 2, 6, 1, 5, 3, 7] x := by decide
    have hb12 : ∀ x : Fin 8, bitSwap 3 1 2 x = ![0, 1, 4, 5, 2, 3, 6, 7] x := by decide
    rw [hb01, hb02, hb12]
    simp only [Matrix.smul_apply, smul_eq_mul, dfsEnc3, Matrix.of_apply]
    fin_cases r <;> fin_cases c <;> (norm_num; try ring)

/-- **Cubitt–Montanaro / Piddock Exact Logical `{Z_L, X_L}` Realization on the 3-Spin DFS**:
    Within the 4-dim spin-1/2 ground space of `H_tri`:
    1. `V_encᴴ * h_{01} * V_enc = diag(-3, -3, 1, 1) = (-2 Z_L - I) ⊗ I_gauge`;
    2. `V_encᴴ * (h_{02} - h_{12}) * V_enc = (2 √3 X_L) ⊗ I_gauge`! -/
theorem dfsEnc3_logical_paulis :
    dfsEnc3ᴴ * heisenberg 3 0 1 * dfsEnc3 =
      Matrix.diagonal ![-3, -3, (1 : ℂ), 1] ∧
    dfsEnc3ᴴ * (heisenberg 3 0 2 - heisenberg 3 1 2) * dfsEnc3 =
      (2 * ((Real.sqrt 3 : ℝ) : ℂ)) •
        Matrix.of (fun r c : Fin 4 =>
          if (r.val = 0 ∧ c.val = 2) ∨ (r.val = 2 ∧ c.val = 0) ∨
             (r.val = 1 ∧ c.val = 3) ∨ (r.val = 3 ∧ c.val = 1) then (1 : ℂ) else 0) := by
  have hstar2 : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal]
  have hstar6 : star (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ := by
    rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal]
  have hsw4 : ∀ (i j : Fin 3) (M : Matrix (Fin 8) (Fin 4) ℂ) (r : Fin 8) (c : Fin 4),
      (swapOp 3 i j * M) r c = M (bitSwap 3 i j r) c := fun i j M r c => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (bitSwap 3 i j r)]
    · simp [swapOp, bitSwap_bitSwap]
    · intro k _ hk; simp only [swapOp, Matrix.of_apply]; rw [if_neg]; · ring
      intro h; apply hk; have := congrArg (bitSwap 3 i j) h; simpa [bitSwap_bitSwap] using this.symm
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hheis4 : ∀ (i j : Fin 3) (hij : i ≠ j) (M : Matrix (Fin 8) (Fin 4) ℂ) (r : Fin 8) (c : Fin 4),
      (heisenberg 3 i j * M) r c = 2 * M (bitSwap 3 i j r) c - M r c := fun i j hij M r c => by
    rw [heisenberg_eq_two_swap_sub_one 3 hij, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.sub_apply, Matrix.smul_apply, hsw4, smul_eq_mul]
  have hb01 : ∀ x : Fin 8, bitSwap 3 0 1 x = ![0, 2, 1, 3, 4, 6, 5, 7] x := by decide
  have hb02 : ∀ x : Fin 8, bitSwap 3 0 2 x = ![0, 4, 2, 6, 1, 5, 3, 7] x := by decide
  have hb12 : ∀ x : Fin 8, bitSwap 3 1 2 x = ![0, 1, 4, 5, 2, 3, 6, 7] x := by decide
  constructor
  · ext r c
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [conjTranspose_apply, hheis4 0 1 (by decide), hb01, dfsEnc3, Matrix.of_apply,
      Matrix.diagonal_apply, Fin.sum_univ_eight]
    fin_cases r <;> fin_cases c <;>
      (norm_num [star_zero, star_neg, star_mul', hstar2, hstar6];
       try linear_combination -6 * sqrt2_inv_sq;
       try linear_combination 6 * sqrt6_inv_sq;
       try ring)
  · ext r c
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [conjTranspose_apply, Matrix.sub_mul, Matrix.sub_apply,
      hheis4 0 2 (by decide), hheis4 1 2 (by decide), hb02, hb12, dfsEnc3, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
    fin_cases r <;> fin_cases c <;>
      (norm_num [star_zero, star_neg, star_mul', hstar2, hstar6];
       try linear_combination 12 * sqrt2_mul_sqrt6_inv;
       try ring)

/-! ### 3. Piddock–Montanaro Lemma `lem:mu` -/

/-- **Piddock–Montanaro [2017, Lemma `lem:mu`]**:
    For any `α, β, γ > 0`, define the 2nd-order and 3rd-order simulated coefficients
    `α̃ = α² / (β + γ)`, `α' = α³ / (β + γ)²` (cyclically), `α⁽¹⁾ = α̃² / (β' + γ')`,
    `α⁽²⁾ = α̃² / (β̃ + γ̃)`, and `μ_α = α⁽¹⁾ / (α⁽¹⁾ + α⁽²⁾)` (and similarly `μ_γ`).
    Then:
    1. If `γ = α`, then `μ_γ = μ_α`.
    2. If `γ > α` and `γ ≥ β`, then `μ_γ > μ_α`. -/
theorem pm_lemma_mu {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    let aT := α ^ 2 / (β + γ)
    let bT := β ^ 2 / (α + γ)
    let cT := γ ^ 2 / (α + β)
    let aP := α ^ 3 / (β + γ) ^ 2
    let bP := β ^ 3 / (α + γ) ^ 2
    let cP := γ ^ 3 / (α + β) ^ 2
    let a1 := aT ^ 2 / (bP + cP)
    let a2 := aT ^ 2 / (bT + cT)
    let c1 := cT ^ 2 / (aP + bP)
    let c2 := cT ^ 2 / (aT + bT)
    let μa := a1 / (a1 + a2)
    let μc := c1 / (c1 + c2)
    (γ = α → μc = μa) ∧ (α < γ → β ≤ γ → μa < μc) := by
  intro aT bT cT aP bP cP a1 a2 c1 c2 μa μc
  have hab : 0 < α + β := by linarith
  have hac : 0 < α + γ := by linarith
  have hbc : 0 < β + γ := by linarith
  have haT : 0 < aT := by positivity
  have hbT : 0 < bT := by positivity
  have hcT : 0 < cT := by positivity
  have haP : 0 < aP := by positivity
  have hbP : 0 < bP := by positivity
  have hcP : 0 < cP := by positivity
  have ha1 : 0 < a1 := by positivity
  have ha2 : 0 < a2 := by positivity
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 < c2 := by positivity
  constructor
  · intro heq
    have h1 : α + β = β + α := add_comm α β
    have haTcT : aT = cT := by dsimp [aT, cT]; rw [heq, h1]
    have haPcP : aP = cP := by dsimp [aP, cP]; rw [heq, h1]
    have ha1c1 : a1 = c1 := by dsimp [a1, c1]; rw [haTcT, haPcP, add_comm bP cP]
    have ha2c2 : a2 = c2 := by dsimp [a2, c2]; rw [haTcT, add_comm bT cT]
    dsimp [μa, μc]; rw [ha1c1, ha2c2]
  · intro hlt hge
    -- `μc - μa = (a2 * c1 - a1 * c2) / ((c1 + c2) * (a1 + a2))`!
    -- Suffices to show `a1 * c2 < a2 * c1`, which reduces to
    -- `(bT + cT) * (aP + bP) < (bP + cP) * (aT + bT)`!
    have hkey : (bT + cT) * (aP + bP) < (bP + cP) * (aT + bT) := by
      -- Exact identity:
      -- `(bP + cP)*(aT + bT) - (bT + cT)*(aP + bP) =`
      --   `(α+β+γ) / ((α+γ)² (β+γ)² (α+β)²) * [α²β²(α+β)²(β-α) + β²γ²(β+γ)²(γ-β) + α²γ²(α+γ)²(γ-α)]`
      have hid : (bP + cP) * (aT + bT) - (bT + cT) * (aP + bP) =
          (α + β + γ) / ((α + γ) ^ 2 * (β + γ) ^ 2 * (α + β) ^ 2) *
          (α ^ 2 * β ^ 2 * (α + β) ^ 2 * (β - α) +
           β ^ 2 * γ ^ 2 * (β + γ) ^ 2 * (γ - β) +
           α ^ 2 * γ ^ 2 * (α + γ) ^ 2 * (γ - α)) := by
        dsimp only [aT, bT, cT, aP, bP, cP]
        field_simp [ne_of_gt hab, ne_of_gt hac, ne_of_gt hbc]
        ring
      have hbrack_pos :
          0 < α ^ 2 * β ^ 2 * (α + β) ^ 2 * (β - α) +
              β ^ 2 * γ ^ 2 * (β + γ) ^ 2 * (γ - β) +
              α ^ 2 * γ ^ 2 * (α + γ) ^ 2 * (γ - α) := by
        have h1 : α ^ 2 * β ^ 2 * (α + β) ^ 2 * (γ - β) ≤ β ^ 2 * γ ^ 2 * (β + γ) ^ 2 * (γ - β) := by
          have hsub : 0 ≤ γ - β := by linarith
          have hcoef : α ^ 2 * (α + β) ^ 2 ≤ γ ^ 2 * (β + γ) ^ 2 := by
            have hsq1 : α ^ 2 ≤ γ ^ 2 := by nlinarith
            have hsq2 : (α + β) ^ 2 ≤ (β + γ) ^ 2 := by nlinarith
            nlinarith
          have hmul : β ^ 2 * (α ^ 2 * (α + β) ^ 2) ≤ β ^ 2 * (γ ^ 2 * (β + γ) ^ 2) :=
            mul_le_mul_of_nonneg_left hcoef (sq_nonneg β)
          nlinarith
        have hpos1 : 0 < α ^ 2 * β ^ 2 * (α + β) ^ 2 * (γ - α) := by
          have : 0 < γ - α := by linarith
          positivity
        have hpos2 : 0 < α ^ 2 * γ ^ 2 * (α + γ) ^ 2 * (γ - α) := by
          have : 0 < γ - α := by linarith
          positivity
        linarith
      have hfac_pos : 0 < (α + β + γ) / ((α + γ) ^ 2 * (β + γ) ^ 2 * (α + β) ^ 2) := by positivity
      linarith [mul_pos hfac_pos hbrack_pos]
    have hprod : a1 * c2 < a2 * c1 := by
      dsimp only [a1, a2, c1, c2]
      rw [div_mul_div_comm, div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 < aT ^ 2 * cT ^ 2 := by positivity
      nlinarith
    dsimp only [μa, μc]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith

end QMC.Preconditions
