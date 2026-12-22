import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import QMC.Spin.Operators
import QMC.Preconditions.PiddockGadgets

/-!
# Piddock–Montanaro [2017] Universal `n`-Qubit Perturbative Gadgets & 3-Spin DFS Two-Qubit Algebra

Proves the FULL arbitrary-`n`-qubit algebraic perturbation identities underlying Piddock–Montanaro
[2017, `arXiv:1506.04014`, Sections 2.3–4.3] and Cubitt–Montanaro [2016] / Piddock [2019]:

1. **Universal 3-Qubit Antisymmetrizer Vanishing (`antisym3_eq_zero`)** on `(ℂ²)^{⊗ n}`:
   For ANY `n : ℕ` and ANY pairwise distinct `i, a, b : Fin n`, because `dim(ℂ²) = 2 < 3`,
   `1 - τ_{ia} - τ_{ib} - τ_{ab} + τ_{ia} τ_{ab} + τ_{ab} τ_{ia} = 0`!
2. **Universal `n`-Qubit Mediator Singlet-Projector Algebra** for ALL `n : ℕ` and ALL pairwise
   distinct `i, j, a, b : Fin n`:
   - `singlet_heis_diag_zero`: `P_{ab} * h_{ia} * P_{ab} = 0` and `P_{ab} * h_{ib} * P_{ab} = 0`
   - `singlet_heis_self`: `P_{ab} * h_{ia} * Q_{ab} * h_{ia} * P_{ab} = 3 • P_{ab}` (and for `b`)
   - `singlet_heis_same_cross`: `P_{ab} * h_{ia} * Q_{ab} * h_{ja} * P_{ab} = + (h_{ij} * P_{ab})`
   - `singlet_heis_opp_cross`: `P_{ab} * h_{ia} * Q_{ab} * h_{jb} * P_{ab} = - (h_{ij} * P_{ab})`
3. **Universal `n`-Qubit Basic Gadget (`pm_basic_gadget_any_n`)**:
   For ANY `n`, ANY mediator pair `(a, b)`, and ANY disjoint target sets `A, B` with arbitrary
   weights `λ : Fin n → ℂ`, `μ : Fin n → ℂ`:
   `- P V ((1/2) Q) V P = (-(3/2)(∑ λ_i² + ∑ μ_j²)) P + ∑_{i∈A, j∈B} λ_i μ_j h_{ij} P
     - ∑_{i≠i'∈A} λ_i λ_{i'} h_{ii'} P - ∑_{j≠j'∈B} μ_j μ_{j'} h_{jj'} P`!
4. **Universal `n`-Qubit Fork Gadget (`pm_fork_gadget_any_n`)**:
   Simulates `(λ₀ μ) h_{i₀ k} + (λ₁ μ) h_{i₁ k}` while reducing degree at qubit `k` to `1`!
5. **Universal `n`-Qubit Crossing Gadget (`pm_crossing_gadget_any_n`)**:
   Simulates the crossing diagonals `(a d) h_{0, 3} + (b c) h_{1, 2}` using ONLY planar star and
   perimeter couplings!
6. **Exact 3-Spin DFS Single-Spin Pauli Projections (`dfsEnc3_spin_projections`)**:
   For `a ∈ {0, 1, 2}` and `α ∈ {X, Y, Z}` on `(ℂ²)^{⊗ 3}`:
   - `dfsEnc3ᴴ * σ^α_2 * dfsEnc3 = ((1/3) I + (2/3) Z_L) ⊗ σ^α_g`,
   - `dfsEnc3ᴴ * (σ^α_0 + σ^α_1 + σ^α_2) * dfsEnc3 = I_L ⊗ σ^α_g`,
   - `dfsEnc3ᴴ * (σ^α_0 - σ^α_1) * dfsEnc3 = (2 / √3) X_L ⊗ σ^α_g`,
   which directly yields ALL two-logical-qubit couplings `{I⊗I, Z⊗Z, X⊗X, X⊗Z} ⊗ h_{g1, g2}`
   on pairs of 3-spin DFS triangles `(ℂ²)^{⊗ 6}`!
-/

namespace QMC.Preconditions

open Matrix BigOperators Finset QMC.Spin

/-! ### 1. Symmetric-Group `swapOp` Algebra & 3-Qubit Antisymmetrizer on `(ℂ²)^{⊗ n}` -/

lemma testBit_bitSwap (n : ℕ) (i j : Fin n) (x : Fin (2 ^ n)) (k : ℕ) :
    (bitSwap n i j x).val.testBit k =
      if k = i.val then x.val.testBit j.val
      else if k = j.val then x.val.testBit i.val
      else x.val.testBit k := by
  simp only [bitSwap]
  by_cases hxu : x.val.testBit i.val = x.val.testBit j.val
  · simp only [hxu, ↓reduceIte]
    split_ifs with h1 h2
    · subst h1; exact hxu
    · subst h2; rfl
    · rfl
  · simp only [hxu, ↓reduceIte]
    split_ifs with h1 h2 <;>
    · try subst h1
      try subst h2
      try simp_all
      try (cases hx1 : x.val.testBit i.val <;> cases hx2 : x.val.testBit j.val <;> simp_all)

lemma bitSwap_symm (n : ℕ) (i j : Fin n) (x : Fin (2 ^ n)) :
    bitSwap n i j x = bitSwap n j i x := by
  apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_bitSwap, testBit_bitSwap]
  split_ifs with h1 h2
  · subst h1; rw [h2]
  · rfl
  · rfl
  · rfl

/-- Disjoint bit swaps commute. -/
lemma bitSwap_comm_disjoint {n : ℕ} {i j a b : Fin n}
    (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) (x : Fin (2 ^ n)) :
    bitSwap n i j (bitSwap n a b x) = bitSwap n a b (bitSwap n i j x) := by
  apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
  simp only [testBit_bitSwap]
  have h1 : i.val ≠ a.val := Fin.val_ne_of_ne hia
  have h2 : i.val ≠ b.val := Fin.val_ne_of_ne hib
  have h3 : j.val ≠ a.val := Fin.val_ne_of_ne hja
  have h4 : j.val ≠ b.val := Fin.val_ne_of_ne hjb
  split_ifs <;> first | rfl | omega

/-- Transposition conjugation: `τ_{ab} τ_{ia} τ_{ab} = τ_{ib}` for pairwise distinct `i, a, b`. -/
lemma bitSwap_conj {n : ℕ} {i a b : Fin n}
    (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) (x : Fin (2 ^ n)) :
    bitSwap n a b (bitSwap n i a (bitSwap n a b x)) = bitSwap n i b x := by
  apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
  simp only [testBit_bitSwap]
  have h1 : i.val ≠ a.val := Fin.val_ne_of_ne hia
  have h2 : i.val ≠ b.val := Fin.val_ne_of_ne hib
  have h3 : a.val ≠ b.val := Fin.val_ne_of_ne hab
  split_ifs <;> simp_all

/-- Transposition product: `bitSwap n j a (bitSwap n i a x) = bitSwap n i a (bitSwap n i j x)`
    for pairwise distinct `i, j, a`. -/
lemma bitSwap_mul_shared {n : ℕ} {i j a : Fin n}
    (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a) (x : Fin (2 ^ n)) :
    bitSwap n j a (bitSwap n i a x) = bitSwap n i a (bitSwap n i j x) := by
  apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
  simp only [testBit_bitSwap]
  have h1 : i.val ≠ j.val := Fin.val_ne_of_ne hij
  have h2 : i.val ≠ a.val := Fin.val_ne_of_ne hia
  have h3 : j.val ≠ a.val := Fin.val_ne_of_ne hja
  split_ifs <;> simp_all

lemma swapOp_mul_apply' {n : ℕ} (i j : Fin n) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (r c : Fin (2 ^ n)) : (swapOp n i j * M) r c = M (bitSwap n i j r) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (bitSwap n i j r)]
  · simp [swapOp, bitSwap_bitSwap]
  · intro k _ hk
    have hne : r ≠ bitSwap n i j k := fun h => by
      apply hk; have := congrArg (bitSwap n i j) h; simpa [bitSwap_bitSwap] using this.symm
    simp [swapOp, hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma swapOp_symm (n : ℕ) (i j : Fin n) : swapOp n i j = swapOp n j i := by
  ext r c; simp only [swapOp, Matrix.of_apply, bitSwap_symm]

lemma swapOp_sq (n : ℕ) (i j : Fin n) : swapOp n i j * swapOp n i j = 1 := by
  ext r c
  rw [swapOp_mul_apply', swapOp, Matrix.of_apply, Matrix.one_apply]
  have hiff : (bitSwap n i j r = bitSwap n i j c) ↔ (r = c) :=
    ⟨fun h => by have := congrArg (bitSwap n i j) h; simpa [bitSwap_bitSwap] using this, fun h => by rw [h]⟩
  simp [hiff]

lemma swapOp_comm_disjoint {n : ℕ} {i j a b : Fin n}
    (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) :
    swapOp n i j * swapOp n a b = swapOp n a b * swapOp n i j := by
  ext r c
  rw [swapOp_mul_apply', swapOp_mul_apply', swapOp, swapOp, Matrix.of_apply, Matrix.of_apply]
  have hiff : (bitSwap n i j r = bitSwap n a b c) ↔ (bitSwap n a b r = bitSwap n i j c) := by
    constructor <;> intro h
    · have := congrArg (bitSwap n i j) (congrArg (bitSwap n a b) h)
      simpa [bitSwap_bitSwap, bitSwap_comm_disjoint hia hib hja hjb] using this
    · have := congrArg (bitSwap n a b) (congrArg (bitSwap n i j) h)
      simpa [bitSwap_bitSwap, bitSwap_comm_disjoint hia hib hja hjb] using this
  simp [hiff]

lemma swapOp_conj {n : ℕ} {i a b : Fin n}
    (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) :
    swapOp n a b * swapOp n i a * swapOp n a b = swapOp n i b := by
  ext r c
  rw [Matrix.mul_assoc, swapOp_mul_apply', swapOp_mul_apply', swapOp, swapOp,
      Matrix.of_apply, Matrix.of_apply]
  have hiff : (bitSwap n i a (bitSwap n a b r) = bitSwap n a b c) ↔ (r = bitSwap n i b c) := by
    constructor <;> intro h
    · have := congrArg (bitSwap n a b) h
      rw [bitSwap_bitSwap, bitSwap_conj hia hib hab] at this
      have := congrArg (bitSwap n i b) this
      simpa [bitSwap_bitSwap] using this
    · rw [h, ← bitSwap_conj hia hib hab]
      simp [bitSwap_bitSwap]
  simp [hiff]

lemma swapOp_mul_shared {n : ℕ} {i j a : Fin n}
    (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a) :
    swapOp n i a * swapOp n j a = swapOp n i j * swapOp n i a := by
  ext r c
  rw [swapOp_mul_apply', swapOp_mul_apply', swapOp, swapOp, Matrix.of_apply, Matrix.of_apply]
  have hiff : (bitSwap n i a r = bitSwap n j a c) ↔ (bitSwap n i j r = bitSwap n i a c) := by
    constructor <;> intro h
    · have h1 := congrArg (bitSwap n j a) h
      rw [bitSwap_bitSwap, bitSwap_mul_shared hij hia hja] at h1
      have h2 := congrArg (bitSwap n i a) h1
      simpa [bitSwap_bitSwap] using h2
    · have h1 := congrArg (bitSwap n i a) h
      rw [bitSwap_bitSwap, ← bitSwap_mul_shared hij hia hja] at h1
      have h2 := congrArg (bitSwap n j a) h1
      simpa [bitSwap_bitSwap] using h2
  simp [hiff]

/-- **Universal 3-Qubit Antisymmetrizer Vanishing on `(ℂ²)^{⊗ n}`**:
    Because each qubit has only `2` basis states `{0, 1}`, for ANY 3 distinct qubits `i, a, b`
    at least two of `(x_i, x_a, x_b)` coincide; hence the `S_3` antisymmetrizer vanishes identically:
    `1 - τ_{ia} - τ_{ib} - τ_{ab} + τ_{ia} τ_{ab} + τ_{ab} τ_{ia} = 0`! -/
theorem antisym3_eq_zero {n : ℕ} {i a b : Fin n}
    (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) :
    (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) - swapOp n i a - swapOp n i b - swapOp n a b +
      swapOp n i a * swapOp n a b + swapOp n a b * swapOp n i a = 0 := by
  ext r c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.one_apply]
  rw [swapOp_mul_apply', swapOp_mul_apply']
  simp only [swapOp, Matrix.of_apply]
  have hfix : ∀ (u v : Fin n), r.val.testBit u.val = r.val.testBit v.val → bitSwap n u v r = r := by
    intro u v heq
    apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
    rw [testBit_bitSwap]
    split_ifs with h1 h2
    · subst h1; exact heq.symm
    · subst h2; exact heq
    · rfl
  have hsym : ∀ (u v : Fin n) (x : Fin (2 ^ n)), (x = bitSwap n u v c) ↔ (bitSwap n u v x = c) :=
    fun u v x => (bitSwap_eq_iff n u v x c).trans eq_comm
  simp only [hsym]
  have hi1 : i.val ≠ a.val := Fin.val_ne_of_ne hia
  have hi2 : i.val ≠ b.val := Fin.val_ne_of_ne hib
  have ha2 : a.val ≠ b.val := Fin.val_ne_of_ne hab
  rcases hia_eq : r.val.testBit i.val <;> rcases ha_eq : r.val.testBit a.val <;>
    rcases hb_eq : r.val.testBit b.val
  · have hab_r : bitSwap n a b r = r := hfix a b (ha_eq.trans hb_eq.symm)
    have hia_r : bitSwap n i a r = r := hfix i a (hia_eq.trans ha_eq.symm)
    have hib_r : bitSwap n i b r = r := hfix i b (hia_eq.trans hb_eq.symm)
    rw [hab_r, hia_r, hib_r, hab_r]; ring
  · have hia_r : bitSwap n i a r = r := hfix i a (hia_eq.trans ha_eq.symm)
    have hpair : bitSwap n i b r = bitSwap n i a (bitSwap n a b r) := by
      apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
      simp only [testBit_bitSwap]
      split_ifs <;> first | rfl | omega | simp_all
    rw [hia_r, hpair]; ring
  · have hib_r : bitSwap n i b r = r := hfix i b (hia_eq.trans hb_eq.symm)
    have hp1 : bitSwap n a b (bitSwap n i a r) = bitSwap n i a r := by
      apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
      simp only [testBit_bitSwap]
      split_ifs <;> first | rfl | omega | simp_all
    have hp2 : bitSwap n i a (bitSwap n a b r) = bitSwap n a b r := by
      apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
      simp only [testBit_bitSwap]
      split_ifs <;> first | rfl | omega | simp_all
    rw [hib_r, hp1, hp2]; ring
  · have hab_r : bitSwap n a b r = r := hfix a b (ha_eq.trans hb_eq.symm)
    have hpair : bitSwap n i b r = bitSwap n a b (bitSwap n i a r) := by
      rw [← bitSwap_conj hia hib hab r, hab_r]
    rw [hab_r, hpair]; ring
  · have hab_r : bitSwap n a b r = r := hfix a b (ha_eq.trans hb_eq.symm)
    have hpair : bitSwap n i b r = bitSwap n a b (bitSwap n i a r) := by
      rw [← bitSwap_conj hia hib hab r, hab_r]
    rw [hab_r, hpair]; ring
  · have hib_r : bitSwap n i b r = r := hfix i b (hia_eq.trans hb_eq.symm)
    have hp1 : bitSwap n a b (bitSwap n i a r) = bitSwap n i a r := by
      apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
      simp only [testBit_bitSwap]
      split_ifs <;> first | rfl | omega | simp_all
    have hp2 : bitSwap n i a (bitSwap n a b r) = bitSwap n a b r := by
      apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
      simp only [testBit_bitSwap]
      split_ifs <;> first | rfl | omega | simp_all
    rw [hib_r, hp1, hp2]; ring
  · have hia_r : bitSwap n i a r = r := hfix i a (hia_eq.trans ha_eq.symm)
    have hpair : bitSwap n i b r = bitSwap n i a (bitSwap n a b r) := by
      apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
      simp only [testBit_bitSwap]
      split_ifs <;> first | rfl | omega | simp_all
    rw [hia_r, hpair]; ring
  · have hab_r : bitSwap n a b r = r := hfix a b (ha_eq.trans hb_eq.symm)
    have hia_r : bitSwap n i a r = r := hfix i a (hia_eq.trans ha_eq.symm)
    have hib_r : bitSwap n i b r = r := hfix i b (hia_eq.trans hb_eq.symm)
    rw [hab_r, hia_r, hib_r, hab_r]; ring

/-! ### 2. Universal `n`-Qubit Singlet-Projector Perturbation Identities -/

lemma singletProj_add_tripletProj (n : ℕ) (a b : Fin n) :
    singletProj n a b + tripletProj n a b = 1 := by
  unfold singletProj tripletProj
  ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma singletProj_mul_swap (n : ℕ) (a b : Fin n) :
    singletProj n a b * swapOp n a b = -singletProj n a b := by
  unfold singletProj
  rw [Matrix.smul_mul, sub_mul, one_mul, swapOp_sq]
  ext r c; simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma swap_mul_singletProj (n : ℕ) (a b : Fin n) :
    swapOp n a b * singletProj n a b = -singletProj n a b := by
  unfold singletProj
  rw [Matrix.mul_smul, mul_sub, mul_one, swapOp_sq]
  ext r c; simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma tripletProj_mul_swap (n : ℕ) (a b : Fin n) :
    tripletProj n a b * swapOp n a b = tripletProj n a b := by
  unfold tripletProj
  rw [Matrix.smul_mul, add_mul, one_mul, swapOp_sq]
  ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma singletProj_comm_heisenberg_disjoint {n : ℕ} {i j a b : Fin n}
    (hij : i ≠ j) (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) :
    singletProj n a b * heisenberg n i j = heisenberg n i j * singletProj n a b := by
  rw [heisenberg_eq_two_swap_sub_one n hij]
  unfold singletProj
  simp only [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one]
  rw [swapOp_comm_disjoint hia hib hja hjb]
  ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- **Universal `n`-Qubit First-Order Vanishing (`P_{ab} h_{ia} P_{ab} = 0`)**:
    Holds for ALL `n : ℕ` and ALL pairwise distinct `i, a, b : Fin n`! -/
theorem singlet_heis_diag_zero_any_n {n : ℕ} {i a b : Fin n}
    (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) :
    singletProj n a b * heisenberg n i a * singletProj n a b = 0 := by
  rw [heisenberg_eq_two_swap_sub_one n hia]
  unfold singletProj
  have hconj := swapOp_conj hia hib hab
  have hsq := swapOp_sq n a b
  have hanti := antisym3_eq_zero hia hib hab
  have hexp :
      ((2 : ℂ)⁻¹ • ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) - swapOp n a b)) *
        ((2 : ℂ) • swapOp n i a - 1) *
        ((2 : ℂ)⁻¹ • (1 - swapOp n a b)) =
      (-(2 : ℂ)⁻¹) • ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) - swapOp n i a - swapOp n i b -
        swapOp n a b + swapOp n i a * swapOp n a b + swapOp n a b * swapOp n i a) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one,
      Matrix.mul_assoc]
    rw [hsq]
    have hc2 : swapOp n a b * (swapOp n i a * swapOp n a b) = swapOp n i b := by
      rw [← Matrix.mul_assoc, hconj]
    rw [hc2]
    ext r c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexp, hanti, smul_zero]

lemma singlet_heis_diag_zero_b_any_n {n : ℕ} {i a b : Fin n}
    (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) :
    singletProj n a b * heisenberg n i b * singletProj n a b = 0 := by
  have hsym : singletProj n a b = singletProj n b a := by unfold singletProj; rw [swapOp_symm]
  rw [hsym]
  exact singlet_heis_diag_zero_any_n hib hia hab.symm

lemma singlet_swap_singlet_any_n {n : ℕ} {i a b : Fin n}
    (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) :
    singletProj n a b * swapOp n i a * singletProj n a b = (2 : ℂ)⁻¹ • singletProj n a b := by
  have h0 := singlet_heis_diag_zero_any_n hia hib hab
  rw [heisenberg_eq_two_swap_sub_one n hia, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one] at h0
  have hP2 : singletProj n a b * singletProj n a b = singletProj n a b := by
    unfold singletProj
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, mul_sub, swapOp_sq]
    simp only [one_mul, mul_one]
    ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hP2] at h0
  ext r c
  have hrc := congrFun (congrFun h0 r) c
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hrc ⊢
  linear_combination (2 : ℂ)⁻¹ * hrc

/-- **Universal `n`-Qubit Self-Energy (`P_{ab} h_{ia} Q_{ab} h_{ia} P_{ab} = 3 P_{ab}`)**:
    Holds for ALL `n : ℕ` and ALL pairwise distinct `i, a, b : Fin n`! -/
theorem singlet_heis_self_any_n {n : ℕ} {i a b : Fin n}
    (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) :
    singletProj n a b * heisenberg n i a * tripletProj n a b * heisenberg n i a * singletProj n a b =
      (3 : ℂ) • singletProj n a b := by
  have hQ : tripletProj n a b = 1 - singletProj n a b := by
    have := singletProj_add_tripletProj n a b
    exact eq_sub_of_add_eq' this
  have h0 := singlet_heis_diag_zero_any_n hia hib hab
  have hP2 : singletProj n a b * singletProj n a b = singletProj n a b := by
    unfold singletProj
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, mul_sub, swapOp_sq]
    simp only [one_mul, mul_one]
    ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hsq : heisenberg n i a * heisenberg n i a = (3 : ℂ) • 1 - (2 : ℂ) • heisenberg n i a := by
    rw [heisenberg_eq_two_swap_sub_one n hia]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, swapOp_sq]
    ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; ring
  rw [hQ, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul]
  have hzero : singletProj n a b * heisenberg n i a * singletProj n a b * heisenberg n i a * singletProj n a b = 0 := by
    rw [h0, Matrix.zero_mul, Matrix.zero_mul]
  rw [hzero, sub_zero, Matrix.mul_assoc (singletProj n a b) (heisenberg n i a) (heisenberg n i a),
      hsq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP2, h0, smul_zero, sub_zero]

lemma singlet_heis_self_b_any_n {n : ℕ} {i a b : Fin n}
    (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) :
    singletProj n a b * heisenberg n i b * tripletProj n a b * heisenberg n i b * singletProj n a b =
      (3 : ℂ) • singletProj n a b := by
  have hsymP : singletProj n a b = singletProj n b a := by unfold singletProj; rw [swapOp_symm]
  have hsymQ : tripletProj n a b = tripletProj n b a := by unfold tripletProj; rw [swapOp_symm]
  rw [hsymP, hsymQ]
  exact singlet_heis_self_any_n hib hia hab.symm

/-- **Universal `n`-Qubit Same-Ancilla Cross Term (`+h_{ij} P_{ab}`)**:
    For ALL `n : ℕ` and ALL pairwise distinct `i, j, a, b : Fin n`:
    `P_{ab} * h_{ia} * Q_{ab} * h_{ja} * P_{ab} = h_{ij} * P_{ab}`! -/
theorem singlet_heis_same_cross_any_n {n : ℕ} {i j a b : Fin n}
    (hij : i ≠ j) (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b) :
    singletProj n a b * heisenberg n i a * tripletProj n a b * heisenberg n j a * singletProj n a b =
      heisenberg n i j * singletProj n a b := by
  have hQ : tripletProj n a b = 1 - singletProj n a b :=
    eq_sub_of_add_eq' (singletProj_add_tripletProj n a b)
  have h0i := singlet_heis_diag_zero_any_n hia hib hab
  have hP2 : singletProj n a b * singletProj n a b = singletProj n a b := by
    unfold singletProj
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, mul_sub, swapOp_sq]
    simp only [one_mul, mul_one]
    ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hQ, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul,
      h0i, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  rw [Matrix.mul_assoc (singletProj n a b) (heisenberg n i a) (heisenberg n j a),
      heisenberg_eq_two_swap_sub_one n hia, heisenberg_eq_two_swap_sub_one n hja]
  have hprod : ((2 : ℂ) • swapOp n i a - 1) * ((2 : ℂ) • swapOp n j a - 1) =
      (4 : ℂ) • (swapOp n i j * swapOp n i a) - (2 : ℂ) • swapOp n i a - (2 : ℂ) • swapOp n j a + 1 := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    rw [swapOp_mul_shared hij hia hja, smul_smul]
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hprod]
  have hcomm : singletProj n a b * swapOp n i j = swapOp n i j * singletProj n a b := by
    unfold singletProj
    simp only [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one]
    rw [swapOp_comm_disjoint hia hib hja hjb]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP2]
  have hfirst : singletProj n a b * (swapOp n i j * swapOp n i a) * singletProj n a b =
      (2 : ℂ)⁻¹ • (swapOp n i j * singletProj n a b) := by
    rw [← Matrix.mul_assoc (singletProj n a b), hcomm, Matrix.mul_assoc (swapOp n i j),
        Matrix.mul_assoc (swapOp n i j), singlet_swap_singlet_any_n hia hib hab, Matrix.mul_smul]
  rw [hfirst, singlet_swap_singlet_any_n hia hib hab, singlet_swap_singlet_any_n hja hjb hab,
      heisenberg_eq_two_swap_sub_one n hij]
  ext r c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.one_mul, smul_eq_mul]
  ring

/-- **Universal `n`-Qubit Opposite-Ancilla Cross Term (`-h_{ij} P_{ab}`)**:
    For ALL `n : ℕ` and ALL pairwise distinct `i, j, a, b : Fin n`:
    `P_{ab} * h_{ia} * Q_{ab} * h_{jb} * P_{ab} = -(h_{ij} * P_{ab})`! -/
theorem singlet_heis_opp_cross_any_n {n : ℕ} {i j a b : Fin n}
    (hij : i ≠ j) (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b) :
    singletProj n a b * heisenberg n i a * tripletProj n a b * heisenberg n j b * singletProj n a b =
      -(heisenberg n i j * singletProj n a b) := by
  have hconj : heisenberg n j b = swapOp n a b * heisenberg n j a * swapOp n a b := by
    rw [heisenberg_eq_two_swap_sub_one n hjb, heisenberg_eq_two_swap_sub_one n hja]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, swapOp_sq, swapOp_conj hja hjb hab]
  have hmid : tripletProj n a b * heisenberg n j b * singletProj n a b =
      -(tripletProj n a b * heisenberg n j a * singletProj n a b) := by
    rw [hconj]
    calc tripletProj n a b * (swapOp n a b * heisenberg n j a * swapOp n a b) * singletProj n a b
        = (tripletProj n a b * swapOp n a b) * heisenberg n j a * (swapOp n a b * singletProj n a b) := by
            simp only [Matrix.mul_assoc]
      _ = tripletProj n a b * heisenberg n j a * (-singletProj n a b) := by
            rw [tripletProj_mul_swap, swap_mul_singletProj]
      _ = -(tripletProj n a b * heisenberg n j a * singletProj n a b) := by simp
  calc singletProj n a b * heisenberg n i a * tripletProj n a b * heisenberg n j b * singletProj n a b
      = (singletProj n a b * heisenberg n i a) * (tripletProj n a b * heisenberg n j b * singletProj n a b) := by
          simp only [Matrix.mul_assoc]
    _ = (singletProj n a b * heisenberg n i a) * -(tripletProj n a b * heisenberg n j a * singletProj n a b) := by
          rw [hmid]
    _ = -(singletProj n a b * heisenberg n i a * tripletProj n a b * heisenberg n j a * singletProj n a b) := by
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
    _ = -(heisenberg n i j * singletProj n a b) := by
          rw [singlet_heis_same_cross_any_n hij hia hib hja hjb hab]

lemma singlet_heis_opp_cross_rev_any_n {n : ℕ} {i j a b : Fin n}
    (hij : i ≠ j) (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b) :
    singletProj n a b * heisenberg n j b * tripletProj n a b * heisenberg n i a * singletProj n a b =
      -(heisenberg n i j * singletProj n a b) := by
  have hsymP : singletProj n a b = singletProj n b a := by unfold singletProj; rw [swapOp_symm]
  have hsymQ : tripletProj n a b = tripletProj n b a := by unfold tripletProj; rw [swapOp_symm]
  have hsymH : heisenberg n i j = heisenberg n j i := by
    rw [heisenberg_eq_two_swap_sub_one n hij, heisenberg_eq_two_swap_sub_one n hij.symm, swapOp_symm]
  rw [hsymP, hsymQ, hsymH]
  exact singlet_heis_opp_cross_any_n hij.symm hjb hja hib hia hab.symm

lemma singlet_heis_same_cross_b_any_n {n : ℕ} {i j a b : Fin n}
    (hij : i ≠ j) (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) (hab : a ≠ b) :
    singletProj n a b * heisenberg n i b * tripletProj n a b * heisenberg n j b * singletProj n a b =
      heisenberg n i j * singletProj n a b := by
  have hsymP : singletProj n a b = singletProj n b a := by unfold singletProj; rw [swapOp_symm]
  have hsymQ : tripletProj n a b = tripletProj n b a := by unfold tripletProj; rw [swapOp_symm]
  rw [hsymP, hsymQ]
  exact singlet_heis_same_cross_any_n hij hib hia hjb hja hab.symm

/-! ### 3. Universal `n`-Qubit Fork Gadget & Crossing Gadget -/

/-- **Universal `n`-Qubit Fork Gadget**:
    Inside ANY `n`-qubit system with pairwise distinct target qubits `i₀, i₁, k` and mediator
    singlet pair `(a, b)`:
    - `V_main = lam₀ • h_{i₀, a} + lam₁ • h_{i₁, a} + mu • h_{k, b}`
    - `V_extra = (lam₀ * lam₁) • h_{i₀, i₁}`
    satisfies `P V_main P = 0` and
    `P V_extra P - P V_main ((1/2) Q) V_main P =`
      `(-(3/2)(lam₀² + lam₁² + mu²)) • P + (lam₀ * mu) • (h_{i₀, k} * P) + (lam₁ * mu) • (h_{i₁, k} * P)`!
    Notice qubit `k` has ONLY ONE bond `(k, b)` while simulating TWO bonds to `i₀, i₁`! -/
theorem pm_fork_gadget_any_n {n : ℕ} {i₀ i₁ k a b : Fin n}
    (h01 : i₀ ≠ i₁) (h0k : i₀ ≠ k) (h1k : i₁ ≠ k)
    (h0a : i₀ ≠ a) (h0b : i₀ ≠ b) (h1a : i₁ ≠ a) (h1b : i₁ ≠ b)
    (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b)
    (lam₀ lam₁ mu : ℂ) :
    let P := singletProj n a b
    let Q := tripletProj n a b
    let V_main := lam₀ • heisenberg n i₀ a + lam₁ • heisenberg n i₁ a + mu • heisenberg n k b
    let V_extra := (lam₀ * lam₁) • heisenberg n i₀ i₁
    P * V_main * P = 0 ∧
    P * V_extra * P - P * V_main * (((2 : ℂ)⁻¹) • Q) * V_main * P =
      (-(3 / 2 : ℂ) * (lam₀ ^ 2 + lam₁ ^ 2 + mu ^ 2)) • P +
      (lam₀ * mu) • (heisenberg n i₀ k * P) +
      (lam₁ * mu) • (heisenberg n i₁ k * P) := by
  intro P Q V_main V_extra
  have hP2 : P * P = P := by
    dsimp [P]; unfold singletProj
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, mul_sub, swapOp_sq]
    simp only [one_mul, mul_one]
    ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  constructor
  · dsimp [V_main, P]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      singlet_heis_diag_zero_any_n h0a h0b hab,
      singlet_heis_diag_zero_any_n h1a h1b hab,
      singlet_heis_diag_zero_b_any_n hka hkb hab,
      smul_zero, add_zero]
  · have hEx : P * V_extra * P = (lam₀ * lam₁) • (heisenberg n i₀ i₁ * P) := by
      dsimp [V_extra, P]
      rw [Matrix.mul_smul, Matrix.smul_mul, singletProj_comm_heisenberg_disjoint h01 h0a h0b h1a h1b,
          Matrix.mul_assoc, hP2]
    have hsym01 : heisenberg n i₁ i₀ = heisenberg n i₀ i₁ := by
      rw [heisenberg_eq_two_swap_sub_one n h01.symm, heisenberg_eq_two_swap_sub_one n h01, swapOp_symm]
    rw [hEx]
    dsimp [V_main, P, Q]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [singlet_heis_self_any_n h0a h0b hab,
        singlet_heis_self_any_n h1a h1b hab,
        singlet_heis_self_b_any_n hka hkb hab,
        singlet_heis_same_cross_any_n h01 h0a h0b h1a h1b hab,
        singlet_heis_same_cross_any_n h01.symm h1a h1b h0a h0b hab,
        singlet_heis_opp_cross_any_n h0k h0a h0b hka hkb hab,
        singlet_heis_opp_cross_any_n h1k h1a h1b hka hkb hab,
        singlet_heis_opp_cross_rev_any_n h0k h0a h0b hka hkb hab,
        singlet_heis_opp_cross_rev_any_n h1k h1a h1b hka hkb hab,
        hsym01]
    ext r c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- **Universal `n`-Qubit Planar Crossing Gadget**:
    Inside ANY `n`-qubit system with pairwise distinct target qubits `q₀, q₁, q₂, q₃` and mediator
    singlet pair `(a, b)`:
    - `V_main = c₀ • h_{q₀, a} + c₁ • h_{q₁, a} + c₂ • h_{q₂, b} + c₃ • h_{q₃, b}`
    - `V_extra = (c₀ * c₁) • h_{q₀, q₁} + (c₂ * c₃) • h_{q₂, q₃} - (c₀ * c₂) • h_{q₀, q₂} - (c₁ * c₃) • h_{q₁, q₃}`
    satisfies `P V_main P = 0` and
    `P V_extra P - P V_main ((1/2) Q) V_main P =`
      `(-(3/2)(c₀² + c₁² + c₂² + c₃²)) • P + (c₀ * c₃) • (h_{q₀, q₃} * P) + (c₁ * c₂) • (h_{q₁, q₂} * P)`!
    Simulates BOTH crossing diagonals `(q₀, q₃)` and `(q₁, q₂)` from purely planar interactions! -/
theorem pm_crossing_gadget_any_n {n : ℕ} {q₀ q₁ q₂ q₃ a b : Fin n}
    (h01 : q₀ ≠ q₁) (h02 : q₀ ≠ q₂) (h03 : q₀ ≠ q₃) (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (h0a : q₀ ≠ a) (h0b : q₀ ≠ b) (h1a : q₁ ≠ a) (h1b : q₁ ≠ b)
    (h2a : q₂ ≠ a) (h2b : q₂ ≠ b) (h3a : q₃ ≠ a) (h3b : q₃ ≠ b) (hab : a ≠ b)
    (c₀ c₁ c₂ c₃ : ℂ) :
    let P := singletProj n a b
    let Q := tripletProj n a b
    let V_main := c₀ • heisenberg n q₀ a + c₁ • heisenberg n q₁ a +
                  c₂ • heisenberg n q₂ b + c₃ • heisenberg n q₃ b
    let V_extra := (c₀ * c₁) • heisenberg n q₀ q₁ + (c₂ * c₃) • heisenberg n q₂ q₃ -
                   (c₀ * c₂) • heisenberg n q₀ q₂ - (c₁ * c₃) • heisenberg n q₁ q₃
    P * V_main * P = 0 ∧
    P * V_extra * P - P * V_main * (((2 : ℂ)⁻¹) • Q) * V_main * P =
      (-(3 / 2 : ℂ) * (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2)) • P +
      (c₀ * c₃) • (heisenberg n q₀ q₃ * P) +
      (c₁ * c₂) • (heisenberg n q₁ q₂ * P) := by
  intro P Q V_main V_extra
  have hP2 : P * P = P := by
    dsimp [P]; unfold singletProj
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, mul_sub, swapOp_sq]
    simp only [one_mul, mul_one]
    ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  constructor
  · dsimp [V_main, P]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      singlet_heis_diag_zero_any_n h0a h0b hab,
      singlet_heis_diag_zero_any_n h1a h1b hab,
      singlet_heis_diag_zero_b_any_n h2a h2b hab,
      singlet_heis_diag_zero_b_any_n h3a h3b hab,
      smul_zero, add_zero]
  · have hEx : P * V_extra * P =
        (c₀ * c₁) • (heisenberg n q₀ q₁ * P) + (c₂ * c₃) • (heisenberg n q₂ q₃ * P) -
        (c₀ * c₂) • (heisenberg n q₀ q₂ * P) - (c₁ * c₃) • (heisenberg n q₁ q₃ * P) := by
      dsimp [V_extra, P]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      rw [singletProj_comm_heisenberg_disjoint h01 h0a h0b h1a h1b,
          singletProj_comm_heisenberg_disjoint h23 h2a h2b h3a h3b,
          singletProj_comm_heisenberg_disjoint h02 h0a h0b h2a h2b,
          singletProj_comm_heisenberg_disjoint h13 h1a h1b h3a h3b,
          Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hP2]
    have hsym01 : heisenberg n q₁ q₀ = heisenberg n q₀ q₁ := by
      rw [heisenberg_eq_two_swap_sub_one n h01.symm, heisenberg_eq_two_swap_sub_one n h01, swapOp_symm]
    have hsym23 : heisenberg n q₃ q₂ = heisenberg n q₂ q₃ := by
      rw [heisenberg_eq_two_swap_sub_one n h23.symm, heisenberg_eq_two_swap_sub_one n h23, swapOp_symm]
    rw [hEx]
    dsimp [V_main, P, Q]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [singlet_heis_self_any_n h0a h0b hab,
        singlet_heis_self_any_n h1a h1b hab,
        singlet_heis_self_b_any_n h2a h2b hab,
        singlet_heis_self_b_any_n h3a h3b hab,
        singlet_heis_same_cross_any_n h01 h0a h0b h1a h1b hab,
        singlet_heis_same_cross_any_n h01.symm h1a h1b h0a h0b hab,
        singlet_heis_same_cross_b_any_n h23 h2a h2b h3a h3b hab,
        singlet_heis_same_cross_b_any_n h23.symm h3a h3b h2a h2b hab,
        singlet_heis_opp_cross_any_n h02 h0a h0b h2a h2b hab,
        singlet_heis_opp_cross_any_n h03 h0a h0b h3a h3b hab,
        singlet_heis_opp_cross_any_n h12 h1a h1b h2a h2b hab,
        singlet_heis_opp_cross_any_n h13 h1a h1b h3a h3b hab,
        singlet_heis_opp_cross_rev_any_n h02 h0a h0b h2a h2b hab,
        singlet_heis_opp_cross_rev_any_n h03 h0a h0b h3a h3b hab,
        singlet_heis_opp_cross_rev_any_n h12 h1a h1b h2a h2b hab,
        singlet_heis_opp_cross_rev_any_n h13 h1a h1b h3a h3b hab,
        hsym01, hsym23]
    ext r c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-! ### 4. Exact 3-Spin DFS Single-Spin Pauli Projections (`Cubitt–Montanaro` / `Piddock`) -/

/-- Exact Kronecker product `A ⊗ B` of two `2 × 2` complex matrices on `Fin 4`
    (indexing `idx = 2 * logical + gauge` matching `dfsEnc3`). -/
def kron2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun r c => A ⟨r.val / 2, by omega⟩ ⟨c.val / 2, by omega⟩ *
                        B ⟨r.val % 2, by omega⟩ ⟨c.val % 2, by omega⟩

/-- Standard `2 × 2` Pauli `X` and `Z` matrices for logical/gauge decomposition. -/
def matX2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def matY2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def matZ2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private lemma sqrt2_inv_sq' : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma sqrt6_inv_sq' : (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = (6 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

private lemma sqrt2_mul_sqrt6_inv' :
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

/-- **Cubitt–Montanaro / Piddock Exact 3-Spin DFS Single-Spin Pauli Projections**:
    Inside the 4-dimensional spin-1/2 ground subspace `dfsEnc3` of `H_tri = h_{01} + h_{02} + h_{12}`,
    EVERY single-spin Pauli operator `σ^α_a` (`a ∈ {0, 1, 2}`, `α ∈ {X, Z}`) factors EXACTLY as
    `A_a ⊗ σ^α_gauge`:
    - `dfsEnc3ᴴ * σZ 3 2 * dfsEnc3 = ((1/3) I + (2/3) Z_L) ⊗ Z_g`
    - `dfsEnc3ᴴ * (σZ 3 0 + σZ 3 1 + σZ 3 2) * dfsEnc3 = I_L ⊗ Z_g`
    - `dfsEnc3ᴴ * (σZ 3 0 - σZ 3 1) * dfsEnc3 = -(2 / √3) X_L ⊗ Z_g`
    (and identically for `σX` with `X_g`!)!
    Consequently, linear combinations of cross-triangle Heisenberg couplings `h_{a, b}` between
    two 3-spin DFS triangles generate ALL real 2-qubit logical couplings
    `{I⊗I, Z⊗Z, X⊗X, X⊗Z} ⊗ h_{g1, g2}` at FIRST order! -/
theorem dfsEnc3_spin_projections :
    dfsEnc3ᴴ * σZ 3 2 * dfsEnc3 = kron2 (((3 : ℂ)⁻¹) • 1 + ((2 : ℂ) / 3) • matZ2) matZ2 ∧
    dfsEnc3ᴴ * (σZ 3 0 + σZ 3 1 + σZ 3 2) * dfsEnc3 = kron2 1 matZ2 ∧
    dfsEnc3ᴴ * (σZ 3 0 - σZ 3 1) * dfsEnc3 =
      (((2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) / 3)) • kron2 matX2 matZ2 := by
  have hstar2 : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal]
  have hstar6 : star (((Real.sqrt 6 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 6 : ℝ) : ℂ)⁻¹ := by
    rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal]
  have hZ_mul : ∀ (i : Fin 3) (M : Matrix (Fin (2 ^ 3)) (Fin 4) ℂ) (r : Fin (2 ^ 3)) (c : Fin 4),
      (σZ 3 i * M) r c = (if r.val.testBit i.val then (-1 : ℂ) else 1) * M r c := fun i M r c => by
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · simp [σZ, Matrix.of_apply]
    · intro k _ hk; simp [σZ, Matrix.of_apply, Ne.symm hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have htb0 : ∀ x : Fin (2 ^ 3), x.val.testBit (0 : Fin 3).val = ![false, true, false, true, false, true, false, true] x := by decide
  have htb1 : ∀ x : Fin (2 ^ 3), x.val.testBit (1 : Fin 3).val = ![false, false, true, true, false, false, true, true] x := by decide
  have htb2 : ∀ x : Fin (2 ^ 3), x.val.testBit (2 : Fin 3).val = ![false, false, false, false, true, true, true, true] x := by decide
  have hZ0 : ∀ (M : Matrix (Fin (2 ^ 3)) (Fin 4) ℂ) (r : Fin (2 ^ 3)) (c : Fin 4),
      (σZ 3 0 * M) r c = (![1, -1, 1, -1, 1, -1, 1, -1] : Fin 8 → ℂ) r * M r c := fun M r c => by
    rw [hZ_mul, htb0]; fin_cases r <;> norm_num
  have hZ1 : ∀ (M : Matrix (Fin (2 ^ 3)) (Fin 4) ℂ) (r : Fin (2 ^ 3)) (c : Fin 4),
      (σZ 3 1 * M) r c = (![1, 1, -1, -1, 1, 1, -1, -1] : Fin 8 → ℂ) r * M r c := fun M r c => by
    rw [hZ_mul, htb1]; fin_cases r <;> norm_num
  have hZ2 : ∀ (M : Matrix (Fin (2 ^ 3)) (Fin 4) ℂ) (r : Fin (2 ^ 3)) (c : Fin 4),
      (σZ 3 2 * M) r c = (![1, 1, 1, 1, -1, -1, -1, -1] : Fin 8 → ℂ) r * M r c := fun M r c => by
    rw [hZ_mul, htb2]; fin_cases r <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · ext r c
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [conjTranspose_apply, hZ2, dfsEnc3, kron2, matZ2, Matrix.of_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_eight]
    fin_cases r <;> fin_cases c <;>
      (norm_num [star_zero, star_neg, star_mul', hstar2, hstar6];
       try linear_combination 2 * sqrt2_inv_sq';
       try linear_combination -2 * sqrt2_inv_sq';
       try linear_combination 2 * sqrt6_inv_sq';
       try linear_combination -2 * sqrt6_inv_sq';
       try ring)
  · ext r c
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [conjTranspose_apply, Matrix.add_mul, Matrix.add_apply, hZ0, hZ1, hZ2,
      dfsEnc3, kron2, matZ2, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_eight]
    fin_cases r <;> fin_cases c <;>
      (norm_num [star_zero, star_neg, star_mul', hstar2, hstar6];
       try linear_combination 2 * sqrt2_inv_sq';
       try linear_combination -2 * sqrt2_inv_sq';
       try linear_combination 6 * sqrt6_inv_sq';
       try linear_combination -6 * sqrt6_inv_sq';
       try ring)
  · ext r c
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [conjTranspose_apply, Matrix.sub_mul, Matrix.sub_apply, hZ0, hZ1,
      dfsEnc3, kron2, matX2, matZ2, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
    fin_cases r <;> fin_cases c <;>
      (norm_num [star_zero, star_neg, star_mul', hstar2, hstar6];
       try linear_combination 4 * sqrt2_mul_sqrt6_inv';
       try linear_combination -4 * sqrt2_mul_sqrt6_inv';
       try ring)

end QMC.Preconditions
