import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Bitwise

/-!
# Physical n-Qubit Spin Operators and SU(2) Algebra

This module defines the physical `n`-qubit Hilbert space `Fin (2^n) → ℂ`,
single-site Pauli operators `σX`, `σY`, `σZ`, raising/lowering operators `σPlus`, `σMinus`,
the Heisenberg bond interaction `heisenberg n i j = X_i X_j + Y_i Y_j + Z_i Z_j`,
the site-swap permutation operator `swapOp n i j`, singlet/triplet projectors,
triangle operators `A(i, j, l)`, and the total spin operators `totalSx`, `totalSy`,
`totalSz`, `totalSp`, `totalSm`, `totalS2`.

Main verified identities:
- `heisenberg_eq_two_swap_sub_one`: `h_{ij} = 2 • S_{ij} - I` for `i ≠ j`
- `totalSp_conjTranspose`: `(S⁺)ᴴ = S⁻`
- `comm_totalSz_totalSp`, `comm_totalSz_totalSm`, `comm_totalSp_totalSm`: `su(2)` algebra
- `swapOp_comm_totalSz`, `swapOp_comm_totalSp`, `swapOp_comm_totalSm`: swaps commute with total spin
- `two_mul_totalS2_eq`: `2 S² = (3n/2) I + ∑_{i < j} h_{ij}`
-/

namespace QMC.Spin

open Matrix BigOperators
open scoped ComplexOrder

/-! ### Bit-string operations on `Fin (2^n)` -/

lemma one_shiftLeft_lt_two_pow {n i : ℕ} (hi : i < n) : (1 <<< i) < 2 ^ n := by
  rw [Nat.shiftLeft_eq, one_mul]
  exact Nat.pow_lt_pow_right (by omega) hi

/-- Flip bit `i` of computational basis state `s : Fin (2^n)`. -/
def bitFlip (n : ℕ) (i : Fin n) (s : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨s.val ^^^ (1 <<< i.val), Nat.xor_lt_two_pow s.isLt (one_shiftLeft_lt_two_pow i.isLt)⟩

lemma testBit_one_shiftLeft (i k : ℕ) : (1 <<< i).testBit k = decide (k = i) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : i ≤ k
  · simp only [ge_iff_le, h, decide_true, Bool.true_and]
    cases hsub : k - i with
    | zero =>
        have hk : k = i := by omega
        simp [hk]
    | succ m =>
        have hk : k ≠ i := by omega
        simp [hk, Nat.testBit_succ]
  · have hk : k ≠ i := by omega
    simp [h, hk]

@[simp]
lemma bitFlip_testBit (n : ℕ) (i : Fin n) (s : Fin (2 ^ n)) (k : ℕ) :
    (bitFlip n i s).val.testBit k = if k = i.val then !s.val.testBit k else s.val.testBit k := by
  simp only [bitFlip, Nat.testBit_xor, testBit_one_shiftLeft]
  by_cases h : k = i.val
  · simp [h]
  · simp [h]

@[simp]
lemma bitFlip_bitFlip (n : ℕ) (i : Fin n) (s : Fin (2 ^ n)) :
    bitFlip n i (bitFlip n i s) = s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [bitFlip_testBit]
  split_ifs <;> simp

lemma bitFlip_comm (n : ℕ) (i j : Fin n) (s : Fin (2 ^ n)) :
    bitFlip n i (bitFlip n j s) = bitFlip n j (bitFlip n i s) := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [bitFlip_testBit]
  split_ifs <;> simp

lemma bitFlip_ne_self (n : ℕ) (i : Fin n) (s : Fin (2 ^ n)) :
    bitFlip n i s ≠ s := by
  intro h
  have ht := congrArg (fun x : Fin (2 ^ n) => x.val.testBit i.val) h
  simp only [bitFlip_testBit, ↓reduceIte] at ht
  cases hs : s.val.testBit i.val <;> simp [hs] at ht

lemma bitFlip_eq_iff (n : ℕ) (i : Fin n) (r c : Fin (2 ^ n)) :
    r = bitFlip n i c ↔ c = bitFlip n i r := by
  constructor <;> intro h <;> subst h <;> simp

lemma bitFlip_bitFlip_ne_self (n : ℕ) {i j : Fin n} (hij : i ≠ j) (s : Fin (2 ^ n)) :
    bitFlip n i (bitFlip n j s) ≠ s := by
  intro h
  have ht := congrArg (fun x : Fin (2 ^ n) => x.val.testBit i.val) h
  have hij' : i.val ≠ j.val := fun heq => hij (Fin.ext heq)
  simp only [bitFlip_testBit, ↓reduceIte, hij'] at ht
  cases hs : s.val.testBit i.val <;> simp [hs] at ht

/-- Swap bits `i` and `j` of computational basis state `s : Fin (2^n)`. -/
def bitSwap (n : ℕ) (i j : Fin n) (s : Fin (2 ^ n)) : Fin (2 ^ n) :=
  if s.val.testBit i.val = s.val.testBit j.val then s else bitFlip n i (bitFlip n j s)

lemma bitSwap_testBit (n : ℕ) (i j : Fin n) (s : Fin (2 ^ n)) (k : ℕ) :
    (bitSwap n i j s).val.testBit k =
      if k = i.val then s.val.testBit j.val
      else if k = j.val then s.val.testBit i.val
      else s.val.testBit k := by
  unfold bitSwap
  by_cases heq : s.val.testBit i.val = s.val.testBit j.val
  · simp only [heq, ↓reduceIte]
    by_cases hki : k = i.val
    · subst hki; simp [heq]
    · by_cases hkj : k = j.val
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  · simp only [heq, ↓reduceIte]
    have hij : i.val ≠ j.val := fun h => heq (by rw [h])
    by_cases hki : k = i.val
    · subst hki
      simp only [bitFlip_testBit, ↓reduceIte, hij]
      cases hi : s.val.testBit i.val <;> cases hj : s.val.testBit j.val <;> simp_all
    · by_cases hkj : k = j.val
      · subst hkj
        simp only [bitFlip_testBit, hki, ↓reduceIte]
        cases hi : s.val.testBit i.val <;> cases hj : s.val.testBit j.val <;> simp_all
      · simp [bitFlip_testBit, hki, hkj]

@[simp]
lemma bitSwap_self (n : ℕ) (i : Fin n) (s : Fin (2 ^ n)) : bitSwap n i i s = s := by
  simp [bitSwap]

lemma bitSwap_symm (n : ℕ) (i j : Fin n) (s : Fin (2 ^ n)) :
    bitSwap n i j s = bitSwap n j i s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [bitSwap_testBit]
  by_cases hki : k = i.val <;> by_cases hkj : k = j.val <;> simp_all

@[simp]
lemma bitSwap_bitSwap (n : ℕ) (i j : Fin n) (s : Fin (2 ^ n)) :
    bitSwap n i j (bitSwap n i j s) = s := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [bitSwap_testBit]
  by_cases hki : k = i.val <;> by_cases hkj : k = j.val <;> simp_all

lemma bitSwap_eq_iff (n : ℕ) (i j : Fin n) (r c : Fin (2 ^ n)) :
    r = bitSwap n i j c ↔ c = bitSwap n i j r := by
  constructor <;> intro h <;> subst h <;> simp

lemma bitSwap_bitFlip (n : ℕ) (i j k : Fin n) (s : Fin (2 ^ n)) :
    bitSwap n i j (bitFlip n k s) =
      bitFlip n (if k = i then j else if k = j then i else k) (bitSwap n i j s) := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro m
  simp only [bitSwap_testBit, bitFlip_testBit]
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte]
    by_cases hkj : k = j
    · subst hkj; by_cases hm : m = k.val <;> simp [hm]
    · have hkj' : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      by_cases hmi : m = k.val
      · subst hmi; simp [hkj', Ne.symm hkj']
      · by_cases hmj : m = j.val
        · subst hmj; simp [Ne.symm hkj']
        · simp [hmi, hmj]
  · simp only [hki, ↓reduceIte]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte]
      have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
      by_cases hmi : m = i.val
      · subst hmi; simp
      · by_cases hmj : m = k.val
        · subst hmj; simp [hki', Ne.symm hki']
        · simp [hmi, hmj]
    · simp only [hkj, ↓reduceIte]
      have hki' : i.val ≠ k.val := fun h => hki (Fin.ext h.symm)
      have hkj' : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
      by_cases hmi : m = i.val
      · subst hmi; simp [hki', hkj']
      · by_cases hmj : m = j.val
        · subst hmj; simp [hmi, hkj', hki']
        · by_cases hmk : m = k.val
          · subst hmk; simp [hmi, hmj]
          · simp [hmi, hmj, hmk]

/-- Number of `1` bits (Hamming weight) in `s : Fin (2^n)`. -/
def popcount (n : ℕ) (s : Fin (2 ^ n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n => s.val.testBit i.val).card

lemma popcount_bitSwap (n : ℕ) (i j : Fin n) (s : Fin (2 ^ n)) :
    popcount n (bitSwap n i j s) = popcount n s := by
  unfold popcount
  refine Finset.card_bij (fun k _ => if k = i then j else if k = j then i else k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [bitSwap_testBit] at hk
    by_cases hki : k = i
    · subst hki; simpa using hk
    · by_cases hkj : k = j
      · subst hkj
        have hji' : k.val ≠ i.val := fun h => hki (Fin.ext h)
        simpa [hki, hji'] using hk
      · have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
        have hkj' : k.val ≠ j.val := fun h => hkj (Fin.ext h)
        simpa [hki, hkj, hki', hkj'] using hk
  · intro k₁ _ k₂ _ heq
    by_cases h1i : k₁ = i <;> by_cases h1j : k₁ = j <;>
    by_cases h2i : k₂ = i <;> by_cases h2j : k₂ = j <;> simp_all
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨if b = i then j else if b = j then i else b, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitSwap_testBit]
      by_cases hbi : b = i
      · subst hbi
        by_cases hji : j = b
        · subst hji; simpa using hb
        · have hji' : j.val ≠ b.val := fun h => hji (Fin.ext h)
          simpa [hji'] using hb
      · by_cases hbj : b = j
        · subst hbj; simpa [hbi] using hb
        · have hbi' : b.val ≠ i.val := fun h => hbi (Fin.ext h)
          have hbj' : b.val ≠ j.val := fun h => hbj (Fin.ext h)
          simpa [hbi, hbj, hbi', hbj'] using hb
    · by_cases hbi : b = i <;> by_cases hbj : b = j <;> simp_all

lemma popcount_bitFlip_of_true (n : ℕ) (i : Fin n) (s : Fin (2 ^ n))
    (h : s.val.testBit i.val = true) :
    popcount n (bitFlip n i s) + 1 = popcount n s := by
  unfold popcount
  have hmem : i ∈ Finset.univ.filter (fun k : Fin n => s.val.testBit k.val) := by
    simp [h]
  have heq : (Finset.univ.filter fun k : Fin n => (bitFlip n i s).val.testBit k.val) =
      (Finset.univ.filter fun k : Fin n => s.val.testBit k.val).erase i := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, bitFlip_testBit]
    by_cases hki : k = i
    · subst hki; simp [h]
    · have hki' : k.val ≠ i.val := fun heq => hki (Fin.ext heq)
      simp [hki, hki']
  rw [heq, Finset.card_erase_add_one hmem]

lemma popcount_bitFlip_of_false (n : ℕ) (i : Fin n) (s : Fin (2 ^ n))
    (h : s.val.testBit i.val = false) :
    popcount n (bitFlip n i s) = popcount n s + 1 := by
  have ht : (bitFlip n i s).val.testBit i.val = true := by
    simp [bitFlip_testBit, h]
  have h1 := popcount_bitFlip_of_true n i (bitFlip n i s) ht
  simpa using h1.symm

noncomputable section

/-! ### Physical spin operators on `(ℂ²)^{⊗ n}` -/

/-- Single-qubit Pauli `X` on site `i` of an `n`-qubit system. -/
def σX (n : ℕ) (i : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun r c => if r = bitFlip n i c then 1 else 0

/-- Single-qubit Pauli `Y` on site `i` of an `n`-qubit system. -/
def σY (n : ℕ) (i : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun r c =>
    if r = bitFlip n i c then (if c.val.testBit i.val then -Complex.I else Complex.I) else 0

/-- Single-qubit Pauli `Z` on site `i` of an `n`-qubit system. -/
def σZ (n : ℕ) (i : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun r c =>
    if r = c then (if c.val.testBit i.val then -1 else 1) else 0

/-- Single-qubit raising operator `σ⁺_i = (X_i + i Y_i)/2` (`|1⟩ ↦ |0⟩`). -/
def σPlus (n : ℕ) (i : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun r c => if r = bitFlip n i c ∧ c.val.testBit i.val = true then 1 else 0

/-- Single-qubit lowering operator `σ⁻_i = (X_i - i Y_i)/2` (`|0⟩ ↦ |1⟩`). -/
def σMinus (n : ℕ) (i : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun r c => if r = bitFlip n i c ∧ c.val.testBit i.val = false then 1 else 0

/-- Two-site swap permutation matrix `SWAP_{ij}` on `n` qubits. -/
def swapOp (n : ℕ) (i j : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun r c => if r = bitSwap n i j c then 1 else 0

/-- Heisenberg antiferromagnetic bond interaction `h_{ij} = X_i X_j + Y_i Y_j + Z_i Z_j`. -/
def heisenberg (n : ℕ) (i j : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  σX n i * σX n j + σY n i * σY n j + σZ n i * σZ n j

/-- Singlet projector `p_{ij} = (I - SWAP_{ij}) / 2 = (I - h_{ij}) / 4`. -/
def singletProj (n : ℕ) (i j : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((2 : ℂ)⁻¹) • (1 - swapOp n i j)

/-- Triplet projector `q_{ij} = (I + SWAP_{ij}) / 2 = (3I + h_{ij}) / 4`. -/
def tripletProj (n : ℕ) (i j : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((2 : ℂ)⁻¹) • (1 + swapOp n i j)

/-- Triangle operator `A(i, j, l) = 3I + h_{ij} + h_{il} + h_{jl}`. -/
def triangleOp (n : ℕ) (i j l : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (3 : ℂ) • 1 + heisenberg n i j + heisenberg n i l + heisenberg n j l

/-! ### Basic algebraic properties of Pauli & swap operators -/

lemma σX_isHermitian (n : ℕ) (i : Fin n) : (σX n i).IsHermitian := by
  ext r c
  simp only [conjTranspose_apply, σX, of_apply]
  by_cases h : c = bitFlip n i r
  · have h' : r = bitFlip n i c := (bitFlip_eq_iff n i r c).mpr h
    rw [if_pos h, if_pos h', star_one]
  · have h' : r ≠ bitFlip n i c := fun hr => h ((bitFlip_eq_iff n i r c).mp hr)
    rw [if_neg h, if_neg h', star_zero]

lemma σY_isHermitian (n : ℕ) (i : Fin n) : (σY n i).IsHermitian := by
  ext r c
  simp only [conjTranspose_apply, σY, of_apply]
  by_cases h : c = bitFlip n i r
  · have h' : r = bitFlip n i c := (bitFlip_eq_iff n i r c).mpr h
    subst h'
    simp only [bitFlip_bitFlip, ↓reduceIte, bitFlip_testBit]
    cases hc : c.val.testBit i.val <;> simp
  · have h' : r ≠ bitFlip n i c := fun hr => h ((bitFlip_eq_iff n i r c).mp hr)
    simp [h, h']

lemma σZ_isHermitian (n : ℕ) (i : Fin n) : (σZ n i).IsHermitian := by
  ext r c
  simp only [conjTranspose_apply, σZ, of_apply]
  by_cases h : c = r
  · subst h; split_ifs <;> simp
  · have h' : r ≠ c := Ne.symm h
    simp [h, h']

lemma swapOp_isHermitian (n : ℕ) (i j : Fin n) : (swapOp n i j).IsHermitian := by
  ext r c
  simp only [conjTranspose_apply, swapOp, of_apply]
  by_cases h : c = bitSwap n i j r
  · have h' : r = bitSwap n i j c := (bitSwap_eq_iff n i j r c).mpr h
    rw [if_pos h, if_pos h', star_one]
  · have h' : r ≠ bitSwap n i j c := fun hr => h ((bitSwap_eq_iff n i j r c).mp hr)
    rw [if_neg h, if_neg h', star_zero]

lemma swapOp_mul_self (n : ℕ) (i j : Fin n) : swapOp n i j * swapOp n i j = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [swapOp, of_apply]
  rw [Finset.sum_eq_single (bitSwap n i j c)]
  · by_cases h : r = c
    · subst h; simp
    · have h' : r ≠ bitSwap n i j (bitSwap n i j c) := by simpa using h
      simp [h, h']
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma swapOp_symm (n : ℕ) (i j : Fin n) : swapOp n i j = swapOp n j i := by
  ext r c
  simp [swapOp, bitSwap_symm]

lemma σPlus_eq (n : ℕ) (i : Fin n) :
    σPlus n i = ((2 : ℂ)⁻¹) • (σX n i + Complex.I • σY n i) := by
  ext r c
  simp only [σPlus, σX, σY, smul_apply, add_apply, of_apply, smul_eq_mul]
  by_cases h : r = bitFlip n i c
  · subst h
    cases hc : c.val.testBit i.val <;> simp [hc] <;> ring_nf <;> simp [Complex.I_sq]
  · simp [h]

lemma σMinus_eq (n : ℕ) (i : Fin n) :
    σMinus n i = ((2 : ℂ)⁻¹) • (σX n i - Complex.I • σY n i) := by
  ext r c
  simp only [σMinus, σX, σY, smul_apply, sub_apply, of_apply, smul_eq_mul]
  by_cases h : r = bitFlip n i c
  · subst h
    cases hc : c.val.testBit i.val <;> simp [hc] <;> ring_nf <;> simp [Complex.I_sq]
  · simp [h]

lemma σPlus_conjTranspose (n : ℕ) (i : Fin n) : (σPlus n i)ᴴ = σMinus n i := by
  ext r c
  simp only [conjTranspose_apply, σPlus, σMinus, of_apply]
  by_cases h : c = bitFlip n i r
  · have h' : r = bitFlip n i c := (bitFlip_eq_iff n i r c).mpr h
    subst h'
    simp only [bitFlip_bitFlip, ↓reduceIte, bitFlip_testBit, true_and]
    cases hc : c.val.testBit i.val <;> simp
  · have h' : r ≠ bitFlip n i c := fun hr => h ((bitFlip_eq_iff n i r c).mp hr)
    simp [h, h']

lemma σMinus_conjTranspose (n : ℕ) (i : Fin n) : (σMinus n i)ᴴ = σPlus n i := by
  rw [← σPlus_conjTranspose, conjTranspose_conjTranspose]

/-- Fundamental identity: the Heisenberg bond `X_i X_j + Y_i Y_j + Z_i Z_j` equals
    `2 • SWAP_{ij} - I` for distinct sites `i ≠ j`. -/
theorem heisenberg_eq_two_swap_sub_one (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    heisenberg n i j = (2 : ℂ) • swapOp n i j - 1 := by
  ext r c
  simp only [heisenberg, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.one_apply, smul_eq_mul]
  simp only [σX, σY, σZ, swapOp, of_apply]
  -- Evaluate each of the three sums by isolating the single nonzero index `k`
  have hX : (∑ k : Fin (2 ^ n), (if r = bitFlip n i k then (1 : ℂ) else 0) *
      (if k = bitFlip n j c then 1 else 0)) =
      if r = bitFlip n i (bitFlip n j c) then 1 else 0 := by
    rw [Finset.sum_eq_single (bitFlip n j c)]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hY : (∑ k : Fin (2 ^ n),
      (if r = bitFlip n i k then (if k.val.testBit i.val then -Complex.I else Complex.I) else 0) *
      (if k = bitFlip n j c then (if c.val.testBit j.val then -Complex.I else Complex.I) else 0)) =
      if r = bitFlip n i (bitFlip n j c) then
        (if c.val.testBit i.val then -Complex.I else Complex.I) *
        (if c.val.testBit j.val then -Complex.I else Complex.I)
      else 0 := by
    rw [Finset.sum_eq_single (bitFlip n j c)]
    · have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [↓reduceIte, bitFlip_testBit, hij']
      split_ifs <;> simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hZ : (∑ k : Fin (2 ^ n),
      (if r = k then (if k.val.testBit i.val then (-1 : ℂ) else 1) else 0) *
      (if k = c then (if c.val.testBit j.val then -1 else 1) else 0)) =
      if r = c then
        (if c.val.testBit i.val then (-1 : ℂ) else 1) *
        (if c.val.testBit j.val then -1 else 1)
      else 0 := by
    rw [Finset.sum_eq_single c]
    · simp only [↓reduceIte]; split_ifs <;> simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hX, hY, hZ]
  unfold bitSwap
  have hne : bitFlip n i (bitFlip n j c) ≠ c := bitFlip_bitFlip_ne_self n hij c
  have hne' : c ≠ bitFlip n i (bitFlip n j c) := hne.symm
  cases hi : c.val.testBit i.val <;> cases hj : c.val.testBit j.val
  · by_cases hrc : r = c
    · rw [hrc]; simp [hne']; ring
    · by_cases hrf : r = bitFlip n i (bitFlip n j c)
      · rw [hrf]; simp [hne]
      · simp [hrc, hrf]
  · by_cases hrc : r = c
    · rw [hrc]; simp [hne']
    · by_cases hrf : r = bitFlip n i (bitFlip n j c)
      · rw [hrf]; simp [hne]; ring
      · simp [hrc, hrf]
  · by_cases hrc : r = c
    · rw [hrc]; simp [hne']
    · by_cases hrf : r = bitFlip n i (bitFlip n j c)
      · rw [hrf]; simp [hne]; ring
      · simp [hrc, hrf]
  · by_cases hrc : r = c
    · rw [hrc]; simp [hne']; ring
    · by_cases hrf : r = bitFlip n i (bitFlip n j c)
      · rw [hrf]; simp [hne]
      · simp [hrc, hrf]

lemma heisenberg_isHermitian (n : ℕ) (i j : Fin n) : (heisenberg n i j).IsHermitian := by
  by_cases hij : i = j
  · subst hij
    unfold heisenberg
    have hX := σX_isHermitian n i
    have hY := σY_isHermitian n i
    have hZ := σZ_isHermitian n i
    have h1 : (σX n i * σX n i).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, hX.eq]
    have h2 : (σY n i * σY n i).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, hY.eq]
    have h3 : (σZ n i * σZ n i).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, hZ.eq]
    exact (h1.add h2).add h3
  · rw [heisenberg_eq_two_swap_sub_one n hij]
    have h2 : ((2 : ℂ) • swapOp n i j).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, (swapOp_isHermitian n i j).eq]
      simp
    exact h2.sub isHermitian_one

lemma σX_mul_self (n : ℕ) (i : Fin n) : σX n i * σX n i = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [σX, of_apply]
  rw [Finset.sum_eq_single (bitFlip n i c)]
  · simp [bitFlip_bitFlip]
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma σY_mul_self (n : ℕ) (i : Fin n) : σY n i * σY n i = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [σY, of_apply]
  rw [Finset.sum_eq_single (bitFlip n i c)]
  · simp only [↓reduceIte, bitFlip_bitFlip, bitFlip_testBit]
    by_cases hrc : r = c
    · subst hrc
      cases hc : r.val.testBit i.val <;> simp
    · simp [hrc]
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma σZ_mul_self (n : ℕ) (i : Fin n) : σZ n i * σZ n i = 1 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [σZ, of_apply]
  rw [Finset.sum_eq_single c]
  · by_cases hrc : r = c
    · subst hrc; cases hc : r.val.testBit i.val <;> simp
    · simp [hrc]
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Total spin operators and `su(2)` commutation relations -/

def totalSx (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((2 : ℂ)⁻¹) • ∑ i : Fin n, σX n i

def totalSy (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((2 : ℂ)⁻¹) • ∑ i : Fin n, σY n i

def totalSz (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((2 : ℂ)⁻¹) • ∑ i : Fin n, σZ n i

def totalSp (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ∑ i : Fin n, σPlus n i

def totalSm (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ∑ i : Fin n, σMinus n i

def totalS2 (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  totalSx n * totalSx n + totalSy n * totalSy n + totalSz n * totalSz n

lemma totalSp_conjTranspose (n : ℕ) : (totalSp n)ᴴ = totalSm n := by
  simp only [totalSp, totalSm, conjTranspose_sum, σPlus_conjTranspose]

lemma totalSm_conjTranspose (n : ℕ) : (totalSm n)ᴴ = totalSp n := by
  rw [← totalSp_conjTranspose, conjTranspose_conjTranspose]

lemma totalSz_isHermitian (n : ℕ) : (totalSz n).IsHermitian := by
  rw [IsHermitian, totalSz, conjTranspose_smul, conjTranspose_sum]
  simp only [σZ_isHermitian, IsHermitian.eq]
  have : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [RCLike.star_def, map_inv₀, map_ofNat]
  rw [this]

/-- Explicit diagonal form of `totalSz n`: eigenvalue `n/2 - popcount(s)` on `|s⟩`. -/
lemma totalSz_apply (n : ℕ) (r c : Fin (2 ^ n)) :
    totalSz n r c = if r = c then ((n : ℂ) / 2 - (popcount n c : ℂ)) else 0 := by
  rw [totalSz, Matrix.smul_apply, Matrix.sum_apply]
  simp only [σZ, of_apply, smul_eq_mul]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte]
    have hsplit : (∑ i : Fin n, if r.val.testBit i.val then (-1 : ℂ) else 1) =
        (n : ℂ) - 2 * (popcount n r : ℂ) := by
      unfold popcount
      have h1 : (∑ i : Fin n, if r.val.testBit i.val then (-1 : ℂ) else 1) =
          ∑ i : Fin n, ((1 : ℂ) - if r.val.testBit i.val then 2 else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        cases r.val.testBit i.val <;> norm_num
      rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsplit]
    ring
  · simp [hrc]

/-- Commutator `[S^z, S^+] = S^+`. -/
theorem comm_totalSz_totalSp (n : ℕ) :
    totalSz n * totalSp n - totalSp n * totalSz n = totalSp n := by
  ext r c
  simp only [Matrix.sub_apply, Matrix.mul_apply, totalSz_apply, totalSp, Matrix.sum_apply, σPlus, of_apply]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp only [↓reduceIte, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : r = bitFlip n i c ∧ c.val.testBit i.val = true
      · obtain ⟨hrc, hc⟩ := h
        simp only [hrc, hc, and_self, ↓reduceIte, mul_one, one_mul]
        have hpop := popcount_bitFlip_of_true n i c hc
        have hpopC : (popcount n (bitFlip n i c) : ℂ) + 1 = (popcount n c : ℂ) := by
          exact_mod_cast hpop
        linear_combination -hpopC
      · simp [h]
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Commutator `[S^z, S^-] = -S^-`. -/
theorem comm_totalSz_totalSm (n : ℕ) :
    totalSz n * totalSm n - totalSm n * totalSz n = -totalSm n := by
  have h := congrArg Matrix.conjTranspose (comm_totalSz_totalSp n)
  simp only [conjTranspose_sub, conjTranspose_mul, totalSp_conjTranspose,
    (totalSz_isHermitian n).eq] at h
  -- `S^- * S^z - S^z * S^- = S^-`
  calc totalSz n * totalSm n - totalSm n * totalSz n
      = -(totalSm n * totalSz n - totalSz n * totalSm n) := by abel
    _ = -totalSm n := by rw [h]

/-- Commutator `[S^+, S^-] = 2 S^z`. -/
theorem comm_totalSp_totalSm (n : ℕ) :
    totalSp n * totalSm n - totalSm n * totalSp n = (2 : ℂ) • totalSz n := by
  -- First compute single-site commutators `[σ^+_i, σ^-_j]`
  have hsingle : ∀ i j : Fin n,
      σPlus n i * σMinus n j - σMinus n j * σPlus n i =
        if i = j then σZ n i else 0 := by
    intro i j
    ext r c
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [σPlus, σMinus, of_apply]
    have h1 : (∑ k : Fin (2 ^ n),
        (if r = bitFlip n i k ∧ k.val.testBit i.val = true then (1 : ℂ) else 0) *
        (if k = bitFlip n j c ∧ c.val.testBit j.val = false then 1 else 0)) =
        if r = bitFlip n i (bitFlip n j c) ∧ (bitFlip n j c).val.testBit i.val = true ∧
            c.val.testBit j.val = false then 1 else 0 := by
      rw [Finset.sum_eq_single (bitFlip n j c)]
      · split_ifs <;> simp_all
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h2 : (∑ k : Fin (2 ^ n),
        (if r = bitFlip n j k ∧ k.val.testBit j.val = false then (1 : ℂ) else 0) *
        (if k = bitFlip n i c ∧ c.val.testBit i.val = true then 1 else 0)) =
        if r = bitFlip n j (bitFlip n i c) ∧ (bitFlip n i c).val.testBit j.val = false ∧
            c.val.testBit i.val = true then 1 else 0 := by
      rw [Finset.sum_eq_single (bitFlip n i c)]
      · split_ifs <;> simp_all
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1, h2]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, bitFlip_bitFlip, bitFlip_testBit, σZ, of_apply]
      by_cases hrc : r = c
      · subst hrc; cases hc : r.val.testBit i.val <;> simp
      · simp [hrc]
    · simp only [hij, ↓reduceIte, Matrix.zero_apply]
      have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hji' : j.val ≠ i.val := Ne.symm hij'
      rw [bitFlip_comm n j i c]
      simp only [bitFlip_testBit, hij', hji', ↓reduceIte]
      by_cases hcond : r = bitFlip n i (bitFlip n j c) ∧
          c.val.testBit i.val = true ∧ c.val.testBit j.val = false
      · obtain ⟨hrc, hi, hj⟩ := hcond
        simp [hrc, hi, hj]
      · by_cases hA : r = bitFlip n i (bitFlip n j c) ∧
            c.val.testBit i.val = true ∧ c.val.testBit j.val = false
        · exact (hcond hA).elim
        · have hB : ¬(r = bitFlip n i (bitFlip n j c) ∧
              c.val.testBit j.val = false ∧ c.val.testBit i.val = true) :=
            fun h => hcond ⟨h.1, h.2.2, h.2.1⟩
          simp [hA, hB]
  calc totalSp n * totalSm n - totalSm n * totalSp n
      = (∑ i : Fin n, ∑ j : Fin n, σPlus n i * σMinus n j) -
        (∑ i : Fin n, ∑ j : Fin n, σMinus n j * σPlus n i) := by
          unfold totalSp totalSm
          have hA : (∑ i : Fin n, σPlus n i) * (∑ j : Fin n, σMinus n j) =
              ∑ i : Fin n, ∑ j : Fin n, σPlus n i * σMinus n j := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
          have hB : (∑ j : Fin n, σMinus n j) * (∑ i : Fin n, σPlus n i) =
              ∑ i : Fin n, ∑ j : Fin n, σMinus n j * σPlus n i := by
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
          rw [hA, hB]
    _ = ∑ i : Fin n, ∑ j : Fin n, (σPlus n i * σMinus n j - σMinus n j * σPlus n i) := by
          simp only [Finset.sum_sub_distrib]
    _ = ∑ i : Fin n, ∑ j : Fin n, (if i = j then σZ n i else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsingle i j
    _ = ∑ i : Fin n, σZ n i := by
          refine Finset.sum_congr rfl fun i _ => by simp
    _ = (2 : ℂ) • totalSz n := by
          simp only [totalSz, smul_smul]
          norm_num

/-! ### Every swap commutes with total spin operators -/

lemma swapOp_comm_totalSz (n : ℕ) (i j : Fin n) :
    swapOp n i j * totalSz n = totalSz n * swapOp n i j := by
  ext r c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [swapOp, totalSz_apply, of_apply]
  rw [Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte]
      by_cases h : r = bitSwap n i j c
      · subst h; simp [popcount_bitSwap]
      · simp [h]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk; simp [hk]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma swapOp_mul_σPlus_mul_swapOp (n : ℕ) (i j k : Fin n) :
    swapOp n i j * σPlus n k * swapOp n i j =
      σPlus n (if k = i then j else if k = j then i else k) := by
  ext r c
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  simp only [swapOp, σPlus, of_apply]
  have hlhs :
      (∑ x : Fin (2 ^ n),
        (∑ y : Fin (2 ^ n), (if r = bitSwap n i j y then (1 : ℂ) else 0) *
          (if y = bitFlip n k x ∧ x.val.testBit k.val = true then 1 else 0)) *
        (if x = bitSwap n i j c then 1 else 0)) =
      if r = bitSwap n i j (bitFlip n k (bitSwap n i j c)) ∧
          (bitSwap n i j c).val.testBit k.val = true then 1 else 0 := by
    rw [Finset.sum_eq_single (bitSwap n i j c)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (bitFlip n k (bitSwap n i j c))]
      · split_ifs <;> simp_all
      · intro y _ hy; simp [hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hlhs, bitSwap_bitFlip, bitSwap_bitSwap, bitSwap_testBit]
  by_cases hki : k = i
  · subst hki; simp
  · by_cases hkj : k = j
    · subst hkj
      have hji' : k.val ≠ i.val := fun h => hki (Fin.ext h)
      simp [hki, hji']
    · have hki' : k.val ≠ i.val := fun h => hki (Fin.ext h)
      have hkj' : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      simp [hki, hkj, hki', hkj']

lemma swapOp_comm_totalSp (n : ℕ) (i j : Fin n) :
    swapOp n i j * totalSp n = totalSp n * swapOp n i j := by
  have hconj : swapOp n i j * totalSp n * swapOp n i j = totalSp n := by
    simp only [totalSp, Finset.mul_sum, Finset.sum_mul, swapOp_mul_σPlus_mul_swapOp]
    refine Finset.sum_bij (fun k _ => if k = i then j else if k = j then i else k)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro k₁ _ k₂ _ heq
      by_cases h1i : k₁ = i <;> by_cases h1j : k₁ = j <;>
      by_cases h2i : k₂ = i <;> by_cases h2j : k₂ = j <;> simp_all
    · intro b _
      refine ⟨if b = i then j else if b = j then i else b, Finset.mem_univ _, ?_⟩
      by_cases hbi : b = i <;> by_cases hbj : b = j <;> simp_all
  calc swapOp n i j * totalSp n
      = swapOp n i j * totalSp n * (swapOp n i j * swapOp n i j) := by
          rw [swapOp_mul_self, mul_one]
    _ = (swapOp n i j * totalSp n * swapOp n i j) * swapOp n i j := by
          simp only [Matrix.mul_assoc]
    _ = totalSp n * swapOp n i j := by rw [hconj]

lemma swapOp_comm_totalSm (n : ℕ) (i j : Fin n) :
    swapOp n i j * totalSm n = totalSm n * swapOp n i j := by
  have h := congrArg Matrix.conjTranspose (swapOp_comm_totalSp n i j)
  simp only [conjTranspose_mul, (swapOp_isHermitian n i j).eq, totalSp_conjTranspose] at h
  exact h.symm

/-- Total spin squared expressed in terms of Heisenberg interactions:
    `2 S² = (3n/2) I + ∑_{i < j} h_{ij}` (equivalently `4 S² = 3n I + ∑_{i ≠ j} h_{ij}`). -/
theorem four_mul_totalS2_eq (n : ℕ) :
    (4 : ℂ) • totalS2 n =
      ((3 * n : ℕ) : ℂ) • 1 + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, heisenberg n i j := by
  have h4 : (4 : ℂ) • totalS2 n =
      (∑ i : Fin n, σX n i) * (∑ j : Fin n, σX n j) +
      (∑ i : Fin n, σY n i) * (∑ j : Fin n, σY n j) +
      (∑ i : Fin n, σZ n i) * (∑ j : Fin n, σZ n j) := by
    simp only [totalS2, totalSx, totalSy, totalSz, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_smul]
    norm_num
  rw [h4]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n,
        (σX n i * σX n j + σY n i * σY n j + σZ n i * σZ n j)) =
      (∑ i : Fin n, (σX n i * σX n i + σY n i * σY n i + σZ n i * σZ n i)) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, heisenberg n i j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rfl
  rw [hsplit]
  congr 1
  have hdiag : ∀ i : Fin n,
      σX n i * σX n i + σY n i * σY n i + σZ n i * σZ n i = (3 : ℂ) • 1 := by
    intro i
    rw [σX_mul_self, σY_mul_self, σZ_mul_self]
    ext r c
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext r c
  simp only [Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem two_mul_totalS2_eq (n : ℕ) :
    (2 : ℂ) • totalS2 n =
      (((3 * n : ℕ) : ℂ) / 2) • 1 +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), heisenberg n i j := by
  -- Use `heisenberg n i j = heisenberg n j i` for `i ≠ j`
  have hsym : ∀ i j : Fin n, i ≠ j → heisenberg n i j = heisenberg n j i := by
    intro i j hij
    rw [heisenberg_eq_two_swap_sub_one n hij, heisenberg_eq_two_swap_sub_one n hij.symm,
        swapOp_symm]
  have hdouble :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, heisenberg n i j) =
      (2 : ℂ) • ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), heisenberg n i j := by
    have hpart : ∀ i : Fin n,
        (∑ j ∈ Finset.univ.erase i, heisenberg n i j) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), heisenberg n i j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), heisenberg n i j) := by
      intro i
      rw [← Finset.sum_union]
      · congr 1
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact ⟨fun h => lt_or_gt_of_ne h.symm, fun h => h.elim ne_of_gt ne_of_lt⟩
      · rw [Finset.disjoint_filter]
        intro j _ h1 h2; exact lt_asymm h1 h2
    simp_rw [hpart, Finset.sum_add_distrib]
    have hflip :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), heisenberg n i j) =
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), heisenberg n i j) := by
      have hrew : ∀ (p : Fin n → Fin n → Prop) [∀ a b, Decidable (p a b)] (f : Fin n → Fin n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => p i j), f i j) =
          ∑ i : Fin n, ∑ j : Fin n, if p i j then f i j else 0 := by
        intro p _ f
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
      rw [hrew, hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · exact hsym j i (ne_of_gt h)
      · rfl
    rw [hflip, two_smul]
  have h4 := four_mul_totalS2_eq n
  rw [hdouble] at h4
  have h2 := congrArg (fun M => ((2 : ℂ)⁻¹) • M) h4
  simp only [smul_add, smul_smul] at h2
  have hc1 : ((2 : ℂ)⁻¹ * 4) = 2 := by norm_num
  have hc2 : ((2 : ℂ)⁻¹ * 2) = 1 := by norm_num
  have hc3 : ((2 : ℂ)⁻¹ * ((3 * n : ℕ) : ℂ)) = (((3 * n : ℕ) : ℂ) / 2) := by ring
  rw [hc1, hc2, hc3, one_smul] at h2
  exact h2

end
end QMC.Spin
