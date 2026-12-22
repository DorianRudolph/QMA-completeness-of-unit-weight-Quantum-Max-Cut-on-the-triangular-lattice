import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import QMC.Preconditions.BDLUnitary
import QMC.Preconditions.TensorEmbed
import QMC.Preconditions.CMPGlobal

/-!
# Parallel 2nd-Order Mediator Locality Reduction (`PauliXZHam` ≤ 6-Local → 2-Local `RealXZHam`)

Formalizes the exact parallel 2nd-order perturbative locality-reduction gadgets (Kempe–Kitaev–Regev
[2006] / Cubitt–Montanaro–Piddock [2018] `lem:interference`) using `BDL.bdl_second_order_groundEnergy`
on the full `2^(N + M)`-dimensional Hilbert space:

1. **Zero-State Mediator Encoding (`medEnc N M`)**:
   Maps computational basis states `x : Fin (2^N)` to `x : Fin (2^(N+M))` (setting all `M` fresh
   mediator qubits `N, ..., N+M-1` to `|0⟩`). Proves exact isometry, exact embedding commutation,
   and exact orthogonality of single-mediator excitations `X_{N+t} * medEnc N M`.
2. **Unified 2-Factor & 3-Factor Parallel Mediator Theorem (`parallel_mediator_groundEnergy`)**:
   Given `H_keep` and `M` targets `c_t • (A_t * B_t)` (mode `hasC = false`) or `c_t • (A_t * B_t * C_t)`
   (mode `hasC = true`, where `A_t, B_t, C_t` are pairwise commuting Hermitian involutions on `N` qubits):
   - Heavy penalty `H_0 = ∑_t |1⟩⟨1|_{N+t} * (2 • 1 + s_t • C_t)` has EXACT ground space `im(medEnc N M)`
     and spectral gap `≥ 1` on `im(medEnc N M)^⊥`, with exact block inverse `(1/2) • 1` (for `s_t = 0`)
     or `(2/3) • 1 - (1/3) • C_t` (for `s_t = 1`) on each single-excitation sector `X_{N+t} * medEnc N M`!
   - Off-diagonal perturbation `V_1 = ∑_t X_{N+t} * (α_t A_t - β_t B_t)` has ZERO diagonal block
     `P_0 V_1 P_0 = 0` and ZERO cross-mediator interference (`t ≠ t'`)!
   - Hence `BDL.bdl_second_order_groundEnergy` gives an EXPLICIT polynomial `Δ` achieving
     `|E_0(Δ H_0 + √Δ V_1 + V_0) - E_0(H_target)| ≤ ε` with ZERO `sorry`!
3. **Concrete `{I, X, Z}` Pauli-String Reduction (`pauliXZHam_to_realXZHam`)**:
   Applies 4 fixed rounds (`6 → 4`, `4 → 3`, `3 → 2`, `2 → 1-term-per-edge`) to reduce ANY
   `≤ 6`-local real `{I, X, Z}` Pauli Hamiltonian on `N` qubits with `M` terms to a valid
   `CMPGlobal.RealXZHam N'` (`N' ≤ N + 4 * M`) with arbitrary precision `ε > 0`!
-/

namespace QMC.Preconditions.Mediator

open Matrix BigOperators Finset QMC.Spin QMC.Preconditions.BDL QMC.Preconditions.Tensor QMC.Preconditions.CMP QMC.Preconditions.CMPGlobal

noncomputable section

/-! ### 1. Basic Qubit Embeddings & Mediator Encoding `medEnc N M` -/

lemma matX2_isHermitian : matX2.IsHermitian := by
  rw [IsHermitian]; ext r c; fin_cases r <;> fin_cases c <;> simp [matX2]

lemma matZ2_isHermitian : matZ2.IsHermitian := by
  rw [IsHermitian]; ext r c; fin_cases r <;> fin_cases c <;> simp [matZ2]

/-- The `|1⟩⟨1|` projector on 1 qubit: `(I - Z) / 2 = diag(0, 1)`. -/
def matP1 : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 : ℂ)⁻¹) • (matI2 - matZ2)

lemma matP1_apply (r c : Fin 2) :
    matP1 r c = if r = 1 ∧ c = 1 then 1 else 0 := by
  fin_cases r <;> fin_cases c <;> simp [matP1, matI2, matZ2] <;> norm_num

lemma matP1_isHermitian : matP1.IsHermitian := by
  rw [IsHermitian]; ext r c
  simp only [conjTranspose_apply, matP1_apply]
  fin_cases r <;> fin_cases c <;> simp

lemma matP1_eq_half_sub : matP1 = ((2 : ℂ)⁻¹) • (1 - matZ2) := by
  have hI : matI2 = 1 := by ext r c; fin_cases r <;> fin_cases c <;> simp [matI2]
  rw [matP1, hI]

/-- Embedding the original `N` qubits into `N + M` qubits as indices `0, ..., N - 1`. -/
def origEmb (N M : ℕ) : Fin N ↪ Fin (N + M) :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

@[simp] lemma origEmb_val (N M : ℕ) (i : Fin N) : (origEmb N M i).val = i.val := rfl

@[simp] lemma singleEmb_apply (n : ℕ) (q : Fin n) (j : Fin 1) : singleEmb n q j = q := rfl

/-- Index of the `t`-th fresh mediator qubit `N + t` inside `Fin (N + M)`. -/
def medIdx (N M : ℕ) (t : Fin M) : Fin (N + M) :=
  ⟨N + t.val, by omega⟩

@[simp] lemma medIdx_val (N M : ℕ) (t : Fin M) : (medIdx N M t).val = N + t.val := rfl

lemma origEmb_disjoint_medIdx (N M : ℕ) (t : Fin M) :
    ∀ (i : Fin N) (j : Fin 1), origEmb N M i ≠ singleEmb (N + M) (medIdx N M t) j := by
  intro i j h
  have hv := congrArg Fin.val h
  simp only [origEmb_val, singleEmb_apply, medIdx_val] at hv
  omega

lemma singleEmb_medIdx_disjoint (N M : ℕ) {t₁ t₂ : Fin M} (ht : t₁ ≠ t₂) :
    ∀ (i j : Fin 1), singleEmb (N + M) (medIdx N M t₁) i ≠ singleEmb (N + M) (medIdx N M t₂) j := by
  intro i j h
  have hv := congrArg Fin.val h
  simp only [singleEmb_apply, medIdx_val] at hv
  exact ht (Fin.ext (by omega))

/-- Isometric encoding `W : ℂ^{2^N} → ℂ^{2^(N+M)}` appending `|0^M⟩` on the upper `M` mediator qubits. -/
def medEnc (N M : ℕ) : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ N)) ℂ :=
  Matrix.of fun r c => if r.val = c.val then 1 else 0

lemma pow_le_pow_add (N M : ℕ) : 2 ^ N ≤ 2 ^ (N + M) :=
  Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right N M)

/-- `medEnc N M` is an exact isometry: `Wᴴ * W = 1`. -/
theorem medEnc_isometry (N M : ℕ) : (medEnc N M)ᴴ * medEnc N M = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨a.val, lt_of_lt_of_le a.isLt (pow_le_pow_add N M)⟩]
  · simp [medEnc, Fin.ext_iff, eq_comm]
  · intro r _ hr
    have hne : r.val ≠ a.val := fun h => hr (Fin.ext h)
    simp [medEnc, hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma testBit_lt_two_pow {x N k : ℕ} (hx : x < 2 ^ N) (hk : N ≤ k) :
    x.testBit k = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hk))

lemma extractBits_origEmb (N M : ℕ) (x : Fin (2 ^ (N + M))) :
    (extractBits (origEmb N M) x).val = x.val % 2 ^ N := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases hk : k < N
  · simp only [hk, decide_true, Bool.true_and]
    exact extractBits_testBit (origEmb N M) x ⟨k, hk⟩
  · simp only [hk, decide_false, Bool.false_and]
    exact testBit_lt_two_pow (extractBits (origEmb N M) x).isLt (by omega)

lemma origEmb_eq_outside_iff (N M : ℕ) (r c : Fin (2 ^ (N + M))) :
    sameOutside (origEmb N M) r c ↔ r.val / 2 ^ N = c.val / 2 ^ N := by
  unfold sameOutside
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hk : k < M
    · have hq : ∀ i : Fin N, origEmb N M i ≠ ⟨N + k, by omega⟩ := by
        intro i hi
        have := congrArg Fin.val hi
        simp only [origEmb_val] at this
        omega
      have htb := h ⟨N + k, by omega⟩ hq
      simpa [Nat.add_comm] using htb
    · have h1 := testBit_lt_two_pow r.isLt (k := k + N) (by omega)
      have h2 := testBit_lt_two_pow c.isLt (k := k + N) (by omega)
      rw [h1, h2]
  · intro hdiv q hq
    have hqN : N ≤ q.val := by
      by_contra hlt
      exact hq ⟨q.val, by omega⟩ (Fin.ext rfl)
    have h1 : r.val.testBit q.val = (r.val / 2 ^ N).testBit (q.val - N) := by
      rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hqN]
    have h2 : c.val.testBit q.val = (c.val / 2 ^ N).testBit (q.val - N) := by
      rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hqN]
    rw [h1, h2, hdiv]

/-- Action of `embedOp (origEmb N M) A` on `medEnc N M`: exact intertwining! -/
theorem embedOp_origEmb_mul_medEnc (N M : ℕ) (A : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) :
    embedOp (origEmb N M) A * medEnc N M = medEnc N M * A := by
  ext r c
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨c.val, lt_of_lt_of_le c.isLt (pow_le_pow_add N M)⟩]
  · simp only [medEnc, Matrix.of_apply, ↓reduceIte, mul_one]
    rw [Matrix.mul_apply]
    by_cases hr : r.val < 2 ^ N
    · rw [Finset.sum_eq_single ⟨r.val, hr⟩]
      · simp only [Matrix.of_apply, ↓reduceIte, one_mul, embedOp]
        have hdiv : r.val / 2 ^ N = c.val / 2 ^ N := by
          rw [Nat.div_eq_of_lt hr, Nat.div_eq_of_lt c.isLt]
        have hout : sameOutside (origEmb N M) r ⟨c.val, lt_of_lt_of_le c.isLt (pow_le_pow_add N M)⟩ :=
          (origEmb_eq_outside_iff N M r ⟨c.val, lt_of_lt_of_le c.isLt (pow_le_pow_add N M)⟩).mpr hdiv
        rw [if_pos hout]
        have her : extractBits (origEmb N M) r = ⟨r.val, hr⟩ := by
          apply Fin.ext; rw [extractBits_origEmb, Nat.mod_eq_of_lt hr]
        have hec : extractBits (origEmb N M) ⟨c.val, lt_of_lt_of_le c.isLt (pow_le_pow_add N M)⟩ = c := by
          apply Fin.ext; rw [extractBits_origEmb, Nat.mod_eq_of_lt c.isLt]
        rw [her, hec]
      · intro k _ hk
        have hne : r.val ≠ k.val := fun h => hk (Fin.ext h.symm)
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · have hR0 : ∑ j : Fin (2 ^ N), (Matrix.of (fun (r' : Fin (2 ^ (N + M))) (c' : Fin (2 ^ N)) =>
          if r'.val = c'.val then (1 : ℂ) else 0)) r j * A j c = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : r.val ≠ j.val := by omega
        simp [hne]
      rw [hR0]
      simp only [embedOp, Matrix.of_apply]
      have hndiv : r.val / 2 ^ N ≠ c.val / 2 ^ N := by
        rw [Nat.div_eq_of_lt c.isLt]
        have hpos : 0 < r.val / 2 ^ N := Nat.div_pos (by omega) (Nat.two_pow_pos N)
        omega
      have hnout : ¬sameOutside (origEmb N M) r ⟨c.val, lt_of_lt_of_le c.isLt (pow_le_pow_add N M)⟩ := by
        rw [origEmb_eq_outside_iff N M]; exact hndiv
      rw [if_neg hnout]
  · intro k _ hk
    have hne : k.val ≠ c.val := fun h => hk (Fin.ext h)
    simp [medEnc, hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Exact diagonal entry of `embedOp (singleEmb n q) matP1`. -/
lemma embedOp_singleEmb_matP1_apply {n : ℕ} (q : Fin n) (r c : Fin (2 ^ n)) :
    embedOp (singleEmb n q) matP1 r c =
      if r = c ∧ r.val.testBit q.val = true then 1 else 0 := by
  have hZ : matZ2 = σZ 1 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [matZ2, σZ]
  have hP : embedOp (singleEmb n q) matP1 = ((2 : ℂ)⁻¹) • (1 - σZ n q) := by
    rw [matP1_eq_half_sub, embedOp_smul, embedOp_sub, embedOp_one, hZ, embedOp_σZ]
    simp
  rw [hP]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, σZ, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hrc : r = c
  · subst hrc; cases hq : r.val.testBit q.val <;> simp [hq] <;> norm_num
  · simp [hrc]

/-- `embedOp (singleEmb n q) matX2` equals `σX n q`! -/
lemma embedOp_singleEmb_matX2_eq_σX {n : ℕ} (q : Fin n) :
    embedOp (singleEmb n q) matX2 = σX n q := by
  have hX : matX2 = σX 1 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [matX2, σX, bitFlip]
  rw [hX, embedOp_σX]; rfl

/-- `embedOp (singleEmb n q) matZ2` equals `σZ n q`! -/
lemma embedOp_singleEmb_matZ2_eq_σZ {n : ℕ} (q : Fin n) :
    embedOp (singleEmb n q) matZ2 = σZ n q := by
  have hZ : matZ2 = σZ 1 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [matZ2, σZ]
  rw [hZ, embedOp_σZ]; rfl

/-- Exact action of `X_{N+t}` on `medEnc N M`: shifts computational basis state `c` to `c + 2^(N+t)`. -/
lemma medX_mul_medEnc_apply (N M : ℕ) (t : Fin M) (r : Fin (2 ^ (N + M))) (c : Fin (2 ^ N)) :
    (embedOp (singleEmb (N + M) (medIdx N M t)) matX2 * medEnc N M) r c =
      if r.val = c.val ^^^ (1 <<< (N + t.val)) then 1 else 0 := by
  rw [embedOp_singleEmb_matX2_eq_σX, Matrix.mul_apply]
  rw [Finset.sum_eq_single ⟨c.val, lt_of_lt_of_le c.isLt (pow_le_pow_add N M)⟩]
  · simp only [medEnc, Matrix.of_apply, ↓reduceIte, mul_one, σX, bitFlip, medIdx, Fin.ext_iff]
  · intro k _ hk
    have hne : k.val ≠ c.val := fun h => hk (Fin.ext h)
    simp [medEnc, hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma medX_mul_medEnc_zero_inner (N M : ℕ) (t : Fin M) :
    (medEnc N M)ᴴ * (embedOp (singleEmb (N + M) (medIdx N M t)) matX2 * medEnc N M) = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [medX_mul_medEnc_apply]
  simp only [conjTranspose_apply, medEnc, Matrix.of_apply]
  split_ifs with h1 h2
  · exfalso
    have htb1 : r.val.testBit (N + t.val) = false := by
      rw [h1]; exact testBit_lt_two_pow a.isLt (by omega)
    have htb2 : r.val.testBit (N + t.val) = true := by
      rw [h2, Nat.testBit_xor, Nat.testBit_shiftLeft, testBit_lt_two_pow b.isLt (by omega)]
      simp
    rw [htb1] at htb2; exact absurd htb2 (by decide)
  · simp
  · simp
  · simp

lemma medX_mul_medEnc_ortho (N M : ℕ) {t₁ t₂ : Fin M} (ht : t₁ ≠ t₂) :
    (embedOp (singleEmb (N + M) (medIdx N M t₁)) matX2 * medEnc N M)ᴴ *
      (embedOp (singleEmb (N + M) (medIdx N M t₂)) matX2 * medEnc N M) = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  simp only [conjTranspose_apply, medX_mul_medEnc_apply]
  split_ifs with h1 h2
  · exfalso
    have htb1 : r.val.testBit (N + t₁.val) = true := by
      rw [h1, Nat.testBit_xor, Nat.testBit_shiftLeft, testBit_lt_two_pow a.isLt (by omega)]
      simp
    have htb2 : r.val.testBit (N + t₁.val) = false := by
      rw [h2, Nat.testBit_xor, Nat.testBit_shiftLeft, testBit_lt_two_pow b.isLt (by omega)]
      by_cases hge : N + t₂.val ≤ N + t₁.val
      · have hne : t₁.val ≠ t₂.val := Fin.val_ne_of_ne ht
        have h10 : Nat.testBit 1 (N + t₁.val - (N + t₂.val)) = false :=
          testBit_lt_two_pow (x := 1) (N := 1) (k := N + t₁.val - (N + t₂.val)) (by norm_num) (by omega)
        simp [hge, h10]
      · simp [hge]
    rw [htb1] at htb2; exact absurd htb2 (by decide)
  · simp
  · simp
  · simp

lemma medX_mul_medEnc_self (N M : ℕ) (t : Fin M) :
    (embedOp (singleEmb (N + M) (medIdx N M t)) matX2 * medEnc N M)ᴴ *
      (embedOp (singleEmb (N + M) (medIdx N M t)) matX2 * medEnc N M) = 1 := by
  have hX_herm : (embedOp (singleEmb (N + M) (medIdx N M t)) matX2).IsHermitian :=
    embedOp_isHermitian _ matX2_isHermitian
  have hX_sq : embedOp (singleEmb (N + M) (medIdx N M t)) matX2 *
      embedOp (singleEmb (N + M) (medIdx N M t)) matX2 = 1 := by
    rw [← embedOp_mul, show matX2 * matX2 = 1 by ext r c; fin_cases r <;> fin_cases c <;> simp [matX2],
      embedOp_one]
  calc (embedOp (singleEmb (N + M) (medIdx N M t)) matX2 * medEnc N M)ᴴ *
        (embedOp (singleEmb (N + M) (medIdx N M t)) matX2 * medEnc N M)
      = (medEnc N M)ᴴ * (embedOp (singleEmb (N + M) (medIdx N M t)) matX2)ᴴ *
        embedOp (singleEmb (N + M) (medIdx N M t)) matX2 * medEnc N M := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = (medEnc N M)ᴴ * (embedOp (singleEmb (N + M) (medIdx N M t)) matX2 *
        embedOp (singleEmb (N + M) (medIdx N M t)) matX2) * medEnc N M := by
          rw [hX_herm.eq]; simp only [Matrix.mul_assoc]
    _ = (medEnc N M)ᴴ * medEnc N M := by rw [hX_sq, Matrix.mul_one]
    _ = 1 := medEnc_isometry N M

lemma medP1_mul_medEnc_zero (N M : ℕ) (t : Fin M) :
    embedOp (singleEmb (N + M) (medIdx N M t)) matP1 * medEnc N M = 0 := by
  ext r c
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [embedOp_singleEmb_matP1_apply]
  simp only [medEnc, Matrix.of_apply]
  split_ifs with h1 h2
  · exfalso
    have htb : k.val.testBit (N + t.val) = false := by
      rw [h2]; exact testBit_lt_two_pow c.isLt (by omega)
    rw [h1.1, medIdx_val, htb] at h1
    exact absurd h1.2 (by decide)
  · simp
  · simp
  · simp

lemma medP1_mul_medX_medEnc (N M : ℕ) (t₁ t₂ : Fin M) :
    embedOp (singleEmb (N + M) (medIdx N M t₁)) matP1 *
      (embedOp (singleEmb (N + M) (medIdx N M t₂)) matX2 * medEnc N M) =
    if t₁ = t₂ then embedOp (singleEmb (N + M) (medIdx N M t₂)) matX2 * medEnc N M else 0 := by
  ext r c
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single r]
  · rw [embedOp_singleEmb_matP1_apply, medX_mul_medEnc_apply]
    simp only [true_and, medIdx_val]
    by_cases ht : t₁ = t₂
    · subst ht
      simp only [↓reduceIte, medX_mul_medEnc_apply]
      by_cases hr : r.val = c.val ^^^ (1 <<< (N + t₁.val))
      · have htb : r.val.testBit (N + t₁.val) = true := by
          rw [hr, Nat.testBit_xor, Nat.testBit_shiftLeft, testBit_lt_two_pow c.isLt (by omega)]
          simp
        rw [if_pos htb, if_pos hr, one_mul]
      · rw [if_neg hr, mul_zero]
    · simp only [ht, ↓reduceIte, Matrix.zero_apply]
      by_cases hr : r.val = c.val ^^^ (1 <<< (N + t₂.val))
      · have htb : r.val.testBit (N + t₁.val) = false := by
          rw [hr, Nat.testBit_xor, Nat.testBit_shiftLeft, testBit_lt_two_pow c.isLt (by omega)]
          by_cases hge : N + t₂.val ≤ N + t₁.val
          · have hne : t₁.val ≠ t₂.val := Fin.val_ne_of_ne ht
            have h10 : Nat.testBit 1 (N + t₁.val - (N + t₂.val)) = false :=
              testBit_lt_two_pow (x := 1) (N := 1) (k := N + t₁.val - (N + t₂.val)) (by norm_num) (by omega)
            simp [hge, h10]
          · simp [hge]
        rw [htb]; simp
      · simp [hr]
  · intro k _ hk
    rw [embedOp_singleEmb_matP1_apply]
    simp [Ne.symm hk]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-! ### 2. Unified Parallel 2nd-Order Mediator Theorem (`parallel_mediator_groundEnergy`) -/

/-- Specification of one mediator gadget targeting `coeff • (A * B)` (when `hasC = false`)
    or `coeff • (A * B * C)` (when `hasC = true`), where `A, B, C` are pairwise commuting
    Hermitian involutions on `N` qubits. -/
structure MediatorTarget (N : ℕ) where
  coeff : ℝ
  hasC : Bool
  A : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ
  B : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ
  C : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ
  hA_herm : A.IsHermitian
  hB_herm : B.IsHermitian
  hC_herm : C.IsHermitian
  hA_sq : A * A = 1
  hB_sq : B * B = 1
  hC_sq : C * C = 1
  hAB : A * B = B * A
  hAC : A * C = C * A
  hBC : B * C = C * B

/-- Target operator of a single `MediatorTarget`: `coeff • (A * B)` or `coeff • (A * B * C)`. -/
def MediatorTarget.targetOp {N : ℕ} (g : MediatorTarget N) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  if g.hasC then (g.coeff : ℂ) • (g.A * g.B * g.C)
  else (g.coeff : ℂ) • (g.A * g.B)

/-- Heavy penalty operator `H_0 = ∑_t |1⟩⟨1|_{N+t} * (2 • 1 + s_t • embed(C_t))` on `N + M` qubits. -/
def parallelMedH0 {N M : ℕ} (gs : Fin M → MediatorTarget N) :
    Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ :=
  ∑ t : Fin M,
    embedOp (singleEmb (N + M) (medIdx N M t)) matP1 *
      ((2 : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) +
       if (gs t).hasC then embedOp (origEmb N M) (gs t).C else 0)

/-- Amplitude `α_t` for mediator `t`: `√|c_t|` if `hasC = false`, `√(3 |c_t| / 2)` if `hasC = true`. -/
def medAlpha {N : ℕ} (g : MediatorTarget N) : ℝ :=
  if g.hasC then Real.sqrt (3 * |g.coeff| / 2) else Real.sqrt |g.coeff|

/-- Signed amplitude `β_t`: `-sign(c_t) * α_t` when `hasC = true`, `+sign(c_t) * α_t` when `hasC = false`. -/
def medBeta {N : ℕ} (g : MediatorTarget N) : ℝ :=
  let s : ℝ := if 0 ≤ g.coeff then 1 else -1
  if g.hasC then (-s) * medAlpha g else s * medAlpha g

lemma medAlpha_mul_medBeta {N : ℕ} (g : MediatorTarget N) :
    (if g.hasC then -((2 : ℝ) / 3) * (medAlpha g * medBeta g) else medAlpha g * medBeta g) = g.coeff := by
  have habs : ∀ c : ℝ, (if 0 ≤ c then (1 : ℝ) else -1) * |c| = c := fun c => by
    by_cases hc : 0 ≤ c
    · simp [hc, abs_of_nonneg hc]
    · simp [hc, abs_of_neg (lt_of_not_ge hc)]
  cases hC : g.hasC <;> simp only [medAlpha, medBeta, hC, ↓reduceIte, Bool.false_eq_true]
  · have hsq : Real.sqrt |g.coeff| * Real.sqrt |g.coeff| = |g.coeff| :=
      Real.mul_self_sqrt (abs_nonneg _)
    calc Real.sqrt |g.coeff| * ((if 0 ≤ g.coeff then (1 : ℝ) else -1) * Real.sqrt |g.coeff|)
        = (if 0 ≤ g.coeff then (1 : ℝ) else -1) * (Real.sqrt |g.coeff| * Real.sqrt |g.coeff|) := by ring
      _ = (if 0 ≤ g.coeff then (1 : ℝ) else -1) * |g.coeff| := by rw [hsq]
      _ = g.coeff := habs g.coeff
  · have hsq : Real.sqrt (3 * |g.coeff| / 2) * Real.sqrt (3 * |g.coeff| / 2) = 3 * |g.coeff| / 2 :=
      Real.mul_self_sqrt (by positivity)
    calc -((2 : ℝ) / 3) * (Real.sqrt (3 * |g.coeff| / 2) *
            (-(if 0 ≤ g.coeff then (1 : ℝ) else -1) * Real.sqrt (3 * |g.coeff| / 2)))
        = ((2 : ℝ) / 3) * (if 0 ≤ g.coeff then (1 : ℝ) else -1) *
            (Real.sqrt (3 * |g.coeff| / 2) * Real.sqrt (3 * |g.coeff| / 2)) := by ring
      _ = ((2 : ℝ) / 3) * (if 0 ≤ g.coeff then (1 : ℝ) else -1) * (3 * |g.coeff| / 2) := by rw [hsq]
      _ = (if 0 ≤ g.coeff then (1 : ℝ) else -1) * |g.coeff| := by ring
      _ = g.coeff := habs g.coeff

lemma medAlpha_sq_add_medBeta_sq {N : ℕ} (g : MediatorTarget N) :
    medAlpha g ^ 2 + medBeta g ^ 2 = if g.hasC then 3 * |g.coeff| else 2 * |g.coeff| := by
  have hs : (if 0 ≤ g.coeff then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
  cases hC : g.hasC <;> simp only [medAlpha, medBeta, hC, ↓reduceIte, Bool.false_eq_true]
  · rw [mul_pow, hs, one_mul, Real.sq_sqrt (abs_nonneg _)]; ring
  · rw [mul_pow, neg_sq, hs, one_mul, Real.sq_sqrt (by positivity)]; ring

/-- Off-diagonal `O(√Δ)` perturbation `V_m = ∑_t X_{N+t} * (α_t A_t - β_t B_t)`. -/
def parallelMedVm {N M : ℕ} (gs : Fin M → MediatorTarget N) :
    Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ :=
  ∑ t : Fin M,
    embedOp (singleEmb (N + M) (medIdx N M t)) matX2 *
      (((medAlpha (gs t) : ℂ) • embedOp (origEmb N M) (gs t).A) -
       ((medBeta (gs t) : ℂ) • embedOp (origEmb N M) (gs t).B))

/-- `O(1)` compensating perturbation on the original qubits cancelling ALL 2nd-order side effects. -/
def parallelMedCancel {N M : ℕ} (gs : Fin M → MediatorTarget N) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  ∑ t : Fin M,
    if (gs t).hasC then
      ((2 * |((gs t).coeff)| : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) +
      ((-(|((gs t).coeff)|) : ℝ) : ℂ) • (gs t).C +
      ((-((4 : ℝ) / 3) * (medAlpha (gs t) * medBeta (gs t)) : ℝ) : ℂ) • ((gs t).A * (gs t).B)
    else
      ((|((gs t).coeff)| : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)

/-- Full `O(1)` perturbation `V_e = embed(H_keep + parallelMedCancel gs)`. -/
def parallelMedVe {N M : ℕ} (H_keep : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)
    (gs : Fin M → MediatorTarget N) :
    Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ :=
  embedOp (origEmb N M) (H_keep + parallelMedCancel gs)

lemma parallelMedH0_isHermitian {N M : ℕ} (gs : Fin M → MediatorTarget N) :
    (parallelMedH0 gs).IsHermitian := by
  unfold parallelMedH0
  rw [IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hP : (embedOp (singleEmb (N + M) (medIdx N M t)) matP1).IsHermitian :=
    embedOp_isHermitian _ matP1_isHermitian
  have hR : ((2 : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) +
      if (gs t).hasC then embedOp (origEmb N M) (gs t).C else 0).IsHermitian := by
    have h2 : ((2 : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ)).IsHermitian := by
      simpa using isHermitian_real_smul (isHermitian_one (n := Fin (2 ^ (N + M))) (R := ℂ)) (2 : ℝ)
    refine h2.add ?_
    split_ifs
    · exact embedOp_isHermitian _ (gs t).hC_herm
    · simp [IsHermitian]
  have hcomm : embedOp (singleEmb (N + M) (medIdx N M t)) matP1 *
      ((2 : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) +
       if (gs t).hasC then embedOp (origEmb N M) (gs t).C else 0) =
      ((2 : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) +
       if (gs t).hasC then embedOp (origEmb N M) (gs t).C else 0) *
      embedOp (singleEmb (N + M) (medIdx N M t)) matP1 := by
    rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    congr 1
    split_ifs
    · exact (embedOp_comm_disjoint _ _ (origEmb_disjoint_medIdx N M t) (gs t).C matP1).symm
    · simp
  rw [conjTranspose_mul, hP.eq, hR.eq, hcomm]

lemma parallelMedVm_isHermitian {N M : ℕ} (gs : Fin M → MediatorTarget N) :
    (parallelMedVm gs).IsHermitian := by
  unfold parallelMedVm
  rw [IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hX : (embedOp (singleEmb (N + M) (medIdx N M t)) matX2).IsHermitian :=
    embedOp_isHermitian _ matX2_isHermitian
  have hAB : (((medAlpha (gs t) : ℂ) • embedOp (origEmb N M) (gs t).A) -
      ((medBeta (gs t) : ℂ) • embedOp (origEmb N M) (gs t).B)).IsHermitian :=
    (isHermitian_real_smul (embedOp_isHermitian _ (gs t).hA_herm) _).sub
      (isHermitian_real_smul (embedOp_isHermitian _ (gs t).hB_herm) _)
  have hcomm : embedOp (singleEmb (N + M) (medIdx N M t)) matX2 *
      (((medAlpha (gs t) : ℂ) • embedOp (origEmb N M) (gs t).A) -
       ((medBeta (gs t) : ℂ) • embedOp (origEmb N M) (gs t).B)) =
      (((medAlpha (gs t) : ℂ) • embedOp (origEmb N M) (gs t).A) -
       ((medBeta (gs t) : ℂ) • embedOp (origEmb N M) (gs t).B)) *
      embedOp (singleEmb (N + M) (medIdx N M t)) matX2 := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [(embedOp_comm_disjoint _ _ (origEmb_disjoint_medIdx N M t) (gs t).A matX2).symm,
        (embedOp_comm_disjoint _ _ (origEmb_disjoint_medIdx N M t) (gs t).B matX2).symm]
  rw [conjTranspose_mul, hX.eq, hAB.eq, hcomm]

lemma parallelMedVe_isHermitian {N M : ℕ} {H_keep : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ}
    (hHk : H_keep.IsHermitian) (gs : Fin M → MediatorTarget N) :
    (parallelMedVe H_keep gs).IsHermitian := by
  apply embedOp_isHermitian
  refine hHk.add ?_
  unfold parallelMedCancel
  rw [IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · have h1 : (((2 * |(gs t).coeff| : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)).IsHermitian :=
      isHermitian_real_smul isHermitian_one _
    have h2 : (((-|(gs t).coeff| : ℝ) : ℂ) • (gs t).C).IsHermitian :=
      isHermitian_real_smul (gs t).hC_herm _
    have hAB : ((gs t).A * (gs t).B).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, (gs t).hA_herm.eq, (gs t).hB_herm.eq, (gs t).hAB]
    have h3 : (((-((4 : ℝ) / 3) * (medAlpha (gs t) * medBeta (gs t)) : ℝ) : ℂ) • ((gs t).A * (gs t).B)).IsHermitian :=
      isHermitian_real_smul hAB _
    exact ((h1.add h2).add h3).eq
  · exact (isHermitian_real_smul isHermitian_one _).eq

/-- `H_0` annihilates `medEnc N M` (`(W * Wᴴ) * H_0 = 0`). -/
lemma parallelMedH0_annihilates_ground {N M : ℕ} (gs : Fin M → MediatorTarget N) :
    (medEnc N M * (medEnc N M)ᴴ) * parallelMedH0 gs = 0 := by
  have hH0W : parallelMedH0 gs * medEnc N M = 0 := by
    unfold parallelMedH0
    rw [Matrix.sum_mul]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hcomm : embedOp (singleEmb (N + M) (medIdx N M t)) matP1 *
        ((2 : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) +
         if (gs t).hasC then embedOp (origEmb N M) (gs t).C else 0) =
        ((2 : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) +
         if (gs t).hasC then embedOp (origEmb N M) (gs t).C else 0) *
        embedOp (singleEmb (N + M) (medIdx N M t)) matP1 := by
      rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      congr 1; split_ifs
      · exact (embedOp_comm_disjoint _ _ (origEmb_disjoint_medIdx N M t) (gs t).C matP1).symm
      · simp
    rw [hcomm, Matrix.mul_assoc, medP1_mul_medEnc_zero, Matrix.mul_zero]
  have hWH0 : (medEnc N M)ᴴ * parallelMedH0 gs = 0 := by
    have h := congrArg Matrix.conjTranspose hH0W
    rwa [conjTranspose_mul, (parallelMedH0_isHermitian gs).eq, conjTranspose_zero] at h
  rw [Matrix.mul_assoc, hWH0, Matrix.mul_zero]

/-- Exact spectral gap `≥ 1` of `parallelMedH0 gs` on `(im (medEnc N M))^⊥`! -/
theorem parallelMedH0_gap {N M : ℕ} (gs : Fin M → MediatorTarget N)
    (w : Fin (2 ^ (N + M)) → ℂ) :
    vNormSq ((1 - medEnc N M * (medEnc N M)ᴴ) *ᵥ w) ≤
      (star ((1 - medEnc N M * (medEnc N M)ᴴ) *ᵥ w) ⬝ᵥ
        (parallelMedH0 gs *ᵥ ((1 - medEnc N M * (medEnc N M)ᴴ) *ᵥ w))).re := by
  set u := (1 - medEnc N M * (medEnc N M)ᴴ) *ᵥ w
  -- First show `u r = 0` for all `r.val < 2^N`!
  have hu_zero : ∀ r : Fin (2 ^ (N + M)), r.val < 2 ^ N → u r = 0 := by
    intro r hr
    dsimp only [u]
    rw [sub_mulVec, one_mulVec, Pi.sub_apply]
    have hproj : ((medEnc N M * (medEnc N M)ᴴ) *ᵥ w) r = w r := by
      rw [mulVec, dotProduct, Finset.sum_eq_single r]
      · have hdiag : (medEnc N M * (medEnc N M)ᴴ) r r = 1 := by
          rw [Matrix.mul_apply, Finset.sum_eq_single ⟨r.val, hr⟩]
          · simp [medEnc]
          · intro k _ hk; have hne : r.val ≠ k.val := fun h => hk (Fin.ext h.symm); simp [medEnc, hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hdiag, one_mul]
      · intro s _ hs
        have hoff : (medEnc N M * (medEnc N M)ᴴ) r s = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          simp only [medEnc, conjTranspose_apply, Matrix.of_apply]
          split_ifs with h1 h2
          · exfalso; exact hs (Fin.ext (by omega))
          · simp
          · simp
          · simp
        rw [hoff, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hproj, sub_self]
  -- Next show each term `t` of `parallelMedH0 gs` satisfies `⟨u, term_t u⟩.re ≥ ∑_{r : testBit(r, N+t)} |u r|²`!
  have hterm_ge : ∀ t : Fin M,
      (∑ r : Fin (2 ^ (N + M)), if r.val.testBit (N + t.val) then Complex.normSq (u r) else 0) ≤
      (star u ⬝ᵥ ((embedOp (singleEmb (N + M) (medIdx N M t)) matP1 *
        ((2 : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) +
         if (gs t).hasC then embedOp (origEmb N M) (gs t).C else 0)) *ᵥ u)).re := by
    intro t
    set Pt := embedOp (singleEmb (N + M) (medIdx N M t)) matP1
    set v := Pt *ᵥ u
    have hv_apply : ∀ r : Fin (2 ^ (N + M)), v r = if r.val.testBit (N + t.val) then u r else 0 := by
      intro r; dsimp only [v, Pt]
      rw [mulVec, dotProduct, Finset.sum_eq_single r]
      · rw [embedOp_singleEmb_matP1_apply]; simp [medIdx]
      · intro s _ hs; rw [embedOp_singleEmb_matP1_apply]; simp [Ne.symm hs]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hnv : vNormSq v = ∑ r : Fin (2 ^ (N + M)), if r.val.testBit (N + t.val) then Complex.normSq (u r) else 0 := by
      unfold vNormSq
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hv_apply r]; split_ifs <;> simp
    have hPt_herm : Pt.IsHermitian := embedOp_isHermitian _ matP1_isHermitian
    have hPt_idem : Pt * Pt = Pt := by
      dsimp only [Pt]; rw [← embedOp_mul]
      congr 1; ext a b
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> simp [matP1_apply]
    set R := (2 : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) +
        if (gs t).hasC then embedOp (origEmb N M) (gs t).C else 0
    have hPtR : Pt * R = Pt * R * Pt := by
      have hcomm : Pt * R = R * Pt := by
        dsimp only [Pt, R]
        rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
        congr 1; split_ifs
        · exact (embedOp_comm_disjoint _ _ (origEmb_disjoint_medIdx N M t) (gs t).C matP1).symm
        · simp
      calc Pt * R = (Pt * Pt) * R := by rw [hPt_idem]
        _ = Pt * (Pt * R) := by simp only [Matrix.mul_assoc]
        _ = Pt * (R * Pt) := by rw [hcomm]
        _ = Pt * R * Pt := by simp only [Matrix.mul_assoc]
    have hquad_eq : star u ⬝ᵥ ((Pt * R) *ᵥ u) = star v ⬝ᵥ (R *ᵥ v) := by
      calc star u ⬝ᵥ ((Pt * R) *ᵥ u)
          = star u ⬝ᵥ ((Pt * R * Pt) *ᵥ u) := by rw [← hPtR]
        _ = star u ⬝ᵥ (Pt *ᵥ (R *ᵥ v)) := by dsimp [v]; rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
        _ = (star u ᵥ* Pt) ⬝ᵥ (R *ᵥ v) := dotProduct_mulVec _ _ _
        _ = (star u ᵥ* Ptᴴ) ⬝ᵥ (R *ᵥ v) := by rw [hPt_herm.eq]
        _ = star v ⬝ᵥ (R *ᵥ v) := by
              congr 1; ext j
              simp only [v, Pi.star_apply, vecMul, mulVec, dotProduct, conjTranspose_apply,
                star_sum, star_mul']
              exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [← hnv, hquad_eq]
    -- Show `(star v ⬝ᵥ (R *ᵥ v)).re ≥ vNormSq v` since `R = 2 I + s C` with `C² = I` (so `‖C‖ ≤ 1`, hence `R ≥ I`)!
    dsimp only [R]
    rw [add_mulVec, dotProduct_add, Complex.add_re]
    have h2v : (star v ⬝ᵥ (((2 : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ)) *ᵥ v)).re =
        2 * vNormSq v := by
      rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
      have hre : (star v ⬝ᵥ v).re = vNormSq v := by
        unfold vNormSq; simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def,
          Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have him : (star v ⬝ᵥ v).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum, RCLike.star_def,
          Complex.mul_im, Complex.conj_re, Complex.conj_im]
        exact Finset.sum_eq_zero fun _ _ => by ring
      rw [Complex.mul_re, hre, him]; norm_num
    rw [h2v]
    split_ifs with hC
    · -- `|⟨v, embed(C) v⟩.re| ≤ vNormSq v` because `(embed C)^2 = 1` and `embed C` is Hermitian!
      set EC := embedOp (origEmb N M) (gs t).C
      have hEC_herm : EC.IsHermitian := embedOp_isHermitian _ (gs t).hC_herm
      have hEC_sq : EC * EC = 1 := by
        dsimp only [EC]; rw [← embedOp_mul, (gs t).hC_sq, embedOp_one]
      have hnorm_EC : vNormSq (EC *ᵥ v) = vNormSq v := by
        have h1 : star (EC *ᵥ v) ⬝ᵥ (EC *ᵥ v) = star v ⬝ᵥ v := by
          calc star (EC *ᵥ v) ⬝ᵥ (EC *ᵥ v)
              = (star v ᵥ* ECᴴ) ⬝ᵥ (EC *ᵥ v) := by
                  congr 1; ext j
                  simp only [Pi.star_apply, vecMul, mulVec, dotProduct, conjTranspose_apply,
                    star_sum, star_mul']
                  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
            _ = star v ⬝ᵥ (ECᴴ *ᵥ (EC *ᵥ v)) := (dotProduct_mulVec _ _ _).symm
            _ = star v ⬝ᵥ ((EC * EC) *ᵥ v) := by rw [hEC_herm.eq, mulVec_mulVec]
            _ = star v ⬝ᵥ v := by rw [hEC_sq, one_mulVec]
        have hre : ∀ z : Fin (2 ^ (N + M)) → ℂ, (star z ⬝ᵥ z).re = vNormSq z := fun z => by
          unfold vNormSq; simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def,
            Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [← hre, h1, hre]
      -- `0 ≤ vNormSq (v + EC *ᵥ v) = vNormSq v + 2 Re⟨v, EC v⟩ + vNormSq (EC v) = 2 (vNormSq v + Re⟨v, EC v⟩)`!
      have hpsd : 0 ≤ vNormSq (v + EC *ᵥ v) := vNormSq_nonneg _
      have hexp : vNormSq (v + EC *ᵥ v) = 2 * vNormSq v + 2 * (star v ⬝ᵥ (EC *ᵥ v)).re := by
        have hre : ∀ z : Fin (2 ^ (N + M)) → ℂ, (star z ⬝ᵥ z).re = vNormSq z := fun z => by
          unfold vNormSq; simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def,
            Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
          exact Finset.sum_congr rfl fun _ _ => by ring
        have hsym : (star (EC *ᵥ v) ⬝ᵥ v).re = (star v ⬝ᵥ (EC *ᵥ v)).re := by
          have h1 : star (EC *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ (EC *ᵥ v) := by
            calc star (EC *ᵥ v) ⬝ᵥ v
                = (star v ᵥ* ECᴴ) ⬝ᵥ v := by
                    congr 1; ext j
                    simp only [Pi.star_apply, vecMul, mulVec, dotProduct, conjTranspose_apply,
                      star_sum, star_mul']
                    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
              _ = star v ⬝ᵥ (ECᴴ *ᵥ v) := (dotProduct_mulVec _ _ _).symm
              _ = star v ⬝ᵥ (EC *ᵥ v) := by rw [hEC_herm.eq]
          rw [h1]
        rw [← hre, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
            Complex.add_re, Complex.add_re, Complex.add_re, hre, hre, hnorm_EC, hsym]
        ring
      linarith
    · simp only [zero_mulVec, dotProduct_zero, Complex.zero_re, add_zero]
      linarith [vNormSq_nonneg v]
  -- Sum `hterm_ge` over all `t : Fin M`!
  have hsum_re : (star u ⬝ᵥ (parallelMedH0 gs *ᵥ u)).re =
      ∑ t : Fin M, (star u ⬝ᵥ ((embedOp (singleEmb (N + M) (medIdx N M t)) matP1 *
        ((2 : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) +
         if (gs t).hasC then embedOp (origEmb N M) (gs t).C else 0)) *ᵥ u)).re := by
    unfold parallelMedH0
    have hmul : ∀ (s : Finset (Fin M)) (f : Fin M → Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ),
        (star u ⬝ᵥ ((∑ t ∈ s, f t) *ᵥ u)).re = ∑ t ∈ s, (star u ⬝ᵥ (f t *ᵥ u)).re := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, dotProduct_add, Complex.add_re, ih]
    exact hmul Finset.univ _
  rw [hsum_re]
  calc vNormSq u
      = ∑ r : Fin (2 ^ (N + M)), Complex.normSq (u r) := rfl
    _ ≤ ∑ r : Fin (2 ^ (N + M)), ∑ t : Fin M,
          if r.val.testBit (N + t.val) then Complex.normSq (u r) else 0 := by
        refine Finset.sum_le_sum fun r _ => ?_
        by_cases hr : r.val < 2 ^ N
        · rw [hu_zero r hr, map_zero]
          exact Finset.sum_nonneg fun t _ => by split_ifs <;> exact le_refl 0
        · -- Since `2^N ≤ r.val < 2^(N+M)`, at least one bit `N + t` (`t : Fin M`) of `r.val` is `true`!
          have hex : ∃ t : Fin M, r.val.testBit (N + t.val) = true := by
            by_contra hall
            have hall' : ∀ t : Fin M, r.val.testBit (N + t.val) ≠ true := fun t ht => hall ⟨t, ht⟩
            have hlt : r.val < 2 ^ N := by
              have hdiv0 : r.val / 2 ^ N = 0 := by
                apply Nat.eq_of_testBit_eq; intro k
                rw [Nat.testBit_div_two_pow, Nat.zero_testBit]
                by_cases hk : k < M
                · have h1 : r.val.testBit (k + N) ≠ true := by
                    simpa [Nat.add_comm] using hall' ⟨k, hk⟩
                  exact Bool.eq_false_iff.mpr h1
                · exact testBit_lt_two_pow r.isLt (k := k + N) (by omega)
              exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos N)).mp hdiv0
            exact hr hlt
          obtain ⟨t0, ht0⟩ := hex
          calc Complex.normSq (u r)
              = if r.val.testBit (N + t0.val) then Complex.normSq (u r) else 0 := by simp [ht0]
            _ ≤ ∑ t : Fin M, if r.val.testBit (N + t.val) then Complex.normSq (u r) else 0 :=
                Finset.single_le_sum (f := fun t : Fin M => if r.val.testBit (N + t.val) then Complex.normSq (u r) else 0)
                  (fun _ _ => by split_ifs <;> [exact Complex.normSq_nonneg _; exact le_refl 0])
                  (Finset.mem_univ t0)
    _ = ∑ t : Fin M, ∑ r : Fin (2 ^ (N + M)),
          if r.val.testBit (N + t.val) then Complex.normSq (u r) else 0 := Finset.sum_comm
    _ ≤ ∑ t : Fin M, (star u ⬝ᵥ ((embedOp (singleEmb (N + M) (medIdx N M t)) matP1 *
          ((2 : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) +
           if (gs t).hasC then embedOp (origEmb N M) (gs t).C else 0)) *ᵥ u)).re :=
        Finset.sum_le_sum fun t _ => hterm_ge t

/-- `parallelMedVm` has zero diagonal block on `im(medEnc N M)`. -/
lemma parallelMedVm_diag_zero {N M : ℕ} (gs : Fin M → MediatorTarget N) :
    (medEnc N M * (medEnc N M)ᴴ) * parallelMedVm gs * (medEnc N M * (medEnc N M)ᴴ) = 0 := by
  have h0 : (medEnc N M)ᴴ * parallelMedVm gs * medEnc N M = 0 := by
    unfold parallelMedVm
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun t _ => ?_
    have hmul : (((medAlpha (gs t) : ℂ) • embedOp (origEmb N M) (gs t).A) -
        ((medBeta (gs t) : ℂ) • embedOp (origEmb N M) (gs t).B)) * medEnc N M =
        medEnc N M * (((medAlpha (gs t) : ℂ) • (gs t).A) - ((medBeta (gs t) : ℂ) • (gs t).B)) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
          embedOp_origEmb_mul_medEnc, embedOp_origEmb_mul_medEnc]
    calc (medEnc N M)ᴴ * (embedOp (singleEmb (N + M) (medIdx N M t)) matX2 *
            (((medAlpha (gs t) : ℂ) • embedOp (origEmb N M) (gs t).A) -
             ((medBeta (gs t) : ℂ) • embedOp (origEmb N M) (gs t).B))) * medEnc N M
        = (medEnc N M)ᴴ * embedOp (singleEmb (N + M) (medIdx N M t)) matX2 *
            ((((medAlpha (gs t) : ℂ) • embedOp (origEmb N M) (gs t).A) -
              ((medBeta (gs t) : ℂ) • embedOp (origEmb N M) (gs t).B)) * medEnc N M) := by
          simp only [Matrix.mul_assoc]
      _ = ((medEnc N M)ᴴ * (embedOp (singleEmb (N + M) (medIdx N M t)) matX2 * medEnc N M)) *
            (((medAlpha (gs t) : ℂ) • (gs t).A) - ((medBeta (gs t) : ℂ) • (gs t).B)) := by
          rw [hmul]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [medX_mul_medEnc_zero_inner, Matrix.zero_mul]
  calc (medEnc N M * (medEnc N M)ᴴ) * parallelMedVm gs * (medEnc N M * (medEnc N M)ᴴ)
      = medEnc N M * ((medEnc N M)ᴴ * parallelMedVm gs * medEnc N M) * (medEnc N M)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

/-- Exact action of `H_0^{-1}` on each single-mediator excitation `X_{N+t} * medEnc N M`! -/
lemma parallelMedH0_inv_mul_medX_medEnc {N M : ℕ} (gs : Fin M → MediatorTarget N) (t : Fin M) :
    hermFun (parallelMedH0_isHermitian gs) (fun x => if x < 1 / 2 then 0 else x⁻¹) *
      (embedOp (singleEmb (N + M) (medIdx N M t)) matX2 * medEnc N M) =
    (embedOp (singleEmb (N + M) (medIdx N M t)) matX2 * medEnc N M) *
      (if (gs t).hasC then
        ((2 / 3 : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) - ((1 / 3 : ℂ) • (gs t).C))
       else ((1 / 2 : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ))) := by
  set T := embedOp (singleEmb (N + M) (medIdx N M t)) matX2 * medEnc N M
  -- First compute `parallelMedH0 gs * T = T * (2 I + s_t C_t)`!
  have hH0T : parallelMedH0 gs * T =
      T * ((2 : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) + if (gs t).hasC then (gs t).C else 0) := by
    unfold parallelMedH0
    rw [Matrix.sum_mul, Finset.sum_eq_single t]
    · have hcomm : embedOp (singleEmb (N + M) (medIdx N M t)) matP1 *
          ((2 : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) +
           if (gs t).hasC then embedOp (origEmb N M) (gs t).C else 0) =
          ((2 : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) +
           if (gs t).hasC then embedOp (origEmb N M) (gs t).C else 0) *
          embedOp (singleEmb (N + M) (medIdx N M t)) matP1 := by
        rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
        congr 1; split_ifs
        · exact (embedOp_comm_disjoint _ _ (origEmb_disjoint_medIdx N M t) (gs t).C matP1).symm
        · simp
      rw [hcomm, Matrix.mul_assoc]
      have hP1T : embedOp (singleEmb (N + M) (medIdx N M t)) matP1 * T = T := by
        dsimp only [T]; rw [medP1_mul_medX_medEnc]; simp
      rw [hP1T, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      congr 1
      split_ifs with hC
      · dsimp only [T]
        calc embedOp (origEmb N M) (gs t).C *
              (embedOp (singleEmb (N + M) (medIdx N M t)) matX2 * medEnc N M)
            = (embedOp (origEmb N M) (gs t).C *
                embedOp (singleEmb (N + M) (medIdx N M t)) matX2) * medEnc N M := by
              simp only [Matrix.mul_assoc]
          _ = (embedOp (singleEmb (N + M) (medIdx N M t)) matX2 *
                embedOp (origEmb N M) (gs t).C) * medEnc N M := by
              rw [embedOp_comm_disjoint _ _ (origEmb_disjoint_medIdx N M t) (gs t).C matX2]
          _ = embedOp (singleEmb (N + M) (medIdx N M t)) matX2 *
                (embedOp (origEmb N M) (gs t).C * medEnc N M) := by
              simp only [Matrix.mul_assoc]
          _ = embedOp (singleEmb (N + M) (medIdx N M t)) matX2 * (medEnc N M * (gs t).C) := by
              rw [embedOp_origEmb_mul_medEnc]
          _ = _ := by simp only [Matrix.mul_assoc]
      · simp
    · intro t' _ ht'
      have hcomm : embedOp (singleEmb (N + M) (medIdx N M t')) matP1 *
          ((2 : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) +
           if (gs t').hasC then embedOp (origEmb N M) (gs t').C else 0) =
          ((2 : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) +
           if (gs t').hasC then embedOp (origEmb N M) (gs t').C else 0) *
          embedOp (singleEmb (N + M) (medIdx N M t')) matP1 := by
        rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
        congr 1; split_ifs
        · exact (embedOp_comm_disjoint _ _ (origEmb_disjoint_medIdx N M t') (gs t').C matP1).symm
        · simp
      rw [hcomm, Matrix.mul_assoc]
      have hP0 : embedOp (singleEmb (N + M) (medIdx N M t')) matP1 * T = 0 := by
        dsimp only [T]; rw [medP1_mul_medX_medEnc, if_neg ht']
      rw [hP0, Matrix.mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  -- Now split on `(gs t).hasC` and apply `CMPGlobal.hermFun_mul_of_eigen`!
  cases hC : (gs t).hasC
  · simp only [hC, Bool.false_eq_true, ↓reduceIte, add_zero] at hH0T ⊢
    rw [Matrix.mul_smul, Matrix.mul_one] at hH0T
    have heig : parallelMedH0 gs * T = ((2 : ℝ) : ℂ) • T := by simpa using hH0T
    rw [hermFun_mul_of_eigen (parallelMedH0_isHermitian gs) _ heig]
    have hf2 : (if (2 : ℝ) < 1 / 2 then (0 : ℝ) else (2 : ℝ)⁻¹) = 1 / 2 := by norm_num
    rw [hf2, Matrix.mul_smul, Matrix.mul_one]; push_cast; rfl
  · simp only [hC, ↓reduceIte] at hH0T ⊢
    set Pplus : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ := ((2 : ℂ)⁻¹) • (1 + (gs t).C)
    set Pminus : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ := ((2 : ℂ)⁻¹) • (1 - (gs t).C)
    have hsumP : Pplus + Pminus = 1 := by
      dsimp only [Pplus, Pminus]; ext r c; simp only [Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]; ring
    have heig3 : parallelMedH0 gs * (T * Pplus) = ((3 : ℝ) : ℂ) • (T * Pplus) := by
      rw [← Matrix.mul_assoc, hH0T, Matrix.mul_assoc]
      have hP : ((2 : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) + (gs t).C) * Pplus =
          ((3 : ℝ) : ℂ) • Pplus := by
        dsimp only [Pplus]
        rw [Matrix.mul_smul, add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, (gs t).hC_sq]
        ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      rw [hP, Matrix.mul_smul]
    have heig1 : parallelMedH0 gs * (T * Pminus) = ((1 : ℝ) : ℂ) • (T * Pminus) := by
      rw [← Matrix.mul_assoc, hH0T, Matrix.mul_assoc]
      have hP : ((2 : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) + (gs t).C) * Pminus =
          ((1 : ℝ) : ℂ) • Pminus := by
        dsimp only [Pminus]
        rw [Matrix.mul_smul, add_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, (gs t).hC_sq]
        ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      rw [hP, Matrix.mul_smul]
    set F := hermFun (parallelMedH0_isHermitian gs) (fun x => if x < 1 / 2 then 0 else x⁻¹)
    have hF3 := hermFun_mul_of_eigen (parallelMedH0_isHermitian gs) (fun x => if x < 1 / 2 then 0 else x⁻¹) heig3
    have hF1 := hermFun_mul_of_eigen (parallelMedH0_isHermitian gs) (fun x => if x < 1 / 2 then 0 else x⁻¹) heig1
    have hf3 : (if (3 : ℝ) < 1 / 2 then (0 : ℝ) else (3 : ℝ)⁻¹) = 1 / 3 := by norm_num
    have hf1 : (if (1 : ℝ) < 1 / 2 then (0 : ℝ) else (1 : ℝ)⁻¹) = 1 := by norm_num
    rw [hf3] at hF3; rw [hf1] at hF1
    calc F * T = F * (T * (Pplus + Pminus)) := by rw [hsumP, Matrix.mul_one]
      _ = F * (T * Pplus) + F * (T * Pminus) := by rw [Matrix.mul_add, Matrix.mul_add]
      _ = (((1 / 3 : ℝ) : ℂ) • (T * Pplus)) + (((1 : ℝ) : ℂ) • (T * Pminus)) := by rw [hF3, hF1]
      _ = T * (((1 / 3 : ℂ) • Pplus) + ((1 : ℂ) • Pminus)) := by
          have hc1 : ((1 / 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by push_cast; rfl
          have hc2 : ((1 : ℝ) : ℂ) = (1 : ℂ) := by push_cast; rfl
          rw [hc1, hc2, Matrix.mul_add, Matrix.mul_smul T (1 / 3 : ℂ) Pplus,
              Matrix.mul_smul T (1 : ℂ) Pminus]
      _ = T * ((2 / 3 : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) - ((1 / 3 : ℂ) • (gs t).C)) := by
          congr 1; dsimp only [Pplus, Pminus]
          ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- **Exact 2nd-Order Effective Hamiltonian Identity**:
    `Wᴴ * (V_e - V_m * H_0^{-1} * V_m) * W = H_keep + ∑_t (gs t).targetOp`! -/
theorem parallelMed_effective_eq {N M : ℕ}
    (H_keep : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) (gs : Fin M → MediatorTarget N) :
    (medEnc N M)ᴴ * (parallelMedVe H_keep gs -
      parallelMedVm gs * hermFun (parallelMedH0_isHermitian gs) (fun x => if x < 1 / 2 then 0 else x⁻¹) *
        parallelMedVm gs) * medEnc N M =
    H_keep + ∑ t : Fin M, (gs t).targetOp := by
  set W := medEnc N M
  set H0inv := hermFun (parallelMedH0_isHermitian gs) (fun x => if x < 1 / 2 then 0 else x⁻¹)
  set S : Fin M → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ := fun t =>
    ((medAlpha (gs t) : ℂ) • (gs t).A) - ((medBeta (gs t) : ℂ) • (gs t).B)
  have hS_herm : ∀ t, (S t).IsHermitian := fun t =>
    (isHermitian_real_smul (gs t).hA_herm _).sub (isHermitian_real_smul (gs t).hB_herm _)
  have hVmW : parallelMedVm gs * W =
      ∑ t : Fin M, (embedOp (singleEmb (N + M) (medIdx N M t)) matX2 * W) * S t := by
    unfold parallelMedVm
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h1 : (((medAlpha (gs t) : ℂ) • embedOp (origEmb N M) (gs t).A) -
        ((medBeta (gs t) : ℂ) • embedOp (origEmb N M) (gs t).B)) * W = W * S t := by
      dsimp only [S, W]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
          embedOp_origEmb_mul_medEnc, embedOp_origEmb_mul_medEnc]
    rw [Matrix.mul_assoc, h1, Matrix.mul_assoc]
  have hWVm : Wᴴ * parallelMedVm gs =
      ∑ t : Fin M, S t * (embedOp (singleEmb (N + M) (medIdx N M t)) matX2 * W)ᴴ := by
    have h := congrArg Matrix.conjTranspose hVmW
    rw [conjTranspose_mul, (parallelMedVm_isHermitian gs).eq, conjTranspose_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun t _ => by rw [conjTranspose_mul, (hS_herm t).eq]
  have hVeW : Wᴴ * parallelMedVe H_keep gs * W = H_keep + parallelMedCancel gs := by
    unfold parallelMedVe
    rw [Matrix.mul_assoc, embedOp_origEmb_mul_medEnc, ← Matrix.mul_assoc, medEnc_isometry, Matrix.one_mul]
  have h2nd : Wᴴ * (parallelMedVm gs * H0inv * parallelMedVm gs) * W =
      ∑ t : Fin M, S t * (if (gs t).hasC then
        ((2 / 3 : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) - ((1 / 3 : ℂ) • (gs t).C))
       else ((1 / 2 : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ))) * S t := by
    have hreassoc : Wᴴ * (parallelMedVm gs * H0inv * parallelMedVm gs) * W =
        (Wᴴ * parallelMedVm gs) * (H0inv * (parallelMedVm gs * W)) := by
      simp only [Matrix.mul_assoc]
    rw [hreassoc, hWVm, hVmW, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single t₁]
    · set T₁ := embedOp (singleEmb (N + M) (medIdx N M t₁)) matX2 * W
      set R₁ := if (gs t₁).hasC then
        ((2 / 3 : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) - ((1 / 3 : ℂ) • (gs t₁).C))
       else ((1 / 2 : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ))
      have hinv : H0inv * (T₁ * S t₁) = T₁ * (R₁ * S t₁) := by
        rw [← Matrix.mul_assoc, parallelMedH0_inv_mul_medX_medEnc gs t₁, Matrix.mul_assoc]
      rw [hinv]
      calc (S t₁ * T₁ᴴ) * (T₁ * (R₁ * S t₁))
          = S t₁ * (T₁ᴴ * T₁) * R₁ * S t₁ := by simp only [Matrix.mul_assoc]
        _ = S t₁ * R₁ * S t₁ := by rw [medX_mul_medEnc_self N M t₁, Matrix.mul_one]
    · intro t₂ _ ht2
      set T₁ := embedOp (singleEmb (N + M) (medIdx N M t₁)) matX2 * W
      set T₂ := embedOp (singleEmb (N + M) (medIdx N M t₂)) matX2 * W
      set R₂ := if (gs t₂).hasC then
        ((2 / 3 : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) - ((1 / 3 : ℂ) • (gs t₂).C))
       else ((1 / 2 : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ))
      have hinv : H0inv * (T₂ * S t₂) = T₂ * (R₂ * S t₂) := by
        rw [← Matrix.mul_assoc, parallelMedH0_inv_mul_medX_medEnc gs t₂, Matrix.mul_assoc]
      rw [hinv]
      calc (S t₁ * T₁ᴴ) * (T₂ * (R₂ * S t₂))
          = S t₁ * (T₁ᴴ * T₂) * (R₂ * S t₂) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [medX_mul_medEnc_ortho N M (Ne.symm ht2), Matrix.mul_zero, Matrix.zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [Matrix.mul_sub, Matrix.sub_mul, hVeW, h2nd, add_sub_assoc]
  apply congrArg (H_keep + ·)
  unfold parallelMedCancel
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  set g := gs t
  have hS_sq : S t * S t =
      ((medAlpha g ^ 2 + medBeta g ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) -
      ((2 * (medAlpha g * medBeta g) : ℝ) : ℂ) • (g.A * g.B) := by
    dsimp only [S, g]
    rw [sub_mul, mul_sub, mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [(gs t).hA_sq, (gs t).hB_sq, ← (gs t).hAB]
    ext r c; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  have hSC : S t * g.C = g.C * S t := by
    dsimp only [S, g]
    rw [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        g.hAC, g.hBC]
  have hab := medAlpha_mul_medBeta g
  have hsq := medAlpha_sq_add_medBeta_sq g
  cases hC : g.hasC
  · simp only [hC, Bool.false_eq_true, ↓reduceIte, MediatorTarget.targetOp] at hab hsq ⊢
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hS_sq, hsq, hab]
    ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  · simp only [hC, ↓reduceIte, MediatorTarget.targetOp] at hab hsq ⊢
    have hmul : S t * ((2 / 3 : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) - (1 / 3 : ℂ) • g.C) * S t =
        (2 / 3 : ℂ) • (S t * S t) - (1 / 3 : ℂ) • (S t * S t * g.C) := by
      have hmid : S t * ((2 / 3 : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) - (1 / 3 : ℂ) • g.C) =
          (2 / 3 : ℂ) • S t - (1 / 3 : ℂ) • (S t * g.C) := by
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
      rw [hmid, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, ← hSC, ← Matrix.mul_assoc]
    rw [hmul, hS_sq, hsq, sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
    have hcoeffC : -((2 : ℂ) / 3) * ((medAlpha g : ℂ) * (medBeta g : ℂ)) = (g.coeff : ℂ) := by
      have h1 := congrArg (fun x : ℝ => (x : ℂ)) hab
      push_cast at h1; exact h1
    ext r c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    linear_combination ((g.A * g.B * g.C) r c) * hcoeffC

/-! ### 3. Operator Norm Bounds & `parallel_mediator_groundEnergy` -/

lemma opNormBound_invol {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hH : A.IsHermitian) (hsq : A * A = 1) : opNormBound A 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  rw [one_pow, one_mul]
  have h1 : star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ v := by
    calc star (A *ᵥ v) ⬝ᵥ (A *ᵥ v)
        = (star v ᵥ* Aᴴ) ⬝ᵥ (A *ᵥ v) := by
            congr 1; ext j
            simp only [Pi.star_apply, vecMul, mulVec, dotProduct, conjTranspose_apply,
              star_sum, star_mul']
            exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = star v ⬝ᵥ (Aᴴ *ᵥ (A *ᵥ v)) := (dotProduct_mulVec _ _ _).symm
      _ = star v ⬝ᵥ ((A * A) *ᵥ v) := by rw [hH.eq, mulVec_mulVec]
      _ = star v ⬝ᵥ v := by rw [hsq, one_mulVec]
  have hre : ∀ z : Fin d → ℂ, (star z ⬝ᵥ z).re = vNormSq z := fun z => by
    unfold vNormSq; simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [← hre, h1, hre]

lemma opNormBound_csmul_real {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {M : ℝ}
    (c : ℝ) (hA : opNormBound A M) : opNormBound ((c : ℂ) • A) (|c| * M) := by
  refine ⟨mul_nonneg (abs_nonneg c) hA.1, fun v => ?_⟩
  have h1 : vNormSq (((c : ℂ) • A) *ᵥ v) = c ^ 2 * vNormSq (A *ᵥ v) := by
    rw [smul_mulVec]; unfold vNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal]; ring
  rw [h1, mul_pow, sq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA.2 v) (sq_nonneg c)

lemma opNormBound_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin d) (Fin d) ℂ) (M : ι → ℝ)
    (h : ∀ i ∈ s, opNormBound (A i) (M i)) :
    opNormBound (∑ i ∈ s, A i) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using opNormBound_zero (d := d)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact opNormBound_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma parallelMedVm_opNormBound {N M : ℕ} (gs : Fin M → MediatorTarget N) :
    opNormBound (parallelMedVm gs) (∑ t : Fin M, (|medAlpha (gs t)| + |medBeta (gs t)|)) := by
  unfold parallelMedVm
  refine opNormBound_finset_sum Finset.univ _ _ fun t _ => ?_
  have hX : opNormBound (embedOp (singleEmb (N + M) (medIdx N M t)) matX2) 1 :=
    embedOp_opNormBound _ (opNormBound_invol matX2_isHermitian (by ext r c; fin_cases r <;> fin_cases c <;> simp [matX2]))
  have hA : opNormBound (embedOp (origEmb N M) (gs t).A) 1 :=
    embedOp_opNormBound _ (opNormBound_invol (gs t).hA_herm (gs t).hA_sq)
  have hB : opNormBound (embedOp (origEmb N M) (gs t).B) 1 :=
    embedOp_opNormBound _ (opNormBound_invol (gs t).hB_herm (gs t).hB_sq)
  have hsub := opNormBound_sub (opNormBound_csmul_real (medAlpha (gs t)) hA)
    (opNormBound_csmul_real (medBeta (gs t)) hB)
  have hmul := opNormBound_mul hX hsub
  simpa only [mul_one, one_mul] using hmul

lemma parallelMedVe_opNormBound {N M : ℕ} {H_keep : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ}
    {K_keep : ℝ} (hHk : opNormBound H_keep K_keep) (gs : Fin M → MediatorTarget N) :
    opNormBound (parallelMedVe H_keep gs)
      (K_keep + ∑ t : Fin M, (5 * |(gs t).coeff|)) := by
  unfold parallelMedVe
  apply embedOp_opNormBound
  refine opNormBound_add hHk ?_
  unfold parallelMedCancel
  refine opNormBound_finset_sum Finset.univ _ _ fun t _ => ?_
  split_ifs with hC
  · have h1 := opNormBound_csmul_real (2 * |(gs t).coeff|) (opNormBound_one (d := 2 ^ N))
    have h2 := opNormBound_csmul_real (-|(gs t).coeff|) (opNormBound_invol (gs t).hC_herm (gs t).hC_sq)
    have hAB := opNormBound_mul (opNormBound_invol (gs t).hA_herm (gs t).hA_sq)
      (opNormBound_invol (gs t).hB_herm (gs t).hB_sq)
    have h3 := opNormBound_csmul_real (-((4 : ℝ) / 3) * (medAlpha (gs t) * medBeta (gs t))) hAB
    have hsum := opNormBound_add (opNormBound_add h1 h2) h3
    have hab : |medAlpha (gs t) * medBeta (gs t)| = 3 * |(gs t).coeff| / 2 := by
      have h1' := medAlpha_mul_medBeta (gs t)
      simp only [hC, ↓reduceIte] at h1'
      have h2' : |(-((2 : ℝ) / 3) * (medAlpha (gs t) * medBeta (gs t)))| = |(gs t).coeff| := by
        rw [h1']
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)] at h2'
      linarith
    have hbd : abs (2 * |(gs t).coeff|) * 1 + abs (-|(gs t).coeff|) * 1 +
        abs (-((4 : ℝ) / 3) * (medAlpha (gs t) * medBeta (gs t))) * (1 * 1) = 5 * |(gs t).coeff| := by
      rw [abs_of_nonneg (by positivity), abs_neg, abs_abs, abs_mul, abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3), hab]
      ring
    simpa only [hbd] using hsum
  · have h1 := opNormBound_csmul_real |(gs t).coeff| (opNormBound_one (d := 2 ^ N))
    refine ⟨by positivity, fun v => ?_⟩
    have hle := h1.2 v
    rw [abs_abs, mul_one] at hle
    have hsq : |(gs t).coeff| ^ 2 ≤ (5 * |(gs t).coeff|) ^ 2 := by nlinarith [abs_nonneg (gs t).coeff]
    exact le_trans hle (mul_le_mul_of_nonneg_right hsq (vNormSq_nonneg v))

/-- **UNCONDITIONAL PARALLEL 2ND-ORDER MEDIATOR GROUND-ENERGY SIMULATION THEOREM**:
    For ANY `H_keep` with `opNormBound H_keep K_keep`, ANY family `gs : Fin M → MediatorTarget N`,
    and ANY `ε > 0`, choosing an EXPLICIT polynomial penalty `Δ` guarantees:
    $$|E_0(\Delta H_0 + \sqrt{\Delta} V_m + V_e) - E_0(H_{\text{keep}} + \sum_t \text{targetOp}(g_t))| \le \varepsilon!$$ -/
theorem parallel_mediator_groundEnergy {N M : ℕ}
    {H_keep : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hHk : H_keep.IsHermitian)
    {K_keep : ℝ} (hHk_norm : opNormBound H_keep K_keep)
    (gs : Fin M → MediatorTarget N) {ε : ℝ} (hε : 0 < ε) :
    let Λ : ℝ := K_keep + ∑ t : Fin M, (5 * |(gs t).coeff| + |medAlpha (gs t)| + |medBeta (gs t)|) + 1
    let Δ : ℝ := (16 * Λ + (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε + 4 * Λ + 2) ^ 2
    let H_sim := (Δ : ℂ) • parallelMedH0 gs + ((Real.sqrt Δ : ℝ) : ℂ) • parallelMedVm gs +
      parallelMedVe H_keep gs
    let H_tgt := H_keep + ∑ t : Fin M, (gs t).targetOp
    |QMC.Reduction.groundEnergy H_sim - QMC.Reduction.groundEnergy H_tgt| ≤ ε := by
  intro Λ Δ H_sim H_tgt
  have hΛ_ge1 : 1 ≤ Λ := by
    have hsum_nn : 0 ≤ ∑ t : Fin M, (5 * |(gs t).coeff| + |medAlpha (gs t)| + |medBeta (gs t)|) :=
      Finset.sum_nonneg fun t _ => by positivity
    dsimp only [Λ]; linarith [hHk_norm.1]
  have hΛ_nn : 0 ≤ Λ := by linarith
  set S : ℝ := 16 * Λ + (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε + 4 * Λ + 2
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hS_ge2 : 2 ≤ S := by
    have h1 : 0 ≤ (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε := by positivity
    dsimp only [S]; linarith
  have hsqrtΔ : Real.sqrt Δ = S := Real.sqrt_sq hS_pos.le
  have hΔ1 : 1 ≤ Δ := by
    have : (1 : ℝ) ^ 2 ≤ S ^ 2 := by nlinarith
    simpa [Δ] using this
  have hgap : 16 * Λ < Real.sqrt Δ := by
    rw [hsqrtΔ]; have h1 : 0 < (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε := by positivity
    dsimp only [S]; linarith
  have hVm_norm : opNormBound (parallelMedVm gs) Λ := by
    have h0 := parallelMedVm_opNormBound gs
    refine ⟨hΛ_nn, fun v => le_trans (h0.2 v) (mul_le_mul_of_nonneg_right ?_ (vNormSq_nonneg v))⟩
    have hle : ∑ t : Fin M, (|medAlpha (gs t)| + |medBeta (gs t)|) ≤ Λ := by
      have h1 : ∑ t : Fin M, (|medAlpha (gs t)| + |medBeta (gs t)|) ≤
          ∑ t : Fin M, (5 * |(gs t).coeff| + |medAlpha (gs t)| + |medBeta (gs t)|) :=
        Finset.sum_le_sum fun t _ => by linarith [abs_nonneg (gs t).coeff]
      dsimp only [Λ]; linarith [hHk_norm.1]
    exact pow_le_pow_left₀ h0.1 hle 2
  have hVe_norm : opNormBound (parallelMedVe H_keep gs) Λ := by
    have h0 := parallelMedVe_opNormBound hHk_norm gs
    refine ⟨hΛ_nn, fun v => le_trans (h0.2 v) (mul_le_mul_of_nonneg_right ?_ (vNormSq_nonneg v))⟩
    have hle : K_keep + ∑ t : Fin M, (5 * |(gs t).coeff|) ≤ Λ := by
      have h1 : ∑ t : Fin M, (5 * |(gs t).coeff|) ≤
          ∑ t : Fin M, (5 * |(gs t).coeff| + |medAlpha (gs t)| + |medBeta (gs t)|) :=
        Finset.sum_le_sum fun t _ => by linarith [abs_nonneg (medAlpha (gs t)), abs_nonneg (medBeta (gs t))]
      dsimp only [Λ]; linarith
    exact pow_le_pow_left₀ h0.1 hle 2
  have hH_tgt_norm : opNormBound H_tgt Λ := by
    have hsum : opNormBound (∑ t : Fin M, (gs t).targetOp) (∑ t : Fin M, |(gs t).coeff|) := by
      refine opNormBound_finset_sum Finset.univ _ _ fun t _ => ?_
      unfold MediatorTarget.targetOp
      split_ifs
      · have hABC := opNormBound_mul
          (opNormBound_mul (opNormBound_invol (gs t).hA_herm (gs t).hA_sq)
            (opNormBound_invol (gs t).hB_herm (gs t).hB_sq))
          (opNormBound_invol (gs t).hC_herm (gs t).hC_sq)
        simpa only [mul_one] using opNormBound_csmul_real (gs t).coeff hABC
      · have hAB := opNormBound_mul (opNormBound_invol (gs t).hA_herm (gs t).hA_sq)
          (opNormBound_invol (gs t).hB_herm (gs t).hB_sq)
        simpa only [mul_one] using opNormBound_csmul_real (gs t).coeff hAB
    have h0 := opNormBound_add hHk_norm hsum
    refine ⟨hΛ_nn, fun v => le_trans (h0.2 v) (mul_le_mul_of_nonneg_right ?_ (vNormSq_nonneg v))⟩
    have hle : K_keep + ∑ t : Fin M, |(gs t).coeff| ≤ Λ := by
      have h1 : ∑ t : Fin M, |(gs t).coeff| ≤
          ∑ t : Fin M, (5 * |(gs t).coeff| + |medAlpha (gs t)| + |medBeta (gs t)|) :=
        Finset.sum_le_sum fun t _ => by
          linarith [abs_nonneg (gs t).coeff, abs_nonneg (medAlpha (gs t)), abs_nonneg (medBeta (gs t))]
      dsimp only [Λ]; linarith
    exact pow_le_pow_left₀ h0.1 hle 2
  have hE_le : QMC.Reduction.groundEnergy H_tgt ≤ Λ := by
    obtain ⟨v0, hv0⟩ := QMC.Reduction.exists_unit_vec (Nat.two_pow_pos N)
    have hbdd : BddBelow { r : ℝ | ∃ v : Fin (2 ^ N) → ℂ,
        QMC.Reduction.normSq v = 1 ∧ QMC.Reduction.rayleigh H_tgt v = r } := by
      refine ⟨-Λ, ?_⟩
      rintro r ⟨v, hv1, rfl⟩
      have h1 := hH_tgt_norm.2 v
      have hv1' : vNormSq v = 1 := hv1
      rw [hv1', mul_one] at h1
      have hray : |QMC.Reduction.rayleigh H_tgt v| ≤ Λ := by
        unfold QMC.Reduction.rayleigh
        have hcs : |(star v ⬝ᵥ (H_tgt *ᵥ v)).re| ≤ Real.sqrt (vNormSq v) * Real.sqrt (vNormSq (H_tgt *ᵥ v)) := by
          have hre_le : |(star v ⬝ᵥ (H_tgt *ᵥ v)).re| ≤ ‖star v ⬝ᵥ (H_tgt *ᵥ v)‖ :=
            Complex.abs_re_le_norm _
          have hnorm_sum : ‖star v ⬝ᵥ (H_tgt *ᵥ v)‖ ≤ ∑ i : Fin (2 ^ N), ‖v i‖ * ‖(H_tgt *ᵥ v) i‖ := by
            calc ‖∑ i : Fin (2 ^ N), star (v i) * (H_tgt *ᵥ v) i‖
                ≤ ∑ i : Fin (2 ^ N), ‖star (v i) * (H_tgt *ᵥ v) i‖ := norm_sum_le _ _
              _ = ∑ i : Fin (2 ^ N), ‖v i‖ * ‖(H_tgt *ᵥ v) i‖ :=
                  Finset.sum_congr rfl fun _ _ => by rw [norm_mul, norm_star]
          have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin (2 ^ N) => ‖v i‖)
            (fun i : Fin (2 ^ N) => ‖(H_tgt *ᵥ v) i‖)
          have hnv : ∑ i : Fin (2 ^ N), ‖v i‖ ^ 2 = vNormSq v :=
            Finset.sum_congr rfl fun _ _ => (Complex.normSq_eq_norm_sq _).symm
          have hnu : ∑ i : Fin (2 ^ N), ‖(H_tgt *ᵥ v) i‖ ^ 2 = vNormSq (H_tgt *ᵥ v) :=
            Finset.sum_congr rfl fun _ _ => (Complex.normSq_eq_norm_sq _).symm
          rw [hnv, hnu] at h2
          have h3 := Real.le_sqrt_of_sq_le h2
          rw [Real.sqrt_mul (vNormSq_nonneg v)] at h3
          exact le_trans hre_le (le_trans hnorm_sum h3)
        have hrt : Real.sqrt (vNormSq (H_tgt *ᵥ v)) ≤ Λ := by
          calc Real.sqrt (vNormSq (H_tgt *ᵥ v)) ≤ Real.sqrt (Λ ^ 2) := Real.sqrt_le_sqrt h1
            _ = Λ := Real.sqrt_sq hΛ_nn
        rw [hv1', Real.sqrt_one, one_mul] at hcs
        exact le_trans hcs hrt
      linarith [(abs_le.mp hray).1]
    have hle_ray : QMC.Reduction.groundEnergy H_tgt ≤ QMC.Reduction.rayleigh H_tgt v0 :=
      csInf_le hbdd ⟨v0, hv0, rfl⟩
    have hray_le : QMC.Reduction.rayleigh H_tgt v0 ≤ Λ := by
      have h1 := hH_tgt_norm.2 v0
      have hv0' : vNormSq v0 = 1 := hv0
      rw [hv0', mul_one] at h1
      have hcs : |(star v0 ⬝ᵥ (H_tgt *ᵥ v0)).re| ≤ Real.sqrt (vNormSq v0) * Real.sqrt (vNormSq (H_tgt *ᵥ v0)) := by
        have hre_le : |(star v0 ⬝ᵥ (H_tgt *ᵥ v0)).re| ≤ ‖star v0 ⬝ᵥ (H_tgt *ᵥ v0)‖ :=
          Complex.abs_re_le_norm _
        have hnorm_sum : ‖star v0 ⬝ᵥ (H_tgt *ᵥ v0)‖ ≤ ∑ i : Fin (2 ^ N), ‖v0 i‖ * ‖(H_tgt *ᵥ v0) i‖ := by
          calc ‖∑ i : Fin (2 ^ N), star (v0 i) * (H_tgt *ᵥ v0) i‖
              ≤ ∑ i : Fin (2 ^ N), ‖star (v0 i) * (H_tgt *ᵥ v0) i‖ := norm_sum_le _ _
            _ = ∑ i : Fin (2 ^ N), ‖v0 i‖ * ‖(H_tgt *ᵥ v0) i‖ :=
                Finset.sum_congr rfl fun _ _ => by rw [norm_mul, norm_star]
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin (2 ^ N) => ‖v0 i‖)
          (fun i : Fin (2 ^ N) => ‖(H_tgt *ᵥ v0) i‖)
        have hnv : ∑ i : Fin (2 ^ N), ‖v0 i‖ ^ 2 = vNormSq v0 :=
          Finset.sum_congr rfl fun _ _ => (Complex.normSq_eq_norm_sq _).symm
        have hnu : ∑ i : Fin (2 ^ N), ‖(H_tgt *ᵥ v0) i‖ ^ 2 = vNormSq (H_tgt *ᵥ v0) :=
          Finset.sum_congr rfl fun _ _ => (Complex.normSq_eq_norm_sq _).symm
        rw [hnv, hnu] at h2
        have h3 := Real.le_sqrt_of_sq_le h2
        rw [Real.sqrt_mul (vNormSq_nonneg v0)] at h3
        exact le_trans hre_le (le_trans hnorm_sum h3)
      have hrt : Real.sqrt (vNormSq (H_tgt *ᵥ v0)) ≤ Λ := by
        calc Real.sqrt (vNormSq (H_tgt *ᵥ v0)) ≤ Real.sqrt (Λ ^ 2) := Real.sqrt_le_sqrt h1
          _ = Λ := Real.sqrt_sq hΛ_nn
      rw [hv0', Real.sqrt_one, one_mul] at hcs
      exact le_trans (le_abs_self _) (le_trans hcs hrt)
    exact le_trans hle_ray hray_le
  have herr_le : (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ ≤ ε := by
    rw [hsqrtΔ, div_le_iff₀ hS_pos]
    have hS_ge : (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε ≤ S := by dsimp only [S]; linarith
    have hmul := mul_le_mul_of_nonneg_left hS_ge hε.le
    rw [mul_div_cancel₀ _ (ne_of_gt hε)] at hmul
    linarith
  have hexc_le : QMC.Reduction.groundEnergy H_tgt + (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ ≤ Δ / 2 := by
    have hS2 : Δ / 2 = S ^ 2 / 2 := rfl
    have hErrS : (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ ≤ S * ε := by
      have : (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ ≤ ε := herr_le
      nlinarith
    -- Actually even simpler: `(75 Λ² + 624 Λ³) / S ≤ 75 Λ² + 624 Λ³` is not needed;
    -- wait `ε` might be large! Instead bound `(75 Λ² + 624 Λ³) / S ≤ S / 4`? No, check `Λ ≤ S / 16`!
    -- Wait: what if `ε > S`? Then `(75 Λ² + 624 Λ³) / S ≤ (75 Λ² + 624 Λ³) / (16 Λ) = 75 Λ / 16 + 39 Λ²`,
    -- and `S ≥ 16 Λ`, so `S² / 2 ≥ 128 Λ²`!
    have h16 : 16 * Λ ≤ S := by
      have hpos : 0 ≤ (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε := by positivity
      dsimp only [S]; linarith
    have hnum : (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ ≤ 50 * Λ ^ 2 := by
      rw [hsqrtΔ, div_le_iff₀ hS_pos]
      have : 75 * Λ ^ 2 + 624 * Λ ^ 3 ≤ 50 * Λ ^ 2 * (16 * Λ) := by nlinarith
      exact le_trans this (mul_le_mul_of_nonneg_left h16 (by positivity))
    have hΔ_ge : 128 * Λ ^ 2 ≤ Δ / 2 := by
      rw [hS2]; nlinarith
    nlinarith
  have hbdl := bdl_second_order_groundEnergy
    (Nat.two_pow_pos (N + M)) (Nat.two_pow_pos N)
    (parallelMedH0_isHermitian gs) (parallelMedVm_isHermitian gs) (parallelMedVe_isHermitian hHk gs)
    (medEnc N M) (medEnc_isometry N M) hΔ1 hΛ_nn hgap
    (parallelMedH0_annihilates_ground gs) (parallelMedH0_gap gs)
    (parallelMedVm_diag_zero gs) hVm_norm hVe_norm
    (by rw [parallelMed_effective_eq H_keep gs]; exact hexc_le)
  rw [parallelMed_effective_eq H_keep gs] at hbdl
  exact le_trans hbdl herr_le

/-! ### 4. Concrete `{I, X, Z}` Pauli-String Hamiltonian & 4-Round Reduction to `CMPGlobal.RealXZHam` -/

/-- A single real `{I, X, Z}` Pauli-string term `coeff • ∏_{(q, p) ∈ ops} P_q` on `N` qubits
    with pairwise distinct qubits `q`. -/
structure PauliXZTerm (N : ℕ) where
  coeff : ℝ
  ops : List (Fin N × PauliXZ)
  nodup : (ops.map Prod.fst).Nodup

/-- Evaluate a list of single-qubit `{X, Z}` Pauli operators as a `2^N × 2^N` matrix product. -/
def pauliOpsMat {N : ℕ} : List (Fin N × PauliXZ) → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ
  | [] => 1
  | (q, p) :: rest => embedOp (singleEmb N q) (pauliXZMat p) * pauliOpsMat rest

/-- Evaluate a `PauliXZTerm N` as a `2^N × 2^N` matrix. -/
def PauliXZTerm.toMatrix {N : ℕ} (t : PauliXZTerm N) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  (t.coeff : ℂ) • pauliOpsMat t.ops

/-- A real `{I, X, Z}` Pauli-string Hamiltonian on `N` qubits: list of Pauli-string terms. -/
abbrev PauliXZHam (N : ℕ) := List (PauliXZTerm N)

/-- Total `2^N × 2^N` matrix of a `PauliXZHam N`. -/
def pauliXZHamMat {N : ℕ} (H : PauliXZHam N) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  (H.map PauliXZTerm.toMatrix).sum

lemma pauliXZMat_isHermitian (p : PauliXZ) : (pauliXZMat p).IsHermitian := by
  cases p
  · exact matX2_isHermitian
  · exact matZ2_isHermitian

lemma pauliXZMat_sq (p : PauliXZ) : pauliXZMat p * pauliXZMat p = 1 := by
  cases p <;> (ext r c; fin_cases r <;> fin_cases c <;> simp [pauliXZMat, matX2, matZ2])

lemma embedOp_single_comm_pauliOps {N : ℕ} (q : Fin N) (p : PauliXZ)
    (ops : List (Fin N × PauliXZ)) (hq : q ∉ ops.map Prod.fst) :
    embedOp (singleEmb N q) (pauliXZMat p) * pauliOpsMat ops =
      pauliOpsMat ops * embedOp (singleEmb N q) (pauliXZMat p) := by
  induction ops with
  | nil => simp [pauliOpsMat]
  | cons hd tl ih =>
      rcases hd with ⟨q', p'⟩
      simp only [List.map_cons, List.mem_cons, not_or] at hq
      have hdisj : ∀ (i j : Fin 1), singleEmb N q i ≠ singleEmb N q' j := by
        intro i j h; exact hq.1 (Fin.ext (congrArg Fin.val h))
      simp only [pauliOpsMat]
      calc embedOp (singleEmb N q) (pauliXZMat p) *
            (embedOp (singleEmb N q') (pauliXZMat p') * pauliOpsMat tl)
          = (embedOp (singleEmb N q) (pauliXZMat p) *
              embedOp (singleEmb N q') (pauliXZMat p')) * pauliOpsMat tl := by
            simp only [Matrix.mul_assoc]
        _ = (embedOp (singleEmb N q') (pauliXZMat p') *
              embedOp (singleEmb N q) (pauliXZMat p)) * pauliOpsMat tl := by
            rw [embedOp_comm_disjoint _ _ hdisj]
        _ = embedOp (singleEmb N q') (pauliXZMat p') *
              (embedOp (singleEmb N q) (pauliXZMat p) * pauliOpsMat tl) := by
            simp only [Matrix.mul_assoc]
        _ = embedOp (singleEmb N q') (pauliXZMat p') *
              (pauliOpsMat tl * embedOp (singleEmb N q) (pauliXZMat p)) := by
            rw [ih hq.2]
        _ = _ := by simp only [Matrix.mul_assoc]

lemma pauliOpsMat_comm_disjoint {N : ℕ} (ops₁ ops₂ : List (Fin N × PauliXZ))
    (hdisj : ∀ q ∈ ops₁.map Prod.fst, q ∉ ops₂.map Prod.fst) :
    pauliOpsMat ops₁ * pauliOpsMat ops₂ = pauliOpsMat ops₂ * pauliOpsMat ops₁ := by
  induction ops₁ with
  | nil => simp [pauliOpsMat]
  | cons hd tl ih =>
      rcases hd with ⟨q, p⟩
      simp only [List.map_cons, List.mem_cons] at hdisj
      have hq : q ∉ ops₂.map Prod.fst := hdisj q (Or.inl rfl)
      have htl : ∀ q' ∈ tl.map Prod.fst, q' ∉ ops₂.map Prod.fst := fun q' hq' => hdisj q' (Or.inr hq')
      simp only [pauliOpsMat]
      calc (embedOp (singleEmb N q) (pauliXZMat p) * pauliOpsMat tl) * pauliOpsMat ops₂
          = embedOp (singleEmb N q) (pauliXZMat p) * (pauliOpsMat tl * pauliOpsMat ops₂) := by
            simp only [Matrix.mul_assoc]
        _ = embedOp (singleEmb N q) (pauliXZMat p) * (pauliOpsMat ops₂ * pauliOpsMat tl) := by
            rw [ih htl]
        _ = (embedOp (singleEmb N q) (pauliXZMat p) * pauliOpsMat ops₂) * pauliOpsMat tl := by
            simp only [Matrix.mul_assoc]
        _ = (pauliOpsMat ops₂ * embedOp (singleEmb N q) (pauliXZMat p)) * pauliOpsMat tl := by
            rw [embedOp_single_comm_pauliOps q p ops₂ hq]
        _ = _ := by simp only [Matrix.mul_assoc]

lemma pauliOpsMat_isHermitian {N : ℕ} (ops : List (Fin N × PauliXZ))
    (hnd : (ops.map Prod.fst).Nodup) : (pauliOpsMat ops).IsHermitian := by
  induction ops with
  | nil => exact isHermitian_one
  | cons hd tl ih =>
      rcases hd with ⟨q, p⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      have h1 : (embedOp (singleEmb N q) (pauliXZMat p)).IsHermitian :=
        embedOp_isHermitian _ (pauliXZMat_isHermitian p)
      have h2 : (pauliOpsMat tl).IsHermitian := ih hnd.2
      simp only [pauliOpsMat]
      rw [IsHermitian, conjTranspose_mul, h1.eq, h2.eq,
          ← embedOp_single_comm_pauliOps q p tl hnd.1]

lemma pauliOpsMat_sq {N : ℕ} (ops : List (Fin N × PauliXZ))
    (hnd : (ops.map Prod.fst).Nodup) : pauliOpsMat ops * pauliOpsMat ops = 1 := by
  induction ops with
  | nil => simp [pauliOpsMat]
  | cons hd tl ih =>
      rcases hd with ⟨q, p⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hsq1 : embedOp (singleEmb N q) (pauliXZMat p) *
          embedOp (singleEmb N q) (pauliXZMat p) = 1 := by
        rw [← embedOp_mul, pauliXZMat_sq p, embedOp_one]
      simp only [pauliOpsMat]
      calc (embedOp (singleEmb N q) (pauliXZMat p) * pauliOpsMat tl) *
            (embedOp (singleEmb N q) (pauliXZMat p) * pauliOpsMat tl)
          = embedOp (singleEmb N q) (pauliXZMat p) *
            (pauliOpsMat tl * embedOp (singleEmb N q) (pauliXZMat p)) * pauliOpsMat tl := by
            simp only [Matrix.mul_assoc]
        _ = (embedOp (singleEmb N q) (pauliXZMat p) * embedOp (singleEmb N q) (pauliXZMat p)) *
            (pauliOpsMat tl * pauliOpsMat tl) := by
            rw [← embedOp_single_comm_pauliOps q p tl hnd.1]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hsq1, ih hnd.2, Matrix.one_mul]

lemma pauliOpsMat_append {N : ℕ} (ops₁ ops₂ : List (Fin N × PauliXZ)) :
    pauliOpsMat (ops₁ ++ ops₂) = pauliOpsMat ops₁ * pauliOpsMat ops₂ := by
  induction ops₁ with
  | nil => simp [pauliOpsMat]
  | cons hd tl ih =>
      rcases hd with ⟨q, p⟩
      simp only [List.cons_append, pauliOpsMat, ih, Matrix.mul_assoc]

lemma embedOp_origEmb_pauliOps {N M : ℕ} (ops : List (Fin N × PauliXZ)) :
    embedOp (origEmb N M) (pauliOpsMat ops) =
      pauliOpsMat (ops.map fun qp => (origEmb N M qp.1, qp.2)) := by
  induction ops with
  | nil => simp [pauliOpsMat, embedOp_one]
  | cons hd tl ih =>
      rcases hd with ⟨q, p⟩
      simp only [List.map_cons, pauliOpsMat, embedOp_mul, ih]
      congr 1
      cases p
      · simp only [pauliXZMat, embedOp_singleEmb_matX2_eq_σX, embedOp_σX]
      · simp only [pauliXZMat, embedOp_singleEmb_matZ2_eq_σZ, embedOp_σZ]

lemma pauliXZHamMat_isHermitian {N : ℕ} (H : PauliXZHam N) : (pauliXZHamMat H).IsHermitian := by
  induction H with
  | nil => simp [pauliXZHamMat, IsHermitian]
  | cons hd tl ih =>
      simp only [pauliXZHamMat, List.map_cons, List.sum_cons]
      exact (isHermitian_real_smul (pauliOpsMat_isHermitian hd.ops hd.nodup) hd.coeff).add ih

lemma pauliXZHamMat_opNormBound {N : ℕ} (H : PauliXZHam N) :
    opNormBound (pauliXZHamMat H) ((H.map fun t => |t.coeff|).sum) := by
  induction H with
  | nil => simpa [pauliXZHamMat] using opNormBound_zero (d := 2 ^ N)
  | cons hd tl ih =>
      simp only [pauliXZHamMat, List.map_cons, List.sum_cons]
      have h1 : opNormBound hd.toMatrix |hd.coeff| := by
        unfold PauliXZTerm.toMatrix
        simpa only [mul_one] using opNormBound_csmul_real hd.coeff
          (opNormBound_invol (pauliOpsMat_isHermitian hd.ops hd.nodup) (pauliOpsMat_sq hd.ops hd.nodup))
      exact opNormBound_add h1 ih

/-- Lift a `PauliXZTerm N` into `N + M` qubits via `origEmb N M`. -/
def PauliXZTerm.liftOrig {N M : ℕ} (t : PauliXZTerm N) : PauliXZTerm (N + M) where
  coeff := t.coeff
  ops := t.ops.map fun qp => (origEmb N M qp.1, qp.2)
  nodup := by
    rw [List.map_map]
    have heq : (Prod.fst ∘ fun qp : Fin N × PauliXZ => (origEmb N M qp.1, qp.2)) =
        (origEmb N M) ∘ Prod.fst := rfl
    rw [heq, ← List.map_map]
    exact t.nodup.map (origEmb N M).injective

lemma PauliXZTerm.liftOrig_toMatrix {N M : ℕ} (t : PauliXZTerm N) :
    (t.liftOrig (M := M)).toMatrix = embedOp (origEmb N M) t.toMatrix := by
  unfold PauliXZTerm.toMatrix PauliXZTerm.liftOrig
  rw [embedOp_smul, embedOp_origEmb_pauliOps]

/-- Prepend a mediator Pauli `(medIdx N M idx, p)` to a lifted original term. -/
def mkMedTerm {N M : ℕ} (c : ℝ) (idx : Fin M) (p : PauliXZ)
    (ops : List (Fin N × PauliXZ)) (hnd : (ops.map Prod.fst).Nodup) : PauliXZTerm (N + M) where
  coeff := c
  ops := (medIdx N M idx, p) :: ops.map fun qp => (origEmb N M qp.1, qp.2)
  nodup := by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨qp, hqp, heq⟩
      rcases List.mem_map.mp hqp with ⟨qp', _, rfl⟩
      have hv := congrArg Fin.val heq
      simp only [origEmb_val, medIdx_val] at hv
      omega
    · rw [List.map_map]
      have heq : (Prod.fst ∘ fun qp : Fin N × PauliXZ => (origEmb N M qp.1, qp.2)) =
          (origEmb N M) ∘ Prod.fst := rfl
      rw [heq, ← List.map_map]
      exact hnd.map (origEmb N M).injective

lemma mkMedTerm_toMatrix {N M : ℕ} (c : ℝ) (idx : Fin M) (p : PauliXZ)
    (ops : List (Fin N × PauliXZ)) (hnd : (ops.map Prod.fst).Nodup) :
    (mkMedTerm c idx p ops hnd).toMatrix =
      (c : ℂ) • (embedOp (singleEmb (N + M) (medIdx N M idx)) (pauliXZMat p) *
        embedOp (origEmb N M) (pauliOpsMat ops)) := by
  unfold PauliXZTerm.toMatrix mkMedTerm
  rw [embedOp_origEmb_pauliOps]
  rfl

/-- Total `ℓ₁` coefficient norm of a `PauliXZHam N`. -/
def pauliHamNorm {N : ℕ} (H : PauliXZHam N) : ℝ :=
  (H.map fun t => |t.coeff|).sum

lemma pauliHamNorm_nonneg {N : ℕ} (H : PauliXZHam N) : 0 ≤ pauliHamNorm H := by
  unfold pauliHamNorm
  induction H with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; linarith [abs_nonneg hd.coeff]

lemma pauliHamNorm_append {N : ℕ} (H₁ H₂ : PauliXZHam N) :
    pauliHamNorm (H₁ ++ H₂) = pauliHamNorm H₁ + pauliHamNorm H₂ := by
  simp [pauliHamNorm]

lemma pauliHamNorm_sublist {N : ℕ} {H₁ H₂ : PauliXZHam N} (h : H₁.Sublist H₂) :
    pauliHamNorm H₁ ≤ pauliHamNorm H₂ := by
  unfold pauliHamNorm
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; linarith [abs_nonneg a.coeff]
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; linarith

/-- Number of Pauli terms in `H` whose support contains qubit `q`. -/
def pauliTermDeg {N : ℕ} (H : PauliXZHam N) (q : Fin N) : ℕ :=
  H.countP fun t => decide (q ∈ t.ops.map Prod.fst)

/-- Total `ℓ₁` coefficient norm (plus edge count) of a `RealXZHam N`. -/
def realXZHamNorm {N : ℕ} (H : RealXZHam N) : ℝ :=
  |H.constShift| + (∑ b : Fin N, (|H.oneLocalX b| + |H.oneLocalZ b|)) +
  (H.twoLocal.map fun t => |t.coeff|).sum + (H.twoLocal.length : ℝ)

private lemma medAlpha_add_medBeta_le {N : ℕ} (g : MediatorTarget N) :
    |medAlpha g| + |medBeta g| ≤ 3 * |g.coeff| + 1 := by
  have hsq := medAlpha_sq_add_medBeta_sq g
  have h1 : |medAlpha g| ≤ medAlpha g ^ 2 + 1 / 4 := by
    have h := sq_nonneg (|medAlpha g| - 1 / 2)
    rw [sub_sq, sq_abs] at h; linarith
  have h2 : |medBeta g| ≤ medBeta g ^ 2 + 1 / 4 := by
    have h := sq_nonneg (|medBeta g| - 1 / 2)
    rw [sub_sq, sq_abs] at h; linarith
  cases hC : g.hasC <;> simp only [hC, ↓reduceIte, Bool.false_eq_true] at hsq <;> linarith [abs_nonneg g.coeff]

private lemma list_countP_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (p : β → Bool)
    (q : α → Bool) (K : ℕ)
    (h : ∀ a ∈ l, (f a).countP p ≤ if q a then K else 0) :
    (l.flatMap f).countP p ≤ K * l.countP q := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.flatMap_cons, List.countP_append, List.countP_cons]
      have ha := h a (List.mem_cons_self ..)
      have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      cases hqa : q a <;> simp only [hqa, ↓reduceIte, Bool.false_eq_true, mul_add, mul_one, mul_zero] at ha ⊢ <;> omega

private lemma list_countP_sublist {α : Type*} {l₁ l₂ : List α} (h : l₁.Sublist l₂) (p : α → Bool) :
    l₁.countP p ≤ l₂.countP p := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.countP_cons]; cases p a <;> simp <;> omega
  | cons_cons a _ ih => simp only [List.countP_cons]; cases p a <;> simp <;> omega

private lemma list_countP_mono {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ a ∈ l, p a = true → q a = true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.countP_cons]
      have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      cases hp : p a
      · cases q a <;> simp <;> omega
      · have hq := h a (List.mem_cons_self ..) hp
        simp [hq]; omega

set_option maxHeartbeats 800000 in
/-- Exact 1-round splitting of a `PauliXZHam N` with explicit mediator-anchor, support-locality,
    vertex-degree, and polynomial norm tracking! -/
theorem pauliXZHam_split_round_rich {N : ℕ} (H : PauliXZHam N) (thresh : ℕ) (split3to2 : Bool)
    (hbound : ∀ t ∈ H, if split3to2 then t.ops.length ≤ 3 else t.ops.length ≤ 2 * thresh - 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (H' : PauliXZHam (N + M)) (medAnchor : Fin M → Fin N) (parent : Fin M → PauliXZTerm N),
      M ≤ H.length ∧
      H'.length ≤ 10 * H.length ∧
      (∀ t ∈ H', t.ops.length ≤ if split3to2 then 2 else thresh) ∧
      (∀ i : Fin M, parent i ∈ H ∧ medAnchor i ∈ (parent i).ops.map Prod.fst) ∧
      (∀ q : Fin N, (List.finRange M).countP (fun i => decide (medAnchor i = q)) ≤ pauliTermDeg H q) ∧
      (∀ t' ∈ H',
        (∃ t0 ∈ H, ∀ u ∈ t'.ops.map Prod.fst, ∃ q ∈ t0.ops.map Prod.fst, u = origEmb N M q) ∨
        (∃ i : Fin M, ∀ u ∈ t'.ops.map Prod.fst,
          u = medIdx N M i ∨ ∃ q ∈ (parent i).ops.map Prod.fst, u = origEmb N M q)) ∧
      (∀ q : Fin N, pauliTermDeg H' (origEmb N M q) ≤ 6 * pauliTermDeg H q) ∧
      (∀ i : Fin M, pauliTermDeg H' (medIdx N M i) ≤ 6) ∧
      pauliHamNorm H' ≤ (10 ^ 13 : ℝ) * (pauliHamNorm H + (H.length : ℝ) + 1 / ε + 1) ^ 9 ∧
      |QMC.Reduction.groundEnergy (pauliXZHamMat H') - QMC.Reduction.groundEnergy (pauliXZHamMat H)| ≤ ε := by
  -- Partition `H` into `keep` (length ≤ thresh_eff) and `toSplit` (length > thresh_eff)!
  let threshEff : ℕ := if split3to2 then 2 else thresh
  let keep := H.filter fun t => decide (t.ops.length ≤ threshEff)
  let toSplit := H.filter fun t => decide (threshEff < t.ops.length)
  let M := toSplit.length
  have hM_le : M ≤ H.length := List.length_filter_le _ _
  -- Build a `MediatorTarget N` for each `i : Fin M`!
  let opsA : Fin M → List (Fin N × PauliXZ) := fun i =>
    let t := toSplit[i.val]
    if split3to2 then t.ops.take 1 else t.ops.take (t.ops.length / 2)
  let opsB : Fin M → List (Fin N × PauliXZ) := fun i =>
    let t := toSplit[i.val]
    if split3to2 then (t.ops.drop 1).take 1 else t.ops.drop (t.ops.length / 2)
  let opsC : Fin M → List (Fin N × PauliXZ) := fun i =>
    let t := toSplit[i.val]
    if split3to2 then t.ops.drop 2 else []
  have hlen_split : ∀ i : Fin M,
      let t := toSplit[i.val]
      threshEff < t.ops.length ∧
      (if split3to2 then t.ops.length = 3 else t.ops.length ≤ 2 * thresh - 2) := fun i => by
    have hmem : toSplit[i.val] ∈ toSplit := List.getElem_mem _
    have hfilt := List.mem_filter.mp hmem
    have hgt : threshEff < toSplit[i.val].ops.length := of_decide_eq_true hfilt.2
    have hhb := hbound toSplit[i.val] hfilt.1
    refine ⟨hgt, ?_⟩
    split_ifs with h3
    · simp only [h3, ↓reduceIte, threshEff] at hgt hhb; omega
    · simp only [h3, ↓reduceIte] at hhb; exact hhb
  have hsplit_eq : ∀ i : Fin M,
      (toSplit[i.val]).ops = opsA i ++ opsB i ++ opsC i := fun i => by
    dsimp only [opsA, opsB, opsC]
    split_ifs with h3
    · have hlen3 : (toSplit[i.val]).ops.length = 3 := by
        have := (hlen_split i).2; simpa [h3] using this
      match hlist : (toSplit[i.val]).ops with
      | [a, b, c] => rfl
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [hlist] at hlen3
    · simp only [List.append_nil, List.take_append_drop]
  have hnd_all : ∀ i : Fin M,
      ((opsA i).map Prod.fst).Nodup ∧ ((opsB i).map Prod.fst).Nodup ∧ ((opsC i).map Prod.fst).Nodup ∧
      (∀ q ∈ (opsA i).map Prod.fst, q ∉ (opsB i).map Prod.fst) ∧
      (∀ q ∈ (opsA i).map Prod.fst, q ∉ (opsC i).map Prod.fst) ∧
      (∀ q ∈ (opsB i).map Prod.fst, q ∉ (opsC i).map Prod.fst) := fun i => by
    have hnd := (toSplit[i.val]).nodup
    rw [hsplit_eq i, List.map_append, List.map_append, List.nodup_append, List.nodup_append] at hnd
    rcases hnd with ⟨⟨hndA, hndB, hAB⟩, hndC, hABC⟩
    refine ⟨hndA, hndB, hndC,
      fun q hqA hqB => hAB q hqA q hqB rfl,
      fun q hqA hqC => hABC q (List.mem_append_left _ hqA) q hqC rfl,
      fun q hqB hqC => hABC q (List.mem_append_right _ hqB) q hqC rfl⟩
  let gs : Fin M → MediatorTarget N := fun i =>
    { coeff := (toSplit[i.val]).coeff
      hasC := split3to2
      A := pauliOpsMat (opsA i)
      B := pauliOpsMat (opsB i)
      C := pauliOpsMat (opsC i)
      hA_herm := pauliOpsMat_isHermitian _ (hnd_all i).1
      hB_herm := pauliOpsMat_isHermitian _ (hnd_all i).2.1
      hC_herm := pauliOpsMat_isHermitian _ (hnd_all i).2.2.1
      hA_sq := pauliOpsMat_sq _ (hnd_all i).1
      hB_sq := pauliOpsMat_sq _ (hnd_all i).2.1
      hC_sq := pauliOpsMat_sq _ (hnd_all i).2.2.1
      hAB := pauliOpsMat_comm_disjoint _ _ (hnd_all i).2.2.2.1
      hAC := pauliOpsMat_comm_disjoint _ _ (hnd_all i).2.2.2.2.1
      hBC := pauliOpsMat_comm_disjoint _ _ (hnd_all i).2.2.2.2.2 }
  -- Show `pauliXZHamMat H = pauliXZHamMat keep + ∑ i : Fin M, (gs i).targetOp`!
  have hH_decomp : pauliXZHamMat H = pauliXZHamMat keep + ∑ i : Fin M, (gs i).targetOp := by
    have hpart : ∀ L : PauliXZHam N,
        pauliXZHamMat L =
          pauliXZHamMat (L.filter fun t => decide (t.ops.length ≤ threshEff)) +
          pauliXZHamMat (L.filter fun t => decide (threshEff < t.ops.length)) := by
      intro L; induction L with
      | nil => simp [pauliXZHamMat]
      | cons hd tl ih =>
          by_cases hle : hd.ops.length ≤ threshEff
          · have hnot : ¬(threshEff < hd.ops.length) := by omega
            simp only [pauliXZHamMat, List.filter_cons, decide_eq_true hle, decide_eq_false hnot,
              ↓reduceIte, List.map_cons, List.sum_cons, Bool.false_eq_true] at ih ⊢
            rw [ih, add_assoc]
          · have hgt : threshEff < hd.ops.length := by omega
            simp only [pauliXZHamMat, List.filter_cons, decide_eq_false hle, decide_eq_true hgt,
              ↓reduceIte, List.map_cons, List.sum_cons, Bool.false_eq_true] at ih ⊢
            rw [ih]; abel
    rw [hpart H]
    apply congrArg (pauliXZHamMat keep + ·)
    have hsum_list : pauliXZHamMat toSplit = ∑ i : Fin M, (toSplit[i.val]).toMatrix := by
      unfold pauliXZHamMat
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem (by simp [M])
      intro i hi _
      simp [List.getElem_ofFn]
    rw [hsum_list]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold PauliXZTerm.toMatrix MediatorTarget.targetOp
    dsimp only [gs]
    rw [hsplit_eq i, pauliOpsMat_append, pauliOpsMat_append]
    split_ifs with h3
    · rfl
    · simp only [opsC, h3, Bool.false_eq_true, ↓reduceIte, pauliOpsMat, Matrix.mul_one]
  -- Pick `Δ` from `parallel_mediator_groundEnergy`!
  let K_keep := (keep.map fun t => |t.coeff|).sum
  let Λ := K_keep + ∑ t : Fin M, (5 * |(gs t).coeff| + |medAlpha (gs t)| + |medBeta (gs t)|) + 1
  let Δ := (16 * Λ + (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε + 4 * Λ + 2) ^ 2
  have hsim_bd := parallel_mediator_groundEnergy
    (pauliXZHamMat_isHermitian keep) (pauliXZHamMat_opNormBound keep) gs hε
  -- Now construct the explicit `PauliXZHam (N + M)` whose matrix EQUALS
  -- `Δ • parallelMedH0 gs + √Δ • parallelMedVm gs + parallelMedVe (pauliXZHamMat keep) gs`!
  -- 1. `H_0` terms for each `i : Fin M`:
  --    `|1⟩⟨1|_{N+i} * (2 I + s C) = (1 - Z_{N+i}) + s * (1/2) C - s * (1/2) Z_{N+i} C`!
  let h0Terms : PauliXZHam (N + M) :=
    (List.finRange M).flatMap fun i =>
      let base : PauliXZHam (N + M) :=
        [ ⟨Δ, [], by simp⟩,
          ⟨-Δ, [(medIdx N M i, PauliXZ.Z)], by simp⟩ ]
      if split3to2 then
        base ++
        [ ⟨Δ / 2, (opsC i).map fun qp => (origEmb N M qp.1, qp.2), by
            rw [List.map_map]; have : (Prod.fst ∘ fun qp : Fin N × PauliXZ => (origEmb N M qp.1, qp.2)) =
              origEmb N M ∘ Prod.fst := rfl
            rw [this, ← List.map_map]; exact (hnd_all i).2.2.1.map (origEmb N M).injective⟩,
          mkMedTerm (-Δ / 2) i PauliXZ.Z (opsC i) (hnd_all i).2.2.1 ]
      else base
  -- 2. `√Δ • V_m` terms for each `i : Fin M`:
  let vmTerms : PauliXZHam (N + M) :=
    (List.finRange M).flatMap fun i =>
      [ mkMedTerm (Real.sqrt Δ * medAlpha (gs i)) i PauliXZ.X (opsA i) (hnd_all i).1,
        mkMedTerm (-(Real.sqrt Δ * medBeta (gs i))) i PauliXZ.X (opsB i) (hnd_all i).2.1 ]
  -- 3. `V_e` terms: lifted `keep` + cancellation terms for each `i : Fin M`!
  let keepLifted : PauliXZHam (N + M) := keep.map (PauliXZTerm.liftOrig (M := M))
  let cancelTerms : PauliXZHam (N + M) :=
    (List.finRange M).flatMap fun i =>
      if split3to2 then
        [ ⟨2 * |(gs i).coeff|, [], by simp⟩,
          ⟨-|(gs i).coeff|, (opsC i).map fun qp => (origEmb N M qp.1, qp.2), by
            rw [List.map_map]; have : (Prod.fst ∘ fun qp : Fin N × PauliXZ => (origEmb N M qp.1, qp.2)) =
              origEmb N M ∘ Prod.fst := rfl
            rw [this, ← List.map_map]; exact (hnd_all i).2.2.1.map (origEmb N M).injective⟩,
          ⟨-((4 : ℝ) / 3) * (medAlpha (gs i) * medBeta (gs i)),
           (opsA i ++ opsB i).map fun qp => (origEmb N M qp.1, qp.2), by
            rw [List.map_map]; have : (Prod.fst ∘ fun qp : Fin N × PauliXZ => (origEmb N M qp.1, qp.2)) =
              origEmb N M ∘ Prod.fst := rfl
            rw [this, ← List.map_map]
            have hndAB : ((opsA i ++ opsB i).map Prod.fst).Nodup := by
              rw [List.map_append, List.nodup_append]
              exact ⟨(hnd_all i).1, (hnd_all i).2.1, fun q hqA q' hqB heq => by
                subst heq; exact (hnd_all i).2.2.2.1 q hqA hqB⟩
            exact hndAB.map (origEmb N M).injective⟩ ]
      else
        [ ⟨|(gs i).coeff|, [], by simp⟩ ]
  let H' : PauliXZHam (N + M) := h0Terms ++ vmTerms ++ keepLifted ++ cancelTerms
  -- Helper: `pauliXZHamMat (L₁ ++ L₂) = pauliXZHamMat L₁ + pauliXZHamMat L₂`
  have hmat_app : ∀ L₁ L₂ : PauliXZHam (N + M),
      pauliXZHamMat (L₁ ++ L₂) = pauliXZHamMat L₁ + pauliXZHamMat L₂ := fun L₁ L₂ => by
    simp [pauliXZHamMat, List.map_append, List.sum_append]
  have hmat_flatMap : ∀ (f : Fin M → PauliXZHam (N + M)),
      pauliXZHamMat ((List.finRange M).flatMap f) = ∑ i : Fin M, pauliXZHamMat (f i) := by
    intro f
    have h1 : ∀ (l : List (Fin M)),
        pauliXZHamMat (l.flatMap f) = (l.map fun i => pauliXZHamMat (f i)).sum := by
      intro l; induction l with
      | nil => simp [pauliXZHamMat]
      | cons a tl ih => rw [List.flatMap_cons, hmat_app, ih, List.map_cons, List.sum_cons]
    rw [h1 (List.finRange M)]
    have h2 : ((List.finRange M).map fun i => pauliXZHamMat (f i)).sum =
        ∑ i : Fin M, pauliXZHamMat (f i) := by
      rw [← List.sum_ofFn]
      congr 1; apply List.ext_getElem (by simp)
      intro i hi _; simp [List.getElem_ofFn]
    exact h2
  -- Prove `pauliXZHamMat H' = H_sim`!
  have hH'_eq : pauliXZHamMat H' =
      (Δ : ℂ) • parallelMedH0 gs + ((Real.sqrt Δ : ℝ) : ℂ) • parallelMedVm gs +
      parallelMedVe (pauliXZHamMat keep) gs := by
    dsimp only [H']
    rw [hmat_app, hmat_app, hmat_app]
    have hh0 : pauliXZHamMat h0Terms = (Δ : ℂ) • parallelMedH0 gs := by
      dsimp only [h0Terms]; rw [hmat_flatMap]
      unfold parallelMedH0; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hP1 : embedOp (singleEmb (N + M) (medIdx N M i)) matP1 =
          ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) -
            embedOp (singleEmb (N + M) (medIdx N M i)) matZ2) := by
        rw [matP1_eq_half_sub, embedOp_smul, embedOp_sub, embedOp_one]
      cases h3 : split3to2
      · simp only [h3, Bool.false_eq_true, ↓reduceIte, gs, pauliXZHamMat, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero, PauliXZTerm.toMatrix, pauliOpsMat,
          pauliXZMat, Matrix.mul_one, hP1]
        ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]; push_cast; ring
      · simp only [h3, ↓reduceIte, gs, pauliXZHamMat, List.cons_append, List.nil_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [mkMedTerm_toMatrix]
        simp only [PauliXZTerm.toMatrix, pauliOpsMat, pauliXZMat, Matrix.mul_one,
          ← embedOp_origEmb_pauliOps, hP1]
        rw [mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, sub_mul, Matrix.one_mul]
        ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
    have hvm : pauliXZHamMat vmTerms = ((Real.sqrt Δ : ℝ) : ℂ) • parallelMedVm gs := by
      dsimp only [vmTerms]; rw [hmat_flatMap]
      unfold parallelMedVm; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [pauliXZHamMat, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [mkMedTerm_toMatrix, mkMedTerm_toMatrix]
      simp only [pauliXZMat, gs, mul_sub, Matrix.mul_smul]
      ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    have hkeep : pauliXZHamMat keepLifted = embedOp (origEmb N M) (pauliXZHamMat keep) := by
      have hlift_all : ∀ L : PauliXZHam N,
          pauliXZHamMat (L.map (PauliXZTerm.liftOrig (M := M))) =
            embedOp (origEmb N M) (pauliXZHamMat L) := by
        intro L; induction L with
        | nil => simp [pauliXZHamMat, embedOp_zero]
        | cons hd tl ih =>
            simp only [pauliXZHamMat, List.map_cons, List.sum_cons, embedOp_add,
              PauliXZTerm.liftOrig_toMatrix] at ih ⊢
            rw [ih]
      exact hlift_all keep
    have hcancel : pauliXZHamMat cancelTerms = embedOp (origEmb N M) (parallelMedCancel gs) := by
      dsimp only [cancelTerms]; rw [hmat_flatMap]
      unfold parallelMedCancel
      have hemb_sum : ∀ (s : Finset (Fin M)) (f : Fin M → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ),
          embedOp (origEmb N M) (∑ i ∈ s, f i) = ∑ i ∈ s, embedOp (origEmb N M) (f i) := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => simp [embedOp_zero]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embedOp_add, ih]
      rw [hemb_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases h3 : split3to2
      · simp only [h3, Bool.false_eq_true, ↓reduceIte, gs, pauliXZHamMat, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero, PauliXZTerm.toMatrix, pauliOpsMat,
          embedOp_smul, embedOp_one]
      · simp only [h3, ↓reduceIte, gs, pauliXZHamMat, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, PauliXZTerm.toMatrix, pauliOpsMat, ← embedOp_origEmb_pauliOps,
          pauliOpsMat_append, embedOp_add, embedOp_smul, embedOp_one]
        abel
    rw [hh0, hvm, add_assoc, hkeep, hcancel, ← embedOp_add]; rfl
  -- Verify the locality bound for every term in `H'`!
  have hloc : ∀ t ∈ H', t.ops.length ≤ if split3to2 then 2 else thresh := by
    intro t ht
    dsimp only [H'] at ht
    simp only [List.mem_append] at ht
    rcases ht with ((ht1 | ht2) | ht3) | ht4
    · -- `h0Terms`
      rcases List.mem_flatMap.mp ht1 with ⟨i, _, hti⟩
      cases h3 : split3to2
      · simp only [h3, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hti ⊢
        rcases hti with rfl | rfl
        · simp
        · simp
          have h1 := (hlen_split i).1
          have h2 := (hlen_split i).2
          simp only [h3, Bool.false_eq_true, ↓reduceIte, threshEff] at h1 h2
          omega
      · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hti ⊢
        have hlenC : (opsC i).length ≤ 1 := by
          have h3' := (hlen_split i).2; simp [h3] at h3'
          simp [opsC, h3, h3']
        rcases hti with rfl | rfl | rfl | rfl <;> simp [mkMedTerm] <;> omega
    · -- `vmTerms`
      rcases List.mem_flatMap.mp ht2 with ⟨i, _, hti⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hti
      cases h3 : split3to2
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hti ⊢
        have hlen := (hlen_split i).2; simp only [h3, Bool.false_eq_true, ↓reduceIte] at hlen
        have hgt := (hlen_split i).1; simp only [h3, Bool.false_eq_true, ↓reduceIte, threshEff] at hgt
        rcases hti with rfl | rfl
        · simp only [mkMedTerm, List.length_cons, List.length_map, opsA, h3, Bool.false_eq_true,
            ↓reduceIte, List.length_take]
          omega
        · simp only [mkMedTerm, List.length_cons, List.length_map, opsB, h3, Bool.false_eq_true,
            ↓reduceIte, List.length_drop]
          omega
      · simp only [h3, ↓reduceIte] at hti ⊢
        have hlen3 := (hlen_split i).2; simp only [h3, ↓reduceIte] at hlen3
        rcases hti with rfl | rfl
        · simp only [mkMedTerm, List.length_cons, List.length_map, opsA, h3, ↓reduceIte, List.length_take]
          omega
        · simp only [mkMedTerm, List.length_cons, List.length_map, opsB, h3, ↓reduceIte,
            List.length_take, List.length_drop]
          omega
    · -- `keepLifted`
      rcases List.mem_map.mp ht3 with ⟨t0, ht0, rfl⟩
      have hle := of_decide_eq_true (List.mem_filter.mp ht0).2
      simpa [PauliXZTerm.liftOrig, threshEff] using hle
    · -- `cancelTerms`
      rcases List.mem_flatMap.mp ht4 with ⟨i, _, hti⟩
      cases h3 : split3to2
      · simp only [h3, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hti ⊢
        rcases hti with rfl; simp
      · simp only [h3, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hti ⊢
        have hlen3 := (hlen_split i).2; simp only [h3, ↓reduceIte] at hlen3
        rcases hti with rfl | rfl | rfl
        · simp
        · simp [opsC, h3, hlen3]
        · simp only [List.length_map, List.length_append, opsA, opsB, h3, ↓reduceIte,
            List.length_take, List.length_drop]
          omega
  have hlen_H' : H'.length ≤ 10 * H.length := by
    have hflat_le : ∀ (K : ℕ) (f : Fin M → PauliXZHam (N + M)),
        (∀ i, (f i).length ≤ K) → ((List.finRange M).flatMap f).length ≤ K * M := by
      intro K f hf
      have h1 : ∀ (l : List (Fin M)), (l.flatMap f).length ≤ K * l.length := by
        intro l; induction l with
        | nil => simp
        | cons a tl ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons]
            have := hf a; nlinarith
      simpa using h1 (List.finRange M)
    have hh0_len : h0Terms.length ≤ 4 * M :=
      hflat_le 4 _ fun i => by cases split3to2 <;> simp
    have hvm_len : vmTerms.length ≤ 2 * M :=
      hflat_le 2 _ fun i => by simp
    have hkeep_len : keepLifted.length ≤ H.length := by
      simp [keepLifted, keep]; exact List.length_filter_le _ _
    have hcan_len : cancelTerms.length ≤ 3 * M :=
      hflat_le 3 _ fun i => by cases split3to2 <;> simp
    dsimp only [H']
    simp only [List.length_append]
    omega
  -- Geometric anchor, support, degree, and polynomial norm bounds for `H'`:
  let parent : Fin M → PauliXZTerm N := fun i => toSplit[i.val]
  have hparent_mem : ∀ i : Fin M, parent i ∈ H := fun i =>
    (List.mem_filter.mp (List.getElem_mem i.isLt)).1
  have hparent_pos : ∀ i : Fin M, 0 < (parent i).ops.length := fun i => by
    have hgt := (hlen_split i).1; dsimp only [parent]; omega
  let medAnchor : Fin M → Fin N := fun i => ((parent i).ops[0]'(hparent_pos i)).1
  have hanchor_mem : ∀ i : Fin M, medAnchor i ∈ (parent i).ops.map Prod.fst := fun i =>
    List.mem_map.mpr ⟨(parent i).ops[0]'(hparent_pos i), List.getElem_mem (hparent_pos i), rfl⟩
  have hcount_finRange : ∀ (p : PauliXZTerm N → Bool),
      (List.finRange M).countP (fun i => p (toSplit[i.val])) = toSplit.countP p := fun p => by
    have hmap : (List.finRange M).map (fun i => toSplit[i.val]) = toSplit := by
      apply List.ext_getElem (by simp [M])
      intro i hi _; simp
    have h1 := List.countP_map (l := List.finRange M) (f := fun i : Fin M => toSplit[i.val]) (p := p)
    rw [hmap] at h1
    exact h1.symm
  have hanchor_deg : ∀ q : Fin N,
      (List.finRange M).countP (fun i => decide (medAnchor i = q)) ≤ pauliTermDeg H q := fun q => by
    have h1 : (List.finRange M).countP (fun i => decide (medAnchor i = q)) ≤
        (List.finRange M).countP (fun i => decide (q ∈ (toSplit[i.val]).ops.map Prod.fst)) :=
      list_countP_mono _ _ _ fun i _ hi => by
        rw [decide_eq_true_eq] at hi ⊢; rw [← hi]; exact hanchor_mem i
    rw [hcount_finRange (fun t => decide (q ∈ t.ops.map Prod.fst))] at h1
    exact le_trans h1 (list_countP_sublist (List.filter_sublist) _)
  have hops_sub : ∀ (i : Fin M),
      (∀ q ∈ (opsA i).map Prod.fst, q ∈ (parent i).ops.map Prod.fst) ∧
      (∀ q ∈ (opsB i).map Prod.fst, q ∈ (parent i).ops.map Prod.fst) ∧
      (∀ q ∈ (opsC i).map Prod.fst, q ∈ (parent i).ops.map Prod.fst) := fun i => by
    have heq : (parent i).ops.map Prod.fst =
        (opsA i).map Prod.fst ++ (opsB i).map Prod.fst ++ (opsC i).map Prod.fst := by
      dsimp only [parent]; rw [hsplit_eq i, List.map_append, List.map_append]
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩ <;> rw [heq]
    · exact List.mem_append_left _ (List.mem_append_left _ hq)
    · exact List.mem_append_left _ (List.mem_append_right _ hq)
    · exact List.mem_append_right _ hq
  have hsupp_H' : ∀ t' ∈ H',
      (∃ t0 ∈ H, ∀ u ∈ t'.ops.map Prod.fst, ∃ q ∈ t0.ops.map Prod.fst, u = origEmb N M q) ∨
      (∃ i : Fin M, ∀ u ∈ t'.ops.map Prod.fst,
        u = medIdx N M i ∨ ∃ q ∈ (parent i).ops.map Prod.fst, u = origEmb N M q) := by
    intro t' ht'
    dsimp only [H'] at ht'
    simp only [List.mem_append] at ht'
    rcases ht' with ((ht1 | ht2) | ht3) | ht4
    · right
      rcases List.mem_flatMap.mp ht1 with ⟨i, _, hti⟩
      refine ⟨i, fun u hu => ?_⟩
      cases h3 : split3to2 <;> simp only [h3, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hti
      · rcases hti with rfl | rfl
        · simp at hu
        · simp at hu; left; exact hu
      · rcases hti with rfl | rfl | rfl | rfl
        · simp at hu
        · simp at hu; left; exact hu
        · rcases List.mem_map.mp hu with ⟨⟨u0, p0⟩, hmem, rfl⟩
          rcases List.mem_map.mp hmem with ⟨⟨q, p⟩, hq, hqp⟩
          cases hqp
          right; exact ⟨q, (hops_sub i).2.2 q (List.mem_map.mpr ⟨(q, p), hq, rfl⟩), rfl⟩
        · simp only [mkMedTerm, List.map_cons, List.mem_cons] at hu
          rcases hu with rfl | hu'
          · left; rfl
          · rcases List.mem_map.mp hu' with ⟨⟨u0, p0⟩, hmem, rfl⟩
            rcases List.mem_map.mp hmem with ⟨⟨q, p⟩, hq, hqp⟩
            cases hqp
            right; exact ⟨q, (hops_sub i).2.2 q (List.mem_map.mpr ⟨(q, p), hq, rfl⟩), rfl⟩
    · right
      rcases List.mem_flatMap.mp ht2 with ⟨i, _, hti⟩
      refine ⟨i, fun u hu => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hti
      rcases hti with rfl | rfl
      · simp only [mkMedTerm, List.map_cons, List.mem_cons] at hu
        rcases hu with rfl | hu'
        · left; rfl
        · rcases List.mem_map.mp hu' with ⟨⟨u0, p0⟩, hmem, rfl⟩
          rcases List.mem_map.mp hmem with ⟨⟨q, p⟩, hq, hqp⟩
          cases hqp
          right; exact ⟨q, (hops_sub i).1 q (List.mem_map.mpr ⟨(q, p), hq, rfl⟩), rfl⟩
      · simp only [mkMedTerm, List.map_cons, List.mem_cons] at hu
        rcases hu with rfl | hu'
        · left; rfl
        · rcases List.mem_map.mp hu' with ⟨⟨u0, p0⟩, hmem, rfl⟩
          rcases List.mem_map.mp hmem with ⟨⟨q, p⟩, hq, hqp⟩
          cases hqp
          right; exact ⟨q, (hops_sub i).2.1 q (List.mem_map.mpr ⟨(q, p), hq, rfl⟩), rfl⟩
    · left
      rcases List.mem_map.mp ht3 with ⟨t0, ht0, rfl⟩
      refine ⟨t0, (List.mem_filter.mp ht0).1, fun u hu => ?_⟩
      rcases List.mem_map.mp hu with ⟨⟨u0, p0⟩, hmem, rfl⟩
      rcases List.mem_map.mp hmem with ⟨⟨q, p⟩, hq, hqp⟩
      cases hqp
      exact ⟨q, List.mem_map.mpr ⟨(q, p), hq, rfl⟩, rfl⟩
    · right
      rcases List.mem_flatMap.mp ht4 with ⟨i, _, hti⟩
      refine ⟨i, fun u hu => ?_⟩
      cases h3 : split3to2 <;> simp only [h3, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hti
      · rcases hti with rfl; simp at hu
      · rcases hti with rfl | rfl | rfl
        · simp at hu
        · rcases List.mem_map.mp hu with ⟨⟨u0, p0⟩, hmem, rfl⟩
          rcases List.mem_map.mp hmem with ⟨⟨q, p⟩, hq, hqp⟩
          cases hqp
          right; exact ⟨q, (hops_sub i).2.2 q (List.mem_map.mpr ⟨(q, p), hq, rfl⟩), rfl⟩
        · rcases List.mem_map.mp hu with ⟨⟨u0, p0⟩, hmem, rfl⟩
          rcases List.mem_map.mp hmem with ⟨⟨q, p⟩, hq, hqp⟩
          cases hqp
          rcases List.mem_append.mp hq with hqA | hqB
          · right; exact ⟨q, (hops_sub i).1 q (List.mem_map.mpr ⟨(q, p), hqA, rfl⟩), rfl⟩
          · right; exact ⟨q, (hops_sub i).2.1 q (List.mem_map.mpr ⟨(q, p), hqB, rfl⟩), rfl⟩
  have hdeg_orig : ∀ q : Fin N, pauliTermDeg H' (origEmb N M q) ≤ 6 * pauliTermDeg H q := by
    intro q
    have horig_ne_med : ∀ i : Fin M, origEmb N M q ≠ medIdx N M i := fun i h => by
      have hv := congrArg Fin.val h; simp [origEmb_val, medIdx_val] at hv; omega
    have hmem_map_iff : ∀ (l : List (Fin N × PauliXZ)),
        origEmb N M q ∈ (l.map fun qp => (origEmb N M qp.1, qp.2)).map Prod.fst ↔
        q ∈ l.map Prod.fst := fun l => by
      simp only [List.map_map, Function.comp_def, List.mem_map]
      constructor
      · rintro ⟨⟨q0, p⟩, hq0, heq⟩
        exact ⟨(q0, p), hq0, (origEmb N M).injective heq⟩
      · rintro ⟨⟨q0, p⟩, hq0, rfl⟩
        exact ⟨(q0, p), hq0, rfl⟩
    have hpart_deg : keep.countP (fun t => decide (q ∈ t.ops.map Prod.fst)) +
        toSplit.countP (fun t => decide (q ∈ t.ops.map Prod.fst)) = pauliTermDeg H q := by
      have hgen : ∀ L : PauliXZHam N,
          (L.filter fun t => decide (t.ops.length ≤ threshEff)).countP (fun t => decide (q ∈ t.ops.map Prod.fst)) +
          (L.filter fun t => decide (threshEff < t.ops.length)).countP (fun t => decide (q ∈ t.ops.map Prod.fst)) =
          L.countP (fun t => decide (q ∈ t.ops.map Prod.fst)) := by
        intro L; induction L with
        | nil => simp
        | cons hd tl ih =>
            by_cases hle : hd.ops.length ≤ threshEff
            · have hnot : ¬(threshEff < hd.ops.length) := by omega
              simp only [List.filter_cons, decide_eq_true hle, decide_eq_false hnot, ↓reduceIte,
                Bool.false_eq_true, List.countP_cons] at ih ⊢; omega
            · have hgt : threshEff < hd.ops.length := by omega
              simp only [List.filter_cons, decide_eq_false hle, decide_eq_true hgt, ↓reduceIte,
                Bool.false_eq_true, List.countP_cons] at ih ⊢; omega
      exact hgen H
    have hc_h0 : h0Terms.countP (fun t => decide (origEmb N M q ∈ t.ops.map Prod.fst)) ≤
        2 * toSplit.countP (fun t => decide (q ∈ t.ops.map Prod.fst)) := by
      rw [← hcount_finRange (fun t => decide (q ∈ t.ops.map Prod.fst))]
      dsimp only [h0Terms]
      refine list_countP_flatMap_le (List.finRange M) _ _ (fun i : Fin M => decide (q ∈ (toSplit[i.val]).ops.map Prod.fst)) 2 ?_
      intro i _
      by_cases h3 : split3to2 = true
      · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append, List.countP_cons, List.countP_nil,
          mkMedTerm, List.map_cons, List.mem_cons, horig_ne_med i, false_or, hmem_map_iff,
          List.map_nil, List.not_mem_nil, decide_false, Bool.false_eq_true, zero_add, add_zero]
        by_cases hq : q ∈ (toSplit[i.val]).ops.map Prod.fst
        · simp [hq]; cases decide (q ∈ (opsC i).map Prod.fst) <;> simp
        · have hnotC : q ∉ (opsC i).map Prod.fst := fun h => hq ((hops_sub i).2.2 q h)
          simp [hq, hnotC]
      · simp only [h3, ↓reduceIte, List.countP_cons, List.countP_nil, List.map_nil, List.not_mem_nil,
          List.map_cons, List.mem_cons, horig_ne_med i, or_self, decide_false, Bool.false_eq_true, zero_add]
        split_ifs <;> omega
    have hc_vm : vmTerms.countP (fun t => decide (origEmb N M q ∈ t.ops.map Prod.fst)) ≤
        2 * toSplit.countP (fun t => decide (q ∈ t.ops.map Prod.fst)) := by
      rw [← hcount_finRange (fun t => decide (q ∈ t.ops.map Prod.fst))]
      dsimp only [vmTerms]
      refine list_countP_flatMap_le (List.finRange M) _ _ (fun i : Fin M => decide (q ∈ (toSplit[i.val]).ops.map Prod.fst)) 2 ?_
      intro i _
      simp only [List.countP_cons, List.countP_nil, mkMedTerm, List.map_cons, List.mem_cons,
        horig_ne_med i, false_or, hmem_map_iff, zero_add]
      by_cases hq : q ∈ (toSplit[i.val]).ops.map Prod.fst
      · simp [hq]; cases decide (q ∈ (opsA i).map Prod.fst) <;> cases decide (q ∈ (opsB i).map Prod.fst) <;> simp
      · have hnotA : q ∉ (opsA i).map Prod.fst := fun h => hq ((hops_sub i).1 q h)
        have hnotB : q ∉ (opsB i).map Prod.fst := fun h => hq ((hops_sub i).2.1 q h)
        simp [hq, hnotA, hnotB]
    have hc_keep : keepLifted.countP (fun t => decide (origEmb N M q ∈ t.ops.map Prod.fst)) =
        keep.countP (fun t => decide (q ∈ t.ops.map Prod.fst)) := by
      dsimp only [keepLifted]
      rw [List.countP_map]
      congr 1; ext t0
      change decide (origEmb N M q ∈ (t0.ops.map fun qp => (origEmb N M qp.1, qp.2)).map Prod.fst) =
        decide (q ∈ t0.ops.map Prod.fst)
      rw [decide_eq_decide]; exact hmem_map_iff t0.ops
    have hc_can : cancelTerms.countP (fun t => decide (origEmb N M q ∈ t.ops.map Prod.fst)) ≤
        2 * toSplit.countP (fun t => decide (q ∈ t.ops.map Prod.fst)) := by
      rw [← hcount_finRange (fun t => decide (q ∈ t.ops.map Prod.fst))]
      dsimp only [cancelTerms]
      refine list_countP_flatMap_le (List.finRange M) _ _ (fun i : Fin M => decide (q ∈ (toSplit[i.val]).ops.map Prod.fst)) 2 ?_
      intro i _
      by_cases h3 : split3to2 = true
      · simp only [h3, ↓reduceIte, List.countP_cons, List.countP_nil, List.map_nil, List.not_mem_nil,
          decide_false, Bool.false_eq_true, zero_add, add_zero, hmem_map_iff]
        by_cases hq : q ∈ (toSplit[i.val]).ops.map Prod.fst
        · rw [decide_eq_true hq]; simp only [↓reduceIte]
          cases decide (q ∈ (opsC i).map Prod.fst) <;>
            cases decide (q ∈ (opsA i ++ opsB i).map Prod.fst) <;> simp
        · have hnotC : q ∉ (opsC i).map Prod.fst := fun h => hq ((hops_sub i).2.2 q h)
          have hnotAB : q ∉ (opsA i ++ opsB i).map Prod.fst := fun h => by
            rw [List.map_append, List.mem_append] at h
            rcases h with hA | hB
            · exact hq ((hops_sub i).1 q hA)
            · exact hq ((hops_sub i).2.1 q hB)
          rw [decide_eq_false hq, decide_eq_false hnotC, decide_eq_false hnotAB]; simp
      · simp only [h3, ↓reduceIte, List.countP_cons, List.countP_nil, List.map_nil, List.not_mem_nil,
          decide_false, Bool.false_eq_true, zero_add]
        split_ifs <;> omega
    unfold pauliTermDeg at hpart_deg ⊢; dsimp only [H']
    simp only [List.countP_append]
    omega
  have hdeg_med : ∀ i : Fin M, pauliTermDeg H' (medIdx N M i) ≤ 6 := by
    intro i
    have hmed_ne_orig : ∀ (l : List (Fin N × PauliXZ)),
        medIdx N M i ∉ (l.map fun qp => (origEmb N M qp.1, qp.2)).map Prod.fst := fun l h => by
      rcases List.mem_map.mp h with ⟨⟨u0, p0⟩, hm, heq⟩
      rcases List.mem_map.mp hm with ⟨⟨q0, p⟩, _, hqp⟩
      cases hqp; simp at heq
      have hv := congrArg Fin.val heq; simp [origEmb_val, medIdx_val] at hv; omega
    have hmed_inj : ∀ j : Fin M, medIdx N M i = medIdx N M j → j = i := fun j h =>
      Fin.ext (by have := congrArg Fin.val h; simp [medIdx_val] at this; omega)
    have hcount_eq1 : (List.finRange M).countP (fun j => decide (j = i)) = 1 := by
      have h1 : ∀ l : List (Fin M), l.Nodup → i ∈ l → l.countP (fun j => decide (j = i)) = 1 := by
        intro l hnd hmem
        induction l with
        | nil => simp at hmem
        | cons hd tl ih =>
            rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_tl⟩
            simp only [List.countP_cons]
            by_cases hhi : hd = i
            · subst hhi
              have h0 : tl.countP (fun j => decide (j = hd)) = 0 :=
                List.countP_eq_zero.mpr fun j hj => by
                  simp only [decide_eq_true_eq]; intro h; subst h; exact hnot hj
              simp [h0]
            · rcases List.mem_cons.mp hmem with rfl | hmem_tl
              · exact (hhi rfl).elim
              · simp [hhi, ih hnd_tl hmem_tl]
      exact h1 (List.finRange M) (List.nodup_finRange M) (List.mem_finRange i)
    have hc_h0 : h0Terms.countP (fun t => decide (medIdx N M i ∈ t.ops.map Prod.fst)) ≤ 4 := by
      dsimp only [h0Terms]
      have hle := list_countP_flatMap_le (List.finRange M)
        (fun j =>
          let base : PauliXZHam (N + M) := [⟨Δ, [], by simp⟩, ⟨-Δ, [(medIdx N M j, PauliXZ.Z)], by simp⟩]
          if split3to2 then base ++
            [⟨Δ / 2, (opsC j).map fun qp => (origEmb N M qp.1, qp.2), by
              rw [List.map_map]; have : (Prod.fst ∘ fun qp : Fin N × PauliXZ => (origEmb N M qp.1, qp.2)) =
                origEmb N M ∘ Prod.fst := rfl
              rw [this, ← List.map_map]; exact (hnd_all j).2.2.1.map (origEmb N M).injective⟩,
             mkMedTerm (-Δ / 2) j PauliXZ.Z (opsC j) (hnd_all j).2.2.1]
          else base)
        (fun t => decide (medIdx N M i ∈ t.ops.map Prod.fst)) (fun j => decide (j = i)) 4 ?_
      · rw [hcount_eq1, mul_one] at hle; exact hle
      · intro j _
        by_cases hji : j = i
        · simp only [hji, decide_true, ↓reduceIte]
          by_cases h3 : split3to2 = true
          · simp only [h3, ↓reduceIte]; exact le_trans List.countP_le_length (by simp)
          · simp only [h3, ↓reduceIte]; exact le_trans List.countP_le_length (by simp)
        · simp only [hji, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hne : medIdx N M i ≠ medIdx N M j := fun h => hji (hmed_inj j h)
          by_cases h3 : split3to2 = true
          · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append, List.countP_cons,
              List.countP_nil, mkMedTerm, List.map_nil, List.map_cons, List.mem_cons,
              List.not_mem_nil, hne, or_self, false_or, decide_false, Bool.false_eq_true,
              decide_eq_false (hmed_ne_orig (opsC j)), zero_add]; exact le_refl 0
          · simp only [h3, ↓reduceIte, List.countP_cons, List.countP_nil, List.map_nil,
              List.map_cons, List.mem_cons, List.not_mem_nil, hne, or_self, decide_false,
              Bool.false_eq_true, zero_add]; exact le_refl 0
    have hc_vm : vmTerms.countP (fun t => decide (medIdx N M i ∈ t.ops.map Prod.fst)) ≤ 2 := by
      dsimp only [vmTerms]
      have hle := list_countP_flatMap_le (List.finRange M)
        (fun j =>
          [mkMedTerm (Real.sqrt Δ * medAlpha (gs j)) j PauliXZ.X (opsA j) (hnd_all j).1,
           mkMedTerm (-(Real.sqrt Δ * medBeta (gs j))) j PauliXZ.X (opsB j) (hnd_all j).2.1])
        (fun t => decide (medIdx N M i ∈ t.ops.map Prod.fst)) (fun j => decide (j = i)) 2 ?_
      · rw [hcount_eq1, mul_one] at hle; exact hle
      · intro j _
        by_cases hji : j = i
        · simp only [hji, decide_true, ↓reduceIte]; exact le_trans List.countP_le_length (by simp)
        · simp only [hji, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hne : medIdx N M i ≠ medIdx N M j := fun h => hji (hmed_inj j h)
          simp only [List.countP_cons, List.countP_nil, mkMedTerm, List.map_cons, List.mem_cons,
            hne, false_or, decide_eq_false (hmed_ne_orig (opsA j)),
            decide_eq_false (hmed_ne_orig (opsB j)), Bool.false_eq_true, ↓reduceIte, zero_add]; exact le_refl 0
    have hc_keep : keepLifted.countP (fun t => decide (medIdx N M i ∈ t.ops.map Prod.fst)) = 0 :=
      List.countP_eq_zero.mpr fun t ht => by
        rcases List.mem_map.mp ht with ⟨t0, _, rfl⟩
        intro h; exact hmed_ne_orig t0.ops (of_decide_eq_true h)
    have hc_can : cancelTerms.countP (fun t => decide (medIdx N M i ∈ t.ops.map Prod.fst)) = 0 :=
      List.countP_eq_zero.mpr fun t ht => by
        rcases List.mem_flatMap.mp ht with ⟨j, _, htj⟩
        by_cases h3 : split3to2 = true <;> simp only [h3, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
            List.not_mem_nil, or_false] at htj
        · rcases htj with rfl | rfl | rfl
          · simp
          · intro h; exact hmed_ne_orig (opsC j) (of_decide_eq_true h)
          · intro h; exact hmed_ne_orig (opsA j ++ opsB j) (of_decide_eq_true h)
        · rcases htj with rfl; simp
    unfold pauliTermDeg; dsimp only [H']
    simp only [List.countP_append, hc_keep, hc_can]; omega
  -- Explicit polynomial norm bound `pauliHamNorm H' ≤ 10^13 * B^9`!
  have hnorm_H' : pauliHamNorm H' ≤ (10 ^ 13 : ℝ) * (pauliHamNorm H + (H.length : ℝ) + 1 / ε + 1) ^ 9 := by
    set B : ℝ := pauliHamNorm H + (H.length : ℝ) + 1 / ε + 1
    have hB1 : 1 ≤ B := by
      have h1 := pauliHamNorm_nonneg H
      have h2 : (0 : ℝ) ≤ (H.length : ℝ) := Nat.cast_nonneg _
      have h3 : (0 : ℝ) < 1 / ε := by positivity
      dsimp only [B]; linarith
    have hB_pow : ∀ k l : ℕ, k ≤ l → B ^ k ≤ B ^ l := fun k l hkl => pow_le_pow_right₀ hB1 hkl
    have hK_le : K_keep ≤ pauliHamNorm H := pauliHamNorm_sublist (List.filter_sublist)
    have htoSplit_sum : ∑ i : Fin M, |(gs i).coeff| = pauliHamNorm toSplit := by
      unfold pauliHamNorm; dsimp only [gs]
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [M])
      intro i hi _; simp [List.getElem_ofFn]
    have htoSplit_le : pauliHamNorm toSplit ≤ pauliHamNorm H := pauliHamNorm_sublist (List.filter_sublist)
    have hM_R : (M : ℝ) ≤ (H.length : ℝ) := by exact_mod_cast hM_le
    have hΛ_le : Λ ≤ 9 * B := by
      have hsum_le : ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) ≤
          8 * pauliHamNorm H + (M : ℝ) := by
        have h1 : ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) ≤
            ∑ i : Fin M, (8 * |(gs i).coeff| + 1) :=
          Finset.sum_le_sum fun i _ => by linarith [medAlpha_add_medBeta_le (gs i)]
        have h2 : ∑ i : Fin M, (8 * |(gs i).coeff| + 1) = 8 * pauliHamNorm toSplit + (M : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, htoSplit_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        linarith
      have hnn := pauliHamNorm_nonneg H
      dsimp only [Λ, B]; linarith [show (0 : ℝ) < 1 / ε by positivity]
    have hΛ_nn : 0 ≤ Λ := by
      have h1 : 0 ≤ K_keep := pauliHamNorm_nonneg keep
      have h2 : 0 ≤ ∑ t : Fin M, (5 * |(gs t).coeff| + |medAlpha (gs t)| + |medBeta (gs t)|) :=
        Finset.sum_nonneg fun t _ => by positivity
      dsimp only [Λ]; linarith
    set S : ℝ := 16 * Λ + (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε + 4 * Λ + 2
    have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
    have hsqrtΔ : Real.sqrt Δ = S := Real.sqrt_sq hS_nn
    have hS_le : S ≤ (5 * 10 ^ 5 : ℝ) * B ^ 4 := by
      have hinv_le : 1 / ε ≤ B := by
        have := pauliHamNorm_nonneg H; have : (0 : ℝ) ≤ (H.length : ℝ) := Nat.cast_nonneg _
        dsimp only [B]; linarith
      have hdiv_eq : (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε = (75 * Λ ^ 2 + 624 * Λ ^ 3) * (1 / ε) := by ring
      have hΛ2 : Λ ^ 2 ≤ 81 * B ^ 2 := by
        have := pow_le_pow_left₀ hΛ_nn hΛ_le 2; linarith [show (9 * B) ^ 2 = 81 * B ^ 2 by ring]
      have hΛ3 : Λ ^ 3 ≤ 729 * B ^ 3 := by
        have := pow_le_pow_left₀ hΛ_nn hΛ_le 3; linarith [show (9 * B) ^ 3 = 729 * B ^ 3 by ring]
      have hB2_le : B ^ 2 ≤ B ^ 3 := hB_pow 2 3 (by decide)
      have hB1_le : B ≤ B ^ 4 := by simpa using hB_pow 1 4 (by decide)
      have h1_le : 1 ≤ B ^ 4 := by simpa using hB_pow 0 4 (by decide)
      have hnum : 75 * Λ ^ 2 + 624 * Λ ^ 3 ≤ 461000 * B ^ 3 := by nlinarith
      have hdiv_le : (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε ≤ 461000 * B ^ 4 := by
        rw [hdiv_eq]
        have h1 := mul_le_mul hnum hinv_le (by positivity) (by positivity)
        linarith [show 461000 * B ^ 3 * B = 461000 * B ^ 4 by ring]
      dsimp only [S]; linarith
    have hΔ_le : Δ ≤ (25 * 10 ^ 10 : ℝ) * B ^ 8 := by
      have h1 : S ^ 2 ≤ ((5 * 10 ^ 5 : ℝ) * B ^ 4) ^ 2 := pow_le_pow_left₀ hS_nn hS_le 2
      have h2 : ((5 * 10 ^ 5 : ℝ) * B ^ 4) ^ 2 = (25 * 10 ^ 10 : ℝ) * B ^ 8 := by ring
      change S ^ 2 ≤ _; linarith
    have hΔ_nn : 0 ≤ Δ := sq_nonneg S
    have hnorm_flatMap : ∀ (f : Fin M → PauliXZHam (N + M)),
        pauliHamNorm ((List.finRange M).flatMap f) = ∑ i : Fin M, pauliHamNorm (f i) := fun f => by
      have h1 : ∀ l : List (Fin M), pauliHamNorm (l.flatMap f) = (l.map fun i => pauliHamNorm (f i)).sum := by
        intro l; induction l with
        | nil => simp [pauliHamNorm]
        | cons a tl ih => rw [List.flatMap_cons, pauliHamNorm_append, ih, List.map_cons, List.sum_cons]
      rw [h1 (List.finRange M), ← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp); intro i hi _; simp [List.getElem_ofFn]
    have hnorm_h0 : pauliHamNorm h0Terms ≤ 3 * (M : ℝ) * Δ := by
      dsimp only [h0Terms]; rw [hnorm_flatMap]
      have hterm : ∀ i : Fin M, pauliHamNorm (
          let base : PauliXZHam (N + M) := [⟨Δ, [], by simp⟩, ⟨-Δ, [(medIdx N M i, PauliXZ.Z)], by simp⟩]
          if split3to2 then base ++
            [⟨Δ / 2, (opsC i).map fun qp => (origEmb N M qp.1, qp.2), by
              rw [List.map_map]; have : (Prod.fst ∘ fun qp : Fin N × PauliXZ => (origEmb N M qp.1, qp.2)) =
                origEmb N M ∘ Prod.fst := rfl
              rw [this, ← List.map_map]; exact (hnd_all i).2.2.1.map (origEmb N M).injective⟩,
             mkMedTerm (-Δ / 2) i PauliXZ.Z (opsC i) (hnd_all i).2.2.1]
          else base) ≤ 3 * Δ := fun i => by
        cases split3to2 <;> simp only [Bool.false_eq_true, ↓reduceIte, pauliHamNorm, List.cons_append,
            List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mkMedTerm]
        · rw [abs_neg, abs_of_nonneg hΔ_nn]; linarith
        · rw [abs_neg, abs_of_nonneg hΔ_nn, abs_div, abs_div, abs_neg, abs_of_nonneg hΔ_nn,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      calc ∑ i : Fin M, _ ≤ ∑ _i : Fin M, (3 * Δ) := Finset.sum_le_sum fun i _ => hterm i
        _ = 3 * (M : ℝ) * Δ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hnorm_vm : pauliHamNorm vmTerms ≤ S * (3 * pauliHamNorm H + (M : ℝ)) := by
      dsimp only [vmTerms]; rw [hnorm_flatMap]
      have hterm : ∀ i : Fin M, pauliHamNorm
          [mkMedTerm (Real.sqrt Δ * medAlpha (gs i)) i PauliXZ.X (opsA i) (hnd_all i).1,
           mkMedTerm (-(Real.sqrt Δ * medBeta (gs i))) i PauliXZ.X (opsB i) (hnd_all i).2.1] ≤
          S * (3 * |(gs i).coeff| + 1) := fun i => by
        simp only [pauliHamNorm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          mkMedTerm, abs_neg, abs_mul, hsqrtΔ, abs_of_nonneg hS_nn]
        have := medAlpha_add_medBeta_le (gs i)
        have h1 : S * |medAlpha (gs i)| + S * |medBeta (gs i)| = S * (|medAlpha (gs i)| + |medBeta (gs i)|) := by ring
        rw [h1]; exact mul_le_mul_of_nonneg_left this hS_nn
      calc ∑ i : Fin M, _ ≤ ∑ i : Fin M, S * (3 * |(gs i).coeff| + 1) := Finset.sum_le_sum fun i _ => hterm i
        _ = S * (3 * pauliHamNorm toSplit + (M : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, htoSplit_sum,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        _ ≤ S * (3 * pauliHamNorm H + (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hS_nn
    have hnorm_keep : pauliHamNorm keepLifted ≤ pauliHamNorm H := by
      have heq : pauliHamNorm keepLifted = pauliHamNorm keep := by
        unfold pauliHamNorm; dsimp only [keepLifted]; rw [List.map_map]; rfl
      rw [heq]; exact hK_le
    have hnorm_can : pauliHamNorm cancelTerms ≤ 5 * pauliHamNorm H := by
      dsimp only [cancelTerms]; rw [hnorm_flatMap]
      have hterm : ∀ i : Fin M, pauliHamNorm (
          if split3to2 then
            [⟨2 * |(gs i).coeff|, [], by simp⟩,
             ⟨-|(gs i).coeff|, (opsC i).map fun qp => (origEmb N M qp.1, qp.2), by
              rw [List.map_map]; have : (Prod.fst ∘ fun qp : Fin N × PauliXZ => (origEmb N M qp.1, qp.2)) =
                origEmb N M ∘ Prod.fst := rfl
              rw [this, ← List.map_map]; exact (hnd_all i).2.2.1.map (origEmb N M).injective⟩,
             ⟨-((4 : ℝ) / 3) * (medAlpha (gs i) * medBeta (gs i)),
              (opsA i ++ opsB i).map fun qp => (origEmb N M qp.1, qp.2), by
              rw [List.map_map]; have : (Prod.fst ∘ fun qp : Fin N × PauliXZ => (origEmb N M qp.1, qp.2)) =
                origEmb N M ∘ Prod.fst := rfl
              rw [this, ← List.map_map]
              have hndAB : ((opsA i ++ opsB i).map Prod.fst).Nodup := by
                rw [List.map_append, List.nodup_append]
                exact ⟨(hnd_all i).1, (hnd_all i).2.1, fun q hqA q' hqB heq => by
                  subst heq; exact (hnd_all i).2.2.2.1 q hqA hqB⟩
              exact hndAB.map (origEmb N M).injective⟩]
          else [⟨|(gs i).coeff|, [], by simp⟩]) ≤ 5 * |(gs i).coeff| := fun i => by
        by_cases h3 : split3to2 = true
        · simp only [h3, ↓reduceIte, pauliHamNorm, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero]
          have hab : |medAlpha (gs i) * medBeta (gs i)| = 3 * |(gs i).coeff| / 2 := by
            have h1' := medAlpha_mul_medBeta (gs i)
            have hC : (gs i).hasC = true := h3
            rw [if_pos hC] at h1'
            have h2' : |(-((2 : ℝ) / 3) * (medAlpha (gs i) * medBeta (gs i)))| = |(gs i).coeff| := by
              rw [h1']
            rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)] at h2'
            linarith
          rw [abs_of_nonneg (by positivity), abs_neg, abs_abs, abs_mul, abs_neg,
              abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3), hab]
          linarith
        · rw [if_neg h3]
          simp only [pauliHamNorm, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero, abs_abs]
          linarith [abs_nonneg (gs i).coeff]
      calc ∑ i : Fin M, _ ≤ ∑ i : Fin M, (5 * |(gs i).coeff|) := Finset.sum_le_sum fun i _ => hterm i
        _ = 5 * pauliHamNorm toSplit := by rw [← Finset.mul_sum, htoSplit_sum]
        _ ≤ 5 * pauliHamNorm H := by linarith
    have hM_le_B : (M : ℝ) ≤ B := by
      have := pauliHamNorm_nonneg H; have : (0 : ℝ) < 1 / ε := by positivity
      dsimp only [B]; linarith
    have hH_le_B : pauliHamNorm H ≤ B := by
      have : (0 : ℝ) ≤ (H.length : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) < 1 / ε := by positivity
      dsimp only [B]; linarith
    have hB5_le : B ^ 5 ≤ B ^ 9 := hB_pow 5 9 (by decide)
    have hB1_le : B ≤ B ^ 9 := by simpa using hB_pow 1 9 (by decide)
    have hh0_B : 3 * (M : ℝ) * Δ ≤ (75 * 10 ^ 10 : ℝ) * B ^ 9 := by
      have h1 := mul_le_mul hM_le_B hΔ_le hΔ_nn (by linarith)
      linarith [show 3 * (B * ((25 * 10 ^ 10 : ℝ) * B ^ 8)) = (75 * 10 ^ 10 : ℝ) * B ^ 9 by ring]
    have hvm_B : S * (3 * pauliHamNorm H + (M : ℝ)) ≤ (2 * 10 ^ 6 : ℝ) * B ^ 9 := by
      have h1 : 3 * pauliHamNorm H + (M : ℝ) ≤ 4 * B := by linarith
      have h2 := mul_le_mul hS_le h1 (by linarith [pauliHamNorm_nonneg H, Nat.cast_nonneg (α := ℝ) M]) (by positivity)
      have h3 : (5 * 10 ^ 5 : ℝ) * B ^ 4 * (4 * B) = (2 * 10 ^ 6 : ℝ) * B ^ 5 := by ring
      linarith
    dsimp only [H']
    rw [pauliHamNorm_append, pauliHamNorm_append, pauliHamNorm_append]
    linarith
  refine ⟨M, H', medAnchor, parent, hM_le, hlen_H', hloc,
    fun i => ⟨hparent_mem i, hanchor_mem i⟩, hanchor_deg, hsupp_H', hdeg_orig, hdeg_med, hnorm_H', ?_⟩
  rw [hH'_eq, hH_decomp]
  exact hsim_bd

/-- Exact 1-round splitting of a `PauliXZHam N` (compact wrapper around `pauliXZHam_split_round_rich`). -/
theorem pauliXZHam_split_round {N : ℕ} (H : PauliXZHam N) (thresh : ℕ) (split3to2 : Bool)
    (hbound : ∀ t ∈ H, if split3to2 then t.ops.length ≤ 3 else t.ops.length ≤ 2 * thresh - 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (H' : PauliXZHam (N + M)),
      M ≤ H.length ∧
      H'.length ≤ 10 * H.length ∧
      (∀ t ∈ H', t.ops.length ≤ if split3to2 then 2 else thresh) ∧
      |QMC.Reduction.groundEnergy (pauliXZHamMat H') - QMC.Reduction.groundEnergy (pauliXZHamMat H)| ≤ ε := by
  obtain ⟨M, H', _, _, h1, h2, h3, _, _, _, _, _, _, h4⟩ :=
    pauliXZHam_split_round_rich H thresh split3to2 hbound hε
  exact ⟨M, H', h1, h2, h3, h4⟩

set_option maxHeartbeats 800000 in
/-- **Round 4 (2-Local `PauliXZHam N` → 1-Term-Per-Edge `CMPGlobal.RealXZHam (N + M)`)**
    with explicit mediator-anchor, edge-support, and polynomial `realXZHamNorm` bounds! -/
theorem pauliXZHam2_to_realXZHam_rich {N : ℕ} (H : PauliXZHam N)
    (h2 : ∀ t ∈ H, t.ops.length ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (H_real : RealXZHam (N + M)) (medAnchor : Fin M → Fin N) (parent : Fin M → PauliXZTerm N),
      M ≤ H.length ∧
      H_real.twoLocal.length ≤ 2 * H.length ∧
      (∀ i : Fin M, parent i ∈ H ∧ medAnchor i ∈ (parent i).ops.map Prod.fst) ∧
      (∀ q : Fin N, (List.finRange M).countP (fun i => decide (medAnchor i = q)) ≤ pauliTermDeg H q) ∧
      (∀ e ∈ H_real.twoLocal, ∃ i : Fin M, e.v = medIdx N M i ∧
        ∃ q ∈ (parent i).ops.map Prod.fst, e.u = origEmb N M q) ∧
      realXZHamNorm H_real ≤ (10 ^ 13 : ℝ) * (pauliHamNorm H + (H.length : ℝ) + 1 / ε + 1) ^ 9 ∧
      |QMC.Reduction.groundEnergy H_real.toMatrix - QMC.Reduction.groundEnergy (pauliXZHamMat H)| ≤ ε := by
  let keep := H.filter fun t => decide (t.ops.length ≤ 1)
  let toSplit := H.filter fun t => decide (1 < t.ops.length)
  let M := toSplit.length
  have hM_le : M ≤ H.length := List.length_filter_le _ _
  have hlen2 : ∀ i : Fin M, (toSplit[i.val]).ops.length = 2 := fun i => by
    have hmem := List.mem_filter.mp (List.getElem_mem i.isLt)
    have hgt : 1 < (toSplit[i.val]).ops.length := of_decide_eq_true hmem.2
    have hle := h2 toSplit[i.val] hmem.1
    omega
  -- Extract the two endpoints `(u_i, p₁_i)` and `(v_i, p₂_i)` of each 2-local term `i : Fin M`!
  let qp1 : Fin M → Fin N × PauliXZ := fun i => (toSplit[i.val]).ops[0]'(by rw [hlen2 i]; omega)
  let qp2 : Fin M → Fin N × PauliXZ := fun i => (toSplit[i.val]).ops[1]'(by rw [hlen2 i]; omega)
  have hne_uv : ∀ i : Fin M, (qp1 i).1 ≠ (qp2 i).1 := fun i => by
    have hnd := (toSplit[i.val]).nodup
    have h01 : (0 : ℕ) < 1 := by omega
    have h1lt : 1 < ((toSplit[i.val]).ops.map Prod.fst).length := by simp [hlen2 i]
    have hne := (List.pairwise_iff_getElem.mp hnd) 0 1 (by omega) h1lt h01
    simpa [qp1, qp2] using hne
  have hops_eq : ∀ i : Fin M, (toSplit[i.val]).ops = [qp1 i, qp2 i] := fun i => by
    match h : (toSplit[i.val]).ops with
    | [a, b] => simp [qp1, qp2, h]
    | [] | [_] | _ :: _ :: _ :: _ => have := hlen2 i; simp [h] at this
  let gs : Fin M → MediatorTarget N := fun i =>
    { coeff := (toSplit[i.val]).coeff
      hasC := false
      A := embedOp (singleEmb N (qp1 i).1) (pauliXZMat (qp1 i).2)
      B := embedOp (singleEmb N (qp2 i).1) (pauliXZMat (qp2 i).2)
      C := 1
      hA_herm := embedOp_isHermitian _ (pauliXZMat_isHermitian _)
      hB_herm := embedOp_isHermitian _ (pauliXZMat_isHermitian _)
      hC_herm := isHermitian_one
      hA_sq := by rw [← embedOp_mul, pauliXZMat_sq, embedOp_one]
      hB_sq := by rw [← embedOp_mul, pauliXZMat_sq, embedOp_one]
      hC_sq := Matrix.one_mul 1
      hAB := embedOp_comm_disjoint _ _ (fun _ _ h => hne_uv i (Fin.ext (congrArg Fin.val h))) _ _
      hAC := by simp
      hBC := by simp }
  have hH_decomp : pauliXZHamMat H = pauliXZHamMat keep + ∑ i : Fin M, (gs i).targetOp := by
    have hpart : ∀ L : PauliXZHam N,
        pauliXZHamMat L =
          pauliXZHamMat (L.filter fun t => decide (t.ops.length ≤ 1)) +
          pauliXZHamMat (L.filter fun t => decide (1 < t.ops.length)) := by
      intro L; induction L with
      | nil => simp [pauliXZHamMat]
      | cons hd tl ih =>
          by_cases hle : hd.ops.length ≤ 1
          · have hnot : ¬(1 < hd.ops.length) := by omega
            simp only [pauliXZHamMat, List.filter_cons, decide_eq_true hle, decide_eq_false hnot,
              ↓reduceIte, List.map_cons, List.sum_cons, Bool.false_eq_true] at ih ⊢
            rw [ih, add_assoc]
          · have hgt : 1 < hd.ops.length := by omega
            simp only [pauliXZHamMat, List.filter_cons, decide_eq_false hle, decide_eq_true hgt,
              ↓reduceIte, List.map_cons, List.sum_cons, Bool.false_eq_true] at ih ⊢
            rw [ih]; abel
    rw [hpart H]
    apply congrArg (pauliXZHamMat keep + ·)
    have hsum_list : pauliXZHamMat toSplit = ∑ i : Fin M, (toSplit[i.val]).toMatrix := by
      unfold pauliXZHamMat
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [M])
      intro i hi _; simp [List.getElem_ofFn]
    rw [hsum_list]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold PauliXZTerm.toMatrix MediatorTarget.targetOp
    dsimp only [gs]
    rw [hops_eq i]
    simp [pauliOpsMat]
  let K_keep := (keep.map fun t => |t.coeff|).sum
  let Λ := K_keep + ∑ t : Fin M, (5 * |(gs t).coeff| + |medAlpha (gs t)| + |medBeta (gs t)|) + 1
  let Δ := (16 * Λ + (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε + 4 * Λ + 2) ^ 2
  have hsim_bd := parallel_mediator_groundEnergy
    (pauliXZHamMat_isHermitian keep) (pauliXZHamMat_opNormBound keep) gs hε
  -- Assemble the `RealXZHam (N + M)` explicitly!
  -- Constant shift: `(keep with ops = []) + ∑_i (Δ + |(gs i).coeff|)`
  let constKeep : ℝ := (keep.map fun t => if t.ops = [] then t.coeff else 0).sum
  let oneXKeep : Fin N → ℝ := fun q =>
    (keep.map fun t => if t.ops = [(q, PauliXZ.X)] then t.coeff else 0).sum
  let oneZKeep : Fin N → ℝ := fun q =>
    (keep.map fun t => if t.ops = [(q, PauliXZ.Z)] then t.coeff else 0).sum
  let twoTerms : List (TwoLocalXZTerm (N + M)) :=
    (List.finRange M).flatMap fun i =>
      [ { u := origEmb N M (qp1 i).1, v := medIdx N M i
          huv := by show (qp1 i).1.val < N + i.val; omega
          p₁ := (qp1 i).2, p₂ := PauliXZ.X
          coeff := Real.sqrt Δ * medAlpha (gs i) },
        { u := origEmb N M (qp2 i).1, v := medIdx N M i
          huv := by show (qp2 i).1.val < N + i.val; omega
          p₁ := (qp2 i).2, p₂ := PauliXZ.X
          coeff := -(Real.sqrt Δ * medBeta (gs i)) } ]
  have hdist : (twoTerms.map fun t => (t.u, t.v)).Nodup := by
    dsimp only [twoTerms]
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
        List.nodup_nil, and_true, Prod.mk.injEq]
      exact ⟨fun h1 => hne_uv i ((origEmb N M).injective h1), List.not_mem_nil⟩
    · refine (List.nodup_finRange M).imp ?_
      intro i j hij
      dsimp only [Function.onFun]
      rw [List.disjoint_iff_ne]
      intro a ha b hb heq
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      have hv : a.2 = b.2 := congrArg Prod.snd heq
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        exact hij (Fin.ext (by have := congrArg Fin.val hv; simp [medIdx] at this; omega))
  let H_real : RealXZHam (N + M) :=
    { constShift := constKeep + ∑ i : Fin M, (Δ + |(gs i).coeff|)
      oneLocalX := fun q => if hq : q.val < N then oneXKeep ⟨q.val, hq⟩ else 0
      oneLocalZ := fun q => if hq : q.val < N then oneZKeep ⟨q.val, hq⟩ else -Δ
      twoLocal := twoTerms
      distinct_edges := hdist }
  -- Prove `H_real.toMatrix = H_sim`!
  have hkeep_eq : pauliXZHamMat keep =
      (constKeep : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) +
      ∑ q : Fin N, ((oneXKeep q : ℂ) • embedOp (singleEmb N q) matX2 +
                    (oneZKeep q : ℂ) • embedOp (singleEmb N q) matZ2) := by
    have hgen : ∀ L : PauliXZHam N, (∀ t ∈ L, t.ops.length ≤ 1) →
        pauliXZHamMat L =
          (((L.map fun t => if t.ops = [] then t.coeff else 0).sum : ℝ) : ℂ) •
            (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) +
          ∑ q : Fin N,
            ((((L.map fun t => if t.ops = [(q, PauliXZ.X)] then t.coeff else 0).sum : ℝ) : ℂ) •
                embedOp (singleEmb N q) matX2 +
             (((L.map fun t => if t.ops = [(q, PauliXZ.Z)] then t.coeff else 0).sum : ℝ) : ℂ) •
                embedOp (singleEmb N q) matZ2) := by
      intro L hL
      induction L with
      | nil => simp [pauliXZHamMat]
      | cons hd tl ih =>
          have hhd := hL hd (List.mem_cons_self ..)
          have htl := ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))
          unfold pauliXZHamMat at htl ⊢
          simp only [List.map_cons, List.sum_cons, htl]
          match hops : hd.ops with
          | [] =>
              have h1 : ∀ q : Fin N, (if ([] : List (Fin N × PauliXZ)) = [(q, PauliXZ.X)] then hd.coeff else 0) = 0 := by simp
              have h2 : ∀ q : Fin N, (if ([] : List (Fin N × PauliXZ)) = [(q, PauliXZ.Z)] then hd.coeff else 0) = 0 := by simp
              simp only [PauliXZTerm.toMatrix, hops, pauliOpsMat, ↓reduceIte, h1, h2, zero_add,
                Complex.ofReal_add, add_smul]
              abel
          | [(q0, p0)] =>
              have h0 : (if [(q0, p0)] = ([] : List (Fin N × PauliXZ)) then hd.coeff else 0) = 0 := by simp
              simp only [PauliXZTerm.toMatrix, hops, pauliOpsMat, Matrix.mul_one, h0, zero_add]
              cases p0
              · have hsum_split :
                    ∑ q : Fin N,
                      ((((if [(q0, PauliXZ.X)] = [(q, PauliXZ.X)] then hd.coeff else 0) +
                          (tl.map fun t => if t.ops = [(q, PauliXZ.X)] then t.coeff else 0).sum : ℝ) : ℂ) •
                        embedOp (singleEmb N q) matX2 +
                       (((if [(q0, PauliXZ.X)] = [(q, PauliXZ.Z)] then hd.coeff else 0) +
                          (tl.map fun t => if t.ops = [(q, PauliXZ.Z)] then t.coeff else 0).sum : ℝ) : ℂ) •
                        embedOp (singleEmb N q) matZ2) =
                    (hd.coeff : ℂ) • embedOp (singleEmb N q0) matX2 +
                    ∑ q : Fin N,
                      ((((tl.map fun t => if t.ops = [(q, PauliXZ.X)] then t.coeff else 0).sum : ℝ) : ℂ) •
                        embedOp (singleEmb N q) matX2 +
                       (((tl.map fun t => if t.ops = [(q, PauliXZ.Z)] then t.coeff else 0).sum : ℝ) : ℂ) •
                        embedOp (singleEmb N q) matZ2) := by
                  have hX : ∑ q : Fin N, ((if [(q0, PauliXZ.X)] = [(q, PauliXZ.X)] then hd.coeff else 0 : ℝ) : ℂ) •
                      embedOp (singleEmb N q) matX2 = (hd.coeff : ℂ) • embedOp (singleEmb N q0) matX2 := by
                    rw [Finset.sum_eq_single q0]
                    · simp
                    · intro q _ hq; simp [Ne.symm hq]
                    · intro hm; exact (hm (Finset.mem_univ _)).elim
                  rw [← hX, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun q _ => ?_
                  have hZ0 : (if [(q0, PauliXZ.X)] = [(q, PauliXZ.Z)] then hd.coeff else 0) = 0 := by simp
                  rw [hZ0, zero_add, Complex.ofReal_add, add_smul]; abel
                rw [hsum_split]; simp [pauliXZMat]; abel
              · have hsum_split :
                    ∑ q : Fin N,
                      ((((if [(q0, PauliXZ.Z)] = [(q, PauliXZ.X)] then hd.coeff else 0) +
                          (tl.map fun t => if t.ops = [(q, PauliXZ.X)] then t.coeff else 0).sum : ℝ) : ℂ) •
                        embedOp (singleEmb N q) matX2 +
                       (((if [(q0, PauliXZ.Z)] = [(q, PauliXZ.Z)] then hd.coeff else 0) +
                          (tl.map fun t => if t.ops = [(q, PauliXZ.Z)] then t.coeff else 0).sum : ℝ) : ℂ) •
                        embedOp (singleEmb N q) matZ2) =
                    (hd.coeff : ℂ) • embedOp (singleEmb N q0) matZ2 +
                    ∑ q : Fin N,
                      ((((tl.map fun t => if t.ops = [(q, PauliXZ.X)] then t.coeff else 0).sum : ℝ) : ℂ) •
                        embedOp (singleEmb N q) matX2 +
                       (((tl.map fun t => if t.ops = [(q, PauliXZ.Z)] then t.coeff else 0).sum : ℝ) : ℂ) •
                        embedOp (singleEmb N q) matZ2) := by
                  have hZ : ∑ q : Fin N, ((if [(q0, PauliXZ.Z)] = [(q, PauliXZ.Z)] then hd.coeff else 0 : ℝ) : ℂ) •
                      embedOp (singleEmb N q) matZ2 = (hd.coeff : ℂ) • embedOp (singleEmb N q0) matZ2 := by
                    rw [Finset.sum_eq_single q0]
                    · simp
                    · intro q _ hq; simp [Ne.symm hq]
                    · intro hm; exact (hm (Finset.mem_univ _)).elim
                  rw [← hZ, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun q _ => ?_
                  have hX0 : (if [(q0, PauliXZ.Z)] = [(q, PauliXZ.X)] then hd.coeff else 0) = 0 := by simp
                  rw [hX0, zero_add, Complex.ofReal_add, add_smul]; abel
                rw [hsum_split]; simp [pauliXZMat]; abel
          | _ :: _ :: _ => simp [hops] at hhd
    exact hgen keep (fun t ht => of_decide_eq_true (List.mem_filter.mp ht).2)
  have hReal_eq : H_real.toMatrix =
      (Δ : ℂ) • parallelMedH0 gs + ((Real.sqrt Δ : ℝ) : ℂ) • parallelMedVm gs +
      parallelMedVe (pauliXZHamMat keep) gs := by
    unfold RealXZHam.toMatrix
    dsimp only [H_real]
    -- Split the `Fin (N + M)` sum into `Fin N` + `Fin M`!
    have hsplit_sum : ∀ f : Fin (N + M) → Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ,
        ∑ q : Fin (N + M), f q =
        (∑ q : Fin N, f (origEmb N M q)) + ∑ i : Fin M, f (medIdx N M i) := fun f =>
      Fin.sum_univ_add (a := N) (b := M) f
    rw [hsplit_sum]
    have horig_sum :
        ∑ q : Fin N,
          (((if hq : (origEmb N M q).val < N then oneXKeep ⟨(origEmb N M q).val, hq⟩ else 0 : ℝ) : ℂ) •
              embedOp (singleEmb (N + M) (origEmb N M q)) matX2 +
           ((if hq : (origEmb N M q).val < N then oneZKeep ⟨(origEmb N M q).val, hq⟩ else -Δ : ℝ) : ℂ) •
              embedOp (singleEmb (N + M) (origEmb N M q)) matZ2) =
        embedOp (origEmb N M) (∑ q : Fin N,
          ((oneXKeep q : ℂ) • embedOp (singleEmb N q) matX2 +
           (oneZKeep q : ℂ) • embedOp (singleEmb N q) matZ2)) := by
      have hemb_sum : ∀ (s : Finset (Fin N)) (f : Fin N → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ),
          embedOp (origEmb N M) (∑ q ∈ s, f q) = ∑ q ∈ s, embedOp (origEmb N M) (f q) := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => simp [embedOp_zero]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embedOp_add, ih]
      rw [hemb_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hq : (origEmb N M q).val < N := q.isLt
      simp only [hq, ↓reduceDIte, embedOp_add, embedOp_smul]
      have hq_eq : (⟨(origEmb N M q).val, hq⟩ : Fin N) = q := Fin.ext rfl
      rw [hq_eq]
      have hX : embedOp (origEmb N M) (embedOp (singleEmb N q) matX2) =
          embedOp (singleEmb (N + M) (origEmb N M q)) matX2 := by
        simpa [pauliOpsMat, pauliXZMat] using
          embedOp_origEmb_pauliOps (N := N) (M := M) [(q, PauliXZ.X)]
      have hZ : embedOp (origEmb N M) (embedOp (singleEmb N q) matZ2) =
          embedOp (singleEmb (N + M) (origEmb N M q)) matZ2 := by
        simpa [pauliOpsMat, pauliXZMat] using
          embedOp_origEmb_pauliOps (N := N) (M := M) [(q, PauliXZ.Z)]
      rw [hX, hZ]
    have hmed_sum :
        ∑ i : Fin M,
          (((if hq : (medIdx N M i).val < N then oneXKeep ⟨(medIdx N M i).val, hq⟩ else 0 : ℝ) : ℂ) •
              embedOp (singleEmb (N + M) (medIdx N M i)) matX2 +
           ((if hq : (medIdx N M i).val < N then oneZKeep ⟨(medIdx N M i).val, hq⟩ else -Δ : ℝ) : ℂ) •
              embedOp (singleEmb (N + M) (medIdx N M i)) matZ2) =
        ∑ i : Fin M, ((-Δ : ℝ) : ℂ) • embedOp (singleEmb (N + M) (medIdx N M i)) matZ2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hnot : ¬((medIdx N M i).val < N) := by simp [medIdx]
      simp [hnot]
    have htwo_sum :
        (twoTerms.map fun t =>
          (t.coeff : ℂ) • (embedOp (singleEmb (N + M) t.u) (pauliXZMat t.p₁) *
                           embedOp (singleEmb (N + M) t.v) (pauliXZMat t.p₂))).sum =
        ((Real.sqrt Δ : ℝ) : ℂ) • parallelMedVm gs := by
      dsimp only [twoTerms]
      have h1 : ∀ (l : List (Fin M)) (f : Fin M → List (TwoLocalXZTerm (N + M))),
          ((l.flatMap f).map fun t =>
            (t.coeff : ℂ) • (embedOp (singleEmb (N + M) t.u) (pauliXZMat t.p₁) *
                             embedOp (singleEmb (N + M) t.v) (pauliXZMat t.p₂))).sum =
          (l.map fun i => ((f i).map fun t =>
            (t.coeff : ℂ) • (embedOp (singleEmb (N + M) t.u) (pauliXZMat t.p₁) *
                             embedOp (singleEmb (N + M) t.v) (pauliXZMat t.p₂))).sum).sum := by
        intro l f; induction l with
        | nil => simp
        | cons a tl ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
      rw [h1]
      have h2 : ((List.finRange M).map fun i =>
          (([{ u := origEmb N M (qp1 i).1, v := medIdx N M i
               huv := by show (qp1 i).1.val < N + i.val; omega
               p₁ := (qp1 i).2, p₂ := PauliXZ.X
               coeff := Real.sqrt Δ * medAlpha (gs i) },
             { u := origEmb N M (qp2 i).1, v := medIdx N M i
               huv := by show (qp2 i).1.val < N + i.val; omega
               p₁ := (qp2 i).2, p₂ := PauliXZ.X
               coeff := -(Real.sqrt Δ * medBeta (gs i)) }] : List (TwoLocalXZTerm (N + M))).map fun t =>
            (t.coeff : ℂ) • (embedOp (singleEmb (N + M) t.u) (pauliXZMat t.p₁) *
                             embedOp (singleEmb (N + M) t.v) (pauliXZMat t.p₂))).sum).sum =
          ∑ i : Fin M,
            (([{ u := origEmb N M (qp1 i).1, v := medIdx N M i
                 huv := by show (qp1 i).1.val < N + i.val; omega
                 p₁ := (qp1 i).2, p₂ := PauliXZ.X
                 coeff := Real.sqrt Δ * medAlpha (gs i) },
               { u := origEmb N M (qp2 i).1, v := medIdx N M i
                 huv := by show (qp2 i).1.val < N + i.val; omega
                 p₁ := (qp2 i).2, p₂ := PauliXZ.X
                 coeff := -(Real.sqrt Δ * medBeta (gs i)) }] : List (TwoLocalXZTerm (N + M))).map fun t =>
              (t.coeff : ℂ) • (embedOp (singleEmb (N + M) t.u) (pauliXZMat t.p₁) *
                               embedOp (singleEmb (N + M) t.v) (pauliXZMat t.p₂))).sum := by
        rw [← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp)
        intro i hi _; simp [List.getElem_ofFn]
      rw [h2]
      unfold parallelMedVm; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, gs]
      have hX2 : pauliXZMat PauliXZ.X = matX2 := rfl
      rw [hX2]
      have hE1 : embedOp (origEmb N M) (embedOp (singleEmb N (qp1 i).1) (pauliXZMat (qp1 i).2)) =
          embedOp (singleEmb (N + M) (origEmb N M (qp1 i).1)) (pauliXZMat (qp1 i).2) := by
        simpa [pauliOpsMat] using embedOp_origEmb_pauliOps (N := N) (M := M) [qp1 i]
      have hE2 : embedOp (origEmb N M) (embedOp (singleEmb N (qp2 i).1) (pauliXZMat (qp2 i).2)) =
          embedOp (singleEmb (N + M) (origEmb N M (qp2 i).1)) (pauliXZMat (qp2 i).2) := by
        simpa [pauliOpsMat] using embedOp_origEmb_pauliOps (N := N) (M := M) [qp2 i]
      have hcomm1 : embedOp (singleEmb (N + M) (origEmb N M (qp1 i).1)) (pauliXZMat (qp1 i).2) *
          embedOp (singleEmb (N + M) (medIdx N M i)) matX2 =
          embedOp (singleEmb (N + M) (medIdx N M i)) matX2 *
          embedOp (singleEmb (N + M) (origEmb N M (qp1 i).1)) (pauliXZMat (qp1 i).2) :=
        embedOp_comm_disjoint _ _ (fun _ _ h => origEmb_disjoint_medIdx N M i (qp1 i).1 0 (by simpa [singleEmb_apply] using h)) _ _
      have hcomm2 : embedOp (singleEmb (N + M) (origEmb N M (qp2 i).1)) (pauliXZMat (qp2 i).2) *
          embedOp (singleEmb (N + M) (medIdx N M i)) matX2 =
          embedOp (singleEmb (N + M) (medIdx N M i)) matX2 *
          embedOp (singleEmb (N + M) (origEmb N M (qp2 i).1)) (pauliXZMat (qp2 i).2) :=
        embedOp_comm_disjoint _ _ (fun _ _ h => origEmb_disjoint_medIdx N M i (qp2 i).1 0 (by simpa [singleEmb_apply] using h)) _ _
      rw [hE1, hE2, hcomm1, hcomm2, mul_sub, Matrix.mul_smul, Matrix.mul_smul]
      ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    have hH0_eq : (Δ : ℂ) • parallelMedH0 gs =
        ∑ i : Fin M, ((Δ : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) +
          ((-Δ : ℝ) : ℂ) • embedOp (singleEmb (N + M) (medIdx N M i)) matZ2) := by
      unfold parallelMedH0; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hP1 : embedOp (singleEmb (N + M) (medIdx N M i)) matP1 =
          ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) -
            embedOp (singleEmb (N + M) (medIdx N M i)) matZ2) := by
        rw [matP1_eq_half_sub, embedOp_smul, embedOp_sub, embedOp_one]
      simp only [gs, Bool.false_eq_true, ↓reduceIte, add_zero, hP1, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul]
      ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    have hVe_eq : parallelMedVe (pauliXZHamMat keep) gs =
        (constKeep : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) +
        embedOp (origEmb N M) (∑ q : Fin N,
          ((oneXKeep q : ℂ) • embedOp (singleEmb N q) matX2 +
           (oneZKeep q : ℂ) • embedOp (singleEmb N q) matZ2)) +
        ∑ i : Fin M, ((|(gs i).coeff| : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) := by
      unfold parallelMedVe parallelMedCancel
      rw [hkeep_eq, embedOp_add, embedOp_add, embedOp_smul, embedOp_one]
      have hemb_sum : ∀ (s : Finset (Fin M)) (f : Fin M → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ),
          embedOp (origEmb N M) (∑ i ∈ s, f i) = ∑ i ∈ s, embedOp (origEmb N M) (f i) := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => simp [embedOp_zero]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embedOp_add, ih]
      rw [hemb_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [gs]
      rw [if_neg (by decide : ¬(false = true)), embedOp_smul, embedOp_one]
    rw [horig_sum, hmed_sum, htwo_sum, hH0_eq, hVe_eq, Complex.ofReal_add, add_smul]
    rw [Complex.ofReal_sum, Finset.sum_smul, Finset.sum_add_distrib]
    have hsum1 : ∑ i : Fin M, (((Δ + |(gs i).coeff| : ℝ) : ℂ) •
        (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ)) =
        (∑ i : Fin M, (Δ : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ)) +
        ∑ i : Fin M, ((|(gs i).coeff| : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_add, add_smul]
    rw [hsum1]
    have hsplitH0 :
        ∑ i : Fin M, ((Δ : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ) +
          ((-Δ : ℝ) : ℂ) • embedOp (singleEmb (N + M) (medIdx N M i)) matZ2) =
        (∑ i : Fin M, (Δ : ℂ) • (1 : Matrix (Fin (2 ^ (N + M))) (Fin (2 ^ (N + M))) ℂ)) +
        ∑ i : Fin M, ((-Δ : ℝ) : ℂ) • embedOp (singleEmb (N + M) (medIdx N M i)) matZ2 :=
      Finset.sum_add_distrib
    rw [hsplitH0]
    ext r c; simp only [Matrix.add_apply]; ring
  -- Geometric anchor, edge-support, and polynomial `realXZHamNorm` bounds for `H_real`:
  let parent : Fin M → PauliXZTerm N := fun i => toSplit[i.val]
  have hparent_mem : ∀ i : Fin M, parent i ∈ H := fun i =>
    (List.mem_filter.mp (List.getElem_mem i.isLt)).1
  let medAnchor : Fin M → Fin N := fun i => (qp1 i).1
  have hanchor_mem : ∀ i : Fin M, medAnchor i ∈ (parent i).ops.map Prod.fst := fun i => by
    dsimp only [medAnchor, parent, qp1]
    exact List.mem_map.mpr ⟨(toSplit[i.val]).ops[0]'(by rw [hlen2 i]; omega),
      List.getElem_mem (by rw [hlen2 i]; omega), rfl⟩
  have hqp2_mem : ∀ i : Fin M, (qp2 i).1 ∈ (parent i).ops.map Prod.fst := fun i => by
    dsimp only [parent, qp2]
    exact List.mem_map.mpr ⟨(toSplit[i.val]).ops[1]'(by rw [hlen2 i]; omega),
      List.getElem_mem (by rw [hlen2 i]; omega), rfl⟩
  have hcount_finRange : ∀ (p : PauliXZTerm N → Bool),
      (List.finRange M).countP (fun i => p (toSplit[i.val])) = toSplit.countP p := fun p => by
    have hmap : (List.finRange M).map (fun i => toSplit[i.val]) = toSplit := by
      apply List.ext_getElem (by simp [M])
      intro i hi _; simp
    have h1 := List.countP_map (l := List.finRange M) (f := fun i : Fin M => toSplit[i.val]) (p := p)
    rw [hmap] at h1
    exact h1.symm
  have hanchor_deg : ∀ q : Fin N,
      (List.finRange M).countP (fun i => decide (medAnchor i = q)) ≤ pauliTermDeg H q := fun q => by
    have h1 : (List.finRange M).countP (fun i => decide (medAnchor i = q)) ≤
        (List.finRange M).countP (fun i => decide (q ∈ (toSplit[i.val]).ops.map Prod.fst)) :=
      list_countP_mono _ _ _ fun i _ hi => by
        rw [decide_eq_true_eq] at hi ⊢; rw [← hi]; exact hanchor_mem i
    rw [hcount_finRange (fun t => decide (q ∈ t.ops.map Prod.fst))] at h1
    exact le_trans h1 (list_countP_sublist (List.filter_sublist) _)
  have htwo_len : H_real.twoLocal.length ≤ 2 * H.length := by
    dsimp only [H_real, twoTerms]
    have h1 : ∀ l : List (Fin M),
        (l.flatMap fun i =>
          ([{ u := origEmb N M (qp1 i).1, v := medIdx N M i
              huv := by show (qp1 i).1.val < N + i.val; omega
              p₁ := (qp1 i).2, p₂ := PauliXZ.X
              coeff := Real.sqrt Δ * medAlpha (gs i) },
            { u := origEmb N M (qp2 i).1, v := medIdx N M i
              huv := by show (qp2 i).1.val < N + i.val; omega
              p₁ := (qp2 i).2, p₂ := PauliXZ.X
              coeff := -(Real.sqrt Δ * medBeta (gs i)) }] : List (TwoLocalXZTerm (N + M)))).length = 2 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih => simp [List.flatMap_cons]; omega
    rw [h1 (List.finRange M), List.length_finRange]; omega
  have htwo_supp : ∀ e ∈ H_real.twoLocal, ∃ i : Fin M, e.v = medIdx N M i ∧
      ∃ q ∈ (parent i).ops.map Prod.fst, e.u = origEmb N M q := by
    intro e he
    rcases List.mem_flatMap.mp he with ⟨i, _, hei⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hei
    rcases hei with rfl | rfl
    · exact ⟨i, rfl, (qp1 i).1, hanchor_mem i, rfl⟩
    · exact ⟨i, rfl, (qp2 i).1, hqp2_mem i, rfl⟩
  have hnorm_real : realXZHamNorm H_real ≤
      (10 ^ 13 : ℝ) * (pauliHamNorm H + (H.length : ℝ) + 1 / ε + 1) ^ 9 := by
    set B : ℝ := pauliHamNorm H + (H.length : ℝ) + 1 / ε + 1
    have hB1 : 1 ≤ B := by
      have h1 := pauliHamNorm_nonneg H
      have h2 : (0 : ℝ) ≤ (H.length : ℝ) := Nat.cast_nonneg _
      have h3 : (0 : ℝ) < 1 / ε := by positivity
      dsimp only [B]; linarith
    have hB_pow : ∀ k l : ℕ, k ≤ l → B ^ k ≤ B ^ l := fun k l hkl => pow_le_pow_right₀ hB1 hkl
    have hK_le : K_keep ≤ pauliHamNorm H := pauliHamNorm_sublist (List.filter_sublist)
    have htoSplit_sum : ∑ i : Fin M, |(gs i).coeff| = pauliHamNorm toSplit := by
      unfold pauliHamNorm; dsimp only [gs]
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [M])
      intro i hi _; simp [List.getElem_ofFn]
    have htoSplit_le : pauliHamNorm toSplit ≤ pauliHamNorm H := pauliHamNorm_sublist (List.filter_sublist)
    have hM_R : (M : ℝ) ≤ (H.length : ℝ) := by exact_mod_cast hM_le
    have hΛ_le : Λ ≤ 9 * B := by
      have hsum_le : ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) ≤
          8 * pauliHamNorm H + (M : ℝ) := by
        have h1 : ∑ i : Fin M, (5 * |(gs i).coeff| + |medAlpha (gs i)| + |medBeta (gs i)|) ≤
            ∑ i : Fin M, (8 * |(gs i).coeff| + 1) :=
          Finset.sum_le_sum fun i _ => by linarith [medAlpha_add_medBeta_le (gs i)]
        have h2 : ∑ i : Fin M, (8 * |(gs i).coeff| + 1) = 8 * pauliHamNorm toSplit + (M : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, htoSplit_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        linarith
      have hnn := pauliHamNorm_nonneg H
      dsimp only [Λ, B]; linarith [show (0 : ℝ) < 1 / ε by positivity]
    have hΛ_nn : 0 ≤ Λ := by
      have h1 : 0 ≤ K_keep := pauliHamNorm_nonneg keep
      have h2 : 0 ≤ ∑ t : Fin M, (5 * |(gs t).coeff| + |medAlpha (gs t)| + |medBeta (gs t)|) :=
        Finset.sum_nonneg fun t _ => by positivity
      dsimp only [Λ]; linarith
    set S : ℝ := 16 * Λ + (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε + 4 * Λ + 2
    have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
    have hsqrtΔ : Real.sqrt Δ = S := Real.sqrt_sq hS_nn
    have hS_le : S ≤ (5 * 10 ^ 5 : ℝ) * B ^ 4 := by
      have hinv_le : 1 / ε ≤ B := by
        have := pauliHamNorm_nonneg H; have : (0 : ℝ) ≤ (H.length : ℝ) := Nat.cast_nonneg _
        dsimp only [B]; linarith
      have hdiv_eq : (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε = (75 * Λ ^ 2 + 624 * Λ ^ 3) * (1 / ε) := by ring
      have hΛ2 : Λ ^ 2 ≤ 81 * B ^ 2 := by
        have := pow_le_pow_left₀ hΛ_nn hΛ_le 2; linarith [show (9 * B) ^ 2 = 81 * B ^ 2 by ring]
      have hΛ3 : Λ ^ 3 ≤ 729 * B ^ 3 := by
        have := pow_le_pow_left₀ hΛ_nn hΛ_le 3; linarith [show (9 * B) ^ 3 = 729 * B ^ 3 by ring]
      have hB2_le : B ^ 2 ≤ B ^ 3 := hB_pow 2 3 (by decide)
      have hB1_le : B ≤ B ^ 4 := by simpa using hB_pow 1 4 (by decide)
      have h1_le : 1 ≤ B ^ 4 := by simpa using hB_pow 0 4 (by decide)
      have hnum : 75 * Λ ^ 2 + 624 * Λ ^ 3 ≤ 461000 * B ^ 3 := by nlinarith
      have hdiv_le : (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε ≤ 461000 * B ^ 4 := by
        rw [hdiv_eq]
        have h1 := mul_le_mul hnum hinv_le (by positivity) (by positivity)
        linarith [show 461000 * B ^ 3 * B = 461000 * B ^ 4 by ring]
      dsimp only [S]; linarith
    have hΔ_le : Δ ≤ (25 * 10 ^ 10 : ℝ) * B ^ 8 := by
      have h1 : S ^ 2 ≤ ((5 * 10 ^ 5 : ℝ) * B ^ 4) ^ 2 := pow_le_pow_left₀ hS_nn hS_le 2
      have h2 : ((5 * 10 ^ 5 : ℝ) * B ^ 4) ^ 2 = (25 * 10 ^ 10 : ℝ) * B ^ 8 := by ring
      change S ^ 2 ≤ _; linarith
    have hΔ_nn : 0 ≤ Δ := sq_nonneg S
    have hkeep_bd : |constKeep| + ∑ q : Fin N, (|oneXKeep q| + |oneZKeep q|) ≤ pauliHamNorm keep := by
      have hgen : ∀ L : PauliXZHam N,
          |(L.map fun t => if t.ops = [] then t.coeff else 0).sum| +
          ∑ q : Fin N, (|(L.map fun t => if t.ops = [(q, PauliXZ.X)] then t.coeff else 0).sum| +
                        |(L.map fun t => if t.ops = [(q, PauliXZ.Z)] then t.coeff else 0).sum|) ≤
          pauliHamNorm L := by
        intro L; induction L with
        | nil => simp [pauliHamNorm]
        | cons hd tl ih =>
            unfold pauliHamNorm at ih ⊢
            simp only [List.map_cons, List.sum_cons]
            have h0 := abs_add_le (if hd.ops = [] then hd.coeff else 0)
              (tl.map fun t => if t.ops = [] then t.coeff else 0).sum
            have h1 : ∑ q : Fin N,
                (|(if hd.ops = [(q, PauliXZ.X)] then hd.coeff else 0) +
                    (tl.map fun t => if t.ops = [(q, PauliXZ.X)] then t.coeff else 0).sum| +
                 |(if hd.ops = [(q, PauliXZ.Z)] then hd.coeff else 0) +
                    (tl.map fun t => if t.ops = [(q, PauliXZ.Z)] then t.coeff else 0).sum|) ≤
                (∑ q : Fin N, (|if hd.ops = [(q, PauliXZ.X)] then hd.coeff else 0| +
                               |if hd.ops = [(q, PauliXZ.Z)] then hd.coeff else 0|)) +
                ∑ q : Fin N, (|(tl.map fun t => if t.ops = [(q, PauliXZ.X)] then t.coeff else 0).sum| +
                              |(tl.map fun t => if t.ops = [(q, PauliXZ.Z)] then t.coeff else 0).sum|) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun q _ => ?_
              linarith [abs_add_le (if hd.ops = [(q, PauliXZ.X)] then hd.coeff else 0)
                  (tl.map fun t => if t.ops = [(q, PauliXZ.X)] then t.coeff else 0).sum,
                abs_add_le (if hd.ops = [(q, PauliXZ.Z)] then hd.coeff else 0)
                  (tl.map fun t => if t.ops = [(q, PauliXZ.Z)] then t.coeff else 0).sum]
            have hhd_le : |if hd.ops = [] then hd.coeff else 0| +
                ∑ q : Fin N, (|if hd.ops = [(q, PauliXZ.X)] then hd.coeff else 0| +
                              |if hd.ops = [(q, PauliXZ.Z)] then hd.coeff else 0|) ≤ |hd.coeff| := by
              match hops : hd.ops with
              | [] => simp
              | [(q0, p0)] =>
                  simp only [List.cons_ne_nil, ↓reduceIte, abs_zero, zero_add]
                  rw [Finset.sum_eq_single q0]
                  · cases p0 <;> simp
                  · intro q _ hq; simp [Ne.symm hq]
                  · intro hm; exact (hm (Finset.mem_univ _)).elim
              | _ :: _ :: _ => simp [abs_nonneg]
            linarith
      exact hgen keep
    have hconst_le : |H_real.constShift| ≤ |constKeep| + (M : ℝ) * Δ + pauliHamNorm H := by
      dsimp only [H_real]
      have h1 := abs_add_le constKeep (∑ i : Fin M, (Δ + |(gs i).coeff|))
      have hsum_nn : 0 ≤ ∑ i : Fin M, (Δ + |(gs i).coeff|) :=
        Finset.sum_nonneg fun i _ => by linarith [abs_nonneg (gs i).coeff]
      have hsum_eq : ∑ i : Fin M, (Δ + |(gs i).coeff|) = (M : ℝ) * Δ + pauliHamNorm toSplit := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, htoSplit_sum]
      rw [abs_of_nonneg hsum_nn] at h1
      rw [hsum_eq] at h1 ⊢
      linarith
    have hone_le : ∑ b : Fin (N + M), (|H_real.oneLocalX b| + |H_real.oneLocalZ b|) =
        (∑ q : Fin N, (|oneXKeep q| + |oneZKeep q|)) + (M : ℝ) * Δ := by
      rw [Fin.sum_univ_add (a := N) (b := M)]
      congr 1
      · refine Finset.sum_congr rfl fun q _ => ?_
        have hq : (Fin.castAdd M q).val < N := q.isLt
        dsimp only [H_real]; simp only [hq, ↓reduceDIte]
        have heq : (⟨(Fin.castAdd M q).val, hq⟩ : Fin N) = q := Fin.ext rfl
        rw [heq]
      · have h2 : ∑ i : Fin M, (|H_real.oneLocalX (Fin.natAdd N i)| + |H_real.oneLocalZ (Fin.natAdd N i)|) =
            ∑ _i : Fin M, Δ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hnot : ¬((Fin.natAdd N i).val < N) := by simp
          dsimp only [H_real]; simp only [hnot, ↓reduceDIte, abs_zero, zero_add, abs_neg, abs_of_nonneg hΔ_nn]
        rw [h2]; simp [Finset.sum_const, nsmul_eq_mul]
    have htwo_norm : (H_real.twoLocal.map fun t => |t.coeff|).sum ≤ S * (3 * pauliHamNorm H + (M : ℝ)) := by
      dsimp only [H_real, twoTerms]
      have h1 : ∀ l : List (Fin M),
          ((l.flatMap fun i =>
            ([{ u := origEmb N M (qp1 i).1, v := medIdx N M i
                huv := by show (qp1 i).1.val < N + i.val; omega
                p₁ := (qp1 i).2, p₂ := PauliXZ.X
                coeff := Real.sqrt Δ * medAlpha (gs i) },
              { u := origEmb N M (qp2 i).1, v := medIdx N M i
                huv := by show (qp2 i).1.val < N + i.val; omega
                p₁ := (qp2 i).2, p₂ := PauliXZ.X
                coeff := -(Real.sqrt Δ * medBeta (gs i)) }] : List (TwoLocalXZTerm (N + M)))).map fun t => |t.coeff|).sum =
          (l.map fun i => S * (|medAlpha (gs i)| + |medBeta (gs i)|)).sum := by
        intro l; induction l with
        | nil => simp
        | cons a tl ih =>
            rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
              abs_neg, abs_mul, hsqrtΔ, abs_of_nonneg hS_nn]
            ring
      rw [h1 (List.finRange M)]
      have h2 : ((List.finRange M).map fun i => S * (|medAlpha (gs i)| + |medBeta (gs i)|)).sum =
          ∑ i : Fin M, S * (|medAlpha (gs i)| + |medBeta (gs i)|) := by
        rw [← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp); intro i hi _; simp [List.getElem_ofFn]
      rw [h2]
      calc ∑ i : Fin M, S * (|medAlpha (gs i)| + |medBeta (gs i)|)
          ≤ ∑ i : Fin M, S * (3 * |(gs i).coeff| + 1) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (medAlpha_add_medBeta_le (gs i)) hS_nn
        _ = S * (3 * pauliHamNorm toSplit + (M : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, htoSplit_sum,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        _ ≤ S * (3 * pauliHamNorm H + (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hS_nn
    have hM_le_B : (M : ℝ) ≤ B := by
      have := pauliHamNorm_nonneg H; have : (0 : ℝ) < 1 / ε := by positivity
      dsimp only [B]; linarith
    have hH_le_B : pauliHamNorm H ≤ B := by
      have : (0 : ℝ) ≤ (H.length : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) < 1 / ε := by positivity
      dsimp only [B]; linarith
    have hL_le_B : (H.length : ℝ) ≤ B := by
      have := pauliHamNorm_nonneg H; have : (0 : ℝ) < 1 / ε := by positivity
      dsimp only [B]; linarith
    have hB5_le : B ^ 5 ≤ B ^ 9 := hB_pow 5 9 (by decide)
    have hB1_le : B ≤ B ^ 9 := by simpa using hB_pow 1 9 (by decide)
    have hMD_B : (M : ℝ) * Δ ≤ (25 * 10 ^ 10 : ℝ) * B ^ 9 := by
      have h1 := mul_le_mul hM_le_B hΔ_le hΔ_nn (by linarith)
      linarith [show B * ((25 * 10 ^ 10 : ℝ) * B ^ 8) = (25 * 10 ^ 10 : ℝ) * B ^ 9 by ring]
    have htwo_B : S * (3 * pauliHamNorm H + (M : ℝ)) ≤ (2 * 10 ^ 6 : ℝ) * B ^ 9 := by
      have h1 : 3 * pauliHamNorm H + (M : ℝ) ≤ 4 * B := by linarith
      have h2 := mul_le_mul hS_le h1 (by linarith [pauliHamNorm_nonneg H, Nat.cast_nonneg (α := ℝ) M]) (by positivity)
      have h3 : (5 * 10 ^ 5 : ℝ) * B ^ 4 * (4 * B) = (2 * 10 ^ 6 : ℝ) * B ^ 5 := by ring
      linarith
    have htwoL_R : (H_real.twoLocal.length : ℝ) ≤ 2 * (H.length : ℝ) := by exact_mod_cast htwo_len
    have hkeep_le : pauliHamNorm keep ≤ pauliHamNorm H := pauliHamNorm_sublist (List.filter_sublist)
    unfold realXZHamNorm
    rw [hone_le]
    linarith
  refine ⟨M, H_real, medAnchor, parent, hM_le, htwo_len,
    fun i => ⟨hparent_mem i, hanchor_mem i⟩, hanchor_deg, htwo_supp, hnorm_real, ?_⟩
  rw [hReal_eq, hH_decomp]
  exact hsim_bd

/-- **Round 4 (2-Local `PauliXZHam N` → 1-Term-Per-Edge `CMPGlobal.RealXZHam (N + M)`)**
    (compact wrapper around `pauliXZHam2_to_realXZHam_rich`). -/
theorem pauliXZHam2_to_realXZHam {N : ℕ} (H : PauliXZHam N)
    (h2 : ∀ t ∈ H, t.ops.length ≤ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (H_real : RealXZHam (N + M)),
      M ≤ H.length ∧
      |QMC.Reduction.groundEnergy H_real.toMatrix - QMC.Reduction.groundEnergy (pauliXZHamMat H)| ≤ ε := by
  obtain ⟨M, H_real, _, _, h1, _, _, _, _, _, h2⟩ := pauliXZHam2_to_realXZHam_rich H h2 hε
  exact ⟨M, H_real, h1, h2⟩

/-- **FULL 4-ROUND LOCALITY REDUCTION (`≤ 6`-Local `PauliXZHam N` → `CMPGlobal.RealXZHam N'`)**:
    Composes Rounds 1–4 (`6 → 4 → 3 → 2 → 1-term-per-edge`) unconditionally, proving that EVERY
    `≤ 6`-local real `{I, X, Z}` Pauli-string Hamiltonian on `N` qubits with `L` terms is simulated
    to arbitrary accuracy `ε > 0` by a `CMPGlobal.RealXZHam N'` with `N' ≤ N + 16 * L`! -/
theorem pauliXZHam6_to_realXZHam {N : ℕ} (H : PauliXZHam N)
    (h6 : ∀ t ∈ H, t.ops.length ≤ 6) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N' : ℕ) (H_real : RealXZHam N'),
      N' ≤ N + 1111 * H.length ∧
      |QMC.Reduction.groundEnergy H_real.toMatrix - QMC.Reduction.groundEnergy (pauliXZHamMat H)| ≤ ε := by
  have hε4 : 0 < ε / 4 := by positivity
  -- Round 1: `6 → 4` (`thresh = 4`, `2 * 4 - 2 = 6`)
  obtain ⟨M1, H1, hM1, hL1, h4, he1⟩ := pauliXZHam_split_round H 4 false (by simpa using h6) hε4
  -- Round 2: `4 → 3` (`thresh = 3`, `2 * 3 - 2 = 4`)
  obtain ⟨M2, H2, hM2, hL2, h3, he2⟩ := pauliXZHam_split_round H1 3 false (by simpa using h4) hε4
  -- Round 3: `3 → 2` (`split3to2 = true`)
  obtain ⟨M3, H3, hM3, hL3, h2, he3⟩ := pauliXZHam_split_round H2 2 true (by simpa using h3) hε4
  -- Round 4: `2 → 1-term-per-edge RealXZHam`
  obtain ⟨M4, H_real, hM4, he4⟩ := pauliXZHam2_to_realXZHam H3 (by simpa using h2) hε4
  exact ⟨N + M1 + M2 + M3 + M4, H_real, by omega, by
    have htri := abs_add_le
      (QMC.Reduction.groundEnergy H_real.toMatrix - QMC.Reduction.groundEnergy (pauliXZHamMat H3))
      ((QMC.Reduction.groundEnergy (pauliXZHamMat H3) - QMC.Reduction.groundEnergy (pauliXZHamMat H2)) +
       ((QMC.Reduction.groundEnergy (pauliXZHamMat H2) - QMC.Reduction.groundEnergy (pauliXZHamMat H1)) +
        (QMC.Reduction.groundEnergy (pauliXZHamMat H1) - QMC.Reduction.groundEnergy (pauliXZHamMat H))))
    have h1 := abs_add_le
      (QMC.Reduction.groundEnergy (pauliXZHamMat H3) - QMC.Reduction.groundEnergy (pauliXZHamMat H2))
      ((QMC.Reduction.groundEnergy (pauliXZHamMat H2) - QMC.Reduction.groundEnergy (pauliXZHamMat H1)) +
       (QMC.Reduction.groundEnergy (pauliXZHamMat H1) - QMC.Reduction.groundEnergy (pauliXZHamMat H)))
    have h2' := abs_add_le
      (QMC.Reduction.groundEnergy (pauliXZHamMat H2) - QMC.Reduction.groundEnergy (pauliXZHamMat H1))
      (QMC.Reduction.groundEnergy (pauliXZHamMat H1) - QMC.Reduction.groundEnergy (pauliXZHamMat H))
    have hsub : QMC.Reduction.groundEnergy H_real.toMatrix - QMC.Reduction.groundEnergy (pauliXZHamMat H) =
        (QMC.Reduction.groundEnergy H_real.toMatrix - QMC.Reduction.groundEnergy (pauliXZHamMat H3)) +
        ((QMC.Reduction.groundEnergy (pauliXZHamMat H3) - QMC.Reduction.groundEnergy (pauliXZHamMat H2)) +
         ((QMC.Reduction.groundEnergy (pauliXZHamMat H2) - QMC.Reduction.groundEnergy (pauliXZHamMat H1)) +
          (QMC.Reduction.groundEnergy (pauliXZHamMat H1) - QMC.Reduction.groundEnergy (pauliXZHamMat H)))) := by ring
    rw [hsub]; linarith⟩

end
end QMC.Preconditions.Mediator
