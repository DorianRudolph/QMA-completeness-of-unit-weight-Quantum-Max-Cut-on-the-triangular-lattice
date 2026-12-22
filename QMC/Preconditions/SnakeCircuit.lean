import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic
import QMC.Preconditions.RealLocalCircuit

/-!
# 1D Nearest-Neighbor `{H, CZ, CCZ}` Compilation & 2D Space-Time Snake Circuit with JIT Ancilla Checks

Formalizes the geometric circuit compilation layer needed for the unconditional proof of
Piddock [2019, Theorem 4.16]:

1. **Exact 9-Gate `{H, CZ}` SWAP Decomposition (`swapGate9_mat_eq_swapOp`)**:
   Proves `H(b) CZ(a,b) H(b) H(a) CZ(a,b) H(a) H(b) CZ(a,b) H(b) = swapOp n a b` on `(ℂ²)^{⊗ n}`
   directly from the `{I, X, Z}` Pauli algebra.
2. **1D Nearest-Neighbor Compilation (`compile1DGate`, `compile1DCircuit`)**:
   Compiles ANY `RealGate n` (`H, CZ, CCZ` on arbitrary qubits) into `≤ 18 * n + 1` nearest-neighbor
   gates `(g', col)` acting strictly within `{col - 1, col, col + 1}`, with EXACT matrix product equality!
3. **2D Space-Time Snake Circuit with Just-In-Time (JIT) Ancilla Checks (`buildSnakeSteps`)**:
   Embeds an `L₁`-gate 1D nearest-neighbor circuit on `n` qubits into a 2D space-time grid of
   `M_data = n * (L₁ + 1)` data qubits and `T_snake = 11 * n * L₁ + n + out + 1` steps, where:
   - Each step has a unique `(cell, slot) ∈ Fin (L₁ + 1) × Fin n × Fin 15` (so the 2D `4 × 4` tile
     embedding is automatically injective!),
   - Consecutive steps move by `L_∞` tile distance `≤ 1`,
   - Every gate and every JIT ancilla check acts within tile distance `≤ 1` of its clock cell,
   - Every JIT ancilla `q` checked at step `s` is untouched by all gates `< s` (commutes with `U_{s..1}`!).
4. **Weighted JIT Completeness & Soundness (`snake_jit_completeness`, `snake_jit_soundness`)**:
   With quadratic propagation weight `W_prop = 2 * (T_snake + 1)^2`, proves:
   - YES (`V.yes_witness`): `∃ Φ, fkNormSq Φ = 1 ∧ snakeJitEnergy Φ ≤ 1 / (144 * (T_snake + 1))`,
   - NO (`V.no_sound`): `∀ Φ, (1 / (12 * (T_snake + 1))) * fkNormSq Φ ≤ snakeJitEnergy Φ`!
-/

namespace QMC.Preconditions.SnakeCircuit

open Matrix BigOperators Finset QMC.Spin QMC.Preconditions.BDL QMC.Preconditions.Tensor
  QMC.Preconditions.CMP QMC.Preconditions.CMPGlobal QMC.Preconditions.Mediator
  QMC.Preconditions.KSV QMC.Preconditions.RealCircuit QMC.Reduction

noncomputable section

/-! ### 1. Support, Qubit Permutations & Exact 9-Gate `{H, CZ}` SWAP Identity -/

/-- The list of qubits a `RealGate n` acts on. -/
def _root_.QMC.Preconditions.RealCircuit.RealGate.qubits {n : ℕ} : RealGate n → List (Fin n)
  | .H q => [q]
  | .CZ q₀ q₁ _ => [q₀, q₁]
  | .CCZ q₀ q₁ q₂ _ _ _ => [q₀, q₁, q₂]

/-- Apply a qubit permutation `σ : Equiv.Perm (Fin n)` to a `RealGate n`. -/
def _root_.QMC.Preconditions.RealCircuit.RealGate.permQubits {n : ℕ} (σ : Equiv.Perm (Fin n)) : RealGate n → RealGate n
  | .H q => .H (σ q)
  | .CZ q₀ q₁ h01 => .CZ (σ q₀) (σ q₁) (fun h => h01 (σ.injective h))
  | .CCZ q₀ q₁ q₂ h01 h02 h12 =>
      .CCZ (σ q₀) (σ q₁) (σ q₂)
        (fun h => h01 (σ.injective h)) (fun h => h02 (σ.injective h)) (fun h => h12 (σ.injective h))

/-- Product of a list of `RealGate n` matrices (applied left-to-right: `g_0` first, `g_{k-1}` last,
    matching `circuitPrefix` convention `U_{k-1} * ... * U_0`!). -/
def gateListMat {n : ℕ} : List (RealGate n) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | [] => 1
  | g :: rest => gateListMat rest * g.mat

lemma gateListMat_append {n : ℕ} (l₁ l₂ : List (RealGate n)) :
    gateListMat (l₁ ++ l₂) = gateListMat l₂ * gateListMat l₁ := by
  induction l₁ with
  | nil => simp [gateListMat]
  | cons g tl ih => simp only [List.cons_append, gateListMat, ih, Matrix.mul_assoc]

lemma gateListMat_reverse_conj {n : ℕ} (l : List (RealGate n)) :
    gateListMat l.reverse = (gateListMat l)ᴴ := by
  induction l with
  | nil => simp [gateListMat]
  | cons g tl ih =>
      simp only [List.reverse_cons, gateListMat_append, gateListMat, Matrix.one_mul,
        conjTranspose_mul, g.mat_isHermitian.eq, ih]

lemma gateListMat_unitary {n : ℕ} (l : List (RealGate n)) :
    (gateListMat l)ᴴ * gateListMat l = 1 ∧ gateListMat l * (gateListMat l)ᴴ = 1 := by
  induction l with
  | nil => simp [gateListMat]
  | cons g tl ih =>
      simp only [gateListMat, conjTranspose_mul]
      have ⟨hg1, hg2⟩ := g.mat_unitary
      constructor
      · calc g.matᴴ * (gateListMat tl)ᴴ * (gateListMat tl * g.mat)
            = g.matᴴ * ((gateListMat tl)ᴴ * gateListMat tl) * g.mat := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [ih.1, Matrix.mul_one, hg1]
      · calc gateListMat tl * g.mat * (g.matᴴ * (gateListMat tl)ᴴ)
            = gateListMat tl * (g.mat * g.matᴴ) * (gateListMat tl)ᴴ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hg2, Matrix.mul_one, ih.2]

/-- Exact 9-gate `{H, CZ}` sequence implementing `SWAP(a, b)` on `n` qubits! -/
def swapGate9 {n : ℕ} (a b : Fin n) (hab : a ≠ b) : List (RealGate n) :=
  [ .H b, .CZ a b hab, .H b,
    .H a, .CZ a b hab, .H a,
    .H b, .CZ a b hab, .H b ]

lemma swapGate9_length {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (swapGate9 a b hab).length = 9 := rfl

lemma swapGate9_qubits_sub {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    ∀ g ∈ swapGate9 a b hab, ∀ q ∈ g.qubits, q = a ∨ q = b := by
  intro g hg q hq
  simp only [swapGate9, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [RealGate.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
  · exact Or.inr hq
  · exact hq
  · exact Or.inr hq
  · exact Or.inl hq
  · exact hq
  · exact Or.inl hq
  · exact Or.inr hq
  · exact hq
  · exact Or.inr hq

private lemma σX_apply_eq {n : ℕ} (q : Fin n) (r c : Fin (2 ^ n)) :
    σX n q r c = if r = bitFlip n q c then 1 else 0 := rfl

private lemma σZ_apply_eq {n : ℕ} (q : Fin n) (r c : Fin (2 ^ n)) :
    σZ n q r c = if r = c then (if r.val.testBit q.val then -1 else 1) else 0 := by
  by_cases hrc : r = c
  · subst hrc; simp [σZ]
  · simp [σZ, hrc]

private lemma realGate_H_mat {n : ℕ} (q : Fin n) :
    (RealGate.H q).mat =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • σX n q + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • σZ n q := by
  simp [RealGate.mat, RealGate.pauliTerms, pauliXZHamMat, PauliXZTerm.toMatrix,
    pauliOpsMat, pauliXZMat, embedOp_singleEmb_matX2_eq_σX, embedOp_singleEmb_matZ2_eq_σZ]

private lemma realGate_CZ_mat {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (RealGate.CZ a b hab).mat =
      ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) +
      ((1 / 2 : ℝ) : ℂ) • σZ n a + ((1 / 2 : ℝ) : ℂ) • σZ n b +
      ((-(1 / 2) : ℝ) : ℂ) • (σZ n a * σZ n b) := by
  simp only [RealGate.mat, RealGate.pauliTerms, pauliXZHamMat, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, PauliXZTerm.toMatrix, pauliOpsMat, pauliXZMat,
    Matrix.mul_one, embedOp_singleEmb_matZ2_eq_σZ]
  abel

private lemma H_conj_σZ {n : ℕ} (q : Fin n) :
    (RealGate.H q).mat * σZ n q * (RealGate.H q).mat = σX n q := by
  have hanti : σX n q * σZ n q + σZ n q * σX n q = 0 := by
    have h1 : embedOp (singleEmb n q) CMP.matX2 * embedOp (singleEmb n q) CMP.matZ2 +
        embedOp (singleEmb n q) CMP.matZ2 * embedOp (singleEmb n q) CMP.matX2 = 0 := by
      rw [← embedOp_mul, ← embedOp_mul, ← embedOp_add]
      have h0 : CMP.matX2 * CMP.matZ2 + CMP.matZ2 * CMP.matX2 = 0 := by
        ext r c; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
        fin_cases r <;> fin_cases c <;> simp [CMP.matX2, CMP.matZ2]
      rw [h0, embedOp_zero]
    simpa only [embedOp_singleEmb_matX2_eq_σX, embedOp_singleEmb_matZ2_eq_σZ] using h1
  have hX2 : σX n q * σX n q = 1 := by
    rw [← embedOp_singleEmb_matX2_eq_σX, ← embedOp_mul,
        show CMP.matX2 * CMP.matX2 = 1 by ext r c; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases r <;> fin_cases c <;> simp [CMP.matX2],
        embedOp_one]
  have hZ2 : σZ n q * σZ n q = 1 := by
    rw [← embedOp_singleEmb_matZ2_eq_σZ, ← embedOp_mul,
        show CMP.matZ2 * CMP.matZ2 = 1 by ext r c; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases r <;> fin_cases c <;> simp [CMP.matZ2],
        embedOp_one]
  have hZX : σZ n q * σX n q = -(σX n q * σZ n q) := eq_neg_of_add_eq_zero_right hanti
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  rw [realGate_H_mat]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, Matrix.mul_assoc]
  have t1 : σZ n q * (σZ n q * σZ n q) = σZ n q := by rw [hZ2, Matrix.mul_one]
  have t2 : σZ n q * (σZ n q * σX n q) = σX n q := by rw [← Matrix.mul_assoc, hZ2, Matrix.one_mul]
  have t3 : σX n q * (σZ n q * σZ n q) = σX n q := by rw [hZ2, Matrix.mul_one]
  have t4 : σX n q * (σZ n q * σX n q) = -σZ n q := by
    rw [hZX, Matrix.mul_neg, ← Matrix.mul_assoc, hX2, Matrix.one_mul]
  rw [t1, t2, t3, t4]
  ext r c; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma H_comm_σZ_ne {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (RealGate.H b).mat * σZ n a = σZ n a * (RealGate.H b).mat := by
  have hXZ : σX n b * σZ n a = σZ n a * σX n b := by
    rw [← embedOp_singleEmb_matX2_eq_σX, ← embedOp_singleEmb_matZ2_eq_σZ]
    exact embedOp_comm_disjoint _ _ (fun _ _ h => hab (by simpa [singleEmb_apply] using h.symm)) _ _
  have hZZ : σZ n b * σZ n a = σZ n a * σZ n b := by
    rw [← embedOp_singleEmb_matZ2_eq_σZ, ← embedOp_singleEmb_matZ2_eq_σZ]
    exact embedOp_comm_disjoint _ _ (fun _ _ h => hab (by simpa [singleEmb_apply] using h.symm)) _ _
  rw [realGate_H_mat, add_mul, mul_add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, hXZ, hZZ]

/-- Exact CNOT matrix formula: `H(b) * CZ(a, b) * H(b)` flips bit `b` iff bit `a` is `true`! -/
private lemma H_CZ_H_apply {n : ℕ} {a b : Fin n} (hab : a ≠ b) (r c : Fin (2 ^ n)) :
    ((RealGate.H b).mat * (RealGate.CZ a b hab).mat * (RealGate.H b).mat) r c =
      if r = (if c.val.testBit a.val then bitFlip n b c else c) then 1 else 0 := by
  have hconj : (RealGate.H b).mat * (RealGate.CZ a b hab).mat * (RealGate.H b).mat =
      ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) +
      ((1 / 2 : ℝ) : ℂ) • σZ n a + ((1 / 2 : ℝ) : ℂ) • σX n b +
      ((-(1 / 2) : ℝ) : ℂ) • (σZ n a * σX n b) := by
    rw [realGate_CZ_mat]
    simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have h1 : (RealGate.H b).mat * (RealGate.H b).mat = 1 := (RealGate.H b).mat_sq
    have h2 : (RealGate.H b).mat * σZ n a * (RealGate.H b).mat = σZ n a := by
      rw [H_comm_σZ_ne hab, Matrix.mul_assoc, h1, Matrix.mul_one]
    have h3 : (RealGate.H b).mat * σZ n b * (RealGate.H b).mat = σX n b := H_conj_σZ b
    have h4 : (RealGate.H b).mat * (σZ n a * σZ n b) * (RealGate.H b).mat = σZ n a * σX n b := by
      calc (RealGate.H b).mat * (σZ n a * σZ n b) * (RealGate.H b).mat
          = ((RealGate.H b).mat * σZ n a) * σZ n b * (RealGate.H b).mat := by simp only [Matrix.mul_assoc]
        _ = (σZ n a * (RealGate.H b).mat) * σZ n b * (RealGate.H b).mat := by rw [H_comm_σZ_ne hab]
        _ = σZ n a * ((RealGate.H b).mat * σZ n b * (RealGate.H b).mat) := by simp only [Matrix.mul_assoc]
        _ = σZ n a * σX n b := by rw [h3]
    rw [h1, h2, h3, h4]
  rw [hconj]
  have hZX_apply : (σZ n a * σX n b) r c =
      if r = bitFlip n b c then (if r.val.testBit a.val then -1 else 1) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · rw [σZ_apply_eq, σX_apply_eq]; simp
    · intro k _ hk; rw [σZ_apply_eq]; simp [Ne.symm hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hbit_flip : (bitFlip n b c).val.testBit a.val = c.val.testBit a.val := by
    rw [bitFlip_testBit]; simp [Fin.val_ne_of_ne hab]
  have hflip_ne : bitFlip n b c ≠ c := by
    intro heq
    have h1 := congrArg (fun x : Fin (2 ^ n) => x.val.testBit b.val) heq
    rw [bitFlip_testBit, if_pos rfl] at h1
    cases hb : c.val.testBit b.val <;> simp [hb] at h1
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    σZ_apply_eq, σX_apply_eq, hZX_apply]
  cases ha : c.val.testBit a.val
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hrc : r = c
    · subst hrc; simp [ha, Ne.symm hflip_ne]; norm_num
    · by_cases hrf : r = bitFlip n b c
      · subst hrf; simp [hrc, hbit_flip, ha]
      · simp [hrc, hrf]
  · simp only [↓reduceIte]
    by_cases hrf : r = bitFlip n b c
    · subst hrf; simp [hflip_ne, hbit_flip, ha]; norm_num
    · by_cases hrc : r = c
      · subst hrc; simp [hrf, ha]
      · simp [hrf, hrc]

/-- **EXACT 9-GATE `{H, CZ}` SWAP IDENTITY**:
    `gateListMat (swapGate9 a b hab) = swapOp n a b` on `(ℂ²)^{⊗ n}`! -/
theorem swapGate9_mat_eq_swapOp {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    gateListMat (swapGate9 a b hab) = swapOp n a b := by
  have hCZ_symm : (RealGate.CZ a b hab).mat = (RealGate.CZ b a hab.symm).mat := by
    rw [realGate_CZ_mat, realGate_CZ_mat]
    have hZZ : σZ n a * σZ n b = σZ n b * σZ n a := by
      rw [← embedOp_singleEmb_matZ2_eq_σZ, ← embedOp_singleEmb_matZ2_eq_σZ]
      exact embedOp_comm_disjoint _ _ (fun _ _ h => hab (by simpa [singleEmb_apply] using h)) _ _
    rw [hZZ]; abel
  set C1 := (RealGate.H b).mat * (RealGate.CZ a b hab).mat * (RealGate.H b).mat
  set C2 := (RealGate.H a).mat * (RealGate.CZ b a hab.symm).mat * (RealGate.H a).mat
  have hprod : gateListMat (swapGate9 a b hab) = C1 * C2 * C1 := by
    simp only [swapGate9, gateListMat, Matrix.one_mul, C1, C2, ← hCZ_symm, Matrix.mul_assoc]
  rw [hprod]
  let f1 : Fin (2 ^ n) → Fin (2 ^ n) := fun c => if c.val.testBit a.val then bitFlip n b c else c
  let f2 : Fin (2 ^ n) → Fin (2 ^ n) := fun c => if c.val.testBit b.val then bitFlip n a c else c
  have hC1 : ∀ r c, C1 r c = if r = f1 c then 1 else 0 := H_CZ_H_apply hab
  have hC2 : ∀ r c, C2 r c = if r = f2 c then 1 else 0 := H_CZ_H_apply hab.symm
  have hcomp : ∀ r c : Fin (2 ^ n), (C1 * C2 * C1) r c = if r = f1 (f2 (f1 c)) then 1 else 0 := by
    intro r c
    rw [Matrix.mul_apply, Finset.sum_eq_single (f1 c)]
    · rw [hC1 (f1 c) c, if_pos rfl, mul_one, Matrix.mul_apply, Finset.sum_eq_single (f2 (f1 c))]
      · rw [hC2 (f2 (f1 c)) (f1 c), if_pos rfl, mul_one, hC1 r (f2 (f1 c))]
      · intro k _ hk; rw [hC2 k (f1 c), if_neg hk, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro k _ hk; rw [hC1 k c, if_neg hk, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hf_eq : ∀ c : Fin (2 ^ n), f1 (f2 (f1 c)) = bitSwap n a b c := by
    intro c
    apply fin_two_pow_ext; intro k
    rw [bitSwap_testBit]
    dsimp only [f1, f2]
    have hab_val : a.val ≠ b.val := Fin.val_ne_of_ne hab
    cases ha : c.val.testBit a.val <;> cases hb : c.val.testBit b.val <;>
      simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, bitFlip_testBit, hab_val, Ne.symm hab_val,
        Bool.not_true, Bool.not_false]
    · split_ifs with hka hkb <;> simp_all
    · split_ifs with hka hkb <;> simp_all
    · split_ifs with hka hkb <;> simp_all
    · split_ifs with hka hkb <;> simp_all
  ext r c
  rw [hcomp r c, hf_eq c]
  rfl

private lemma bitSwap_testBit_equiv {n : ℕ} (a b : Fin n) (x : Fin (2 ^ n)) (m : Fin n) :
    (bitSwap n a b x).val.testBit m.val = x.val.testBit (Equiv.swap a b m).val := by
  rw [bitSwap_testBit]
  by_cases hma : m = a
  · subst hma; simp
  · by_cases hmb : m = b
    · subst hmb; simp [Fin.val_ne_of_ne hma]
    · simp [Fin.val_ne_of_ne hma, Fin.val_ne_of_ne hmb, Equiv.swap_apply_of_ne_of_ne hma hmb]

/-- Exact conjugation of `σX`, `σZ`, and ANY `RealGate n` by `swapOp n a b`! -/
lemma swapOp_conj_σX {n : ℕ} (a b q : Fin n) :
    swapOp n a b * σX n q * swapOp n a b = σX n (Equiv.swap a b q) := by
  have hbs_flip : ∀ c : Fin (2 ^ n),
      bitSwap n a b (bitFlip n q (bitSwap n a b c)) = bitFlip n (Equiv.swap a b q) c := by
    intro c; apply fin_two_pow_ext; intro k
    rw [bitSwap_testBit_equiv, bitFlip_testBit, bitFlip_testBit, bitSwap_testBit_equiv]
    simp only [Equiv.swap_apply_self]
    have hiff : (Equiv.swap a b k).val = q.val ↔ k.val = (Equiv.swap a b q).val := by
      constructor
      · intro h; have h1 : Equiv.swap a b k = q := Fin.ext h
        have h2 := congrArg (Equiv.swap a b) h1; rw [Equiv.swap_apply_self] at h2; exact congrArg Fin.val h2
      · intro h; have h1 : k = Equiv.swap a b q := Fin.ext h
        rw [h1, Equiv.swap_apply_self]
    by_cases hk : k.val = (Equiv.swap a b q).val
    · rw [if_pos (hiff.mpr hk), if_pos hk]
    · rw [if_neg (fun h => hk (hiff.mp h)), if_neg hk]
  ext r c
  rw [Matrix.mul_apply, Finset.sum_eq_single (bitSwap n a b c)]
  · simp only [swapOp, Matrix.of_apply, ↓reduceIte, mul_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single (bitFlip n q (bitSwap n a b c))]
    · simp only [σX, Matrix.of_apply, swapOp, ↓reduceIte, mul_one, hbs_flip]
    · intro k _ hk; simp [σX, hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro k _ hk
    have hne : k ≠ bitSwap n a b c := hk
    have : swapOp n a b k c = 0 := by simp [swapOp, hne]
    rw [this, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma swapOp_conj_σZ {n : ℕ} (a b q : Fin n) :
    swapOp n a b * σZ n q * swapOp n a b = σZ n (Equiv.swap a b q) := by
  ext r c
  rw [Matrix.mul_apply, Finset.sum_eq_single (bitSwap n a b c)]
  · simp only [swapOp, Matrix.of_apply, ↓reduceIte, mul_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single (bitSwap n a b c)]
    · simp only [σZ_apply_eq, swapOp, Matrix.of_apply, ↓reduceIte, bitSwap_bitSwap, bitSwap_testBit_equiv]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [hrc]
    · intro k _ hk; simp [σZ_apply_eq, hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro k _ hk; simp [swapOp, hk]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma swapOp_conj_realGate {n : ℕ} (a b : Fin n) (g : RealGate n) :
    swapOp n a b * g.mat * swapOp n a b = (g.permQubits (Equiv.swap a b)).mat := by
  have hS2 : swapOp n a b * swapOp n a b = 1 := swapOp_sq n a b
  have hmul : ∀ A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      swapOp n a b * (A * B) * swapOp n a b =
      (swapOp n a b * A * swapOp n a b) * (swapOp n a b * B * swapOp n a b) := fun A B => by
    calc swapOp n a b * (A * B) * swapOp n a b
        = swapOp n a b * A * 1 * B * swapOp n a b := by simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = swapOp n a b * A * (swapOp n a b * swapOp n a b) * B * swapOp n a b := by rw [hS2]
      _ = (swapOp n a b * A * swapOp n a b) * (swapOp n a b * B * swapOp n a b) := by simp only [Matrix.mul_assoc]
  cases g with
  | H q =>
      simp only [RealGate.permQubits, realGate_H_mat, mul_add, add_mul, Matrix.mul_smul,
        Matrix.smul_mul, swapOp_conj_σX, swapOp_conj_σZ]
  | CZ q₀ q₁ h01 =>
      simp only [RealGate.permQubits, realGate_CZ_mat, mul_add, add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hS2, hmul, swapOp_conj_σZ]
  | CCZ q₀ q₁ q₂ h01 h02 h12 =>
      have hCCZ : ∀ (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z),
          (RealGate.CCZ x y z hxy hxz hyz).mat =
            ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) +
            ((1 / 4 : ℝ) : ℂ) • σZ n x + ((1 / 4 : ℝ) : ℂ) • σZ n y + ((1 / 4 : ℝ) : ℂ) • σZ n z +
            ((-(1 / 4) : ℝ) : ℂ) • (σZ n x * σZ n y) +
            ((-(1 / 4) : ℝ) : ℂ) • (σZ n x * σZ n z) +
            ((-(1 / 4) : ℝ) : ℂ) • (σZ n y * σZ n z) +
            ((1 / 4 : ℝ) : ℂ) • (σZ n x * (σZ n y * σZ n z)) := by
        intro x y z hxy hxz hyz
        simp only [RealGate.mat, RealGate.pauliTerms, pauliXZHamMat, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, PauliXZTerm.toMatrix, pauliOpsMat, pauliXZMat,
          Matrix.mul_one, embedOp_singleEmb_matZ2_eq_σZ]; abel
      simp only [RealGate.permQubits, hCCZ, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hS2, hmul, swapOp_conj_σZ]

/-! ### 2. 1D Nearest-Neighbor Compilation (`compile1DGate`, `compile1DCircuit`) -/

/-- Adjacent swap chain `(k, k+1), (k+1, k+2), ..., (k+d-1, k+d)` moving qubit `k` up to `k + d`. -/
def adjSwapChain (n : ℕ) (k d : ℕ) (hkd : k + d < n) : List (Fin n × Fin n) :=
  (List.range d).attach.map fun ⟨j, hj⟩ =>
    have hjlt : j < d := List.mem_range.mp hj
    (⟨k + j, by omega⟩, ⟨k + j + 1, by omega⟩)

/-- Compile a list of disjoint-index swaps into `9`-gate `{H, CZ}` sequences with anchor columns. -/
def compileSwapPairs {n : ℕ} (pairs : List (Fin n × Fin n))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) : List (RealGate n × Fin n) :=
  pairs.attach.flatMap fun ⟨p, hp⟩ =>
    (swapGate9 p.1 p.2 (hne p hp)).map fun g => (g, p.1)

lemma compileSwapPairs_length {n : ℕ} (pairs : List (Fin n × Fin n))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) :
    (compileSwapPairs pairs hne).length = 9 * pairs.length := by
  induction pairs with
  | nil => simp [compileSwapPairs]
  | cons p tl ih =>
      simp only [compileSwapPairs, List.attach_cons, List.flatMap_cons, List.length_append,
        List.length_map, swapGate9_length, List.length_cons]
      have htl : (tl.attach.map fun x => (⟨x.1, List.mem_cons_of_mem p x.2⟩ : { x // x ∈ p :: tl })).flatMap
          (fun x => (swapGate9 x.1.1 x.1.2 (hne x.1 x.2)).map fun g => (g, x.1.1)) =
          compileSwapPairs tl (fun q hq => hne q (List.mem_cons_of_mem p hq)) := by
        unfold compileSwapPairs
        rw [List.flatMap_map]
      rw [htl, ih (fun q hq => hne q (List.mem_cons_of_mem p hq))]; omega

/-- Product of `swapOp`s for a list of swaps (applied left-to-right). -/
def swapPairsMat {n : ℕ} : List (Fin n × Fin n) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | [] => 1
  | p :: rest => swapPairsMat rest * swapOp n p.1 p.2

/-- Permutation induced by a list of swaps (left-to-right: `p` applied first, then `rest`). -/
def swapPairsPerm {n : ℕ} : List (Fin n × Fin n) → Equiv.Perm (Fin n)
  | [] => Equiv.refl _
  | p :: rest => (swapPairsPerm rest).trans (Equiv.swap p.1 p.2)

lemma compileSwapPairs_mat {n : ℕ} (pairs : List (Fin n × Fin n))
    (hne : ∀ p ∈ pairs, p.1 ≠ p.2) :
    gateListMat ((compileSwapPairs pairs hne).map Prod.fst) = swapPairsMat pairs := by
  induction pairs with
  | nil => simp [compileSwapPairs, gateListMat, swapPairsMat]
  | cons p tl ih =>
      simp only [compileSwapPairs, List.attach_cons, List.flatMap_cons, List.map_append,
        gateListMat_append, swapPairsMat]
      have h1 : ((swapGate9 p.1 p.2 (hne p (List.mem_cons_self ..))).map (fun g => (g, p.1))).map Prod.fst =
          swapGate9 p.1 p.2 (hne p (List.mem_cons_self ..)) := by
        rw [List.map_map]; simp [Function.comp_def]
      have h2 : ((tl.attach.map fun x => (⟨x.1, List.mem_cons_of_mem p x.2⟩ : { x // x ∈ p :: tl })).flatMap
          (fun x => (swapGate9 x.1.1 x.1.2 (hne x.1 x.2)).map fun g => (g, x.1.1))) =
          compileSwapPairs tl (fun q hq => hne q (List.mem_cons_of_mem p hq)) := by
        unfold compileSwapPairs; rw [List.flatMap_map]
      rw [h1, h2, swapGate9_mat_eq_swapOp, ih (fun q hq => hne q (List.mem_cons_of_mem p hq))]

lemma swapPairsMat_conj_realGate {n : ℕ} (pairs : List (Fin n × Fin n)) (g : RealGate n) :
    (swapPairsMat pairs)ᴴ * g.mat * swapPairsMat pairs = (g.permQubits (swapPairsPerm pairs)).mat := by
  induction pairs generalizing g with
  | nil =>
      simp only [swapPairsMat, swapPairsPerm, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      cases g <;> rfl
  | cons p tl ih =>
      simp only [swapPairsMat, swapPairsPerm, conjTranspose_mul, (swapOp_isHermitian n p.1 p.2).eq]
      calc swapOp n p.1 p.2 * (swapPairsMat tl)ᴴ * g.mat * (swapPairsMat tl * swapOp n p.1 p.2)
          = swapOp n p.1 p.2 * ((swapPairsMat tl)ᴴ * g.mat * swapPairsMat tl) * swapOp n p.1 p.2 := by
              simp only [Matrix.mul_assoc]
        _ = swapOp n p.1 p.2 * (g.permQubits (swapPairsPerm tl)).mat * swapOp n p.1 p.2 := by rw [ih g]
        _ = ((g.permQubits (swapPairsPerm tl)).permQubits (Equiv.swap p.1 p.2)).mat :=
              swapOp_conj_realGate p.1 p.2 _
        _ = (g.permQubits ((swapPairsPerm tl).trans (Equiv.swap p.1 p.2))).mat := by
              cases g <;> rfl

lemma adjSwapChain_props (n k d : ℕ) (hkd : k + d < n) :
    (adjSwapChain n k d hkd).length = d ∧
    (∀ p ∈ adjSwapChain n k d hkd, p.1 ≠ p.2 ∧ p.2.val = p.1.val + 1) ∧
    swapPairsPerm (adjSwapChain n k d hkd) ⟨k + d, hkd⟩ = ⟨k, by omega⟩ ∧
    (∀ q : Fin n, q.val < k ∨ k + d < q.val → swapPairsPerm (adjSwapChain n k d hkd) q = q) := by
  induction d with
  | zero =>
      simp only [adjSwapChain, List.range_zero, List.attach_nil, List.map_nil, List.length_nil,
        List.not_mem_nil, false_implies, implies_true, swapPairsPerm, Equiv.refl_apply,
        add_zero, true_and]
  | succ d ih =>
      have hkd' : k + d < n := by omega
      have hchain : adjSwapChain n k (d + 1) hkd =
          adjSwapChain n k d hkd' ++ [(⟨k + d, hkd'⟩, ⟨k + d + 1, hkd⟩)] := by
        apply List.ext_getElem
        · simp [adjSwapChain]
        · intro i hi _
          simp only [adjSwapChain, List.getElem_map, List.getElem_attach, List.getElem_range] at hi ⊢
          by_cases hid : i < d
          · rw [List.getElem_append_left (by simp [adjSwapChain]; omega)]
            simp [adjSwapChain]
          · have hid_eq : i = d := by simp [adjSwapChain] at hi; omega
            subst hid_eq
            rw [List.getElem_append_right (by simp [adjSwapChain])]
            simp [adjSwapChain]
      have hperm_app : ∀ l₁ l₂ : List (Fin n × Fin n),
          swapPairsPerm (l₁ ++ l₂) = (swapPairsPerm l₂).trans (swapPairsPerm l₁) := by
        intro l₁ l₂; induction l₁ with
        | nil => simp [swapPairsPerm]
        | cons a tl ih1 => simp [swapPairsPerm, ih1, Equiv.trans_assoc]
      have ⟨hlen, hmem, htop, hfix⟩ := ih hkd'
      refine ⟨by rw [hchain, List.length_append, hlen]; simp, ?_, ?_, ?_⟩
      · intro p hp; rw [hchain, List.mem_append] at hp
        rcases hp with h1 | h2
        · exact hmem p h1
        · simp only [List.mem_singleton] at h2; subst h2
          exact ⟨fun h => by have := congrArg Fin.val h; simp at this, by simp⟩
      · rw [hchain, hperm_app]
        have heq : (⟨k + (d + 1), hkd⟩ : Fin n) = ⟨k + d + 1, hkd⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]
        simp only [Equiv.trans_apply, swapPairsPerm, Equiv.refl_trans, Equiv.swap_apply_right]
        exact htop
      · intro q hq
        rw [hchain, hperm_app]
        simp only [Equiv.trans_apply, swapPairsPerm, Equiv.refl_trans]
        have hne1 : q ≠ ⟨k + d, hkd'⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
        have hne2 : q ≠ ⟨k + d + 1, hkd⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact hfix q (by omega)

/-- Reverse adjacent swap chain `(k+d-1, k+d), ..., (k, k+1)` moving `k + d` down to `k`. -/
def adjSwapChainRev (n : ℕ) (k d : ℕ) (hkd : k + d < n) : List (Fin n × Fin n) :=
  (adjSwapChain n k d hkd).reverse

lemma adjSwapChainRev_props (n k d : ℕ) (hkd : k + d < n) :
    (adjSwapChainRev n k d hkd).length = d ∧
    (∀ p ∈ adjSwapChainRev n k d hkd, p.1 ≠ p.2 ∧ p.2.val = p.1.val + 1) ∧
    swapPairsPerm (adjSwapChainRev n k d hkd) ⟨k, by omega⟩ = ⟨k + d, hkd⟩ ∧
    (∀ q : Fin n, q.val < k ∨ k + d < q.val → swapPairsPerm (adjSwapChainRev n k d hkd) q = q) := by
  have hrev_perm : ∀ l : List (Fin n × Fin n), swapPairsPerm l.reverse = (swapPairsPerm l).symm := by
    intro l; induction l with
    | nil => simp [swapPairsPerm]
    | cons p tl ih =>
        have hperm_app : ∀ l₁ l₂ : List (Fin n × Fin n),
            swapPairsPerm (l₁ ++ l₂) = (swapPairsPerm l₂).trans (swapPairsPerm l₁) := by
          intro l₁ l₂; induction l₁ with
          | nil => simp [swapPairsPerm]
          | cons a tl' ih1 => simp [swapPairsPerm, ih1, Equiv.trans_assoc]
        rw [List.reverse_cons, hperm_app, ih]
        ext x; simp [swapPairsPerm, Equiv.symm_trans_apply, Equiv.symm_swap]
  have ⟨hlen, hmem, htop, hfix⟩ := adjSwapChain_props n k d hkd
  refine ⟨by simp [adjSwapChainRev, hlen], fun p hp => hmem p (List.mem_reverse.mp hp), ?_, ?_⟩
  · unfold adjSwapChainRev; rw [hrev_perm]
    exact (Equiv.symm_apply_eq _).mpr htop.symm
  · intro q hq; unfold adjSwapChainRev; rw [hrev_perm]
    exact (Equiv.symm_apply_eq _).mpr (hfix q hq).symm

/-- Conjugate a single nearest-neighbor gate `(g', col)` by a swap chain `pairs`! -/
def conjBySwaps {n : ℕ} (pairs : List (Fin n × Fin n)) (hne : ∀ p ∈ pairs, p.1 ≠ p.2)
    (g' : RealGate n) (col : Fin n) : List (RealGate n × Fin n) :=
  let fwd := compileSwapPairs pairs hne
  fwd ++ [(g', col)] ++ fwd.reverse

lemma conjBySwaps_mat {n : ℕ} (pairs : List (Fin n × Fin n)) (hne : ∀ p ∈ pairs, p.1 ≠ p.2)
    (g' : RealGate n) (col : Fin n) :
    gateListMat ((conjBySwaps pairs hne g' col).map Prod.fst) =
      (g'.permQubits (swapPairsPerm pairs)).mat := by
  unfold conjBySwaps
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_reverse, gateListMat_append,
    gateListMat, Matrix.one_mul, gateListMat_reverse_conj, compileSwapPairs_mat]
  simpa only [Matrix.mul_assoc] using swapPairsMat_conj_realGate pairs g'

lemma realGate_CZ_perm_eq {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (hset : (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    (RealGate.CZ a b hab).mat = (RealGate.CZ c d hcd).mat := by
  rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [realGate_CZ_mat, realGate_CZ_mat]
    have hZZ : σZ n a * σZ n b = σZ n b * σZ n a := by
      rw [← embedOp_singleEmb_matZ2_eq_σZ, ← embedOp_singleEmb_matZ2_eq_σZ]
      exact embedOp_comm_disjoint _ _ (fun _ _ h => hab (by simpa [singleEmb_apply] using h)) _ _
    rw [hZZ]; abel

lemma realGate_CCZ_perm_eq {n : ℕ} {a b c x y z : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hset : ∀ q : Fin n, (q = a ∨ q = b ∨ q = c) ↔ (q = x ∨ q = y ∨ q = z)) :
    (RealGate.CCZ a b c hab hac hbc).mat = (RealGate.CCZ x y z hxy hxz hyz).mat := by
  have hdiag : ∀ (u v w : Fin n) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (r s : Fin (2 ^ n)),
      (RealGate.CCZ u v w huv huw hvw).mat r s =
        if r = s then (if r.val.testBit u.val && r.val.testBit v.val && r.val.testBit w.val then -1 else 1) else 0 := by
    intro u v w huv huw hvw r s
    have hmat : (RealGate.CCZ u v w huv huw hvw).mat =
        ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) +
        ((1 / 4 : ℝ) : ℂ) • σZ n u + ((1 / 4 : ℝ) : ℂ) • σZ n v + ((1 / 4 : ℝ) : ℂ) • σZ n w +
        ((-(1 / 4) : ℝ) : ℂ) • (σZ n u * σZ n v) +
        ((-(1 / 4) : ℝ) : ℂ) • (σZ n u * σZ n w) +
        ((-(1 / 4) : ℝ) : ℂ) • (σZ n v * σZ n w) +
        ((1 / 4 : ℝ) : ℂ) • (σZ n u * (σZ n v * σZ n w)) := by
      simp only [RealGate.mat, RealGate.pauliTerms, pauliXZHamMat, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, PauliXZTerm.toMatrix, pauliOpsMat, pauliXZMat,
        Matrix.mul_one, embedOp_singleEmb_matZ2_eq_σZ]; abel
    have hZ2 : ∀ p q : Fin n, (σZ n p * σZ n q) r s =
        if r = s then (if r.val.testBit p.val then -1 else 1) * (if r.val.testBit q.val then -1 else 1) else 0 := by
      intro p q; rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · rw [σZ_apply_eq, σZ_apply_eq]; by_cases hrs : r = s <;> simp [hrs]
      · intro k _ hk; rw [σZ_apply_eq]; simp [Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hZ3 : (σZ n u * (σZ n v * σZ n w)) r s =
        if r = s then (if r.val.testBit u.val then -1 else 1) *
          ((if r.val.testBit v.val then -1 else 1) * (if r.val.testBit w.val then -1 else 1)) else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · rw [σZ_apply_eq, hZ2]; by_cases hrs : r = s <;> simp [hrs]
      · intro k _ hk; rw [σZ_apply_eq]; simp [Ne.symm hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hmat]; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      σZ_apply_eq, hZ2, hZ3]
    by_cases hrs : r = s
    · subst hrs; simp only [↓reduceIte]
      cases h1 : r.val.testBit u.val <;> cases h2 : r.val.testBit v.val <;>
        cases h3 : r.val.testBit w.val <;> simp [h1, h2, h3] <;> norm_num
    · simp [hrs]
  ext r s
  rw [hdiag a b c hab hac hbc r s, hdiag x y z hxy hxz hyz r s]
  by_cases hrs : r = s
  · subst hrs; simp only [↓reduceIte]
    have hiff : (r.val.testBit a.val && r.val.testBit b.val && r.val.testBit c.val) =
        (r.val.testBit x.val && r.val.testBit y.val && r.val.testBit z.val) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true]
      constructor
      · rintro ⟨⟨ha, hb⟩, hc⟩
        have hq : ∀ q : Fin n, (q = x ∨ q = y ∨ q = z) → r.val.testBit q.val = true := fun q hq => by
          rcases (hset q).mpr hq with rfl | rfl | rfl <;> assumption
        exact ⟨⟨hq x (Or.inl rfl), hq y (Or.inr (Or.inl rfl))⟩, hq z (Or.inr (Or.inr rfl))⟩
      · rintro ⟨⟨hx, hy⟩, hz⟩
        have hq : ∀ q : Fin n, (q = a ∨ q = b ∨ q = c) → r.val.testBit q.val = true := fun q hq => by
          rcases (hset q).mp hq with rfl | rfl | rfl <;> assumption
        exact ⟨⟨hq a (Or.inl rfl), hq b (Or.inr (Or.inl rfl))⟩, hq c (Or.inr (Or.inr rfl))⟩
    rw [hiff]
  · simp [hrs]

/-- Sort 3 distinct `Fin n` indices into strictly increasing order `a < b < c`. -/
def sort3 {n : ℕ} (q₀ q₁ q₂ : Fin n) : Fin n × Fin n × Fin n :=
  let (x, y) := if q₀.val ≤ q₁.val then (q₀, q₁) else (q₁, q₀)
  if q₂.val ≤ x.val then (q₂, x, y)
  else if q₂.val ≤ y.val then (x, q₂, y)
  else (x, y, q₂)

lemma sort3_spec {n : ℕ} {q₀ q₁ q₂ : Fin n} (h01 : q₀ ≠ q₁) (h02 : q₀ ≠ q₂) (h12 : q₁ ≠ q₂) :
    let (a, b, c) := sort3 q₀ q₁ q₂
    a.val < b.val ∧ b.val < c.val ∧
    ∀ q : Fin n, (q = a ∨ q = b ∨ q = c) ↔ (q = q₀ ∨ q = q₁ ∨ q = q₂) := by
  have h01v : q₀.val ≠ q₁.val := Fin.val_ne_of_ne h01
  have h02v : q₀.val ≠ q₂.val := Fin.val_ne_of_ne h02
  have h12v : q₁.val ≠ q₂.val := Fin.val_ne_of_ne h12
  unfold sort3
  by_cases hle : q₀.val ≤ q₁.val
  · simp only [hle, ↓reduceIte]
    by_cases h20 : q₂.val ≤ q₀.val
    · simp only [h20, ↓reduceIte]; exact ⟨by omega, by omega, fun q => by tauto⟩
    · simp only [h20, ↓reduceIte]
      by_cases h21 : q₂.val ≤ q₁.val
      · simp only [h21, ↓reduceIte]; exact ⟨by omega, by omega, fun q => by tauto⟩
      · simp only [h21, ↓reduceIte]; exact ⟨by omega, by omega, fun q => by tauto⟩
  · simp only [hle, ↓reduceIte]
    by_cases h21 : q₂.val ≤ q₁.val
    · simp only [h21, ↓reduceIte]; exact ⟨by omega, by omega, fun q => by tauto⟩
    · simp only [h21, ↓reduceIte]
      by_cases h20 : q₂.val ≤ q₀.val
      · simp only [h20, ↓reduceIte]; exact ⟨by omega, by omega, fun q => by tauto⟩
      · simp only [h20, ↓reduceIte]; exact ⟨by omega, by omega, fun q => by tauto⟩

/-- **1D Nearest-Neighbor Compilation of ANY `RealGate n`**:
    returns a nonempty list of `(g', col)` pairs of length `≤ 18 * n + 1` where EVERY gate `g'`
    acts strictly within `{col - 1, col, col + 1}`, with exact matrix product `= g.mat`! -/
def compile1DGate {n : ℕ} : RealGate n → List (RealGate n × Fin n)
  | .H q => [(.H q, q)]
  | .CZ q₀ q₁ h01 =>
      let a : Fin n := if q₀.val ≤ q₁.val then q₀ else q₁
      let b : Fin n := if q₀.val ≤ q₁.val then q₁ else q₀
      have hab : a.val < b.val := by
        have hne : q₀.val ≠ q₁.val := Fin.val_ne_of_ne h01
        dsimp only [a, b]; split_ifs <;> omega
      let pairs := adjSwapChain n a.val (b.val - 1 - a.val) (by omega)
      have hne : ∀ p ∈ pairs, p.1 ≠ p.2 := fun p hp => (adjSwapChain_props n a.val _ (by omega)).2.1 p hp |>.1
      let g' : RealGate n := .CZ ⟨b.val - 1, by omega⟩ b (fun h => by have := congrArg Fin.val h; simp at this; omega)
      conjBySwaps pairs hne g' b
  | .CCZ q₀ q₁ q₂ h01 h02 h12 =>
      let abc := sort3 q₀ q₁ q₂
      let a := abc.1; let b := abc.2.1; let c := abc.2.2
      have hord := sort3_spec h01 h02 h12
      have hab : a.val < b.val := hord.1
      have hbc : b.val < c.val := hord.2.1
      let pL := adjSwapChain n a.val (b.val - 1 - a.val) (by omega)
      let pR := adjSwapChainRev n (b.val + 1) (c.val - (b.val + 1)) (by omega)
      let pairs := pL ++ pR
      have hne : ∀ p ∈ pairs, p.1 ≠ p.2 := fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · exact (adjSwapChain_props n a.val _ (by omega)).2.1 p h1 |>.1
        · exact (adjSwapChainRev_props n (b.val + 1) _ (by omega)).2.1 p h2 |>.1
      let g' : RealGate n := .CCZ ⟨b.val - 1, by omega⟩ b ⟨b.val + 1, by omega⟩
        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
        (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
      conjBySwaps pairs hne g' b

theorem compile1DGate_spec {n : ℕ} (g : RealGate n) :
    1 ≤ (compile1DGate g).length ∧
    (compile1DGate g).length ≤ 18 * n + 1 ∧
    (∀ gc ∈ compile1DGate g, ∀ q ∈ gc.1.qubits, q.val ≤ gc.2.val + 1 ∧ gc.2.val ≤ q.val + 1) ∧
    gateListMat ((compile1DGate g).map Prod.fst) = g.mat := by
  have hconj_loc : ∀ (pairs : List (Fin n × Fin n)) (hne : ∀ p ∈ pairs, p.1 ≠ p.2)
      (hadj : ∀ p ∈ pairs, p.2.val = p.1.val + 1) (g' : RealGate n) (col : Fin n)
      (hg' : ∀ q ∈ g'.qubits, q.val ≤ col.val + 1 ∧ col.val ≤ q.val + 1),
      ∀ gc ∈ conjBySwaps pairs hne g' col, ∀ q ∈ gc.1.qubits, q.val ≤ gc.2.val + 1 ∧ gc.2.val ≤ q.val + 1 := by
    intro pairs hne hadj g' col hg' gc hgc q hq
    unfold conjBySwaps at hgc
    simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hgc
    rcases hgc with (h1 | rfl) | h2
    · rcases List.mem_flatMap.mp h1 with ⟨⟨p, hp⟩, _, hgp⟩
      rcases List.mem_map.mp hgp with ⟨g0, hg0, rfl⟩
      have hpadj := hadj p hp
      rcases swapGate9_qubits_sub p.1 p.2 (hne p hp) g0 hg0 q hq with rfl | rfl <;> (dsimp only; omega)
    · exact hg' q hq
    · rcases List.mem_flatMap.mp h2 with ⟨⟨p, hp⟩, _, hgp⟩
      rcases List.mem_map.mp hgp with ⟨g0, hg0, rfl⟩
      have hpadj := hadj p hp
      rcases swapGate9_qubits_sub p.1 p.2 (hne p hp) g0 hg0 q hq with rfl | rfl <;> (dsimp only; omega)
  have hconj_len : ∀ (pairs : List (Fin n × Fin n)) (hne : ∀ p ∈ pairs, p.1 ≠ p.2)
      (g' : RealGate n) (col : Fin n),
      (conjBySwaps pairs hne g' col).length = 18 * pairs.length + 1 := by
    intro pairs hne g' col
    unfold conjBySwaps
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse,
      compileSwapPairs_length]
    omega
  cases g with
  | H q =>
      refine ⟨by simp [compile1DGate], by simp [compile1DGate], ?_, ?_⟩
      · intro gc hgc q0 hq0
        simp only [compile1DGate, List.mem_singleton] at hgc; subst hgc
        simp only [RealGate.qubits, List.mem_singleton] at hq0; subst hq0; dsimp only; omega
      · simp [compile1DGate, gateListMat]
  | CZ q₀ q₁ h01 =>
      dsimp only [compile1DGate]
      set a : Fin n := if q₀.val ≤ q₁.val then q₀ else q₁
      set b : Fin n := if q₀.val ≤ q₁.val then q₁ else q₀
      have hab : a.val < b.val := by
        have hne : q₀.val ≠ q₁.val := Fin.val_ne_of_ne h01
        dsimp only [a, b]; split_ifs <;> omega
      have hprops := adjSwapChain_props n a.val (b.val - 1 - a.val) (by have := b.isLt; omega)
      refine ⟨by rw [hconj_len]; omega, by rw [hconj_len, hprops.1]; have := b.isLt; omega, ?_, ?_⟩
      · refine hconj_loc _ _ (fun p hp => (hprops.2.1 p hp).2) _ b ?_
        intro q hq; simp only [RealGate.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · dsimp only; omega
        · omega
      · rw [conjBySwaps_mat]
        dsimp only [RealGate.permQubits]
        have h1 : swapPairsPerm (adjSwapChain n a.val (b.val - 1 - a.val) (by have := b.isLt; omega)) ⟨b.val - 1, by have := b.isLt; omega⟩ = a := by
          have heq : (⟨a.val + (b.val - 1 - a.val), by have := b.isLt; omega⟩ : Fin n) = ⟨b.val - 1, by have := b.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [← heq, hprops.2.2.1]
        have h2 : swapPairsPerm (adjSwapChain n a.val (b.val - 1 - a.val) (by have := b.isLt; omega)) b = b :=
          hprops.2.2.2 b (Or.inr (by omega))
        refine realGate_CZ_perm_eq _ h01 ?_
        rw [h1, h2]
        dsimp only [a, b]; split_ifs
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
  | CCZ q₀ q₁ q₂ h01 h02 h12 =>
      dsimp only [compile1DGate]
      have hord : (sort3 q₀ q₁ q₂).1.val < (sort3 q₀ q₁ q₂).2.1.val ∧
          (sort3 q₀ q₁ q₂).2.1.val < (sort3 q₀ q₁ q₂).2.2.val ∧
          ∀ q : Fin n, (q = (sort3 q₀ q₁ q₂).1 ∨ q = (sort3 q₀ q₁ q₂).2.1 ∨ q = (sort3 q₀ q₁ q₂).2.2) ↔
            (q = q₀ ∨ q = q₁ ∨ q = q₂) := sort3_spec h01 h02 h12
      set a := (sort3 q₀ q₁ q₂).1
      set b := (sort3 q₀ q₁ q₂).2.1
      set c := (sort3 q₀ q₁ q₂).2.2
      have hab : a.val < b.val := hord.1
      have hbc : b.val < c.val := hord.2.1
      have hpL := adjSwapChain_props n a.val (b.val - 1 - a.val) (by have := b.isLt; omega)
      have hpR := adjSwapChainRev_props n (b.val + 1) (c.val - (b.val + 1)) (by have := c.isLt; omega)
      refine ⟨by rw [hconj_len]; omega, by rw [hconj_len, List.length_append, hpL.1, hpR.1]; have := c.isLt; omega, ?_, ?_⟩
      · refine hconj_loc _ _ (fun p hp => by
          rcases List.mem_append.mp hp with h1 | h2
          · exact (hpL.2.1 p h1).2
          · exact (hpR.2.1 p h2).2) _ b ?_
        intro q hq; simp only [RealGate.qubits, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · dsimp only; omega
        · omega
        · dsimp only; omega
      · rw [conjBySwaps_mat]
        dsimp only [RealGate.permQubits]
        have hperm_app : ∀ l₁ l₂ : List (Fin n × Fin n),
            swapPairsPerm (l₁ ++ l₂) = (swapPairsPerm l₂).trans (swapPairsPerm l₁) := by
          intro l₁ l₂; induction l₁ with
          | nil => simp [swapPairsPerm]
          | cons x tl ih1 => simp [swapPairsPerm, ih1, Equiv.trans_assoc]
        rw [hperm_app]
        have hbm1 : swapPairsPerm (adjSwapChain n a.val (b.val - 1 - a.val) (by have := b.isLt; omega))
            (swapPairsPerm (adjSwapChainRev n (b.val + 1) (c.val - (b.val + 1)) (by have := c.isLt; omega)) ⟨b.val - 1, by have := b.isLt; omega⟩) = a := by
          rw [hpR.2.2.2 ⟨b.val - 1, by have := b.isLt; omega⟩ (Or.inl (by dsimp only; omega))]
          have heq : (⟨a.val + (b.val - 1 - a.val), by have := b.isLt; omega⟩ : Fin n) = ⟨b.val - 1, by have := b.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
          rw [← heq, hpL.2.2.1]
        have hb0 : swapPairsPerm (adjSwapChain n a.val (b.val - 1 - a.val) (by have := b.isLt; omega))
            (swapPairsPerm (adjSwapChainRev n (b.val + 1) (c.val - (b.val + 1)) (by have := c.isLt; omega)) b) = b := by
          rw [hpR.2.2.2 b (Or.inl (by omega)), hpL.2.2.2 b (Or.inr (by omega))]
        have hbp1 : swapPairsPerm (adjSwapChain n a.val (b.val - 1 - a.val) (by have := b.isLt; omega))
            (swapPairsPerm (adjSwapChainRev n (b.val + 1) (c.val - (b.val + 1)) (by have := c.isLt; omega)) ⟨b.val + 1, by have := c.isLt; omega⟩) = c := by
          rw [hpR.2.2.1]
          have heq : (⟨b.val + 1 + (c.val - (b.val + 1)), by have := c.isLt; omega⟩ : Fin n) = c := Fin.ext (by dsimp only; omega)
          rw [heq, hpL.2.2.2 c (Or.inr (by omega))]
        refine realGate_CCZ_perm_eq _ _ _ h01 h02 h12 ?_
        intro q
        simp only [Equiv.trans_apply]
        have h1 : (swapPairsPerm (adjSwapChain n (sort3 q₀ q₁ q₂).1.val ((sort3 q₀ q₁ q₂).2.1.val - 1 - (sort3 q₀ q₁ q₂).1.val) _)
            (swapPairsPerm (adjSwapChainRev n ((sort3 q₀ q₁ q₂).2.1.val + 1) ((sort3 q₀ q₁ q₂).2.2.val - ((sort3 q₀ q₁ q₂).2.1.val + 1)) _)
              ⟨(sort3 q₀ q₁ q₂).2.1.val - 1, _⟩)) = a := hbm1
        have h2 : (swapPairsPerm (adjSwapChain n (sort3 q₀ q₁ q₂).1.val ((sort3 q₀ q₁ q₂).2.1.val - 1 - (sort3 q₀ q₁ q₂).1.val) _)
            (swapPairsPerm (adjSwapChainRev n ((sort3 q₀ q₁ q₂).2.1.val + 1) ((sort3 q₀ q₁ q₂).2.2.val - ((sort3 q₀ q₁ q₂).2.1.val + 1)) _)
              (sort3 q₀ q₁ q₂).2.1)) = b := hb0
        have h3 : (swapPairsPerm (adjSwapChain n (sort3 q₀ q₁ q₂).1.val ((sort3 q₀ q₁ q₂).2.1.val - 1 - (sort3 q₀ q₁ q₂).1.val) _)
            (swapPairsPerm (adjSwapChainRev n ((sort3 q₀ q₁ q₂).2.1.val + 1) ((sort3 q₀ q₁ q₂).2.2.val - ((sort3 q₀ q₁ q₂).2.1.val + 1)) _)
              ⟨(sort3 q₀ q₁ q₂).2.1.val + 1, _⟩)) = c := hbp1
        rw [h1, h2, h3]
        exact hord.2.2 q

/-- Compile an entire `T`-gate circuit `gates : Fin T → RealGate n` into a 1D nearest-neighbor list. -/
def compile1DCircuit {n T : ℕ} (gates : Fin T → RealGate n) : List (RealGate n × Fin n) :=
  (List.finRange T).flatMap fun t => compile1DGate (gates t)

lemma gateListMat_eq_circuitPrefix {n : ℕ} (gs : List (RealGate n)) :
    circuitPrefix (fun i : Fin gs.length => (gs[i.val]).mat) gs.length (le_refl _) = gateListMat gs := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ gs.length),
      circuitPrefix (fun i : Fin gs.length => (gs[i.val]).mat) k hk = gateListMat (gs.take k) := by
    intro k
    induction k with
    | zero => intro _; simp [circuitPrefix, gateListMat]
    | succ k ih =>
        intro hk
        simp only [circuitPrefix]
        rw [ih (by omega)]
        have htake : gs.take (k + 1) = gs.take k ++ [gs[k]] := List.take_succ_eq_append_getElem (by omega)
        rw [htake, gateListMat_append]
        simp [gateListMat]
  simpa using hgen gs.length (le_refl _)

theorem compile1DCircuit_spec {n T : ℕ} (hT : 1 ≤ T) (gates : Fin T → RealGate n) :
    let gs := compile1DCircuit gates
    1 ≤ gs.length ∧
    gs.length ≤ (18 * n + 1) * T ∧
    (∀ gc ∈ gs, ∀ q ∈ gc.1.qubits, q.val ≤ gc.2.val + 1 ∧ gc.2.val ≤ q.val + 1) ∧
    gateListMat (gs.map Prod.fst) = circuitPrefix (fun t => (gates t).mat) T (le_refl _) := by
  dsimp only
  have hlen : ∀ l : List (Fin T),
      l.length ≤ (l.flatMap fun t => compile1DGate (gates t)).length ∧
      (l.flatMap fun t => compile1DGate (gates t)).length ≤ (18 * n + 1) * l.length := by
    intro l; induction l with
    | nil => simp
    | cons t tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hs := compile1DGate_spec (gates t)
        constructor <;> nlinarith
  have hlen_all := hlen (List.finRange T)
  rw [List.length_finRange] at hlen_all
  refine ⟨by have := hlen_all.1; dsimp only [compile1DCircuit]; omega, hlen_all.2, ?_, ?_⟩
  · intro gc hgc q hq
    rcases List.mem_flatMap.mp hgc with ⟨t, _, hmem⟩
    exact (compile1DGate_spec (gates t)).2.2.1 gc hmem q hq
  · have hpref : ∀ (k : ℕ) (hk : k ≤ T),
        gateListMat (((List.finRange T).take k).flatMap (fun t => compile1DGate (gates t)) |>.map Prod.fst) =
        circuitPrefix (fun t => (gates t).mat) k hk := by
      intro k
      induction k with
      | zero => intro _; simp [circuitPrefix, gateListMat]
      | succ k ih =>
          intro hk
          have htk : (List.finRange T).take (k + 1) = (List.finRange T).take k ++ [⟨k, by omega⟩] := by
            have h1 := List.take_succ_eq_append_getElem (l := List.finRange T) (i := k) (by simp; omega)
            simpa using h1
          rw [htk, List.flatMap_append, List.map_append, gateListMat_append, ih (by omega)]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
            (compile1DGate_spec (gates ⟨k, by omega⟩)).2.2.2, circuitPrefix]
    have htakeT : (List.finRange T).take T = List.finRange T := List.take_of_length_le (by simp)
    simpa [compile1DCircuit, htakeT] using hpref T (le_refl T)

/-! ### 3. 2D Space-Time Snake Circuit & Row-Transport Invariant -/

/-- A step gate in the 2D space-time snake: either identity `Id` (0-local) or a `RealGate N` (`≤ 3`-local). -/
inductive SnakeGate (N : ℕ) where
  | Id
  | Real (g : RealGate N)

def SnakeGate.pauliTerms {N : ℕ} : SnakeGate N → PauliXZHam N
  | .Id => [⟨1, [], by simp⟩]
  | .Real g => g.pauliTerms

def SnakeGate.mat {N : ℕ} (g : SnakeGate N) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  pauliXZHamMat g.pauliTerms

def SnakeGate.qubits {N : ℕ} : SnakeGate N → List (Fin N)
  | .Id => []
  | .Real g => g.qubits

lemma SnakeGate.mat_Id {N : ℕ} : (SnakeGate.Id (N := N)).mat = 1 := by
  simp [SnakeGate.mat, SnakeGate.pauliTerms, pauliXZHamMat, PauliXZTerm.toMatrix, pauliOpsMat]

lemma SnakeGate.mat_Real {N : ℕ} (g : RealGate N) : (SnakeGate.Real g).mat = g.mat := rfl

lemma SnakeGate.pauliTerms_length_le {N : ℕ} (g : SnakeGate N) : g.pauliTerms.length ≤ 8 := by
  cases g with
  | Id => simp [SnakeGate.pauliTerms]
  | Real g => exact g.pauliTerms_length_le

lemma SnakeGate.pauliTerms_ops_le {N : ℕ} (g : SnakeGate N) : ∀ t ∈ g.pauliTerms, t.ops.length ≤ 3 := by
  cases g with
  | Id => intro t ht; simp [SnakeGate.pauliTerms] at ht; subst ht; simp
  | Real g => exact g.pauliTerms_ops_le

lemma SnakeGate.pauliTerms_qubits_sub {N : ℕ} (g : SnakeGate N) :
    ∀ t ∈ g.pauliTerms, ∀ q ∈ t.ops.map Prod.fst, q ∈ g.qubits := by
  cases g with
  | Id => intro t ht q hq; simp [SnakeGate.pauliTerms] at ht; subst ht; simp at hq
  | Real g =>
      cases g <;> intro t ht q hq <;>
        simp only [SnakeGate.pauliTerms, RealGate.pauliTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
      · rcases ht with rfl | rfl <;> simp [SnakeGate.qubits, RealGate.qubits] at hq ⊢ <;> exact hq
      · rcases ht with rfl | rfl | rfl | rfl <;> simp [SnakeGate.qubits, RealGate.qubits] at hq ⊢ <;> tauto
      · rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [SnakeGate.qubits, RealGate.qubits] at hq ⊢ <;> tauto

lemma SnakeGate.pauliNorm_le {N : ℕ} (g : SnakeGate N) : pauliHamNorm g.pauliTerms ≤ 3 := by
  have hsq2 : (Real.sqrt 2)⁻¹ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact inv_le_one_of_one_le₀ h1
  have hsq2_nn : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  cases g with
  | Id => norm_num [pauliHamNorm, SnakeGate.pauliTerms]
  | Real g =>
      cases g <;> simp only [pauliHamNorm, SnakeGate.pauliTerms, RealGate.pauliTerms,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      · rw [abs_of_nonneg hsq2_nn]; linarith
      · norm_num
      · norm_num

lemma SnakeGate.mat_isHermitian {N : ℕ} (g : SnakeGate N) : g.mat.IsHermitian :=
  pauliXZHamMat_isHermitian g.pauliTerms

lemma SnakeGate.mat_sq {N : ℕ} (g : SnakeGate N) : g.mat * g.mat = 1 := by
  cases g with
  | Id => rw [SnakeGate.mat_Id, Matrix.one_mul]
  | Real g => exact g.mat_sq

lemma SnakeGate.mat_unitary {N : ℕ} (g : SnakeGate N) : g.matᴴ * g.mat = 1 ∧ g.mat * g.matᴴ = 1 := by
  rw [g.mat_isHermitian.eq]; exact ⟨g.mat_sq, g.mat_sq⟩

/-- If `q ∉ g.qubits`, then `g.mat` commutes with `|1⟩⟨1|_q`! -/
lemma SnakeGate.comm_P1_of_not_mem {N : ℕ} (g : SnakeGate N) {q : Fin N} (hq : q ∉ g.qubits) :
    g.mat * embedOp (singleEmb N q) matP1 = embedOp (singleEmb N q) matP1 * g.mat := by
  have hterm : ∀ t ∈ g.pauliTerms,
      t.toMatrix * embedOp (singleEmb N q) matP1 = embedOp (singleEmb N q) matP1 * t.toMatrix := by
    intro t ht
    have hq_not : q ∉ t.ops.map Prod.fst := fun hm => hq (g.pauliTerms_qubits_sub t ht q hm)
    unfold PauliXZTerm.toMatrix
    rw [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    have hops : ∀ ops : List (Fin N × PauliXZ), q ∉ ops.map Prod.fst →
        pauliOpsMat ops * embedOp (singleEmb N q) matP1 = embedOp (singleEmb N q) matP1 * pauliOpsMat ops := by
      intro ops hq_not
      induction ops with
      | nil => simp [pauliOpsMat]
      | cons hd tl ih =>
          simp only [List.map_cons, List.mem_cons, not_or] at hq_not
          simp only [pauliOpsMat]
          have hhd : embedOp (singleEmb N hd.1) (pauliXZMat hd.2) * embedOp (singleEmb N q) matP1 =
              embedOp (singleEmb N q) matP1 * embedOp (singleEmb N hd.1) (pauliXZMat hd.2) :=
            embedOp_comm_disjoint _ _ (fun _ _ h => hq_not.1 (by simpa [singleEmb_apply] using h.symm)) _ _
          calc embedOp (singleEmb N hd.1) (pauliXZMat hd.2) * pauliOpsMat tl * embedOp (singleEmb N q) matP1
              = embedOp (singleEmb N hd.1) (pauliXZMat hd.2) * (pauliOpsMat tl * embedOp (singleEmb N q) matP1) := by
                  rw [Matrix.mul_assoc]
            _ = embedOp (singleEmb N hd.1) (pauliXZMat hd.2) * (embedOp (singleEmb N q) matP1 * pauliOpsMat tl) := by
                  rw [ih hq_not.2]
            _ = (embedOp (singleEmb N hd.1) (pauliXZMat hd.2) * embedOp (singleEmb N q) matP1) * pauliOpsMat tl := by
                  rw [← Matrix.mul_assoc]
            _ = embedOp (singleEmb N q) matP1 * (embedOp (singleEmb N hd.1) (pauliXZMat hd.2) * pauliOpsMat tl) := by
                  rw [hhd, Matrix.mul_assoc]
    exact hops t.ops hq_not
  unfold SnakeGate.mat pauliXZHamMat
  have hlist : ∀ L : PauliXZHam N, (∀ t ∈ L, t.toMatrix * embedOp (singleEmb N q) matP1 =
      embedOp (singleEmb N q) matP1 * t.toMatrix) →
      (L.map PauliXZTerm.toMatrix).sum * embedOp (singleEmb N q) matP1 =
      embedOp (singleEmb N q) matP1 * (L.map PauliXZTerm.toMatrix).sum := by
    intro L hL; induction L with
    | nil => simp
    | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons, add_mul, mul_add, hL a (List.mem_cons_self ..),
          ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
  exact hlist g.pauliTerms hterm

/-- Data qubit index `(r, i)` in the `n × (L₁ + 1)` 2D space-time grid: `r * n + i`. -/
def dataIdx {n L₁ : ℕ} (r : Fin (L₁ + 1)) (i : Fin n) : Fin (n * (L₁ + 1)) :=
  ⟨r.val * n + i.val, by
    calc r.val * n + i.val < r.val * n + n := by omega
      _ = (r.val + 1) * n := by ring
      _ = n * (r.val + 1) := mul_comm _ _
      _ ≤ n * (L₁ + 1) := Nat.mul_le_mul_left n (by omega)⟩

lemma dataIdx_inj {n L₁ : ℕ} {r₁ r₂ : Fin (L₁ + 1)} {i₁ i₂ : Fin n}
    (h : dataIdx r₁ i₁ = dataIdx r₂ i₂) : r₁ = r₂ ∧ i₁ = i₂ := by
  have hv : r₁.val * n + i₁.val = r₂.val * n + i₂.val := congrArg Fin.val h
  have hi1 := i₁.isLt; have hi2 := i₂.isLt
  have hn : 0 < n := by omega
  have hr : r₁.val = r₂.val := by
    have h1 := congrArg (· / n) hv
    rw [mul_comm r₁.val n, mul_comm r₂.val n, Nat.mul_add_div hn, Nat.mul_add_div hn,
        Nat.div_eq_of_lt hi1, Nat.div_eq_of_lt hi2] at h1
    omega
  exact ⟨Fin.ext hr, Fin.ext (by rw [hr] at hv; omega)⟩

/-- Lift a `RealGate n` to act on row `r` of the `n × (L₁ + 1)` data grid. -/
def liftRowGate {n L₁ : ℕ} (r : Fin (L₁ + 1)) : RealGate n → RealGate (n * (L₁ + 1))
  | .H q => .H (dataIdx r q)
  | .CZ q₀ q₁ h01 => .CZ (dataIdx r q₀) (dataIdx r q₁) (fun h => h01 (dataIdx_inj h).2)
  | .CCZ q₀ q₁ q₂ h01 h02 h12 =>
      .CCZ (dataIdx r q₀) (dataIdx r q₁) (dataIdx r q₂)
        (fun h => h01 (dataIdx_inj h).2) (fun h => h02 (dataIdx_inj h).2) (fun h => h12 (dataIdx_inj h).2)

/-- A single step in the 2D space-time snake circuit. -/
structure SnakeStep (n L₁ : ℕ) where
  cell : Fin (L₁ + 1) × Fin n
  slot : Fin 15
  gate : SnakeGate (n * (L₁ + 1))
  jitAnc : Option (Fin (n * (L₁ + 1)))

/-- Phase 0 steps: scan row `0` from `n - 1` down to `0` checking original ancillas `anc`. -/
def snakePhase0 (n L₁ : ℕ) (anc : List (Fin n)) : List (SnakeStep n L₁) :=
  (List.finRange n).reverse.map fun i =>
    { cell := (0, i)
      slot := 0
      gate := .Id
      jitAnc := if i ∈ anc then some (dataIdx 0 i) else none }

/-- Layer `r` forward pass: scan row `r` from `0` to `n - 1`, applying `gates1D r` at its anchor column. -/
def snakeForward {n L₁ : ℕ} (gates1D : Fin L₁ → RealGate n × Fin n) (r : Fin L₁) :
    List (SnakeStep n L₁) :=
  (List.finRange n).map fun i =>
    { cell := (⟨r.val, by omega⟩, i)
      slot := 1
      gate := if i = (gates1D r).2 then .Real (liftRowGate ⟨r.val, by omega⟩ (gates1D r).1) else .Id
      jitAnc := none }

/-- Layer `r` backward pass: scan from `n - 1` down to `0`, JIT-checking `(r + 1, i)` and SWAPping
    `(r, i) ↔ (r + 1, i)` via `swapGate9` (10 steps per column)! -/
def snakeBackward (n L₁ : ℕ) (r : Fin L₁) : List (SnakeStep n L₁) :=
  (List.finRange n).reverse.flatMap fun i =>
    let r0 : Fin (L₁ + 1) := ⟨r.val, by omega⟩
    let r1 : Fin (L₁ + 1) := ⟨r.val + 1, by omega⟩
    let u := dataIdx r0 i
    let v := dataIdx r1 i
    have huv : u ≠ v := fun h => by have := (dataIdx_inj h).1; simp [r0, r1] at this
    let sg := swapGate9 u v huv
    let chkStep : SnakeStep n L₁ :=
      { cell := (r0, i), slot := 2, gate := .Id, jitAnc := some v }
    let swSteps : List (SnakeStep n L₁) :=
      (List.finRange 9).map fun k =>
        { cell := (r0, i)
          slot := ⟨3 + k.val, by omega⟩
          gate := .Real (sg[k.val]'(by simp [sg, swapGate9_length]))
          jitAnc := none }
    chkStep :: swSteps

/-- Final pass along row `L₁`: scan from `0` to `out`, landing on `(L₁, out)`! -/
def snakeFinal (n L₁ : ℕ) (out : Fin n) : List (SnakeStep n L₁) :=
  (List.finRange (out.val + 1)).map fun k =>
    { cell := (⟨L₁, by omega⟩, ⟨k.val, by omega⟩)
      slot := 12
      gate := .Id
      jitAnc := none }

/-- Full 2D space-time snake schedule of length `T_snake = n + 11 * n * L₁ + (out + 1)`. -/
def buildSnakeSteps {n L₁ : ℕ} (gates1D : Fin L₁ → RealGate n × Fin n)
    (anc : List (Fin n)) (out : Fin n) : List (SnakeStep n L₁) :=
  snakePhase0 n L₁ anc ++
  ((List.finRange L₁).flatMap fun r => snakeForward gates1D r ++ snakeBackward n L₁ r) ++
  snakeFinal n L₁ out

lemma buildSnakeSteps_length {n L₁ : ℕ} (gates1D : Fin L₁ → RealGate n × Fin n)
    (anc : List (Fin n)) (out : Fin n) :
    (buildSnakeSteps gates1D anc out).length = n + 11 * n * L₁ + (out.val + 1) := by
  have h0 : (snakePhase0 n L₁ anc).length = n := by simp [snakePhase0]
  have hf : ∀ r : Fin L₁, (snakeForward gates1D r).length = n := fun r => by simp [snakeForward]
  have hb : ∀ r : Fin L₁, (snakeBackward n L₁ r).length = 10 * n := fun r => by
    unfold snakeBackward
    have hgen : ∀ l : List (Fin n),
        (l.flatMap fun i =>
          let r0 : Fin (L₁ + 1) := ⟨r.val, by omega⟩
          let r1 : Fin (L₁ + 1) := ⟨r.val + 1, by omega⟩
          let u := dataIdx r0 i
          let v := dataIdx r1 i
          have huv : u ≠ v := fun h => by have := (dataIdx_inj h).1; simp [r0, r1] at this
          let sg := swapGate9 u v huv
          ({ cell := (r0, i), slot := 2, gate := .Id, jitAnc := some v } : SnakeStep n L₁) ::
          (List.finRange 9).map fun k =>
            { cell := (r0, i), slot := ⟨3 + k.val, by omega⟩,
              gate := .Real (sg[k.val]'(by simp [sg, swapGate9_length])), jitAnc := none }).length =
        10 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih => simp [List.flatMap_cons, ih]; omega
    rw [hgen, List.length_reverse, List.length_finRange]
  have hlay : ∀ l : List (Fin L₁),
      (l.flatMap fun r => snakeForward gates1D r ++ snakeBackward n L₁ r).length = 11 * n * l.length := by
    intro l; induction l with
    | nil => simp
    | cons a tl ih =>
        simp only [List.flatMap_cons, List.length_append, hf a, hb a, ih, List.length_cons]
        ring
  have hfin : (snakeFinal n L₁ out).length = out.val + 1 := by simp [snakeFinal]
  unfold buildSnakeSteps
  rw [List.length_append, List.length_append, h0, hlay (List.finRange L₁), List.length_finRange, hfin]

/-- Exact row embedding `rowEmb r : ℂ^{2^n} → ℂ^{2^{n * (L₁ + 1)}}`:
    places `n`-qubit basis state `d` in row `r` and `0` in every other row! -/
def rowEmb (n L₁ : ℕ) (r : Fin (L₁ + 1)) :
    Matrix (Fin (2 ^ (n * (L₁ + 1)))) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun x d => if x.val = d.val * 2 ^ (r.val * n) then 1 else 0

lemma rowEmb_code_lt {n L₁ : ℕ} (r : Fin (L₁ + 1)) (d : Fin (2 ^ n)) :
    d.val * 2 ^ (r.val * n) < 2 ^ (n * (L₁ + 1)) := by
  calc d.val * 2 ^ (r.val * n)
      < 2 ^ n * 2 ^ (r.val * n) := Nat.mul_lt_mul_of_pos_right d.isLt (Nat.two_pow_pos _)
    _ = 2 ^ (n + r.val * n) := (pow_add 2 n (r.val * n)).symm
    _ = 2 ^ (n * (r.val + 1)) := by congr 1; ring
    _ ≤ 2 ^ (n * (L₁ + 1)) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left n (by omega))

lemma rowEmb_isometry (n L₁ : ℕ) (r : Fin (L₁ + 1)) :
    (rowEmb n L₁ r)ᴴ * rowEmb n L₁ r = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  let x0 : Fin (2 ^ (n * (L₁ + 1))) := ⟨a.val * 2 ^ (r.val * n), rowEmb_code_lt r a⟩
  rw [Finset.sum_eq_single x0]
  · simp only [conjTranspose_apply, rowEmb, Matrix.of_apply, x0, ↓reduceIte, star_one, one_mul]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : a.val * 2 ^ (r.val * n) ≠ b.val * 2 ^ (r.val * n) := fun h =>
        hab (Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h))
      simp [hab, hne]
  · intro x _ hx
    have hne : x.val ≠ a.val * 2 ^ (r.val * n) := fun h => hx (Fin.ext h)
    simp [rowEmb, hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma rowEmb_testBit {n L₁ : ℕ} (r r' : Fin (L₁ + 1)) (i : Fin n) (d : Fin (2 ^ n)) :
    (d.val * 2 ^ (r.val * n)).testBit (dataIdx r' i).val =
      if r' = r then d.val.testBit i.val else false := by
  dsimp only [dataIdx]
  rw [mul_comm, Nat.testBit_two_pow_mul]
  by_cases hrr : r' = r
  · subst hrr
    have hge : r'.val * n ≤ r'.val * n + i.val := by omega
    have hsub : r'.val * n + i.val - r'.val * n = i.val := by omega
    simp [hge, hsub]
  · rw [if_neg hrr]
    by_cases hle : r.val * n ≤ r'.val * n + i.val
    · have hgt : r.val < r'.val := by
        have hne : r'.val ≠ r.val := Fin.val_ne_of_ne hrr
        have := i.isLt
        by_contra hnot
        have h1 : r'.val + 1 ≤ r.val := by omega
        have h2 : (r'.val + 1) * n ≤ r.val * n := Nat.mul_le_mul_right n h1
        have h3 : (r'.val + 1) * n = r'.val * n + n := by ring
        omega
      have hge_n : n ≤ r'.val * n + i.val - r.val * n := by
        have h1 : r.val + 1 ≤ r'.val := by omega
        have h2 : (r.val + 1) * n ≤ r'.val * n := Nat.mul_le_mul_right n h1
        have h3 : (r.val + 1) * n = r.val * n + n := by ring
        omega
      simp [hle, testBit_lt_two_pow d.isLt hge_n]
    · simp [hle]

/-- Exact intertwining: `liftRowGate r g` on `rowEmb r` equals `rowEmb r * g.mat`! -/
lemma liftRowGate_mul_rowEmb {n L₁ : ℕ} (r : Fin (L₁ + 1)) (g : RealGate n) :
    (liftRowGate r g).mat * rowEmb n L₁ r = rowEmb n L₁ r * g.mat := by
  have hZ : ∀ q : Fin n, σZ (n * (L₁ + 1)) (dataIdx r q) * rowEmb n L₁ r = rowEmb n L₁ r * σZ n q := by
    intro q; ext x d
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single x, Finset.sum_eq_single d]
    · simp only [σZ_apply_eq, rowEmb, Matrix.of_apply, ↓reduceIte]
      by_cases hx : x.val = d.val * 2 ^ (r.val * n)
      · simp [hx, rowEmb_testBit]
      · simp [hx]
    · intro k _ hk; rw [σZ_apply_eq]; simp [hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro k _ hk; rw [σZ_apply_eq]; simp [Ne.symm hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hX : ∀ q : Fin n, σX (n * (L₁ + 1)) (dataIdx r q) * rowEmb n L₁ r = rowEmb n L₁ r * σX n q := by
    intro q; ext x d
    let xd : Fin (2 ^ (n * (L₁ + 1))) := ⟨d.val * 2 ^ (r.val * n), rowEmb_code_lt r d⟩
    rw [Matrix.mul_apply, Finset.sum_eq_single xd]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (bitFlip n q d)]
      · simp only [σX_apply_eq, rowEmb, Matrix.of_apply, xd, ↓reduceIte, mul_one, one_mul]
        have hbf_eq : (bitFlip (n * (L₁ + 1)) (dataIdx r q) xd).val =
            (bitFlip n q d).val * 2 ^ (r.val * n) := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [bitFlip_testBit, mul_comm (bitFlip n q d).val, Nat.testBit_two_pow_mul]
          dsimp only [xd]
          rw [mul_comm d.val, Nat.testBit_two_pow_mul]
          by_cases hle : r.val * n ≤ k
          · have hge : k ≥ r.val * n := hle
            simp only [hge, decide_true, Bool.true_and, bitFlip_testBit, dataIdx]
            have hiff : k = r.val * n + q.val ↔ k - r.val * n = q.val := by omega
            by_cases hq : k - r.val * n = q.val
            · rw [if_pos (hiff.mpr hq), if_pos hq]
            · rw [if_neg (fun h => hq (hiff.mp h)), if_neg hq]
          · have hng : ¬(k ≥ r.val * n) := hle
            have hne : k ≠ (dataIdx r q).val := by dsimp only [dataIdx]; omega
            simp [hng, hne]
        by_cases hx : x.val = (bitFlip n q d).val * 2 ^ (r.val * n)
        · rw [if_pos (Fin.ext (hx.trans hbf_eq.symm)), if_pos hx]
        · rw [if_neg (fun h => hx ((congrArg Fin.val h).trans hbf_eq)), if_neg hx]
      · intro k _ hk; rw [σX_apply_eq]; simp [hk]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro k _ hk
      have hne : k.val ≠ d.val * 2 ^ (r.val * n) := fun h => hk (Fin.ext h)
      simp [rowEmb, hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  cases g with
  | H q =>
      simp only [liftRowGate, realGate_H_mat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hX, hZ]
  | CZ q₀ q₁ h01 =>
      simp only [liftRowGate, realGate_CZ_mat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hZ]
      have h2 : σZ (n * (L₁ + 1)) (dataIdx r q₀) * σZ (n * (L₁ + 1)) (dataIdx r q₁) * rowEmb n L₁ r =
          rowEmb n L₁ r * (σZ n q₀ * σZ n q₁) := by
        rw [Matrix.mul_assoc, hZ, ← Matrix.mul_assoc, hZ, Matrix.mul_assoc]
      rw [h2]
  | CCZ q₀ q₁ q₂ h01 h02 h12 =>
      have hCCZ : ∀ {m : ℕ} (u v w : Fin m) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w),
          (RealGate.CCZ u v w huv huw hvw).mat =
            ((3 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) +
            ((1 / 4 : ℝ) : ℂ) • σZ m u + ((1 / 4 : ℝ) : ℂ) • σZ m v + ((1 / 4 : ℝ) : ℂ) • σZ m w +
            ((-(1 / 4) : ℝ) : ℂ) • (σZ m u * σZ m v) +
            ((-(1 / 4) : ℝ) : ℂ) • (σZ m u * σZ m w) +
            ((-(1 / 4) : ℝ) : ℂ) • (σZ m v * σZ m w) +
            ((1 / 4 : ℝ) : ℂ) • (σZ m u * (σZ m v * σZ m w)) := by
        intro m u v w huv huw hvw
        simp only [RealGate.mat, RealGate.pauliTerms, pauliXZHamMat, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, PauliXZTerm.toMatrix, pauliOpsMat, pauliXZMat,
          Matrix.mul_one, embedOp_singleEmb_matZ2_eq_σZ]; abel
      simp only [liftRowGate, hCCZ, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hZ]
      have h2 : ∀ u v : Fin n, σZ (n * (L₁ + 1)) (dataIdx r u) * σZ (n * (L₁ + 1)) (dataIdx r v) * rowEmb n L₁ r =
          rowEmb n L₁ r * (σZ n u * σZ n v) := fun u v => by
        rw [Matrix.mul_assoc, hZ, ← Matrix.mul_assoc, hZ, Matrix.mul_assoc]
      have h3 : σZ (n * (L₁ + 1)) (dataIdx r q₀) *
          (σZ (n * (L₁ + 1)) (dataIdx r q₁) * σZ (n * (L₁ + 1)) (dataIdx r q₂)) * rowEmb n L₁ r =
          rowEmb n L₁ r * (σZ n q₀ * (σZ n q₁ * σZ n q₂)) := by
        rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, hZ, Matrix.mul_assoc]
      rw [h2, h2, h2, h3]

/-- Product of `SnakeStep` gates (applied left-to-right). -/
def snakeStepsMat {n L₁ : ℕ} : List (SnakeStep n L₁) → Matrix (Fin (2 ^ (n * (L₁ + 1)))) (Fin (2 ^ (n * (L₁ + 1)))) ℂ
  | [] => 1
  | s :: rest => snakeStepsMat rest * s.gate.mat

lemma snakeStepsMat_append {n L₁ : ℕ} (l₁ l₂ : List (SnakeStep n L₁)) :
    snakeStepsMat (l₁ ++ l₂) = snakeStepsMat l₂ * snakeStepsMat l₁ := by
  induction l₁ with
  | nil => simp [snakeStepsMat]
  | cons s tl ih => simp only [List.cons_append, snakeStepsMat, ih, Matrix.mul_assoc]

lemma snakeStepsMat_eq_circuitPrefix {n L₁ : ℕ} (steps : List (SnakeStep n L₁)) :
    circuitPrefix (fun i : Fin steps.length => (steps[i.val]).gate.mat) steps.length (le_refl _) =
      snakeStepsMat steps := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ steps.length),
      circuitPrefix (fun i : Fin steps.length => (steps[i.val]).gate.mat) k hk =
        snakeStepsMat (steps.take k) := by
    intro k; induction k with
    | zero => intro _; simp [circuitPrefix, snakeStepsMat]
    | succ k ih =>
        intro hk
        simp only [circuitPrefix, ih (by omega)]
        rw [List.take_succ_eq_append_getElem (by omega), snakeStepsMat_append]
        simp [snakeStepsMat]
  simpa using hgen steps.length (le_refl _)

/-- **Exact Row-Transport Theorem**:
    `snakeStepsMat (buildSnakeSteps gates1D anc out) * rowEmb 0 = rowEmb L₁ * U_1D`! -/
theorem snake_circuit_simulates_1D {n L₁ : ℕ} (gates1D : Fin L₁ → RealGate n × Fin n)
    (anc : List (Fin n)) (out : Fin n) :
    snakeStepsMat (buildSnakeSteps gates1D anc out) * rowEmb n L₁ 0 =
      rowEmb n L₁ ⟨L₁, by omega⟩ * circuitPrefix (fun r => (gates1D r).1.mat) L₁ (le_refl _) := by
  have hId_list : ∀ l : List (SnakeStep n L₁), (∀ s ∈ l, s.gate = .Id) → snakeStepsMat l = 1 := by
    intro l hl; induction l with
    | nil => rfl
    | cons a tl ih =>
        simp only [snakeStepsMat, hl a (List.mem_cons_self ..), SnakeGate.mat_Id, Matrix.mul_one]
        exact ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
  have hP0 : snakeStepsMat (snakePhase0 n L₁ anc) = 1 :=
    hId_list _ fun s hs => by rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; rfl
  have hFin : snakeStepsMat (snakeFinal n L₁ out) = 1 :=
    hId_list _ fun s hs => by rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; rfl
  have hFwd : ∀ r : Fin L₁, snakeStepsMat (snakeForward gates1D r) =
      (liftRowGate ⟨r.val, by omega⟩ (gates1D r).1).mat := by
    intro r
    unfold snakeForward
    have hr : r.val < L₁ + 1 := by omega
    have hgen : ∀ l : List (Fin n), l.Nodup →
        snakeStepsMat (l.map fun i =>
          ({ cell := (⟨r.val, hr⟩, i), slot := 1,
             gate := if i = (gates1D r).2 then .Real (liftRowGate ⟨r.val, hr⟩ (gates1D r).1) else .Id,
             jitAnc := none } : SnakeStep n L₁)) =
        if (gates1D r).2 ∈ l then (liftRowGate ⟨r.val, hr⟩ (gates1D r).1).mat else 1 := by
      intro l hnd; induction l with
      | nil => simp [snakeStepsMat]
      | cons a tl ih =>
          rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_tl⟩
          simp only [List.map_cons, snakeStepsMat, ih hnd_tl, List.mem_cons]
          by_cases hac : a = (gates1D r).2
          · subst hac; simp [ha_not, SnakeGate.mat_Real]
          · have hne : (gates1D r).2 ≠ a := Ne.symm hac
            simp [hac, hne, SnakeGate.mat_Id]
    simpa [List.mem_finRange] using hgen (List.finRange n) (List.nodup_finRange n)
  have hBwd : ∀ r : Fin L₁,
      snakeStepsMat (snakeBackward n L₁ r) * rowEmb n L₁ ⟨r.val, by omega⟩ =
        rowEmb n L₁ ⟨r.val + 1, by omega⟩ := by
    intro r
    let r0 : Fin (L₁ + 1) := ⟨r.val, by omega⟩
    let r1 : Fin (L₁ + 1) := ⟨r.val + 1, by omega⟩
    -- Each column `i` in `snakeBackward` applies `swapOp (dataIdx r0 i) (dataIdx r1 i)`:
    have hcol : ∀ i : Fin n,
        let u := dataIdx r0 i
        let v := dataIdx r1 i
        have huv : u ≠ v := fun h => by have := (dataIdx_inj h).1; simp [r0, r1] at this
        let sg := swapGate9 u v huv
        snakeStepsMat (({ cell := (r0, i), slot := 2, gate := .Id, jitAnc := some v } : SnakeStep n L₁) ::
          (List.finRange 9).map fun k =>
            { cell := (r0, i), slot := ⟨3 + k.val, by omega⟩,
              gate := .Real (sg[k.val]'(by simp [sg, swapGate9_length])), jitAnc := none }) =
          swapOp (n * (L₁ + 1)) u v := by
      intro i
      dsimp only [snakeStepsMat]
      rw [SnakeGate.mat_Id, Matrix.mul_one]
      rw [show List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide]
      have huv' : dataIdx r0 i ≠ dataIdx r1 i := fun h => by have := (dataIdx_inj h).1; simp [r0, r1] at this
      rw [← swapGate9_mat_eq_swapOp _ _ huv']
      simp [swapGate9, snakeStepsMat, gateListMat, SnakeGate.mat_Real]
    -- Product of `swapOp (dataIdx r0 i) (dataIdx r1 i)` over all `i ∈ l` swaps bits `i ∈ l` between rows `r0` and `r1`!
    have hprod : ∀ l : List (Fin n), l.Nodup →
        ∀ (x : Fin (2 ^ (n * (L₁ + 1)))) (d : Fin (2 ^ n)),
        (snakeStepsMat (l.flatMap fun i =>
          let u := dataIdx r0 i
          let v := dataIdx r1 i
          have huv : u ≠ v := fun h => by have := (dataIdx_inj h).1; simp [r0, r1] at this
          let sg := swapGate9 u v huv
          ({ cell := (r0, i), slot := 2, gate := .Id, jitAnc := some v } : SnakeStep n L₁) ::
          (List.finRange 9).map fun k =>
            { cell := (r0, i), slot := ⟨3 + k.val, by omega⟩,
              gate := .Real (sg[k.val]'(by simp [sg, swapGate9_length])), jitAnc := none }) *
          rowEmb n L₁ r0) x d =
        if ∀ (rr : Fin (L₁ + 1)) (j : Fin n),
            x.val.testBit (dataIdx rr j).val =
              if (rr = r1 ∧ j ∈ l) ∨ (rr = r0 ∧ j ∉ l) then d.val.testBit j.val else false
        then 1 else 0 := by
      intro l hnd
      induction l with
      | nil =>
          intro x d
          simp only [List.flatMap_nil, snakeStepsMat, Matrix.one_mul, rowEmb, Matrix.of_apply,
            List.not_mem_nil, and_false, not_false_eq_true, and_true, false_or]
          have hiff : x.val = d.val * 2 ^ (r0.val * n) ↔
              ∀ (rr : Fin (L₁ + 1)) (j : Fin n),
                x.val.testBit (dataIdx rr j).val = if rr = r0 then d.val.testBit j.val else false := by
            constructor
            · intro hx rr j; rw [hx, rowEmb_testBit]
            · intro hbits
              apply Nat.eq_of_testBit_eq; intro k
              by_cases hk : k < n * (L₁ + 1)
              · have hn : 0 < n := by
                  rcases Nat.eq_zero_or_pos n with rfl | hpos
                  · simp at hk
                  · exact hpos
                let rr : Fin (L₁ + 1) := ⟨k / n, Nat.div_lt_of_lt_mul hk⟩
                let j : Fin n := ⟨k % n, Nat.mod_lt k hn⟩
                have hkeq : (dataIdx rr j).val = k := by
                  dsimp only [dataIdx, rr, j]; rw [mul_comm (k / n) n]; exact Nat.div_add_mod k n
                rw [← hkeq, hbits rr j, rowEmb_testBit]
              · rw [testBit_lt_two_pow x.isLt (by omega),
                    testBit_lt_two_pow (rowEmb_code_lt r0 d) (by omega)]
          by_cases hx : x.val = d.val * 2 ^ (r0.val * n)
          · rw [if_pos hx, if_pos (hiff.mp hx)]
          · rw [if_neg hx, if_neg (fun h => hx (hiff.mpr h))]
      | cons a tl ih =>
          rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_tl⟩
          intro x d
          rw [List.flatMap_cons, snakeStepsMat_append, Matrix.mul_assoc]
          -- Note: `snakeStepsMat (cons a tl) = snakeStepsMat tl * swapOp u_a v_a`!
          -- Wait: `snakeStepsMat` applies `a` FIRST and `tl` SECOND, so `swapOp (dataIdx r0 a) (dataIdx r1 a)` is on the RIGHT!
          -- Better: rewrite using `swapOp` on the LEFT of `rowEmb`, OR induct from the right?
          -- Wait: ALL `swapOp (dataIdx r0 i) (dataIdx r1 i)` for distinct `i` COMMUTE with each other!
          -- Let's commute `swapOp (dataIdx r0 a) (dataIdx r1 a)` to the LEFT!
          have hcomm_swap : ∀ (m : List (Fin n)), a ∉ m →
              snakeStepsMat (m.flatMap fun i =>
                let u := dataIdx r0 i
                let v := dataIdx r1 i
                have huv : u ≠ v := fun h => by have := (dataIdx_inj h).1; simp [r0, r1] at this
                let sg := swapGate9 u v huv
                ({ cell := (r0, i), slot := 2, gate := .Id, jitAnc := some v } : SnakeStep n L₁) ::
                (List.finRange 9).map fun k =>
                  { cell := (r0, i), slot := ⟨3 + k.val, by omega⟩,
                    gate := .Real (sg[k.val]'(by simp [sg, swapGate9_length])), jitAnc := none }) *
              swapOp (n * (L₁ + 1)) (dataIdx r0 a) (dataIdx r1 a) =
              swapOp (n * (L₁ + 1)) (dataIdx r0 a) (dataIdx r1 a) *
              snakeStepsMat (m.flatMap fun i =>
                let u := dataIdx r0 i
                let v := dataIdx r1 i
                have huv : u ≠ v := fun h => by have := (dataIdx_inj h).1; simp [r0, r1] at this
                let sg := swapGate9 u v huv
                ({ cell := (r0, i), slot := 2, gate := .Id, jitAnc := some v } : SnakeStep n L₁) ::
                (List.finRange 9).map fun k =>
                  { cell := (r0, i), slot := ⟨3 + k.val, by omega⟩,
                    gate := .Real (sg[k.val]'(by simp [sg, swapGate9_length])), jitAnc := none }) := by
            intro m hm; induction m with
            | nil => simp [snakeStepsMat]
            | cons b m' ihm =>
                simp only [List.mem_cons, not_or] at hm
                rw [List.flatMap_cons, snakeStepsMat_append, hcol b]
                have hdisj : swapOp (n * (L₁ + 1)) (dataIdx r0 b) (dataIdx r1 b) *
                    swapOp (n * (L₁ + 1)) (dataIdx r0 a) (dataIdx r1 a) =
                    swapOp (n * (L₁ + 1)) (dataIdx r0 a) (dataIdx r1 a) *
                    swapOp (n * (L₁ + 1)) (dataIdx r0 b) (dataIdx r1 b) := by
                  have hne_ba : b ≠ a := Ne.symm hm.1
                  have hne1 : dataIdx r0 b ≠ dataIdx r0 a := fun h => hne_ba (dataIdx_inj h).2
                  have hne2 : dataIdx r0 b ≠ dataIdx r1 a := fun h => hne_ba (dataIdx_inj h).2
                  have hne3 : dataIdx r1 b ≠ dataIdx r0 a := fun h => hne_ba (dataIdx_inj h).2
                  have hne4 : dataIdx r1 b ≠ dataIdx r1 a := fun h => hne_ba (dataIdx_inj h).2
                  ext p q
                  rw [Matrix.mul_apply, Finset.sum_eq_single (bitSwap (n * (L₁ + 1)) (dataIdx r0 a) (dataIdx r1 a) q),
                      Matrix.mul_apply, Finset.sum_eq_single (bitSwap (n * (L₁ + 1)) (dataIdx r0 b) (dataIdx r1 b) q)]
                  · simp only [swapOp, Matrix.of_apply, ↓reduceIte, mul_one]
                    have hcomm_bs : bitSwap (n * (L₁ + 1)) (dataIdx r0 b) (dataIdx r1 b)
                        (bitSwap (n * (L₁ + 1)) (dataIdx r0 a) (dataIdx r1 a) q) =
                        bitSwap (n * (L₁ + 1)) (dataIdx r0 a) (dataIdx r1 a)
                        (bitSwap (n * (L₁ + 1)) (dataIdx r0 b) (dataIdx r1 b) q) := by
                      apply fin_two_pow_ext; intro k
                      rw [bitSwap_testBit_equiv, bitSwap_testBit_equiv, bitSwap_testBit_equiv, bitSwap_testBit_equiv]
                      have hsw_comm : Equiv.swap (dataIdx r0 a) (dataIdx r1 a)
                          (Equiv.swap (dataIdx r0 b) (dataIdx r1 b) k) =
                          Equiv.swap (dataIdx r0 b) (dataIdx r1 b)
                          (Equiv.swap (dataIdx r0 a) (dataIdx r1 a) k) := by
                        by_cases h1 : k = dataIdx r0 a
                        · subst h1; simp [Equiv.swap_apply_of_ne_of_ne hne1.symm hne3.symm,
                            Equiv.swap_apply_of_ne_of_ne hne2.symm hne4.symm]
                        · by_cases h2 : k = dataIdx r1 a
                          · subst h2; simp [Equiv.swap_apply_of_ne_of_ne hne2.symm hne4.symm,
                              Equiv.swap_apply_of_ne_of_ne hne1.symm hne3.symm]
                          · by_cases h3 : k = dataIdx r0 b
                            · subst h3; simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2,
                                Equiv.swap_apply_of_ne_of_ne hne3 hne4]
                            · by_cases h4 : k = dataIdx r1 b
                              · subst h4; simp [Equiv.swap_apply_of_ne_of_ne hne3 hne4,
                                  Equiv.swap_apply_of_ne_of_ne hne1 hne2]
                              · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
                      rw [hsw_comm]
                    rw [hcomm_bs]
                  · intro k _ hk; simp [swapOp, hk]
                  · intro h0; exact (h0 (Finset.mem_univ _)).elim
                  · intro k _ hk; simp [swapOp, hk]
                  · intro h0; exact (h0 (Finset.mem_univ _)).elim
                calc snakeStepsMat (m'.flatMap _) * swapOp (n * (L₁ + 1)) (dataIdx r0 b) (dataIdx r1 b) *
                      swapOp (n * (L₁ + 1)) (dataIdx r0 a) (dataIdx r1 a)
                    = snakeStepsMat (m'.flatMap _) * (swapOp (n * (L₁ + 1)) (dataIdx r0 b) (dataIdx r1 b) *
                      swapOp (n * (L₁ + 1)) (dataIdx r0 a) (dataIdx r1 a)) := Matrix.mul_assoc _ _ _
                  _ = snakeStepsMat (m'.flatMap _) * (swapOp (n * (L₁ + 1)) (dataIdx r0 a) (dataIdx r1 a) *
                      swapOp (n * (L₁ + 1)) (dataIdx r0 b) (dataIdx r1 b)) := by rw [hdisj]
                  _ = (snakeStepsMat (m'.flatMap _) * swapOp (n * (L₁ + 1)) (dataIdx r0 a) (dataIdx r1 a)) *
                      swapOp (n * (L₁ + 1)) (dataIdx r0 b) (dataIdx r1 b) := (Matrix.mul_assoc _ _ _).symm
                  _ = (swapOp (n * (L₁ + 1)) (dataIdx r0 a) (dataIdx r1 a) * snakeStepsMat (m'.flatMap _)) *
                      swapOp (n * (L₁ + 1)) (dataIdx r0 b) (dataIdx r1 b) := by rw [ihm hm.2]
                  _ = swapOp (n * (L₁ + 1)) (dataIdx r0 a) (dataIdx r1 a) *
                      (snakeStepsMat (m'.flatMap _) * swapOp (n * (L₁ + 1)) (dataIdx r0 b) (dataIdx r1 b)) := Matrix.mul_assoc _ _ _
          rw [hcol a, ← Matrix.mul_assoc, hcomm_swap tl ha_not, Matrix.mul_assoc]
          rw [Matrix.mul_apply, Finset.sum_eq_single (bitSwap (n * (L₁ + 1)) (dataIdx r0 a) (dataIdx r1 a) x)]
          · simp only [swapOp, Matrix.of_apply, bitSwap_bitSwap, ↓reduceIte, one_mul]
            rw [ih hnd_tl]
            have hsw_bit : ∀ (rr : Fin (L₁ + 1)) (j : Fin n),
                (bitSwap (n * (L₁ + 1)) (dataIdx r0 a) (dataIdx r1 a) x).val.testBit (dataIdx rr j).val =
                x.val.testBit (Equiv.swap (dataIdx r0 a) (dataIdx r1 a) (dataIdx rr j)).val := fun rr j =>
              bitSwap_testBit_equiv (dataIdx r0 a) (dataIdx r1 a) x (dataIdx rr j)
            have hr01 : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; simp [r0, r1] at this
            have hiff :
                (∀ (rr : Fin (L₁ + 1)) (j : Fin n),
                  (bitSwap (n * (L₁ + 1)) (dataIdx r0 a) (dataIdx r1 a) x).val.testBit (dataIdx rr j).val =
                    if (rr = r1 ∧ j ∈ tl) ∨ (rr = r0 ∧ j ∉ tl) then d.val.testBit j.val else false) ↔
                (∀ (rr : Fin (L₁ + 1)) (j : Fin n),
                  x.val.testBit (dataIdx rr j).val =
                    if (rr = r1 ∧ j ∈ a :: tl) ∨ (rr = r0 ∧ j ∉ a :: tl) then d.val.testBit j.val else false) := by
              constructor
              · intro H rr j
                by_cases hja : j = a
                · subst hja
                  by_cases hr1 : rr = r1
                  · subst hr1
                    have h := H r0 j; rw [hsw_bit, Equiv.swap_apply_left] at h
                    simpa [ha_not, hr01, hr01.symm] using h
                  · by_cases hr0 : rr = r0
                    · subst hr0
                      have h := H r1 j; rw [hsw_bit, Equiv.swap_apply_right] at h
                      simpa [ha_not, hr01, hr01.symm] using h
                    · have h := H rr j; rw [hsw_bit] at h
                      have hne0 : dataIdx rr j ≠ dataIdx r0 j := fun e => hr0 (dataIdx_inj e).1
                      have hne1 : dataIdx rr j ≠ dataIdx r1 j := fun e => hr1 (dataIdx_inj e).1
                      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1] at h
                      simpa [hr0, hr1] using h
                · have h := H rr j; rw [hsw_bit] at h
                  have hne0 : dataIdx rr j ≠ dataIdx r0 a := fun e => hja (dataIdx_inj e).2
                  have hne1 : dataIdx rr j ≠ dataIdx r1 a := fun e => hja (dataIdx_inj e).2
                  rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1] at h
                  simpa [hja] using h
              · intro H rr j
                rw [hsw_bit]
                by_cases hja : j = a
                · subst hja
                  by_cases hr0 : rr = r0
                  · subst hr0; rw [Equiv.swap_apply_left]; simpa [ha_not, hr01, hr01.symm] using H r1 j
                  · by_cases hr1 : rr = r1
                    · subst hr1; rw [Equiv.swap_apply_right]; simpa [ha_not, hr01, hr01.symm] using H r0 j
                    · have hne0 : dataIdx rr j ≠ dataIdx r0 j := fun e => hr0 (dataIdx_inj e).1
                      have hne1 : dataIdx rr j ≠ dataIdx r1 j := fun e => hr1 (dataIdx_inj e).1
                      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
                      simpa [hr0, hr1] using H rr j
                · have hne0 : dataIdx rr j ≠ dataIdx r0 a := fun e => hja (dataIdx_inj e).2
                  have hne1 : dataIdx rr j ≠ dataIdx r1 a := fun e => hja (dataIdx_inj e).2
                  rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
                  simpa [hja] using H rr j
            by_cases hcond : ∀ (rr : Fin (L₁ + 1)) (j : Fin n),
                x.val.testBit (dataIdx rr j).val =
                  if (rr = r1 ∧ j ∈ a :: tl) ∨ (rr = r0 ∧ j ∉ a :: tl) then d.val.testBit j.val else false
            · rw [if_pos (hiff.mpr hcond), if_pos hcond]
            · rw [if_neg (fun h => hcond (hiff.mp h)), if_neg hcond]
          · intro k _ hk
            have hne : x ≠ bitSwap (n * (L₁ + 1)) (dataIdx r0 a) (dataIdx r1 a) k := fun h =>
              hk (by rw [h, bitSwap_bitSwap])
            simp [swapOp, hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
    ext x d
    unfold snakeBackward
    rw [hprod (List.finRange n).reverse (List.nodup_reverse.mpr (List.nodup_finRange n)) x d]
    simp only [List.mem_reverse, List.mem_finRange, and_true, not_true_eq_false, and_false, or_false]
    simp only [rowEmb, Matrix.of_apply]
    have hiff : (∀ (rr : Fin (L₁ + 1)) (j : Fin n),
        x.val.testBit (dataIdx rr j).val = if rr = r1 then d.val.testBit j.val else false) ↔
        x.val = d.val * 2 ^ (r1.val * n) := by
      constructor
      · intro hbits
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < n * (L₁ + 1)
        · have hn : 0 < n := by
            rcases Nat.eq_zero_or_pos n with rfl | hp
            · simp at hk
            · exact hp
          let rr : Fin (L₁ + 1) := ⟨k / n, Nat.div_lt_of_lt_mul hk⟩
          let j : Fin n := ⟨k % n, Nat.mod_lt k hn⟩
          have hkeq : (dataIdx rr j).val = k := by
            dsimp only [dataIdx, rr, j]; rw [mul_comm (k / n) n]; exact Nat.div_add_mod k n
          rw [← hkeq, hbits rr j, rowEmb_testBit]
        · rw [testBit_lt_two_pow x.isLt (by omega), testBit_lt_two_pow (rowEmb_code_lt r1 d) (by omega)]
      · intro hx rr j; rw [hx, rowEmb_testBit]
    by_cases hx : x.val = d.val * 2 ^ (r1.val * n)
    · rw [if_pos (hiff.mpr hx), if_pos hx]
    · rw [if_neg (fun h => hx (hiff.mp h)), if_neg hx]
  -- Compose all layers `r = 0 .. L₁ - 1` by induction!
  have hlayers : ∀ (k : ℕ) (hk : k ≤ L₁),
      snakeStepsMat (((List.finRange L₁).take k).flatMap fun r => snakeForward gates1D r ++ snakeBackward n L₁ r) *
        rowEmb n L₁ 0 =
      rowEmb n L₁ ⟨k, by omega⟩ * circuitPrefix (fun r => (gates1D r).1.mat) k hk := by
    intro k; induction k with
    | zero => intro _; simp [snakeStepsMat, circuitPrefix]
    | succ k ih =>
        intro hk
        have htk : (List.finRange L₁).take (k + 1) = (List.finRange L₁).take k ++ [⟨k, by omega⟩] := by
          have h1 := List.take_succ_eq_append_getElem (l := List.finRange L₁) (i := k) (by simp; omega)
          simpa using h1
        rw [htk, List.flatMap_append, snakeStepsMat_append, Matrix.mul_assoc, ih (by omega)]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, snakeStepsMat_append,
          hFwd ⟨k, by omega⟩, circuitPrefix]
        calc (snakeStepsMat (snakeBackward n L₁ ⟨k, by omega⟩) *
              (liftRowGate (L₁ := L₁) ⟨k, by omega⟩ (gates1D ⟨k, by omega⟩).1).mat) *
              (rowEmb n L₁ ⟨k, by omega⟩ * circuitPrefix (fun r => (gates1D r).1.mat) k (by omega))
            = snakeStepsMat (snakeBackward n L₁ ⟨k, by omega⟩) *
              (((liftRowGate (L₁ := L₁) ⟨k, by omega⟩ (gates1D ⟨k, by omega⟩).1).mat * rowEmb n L₁ ⟨k, by omega⟩) *
              circuitPrefix (fun r => (gates1D r).1.mat) k (by omega)) := by simp only [Matrix.mul_assoc]
          _ = snakeStepsMat (snakeBackward n L₁ ⟨k, by omega⟩) *
              ((rowEmb n L₁ ⟨k, by omega⟩ * (gates1D ⟨k, by omega⟩).1.mat) *
              circuitPrefix (fun r => (gates1D r).1.mat) k (by omega)) := by rw [liftRowGate_mul_rowEmb]
          _ = (snakeStepsMat (snakeBackward n L₁ ⟨k, by omega⟩) * rowEmb n L₁ ⟨k, by omega⟩) *
              ((gates1D ⟨k, by omega⟩).1.mat * circuitPrefix (fun r => (gates1D r).1.mat) k (by omega)) := by
                simp only [Matrix.mul_assoc]
          _ = rowEmb n L₁ ⟨k + 1, by omega⟩ *
              ((gates1D ⟨k, by omega⟩).1.mat * circuitPrefix (fun r => (gates1D r).1.mat) k (by omega)) := by
                rw [hBwd ⟨k, by omega⟩]
  unfold buildSnakeSteps
  rw [snakeStepsMat_append, snakeStepsMat_append, hFin, hP0, Matrix.one_mul, Matrix.mul_one]
  have htakeL : (List.finRange L₁).take L₁ = List.finRange L₁ := List.take_of_length_le (by simp)
  simpa [htakeL] using hlayers L₁ (le_refl L₁)

/-! ### 4. Weighted JIT Feynman–Kitaev Energy: Completeness & Soundness (`J = 2, α = 1/2`) -/

/-- The list of all `(ancilla_qubit, check_step)` pairs emitted by `steps : List (SnakeStep n L₁)`. -/
def snakeJitChecks {n L₁ : ℕ} (steps : List (SnakeStep n L₁)) :
    List (Fin (n * (L₁ + 1)) × Fin (steps.length + 1)) :=
  (List.finRange steps.length).filterMap fun s =>
    match (steps[s.val]).jitAnc with
    | some q => some (q, ⟨s.val, by omega⟩)
    | none => none

/-- Weighted JIT Feynman–Kitaev energy on `(T_s + 1) × 2^{M_data}` history space with
    quadratic propagation weight `W_prop = 2 * (T_s + 1)^2`! -/
def snakeJitEnergy {N T_s : ℕ} (U : Fin T_s → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)
    (checks : List (Fin N × Fin (T_s + 1))) (out : Fin N)
    (Φ : Fin (T_s + 1) → Fin (2 ^ N) → ℂ) : ℝ :=
  (checks.map fun qs => (star (Φ qs.2) ⬝ᵥ (embedOp (singleEmb N qs.1) matP1 *ᵥ Φ qs.2)).re).sum +
  (2 * ((T_s : ℝ) + 1) ^ 2) * fkPropEnergy U Φ +
  (star (Φ ⟨T_s, by omega⟩) ⬝ᵥ (outProjector out *ᵥ Φ ⟨T_s, by omega⟩)).re

/-- **UNCONDITIONAL WEIGHTED JIT COMPLETENESS (`≤ 1 / (144 * (T_s + 1))`)**:
    If every `(q, s) ∈ checks` is untouched before step `s` (commutes with `circuitPrefix U s`),
    and `ψ` has `‖ψ‖² = 1`, `ancProjector (checks.map Prod.fst) *ᵥ ψ = 0`, and
    `⟨U_tot ψ, P_out U_tot ψ⟩ ≤ 1 / 144`, then the standard history state has
    `snakeJitEnergy ≤ 1 / (144 * (T_s + 1))`! -/
theorem snake_jit_completeness {N T_s : ℕ} (U : Fin T_s → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)
    (hU : ∀ t, (U t)ᴴ * U t = 1 ∧ U t * (U t)ᴴ = 1)
    (checks : List (Fin N × Fin (T_s + 1)))
    (hcomm : ∀ qs ∈ checks, ∀ k : Fin T_s, k.val < qs.2.val →
      U k * embedOp (singleEmb N qs.1) matP1 = embedOp (singleEmb N qs.1) matP1 * U k)
    (out : Fin N) {ψ : Fin (2 ^ N) → ℂ} (hψ1 : vNormSq ψ = 1)
    (hψin : ancProjector (checks.map Prod.fst) *ᵥ ψ = 0)
    {ε_acc : ℝ}
    (hψout : (star (circuitPrefix U T_s (le_refl _) *ᵥ ψ) ⬝ᵥ
      (outProjector out *ᵥ (circuitPrefix U T_s (le_refl _) *ᵥ ψ))).re ≤ ε_acc) :
    ∃ Φ : Fin (T_s + 1) → Fin (2 ^ N) → ℂ,
      fkNormSq Φ = 1 ∧ snakeJitEnergy U checks out Φ ≤ ε_acc / ((T_s : ℝ) + 1) := by
  have hcomm_pref : ∀ qs ∈ checks,
      circuitPrefix U qs.2.val (by omega) * embedOp (singleEmb N qs.1) matP1 =
      embedOp (singleEmb N qs.1) matP1 * circuitPrefix U qs.2.val (by omega) := by
    intro qs hqs
    have hgen : ∀ (k : ℕ) (hk : k ≤ qs.2.val),
        circuitPrefix U k (by omega) * embedOp (singleEmb N qs.1) matP1 =
        embedOp (singleEmb N qs.1) matP1 * circuitPrefix U k (by omega) := by
      intro k; induction k with
      | zero => intro _; simp [circuitPrefix]
      | succ k ih =>
          intro hk
          simp only [circuitPrefix, Matrix.mul_assoc]
          rw [ih (by omega), ← Matrix.mul_assoc, hcomm qs hqs ⟨k, by omega⟩ (by dsimp only; omega), Matrix.mul_assoc]
    exact hgen qs.2.val (le_refl _)
  -- Standard history state `Φ t = (1 / √(T_s + 1)) • (circuitPrefix U t *ᵥ ψ)`!
  let c : ℂ := ((Real.sqrt ((T_s : ℝ) + 1))⁻¹ : ℝ)
  let Φ : Fin (T_s + 1) → Fin (2 ^ N) → ℂ := fun t => c • (circuitPrefix U t.val (by omega) *ᵥ ψ)
  have hT_pos : (0 : ℝ) < (T_s : ℝ) + 1 := by positivity
  have hc_sq : Complex.normSq c = ((T_s : ℝ) + 1)⁻¹ := by
    dsimp only [c]; rw [Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt hT_pos.le]
  have hnorm_t : ∀ t : Fin (T_s + 1), vNormSq (Φ t) = ((T_s : ℝ) + 1)⁻¹ := fun t => by
    have h1 : vNormSq (Φ t) = Complex.normSq c * vNormSq (circuitPrefix U t.val (by omega) *ᵥ ψ) := by
      unfold vNormSq; simp only [Φ, Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]
    have hunit : vNormSq (circuitPrefix U t.val (by omega) *ᵥ ψ) = vNormSq ψ := by
      rw [vNormSq_eq_re_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
          (circuitPrefix_unitary U hU t.val (by omega)).1, one_mulVec, ← vNormSq_eq_re_dot]
    rw [h1, hc_sq, hunit, hψ1, mul_one]
  have hΦ1 : fkNormSq Φ = 1 := by
    unfold fkNormSq
    simp_rw [hnorm_t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; exact mul_inv_cancel₀ hT_pos.ne'
  have hprop0 : fkPropEnergy U Φ = 0 := by
    unfold fkPropEnergy
    have h0 : ∀ t : Fin T_s, vNormSq (Φ ⟨t.val + 1, by omega⟩ - U t *ᵥ Φ ⟨t.val, by omega⟩) = 0 := fun t => by
      have heq : Φ ⟨t.val + 1, by omega⟩ = U t *ᵥ Φ ⟨t.val, by omega⟩ := by
        dsimp only [Φ]; rw [mulVec_smul, mulVec_mulVec]; rfl
      rw [heq, sub_self]; simp [vNormSq]
    simp [h0]
  have hjit0 : (checks.map fun qs => (star (Φ qs.2) ⬝ᵥ (embedOp (singleEmb N qs.1) matP1 *ᵥ Φ qs.2)).re).sum = 0 := by
    have hzero : ∀ qs ∈ checks, embedOp (singleEmb N qs.1) matP1 *ᵥ Φ qs.2 = 0 := by
      intro qs hqs
      have hPq_ψ : embedOp (singleEmb N qs.1) matP1 *ᵥ ψ = 0 := by
        ext x
        rw [mulVec, dotProduct, Finset.sum_eq_single x, embedOp_singleEmb_matP1_apply]
        · simp only [true_and, Pi.zero_apply]
          split_ifs with htb
          · have hmem : qs.1 ∈ checks.map Prod.fst := List.mem_map.mpr ⟨qs, hqs, rfl⟩
            have h0 := congr_fun hψin x
            simp only [ancProjector, mulVec_diagonal, Pi.zero_apply] at h0
            have hex : ∃ a ∈ checks.map Prod.fst, x.val.testBit a.val = true := ⟨qs.1, hmem, htb⟩
            simp [hex] at h0; simpa using h0 qs.1 qs.2 hqs htb
          · simp
        · intro k _ hk; rw [embedOp_singleEmb_matP1_apply]; simp [Ne.symm hk]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      dsimp only [Φ]
      rw [mulVec_smul, mulVec_mulVec, ← hcomm_pref qs hqs, ← mulVec_mulVec, hPq_ψ, mulVec_zero, smul_zero]
    have hgen : ∀ l : List (Fin N × Fin (T_s + 1)), (∀ qs ∈ l, embedOp (singleEmb N qs.1) matP1 *ᵥ Φ qs.2 = 0) →
        (l.map fun qs => (star (Φ qs.2) ⬝ᵥ (embedOp (singleEmb N qs.1) matP1 *ᵥ Φ qs.2)).re).sum = 0 := by
      intro l hl; induction l with
      | nil => simp
      | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, hl a (List.mem_cons_self ..), dotProduct_zero,
            Complex.zero_re, zero_add]
          exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact hgen checks hzero
  have hout_eq : (star (Φ ⟨T_s, by omega⟩) ⬝ᵥ (outProjector out *ᵥ Φ ⟨T_s, by omega⟩)).re =
      ((T_s : ℝ) + 1)⁻¹ * (star (circuitPrefix U T_s (le_refl _) *ᵥ ψ) ⬝ᵥ
        (outProjector out *ᵥ (circuitPrefix U T_s (le_refl _) *ᵥ ψ))).re := by
    dsimp only [Φ]
    rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc]
    have hsc : star c * c = ((((T_s : ℝ) + 1)⁻¹ : ℝ) : ℂ) := by
      dsimp only [c]; rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq,
        inv_pow, Real.sq_sqrt hT_pos.le]
    rw [hsc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine ⟨Φ, hΦ1, ?_⟩
  unfold snakeJitEnergy
  rw [hjit0, hprop0, mul_zero, zero_add, zero_add, hout_eq, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hψout (inv_nonneg.mpr hT_pos.le)

/-- **UNCONDITIONAL WEIGHTED JIT SOUNDNESS (`≥ 1 / (12 * (T_s + 1))`)** via `J = 2, α = 1/2`! -/
theorem snake_jit_soundness {N T_s : ℕ} (hT : 1 ≤ T_s)
    (U : Fin T_s → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)
    (hU : ∀ t, (U t)ᴴ * U t = 1 ∧ U t * (U t)ᴴ = 1)
    (checks : List (Fin N × Fin (T_s + 1)))
    (hchecks_lt : ∀ qs ∈ checks, qs.2.val < T_s)
    (hchecks_nodup : (checks.map Prod.snd).Nodup)
    (hcomm : ∀ qs ∈ checks, ∀ k : Fin T_s, k.val < qs.2.val →
      U k * embedOp (singleEmb N qs.1) matP1 = embedOp (singleEmb N qs.1) matP1 * U k)
    (out : Fin N)
    (hno : ∀ w : Fin (2 ^ N) → ℂ, ancProjector (checks.map Prod.fst) *ᵥ w = 0 →
      (1 / 2 : ℝ) * vNormSq w ≤
        (star (circuitPrefix U T_s (le_refl _) *ᵥ w) ⬝ᵥ
          (outProjector out *ᵥ (circuitPrefix U T_s (le_refl _) *ᵥ w))).re)
    (Φ : Fin (T_s + 1) → Fin (2 ^ N) → ℂ) :
    (1 / (12 * ((T_s : ℝ) + 1))) * fkNormSq Φ ≤ snakeJitEnergy U checks out Φ := by
  have hcomm_pref : ∀ qs ∈ checks,
      circuitPrefix U qs.2.val (by omega) * embedOp (singleEmb N qs.1) matP1 =
      embedOp (singleEmb N qs.1) matP1 * circuitPrefix U qs.2.val (by omega) := by
    intro qs hqs
    have hgen : ∀ (k : ℕ) (hk : k ≤ qs.2.val),
        circuitPrefix U k (by omega) * embedOp (singleEmb N qs.1) matP1 =
        embedOp (singleEmb N qs.1) matP1 * circuitPrefix U k (by omega) := by
      intro k; induction k with
      | zero => intro _; simp [circuitPrefix]
      | succ k ih =>
          intro hk
          simp only [circuitPrefix, Matrix.mul_assoc]
          rw [ih (by omega), ← Matrix.mul_assoc, hcomm qs hqs ⟨k, by omega⟩ (by dsimp only; omega), Matrix.mul_assoc]
    exact hgen qs.2.val (le_refl _)
  -- Step 1: Unwind `Ψ t = (circuitPrefix U t)ᴴ *ᵥ Φ t` and decompose `Ψ t = avg + δ t`!
  let Ψ : Fin (T_s + 1) → Fin (2 ^ N) → ℂ := fun t => (circuitPrefix U t.val (by omega))ᴴ *ᵥ Φ t
  let Uf := circuitPrefix U T_s (le_refl _)
  have hT1_pos : (0 : ℝ) < (T_s : ℝ) + 1 := by positivity
  let avg : Fin (2 ^ N) → ℂ := fun i => (((T_s : ℝ) + 1 : ℂ)⁻¹) * ∑ t : Fin (T_s + 1), Ψ t i
  let δ : Fin (T_s + 1) → Fin (2 ^ N) → ℂ := fun t i => Ψ t i - avg i
  have hΨ_split : ∀ t : Fin (T_s + 1), Ψ t = avg + δ t := fun t => by ext i; simp [δ]
  have hδ_sum0 : ∀ i : Fin (2 ^ N), ∑ t : Fin (T_s + 1), δ t i = 0 := fun i => by
    simp only [δ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, avg]
    have hne : ((T_s : ℝ) + 1 : ℂ) ≠ 0 := by exact_mod_cast hT1_pos.ne'
    have hcast : ((T_s + 1 : ℕ) : ℂ) = ((T_s : ℝ) + 1 : ℂ) := by push_cast; ring
    rw [hcast, ← mul_assoc, mul_inv_cancel₀ hne, one_mul, sub_self]
  have hfkNorm : fkNormSq Ψ = fkNormSq Φ := by
    unfold fkNormSq
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [Ψ]
    rw [vNormSq_eq_re_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_conjTranspose,
        (circuitPrefix_unitary U hU t.val (by omega)).2, one_mulVec, ← vNormSq_eq_re_dot]
  have hnorm_orth : fkNormSq Ψ = ((T_s : ℝ) + 1) * vNormSq avg + fkNormSq δ := by
    unfold fkNormSq vNormSq
    rw [Finset.sum_comm, Finset.mul_sum]
    conv_rhs => rw [add_comm, Finset.sum_comm, add_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∀ t : Fin (T_s + 1), Complex.normSq (Ψ t i) =
        Complex.normSq (avg i) + Complex.normSq (δ t i) +
        2 * ((avg i).re * (δ t i).re + (avg i).im * (δ t i).im) := fun t => by
      have hs : Ψ t i = avg i + δ t i := congr_fun (hΨ_split t) i
      rw [hs]; simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hre0 : ∑ t : Fin (T_s + 1), (δ t i).re = 0 := by rw [← Complex.re_sum, hδ_sum0 i]; simp
    have him0 : ∑ t : Fin (T_s + 1), (δ t i).im = 0 := by rw [← Complex.im_sum, hδ_sum0 i]; simp
    have hcross : ∑ t : Fin (T_s + 1), ((avg i).re * (δ t i).re + (avg i).im * (δ t i).im) = 0 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hre0, him0]; ring
    rw [hcross, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  -- Step 2: Weighted clock-Laplacian lower bound: `(2 * (T_s + 1)^2) * fkPropEnergy U Φ ≥ 2 * fkNormSq δ`!
  have hprop_lo : 2 * fkNormSq δ ≤ (2 * ((T_s : ℝ) + 1) ^ 2) * fkPropEnergy U Φ := by
    have hprop_unwind : fkPropEnergy U Φ =
        (1 / 2 : ℝ) * ∑ t : Fin T_s, vNormSq (Ψ ⟨t.val + 1, by omega⟩ - Ψ ⟨t.val, by omega⟩) := by
      unfold fkPropEnergy; congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have hdiff : Ψ ⟨t.val + 1, by omega⟩ - Ψ ⟨t.val, by omega⟩ =
          (circuitPrefix U (t.val + 1) (by omega))ᴴ *ᵥ (Φ ⟨t.val + 1, by omega⟩ - U t *ᵥ Φ ⟨t.val, by omega⟩) := by
        dsimp only [Ψ]
        rw [mulVec_sub, mulVec_mulVec]
        congr 1
        simp only [circuitPrefix, conjTranspose_mul, Matrix.mul_assoc]
        rw [show (⟨t.val, by omega⟩ : Fin T_s) = t from Fin.ext rfl, (hU t).1, Matrix.mul_one]
      symm
      rw [hdiff, vNormSq_eq_re_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
          conjTranspose_conjTranspose, (circuitPrefix_unitary U hU (t.val + 1) (by omega)).2,
          one_mulVec, ← vNormSq_eq_re_dot]
    have hpoinc : (1 / ((T_s : ℝ) + 1) ^ 2) * fkNormSq δ ≤ fkPropEnergy U Φ := by
      rw [hprop_unwind]
      unfold fkNormSq vNormSq
      rw [Finset.sum_comm, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hgap := clock_laplacian_gap hT (fun t => δ t i) (hδ_sum0 i)
      have hrew : ∑ t : Fin T_s, Complex.normSq ((Ψ ⟨t.val + 1, by omega⟩ - Ψ ⟨t.val, by omega⟩) i) =
          ∑ t : Fin T_s, Complex.normSq (δ ⟨t.val + 1, by omega⟩ i - δ ⟨t.val, by omega⟩ i) :=
        Finset.sum_congr rfl fun t _ => by simp only [Pi.sub_apply, δ]; ring_nf
      rw [hrew]
      have hhalf : (1 / ((T_s : ℝ) + 1) ^ 2) * ∑ t : Fin (T_s + 1), Complex.normSq (δ t i) =
          (1 / 2 : ℝ) * ((2 / ((T_s : ℝ) + 1) ^ 2) * ∑ t : Fin (T_s + 1), Complex.normSq (δ t i)) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hpoinc (show (0 : ℝ) ≤ 2 * ((T_s : ℝ) + 1) ^ 2 by positivity)
    have hcancel : (2 * ((T_s : ℝ) + 1) ^ 2) * ((1 / ((T_s : ℝ) + 1) ^ 2) * fkNormSq δ) = 2 * fkNormSq δ := by
      field_simp [hT1_pos.ne']
    linarith
  -- Step 3: Universal AM-GM (`α = 1/2`): `(1/2) ⟨avg, H avg⟩ - ‖δ t‖² ≤ ⟨Ψ t, H Ψ t⟩`!
  have hquad_lo : ∀ (H : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ), H.IsHermitian →
      (∀ w, 0 ≤ (star w ⬝ᵥ (H *ᵥ w)).re) → (∀ w, (star w ⬝ᵥ (H *ᵥ w)).re ≤ vNormSq w) →
      ∀ (t : Fin (T_s + 1)),
        (1 / 2 : ℝ) * (star avg ⬝ᵥ (H *ᵥ avg)).re - vNormSq (δ t) ≤
        (star (Ψ t) ⬝ᵥ (H *ᵥ Ψ t)).re := by
    intro H hHh hHpsd hHle t
    have hsym : (star (δ t) ⬝ᵥ (H *ᵥ avg)).re = (star avg ⬝ᵥ (H *ᵥ δ t)).re := by
      have h1 : star (δ t) ⬝ᵥ (H *ᵥ avg) = star (star avg ⬝ᵥ (H *ᵥ δ t)) := by
        have hconj : star (star avg ⬝ᵥ (H *ᵥ δ t)) = star (H *ᵥ δ t) ⬝ᵥ avg := by
          simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hconj, star_mulVec, hHh.eq, dotProduct_mulVec]
      rw [h1, RCLike.star_def, Complex.conj_re]
    have hexp : (star (Ψ t) ⬝ᵥ (H *ᵥ Ψ t)).re =
        (star avg ⬝ᵥ (H *ᵥ avg)).re + 2 * (star avg ⬝ᵥ (H *ᵥ δ t)).re +
        (star (δ t) ⬝ᵥ (H *ᵥ δ t)).re := by
      rw [hΨ_split t, mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add]
      simp only [Complex.add_re, hsym]; ring
    have ham := psd_quadratic_am_gm H hHh hHpsd avg (δ t) (by norm_num : (0 : ℝ) < 1 / 2)
    have hle := hHle (δ t)
    linarith
  -- Step 4: Apply `hquad_lo` to every JIT check `(q, s) ∈ checks` and to `Pout'` at `T_s`!
  have hP1_quad : ∀ (qs : Fin N × Fin (T_s + 1)), qs ∈ checks →
      (star (Φ qs.2) ⬝ᵥ (embedOp (singleEmb N qs.1) matP1 *ᵥ Φ qs.2)).re =
      (star (Ψ qs.2) ⬝ᵥ (embedOp (singleEmb N qs.1) matP1 *ᵥ Ψ qs.2)).re := by
    intro qs hqs
    have hΦ_eq : Φ qs.2 = circuitPrefix U qs.2.val (by omega) *ᵥ Ψ qs.2 := by
      dsimp only [Ψ]; rw [mulVec_mulVec, (circuitPrefix_unitary U hU qs.2.val (by omega)).2, one_mulVec]
    conv_lhs => rw [hΦ_eq]
    have h1 : star (circuitPrefix U qs.2.val (by omega) *ᵥ Ψ qs.2) ⬝ᵥ
        (embedOp (singleEmb N qs.1) matP1 *ᵥ (circuitPrefix U qs.2.val (by omega) *ᵥ Ψ qs.2)) =
        star (Ψ qs.2) ⬝ᵥ (embedOp (singleEmb N qs.1) matP1 *ᵥ Ψ qs.2) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
          Matrix.mul_assoc, ← hcomm_pref qs hqs, ← Matrix.mul_assoc, (circuitPrefix_unitary U hU qs.2.val (by omega)).1,
          Matrix.one_mul]
    rw [h1]
  have hjit_lo :
      (1 / 2 : ℝ) * (star avg ⬝ᵥ (localAncPenalty (checks.map Prod.fst) *ᵥ avg)).re -
        (checks.map fun qs => vNormSq (δ qs.2)).sum ≤
      (checks.map fun qs => (star (Φ qs.2) ⬝ᵥ (embedOp (singleEmb N qs.1) matP1 *ᵥ Φ qs.2)).re).sum := by
    have hgen : ∀ l : List (Fin N × Fin (T_s + 1)), (∀ qs ∈ l, qs ∈ checks) →
        (1 / 2 : ℝ) * (star avg ⬝ᵥ (localAncPenalty (l.map Prod.fst) *ᵥ avg)).re -
          (l.map fun qs => vNormSq (δ qs.2)).sum ≤
        (l.map fun qs => (star (Φ qs.2) ⬝ᵥ (embedOp (singleEmb N qs.1) matP1 *ᵥ Φ qs.2)).re).sum := by
      intro l hl; induction l with
      | nil => simp [localAncPenalty]
      | cons qs tl ih =>
          have hqs := hl qs (List.mem_cons_self ..)
          have htl := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          have hloc : localAncPenalty ((qs :: tl).map Prod.fst) =
              embedOp (singleEmb N qs.1) matP1 + localAncPenalty (tl.map Prod.fst) := by
            simp [localAncPenalty]
          simp only [List.map_cons, List.sum_cons]
          rw [show localAncPenalty (qs.1 :: List.map Prod.fst tl) =
              embedOp (singleEmb N qs.1) matP1 + localAncPenalty (tl.map Prod.fst) from hloc,
              add_mulVec, dotProduct_add, Complex.add_re]
          have hP := outProjector_props qs.1
          have hq := hquad_lo (embedOp (singleEmb N qs.1) matP1) hP.1 hP.2.1 hP.2.2 qs.2
          rw [← hP1_quad qs hqs] at hq
          linarith
    exact hgen checks (fun _ h => h)
  let Pout' : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ := Ufᴴ * outProjector out * Uf
  have hOut := outProjector_props out
  have hOut'_quad : ∀ w : Fin (2 ^ N) → ℂ, (star w ⬝ᵥ (Pout' *ᵥ w)).re =
      (star (Uf *ᵥ w) ⬝ᵥ (outProjector out *ᵥ (Uf *ᵥ w))).re := fun w => by
    dsimp only [Pout']
    have h1 : star w ⬝ᵥ ((Ufᴴ * outProjector out * Uf) *ᵥ w) =
        star (Uf *ᵥ w) ⬝ᵥ (outProjector out *ᵥ (Uf *ᵥ w)) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
      congr 1; ext j
      simp only [Pi.star_apply, vecMul, mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul']
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [h1]
  have hOut'_herm : Pout'.IsHermitian := by
    dsimp only [Pout']; rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hOut.1.eq, Matrix.mul_assoc]
  have hOut'_psd : ∀ w, 0 ≤ (star w ⬝ᵥ (Pout' *ᵥ w)).re := fun w => by rw [hOut'_quad]; exact hOut.2.1 _
  have hOut'_le : ∀ w, (star w ⬝ᵥ (Pout' *ᵥ w)).re ≤ vNormSq w := fun w => by
    rw [hOut'_quad]
    have hn : vNormSq (Uf *ᵥ w) = vNormSq w := by
      rw [vNormSq_eq_re_dot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
          (circuitPrefix_unitary U hU T_s (le_refl _)).1, one_mulVec, ← vNormSq_eq_re_dot]
    rw [← hn]; exact hOut.2.2 _
  have hout_lo : (1 / 2 : ℝ) * (star avg ⬝ᵥ (Pout' *ᵥ avg)).re - vNormSq (δ ⟨T_s, by omega⟩) ≤
      (star (Φ ⟨T_s, by omega⟩) ⬝ᵥ (outProjector out *ᵥ Φ ⟨T_s, by omega⟩)).re := by
    have hΦT : (star (Φ ⟨T_s, by omega⟩) ⬝ᵥ (outProjector out *ᵥ Φ ⟨T_s, by omega⟩)).re =
        (star (Ψ ⟨T_s, by omega⟩) ⬝ᵥ (Pout' *ᵥ Ψ ⟨T_s, by omega⟩)).re := by
      rw [hOut'_quad]
      have h1 : Uf *ᵥ Ψ ⟨T_s, by omega⟩ = Φ ⟨T_s, by omega⟩ := by
        dsimp only [Ψ, Uf]; rw [mulVec_mulVec, (circuitPrefix_unitary U hU T_s (le_refl _)).2, one_mulVec]
      rw [h1]
    rw [hΦT]
    exact hquad_lo Pout' hOut'_herm hOut'_psd hOut'_le ⟨T_s, by omega⟩
  -- Step 5: Distinct check times `< T_s` + `T_s` sum to `≤ fkNormSq δ`!
  have hδ_sum_le : (checks.map fun qs => vNormSq (δ qs.2)).sum + vNormSq (δ ⟨T_s, by omega⟩) ≤ fkNormSq δ := by
    let ts : List (Fin (T_s + 1)) := ⟨T_s, by omega⟩ :: checks.map Prod.snd
    have hts_nd : ts.Nodup := by
      rw [List.nodup_cons]
      refine ⟨fun h => ?_, hchecks_nodup⟩
      rcases List.mem_map.mp h with ⟨qs, hqs, heq⟩
      have hlt := hchecks_lt qs hqs
      have := congrArg Fin.val heq; simp at this; omega
    have hsum_eq : (checks.map fun qs => vNormSq (δ qs.2)).sum + vNormSq (δ ⟨T_s, by omega⟩) =
        ∑ t ∈ ts.toFinset, vNormSq (δ t) := by
      rw [List.sum_toFinset _ hts_nd]
      simp only [ts, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
      ring
    rw [hsum_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun t => vNormSq_nonneg (δ t)
  -- Step 6: Kitaev's projection lemma on `ancProjector (checks.map Prod.fst) + Pout'` gives `μ_io = 1/6`!
  have hIO_avg : (1 / 6 : ℝ) * vNormSq avg ≤
      (star avg ⬝ᵥ (ancProjector (checks.map Prod.fst) *ᵥ avg)).re + (star avg ⬝ᵥ (Pout' *ᵥ avg)).re := by
    have hAnc := ancProjector_props (checks.map Prod.fst)
    have hproj := kitaev_projection_lemma (H₁ := ancProjector (checks.map Prod.fst)) (H₂ := Pout')
      (P := 1 - ancProjector (checks.map Prod.fst)) (J := 1) (M := 1) (μ := 1 / 2)
      hAnc.1 hOut'_herm
      (by rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hAnc.1.eq])
      (by rw [mul_sub, mul_one, sub_mul, one_mul, hAnc.2.1, sub_self, sub_zero])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hOut'_psd
      (fun ψ => by
        have h1 : (1 - (1 - ancProjector (checks.map Prod.fst))) *ᵥ ψ = ancProjector (checks.map Prod.fst) *ᵥ ψ := by
          simp
        rw [h1, one_mul]
        have h2 : vNormSq (ancProjector (checks.map Prod.fst) *ᵥ ψ) =
            (star ψ ⬝ᵥ (ancProjector (checks.map Prod.fst) *ᵥ ψ)).re := by
          rw [vNormSq_eq_re_dot, star_mulVec, hAnc.1.eq, ← dotProduct_mulVec, mulVec_mulVec, hAnc.2.1]
        linarith)
      (fun ψ => by rw [one_mul]; exact hOut'_le ψ)
      (fun ψ => by
        rw [hOut'_quad]
        refine hno ((1 - ancProjector (checks.map Prod.fst)) *ᵥ ψ) ?_
        rw [mulVec_mulVec, mul_sub, mul_one, hAnc.2.1, sub_self, zero_mulVec])
      avg
    have hcoef : (1 : ℝ) * (1 / 2) / (1 + 2 * 1) = 1 / 6 := by norm_num
    rw [hcoef, add_mulVec, dotProduct_add, Complex.add_re] at hproj
    exact hproj
  have hloc_ge := localAncPenalty_ge_ancProjector (checks.map Prod.fst) avg
  have hcomb : (1 / 12 : ℝ) * vNormSq avg + fkNormSq δ ≤ snakeJitEnergy U checks out Φ := by
    unfold snakeJitEnergy
    linarith [hprop_lo, hjit_lo, hout_lo, hδ_sum_le, hIO_avg, hloc_ge]
  have havg_nn : 0 ≤ vNormSq avg := vNormSq_nonneg avg
  have hδ_nn : 0 ≤ fkNormSq δ := Finset.sum_nonneg fun _ _ => vNormSq_nonneg _
  have h1 : (1 / (12 * ((T_s : ℝ) + 1))) * (((T_s : ℝ) + 1) * vNormSq avg) = (1 / 12 : ℝ) * vNormSq avg := by
    field_simp [hT1_pos.ne']
  have h2 : (1 / (12 * ((T_s : ℝ) + 1))) * fkNormSq δ ≤ fkNormSq δ := by
    have hle1 : (1 / (12 * ((T_s : ℝ) + 1))) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc (1 / (12 * ((T_s : ℝ) + 1))) * fkNormSq δ ≤ 1 * fkNormSq δ := mul_le_mul_of_nonneg_right hle1 hδ_nn
      _ = fkNormSq δ := one_mul _
  rw [← hfkNorm, hnorm_orth, mul_add, h1]
  linarith

end
end QMC.Preconditions.SnakeCircuit
