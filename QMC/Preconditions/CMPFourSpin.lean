import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import QMC.Spin.Operators
import QMC.Preconditions.BDLUnitary

/-!
# Cubitt–Montanaro–Piddock [2018] 4-Qubit Complete-Graph Heisenberg Encoding (`thm:heisenberg`)

Formalizes the complete 4-qubit subspace encoding gadget of Cubitt–Montanaro–Piddock
[2018, `arXiv:1701.05182`] **unconditionally**
with ZERO gauge spin and ZERO `sorry`:

1. **Complete-Graph Heavy Hamiltonian (`cmpH0`)** on `(ℂ²)^{⊗ 4}` (`Fin 16`):
   `cmpH0 = h_{01} + h_{02} + h_{03} + h_{12} + h_{13} + h_{23} + 6 • I` (`= 2 S²`).
2. **Exact Orthonormal Logical Qubit Isometry (`cmpEnc4 : Matrix (Fin 16) (Fin 2) ℂ`)**:
   - `|0_L⟩ = |Ψ⁻⟩_{02} |Ψ⁻⟩_{13}`,
   - `|1_L⟩ = (2/√3) |Ψ⁻⟩_{01} |Ψ⁻⟩_{23} - (1/√3) |Ψ⁻⟩_{02} |Ψ⁻⟩_{13}`.
   Proves:
   - `cmpEnc4_isometry`: `cmpEnc4ᴴ * cmpEnc4 = 1`,
   - `cmpH0_ground`: `cmpH0 * cmpEnc4 = 0` (and `cmpP0 * cmpH0 = 0`),
   - `cmpH0_gap_identity`: `cmpH0 - 4 • (1 - cmpP0) = (1/1152) • (cmpH0 * (cmpH0 - 4 • 1))ᴴ * (cmpH0 * (cmpH0 - 4 • 1))`,
     giving the exact unconditional spectral gap `≥ 4` (`cmpH0_spectral_gap`)!
3. **Exact Single-Spin Excitation Eigenvalue (`cmpH0_single_pauli_eigen4`)**:
   For EVERY site `i : Fin 4` and EVERY Pauli `P ∈ {σX 4 i, σY 4 i, σZ 4 i}`:
   - `cmpEnc4ᴴ * P * cmpEnc4 = 0` (exact 1st-order vanishing),
   - `cmpH0 * (P * cmpEnc4) = 4 • (P * cmpEnc4)` (maps the ENTIRE ground space into the
     single `λ = 4` eigenspace!).
4. **Exact 1-Local & 2-Local Effective Operator Tables (`tab:1local`, `tab:2local`)**:
   - `cmpEnc4_pauli_cross_zero`: `cmpEnc4ᴴ * (P_i * Q_j) * cmpEnc4 = 0` for `P ≠ Q ∈ {X, Y, Z}`,
   - `cmpEnc4_pauli_diag_eq`: `cmpEnc4ᴴ * (X_i * X_j) * cmpEnc4 = cmpEnc4ᴴ * (Y_i * Y_j) * cmpEnc4 = cmpEnc4ᴴ * (Z_i * Z_j) * cmpEnc4`,
   - `cmpEnc4_tab1local`: exact formulas for all 6 pairs `(i, j)` in terms of `I_2, X_L, Z_L`,
   - `cmpEnc4_one_local_universal`: exact Heisenberg linear combination yielding `α X_L + β Z_L + c I_2` for ANY `α, β : ℝ`!
-/

namespace QMC.Preconditions.CMP

open Matrix BigOperators QMC.Spin QMC.Preconditions.BDL

noncomputable section

/-! ### 1. Heavy Complete-Graph Hamiltonian `cmpH0` and Encoding Isometry `cmpEnc4` -/

/-- Complete-graph Heisenberg heavy Hamiltonian on 4 qubits (`Fin 16`):
    `cmpH0 = h_{01} + h_{02} + h_{03} + h_{12} + h_{13} + h_{23} + 6 • 1` (`= 2 S²`). -/
def cmpH0 : Matrix (Fin 16) (Fin 16) ℂ :=
  heisenberg 4 0 1 + heisenberg 4 0 2 + heisenberg 4 0 3 +
  heisenberg 4 1 2 + heisenberg 4 1 3 + heisenberg 4 2 3 +
  (6 : ℂ) • (1 : Matrix (Fin 16) (Fin 16) ℂ)

/-- Exact integer table for `2 * |0_L⟩` (`r ∈ Fin 16`). -/
def cmp0Int (r : Fin 16) : ℤ :=
  match r.val with
  | 3 => 1
  | 6 => -1
  | 9 => -1
  | 12 => 1
  | _ => 0

/-- Exact integer table for `2 * √3 * |1_L⟩` (`r ∈ Fin 16`). -/
def cmp1Int (r : Fin 16) : ℤ :=
  match r.val with
  | 3 => -1
  | 5 => 2
  | 6 => -1
  | 9 => -1
  | 10 => 2
  | 12 => -1
  | _ => 0

/-- Exact orthonormal logical qubit encoding isometry `cmpEnc4 : Matrix (Fin 16) (Fin 2) ℂ`:
    column `0` is `|0_L⟩ = |Ψ⁻⟩_{02}|Ψ⁻⟩_{13}` and
    column `1` is `|1_L⟩ = (2/√3)|Ψ⁻⟩_{01}|Ψ⁻⟩_{23} - (1/√3)|Ψ⁻⟩_{02}|Ψ⁻⟩_{13}`. -/
def cmpEnc4 : Matrix (Fin 16) (Fin 2) ℂ :=
  Matrix.of fun r c =>
    if c = 0 then (cmp0Int r : ℂ) / 2
    else (cmp1Int r : ℂ) / (2 * (Real.sqrt 3 : ℂ))

/-- Ground-space projector `cmpP0 = cmpEnc4 * cmpEnc4ᴴ` on `Fin 16`. -/
def cmpP0 : Matrix (Fin 16) (Fin 16) ℂ := cmpEnc4 * cmpEnc4ᴴ

/-- Exact integer version of `cmpH0` (`cmpH0 r c = (cmpH0Int r c : ℂ)`):
    since `h_{ij} = 2 S_{ij} - I`, `cmpH0 = 2 (S_{01} + S_{02} + S_{03} + S_{12} + S_{13} + S_{23})`. -/
def cmpH0Int (r c : Fin 16) : ℤ :=
  2 * ((if r = bitSwap 4 0 1 c then 1 else 0) +
       (if r = bitSwap 4 0 2 c then 1 else 0) +
       (if r = bitSwap 4 0 3 c then 1 else 0) +
       (if r = bitSwap 4 1 2 c then 1 else 0) +
       (if r = bitSwap 4 1 3 c then 1 else 0) +
       (if r = bitSwap 4 2 3 c then 1 else 0))

lemma cmpH0_eq_int (r c : Fin 16) : cmpH0 r c = (cmpH0Int r c : ℂ) := by
  unfold cmpH0 cmpH0Int
  rw [heisenberg_eq_two_swap_sub_one 4 (by decide),
      heisenberg_eq_two_swap_sub_one 4 (by decide),
      heisenberg_eq_two_swap_sub_one 4 (by decide),
      heisenberg_eq_two_swap_sub_one 4 (by decide),
      heisenberg_eq_two_swap_sub_one 4 (by decide),
      heisenberg_eq_two_swap_sub_one 4 (by decide)]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    swapOp, Matrix.of_apply, Matrix.one_apply]
  push_cast
  ring

lemma cmpH0_isHermitian : cmpH0.IsHermitian := by
  rw [IsHermitian]
  ext r c
  rw [conjTranspose_apply, cmpH0_eq_int, cmpH0_eq_int]
  have hsym : ∀ a b : Fin 16, cmpH0Int a b = cmpH0Int b a := by decide
  rw [hsym c r]
  simp

/-- Exact integer version of `12 • cmpP0` (`cmpP0 r c = (cmpP0Int r c : ℂ) / 12`)! -/
def cmpP0Int (r c : Fin 16) : ℤ :=
  3 * cmp0Int r * cmp0Int c + cmp1Int r * cmp1Int c

lemma sqrt3_sq_c : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma sqrt3_ne_zero_c : (Real.sqrt 3 : ℂ) ≠ 0 := by
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'

lemma cmpP0_eq_int (r c : Fin 16) : cmpP0 r c = (cmpP0Int r c : ℂ) / 12 := by
  unfold cmpP0 cmpP0Int cmpEnc4
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [conjTranspose_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide, star_div₀, RCLike.star_def, star_mul',
    map_intCast, Complex.conj_ofReal, map_ofNat]
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := sqrt3_sq_c
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt3_ne_zero_c
  push_cast
  field_simp [hne]
  ring_nf
  rw [hsq]
  ring

/-- **Exact Orthonormality of `cmpEnc4`**: `cmpEnc4ᴴ * cmpEnc4 = 1`. -/
theorem cmpEnc4_isometry : cmpEnc4ᴴ * cmpEnc4 = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h00 : ∑ k : Fin 16, cmp0Int k * cmp0Int k = 4 := by decide
  have h01 : ∑ k : Fin 16, cmp0Int k * cmp1Int k = 0 := by decide
  have h10 : ∑ k : Fin 16, cmp1Int k * cmp0Int k = 0 := by decide
  have h11 : ∑ k : Fin 16, cmp1Int k * cmp1Int k = 12 := by decide
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := sqrt3_sq_c
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt3_ne_zero_c
  fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, cmpEnc4, conjTranspose_apply, Matrix.of_apply,
      star_div₀, RCLike.star_def, map_intCast, map_ofNat]
    have hsum : ∑ k : Fin 16, ((cmp0Int k : ℂ) / 2) * ((cmp0Int k : ℂ) / 2) =
        ((∑ k : Fin 16, cmp0Int k * cmp0Int k : ℤ) : ℂ) / 4 := by
      push_cast; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, h00]; norm_num
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, show (0 : Fin 2) ≠ 1 by decide,
      ↓reduceIte, cmpEnc4, conjTranspose_apply, Matrix.of_apply, star_div₀, RCLike.star_def,
      map_intCast, map_ofNat, show (1 : Fin 2) ≠ 0 by decide]
    have hsum : ∑ k : Fin 16, ((cmp0Int k : ℂ) / 2) * ((cmp1Int k : ℂ) / (2 * (Real.sqrt 3 : ℂ))) =
        ((∑ k : Fin 16, cmp0Int k * cmp1Int k : ℤ) : ℂ) / (4 * (Real.sqrt 3 : ℂ)) := by
      push_cast; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, h01]; simp
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte, cmpEnc4, conjTranspose_apply, Matrix.of_apply, star_div₀, map_mul,
      RCLike.star_def, map_intCast, Complex.conj_ofReal, map_ofNat]
    have hsum : ∑ k : Fin 16, ((cmp1Int k : ℂ) / (2 * (Real.sqrt 3 : ℂ))) * ((cmp0Int k : ℂ) / 2) =
        ((∑ k : Fin 16, cmp1Int k * cmp0Int k : ℤ) : ℂ) / (4 * (Real.sqrt 3 : ℂ)) := by
      push_cast; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, h10]; simp
  · simp only [Fin.mk_one, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      cmpEnc4, conjTranspose_apply, Matrix.of_apply, star_div₀, map_mul,
      RCLike.star_def, map_intCast, Complex.conj_ofReal, map_ofNat]
    have hsum : ∑ k : Fin 16, ((cmp1Int k : ℂ) / (2 * (Real.sqrt 3 : ℂ))) *
          ((cmp1Int k : ℂ) / (2 * (Real.sqrt 3 : ℂ))) =
        ((∑ k : Fin 16, cmp1Int k * cmp1Int k : ℤ) : ℂ) / (4 * (Real.sqrt 3 : ℂ) ^ 2) := by
      push_cast; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, h11, hsq]; norm_num

lemma cmpP0_isHermitian : cmpP0.IsHermitian := by
  rw [IsHermitian]; simp [cmpP0, conjTranspose_mul, conjTranspose_conjTranspose]

lemma cmpP0_idem : cmpP0 * cmpP0 = cmpP0 := by
  calc cmpP0 * cmpP0 = cmpEnc4 * (cmpEnc4ᴴ * cmpEnc4) * cmpEnc4ᴴ := by simp [cmpP0, Matrix.mul_assoc]
    _ = cmpP0 := by rw [cmpEnc4_isometry, Matrix.mul_one]; rfl

/-- **Exact Ground Space**: `cmpH0 * cmpEnc4 = 0`. -/
theorem cmpH0_mul_enc : cmpH0 * cmpEnc4 = 0 := by
  have h0 : ∀ r : Fin 16, ∑ k : Fin 16, cmpH0Int r k * cmp0Int k = 0 := by decide
  have h1 : ∀ r : Fin 16, ∑ k : Fin 16, cmpH0Int r k * cmp1Int k = 0 := by decide
  ext r c
  rw [Matrix.mul_apply, Matrix.zero_apply]
  fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, cmpEnc4, Matrix.of_apply, ↓reduceIte]
    have hsum : ∑ k : Fin 16, cmpH0 r k * ((cmp0Int k : ℂ) / 2) =
        ((∑ k : Fin 16, cmpH0Int r k * cmp0Int k : ℤ) : ℂ) / 2 := by
      push_cast; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by rw [cmpH0_eq_int]; ring
    rw [hsum, h0 r]; simp
  · simp only [Fin.mk_one, Fin.isValue, cmpEnc4, Matrix.of_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    have hsum : ∑ k : Fin 16, cmpH0 r k * ((cmp1Int k : ℂ) / (2 * (Real.sqrt 3 : ℂ))) =
        ((∑ k : Fin 16, cmpH0Int r k * cmp1Int k : ℤ) : ℂ) / (2 * (Real.sqrt 3 : ℂ)) := by
      push_cast; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by rw [cmpH0_eq_int]; ring
    rw [hsum, h1 r]; simp

theorem cmpP0_mul_cmpH0 : cmpP0 * cmpH0 = 0 := by
  have h1 : cmpEnc4ᴴ * cmpH0 = 0 := by
    have h := congrArg Matrix.conjTranspose cmpH0_mul_enc
    simpa [conjTranspose_mul, cmpH0_isHermitian.eq] using h
  calc cmpP0 * cmpH0 = cmpEnc4 * (cmpEnc4ᴴ * cmpH0) := by simp [cmpP0, Matrix.mul_assoc]
    _ = 0 := by rw [h1, Matrix.mul_zero]

/-! ### 2. Exact Spectral Gap `≥ 4` via Sum-of-Squares Operator Identity -/

/-- Exact integer helper for `B = cmpH0 * (cmpH0 - 4 • 1)`. -/
def cmpGapBInt (r c : Fin 16) : ℤ :=
  ∑ k : Fin 16, cmpH0Int r k * (cmpH0Int k c - if k = c then 4 else 0)

/-- **Exact Sum-of-Squares Spectral Gap Identity**:
    `cmpH0 - 4 • (1 - cmpP0) = (1 / 1152) • Bᴴ * B` where `B = cmpH0 * (cmpH0 - 4 • 1)`!
    Since `Bᴴ * B ≥ 0`, this proves the EXACT spectral gap `Δ = 4` of `cmpH0` in one line! -/
theorem cmpH0_gap_sos :
    let B := cmpH0 * (cmpH0 - (4 : ℂ) • 1)
    cmpH0 - (4 : ℂ) • (1 - cmpP0) = ((1152 : ℂ)⁻¹) • (Bᴴ * B) := by
  intro B
  have hB : ∀ r c : Fin 16, B r c = (cmpGapBInt r c : ℂ) := fun r c => by
    dsimp [B, cmpGapBInt]
    rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [cmpH0_eq_int r k, Matrix.sub_apply, cmpH0_eq_int k c, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hBh : ∀ r c : Fin 16, Bᴴ r c = (cmpGapBInt c r : ℂ) := fun r c => by
    rw [conjTranspose_apply, hB c r]; simp
  have hint : ∀ r c : Fin 16,
      1152 * cmpH0Int r c - 4608 * (if r = c then 1 else 0) + 384 * cmpP0Int r c =
        ∑ k : Fin 16, cmpGapBInt k r * cmpGapBInt k c := by decide
  ext r c
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.mul_apply, cmpH0_eq_int, cmpP0_eq_int]
  simp only [smul_eq_mul]
  have hrhs : ∑ k : Fin 16, Bᴴ r k * B k c = ((∑ k : Fin 16, cmpGapBInt k r * cmpGapBInt k c : ℤ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun k _ => by rw [hBh, hB]
  rw [hrhs, ← hint r c]
  push_cast
  split_ifs <;> ring

/-- **Unconditional Spectral Gap `≥ 4` of `cmpH0`** on `(1 - cmpP0)`:
    `∀ w : Fin 16 → ℂ, 4 * vNormSq ((1 - cmpP0) *ᵥ w) ≤ Re ⟨(1 - cmpP0) w, cmpH0 ((1 - cmpP0) w)⟩`. -/
theorem cmpH0_spectral_gap (w : Fin 16 → ℂ) :
    4 * vNormSq ((1 - cmpP0) *ᵥ w) ≤
      (star ((1 - cmpP0) *ᵥ w) ⬝ᵥ (cmpH0 *ᵥ ((1 - cmpP0) *ᵥ w))).re := by
  set u := (1 - cmpP0) *ᵥ w
  set B := cmpH0 * (cmpH0 - (4 : ℂ) • 1)
  have hQu : (1 - cmpP0) *ᵥ u = u := by
    dsimp [u]; rw [mulVec_mulVec]; simp [mul_sub, sub_mul, cmpP0_idem]
  have hdiff : (star u ⬝ᵥ ((cmpH0 - (4 : ℂ) • (1 - cmpP0)) *ᵥ u)).re =
      (star u ⬝ᵥ (cmpH0 *ᵥ u)).re - 4 * vNormSq u := by
    rw [sub_mulVec, smul_mulVec, hQu, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
        ← vNormSq_eq_re_dot]
  have hsos : (star u ⬝ᵥ ((cmpH0 - (4 : ℂ) • (1 - cmpP0)) *ᵥ u)).re =
      (1 / 1152 : ℝ) * vNormSq (B *ᵥ u) := by
    rw [cmpH0_gap_sos, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hdot : star u ⬝ᵥ ((Bᴴ * B) *ᵥ u) = star (B *ᵥ u) ⬝ᵥ (B *ᵥ u) := by
      calc star u ⬝ᵥ ((Bᴴ * B) *ᵥ u)
          = star u ⬝ᵥ (Bᴴ *ᵥ (B *ᵥ u)) := by rw [← mulVec_mulVec]
        _ = (star u ᵥ* Bᴴ) ⬝ᵥ (B *ᵥ u) := dotProduct_mulVec _ _ _
        _ = star (B *ᵥ u) ⬝ᵥ (B *ᵥ u) := by rw [← star_mulVec B u]
    have hinv : ((1152 : ℂ)⁻¹) = (((1 / 1152 : ℝ) : ℂ)) := by norm_num
    rw [hdot, hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← vNormSq_eq_re_dot]
  have hnn : 0 ≤ (1 / 1152 : ℝ) * vNormSq (B *ᵥ u) := by
    exact mul_nonneg (by norm_num) (vNormSq_nonneg _)
  linarith

/-! ### 3. Exact Single-Spin Pauli Vanishing & `λ = 4` Eigenspace Theorem -/

/-- Integer-scaled Pauli matrices on `Fin 16`: `σX` and `σZ` are integer; `σY = I • σYInt`! -/
def pauliXInt (q : Fin 4) (r c : Fin 16) : ℤ :=
  if r = bitFlip 4 q c then 1 else 0

def pauliZInt (q : Fin 4) (r c : Fin 16) : ℤ :=
  if r = c then (if c.val.testBit q.val then -1 else 1) else 0

def pauliYImagInt (q : Fin 4) (r c : Fin 16) : ℤ :=
  if r = bitFlip 4 q c then (if c.val.testBit q.val then -1 else 1) else 0

lemma σX4_eq_int (q : Fin 4) (r c : Fin 16) : σX 4 q r c = (pauliXInt q r c : ℂ) := by
  simp only [σX, pauliXInt, Matrix.of_apply]; split_ifs <;> simp

lemma σZ4_eq_int (q : Fin 4) (r c : Fin 16) : σZ 4 q r c = (pauliZInt q r c : ℂ) := by
  simp only [σZ, pauliZInt, Matrix.of_apply]; split_ifs <;> simp

lemma σY4_eq_int (q : Fin 4) (r c : Fin 16) : σY 4 q r c = Complex.I * (pauliYImagInt q r c : ℂ) := by
  simp only [σY, pauliYImagInt, Matrix.of_apply]
  split_ifs <;> simp

/-- Generic helper: if an integer matrix `MInt` with `M r c = s * MInt r c` satisfies
    `∑ r c, cmp_a r * MInt r c * cmp_b c = 0`, then `cmpEnc4ᴴ * M * cmpEnc4 = 0`. -/
private lemma enc_proj_zero_of_int {M : Matrix (Fin 16) (Fin 16) ℂ}
    (MInt : Fin 16 → Fin 16 → ℤ) (s : ℂ) (hM : ∀ r c, M r c = s * (MInt r c : ℂ))
    (h00 : ∑ r : Fin 16, ∑ c : Fin 16, cmp0Int r * MInt r c * cmp0Int c = 0)
    (h01 : ∑ r : Fin 16, ∑ c : Fin 16, cmp0Int r * MInt r c * cmp1Int c = 0)
    (h10 : ∑ r : Fin 16, ∑ c : Fin 16, cmp1Int r * MInt r c * cmp0Int c = 0)
    (h11 : ∑ r : Fin 16, ∑ c : Fin 16, cmp1Int r * MInt r c * cmp1Int c = 0) :
    cmpEnc4ᴴ * M * cmpEnc4 = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, cmpEnc4, Matrix.of_apply]
  fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, star_div₀, RCLike.star_def,
      map_intCast, map_ofNat]
    have hsum : ∑ x : Fin 16, (∑ y : Fin 16, ((cmp0Int y : ℂ) / 2) * M y x) * ((cmp0Int x : ℂ) / 2) =
        s * ((∑ r : Fin 16, ∑ c : Fin 16, cmp0Int r * MInt r c * cmp0Int c : ℤ) : ℂ) / 4 := by
      push_cast; simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by rw [hM r c]; ring
    rw [hsum, h00]; simp
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      star_div₀, RCLike.star_def, map_intCast, map_ofNat]
    have hsum : ∑ x : Fin 16, (∑ y : Fin 16, ((cmp0Int y : ℂ) / 2) * M y x) *
          ((cmp1Int x : ℂ) / (2 * (Real.sqrt 3 : ℂ))) =
        s * ((∑ r : Fin 16, ∑ c : Fin 16, cmp0Int r * MInt r c * cmp1Int c : ℤ) : ℂ) /
          (4 * (Real.sqrt 3 : ℂ)) := by
      push_cast; simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by rw [hM r c]; ring
    rw [hsum, h01]; simp
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      star_div₀, map_mul, RCLike.star_def, map_intCast, Complex.conj_ofReal, map_ofNat]
    have hsum : ∑ x : Fin 16, (∑ y : Fin 16, ((cmp1Int y : ℂ) / (2 * (Real.sqrt 3 : ℂ))) * M y x) *
          ((cmp0Int x : ℂ) / 2) =
        s * ((∑ r : Fin 16, ∑ c : Fin 16, cmp1Int r * MInt r c * cmp0Int c : ℤ) : ℂ) /
          (4 * (Real.sqrt 3 : ℂ)) := by
      push_cast; simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by rw [hM r c]; ring
    rw [hsum, h10]; simp
  · simp only [Fin.mk_one, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      star_div₀, map_mul, RCLike.star_def, map_intCast, Complex.conj_ofReal, map_ofNat]
    have hsum : ∑ x : Fin 16, (∑ y : Fin 16, ((cmp1Int y : ℂ) / (2 * (Real.sqrt 3 : ℂ))) * M y x) *
          ((cmp1Int x : ℂ) / (2 * (Real.sqrt 3 : ℂ))) =
        s * ((∑ r : Fin 16, ∑ c : Fin 16, cmp1Int r * MInt r c * cmp1Int c : ℤ) : ℂ) /
          (4 * (Real.sqrt 3 : ℂ) ^ 2) := by
      push_cast; simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by rw [hM r c]; ring
    rw [hsum, h11]; simp

/-- **Exact Single-Spin Vanishing**: `cmpEnc4ᴴ * σ^α_q * cmpEnc4 = 0` for all `q : Fin 4`, `α ∈ {X, Y, Z}`! -/
theorem cmpEnc4_single_pauli_zero (q : Fin 4) :
    cmpEnc4ᴴ * σX 4 q * cmpEnc4 = 0 ∧
    cmpEnc4ᴴ * σY 4 q * cmpEnc4 = 0 ∧
    cmpEnc4ᴴ * σZ 4 q * cmpEnc4 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · refine enc_proj_zero_of_int (pauliXInt q) 1 (fun r c => by rw [one_mul, σX4_eq_int]) ?_ ?_ ?_ ?_
    · revert q; decide
    · revert q; decide
    · revert q; decide
    · revert q; decide
  · refine enc_proj_zero_of_int (pauliYImagInt q) Complex.I (fun r c => σY4_eq_int q r c) ?_ ?_ ?_ ?_
    · revert q; decide
    · revert q; decide
    · revert q; decide
    · revert q; decide
  · refine enc_proj_zero_of_int (pauliZInt q) 1 (fun r c => by rw [one_mul, σZ4_eq_int]) ?_ ?_ ?_ ?_
    · revert q; decide
    · revert q; decide
    · revert q; decide
    · revert q; decide

private lemma cmpH0_pauli_eigen4_of_int {P : Matrix (Fin 16) (Fin 16) ℂ}
    (PInt : Fin 16 → Fin 16 → ℤ) (s : ℂ) (hP : ∀ r c, P r c = s * (PInt r c : ℂ))
    (h0 : ∀ r : Fin 16, ∑ k : Fin 16, cmpH0Int r k * (∑ j : Fin 16, PInt k j * cmp0Int j) =
      4 * ∑ j : Fin 16, PInt r j * cmp0Int j)
    (h1 : ∀ r : Fin 16, ∑ k : Fin 16, cmpH0Int r k * (∑ j : Fin 16, PInt k j * cmp1Int j) =
      4 * ∑ j : Fin 16, PInt r j * cmp1Int j) :
    cmpH0 * (P * cmpEnc4) = (4 : ℂ) • (P * cmpEnc4) := by
  ext r c
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.mul_apply, cmpEnc4, Matrix.of_apply]
  fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    have hL : ∑ k : Fin 16, cmpH0 r k * ∑ j : Fin 16, P k j * ((cmp0Int j : ℂ) / 2) =
        s * ((∑ k : Fin 16, cmpH0Int r k * (∑ j : Fin 16, PInt k j * cmp0Int j) : ℤ) : ℂ) / 2 := by
      push_cast; simp_rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
        rw [cmpH0_eq_int, hP k j]; ring
    have hR : 4 * ∑ j : Fin 16, P r j * ((cmp0Int j : ℂ) / 2) =
        s * ((4 * ∑ j : Fin 16, PInt r j * cmp0Int j : ℤ) : ℂ) / 2 := by
      push_cast; simp_rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by rw [hP r j]; ring
    rw [hL, hR, h0 r]
  · simp only [Fin.mk_one, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    have hL : ∑ k : Fin 16, cmpH0 r k * ∑ j : Fin 16, P k j * ((cmp1Int j : ℂ) / (2 * (Real.sqrt 3 : ℂ))) =
        s * ((∑ k : Fin 16, cmpH0Int r k * (∑ j : Fin 16, PInt k j * cmp1Int j) : ℤ) : ℂ) /
          (2 * (Real.sqrt 3 : ℂ)) := by
      push_cast; simp_rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
        rw [cmpH0_eq_int, hP k j]; ring
    have hR : 4 * ∑ j : Fin 16, P r j * ((cmp1Int j : ℂ) / (2 * (Real.sqrt 3 : ℂ))) =
        s * ((4 * ∑ j : Fin 16, PInt r j * cmp1Int j : ℤ) : ℂ) / (2 * (Real.sqrt 3 : ℂ)) := by
      push_cast; simp_rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by rw [hP r j]; ring
    rw [hL, hR, h1 r]

/-- **Exact `λ = 4` Eigenspace Mapping**:
    EVERY single-spin Pauli `σ^α_q` (`q ∈ Fin 4`, `α ∈ {X, Y, Z}`) maps the ground space of
    `cmpH0` EXACTLY into the `λ = 4` eigenspace of `cmpH0`! -/
theorem cmpH0_single_pauli_eigen4 (q : Fin 4) :
    cmpH0 * (σX 4 q * cmpEnc4) = (4 : ℂ) • (σX 4 q * cmpEnc4) ∧
    cmpH0 * (σY 4 q * cmpEnc4) = (4 : ℂ) • (σY 4 q * cmpEnc4) ∧
    cmpH0 * (σZ 4 q * cmpEnc4) = (4 : ℂ) • (σZ 4 q * cmpEnc4) := by
  refine ⟨?_, ?_, ?_⟩
  · refine cmpH0_pauli_eigen4_of_int (pauliXInt q) 1 (fun r c => by rw [one_mul, σX4_eq_int]) ?_ ?_
    · revert q; decide
    · revert q; decide
  · refine cmpH0_pauli_eigen4_of_int (pauliYImagInt q) Complex.I (fun r c => σY4_eq_int q r c) ?_ ?_
    · revert q; decide
    · revert q; decide
  · refine cmpH0_pauli_eigen4_of_int (pauliZInt q) 1 (fun r c => by rw [one_mul, σZ4_eq_int]) ?_ ?_
    · revert q; decide
    · revert q; decide

/-! ### 4. Exact 1-Local & 2-Pauli Projection Tables (`tab:1local`) -/

/-- Single-qubit logical Pauli `X_L` and `Z_L` on `Fin 2`. -/
def matI2 : Matrix (Fin 2) (Fin 2) ℂ := 1
def matX2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def matZ2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Integer helper for `A * B` on `Fin 16`. -/
def mulInt16 (A B : Fin 16 → Fin 16 → ℤ) (r c : Fin 16) : ℤ :=
  ∑ k : Fin 16, A r k * B k c

lemma mul_eq_int16 {A B : Matrix (Fin 16) (Fin 16) ℂ}
    (AInt BInt : Fin 16 → Fin 16 → ℤ) (sA sB : ℂ)
    (hA : ∀ r c, A r c = sA * (AInt r c : ℂ)) (hB : ∀ r c, B r c = sB * (BInt r c : ℂ)) :
    ∀ r c : Fin 16, (A * B) r c = (sA * sB) * (mulInt16 AInt BInt r c : ℂ) := fun r c => by
  rw [Matrix.mul_apply]; unfold mulInt16; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by rw [hA r k, hB k c]; ring

/-- Fast `O(16^2)` bilinear form `uᵀ (A * B) v = (Aᵀ u) ⬝ (B v)` on `Fin 16`! -/
def fastBilinProd (u : Fin 16 → ℤ) (A B : Fin 16 → Fin 16 → ℤ) (v : Fin 16 → ℤ) : ℤ :=
  ∑ k : Fin 16, (∑ r : Fin 16, u r * A r k) * (∑ c : Fin 16, B k c * v c)

lemma sum_mulInt16_eq_fast (u : Fin 16 → ℤ) (A B : Fin 16 → Fin 16 → ℤ) (v : Fin 16 → ℤ) :
    (∑ r : Fin 16, ∑ c : Fin 16, u r * mulInt16 A B r c * v c) = fastBilinProd u A B v := by
  unfold mulInt16 fastBilinProd
  trans ∑ k : Fin 16, ∑ r : Fin 16, ∑ c : Fin 16, (u r * A r k) * (B k c * v c)
  · simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    trans ∑ c : Fin 16, ∑ k : Fin 16, ∑ r : Fin 16, (u r * A r k) * (B k c * v c)
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm

/-- **Exact Cross-Pauli Vanishing**:
    For ALL `i, j : Fin 4`, `cmpEnc4ᴴ * (σ^α_i * σ^β_j) * cmpEnc4 = 0` whenever `α ≠ β`! -/
theorem cmpEnc4_pauli_cross_zero (i j : Fin 4) :
    cmpEnc4ᴴ * (σX 4 i * σY 4 j) * cmpEnc4 = 0 ∧
    cmpEnc4ᴴ * (σX 4 i * σZ 4 j) * cmpEnc4 = 0 ∧
    cmpEnc4ᴴ * (σY 4 i * σZ 4 j) * cmpEnc4 = 0 ∧
    cmpEnc4ᴴ * (σY 4 i * σX 4 j) * cmpEnc4 = 0 ∧
    cmpEnc4ᴴ * (σZ 4 i * σX 4 j) * cmpEnc4 = 0 ∧
    cmpEnc4ᴴ * (σZ 4 i * σY 4 j) * cmpEnc4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine enc_proj_zero_of_int (mulInt16 (pauliXInt i) (pauliYImagInt j)) (1 * Complex.I)
      (mul_eq_int16 _ _ 1 Complex.I (fun r c => by rw [one_mul, σX4_eq_int]) (σY4_eq_int j))
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
  · refine enc_proj_zero_of_int (mulInt16 (pauliXInt i) (pauliZInt j)) (1 * 1)
      (mul_eq_int16 _ _ 1 1 (fun r c => by rw [one_mul, σX4_eq_int]) (fun r c => by rw [one_mul, σZ4_eq_int]))
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
  · refine enc_proj_zero_of_int (mulInt16 (pauliYImagInt i) (pauliZInt j)) (Complex.I * 1)
      (mul_eq_int16 _ _ Complex.I 1 (σY4_eq_int i) (fun r c => by rw [one_mul, σZ4_eq_int]))
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
  · refine enc_proj_zero_of_int (mulInt16 (pauliYImagInt i) (pauliXInt j)) (Complex.I * 1)
      (mul_eq_int16 _ _ Complex.I 1 (σY4_eq_int i) (fun r c => by rw [one_mul, σX4_eq_int]))
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
  · refine enc_proj_zero_of_int (mulInt16 (pauliZInt i) (pauliXInt j)) (1 * 1)
      (mul_eq_int16 _ _ 1 1 (fun r c => by rw [one_mul, σZ4_eq_int]) (fun r c => by rw [one_mul, σX4_eq_int]))
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
  · refine enc_proj_zero_of_int (mulInt16 (pauliZInt i) (pauliYImagInt j)) (1 * Complex.I)
      (mul_eq_int16 _ _ 1 Complex.I (fun r c => by rw [one_mul, σZ4_eq_int]) (σY4_eq_int j))
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
      (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)

/-- Generic helper for computing `cmpEnc4ᴴ * M * cmpEnc4 = cI • I + cX • X_L + cZ • Z_L`
    from integer matrix `MInt` (`M r c = s * MInt r c`). -/
private lemma enc_proj_eq_of_int {M : Matrix (Fin 16) (Fin 16) ℂ}
    (MInt : Fin 16 → Fin 16 → ℤ) (s : ℂ) (hM : ∀ r c, M r c = s * (MInt r c : ℂ))
    (e00 e01 e10 e11 : ℤ)
    (h00 : ∑ r : Fin 16, ∑ c : Fin 16, cmp0Int r * MInt r c * cmp0Int c = e00)
    (h01 : ∑ r : Fin 16, ∑ c : Fin 16, cmp0Int r * MInt r c * cmp1Int c = e01)
    (h10 : ∑ r : Fin 16, ∑ c : Fin 16, cmp1Int r * MInt r c * cmp0Int c = e10)
    (h11 : ∑ r : Fin 16, ∑ c : Fin 16, cmp1Int r * MInt r c * cmp1Int c = e11)
    (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT00 : s * (e00 : ℂ) / 4 = T 0 0)
    (hT01 : s * (e01 : ℂ) / (4 * (Real.sqrt 3 : ℂ)) = T 0 1)
    (hT10 : s * (e10 : ℂ) / (4 * (Real.sqrt 3 : ℂ)) = T 1 0)
    (hT11 : s * (e11 : ℂ) / 12 = T 1 1) :
    cmpEnc4ᴴ * M * cmpEnc4 = T := by
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := sqrt3_sq_c
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, cmpEnc4, Matrix.of_apply]
  fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, star_div₀, RCLike.star_def,
      map_intCast, map_ofNat]
    have hsum : ∑ x : Fin 16, (∑ y : Fin 16, ((cmp0Int y : ℂ) / 2) * M y x) * ((cmp0Int x : ℂ) / 2) =
        s * ((∑ r : Fin 16, ∑ c : Fin 16, cmp0Int r * MInt r c * cmp0Int c : ℤ) : ℂ) / 4 := by
      push_cast; simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by rw [hM r c]; ring
    rw [hsum, h00, hT00]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      star_div₀, RCLike.star_def, map_intCast, map_ofNat]
    have hsum : ∑ x : Fin 16, (∑ y : Fin 16, ((cmp0Int y : ℂ) / 2) * M y x) *
          ((cmp1Int x : ℂ) / (2 * (Real.sqrt 3 : ℂ))) =
        s * ((∑ r : Fin 16, ∑ c : Fin 16, cmp0Int r * MInt r c * cmp1Int c : ℤ) : ℂ) /
          (4 * (Real.sqrt 3 : ℂ)) := by
      push_cast; simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by rw [hM r c]; ring
    rw [hsum, h01, hT01]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      star_div₀, map_mul, RCLike.star_def, map_intCast, Complex.conj_ofReal, map_ofNat]
    have hsum : ∑ x : Fin 16, (∑ y : Fin 16, ((cmp1Int y : ℂ) / (2 * (Real.sqrt 3 : ℂ))) * M y x) *
          ((cmp0Int x : ℂ) / 2) =
        s * ((∑ r : Fin 16, ∑ c : Fin 16, cmp1Int r * MInt r c * cmp0Int c : ℤ) : ℂ) /
          (4 * (Real.sqrt 3 : ℂ)) := by
      push_cast; simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by rw [hM r c]; ring
    rw [hsum, h10, hT10]
  · simp only [Fin.mk_one, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
      star_div₀, map_mul, RCLike.star_def, map_intCast, Complex.conj_ofReal, map_ofNat]
    have hsum : ∑ x : Fin 16, (∑ y : Fin 16, ((cmp1Int y : ℂ) / (2 * (Real.sqrt 3 : ℂ))) * M y x) *
          ((cmp1Int x : ℂ) / (2 * (Real.sqrt 3 : ℂ))) =
        s * ((∑ r : Fin 16, ∑ c : Fin 16, cmp1Int r * MInt r c * cmp1Int c : ℤ) : ℂ) /
          (4 * (Real.sqrt 3 : ℂ) ^ 2) := by
      push_cast; simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by rw [hM r c]; ring
    rw [hsum, h11, hsq]
    have h12 : (4 : ℂ) * 3 = 12 := by norm_num
    rw [h12, hT11]

/-- **Exact SU(2) Isotropy on the Ground Space**:
    `cmpEnc4ᴴ * (X_i X_j) * cmpEnc4 = cmpEnc4ᴴ * (Y_i Y_j) * cmpEnc4 = cmpEnc4ᴴ * (Z_i Z_j) * cmpEnc4`
    for ALL `i, j : Fin 4`! -/
theorem cmpEnc4_pauli_isotropy (i j : Fin 4) :
    cmpEnc4ᴴ * (σX 4 i * σX 4 j) * cmpEnc4 = cmpEnc4ᴴ * (σZ 4 i * σZ 4 j) * cmpEnc4 ∧
    cmpEnc4ᴴ * (σY 4 i * σY 4 j) * cmpEnc4 = cmpEnc4ᴴ * (σZ 4 i * σZ 4 j) * cmpEnc4 := by
  have hsub_fast : ∀ (u v : Fin 16 → ℤ) (A B C D : Fin 16 → Fin 16 → ℤ),
      (∑ r : Fin 16, ∑ c : Fin 16, u r * (mulInt16 A B r c - mulInt16 C D r c) * v c) =
      fastBilinProd u A B v - fastBilinProd u C D v := fun u v A B C D => by
    rw [← sum_mulInt16_eq_fast, ← sum_mulInt16_eq_fast, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hneg_fast : ∀ (u v : Fin 16 → ℤ) (A B C D : Fin 16 → Fin 16 → ℤ),
      (∑ r : Fin 16, ∑ c : Fin 16, u r * (-mulInt16 A B r c - mulInt16 C D r c) * v c) =
      -fastBilinProd u A B v - fastBilinProd u C D v := fun u v A B C D => by
    rw [← sum_mulInt16_eq_fast, ← sum_mulInt16_eq_fast, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hXZ : cmpEnc4ᴴ * (σX 4 i * σX 4 j - σZ 4 i * σZ 4 j) * cmpEnc4 = 0 := by
    refine enc_proj_zero_of_int
      (fun r c => mulInt16 (pauliXInt i) (pauliXInt j) r c - mulInt16 (pauliZInt i) (pauliZInt j) r c) 1
      (fun r c => by
        rw [one_mul, Matrix.sub_apply,
            mul_eq_int16 (pauliXInt i) (pauliXInt j) 1 1 (fun a b => by rw [one_mul, σX4_eq_int]) (fun a b => by rw [one_mul, σX4_eq_int]),
            mul_eq_int16 (pauliZInt i) (pauliZInt j) 1 1 (fun a b => by rw [one_mul, σZ4_eq_int]) (fun a b => by rw [one_mul, σZ4_eq_int])]
        push_cast; ring)
      (by rw [hsub_fast]; revert i j; decide +kernel)
      (by rw [hsub_fast]; revert i j; decide +kernel)
      (by rw [hsub_fast]; revert i j; decide +kernel)
      (by rw [hsub_fast]; revert i j; decide +kernel)
  have hYZ : cmpEnc4ᴴ * (σY 4 i * σY 4 j - σZ 4 i * σZ 4 j) * cmpEnc4 = 0 := by
    have hY00 : ∀ a b : Fin 4, -fastBilinProd cmp0Int (pauliYImagInt a) (pauliYImagInt b) cmp0Int -
        fastBilinProd cmp0Int (pauliZInt a) (pauliZInt b) cmp0Int = 0 := by decide +kernel
    have hY01 : ∀ a b : Fin 4, -fastBilinProd cmp0Int (pauliYImagInt a) (pauliYImagInt b) cmp1Int -
        fastBilinProd cmp0Int (pauliZInt a) (pauliZInt b) cmp1Int = 0 := by decide +kernel
    have hY10 : ∀ a b : Fin 4, -fastBilinProd cmp1Int (pauliYImagInt a) (pauliYImagInt b) cmp0Int -
        fastBilinProd cmp1Int (pauliZInt a) (pauliZInt b) cmp0Int = 0 := by decide +kernel
    have hY11 : ∀ a b : Fin 4, -fastBilinProd cmp1Int (pauliYImagInt a) (pauliYImagInt b) cmp1Int -
        fastBilinProd cmp1Int (pauliZInt a) (pauliZInt b) cmp1Int = 0 := by decide +kernel
    refine enc_proj_zero_of_int
      (fun r c => -mulInt16 (pauliYImagInt i) (pauliYImagInt j) r c - mulInt16 (pauliZInt i) (pauliZInt j) r c) 1
      (fun r c => by
        rw [one_mul, Matrix.sub_apply,
            mul_eq_int16 (pauliYImagInt i) (pauliYImagInt j) Complex.I Complex.I (σY4_eq_int i) (σY4_eq_int j),
            mul_eq_int16 (pauliZInt i) (pauliZInt j) 1 1 (fun a b => by rw [one_mul, σZ4_eq_int]) (fun a b => by rw [one_mul, σZ4_eq_int])]
        push_cast; simp)
      (by rw [hneg_fast]; exact hY00 i j)
      (by rw [hneg_fast]; exact hY01 i j)
      (by rw [hneg_fast]; exact hY10 i j)
      (by rw [hneg_fast]; exact hY11 i j)
  constructor
  · exact sub_eq_zero.mp (by simpa [Matrix.mul_sub, Matrix.sub_mul] using hXZ)
  · exact sub_eq_zero.mp (by simpa [Matrix.mul_sub, Matrix.sub_mul] using hYZ)

/-- Logical 1-local matrix `tab1Local i j = cmpEnc4ᴴ * (σZ 4 i * σZ 4 j) * cmpEnc4` (`tab:1local`). -/
def tab1Local (i j : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  if i = j then matI2
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then
    (-(2 / 3 : ℂ)) • matZ2 - (1 / 3 : ℂ) • matI2
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then
    (-((Real.sqrt 3 : ℂ)⁻¹)) • matX2 + (1 / 3 : ℂ) • matZ2 - (1 / 3 : ℂ) • matI2
  else
    ((Real.sqrt 3 : ℂ)⁻¹) • matX2 + (1 / 3 : ℂ) • matZ2 - (1 / 3 : ℂ) • matI2

/-- Exact integer table of `(4 • E₀₀, 4√3 • E₀₁, 4√3 • E₁₀, 12 • E₁₁)` for `tab1Local i j`. -/
def tab1Int (i j : Fin 4) : ℤ × ℤ × ℤ × ℤ :=
  if i = j then (4, 0, 0, 12)
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then (-4, 0, 0, 4)
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then (0, -4, -4, -8)
  else (0, 4, 4, -8)

/-- **Exact Table `tab:1local`** for ALL 16 pairs `(i, j) : Fin 4 × Fin 4`! -/
theorem cmpEnc4_tab1Local (i j : Fin 4) :
    cmpEnc4ᴴ * (σZ 4 i * σZ 4 j) * cmpEnc4 = tab1Local i j := by
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt3_ne_zero_c
  refine enc_proj_eq_of_int (mulInt16 (pauliZInt i) (pauliZInt j)) (1 * 1)
    (mul_eq_int16 _ _ 1 1 (fun r c => by rw [one_mul, σZ4_eq_int]) (fun r c => by rw [one_mul, σZ4_eq_int]))
    (tab1Int i j).1 (tab1Int i j).2.1 (tab1Int i j).2.2.1 (tab1Int i j).2.2.2
    (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
    (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
    (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
    (by rw [sum_mulInt16_eq_fast]; revert i j; decide +kernel)
    (tab1Local i j) ?_ ?_ ?_ ?_ <;>
  · fin_cases i <;> fin_cases j <;>
    · simp only [tab1Int, tab1Local, matI2, matX2, matZ2, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
      norm_num
      try (rw [div_eq_mul_inv, mul_inv]; ring)

/-- **Exact Heisenberg Projection for All 6 Bonds of `K_4`**:
    `cmpEnc4ᴴ * heisenberg 4 i j * cmpEnc4 = 3 • tab1Local i j` for `i ≠ j`! -/
theorem cmpEnc4_heisenberg_eq_three_tab1Local {i j : Fin 4} (_hij : i ≠ j) :
    cmpEnc4ᴴ * heisenberg 4 i j * cmpEnc4 = (3 : ℂ) • tab1Local i j := by
  unfold heisenberg
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  have ⟨hXZ, hYZ⟩ := cmpEnc4_pauli_isotropy i j
  rw [hXZ, hYZ, cmpEnc4_tab1Local i j]
  ext r c; simp [smul_eq_mul]; ring

/-- **Universal Real 1-Local Simulation**:
    For ANY `α, β : ℝ`, the physical Heisenberg perturbation
    `H_1 = (α / √3) • h_{0, 3} + ((α / √3 - β) / 2) • h_{0, 2}`
    satisfies **EXACTLY**:
    `cmpEnc4ᴴ * H_1 * cmpEnc4 = α • X_L + β • Z_L + ((β - √3 * α) / 2) • I_2`! -/
theorem cmpEnc4_one_local_universal (α β : ℝ) :
    let H1 : Matrix (Fin 16) (Fin 16) ℂ :=
      (((α / Real.sqrt 3 : ℝ) : ℂ)) • heisenberg 4 0 3 +
      ((((α / Real.sqrt 3 - β) / 2 : ℝ) : ℂ)) • heisenberg 4 0 2
    cmpEnc4ᴴ * H1 * cmpEnc4 =
      (α : ℂ) • matX2 + (β : ℂ) • matZ2 + ((((β - Real.sqrt 3 * α) / 2 : ℝ) : ℂ)) • matI2 := by
  intro H1
  have h03 := cmpEnc4_heisenberg_eq_three_tab1Local (i := 0) (j := 3) (by decide)
  have h02 := cmpEnc4_heisenberg_eq_three_tab1Local (i := 0) (j := 2) (by decide)
  dsimp [H1]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, h03, h02]
  have hne : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt3_ne_zero_c
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := sqrt3_sq_c
  ext r c
  fin_cases r <;> fin_cases c <;>
  · simp only [tab1Local, matI2, matX2, matZ2, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
    norm_num
    push_cast
    field_simp [hne]
    ring_nf
    rw [hsq]

end
end QMC.Preconditions.CMP
