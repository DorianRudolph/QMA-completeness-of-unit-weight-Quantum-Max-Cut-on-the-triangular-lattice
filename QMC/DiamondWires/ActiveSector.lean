import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic
import QMC.Spin.Operators
import QMC.Spin.SymmetryReduction
import QMC.LinearAlgebra.PSDCheck
import QMC.DiamondWires.SpinCell
import QMC.DiamondWires.MatrixAnalysis

/-!
# Active Triplet Sector Reduction (`lem:active`, Section 4.1)

Formalizes Section 4.1 of the paper:
1. **Exact integer eigenvalue certificates** for `H₁ = h + v·C` (`a < -4403/2000`) and
   `H₂ = h + v·C + D·w` (`b ≥ -49029/20000 > -4903/2000`), verified `by decide` and lifted
   from the `S^z = 0` sector to all 64 states via `posSemidef_of_spinInvariant_zeroSector`.
2. **12-element tetrahedral subgroup `G₁₂ ⊂ SU(2)`**: exact finite-sum 1-qubit depolarization
   and 2-qubit Werner twirling (`c₀ P_sing + c₁ P_trip`) over Gaussian half-integers.
3. **Exterior-preserving singlet-teleportation state replacement** for an inactive diamond
   adjacent to an active diamond, and full-wire singlet replacement for an all-inactive wire
   of length `m ≥ 4`.
4. **Main theorem (`lem_active`)**: In any diamond-wire network where every wire has length
   `m ≥ 4`, every ground state lies in the all-active triplet diagonal sector, and
   `groundEnergy H_phys = M / 4 + groundEnergy H_active`.
-/

namespace QMC.DiamondWires.ActiveSector

open Matrix BigOperators Finset QMC.Spin QMC.Reduction QMC.LinearAlgebra QMC.DiamondWires
open scoped ComplexOrder Kronecker

/-! ## Section 1: Exact Integer Certificates for `H₁` and `H₂` -/

/-- Lexicographic label `(A+B, C, D, v)` for weight-3 bitstrings on 5 qubits `(0=A, 1=B, 2=C, 3=D, 4=v)`. -/
def x1Full (s : Fin 32) : ℤ :=
  let a := if s.val.testBit 0 then 1 else 0
  let b := if s.val.testBit 1 then 1 else 0
  let c := if s.val.testBit 2 then 1 else 0
  let d := if s.val.testBit 3 then 1 else 0
  let v := if s.val.testBit 4 then 1 else 0
  if a + b + c + d + v != 3 then 0
  else match a + b, c, d, v with
  | 0, 1, 1, 1 => 733
  | 1, 0, 1, 1 => 630
  | 1, 1, 0, 1 => 434
  | 1, 1, 1, 0 => 331
  | 2, 0, 0, 1 => 1395
  | 2, 0, 1, 0 => 135
  | 2, 1, 0, 0 => 527
  | _, _, _, _ => 0

/-- Lexicographic label `(A+B, C, D, v, w)` for weight-3 bitstrings on 6 qubits
    `(0=A, 1=B, 2=C, 3=D, 4=v, 5=w)`. -/
def x2Full (s : Fin 64) : ℤ :=
  let a := if s.val.testBit 0 then 1 else 0
  let b := if s.val.testBit 1 then 1 else 0
  let c := if s.val.testBit 2 then 1 else 0
  let d := if s.val.testBit 3 then 1 else 0
  let v := if s.val.testBit 4 then 1 else 0
  let w := if s.val.testBit 5 then 1 else 0
  if a + b + c + d + v + w != 3 then 0
  else match a + b, c, d, v, w with
  | 0, 0, 1, 1, 1 => 472
  | 0, 1, 0, 1, 1 => 472
  | 0, 1, 1, 0, 1 => 968
  | 0, 1, 1, 1, 0 => 968
  | 1, 0, 0, 1, 1 => 673
  | 1, 0, 1, 0, 1 => 328
  | 1, 0, 1, 1, 0 => 841
  | 1, 1, 0, 0, 1 => 841
  | 1, 1, 0, 1, 0 => 328
  | 1, 1, 1, 0, 0 => 673
  | 2, 0, 0, 0, 1 => 968
  | 2, 0, 0, 1, 0 => 968
  | 2, 0, 1, 0, 0 => 472
  | 2, 1, 0, 0, 0 => 472
  | _, _, _, _, _ => 0

/-- Signed-basis bond action of `4 (s_i · s_j)` when the bond connects one tip and one non-tip:
    `+x_s` if `s_i = s_j`, and `-x_s - 2 x_{Swap_{ij} s}` if `s_i ≠ s_j`. -/
def signedBondInt (n : ℕ) (i j : Fin n) (x : Fin (2 ^ n) → ℤ) (s : Fin (2 ^ n)) : ℤ :=
  if s.val.testBit i.val == s.val.testBit j.val then x s
  else -x s - 2 * x (bitSwap n i j s)

/-- Signed-basis action of `4 H₁` on 5 qubits. -/
def h1Signed4 (x : Fin 32 → ℤ) (s : Fin 32) : ℤ :=
  signedBondInt 5 ⟨0, by omega⟩ ⟨2, by omega⟩ x s +
  signedBondInt 5 ⟨1, by omega⟩ ⟨2, by omega⟩ x s +
  signedBondInt 5 ⟨0, by omega⟩ ⟨3, by omega⟩ x s +
  signedBondInt 5 ⟨1, by omega⟩ ⟨3, by omega⟩ x s +
  signedBondInt 5 ⟨4, by omega⟩ ⟨2, by omega⟩ x s

/-- Signed-basis action of `4 H₂` on 6 qubits. -/
def h2Signed4 (x : Fin 64 → ℤ) (s : Fin 64) : ℤ :=
  signedBondInt 6 ⟨0, by omega⟩ ⟨2, by omega⟩ x s +
  signedBondInt 6 ⟨1, by omega⟩ ⟨2, by omega⟩ x s +
  signedBondInt 6 ⟨0, by omega⟩ ⟨3, by omega⟩ x s +
  signedBondInt 6 ⟨1, by omega⟩ ⟨3, by omega⟩ x s +
  signedBondInt 6 ⟨4, by omega⟩ ⟨2, by omega⟩ x s +
  signedBondInt 6 ⟨3, by omega⟩ ⟨5, by omega⟩ x s

/-- Kernel-verified integer certificate for `H₁`: `[(2000 H₁ + 4403 I) x₁]_s ≤ -95` for all
    weight-3 strings, with `x₁` strictly positive on weight 3 and symmetric under `A ↔ B`. -/
lemma h1_int_cert :
    (∀ s : Fin 32, popcount 5 s = 3 → 0 < x1Full s ∧ 500 * h1Signed4 x1Full s + 4403 * x1Full s ≤ -95) ∧
    (∀ s : Fin 32, popcount 5 s ≠ 3 → x1Full s = 0) ∧
    (∀ s : Fin 32, x1Full (bitSwap 5 ⟨0, by omega⟩ ⟨1, by omega⟩ s) = x1Full s) := by
  decide

/-- Kernel-verified integer certificate for `H₂`: `[(20000 H₂ + 49029 I) x₂]_s ≥ 72 > 0` for all
    weight-3 strings, with `x₂` strictly positive on weight 3. -/
lemma h2_int_cert :
    (∀ s : Fin 64, popcount 6 s = 3 → 0 < x2Full s ∧ 72 ≤ 5000 * h2Signed4 x2Full s + 49029 * x2Full s) ∧
    (∀ s : Fin 64, popcount 6 s ≠ 3 → x2Full s = 0) := by
  decide

/-- Physical 5-qubit operator `H₁ = (s_A + s_B)·(s_C + s_D) + s_v·s_C`. -/
noncomputable def H1Op : Matrix (Fin 32) (Fin 32) ℂ :=
  spinDot 5 ⟨0, by omega⟩ ⟨2, by omega⟩ + spinDot 5 ⟨1, by omega⟩ ⟨2, by omega⟩ +
  spinDot 5 ⟨0, by omega⟩ ⟨3, by omega⟩ + spinDot 5 ⟨1, by omega⟩ ⟨3, by omega⟩ +
  spinDot 5 ⟨4, by omega⟩ ⟨2, by omega⟩

/-- Physical 6-qubit operator `H₂ = (s_A + s_B)·(s_C + s_D) + s_v·s_C + s_D·s_w`. -/
noncomputable def H2Op : Matrix (Fin 64) (Fin 64) ℂ :=
  spinDot 6 ⟨0, by omega⟩ ⟨2, by omega⟩ + spinDot 6 ⟨1, by omega⟩ ⟨2, by omega⟩ +
  spinDot 6 ⟨0, by omega⟩ ⟨3, by omega⟩ + spinDot 6 ⟨1, by omega⟩ ⟨3, by omega⟩ +
  spinDot 6 ⟨4, by omega⟩ ⟨2, by omega⟩ + spinDot 6 ⟨3, by omega⟩ ⟨5, by omega⟩

/-- Sign factor `(-1)^{C + D}` for qubits `2 = C, 3 = D`. -/
def tipSign (n : ℕ) (s : Fin (2 ^ n)) : ℤ :=
  if s.val.testBit 2 != s.val.testBit 3 then -1 else 1

private lemma tipSign_sq (n : ℕ) (s : Fin (2 ^ n)) : tipSign n s * tipSign n s = 1 := by
  unfold tipSign; split_ifs <;> decide

private lemma tipSign_bitSwap_oneTip {n : ℕ} {i j : Fin n}
    (h1 : (i.val = 2 ∨ i.val = 3) ∧ (j.val ≠ 2 ∧ j.val ≠ 3) ∨
          (j.val = 2 ∨ j.val = 3) ∧ (i.val ≠ 2 ∧ i.val ≠ 3))
    (s : Fin (2 ^ n)) (hne : s.val.testBit i.val ≠ s.val.testBit j.val) :
    tipSign n (bitSwap n i j s) = -tipSign n s := by
  have h2 := bitSwap_testBit n i j s 2
  have h3 := bitSwap_testBit n i j s 3
  unfold tipSign
  rcases h1 with ⟨hi | hi, hj2, hj3⟩ | ⟨hj | hj, hi2, hi3⟩
  · have h2' : (bitSwap n i j s).val.testBit 2 = s.val.testBit j.val := by
      rw [h2]; split_ifs <;> first | rfl | omega
    have h3' : (bitSwap n i j s).val.testBit 3 = s.val.testBit 3 := by
      rw [h3]; split_ifs <;> first | rfl | omega
    rw [h2', h3']; rw [hi] at hne
    cases hA : s.val.testBit 2 <;> cases hB : s.val.testBit j.val <;> cases hC : s.val.testBit 3 <;>
      simp_all
  · have h2' : (bitSwap n i j s).val.testBit 2 = s.val.testBit 2 := by
      rw [h2]; split_ifs <;> first | rfl | omega
    have h3' : (bitSwap n i j s).val.testBit 3 = s.val.testBit j.val := by
      rw [h3]; split_ifs <;> first | rfl | omega
    rw [h2', h3']; rw [hi] at hne
    cases hA : s.val.testBit 3 <;> cases hB : s.val.testBit j.val <;> cases hC : s.val.testBit 2 <;>
      simp_all
  · have h2' : (bitSwap n i j s).val.testBit 2 = s.val.testBit i.val := by
      rw [h2]; split_ifs <;> first | rfl | omega
    have h3' : (bitSwap n i j s).val.testBit 3 = s.val.testBit 3 := by
      rw [h3]; split_ifs <;> first | rfl | omega
    rw [h2', h3']; rw [hj] at hne
    cases hA : s.val.testBit 2 <;> cases hB : s.val.testBit i.val <;> cases hC : s.val.testBit 3 <;>
      simp_all
  · have h2' : (bitSwap n i j s).val.testBit 2 = s.val.testBit 2 := by
      rw [h2]; split_ifs <;> first | rfl | omega
    have h3' : (bitSwap n i j s).val.testBit 3 = s.val.testBit i.val := by
      rw [h3]; split_ifs <;> first | rfl | omega
    rw [h2', h3']; rw [hj] at hne
    cases hA : s.val.testBit 3 <;> cases hB : s.val.testBit i.val <;> cases hC : s.val.testBit 2 <;>
      simp_all

/-- Entrywise formula for `4 • spinDot n i j *ᵥ v` on any vector `v`. -/
private lemma four_spinDot_mulVec {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (v : Fin (2 ^ n) → ℂ) (s : Fin (2 ^ n)) :
    (((4 : ℂ) • spinDot n i j) *ᵥ v) s = (2 : ℂ) * v (bitSwap n i j s) - v s := by
  have h4 : (4 : ℂ) • spinDot n i j = (2 : ℂ) • swapOp n i j - 1 := by
    unfold spinDot
    rw [smul_smul, show (4 : ℂ) * (4 : ℂ)⁻¹ = 1 by norm_num, one_smul,
      heisenberg_eq_two_swap_sub_one n hij]
  rw [h4, sub_mulVec, Matrix.smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  congr 2
  simp only [mulVec, dotProduct, swapOp, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (bitSwap n i j s)]
  · simp [bitSwap_bitSwap]
  · intro b _ hb
    simp only [ite_eq_right_iff]
    intro heq
    exact absurd (by rw [heq, bitSwap_bitSwap]) hb
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Sign-conjugated action of `4 • spinDot n i j` matches `signedBondInt`. -/
private lemma four_spinDot_signed_mulVec {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (h1 : (i.val = 2 ∨ i.val = 3) ∧ (j.val ≠ 2 ∧ j.val ≠ 3) ∨
          (j.val = 2 ∨ j.val = 3) ∧ (i.val ≠ 2 ∧ i.val ≠ 3))
    (x : Fin (2 ^ n) → ℤ) (s : Fin (2 ^ n)) :
    ((tipSign n s : ℂ)) * (((4 : ℂ) • spinDot n i j) *ᵥ (fun t => ((tipSign n t * x t : ℤ) : ℂ))) s =
      ((signedBondInt n i j x s : ℤ) : ℂ) := by
  rw [four_spinDot_mulVec hij]
  unfold signedBondInt
  by_cases hbit : s.val.testBit i.val = s.val.testBit j.val
  · have hsw : bitSwap n i j s = s := by
      ext
      refine Nat.eq_of_testBit_eq fun k => ?_
      rw [bitSwap_testBit]
      split_ifs with hki hkj
      · rw [hki, hbit]
      · rw [hkj, ← hbit]
      · rfl
    simp only [hbit, beq_self_eq_true, ↓reduceIte, hsw, Int.cast_mul]
    have hsq : ((tipSign n s : ℤ) : ℂ) * ((tipSign n s : ℤ) : ℂ) = 1 := by
      exact_mod_cast tipSign_sq n s
    linear_combination (x s : ℂ) * hsq
  · have hbeq : (s.val.testBit i.val == s.val.testBit j.val) = false := beq_false_of_ne hbit
    have hsign := tipSign_bitSwap_oneTip h1 s hbit
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hsign, Int.cast_mul, Int.cast_neg, Int.cast_sub,
      Int.cast_ofNat]
    have hsq : ((tipSign n s : ℤ) : ℂ) * ((tipSign n s : ℤ) : ℂ) = 1 := by
      exact_mod_cast tipSign_sq n s
    linear_combination (-((x s : ℂ)) - 2 * ((x (bitSwap n i j s) : ℂ))) * hsq

/-- Explicit unnormalized trial vector `u₁` for `H₁` on 5 qubits. -/
private def u1Trial : Fin 32 → ℂ := fun s => ((tipSign 5 s * x1Full s : ℤ) : ℂ)

private lemma u1Trial_rayleigh_neg : 2000 * rayleigh H1Op u1Trial + 4403 * normSq u1Trial < 0 := by
  have hdot : star u1Trial ⬝ᵥ (((2000 : ℂ) • H1Op + (4403 : ℂ) • (1 : Matrix (Fin 32) (Fin 32) ℂ)) *ᵥ u1Trial) =
      ∑ s : Fin 32, ((x1Full s * (500 * h1Signed4 x1Full s + 4403 * x1Full s) : ℤ) : ℂ) := by
    have h2000 : (2000 : ℂ) • H1Op = (500 : ℂ) • ((4 : ℂ) • H1Op) := by
      rw [smul_smul]; norm_num
    rw [add_mulVec, h2000, Matrix.smul_mulVec (500 : ℂ), Matrix.smul_mulVec (4403 : ℂ), one_mulVec]
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hH1 : (((4 : ℂ) • H1Op) *ᵥ u1Trial) s = ((tipSign 5 s : ℂ)) * ((h1Signed4 x1Full s : ℤ) : ℂ) := by
      have hsum : (4 : ℂ) • H1Op =
          (4 : ℂ) • spinDot 5 ⟨0, by omega⟩ ⟨2, by omega⟩ +
          (4 : ℂ) • spinDot 5 ⟨1, by omega⟩ ⟨2, by omega⟩ +
          (4 : ℂ) • spinDot 5 ⟨0, by omega⟩ ⟨3, by omega⟩ +
          (4 : ℂ) • spinDot 5 ⟨1, by omega⟩ ⟨3, by omega⟩ +
          (4 : ℂ) • spinDot 5 ⟨4, by omega⟩ ⟨2, by omega⟩ := by
        unfold H1Op; simp only [smul_add]
      have hts_sq : ((tipSign 5 s : ℤ) : ℂ) * ((tipSign 5 s : ℤ) : ℂ) = 1 := by
        exact_mod_cast tipSign_sq 5 s
      have hb02 : ((tipSign 5 s : ℂ)) * (((4 : ℂ) • spinDot 5 ⟨0, by omega⟩ ⟨2, by omega⟩) *ᵥ u1Trial) s =
          ((signedBondInt 5 ⟨0, by omega⟩ ⟨2, by omega⟩ x1Full s : ℤ) : ℂ) :=
        four_spinDot_signed_mulVec (n := 5) (by decide) (Or.inr ⟨Or.inl rfl, by decide, by decide⟩) x1Full s
      have hb12 : ((tipSign 5 s : ℂ)) * (((4 : ℂ) • spinDot 5 ⟨1, by omega⟩ ⟨2, by omega⟩) *ᵥ u1Trial) s =
          ((signedBondInt 5 ⟨1, by omega⟩ ⟨2, by omega⟩ x1Full s : ℤ) : ℂ) :=
        four_spinDot_signed_mulVec (n := 5) (by decide) (Or.inr ⟨Or.inl rfl, by decide, by decide⟩) x1Full s
      have hb03 : ((tipSign 5 s : ℂ)) * (((4 : ℂ) • spinDot 5 ⟨0, by omega⟩ ⟨3, by omega⟩) *ᵥ u1Trial) s =
          ((signedBondInt 5 ⟨0, by omega⟩ ⟨3, by omega⟩ x1Full s : ℤ) : ℂ) :=
        four_spinDot_signed_mulVec (n := 5) (by decide) (Or.inr ⟨Or.inr rfl, by decide, by decide⟩) x1Full s
      have hb13 : ((tipSign 5 s : ℂ)) * (((4 : ℂ) • spinDot 5 ⟨1, by omega⟩ ⟨3, by omega⟩) *ᵥ u1Trial) s =
          ((signedBondInt 5 ⟨1, by omega⟩ ⟨3, by omega⟩ x1Full s : ℤ) : ℂ) :=
        four_spinDot_signed_mulVec (n := 5) (by decide) (Or.inr ⟨Or.inr rfl, by decide, by decide⟩) x1Full s
      have hb42 : ((tipSign 5 s : ℂ)) * (((4 : ℂ) • spinDot 5 ⟨4, by omega⟩ ⟨2, by omega⟩) *ᵥ u1Trial) s =
          ((signedBondInt 5 ⟨4, by omega⟩ ⟨2, by omega⟩ x1Full s : ℤ) : ℂ) :=
        four_spinDot_signed_mulVec (n := 5) (by decide) (Or.inr ⟨Or.inl rfl, by decide, by decide⟩) x1Full s
      have htot : ((tipSign 5 s : ℂ)) * (((4 : ℂ) • H1Op) *ᵥ u1Trial) s = ((h1Signed4 x1Full s : ℤ) : ℂ) := by
        rw [hsum]
        simp only [add_mulVec, Pi.add_apply, mul_add]
        rw [hb02, hb12, hb03, hb13, hb42]
        unfold h1Signed4
        simp only [Int.cast_add]
      set ts : ℂ := ((tipSign 5 s : ℤ) : ℂ)
      set hs : ℂ := ((h1Signed4 x1Full s : ℤ) : ℂ)
      calc (((4 : ℂ) • H1Op) *ᵥ u1Trial) s
          = (ts * ts) * (((4 : ℂ) • H1Op) *ᵥ u1Trial) s := by rw [hts_sq, one_mul]
        _ = ts * (ts * (((4 : ℂ) • H1Op) *ᵥ u1Trial) s) := by ring
        _ = ts * hs := by rw [htot]
    rw [hH1]
    have hstar_u : star (u1Trial s) = ((tipSign 5 s : ℤ) : ℂ) * ((x1Full s : ℤ) : ℂ) := by
      unfold u1Trial; rw [Int.cast_mul, star_mul', RCLike.star_def, map_intCast,
        map_intCast, mul_comm]
    have hts_sq : ((tipSign 5 s : ℤ) : ℂ) * ((tipSign 5 s : ℤ) : ℂ) = 1 := by
      exact_mod_cast tipSign_sq 5 s
    rw [hstar_u]
    simp only [Int.cast_mul, Int.cast_add, Int.cast_ofNat]
    set ts : ℂ := ((tipSign 5 s : ℤ) : ℂ)
    set xs : ℂ := ((x1Full s : ℤ) : ℂ)
    set hs : ℂ := ((h1Signed4 x1Full s : ℤ) : ℂ)
    have hus : u1Trial s = ts * xs := by unfold u1Trial; dsimp only [ts, xs]; exact Int.cast_mul _ _
    rw [hus]
    linear_combination (500 * xs * hs + 4403 * xs * xs) * hts_sq
  have hre : 2000 * rayleigh H1Op u1Trial + 4403 * normSq u1Trial =
      ((∑ s : Fin 32, x1Full s * (500 * h1Signed4 x1Full s + 4403 * x1Full s) : ℤ) : ℝ) := by
    have h1 : (star u1Trial ⬝ᵥ (((2000 : ℂ) • H1Op + (4403 : ℂ) • (1 : Matrix (Fin 32) (Fin 32) ℂ)) *ᵥ u1Trial)).re =
        2000 * rayleigh H1Op u1Trial + 4403 * normSq u1Trial := by
      rw [add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.add_re]
      have hr1 : ((2000 : ℂ) * (star u1Trial ⬝ᵥ (H1Op *ᵥ u1Trial))).re = 2000 * rayleigh H1Op u1Trial := by
        unfold rayleigh; simp [Complex.mul_re]
      have hr2 : ((4403 : ℂ) * (star u1Trial ⬝ᵥ u1Trial)).re = 4403 * normSq u1Trial := by
        rw [← normSq_eq_dotProduct_re]; simp [Complex.mul_re]
      linarith only [hr1, hr2]
    rw [← h1, hdot, Complex.re_sum]
    simp [Int.cast_sum]
  rw [hre]
  have hneg_int : (∑ s : Fin 32, x1Full s * (500 * h1Signed4 x1Full s + 4403 * x1Full s) : ℤ) < 0 := by
    have hle0 : ∀ s ∈ (Finset.univ : Finset (Fin 32)),
        x1Full s * (500 * h1Signed4 x1Full s + 4403 * x1Full s) ≤ 0 := fun s _ => by
      by_cases hp : popcount 5 s = 3
      · obtain ⟨hpos, hneg⟩ := h1_int_cert.1 s hp
        exact (mul_neg_of_pos_of_neg hpos (lt_of_le_of_lt hneg (by decide))).le
      · rw [h1_int_cert.2.1 s hp, zero_mul]
    have hlt28 : x1Full ⟨28, by omega⟩ * (500 * h1Signed4 x1Full ⟨28, by omega⟩ + 4403 * x1Full ⟨28, by omega⟩) < 0 := by
      have hp : popcount 5 ⟨28, by omega⟩ = 3 := by decide
      obtain ⟨hpos, hneg⟩ := h1_int_cert.1 ⟨28, by omega⟩ hp
      exact mul_neg_of_pos_of_neg hpos (lt_of_le_of_lt hneg (by decide))
    have hsum_lt := Finset.sum_lt_sum hle0 ⟨⟨28, by omega⟩, Finset.mem_univ _, hlt28⟩
    simpa using hsum_lt
  exact_mod_cast hneg_int

private lemma exists_normalized_triplet_vec (H : Matrix (Fin 32) (Fin 32) ℂ) (u : Fin 32 → ℂ)
    (hu_pos : 0 < normSq u)
    (hu_swap : swapOp 5 ⟨0, by omega⟩ ⟨1, by omega⟩ *ᵥ u = u)
    (hray : 2000 * rayleigh H u + 4403 * normSq u < 0) :
    ∃ v : Fin 32 → ℂ, normSq v = 1 ∧ swapOp 5 ⟨0, by omega⟩ ⟨1, by omega⟩ *ᵥ v = v ∧
      rayleigh H v < -(4403 : ℝ) / 2000 := by
  let c : ℝ := (Real.sqrt (normSq u))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hu_pos)
  have hns_v : c ^ 2 * normSq u = 1 := by
    dsimp only [c]; rw [inv_pow, Real.sq_sqrt hu_pos.le, inv_mul_cancel₀ hu_pos.ne']
  refine ⟨((c : ℝ) : ℂ) • u, ?_, ?_, ?_⟩
  · rw [← normSqG_eq_normSq, normSq_smul, normSqG_eq_normSq, Complex.normSq_ofReal, ← sq, hns_v]
  · rw [Matrix.mulVec_smul, hu_swap]
  · have hray_v : rayleigh H (((c : ℝ) : ℂ) • u) = c ^ 2 * rayleigh H u := by
      unfold rayleigh
      rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        RCLike.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sq]
    rw [hray_v]
    have hmul : c ^ 2 * (2000 * rayleigh H u + 4403 * normSq u) < c ^ 2 * 0 :=
      mul_lt_mul_of_pos_left hray (sq_pos_of_pos hc_pos)
    linarith only [hmul, hns_v]

private lemma u1Trial_pos : 0 < normSq u1Trial := by
  have hmem : popcount 5 ⟨28, by omega⟩ = 3 := by decide
  have hxpos : 0 < x1Full ⟨28, by omega⟩ := (h1_int_cert.1 ⟨28, by omega⟩ hmem).1
  have hne : u1Trial ⟨28, by omega⟩ ≠ 0 := by
    unfold u1Trial
    have hs : tipSign 5 ⟨28, by omega⟩ ≠ 0 := by unfold tipSign; split_ifs <;> decide
    have hm : tipSign 5 ⟨28, by omega⟩ * x1Full ⟨28, by omega⟩ ≠ 0 := mul_ne_zero hs hxpos.ne'
    exact_mod_cast hm
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨⟨28, by omega⟩, Finset.mem_univ _, Complex.normSq_pos.mpr hne⟩

private lemma u1Trial_swap : swapOp 5 ⟨0, by omega⟩ ⟨1, by omega⟩ *ᵥ u1Trial = u1Trial := by
  ext s
  have hsw_apply : (swapOp 5 ⟨0, by omega⟩ ⟨1, by omega⟩ *ᵥ u1Trial) s =
      u1Trial (bitSwap 5 ⟨0, by omega⟩ ⟨1, by omega⟩ s) := by
    simp only [mulVec, dotProduct, swapOp, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (bitSwap 5 ⟨0, by omega⟩ ⟨1, by omega⟩ s)]
    · simp [bitSwap_bitSwap]
    · intro b _ hb; simp only [ite_eq_right_iff]; intro h; exact absurd (by rw [h, bitSwap_bitSwap]) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsw_apply]
  unfold u1Trial
  have hx : x1Full (bitSwap 5 ⟨0, by omega⟩ ⟨1, by omega⟩ s) = x1Full s := h1_int_cert.2.2 s
  have hts : tipSign 5 (bitSwap 5 ⟨0, by omega⟩ ⟨1, by omega⟩ s) = tipSign 5 s := by
    unfold tipSign
    have h2 := bitSwap_testBit 5 ⟨0, by omega⟩ ⟨1, by omega⟩ s 2
    have h3 := bitSwap_testBit 5 ⟨0, by omega⟩ ⟨1, by omega⟩ s 3
    rw [h2, h3]; simp
  rw [hx, hts]

attribute [irreducible] H1Op u1Trial

/-- **Upper bound on `E(H₁)`** (`a < -4403/2000`):
    There exists a unit vector `v₁` in the triplet subspace of `(A, B)` with
    `⟨v₁, H₁ v₁⟩ < -4403 / 2000`. -/
theorem exists_H1_triplet_vec :
    ∃ v : Fin 32 → ℂ, normSq v = 1 ∧ swapOp 5 ⟨0, by omega⟩ ⟨1, by omega⟩ *ᵥ v = v ∧
      rayleigh H1Op v < -(4403 : ℝ) / 2000 :=
  exists_normalized_triplet_vec H1Op u1Trial u1Trial_pos u1Trial_swap u1Trial_rayleigh_neg

/-- Signed-basis symmetry matrix for `H₂` on the `popcount = 3` sector of 6 qubits. -/
private def h2SignDiag : Matrix (Fin 64) (Fin 64) ℂ :=
  Matrix.diagonal fun s => ((tipSign 6 s : ℤ) : ℂ)

private lemma h2SignDiag_isHermitian : h2SignDiag.IsHermitian := by
  ext i j
  simp only [h2SignDiag, conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private lemma h2SignDiag_mul_self : h2SignDiag * h2SignDiag = 1 := by
  ext i j
  simp only [h2SignDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · exact_mod_cast tipSign_sq 6 i
  · rfl

/-- **Lower bound on `E(H₂)`** (`b ≥ -49029/20000 > -4903/2000`):
    On all 64 states of 6 qubits, `20000 • H₂ + 49029 • I` is positive semidefinite! -/
theorem H2Op_rayleigh_lower_bound (v : Fin 64 → ℂ) :
    -(49029 : ℝ) / 20000 * normSq v ≤ rayleigh H2Op v := by
  let M : Matrix (Fin 64) (Fin 64) ℂ := (20000 : ℂ) • H2Op + (49029 : ℂ) • 1
  have hM_herm : M.IsHermitian := by
    have hH2 : H2Op.IsHermitian := by
      unfold H2Op
      exact (((((spinDot_isHermitian _ _ _).add (spinDot_isHermitian _ _ _)).add
        (spinDot_isHermitian _ _ _)).add (spinDot_isHermitian _ _ _)).add
        (spinDot_isHermitian _ _ _)).add (spinDot_isHermitian _ _ _)
    dsimp only [M]
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one,
      hH2.eq]
    simp
  have hM_inv : IsSpinInvariant 6 M := by
    have hsd : ∀ (i j : Fin 6), i ≠ j → IsSpinInvariant 6 (spinDot 6 i j) := fun i j hij => by
      unfold spinDot; exact IsSpinInvariant.smul _ (IsSpinInvariant.heisenberg 6 hij)
    have hH2 : IsSpinInvariant 6 H2Op := by
      unfold H2Op
      exact (((((hsd _ _ (by decide)).add (hsd _ _ (by decide))).add
        (hsd _ _ (by decide))).add (hsd _ _ (by decide))).add
        (hsd _ _ (by decide))).add (hsd _ _ (by decide))
    exact (IsSpinInvariant.smul _ hH2).add (IsSpinInvariant.smul _ (IsSpinInvariant.one 6))
  have hM_zero : (sectorBlock 6 3 M).PosSemidef := by
    -- Conjugate by `D = sectorBlock 6 3 h2SignDiag` (`D = Dᴴ`, `D² = 1`), then apply
    -- `posSemidef_of_posVec_nonposOffDiag`!
    let D : Matrix (SectorIndex 6 3) (SectorIndex 6 3) ℂ :=
      Matrix.diagonal fun r => ((tipSign 6 r.1 : ℤ) : ℂ)
    let A : Matrix (SectorIndex 6 3) (SectorIndex 6 3) ℂ := D * sectorBlock 6 3 M * D
    have hD_herm : D.IsHermitian := by
      ext i j; simp only [D, conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hD_sq : D * D = 1 := by
      ext i j
      simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · exact_mod_cast tipSign_sq 6 i.1
      · rfl
    have hA_psd : A.PosSemidef := by
      -- Prove directly via the 10-line Perron-Frobenius positive-vector identity on `A`:
      -- `A` is real symmetric with nonpositive off-diagonal entries, and `(A *ᵥ x₂)_r ≥ 72 > 0`!
      have hA_herm : A.IsHermitian := by
        dsimp only [A]
        rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hD_herm.eq,
          (sectorBlock_isHermitian hM_herm).eq, Matrix.mul_assoc]
      -- Compute entries of `A`:
      have hA_real : ∀ r c : SectorIndex 6 3,
          A r c = ((if r = c then
            49029 + 5000 * (
              (if r.1.val.testBit 0 == r.1.val.testBit 2 then (1 : ℤ) else -1) +
              (if r.1.val.testBit 1 == r.1.val.testBit 2 then (1 : ℤ) else -1) +
              (if r.1.val.testBit 0 == r.1.val.testBit 3 then (1 : ℤ) else -1) +
              (if r.1.val.testBit 1 == r.1.val.testBit 3 then (1 : ℤ) else -1) +
              (if r.1.val.testBit 4 == r.1.val.testBit 2 then (1 : ℤ) else -1) +
              (if r.1.val.testBit 3 == r.1.val.testBit 5 then (1 : ℤ) else -1))
          else
            5000 * (
              (if c.1 = bitSwap 6 ⟨0, by omega⟩ ⟨2, by omega⟩ r.1 then (-2 : ℤ) else 0) +
              (if c.1 = bitSwap 6 ⟨1, by omega⟩ ⟨2, by omega⟩ r.1 then (-2 : ℤ) else 0) +
              (if c.1 = bitSwap 6 ⟨0, by omega⟩ ⟨3, by omega⟩ r.1 then (-2 : ℤ) else 0) +
              (if c.1 = bitSwap 6 ⟨1, by omega⟩ ⟨3, by omega⟩ r.1 then (-2 : ℤ) else 0) +
              (if c.1 = bitSwap 6 ⟨4, by omega⟩ ⟨2, by omega⟩ r.1 then (-2 : ℤ) else 0) +
              (if c.1 = bitSwap 6 ⟨3, by omega⟩ ⟨5, by omega⟩ r.1 then (-2 : ℤ) else 0)) : ℤ) : ℂ) := by
        intro r c
        have hsd_entry : ∀ (i j : Fin 6) (hij : i ≠ j)
            (h1 : (i.val = 2 ∨ i.val = 3) ∧ (j.val ≠ 2 ∧ j.val ≠ 3) ∨
                  (j.val = 2 ∨ j.val = 3) ∧ (i.val ≠ 2 ∧ i.val ≠ 3)),
            ((tipSign 6 r.1 : ℤ) : ℂ) * ((4 : ℂ) • spinDot 6 i j) r.1 c.1 * ((tipSign 6 c.1 : ℤ) : ℂ) =
              ((if r = c then (if r.1.val.testBit i.val == r.1.val.testBit j.val then (1 : ℤ) else -1)
                else (if c.1 = bitSwap 6 i j r.1 then (-2 : ℤ) else 0) : ℤ) : ℂ) := by
          intro i j hij h1
          have h4 : (4 : ℂ) • spinDot 6 i j = (2 : ℂ) • swapOp 6 i j - 1 := by
            unfold spinDot
            rw [smul_smul, show (4 : ℂ) * (4 : ℂ)⁻¹ = 1 by norm_num, one_smul,
              heisenberg_eq_two_swap_sub_one 6 hij]
          rw [h4]
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, swapOp, Matrix.of_apply,
            smul_eq_mul]
          by_cases hrc : r = c
          · subst hrc
            have hsq : ((tipSign 6 r.1 : ℤ) : ℂ) * ((tipSign 6 r.1 : ℤ) : ℂ) = 1 := by
              exact_mod_cast tipSign_sq 6 r.1
            have hsw_iff : r.1 = bitSwap 6 i j r.1 ↔ r.1.val.testBit i.val = r.1.val.testBit j.val := by
              constructor
              · intro heq
                have := congrArg (fun x : Fin 64 => x.val.testBit i.val) heq
                rw [bitSwap_testBit] at this; simpa using this
              · intro hb
                ext; refine Nat.eq_of_testBit_eq fun k => ?_
                rw [bitSwap_testBit]; split_ifs with hk1 hk2
                · rw [hk1, hb]
                · rw [hk2, ← hb]
                · rfl
            by_cases hb : r.1.val.testBit i.val = r.1.val.testBit j.val
            · have hsw : bitSwap 6 i j r.1 = r.1 := (hsw_iff.mpr hb).symm
              simp only [hsw, ↓reduceIte, hb, beq_self_eq_true, Int.cast_one]
              linear_combination hsq
            · have hsw : r.1 ≠ bitSwap 6 i j r.1 := fun h => hb (hsw_iff.mp h)
              have hbeq : (r.1.val.testBit i.val == r.1.val.testBit j.val) = false := beq_false_of_ne hb
              simp only [hsw, ↓reduceIte, hbeq, Bool.false_eq_true, Int.cast_neg, Int.cast_one]
              linear_combination -hsq
          · have hne1 : r.1 ≠ c.1 := fun h => hrc (Subtype.ext h)
            simp only [hrc, ↓reduceIte, hne1]
            by_cases hsw : c.1 = bitSwap 6 i j r.1
            · have hsw2 : r.1 = bitSwap 6 i j c.1 := by rw [hsw, bitSwap_bitSwap]
              have hbit_ne : r.1.val.testBit i.val ≠ r.1.val.testBit j.val := by
                intro hb
                apply hne1
                rw [hsw]; symm
                ext; refine Nat.eq_of_testBit_eq fun k => ?_
                rw [bitSwap_testBit]; split_ifs with hk1 hk2
                · rw [hk1, hb]
                · rw [hk2, ← hb]
                · rfl
              have hts := tipSign_bitSwap_oneTip h1 r.1 hbit_ne
              have hsq : ((tipSign 6 r.1 : ℤ) : ℂ) * ((tipSign 6 r.1 : ℤ) : ℂ) = 1 := by
                exact_mod_cast tipSign_sq 6 r.1
              have hi1 : (if r.1 = bitSwap 6 i j c.1 then (1 : ℂ) else 0) = 1 := ite_eq_left hsw2
              have hi2 : (if c.1 = bitSwap 6 i j r.1 then (-2 : ℤ) else 0) = -2 := ite_eq_left hsw
              rw [hi1, hi2, hsw, hts]
              simp only [Int.cast_neg, Int.cast_ofNat, mul_one, sub_zero]
              linear_combination -2 * hsq
            · have hsw2 : r.1 ≠ bitSwap 6 i j c.1 := fun h => hsw (by rw [h, bitSwap_bitSwap])
              rw [ite_eq_right_iff.mpr (fun h => absurd h hsw2),
                ite_eq_right_iff.mpr (fun h => absurd h hsw)]
              simp
        -- Combine all 6 bonds + 49029 I!
        simp only [A, D, Matrix.diagonal_mul, Matrix.mul_diagonal, sectorBlock, Matrix.submatrix_apply, M]
        have h20000 : (20000 : ℂ) • H2Op = (5000 : ℂ) • ((4 : ℂ) • H2Op) := by
          rw [smul_smul]; norm_num
        rw [h20000]
        have h4H2 : (4 : ℂ) • H2Op =
            (4 : ℂ) • spinDot 6 ⟨0, by omega⟩ ⟨2, by omega⟩ +
            (4 : ℂ) • spinDot 6 ⟨1, by omega⟩ ⟨2, by omega⟩ +
            (4 : ℂ) • spinDot 6 ⟨0, by omega⟩ ⟨3, by omega⟩ +
            (4 : ℂ) • spinDot 6 ⟨1, by omega⟩ ⟨3, by omega⟩ +
            (4 : ℂ) • spinDot 6 ⟨4, by omega⟩ ⟨2, by omega⟩ +
            (4 : ℂ) • spinDot 6 ⟨3, by omega⟩ ⟨5, by omega⟩ := by
          unfold H2Op; simp only [smul_add]
        rw [h4H2]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        have h02 := hsd_entry ⟨0, by omega⟩ ⟨2, by omega⟩ (by norm_num) (Or.inr ⟨Or.inl rfl, by norm_num, by norm_num⟩)
        have h12 := hsd_entry ⟨1, by omega⟩ ⟨2, by omega⟩ (by norm_num) (Or.inr ⟨Or.inl rfl, by norm_num, by norm_num⟩)
        have h03 := hsd_entry ⟨0, by omega⟩ ⟨3, by omega⟩ (by norm_num) (Or.inr ⟨Or.inr rfl, by norm_num, by norm_num⟩)
        have h13 := hsd_entry ⟨1, by omega⟩ ⟨3, by omega⟩ (by norm_num) (Or.inr ⟨Or.inr rfl, by norm_num, by norm_num⟩)
        have h42 := hsd_entry ⟨4, by omega⟩ ⟨2, by omega⟩ (by norm_num) (Or.inr ⟨Or.inl rfl, by norm_num, by norm_num⟩)
        have h35 := hsd_entry ⟨3, by omega⟩ ⟨5, by omega⟩ (by norm_num) (Or.inl ⟨Or.inr rfl, by norm_num, by norm_num⟩)
        have hsq : ((tipSign 6 r.1 : ℤ) : ℂ) * ((tipSign 6 r.1 : ℤ) : ℂ) = 1 := by
          exact_mod_cast tipSign_sq 6 r.1
        by_cases hrc : r = c
        · subst hrc
          simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at h02 h12 h03 h13 h42 h35 ⊢
          linear_combination 5000 * (h02 + h12 + h03 + h13 + h42 + h35) + 49029 * hsq
        · have hne1 : r.1 ≠ c.1 := fun h => hrc (Subtype.ext h)
          simp only [hrc, hne1, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at h02 h12 h03 h13 h42 h35 ⊢
          linear_combination 5000 * (h02 + h12 + h03 + h13 + h42 + h35)
      -- Now apply the Perron-Frobenius positive-vector quadratic form identity directly!
      let Aint : Matrix (SectorIndex 6 3) (SectorIndex 6 3) ℤ := Matrix.of fun r c =>
        if r = c then
          49029 + 5000 * (
            (if r.1.val.testBit 0 == r.1.val.testBit 2 then (1 : ℤ) else -1) +
            (if r.1.val.testBit 1 == r.1.val.testBit 2 then (1 : ℤ) else -1) +
            (if r.1.val.testBit 0 == r.1.val.testBit 3 then (1 : ℤ) else -1) +
            (if r.1.val.testBit 1 == r.1.val.testBit 3 then (1 : ℤ) else -1) +
            (if r.1.val.testBit 4 == r.1.val.testBit 2 then (1 : ℤ) else -1) +
            (if r.1.val.testBit 3 == r.1.val.testBit 5 then (1 : ℤ) else -1))
        else
          5000 * (
            (if c.1 = bitSwap 6 ⟨0, by omega⟩ ⟨2, by omega⟩ r.1 then (-2 : ℤ) else 0) +
            (if c.1 = bitSwap 6 ⟨1, by omega⟩ ⟨2, by omega⟩ r.1 then (-2 : ℤ) else 0) +
            (if c.1 = bitSwap 6 ⟨0, by omega⟩ ⟨3, by omega⟩ r.1 then (-2 : ℤ) else 0) +
            (if c.1 = bitSwap 6 ⟨1, by omega⟩ ⟨3, by omega⟩ r.1 then (-2 : ℤ) else 0) +
            (if c.1 = bitSwap 6 ⟨4, by omega⟩ ⟨2, by omega⟩ r.1 then (-2 : ℤ) else 0) +
            (if c.1 = bitSwap 6 ⟨3, by omega⟩ ⟨5, by omega⟩ r.1 then (-2 : ℤ) else 0))
      have hA_eq_map : A = Aint.map (Int.cast : ℤ → ℂ) := by
        ext r c; simp only [Matrix.map_apply, Aint, Matrix.of_apply]; exact hA_real r c
      let xv : SectorIndex 6 3 → ℤ := fun r => x2Full r.1
      have hAint_symm : Aint.IsSymm := by
        ext r c; simp only [transpose_apply, Aint, Matrix.of_apply]
        by_cases hrc : r = c
        · subst hrc; rfl
        · have hcr : c ≠ r := Ne.symm hrc
          simp only [hrc, hcr, ↓reduceIte]
          have hsw_iff : ∀ (i j : Fin 6), r.1 = bitSwap 6 i j c.1 ↔ c.1 = bitSwap 6 i j r.1 :=
            fun i j => ⟨fun h => by rw [h, bitSwap_bitSwap], fun h => by rw [h, bitSwap_bitSwap]⟩
          simp only [hsw_iff]
      have hAint_off : ∀ r c : SectorIndex 6 3, r ≠ c → Aint r c ≤ 0 := by
        intro r c hrc
        simp only [Aint, Matrix.of_apply, hrc, ↓reduceIte]
        have hle : ∀ p : Prop, [Decidable p] → (if p then (-2 : ℤ) else 0) ≤ 0 := by
          intro p _; split_ifs <;> omega
        linarith [hle (c.1 = bitSwap 6 ⟨0, by omega⟩ ⟨2, by omega⟩ r.1),
          hle (c.1 = bitSwap 6 ⟨1, by omega⟩ ⟨2, by omega⟩ r.1),
          hle (c.1 = bitSwap 6 ⟨0, by omega⟩ ⟨3, by omega⟩ r.1),
          hle (c.1 = bitSwap 6 ⟨1, by omega⟩ ⟨3, by omega⟩ r.1),
          hle (c.1 = bitSwap 6 ⟨4, by omega⟩ ⟨2, by omega⟩ r.1),
          hle (c.1 = bitSwap 6 ⟨3, by omega⟩ ⟨5, by omega⟩ r.1)]
      have hxv_pos : ∀ r : SectorIndex 6 3, 0 < xv r := fun r => (h2_int_cert.1 r.1 r.2).1
      have hAx_nonneg : ∀ r : SectorIndex 6 3, 0 ≤ ∑ c : SectorIndex 6 3, Aint r c * xv c := by
        intro r
        have hsum_eq : ∑ c : SectorIndex 6 3, Aint r c * xv c =
            5000 * h2Signed4 x2Full r.1 + 49029 * x2Full r.1 := by
          have hbond : ∀ (i j : Fin 6),
              (if r.1.val.testBit i.val == r.1.val.testBit j.val then (1 : ℤ) else -1) * x2Full r.1 +
              ∑ c : SectorIndex 6 3, (if r = c then 0 else if c.1 = bitSwap 6 i j r.1 then (-2 : ℤ) else 0) * x2Full c.1 =
              signedBondInt 6 i j x2Full r.1 := by
            intro i j
            unfold signedBondInt
            by_cases hb : r.1.val.testBit i.val = r.1.val.testBit j.val
            · have hsw : bitSwap 6 i j r.1 = r.1 := by
                ext; refine Nat.eq_of_testBit_eq fun k => ?_
                rw [bitSwap_testBit]; split_ifs with hk1 hk2
                · rw [hk1, hb]
                · rw [hk2, ← hb]
                · rfl
              have hzero : ∀ c : SectorIndex 6 3,
                  (if r = c then (0 : ℤ) else if c.1 = bitSwap 6 i j r.1 then -2 else 0) * x2Full c.1 = 0 := by
                intro c; by_cases hrc : r = c
                · simp [hrc]
                · have hne : c.1 ≠ r.1 := fun h => hrc (Subtype.ext h.symm)
                  simp [hrc, hsw, hne]
              simp [hb, hzero]
            · have hbeq : (r.1.val.testBit i.val == r.1.val.testBit j.val) = false := beq_false_of_ne hb
              let c0 : SectorIndex 6 3 := ⟨bitSwap 6 i j r.1, by rw [popcount_bitSwap]; exact r.2⟩
              have hc0_ne : r ≠ c0 := by
                intro heq
                have := congrArg (fun x : SectorIndex 6 3 => x.1.val.testBit i.val) heq
                dsimp only [c0] at this; rw [bitSwap_testBit] at this; exact hb (by simpa using this)
              have hsum_c0 : ∑ c : SectorIndex 6 3,
                  (if r = c then (0 : ℤ) else if c.1 = bitSwap 6 i j r.1 then (-2 : ℤ) else 0) * x2Full c.1 =
                  -2 * x2Full (bitSwap 6 i j r.1) := by
                rw [Finset.sum_eq_single c0]
                · simp [hc0_ne, c0]
                · intro c _ hc
                  by_cases hrc : r = c
                  · simp [hrc]
                  · have hne : c.1 ≠ bitSwap 6 i j r.1 := fun h => hc (Subtype.ext h)
                    simp [hrc, hne]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              rw [hsum_c0]
              simp [hbeq]; ring
          -- Split `∑ c, Aint r c * xv c` into diagonal `c = r` plus off-diagonal `c ≠ r`!
          have hsplit : ∑ c : SectorIndex 6 3, Aint r c * xv c =
              Aint r r * xv r + ∑ c : SectorIndex 6 3, (if r = c then 0 else Aint r c) * xv c := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
            congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
            simp only [↓reduceIte, zero_mul, zero_add]
            refine Finset.sum_congr rfl fun c hc => ?_
            have hrc : r ≠ c := Ne.symm (Finset.ne_of_mem_erase hc)
            simp [hrc]
          rw [hsplit]
          have hoff : ∑ c : SectorIndex 6 3, (if r = c then 0 else Aint r c) * xv c =
              5000 * (
                (∑ c : SectorIndex 6 3, (if r = c then (0 : ℤ) else if c.1 = bitSwap 6 ⟨0, by omega⟩ ⟨2, by omega⟩ r.1 then -2 else 0) * x2Full c.1) +
                (∑ c : SectorIndex 6 3, (if r = c then (0 : ℤ) else if c.1 = bitSwap 6 ⟨1, by omega⟩ ⟨2, by omega⟩ r.1 then -2 else 0) * x2Full c.1) +
                (∑ c : SectorIndex 6 3, (if r = c then (0 : ℤ) else if c.1 = bitSwap 6 ⟨0, by omega⟩ ⟨3, by omega⟩ r.1 then -2 else 0) * x2Full c.1) +
                (∑ c : SectorIndex 6 3, (if r = c then (0 : ℤ) else if c.1 = bitSwap 6 ⟨1, by omega⟩ ⟨3, by omega⟩ r.1 then -2 else 0) * x2Full c.1) +
                (∑ c : SectorIndex 6 3, (if r = c then (0 : ℤ) else if c.1 = bitSwap 6 ⟨4, by omega⟩ ⟨2, by omega⟩ r.1 then -2 else 0) * x2Full c.1) +
                (∑ c : SectorIndex 6 3, (if r = c then (0 : ℤ) else if c.1 = bitSwap 6 ⟨3, by omega⟩ ⟨5, by omega⟩ r.1 then -2 else 0) * x2Full c.1)) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => ?_
            by_cases hrc : r = c
            · simp [hrc]
            · simp only [hrc, ↓reduceIte, Aint, Matrix.of_apply, xv]; ring
          rw [hoff]
          simp only [Aint, Matrix.of_apply, ↓reduceIte, xv, h2Signed4]
          linarith [hbond ⟨0, by omega⟩ ⟨2, by omega⟩, hbond ⟨1, by omega⟩ ⟨2, by omega⟩,
            hbond ⟨0, by omega⟩ ⟨3, by omega⟩, hbond ⟨1, by omega⟩ ⟨3, by omega⟩,
            hbond ⟨4, by omega⟩ ⟨2, by omega⟩, hbond ⟨3, by omega⟩ ⟨5, by omega⟩]
        rw [hsum_eq]
        linarith [(h2_int_cert.1 r.1 r.2).2]
      rw [hA_eq_map]
      let Areal : Matrix (SectorIndex 6 3) (SectorIndex 6 3) ℝ := Aint.map (Int.cast : ℤ → ℝ)
      let xvR : SectorIndex 6 3 → ℝ := fun r => (xv r : ℝ)
      have hAreal_symm : Areal.IsSymm := by
        ext r c; simp only [Areal, transpose_apply, Matrix.map_apply]
        exact congrArg (Int.cast : ℤ → ℝ) (congr_fun (congr_fun hAint_symm r) c)
      have hAreal_off : ∀ r c, r ≠ c → Areal r c ≤ 0 := fun r c hrc => by
        simp only [Areal, Matrix.map_apply]; exact_mod_cast hAint_off r c hrc
      have hxvR_pos : ∀ r, 0 < xvR r := fun r => by dsimp only [xvR]; exact_mod_cast hxv_pos r
      have hboundR : ∀ r, (0 : ℝ) * xvR r ≤ (Areal *ᵥ xvR) r := fun r => by
        rw [zero_mul]
        have hmv : (Areal *ᵥ xvR) r = ((∑ c : SectorIndex 6 3, Aint r c * xv c : ℤ) : ℝ) := by
          simp only [Areal, xvR, mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
        rw [hmv]; exact_mod_cast hAx_nonneg r
      have hpsd_R := posSemidef_of_posVec_nonposOffDiag hAreal_symm hAreal_off hxvR_pos hboundR
      have hmap_eq : (Areal - (0 : ℝ) • 1).map Complex.ofReal = Aint.map (Int.cast : ℤ → ℂ) := by
        ext r c; simp [Areal]
      rwa [hmap_eq] at hpsd_R
    have hM_eq : sectorBlock 6 3 M = Dᴴ * A * D := by
      calc sectorBlock 6 3 M
          = (D * D) * sectorBlock 6 3 M * (D * D) := by rw [hD_sq, Matrix.one_mul, Matrix.mul_one]
        _ = Dᴴ * A * D := by rw [hD_herm.eq]; dsimp only [A]; simp only [Matrix.mul_assoc]
    rw [hM_eq]
    exact hA_psd.conjTranspose_mul_mul_same D
  have hM_psd : M.PosSemidef := posSemidef_of_spinInvariant_zeroSector (k := 3) hM_herm hM_inv hM_zero
  have hq : (0 : ℂ) ≤ star v ⬝ᵥ (M *ᵥ v) := hM_psd.dotProduct_mulVec_nonneg v
  have hre : 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re := (Complex.nonneg_iff.mp hq).1
  have hexp : (star v ⬝ᵥ (M *ᵥ v)).re = 20000 * rayleigh H2Op v + 49029 * normSq v := by
    dsimp only [M]
    rw [add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.add_re]
    have hr1 : ((20000 : ℂ) * (star v ⬝ᵥ (H2Op *ᵥ v))).re = 20000 * rayleigh H2Op v := by
      unfold rayleigh; simp [Complex.mul_re]
    have hr2 : ((49029 : ℂ) * (star v ⬝ᵥ v)).re = 49029 * normSq v := by
      rw [← normSq_eq_dotProduct_re]; simp [Complex.mul_re]
    linarith
  linarith

/-! ## Section 2: 12-Element Tetrahedral Group `G₁₂ ⊂ SU(2)` -/

noncomputable section

/-- Exact 1-qubit `2×2` Pauli basis `pauli2 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ`. -/
def pauli2 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![1, 0; 0, 1]
  | ⟨1, _⟩ => !![0, 1; 1, 0]
  | ⟨2, _⟩ => !![0, -Complex.I; Complex.I, 0]
  | ⟨3, _⟩ => !![1, 0; 0, -1]

/-- Exact 3-element cyclic axis rotation subgroup `{I, C, C²}` (`C X Cᴴ = Y, C Y Cᴴ = Z, C Z Cᴴ = X`). -/
def cyc2 : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![1, 0; 0, 1]
  | ⟨1, _⟩ => ((2 : ℂ)⁻¹) • !![1 - Complex.I, -1 - Complex.I; 1 - Complex.I, 1 + Complex.I]
  | ⟨2, _⟩ => ((2 : ℂ)⁻¹) • !![-1 - Complex.I, -1 - Complex.I; 1 - Complex.I, -1 + Complex.I]

/-- The 12-element tetrahedral subgroup `G₁₂ = {I, X, Y, Z} × {I, C, C²} ⊂ SU(2)`. -/
def g12 (k : Fin 4 × Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := pauli2 k.1 * cyc2 k.2

lemma pauli2_herm (a : Fin 4) : (pauli2 a)ᴴ = pauli2 a := by
  fin_cases a <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2])

lemma pauli2_mul_self (a : Fin 4) : pauli2 a * pauli2 a = 1 := by
  fin_cases a <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2, Matrix.mul_apply, Fin.sum_univ_two])

lemma cyc2_unitary (r : Fin 3) : cyc2 r * (cyc2 r)ᴴ = 1 ∧ (cyc2 r)ᴴ * cyc2 r = 1 := by
  suffices h : cyc2 r * (cyc2 r)ᴴ = 1 from ⟨h, mul_eq_one_comm.mp h⟩
  fin_cases r
  · ext i j; fin_cases i <;> fin_cases j <;> simp [cyc2, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;> norm_num [cyc2, Matrix.mul_apply, Fin.sum_univ_two])
  · ext i j; fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;> norm_num [cyc2, Matrix.mul_apply, Fin.sum_univ_two])

lemma g12_unitary (k : Fin 4 × Fin 3) : g12 k * (g12 k)ᴴ = 1 ∧ (g12 k)ᴴ * g12 k = 1 := by
  have h1 : g12 k * (g12 k)ᴴ = 1 := by
    unfold g12
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (cyc2 k.2), (cyc2_unitary k.2).1,
      Matrix.one_mul, pauli2_herm, pauli2_mul_self]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

/-- Commutation sign `p * a * p = pauliSign p a • a` for Paulis `p, a : Fin 4`. -/
def pauliSign (p a : Fin 4) : ℂ :=
  if p = 0 ∨ a = 0 ∨ p = a then 1 else -1

lemma pauli2_conj (p a : Fin 4) :
    pauli2 p * pauli2 a * (pauli2 p)ᴴ = pauliSign p a • pauli2 a := by
  fin_cases p <;> fin_cases a <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli2, pauliSign, Matrix.mul_apply, Fin.sum_univ_two])

/-- Cyclic axis permutation on Pauli indices `0 ↦ 0, 1 ↦ 2 ↦ 3 ↦ 1`. -/
def cycPerm (r : Fin 3) (a : Fin 4) : Fin 4 :=
  match r.val, a.val with
  | 0, _ => a
  | 1, 1 => ⟨2, by omega⟩
  | 1, 2 => ⟨3, by omega⟩
  | 1, 3 => ⟨1, by omega⟩
  | 2, 1 => ⟨3, by omega⟩
  | 2, 2 => ⟨1, by omega⟩
  | 2, 3 => ⟨2, by omega⟩
  | _, _ => ⟨0, by omega⟩

lemma cyc2_conj (r : Fin 3) (a : Fin 4) :
    cyc2 r * pauli2 a * (cyc2 r)ᴴ = pauli2 (cycPerm r a) := by
  fin_cases r
  · fin_cases a <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [cyc2, pauli2, cycPerm, Matrix.mul_apply, Fin.sum_univ_two])
  · fin_cases a <;> (ext i j; fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;> norm_num [cyc2, pauli2, cycPerm, Matrix.mul_apply, Fin.sum_univ_two]))
  · fin_cases a <;> (ext i j; fin_cases i <;> fin_cases j <;>
      (apply Complex.ext <;> norm_num [cyc2, pauli2, cycPerm, Matrix.mul_apply, Fin.sum_univ_two]))

lemma g12_conj (p : Fin 4) (r : Fin 3) (a : Fin 4) :
    g12 (p, r) * pauli2 a * (g12 (p, r))ᴴ = pauliSign p (cycPerm r a) • pauli2 (cycPerm r a) := by
  change (pauli2 p * cyc2 r) * pauli2 a * (pauli2 p * cyc2 r)ᴴ = _
  calc (pauli2 p * cyc2 r) * pauli2 a * (pauli2 p * cyc2 r)ᴴ
      = pauli2 p * (cyc2 r * pauli2 a * (cyc2 r)ᴴ) * (pauli2 p)ᴴ := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = pauli2 p * pauli2 (cycPerm r a) * (pauli2 p)ᴴ := by rw [cyc2_conj]
    _ = pauliSign p (cycPerm r a) • pauli2 (cycPerm r a) := pauli2_conj p _

private lemma sum_pauliSign (b : Fin 4) :
    ∑ p : Fin 4, pauliSign p b = if b = 0 then 4 else 0 := by
  fin_cases b <;> simp [pauliSign, Fin.sum_univ_four]

private lemma sum_pauliSign_mul (x y : Fin 4) :
    ∑ p : Fin 4, pauliSign p x * pauliSign p y = if x = y then 4 else 0 := by
  fin_cases x <;> fin_cases y <;> simp [pauliSign, Fin.sum_univ_four] <;> norm_num

private lemma pauli2_zero_eq_one : pauli2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2]

/-- Pauli basis expansion of any `2×2` matrix `A`. -/
lemma mat2_pauli_decomp (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A = ((2 : ℂ)⁻¹) • ∑ a : Fin 4, (pauli2 a * A).trace • pauli2 a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;>
      simp [pauli2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
        Fin.sum_univ_two] <;> ring)

/-- Exact 1-qubit depolarization over `G₁₂`: `∑_{g ∈ G₁₂} g A gᴴ = 6 Tr(A) I₂`. -/
theorem g12_avg_oneQubit (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ k : Fin 4 × Fin 3, g12 k * A * (g12 k)ᴴ =
      ((6 : ℂ) * A.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hbasis : ∀ a : Fin 4,
      ∑ k : Fin 4 × Fin 3, g12 k * pauli2 a * (g12 k)ᴴ =
        if a = 0 then (12 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0 := by
    intro a
    rw [Fintype.sum_prod_type]
    simp_rw [g12_conj]
    rw [Finset.sum_comm]
    have hinner : ∀ b : Fin 4,
        ∑ p : Fin 4, pauliSign p b • pauli2 b =
          if b = 0 then (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0 := fun b => by
      rw [← Finset.sum_smul, sum_pauliSign]
      split_ifs with hb
      · subst hb; rw [pauli2_zero_eq_one]
      · simp
    simp_rw [hinner]
    fin_cases a
    · simp [cycPerm, Fin.sum_univ_three, ← add_smul]; norm_num
    · simp [cycPerm, Fin.sum_univ_three]
    · simp [cycPerm, Fin.sum_univ_three]
    · simp [cycPerm, Fin.sum_univ_three]
  conv_lhs => arg 2; ext k; rw [mat2_pauli_decomp A]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have htr : ∀ a : Fin 4,
      ∑ k : Fin 4 × Fin 3, (pauli2 a * A).trace • (g12 k * pauli2 a * (g12 k)ᴴ) =
        (pauli2 a * A).trace • ∑ k : Fin 4 × Fin 3, g12 k * pauli2 a * (g12 k)ᴴ := fun a =>
    (Finset.smul_sum).symm
  simp_rw [htr, hbasis]
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · simp only [↓reduceIte, pauli2_zero_eq_one, Matrix.one_mul, smul_smul]
    congr 1; ring
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact 2-qubit swap matrix on `Fin 2 × Fin 2`. -/
def swap2x2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun r c => if r.1 = c.2 ∧ r.2 = c.1 then 1 else 0

/-- Exact 2-qubit singlet projector `P_sing = (I - Swap)/2` and triplet projector `P_trip = (I + Swap)/2`. -/
def pSing2x2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ((2 : ℂ)⁻¹) • (1 - swap2x2)
def pTrip2x2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := ((2 : ℂ)⁻¹) • (1 + swap2x2)

/-- Every `g ∈ G₁₂` commutes with `swap2x2` under `g ⊗ g`. -/
lemma g12_kron_comm_swap (k : Fin 4 × Fin 3) :
    (g12 k ⊗ₖ g12 k) * swap2x2 = swap2x2 * (g12 k ⊗ₖ g12 k) := by
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, swap2x2, Matrix.of_apply,
    Fintype.sum_prod_type]
  fin_cases r1 <;> fin_cases r2 <;> fin_cases c1 <;> fin_cases c2 <;>
    simp [Fin.sum_univ_two] <;> ring

/-- Pauli basis expansion of any `4×4` matrix `B` on `Fin 2 × Fin 2` (derived from `mat2_pauli_decomp`). -/
lemma mat4_pauli_decomp (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    B = ((4 : ℂ)⁻¹) • ∑ a : Fin 4, ∑ b : Fin 4,
      ((pauli2 a ⊗ₖ pauli2 b) * B).trace • (pauli2 a ⊗ₖ pauli2 b) := by
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  let M1 : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun i j => Matrix.of fun x y => B (x, i) (y, j)
  let N : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun a => Matrix.of fun i j => (pauli2 a * M1 i j).trace
  have htr : ∀ a b : Fin 4, ((pauli2 a ⊗ₖ pauli2 b) * B).trace = (pauli2 b * N a).trace := fun a b => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, N, M1, Matrix.of_apply]
    symm
    calc ∑ i : Fin 2, ∑ j : Fin 2, pauli2 b i j * ∑ x : Fin 2, ∑ y : Fin 2, pauli2 a x y * B (y, j) (x, i)
        = ∑ i : Fin 2, ∑ x : Fin 2, ∑ j : Fin 2, ∑ y : Fin 2,
            pauli2 a x y * pauli2 b i j * B (y, j) (x, i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          trans (∑ j : Fin 2, ∑ x : Fin 2, ∑ y : Fin 2, pauli2 a x y * pauli2 b i j * B (y, j) (x, i))
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
          · rw [Finset.sum_comm]
      _ = ∑ x : Fin 2, ∑ i : Fin 2, ∑ y : Fin 2, ∑ j : Fin 2,
            pauli2 a x y * pauli2 b i j * B (y, j) (x, i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hstep2 : ∀ a : Fin 4,
      ((2 : ℂ)⁻¹) * ∑ b : Fin 4, (pauli2 b * N a).trace * pauli2 b r2 c2 = N a r2 c2 := fun a => by
    have h := congr_fun (congr_fun (mat2_pauli_decomp (N a)).symm r2) c2
    simpa only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using h
  have hstep1 : ((2 : ℂ)⁻¹) * ∑ a : Fin 4, (pauli2 a * M1 r2 c2).trace * pauli2 a r1 c1 =
      B (r1, r2) (c1, c2) := by
    have h := congr_fun (congr_fun (mat2_pauli_decomp (M1 r2 c2)).symm r1) c1
    simpa only [M1, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] using h
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
  simp_rw [htr]
  calc B (r1, r2) (c1, c2)
      = ((2 : ℂ)⁻¹) * ∑ a : Fin 4, N a r2 c2 * pauli2 a r1 c1 := by
          dsimp only [N, Matrix.of_apply]; exact hstep1.symm
    _ = ((2 : ℂ)⁻¹) * ∑ a : Fin 4,
          (((2 : ℂ)⁻¹) * ∑ b : Fin 4, (pauli2 b * N a).trace * pauli2 b r2 c2) * pauli2 a r1 c1 := by
          simp_rw [hstep2]
    _ = ((4 : ℂ)⁻¹) * ∑ a : Fin 4, ∑ b : Fin 4,
          (pauli2 b * N a).trace * (pauli2 a r1 c1 * pauli2 b r2 c2) := by
          rw [show (4 : ℂ)⁻¹ = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ by norm_num, mul_assoc]
          refine congrArg (((2 : ℂ)⁻¹) * ·) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_assoc, Finset.sum_mul]
          refine congrArg (((2 : ℂ)⁻¹) * ·) ?_
          exact Finset.sum_congr rfl fun b _ => by ring

private lemma cycPerm_ne (r : Fin 3) {a b : Fin 4} (h : a ≠ b) :
    cycPerm r a ≠ cycPerm r b := by
  revert r a b; decide

private lemma cycPerm_0 (a : Fin 4) : cycPerm 0 a = a := by fin_cases a <;> decide
private lemma cycPerm_1_0 : cycPerm 1 0 = 0 := by decide
private lemma cycPerm_1_1 : cycPerm 1 1 = 2 := by decide
private lemma cycPerm_1_2 : cycPerm 1 2 = 3 := by decide
private lemma cycPerm_1_3 : cycPerm 1 3 = 1 := by decide
private lemma cycPerm_2_0 : cycPerm 2 0 = 0 := by decide
private lemma cycPerm_2_1 : cycPerm 2 1 = 3 := by decide
private lemma cycPerm_2_2 : cycPerm 2 2 = 1 := by decide
private lemma cycPerm_2_3 : cycPerm 2 3 = 2 := by decide

/-- Exact 2-qubit Werner twirling over `G₁₂`:
    `∑_{g ∈ G₁₂} (g ⊗ g) B (g ⊗ g)ᴴ = 12 Tr(P_sing B) P_sing + 4 Tr(P_trip B) P_trip`. -/
theorem g12_avg_twoQubit (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    ∑ k : Fin 4 × Fin 3, (g12 k ⊗ₖ g12 k) * B * (g12 k ⊗ₖ g12 k)ᴴ =
      ((12 : ℂ) * (pSing2x2 * B).trace) • pSing2x2 +
      ((4 : ℂ) * (pTrip2x2 * B).trace) • pTrip2x2 := by
  let S_heis : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (pauli2 1 ⊗ₖ pauli2 1) + (pauli2 2 ⊗ₖ pauli2 2) + (pauli2 3 ⊗ₖ pauli2 3)
  have hp00 : (pauli2 0 ⊗ₖ pauli2 0) = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    rw [pauli2_zero_eq_one, Matrix.one_kronecker_one]
  have hbasis : ∀ a b : Fin 4,
      ∑ k : Fin 4 × Fin 3, (g12 k ⊗ₖ g12 k) * (pauli2 a ⊗ₖ pauli2 b) * (g12 k ⊗ₖ g12 k)ᴴ =
        if a = b then (if a = 0 then (12 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
          else (4 : ℂ) • S_heis) else 0 := by
    intro a b
    rw [Fintype.sum_prod_type]
    have hstep : ∀ p : Fin 4, ∀ r : Fin 3,
        (g12 (p, r) ⊗ₖ g12 (p, r)) * (pauli2 a ⊗ₖ pauli2 b) * (g12 (p, r) ⊗ₖ g12 (p, r))ᴴ =
          (pauliSign p (cycPerm r a) * pauliSign p (cycPerm r b)) •
            (pauli2 (cycPerm r a) ⊗ₖ pauli2 (cycPerm r b)) := fun p r => by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        g12_conj, g12_conj, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hinner : ∀ x y : Fin 4,
        ∑ p : Fin 4, (pauliSign p x * pauliSign p y) • (pauli2 x ⊗ₖ pauli2 y) =
          if x = y then (4 : ℂ) • (pauli2 x ⊗ₖ pauli2 y) else 0 := fun x y => by
      rw [← Finset.sum_smul, sum_pauliSign_mul]
      split_ifs <;> simp
    simp_rw [hinner]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Fin.sum_univ_three, cycPerm_0]
      fin_cases a
      · simp only [Fin.zero_eta, ↓reduceIte, cycPerm_1_0, cycPerm_2_0, hp00]
        rw [← add_smul, ← add_smul]; norm_num
      · simp only [Fin.mk_one, cycPerm_1_1, cycPerm_2_1, S_heis, smul_add]
        have hne : (1 : Fin 4) ≠ 0 := by decide
        simp only [hne, ↓reduceIte]
      · simp only [Fin.reduceFinMk, cycPerm_1_2, cycPerm_2_2, S_heis, smul_add]
        have hne : (2 : Fin 4) ≠ 0 := by decide
        simp only [hne, ↓reduceIte]; abel
      · simp only [Fin.reduceFinMk, cycPerm_1_3, cycPerm_2_3, S_heis, smul_add]
        have hne : (3 : Fin 4) ≠ 0 := by decide
        simp only [hne, ↓reduceIte]; abel
    · have hcyc_ne : ∀ r : Fin 3, cycPerm r a ≠ cycPerm r b := fun r => cycPerm_ne r hab
      simp [hab, hcyc_ne]
  -- Expand B in the 16 Pauli basis matrices and collect `a = b = 0` plus `a = b ∈ {1, 2, 3}`!
  have hLHS : ∑ k : Fin 4 × Fin 3, (g12 k ⊗ₖ g12 k) * B * (g12 k ⊗ₖ g12 k)ᴴ =
      ((3 : ℂ) * B.trace) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
      (S_heis * B).trace • S_heis := by
    conv_lhs => arg 2; ext k; rw [mat4_pauli_decomp B]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have hswap2 : ∀ a : Fin 4,
        ∑ k : Fin 4 × Fin 3, ∑ b : Fin 4,
          ((pauli2 a ⊗ₖ pauli2 b) * B).trace •
            ((g12 k ⊗ₖ g12 k) * (pauli2 a ⊗ₖ pauli2 b) * (g12 k ⊗ₖ g12 k)ᴴ) =
        ∑ b : Fin 4, ((pauli2 a ⊗ₖ pauli2 b) * B).trace •
          ∑ k : Fin 4 × Fin 3, (g12 k ⊗ₖ g12 k) * (pauli2 a ⊗ₖ pauli2 b) * (g12 k ⊗ₖ g12 k)ᴴ := fun a => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => (Finset.smul_sum).symm
    simp_rw [hswap2, hbasis]
    have hdiag : ∀ a : Fin 4,
        ∑ b : Fin 4, ((pauli2 a ⊗ₖ pauli2 b) * B).trace •
          (if a = b then (if a = 0 then (12 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
            else (4 : ℂ) • S_heis) else 0) =
        ((pauli2 a ⊗ₖ pauli2 a) * B).trace •
          (if a = 0 then (12 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) else (4 : ℂ) • S_heis) := fun a => by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hdiag, Fin.sum_univ_four]
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    have h20 : (2 : Fin 4) ≠ 0 := by decide
    have h30 : (3 : Fin 4) ≠ 0 := by decide
    simp only [↓reduceIte, h10, h20, h30, hp00, Matrix.one_mul, smul_add, smul_smul]
    have h3 : (4 : ℂ)⁻¹ * (B.trace * 12) = 3 * B.trace := by ring
    have h1 : ∀ z : ℂ, (4 : ℂ)⁻¹ * (z * 4) = z := fun z => by ring
    rw [h3, h1, h1, h1, add_assoc, add_assoc]
    congr 1
    rw [← add_smul, ← add_smul]
    congr 1
    dsimp only [S_heis]
    simp only [add_mul, Matrix.trace_add, add_assoc]
  -- Finally identify `3 Tr(B) I + Tr(S_heis B) S_heis = 12 Tr(P_sing B) P_sing + 4 Tr(P_trip B) P_trip`!
  rw [hLHS]
  have hS_eq : S_heis = (2 : ℂ) • swap2x2 - 1 := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    fin_cases r1 <;> fin_cases r2 <;> fin_cases c1 <;> fin_cases c2 <;>
      simp [S_heis, pauli2, swap2x2] <;> norm_num
  have htr_sing : (pSing2x2 * B).trace = (2 : ℂ)⁻¹ * (B.trace - (swap2x2 * B).trace) := by
    unfold pSing2x2; rw [Matrix.smul_mul, sub_mul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_sub, smul_eq_mul]
  have htr_trip : (pTrip2x2 * B).trace = (2 : ℂ)⁻¹ * (B.trace + (swap2x2 * B).trace) := by
    unfold pTrip2x2; rw [Matrix.smul_mul, add_mul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_add, smul_eq_mul]
  have htr_S : (S_heis * B).trace = 2 * (swap2x2 * B).trace - B.trace := by
    rw [hS_eq, sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul]
  rw [htr_sing, htr_trip, htr_S, hS_eq]
  unfold pSing2x2 pTrip2x2
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ## Section 3: Bit-Splitting Equivalence (`bitSplitEquiv`) -/

/-- Convert a Boolean bit-oracle `f : ℕ → Bool` on indices `< m` into a natural number `< 2 ^ m`. -/
def bitsToNat : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | m + 1, f => (if f 0 then 1 else 0) + 2 * bitsToNat m (fun i => f (i + 1))

lemma bitsToNat_lt : ∀ (m : ℕ) (f : ℕ → Bool), bitsToNat m f < 2 ^ m
  | 0, _ => by simp [bitsToNat]
  | m + 1, f => by
      have ih := bitsToNat_lt m (fun i => f (i + 1))
      simp only [bitsToNat, pow_succ]
      split_ifs <;> omega

lemma bitsToNat_testBit : ∀ (m : ℕ) (f : ℕ → Bool) (j : ℕ),
    (bitsToNat m f).testBit j = if j < m then f j else false
  | 0, _, j => by simp [bitsToNat]
  | m + 1, f, 0 => by
      simp only [bitsToNat, Nat.testBit_zero, Nat.zero_lt_succ, ↓reduceIte]
      cases h : f 0 <;> simp [Nat.add_mod]
  | m + 1, f, j + 1 => by
      simp only [bitsToNat, Nat.testBit_succ]
      have hdiv : ((if f 0 then 1 else 0) + 2 * bitsToNat m (fun i => f (i + 1))) / 2 =
          bitsToNat m (fun i => f (i + 1)) := by
        split_ifs <;> omega
      rw [hdiv, bitsToNat_testBit m (fun i => f (i + 1)) j]
      by_cases hj : j < m
      · have hj1 : j + 1 < m + 1 := by omega
        simp [hj, hj1]
      · have hj1 : ¬ j + 1 < m + 1 := by omega
        simp [hj, hj1]

lemma bitsToNat_of_testBit {m : ℕ} (x : Fin (2 ^ m)) :
    bitsToNat m x.val.testBit = x.val := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [bitsToNat_testBit]
  by_cases hj : j < m
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))

/-- Computational basis states on `n` qubits whose bits at all sites `q i` are `false`. -/
def RestBits {n k : ℕ} (q : Fin k → Fin n) :=
  { s : Fin (2 ^ n) // ∀ i : Fin k, s.val.testBit (q i).val = false }

instance {n k : ℕ} (q : Fin k → Fin n) : Fintype (RestBits q) := by
  unfold RestBits; infer_instance

instance {n k : ℕ} (q : Fin k → Fin n) : DecidableEq (RestBits q) := by
  unfold RestBits; infer_instance

/-- Extract the `k` bits at positions `q 0, ..., q (k-1)` from `s : Fin (2^n)`. -/
def extractBits {n k : ℕ} (q : Fin k → Fin n) (s : Fin (2 ^ n)) : Fin (2 ^ k) :=
  ⟨bitsToNat k (fun i => if h : i < k then s.val.testBit (q ⟨i, h⟩).val else false),
    bitsToNat_lt _ _⟩

lemma extractBits_testBit {n k : ℕ} (q : Fin k → Fin n) (s : Fin (2 ^ n)) (i : Fin k) :
    (extractBits q s).val.testBit i.val = s.val.testBit (q i).val := by
  simp only [extractBits, bitsToNat_testBit, i.isLt, ↓reduceDIte, ↓reduceIte]

/-- Clear the `k` bits at positions `q 0, ..., q (k-1)` in `s : Fin (2^n)`. -/
def clearBits {n k : ℕ} (q : Fin k → Fin n) (s : Fin (2 ^ n)) : RestBits q :=
  ⟨⟨bitsToNat n (fun j => if ∃ i : Fin k, (q i).val = j then false else s.val.testBit j),
      bitsToNat_lt _ _⟩,
   fun i => by
     simp only [bitsToNat_testBit, (q i).isLt, ↓reduceIte]
     have hex : ∃ i' : Fin k, (q i').val = (q i).val := ⟨i, rfl⟩
     simp [hex]⟩

lemma clearBits_testBit_out {n k : ℕ} (q : Fin k → Fin n) (s : Fin (2 ^ n))
    (j : ℕ) (hj : j < n) (hout : ∀ i : Fin k, (q i).val ≠ j) :
    (clearBits q s).1.val.testBit j = s.val.testBit j := by
  simp only [clearBits, bitsToNat_testBit, hj, ↓reduceIte]
  have hno : ¬ ∃ i : Fin k, (q i).val = j := fun ⟨i, hi⟩ => hout i hi
  simp [hno]

/-- Insert `x : Fin (2^k)` at positions `q 0, ..., q (k-1)` into `r : RestBits q`. -/
def insertBits {n k : ℕ} (q : Fin k → Fin n) (p : Fin (2 ^ k) × RestBits q) : Fin (2 ^ n) :=
  ⟨bitsToNat n (fun j =>
      if h : ∃ i : Fin k, (q i).val = j then p.1.val.testBit (Classical.choose h).val
      else p.2.1.val.testBit j), bitsToNat_lt _ _⟩

lemma insertBits_testBit_in {n k : ℕ} {q : Fin k → Fin n} (hq : Function.Injective q)
    (x : Fin (2 ^ k)) (r : RestBits q) (i : Fin k) :
    (insertBits q (x, r)).val.testBit (q i).val = x.val.testBit i.val := by
  simp only [insertBits, bitsToNat_testBit, (q i).isLt, ↓reduceIte]
  have hex : ∃ i' : Fin k, (q i').val = (q i).val := ⟨i, rfl⟩
  rw [dite_eq_left hex]
  have hch : Classical.choose hex = i := hq (Fin.ext (Classical.choose_spec hex))
  rw [hch]

lemma insertBits_testBit_out {n k : ℕ} (q : Fin k → Fin n)
    (x : Fin (2 ^ k)) (r : RestBits q) (j : ℕ) (hj : j < n) (hout : ∀ i : Fin k, (q i).val ≠ j) :
    (insertBits q (x, r)).val.testBit j = r.1.val.testBit j := by
  simp only [insertBits, bitsToNat_testBit, hj, ↓reduceIte]
  have hno : ¬ ∃ i : Fin k, (q i).val = j := fun ⟨i, hi⟩ => hout i hi
  rw [dite_eq_right hno]

/-- Splitting `Fin (2 ^ n) ≃ Fin (2 ^ k) × RestBits q` for any injective site tuple `q : Fin k → Fin n`. -/
def bitSplitEquiv {n k : ℕ} (q : Fin k → Fin n) (hq : Function.Injective q) :
    Fin (2 ^ n) ≃ Fin (2 ^ k) × RestBits q where
  toFun s := (extractBits q s, clearBits q s)
  invFun := insertBits q
  left_inv s := by
    apply Fin.ext; refine Nat.eq_of_testBit_eq fun j => ?_
    by_cases hj : j < n
    · by_cases hex : ∃ i : Fin k, (q i).val = j
      · rcases hex with ⟨i, rfl⟩
        rw [insertBits_testBit_in hq, extractBits_testBit]
      · have hout : ∀ i : Fin k, (q i).val ≠ j := fun i hi => hex ⟨i, hi⟩
        rw [insertBits_testBit_out q _ _ j hj hout, clearBits_testBit_out q s j hj hout]
    · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (insertBits q (extractBits q s, clearBits q s)).isLt
        (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))
      have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le s.isLt
        (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))
      rw [h1, h2]
  right_inv p := by
    rcases p with ⟨x, r⟩
    apply Prod.ext
    · apply Fin.ext; refine Nat.eq_of_testBit_eq fun j => ?_
      by_cases hj : j < k
      · exact (extractBits_testBit q (insertBits q (x, r)) ⟨j, hj⟩).trans
          (insertBits_testBit_in hq x r ⟨j, hj⟩)
      · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (extractBits q (insertBits q (x, r))).isLt
          (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))
        have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt
          (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))
        rw [h1, h2]
    · apply Subtype.ext; apply Fin.ext; refine Nat.eq_of_testBit_eq fun j => ?_
      by_cases hj : j < n
      · by_cases hex : ∃ i : Fin k, (q i).val = j
        · rcases hex with ⟨i, rfl⟩
          rw [(clearBits q (insertBits q (x, r))).2 i, r.2 i]
        · have hout : ∀ i : Fin k, (q i).val ≠ j := fun i hi => hex ⟨i, hi⟩
          rw [clearBits_testBit_out q _ j hj hout, insertBits_testBit_out q x r j hj hout]
      · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (clearBits q (insertBits q (x, r))).1.isLt
          (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))
        have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le r.1.isLt
          (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))
        rw [h1, h2]

lemma extractBits_insertBits {n k : ℕ} {q : Fin k → Fin n} (hq : Function.Injective q)
    (x : Fin (2 ^ k)) (r : RestBits q) : extractBits q (insertBits q (x, r)) = x :=
  congrArg Prod.fst ((bitSplitEquiv q hq).right_inv (x, r))

lemma clearBits_insertBits {n k : ℕ} {q : Fin k → Fin n} (hq : Function.Injective q)
    (x : Fin (2 ^ k)) (r : RestBits q) : clearBits q (insertBits q (x, r)) = r :=
  congrArg Prod.snd ((bitSplitEquiv q hq).right_inv (x, r))

lemma insertBits_bitSwap_in {n k : ℕ} {q : Fin k → Fin n} (hq : Function.Injective q)
    (i j : Fin k) (x : Fin (2 ^ k)) (r : RestBits q) :
    bitSwap n (q i) (q j) (insertBits q (x, r)) = insertBits q (bitSwap k i j x, r) := by
  apply Fin.ext; refine Nat.eq_of_testBit_eq fun t => ?_
  by_cases ht : t < n
  · rw [bitSwap_testBit]
    by_cases hti : t = (q i).val
    · subst hti
      rw [ite_eq_left rfl, insertBits_testBit_in hq, insertBits_testBit_in hq, bitSwap_testBit, ite_eq_left rfl]
    · by_cases htj : t = (q j).val
      · subst htj
        rw [ite_eq_right hti, ite_eq_left rfl, insertBits_testBit_in hq, insertBits_testBit_in hq, bitSwap_testBit]
        have hij : j.val ≠ i.val := fun h => hti (congrArg Fin.val (congrArg q (Fin.ext h)))
        rw [ite_eq_right hij, ite_eq_left rfl]
      · rw [ite_eq_right hti, ite_eq_right htj]
        by_cases hex : ∃ a : Fin k, (q a).val = t
        · rcases hex with ⟨a, rfl⟩
          rw [insertBits_testBit_in hq, insertBits_testBit_in hq, bitSwap_testBit]
          have hai : a.val ≠ i.val := fun h => hti (congrArg Fin.val (congrArg q (Fin.ext h)))
          have haj : a.val ≠ j.val := fun h => htj (congrArg Fin.val (congrArg q (Fin.ext h)))
          rw [ite_eq_right hai, ite_eq_right haj]
        · have hout : ∀ a : Fin k, (q a).val ≠ t := fun a ha => hex ⟨a, ha⟩
          rw [insertBits_testBit_out q _ r t ht hout, insertBits_testBit_out q _ r t ht hout]
  · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitSwap n (q i) (q j) (insertBits q (x, r))).isLt
      (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp ht)))
    have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (insertBits q (bitSwap k i j x, r)).isLt
      (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp ht)))
    rw [h1, h2]

/-- Bit-swap acting on `RestBits q` when both `u, v` lie outside `range q`. -/
def restBitSwap {n k : ℕ} (q : Fin k → Fin n) (u v : Fin n)
    (hu : ∀ i : Fin k, q i ≠ u) (hv : ∀ i : Fin k, q i ≠ v) (r : RestBits q) : RestBits q :=
  ⟨bitSwap n u v r.1, fun i => by
    rw [bitSwap_testBit]
    have h1 : (q i).val ≠ u.val := fun h => hu i (Fin.ext h)
    have h2 : (q i).val ≠ v.val := fun h => hv i (Fin.ext h)
    rw [ite_eq_right h1, ite_eq_right h2, r.2 i]⟩

lemma insertBits_bitSwap_out {n k : ℕ} {q : Fin k → Fin n} (hq : Function.Injective q)
    (u v : Fin n) (hu : ∀ i : Fin k, q i ≠ u) (hv : ∀ i : Fin k, q i ≠ v)
    (x : Fin (2 ^ k)) (r : RestBits q) :
    bitSwap n u v (insertBits q (x, r)) = insertBits q (x, restBitSwap q u v hu hv r) := by
  apply Fin.ext; refine Nat.eq_of_testBit_eq fun t => ?_
  by_cases ht : t < n
  · rw [bitSwap_testBit]
    by_cases htu : t = u.val
    · subst htu
      have hout_u : ∀ a : Fin k, (q a).val ≠ u.val := fun a h => hu a (Fin.ext h)
      have hout_v : ∀ a : Fin k, (q a).val ≠ v.val := fun a h => hv a (Fin.ext h)
      rw [ite_eq_left rfl, insertBits_testBit_out q x r v.val v.isLt hout_v,
        insertBits_testBit_out q x _ u.val u.isLt hout_u]
      simp only [restBitSwap, bitSwap_testBit, ↓reduceIte]
    · by_cases htv : t = v.val
      · subst htv
        have hout_u : ∀ a : Fin k, (q a).val ≠ u.val := fun a h => hu a (Fin.ext h)
        have hout_v : ∀ a : Fin k, (q a).val ≠ v.val := fun a h => hv a (Fin.ext h)
        rw [ite_eq_right htu, ite_eq_left rfl, insertBits_testBit_out q x r u.val u.isLt hout_u,
          insertBits_testBit_out q x _ v.val v.isLt hout_v]
        simp only [restBitSwap, bitSwap_testBit, ite_eq_right htu, ↓reduceIte]
      · rw [ite_eq_right htu, ite_eq_right htv]
        by_cases hex : ∃ a : Fin k, (q a).val = t
        · rcases hex with ⟨a, rfl⟩
          rw [insertBits_testBit_in hq, insertBits_testBit_in hq]
        · have hout : ∀ a : Fin k, (q a).val ≠ t := fun a ha => hex ⟨a, ha⟩
          rw [insertBits_testBit_out q x r t ht hout, insertBits_testBit_out q x _ t ht hout]
          simp only [restBitSwap, bitSwap_testBit, ite_eq_right htu, ite_eq_right htv]
  · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitSwap n u v (insertBits q (x, r))).isLt
      (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp ht)))
    have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (insertBits q (x, restBitSwap q u v hu hv r)).isLt
      (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp ht)))
    rw [h1, h2]

lemma swapOp_mulVec_apply (n : ℕ) (u v : Fin n) (w : Fin (2 ^ n) → ℂ) (s : Fin (2 ^ n)) :
    (swapOp n u v *ᵥ w) s = w (bitSwap n u v s) := by
  simp only [mulVec, dotProduct, swapOp, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (bitSwap n u v s)]
  · simp [bitSwap_bitSwap]
  · intro b _ hb; simp only [ite_eq_right_iff]; intro h; exact absurd (by rw [h, bitSwap_bitSwap]) hb
  · intro h; exact absurd (Finset.mem_univ _) h

lemma rayleigh_spinDot_eq_swap (n : ℕ) {u v : Fin n} (huv : u ≠ v) (w : Fin (2 ^ n) → ℂ) :
    rayleigh (spinDot n u v) w =
      (2 * (star w ⬝ᵥ (swapOp n u v *ᵥ w)).re - normSq w) / 4 := by
  unfold rayleigh spinDot
  rw [heisenberg_eq_two_swap_sub_one n huv, Matrix.smul_mulVec, sub_mulVec, Matrix.smul_mulVec,
    one_mulVec, dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hre4 : ∀ z : ℂ, ((4 : ℂ)⁻¹ * z).re = z.re / 4 := fun z => by
    simp [Complex.mul_re]; ring
  rw [hre4, Complex.sub_re]
  have hre2 : ((2 : ℂ) * (star w ⬝ᵥ (swapOp n u v *ᵥ w))).re =
      2 * (star w ⬝ᵥ (swapOp n u v *ᵥ w)).re := by
    simp [Complex.mul_re]
  rw [hre2, ← normSq_eq_dotProduct_re]

lemma normSq_bitSplit {n k : ℕ} (q : Fin k → Fin n) (hq : Function.Injective q)
    (w : Fin (2 ^ n) → ℂ) :
    normSq w = ∑ r : RestBits q, normSq (fun x : Fin (2 ^ k) => w (insertBits q (x, r))) := by
  unfold normSq
  rw [← Equiv.sum_comp (bitSplitEquiv q hq).symm]
  simp only [bitSplitEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma rayleigh_spinDot_in {n k : ℕ} {q : Fin k → Fin n} (hq : Function.Injective q)
    {i j : Fin k} (hij : i ≠ j) (w : Fin (2 ^ n) → ℂ) :
    rayleigh (spinDot n (q i) (q j)) w =
      ∑ r : RestBits q, rayleigh (spinDot k i j) (fun x : Fin (2 ^ k) => w (insertBits q (x, r))) := by
  have hqij : q i ≠ q j := fun h => hij (hq h)
  rw [rayleigh_spinDot_eq_swap n hqij]
  simp_rw [rayleigh_spinDot_eq_swap k hij]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← normSq_bitSplit q hq w]
  congr 2
  rw [← Complex.re_sum]
  congr 1
  simp only [dotProduct, Pi.star_apply, swapOp_mulVec_apply]
  rw [← Equiv.sum_comp (bitSplitEquiv q hq).symm]
  simp only [bitSplitEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [insertBits_bitSwap_in hq]

/-- Exterior-bond preservation for any finite ensemble `χ` matching all slice inner products of `w`. -/
lemma rayleigh_spinDot_eq_of_slice_inner {n k : ℕ} {α : Type*} [Fintype α]
    {q : Fin k → Fin n} (hq : Function.Injective q)
    (u v : Fin n) (huv : u ≠ v) (hu : ∀ i : Fin k, q i ≠ u) (hv : ∀ i : Fin k, q i ≠ v)
    (c : ℝ) (w : Fin (2 ^ n) → ℂ) (χ : α → Fin (2 ^ n) → ℂ)
    (hinner : ∀ r₁ r₂ : RestBits q,
      ∑ a : α, ∑ x : Fin (2 ^ k), star (χ a (insertBits q (x, r₁))) * χ a (insertBits q (x, r₂)) =
        (c : ℂ) * ∑ x : Fin (2 ^ k), star (w (insertBits q (x, r₁))) * w (insertBits q (x, r₂))) :
    ∑ a : α, rayleigh (spinDot n u v) (χ a) = c * rayleigh (spinDot n u v) w := by
  simp_rw [rayleigh_spinDot_eq_swap n huv]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_div_assoc', mul_sub]
  have hns : ∑ a : α, normSq (χ a) = c * normSq w := by
    have hdot : ∑ a : α, star (χ a) ⬝ᵥ χ a = (c : ℂ) * (star w ⬝ᵥ w) := by
      simp only [dotProduct, Pi.star_apply]
      have hreidx : ∀ f : Fin (2 ^ n) → ℂ,
          ∑ s : Fin (2 ^ n), star (f s) * f s =
            ∑ r : RestBits q, ∑ x : Fin (2 ^ k), star (f (insertBits q (x, r))) * f (insertBits q (x, r)) := fun f => by
        rw [← Equiv.sum_comp (bitSplitEquiv q hq).symm]
        simp only [bitSplitEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
      simp_rw [hreidx]
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => hinner r r
    have hre := congrArg Complex.re hdot
    rw [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    have hns_re : ∀ f : Fin (2 ^ n) → ℂ, (star f ⬝ᵥ f).re = normSq f := normSq_eq_dotProduct_re
    simp_rw [hns_re] at hre
    exact hre
  have hsw : ∑ a : α, (star (χ a) ⬝ᵥ (swapOp n u v *ᵥ χ a)).re =
      c * (star w ⬝ᵥ (swapOp n u v *ᵥ w)).re := by
    have hdot : ∑ a : α, star (χ a) ⬝ᵥ (swapOp n u v *ᵥ χ a) =
        (c : ℂ) * (star w ⬝ᵥ (swapOp n u v *ᵥ w)) := by
      simp only [dotProduct, Pi.star_apply, swapOp_mulVec_apply]
      have hreidx : ∀ f : Fin (2 ^ n) → ℂ,
          ∑ s : Fin (2 ^ n), star (f s) * f (bitSwap n u v s) =
            ∑ r : RestBits q, ∑ x : Fin (2 ^ k),
              star (f (insertBits q (x, r))) * f (insertBits q (x, restBitSwap q u v hu hv r)) := fun f => by
        rw [← Equiv.sum_comp (bitSplitEquiv q hq).symm]
        simp only [bitSplitEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
        rw [insertBits_bitSwap_out hq u v hu hv]
      simp_rw [hreidx]
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => hinner r (restBitSwap q u v hu hv r)
    have hre := congrArg Complex.re hdot
    rw [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    exact hre
  rw [hns, hsw]; ring

/-! ## Section 4: Active 4-Qubit Cell Singlet, Diagonal Sector Identities, and `H₁` Lower Bound -/

/-- Integer amplitudes of the 4-qubit active diamond cell singlet on `(A, B, C, D) = (0, 1, 2, 3)`. -/
def cellSinglet4Int (s : Fin 16) : ℤ :=
  match s.val with
  | 3 | 12 => 2
  | 5 | 6 | 9 | 10 => -1
  | _ => 0

/-- Normalized 4-qubit active diamond cell singlet `ψ₀ : Fin 16 → ℂ`. -/
def cellSinglet4 (s : Fin 16) : ℂ :=
  ((Real.sqrt 12 : ℝ) : ℂ)⁻¹ * (cellSinglet4Int s : ℂ)

/-- 4-qubit diamond Hamiltonian `H_diamond = s_0·s_1 + (s_0 + s_1)·(s_2 + s_3)`. -/
def diamondHam4 : Matrix (Fin 16) (Fin 16) ℂ :=
  spinDot 4 ⟨0, by omega⟩ ⟨1, by omega⟩ +
  spinDot 4 ⟨0, by omega⟩ ⟨2, by omega⟩ +
  spinDot 4 ⟨1, by omega⟩ ⟨2, by omega⟩ +
  spinDot 4 ⟨0, by omega⟩ ⟨3, by omega⟩ +
  spinDot 4 ⟨1, by omega⟩ ⟨3, by omega⟩

lemma cellSinglet4_normSq : normSq cellSinglet4 = 1 := by
  have h12 : (Real.sqrt 12) ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hns : ∀ s : Fin 16, Complex.normSq (cellSinglet4 s) =
      (12 : ℝ)⁻¹ * ((cellSinglet4Int s : ℝ) ^ 2) := fun s => by
    unfold cellSinglet4
    rw [map_mul, map_inv₀, Complex.normSq_ofReal, Complex.normSq_intCast, ← sq, ← sq, h12]
  unfold normSq
  simp_rw [hns, ← Finset.mul_sum]
  have hsum : (∑ s : Fin 16, (cellSinglet4Int s : ℝ) ^ 2) = 12 := by
    have hint : (∑ s : Fin 16, cellSinglet4Int s ^ 2) = 12 := by decide
    exact_mod_cast hint
  rw [hsum]; norm_num

lemma cellSinglet4_triplet :
    swapOp 4 ⟨0, by omega⟩ ⟨1, by omega⟩ *ᵥ cellSinglet4 = cellSinglet4 := by
  ext s
  rw [swapOp_mulVec_apply]
  unfold cellSinglet4
  congr 1
  have h : ∀ t : Fin 16, cellSinglet4Int (bitSwap 4 ⟨0, by omega⟩ ⟨1, by omega⟩ t) = cellSinglet4Int t := by
    decide
  exact congrArg (Int.cast : ℤ → ℂ) (h s)

lemma cellSinglet4_rayleigh_diamond : rayleigh diamondHam4 cellSinglet4 = -(7 : ℝ) / 4 := by
  have hswap : ∀ (i j : Fin 4),
      (star cellSinglet4 ⬝ᵥ (swapOp 4 i j *ᵥ cellSinglet4)).re =
        (12 : ℝ)⁻¹ * ((∑ s : Fin 16, cellSinglet4Int s * cellSinglet4Int (bitSwap 4 i j s) : ℤ) : ℝ) := by
    intro i j
    have hdot : star cellSinglet4 ⬝ᵥ (swapOp 4 i j *ᵥ cellSinglet4) =
        ((12 : ℂ)⁻¹) * ((∑ s : Fin 16, cellSinglet4Int s * cellSinglet4Int (bitSwap 4 i j s) : ℤ) : ℂ) := by
      have hsw : ∀ s : Fin 16, (swapOp 4 i j *ᵥ cellSinglet4) s = cellSinglet4 (bitSwap 4 i j s) :=
        swapOp_mulVec_apply 4 i j cellSinglet4
      simp only [dotProduct, Pi.star_apply, hsw]
      simp only [cellSinglet4, star_mul, RCLike.star_def, map_inv₀, Complex.conj_ofReal,
        map_intCast, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hs12 : ((Real.sqrt 12 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 12 : ℝ) : ℂ)⁻¹ = (12 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by norm_num)]; norm_num
      calc ((cellSinglet4Int s : ℂ) * ((Real.sqrt 12 : ℝ) : ℂ)⁻¹) *
            (((Real.sqrt 12 : ℝ) : ℂ)⁻¹ * (cellSinglet4Int (bitSwap 4 i j s) : ℂ))
          = (((Real.sqrt 12 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 12 : ℝ) : ℂ)⁻¹) *
            ((cellSinglet4Int s : ℂ) * (cellSinglet4Int (bitSwap 4 i j s) : ℂ)) := by ring
        _ = (12 : ℂ)⁻¹ * ((cellSinglet4Int s : ℂ) * (cellSinglet4Int (bitSwap 4 i j s) : ℂ)) := by rw [hs12]
    rw [hdot]
    have hre : ∀ z : ℤ, ((12 : ℂ)⁻¹ * (z : ℂ)).re = (12 : ℝ)⁻¹ * (z : ℝ) := fun z => by
      simp [Complex.mul_re]
    exact hre _
  have hsum_add : rayleigh diamondHam4 cellSinglet4 =
      rayleigh (spinDot 4 ⟨0, by omega⟩ ⟨1, by omega⟩) cellSinglet4 +
      rayleigh (spinDot 4 ⟨0, by omega⟩ ⟨2, by omega⟩) cellSinglet4 +
      rayleigh (spinDot 4 ⟨1, by omega⟩ ⟨2, by omega⟩) cellSinglet4 +
      rayleigh (spinDot 4 ⟨0, by omega⟩ ⟨3, by omega⟩) cellSinglet4 +
      rayleigh (spinDot 4 ⟨1, by omega⟩ ⟨3, by omega⟩) cellSinglet4 := by
    unfold diamondHam4 rayleigh
    simp only [add_mulVec, dotProduct_add, Complex.add_re]
  rw [hsum_add]
  rw [rayleigh_spinDot_eq_swap 4 (by decide), rayleigh_spinDot_eq_swap 4 (by decide),
    rayleigh_spinDot_eq_swap 4 (by decide), rayleigh_spinDot_eq_swap 4 (by decide),
    rayleigh_spinDot_eq_swap 4 (by decide)]
  rw [hswap, hswap, hswap, hswap, hswap, cellSinglet4_normSq]
  have c01 : (∑ s : Fin 16, cellSinglet4Int s * cellSinglet4Int (bitSwap 4 ⟨0, by omega⟩ ⟨1, by omega⟩ s)) = 12 := by decide
  have c02 : (∑ s : Fin 16, cellSinglet4Int s * cellSinglet4Int (bitSwap 4 ⟨0, by omega⟩ ⟨2, by omega⟩ s)) = -6 := by decide
  have c12 : (∑ s : Fin 16, cellSinglet4Int s * cellSinglet4Int (bitSwap 4 ⟨1, by omega⟩ ⟨2, by omega⟩ s)) = -6 := by decide
  have c03 : (∑ s : Fin 16, cellSinglet4Int s * cellSinglet4Int (bitSwap 4 ⟨0, by omega⟩ ⟨3, by omega⟩ s)) = -6 := by decide
  have c13 : (∑ s : Fin 16, cellSinglet4Int s * cellSinglet4Int (bitSwap 4 ⟨1, by omega⟩ ⟨3, by omega⟩ s)) = -6 := by decide
  rw [c01, c02, c12, c03, c13]
  norm_num

lemma cellSinglet4_tip_balanced (p : Fin 4) (hp : p = ⟨2, by omega⟩ ∨ p = ⟨3, by omega⟩) (b : Bool) :
    ∑ x : Fin 16, (if x.val.testBit p.val = b then Complex.normSq (cellSinglet4 x) else 0) = 1 / 2 := by
  have h12 : (Real.sqrt 12) ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hns : ∀ x : Fin 16, Complex.normSq (cellSinglet4 x) =
      (12 : ℝ)⁻¹ * ((cellSinglet4Int x : ℝ) ^ 2) := fun x => by
    unfold cellSinglet4
    rw [map_mul, map_inv₀, Complex.normSq_ofReal, Complex.normSq_intCast, ← sq, ← sq, h12]
  have hsum : ∑ x : Fin 16, (if x.val.testBit p.val = b then Complex.normSq (cellSinglet4 x) else 0) =
      (12 : ℝ)⁻¹ * ((∑ x : Fin 16, if x.val.testBit p.val = b then cellSinglet4Int x ^ 2 else 0 : ℤ) : ℝ) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp [hns]
  rw [hsum]
  have hint : (∑ x : Fin 16, if x.val.testBit p.val = b then cellSinglet4Int x ^ 2 else 0 : ℤ) = 6 := by
    rcases hp with rfl | rfl <;> cases b <;> decide
  rw [hint]; norm_num

lemma cellSinglet4_flip_zero (p : Fin 4) (x : Fin 16) :
    star (cellSinglet4 x) * cellSinglet4 (bitFlip 4 p x) = 0 := by
  have h : ∀ (p : Fin 4) (x : Fin 16), cellSinglet4Int x * cellSinglet4Int (bitFlip 4 p x) = 0 := by
    decide
  unfold cellSinglet4
  rw [star_mul, RCLike.star_def, map_intCast]
  have hc : (cellSinglet4Int x : ℂ) * (cellSinglet4Int (bitFlip 4 p x) : ℂ) = 0 := by
    exact_mod_cast h p x
  calc ((cellSinglet4Int x : ℂ) * (starRingEnd ℂ) ((Real.sqrt 12 : ℝ) : ℂ)⁻¹) *
        (((Real.sqrt 12 : ℝ) : ℂ)⁻¹ * (cellSinglet4Int (bitFlip 4 p x) : ℂ))
      = ((starRingEnd ℂ) ((Real.sqrt 12 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 12 : ℝ) : ℂ)⁻¹) *
        ((cellSinglet4Int x : ℂ) * (cellSinglet4Int (bitFlip 4 p x) : ℂ)) := by ring
    _ = 0 := by rw [hc, mul_zero]

/-- Any bond between a tip of a cell in `cellSinglet4` and an external qubit `w` has zero expectation. -/
lemma rayleigh_spinDot_cross_cellSinglet4 {n : ℕ} {q : Fin 4 → Fin n} (hq : Function.Injective q)
    (p : Fin 4) (hp : p = ⟨2, by omega⟩ ∨ p = ⟨3, by omega⟩)
    (w : Fin n) (hw : ∀ i : Fin 4, q i ≠ w) (φ : RestBits q → ℂ) :
    let v : Fin (2 ^ n) → ℂ := fun s => cellSinglet4 (extractBits q s) * φ (clearBits q s)
    rayleigh (spinDot n (q p) w) v = 0 := by
  intro v
  have hne : q p ≠ w := hw p
  rw [rayleigh_spinDot_eq_swap n hne]
  have hns : normSq v = normSqG φ := by
    rw [normSq_bitSplit q hq v]
    have hslice : ∀ r : RestBits q,
        normSq (fun x : Fin 16 => v (insertBits q (x, r))) = Complex.normSq (φ r) := fun r => by
      have hv : ∀ x : Fin 16, v (insertBits q (x, r)) = cellSinglet4 x * φ r := fun x => by
        dsimp only [v]
        have h1 : extractBits q (insertBits q (x, r)) = x :=
          congrArg Prod.fst ((bitSplitEquiv q hq).right_inv (x, r))
        have h2 : clearBits q (insertBits q (x, r)) = r :=
          congrArg Prod.snd ((bitSplitEquiv q hq).right_inv (x, r))
        rw [h1, h2]
      unfold normSq
      have hmap : ∀ x : Fin 16, Complex.normSq (v (insertBits q (x, r))) =
          Complex.normSq (cellSinglet4 x) * Complex.normSq (φ r) := fun x => by
        rw [hv x, map_mul]
      simp_rw [hmap, ← Finset.sum_mul]
      have h1 : ∑ x : Fin 16, Complex.normSq (cellSinglet4 x) = 1 := cellSinglet4_normSq
      rw [h1, one_mul]
    exact Finset.sum_congr rfl fun r _ => hslice r
  have hsw : (star v ⬝ᵥ (swapOp n (q p) w *ᵥ v)).re = normSqG φ / 2 := by
    have hdot : star v ⬝ᵥ (swapOp n (q p) w *ᵥ v) =
        ∑ r : RestBits q, ∑ x : Fin 16,
          if x.val.testBit p.val = r.1.val.testBit w.val then
            ((Complex.normSq (cellSinglet4 x) : ℝ) : ℂ) * ((Complex.normSq (φ r) : ℝ) : ℂ)
          else 0 := by
      simp only [dotProduct, Pi.star_apply, swapOp_mulVec_apply]
      rw [← Equiv.sum_comp (bitSplitEquiv q hq).symm]
      simp only [bitSplitEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
      have hvxr : v (insertBits q (x, r)) = cellSinglet4 x * φ r := by
        dsimp only [v]
        have h1 : extractBits q (insertBits q (x, r)) = x :=
          congrArg Prod.fst ((bitSplitEquiv q hq).right_inv (x, r))
        have h2 : clearBits q (insertBits q (x, r)) = r :=
          congrArg Prod.snd ((bitSplitEquiv q hq).right_inv (x, r))
        rw [h1, h2]
      by_cases hb : x.val.testBit p.val = r.1.val.testBit w.val
      · rw [ite_eq_left hb]
        have hfix : bitSwap n (q p) w (insertBits q (x, r)) = insertBits q (x, r) := by
          apply Fin.ext; refine Nat.eq_of_testBit_eq fun t => ?_
          by_cases ht : t < n
          · rw [bitSwap_testBit]
            have hout_w : ∀ i : Fin 4, (q i).val ≠ w.val := fun i h => hw i (Fin.ext h)
            split_ifs with h1 h2
            · rw [h1, insertBits_testBit_in hq, insertBits_testBit_out q x r w.val w.isLt hout_w, hb]
            · rw [h2, insertBits_testBit_in hq, insertBits_testBit_out q x r w.val w.isLt hout_w, hb]
            · rfl
          · have hz1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitSwap n (q p) w (insertBits q (x, r))).isLt
              (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp ht)))
            have hz2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (insertBits q (x, r)).isLt
              (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp ht)))
            rw [hz1, hz2]
        rw [hfix, hvxr, star_mul]
        have hsq : ∀ z : ℂ, star z * z = ((Complex.normSq z : ℝ) : ℂ) := fun z => by
          rw [mul_comm, RCLike.star_def, Complex.mul_conj]
        calc star (φ r) * star (cellSinglet4 x) * (cellSinglet4 x * φ r)
            = (star (cellSinglet4 x) * cellSinglet4 x) * (star (φ r) * φ r) := by ring
          _ = ((Complex.normSq (cellSinglet4 x) : ℝ) : ℂ) * ((Complex.normSq (φ r) : ℝ) : ℂ) := by
                rw [hsq, hsq]
      · rw [ite_eq_right hb]
        have hextr : extractBits q (bitSwap n (q p) w (insertBits q (x, r))) = bitFlip 4 p x := by
          apply Fin.ext; refine Nat.eq_of_testBit_eq fun t => ?_
          by_cases ht : t < 4
          · have h1 := extractBits_testBit q (bitSwap n (q p) w (insertBits q (x, r))) ⟨t, ht⟩
            simp only [h1, bitSwap_testBit]
            have hbf := bitFlip_testBit 4 p x t
            rw [hbf]
            by_cases htp : t = p.val
            · have htp' : (⟨t, ht⟩ : Fin 4) = p := Fin.ext htp
              subst htp'
              rw [ite_eq_left rfl, ite_eq_left rfl]
              have hout_w : ∀ i : Fin 4, (q i).val ≠ w.val := fun i h => hw i (Fin.ext h)
              rw [insertBits_testBit_out q x r w.val w.isLt hout_w]
              cases hx : x.val.testBit t <;> cases hr : r.1.val.testBit w.val
              · exact absurd (hx.trans hr.symm) hb
              · rfl
              · rfl
              · exact absurd (hx.trans hr.symm) hb
            · have hne_q : (q ⟨t, ht⟩).val ≠ (q p).val := fun h => htp (congrArg Fin.val (hq (Fin.ext h)))
              have hne_w : (q ⟨t, ht⟩).val ≠ w.val := fun h => hw ⟨t, ht⟩ (Fin.ext h)
              rw [ite_eq_right hne_q, ite_eq_right hne_w, ite_eq_right htp, insertBits_testBit_in hq]
          · have hz1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (extractBits q (bitSwap n (q p) w (insertBits q (x, r)))).isLt
              (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp ht)))
            have hz2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitFlip 4 p x).isLt
              (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp ht)))
            rw [hz1, hz2]
        rw [hvxr]
        dsimp only [v]
        rw [hextr, star_mul]
        calc star (φ r) * star (cellSinglet4 x) *
              (cellSinglet4 (bitFlip 4 p x) * φ (clearBits q (bitSwap n (q p) w (insertBits q (x, r)))))
            = (star (cellSinglet4 x) * cellSinglet4 (bitFlip 4 p x)) *
              (star (φ r) * φ (clearBits q (bitSwap n (q p) w (insertBits q (x, r))))) := by ring
          _ = 0 := by rw [cellSinglet4_flip_zero, zero_mul]
    rw [hdot, Complex.re_sum]
    have hinner : ∀ r : RestBits q,
        (∑ x : Fin 16,
          if x.val.testBit p.val = r.1.val.testBit w.val then
            ((Complex.normSq (cellSinglet4 x) : ℝ) : ℂ) * ((Complex.normSq (φ r) : ℝ) : ℂ)
          else 0).re = (1 / 2 : ℝ) * Complex.normSq (φ r) := fun r => by
      rw [Complex.re_sum]
      have hterm : ∀ x : Fin 16,
          (if x.val.testBit p.val = r.1.val.testBit w.val then
            ((Complex.normSq (cellSinglet4 x) : ℝ) : ℂ) * ((Complex.normSq (φ r) : ℝ) : ℂ)
          else 0).re =
          (if x.val.testBit p.val = r.1.val.testBit w.val then Complex.normSq (cellSinglet4 x) else 0) *
            Complex.normSq (φ r) := fun x => by
        split_ifs
        · rw [← Complex.ofReal_mul, Complex.ofReal_re]
        · simp
      simp_rw [hterm, ← Finset.sum_mul, cellSinglet4_tip_balanced p hp]
    simp_rw [hinner, ← Finset.mul_sum]
    unfold normSqG; ring
  rw [hns, hsw]; ring

lemma rayleigh_spinDot_of_swap_pos {n : ℕ} {a b : Fin n} (hab : a ≠ b) (v : Fin (2 ^ n) → ℂ)
    (h : swapOp n a b *ᵥ v = v) :
    rayleigh (spinDot n a b) v = (1 : ℝ) / 4 * normSq v := by
  rw [rayleigh_spinDot_eq_swap n hab, h, ← normSq_eq_dotProduct_re]; ring

lemma rayleigh_spinDot_of_swap_neg {n : ℕ} {a b : Fin n} (hab : a ≠ b) (v : Fin (2 ^ n) → ℂ)
    (h : swapOp n a b *ᵥ v = -v) :
    rayleigh (spinDot n a b) v = -(3 : ℝ) / 4 * normSq v := by
  rw [rayleigh_spinDot_eq_swap n hab, h, dotProduct_neg, Complex.neg_re, ← normSq_eq_dotProduct_re]
  ring

/-- On any inactive diagonal (`swapOp a b *ᵥ v = -v`), the total diagonal-to-tip interaction
    `(s_a + s_b) · s_c` has zero expectation. -/
lemma rayleigh_tip_bonds_inactive {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (v : Fin (2 ^ n) → ℂ)
    (h : swapOp n a b *ᵥ v = -v) :
    rayleigh (spinDot n a c + spinDot n b c) v = 0 := by
  let q : Fin 3 → Fin n := ![a, b, c]
  have hq : Function.Injective q := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [q]
  have hq0 : q (0 : Fin 3) = a := rfl
  have hq1 : q (1 : Fin 3) = b := rfl
  have hq2 : q (2 : Fin 3) = c := rfl
  have hadd : rayleigh (spinDot n a c + spinDot n b c) v =
      rayleigh (spinDot n (q 0) (q 2)) v + rayleigh (spinDot n (q 1) (q 2)) v := by
    rw [hq0, hq1, hq2]; unfold rayleigh; simp only [add_mulVec, dotProduct_add, Complex.add_re]
  have h02ne : (0 : Fin 3) ≠ 2 := by decide
  have h12ne : (1 : Fin 3) ≠ 2 := by decide
  rw [hadd, rayleigh_spinDot_in hq h02ne, rayleigh_spinDot_in hq h12ne, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r _ => ?_
  set w : Fin 8 → ℂ := fun x => v (insertBits q (x, r))
  have hw_neg : ∀ x : Fin 8, w (bitSwap 3 0 1 x) = -w x := fun x => by
    dsimp only [w]
    rw [← insertBits_bitSwap_in hq, hq0, hq1, ← swapOp_mulVec_apply n a b v, h, Pi.neg_apply]
  have heq_neg_zero : ∀ z : ℂ, z = -z → z = 0 := fun z hz => by
    apply Complex.ext <;> (have := congrArg Complex.re hz; have := congrArg Complex.im hz; simp at *; linarith)
  have hw0 : w 0 = 0 := by
    have hfix : bitSwap 3 (0 : Fin 3) 1 0 = 0 := by decide
    have := hw_neg 0; rw [hfix] at this; exact heq_neg_zero _ this
  have hw3 : w 3 = 0 := by
    have hfix : bitSwap 3 (0 : Fin 3) 1 3 = 3 := by decide
    have := hw_neg 3; rw [hfix] at this; exact heq_neg_zero _ this
  have hw4 : w 4 = 0 := by
    have hfix : bitSwap 3 (0 : Fin 3) 1 4 = 4 := by decide
    have := hw_neg 4; rw [hfix] at this; exact heq_neg_zero _ this
  have hw7 : w 7 = 0 := by
    have hfix : bitSwap 3 (0 : Fin 3) 1 7 = 7 := by decide
    have := hw_neg 7; rw [hfix] at this; exact heq_neg_zero _ this
  have hw2 : w 2 = -w 1 := by
    have hsw : bitSwap 3 (0 : Fin 3) 1 1 = 2 := by decide
    have := hw_neg 1; rwa [hsw] at this
  have hw6 : w 6 = -w 5 := by
    have hsw : bitSwap 3 (0 : Fin 3) 1 5 = 6 := by decide
    have := hw_neg 5; rwa [hsw] at this
  rw [rayleigh_spinDot_eq_swap 3 h02ne, rayleigh_spinDot_eq_swap 3 h12ne]
  have hsum_sw : (star w ⬝ᵥ (swapOp 3 0 2 *ᵥ w)) +
      (star w ⬝ᵥ (swapOp 3 1 2 *ᵥ w)) = star w ⬝ᵥ w := by
    have hs02 : ∀ x : Fin 8, (swapOp 3 0 2 *ᵥ w) x = w (bitSwap 3 0 2 x) :=
      swapOp_mulVec_apply 3 0 2 w
    have hs12 : ∀ x : Fin 8, (swapOp 3 1 2 *ᵥ w) x = w (bitSwap 3 1 2 x) :=
      swapOp_mulVec_apply 3 1 2 w
    simp only [dotProduct, Pi.star_apply, hs02, hs12, Fin.sum_univ_eight]
    have b02_1 : bitSwap 3 (0 : Fin 3) 2 1 = 4 := by decide
    have b02_2 : bitSwap 3 (0 : Fin 3) 2 2 = 2 := by decide
    have b02_5 : bitSwap 3 (0 : Fin 3) 2 5 = 5 := by decide
    have b02_6 : bitSwap 3 (0 : Fin 3) 2 6 = 3 := by decide
    have b12_1 : bitSwap 3 (1 : Fin 3) 2 1 = 1 := by decide
    have b12_2 : bitSwap 3 (1 : Fin 3) 2 2 = 4 := by decide
    have b12_5 : bitSwap 3 (1 : Fin 3) 2 5 = 3 := by decide
    have b12_6 : bitSwap 3 (1 : Fin 3) 2 6 = 6 := by decide
    simp only [b02_1, b02_2, b02_5, b02_6, b12_1, b12_2, b12_5, b12_6,
      hw0, hw3, hw4, hw7, hw2, hw6, star_zero, star_neg, zero_mul, mul_zero,
      add_zero, zero_add, neg_mul, mul_neg, neg_neg]
    ring
  have hre := congrArg Complex.re hsum_sw
  rw [Complex.add_re, normSq_eq_dotProduct_re] at hre
  change (2 * (star w ⬝ᵥ (swapOp 3 0 2 *ᵥ w)).re - normSq w) / 4 +
    (2 * (star w ⬝ᵥ (swapOp 3 1 2 *ᵥ w)).re - normSq w) / 4 = 0
  linarith only [hre]

/-- Lower bound on `H₁` (`E(H₁) ≥ -49029/20000`), derived immediately from `H2Op_rayleigh_lower_bound`
    by averaging `v ⊗ |0⟩` and `v ⊗ |1⟩` on the 6th qubit `w`. -/
theorem H1Op_rayleigh_lower_bound (v : Fin 32 → ℂ) :
    -(49029 : ℝ) / 20000 * normSq v ≤ rayleigh H1Op v := by
  let v0 : Fin 64 → ℂ := fun s => if h : s.val < 32 then v ⟨s.val, h⟩ else 0
  let v1 : Fin 64 → ℂ := fun s => if h : 32 ≤ s.val then v ⟨s.val - 32, by omega⟩ else 0
  have hsum64 : ∀ f : Fin 64 → ℂ, ∑ s : Fin 64, f s =
      (∑ s : Fin 32, f ⟨s.val, by omega⟩) + (∑ s : Fin 32, f ⟨s.val + 32, by omega⟩) := fun f => by
    have h := Fin.sum_univ_add (a := 32) (b := 32) (f := f)
    simpa only [Fin.castAdd, Fin.natAdd, Fin.addNat, Fin.castLE, Nat.add_comm] using h
  have hsum64R : ∀ f : Fin 64 → ℝ, ∑ s : Fin 64, f s =
      (∑ s : Fin 32, f ⟨s.val, by omega⟩) + (∑ s : Fin 32, f ⟨s.val + 32, by omega⟩) := fun f => by
    have h := Fin.sum_univ_add (a := 32) (b := 32) (f := f)
    simpa only [Fin.castAdd, Fin.natAdd, Fin.addNat, Fin.castLE, Nat.add_comm] using h
  have hv0_ns : normSq v0 = normSq v := by
    unfold normSq
    rw [hsum64R]
    have h1 : ∀ s : Fin 32, v0 ⟨s.val, by omega⟩ = v s := fun s => by simp [v0, s.isLt]
    have h2 : ∀ s : Fin 32, v0 ⟨s.val + 32, by omega⟩ = 0 := fun s => by
      have : ¬ s.val + 32 < 32 := by omega
      simp [v0, this]
    simp [h1, h2]
  have hv1_ns : normSq v1 = normSq v := by
    unfold normSq
    rw [hsum64R]
    have h1 : ∀ s : Fin 32, v1 ⟨s.val, by omega⟩ = 0 := fun s => by
      have : ¬ 32 ≤ s.val := by omega
      simp [v1, this]
    have h2 : ∀ s : Fin 32, v1 ⟨s.val + 32, by omega⟩ = v s := fun s => by
      have : 32 ≤ s.val + 32 := by omega
      simp [v1, this]
    simp [h1, h2]
  have hadd32_tb : ∀ (x : Fin 32) (k : ℕ), (x.val + 32).testBit k =
      if k = 5 then true else x.val.testBit k := fun x k => by
    by_cases hk5 : k = 5
    · subst hk5; have hx := x.isLt; simp [Nat.testBit, Nat.shiftRight_eq_div_pow]; omega
    · rw [ite_eq_right hk5]
      by_cases hlt : k < 5
      · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have h32 : (32 : ℕ) = 2 ^ k * 2 ^ (5 - k) := by
          rw [← pow_add, show k + (5 - k) = 5 by omega]; norm_num
        have hdiv : (x.val + 32) / 2 ^ k = x.val / 2 ^ k + 2 ^ (5 - k) := by
          have hadd : x.val + 32 = x.val + 2 ^ k * 2 ^ (5 - k) := by rw [← h32]
          rw [hadd, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k)]
        rw [hdiv]
        have heven : 2 ∣ 2 ^ (5 - k) := dvd_pow_self 2 (by omega)
        rcases heven with ⟨q, hq⟩
        rw [hq, Nat.add_mul_mod_self_left]
      · have hge : 6 ≤ k := by omega
        have h1 : (x.val + 32).testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : x.val + 32 < 2 ^ 6) (Nat.pow_le_pow_right (by omega) hge))
        have h2 : x.val.testBit k = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : x.val < 2 ^ 6) (Nat.pow_le_pow_right (by omega) hge))
        rw [h1, h2]
  have hsd_in : ∀ (i j : Fin 5) (hij : i ≠ j),
      rayleigh (spinDot 6 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) v0 = rayleigh (spinDot 5 i j) v ∧
      rayleigh (spinDot 6 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) v1 = rayleigh (spinDot 5 i j) v := by
    intro i j hij
    have hij6 : (⟨i.val, by omega⟩ : Fin 6) ≠ ⟨j.val, by omega⟩ := fun h =>
      hij (Fin.ext (by simpa using congrArg Fin.val h))
    have hbs0 : ∀ s : Fin 32,
        bitSwap 6 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨s.val, by omega⟩ =
          ⟨(bitSwap 5 i j s).val, by omega⟩ := fun s => by
      apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
      rw [bitSwap_testBit, bitSwap_testBit]
    have hbs1 : ∀ s : Fin 32,
        bitSwap 6 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨s.val + 32, by omega⟩ =
          ⟨(bitSwap 5 i j s).val + 32, by omega⟩ := fun s => by
      apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
      rw [bitSwap_testBit, hadd32_tb, hadd32_tb, hadd32_tb, hadd32_tb, bitSwap_testBit]
      have hi5 : i.val ≠ 5 := by omega
      have hj5 : j.val ≠ 5 := by omega
      by_cases hki : k = i.val
      · subst hki; simp [hi5, hj5]
      · by_cases hkj : k = j.val
        · subst hkj; simp [hki, hi5, hj5]
        · simp [hki, hkj]
    constructor
    · rw [rayleigh_spinDot_eq_swap 6 hij6, rayleigh_spinDot_eq_swap 5 hij, hv0_ns]
      have hsw : star v0 ⬝ᵥ (swapOp 6 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ *ᵥ v0) =
          star v ⬝ᵥ (swapOp 5 i j *ᵥ v) := by
        simp only [dotProduct, Pi.star_apply]
        have h6 : ∀ s : Fin 64, (swapOp 6 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ *ᵥ v0) s =
            v0 (bitSwap 6 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ s) := fun s =>
          swapOp_mulVec_apply 6 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ v0 s
        have h5 : ∀ s : Fin 32, (swapOp 5 i j *ᵥ v) s = v (bitSwap 5 i j s) := fun s =>
          swapOp_mulVec_apply 5 i j v s
        simp_rw [h6, h5]
        rw [hsum64]
        have h1 : ∀ s : Fin 32, star (v0 ⟨s.val, by omega⟩) *
            v0 (bitSwap 6 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨s.val, by omega⟩) =
            star (v s) * v (bitSwap 5 i j s) := fun s => by
          rw [hbs0]; simp [v0, s.isLt]
        have h2 : ∀ s : Fin 32, star (v0 ⟨s.val + 32, by omega⟩) *
            v0 (bitSwap 6 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨s.val + 32, by omega⟩) = 0 := fun s => by
          have : ¬ s.val + 32 < 32 := by omega
          simp [v0, this]
        simp_rw [h1, h2, Finset.sum_const_zero, add_zero]
      rw [hsw]
    · rw [rayleigh_spinDot_eq_swap 6 hij6, rayleigh_spinDot_eq_swap 5 hij, hv1_ns]
      have hsw : star v1 ⬝ᵥ (swapOp 6 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ *ᵥ v1) =
          star v ⬝ᵥ (swapOp 5 i j *ᵥ v) := by
        simp only [dotProduct, Pi.star_apply]
        have h6 : ∀ s : Fin 64, (swapOp 6 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ *ᵥ v1) s =
            v1 (bitSwap 6 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ s) := fun s =>
          swapOp_mulVec_apply 6 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ v1 s
        have h5 : ∀ s : Fin 32, (swapOp 5 i j *ᵥ v) s = v (bitSwap 5 i j s) := fun s =>
          swapOp_mulVec_apply 5 i j v s
        simp_rw [h6, h5]
        rw [hsum64]
        have h1 : ∀ s : Fin 32, star (v1 ⟨s.val, by omega⟩) *
            v1 (bitSwap 6 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨s.val, by omega⟩) = 0 := fun s => by
          have : ¬ 32 ≤ s.val := by omega
          simp [v1, this]
        have h2 : ∀ s : Fin 32, star (v1 ⟨s.val + 32, by omega⟩) *
            v1 (bitSwap 6 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨s.val + 32, by omega⟩) =
            star (v s) * v (bitSwap 5 i j s) := fun s => by
          rw [hbs1]
          simp [v1]
        simp_rw [h1, h2, Finset.sum_const_zero, zero_add]
      rw [hsw]
  have hsd_35 : rayleigh (spinDot 6 ⟨3, by omega⟩ ⟨5, by omega⟩) v0 +
      rayleigh (spinDot 6 ⟨3, by omega⟩ ⟨5, by omega⟩) v1 = 0 := by
    rw [rayleigh_spinDot_eq_swap 6 (by decide), rayleigh_spinDot_eq_swap 6 (by decide), hv0_ns, hv1_ns]
    have hsw : (star v0 ⬝ᵥ (swapOp 6 ⟨3, by omega⟩ ⟨5, by omega⟩ *ᵥ v0)) +
        (star v1 ⬝ᵥ (swapOp 6 ⟨3, by omega⟩ ⟨5, by omega⟩ *ᵥ v1)) = star v ⬝ᵥ v := by
      simp only [dotProduct, Pi.star_apply]
      have h60 : ∀ s : Fin 64, (swapOp 6 ⟨3, by omega⟩ ⟨5, by omega⟩ *ᵥ v0) s =
          v0 (bitSwap 6 ⟨3, by omega⟩ ⟨5, by omega⟩ s) := fun s =>
        swapOp_mulVec_apply 6 ⟨3, by omega⟩ ⟨5, by omega⟩ v0 s
      have h61 : ∀ s : Fin 64, (swapOp 6 ⟨3, by omega⟩ ⟨5, by omega⟩ *ᵥ v1) s =
          v1 (bitSwap 6 ⟨3, by omega⟩ ⟨5, by omega⟩ s) := fun s =>
        swapOp_mulVec_apply 6 ⟨3, by omega⟩ ⟨5, by omega⟩ v1 s
      simp_rw [h60, h61]
      rw [hsum64, hsum64]
      have h0_hi : ∀ s : Fin 32, star (v0 ⟨s.val + 32, by omega⟩) *
          v0 (bitSwap 6 ⟨3, by omega⟩ ⟨5, by omega⟩ ⟨s.val + 32, by omega⟩) = 0 := fun s => by
        have : ¬ s.val + 32 < 32 := by omega
        simp [v0, this]
      have h1_lo : ∀ s : Fin 32, star (v1 ⟨s.val, by omega⟩) *
          v1 (bitSwap 6 ⟨3, by omega⟩ ⟨5, by omega⟩ ⟨s.val, by omega⟩) = 0 := fun s => by
        have : ¬ 32 ≤ s.val := by omega
        simp [v1, this]
      have h0_lo : ∀ s : Fin 32, star (v0 ⟨s.val, by omega⟩) *
          v0 (bitSwap 6 ⟨3, by omega⟩ ⟨5, by omega⟩ ⟨s.val, by omega⟩) =
          if s.val.testBit 3 = false then star (v s) * v s else 0 := fun s => by
        have hs5 : s.val.testBit 5 = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le s.isLt (by norm_num))
        by_cases h3 : s.val.testBit 3 = false
        · have hfix : bitSwap 6 ⟨3, by omega⟩ ⟨5, by omega⟩ ⟨s.val, by omega⟩ = ⟨s.val, by omega⟩ := by
            apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
            rw [bitSwap_testBit]; split_ifs with h1 h2
            · rw [h1, hs5, h3]
            · rw [h2, h3, hs5]
            · rfl
          rw [ite_eq_left h3, hfix]; simp [v0, s.isLt]
        · rw [ite_eq_right h3]
          set t := bitSwap 6 ⟨3, by omega⟩ ⟨5, by omega⟩ ⟨s.val, by omega⟩
          have hge : 32 ≤ t.val := by
            have hbit5 : t.val.testBit 5 = true := by
              dsimp only [t]; rw [bitSwap_testBit]; simp [h3]
            by_contra hlt
            have := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt : t.val < 2 ^ 5)
            rw [this] at hbit5; exact Bool.false_ne_true hbit5
          have hnot : ¬ t.val < 32 := by omega
          have hvt : v0 t = 0 := by dsimp only [v0]; exact dite_eq_right hnot
          rw [hvt, mul_zero]
      have h1_hi : ∀ s : Fin 32, star (v1 ⟨s.val + 32, by omega⟩) *
          v1 (bitSwap 6 ⟨3, by omega⟩ ⟨5, by omega⟩ ⟨s.val + 32, by omega⟩) =
          if s.val.testBit 3 = true then star (v s) * v s else 0 := fun s => by
        have hs5 : (s.val + 32).testBit 5 = true := by rw [hadd32_tb]; simp
        have hs3 : (s.val + 32).testBit 3 = s.val.testBit 3 := by rw [hadd32_tb]; simp
        by_cases h3 : s.val.testBit 3 = true
        · have hfix : bitSwap 6 ⟨3, by omega⟩ ⟨5, by omega⟩ ⟨s.val + 32, by omega⟩ = ⟨s.val + 32, by omega⟩ := by
            apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
            rw [bitSwap_testBit]; split_ifs with h1 h2
            · rw [h1, hs5, hs3, h3]
            · rw [h2, hs3, h3, hs5]
            · rfl
          rw [ite_eq_left h3, hfix]; simp [v1]
        · rw [ite_eq_right h3]
          set t := bitSwap 6 ⟨3, by omega⟩ ⟨5, by omega⟩ ⟨s.val + 32, by omega⟩
          have hlt : t.val < 32 := by
            have hbit5 : t.val.testBit 5 = false := by
              dsimp only [t]; rw [bitSwap_testBit]; simp [hs3, h3]
            have hlt64 : t.val < 64 := t.isLt
            rw [Nat.testBit_eq_decide_div_mod_eq] at hbit5
            simp only [decide_eq_false_iff_not] at hbit5
            omega
          have hnot : ¬ 32 ≤ t.val := by omega
          have hvt : v1 t = 0 := by dsimp only [v1]; exact dite_eq_right hnot
          rw [hvt, mul_zero]
      simp_rw [h0_hi, h1_lo, h0_lo, h1_hi, Finset.sum_const_zero, add_zero, zero_add,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      cases s.val.testBit 3 <;> simp
    have hre := congrArg Complex.re hsw
    rw [Complex.add_re, normSq_eq_dotProduct_re] at hre
    linarith only [hre]
  have hsum2 : rayleigh H2Op v0 + rayleigh H2Op v1 = 2 * rayleigh H1Op v := by
    have hsplit2 : ∀ u : Fin 64 → ℂ, rayleigh H2Op u =
        rayleigh (spinDot 6 ⟨0, by omega⟩ ⟨2, by omega⟩) u +
        rayleigh (spinDot 6 ⟨1, by omega⟩ ⟨2, by omega⟩) u +
        rayleigh (spinDot 6 ⟨0, by omega⟩ ⟨3, by omega⟩) u +
        rayleigh (spinDot 6 ⟨1, by omega⟩ ⟨3, by omega⟩) u +
        rayleigh (spinDot 6 ⟨4, by omega⟩ ⟨2, by omega⟩) u +
        rayleigh (spinDot 6 ⟨3, by omega⟩ ⟨5, by omega⟩) u := fun u => by
      unfold H2Op rayleigh; simp only [add_mulVec, dotProduct_add, Complex.add_re]
    have hsplit1 : rayleigh H1Op v =
        rayleigh (spinDot 5 ⟨0, by omega⟩ ⟨2, by omega⟩) v +
        rayleigh (spinDot 5 ⟨1, by omega⟩ ⟨2, by omega⟩) v +
        rayleigh (spinDot 5 ⟨0, by omega⟩ ⟨3, by omega⟩) v +
        rayleigh (spinDot 5 ⟨1, by omega⟩ ⟨3, by omega⟩) v +
        rayleigh (spinDot 5 ⟨4, by omega⟩ ⟨2, by omega⟩) v := by
      unfold H1Op rayleigh; simp only [add_mulVec, dotProduct_add, Complex.add_re]
    rw [hsplit2 v0, hsplit2 v1, hsplit1]
    have h02 := hsd_in ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide)
    have h12 := hsd_in ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide)
    have h03 := hsd_in ⟨0, by omega⟩ ⟨3, by omega⟩ (by decide)
    have h13 := hsd_in ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide)
    have h42 := hsd_in ⟨4, by omega⟩ ⟨2, by omega⟩ (by decide)
    linarith only [h02.1, h02.2, h12.1, h12.2, h03.1, h03.2, h13.1, h13.2, h42.1, h42.2, hsd_35]
  have hb0 := H2Op_rayleigh_lower_bound v0
  have hb1 := H2Op_rayleigh_lower_bound v1
  rw [hv0_ns] at hb0
  rw [hv1_ns] at hb1
  linarith only [hb0, hb1, hsum2]

/-! ## Section 5: `G₁₂`-Averaged Singlet Contraction for Exterior-Preserving Replacement -/

/-- Extract bit `i : Fin m` of `s : Fin (2 ^ m)` as `Fin 2`. -/
def bitFin {m : ℕ} (s : Fin (2 ^ m)) (i : Fin m) : Fin 2 :=
  if s.val.testBit i.val then 1 else 0

/-- Equivalence `Fin (2 ^ m) ≃ (Fin m → Fin 2)`. -/
def finPowEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Fin 2) where
  toFun s i := bitFin s i
  invFun f := ⟨bitsToNat m (fun i => if h : i < m then (f ⟨i, h⟩).val == 1 else false), bitsToNat_lt _ _⟩
  left_inv s := by
    apply Fin.ext; refine Nat.eq_of_testBit_eq fun j => ?_
    rw [bitsToNat_testBit]
    by_cases hj : j < m
    · simp only [hj, ↓reduceIte, ↓reduceDIte, bitFin]
      cases s.val.testBit j <;> simp
    · simp only [hj, ↓reduceIte]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le s.isLt (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hj)))
  right_inv f := by
    funext i
    simp only [bitFin, bitsToNat_testBit, i.isLt, ↓reduceIte, ↓reduceDIte]
    rcases hf : f i with ⟨val, hlt⟩
    interval_cases val <;> simp

/-- `m`-fold tensor power `(g12 k)^{⊗ m}` on `Fin (2 ^ m)`. -/
def g12Pow (k : Fin 4 × Fin 3) (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
  Matrix.of fun r c => ∏ i : Fin m, g12 k (bitFin r i) (bitFin c i)

lemma g12Pow_unitary (k : Fin 4 × Fin 3) (m : ℕ) :
    g12Pow k m * (g12Pow k m)ᴴ = 1 ∧ (g12Pow k m)ᴴ * g12Pow k m = 1 := by
  suffices h : g12Pow k m * (g12Pow k m)ᴴ = 1 from ⟨h, mul_eq_one_comm.mp h⟩
  ext r c
  simp only [Matrix.mul_apply, conjTranspose_apply, g12Pow, Matrix.of_apply, Matrix.one_apply]
  have hprod : ∑ t : Fin (2 ^ m), (∏ i : Fin m, g12 k (bitFin r i) (bitFin t i)) *
      star (∏ i : Fin m, g12 k (bitFin c i) (bitFin t i)) =
      ∏ i : Fin m, ∑ b : Fin 2, g12 k (bitFin r i) b * star (g12 k (bitFin c i) b) := by
    rw [Fintype.prod_sum]
    rw [← Equiv.sum_comp (finPowEquiv m).symm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hbf : bitFin ((finPowEquiv m).symm f) i = f i := congr_fun ((finPowEquiv m).right_inv f) i
    rw [hbf]
  rw [hprod]
  have h1 : ∀ i : Fin m, ∑ b : Fin 2, g12 k (bitFin r i) b * star (g12 k (bitFin c i) b) =
      if bitFin r i = bitFin c i then 1 else 0 := fun i => by
    have hu := congr_fun (congr_fun (g12_unitary k).1 (bitFin r i)) (bitFin c i)
    simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using hu
  simp_rw [h1]
  by_cases hrc : r = c
  · subst hrc; simp
  · rw [ite_eq_right hrc]
    have hex : ∃ i : Fin m, bitFin r i ≠ bitFin c i := by
      by_contra hall
      push Not at hall
      apply hrc
      exact (finPowEquiv m).injective (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

lemma g12Pow_comm_swapOp (k : Fin 4 × Fin 3) (m : ℕ) (i j : Fin m) :
    g12Pow k m * swapOp m i j = swapOp m i j * g12Pow k m := by
  ext r c
  have hL : (g12Pow k m * swapOp m i j) r c = g12Pow k m r (bitSwap m i j c) := by
    simp only [Matrix.mul_apply, swapOp, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (bitSwap m i j c)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : (swapOp m i j * g12Pow k m) r c = g12Pow k m (bitSwap m i j r) c := by
    simp only [Matrix.mul_apply, swapOp, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (bitSwap m i j r)]
    · simp [bitSwap_bitSwap]
    · intro b _ hb; simp only [ite_eq_right_iff]; intro h; exact absurd (by rw [h, bitSwap_bitSwap]) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]
  simp only [g12Pow, Matrix.of_apply]
  rw [← Equiv.prod_comp (Equiv.swap i j)]
  have hbit : ∀ (x : Fin (2 ^ m)) (u : Fin m),
      bitFin (bitSwap m i j x) u = bitFin x (Equiv.swap i j u) := fun x u => by
    unfold bitFin
    rw [bitSwap_testBit]
    by_cases hui : u = i
    · subst hui; simp
    · by_cases huj : u = j
      · subst huj
        have hu' : u.val ≠ i.val := fun h => hui (Fin.ext h)
        rw [ite_eq_right hu', ite_eq_left rfl, Equiv.swap_apply_right]
      · have hui' : u.val ≠ i.val := fun h => hui (Fin.ext h)
        have huj' : u.val ≠ j.val := fun h => huj (Fin.ext h)
        rw [ite_eq_right hui', ite_eq_right huj', Equiv.swap_apply_of_ne_of_ne hui huj]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [hbit c (Equiv.swap i j t), Equiv.swap_apply_self, hbit r t]

lemma g12Pow_comm_spinDot (k : Fin 4 × Fin 3) (m : ℕ) {i j : Fin m} (hij : i ≠ j) :
    g12Pow k m * spinDot m i j = spinDot m i j * g12Pow k m := by
  unfold spinDot
  rw [heisenberg_eq_two_swap_sub_one m hij, Matrix.mul_smul, Matrix.smul_mul,
    mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
    g12Pow_comm_swapOp]

lemma g12Pow_comm_H1Op (k : Fin 4 × Fin 3) :
    g12Pow k 5 * H1Op = H1Op * g12Pow k 5 := by
  unfold H1Op
  simp only [mul_add, add_mul]
  rw [g12Pow_comm_spinDot k 5 (i := ⟨0, by omega⟩) (j := ⟨2, by omega⟩) (by decide),
    g12Pow_comm_spinDot k 5 (i := ⟨1, by omega⟩) (j := ⟨2, by omega⟩) (by decide),
    g12Pow_comm_spinDot k 5 (i := ⟨0, by omega⟩) (j := ⟨3, by omega⟩) (by decide),
    g12Pow_comm_spinDot k 5 (i := ⟨1, by omega⟩) (j := ⟨3, by omega⟩) (by decide),
    g12Pow_comm_spinDot k 5 (i := ⟨4, by omega⟩) (j := ⟨2, by omega⟩) (by decide)]

/-- Determinant of `g12 k` has unit norm squared. -/
lemma g12_det_normSq (k : Fin 4 × Fin 3) : Complex.normSq (g12 k).det = 1 := by
  rcases k with ⟨p, r⟩
  have hmul : (g12 (p, r)).det = (pauli2 p).det * (cyc2 r).det := Matrix.det_mul _ _
  rw [hmul, map_mul]
  have hp : Complex.normSq (pauli2 p).det = 1 := by
    fin_cases p <;> simp [pauli2, Matrix.det_fin_two]
  have hr : Complex.normSq (cyc2 r).det = 1 := by
    rcases r with ⟨rv, hrv⟩
    interval_cases rv
    · simp [cyc2, Matrix.det_fin_two]
    · have h1 : (cyc2 ⟨1, by omega⟩).det = 1 := by
        apply Complex.ext <;> norm_num [cyc2, Matrix.det_fin_two]
      rw [h1]; simp
    · have h2 : (cyc2 ⟨2, by omega⟩).det = 1 := by
        apply Complex.ext <;> norm_num [cyc2, Matrix.det_fin_two]
      rw [h2]; simp
  rw [hp, hr, mul_one]

/-- Antisymmetric 2×2 singlet tensor `S₂ = !![0, 1; -1, 0]`. -/
def singMat2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

lemma singMat2_g12_intertwine (k : Fin 4 × Fin 3) :
    singMat2 * g12 k = (g12 k).det • ((g12 k)ᴴ)ᵀ * singMat2 := by
  have h1 : (g12 k)ᵀ * singMat2 * g12 k = (g12 k).det • singMat2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [singMat2, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring
  have hinv : ((g12 k)ᴴ)ᵀ * (g12 k)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, (g12_unitary k).1, Matrix.transpose_one]
  calc singMat2 * g12 k
      = (((g12 k)ᴴ)ᵀ * (g12 k)ᵀ) * (singMat2 * g12 k) := by rw [hinv, Matrix.one_mul]
    _ = ((g12 k)ᴴ)ᵀ * ((g12 k)ᵀ * singMat2 * g12 k) := by simp only [Matrix.mul_assoc]
    _ = ((g12 k)ᴴ)ᵀ * ((g12 k).det • singMat2) := by rw [h1]
    _ = (g12 k).det • ((g12 k)ᴴ)ᵀ * singMat2 := by rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Equivalence `Fin (2 ^ 4) × Fin 2 ≃ Fin (2 ^ 5)` splitting the first 4 bits `(A,B,C,D)` and bit 4 (`v`). -/
def combine41 : Fin (2 ^ 4) × Fin 2 ≃ Fin (2 ^ 5) where
  toFun p := ⟨p.1.val + 16 * p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  invFun s := (⟨s.val % 16, by have := s.isLt; omega⟩, ⟨s.val / 16, by have := s.isLt; omega⟩)
  left_inv p := by
    rcases p with ⟨x, b⟩
    have hx := x.isLt; have hb := b.isLt
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
  right_inv s := by apply Fin.ext; dsimp; omega

lemma combine41_bitFin_lt4 (x : Fin (2 ^ 4)) (b : Fin 2) (i : Fin 4) :
    bitFin (combine41 (x, b)) ⟨i.val, by omega⟩ = bitFin x i := by
  unfold bitFin combine41
  simp only [Equiv.coe_fn_mk]
  have htb : (x.val + 16 * b.val).testBit i.val = x.val.testBit i.val := by
    have hi := i.isLt
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have h16 : (16 : ℕ) = 2 ^ i.val * 2 ^ (4 - i.val) := by
      rw [← pow_add, show i.val + (4 - i.val) = 4 by omega]; norm_num
    have hdiv : (x.val + 16 * b.val) / 2 ^ i.val = x.val / 2 ^ i.val + 2 ^ (4 - i.val) * b.val := by
      have hadd : x.val + 16 * b.val = x.val + 2 ^ i.val * (2 ^ (4 - i.val) * b.val) := by
        rw [← mul_assoc, ← h16]
      rw [hadd, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
    rw [hdiv]
    have heven : 2 ∣ 2 ^ (4 - i.val) := dvd_pow_self 2 (by omega)
    rcases heven with ⟨q, hq⟩
    rw [hq, mul_assoc, Nat.add_mul_mod_self_left]
  simp only [htb]

lemma combine41_bitFin_4 (x : Fin (2 ^ 4)) (b : Fin 2) :
    bitFin (combine41 (x, b)) ⟨4, by omega⟩ = b := by
  unfold bitFin combine41
  simp only [Equiv.coe_fn_mk]
  have hx : x.val < 16 := x.isLt
  rcases b with ⟨bv, hbv⟩
  interval_cases bv
  · have h : x.val.testBit 4 = false := Nat.testBit_lt_two_pow hx
    simp [h]
  · have h : (x.val + 16).testBit 4 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
    simp [h]

attribute [irreducible] g12

lemma g12Pow_five_combine41 (k : Fin 4 × Fin 3) (x x' : Fin (2 ^ 4)) (b b' : Fin 2) :
    g12Pow k 5 (combine41 (x, b)) (combine41 (x', b')) =
      g12Pow k 4 x x' * g12 k b b' := by
  simp only [g12Pow, Matrix.of_apply, Fin.prod_univ_five, Fin.prod_univ_four]
  have h0 := combine41_bitFin_lt4 x b ⟨0, by omega⟩
  have h1 := combine41_bitFin_lt4 x b ⟨1, by omega⟩
  have h2 := combine41_bitFin_lt4 x b ⟨2, by omega⟩
  have h3 := combine41_bitFin_lt4 x b ⟨3, by omega⟩
  have h4 := combine41_bitFin_4 x b
  have h0' := combine41_bitFin_lt4 x' b' ⟨0, by omega⟩
  have h1' := combine41_bitFin_lt4 x' b' ⟨1, by omega⟩
  have h2' := combine41_bitFin_lt4 x' b' ⟨2, by omega⟩
  have h3' := combine41_bitFin_lt4 x' b' ⟨3, by omega⟩
  have h4' := combine41_bitFin_4 x' b'
  change g12 k (bitFin (combine41 (x, b)) ⟨0, by omega⟩) (bitFin (combine41 (x', b')) ⟨0, by omega⟩) *
    g12 k (bitFin (combine41 (x, b)) ⟨1, by omega⟩) (bitFin (combine41 (x', b')) ⟨1, by omega⟩) *
    g12 k (bitFin (combine41 (x, b)) ⟨2, by omega⟩) (bitFin (combine41 (x', b')) ⟨2, by omega⟩) *
    g12 k (bitFin (combine41 (x, b)) ⟨3, by omega⟩) (bitFin (combine41 (x', b')) ⟨3, by omega⟩) *
    g12 k (bitFin (combine41 (x, b)) ⟨4, by omega⟩) (bitFin (combine41 (x', b')) ⟨4, by omega⟩) =
    g12 k (bitFin x ⟨0, by omega⟩) (bitFin x' ⟨0, by omega⟩) *
    g12 k (bitFin x ⟨1, by omega⟩) (bitFin x' ⟨1, by omega⟩) *
    g12 k (bitFin x ⟨2, by omega⟩) (bitFin x' ⟨2, by omega⟩) *
    g12 k (bitFin x ⟨3, by omega⟩) (bitFin x' ⟨3, by omega⟩) *
    g12 k b b'
  rw [h0, h1, h2, h3, h4, h0', h1', h2', h3', h4']

attribute [irreducible] g12Pow

private lemma factor_fin2_sum (a d : ℂ) (g gh s : Fin 2 → Fin 2 → ℂ)
    (M : Fin 2 × Fin 2 → ℂ) (w : Fin 2 → ℂ) (b : Fin 2) :
    ∑ b' : Fin 2, d *
      (a * g b b' *
        ∑ i : Fin 2, ∑ t' : Fin 2,
          (∑ c : Fin 2, ∑ u : Fin 2, gh b' c * gh i u * M (c, u)) * s i t' * w t') =
    a * ∑ c : Fin 2, (∑ b' : Fin 2, g b b' * gh b' c) *
      ∑ u : Fin 2, ∑ t' : Fin 2, M (c, u) *
        (d * ∑ i : Fin 2, gh i u * s i t') * w t' := by
  simp only [Fin.sum_univ_two]
  ring

private lemma quad_conj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (v : κ → ℂ) :
    star (B *ᵥ v) ⬝ᵥ (A *ᵥ (B *ᵥ v)) = star v ⬝ᵥ ((Bᴴ * A * B) *ᵥ v) := by
  calc star (B *ᵥ v) ⬝ᵥ (A *ᵥ (B *ᵥ v))
      = (star v ᵥ* Bᴴ) ⬝ᵥ ((A * B) *ᵥ v) := by rw [Matrix.star_mulVec, Matrix.mulVec_mulVec]
    _ = star v ⬝ᵥ ((Bᴴ * (A * B)) *ᵥ v) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
    _ = star v ⬝ᵥ ((Bᴴ * A * B) *ᵥ v) := by rw [Matrix.mul_assoc]

/-- Singlet contraction of a 5-qubit state `w : Fin (2 ^ 5) → ℂ` (site 4 = `v'`) with a 2-qubit state
    `M : Fin 2 × Fin 2 → ℂ` on `(v, u)`:
    `(singContract w M)(x, b_v) = ∑_{u, t} M (b_v, u) * S₂ u t * w (x, t)`. -/
def singContract (w : Fin (2 ^ 5) → ℂ) (M : Fin 2 × Fin 2 → ℂ) (s : Fin (2 ^ 5)) : ℂ :=
  let xb := combine41.symm s
  ∑ u : Fin 2, ∑ t : Fin 2, M (xb.2, u) * singMat2 u t * w (combine41 (xb.1, t))

lemma singContract_combine41 (w : Fin (2 ^ 5) → ℂ) (M : Fin 2 × Fin 2 → ℂ) (x : Fin (2 ^ 4)) (b : Fin 2) :
    singContract w M (combine41 (x, b)) =
      ∑ u : Fin 2, ∑ t : Fin 2, M (b, u) * singMat2 u t * w (combine41 (x, t)) := by
  unfold singContract
  rw [combine41.symm_apply_apply]

lemma singContract_triplet (w : Fin (2 ^ 5) → ℂ) (M : Fin 2 × Fin 2 → ℂ)
    (hw : swapOp 5 ⟨0, by omega⟩ ⟨1, by omega⟩ *ᵥ w = w) :
    swapOp 5 ⟨0, by omega⟩ ⟨1, by omega⟩ *ᵥ singContract w M = singContract w M := by
  have hbs : ∀ (x : Fin (2 ^ 4)) (b : Fin 2),
      bitSwap 5 ⟨0, by omega⟩ ⟨1, by omega⟩ (combine41 (x, b)) =
        combine41 (bitSwap 4 ⟨0, by omega⟩ ⟨1, by omega⟩ x, b) := fun x b => by
    apply (finPowEquiv 5).injective; funext i
    simp only [finPowEquiv, Equiv.coe_fn_mk]
    rcases i with ⟨iv, hiv⟩
    interval_cases iv
    · have h1 : bitFin (bitSwap 5 ⟨0, by omega⟩ ⟨1, by omega⟩ (combine41 (x, b))) ⟨0, by omega⟩ =
          bitFin (combine41 (x, b)) ⟨1, by omega⟩ := by
        unfold bitFin; rw [bitSwap_testBit]; simp
      rw [h1, combine41_bitFin_lt4 x b ⟨1, by omega⟩, combine41_bitFin_lt4 _ b ⟨0, by omega⟩]
      unfold bitFin; rw [bitSwap_testBit]; simp
    · have h1 : bitFin (bitSwap 5 ⟨0, by omega⟩ ⟨1, by omega⟩ (combine41 (x, b))) ⟨1, by omega⟩ =
          bitFin (combine41 (x, b)) ⟨0, by omega⟩ := by
        unfold bitFin; rw [bitSwap_testBit]; simp
      rw [h1, combine41_bitFin_lt4 x b ⟨0, by omega⟩, combine41_bitFin_lt4 _ b ⟨1, by omega⟩]
      unfold bitFin; rw [bitSwap_testBit]; simp
    · have h1 : bitFin (bitSwap 5 ⟨0, by omega⟩ ⟨1, by omega⟩ (combine41 (x, b))) ⟨2, by omega⟩ =
          bitFin (combine41 (x, b)) ⟨2, by omega⟩ := by
        unfold bitFin; rw [bitSwap_testBit]; simp
      rw [h1, combine41_bitFin_lt4 x b ⟨2, by omega⟩, combine41_bitFin_lt4 _ b ⟨2, by omega⟩]
      unfold bitFin; rw [bitSwap_testBit]; simp
    · have h1 : bitFin (bitSwap 5 ⟨0, by omega⟩ ⟨1, by omega⟩ (combine41 (x, b))) ⟨3, by omega⟩ =
          bitFin (combine41 (x, b)) ⟨3, by omega⟩ := by
        unfold bitFin; rw [bitSwap_testBit]; simp
      rw [h1, combine41_bitFin_lt4 x b ⟨3, by omega⟩, combine41_bitFin_lt4 _ b ⟨3, by omega⟩]
      unfold bitFin; rw [bitSwap_testBit]; simp
    · have h1 : bitFin (bitSwap 5 ⟨0, by omega⟩ ⟨1, by omega⟩ (combine41 (x, b))) ⟨4, by omega⟩ =
          bitFin (combine41 (x, b)) ⟨4, by omega⟩ := by
        unfold bitFin; rw [bitSwap_testBit]; simp
      rw [h1, combine41_bitFin_4, combine41_bitFin_4]
  ext s
  rw [swapOp_mulVec_apply]
  obtain ⟨⟨x, b⟩, rfl⟩ := combine41.surjective s
  rw [hbs, singContract_combine41, singContract_combine41]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
  have hwt : w (combine41 (bitSwap 4 ⟨0, by omega⟩ ⟨1, by omega⟩ x, t)) = w (combine41 (x, t)) := by
    rw [← hbs, ← swapOp_mulVec_apply 5 ⟨0, by omega⟩ ⟨1, by omega⟩ w, hw]
  rw [hwt]

/-- Exact `G₁₂`-equivariance of singlet contraction:
    `singContract (g^{⊗5} w) M = det(g) • g^{⊗5} (singContract w ((g ⊗ g)ᴴ M))`. -/
lemma singContract_equivariant (k : Fin 4 × Fin 3) (w : Fin (2 ^ 5) → ℂ) (M : Fin 2 × Fin 2 → ℂ) :
    singContract (g12Pow k 5 *ᵥ w) M =
      (g12 k).det • (g12Pow k 5 *ᵥ singContract w ((g12 k ⊗ₖ g12 k)ᴴ *ᵥ M)) := by
  ext s
  obtain ⟨⟨x, b⟩, rfl⟩ := combine41.surjective s
  rw [singContract_combine41, Pi.smul_apply, smul_eq_mul]
  have hL : ∑ u : Fin 2, ∑ t : Fin 2, M (b, u) * singMat2 u t * (g12Pow k 5 *ᵥ w) (combine41 (x, t)) =
      ∑ x' : Fin (2 ^ 4), g12Pow k 4 x x' *
        ∑ u : Fin 2, ∑ t' : Fin 2, M (b, u) * (singMat2 * g12 k) u t' * w (combine41 (x', t')) := by
    have hexp : ∀ t : Fin 2, (g12Pow k 5 *ᵥ w) (combine41 (x, t)) =
        ∑ x' : Fin (2 ^ 4), ∑ t' : Fin 2, g12Pow k 4 x x' * g12 k t t' * w (combine41 (x', t')) := fun t => by
      simp only [mulVec, dotProduct]
      rw [← Equiv.sum_comp combine41, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun t' _ => ?_
      rw [g12Pow_five_combine41]
    simp_rw [hexp]
    calc ∑ u : Fin 2, ∑ t : Fin 2, M (b, u) * singMat2 u t *
            ∑ x' : Fin (2 ^ 4), ∑ t' : Fin 2, g12Pow k 4 x x' * g12 k t t' * w (combine41 (x', t'))
        = ∑ u : Fin 2, ∑ t : Fin 2, ∑ x' : Fin (2 ^ 4), ∑ t' : Fin 2,
            M (b, u) * singMat2 u t * (g12Pow k 4 x x' * g12 k t t' * w (combine41 (x', t'))) := by
          simp_rw [Finset.mul_sum]
      _ = ∑ x' : Fin (2 ^ 4), ∑ u : Fin 2, ∑ t' : Fin 2, ∑ t : Fin 2,
            g12Pow k 4 x x' * (M (b, u) * (singMat2 u t * g12 k t t') * w (combine41 (x', t'))) := by
          rw [Finset.sum_comm]
          trans (∑ t : Fin 2, ∑ x' : Fin (2 ^ 4), ∑ u : Fin 2, ∑ t' : Fin 2,
              g12Pow k 4 x x' * (M (b, u) * (singMat2 u t * g12 k t t') * w (combine41 (x', t'))))
          · refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun t' _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ x' : Fin (2 ^ 4), g12Pow k 4 x x' *
            ∑ u : Fin 2, ∑ t' : Fin 2, M (b, u) * (singMat2 * g12 k) u t' * w (combine41 (x', t')) := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t' _ => ?_
          simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [hL]
  have hR : (g12 k).det * (g12Pow k 5 *ᵥ singContract w ((g12 k ⊗ₖ g12 k)ᴴ *ᵥ M)) (combine41 (x, b)) =
      ∑ x' : Fin (2 ^ 4), g12Pow k 4 x x' *
        ∑ u : Fin 2, ∑ t' : Fin 2, M (b, u) * ((g12 k).det • ((g12 k)ᴴ)ᵀ * singMat2) u t' *
          w (combine41 (x', t')) := by
    have hexp : (g12Pow k 5 *ᵥ singContract w ((g12 k ⊗ₖ g12 k)ᴴ *ᵥ M)) (combine41 (x, b)) =
        ∑ x' : Fin (2 ^ 4), ∑ b' : Fin 2, g12Pow k 4 x x' * g12 k b b' *
          ∑ a : Fin 2, ∑ t' : Fin 2,
            (((g12 k ⊗ₖ g12 k)ᴴ *ᵥ M) (b', a)) * singMat2 a t' * w (combine41 (x', t')) := by
      change ∑ s' : Fin (2 ^ 5), g12Pow k 5 (combine41 (x, b)) s' *
          singContract w ((g12 k ⊗ₖ g12 k)ᴴ *ᵥ M) s' = _
      rw [← Equiv.sum_comp combine41, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun b' _ => ?_
      rw [g12Pow_five_combine41, singContract_combine41]
    rw [hexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    have hM : ∀ b' a : Fin 2, ((g12 k ⊗ₖ g12 k)ᴴ *ᵥ M) (b', a) =
        ∑ c : Fin 2, ∑ u : Fin 2, (g12 k)ᴴ b' c * (g12 k)ᴴ a u * M (c, u) := fun b' a => by
      simp only [mulVec, dotProduct, Matrix.conjTranspose_kronecker, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type]
    simp_rw [hM]
    have hgg : ∀ c : Fin 2, ∑ b' : Fin 2, g12 k b b' * (g12 k)ᴴ b' c = if b = c then 1 else 0 := fun c => by
      have hu := congr_fun (congr_fun (g12_unitary k).1 b) c
      simpa [Matrix.mul_apply, Matrix.one_apply] using hu
    rw [Finset.mul_sum]
    have hfactor : ∑ b' : Fin 2, (g12 k).det *
        (g12Pow k 4 x x' * g12 k b b' *
          ∑ a : Fin 2, ∑ t' : Fin 2,
            (∑ c : Fin 2, ∑ u : Fin 2, (g12 k)ᴴ b' c * (g12 k)ᴴ a u * M (c, u)) *
              singMat2 a t' * w (combine41 (x', t'))) =
      g12Pow k 4 x x' * ∑ c : Fin 2, (∑ b' : Fin 2, g12 k b b' * (g12 k)ᴴ b' c) *
        ∑ u : Fin 2, ∑ t' : Fin 2, M (c, u) *
          ((g12 k).det * ∑ a : Fin 2, ((g12 k)ᴴ)ᵀ u a * singMat2 a t') * w (combine41 (x', t')) := by
      simpa only [Matrix.transpose_apply] using
        factor_fin2_sum (g12Pow k 4 x x') (g12 k).det (g12 k) (g12 k)ᴴ singMat2 M
          (fun t' => w (combine41 (x', t'))) b
    rw [hfactor]
    apply congrArg (g12Pow k 4 x x' * ·)
    simp_rw [hgg]
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte, one_mul, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
        Finset.mul_sum, mul_assoc]
    · intro c _ hcb; simp [Ne.symm hcb]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hR, ← singMat2_g12_intertwine]

/-- Exact 1-qubit depolarization of singlet-contraction inner products over `G₁₂`. -/
theorem singContract_inner_avg (v₁ : Fin (2 ^ 5) → ℂ) (hv₁ : normSq v₁ = 1) (M₁ M₂ : Fin 2 → ℂ) :
    ∑ k : Fin 4 × Fin 3, ∑ x : Fin (2 ^ 4),
      star (∑ u : Fin 2, ∑ t : Fin 2, M₁ u * singMat2 u t * (g12Pow k 5 *ᵥ v₁) (combine41 (x, t))) *
           (∑ u : Fin 2, ∑ t : Fin 2, M₂ u * singMat2 u t * (g12Pow k 5 *ᵥ v₁) (combine41 (x, t))) =
      (6 : ℂ) * (star (M₁ 0) * M₂ 0 + star (M₁ 1) * M₂ 1) := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun t' t => ∑ x : Fin (2 ^ 4), star (v₁ (combine41 (x, t))) * v₁ (combine41 (x, t'))
  have hρ_tr : ρ.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, ρ, Matrix.of_apply]
    have hsum : ∑ t : Fin 2, ∑ x : Fin (2 ^ 4), star (v₁ (combine41 (x, t))) * v₁ (combine41 (x, t)) =
        star v₁ ⬝ᵥ v₁ := by
      rw [Finset.sum_comm]
      simp only [dotProduct, Pi.star_apply]
      rw [← Equiv.sum_comp combine41, Fintype.sum_prod_type]
    rw [hsum]
    have hre := normSq_eq_dotProduct_re v₁
    have him : (star v₁ ⬝ᵥ v₁).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_im]
    apply Complex.ext
    · rw [hre, hv₁]; simp
    · rw [him]; simp
  have hrot : ∀ (k : Fin 4 × Fin 3) (t₁ t₂ : Fin 2),
      ∑ x : Fin (2 ^ 4), star ((g12Pow k 5 *ᵥ v₁) (combine41 (x, t₁))) *
          (g12Pow k 5 *ᵥ v₁) (combine41 (x, t₂)) =
        (g12 k * ρ * (g12 k)ᴴ) t₂ t₁ := by
    intro k t₁ t₂
    have hexp : ∀ (x : Fin (2 ^ 4)) (t : Fin 2), (g12Pow k 5 *ᵥ v₁) (combine41 (x, t)) =
        ∑ x' : Fin (2 ^ 4), ∑ a : Fin 2, g12Pow k 4 x x' * g12 k t a * v₁ (combine41 (x', a)) := fun x t => by
      simp only [mulVec, dotProduct]
      rw [← Equiv.sum_comp combine41, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun a _ => ?_
      rw [g12Pow_five_combine41]
    simp_rw [hexp]
    have hU4 : ∀ x₁ x₂ : Fin (2 ^ 4), ∑ x : Fin (2 ^ 4), star (g12Pow k 4 x x₁) * g12Pow k 4 x x₂ =
        if x₁ = x₂ then 1 else 0 := fun x₁ x₂ => by
      have hu := congr_fun (congr_fun (g12Pow_unitary k 4).2 x₁) x₂
      simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using hu
    -- Pull the `Fin 2` sums (`a₁, a₂`) out via `Finset.sum_comm` (no 5-tuple Equiv needed!).
    calc ∑ x : Fin (2 ^ 4),
            star (∑ x₁ : Fin (2 ^ 4), ∑ a₁ : Fin 2, g12Pow k 4 x x₁ * g12 k t₁ a₁ * v₁ (combine41 (x₁, a₁))) *
            (∑ x₂ : Fin (2 ^ 4), ∑ a₂ : Fin 2, g12Pow k 4 x x₂ * g12 k t₂ a₂ * v₁ (combine41 (x₂, a₂)))
        = ∑ x : Fin (2 ^ 4), ∑ x₁ : Fin (2 ^ 4), ∑ x₂ : Fin (2 ^ 4), ∑ a₂ : Fin 2, ∑ a₁ : Fin 2,
            g12 k t₂ a₂ * (g12 k)ᴴ a₁ t₁ *
              ((star (g12Pow k 4 x x₁) * g12Pow k 4 x x₂) *
               (star (v₁ (combine41 (x₁, a₁))) * v₁ (combine41 (x₂, a₂)))) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp_rw [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
          simp only [conjTranspose_apply]; ring
      _ = ∑ a₂ : Fin 2, ∑ a₁ : Fin 2, g12 k t₂ a₂ * (g12 k)ᴴ a₁ t₁ *
            ∑ x₁ : Fin (2 ^ 4), ∑ x₂ : Fin (2 ^ 4),
              (∑ x : Fin (2 ^ 4), star (g12Pow k 4 x x₁) * g12Pow k 4 x x₂) *
              (star (v₁ (combine41 (x₁, a₁))) * v₁ (combine41 (x₂, a₂))) := by
          -- Swap `x` past `x₁, x₂` and pull `a₂, a₁` outside `x₁, x₂, x`.
          have hpull : ∀ (f : Fin (2 ^ 4) → Fin (2 ^ 4) → Fin (2 ^ 4) → Fin 2 → Fin 2 → ℂ),
              ∑ x, ∑ x₁, ∑ x₂, ∑ a₂, ∑ a₁, f x x₁ x₂ a₂ a₁ =
              ∑ a₂, ∑ a₁, ∑ x₁, ∑ x₂, ∑ x, f x x₁ x₂ a₂ a₁ := fun f => by
            trans (∑ x₁, ∑ x, ∑ x₂, ∑ a₂, ∑ a₁, f x x₁ x₂ a₂ a₁)
            · exact Finset.sum_comm
            trans (∑ x₁, ∑ x₂, ∑ x, ∑ a₂, ∑ a₁, f x x₁ x₂ a₂ a₁)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            trans (∑ x₁, ∑ x₂, ∑ a₂, ∑ x, ∑ a₁, f x x₁ x₂ a₂ a₁)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            trans (∑ x₁, ∑ x₂, ∑ a₂, ∑ a₁, ∑ x, f x x₁ x₂ a₂ a₁)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            trans (∑ x₁, ∑ a₂, ∑ x₂, ∑ a₁, ∑ x, f x x₁ x₂ a₂ a₁)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            trans (∑ a₂, ∑ x₁, ∑ x₂, ∑ a₁, ∑ x, f x x₁ x₂ a₂ a₁)
            · exact Finset.sum_comm
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            trans (∑ x₁, ∑ a₁, ∑ x₂, ∑ x, f x x₁ x₂ a₂ a₁)
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            exact Finset.sum_comm
          rw [hpull]
          refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ a₂ : Fin 2, ∑ a₁ : Fin 2, g12 k t₂ a₂ * (g12 k)ᴴ a₁ t₁ * ρ a₂ a₁ := by
          refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
          dsimp only [ρ, Matrix.of_apply]
          apply congrArg ((g12 k t₂ a₂ * (g12 k)ᴴ a₁ t₁) * ·)
          simp_rw [hU4]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_eq_single x₁]
          · simp
          · intro x₂ _ hx; simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = (g12 k * ρ * (g12 k)ᴴ) t₂ t₁ := by
          simp only [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
  have hstep : ∀ k : Fin 4 × Fin 3,
      ∑ x : Fin (2 ^ 4),
        star (∑ u : Fin 2, ∑ t : Fin 2, M₁ u * singMat2 u t * (g12Pow k 5 *ᵥ v₁) (combine41 (x, t))) *
             (∑ u : Fin 2, ∑ t : Fin 2, M₂ u * singMat2 u t * (g12Pow k 5 *ᵥ v₁) (combine41 (x, t))) =
      ∑ u₁ : Fin 2, ∑ t₁ : Fin 2, ∑ u₂ : Fin 2, ∑ t₂ : Fin 2,
        star (M₁ u₁ * singMat2 u₁ t₁) * (M₂ u₂ * singMat2 u₂ t₂) * (g12 k * ρ * (g12 k)ᴴ) t₂ t₁ := by
    intro k
    have hswap : ∀ (f : Fin (2 ^ 4) → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ),
        ∑ x, ∑ u₁, ∑ t₁, ∑ u₂, ∑ t₂, f x u₁ t₁ u₂ t₂ =
        ∑ u₁, ∑ t₁, ∑ u₂, ∑ t₂, ∑ x, f x u₁ t₁ u₂ t₂ := fun f => by
      trans (∑ u₁, ∑ x, ∑ t₁, ∑ u₂, ∑ t₂, f x u₁ t₁ u₂ t₂); · exact Finset.sum_comm
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      trans (∑ t₁, ∑ x, ∑ u₂, ∑ t₂, f x u₁ t₁ u₂ t₂); · exact Finset.sum_comm
      refine Finset.sum_congr rfl fun t₁ _ => ?_
      trans (∑ u₂, ∑ x, ∑ t₂, f x u₁ t₁ u₂ t₂); · exact Finset.sum_comm
      exact Finset.sum_congr rfl fun u₂ _ => Finset.sum_comm
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [hswap]
    refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun t₁ _ =>
      Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun t₂ _ => ?_
    rw [← hrot k t₁ t₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by rw [star_mul]; ring
  simp_rw [hstep]
  have hsum_k : ∀ (f : Fin 4 × Fin 3 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ),
      ∑ k, ∑ u₁, ∑ t₁, ∑ u₂, ∑ t₂, f k u₁ t₁ u₂ t₂ =
      ∑ u₁, ∑ t₁, ∑ u₂, ∑ t₂, ∑ k, f k u₁ t₁ u₂ t₂ := fun f => by
    trans (∑ u₁, ∑ k, ∑ t₁, ∑ u₂, ∑ t₂, f k u₁ t₁ u₂ t₂); · exact Finset.sum_comm
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    trans (∑ t₁, ∑ k, ∑ u₂, ∑ t₂, f k u₁ t₁ u₂ t₂); · exact Finset.sum_comm
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    trans (∑ u₂, ∑ k, ∑ t₂, f k u₁ t₁ u₂ t₂); · exact Finset.sum_comm
    exact Finset.sum_congr rfl fun u₂ _ => Finset.sum_comm
  rw [hsum_k]
  have havg : ∀ t₂ t₁ : Fin 2,
      ∑ k : Fin 4 × Fin 3, (g12 k * ρ * (g12 k)ᴴ) t₂ t₁ = if t₂ = t₁ then 6 else 0 := fun t₂ t₁ => by
    have h := congr_fun (congr_fun (g12_avg_oneQubit ρ) t₂) t₁
    simp only [Matrix.sum_apply, hρ_tr, mul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
    simpa [mul_ite] using h
  have hcol : ∀ u₁ t₁ u₂ t₂ : Fin 2,
      ∑ k : Fin 4 × Fin 3, star (M₁ u₁ * singMat2 u₁ t₁) * (M₂ u₂ * singMat2 u₂ t₂) *
        (g12 k * ρ * (g12 k)ᴴ) t₂ t₁ =
      star (M₁ u₁ * singMat2 u₁ t₁) * (M₂ u₂ * singMat2 u₂ t₂) *
        (if t₂ = t₁ then 6 else 0) := fun u₁ t₁ u₂ t₂ => by
    rw [← Finset.mul_sum, havg]
  simp_rw [hcol]
  simp [Fin.sum_univ_two, singMat2]
  ring

/-- 2-qubit Heisenberg operator `s_1 · s_2 = (2 Swap - I) / 4` on `Fin 2 × Fin 2`. -/
def spinDot2x2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((4 : ℂ)⁻¹) • ((2 : ℂ) • swap2x2 - 1)

/-- Matrix representation `Φ(v₁)` of `M ↦ singContract v₁ M`. -/
private def singContractMat (v₁ : Fin (2 ^ 5) → ℂ) : Matrix (Fin (2 ^ 5)) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun s p =>
    let xb := combine41.symm s
    if xb.2 = p.1 then ∑ t : Fin 2, singMat2 p.2 t * v₁ (combine41 (xb.1, t)) else 0

private lemma singContractMat_mulVec (v₁ : Fin (2 ^ 5) → ℂ) (N : Fin 2 × Fin 2 → ℂ) :
    singContractMat v₁ *ᵥ N = singContract v₁ N := by
  ext s
  obtain ⟨⟨x, b⟩, rfl⟩ := combine41.surjective s
  rw [singContract_combine41]
  simp only [mulVec, dotProduct, singContractMat, Matrix.of_apply, combine41.symm_apply_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => by ring
  · intro b' _ hb'; simp [Ne.symm hb']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma H1Op_isHermitian : H1Op.IsHermitian := by
  unfold H1Op
  exact ((((spinDot_isHermitian _ _ _).add (spinDot_isHermitian _ _ _)).add
    (spinDot_isHermitian _ _ _)).add (spinDot_isHermitian _ _ _)).add
    (spinDot_isHermitian _ _ _)

private lemma singContract_K0_trace_le (v₁ : Fin (2 ^ 5) → ℂ) (hv₁ : normSq v₁ = 1) :
    ((singContractMat v₁)ᴴ * H1Op * singContractMat v₁).trace.re ≤ 2 * (rayleigh H1Op v₁ + 3 / 4) := by
  let Φ := singContractMat v₁
  let K0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Φᴴ * H1Op * Φ
  let H1Cell : Matrix (Fin (2 ^ 5)) (Fin (2 ^ 5)) ℂ :=
    spinDot 5 ⟨0, by omega⟩ ⟨2, by omega⟩ + spinDot 5 ⟨1, by omega⟩ ⟨2, by omega⟩ +
    spinDot 5 ⟨0, by omega⟩ ⟨3, by omega⟩ + spinDot 5 ⟨1, by omega⟩ ⟨3, by omega⟩
  have hH1_split : H1Op = H1Cell + spinDot 5 ⟨4, by omega⟩ ⟨2, by omega⟩ := by
    unfold H1Op; rfl
  have hK0_tr : K0.trace.re =
      ∑ p : Fin 2 × Fin 2, rayleigh H1Op (Φ *ᵥ Pi.single p (1 : ℂ)) := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold rayleigh
    apply congrArg Complex.re
    have h1 : K0 p p = star (Pi.single p (1 : ℂ)) ⬝ᵥ (K0 *ᵥ Pi.single p (1 : ℂ)) := by
      simp [dotProduct, mulVec, Pi.single_apply]
    rw [Matrix.diag_apply, h1]
    exact (quad_conj H1Op Φ (Pi.single p (1 : ℂ))).symm
  have hcol_vec : ∀ (b u : Fin 2) (x : Fin (2 ^ 4)) (b' : Fin 2),
      (Φ *ᵥ Pi.single (b, u) (1 : ℂ)) (combine41 (x, b')) =
        if b' = b then (if u = 0 then 1 else -1) * v₁ (combine41 (x, 1 - u)) else 0 := by
    intro b u x b'
    rw [singContractMat_mulVec, singContract_combine41]
    by_cases hbb : b' = b
    · subst hbb; rw [ite_eq_left rfl]
      fin_cases u <;> simp [singMat2, Fin.sum_univ_two, Pi.single_apply]
    · rw [ite_eq_right hbb]
      refine Finset.sum_eq_zero fun u' _ => Finset.sum_eq_zero fun t _ => ?_
      have hne : (b', u') ≠ (b, u) := fun h => hbb (congrArg Prod.fst h)
      simp [hne]
  have hsd42_zero : ∑ p : Fin 2 × Fin 2,
      rayleigh (spinDot 5 ⟨4, by omega⟩ ⟨2, by omega⟩) (Φ *ᵥ Pi.single p (1 : ℂ)) = 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun u _ => ?_
    simp_rw [rayleigh_spinDot_eq_swap 5 (u := ⟨4, by omega⟩) (v := ⟨2, by omega⟩) (by decide)]
    let φu : Fin (2 ^ 4) → ℂ := fun x => v₁ (combine41 (x, 1 - u))
    have hns_b : ∀ b : Fin 2, normSq (Φ *ᵥ Pi.single (b, u) (1 : ℂ)) = normSq φu := fun b => by
      unfold normSq
      rw [← Equiv.sum_comp combine41, Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [hcol_vec b u x b, ite_eq_left rfl, map_mul]
        have hsign : Complex.normSq (if u = 0 then (1 : ℂ) else -1) = 1 := by
          fin_cases u <;> simp
        rw [hsign, one_mul]
      · intro b' _ hb'
        exact Finset.sum_eq_zero fun x _ => by rw [hcol_vec b u x b', ite_eq_right hb', map_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsw_sum : ∑ b : Fin 2,
        (star (Φ *ᵥ Pi.single (b, u) (1 : ℂ)) ⬝ᵥ
          (swapOp 5 ⟨4, by omega⟩ ⟨2, by omega⟩ *ᵥ (Φ *ᵥ Pi.single (b, u) (1 : ℂ)))).re =
        normSq φu := by
      have hdot : ∀ b : Fin 2,
          star (Φ *ᵥ Pi.single (b, u) (1 : ℂ)) ⬝ᵥ
            (swapOp 5 ⟨4, by omega⟩ ⟨2, by omega⟩ *ᵥ (Φ *ᵥ Pi.single (b, u) (1 : ℂ))) =
          ∑ x : Fin (2 ^ 4), if bitFin x ⟨2, by omega⟩ = b then ((Complex.normSq (φu x) : ℝ) : ℂ) else 0 := fun b => by
        simp only [dotProduct, Pi.star_apply, swapOp_mulVec_apply]
        rw [← Equiv.sum_comp combine41, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single b]
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [hcol_vec b u x b, ite_eq_left rfl]
          have hbit4_sw : bitFin (bitSwap 5 ⟨4, by omega⟩ ⟨2, by omega⟩ (combine41 (x, b))) ⟨4, by omega⟩ =
              bitFin x ⟨2, by omega⟩ := by
            unfold bitFin; rw [bitSwap_testBit, ite_eq_left rfl]
            have h := combine41_bitFin_lt4 x b ⟨2, by omega⟩
            simpa [bitFin] using h
          by_cases hxb : bitFin x ⟨2, by omega⟩ = b
          · rw [ite_eq_left hxb]
            have hfix : bitSwap 5 ⟨4, by omega⟩ ⟨2, by omega⟩ (combine41 (x, b)) = combine41 (x, b) := by
              have heq : (combine41 (x, b)).val.testBit 2 = (combine41 (x, b)).val.testBit 4 := by
                have h4 := combine41_bitFin_4 x b
                have h2' := combine41_bitFin_lt4 x b ⟨2, by omega⟩
                have hbit : bitFin (combine41 (x, b)) ⟨2, by omega⟩ = bitFin (combine41 (x, b)) ⟨4, by omega⟩ := by
                  rw [h2', h4, hxb]
                unfold bitFin at hbit
                cases hA : (combine41 (x, b)).val.testBit 2 <;>
                  cases hB : (combine41 (x, b)).val.testBit 4 <;> simp_all
              apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
              rw [bitSwap_testBit]
              split_ifs with h1 h2
              · rw [h1, heq]
              · rw [h2, heq]
              · rfl
            rw [hfix, hcol_vec b u x b, ite_eq_left rfl, star_mul']
            have hs : star (if u = 0 then (1 : ℂ) else -1) * (if u = 0 then (1 : ℂ) else -1) = 1 := by
              fin_cases u <;> simp
            have hsq : star (φu x) * φu x = ((Complex.normSq (φu x) : ℝ) : ℂ) := by
              rw [mul_comm, RCLike.star_def, Complex.mul_conj]
            linear_combination (star (φu x) * φu x) * hs + hsq
          · rw [ite_eq_right hxb]
            obtain ⟨⟨x', b'⟩, hsw_eq⟩ := combine41.surjective (bitSwap 5 ⟨4, by omega⟩ ⟨2, by omega⟩ (combine41 (x, b)))
            rw [← hsw_eq, hcol_vec b u x' b']
            have hb'_eq : b' = bitFin x ⟨2, by omega⟩ := by
              rw [← combine41_bitFin_4 x' b', hsw_eq, hbit4_sw]
            rw [hb'_eq, ite_eq_right hxb, mul_zero]
        · intro b' _ hb'
          exact Finset.sum_eq_zero fun x _ => by rw [hcol_vec b u x b', ite_eq_right hb', star_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hdot, Complex.re_sum]
      rw [Finset.sum_comm]
      unfold normSq
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (bitFin x ⟨2, by omega⟩)]
      · simp
      · intro b _ hb; rw [ite_eq_right (Ne.symm hb)]; rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hsw_sum]
    simp_rw [hns_b, Fin.sum_univ_two]; ring
  have hcell_eq : ∑ p : Fin 2 × Fin 2, rayleigh H1Cell (Φ *ᵥ Pi.single p (1 : ℂ)) =
      2 * rayleigh H1Cell v₁ := by
    have hbond : ∀ (i j : Fin 4) (hij : i ≠ j),
        ∑ p : Fin 2 × Fin 2,
          rayleigh (spinDot 5 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) (Φ *ᵥ Pi.single p (1 : ℂ)) =
          2 * rayleigh (spinDot 5 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) v₁ := by
      intro i j hij
      have hij5 : (⟨i.val, by omega⟩ : Fin 5) ≠ ⟨j.val, by omega⟩ := fun h =>
        hij (Fin.ext (by simpa using congrArg Fin.val h))
      have hbs : ∀ (x : Fin (2 ^ 4)) (b : Fin 2),
          bitSwap 5 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (combine41 (x, b)) =
            combine41 (bitSwap 4 i j x, b) := fun x b => by
        apply (finPowEquiv 5).injective; funext t
        simp only [finPowEquiv, Equiv.coe_fn_mk]
        have htb_lt4 : ∀ k : Fin 4, (combine41 (x, b)).val.testBit k.val = x.val.testBit k.val := fun k => by
          have h := combine41_bitFin_lt4 x b k
          unfold bitFin at h
          cases h1 : (combine41 (x, b)).val.testBit k.val <;> cases h2 : x.val.testBit k.val <;> simp_all
        by_cases ht : t.val < 4
        · have ht_eq : t = ⟨(⟨t.val, ht⟩ : Fin 4).val, by omega⟩ := rfl
          rw [ht_eq, combine41_bitFin_lt4]
          unfold bitFin
          apply congrArg (fun bb : Bool => if bb then (1 : Fin 2) else 0)
          rw [bitSwap_testBit, bitSwap_testBit]
          split_ifs
          · exact htb_lt4 j
          · exact htb_lt4 i
          · exact htb_lt4 ⟨t.val, ht⟩
        · have ht4 : t = ⟨4, by decide⟩ := Fin.ext (by dsimp; have := t.isLt; omega)
          rw [ht4, combine41_bitFin_4]
          have h1 : (4 : ℕ) ≠ i.val := by omega
          have h2 : (4 : ℕ) ≠ j.val := by omega
          unfold bitFin; rw [bitSwap_testBit, ite_eq_right h1, ite_eq_right h2]
          exact combine41_bitFin_4 x b
      have hbu : ∀ (b u : Fin 2),
          rayleigh (spinDot 5 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) (Φ *ᵥ Pi.single (b, u) (1 : ℂ)) =
            rayleigh (spinDot 4 i j) (fun x : Fin (2 ^ 4) => v₁ (combine41 (x, 1 - u))) := fun b u => by
        rw [rayleigh_spinDot_eq_swap 5 hij5, rayleigh_spinDot_eq_swap 4 hij]
        have hsign : star (if u = 0 then (1 : ℂ) else -1) * (if u = 0 then (1 : ℂ) else -1) = 1 := by
          fin_cases u <;> simp
        have hsign_ns : Complex.normSq (if u = 0 then (1 : ℂ) else -1) = 1 := by
          fin_cases u <;> simp
        have hns : normSq (Φ *ᵥ Pi.single (b, u) (1 : ℂ)) =
            normSq (fun x : Fin (2 ^ 4) => v₁ (combine41 (x, 1 - u))) := by
          unfold normSq
          rw [← Equiv.sum_comp combine41, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
          · refine Finset.sum_congr rfl fun x _ => by
              rw [hcol_vec b u x b, ite_eq_left rfl, map_mul, hsign_ns, one_mul]
          · intro b' _ hb'
            exact Finset.sum_eq_zero fun x _ => by rw [hcol_vec b u x b', ite_eq_right hb', map_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hsw : star (Φ *ᵥ Pi.single (b, u) (1 : ℂ)) ⬝ᵥ
            (swapOp 5 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ *ᵥ (Φ *ᵥ Pi.single (b, u) (1 : ℂ))) =
            star (fun x : Fin (2 ^ 4) => v₁ (combine41 (x, 1 - u))) ⬝ᵥ
              (swapOp 4 i j *ᵥ (fun x : Fin (2 ^ 4) => v₁ (combine41 (x, 1 - u)))) := by
          simp only [dotProduct, Pi.star_apply, swapOp_mulVec_apply]
          rw [← Equiv.sum_comp combine41, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [hbs, hcol_vec b u x b, hcol_vec b u (bitSwap 4 i j x) b, ite_eq_left rfl, ite_eq_left rfl, star_mul']
            linear_combination (star (v₁ (combine41 (x, 1 - u))) * v₁ (combine41 (bitSwap 4 i j x, 1 - u))) * hsign
          · intro b' _ hb'
            exact Finset.sum_eq_zero fun x _ => by rw [hcol_vec b u x b', ite_eq_right hb', star_zero, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hns, hsw]
      rw [Fintype.sum_prod_type]
      simp_rw [hbu, Fin.sum_univ_two]
      have hv1_split : rayleigh (spinDot 5 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) v₁ =
          rayleigh (spinDot 4 i j) (fun x : Fin (2 ^ 4) => v₁ (combine41 (x, 0))) +
          rayleigh (spinDot 4 i j) (fun x : Fin (2 ^ 4) => v₁ (combine41 (x, 1))) := by
        rw [rayleigh_spinDot_eq_swap 5 hij5, rayleigh_spinDot_eq_swap 4 hij, rayleigh_spinDot_eq_swap 4 hij]
        have hns : normSq v₁ = normSq (fun x : Fin (2 ^ 4) => v₁ (combine41 (x, 0))) +
            normSq (fun x : Fin (2 ^ 4) => v₁ (combine41 (x, 1))) := by
          unfold normSq
          rw [← Equiv.sum_comp combine41, Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_two]
        have hsw : (star v₁ ⬝ᵥ (swapOp 5 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ *ᵥ v₁)) =
            (star (fun x : Fin (2 ^ 4) => v₁ (combine41 (x, 0))) ⬝ᵥ
              (swapOp 4 i j *ᵥ (fun x : Fin (2 ^ 4) => v₁ (combine41 (x, 0))))) +
            (star (fun x : Fin (2 ^ 4) => v₁ (combine41 (x, 1))) ⬝ᵥ
              (swapOp 4 i j *ᵥ (fun x : Fin (2 ^ 4) => v₁ (combine41 (x, 1))))) := by
          simp only [dotProduct, Pi.star_apply, swapOp_mulVec_apply]
          rw [← Equiv.sum_comp combine41, Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_two]
          simp_rw [hbs]
        rw [hns, hsw, Complex.add_re]; ring
      rw [hv1_split]
      have h10 : (1 : Fin 2) - 0 = 1 := by decide
      have h11 : (1 : Fin 2) - 1 = 0 := by decide
      rw [h10, h11]; ring
    have hsplit : ∀ u : Fin (2 ^ 5) → ℂ, rayleigh H1Cell u =
        rayleigh (spinDot 5 ⟨0, by omega⟩ ⟨2, by omega⟩) u +
        rayleigh (spinDot 5 ⟨1, by omega⟩ ⟨2, by omega⟩) u +
        rayleigh (spinDot 5 ⟨0, by omega⟩ ⟨3, by omega⟩) u +
        rayleigh (spinDot 5 ⟨1, by omega⟩ ⟨3, by omega⟩) u := fun u => by
      dsimp only [H1Cell]; unfold rayleigh; simp only [add_mulVec, dotProduct_add, Complex.add_re]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hbond ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide), hbond ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide),
      hbond ⟨0, by omega⟩ ⟨3, by omega⟩ (by decide), hbond ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide)]
    ring
  have hsplit_all : ∀ u : Fin (2 ^ 5) → ℂ, rayleigh H1Op u =
      rayleigh H1Cell u + rayleigh (spinDot 5 ⟨4, by omega⟩ ⟨2, by omega⟩) u := fun u => by
    rw [hH1_split]; unfold rayleigh; simp only [add_mulVec, dotProduct_add, Complex.add_re]
  change K0.trace.re ≤ _
  rw [hK0_tr]
  simp_rw [hsplit_all, Finset.sum_add_distrib]
  rw [hcell_eq, hsd42_zero, add_zero]
  have hlb := (rayleigh_spinDot_bounds 5 (i := ⟨4, by omega⟩) (j := ⟨2, by omega⟩) (by decide) hv₁).1
  have h1 := hsplit_all v₁
  linarith only [hlb, h1]

/-- Exact `G₁₂`-averaged energy comparison for the singlet-projected left bond:
    `∑_{g ∈ G₁₂} ⟨Φ(g^{⊗5} v₁) M, H₁ Φ(g^{⊗5} v₁) M⟩ - 6 ⟨M, (s_v · s_u) M⟩ ≤ 6 (a + 3/4) ‖M‖²`. -/
theorem singContract_H1_avg (v₁ : Fin (2 ^ 5) → ℂ) (hv₁ : normSq v₁ = 1) (M : Fin 2 × Fin 2 → ℂ) :
    ∑ k : Fin 4 × Fin 3, rayleigh H1Op (singContract (g12Pow k 5 *ᵥ v₁) M) -
      6 * rayleighG spinDot2x2 M ≤
    6 * (rayleigh H1Op v₁ + 3 / 4) * normSqG M := by
  let Φ : Matrix (Fin (2 ^ 5)) (Fin 2 × Fin 2) ℂ := singContractMat v₁
  let K0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Φᴴ * H1Op * Φ
  have hterm : ∀ k : Fin 4 × Fin 3,
      rayleigh H1Op (singContract (g12Pow k 5 *ᵥ v₁) M) =
        rayleighG ((g12 k ⊗ₖ g12 k) * K0 * (g12 k ⊗ₖ g12 k)ᴴ) M := fun k => by
    rw [singContract_equivariant k v₁ M]
    unfold rayleigh rayleighG
    set w := singContract v₁ ((g12 k ⊗ₖ g12 k)ᴴ *ᵥ M)
    have hdet : star (g12 k).det * (g12 k).det = 1 := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, g12_det_normSq]; simp
    have hU : (g12Pow k 5)ᴴ * H1Op * g12Pow k 5 = H1Op := by
      rw [Matrix.mul_assoc, ← g12Pow_comm_H1Op k, ← Matrix.mul_assoc, (g12Pow_unitary k 5).2,
        Matrix.one_mul]
    have h1 : star ((g12 k).det • (g12Pow k 5 *ᵥ w)) ⬝ᵥ
        (H1Op *ᵥ ((g12 k).det • (g12Pow k 5 *ᵥ w))) =
        star w ⬝ᵥ (H1Op *ᵥ w) := by
      rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, hdet, one_mul, quad_conj, hU]
    rw [h1]
    apply congrArg Complex.re
    dsimp only [w, K0]
    rw [← singContractMat_mulVec]
    set U := (g12 k ⊗ₖ g12 k)ᴴ
    have hUadj : Uᴴ = g12 k ⊗ₖ g12 k := by simp [U]
    calc star (Φ *ᵥ (U *ᵥ M)) ⬝ᵥ (H1Op *ᵥ (Φ *ᵥ (U *ᵥ M)))
        = star (U *ᵥ M) ⬝ᵥ ((Φᴴ * H1Op * Φ) *ᵥ (U *ᵥ M)) := quad_conj H1Op Φ (U *ᵥ M)
      _ = star M ⬝ᵥ ((Uᴴ * (Φᴴ * H1Op * Φ) * U) *ᵥ M) := quad_conj (Φᴴ * H1Op * Φ) U M
      _ = star M ⬝ᵥ (((g12 k ⊗ₖ g12 k) * (Φᴴ * H1Op * Φ) * (g12 k ⊗ₖ g12 k)ᴴ) *ᵥ M) := by
          rw [hUadj]
  simp_rw [hterm]
  -- Step 2: Sum over `k ∈ G₁₂` and apply `g12_avg_twoQubit K0`!
  have hsum_avg : ∑ k : Fin 4 × Fin 3,
      rayleighG ((g12 k ⊗ₖ g12 k) * K0 * (g12 k ⊗ₖ g12 k)ᴴ) M =
      rayleighG (((12 : ℂ) * (pSing2x2 * K0).trace) • pSing2x2 +
        ((4 : ℂ) * (pTrip2x2 * K0).trace) • pTrip2x2) M := by
    rw [← g12_avg_twoQubit K0]
    unfold rayleighG
    rw [← Complex.re_sum]
    apply congrArg Complex.re
    simp only [Matrix.sum_mulVec, dotProduct_sum]
  rw [hsum_avg]
  have hH1_herm : H1Op.IsHermitian := H1Op_isHermitian
  have hK0_herm : K0.IsHermitian := by
    dsimp only [K0]
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hH1_herm.eq, Matrix.mul_assoc]
  have hpSing_herm : pSing2x2.IsHermitian := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    fin_cases r1 <;> fin_cases r2 <;> fin_cases c1 <;> fin_cases c2 <;>
      simp [pSing2x2, swap2x2]
  have hpTrip_herm : pTrip2x2.IsHermitian := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    fin_cases r1 <;> fin_cases r2 <;> fin_cases c1 <;> fin_cases c2 <;>
      norm_num [pTrip2x2, swap2x2]
  have hpSing_sq : pSing2x2 * pSing2x2 = pSing2x2 := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    fin_cases r1 <;> fin_cases r2 <;> fin_cases c1 <;> fin_cases c2 <;>
      norm_num [pSing2x2, swap2x2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hpTrip_sq : pTrip2x2 * pTrip2x2 = pTrip2x2 := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    fin_cases r1 <;> fin_cases r2 <;> fin_cases c1 <;> fin_cases c2 <;>
      norm_num [pTrip2x2, swap2x2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hpSum : pSing2x2 + pTrip2x2 = 1 := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    fin_cases r1 <;> fin_cases r2 <;> fin_cases c1 <;> fin_cases c2 <;>
      norm_num [pSing2x2, pTrip2x2, swap2x2]
  have hsd2 : spinDot2x2 = (-(3 : ℂ) / 4) • pSing2x2 + ((1 : ℂ) / 4) • pTrip2x2 := by
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    fin_cases r1 <;> fin_cases r2 <;> fin_cases c1 <;> fin_cases c2 <;>
      norm_num [spinDot2x2, pSing2x2, pTrip2x2, swap2x2]
  let ψSing : Fin 2 × Fin 2 → ℂ := fun p => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * singMat2 p.1 p.2
  have hpSing_outer : pSing2x2 = Matrix.of fun p q => ψSing p * star (ψSing q) := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by norm_num)]; norm_num
    ext ⟨r1, r2⟩ ⟨c1, c2⟩
    fin_cases r1 <;> fin_cases r2 <;> fin_cases c1 <;> fin_cases c2 <;>
      simp [pSing2x2, swap2x2, ψSing, singMat2, h2]
  have hΦ_ψSing : Φ *ᵥ ψSing = (-((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • v₁ := by
    rw [singContractMat_mulVec]
    ext s
    obtain ⟨⟨x, b⟩, rfl⟩ := combine41.surjective s
    rw [singContract_combine41, Pi.smul_apply, smul_eq_mul]
    fin_cases b <;> simp [ψSing, singMat2, Fin.sum_univ_two]
  have htr_sing : (pSing2x2 * K0).trace = ((2 : ℂ)⁻¹) * (star v₁ ⬝ᵥ (H1Op *ᵥ v₁)) := by
    have h1 : (pSing2x2 * K0).trace = star ψSing ⬝ᵥ (K0 *ᵥ ψSing) := by
      rw [hpSing_outer]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, dotProduct, mulVec,
        Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
    rw [h1]
    have h2 : star ψSing ⬝ᵥ (K0 *ᵥ ψSing) = star (Φ *ᵥ ψSing) ⬝ᵥ (H1Op *ᵥ (Φ *ᵥ ψSing)) :=
      (quad_conj H1Op Φ ψSing).symm
    rw [h2, hΦ_ψSing, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc]
    apply congrArg (· * (star v₁ ⬝ᵥ (H1Op *ᵥ v₁)))
    rw [star_neg, RCLike.star_def, map_inv₀, Complex.conj_ofReal, neg_mul_neg,
      ← mul_inv, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by norm_num)]; norm_num
  have htr_sing_im : (pSing2x2 * K0).trace.im = 0 := by
    rw [htr_sing]
    have hconj : star (star v₁ ⬝ᵥ (H1Op *ᵥ v₁)) = star v₁ ⬝ᵥ (H1Op *ᵥ v₁) := by
      calc star (star v₁ ⬝ᵥ (H1Op *ᵥ v₁))
          = (star v₁ ᵥ* H1Opᴴ) ⬝ᵥ v₁ := by
            rw [star_dotProduct, Matrix.star_mulVec, star_star, dotProduct_comm]
        _ = star v₁ ⬝ᵥ (H1Op *ᵥ v₁) := by rw [hH1_herm.eq, Matrix.dotProduct_mulVec]
    have him : (star v₁ ⬝ᵥ (H1Op *ᵥ v₁)).im = 0 := by
      have h := congrArg Complex.im hconj
      simp only [RCLike.star_def, Complex.conj_im] at h
      linarith
    simp [Complex.mul_im, him]
  have htr_sing_re : (pSing2x2 * K0).trace.re = (1 / 2 : ℝ) * rayleigh H1Op v₁ := by
    rw [htr_sing]; unfold rayleigh; simp [Complex.mul_re]
  have htr_K0_im : K0.trace.im = 0 := by
    simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hdiag := congr_fun (congr_fun hK0_herm.eq p) p
    simp only [conjTranspose_apply, RCLike.star_def] at hdiag
    have him := congrArg Complex.im hdiag
    simp only [Complex.conj_im] at him
    linarith
  have htr_trip_im : (pTrip2x2 * K0).trace.im = 0 := by
    have hadd : pSing2x2 * K0 + pTrip2x2 * K0 = K0 := by
      rw [← add_mul, hpSum, Matrix.one_mul]
    have htr := congrArg Matrix.trace hadd
    rw [Matrix.trace_add] at htr
    have him := congrArg Complex.im htr
    rw [Complex.add_im, htr_sing_im, htr_K0_im] at him
    linarith
  have htr_K0_re : K0.trace.re ≤ 2 * (rayleigh H1Op v₁ + 3 / 4) :=
    singContract_K0_trace_le v₁ hv₁
  -- Step 4: Combine `(pSing2x2 * K0).trace.re`, `(pTrip2x2 * K0).trace.re`, and `spinDot2x2`!
  have htr_trip_re : (pTrip2x2 * K0).trace.re ≤ (3 / 2 : ℝ) * rayleigh H1Op v₁ + 3 / 2 := by
    have hadd : pSing2x2 * K0 + pTrip2x2 * K0 = K0 := by
      rw [← add_mul, hpSum, Matrix.one_mul]
    have htr := congrArg (fun X => X.trace.re) hadd
    rw [Matrix.trace_add, Complex.add_re, htr_sing_re] at htr
    linarith only [htr, htr_K0_re]
  have hreal_smul : ∀ (z : ℂ) (P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      z.im = 0 → P.IsHermitian → rayleighG (z • P) M = z.re * rayleighG P M := by
    intro z P hz hP
    unfold rayleighG
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, hz, zero_mul, sub_zero]
  have hnsG_re : ∀ w : Fin 2 × Fin 2 → ℂ, (star w ⬝ᵥ w).re = normSqG w := fun w => by
    unfold normSqG
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hP_nonneg : ∀ (P : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      P.IsHermitian → P * P = P → 0 ≤ rayleighG P M := by
    intro P hP hsq
    unfold rayleighG
    have heq : star M ⬝ᵥ (P *ᵥ M) = star (P *ᵥ M) ⬝ᵥ (P *ᵥ M) := by
      calc star M ⬝ᵥ (P *ᵥ M)
          = star M ⬝ᵥ ((Pᴴ * 1 * P) *ᵥ M) := by rw [hP.eq, Matrix.mul_one, hsq]
        _ = star (P *ᵥ M) ⬝ᵥ (1 *ᵥ (P *ᵥ M)) := (quad_conj 1 P M).symm
        _ = star (P *ᵥ M) ⬝ᵥ (P *ᵥ M) := by rw [one_mulVec]
    rw [heq, hnsG_re]
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hray_add : ∀ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      rayleighG (A + B) M = rayleighG A M + rayleighG B M := fun A B => by
    unfold rayleighG; rw [add_mulVec, dotProduct_add, Complex.add_re]
  have hsum_P : rayleighG pSing2x2 M + rayleighG pTrip2x2 M = normSqG M := by
    rw [← hray_add, hpSum]
    unfold rayleighG
    rw [one_mulVec, hnsG_re]
  rw [hray_add, hsd2, hray_add]
  have hz1 : ((12 : ℂ) * (pSing2x2 * K0).trace).im = 0 := by simp [Complex.mul_im, htr_sing_im]
  have hz2 : ((4 : ℂ) * (pTrip2x2 * K0).trace).im = 0 := by simp [Complex.mul_im, htr_trip_im]
  have hz3 : (-(3 : ℂ) / 4).im = 0 := by norm_num
  have hz4 : ((1 : ℂ) / 4).im = 0 := by norm_num
  rw [hreal_smul _ _ hz1 hpSing_herm, hreal_smul _ _ hz2 hpTrip_herm,
    hreal_smul _ _ hz3 hpSing_herm, hreal_smul _ _ hz4 hpTrip_herm]
  have hr1 : ((12 : ℂ) * (pSing2x2 * K0).trace).re = 6 * rayleigh H1Op v₁ := by
    simp [Complex.mul_re, htr_sing_re]; ring
  have hr2 : ((4 : ℂ) * (pTrip2x2 * K0).trace).re = 4 * (pTrip2x2 * K0).trace.re := by
    simp [Complex.mul_re]
  have hr3 : (-(3 : ℂ) / 4).re = -(3 : ℝ) / 4 := by norm_num
  have hr4 : ((1 : ℂ) / 4).re = (1 : ℝ) / 4 := by norm_num
  rw [hr1, hr2, hr3, hr4, ← hsum_P]
  have hnn2 : 0 ≤ rayleighG pTrip2x2 M := hP_nonneg pTrip2x2 hpTrip_herm hpTrip_sq
  have hbound_trip : (4 * (pTrip2x2 * K0).trace.re - 6 * (1 / 4)) * rayleighG pTrip2x2 M ≤
      6 * (rayleigh H1Op v₁ + 3 / 4) * rayleighG pTrip2x2 M :=
    mul_le_mul_of_nonneg_right (by linarith only [htr_trip_re]) hnn2
  linarith only [hbound_trip]

/-! ## Section 6: Diamond-Wire Networks, Diagonal Sector Splitting, and `lem_active` -/

/-! ### 6A. Swap Commutation & Diagonal Sector Splitting -/

lemma swapOp_isHermitian (n : ℕ) (a b : Fin n) : (swapOp n a b).IsHermitian := by
  ext r c
  simp only [conjTranspose_apply, swapOp, Matrix.of_apply]
  have heq : (c = bitSwap n a b r) ↔ (r = bitSwap n a b c) :=
    ⟨fun h => by rw [h, bitSwap_bitSwap], fun h => by rw [h, bitSwap_bitSwap]⟩
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (heq.mp h1) h2
  · exact absurd (heq.mpr h2) h1
  · simp

private lemma bitSwap_eq_iff (n : ℕ) (a b : Fin n) (r c : Fin (2 ^ n)) :
    r = bitSwap n a b c ↔ c = bitSwap n a b r :=
  ⟨fun h => by rw [h, bitSwap_bitSwap], fun h => by rw [h, bitSwap_bitSwap]⟩

lemma swapOp_mul_self (n : ℕ) (a b : Fin n) : swapOp n a b * swapOp n a b = 1 := by
  ext r c
  simp only [Matrix.mul_apply, swapOp, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (bitSwap n a b r)]
  · rw [bitSwap_bitSwap, ite_eq_left rfl]
    by_cases hrc : r = c
    · subst hrc; simp
    · have hne : bitSwap n a b r ≠ bitSwap n a b c := fun h => hrc (by
        have := congrArg (bitSwap n a b) h; simpa [bitSwap_bitSwap] using this)
      simp [hrc, hne]
  · intro x _ hx
    have hne : r ≠ bitSwap n a b x := fun h => hx ((bitSwap_eq_iff n a b r x).mp h)
    rw [ite_eq_right hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma swapOp_symm (n : ℕ) (a b : Fin n) : swapOp n a b = swapOp n b a := by
  have hbs : ∀ s : Fin (2 ^ n), bitSwap n a b s = bitSwap n b a s := fun s => by
    apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
    rw [bitSwap_testBit, bitSwap_testBit]
    by_cases hka : k = a.val
    · subst hka
      by_cases hkb : a.val = b.val
      · simp [hkb]
      · simp [hkb]
    · by_cases hkb : k = b.val
      · subst hkb; simp [hka]
      · simp [hka, hkb]
  ext r c; simp only [swapOp, Matrix.of_apply, hbs]

lemma bitSwap_comm_disjoint {n : ℕ} {a b u v : Fin n}
    (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) (s : Fin (2 ^ n)) :
    bitSwap n a b (bitSwap n u v s) = bitSwap n u v (bitSwap n a b s) := by
  have h1 : a.val ≠ u.val := fun h => hau (Fin.ext h)
  have h2 : a.val ≠ v.val := fun h => hav (Fin.ext h)
  have h3 : b.val ≠ u.val := fun h => hbu (Fin.ext h)
  have h4 : b.val ≠ v.val := fun h => hbv (Fin.ext h)
  apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
  rw [bitSwap_testBit, bitSwap_testBit]
  by_cases hka : k = a.val
  · subst hka; simp [bitSwap_testBit, h1, h2, h3, h4]
  · by_cases hkb : k = b.val
    · subst hkb; simp [bitSwap_testBit, hka, h1, h2, h3, h4]
    · by_cases hku : k = u.val
      · subst hku; simp [bitSwap_testBit, hka, hkb, h2.symm, h4.symm]
      · by_cases hkv : k = v.val
        · subst hkv; simp [bitSwap_testBit, hka, hkb, hku, h1.symm, h3.symm]
        · simp [bitSwap_testBit, hka, hkb, hku, hkv]

private lemma swapOp_mul_apply (n : ℕ) (x y p q : Fin n) (r c : Fin (2 ^ n)) :
    (swapOp n x y * swapOp n p q) r c = if c = bitSwap n p q (bitSwap n x y r) then 1 else 0 := by
  simp only [Matrix.mul_apply, swapOp, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (bitSwap n x y r)]
  · simp [bitSwap_bitSwap, bitSwap_eq_iff]
  · intro k _ hk
    have hne : r ≠ bitSwap n x y k := fun h => hk ((bitSwap_eq_iff n x y r k).mp h)
    rw [ite_eq_right hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma swapOp_comm_swapOp_disjoint {n : ℕ} {a b u v : Fin n}
    (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) :
    swapOp n a b * swapOp n u v = swapOp n u v * swapOp n a b := by
  ext r c
  rw [swapOp_mul_apply n a b u v r c, swapOp_mul_apply n u v a b r c, bitSwap_comm_disjoint hau hav hbu hbv]

lemma swapOp_comm_spinDot_disjoint {n : ℕ} {a b u v : Fin n} (huv : u ≠ v)
    (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) :
    swapOp n a b * spinDot n u v = spinDot n u v * swapOp n a b := by
  rw [spinDot_eq_half_swap_sub_quarter n huv]
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  rw [swapOp_comm_swapOp_disjoint hau hav hbu hbv]

lemma swapOp_comm_spinDot_self {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    swapOp n a b * spinDot n a b = spinDot n a b * swapOp n a b := by
  rw [spinDot_eq_half_swap_sub_quarter n hab]
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

lemma swapOp_comm_spinDot_add {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    swapOp n a b * (spinDot n a c + spinDot n b c) =
      (spinDot n a c + spinDot n b c) * swapOp n a b := by
  have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have h3 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have hbs1 : ∀ s : Fin (2 ^ n), bitSwap n a c (bitSwap n a b s) = bitSwap n a b (bitSwap n b c s) := fun s => by
    apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
    rw [bitSwap_testBit, bitSwap_testBit]
    by_cases hka : k = a.val
    · subst hka; simp [bitSwap_testBit, h2.symm, h3.symm]
    · by_cases hkb : k = b.val
      · subst hkb; simp [bitSwap_testBit, hka, h1, h2, h3]
      · by_cases hkc : k = c.val
        · subst hkc; simp [bitSwap_testBit, hka, hkb]
        · simp [bitSwap_testBit, hka, hkb, hkc]
  have hbs2 : ∀ s : Fin (2 ^ n), bitSwap n b c (bitSwap n a b s) = bitSwap n a b (bitSwap n a c s) := fun s => by
    apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
    rw [bitSwap_testBit, bitSwap_testBit]
    by_cases hka : k = a.val
    · subst hka; simp [bitSwap_testBit, h1, h2, h3, h1.symm]
    · by_cases hkb : k = b.val
      · subst hkb; simp [bitSwap_testBit, hka, h2.symm, h3.symm]
      · by_cases hkc : k = c.val
        · subst hkc; simp [bitSwap_testBit, hka, hkb, h1.symm]
        · simp [bitSwap_testBit, hka, hkb, hkc]
  have hsw1 : swapOp n a b * swapOp n a c = swapOp n b c * swapOp n a b := by
    ext r col; rw [swapOp_mul_apply n a b a c r col, swapOp_mul_apply n b c a b r col, hbs1]
  have hsw2 : swapOp n a b * swapOp n b c = swapOp n a c * swapOp n a b := by
    ext r col; rw [swapOp_mul_apply n a b b c r col, swapOp_mul_apply n a c a b r col, hbs2]
  rw [spinDot_eq_half_swap_sub_quarter n hac, spinDot_eq_half_swap_sub_quarter n hbc]
  simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, hsw1, hsw2]
  abel

lemma spinDot_comm (n : ℕ) (a b : Fin n) : spinDot n a b = spinDot n b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · rw [spinDot_eq_half_swap_sub_quarter n hab, spinDot_eq_half_swap_sub_quarter n (Ne.symm hab),
      swapOp_symm]

/-- Orthogonal splitting of a vector `v` into `+1` and `-1` eigenspaces of `swapOp n a b`. -/
lemma sectorSplit_step {n : ℕ} {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hH : H.IsHermitian) {a b : Fin n}
    (hcomm : swapOp n a b * H = H * swapOp n a b) (v : Fin (2 ^ n) → ℂ) :
    let vp : Fin (2 ^ n) → ℂ := ((2 : ℂ)⁻¹) • (v + swapOp n a b *ᵥ v)
    let vm : Fin (2 ^ n) → ℂ := ((2 : ℂ)⁻¹) • (v - swapOp n a b *ᵥ v)
    vp + vm = v ∧
    swapOp n a b *ᵥ vp = vp ∧
    swapOp n a b *ᵥ vm = -vm ∧
    normSq v = normSq vp + normSq vm ∧
    rayleigh H v = rayleigh H vp + rayleigh H vm ∧
    (∀ (c d : Fin n) (s : ℂ), swapOp n c d * swapOp n a b = swapOp n a b * swapOp n c d →
      swapOp n c d *ᵥ v = s • v → swapOp n c d *ᵥ vp = s • vp ∧ swapOp n c d *ᵥ vm = s • vm) := by
  intro vp vm
  set S := swapOp n a b
  have hS_herm : S.IsHermitian := swapOp_isHermitian n a b
  have hS_sq : S * S = 1 := swapOp_mul_self n a b
  have hsum : vp + vm = v := by
    ext x; simp only [vp, vm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hSp : S *ᵥ vp = vp := by
    dsimp only [vp]
    rw [Matrix.mulVec_smul, mulVec_add, Matrix.mulVec_mulVec, hS_sq, one_mulVec, add_comm]
  have hSm : S *ᵥ vm = -vm := by
    dsimp only [vm]
    rw [Matrix.mulVec_smul, mulVec_sub, Matrix.mulVec_mulVec, hS_sq, one_mulVec, ← smul_neg, neg_sub]
  have horth_inner : star vp ⬝ᵥ vm = 0 := by
    have h1 : star vp ⬝ᵥ vm = -(star vp ⬝ᵥ vm) := by
      calc star vp ⬝ᵥ vm
          = star (S *ᵥ vp) ⬝ᵥ vm := by rw [hSp]
        _ = (star vp ᵥ* Sᴴ) ⬝ᵥ vm := by rw [Matrix.star_mulVec]
        _ = star vp ⬝ᵥ (S *ᵥ vm) := by rw [hS_herm.eq, Matrix.dotProduct_mulVec]
        _ = star vp ⬝ᵥ (-vm) := by rw [hSm]
        _ = -(star vp ⬝ᵥ vm) := dotProduct_neg _ _
    have h2 : (2 : ℂ) * (star vp ⬝ᵥ vm) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hns : normSq v = normSq vp + normSq vm := by
    rw [← hsum]
    exact normSq_add_orth horth_inner
  have horth_H : star vp ⬝ᵥ (H *ᵥ vm) = 0 := by
    have h1 : star vp ⬝ᵥ (H *ᵥ vm) = -(star vp ⬝ᵥ (H *ᵥ vm)) := by
      calc star vp ⬝ᵥ (H *ᵥ vm)
          = star (S *ᵥ vp) ⬝ᵥ (H *ᵥ vm) := by rw [hSp]
        _ = (star vp ᵥ* Sᴴ) ⬝ᵥ (H *ᵥ vm) := by rw [Matrix.star_mulVec]
        _ = star vp ⬝ᵥ ((S * H) *ᵥ vm) := by
            rw [hS_herm.eq, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        _ = star vp ⬝ᵥ (H *ᵥ (S *ᵥ vm)) := by rw [hcomm, Matrix.mulVec_mulVec]
        _ = star vp ⬝ᵥ (H *ᵥ (-vm)) := by rw [hSm]
        _ = -(star vp ⬝ᵥ (H *ᵥ vm)) := by rw [mulVec_neg, dotProduct_neg]
    have h2 : (2 : ℂ) * (star vp ⬝ᵥ (H *ᵥ vm)) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have horth_H' : star vm ⬝ᵥ (H *ᵥ vp) = 0 := by
    have hconj : star (star vp ⬝ᵥ (H *ᵥ vm)) = star vm ⬝ᵥ (H *ᵥ vp) := by
      calc star (star vp ⬝ᵥ (H *ᵥ vm))
          = (star vm ᵥ* Hᴴ) ⬝ᵥ vp := by
            rw [star_dotProduct, Matrix.star_mulVec, star_star, dotProduct_comm]
        _ = star vm ⬝ᵥ (H *ᵥ vp) := by rw [hH.eq, Matrix.dotProduct_mulVec]
    rw [← hconj, horth_H, star_zero]
  have hray : rayleigh H v = rayleigh H vp + rayleigh H vm := by
    rw [← hsum]; unfold rayleigh
    rw [mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add, horth_H, horth_H']
    simp
  refine ⟨hsum, hSp, hSm, hns, hray, ?_⟩
  intro c d s hcd hv_cd
  constructor
  · dsimp only [vp]
    rw [Matrix.mulVec_smul, mulVec_add, hv_cd, Matrix.mulVec_mulVec, hcd, ← Matrix.mulVec_mulVec,
      hv_cd, Matrix.mulVec_smul, ← smul_add, smul_comm]
  · dsimp only [vm]
    rw [Matrix.mulVec_smul, mulVec_sub, hv_cd, Matrix.mulVec_mulVec, hcd, ← Matrix.mulVec_mulVec,
      hv_cd, Matrix.mulVec_smul, ← smul_sub, smul_comm]

/-- Rescale a nonzero vector `u` (`normSq u > 0`) to have `normSq = t` (`t > 0`) while preserving
    its Rayleigh quotient and every swap-operator eigenspace. -/
lemma exists_rescale_normSq {n : ℕ} (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (u : Fin (2 ^ n) → ℂ) (hu : 0 < normSq u) (t : ℝ) (ht : 0 < t) :
    let c : ℝ := Real.sqrt (t / normSq u)
    let w : Fin (2 ^ n) → ℂ := (c : ℂ) • u
    normSq w = t ∧
    rayleigh H w = (t / normSq u) * rayleigh H u ∧
    (∀ (a b : Fin n) (s : ℂ), swapOp n a b *ᵥ u = s • u → swapOp n a b *ᵥ w = s • w) := by
  intro c w
  have hc_sq : c ^ 2 = t / normSq u := Real.sq_sqrt (div_nonneg ht.le hu.le)
  have hns : normSq w = t := by
    dsimp only [w]
    rw [QMC.Reduction.normSq_smul, Complex.normSq_ofReal, ← sq, hc_sq, div_mul_cancel₀ _ hu.ne']
  have hray : rayleigh H w = (t / normSq u) * rayleigh H u := by
    dsimp only [w]
    rw [rayleigh_smul_vec, hc_sq]
  refine ⟨hns, hray, fun a b s hs => ?_⟩
  dsimp only [w]
  rw [Matrix.mulVec_smul, hs, smul_comm]

/-- Pure-sector decomposition along a list of commuting diagonal swaps `diags`:
    (1) Any nonzero `v` has a pure-sector vector `w` with `normSq w = normSq v` and
        `rayleigh H w ≤ rayleigh H v`, preserving all pre-existing commuting swap eigenvalues.
    (2) Any minimizing vector `v` (`∀ u, rayleigh H v / normSq v * normSq u ≤ rayleigh H u`) that
        fails to be `+1` on some `p ∈ diags` yields a pure-sector minimizer `w` with `normSq w = normSq v`,
        `rayleigh H w = rayleigh H v`, and `S_p w = -w` for at least one `p ∈ diags`. -/
lemma exists_pureSector_le {n : ℕ} {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hH : H.IsHermitian)
    (done : List (Fin n × Fin n × ℂ)) :
    ∀ (diags : List (Fin n × Fin n)),
      (∀ p ∈ diags, swapOp n p.1 p.2 * H = H * swapOp n p.1 p.2) →
      (∀ p ∈ diags, ∀ q ∈ diags, swapOp n p.1 p.2 * swapOp n q.1 q.2 = swapOp n q.1 q.2 * swapOp n p.1 p.2) →
      (∀ d ∈ done, ∀ p ∈ diags, swapOp n d.1 d.2.1 * swapOp n p.1 p.2 = swapOp n p.1 p.2 * swapOp n d.1 d.2.1) →
      ∀ (v : Fin (2 ^ n) → ℂ), 0 < normSq v →
      (∀ d ∈ done, swapOp n d.1 d.2.1 *ᵥ v = d.2.2 • v) →
      ∃ w : Fin (2 ^ n) → ℂ,
        normSq w = normSq v ∧
        rayleigh H w ≤ rayleigh H v ∧
        (∀ d ∈ done, swapOp n d.1 d.2.1 *ᵥ w = d.2.2 • w) ∧
        (∀ p ∈ diags, swapOp n p.1 p.2 *ᵥ w = w ∨ swapOp n p.1 p.2 *ᵥ w = -w) := by
  intro diags
  induction diags generalizing done with
  | nil =>
      intro _ _ _ v _ hdone_v
      exact ⟨v, rfl, le_rfl, hdone_v, fun _ h => absurd h (by simp)⟩
  | cons p rest ih =>
      intro hcomm hpair hdone_comm v hv hdone_v
      have hp_comm : swapOp n p.1 p.2 * H = H * swapOp n p.1 p.2 := hcomm p (by simp)
      obtain ⟨hsum, hSp, hSm, hns, hray, hpres⟩ := sectorSplit_step hH hp_comm v
      set vp : Fin (2 ^ n) → ℂ := ((2 : ℂ)⁻¹) • (v + swapOp n p.1 p.2 *ᵥ v)
      set vm : Fin (2 ^ n) → ℂ := ((2 : ℂ)⁻¹) • (v - swapOp n p.1 p.2 *ᵥ v)
      have hrest_comm : ∀ q ∈ rest, swapOp n q.1 q.2 * H = H * swapOp n q.1 q.2 :=
        fun q hq => hcomm q (by simp [hq])
      have hrest_pair : ∀ q₁ ∈ rest, ∀ q₂ ∈ rest,
          swapOp n q₁.1 q₁.2 * swapOp n q₂.1 q₂.2 = swapOp n q₂.1 q₂.2 * swapOp n q₁.1 q₁.2 :=
        fun q₁ hq₁ q₂ hq₂ => hpair q₁ (by simp [hq₁]) q₂ (by simp [hq₂])
      -- Pick whichever of `vp, vm` has lower (or equal) Rayleigh quotient!
      have hpick : (0 < normSq vp ∧ rayleigh H vp * normSq v ≤ rayleigh H v * normSq vp) ∨
          (0 < normSq vm ∧ rayleigh H vm * normSq v ≤ rayleigh H v * normSq vm) := by
        have hnp : 0 ≤ normSq vp := normSq_nonneg vp
        have hnm : 0 ≤ normSq vm := normSq_nonneg vm
        by_cases hp0 : normSq vp = 0
        · right
          have hvm_ns : normSq vm = normSq v := by linarith
          have hvp_z : vp = 0 := by
            ext x
            have hle : Complex.normSq (vp x) ≤ ∑ y, Complex.normSq (vp y) :=
              Finset.single_le_sum (fun y _ => Complex.normSq_nonneg (vp y)) (Finset.mem_univ x)
            have h0 : Complex.normSq (vp x) = 0 := le_antisymm (hle.trans_eq hp0) (Complex.normSq_nonneg _)
            exact Complex.normSq_eq_zero.mp h0
          have hvp_ray : rayleigh H vp = 0 := by rw [hvp_z]; simp [rayleigh]
          have hvm_ray : rayleigh H vm = rayleigh H v := by linarith
          exact ⟨by linarith, by rw [hvm_ns, hvm_ray]⟩
        · by_cases hm0 : normSq vm = 0
          · left
            have hvp_ns : normSq vp = normSq v := by linarith
            have hvm_z : vm = 0 := by
              ext x
              have hle : Complex.normSq (vm x) ≤ ∑ y, Complex.normSq (vm y) :=
                Finset.single_le_sum (fun y _ => Complex.normSq_nonneg (vm y)) (Finset.mem_univ x)
              have h0 : Complex.normSq (vm x) = 0 := le_antisymm (hle.trans_eq hm0) (Complex.normSq_nonneg _)
              exact Complex.normSq_eq_zero.mp h0
            have hvm_ray : rayleigh H vm = 0 := by rw [hvm_z]; simp [rayleigh]
            have hvp_ray : rayleigh H vp = rayleigh H v := by linarith
            exact ⟨by linarith, by rw [hvp_ns, hvp_ray]⟩
          · have hp_pos : 0 < normSq vp := lt_of_le_of_ne hnp (Ne.symm hp0)
            have hm_pos : 0 < normSq vm := lt_of_le_of_ne hnm (Ne.symm hm0)
            by_cases hle : rayleigh H vp * normSq v ≤ rayleigh H v * normSq vp
            · exact Or.inl ⟨hp_pos, hle⟩
            · right; refine ⟨hm_pos, ?_⟩
              have hgt : rayleigh H v * normSq vp < rayleigh H vp * normSq v := not_le.mp hle
              have hbal : (rayleigh H vp + rayleigh H vm) * normSq v =
                  rayleigh H v * (normSq vp + normSq vm) := by
                rw [← hray, ← hns]
              linarith
      rcases hpick with ⟨hp_pos, hp_le⟩ | ⟨hm_pos, hm_le⟩
      · obtain ⟨hns_r, hray_r, hsw_r⟩ := exists_rescale_normSq H vp hp_pos (normSq v) hv
        set vp' := ((Real.sqrt (normSq v / normSq vp) : ℝ) : ℂ) • vp
        have hray_vp' : rayleigh H vp' ≤ rayleigh H v := by
          rw [hray_r, div_mul_eq_mul_div, div_le_iff₀ hp_pos]; linarith
        have hdone_comm' : ∀ d ∈ (p.1, p.2, (1 : ℂ)) :: done, ∀ q ∈ rest,
            swapOp n d.1 d.2.1 * swapOp n q.1 q.2 = swapOp n q.1 q.2 * swapOp n d.1 d.2.1 := by
          intro d hd q hq
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact hpair p (by simp) q (by simp [hq])
          · exact hdone_comm d hd' q (by simp [hq])
        have hdone_vp' : ∀ d ∈ (p.1, p.2, (1 : ℂ)) :: done, swapOp n d.1 d.2.1 *ᵥ vp' = d.2.2 • vp' := by
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact hsw_r p.1 p.2 1 (by simpa using hSp)
          · exact hsw_r d.1 d.2.1 d.2.2 (hpres d.1 d.2.1 d.2.2 (hdone_comm d hd' p (by simp)) (hdone_v d hd')).1
        obtain ⟨w, hw_ns, hw_ray, hw_done, hw_rest⟩ :=
          ih ((p.1, p.2, (1 : ℂ)) :: done) hrest_comm hrest_pair hdone_comm' vp' (by linarith) hdone_vp'
        refine ⟨w, by linarith, hw_ray.trans hray_vp', fun d hd => hw_done d (by simp [hd]), fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with hqp | hq'
        · left; rw [hqp]; simpa using hw_done (p.1, p.2, (1 : ℂ)) (by simp)
        · exact hw_rest q hq'
      · obtain ⟨hns_r, hray_r, hsw_r⟩ := exists_rescale_normSq H vm hm_pos (normSq v) hv
        set vm' := ((Real.sqrt (normSq v / normSq vm) : ℝ) : ℂ) • vm
        have hray_vm' : rayleigh H vm' ≤ rayleigh H v := by
          rw [hray_r, div_mul_eq_mul_div, div_le_iff₀ hm_pos]; linarith
        have hdone_comm' : ∀ d ∈ (p.1, p.2, (-1 : ℂ)) :: done, ∀ q ∈ rest,
            swapOp n d.1 d.2.1 * swapOp n q.1 q.2 = swapOp n q.1 q.2 * swapOp n d.1 d.2.1 := by
          intro d hd q hq
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact hpair p (by simp) q (by simp [hq])
          · exact hdone_comm d hd' q (by simp [hq])
        have hdone_vm' : ∀ d ∈ (p.1, p.2, (-1 : ℂ)) :: done, swapOp n d.1 d.2.1 *ᵥ vm' = d.2.2 • vm' := by
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact hsw_r p.1 p.2 (-1) (by simpa using hSm)
          · exact hsw_r d.1 d.2.1 d.2.2 (hpres d.1 d.2.1 d.2.2 (hdone_comm d hd' p (by simp)) (hdone_v d hd')).2
        obtain ⟨w, hw_ns, hw_ray, hw_done, hw_rest⟩ :=
          ih ((p.1, p.2, (-1 : ℂ)) :: done) hrest_comm hrest_pair hdone_comm' vm' (by linarith) hdone_vm'
        refine ⟨w, by linarith, hw_ray.trans hray_vm', fun d hd => hw_done d (by simp [hd]), fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with hqp | hq'
        · right; rw [hqp]; simpa using hw_done (p.1, p.2, (-1 : ℂ)) (by simp)
        · exact hw_rest q hq'

lemma exists_inactive_pureSector_of_min {n : ℕ} {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hH : H.IsHermitian) {E : ℝ} (hmin : ∀ u : Fin (2 ^ n) → ℂ, E * normSq u ≤ rayleigh H u)
    (diags : List (Fin n × Fin n))
    (hcomm : ∀ p ∈ diags, swapOp n p.1 p.2 * H = H * swapOp n p.1 p.2)
    (hpair : ∀ p ∈ diags, ∀ q ∈ diags, swapOp n p.1 p.2 * swapOp n q.1 q.2 = swapOp n q.1 q.2 * swapOp n p.1 p.2)
    {v : Fin (2 ^ n) → ℂ} (_hv : 0 < normSq v) (hray_v : rayleigh H v = E * normSq v)
    (hnot : ¬ ∀ p ∈ diags, swapOp n p.1 p.2 *ᵥ v = v) :
    ∃ w : Fin (2 ^ n) → ℂ,
      0 < normSq w ∧
      rayleigh H w = E * normSq w ∧
      (∀ p ∈ diags, swapOp n p.1 p.2 *ᵥ w = w ∨ swapOp n p.1 p.2 *ᵥ w = -w) ∧
      (∃ p ∈ diags, swapOp n p.1 p.2 *ᵥ w = -w) := by
  have hex : ∃ p ∈ diags, swapOp n p.1 p.2 *ᵥ v ≠ v := by
    by_contra hall
    exact hnot fun p hp => by_contra fun hne => hall ⟨p, hp, hne⟩
  rcases hex with ⟨p₀, hp₀, hne₀⟩
  obtain ⟨hsum, hSp, hSm, hns, hray, _⟩ := sectorSplit_step hH (hcomm p₀ hp₀) v
  set vp : Fin (2 ^ n) → ℂ := ((2 : ℂ)⁻¹) • (v + swapOp n p₀.1 p₀.2 *ᵥ v)
  set vm : Fin (2 ^ n) → ℂ := ((2 : ℂ)⁻¹) • (v - swapOp n p₀.1 p₀.2 *ᵥ v)
  have hvm_ne : vm ≠ 0 := by
    intro hz
    have hvp_eq : vp = v := by rw [← hsum, hz, add_zero]
    rw [← hvp_eq] at hne₀
    exact hne₀ hSp
  have hvm_pos : 0 < normSq vm := by
    have hex_x : ∃ x : Fin (2 ^ n), vm x ≠ 0 := by
      by_contra hall; exact hvm_ne (funext fun x => by_contra fun hx => hall ⟨x, hx⟩)
    rcases hex_x with ⟨x, hx⟩
    exact Finset.sum_pos' (fun y _ => Complex.normSq_nonneg _) ⟨x, Finset.mem_univ _, Complex.normSq_pos.mpr hx⟩
  have hvm_ray : rayleigh H vm = E * normSq vm := by
    have h1 := hmin vp
    have h2 := hmin vm
    have hEn : E * normSq v = E * normSq vp + E * normSq vm := by rw [hns]; ring
    linarith
  have hdone_comm : ∀ d ∈ [(p₀.1, p₀.2, (-1 : ℂ))], ∀ q ∈ diags,
      swapOp n d.1 d.2.1 * swapOp n q.1 q.2 = swapOp n q.1 q.2 * swapOp n d.1 d.2.1 := by
    intro d hd q hq
    simp only [List.mem_singleton] at hd; subst hd
    exact hpair p₀ hp₀ q hq
  have hdone_vm : ∀ d ∈ [(p₀.1, p₀.2, (-1 : ℂ))], swapOp n d.1 d.2.1 *ᵥ vm = d.2.2 • vm := by
    intro d hd
    simp only [List.mem_singleton] at hd; subst hd
    simpa using hSm
  obtain ⟨w, hw_ns, hw_ray, hw_done, hw_diags⟩ :=
    exists_pureSector_le hH [(p₀.1, p₀.2, (-1 : ℂ))] diags hcomm hpair hdone_comm vm hvm_pos hdone_vm
  have hw_ray_eq : rayleigh H w = E * normSq w := by
    have hlo := hmin w
    rw [hw_ns] at hlo ⊢
    linarith
  refine ⟨w, by linarith, hw_ray_eq, hw_diags, p₀, hp₀, ?_⟩
  simpa using hw_done (p₀.1, p₀.2, (-1 : ℂ)) (by simp)

/-! ### 6B. Diamond-Wire Network Structure (`DWNetwork`) -/

/-- A diamond-wire network on `n` qubits consisting of `numWires` wires of length `≥ 4`,
    each connecting non-diamond endpoints `leftEnd w, rightEnd w`, plus optional external
    bonds `extEdges` strictly among non-diamond qubits. -/
structure DWNetwork (n : ℕ) where
  numWires : ℕ
  len : Fin numWires → ℕ
  len_ge_four : ∀ w, 4 ≤ len w
  leftEnd : Fin numWires → Fin n
  rightEnd : Fin numWires → Fin n
  diagA : (w : Fin numWires) → Fin (len w) → Fin n
  diagB : (w : Fin numWires) → Fin (len w) → Fin n
  tipC : (w : Fin numWires) → Fin (len w) → Fin n
  tipD : (w : Fin numWires) → Fin (len w) → Fin n
  diamond_inj : Function.Injective fun p : (Σ w : Fin numWires, Fin (len w)) × Fin 4 =>
    match p.2 with
    | ⟨0, _⟩ => diagA p.1.1 p.1.2
    | ⟨1, _⟩ => diagB p.1.1 p.1.2
    | ⟨2, _⟩ => tipC p.1.1 p.1.2
    | ⟨3, _⟩ => tipD p.1.1 p.1.2
  leftEnd_ne_diamond : ∀ w w' d (slot : Fin 4),
    leftEnd w ≠ match slot with
      | ⟨0, _⟩ => diagA w' d | ⟨1, _⟩ => diagB w' d | ⟨2, _⟩ => tipC w' d | ⟨3, _⟩ => tipD w' d
  rightEnd_ne_diamond : ∀ w w' d (slot : Fin 4),
    rightEnd w ≠ match slot with
      | ⟨0, _⟩ => diagA w' d | ⟨1, _⟩ => diagB w' d | ⟨2, _⟩ => tipC w' d | ⟨3, _⟩ => tipD w' d
  extEdges : List (Fin n × Fin n)
  extEdges_ne : ∀ e ∈ extEdges, e.1 ≠ e.2
  extEdges_disjoint : ∀ e ∈ extEdges, ∀ w' d (slot : Fin 4),
    e.1 ≠ (match slot with | ⟨0, _⟩ => diagA w' d | ⟨1, _⟩ => diagB w' d | ⟨2, _⟩ => tipC w' d | ⟨3, _⟩ => tipD w' d) ∧
    e.2 ≠ (match slot with | ⟨0, _⟩ => diagA w' d | ⟨1, _⟩ => diagB w' d | ⟨2, _⟩ => tipC w' d | ⟨3, _⟩ => tipD w' d)

namespace DWNetwork

variable {n : ℕ} (N : DWNetwork n)

/-- Index type of all diamond cells across all wires in `N`. -/
abbrev DIdx := Σ w : Fin N.numWires, Fin (N.len w)

/-- The 4 qubit sites `(A, B, C, D)` of diamond cell `δ`. -/
def dSite (δ : N.DIdx) : Fin 4 → Fin n
  | ⟨0, _⟩ => N.diagA δ.1 δ.2
  | ⟨1, _⟩ => N.diagB δ.1 δ.2
  | ⟨2, _⟩ => N.tipC δ.1 δ.2
  | ⟨3, _⟩ => N.tipD δ.1 δ.2

lemma dSite_inj : Function.Injective (fun p : N.DIdx × Fin 4 => N.dSite p.1 p.2) :=
  N.diamond_inj

lemma dSite_eq_iff {δ₁ δ₂ : N.DIdx} {s₁ s₂ : Fin 4} (h : N.dSite δ₁ s₁ = N.dSite δ₂ s₂) :
    δ₁ = δ₂ ∧ s₁ = s₂ :=
  Prod.mk.inj (N.dSite_inj (a₁ := (δ₁, s₁)) (a₂ := (δ₂, s₂)) h)

lemma dSite_ne {δ₁ δ₂ : N.DIdx} {s₁ s₂ : Fin 4} (h : (δ₁, s₁) ≠ (δ₂, s₂)) :
    N.dSite δ₁ s₁ ≠ N.dSite δ₂ s₂ :=
  fun heq => h (N.dSite_inj (a₁ := (δ₁, s₁)) (a₂ := (δ₂, s₂)) heq)

lemma leftEnd_ne_dSite (w : Fin N.numWires) (δ : N.DIdx) (s : Fin 4) :
    N.leftEnd w ≠ N.dSite δ s := by
  rcases s with ⟨sv, hsv⟩
  interval_cases sv
  · exact N.leftEnd_ne_diamond w δ.1 δ.2 ⟨0, by decide⟩
  · exact N.leftEnd_ne_diamond w δ.1 δ.2 ⟨1, by decide⟩
  · exact N.leftEnd_ne_diamond w δ.1 δ.2 ⟨2, by decide⟩
  · exact N.leftEnd_ne_diamond w δ.1 δ.2 ⟨3, by decide⟩

lemma rightEnd_ne_dSite (w : Fin N.numWires) (δ : N.DIdx) (s : Fin 4) :
    N.rightEnd w ≠ N.dSite δ s := by
  rcases s with ⟨sv, hsv⟩
  interval_cases sv
  · exact N.rightEnd_ne_diamond w δ.1 δ.2 ⟨0, by decide⟩
  · exact N.rightEnd_ne_diamond w δ.1 δ.2 ⟨1, by decide⟩
  · exact N.rightEnd_ne_diamond w δ.1 δ.2 ⟨2, by decide⟩
  · exact N.rightEnd_ne_diamond w δ.1 δ.2 ⟨3, by decide⟩

lemma extEdges_ne_dSite {e : Fin n × Fin n} (he : e ∈ N.extEdges) (δ : N.DIdx) (s : Fin 4) :
    e.1 ≠ N.dSite δ s ∧ e.2 ≠ N.dSite δ s := by
  rcases s with ⟨sv, hsv⟩
  interval_cases sv
  · exact N.extEdges_disjoint e he δ.1 δ.2 ⟨0, by decide⟩
  · exact N.extEdges_disjoint e he δ.1 δ.2 ⟨1, by decide⟩
  · exact N.extEdges_disjoint e he δ.1 δ.2 ⟨2, by decide⟩
  · exact N.extEdges_disjoint e he δ.1 δ.2 ⟨3, by decide⟩

/-- Left endpoint of connector `j : Fin (N.len w + 1)` along wire `w`. -/
def connLeft (w : Fin N.numWires) (j : Fin (N.len w + 1)) : Fin n :=
  if h : j.val = 0 then N.leftEnd w else N.tipD w ⟨j.val - 1, by have := j.isLt; omega⟩

/-- Right endpoint of connector `j : Fin (N.len w + 1)` along wire `w`. -/
def connRight (w : Fin N.numWires) (j : Fin (N.len w + 1)) : Fin n :=
  if h : j.val < N.len w then N.tipC w ⟨j.val, h⟩ else N.rightEnd w

lemma conn_ne (w : Fin N.numWires) (j : Fin (N.len w + 1)) :
    N.connLeft w j ≠ N.connRight w j := by
  unfold connLeft connRight
  by_cases h0 : j.val = 0
  · have hlt : j.val < N.len w := by have := N.len_ge_four w; omega
    rw [dite_eq_left h0, dite_eq_left hlt]
    exact N.leftEnd_ne_dSite w ⟨w, ⟨j.val, hlt⟩⟩ ⟨2, by decide⟩
  · rw [dite_eq_right h0]
    by_cases hlt : j.val < N.len w
    · rw [dite_eq_left hlt]
      exact N.dSite_ne (δ₁ := ⟨w, ⟨j.val - 1, by have := j.isLt; omega⟩⟩) (s₁ := ⟨3, by decide⟩)
        (δ₂ := ⟨w, ⟨j.val, hlt⟩⟩) (s₂ := ⟨2, by decide⟩) (by simp)
    · rw [dite_eq_right hlt]
      exact (N.rightEnd_ne_dSite w ⟨w, ⟨j.val - 1, by have := j.isLt; omega⟩⟩ ⟨3, by decide⟩).symm

/-- Internal 5-bond Hamiltonian of a single diamond `δ`. -/
def diamondHam (δ : N.DIdx) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  spinDot n (N.diagA δ.1 δ.2) (N.diagB δ.1 δ.2) +
  spinDot n (N.diagA δ.1 δ.2) (N.tipC δ.1 δ.2) +
  spinDot n (N.diagB δ.1 δ.2) (N.tipC δ.1 δ.2) +
  spinDot n (N.diagA δ.1 δ.2) (N.tipD δ.1 δ.2) +
  spinDot n (N.diagB δ.1 δ.2) (N.tipD δ.1 δ.2)

/-- Connector sum along a single wire `w`. -/
def wireConnHam (w : Fin N.numWires) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ∑ j : Fin (N.len w + 1), spinDot n (N.connLeft w j) (N.connRight w j)

/-- External bond sum `∑_{e ∈ extEdges} s_{e.1} · s_{e.2}`. -/
def extHam : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (N.extEdges.map fun e => spinDot n e.1 e.2).sum

/-- Total physical Heisenberg Hamiltonian of the diamond-wire network `N`. -/
def ham : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (∑ δ : N.DIdx, N.diamondHam δ) + (∑ w : Fin N.numWires, N.wireConnHam w) + N.extHam

lemma isHermitian_sum_finset' {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (s : Finset ι) (f : ι → Matrix κ κ ℂ) (hf : ∀ i ∈ s, (f i).IsHermitian) :
    (∑ i ∈ s, f i).IsHermitian := by
  ext r c
  simp only [conjTranspose_apply, Matrix.sum_apply, star_sum]
  exact Finset.sum_congr rfl fun i hi => congr_fun (congr_fun (hf i hi).eq r) c

lemma ham_isHermitian : N.ham.IsHermitian := by
  unfold ham
  have h1 : (∑ δ : N.DIdx, N.diamondHam δ).IsHermitian :=
    isHermitian_sum_finset' _ _ fun δ _ =>
      ((((spinDot_isHermitian _ _ _).add (spinDot_isHermitian _ _ _)).add
        (spinDot_isHermitian _ _ _)).add (spinDot_isHermitian _ _ _)).add
        (spinDot_isHermitian _ _ _)
  have h2 : (∑ w : Fin N.numWires, N.wireConnHam w).IsHermitian :=
    isHermitian_sum_finset' _ _ fun w _ =>
      isHermitian_sum_finset' _ _ fun j _ => spinDot_isHermitian _ _ _
  have h3 : N.extHam.IsHermitian := by
    unfold extHam
    induction N.extEdges with
    | nil => simp [Matrix.IsHermitian]
    | cons e es ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (spinDot_isHermitian _ _ _).add ih
  exact (h1.add h2).add h3

/-- Diagonal swap operator `S_δ` commutes with `N.ham` for every diamond `δ`. -/
lemma swapOp_comm_ham (δ : N.DIdx) :
    swapOp n (N.diagA δ.1 δ.2) (N.diagB δ.1 δ.2) * N.ham =
      N.ham * swapOp n (N.diagA δ.1 δ.2) (N.diagB δ.1 δ.2) := by
  set S := swapOp n (N.diagA δ.1 δ.2) (N.diagB δ.1 δ.2)
  have hne_ab : N.diagA δ.1 δ.2 ≠ N.diagB δ.1 δ.2 :=
    N.dSite_ne (δ₁ := δ) (s₁ := ⟨0, by decide⟩) (δ₂ := δ) (s₂ := ⟨1, by decide⟩) (by simp)
  have h1 : S * (∑ δ' : N.DIdx, N.diamondHam δ') = (∑ δ' : N.DIdx, N.diamondHam δ') * S := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun δ' _ => ?_
    by_cases hdd : δ' = δ
    · rw [hdd]
      have hac : N.diagA δ.1 δ.2 ≠ N.tipC δ.1 δ.2 :=
        N.dSite_ne (δ₁ := δ) (s₁ := ⟨0, by decide⟩) (δ₂ := δ) (s₂ := ⟨2, by decide⟩) (by simp)
      have hbc : N.diagB δ.1 δ.2 ≠ N.tipC δ.1 δ.2 :=
        N.dSite_ne (δ₁ := δ) (s₁ := ⟨1, by decide⟩) (δ₂ := δ) (s₂ := ⟨2, by decide⟩) (by simp)
      have had : N.diagA δ.1 δ.2 ≠ N.tipD δ.1 δ.2 :=
        N.dSite_ne (δ₁ := δ) (s₁ := ⟨0, by decide⟩) (δ₂ := δ) (s₂ := ⟨3, by decide⟩) (by simp)
      have hbd : N.diagB δ.1 δ.2 ≠ N.tipD δ.1 δ.2 :=
        N.dSite_ne (δ₁ := δ) (s₁ := ⟨1, by decide⟩) (δ₂ := δ) (s₂ := ⟨3, by decide⟩) (by simp)
      have hsplit : N.diamondHam δ =
          spinDot n (N.diagA δ.1 δ.2) (N.diagB δ.1 δ.2) +
          (spinDot n (N.diagA δ.1 δ.2) (N.tipC δ.1 δ.2) + spinDot n (N.diagB δ.1 δ.2) (N.tipC δ.1 δ.2)) +
          (spinDot n (N.diagA δ.1 δ.2) (N.tipD δ.1 δ.2) + spinDot n (N.diagB δ.1 δ.2) (N.tipD δ.1 δ.2)) := by
        unfold diamondHam; abel
      rw [hsplit, mul_add, mul_add, add_mul, add_mul,
        swapOp_comm_spinDot_self hne_ab,
        swapOp_comm_spinDot_add hne_ab hac hbc,
        swapOp_comm_spinDot_add hne_ab had hbd]
    · have hdisj : ∀ s₁ s₂ : Fin 4, s₁ ≠ s₂ →
          S * spinDot n (N.dSite δ' s₁) (N.dSite δ' s₂) = spinDot n (N.dSite δ' s₁) (N.dSite δ' s₂) * S := by
        intro s₁ s₂ hs
        exact swapOp_comm_spinDot_disjoint (N.dSite_ne (by simp [hs]))
          (N.dSite_ne (δ₁ := δ) (s₁ := ⟨0, by decide⟩) (δ₂ := δ') (s₂ := s₁) (by simp [Ne.symm hdd]))
          (N.dSite_ne (δ₁ := δ) (s₁ := ⟨0, by decide⟩) (δ₂ := δ') (s₂ := s₂) (by simp [Ne.symm hdd]))
          (N.dSite_ne (δ₁ := δ) (s₁ := ⟨1, by decide⟩) (δ₂ := δ') (s₂ := s₁) (by simp [Ne.symm hdd]))
          (N.dSite_ne (δ₁ := δ) (s₁ := ⟨1, by decide⟩) (δ₂ := δ') (s₂ := s₂) (by simp [Ne.symm hdd]))
      have h01 : S * spinDot n (N.diagA δ'.1 δ'.2) (N.diagB δ'.1 δ'.2) =
          spinDot n (N.diagA δ'.1 δ'.2) (N.diagB δ'.1 δ'.2) * S := hdisj 0 1 (by decide)
      have h02 : S * spinDot n (N.diagA δ'.1 δ'.2) (N.tipC δ'.1 δ'.2) =
          spinDot n (N.diagA δ'.1 δ'.2) (N.tipC δ'.1 δ'.2) * S := hdisj 0 2 (by decide)
      have h12 : S * spinDot n (N.diagB δ'.1 δ'.2) (N.tipC δ'.1 δ'.2) =
          spinDot n (N.diagB δ'.1 δ'.2) (N.tipC δ'.1 δ'.2) * S := hdisj 1 2 (by decide)
      have h03 : S * spinDot n (N.diagA δ'.1 δ'.2) (N.tipD δ'.1 δ'.2) =
          spinDot n (N.diagA δ'.1 δ'.2) (N.tipD δ'.1 δ'.2) * S := hdisj 0 3 (by decide)
      have h13 : S * spinDot n (N.diagB δ'.1 δ'.2) (N.tipD δ'.1 δ'.2) =
          spinDot n (N.diagB δ'.1 δ'.2) (N.tipD δ'.1 δ'.2) * S := hdisj 1 3 (by decide)
      unfold diamondHam
      simp only [mul_add, add_mul, h01, h02, h12, h03, h13]
  have h2 : S * (∑ w : Fin N.numWires, N.wireConnHam w) = (∑ w : Fin N.numWires, N.wireConnHam w) * S := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold wireConnHam; rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hL_ne : ∀ slot : Fin 2, N.dSite δ ⟨slot.val, by omega⟩ ≠ N.connLeft w j := by
      intro slot; unfold connLeft; split_ifs with h0
      · exact (N.leftEnd_ne_dSite w δ _).symm
      · exact N.dSite_ne (δ₁ := δ) (s₁ := ⟨slot.val, by omega⟩) (δ₂ := ⟨w, _⟩) (s₂ := ⟨3, by decide⟩)
          (by intro h; have := congrArg Prod.snd h; fin_cases slot <;> simp at this)
    have hR_ne : ∀ slot : Fin 2, N.dSite δ ⟨slot.val, by omega⟩ ≠ N.connRight w j := by
      intro slot; unfold connRight; split_ifs with hlt
      · exact N.dSite_ne (δ₁ := δ) (s₁ := ⟨slot.val, by omega⟩) (δ₂ := ⟨w, _⟩) (s₂ := ⟨2, by decide⟩)
          (by intro h; have := congrArg Prod.snd h; fin_cases slot <;> simp at this)
      · exact (N.rightEnd_ne_dSite w δ _).symm
    exact swapOp_comm_spinDot_disjoint (N.conn_ne w j) (hL_ne 0) (hR_ne 0) (hL_ne 1) (hR_ne 1)
  have h3 : S * N.extHam = N.extHam * S := by
    unfold extHam
    have hlist : ∀ es : List (Fin n × Fin n), (∀ e ∈ es, e ∈ N.extEdges) →
        S * (es.map fun e => spinDot n e.1 e.2).sum = (es.map fun e => spinDot n e.1 e.2).sum * S := by
      intro es hes
      induction es with
      | nil => simp
      | cons e rest ih =>
          simp only [List.map_cons, List.sum_cons, mul_add, add_mul]
          have he : e ∈ N.extEdges := hes e (by simp)
          have hdisj0 := N.extEdges_ne_dSite he δ ⟨0, by decide⟩
          have hdisj1 := N.extEdges_ne_dSite he δ ⟨1, by decide⟩
          have hcomm_e : S * spinDot n e.1 e.2 = spinDot n e.1 e.2 * S :=
            swapOp_comm_spinDot_disjoint (N.extEdges_ne e he) hdisj0.1.symm hdisj0.2.symm
              hdisj1.1.symm hdisj1.2.symm
          rw [hcomm_e, ih fun e' he' => hes e' (by simp [he'])]
    exact hlist N.extEdges fun _ h => h
  unfold ham; simp only [mul_add, add_mul, h1, h2, h3]

/-- Predicate that a state `v` lies in the diagonal sector `σ : N.DIdx → Bool`
    (`true` = active triplet `+1`, `false` = inactive singlet `-1`). -/
def IsInSector (σ : N.DIdx → Bool) (v : Fin (2 ^ n) → ℂ) : Prop :=
  ∀ δ : N.DIdx, swapOp n (N.diagA δ.1 δ.2) (N.diagB δ.1 δ.2) *ᵥ v = (if σ δ then (1 : ℂ) else -1) • v

/-- Predicate that `v` lies in the all-active triplet diagonal sector (`S_δ v = v` for all `δ`). -/
def IsAllActive (v : Fin (2 ^ n) → ℂ) : Prop :=
  ∀ δ : N.DIdx, swapOp n (N.diagA δ.1 δ.2) (N.diagB δ.1 δ.2) *ᵥ v = v

lemma isAllActive_iff_isInSector (v : Fin (2 ^ n) → ℂ) :
    N.IsAllActive v ↔ N.IsInSector (fun _ => true) v := by
  simp [IsAllActive, IsInSector]

/-- Number of inactive diamonds in sector `σ`. -/
def inactiveCount (σ : N.DIdx → Bool) : ℕ :=
  (Finset.univ.filter fun δ : N.DIdx => σ δ = false).card

private lemma rayleigh_sum_finset {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (v : Fin (2 ^ n) → ℂ) :
    rayleigh (∑ i ∈ s, f i) v = ∑ i ∈ s, rayleigh (f i) v := by
  unfold rayleigh
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

/-- Rayleigh expectation expansion for `N.ham`. -/
lemma rayleigh_ham (v : Fin (2 ^ n) → ℂ) :
    rayleigh N.ham v =
      (∑ δ : N.DIdx, rayleigh (N.diamondHam δ) v) +
      (∑ w : Fin N.numWires, ∑ j : Fin (N.len w + 1), rayleigh (spinDot n (N.connLeft w j) (N.connRight w j)) v) +
      (N.extEdges.map fun e => rayleigh (spinDot n e.1 e.2) v).sum := by
  unfold ham
  have hadd : ∀ A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      rayleigh (A + B) v = rayleigh A v + rayleigh B v := fun A B => by
    unfold rayleigh; rw [add_mulVec, dotProduct_add, Complex.add_re]
  rw [hadd, hadd, rayleigh_sum_finset, rayleigh_sum_finset]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    exact rayleigh_sum_finset Finset.univ _ v
  · unfold extHam
    rw [rayleigh_list_sum, List.map_map]
    rfl

/-! ### 6C. Drop Lemma B: All-Inactive Wire of Length `m ≥ 4` -/

/-- Extract the 4-bit block of diamond `d : Fin m` from `x : Fin (2 ^ (4 * m))`. -/
private def extractBlock4 (m : ℕ) (d : Fin m) (x : Fin (2 ^ (4 * m))) : Fin 16 :=
  extractBits (fun s : Fin 4 => ⟨4 * d.val + s.val, by have := d.isLt; have := s.isLt; omega⟩) x

/-- Equivalence `Fin (2 ^ (4 * m)) ≃ (Fin m → Fin 16)` splitting `4m` bits into `m` 4-bit cells. -/
private def block4Equiv (m : ℕ) : Fin (2 ^ (4 * m)) ≃ (Fin m → Fin 16) where
  toFun x d := extractBlock4 m d x
  invFun f := ⟨bitsToNat (4 * m) (fun k =>
    if h : k < 4 * m then (f ⟨k / 4, by omega⟩).val.testBit (k % 4) else false), bitsToNat_lt _ _⟩
  left_inv x := by
    apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
    rw [bitsToNat_testBit]
    by_cases hk : k < 4 * m
    · rw [ite_eq_left hk, dite_eq_left hk]
      have h := extractBits_testBit
        (fun s : Fin 4 => ⟨4 * (k / 4) + s.val, by omega⟩) x ⟨k % 4, by omega⟩
      have hidx : 4 * (k / 4) + k % 4 = k := by omega
      simpa [extractBlock4, hidx] using h
    · rw [ite_eq_right hk]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hk)))
  right_inv f := by
    funext d; apply Fin.ext; refine Nat.eq_of_testBit_eq fun j => ?_
    by_cases hj : j < 4
    · have h := extractBits_testBit
        (fun s : Fin 4 => ⟨4 * d.val + s.val, by have := d.isLt; have := s.isLt; omega⟩)
        ⟨bitsToNat (4 * m) (fun k => if h : k < 4 * m then (f ⟨k / 4, by omega⟩).val.testBit (k % 4) else false),
          bitsToNat_lt _ _⟩ ⟨j, hj⟩
      dsimp only [extractBlock4]
      rw [h, bitsToNat_testBit]
      have hlt : 4 * d.val + j < 4 * m := by have := d.isLt; omega
      rw [ite_eq_left hlt, dite_eq_left hlt]
      have hdiv : (⟨(4 * d.val + j) / 4, by omega⟩ : Fin m) = d := Fin.ext (by dsimp; omega)
      have hmod : (4 * d.val + j) % 4 = j := by omega
      rw [hdiv, hmod]
    · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le
        (extractBlock4 m d ⟨bitsToNat (4 * m) (fun k =>
          if h : k < 4 * m then (f ⟨k / 4, by omega⟩).val.testBit (k % 4) else false), bitsToNat_lt _ _⟩).isLt
        (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hj)))
      have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (f d).isLt
        (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hj)))
      rw [h1, h2]

/-- Product of `m` independent active 4-qubit cell singlets on `Fin (2 ^ (4 * m))`. -/
private def prodCellSinglet (m : ℕ) (x : Fin (2 ^ (4 * m))) : ℂ :=
  ∏ d : Fin m, cellSinglet4 (extractBlock4 m d x)

private lemma prodCellSinglet_normSq (m : ℕ) : normSq (prodCellSinglet m) = 1 := by
  unfold normSq
  rw [← Equiv.sum_comp (block4Equiv m).symm]
  have hterm : ∀ f : Fin m → Fin 16,
      Complex.normSq (prodCellSinglet m ((block4Equiv m).symm f)) =
        ∏ d : Fin m, Complex.normSq (cellSinglet4 (f d)) := fun f => by
    unfold prodCellSinglet
    rw [map_prod]
    refine Finset.prod_congr rfl fun d _ => ?_
    have hinv : extractBlock4 m d ((block4Equiv m).symm f) = f d :=
      congr_fun ((block4Equiv m).right_inv f) d
    rw [hinv]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (y : Fin 16) => Complex.normSq (cellSinglet4 y))]
  refine Finset.prod_eq_one fun d _ => cellSinglet4_normSq

private lemma rayleigh_diamondHam_of_factor {n : ℕ} {q : Fin 4 → Fin n} (hq : Function.Injective q)
    (φ : RestBits q → ℂ) :
    let v : Fin (2 ^ n) → ℂ := fun s => cellSinglet4 (extractBits q s) * φ (clearBits q s)
    rayleigh (spinDot n (q 0) (q 1) + spinDot n (q 0) (q 2) + spinDot n (q 1) (q 2) +
      spinDot n (q 0) (q 3) + spinDot n (q 1) (q 3)) v = -(7 : ℝ) / 4 * normSq v := by
  intro v
  have hadd : ∀ A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      rayleigh (A + B) v = rayleigh A v + rayleigh B v := fun A B => by
    unfold rayleigh; rw [add_mulVec, dotProduct_add, Complex.add_re]
  have hslice : ∀ (r : RestBits q) (x : Fin (2 ^ 4)), v (insertBits q (x, r)) = cellSinglet4 x * φ r := fun r x => by
    dsimp only [v]
    have h1 : extractBits q (insertBits q (x, r)) = x :=
      congrArg Prod.fst ((bitSplitEquiv q hq).right_inv (x, r))
    have h2 : clearBits q (insertBits q (x, r)) = r :=
      congrArg Prod.snd ((bitSplitEquiv q hq).right_inv (x, r))
    rw [h1, h2]
  have hns_v : normSq v = normSqG φ := by
    rw [normSq_bitSplit q hq v]
    unfold normSqG
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold normSq
    have hm : ∀ x : Fin (2 ^ 4), Complex.normSq (v (insertBits q (x, r))) =
        Complex.normSq (cellSinglet4 x) * Complex.normSq (φ r) := fun x => by rw [hslice r x, map_mul]
    simp_rw [hm, ← Finset.sum_mul]
    have h1 : ∑ x : Fin (2 ^ 4), Complex.normSq (cellSinglet4 x) = 1 := cellSinglet4_normSq
    rw [h1, one_mul]
  rw [hadd, hadd, hadd, hadd,
    rayleigh_spinDot_in hq (by decide : (0 : Fin 4) ≠ 1),
    rayleigh_spinDot_in hq (by decide : (0 : Fin 4) ≠ 2),
    rayleigh_spinDot_in hq (by decide : (1 : Fin 4) ≠ 2),
    rayleigh_spinDot_in hq (by decide : (0 : Fin 4) ≠ 3),
    rayleigh_spinDot_in hq (by decide : (1 : Fin 4) ≠ 3)]
  simp_rw [← Finset.sum_add_distrib]
  have hr_term : ∀ r : RestBits q,
      rayleigh (spinDot 4 0 1) (fun x : Fin (2 ^ 4) => v (insertBits q (x, r))) +
      rayleigh (spinDot 4 0 2) (fun x : Fin (2 ^ 4) => v (insertBits q (x, r))) +
      rayleigh (spinDot 4 1 2) (fun x : Fin (2 ^ 4) => v (insertBits q (x, r))) +
      rayleigh (spinDot 4 0 3) (fun x : Fin (2 ^ 4) => v (insertBits q (x, r))) +
      rayleigh (spinDot 4 1 3) (fun x : Fin (2 ^ 4) => v (insertBits q (x, r))) =
      -(7 : ℝ) / 4 * Complex.normSq (φ r) := fun r => by
    have hfun : (fun x : Fin (2 ^ 4) => v (insertBits q (x, r))) = φ r • cellSinglet4 := by
      ext x; rw [hslice r x, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hfun]
    have hcomb : rayleigh (spinDot 4 0 1) (φ r • cellSinglet4) +
        rayleigh (spinDot 4 0 2) (φ r • cellSinglet4) +
        rayleigh (spinDot 4 1 2) (φ r • cellSinglet4) +
        rayleigh (spinDot 4 0 3) (φ r • cellSinglet4) +
        rayleigh (spinDot 4 1 3) (φ r • cellSinglet4) =
        rayleigh diamondHam4 (φ r • cellSinglet4) := by
      unfold diamondHam4 rayleigh; simp only [add_mulVec, dotProduct_add, Complex.add_re]; rfl
    rw [hcomb]
    have hsmul : rayleigh diamondHam4 (φ r • cellSinglet4) =
        Complex.normSq (φ r) * rayleigh diamondHam4 cellSinglet4 := by
      unfold rayleigh
      rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc]
      have hsq : star (φ r) * φ r = ((Complex.normSq (φ r) : ℝ) : ℂ) := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj]
      rw [hsq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hsmul, cellSinglet4_rayleigh_diamond]; ring
  simp_rw [hr_term]
  rw [← Finset.mul_sum, hns_v]; rfl

private lemma swapOp_cellSinglet4_of_factor {n : ℕ} {q : Fin 4 → Fin n} (hq : Function.Injective q)
    (φ : RestBits q → ℂ) :
    let v : Fin (2 ^ n) → ℂ := fun s => cellSinglet4 (extractBits q s) * φ (clearBits q s)
    swapOp n (q 0) (q 1) *ᵥ v = v := by
  intro v
  ext s
  rw [swapOp_mulVec_apply]
  obtain ⟨⟨x, r⟩, rfl⟩ := (bitSplitEquiv q hq).symm.surjective s
  simp only [bitSplitEquiv, Equiv.coe_fn_symm_mk]
  rw [insertBits_bitSwap_in hq]
  have hslice : ∀ (y : Fin (2 ^ 4)), v (insertBits q (y, r)) = cellSinglet4 y * φ r := fun y => by
    dsimp only [v]
    have h1 : extractBits q (insertBits q (y, r)) = y :=
      congrArg Prod.fst ((bitSplitEquiv q hq).right_inv (y, r))
    have h2 : clearBits q (insertBits q (y, r)) = r :=
      congrArg Prod.snd ((bitSplitEquiv q hq).right_inv (y, r))
    rw [h1, h2]
  rw [hslice, hslice]
  have htr : cellSinglet4 (bitSwap 4 0 1 x) = cellSinglet4 x := by
    have h := congr_fun cellSinglet4_triplet x
    rw [swapOp_mulVec_apply] at h
    exact h
  rw [htr]

/-- **Drop Lemma B (All-Inactive Wire `m ≥ 4`)**:
    If every diamond on wire `w₀` is inactive in sector `σ`, replacing all `m = N.len w₀ ≥ 4`
    diamonds on wire `w₀` by independent active cell singlets strictly lowers the energy while
    activating all diamonds on wire `w₀` and preserving the sector of all other diamonds. -/
lemma drop_all_inactive_wire {σ : N.DIdx → Bool} (w₀ : Fin N.numWires)
    (hall : ∀ d : Fin (N.len w₀), σ ⟨w₀, d⟩ = false)
    {v : Fin (2 ^ n) → ℂ} (hv : 0 < normSq v) (hsec : N.IsInSector σ v) :
    ∃ w : Fin (2 ^ n) → ℂ,
      normSq w = normSq v ∧
      rayleigh N.ham w < rayleigh N.ham v ∧
      N.IsInSector (fun δ => if δ.1 = w₀ then true else σ δ) w := by
  set m := N.len w₀
  have hm4 : 4 ≤ m := N.len_ge_four w₀
  let qW : Fin (4 * m) → Fin n := fun i =>
    N.dSite ⟨w₀, ⟨i.val / 4, by have := i.isLt; omega⟩⟩ ⟨i.val % 4, by omega⟩
  have hqW : Function.Injective qW := by
    intro i j hij
    obtain ⟨h1, h2⟩ := N.dSite_eq_iff hij
    have hd : i.val / 4 = j.val / 4 := by
      have := congrArg (fun x : N.DIdx => x.2.val) h1
      simpa using this
    have hs : i.val % 4 = j.val % 4 := by
      have := congrArg Fin.val h2
      simpa using this
    exact Fin.ext (by omega)
  have hblock_eq : ∀ (d : Fin m) (s : Fin (2 ^ n)),
      extractBlock4 m d (extractBits qW s) = extractBits (N.dSite ⟨w₀, d⟩) s := fun d s => by
    apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
    by_cases hk : k < 4
    · have h1 := extractBits_testBit
        (fun slot : Fin 4 => ⟨4 * d.val + slot.val, by have := d.isLt; have := slot.isLt; omega⟩)
        (extractBits qW s) ⟨k, hk⟩
      have h2 := extractBits_testBit qW s ⟨4 * d.val + k, by have := d.isLt; omega⟩
      have h3 := extractBits_testBit (N.dSite ⟨w₀, d⟩) s ⟨k, hk⟩
      dsimp only [extractBlock4]
      rw [h1, h2, h3]
      have hdiv : (⟨(4 * d.val + k) / 4, by have := d.isLt; omega⟩ : Fin m) = d := Fin.ext (by dsimp; omega)
      have hmod : (⟨(4 * d.val + k) % 4, by omega⟩ : Fin 4) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
      simp only [qW, hdiv, hmod]
    · have ha := Nat.testBit_lt_two_pow (lt_of_lt_of_le (extractBlock4 m d (extractBits qW s)).isLt
        (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hk)))
      have hb := Nat.testBit_lt_two_pow (lt_of_lt_of_le (extractBits (N.dSite ⟨w₀, d⟩) s).isLt
        (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hk)))
      rw [ha, hb]
  -- Define the `2^{4m}`-vector ensemble `χ x₀`:
  let χ : Fin (2 ^ (4 * m)) → Fin (2 ^ n) → ℂ := fun x₀ s =>
    prodCellSinglet m (extractBits qW s) * v (insertBits qW (x₀, clearBits qW s))
  -- (1) Exact slice inner product equality on `qW` with `c = 1`:
  have hinner : ∀ r₁ r₂ : RestBits qW,
      ∑ x₀ : Fin (2 ^ (4 * m)), ∑ x : Fin (2 ^ (4 * m)),
        star (χ x₀ (insertBits qW (x, r₁))) * χ x₀ (insertBits qW (x, r₂)) =
      ((1 : ℝ) : ℂ) * ∑ x : Fin (2 ^ (4 * m)),
        star (v (insertBits qW (x, r₁))) * v (insertBits qW (x, r₂)) := by
    intro r₁ r₂
    have hχ_ins : ∀ (x₀ x : Fin (2 ^ (4 * m))) (r : RestBits qW),
        χ x₀ (insertBits qW (x, r)) = prodCellSinglet m x * v (insertBits qW (x₀, r)) := fun x₀ x r => by
      dsimp only [χ]
      have h1 : extractBits qW (insertBits qW (x, r)) = x :=
        congrArg Prod.fst ((bitSplitEquiv qW hqW).right_inv (x, r))
      have h2 : clearBits qW (insertBits qW (x, r)) = r :=
        congrArg Prod.snd ((bitSplitEquiv qW hqW).right_inv (x, r))
      rw [h1, h2]
    simp_rw [hχ_ins, star_mul]
    have hfac : ∀ x₀ : Fin (2 ^ (4 * m)),
        ∑ x : Fin (2 ^ (4 * m)),
          star (v (insertBits qW (x₀, r₁))) * star (prodCellSinglet m x) *
            (prodCellSinglet m x * v (insertBits qW (x₀, r₂))) =
        (∑ x : Fin (2 ^ (4 * m)), star (prodCellSinglet m x) * prodCellSinglet m x) *
          (star (v (insertBits qW (x₀, r₁))) * v (insertBits qW (x₀, r₂))) := fun x₀ => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hfac, ← Finset.mul_sum]
    have hprod1 : ∑ x : Fin (2 ^ (4 * m)), star (prodCellSinglet m x) * prodCellSinglet m x = 1 := by
      have hdot : star (prodCellSinglet m) ⬝ᵥ prodCellSinglet m =
          ∑ x : Fin (2 ^ (4 * m)), star (prodCellSinglet m x) * prodCellSinglet m x := rfl
      rw [← hdot]
      apply Complex.ext
      · rw [normSq_eq_dotProduct_re, prodCellSinglet_normSq]; simp
      · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.one_im]
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_im]
    rw [hprod1]; simp
  -- (2) Norm-squared conservation `∑ x₀, normSq (χ x₀) = normSq v`:
  have hns_sum : ∑ x₀ : Fin (2 ^ (4 * m)), normSq (χ x₀) = normSq v := by
    have hdot : ∑ x₀ : Fin (2 ^ (4 * m)), star (χ x₀) ⬝ᵥ χ x₀ = star v ⬝ᵥ v := by
      simp only [dotProduct, Pi.star_apply]
      have hre : ∀ f : Fin (2 ^ n) → ℂ,
          ∑ s : Fin (2 ^ n), star (f s) * f s =
            ∑ r : RestBits qW, ∑ x : Fin (2 ^ (4 * m)),
              star (f (insertBits qW (x, r))) * f (insertBits qW (x, r)) := fun f => by
        rw [← Equiv.sum_comp (bitSplitEquiv qW hqW).symm]
        simp only [bitSplitEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
      simp_rw [hre]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => by simpa using hinner r r
    have hre := congrArg Complex.re hdot
    rw [Complex.re_sum, normSq_eq_dotProduct_re] at hre
    simpa only [normSq_eq_dotProduct_re] using hre
  -- (3) Factorization of `χ x₀` on any individual diamond `d : Fin m` of wire `w₀`:
  have hfactor_d : ∀ (x₀ : Fin (2 ^ (4 * m))) (d : Fin m),
      ∃ φ : RestBits (N.dSite ⟨w₀, d⟩) → ℂ,
        ∀ s : Fin (2 ^ n), χ x₀ s = cellSinglet4 (extractBits (N.dSite ⟨w₀, d⟩) s) * φ (clearBits (N.dSite ⟨w₀, d⟩) s) := by
    intro x₀ d
    let qd := N.dSite ⟨w₀, d⟩
    let φ : RestBits qd → ℂ := fun r =>
      (∏ d' ∈ Finset.univ.erase d, cellSinglet4 (extractBits (N.dSite ⟨w₀, d'⟩) r.1)) *
        v (insertBits qW (x₀, clearBits qW r.1))
    refine ⟨φ, fun s => ?_⟩
    dsimp only [χ, φ, prodCellSinglet]
    have hprod_split : (∏ d' : Fin m, cellSinglet4 (extractBlock4 m d' (extractBits qW s))) =
        cellSinglet4 (extractBits qd s) *
          ∏ d' ∈ Finset.univ.erase d, cellSinglet4 (extractBits (N.dSite ⟨w₀, d'⟩) (clearBits qd s).1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d), hblock_eq d s]
      congr 1
      refine Finset.prod_congr rfl fun d' hd' => ?_
      have hne_d : d' ≠ d := Finset.ne_of_mem_erase hd'
      rw [hblock_eq d' s]
      congr 1
      apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
      by_cases hk : k < 4
      · rw [extractBits_testBit _ _ ⟨k, hk⟩, extractBits_testBit _ _ ⟨k, hk⟩]
        have hout : ∀ slot : Fin 4, (qd slot).val ≠ (N.dSite ⟨w₀, d'⟩ ⟨k, hk⟩).val := fun slot h =>
          hne_d (by
            have h1 := (N.dSite_eq_iff (Fin.ext h)).1
            exact Fin.ext (by simpa using (congrArg (fun x : N.DIdx => x.2.val) h1).symm))
        rw [clearBits_testBit_out qd s _ (N.dSite ⟨w₀, d'⟩ ⟨k, hk⟩).isLt hout]
      · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (extractBits (N.dSite ⟨w₀, d'⟩) s).isLt
          (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hk)))
        have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (extractBits (N.dSite ⟨w₀, d'⟩) (clearBits qd s).1).isLt
          (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hk)))
        rw [h1, h2]
    have hclr : clearBits qW s = clearBits qW (clearBits qd s).1 := by
      apply Subtype.ext; apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
      by_cases hk : k < n
      · by_cases hin : ∃ i : Fin (4 * m), (qW i).val = k
        · rcases hin with ⟨i, rfl⟩
          rw [(clearBits qW s).2 i, (clearBits qW (clearBits qd s).1).2 i]
        · have houtW : ∀ i : Fin (4 * m), (qW i).val ≠ k := fun i hi => hin ⟨i, hi⟩
          have houtd : ∀ slot : Fin 4, (qd slot).val ≠ k := fun slot hs =>
            houtW ⟨4 * d.val + slot.val, by have := d.isLt; have := slot.isLt; omega⟩ (by
              have hdiv : (⟨(4 * d.val + slot.val) / 4, by have := d.isLt; have := slot.isLt; omega⟩ : Fin m) = d :=
                Fin.ext (by dsimp; omega)
              have hmod : (⟨(4 * d.val + slot.val) % 4, by omega⟩ : Fin 4) = slot :=
                Fin.ext (by dsimp; omega)
              simpa only [qW, hdiv, hmod] using hs)
          rw [clearBits_testBit_out qW s k hk houtW, clearBits_testBit_out qW _ k hk houtW,
            clearBits_testBit_out qd s k hk houtd]
      · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (clearBits qW s).1.isLt
          (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hk)))
        have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (clearBits qW (clearBits qd s).1).1.isLt
          (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hk)))
        rw [h1, h2]
    rw [hprod_split, hclr, mul_assoc]
  -- (4) Sector property of every `χ x₀`:
  have hχ_sec : ∀ x₀ : Fin (2 ^ (4 * m)),
      N.IsInSector (fun δ => if δ.1 = w₀ then true else σ δ) (χ x₀) := by
    intro x₀ δ
    by_cases hw : δ.1 = w₀
    · rcases δ with ⟨w, d⟩; dsimp only at hw; subst hw
      simp only [↓reduceIte, one_smul]
      obtain ⟨φ, hφ⟩ := hfactor_d x₀ d
      have hqd : Function.Injective (N.dSite ⟨w, d⟩) := fun s₁ s₂ h =>
        (Prod.mk.inj (N.dSite_inj h)).2
      have hfun : χ x₀ = fun s => cellSinglet4 (extractBits (N.dSite ⟨w, d⟩) s) * φ (clearBits (N.dSite ⟨w, d⟩) s) :=
        funext hφ
      rw [hfun]
      exact swapOp_cellSinglet4_of_factor hqd φ
    · simp only [hw, ↓reduceIte]
      have houtA : ∀ i : Fin (4 * m), qW i ≠ N.diagA δ.1 δ.2 := fun i h =>
        hw (by have := congrArg (fun x : N.DIdx => x.1) (N.dSite_eq_iff (s₂ := 0) h).1; exact this.symm)
      have houtB : ∀ i : Fin (4 * m), qW i ≠ N.diagB δ.1 δ.2 := fun i h =>
        hw (by have := congrArg (fun x : N.DIdx => x.1) (N.dSite_eq_iff (s₂ := 1) h).1; exact this.symm)
      ext s
      rw [swapOp_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      obtain ⟨⟨x, r⟩, rfl⟩ := (bitSplitEquiv qW hqW).symm.surjective s
      simp only [bitSplitEquiv, Equiv.coe_fn_symm_mk]
      rw [insertBits_bitSwap_out hqW _ _ houtA houtB]
      have hχ_ins : ∀ (r' : RestBits qW), χ x₀ (insertBits qW (x, r')) =
          prodCellSinglet m x * v (insertBits qW (x₀, r')) := fun r' => by
        dsimp only [χ]
        have h1 : extractBits qW (insertBits qW (x, r')) = x :=
          congrArg Prod.fst ((bitSplitEquiv qW hqW).right_inv (x, r'))
        have h2 : clearBits qW (insertBits qW (x, r')) = r' :=
          congrArg Prod.snd ((bitSplitEquiv qW hqW).right_inv (x, r'))
        rw [h1, h2]
      rw [hχ_ins, hχ_ins, ← insertBits_bitSwap_out hqW _ _ houtA houtB,
        ← swapOp_mulVec_apply n (N.diagA δ.1 δ.2) (N.diagB δ.1 δ.2) v, hsec δ, Pi.smul_apply, smul_eq_mul]
      ring
  -- (5) Energy comparison summed over `x₀`:
  have hdisj_bond : ∀ (u w : Fin n), u ≠ w → (∀ i : Fin (4 * m), qW i ≠ u) → (∀ i : Fin (4 * m), qW i ≠ w) →
      ∑ x₀ : Fin (2 ^ (4 * m)), rayleigh (spinDot n u w) (χ x₀) = rayleigh (spinDot n u w) v := by
    intro u w huw hu hw_out
    have h := rayleigh_spinDot_eq_of_slice_inner hqW u w huw hu hw_out 1 v χ hinner
    simpa using h
  -- Wire `w₀` internal diamonds in `χ x₀`: `-(7/4) * m * normSq (χ x₀)`
  have hχ_wire_diam : ∀ (x₀ : Fin (2 ^ (4 * m))) (d : Fin m),
      rayleigh (N.diamondHam ⟨w₀, d⟩) (χ x₀) = -(7 : ℝ) / 4 * normSq (χ x₀) := by
    intro x₀ d
    obtain ⟨φ, hφ⟩ := hfactor_d x₀ d
    have hqd : Function.Injective (N.dSite ⟨w₀, d⟩) := fun s₁ s₂ h =>
      (Prod.mk.inj (N.dSite_inj h)).2
    have hfun : χ x₀ = fun s => cellSinglet4 (extractBits (N.dSite ⟨w₀, d⟩) s) * φ (clearBits (N.dSite ⟨w₀, d⟩) s) :=
      funext hφ
    rw [hfun]
    exact rayleigh_diamondHam_of_factor hqd φ
  -- Wire `w₀` connectors in `χ x₀`: ALL zero!
  have hχ_wire_conn : ∀ (x₀ : Fin (2 ^ (4 * m))) (j : Fin (m + 1)),
      rayleigh (spinDot n (N.connLeft w₀ j) (N.connRight w₀ j)) (χ x₀) = 0 := by
    intro x₀ j
    by_cases hj : j.val < m
    · let d : Fin m := ⟨j.val, hj⟩
      obtain ⟨φ, hφ⟩ := hfactor_d x₀ d
      have hqd : Function.Injective (N.dSite ⟨w₀, d⟩) := fun s₁ s₂ h =>
        (Prod.mk.inj (N.dSite_inj h)).2
      have hfun : χ x₀ = fun s => cellSinglet4 (extractBits (N.dSite ⟨w₀, d⟩) s) * φ (clearBits (N.dSite ⟨w₀, d⟩) s) :=
        funext hφ
      have hR : N.connRight w₀ j = N.dSite ⟨w₀, d⟩ ⟨2, by decide⟩ := by
        unfold connRight; rw [dite_eq_left hj]; rfl
      have hL_out : ∀ slot : Fin 4, N.dSite ⟨w₀, d⟩ slot ≠ N.connLeft w₀ j := by
        intro slot; unfold connLeft; split_ifs with h0
        · exact (N.leftEnd_ne_dSite w₀ ⟨w₀, d⟩ slot).symm
        · exact N.dSite_ne (δ₁ := ⟨w₀, d⟩) (s₁ := slot)
            (δ₂ := ⟨w₀, ⟨j.val - 1, by omega⟩⟩) (s₂ := ⟨3, by decide⟩)
            (by intro h; have := congrArg (fun p : N.DIdx × Fin 4 => p.1.2.val) h; dsimp [d] at this; omega)
      rw [spinDot_comm, hR, hfun]
      exact rayleigh_spinDot_cross_cellSinglet4 hqd ⟨2, by decide⟩ (Or.inl rfl) (N.connLeft w₀ j) hL_out φ
    · have hjm : j.val = m := by have := j.isLt; omega
      let d : Fin m := ⟨m - 1, by omega⟩
      obtain ⟨φ, hφ⟩ := hfactor_d x₀ d
      have hqd : Function.Injective (N.dSite ⟨w₀, d⟩) := fun s₁ s₂ h =>
        (Prod.mk.inj (N.dSite_inj h)).2
      have hfun : χ x₀ = fun s => cellSinglet4 (extractBits (N.dSite ⟨w₀, d⟩) s) * φ (clearBits (N.dSite ⟨w₀, d⟩) s) :=
        funext hφ
      have hL : N.connLeft w₀ j = N.dSite ⟨w₀, d⟩ ⟨3, by decide⟩ := by
        unfold connLeft
        have hne0 : j.val ≠ 0 := by omega
        rw [dite_eq_right hne0]
        congr 1; exact Fin.ext (by dsimp [d]; omega)
      have hR_out : ∀ slot : Fin 4, N.dSite ⟨w₀, d⟩ slot ≠ N.connRight w₀ j := by
        intro slot; unfold connRight; rw [dite_eq_right hj]
        exact (N.rightEnd_ne_dSite w₀ ⟨w₀, d⟩ slot).symm
      rw [hL, hfun]
      exact rayleigh_spinDot_cross_cellSinglet4 hqd ⟨3, by decide⟩ (Or.inr rfl) (N.connRight w₀ j) hR_out φ
  -- Wire `w₀` internal diamonds in `v`: `-(3/4) * normSq v` each!
  have hv_wire_diam : ∀ d : Fin m, rayleigh (N.diamondHam ⟨w₀, d⟩) v = -(3 : ℝ) / 4 * normSq v := by
    intro d
    have hneg : swapOp n (N.diagA w₀ d) (N.diagB w₀ d) *ᵥ v = -v := by
      have h := hsec ⟨w₀, d⟩; rw [hall d] at h; simpa using h
    have hab : N.diagA w₀ d ≠ N.diagB w₀ d :=
      N.dSite_ne (δ₁ := ⟨w₀, d⟩) (s₁ := 0) (δ₂ := ⟨w₀, d⟩) (s₂ := 1) (by simp)
    have hac : N.diagA w₀ d ≠ N.tipC w₀ d :=
      N.dSite_ne (δ₁ := ⟨w₀, d⟩) (s₁ := 0) (δ₂ := ⟨w₀, d⟩) (s₂ := 2) (by simp)
    have hbc : N.diagB w₀ d ≠ N.tipC w₀ d :=
      N.dSite_ne (δ₁ := ⟨w₀, d⟩) (s₁ := 1) (δ₂ := ⟨w₀, d⟩) (s₂ := 2) (by simp)
    have had : N.diagA w₀ d ≠ N.tipD w₀ d :=
      N.dSite_ne (δ₁ := ⟨w₀, d⟩) (s₁ := 0) (δ₂ := ⟨w₀, d⟩) (s₂ := 3) (by simp)
    have hbd : N.diagB w₀ d ≠ N.tipD w₀ d :=
      N.dSite_ne (δ₁ := ⟨w₀, d⟩) (s₁ := 1) (δ₂ := ⟨w₀, d⟩) (s₂ := 3) (by simp)
    have hsplit : N.diamondHam ⟨w₀, d⟩ =
        spinDot n (N.diagA w₀ d) (N.diagB w₀ d) +
        (spinDot n (N.diagA w₀ d) (N.tipC w₀ d) + spinDot n (N.diagB w₀ d) (N.tipC w₀ d)) +
        (spinDot n (N.diagA w₀ d) (N.tipD w₀ d) + spinDot n (N.diagB w₀ d) (N.tipD w₀ d)) := by
      unfold diamondHam; abel
    rw [hsplit]
    have hadd : ∀ A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        rayleigh (A + B) v = rayleigh A v + rayleigh B v := fun A B => by
      unfold rayleigh; rw [add_mulVec, dotProduct_add, Complex.add_re]
    rw [hadd, hadd, rayleigh_spinDot_of_swap_neg hab v hneg,
      rayleigh_tip_bonds_inactive hab hac hbc v hneg,
      rayleigh_tip_bonds_inactive hab had hbd v hneg, add_zero, add_zero]
  -- Wire `w₀` connectors in `v`: each `≥ -(3/4) * normSq v`!
  have hv_wire_conn : ∀ j : Fin (m + 1),
      -(3 : ℝ) / 4 * normSq v ≤ rayleigh (spinDot n (N.connLeft w₀ j) (N.connRight w₀ j)) v := by
    intro j
    obtain ⟨hns1, hray1, _⟩ := exists_rescale_normSq (spinDot n (N.connLeft w₀ j) (N.connRight w₀ j)) v hv 1 one_pos
    have hlb := (rayleigh_spinDot_bounds n (N.conn_ne w₀ j) hns1).1
    rw [hray1] at hlb
    have hmul := mul_le_mul_of_nonneg_right hlb hv.le
    have hcancel : 1 / normSq v * rayleigh (spinDot n (N.connLeft w₀ j) (N.connRight w₀ j)) v * normSq v =
        rayleigh (spinDot n (N.connLeft w₀ j) (N.connRight w₀ j)) v := by
      field_simp [hv.ne']
    linarith
  -- Sum `rayleigh N.ham (χ x₀)` over all `x₀` and compare against `rayleigh N.ham v`!
  have hsum_lt : ∑ x₀ : Fin (2 ^ (4 * m)), rayleigh N.ham (χ x₀) < rayleigh N.ham v := by
    simp_rw [N.rayleigh_ham]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    -- Exterior edges sum matches identically:
    have hext_eq : ∑ x₀ : Fin (2 ^ (4 * m)),
        (N.extEdges.map fun e => rayleigh (spinDot n e.1 e.2) (χ x₀)).sum =
        (N.extEdges.map fun e => rayleigh (spinDot n e.1 e.2) v).sum := by
      have hlist : ∀ es : List (Fin n × Fin n), (∀ e ∈ es, e ∈ N.extEdges) →
          ∑ x₀ : Fin (2 ^ (4 * m)), (es.map fun e => rayleigh (spinDot n e.1 e.2) (χ x₀)).sum =
          (es.map fun e => rayleigh (spinDot n e.1 e.2) v).sum := by
        intro es hes
        induction es with
        | nil => simp
        | cons e rest ih =>
            simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
            have he := hes e (by simp)
            have h1 : ∑ x₀, rayleigh (spinDot n e.1 e.2) (χ x₀) = rayleigh (spinDot n e.1 e.2) v :=
              hdisj_bond e.1 e.2 (N.extEdges_ne e he)
                (fun i => (N.extEdges_ne_dSite he _ _).1.symm)
                (fun i => (N.extEdges_ne_dSite he _ _).2.symm)
            rw [h1, ih fun e' he' => hes e' (by simp [he'])]
      exact hlist N.extEdges fun _ h => h
    -- Connectors on all wires `w ≠ w₀` match identically; connectors on `w₀` vanish in `χ` and are `≥ -(3/4)(m+1)‖v‖²` in `v`!
    have hconn_diff : (∑ x₀ : Fin (2 ^ (4 * m)), ∑ w : Fin N.numWires,
          ∑ j : Fin (N.len w + 1), rayleigh (spinDot n (N.connLeft w j) (N.connRight w j)) (χ x₀)) -
        (∑ w : Fin N.numWires,
          ∑ j : Fin (N.len w + 1), rayleigh (spinDot n (N.connLeft w j) (N.connRight w j)) v) ≤
        (3 : ℝ) / 4 * ((m : ℝ) + 1) * normSq v := by
      rw [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)]
      have hrest_z : ∑ w ∈ Finset.univ.erase w₀,
          ((∑ x₀ : Fin (2 ^ (4 * m)), ∑ j : Fin (N.len w + 1),
              rayleigh (spinDot n (N.connLeft w j) (N.connRight w j)) (χ x₀)) -
           ∑ j : Fin (N.len w + 1), rayleigh (spinDot n (N.connLeft w j) (N.connRight w j)) v) = 0 := by
        refine Finset.sum_eq_zero fun w hw => ?_
        have hne_w : w ≠ w₀ := Finset.ne_of_mem_erase hw
        rw [Finset.sum_comm, sub_eq_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine hdisj_bond _ _ (N.conn_ne w j) (fun i => ?_) (fun i => ?_)
        · unfold connLeft; split_ifs
          · exact (N.leftEnd_ne_dSite w _ _).symm
          · exact N.dSite_ne (δ₁ := ⟨w₀, _⟩) (s₁ := _) (δ₂ := ⟨w, _⟩) (s₂ := 3)
              (by intro h; exact hne_w (congrArg (fun p : N.DIdx × Fin 4 => p.1.1) h).symm)
        · unfold connRight; split_ifs
          · exact N.dSite_ne (δ₁ := ⟨w₀, _⟩) (s₁ := _) (δ₂ := ⟨w, _⟩) (s₂ := 2)
              (by intro h; exact hne_w (congrArg (fun p : N.DIdx × Fin 4 => p.1.1) h).symm)
          · exact (N.rightEnd_ne_dSite w _ _).symm
      rw [hrest_z, add_zero]
      have hw0_z : ∑ x₀ : Fin (2 ^ (4 * m)), ∑ j : Fin (N.len w₀ + 1),
          rayleigh (spinDot n (N.connLeft w₀ j) (N.connRight w₀ j)) (χ x₀) = 0 :=
        Finset.sum_eq_zero fun x₀ _ => Finset.sum_eq_zero fun j _ => hχ_wire_conn x₀ j
      rw [hw0_z, zero_sub]
      have hsum_lb : ∑ j : Fin (m + 1), (-(3 : ℝ) / 4 * normSq v) ≤
          ∑ j : Fin (m + 1), rayleigh (spinDot n (N.connLeft w₀ j) (N.connRight w₀ j)) v :=
        Finset.sum_le_sum fun j _ => hv_wire_conn j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one] at hsum_lb
      linarith
    -- Diamonds on all wires `w ≠ w₀` match identically; diamonds on `w₀` drop by `-m * normSq v`!
    have hdiam_diff : (∑ x₀ : Fin (2 ^ (4 * m)), ∑ δ : N.DIdx, rayleigh (N.diamondHam δ) (χ x₀)) -
        (∑ δ : N.DIdx, rayleigh (N.diamondHam δ) v) = -(m : ℝ) * normSq v := by
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      rw [Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)]
      have hrest_z : ∑ w ∈ Finset.univ.erase w₀, ∑ d : Fin (N.len w),
          ((∑ x₀ : Fin (2 ^ (4 * m)), rayleigh (N.diamondHam ⟨w, d⟩) (χ x₀)) -
            rayleigh (N.diamondHam ⟨w, d⟩) v) = 0 := by
        refine Finset.sum_eq_zero fun w hw => Finset.sum_eq_zero fun d _ => ?_
        have hne_w : w ≠ w₀ := Finset.ne_of_mem_erase hw
        rw [sub_eq_zero]
        have hadd5 : ∀ u : Fin (2 ^ n) → ℂ, rayleigh (N.diamondHam ⟨w, d⟩) u =
            rayleigh (spinDot n (N.diagA w d) (N.diagB w d)) u +
            rayleigh (spinDot n (N.diagA w d) (N.tipC w d)) u +
            rayleigh (spinDot n (N.diagB w d) (N.tipC w d)) u +
            rayleigh (spinDot n (N.diagA w d) (N.tipD w d)) u +
            rayleigh (spinDot n (N.diagB w d) (N.tipD w d)) u := fun u => by
          unfold diamondHam rayleigh; simp only [add_mulVec, dotProduct_add, Complex.add_re]
        simp_rw [hadd5, Finset.sum_add_distrib]
        have hb : ∀ s₁ s₂ : Fin 4, s₁ ≠ s₂ →
            ∑ x₀, rayleigh (spinDot n (N.dSite ⟨w, d⟩ s₁) (N.dSite ⟨w, d⟩ s₂)) (χ x₀) =
              rayleigh (spinDot n (N.dSite ⟨w, d⟩ s₁) (N.dSite ⟨w, d⟩ s₂)) v := fun s₁ s₂ hs =>
          hdisj_bond _ _ (N.dSite_ne (by simp [hs]))
            (fun i => N.dSite_ne (δ₁ := ⟨w₀, _⟩) (s₁ := _) (δ₂ := ⟨w, d⟩) (s₂ := s₁)
              (by intro h; exact hne_w (congrArg (fun p : N.DIdx × Fin 4 => p.1.1) h).symm))
            (fun i => N.dSite_ne (δ₁ := ⟨w₀, _⟩) (s₁ := _) (δ₂ := ⟨w, d⟩) (s₂ := s₂)
              (by intro h; exact hne_w (congrArg (fun p : N.DIdx × Fin 4 => p.1.1) h).symm))
        have hb01 : ∑ x₀, rayleigh (spinDot n (N.diagA w d) (N.diagB w d)) (χ x₀) =
            rayleigh (spinDot n (N.diagA w d) (N.diagB w d)) v := hb 0 1 (by decide)
        have hb02 : ∑ x₀, rayleigh (spinDot n (N.diagA w d) (N.tipC w d)) (χ x₀) =
            rayleigh (spinDot n (N.diagA w d) (N.tipC w d)) v := hb 0 2 (by decide)
        have hb12 : ∑ x₀, rayleigh (spinDot n (N.diagB w d) (N.tipC w d)) (χ x₀) =
            rayleigh (spinDot n (N.diagB w d) (N.tipC w d)) v := hb 1 2 (by decide)
        have hb03 : ∑ x₀, rayleigh (spinDot n (N.diagA w d) (N.tipD w d)) (χ x₀) =
            rayleigh (spinDot n (N.diagA w d) (N.tipD w d)) v := hb 0 3 (by decide)
        have hb13 : ∑ x₀, rayleigh (spinDot n (N.diagB w d) (N.tipD w d)) (χ x₀) =
            rayleigh (spinDot n (N.diagB w d) (N.tipD w d)) v := hb 1 3 (by decide)
        rw [hb01, hb02, hb12, hb03, hb13]
      rw [hrest_z, add_zero]
      have hw0_eq : ∀ d : Fin m,
          (∑ x₀ : Fin (2 ^ (4 * m)), rayleigh (N.diamondHam ⟨w₀, d⟩) (χ x₀)) -
            rayleigh (N.diamondHam ⟨w₀, d⟩) v = -normSq v := fun d => by
        simp_rw [hχ_wire_diam _ d, ← Finset.mul_sum, hns_sum, hv_wire_diam d]
        ring
      simp_rw [hw0_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    have hneg : (3 : ℝ) / 4 * ((m : ℝ) + 1) * normSq v - (m : ℝ) * normSq v < 0 := by nlinarith
    linarith
  -- (6) Pigeonhole over `x₀` + rescale to `normSq v`!
  have hlt_weighted : ∑ x₀ : Fin (2 ^ (4 * m)), rayleigh N.ham (χ x₀) <
      ∑ x₀ : Fin (2 ^ (4 * m)), (rayleigh N.ham v / normSq v) * normSq (χ x₀) := by
    rw [← Finset.mul_sum, hns_sum, div_mul_cancel₀ _ hv.ne']
    exact hsum_lt
  obtain ⟨x₀, _, hx₀_lt⟩ := Finset.exists_lt_of_sum_lt hlt_weighted
  have hx₀_pos : 0 < normSq (χ x₀) := by
    have hnn := normSq_nonneg (χ x₀)
    by_contra hle
    have hz : normSq (χ x₀) = 0 := le_antisymm (not_lt.mp hle) hnn
    have hχz : χ x₀ = 0 := by
      ext s
      have hle_s : Complex.normSq (χ x₀ s) ≤ ∑ y, Complex.normSq (χ x₀ y) :=
        Finset.single_le_sum (fun y _ => Complex.normSq_nonneg _) (Finset.mem_univ s)
      exact Complex.normSq_eq_zero.mp (le_antisymm (hle_s.trans_eq hz) (Complex.normSq_nonneg _))
    rw [hχz] at hx₀_lt
    simp [rayleigh, normSq] at hx₀_lt
  obtain ⟨hns_w, hray_w, hsw_w⟩ := exists_rescale_normSq N.ham (χ x₀) hx₀_pos (normSq v) hv
  refine ⟨((Real.sqrt (normSq v / normSq (χ x₀)) : ℝ) : ℂ) • χ x₀, hns_w, ?_, fun δ => ?_⟩
  · rw [hray_w]
    have hmul := mul_lt_mul_of_pos_left hx₀_lt (div_pos hv hx₀_pos)
    have hsimp : normSq v / normSq (χ x₀) * (rayleigh N.ham v / normSq v * normSq (χ x₀)) = rayleigh N.ham v := by
      field_simp [hv.ne', hx₀_pos.ne']
    linarith
  · exact hsw_w _ _ _ (hχ_sec x₀ δ)

/-! ### 6D. Drop Lemma C: Adjacent Inactive–Active Pair -/

/-- Split 9 bits into low 5 bits (`A₁, B₁, C₁, D₁, v_ext`) and high 4 bits (`A₂, B₂, C₂, D₂`). -/
private def split9 : Fin (2 ^ 9) ≃ Fin (2 ^ 5) × Fin (2 ^ 4) where
  toFun s := (⟨s.val % 32, by have := s.isLt; omega⟩, ⟨s.val / 32, by have := s.isLt; omega⟩)
  invFun p := ⟨p.1.val + 32 * p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  left_inv s := by apply Fin.ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨a, b⟩; have ha := a.isLt; have hb := b.isLt
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

/-- Split 8 bits into low 4 bits (`A₁, B₁, C₁, D₁`) and high 4 bits (`A₂, B₂, C₂, D₂`). -/
private def split8 : Fin (2 ^ 8) ≃ Fin (2 ^ 4) × Fin (2 ^ 4) where
  toFun s := (⟨s.val % 16, by have := s.isLt; omega⟩, ⟨s.val / 16, by have := s.isLt; omega⟩)
  invFun p := ⟨p.1.val + 16 * p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  left_inv s := by apply Fin.ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨a, b⟩; have ha := a.isLt; have hb := b.isLt
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

/-- Split 4 bits `(A₁, B₁, C₁, D₁)` into `(A₁, B₁, D₁) : Fin (2 ^ 3)` and `C₁ : Fin 2` (bit 2). -/
private def split4C : Fin (2 ^ 4) ≃ Fin (2 ^ 3) × Fin 2 where
  toFun x := (⟨x.val % 4 + 4 * (x.val / 8), by have := x.isLt; omega⟩,
              ⟨(x.val / 4) % 2, by omega⟩)
  invFun p := ⟨p.1.val % 4 + 4 * p.2.val + 8 * (p.1.val / 4),
              by have := p.1.isLt; have := p.2.isLt; omega⟩
  left_inv x := by apply Fin.ext; dsimp; have := x.isLt; omega
  right_inv p := by
    rcases p with ⟨a, u⟩; have ha := a.isLt; have hu := u.isLt
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

private lemma split9_symm_testBit_lt5 (y₅ : Fin (2 ^ 5)) (y₄ : Fin (2 ^ 4)) (k : Fin 5) :
    (split9.symm (y₅, y₄)).val.testBit k.val = y₅.val.testBit k.val := by
  have hk := k.isLt
  simp only [split9, Equiv.coe_fn_symm_mk, Nat.testBit_eq_decide_div_mod_eq]
  have h32 : (32 : ℕ) = 2 ^ k.val * 2 ^ (5 - k.val) := by
    rw [← pow_add, show k.val + (5 - k.val) = 5 by omega]; norm_num
  have hdiv : (y₅.val + 32 * y₄.val) / 2 ^ k.val = y₅.val / 2 ^ k.val + 2 ^ (5 - k.val) * y₄.val := by
    have hadd : y₅.val + 32 * y₄.val = y₅.val + 2 ^ k.val * (2 ^ (5 - k.val) * y₄.val) := by
      rw [← mul_assoc, ← h32]
    rw [hadd, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  rw [hdiv]
  rcases dvd_pow_self 2 (by omega : 5 - k.val ≠ 0) with ⟨q, hq⟩
  rw [hq, mul_assoc, Nat.add_mul_mod_self_left]

private lemma split9_symm_testBit_ge5 (y₅ : Fin (2 ^ 5)) (y₄ : Fin (2 ^ 4)) (k : Fin 4) :
    (split9.symm (y₅, y₄)).val.testBit (5 + k.val) = y₄.val.testBit k.val := by
  simp only [split9, Equiv.coe_fn_symm_mk, Nat.testBit_eq_decide_div_mod_eq, pow_add]
  have hdiv : (y₅.val + 32 * y₄.val) / (2 ^ 5 * 2 ^ k.val) = y₄.val / 2 ^ k.val := by
    rw [← Nat.div_div_eq_div_mul]
    have h5 : (y₅.val + 32 * y₄.val) / 2 ^ 5 = y₄.val := by have := y₅.isLt; omega
    rw [h5]
  rw [hdiv]

private lemma split8_symm_testBit_lt4 (y₁ y₂ : Fin (2 ^ 4)) (k : Fin 4) :
    (split8.symm (y₁, y₂)).val.testBit k.val = y₁.val.testBit k.val := by
  have hk := k.isLt
  simp only [split8, Equiv.coe_fn_symm_mk, Nat.testBit_eq_decide_div_mod_eq]
  have h16 : (16 : ℕ) = 2 ^ k.val * 2 ^ (4 - k.val) := by
    rw [← pow_add, show k.val + (4 - k.val) = 4 by omega]; norm_num
  have hdiv : (y₁.val + 16 * y₂.val) / 2 ^ k.val = y₁.val / 2 ^ k.val + 2 ^ (4 - k.val) * y₂.val := by
    have hadd : y₁.val + 16 * y₂.val = y₁.val + 2 ^ k.val * (2 ^ (4 - k.val) * y₂.val) := by
      rw [← mul_assoc, ← h16]
    rw [hadd, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  rw [hdiv]
  rcases dvd_pow_self 2 (by omega : 4 - k.val ≠ 0) with ⟨q, hq⟩
  rw [hq, mul_assoc, Nat.add_mul_mod_self_left]

private lemma split8_symm_testBit_ge4 (y₁ y₂ : Fin (2 ^ 4)) (k : Fin 4) :
    (split8.symm (y₁, y₂)).val.testBit (4 + k.val) = y₂.val.testBit k.val := by
  simp only [split8, Equiv.coe_fn_symm_mk, Nat.testBit_eq_decide_div_mod_eq, pow_add]
  have hdiv : (y₁.val + 16 * y₂.val) / (2 ^ 4 * 2 ^ k.val) = y₂.val / 2 ^ k.val := by
    rw [← Nat.div_div_eq_div_mul]
    have h4 : (y₁.val + 16 * y₂.val) / 2 ^ 4 = y₂.val := by have := y₁.isLt; omega
    rw [h4]
  rw [hdiv]

private lemma split9_bitSwap_lt5 (i j : Fin 5) (y₅ : Fin (2 ^ 5)) (y₄ : Fin (2 ^ 4)) :
    bitSwap 9 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (split9.symm (y₅, y₄)) =
      split9.symm (bitSwap 5 i j y₅, y₄) := by
  apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk5 : k < 5
  · rw [split9_symm_testBit_lt5 (bitSwap 5 i j y₅) y₄ ⟨k, hk5⟩, bitSwap_testBit, bitSwap_testBit]
    split_ifs
    · exact split9_symm_testBit_lt5 y₅ y₄ j
    · exact split9_symm_testBit_lt5 y₅ y₄ i
    · exact split9_symm_testBit_lt5 y₅ y₄ ⟨k, hk5⟩
  · by_cases hk9 : k < 9
    · have hk4 : k - 5 < 4 := by omega
      have hkeq : k = 5 + (k - 5) := by omega
      have hki : k ≠ i.val := by omega
      have hkj : k ≠ j.val := by omega
      rw [bitSwap_testBit, ite_eq_right hki, ite_eq_right hkj, hkeq,
        split9_symm_testBit_ge5 _ _ ⟨k - 5, hk4⟩, split9_symm_testBit_ge5 _ _ ⟨k - 5, hk4⟩]
    · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitSwap 9 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (split9.symm (y₅, y₄))).isLt
        (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hk9)))
      have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (split9.symm (bitSwap 5 i j y₅, y₄)).isLt
        (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hk9)))
      rw [h1, h2]

private lemma bitSwap5_42_split4C (a : Fin (2 ^ 3)) (u b_v : Fin 2) :
    bitSwap 5 ⟨4, by decide⟩ ⟨2, by decide⟩ (combine41 (split4C.symm (a, u), b_v)) =
      combine41 (split4C.symm (a, b_v), u) := by
  revert a u b_v; decide

private lemma rayleigh_spinDot9_split_left {i j : Fin 5} (hij : i ≠ j)
    (φ₅ : Fin (2 ^ 5) → ℂ) :
    rayleigh (spinDot 9 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
      (fun s₉ => φ₅ (split9 s₉).1 * cellSinglet4 (split9 s₉).2) =
    rayleigh (spinDot 5 i j) φ₅ := by
  have hij9 : (⟨i.val, by omega⟩ : Fin 9) ≠ ⟨j.val, by omega⟩ := fun h =>
    hij (Fin.ext (by simpa using congrArg Fin.val h))
  rw [rayleigh_spinDot_eq_swap 9 hij9, rayleigh_spinDot_eq_swap 5 hij]
  have hns : normSq (fun s₉ => φ₅ (split9 s₉).1 * cellSinglet4 (split9 s₉).2) = normSq φ₅ := by
    unfold normSq
    rw [← Equiv.sum_comp split9.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₅ _ => ?_
    simp only [Equiv.apply_symm_apply, map_mul, ← Finset.mul_sum]
    have h1 : ∑ y₄ : Fin (2 ^ 4), Complex.normSq (cellSinglet4 y₄) = 1 := cellSinglet4_normSq
    rw [h1, mul_one]
  have hsw : star (fun s₉ => φ₅ (split9 s₉).1 * cellSinglet4 (split9 s₉).2) ⬝ᵥ
      (swapOp 9 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ *ᵥ
        (fun s₉ => φ₅ (split9 s₉).1 * cellSinglet4 (split9 s₉).2)) =
      star φ₅ ⬝ᵥ (swapOp 5 i j *ᵥ φ₅) := by
    simp only [dotProduct, Pi.star_apply, swapOp_mulVec_apply]
    rw [← Equiv.sum_comp split9.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₅ _ => ?_
    have hterm : ∀ y₄ : Fin (2 ^ 4),
        star (φ₅ (split9 (split9.symm (y₅, y₄))).1 * cellSinglet4 (split9 (split9.symm (y₅, y₄))).2) *
          (φ₅ (split9 (bitSwap 9 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (split9.symm (y₅, y₄)))).1 *
           cellSinglet4 (split9 (bitSwap 9 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (split9.symm (y₅, y₄)))).2) =
        (star (φ₅ y₅) * φ₅ (bitSwap 5 i j y₅)) * (star (cellSinglet4 y₄) * cellSinglet4 y₄) := fun y₄ => by
      rw [split9_bitSwap_lt5, Equiv.apply_symm_apply, Equiv.apply_symm_apply, star_mul]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have h1 : ∑ y₄ : Fin (2 ^ 4), star (cellSinglet4 y₄) * cellSinglet4 y₄ = 1 := by
      have hdot : star cellSinglet4 ⬝ᵥ cellSinglet4 =
          ∑ y₄ : Fin (2 ^ 4), star (cellSinglet4 y₄) * cellSinglet4 y₄ := rfl
      rw [← hdot]
      apply Complex.ext
      · rw [normSq_eq_dotProduct_re, cellSinglet4_normSq]; simp
      · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.one_im]
        refine Finset.sum_eq_zero fun y₄ _ => ?_
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_im]
    rw [h1, mul_one]
  rw [hns, hsw]

/-- Index embedding `Fin 8 → Fin 9` dropping index `4` (`v_ext`). -/
private def drop4Idx (i : Fin 8) : Fin 9 :=
  if h : i.val < 4 then ⟨i.val, by omega⟩ else ⟨i.val + 1, by have := i.isLt; omega⟩

private lemma drop4Idx_inj : Function.Injective drop4Idx := by
  intro i j hij
  unfold drop4Idx at hij
  split_ifs at hij with hi hj hj <;> exact Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)

private lemma drop4Idx_ne4 (i : Fin 8) : drop4Idx i ≠ ⟨4, by decide⟩ := by
  unfold drop4Idx; split_ifs <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega

/-- Equivalence `RestBits (q₉ ∘ drop4Idx) ≃ Fin 2 × RestBits q₉` extracting bit `q₉ 4`. -/
private def rest8Equiv {n : ℕ} {q₉ : Fin 9 → Fin n} (hq₉ : Function.Injective q₉) :
    RestBits (fun i : Fin 8 => q₉ (drop4Idx i)) ≃ Fin 2 × RestBits q₉ where
  toFun r₈ := (bitFin r₈.1 (q₉ ⟨4, by decide⟩), clearBits q₉ r₈.1)
  invFun p :=
    ⟨⟨bitsToNat n (fun j =>
        if j = (q₉ ⟨4, by decide⟩).val then (p.1.val == 1) else p.2.1.val.testBit j),
      bitsToNat_lt _ _⟩,
     fun i => by
       rw [bitsToNat_testBit, ite_eq_left (q₉ (drop4Idx i)).isLt]
       have hne : (q₉ (drop4Idx i)).val ≠ (q₉ ⟨4, by decide⟩).val := fun h =>
         drop4Idx_ne4 i (hq₉ (Fin.ext h))
       rw [ite_eq_right hne, p.2.2 (drop4Idx i)]⟩
  left_inv r₈ := by
    apply Subtype.ext; apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
    rw [bitsToNat_testBit]
    by_cases hk : k < n
    · rw [ite_eq_left hk]
      by_cases h4 : k = (q₉ ⟨4, by decide⟩).val
      · subst h4; rw [ite_eq_left rfl]; unfold bitFin
        change ((if r₈.1.val.testBit (q₉ ⟨4, by decide⟩).val = true then (1 : Fin 2) else 0).val == 1) =
          r₈.1.val.testBit (q₉ ⟨4, by decide⟩).val
        cases r₈.1.val.testBit (q₉ ⟨4, by decide⟩).val <;> rfl
      · rw [ite_eq_right h4]
        by_cases hex : ∃ i : Fin 9, (q₉ i).val = k
        · rcases hex with ⟨i, rfl⟩
          have hi4 : i ≠ ⟨4, by decide⟩ := fun h => h4 (by rw [h])
          have hmem8 : ∃ j : Fin 8, drop4Idx j = i := by
            by_cases hlt : i.val < 4
            · exact ⟨⟨i.val, by omega⟩, by unfold drop4Idx; rw [dite_eq_left hlt]⟩
            · exact ⟨⟨i.val - 1, by have := i.isLt; omega⟩, by
                unfold drop4Idx
                have hge : ¬ i.val - 1 < 4 := by have := Fin.val_ne_of_ne hi4; dsimp at this; omega
                rw [dite_eq_right hge]; exact Fin.ext (by dsimp; omega)⟩
          rcases hmem8 with ⟨j, rfl⟩
          rw [(clearBits q₉ r₈.1).2 (drop4Idx j), r₈.2 j]
        · have hout : ∀ i : Fin 9, (q₉ i).val ≠ k := fun i hi => hex ⟨i, hi⟩
          rw [clearBits_testBit_out q₉ r₈.1 k hk hout]
    · rw [ite_eq_right hk]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le r₈.1.isLt (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hk)))
  right_inv p := by
    rcases p with ⟨b, r₉⟩
    apply Prod.ext
    · dsimp only [bitFin]
      rw [bitsToNat_testBit, ite_eq_left (q₉ ⟨4, by decide⟩).isLt, ite_eq_left rfl]
      rcases b with ⟨bv, hbv⟩; interval_cases bv <;> simp
    · apply Subtype.ext; apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
      by_cases hk : k < n
      · by_cases hex : ∃ i : Fin 9, (q₉ i).val = k
        · rcases hex with ⟨i, rfl⟩
          rw [(clearBits q₉ _).2 i, r₉.2 i]
        · have hout : ∀ i : Fin 9, (q₉ i).val ≠ k := fun i hi => hex ⟨i, hi⟩
          rw [clearBits_testBit_out q₉ _ k hk hout, bitsToNat_testBit, ite_eq_left hk,
            ite_eq_right (hout ⟨4, by decide⟩).symm]
      · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le
          (clearBits q₉ ⟨bitsToNat n (fun j => if j = (q₉ ⟨4, by decide⟩).val then (b.val == 1) else r₉.1.val.testBit j), bitsToNat_lt _ _⟩).1.isLt
          (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hk)))
        have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le r₉.1.isLt
          (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hk)))
        rw [h1, h2]

private lemma rest8Equiv_symm_testBit {n : ℕ} {q₉ : Fin 9 → Fin n} (hq₉ : Function.Injective q₉)
    (b_v : Fin 2) (r₉ : RestBits q₉) (k : ℕ) (hk : k < n) :
    ((rest8Equiv hq₉).symm (b_v, r₉)).1.val.testBit k =
      if k = (q₉ ⟨4, by decide⟩).val then (b_v.val == 1) else r₉.1.val.testBit k := by
  change (bitsToNat n (fun j =>
    if j = (q₉ ⟨4, by decide⟩).val then (b_v.val == 1) else r₉.1.val.testBit j)).testBit k = _
  rw [bitsToNat_testBit, ite_eq_left hk]

private lemma insertBits_q8_eq_q9 {n : ℕ} {q₉ : Fin 9 → Fin n} (hq₉ : Function.Injective q₉)
    (y₁ y₂ : Fin (2 ^ 4)) (b_v : Fin 2) (r₉ : RestBits q₉) :
    insertBits (fun i : Fin 8 => q₉ (drop4Idx i))
      (split8.symm (y₁, y₂), (rest8Equiv hq₉).symm (b_v, r₉)) =
    insertBits q₉ (split9.symm (combine41 (y₁, b_v), y₂), r₉) := by
  let q₈ : Fin 8 → Fin n := fun i => q₉ (drop4Idx i)
  have hq₈ : Function.Injective q₈ := hq₉.comp drop4Idx_inj
  apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < n
  · by_cases hex9 : ∃ i : Fin 9, (q₉ i).val = k
    · rcases hex9 with ⟨i, rfl⟩
      rw [insertBits_testBit_in hq₉]
      by_cases hi4 : i.val < 4
      · let j : Fin 8 := ⟨i.val, by omega⟩
        have hj : q₈ j = q₉ i := by simp [q₈, drop4Idx, j, hi4]
        rw [← hj, insertBits_testBit_in hq₈, split8_symm_testBit_lt4 y₁ y₂ ⟨i.val, hi4⟩]
        have hi5 : i.val < 5 := by omega
        rw [split9_symm_testBit_lt5 _ _ ⟨i.val, hi5⟩]
        have hc := combine41_bitFin_lt4 y₁ b_v ⟨i.val, hi4⟩
        unfold bitFin at hc
        cases hA : (combine41 (y₁, b_v)).val.testBit i.val <;>
          cases hB : y₁.val.testBit i.val <;> simp_all
      · by_cases heq4 : i.val = 4
        · have hi_eq : i = ⟨4, by decide⟩ := Fin.ext heq4
          rw [hi_eq]
          have hout8 : ∀ j : Fin 8, (q₈ j).val ≠ (q₉ ⟨4, by decide⟩).val := fun j h =>
            drop4Idx_ne4 j (hq₉ (Fin.ext h))
          rw [insertBits_testBit_out q₈ _ _ _ (q₉ ⟨4, by decide⟩).isLt hout8,
            rest8Equiv_symm_testBit hq₉ b_v r₉ _ (q₉ ⟨4, by decide⟩).isLt, ite_eq_left rfl,
            split9_symm_testBit_lt5 _ _ ⟨4, by decide⟩]
          have hc := combine41_bitFin_4 y₁ b_v
          unfold bitFin at hc
          rcases b_v with ⟨bv, hbv⟩
          interval_cases bv <;> cases hA : (combine41 (y₁, _)).val.testBit 4 <;> simp_all
        · let j : Fin 8 := ⟨i.val - 1, by have := i.isLt; omega⟩
          have hge4 : ¬ j.val < 4 := by dsimp [j]; omega
          have hj : q₈ j = q₉ i := by
            simp only [q₈, drop4Idx, dite_eq_right hge4]
            exact congrArg q₉ (Fin.ext (by dsimp [j]; omega))
          rw [← hj, insertBits_testBit_in hq₈]
          have hj_eq : j.val = 4 + (i.val - 5) := by dsimp [j]; omega
          have hi_eq : i.val = 5 + (i.val - 5) := by omega
          have hlt4 : i.val - 5 < 4 := by have := i.isLt; omega
          have hge8 := split8_symm_testBit_ge4 y₁ y₂ ⟨i.val - 5, hlt4⟩
          have hge9 := split9_symm_testBit_ge5 (combine41 (y₁, b_v)) y₂ ⟨i.val - 5, hlt4⟩
          rw [← hj_eq] at hge8
          rw [← hi_eq] at hge9
          rw [hge8, hge9]
    · have hout9 : ∀ i : Fin 9, (q₉ i).val ≠ k := fun i hi => hex9 ⟨i, hi⟩
      have hout8 : ∀ j : Fin 8, (q₈ j).val ≠ k := fun j hj => hout9 (drop4Idx j) hj
      rw [insertBits_testBit_out q₈ _ _ k hk hout8, insertBits_testBit_out q₉ _ _ k hk hout9,
        rest8Equiv_symm_testBit hq₉ b_v r₉ k hk, ite_eq_right (hout9 ⟨4, by decide⟩).symm]
  · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (insertBits q₈ (split8.symm (y₁, y₂), (rest8Equiv hq₉).symm (b_v, r₉))).isLt
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hk)))
    have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (insertBits q₉ (split9.symm (combine41 (y₁, b_v), y₂), r₉)).isLt
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hk)))
    rw [h1, h2]

/-- Core orientation-free local ensemble for Drop Lemma C on 10 distinct sites
    `(A₁, B₁, C₁, D₁, v_ext, A₂, B₂, C₂, D₂)` (`q₉`) and `w_ext`. -/
private lemma adjacent_pair_ensemble {n : ℕ}
    {q₉ : Fin 9 → Fin n} (hq₉ : Function.Injective q₉)
    (w_ext : Fin n) (hw_ext : ∀ i : Fin 9, q₉ i ≠ w_ext)
    (v : Fin (2 ^ n) → ℂ) :
    ∃ (ι : Type) (_ : Fintype ι) (v₁ : Fin (2 ^ 5) → ℂ) (χ : ι → Fin (2 ^ n) → ℂ),
      rayleigh H1Op v₁ < -(4403 : ℝ) / 2000 ∧
      (∑ idx, normSq (χ idx) = 6 * normSq v) ∧
      (∀ (u w : Fin n), u ≠ w → (∀ i : Fin 8, q₉ (drop4Idx i) ≠ u) → (∀ i : Fin 8, q₉ (drop4Idx i) ≠ w) →
        ∑ idx, rayleigh (spinDot n u w) (χ idx) = 6 * rayleigh (spinDot n u w) v) ∧
      (∑ idx, rayleigh (spinDot n (q₉ 0) (q₉ 2) + spinDot n (q₉ 1) (q₉ 2) +
          spinDot n (q₉ 0) (q₉ 3) + spinDot n (q₉ 1) (q₉ 3) + spinDot n (q₉ 4) (q₉ 2)) (χ idx) -
        6 * rayleigh (spinDot n (q₉ 4) (q₉ 2)) v ≤
        6 * (rayleigh H1Op v₁ + 3 / 4) * normSq v) ∧
      (∀ idx, swapOp n (q₉ 0) (q₉ 1) *ᵥ χ idx = χ idx) ∧
      (∀ idx, swapOp n (q₉ 5) (q₉ 6) *ᵥ χ idx = χ idx) ∧
      (∀ idx, rayleigh (spinDot n (q₉ 5) (q₉ 6) + spinDot n (q₉ 5) (q₉ 7) +
          spinDot n (q₉ 6) (q₉ 7) + spinDot n (q₉ 5) (q₉ 8) + spinDot n (q₉ 6) (q₉ 8)) (χ idx) =
        -(7 : ℝ) / 4 * normSq (χ idx)) ∧
      (∀ idx, rayleigh (spinDot n (q₉ 3) (q₉ 7)) (χ idx) = 0) ∧
      (∀ idx, rayleigh (spinDot n (q₉ 8) w_ext) (χ idx) = 0) ∧
      (∀ idx (c d : Fin n) (s : ℂ), (∀ i : Fin 9, q₉ i ≠ c) → (∀ i : Fin 9, q₉ i ≠ d) →
        swapOp n c d *ᵥ v = s • v → swapOp n c d *ᵥ χ idx = s • χ idx) := by
  obtain ⟨v₁, hv₁_ns, hv₁_trip, hv₁_lt⟩ := exists_H1_triplet_vec
  let q₈ : Fin 8 → Fin n := fun i => q₉ (drop4Idx i)
  have hq₈ : Function.Injective q₈ := hq₉.comp drop4Idx_inj
  let q₂ : Fin 4 → Fin n := fun s => q₉ ⟨5 + s.val, by have := s.isLt; omega⟩
  have hq₂ : Function.Injective q₂ := fun a b h =>
    Fin.ext (by have := congrArg Fin.val (hq₉ h); dsimp at this; omega)
  let Mslice : RestBits q₉ → Fin (2 ^ 3) → Fin (2 ^ 4) → Fin 2 × Fin 2 → ℂ :=
    fun r a x₂ p => v (insertBits q₉ (split9.symm (combine41 (split4C.symm (a, p.2), p.1), x₂), r))
  let χ : (Fin 4 × Fin 3) × Fin (2 ^ 3) × Fin (2 ^ 4) → Fin (2 ^ n) → ℂ := fun idx s =>
    let p9 := split9 (extractBits q₉ s)
    singContract (g12Pow idx.1 5 *ᵥ v₁) (Mslice (clearBits q₉ s) idx.2.1 idx.2.2) p9.1 * cellSinglet4 p9.2
  have hχ_q9 : ∀ (idx : (Fin 4 × Fin 3) × Fin (2 ^ 3) × Fin (2 ^ 4))
      (y₅ : Fin (2 ^ 5)) (y₄ : Fin (2 ^ 4)) (r : RestBits q₉),
      χ idx (insertBits q₉ (split9.symm (y₅, y₄), r)) =
        singContract (g12Pow idx.1 5 *ᵥ v₁) (Mslice r idx.2.1 idx.2.2) y₅ * cellSinglet4 y₄ := by
    intro idx y₅ y₄ r
    dsimp only [χ]
    rw [extractBits_insertBits hq₉, clearBits_insertBits hq₉, split9.apply_symm_apply]
  -- (1) Exact slice inner product equality on `q₈` with `c = 6`!
  have hinner : ∀ r₁ r₂ : RestBits q₈,
      ∑ idx, ∑ x₈ : Fin (2 ^ 8),
        star (χ idx (insertBits q₈ (x₈, r₁))) * χ idx (insertBits q₈ (x₈, r₂)) =
      ((6 : ℝ) : ℂ) * ∑ x₈ : Fin (2 ^ 8),
        star (v (insertBits q₈ (x₈, r₁))) * v (insertBits q₈ (x₈, r₂)) := by
    intro r₁ r₂
    obtain ⟨⟨b₁, r₁'⟩, hr₁⟩ := (rest8Equiv hq₉).symm.surjective r₁
    obtain ⟨⟨b₂, r₂'⟩, hr₂⟩ := (rest8Equiv hq₉).symm.surjective r₂
    rw [← hr₁, ← hr₂]
    have hcs1 : ∑ y₄ : Fin (2 ^ 4), star (cellSinglet4 y₄) * cellSinglet4 y₄ = 1 := by
      have hdot : star cellSinglet4 ⬝ᵥ cellSinglet4 =
          ∑ y₄ : Fin (2 ^ 4), star (cellSinglet4 y₄) * cellSinglet4 y₄ := rfl
      rw [← hdot]
      apply Complex.ext
      · rw [normSq_eq_dotProduct_re, cellSinglet4_normSq]; simp
      · simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.one_im]
        refine Finset.sum_eq_zero fun y₄ _ => ?_
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.ofReal_im]
    -- Expand LHS over `idx = (k, a, x₂)` and `x₈ = split8.symm (y₁, y₂)`!
    have hLHS : ∑ idx, ∑ x₈ : Fin (2 ^ 8),
        star (χ idx (insertBits q₈ (x₈, (rest8Equiv hq₉).symm (b₁, r₁')))) *
          χ idx (insertBits q₈ (x₈, (rest8Equiv hq₉).symm (b₂, r₂'))) =
        ∑ a : Fin (2 ^ 3), ∑ x₂ : Fin (2 ^ 4),
          (6 : ℂ) * (star (Mslice r₁' a x₂ (b₁, 0)) * Mslice r₂' a x₂ (b₂, 0) +
                     star (Mslice r₁' a x₂ (b₁, 1)) * Mslice r₂' a x₂ (b₂, 1)) := by
      have hsum_idx : ∀ f : (Fin 4 × Fin 3) × Fin (2 ^ 3) × Fin (2 ^ 4) → ℂ,
          ∑ idx, f idx = ∑ k : Fin 4 × Fin 3, ∑ a : Fin (2 ^ 3), ∑ x₂ : Fin (2 ^ 4), f (k, a, x₂) := fun f => by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => Fintype.sum_prod_type _
      rw [hsum_idx, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      have hinner_k : ∀ k : Fin 4 × Fin 3,
          ∑ x₈ : Fin (2 ^ 8),
            star (χ (k, a, x₂) (insertBits q₈ (x₈, (rest8Equiv hq₉).symm (b₁, r₁')))) *
              χ (k, a, x₂) (insertBits q₈ (x₈, (rest8Equiv hq₉).symm (b₂, r₂'))) =
          ∑ y₁ : Fin (2 ^ 4),
            star (singContract (g12Pow k 5 *ᵥ v₁) (Mslice r₁' a x₂) (combine41 (y₁, b₁))) *
              singContract (g12Pow k 5 *ᵥ v₁) (Mslice r₂' a x₂) (combine41 (y₁, b₂)) := fun k => by
        rw [← Equiv.sum_comp split8.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        have hterm : ∀ y₂ : Fin (2 ^ 4),
            star (χ (k, a, x₂) (insertBits q₈ (split8.symm (y₁, y₂), (rest8Equiv hq₉).symm (b₁, r₁')))) *
              χ (k, a, x₂) (insertBits q₈ (split8.symm (y₁, y₂), (rest8Equiv hq₉).symm (b₂, r₂'))) =
            (star (singContract (g12Pow k 5 *ᵥ v₁) (Mslice r₁' a x₂) (combine41 (y₁, b₁))) *
              singContract (g12Pow k 5 *ᵥ v₁) (Mslice r₂' a x₂) (combine41 (y₁, b₂))) *
            (star (cellSinglet4 y₂) * cellSinglet4 y₂) := fun y₂ => by
          rw [insertBits_q8_eq_q9 hq₉, insertBits_q8_eq_q9 hq₉, hχ_q9, hχ_q9, star_mul]
          ring
        simp_rw [hterm, ← Finset.mul_sum, hcs1, mul_one]
      simp_rw [hinner_k, singContract_combine41]
      exact singContract_inner_avg v₁ hv₁_ns (fun u => Mslice r₁' a x₂ (b₁, u))
        (fun u => Mslice r₂' a x₂ (b₂, u))
    rw [hLHS]
    -- Expand RHS over `x₈ = split8.symm (split4C.symm (a, u), x₂)`!
    have hRHS : ∑ x₈ : Fin (2 ^ 8),
        star (v (insertBits q₈ (x₈, (rest8Equiv hq₉).symm (b₁, r₁')))) *
          v (insertBits q₈ (x₈, (rest8Equiv hq₉).symm (b₂, r₂'))) =
        ∑ a : Fin (2 ^ 3), ∑ x₂ : Fin (2 ^ 4),
          (star (Mslice r₁' a x₂ (b₁, 0)) * Mslice r₂' a x₂ (b₂, 0) +
           star (Mslice r₁' a x₂ (b₁, 1)) * Mslice r₂' a x₂ (b₂, 1)) := by
      rw [← Equiv.sum_comp split8.symm, Fintype.sum_prod_type]
      rw [← Equiv.sum_comp split4C.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      simp only [Fin.sum_univ_two]
      rw [insertBits_q8_eq_q9 hq₉, insertBits_q8_eq_q9 hq₉,
        insertBits_q8_eq_q9 hq₉, insertBits_q8_eq_q9 hq₉]
    rw [hRHS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    simp
  -- (2) Total `normSq` conservation (`∑ idx, normSq (χ idx) = 6 * normSq v`):
  have hns_sum : ∑ idx, normSq (χ idx) = 6 * normSq v := by
    have hdot : ∑ idx, star (χ idx) ⬝ᵥ χ idx = ((6 : ℝ) : ℂ) * (star v ⬝ᵥ v) := by
      simp only [dotProduct, Pi.star_apply]
      have hre : ∀ f : Fin (2 ^ n) → ℂ,
          ∑ s : Fin (2 ^ n), star (f s) * f s =
            ∑ r : RestBits q₈, ∑ x₈ : Fin (2 ^ 8),
              star (f (insertBits q₈ (x₈, r))) * f (insertBits q₈ (x₈, r)) := fun f => by
        rw [← Equiv.sum_comp (bitSplitEquiv q₈ hq₈).symm]
        simp only [bitSplitEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
      simp_rw [hre]
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => hinner r r
    have hre := congrArg Complex.re hdot
    rw [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      normSq_eq_dotProduct_re] at hre
    simpa only [normSq_eq_dotProduct_re] using hre
  -- (3) Exterior bond preservation on `q₈` with `c = 6`:
  have hext : ∀ (u w : Fin n), u ≠ w → (∀ i : Fin 8, q₈ i ≠ u) → (∀ i : Fin 8, q₈ i ≠ w) →
      ∑ idx, rayleigh (spinDot n u w) (χ idx) = 6 * rayleigh (spinDot n u w) v :=
    fun u w huw hu hw => rayleigh_spinDot_eq_of_slice_inner hq₈ u w huw hu hw 6 v χ hinner
  -- (4) `H₁` averaged comparison bound via `singContract_H1_avg`!
  have hH1_bound :
      ∑ idx, rayleigh (spinDot n (q₉ 0) (q₉ 2) + spinDot n (q₉ 1) (q₉ 2) +
          spinDot n (q₉ 0) (q₉ 3) + spinDot n (q₉ 1) (q₉ 3) + spinDot n (q₉ 4) (q₉ 2)) (χ idx) -
        6 * rayleigh (spinDot n (q₉ 4) (q₉ 2)) v ≤
        6 * (rayleigh H1Op v₁ + 3 / 4) * normSq v := by
    have hχ_H1 : ∀ idx,
        rayleigh (spinDot n (q₉ 0) (q₉ 2) + spinDot n (q₉ 1) (q₉ 2) +
          spinDot n (q₉ 0) (q₉ 3) + spinDot n (q₉ 1) (q₉ 3) + spinDot n (q₉ 4) (q₉ 2)) (χ idx) =
        ∑ r : RestBits q₉, rayleigh H1Op (singContract (g12Pow idx.1 5 *ᵥ v₁) (Mslice r idx.2.1 idx.2.2)) := by
      intro idx
      have hadd : ∀ A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
          rayleigh (A + B) (χ idx) = rayleigh A (χ idx) + rayleigh B (χ idx) := fun A B => by
        unfold rayleigh; rw [add_mulVec, dotProduct_add, Complex.add_re]
      rw [hadd, hadd, hadd, hadd,
        rayleigh_spinDot_in hq₉ (by decide : (0 : Fin 9) ≠ 2),
        rayleigh_spinDot_in hq₉ (by decide : (1 : Fin 9) ≠ 2),
        rayleigh_spinDot_in hq₉ (by decide : (0 : Fin 9) ≠ 3),
        rayleigh_spinDot_in hq₉ (by decide : (1 : Fin 9) ≠ 3),
        rayleigh_spinDot_in hq₉ (by decide : (4 : Fin 9) ≠ 2)]
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hfun : (fun s₉ : Fin (2 ^ 9) => χ idx (insertBits q₉ (s₉, r))) =
          fun s₉ => singContract (g12Pow idx.1 5 *ᵥ v₁) (Mslice r idx.2.1 idx.2.2) (split9 s₉).1 *
            cellSinglet4 (split9 s₉).2 := by
        ext s₉
        obtain ⟨⟨y₅, y₄⟩, rfl⟩ := split9.symm.surjective s₉
        rw [hχ_q9, split9.apply_symm_apply]
      rw [hfun]
      have hrl : ∀ (i j : Fin 5) (hij : i ≠ j) (i9 j9 : Fin 9),
          i9.val = i.val → j9.val = j.val →
          rayleigh (spinDot 9 i9 j9)
            (fun s₉ => singContract (g12Pow idx.1 5 *ᵥ v₁) (Mslice r idx.2.1 idx.2.2) (split9 s₉).1 *
              cellSinglet4 (split9 s₉).2) =
          rayleigh (spinDot 5 i j) (singContract (g12Pow idx.1 5 *ᵥ v₁) (Mslice r idx.2.1 idx.2.2)) := by
        intro i j hij i9 j9 hi hj
        have hi9 : i9 = ⟨i.val, by omega⟩ := Fin.ext hi
        have hj9 : j9 = ⟨j.val, by omega⟩ := Fin.ext hj
        rw [hi9, hj9]
        exact rayleigh_spinDot9_split_left hij _
      rw [hrl ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) 0 2 rfl rfl,
        hrl ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) 1 2 rfl rfl,
        hrl ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide) 0 3 rfl rfl,
        hrl ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide) 1 3 rfl rfl,
        hrl ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide) 4 2 rfl rfl]
      unfold H1Op rayleigh; simp only [add_mulVec, dotProduct_add, Complex.add_re]
    have hM_ns : ∑ r : RestBits q₉, ∑ a : Fin (2 ^ 3), ∑ x₂ : Fin (2 ^ 4),
        normSqG (Mslice r a x₂) = normSq v := by
      rw [normSq_bitSplit q₉ hq₉ v]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold normSq normSqG
      rw [← Equiv.sum_comp split9.symm, Fintype.sum_prod_type]
      rw [← Equiv.sum_comp combine41, Fintype.sum_prod_type]
      rw [← Equiv.sum_comp split4C.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      trans (∑ x₂ : Fin (2 ^ 4), ∑ u : Fin 2, ∑ b_v : Fin 2,
          Complex.normSq (Mslice r a x₂ (b_v, u)))
      · refine Finset.sum_congr rfl fun x₂ _ => by rw [Fintype.sum_prod_type, Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    have hM_sd : ∑ r : RestBits q₉, ∑ a : Fin (2 ^ 3), ∑ x₂ : Fin (2 ^ 4),
        rayleighG spinDot2x2 (Mslice r a x₂) = rayleigh (spinDot n (q₉ 4) (q₉ 2)) v := by
      rw [rayleigh_spinDot_in hq₉ (by decide : (4 : Fin 9) ≠ 2)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [rayleigh_spinDot_eq_swap 9 (by decide : (4 : Fin 9) ≠ 2)]
      have hsd2_eq : ∀ a x₂, rayleighG spinDot2x2 (Mslice r a x₂) =
          (2 * (star (Mslice r a x₂) ⬝ᵥ (swap2x2 *ᵥ Mslice r a x₂)).re - normSqG (Mslice r a x₂)) / 4 := by
        intro a x₂
        unfold rayleighG spinDot2x2
        rw [Matrix.smul_mulVec, sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_smul,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hre4 : ∀ z : ℂ, ((4 : ℂ)⁻¹ * z).re = z.re / 4 := fun z => by simp [Complex.mul_re]; ring
        have hre2 : ∀ z : ℂ, ((2 : ℂ) * z).re = 2 * z.re := fun z => by simp [Complex.mul_re]
        rw [hre4, Complex.sub_re, hre2, normSqG_eq_dotProduct_re]
      simp_rw [hsd2_eq, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hns_r : ∑ a : Fin (2 ^ 3), ∑ x₂ : Fin (2 ^ 4), normSqG (Mslice r a x₂) =
          normSq (fun s₉ : Fin (2 ^ 9) => v (insertBits q₉ (s₉, r))) := by
        unfold normSq normSqG
        rw [← Equiv.sum_comp split9.symm, Fintype.sum_prod_type]
        rw [← Equiv.sum_comp combine41, Fintype.sum_prod_type]
        rw [← Equiv.sum_comp split4C.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        trans (∑ x₂ : Fin (2 ^ 4), ∑ u : Fin 2, ∑ b_v : Fin 2,
            Complex.normSq (Mslice r a x₂ (b_v, u)))
        · refine Finset.sum_congr rfl fun x₂ _ => by rw [Fintype.sum_prod_type, Finset.sum_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      have hsw_r : ∑ a : Fin (2 ^ 3), ∑ x₂ : Fin (2 ^ 4),
          star (Mslice r a x₂) ⬝ᵥ (swap2x2 *ᵥ Mslice r a x₂) =
          star (fun s₉ : Fin (2 ^ 9) => v (insertBits q₉ (s₉, r))) ⬝ᵥ
            (swapOp 9 4 2 *ᵥ (fun s₉ : Fin (2 ^ 9) => v (insertBits q₉ (s₉, r)))) := by
        have hsw2 : ∀ (M : Fin 2 × Fin 2 → ℂ) (p : Fin 2 × Fin 2), (swap2x2 *ᵥ M) p = M (p.2, p.1) := by
          intro M ⟨b_v, u⟩
          simp only [mulVec, dotProduct, swap2x2, Matrix.of_apply, ite_mul, one_mul, zero_mul]
          rw [Finset.sum_eq_single (u, b_v)]
          · simp
          · intro q _ hq; rw [ite_eq_right (fun h => hq (Prod.ext h.2.symm h.1.symm))]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp only [dotProduct, Pi.star_apply, hsw2, swapOp_mulVec_apply]
        rw [← Equiv.sum_comp split9.symm, Fintype.sum_prod_type]
        rw [← Equiv.sum_comp combine41, Fintype.sum_prod_type]
        rw [← Equiv.sum_comp split4C.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        trans (∑ x₂ : Fin (2 ^ 4), ∑ u : Fin 2, ∑ b_v : Fin 2,
            star (Mslice r a x₂ (b_v, u)) * Mslice r a x₂ (u, b_v))
        · refine Finset.sum_congr rfl fun x₂ _ => by rw [Fintype.sum_prod_type, Finset.sum_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b_v _ => Finset.sum_congr rfl fun x₂ _ => ?_
          have hbs : bitSwap 9 (4 : Fin 9) 2 (split9.symm (combine41 (split4C.symm (a, u), b_v), x₂)) =
              split9.symm (combine41 (split4C.symm (a, b_v), u), x₂) := by
            have h1 := split9_bitSwap_lt5 ⟨4, by decide⟩ ⟨2, by decide⟩ (combine41 (split4C.symm (a, u), b_v)) x₂
            rw [bitSwap5_42_split4C] at h1
            exact h1
          dsimp only [Mslice]
          rw [hbs]
      rw [hns_r]
      simp_rw [← Complex.re_sum]
      rw [hsw_r]
    -- Now sum `singContract_H1_avg` over `(r, a, x₂)`!
    simp_rw [hχ_H1]
    have hsum_idx_r : ∀ f : (Fin 4 × Fin 3) × Fin (2 ^ 3) × Fin (2 ^ 4) → ℝ,
        ∑ idx, f idx = ∑ k : Fin 4 × Fin 3, ∑ a : Fin (2 ^ 3), ∑ x₂ : Fin (2 ^ 4), f (k, a, x₂) := fun f => by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => Fintype.sum_prod_type _
    rw [hsum_idx_r]
    have hreord : (∑ k : Fin 4 × Fin 3, ∑ a : Fin (2 ^ 3), ∑ x₂ : Fin (2 ^ 4), ∑ r : RestBits q₉,
        rayleigh H1Op (singContract (g12Pow k 5 *ᵥ v₁) (Mslice r a x₂))) =
        ∑ r : RestBits q₉, ∑ a : Fin (2 ^ 3), ∑ x₂ : Fin (2 ^ 4), ∑ k : Fin 4 × Fin 3,
          rayleigh H1Op (singContract (g12Pow k 5 *ᵥ v₁) (Mslice r a x₂)) := by
      have h1 : ∀ k a, (∑ x₂, ∑ r, rayleigh H1Op (singContract (g12Pow k 5 *ᵥ v₁) (Mslice r a x₂))) =
          ∑ r, ∑ x₂, rayleigh H1Op (singContract (g12Pow k 5 *ᵥ v₁) (Mslice r a x₂)) :=
        fun _ _ => Finset.sum_comm
      simp_rw [h1]
      have h2 : ∀ k, (∑ a, ∑ r, ∑ x₂, rayleigh H1Op (singContract (g12Pow k 5 *ᵥ v₁) (Mslice r a x₂))) =
          ∑ r, ∑ a, ∑ x₂, rayleigh H1Op (singContract (g12Pow k 5 *ᵥ v₁) (Mslice r a x₂)) :=
        fun _ => Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hreord, ← hM_sd, ← hM_ns, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x₂ _ => singContract_H1_avg v₁ hv₁_ns (Mslice r a x₂)
  -- (5) Triplet invariance on cell 1 (`q₉ 0, q₉ 1`):
  have hcell1_trip : ∀ idx, swapOp n (q₉ 0) (q₉ 1) *ᵥ χ idx = χ idx := by
    intro idx; ext s
    rw [swapOp_mulVec_apply]
    obtain ⟨⟨s₉, r⟩, rfl⟩ := (bitSplitEquiv q₉ hq₉).symm.surjective s
    obtain ⟨⟨y₅, y₄⟩, rfl⟩ := split9.symm.surjective s₉
    simp only [bitSplitEquiv, Equiv.coe_fn_symm_mk]
    have hbs01 : bitSwap 9 (0 : Fin 9) 1 (split9.symm (y₅, y₄)) =
        split9.symm (bitSwap 5 ⟨0, by decide⟩ ⟨1, by decide⟩ y₅, y₄) :=
      split9_bitSwap_lt5 ⟨0, by decide⟩ ⟨1, by decide⟩ y₅ y₄
    rw [insertBits_bitSwap_in hq₉, hbs01, hχ_q9, hχ_q9]
    have htr5 : swapOp 5 ⟨0, by decide⟩ ⟨1, by decide⟩ *ᵥ
        singContract (g12Pow idx.1 5 *ᵥ v₁) (Mslice r idx.2.1 idx.2.2) =
        singContract (g12Pow idx.1 5 *ᵥ v₁) (Mslice r idx.2.1 idx.2.2) := by
      apply singContract_triplet
      rw [Matrix.mulVec_mulVec, ← g12Pow_comm_swapOp idx.1 5 ⟨0, by decide⟩ ⟨1, by decide⟩, ← Matrix.mulVec_mulVec]
      have hv1' : swapOp 5 ⟨0, by decide⟩ ⟨1, by decide⟩ *ᵥ v₁ = v₁ := hv₁_trip
      rw [hv1']
    have hval := congr_fun htr5 y₅
    rw [swapOp_mulVec_apply] at hval
    rw [hval]
  -- (6) Exact factorization of `χ idx` on cell 2 (`q₂ = ![q₉ 5, q₉ 6, q₉ 7, q₉ 8]`):
  have hcell2_factor : ∀ idx, ∃ φ₂ : RestBits q₂ → ℂ,
      ∀ s : Fin (2 ^ n), χ idx s = cellSinglet4 (extractBits q₂ s) * φ₂ (clearBits q₂ s) := by
    intro idx
    let φ₂ : RestBits q₂ → ℂ := fun r₂ =>
      let p5 := (split9 (extractBits q₉ r₂.1)).1
      singContract (g12Pow idx.1 5 *ᵥ v₁) (Mslice (clearBits q₉ r₂.1) idx.2.1 idx.2.2) p5
    refine ⟨φ₂, fun s => ?_⟩
    dsimp only [χ, φ₂]
    have h2_eq : (split9 (extractBits q₉ s)).2 = extractBits q₂ s := by
      apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
      by_cases hk : k < 4
      · have h1 := split9_symm_testBit_ge5 (split9 (extractBits q₉ s)).1 (split9 (extractBits q₉ s)).2 ⟨k, hk⟩
        rw [split9.symm_apply_apply, extractBits_testBit q₉ s ⟨5 + k, by omega⟩] at h1
        rw [← h1, extractBits_testBit q₂ s ⟨k, hk⟩]
      · have ha := Nat.testBit_lt_two_pow (lt_of_lt_of_le (split9 (extractBits q₉ s)).2.isLt
          (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hk)))
        have hb := Nat.testBit_lt_two_pow (lt_of_lt_of_le (extractBits q₂ s).isLt
          (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hk)))
        rw [ha, hb]
    have h1_eq : (split9 (extractBits q₉ s)).1 = (split9 (extractBits q₉ (clearBits q₂ s).1)).1 := by
      apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
      by_cases hk : k < 5
      · have hA := split9_symm_testBit_lt5 (split9 (extractBits q₉ s)).1 (split9 (extractBits q₉ s)).2 ⟨k, hk⟩
        have hB := split9_symm_testBit_lt5 (split9 (extractBits q₉ (clearBits q₂ s).1)).1
          (split9 (extractBits q₉ (clearBits q₂ s).1)).2 ⟨k, hk⟩
        rw [split9.symm_apply_apply, extractBits_testBit q₉ s ⟨k, by omega⟩] at hA
        rw [split9.symm_apply_apply, extractBits_testBit q₉ (clearBits q₂ s).1 ⟨k, by omega⟩] at hB
        have hout2 : ∀ j : Fin 4, (q₂ j).val ≠ (q₉ ⟨k, by omega⟩).val := fun j h => by
          have := congrArg Fin.val (hq₉ (Fin.ext h)); dsimp [q₂] at this; omega
        rw [← hA, ← hB, clearBits_testBit_out q₂ s _ (q₉ ⟨k, by omega⟩).isLt hout2]
      · have ha := Nat.testBit_lt_two_pow (lt_of_lt_of_le (split9 (extractBits q₉ s)).1.isLt
          (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hk)))
        have hb := Nat.testBit_lt_two_pow (lt_of_lt_of_le (split9 (extractBits q₉ (clearBits q₂ s).1)).1.isLt
          (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hk)))
        rw [ha, hb]
    have hclr_eq : clearBits q₉ s = clearBits q₉ (clearBits q₂ s).1 := by
      apply Subtype.ext; apply Fin.ext; refine Nat.eq_of_testBit_eq fun k => ?_
      by_cases hk : k < n
      · by_cases hex : ∃ i : Fin 9, (q₉ i).val = k
        · rcases hex with ⟨i, rfl⟩; rw [(clearBits q₉ s).2 i, (clearBits q₉ (clearBits q₂ s).1).2 i]
        · have hout9 : ∀ i : Fin 9, (q₉ i).val ≠ k := fun i hi => hex ⟨i, hi⟩
          have hout2 : ∀ j : Fin 4, (q₂ j).val ≠ k := fun j hj => hout9 ⟨5 + j.val, by have := j.isLt; omega⟩ hj
          rw [clearBits_testBit_out q₉ s k hk hout9, clearBits_testBit_out q₉ (clearBits q₂ s).1 k hk hout9,
            clearBits_testBit_out q₂ s k hk hout2]
      · have ha := Nat.testBit_lt_two_pow (lt_of_lt_of_le (clearBits q₉ s).1.isLt
          (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hk)))
        have hb := Nat.testBit_lt_two_pow (lt_of_lt_of_le (clearBits q₉ (clearBits q₂ s).1).1.isLt
          (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hk)))
        rw [ha, hb]
    rw [h2_eq, h1_eq, hclr_eq, mul_comm]
  -- (7) Preservation of all other swaps disjoint from `q₉`:
  have hother : ∀ idx (c d : Fin n) (sc : ℂ), (∀ i : Fin 9, q₉ i ≠ c) → (∀ i : Fin 9, q₉ i ≠ d) →
      swapOp n c d *ᵥ v = sc • v → swapOp n c d *ᵥ χ idx = sc • χ idx := by
    intro idx c d sc hc hd hv_cd
    ext s
    rw [swapOp_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    obtain ⟨⟨s₉, r⟩, rfl⟩ := (bitSplitEquiv q₉ hq₉).symm.surjective s
    obtain ⟨⟨y₅, y₄⟩, rfl⟩ := split9.symm.surjective s₉
    simp only [bitSplitEquiv, Equiv.coe_fn_symm_mk]
    rw [insertBits_bitSwap_out hq₉ c d hc hd, hχ_q9, hχ_q9]
    have hM_eq : Mslice (restBitSwap q₉ c d hc hd r) idx.2.1 idx.2.2 =
        sc • Mslice r idx.2.1 idx.2.2 := by
      funext p
      dsimp only [Mslice, Pi.smul_apply, smul_eq_mul]
      rw [← insertBits_bitSwap_out hq₉ c d hc hd, ← swapOp_mulVec_apply n c d v, hv_cd,
        Pi.smul_apply, smul_eq_mul]
    have hsc_pull : singContract (g12Pow idx.1 5 *ᵥ v₁) (sc • Mslice r idx.2.1 idx.2.2) y₅ =
        sc * singContract (g12Pow idx.1 5 *ᵥ v₁) (Mslice r idx.2.1 idx.2.2) y₅ := by
      obtain ⟨⟨x, b⟩, rfl⟩ := combine41.surjective y₅
      rw [singContract_combine41, singContract_combine41, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hM_eq, hsc_pull]; ring
  refine ⟨(Fin 4 × Fin 3) × Fin (2 ^ 3) × Fin (2 ^ 4), inferInstance, v₁, χ, hv₁_lt, hns_sum, hext, hH1_bound, hcell1_trip, ?_, ?_, ?_, ?_, hother⟩
  · intro idx
    obtain ⟨φ₂, hφ₂⟩ := hcell2_factor idx
    have hfun : χ idx = fun s => cellSinglet4 (extractBits q₂ s) * φ₂ (clearBits q₂ s) := funext hφ₂
    rw [hfun]
    exact swapOp_cellSinglet4_of_factor hq₂ φ₂
  · intro idx
    obtain ⟨φ₂, hφ₂⟩ := hcell2_factor idx
    have hfun : χ idx = fun s => cellSinglet4 (extractBits q₂ s) * φ₂ (clearBits q₂ s) := funext hφ₂
    rw [hfun]
    exact rayleigh_diamondHam_of_factor hq₂ φ₂
  · intro idx
    obtain ⟨φ₂, hφ₂⟩ := hcell2_factor idx
    have hfun : χ idx = fun s => cellSinglet4 (extractBits q₂ s) * φ₂ (clearBits q₂ s) := funext hφ₂
    have hq2_out : ∀ j : Fin 4, q₂ j ≠ q₉ 3 := fun j h => by
      have := congrArg Fin.val (hq₉ h); dsimp [q₂] at this; omega
    rw [spinDot_comm, hfun]
    exact rayleigh_spinDot_cross_cellSinglet4 hq₂ ⟨2, by decide⟩ (Or.inl rfl) (q₉ 3) hq2_out φ₂
  · intro idx
    obtain ⟨φ₂, hφ₂⟩ := hcell2_factor idx
    have hfun : χ idx = fun s => cellSinglet4 (extractBits q₂ s) * φ₂ (clearBits q₂ s) := funext hφ₂
    have hq2_out : ∀ j : Fin 4, q₂ j ≠ w_ext := fun j => hw_ext ⟨5 + j.val, by have := j.isLt; omega⟩
    rw [hfun]
    exact rayleigh_spinDot_cross_cellSinglet4 hq₂ ⟨3, by decide⟩ (Or.inr rfl) w_ext hq2_out φ₂

/-- 9-site tuple `(A₁, B₁, c₁, d₁, v_ext, A₂, B₂, c₂, d₂)` for Drop Lemma C. -/
private def pairQ9 (N : DWNetwork n) (δ₁ δ₂ : N.DIdx) (c₁ d₁ c₂ d₂ : Fin 4) (v_ext : Fin n) :
    Fin 9 → Fin n := fun i =>
  match i.val with
  | 0 => N.dSite δ₁ 0
  | 1 => N.dSite δ₁ 1
  | 2 => N.dSite δ₁ c₁
  | 3 => N.dSite δ₁ d₁
  | 4 => v_ext
  | 5 => N.dSite δ₂ 0
  | 6 => N.dSite δ₂ 1
  | 7 => N.dSite δ₂ c₂
  | 8 => N.dSite δ₂ d₂
  | _ => v_ext

private lemma pairQ9_inj (N : DWNetwork n) (δ₁ δ₂ : N.DIdx) (hδne : δ₁ ≠ δ₂)
    (c₁ d₁ c₂ d₂ : Fin 4)
    (hc₁d₁ : (c₁ = 2 ∧ d₁ = 3) ∨ (c₁ = 3 ∧ d₁ = 2))
    (hc₂d₂ : (c₂ = 2 ∧ d₂ = 3) ∨ (c₂ = 3 ∧ d₂ = 2))
    (v_ext : Fin n)
    (hv_out1 : ∀ s : Fin 4, N.dSite δ₁ s ≠ v_ext)
    (hv_out2 : ∀ s : Fin 4, N.dSite δ₂ s ≠ v_ext) :
    Function.Injective (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext) := by
  let q₉ := N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext
  let tag : Fin 9 → Option (N.DIdx × Fin 4) := fun i =>
    match i.val with
    | 0 => some (δ₁, 0) | 1 => some (δ₁, 1) | 2 => some (δ₁, c₁) | 3 => some (δ₁, d₁)
    | 4 => none
    | 5 => some (δ₂, 0) | 6 => some (δ₂, 1) | 7 => some (δ₂, c₂) | 8 => some (δ₂, d₂)
    | _ => none
  have hq₉_tag : ∀ i : Fin 9, q₉ i = match tag i with | none => v_ext | some p => N.dSite p.1 p.2 := by
    intro ⟨iv, hiv⟩; interval_cases iv <;> rfl
  have htag_eq : ∀ i j : Fin 9, q₉ i = q₉ j → tag i = tag j := by
    intro i j hij
    rw [hq₉_tag i, hq₉_tag j] at hij
    cases hi : tag i with
    | none =>
      cases hj : tag j with
      | none => rfl
      | some pj =>
        rw [hi, hj] at hij
        rcases j with ⟨jv, hjv⟩
        interval_cases jv <;> simp only [tag] at hj <;> cases hj
        · exact absurd hij.symm (hv_out1 0)
        · exact absurd hij.symm (hv_out1 1)
        · exact absurd hij.symm (hv_out1 c₁)
        · exact absurd hij.symm (hv_out1 d₁)
        · exact absurd hij.symm (hv_out2 0)
        · exact absurd hij.symm (hv_out2 1)
        · exact absurd hij.symm (hv_out2 c₂)
        · exact absurd hij.symm (hv_out2 d₂)
    | some pi =>
      cases hj : tag j with
      | none =>
        rw [hi, hj] at hij
        rcases i with ⟨iv, hiv⟩
        interval_cases iv <;> simp only [tag] at hi <;> cases hi
        · exact absurd hij (hv_out1 0)
        · exact absurd hij (hv_out1 1)
        · exact absurd hij (hv_out1 c₁)
        · exact absurd hij (hv_out1 d₁)
        · exact absurd hij (hv_out2 0)
        · exact absurd hij (hv_out2 1)
        · exact absurd hij (hv_out2 c₂)
        · exact absurd hij (hv_out2 d₂)
      | some pj =>
        rw [hi, hj] at hij
        exact congrArg some (N.dSite_inj hij)
  intro i j hij
  have ht := htag_eq i j hij
  let code : Fin 9 → Option (Bool × Fin 4) := fun k =>
    match k.val with
    | 0 => some (false, 0) | 1 => some (false, 1) | 2 => some (false, c₁) | 3 => some (false, d₁)
    | 4 => none
    | 5 => some (true, 0) | 6 => some (true, 1) | 7 => some (true, c₂) | 8 => some (true, d₂)
    | _ => none
  have htag_code : ∀ k : Fin 9, tag k = (code k).map (fun p => (if p.1 then δ₂ else δ₁, p.2)) := by
    intro ⟨kv, hkv⟩; interval_cases kv <;> rfl
  have hcode_eq : code i = code j := by
    rw [htag_code i, htag_code j] at ht
    cases ci : code i with
    | none => cases cj : code j with
      | none => rfl
      | some _ => rw [ci, cj] at ht; cases ht
    | some pi => cases cj : code j with
      | none => rw [ci, cj] at ht; cases ht
      | some pj =>
        rw [ci, cj] at ht
        have hp := Option.some.inj ht
        dsimp only at hp
        obtain ⟨hfst, hsnd⟩ := Prod.ext_iff.mp hp
        have hb : pi.1 = pj.1 := by
          cases b1 : pi.1 <;> cases b2 : pj.1 <;> simp_all [hδne.symm]
        exact congrArg some (Prod.ext hb hsnd)
  have hcode_inj : ∀ (c₁' d₁' c₂' d₂' : Fin 4),
      ((c₁' = 2 ∧ d₁' = 3) ∨ (c₁' = 3 ∧ d₁' = 2)) →
      ((c₂' = 2 ∧ d₂' = 3) ∨ (c₂' = 3 ∧ d₂' = 2)) →
      Function.Injective (fun k : Fin 9 =>
        match k.val with
        | 0 => (some (false, 0) : Option (Bool × Fin 4)) | 1 => some (false, 1)
        | 2 => some (false, c₁') | 3 => some (false, d₁')
        | 4 => none
        | 5 => some (true, 0) | 6 => some (true, 1)
        | 7 => some (true, c₂') | 8 => some (true, d₂')
        | _ => none) := by
    intro c₁' d₁' c₂' d₂' h1 h2 a b hab
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (revert a b hab; decide)
  exact hcode_inj c₁ d₁ c₂ d₂ hc₁d₁ hc₂d₂ hcode_eq

/-- Averaged Hamiltonian drop comparison for Drop Lemma C (isolated from `drop_adjacent_pair_core`
    to keep proof AST depth small). -/
private lemma drop_adjacent_pair_sum_lt
    (w₀ : Fin N.numWires) (δ₁ δ₂ : N.DIdx) (hδne : δ₁ ≠ δ₂)
    (jL jM jR : Fin (N.len w₀ + 1)) (hjLM : jL ≠ jM) (hjLR : jL ≠ jR) (hjMR : jM ≠ jR)
    (c₁ d₁ c₂ d₂ : Fin 4) (v_ext w_ext : Fin n)
    (hconnL : spinDot n (N.connLeft w₀ jL) (N.connRight w₀ jL) = spinDot n v_ext (N.dSite δ₁ c₁))
    (hconnM : spinDot n (N.connLeft w₀ jM) (N.connRight w₀ jM) = spinDot n (N.dSite δ₁ d₁) (N.dSite δ₂ c₂))
    (hconnR : spinDot n (N.connLeft w₀ jR) (N.connRight w₀ jR) = spinDot n (N.dSite δ₂ d₂) w_ext)
    (hother_conn_w0 : ∀ j : Fin (N.len w₀ + 1), j ≠ jL → j ≠ jM → j ≠ jR →
      ∀ s : Fin 4, N.dSite δ₁ s ≠ N.connLeft w₀ j ∧ N.dSite δ₂ s ≠ N.connLeft w₀ j ∧
                   N.dSite δ₁ s ≠ N.connRight w₀ j ∧ N.dSite δ₂ s ≠ N.connRight w₀ j)
    (hδ1_w : δ₁.1 = w₀) (hδ2_w : δ₂.1 = w₀)
    {v : Fin (2 ^ n) → ℂ} (hv : 0 < normSq v)
    {ι : Type*} [Fintype ι]
    (v₁ : Fin (2 ^ 5) → ℂ)
    (χ : ι → Fin (2 ^ n) → ℂ)
    (hv₁_lt : rayleigh H1Op v₁ < -(4403 : ℝ) / 2000)
    (hns_sum : ∑ idx, normSq (χ idx) = 6 * normSq v)
    (hdisj8 : ∀ (u w : Fin n), u ≠ w →
      (∀ s : Fin 4, N.dSite δ₁ s ≠ u ∧ N.dSite δ₂ s ≠ u) →
      (∀ s : Fin 4, N.dSite δ₁ s ≠ w ∧ N.dSite δ₂ s ≠ w) →
      ∑ idx, rayleigh (spinDot n u w) (χ idx) = 6 * rayleigh (spinDot n u w) v)
    (hH1_bound :
      ∑ idx, rayleigh (spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 0) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 2) +
          spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 1) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 2) +
          spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 0) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 3) +
          spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 1) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 3) +
          spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 4) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 2)) (χ idx) -
        6 * rayleigh (spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 4) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 2)) v ≤
        6 * (rayleigh H1Op v₁ + 3 / 4) * normSq v)
    (hcell2_diam : ∀ idx, rayleigh (spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 5) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 6) +
        spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 5) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 7) +
        spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 6) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 7) +
        spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 5) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 8) +
        spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 6) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 8)) (χ idx) =
      -(7 : ℝ) / 4 * normSq (χ idx))
    (hconnM_zero : ∀ idx, rayleigh (spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 3) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 7)) (χ idx) = 0)
    (hconnR_zero : ∀ idx, rayleigh (spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 8) w_ext) (χ idx) = 0)
    (hdiam1_eq : N.diamondHam δ₁ =
      spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 0) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 1) +
      (spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 0) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 2) +
       spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 1) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 2) +
       spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 0) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 3) +
       spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 1) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 3)))
    (hdiam2_eq : N.diamondHam δ₂ =
      spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 5) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 6) +
      spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 5) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 7) +
      spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 6) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 7) +
      spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 5) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 8) +
      spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 6) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 8))
    (hv_H2_lb : -(49029 : ℝ) / 20000 * normSq v ≤
      rayleigh (spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 5) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 7) +
        spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 6) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 7) +
        spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 5) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 8) +
        spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 6) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 8) +
        spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 3) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 7) +
        spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 8) w_ext) v)
    (hv_diam1 : rayleigh (N.diamondHam δ₁) v = -(3 : ℝ) / 4 * normSq v)
    (hv_AB2 : rayleigh (spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 5) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 6)) v =
      (1 : ℝ) / 4 * normSq v)
    (hχ_AB1 : ∀ idx, rayleigh (spinDot n (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 0) (N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext 1)) (χ idx) =
      (1 : ℝ) / 4 * normSq (χ idx)) :
    ∑ idx, rayleigh N.ham (χ idx) < 6 * rayleigh N.ham v := by
  let q₉ := N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext
  simp_rw [N.rayleigh_ham]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- (a) `extEdges` matches `6 *` identically:
  have hext_eq : ∑ idx, (N.extEdges.map fun e => rayleigh (spinDot n e.1 e.2) (χ idx)).sum =
      6 * (N.extEdges.map fun e => rayleigh (spinDot n e.1 e.2) v).sum := by
    have hlist : ∀ es : List (Fin n × Fin n), (∀ e ∈ es, e ∈ N.extEdges) →
        ∑ idx, (es.map fun e => rayleigh (spinDot n e.1 e.2) (χ idx)).sum =
        6 * (es.map fun e => rayleigh (spinDot n e.1 e.2) v).sum := by
      intro es hes
      induction es with
      | nil => simp
      | cons e rest ih =>
          simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, mul_add]
          have he := hes e (by simp)
          have h1 : ∑ idx, rayleigh (spinDot n e.1 e.2) (χ idx) = 6 * rayleigh (spinDot n e.1 e.2) v :=
            hdisj8 e.1 e.2 (N.extEdges_ne e he)
              (fun s => ⟨(N.extEdges_ne_dSite he δ₁ s).1.symm, (N.extEdges_ne_dSite he δ₂ s).1.symm⟩)
              (fun s => ⟨(N.extEdges_ne_dSite he δ₁ s).2.symm, (N.extEdges_ne_dSite he δ₂ s).2.symm⟩)
          rw [h1, ih fun e' he' => hes e' (by simp [he'])]
    exact hlist N.extEdges fun _ h => h
  -- (b) Diamonds `δ ∉ {δ₁, δ₂}` match `6 *` identically:
  have hdiam_other : ∑ δ ∈ (Finset.univ.erase δ₁).erase δ₂,
      ((∑ idx, rayleigh (N.diamondHam δ) (χ idx)) - 6 * rayleigh (N.diamondHam δ) v) = 0 := by
    refine Finset.sum_eq_zero fun δ hδ => ?_
    have hne2 : δ ≠ δ₂ := Finset.ne_of_mem_erase hδ
    have hne1 : δ ≠ δ₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ)
    rw [sub_eq_zero]
    have hadd5 : ∀ u : Fin (2 ^ n) → ℂ, rayleigh (N.diamondHam δ) u =
        rayleigh (spinDot n (N.diagA δ.1 δ.2) (N.diagB δ.1 δ.2)) u +
        rayleigh (spinDot n (N.diagA δ.1 δ.2) (N.tipC δ.1 δ.2)) u +
        rayleigh (spinDot n (N.diagB δ.1 δ.2) (N.tipC δ.1 δ.2)) u +
        rayleigh (spinDot n (N.diagA δ.1 δ.2) (N.tipD δ.1 δ.2)) u +
        rayleigh (spinDot n (N.diagB δ.1 δ.2) (N.tipD δ.1 δ.2)) u := fun u => by
      unfold diamondHam rayleigh; simp only [add_mulVec, dotProduct_add, Complex.add_re]
    simp_rw [hadd5, Finset.sum_add_distrib]
    have hb : ∀ s₁ s₂ : Fin 4, s₁ ≠ s₂ →
        ∑ idx, rayleigh (spinDot n (N.dSite δ s₁) (N.dSite δ s₂)) (χ idx) =
          6 * rayleigh (spinDot n (N.dSite δ s₁) (N.dSite δ s₂)) v := fun s₁ s₂ hs =>
      hdisj8 _ _ (N.dSite_ne (by simp [hs]))
        (fun s => ⟨N.dSite_ne (by simp [hne1.symm]), N.dSite_ne (by simp [hne2.symm])⟩)
        (fun s => ⟨N.dSite_ne (by simp [hne1.symm]), N.dSite_ne (by simp [hne2.symm])⟩)
    have hb01 : ∑ idx, rayleigh (spinDot n (N.diagA δ.1 δ.2) (N.diagB δ.1 δ.2)) (χ idx) =
        6 * rayleigh (spinDot n (N.diagA δ.1 δ.2) (N.diagB δ.1 δ.2)) v := hb 0 1 (by decide)
    have hb02 : ∑ idx, rayleigh (spinDot n (N.diagA δ.1 δ.2) (N.tipC δ.1 δ.2)) (χ idx) =
        6 * rayleigh (spinDot n (N.diagA δ.1 δ.2) (N.tipC δ.1 δ.2)) v := hb 0 2 (by decide)
    have hb12 : ∑ idx, rayleigh (spinDot n (N.diagB δ.1 δ.2) (N.tipC δ.1 δ.2)) (χ idx) =
        6 * rayleigh (spinDot n (N.diagB δ.1 δ.2) (N.tipC δ.1 δ.2)) v := hb 1 2 (by decide)
    have hb03 : ∑ idx, rayleigh (spinDot n (N.diagA δ.1 δ.2) (N.tipD δ.1 δ.2)) (χ idx) =
        6 * rayleigh (spinDot n (N.diagA δ.1 δ.2) (N.tipD δ.1 δ.2)) v := hb 0 3 (by decide)
    have hb13 : ∑ idx, rayleigh (spinDot n (N.diagB δ.1 δ.2) (N.tipD δ.1 δ.2)) (χ idx) =
        6 * rayleigh (spinDot n (N.diagB δ.1 δ.2) (N.tipD δ.1 δ.2)) v := hb 1 3 (by decide)
    rw [hb01, hb02, hb12, hb03, hb13]; ring
  -- (c) Connectors on wires `w ≠ w₀` and connectors `j ∉ {jL, jM, jR}` on `w₀` match `6 *` identically:
  have hconn_other_w : ∑ w ∈ Finset.univ.erase w₀,
      ((∑ idx, ∑ j : Fin (N.len w + 1), rayleigh (spinDot n (N.connLeft w j) (N.connRight w j)) (χ idx)) -
        6 * ∑ j : Fin (N.len w + 1), rayleigh (spinDot n (N.connLeft w j) (N.connRight w j)) v) = 0 := by
    refine Finset.sum_eq_zero fun w hw => ?_
    have hne_w : w ≠ w₀ := Finset.ne_of_mem_erase hw
    rw [Finset.sum_comm, Finset.mul_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine hdisj8 _ _ (N.conn_ne w j) (fun s => ⟨?_, ?_⟩) (fun s => ⟨?_, ?_⟩)
    · unfold connLeft; split_ifs
      · exact (N.leftEnd_ne_dSite w δ₁ s).symm
      · exact N.dSite_ne (δ₁ := δ₁) (s₁ := s) (δ₂ := ⟨w, _⟩) (s₂ := 3)
          (by intro h; exact hne_w ((congrArg (fun p : N.DIdx × Fin 4 => p.1.1) h).symm.trans hδ1_w))
    · unfold connLeft; split_ifs
      · exact (N.leftEnd_ne_dSite w δ₂ s).symm
      · exact N.dSite_ne (δ₁ := δ₂) (s₁ := s) (δ₂ := ⟨w, _⟩) (s₂ := 3)
          (by intro h; exact hne_w ((congrArg (fun p : N.DIdx × Fin 4 => p.1.1) h).symm.trans hδ2_w))
    · unfold connRight; split_ifs
      · exact N.dSite_ne (δ₁ := δ₁) (s₁ := s) (δ₂ := ⟨w, _⟩) (s₂ := 2)
          (by intro h; exact hne_w ((congrArg (fun p : N.DIdx × Fin 4 => p.1.1) h).symm.trans hδ1_w))
      · exact (N.rightEnd_ne_dSite w δ₁ s).symm
    · unfold connRight; split_ifs
      · exact N.dSite_ne (δ₁ := δ₂) (s₁ := s) (δ₂ := ⟨w, _⟩) (s₂ := 2)
          (by intro h; exact hne_w ((congrArg (fun p : N.DIdx × Fin 4 => p.1.1) h).symm.trans hδ2_w))
      · exact (N.rightEnd_ne_dSite w δ₂ s).symm
  have hconn_other_j : ∑ j ∈ (((Finset.univ.erase jL).erase jM).erase jR),
      ((∑ idx, rayleigh (spinDot n (N.connLeft w₀ j) (N.connRight w₀ j)) (χ idx)) -
        6 * rayleigh (spinDot n (N.connLeft w₀ j) (N.connRight w₀ j)) v) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hneR : j ≠ jR := Finset.ne_of_mem_erase hj
    have hneM : j ≠ jM := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    have hneL : j ≠ jL := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj))
    rw [sub_eq_zero]
    refine hdisj8 _ _ (N.conn_ne w₀ j)
      (fun s => ⟨(hother_conn_w0 j hneL hneM hneR s).1, (hother_conn_w0 j hneL hneM hneR s).2.1⟩)
      (fun s => ⟨(hother_conn_w0 j hneL hneM hneR s).2.2.1, (hother_conn_w0 j hneL hneM hneR s).2.2.2⟩)
  -- Split the diamond sum at `{δ₁, δ₂}` and the connector sum at `w₀` and `{jL, jM, jR}`!
  have hdiam_split : (∑ idx, ∑ δ : N.DIdx, rayleigh (N.diamondHam δ) (χ idx)) -
      6 * (∑ δ : N.DIdx, rayleigh (N.diamondHam δ) v) =
      ((∑ idx, rayleigh (N.diamondHam δ₁) (χ idx)) - 6 * rayleigh (N.diamondHam δ₁) v) +
      ((∑ idx, rayleigh (N.diamondHam δ₂) (χ idx)) - 6 * rayleigh (N.diamondHam δ₂) v) := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ δ₁)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hδne.symm, Finset.mem_univ δ₂⟩)]
    rw [hdiam_other, add_zero]
  have hconn_split : (∑ idx, ∑ w : Fin N.numWires, ∑ j : Fin (N.len w + 1),
        rayleigh (spinDot n (N.connLeft w j) (N.connRight w j)) (χ idx)) -
      6 * (∑ w : Fin N.numWires, ∑ j : Fin (N.len w + 1),
        rayleigh (spinDot n (N.connLeft w j) (N.connRight w j)) v) =
      ((∑ idx, rayleigh (spinDot n (q₉ 4) (q₉ 2)) (χ idx)) - 6 * rayleigh (spinDot n (q₉ 4) (q₉ 2)) v) +
      ((∑ idx, rayleigh (spinDot n (q₉ 3) (q₉ 7)) (χ idx)) - 6 * rayleigh (spinDot n (q₉ 3) (q₉ 7)) v) +
      ((∑ idx, rayleigh (spinDot n (q₉ 8) w_ext) (χ idx)) - 6 * rayleigh (spinDot n (q₉ 8) w_ext) v) := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀), hconn_other_w, add_zero]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jL)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjLM.symm, Finset.mem_univ jM⟩)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjMR.symm, Finset.mem_erase.mpr ⟨hjLR.symm, Finset.mem_univ jR⟩⟩)]
    rw [hconn_other_j, add_zero, hconnL, hconnM, hconnR]
    have hq4 : q₉ 4 = v_ext := rfl
    have hq2 : q₉ 2 = N.dSite δ₁ c₁ := rfl
    have hq3 : q₉ 3 = N.dSite δ₁ d₁ := rfl
    have hq7 : q₉ 7 = N.dSite δ₂ c₂ := rfl
    have hq8 : q₉ 8 = N.dSite δ₂ d₂ := rfl
    rw [hq4, hq2, hq3, hq7, hq8]
    ring
  -- Combine the local 13-bond difference:
  have hadd_u : ∀ (u : Fin (2 ^ n) → ℂ) (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      rayleigh (A + B) u = rayleigh A u + rayleigh B u := fun u A B => by
    unfold rayleigh; rw [add_mulVec, dotProduct_add, Complex.add_re]
  have hχ_d1 : ∀ idx, rayleigh (N.diamondHam δ₁) (χ idx) + rayleigh (spinDot n (q₉ 4) (q₉ 2)) (χ idx) =
      (1 : ℝ) / 4 * normSq (χ idx) +
      rayleigh (spinDot n (q₉ 0) (q₉ 2) + spinDot n (q₉ 1) (q₉ 2) +
        spinDot n (q₉ 0) (q₉ 3) + spinDot n (q₉ 1) (q₉ 3) + spinDot n (q₉ 4) (q₉ 2)) (χ idx) := fun idx => by
    rw [hdiam1_eq, hadd_u, hχ_AB1 idx, add_assoc, ← hadd_u]
  have hχ_d2_sum : ∑ idx, rayleigh (N.diamondHam δ₂) (χ idx) = -(7 : ℝ) / 4 * (6 * normSq v) := by
    simp_rw [hdiam2_eq, hcell2_diam, ← Finset.mul_sum, hns_sum]
  have hχ_M_sum : ∑ idx, rayleigh (spinDot n (q₉ 3) (q₉ 7)) (χ idx) = 0 :=
    Finset.sum_eq_zero fun idx _ => hconnM_zero idx
  have hχ_R_sum : ∑ idx, rayleigh (spinDot n (q₉ 8) w_ext) (χ idx) = 0 :=
    Finset.sum_eq_zero fun idx _ => hconnR_zero idx
  have hv_d2_tot : rayleigh (N.diamondHam δ₂) v + rayleigh (spinDot n (q₉ 3) (q₉ 7)) v +
      rayleigh (spinDot n (q₉ 8) w_ext) v ≥ ((1 : ℝ) / 4 - 49029 / 20000) * normSq v := by
    have hre : rayleigh (N.diamondHam δ₂) v + rayleigh (spinDot n (q₉ 3) (q₉ 7)) v +
        rayleigh (spinDot n (q₉ 8) w_ext) v =
        rayleigh (spinDot n (q₉ 5) (q₉ 6)) v +
        rayleigh (spinDot n (q₉ 5) (q₉ 7) + spinDot n (q₉ 6) (q₉ 7) +
          spinDot n (q₉ 5) (q₉ 8) + spinDot n (q₉ 6) (q₉ 8) +
          spinDot n (q₉ 3) (q₉ 7) + spinDot n (q₉ 8) w_ext) v := by
      rw [hdiam2_eq]
      simp only [hadd_u]; ring
    rw [hre, hv_AB2]
    linarith only [hv_H2_lb]
  have hχ_d1_sum : (∑ idx, rayleigh (N.diamondHam δ₁) (χ idx)) +
      (∑ idx, rayleigh (spinDot n (q₉ 4) (q₉ 2)) (χ idx)) -
      6 * rayleigh (spinDot n (q₉ 4) (q₉ 2)) v ≤
      (1 : ℝ) / 4 * (6 * normSq v) + 6 * (rayleigh H1Op v₁ + 3 / 4) * normSq v := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hχ_d1, Finset.sum_add_distrib, ← Finset.mul_sum, hns_sum]
    linarith only [hH1_bound]
  have hmargin : 6 * (rayleigh H1Op v₁ + 49029 / 20000 - 1 / 4) * normSq v < 0 := by
    have hneg : rayleigh H1Op v₁ + 49029 / 20000 - 1 / 4 < 0 := by linarith only [hv₁_lt]
    nlinarith only [hneg, hv]
  have hdiff_lt :
      ((∑ idx, (N.extEdges.map fun e => rayleigh (spinDot n e.1 e.2) (χ idx)).sum) -
        6 * (N.extEdges.map fun e => rayleigh (spinDot n e.1 e.2) v).sum) +
      ((∑ idx, ∑ δ : N.DIdx, rayleigh (N.diamondHam δ) (χ idx)) -
        6 * (∑ δ : N.DIdx, rayleigh (N.diamondHam δ) v)) +
      ((∑ idx, ∑ w : Fin N.numWires, ∑ j : Fin (N.len w + 1),
          rayleigh (spinDot n (N.connLeft w j) (N.connRight w j)) (χ idx)) -
        6 * (∑ w : Fin N.numWires, ∑ j : Fin (N.len w + 1),
          rayleigh (spinDot n (N.connLeft w j) (N.connRight w j)) v)) < 0 := by
    rw [hext_eq, sub_self, zero_add, hdiam_split, hconn_split, hχ_d2_sum, hχ_M_sum, hχ_R_sum, hv_diam1]
    have hkey :
        ((∑ idx, rayleigh (N.diamondHam δ₁) (χ idx)) - 6 * (-(3 : ℝ) / 4 * normSq v)) +
        (-(7 : ℝ) / 4 * (6 * normSq v) - 6 * rayleigh (N.diamondHam δ₂) v) +
        (((∑ idx, rayleigh (spinDot n (q₉ 4) (q₉ 2)) (χ idx)) - 6 * rayleigh (spinDot n (q₉ 4) (q₉ 2)) v) +
          (0 - 6 * rayleigh (spinDot n (q₉ 3) (q₉ 7)) v) +
          (0 - 6 * rayleigh (spinDot n (q₉ 8) w_ext) v)) =
        ((∑ idx, rayleigh (N.diamondHam δ₁) (χ idx)) +
          (∑ idx, rayleigh (spinDot n (q₉ 4) (q₉ 2)) (χ idx)) -
          6 * rayleigh (spinDot n (q₉ 4) (q₉ 2)) v) -
        6 * (rayleigh (N.diamondHam δ₂) v + rayleigh (spinDot n (q₉ 3) (q₉ 7)) v +
          rayleigh (spinDot n (q₉ 8) w_ext) v) - 6 * normSq v := by ring
    rw [hkey]
    have halg : ∀ (X Y Nv R1 : ℝ),
        X ≤ 1 / 4 * (6 * Nv) + 6 * (R1 + 3 / 4) * Nv →
        Y ≥ (1 / 4 - 49029 / 20000) * Nv →
        6 * (R1 + 49029 / 20000 - 1 / 4) * Nv < 0 →
        X - 6 * Y - 6 * Nv < 0 := fun _ _ _ _ hx hy hm => by linarith only [hx, hy, hm]
    exact halg _ _ _ _ hχ_d1_sum hv_d2_tot hmargin
  linarith only [hdiff_lt]

/-- Orientation-free core of **Drop Lemma C** on any adjacent inactive–active diamond pair `(δ₁, δ₂)`
    along wire `w₀`. -/
private lemma drop_adjacent_pair_core {σ : N.DIdx → Bool}
    (w₀ : Fin N.numWires) (δ₁ δ₂ : N.DIdx) (hδne : δ₁ ≠ δ₂)
    (hσ1 : σ δ₁ = false) (hσ2 : σ δ₂ = true)
    (jL jM jR : Fin (N.len w₀ + 1)) (hjLM : jL ≠ jM) (hjLR : jL ≠ jR) (hjMR : jM ≠ jR)
    (c₁ d₁ c₂ d₂ : Fin 4)
    (hc₁d₁ : (c₁ = 2 ∧ d₁ = 3) ∨ (c₁ = 3 ∧ d₁ = 2))
    (hc₂d₂ : (c₂ = 2 ∧ d₂ = 3) ∨ (c₂ = 3 ∧ d₂ = 2))
    (v_ext w_ext : Fin n)
    (hv_ne_w : v_ext ≠ w_ext)
    (hv_out1 : ∀ s : Fin 4, N.dSite δ₁ s ≠ v_ext)
    (hv_out2 : ∀ s : Fin 4, N.dSite δ₂ s ≠ v_ext)
    (hw_out1 : ∀ s : Fin 4, N.dSite δ₁ s ≠ w_ext)
    (hw_out2 : ∀ s : Fin 4, N.dSite δ₂ s ≠ w_ext)
    (hv_no_diag : ∀ δ : N.DIdx, δ ≠ δ₁ → δ ≠ δ₂ → N.diagA δ.1 δ.2 ≠ v_ext ∧ N.diagB δ.1 δ.2 ≠ v_ext)
    (hconnL : spinDot n (N.connLeft w₀ jL) (N.connRight w₀ jL) = spinDot n v_ext (N.dSite δ₁ c₁))
    (hconnM : spinDot n (N.connLeft w₀ jM) (N.connRight w₀ jM) = spinDot n (N.dSite δ₁ d₁) (N.dSite δ₂ c₂))
    (hconnR : spinDot n (N.connLeft w₀ jR) (N.connRight w₀ jR) = spinDot n (N.dSite δ₂ d₂) w_ext)
    (hother_conn_w0 : ∀ j : Fin (N.len w₀ + 1), j ≠ jL → j ≠ jM → j ≠ jR →
      ∀ s : Fin 4, N.dSite δ₁ s ≠ N.connLeft w₀ j ∧ N.dSite δ₂ s ≠ N.connLeft w₀ j ∧
                   N.dSite δ₁ s ≠ N.connRight w₀ j ∧ N.dSite δ₂ s ≠ N.connRight w₀ j)
    (hδ1_w : δ₁.1 = w₀) (hδ2_w : δ₂.1 = w₀)
    {v : Fin (2 ^ n) → ℂ} (hv : 0 < normSq v) (hsec : N.IsInSector σ v) :
    ∃ w : Fin (2 ^ n) → ℂ,
      normSq w = normSq v ∧
      rayleigh N.ham w < rayleigh N.ham v ∧
      N.IsInSector (Function.update σ δ₁ true) w := by
  let q₉ : Fin 9 → Fin n := N.pairQ9 δ₁ δ₂ c₁ d₁ c₂ d₂ v_ext
  have hq₉ : Function.Injective q₉ := N.pairQ9_inj δ₁ δ₂ hδne c₁ d₁ c₂ d₂ hc₁d₁ hc₂d₂ v_ext hv_out1 hv_out2
  have hw_ext_out : ∀ i : Fin 9, q₉ i ≠ w_ext := by
    intro ⟨iv, hiv⟩; interval_cases iv <;> simp only [q₉, pairQ9]
    · exact hw_out1 0
    · exact hw_out1 1
    · exact hw_out1 c₁
    · exact hw_out1 d₁
    · exact hv_ne_w
    · exact hw_out2 0
    · exact hw_out2 1
    · exact hw_out2 c₂
    · exact hw_out2 d₂
  obtain ⟨ι, hι, v₁, χ, hv₁_lt, hns_sum, hext, hH1_bound, hcell1_trip, hcell2_trip,
    hcell2_diam, hconnM_zero, hconnR_zero, hother_sw⟩ :=
    adjacent_pair_ensemble hq₉ w_ext hw_ext_out v
  let : Fintype ι := hι
  -- Helper: `q₉ (drop4Idx i)` is always a site of `δ₁` or `δ₂`:
  have hq8_mem : ∀ i : Fin 8, (∃ s : Fin 4, q₉ (drop4Idx i) = N.dSite δ₁ s) ∨
      (∃ s : Fin 4, q₉ (drop4Idx i) = N.dSite δ₂ s) := by
    intro ⟨iv, hiv⟩; interval_cases iv <;> simp only [drop4Idx, q₉, pairQ9]
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inl ⟨c₁, rfl⟩
    · exact Or.inl ⟨d₁, rfl⟩
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inr ⟨c₂, rfl⟩
    · exact Or.inr ⟨d₂, rfl⟩
  have hdisj8 : ∀ (u w : Fin n), u ≠ w →
      (∀ s : Fin 4, N.dSite δ₁ s ≠ u ∧ N.dSite δ₂ s ≠ u) →
      (∀ s : Fin 4, N.dSite δ₁ s ≠ w ∧ N.dSite δ₂ s ≠ w) →
      ∑ idx, rayleigh (spinDot n u w) (χ idx) = 6 * rayleigh (spinDot n u w) v := by
    intro u w huw hu hw_o
    refine hext u w huw (fun i => ?_) (fun i => ?_)
    · rcases hq8_mem i with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [hs]
      · exact (hu s).1
      · exact (hu s).2
    · rcases hq8_mem i with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [hs]
      · exact (hw_o s).1
      · exact (hw_o s).2
  -- Sector property for every `χ idx`:
  have hχ_sec : ∀ idx, N.IsInSector (Function.update σ δ₁ true) (χ idx) := by
    intro idx δ
    by_cases h1 : δ = δ₁
    · subst h1; simp only [Function.update_self, ↓reduceIte, one_smul]; exact hcell1_trip idx
    · by_cases h2 : δ = δ₂
      · subst h2; rw [Function.update_of_ne (Ne.symm hδne), hσ2]
        simp only [↓reduceIte, one_smul]; exact hcell2_trip idx
      · rw [Function.update_of_ne h1]
        have houtA : ∀ i : Fin 9, q₉ i ≠ N.diagA δ.1 δ.2 := by
          intro ⟨iv, hiv⟩; interval_cases iv <;> simp only [q₉, pairQ9]
          · exact N.dSite_ne (δ₁ := δ₁) (s₁ := 0) (δ₂ := δ) (s₂ := 0) (by simp [Ne.symm h1])
          · exact N.dSite_ne (δ₁ := δ₁) (s₁ := 1) (δ₂ := δ) (s₂ := 0) (by simp [Ne.symm h1])
          · exact N.dSite_ne (δ₁ := δ₁) (s₁ := c₁) (δ₂ := δ) (s₂ := 0) (by simp [Ne.symm h1])
          · exact N.dSite_ne (δ₁ := δ₁) (s₁ := d₁) (δ₂ := δ) (s₂ := 0) (by simp [Ne.symm h1])
          · exact (hv_no_diag δ h1 h2).1.symm
          · exact N.dSite_ne (δ₁ := δ₂) (s₁ := 0) (δ₂ := δ) (s₂ := 0) (by simp [Ne.symm h2])
          · exact N.dSite_ne (δ₁ := δ₂) (s₁ := 1) (δ₂ := δ) (s₂ := 0) (by simp [Ne.symm h2])
          · exact N.dSite_ne (δ₁ := δ₂) (s₁ := c₂) (δ₂ := δ) (s₂ := 0) (by simp [Ne.symm h2])
          · exact N.dSite_ne (δ₁ := δ₂) (s₁ := d₂) (δ₂ := δ) (s₂ := 0) (by simp [Ne.symm h2])
        have houtB : ∀ i : Fin 9, q₉ i ≠ N.diagB δ.1 δ.2 := by
          intro ⟨iv, hiv⟩; interval_cases iv <;> simp only [q₉, pairQ9]
          · exact N.dSite_ne (δ₁ := δ₁) (s₁ := 0) (δ₂ := δ) (s₂ := 1) (by simp [Ne.symm h1])
          · exact N.dSite_ne (δ₁ := δ₁) (s₁ := 1) (δ₂ := δ) (s₂ := 1) (by simp [Ne.symm h1])
          · exact N.dSite_ne (δ₁ := δ₁) (s₁ := c₁) (δ₂ := δ) (s₂ := 1) (by simp [Ne.symm h1])
          · exact N.dSite_ne (δ₁ := δ₁) (s₁ := d₁) (δ₂ := δ) (s₂ := 1) (by simp [Ne.symm h1])
          · exact (hv_no_diag δ h1 h2).2.symm
          · exact N.dSite_ne (δ₁ := δ₂) (s₁ := 0) (δ₂ := δ) (s₂ := 1) (by simp [Ne.symm h2])
          · exact N.dSite_ne (δ₁ := δ₂) (s₁ := 1) (δ₂ := δ) (s₂ := 1) (by simp [Ne.symm h2])
          · exact N.dSite_ne (δ₁ := δ₂) (s₁ := c₂) (δ₂ := δ) (s₂ := 1) (by simp [Ne.symm h2])
          · exact N.dSite_ne (δ₁ := δ₂) (s₁ := d₂) (δ₂ := δ) (s₂ := 1) (by simp [Ne.symm h2])
        exact hother_sw idx _ _ _ houtA houtB (hsec δ)
  -- Express `N.diamondHam δ₁` and `N.diamondHam δ₂` using `q₉` (without `subst` on local context!):
  have hdiam1_eq : N.diamondHam δ₁ =
      spinDot n (q₉ 0) (q₉ 1) +
      (spinDot n (q₉ 0) (q₉ 2) + spinDot n (q₉ 1) (q₉ 2) +
       spinDot n (q₉ 0) (q₉ 3) + spinDot n (q₉ 1) (q₉ 3)) := by
    unfold diamondHam
    have h0 : q₉ 0 = N.diagA δ₁.1 δ₁.2 := rfl
    have h1 : q₉ 1 = N.diagB δ₁.1 δ₁.2 := rfl
    rw [h0, h1]
    rcases hc₁d₁ with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · have h2 : q₉ 2 = N.tipC δ₁.1 δ₁.2 := by dsimp only [q₉, pairQ9]; rw [hc]; rfl
      have h3 : q₉ 3 = N.tipD δ₁.1 δ₁.2 := by dsimp only [q₉, pairQ9]; rw [hd]; rfl
      rw [h2, h3]; abel
    · have h2 : q₉ 2 = N.tipD δ₁.1 δ₁.2 := by dsimp only [q₉, pairQ9]; rw [hc]; rfl
      have h3 : q₉ 3 = N.tipC δ₁.1 δ₁.2 := by dsimp only [q₉, pairQ9]; rw [hd]; rfl
      rw [h2, h3]; abel
  have hdiam2_eq : N.diamondHam δ₂ =
      spinDot n (q₉ 5) (q₉ 6) + spinDot n (q₉ 5) (q₉ 7) +
      spinDot n (q₉ 6) (q₉ 7) + spinDot n (q₉ 5) (q₉ 8) + spinDot n (q₉ 6) (q₉ 8) := by
    unfold diamondHam
    have h5 : q₉ 5 = N.diagA δ₂.1 δ₂.2 := rfl
    have h6 : q₉ 6 = N.diagB δ₂.1 δ₂.2 := rfl
    rw [h5, h6]
    rcases hc₂d₂ with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · have h7 : q₉ 7 = N.tipC δ₂.1 δ₂.2 := by dsimp only [q₉, pairQ9]; rw [hc]; rfl
      have h8 : q₉ 8 = N.tipD δ₂.1 δ₂.2 := by dsimp only [q₉, pairQ9]; rw [hd]; rfl
      rw [h7, h8]
    · have h7 : q₉ 7 = N.tipD δ₂.1 δ₂.2 := by dsimp only [q₉, pairQ9]; rw [hc]; rfl
      have h8 : q₉ 8 = N.tipC δ₂.1 δ₂.2 := by dsimp only [q₉, pairQ9]; rw [hd]; rfl
      rw [h7, h8]; abel
  -- Lower bound `H₂` on `v` via `H2Op_rayleigh_lower_bound`:
  have hv_H2_lb : -(49029 : ℝ) / 20000 * normSq v ≤
      rayleigh (spinDot n (q₉ 5) (q₉ 7) + spinDot n (q₉ 6) (q₉ 7) +
        spinDot n (q₉ 5) (q₉ 8) + spinDot n (q₉ 6) (q₉ 8) +
        spinDot n (q₉ 3) (q₉ 7) + spinDot n (q₉ 8) w_ext) v := by
    let q₆ : Fin 6 → Fin n := fun s =>
      match s.val with
      | 0 => q₉ 5
      | 1 => q₉ 6
      | 2 => q₉ 7
      | 3 => q₉ 8
      | 4 => q₉ 3
      | _ => w_ext
    have hq₆ : Function.Injective q₆ := by
      let idx6 : Fin 6 → Option (Fin 9) := fun s =>
        match s.val with
        | 0 => some 5 | 1 => some 6 | 2 => some 7 | 3 => some 8 | 4 => some 3 | _ => none
      have hq₆_eq : ∀ s : Fin 6, q₆ s = match idx6 s with | none => w_ext | some k => q₉ k := by
        intro ⟨sv, hsv⟩; interval_cases sv <;> rfl
      intro i j hij
      rw [hq₆_eq i, hq₆_eq j] at hij
      have hidx : idx6 i = idx6 j := by
        cases hi : idx6 i with
        | none => cases hj : idx6 j with
          | none => rfl
          | some kj => rw [hi, hj] at hij; exact absurd hij.symm (hw_ext_out kj)
        | some ki => cases hj : idx6 j with
          | none => rw [hi, hj] at hij; exact absurd hij (hw_ext_out ki)
          | some kj => rw [hi, hj] at hij; exact congrArg some (hq₉ hij)
      clear hij
      revert i j hidx; decide
    have hadd : ∀ A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        rayleigh (A + B) v = rayleigh A v + rayleigh B v := fun A B => by
      unfold rayleigh; rw [add_mulVec, dotProduct_add, Complex.add_re]
    have h0 : q₆ 0 = q₉ 5 := rfl
    have h1 : q₆ 1 = q₉ 6 := rfl
    have h2 : q₆ 2 = q₉ 7 := rfl
    have h3 : q₆ 3 = q₉ 8 := rfl
    have h4 : q₆ 4 = q₉ 3 := rfl
    have h5 : q₆ 5 = w_ext := rfl
    rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, hadd, hadd, hadd, hadd, hadd,
      rayleigh_spinDot_in hq₆ (by decide : (0 : Fin 6) ≠ 2),
      rayleigh_spinDot_in hq₆ (by decide : (1 : Fin 6) ≠ 2),
      rayleigh_spinDot_in hq₆ (by decide : (0 : Fin 6) ≠ 3),
      rayleigh_spinDot_in hq₆ (by decide : (1 : Fin 6) ≠ 3),
      rayleigh_spinDot_in hq₆ (by decide : (4 : Fin 6) ≠ 2),
      rayleigh_spinDot_in hq₆ (by decide : (3 : Fin 6) ≠ 5)]
    simp_rw [← Finset.sum_add_distrib]
    rw [normSq_bitSplit q₆ hq₆ v, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hH2 : rayleigh (spinDot 6 0 2) (fun x : Fin (2 ^ 6) => v (insertBits q₆ (x, r))) +
        rayleigh (spinDot 6 1 2) (fun x : Fin (2 ^ 6) => v (insertBits q₆ (x, r))) +
        rayleigh (spinDot 6 0 3) (fun x : Fin (2 ^ 6) => v (insertBits q₆ (x, r))) +
        rayleigh (spinDot 6 1 3) (fun x : Fin (2 ^ 6) => v (insertBits q₆ (x, r))) +
        rayleigh (spinDot 6 4 2) (fun x : Fin (2 ^ 6) => v (insertBits q₆ (x, r))) +
        rayleigh (spinDot 6 3 5) (fun x : Fin (2 ^ 6) => v (insertBits q₆ (x, r))) =
        rayleigh H2Op (fun x : Fin (2 ^ 6) => v (insertBits q₆ (x, r))) := by
      unfold H2Op rayleigh; simp only [add_mulVec, dotProduct_add, Complex.add_re]; rfl
    rw [hH2]
    exact H2Op_rayleigh_lower_bound (fun x : Fin (2 ^ 6) => v (insertBits q₆ (x, r)))
  -- Inactive `δ₁` in `v`: `rayleigh (N.diamondHam δ₁) v = -(3/4) * normSq v`!
  have hv_diam1 : rayleigh (N.diamondHam δ₁) v = -(3 : ℝ) / 4 * normSq v := by
    have hneg : swapOp n (N.diagA δ₁.1 δ₁.2) (N.diagB δ₁.1 δ₁.2) *ᵥ v = -v := by
      have h := hsec δ₁; rw [hσ1, ite_eq_right (by decide), neg_one_smul] at h; exact h
    have hab : N.diagA δ₁.1 δ₁.2 ≠ N.diagB δ₁.1 δ₁.2 :=
      N.dSite_ne (δ₁ := δ₁) (s₁ := 0) (δ₂ := δ₁) (s₂ := 1) (by simp)
    have hac : N.diagA δ₁.1 δ₁.2 ≠ N.tipC δ₁.1 δ₁.2 :=
      N.dSite_ne (δ₁ := δ₁) (s₁ := 0) (δ₂ := δ₁) (s₂ := 2) (by simp)
    have hbc : N.diagB δ₁.1 δ₁.2 ≠ N.tipC δ₁.1 δ₁.2 :=
      N.dSite_ne (δ₁ := δ₁) (s₁ := 1) (δ₂ := δ₁) (s₂ := 2) (by simp)
    have had : N.diagA δ₁.1 δ₁.2 ≠ N.tipD δ₁.1 δ₁.2 :=
      N.dSite_ne (δ₁ := δ₁) (s₁ := 0) (δ₂ := δ₁) (s₂ := 3) (by simp)
    have hbd : N.diagB δ₁.1 δ₁.2 ≠ N.tipD δ₁.1 δ₁.2 :=
      N.dSite_ne (δ₁ := δ₁) (s₁ := 1) (δ₂ := δ₁) (s₂ := 3) (by simp)
    have hsplit : N.diamondHam δ₁ =
        spinDot n (N.diagA δ₁.1 δ₁.2) (N.diagB δ₁.1 δ₁.2) +
        (spinDot n (N.diagA δ₁.1 δ₁.2) (N.tipC δ₁.1 δ₁.2) + spinDot n (N.diagB δ₁.1 δ₁.2) (N.tipC δ₁.1 δ₁.2)) +
        (spinDot n (N.diagA δ₁.1 δ₁.2) (N.tipD δ₁.1 δ₁.2) + spinDot n (N.diagB δ₁.1 δ₁.2) (N.tipD δ₁.1 δ₁.2)) := by
      unfold diamondHam; abel
    rw [hsplit]
    have hadd : ∀ A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        rayleigh (A + B) v = rayleigh A v + rayleigh B v := fun A B => by
      unfold rayleigh; rw [add_mulVec, dotProduct_add, Complex.add_re]
    rw [hadd, hadd, rayleigh_spinDot_of_swap_neg hab v hneg,
      rayleigh_tip_bonds_inactive hab hac hbc v hneg,
      rayleigh_tip_bonds_inactive hab had hbd v hneg, add_zero, add_zero]
  -- Active `δ₂` diagonal bond in `v`: `rayleigh (spinDot n (q₉ 5) (q₉ 6)) v = (1/4) * normSq v`!
  have hv_AB2 : rayleigh (spinDot n (q₉ 5) (q₉ 6)) v = (1 : ℝ) / 4 * normSq v := by
    have hpos : swapOp n (q₉ 5) (q₉ 6) *ᵥ v = v := by
      have h5 : q₉ 5 = N.diagA δ₂.1 δ₂.2 := rfl
      have h6 : q₉ 6 = N.diagB δ₂.1 δ₂.2 := rfl
      rw [h5, h6]
      have h := hsec δ₂; rw [hσ2, ite_eq_left rfl, one_smul] at h; exact h
    exact rayleigh_spinDot_of_swap_pos (hq₉.ne (by decide : (5 : Fin 9) ≠ 6)) v hpos
  -- Active `δ₁` diagonal bond in `χ idx`: `rayleigh (spinDot n (q₉ 0) (q₉ 1)) (χ idx) = (1/4) * normSq (χ idx)`!
  have hχ_AB1 : ∀ idx, rayleigh (spinDot n (q₉ 0) (q₉ 1)) (χ idx) = (1 : ℝ) / 4 * normSq (χ idx) := fun idx =>
    rayleigh_spinDot_of_swap_pos (hq₉.ne (by decide : (0 : Fin 9) ≠ 1)) (χ idx) (hcell1_trip idx)
  -- Compare `∑ idx, rayleigh N.ham (χ idx)` against `6 * rayleigh N.ham v`!
  have hsum_lt : ∑ idx, rayleigh N.ham (χ idx) < 6 * rayleigh N.ham v :=
    N.drop_adjacent_pair_sum_lt w₀ δ₁ δ₂ hδne jL jM jR hjLM hjLR hjMR c₁ d₁ c₂ d₂ v_ext w_ext
      hconnL hconnM hconnR hother_conn_w0 hδ1_w hδ2_w hv v₁ χ hv₁_lt hns_sum hdisj8
      hH1_bound hcell2_diam hconnM_zero hconnR_zero hdiam1_eq hdiam2_eq hv_H2_lb hv_diam1
      hv_AB2 hχ_AB1
  -- Pigeonhole over `idx` + rescale to `normSq v`!
  have hlt_weighted : ∑ idx, rayleigh N.ham (χ idx) <
      ∑ idx, (rayleigh N.ham v / normSq v) * normSq (χ idx) := by
    rw [← Finset.mul_sum, hns_sum]
    have hcancel : rayleigh N.ham v / normSq v * (6 * normSq v) = 6 * rayleigh N.ham v := by
      field_simp [hv.ne']
    linarith only [hsum_lt, hcancel]
  obtain ⟨idx, _, hidx_lt⟩ := Finset.exists_lt_of_sum_lt hlt_weighted
  have hidx_pos : 0 < normSq (χ idx) := by
    have hnn := normSq_nonneg (χ idx)
    by_contra hle
    have hz : normSq (χ idx) = 0 := le_antisymm (not_lt.mp hle) hnn
    have hχz : χ idx = 0 := by
      ext s
      have hle_s : Complex.normSq (χ idx s) ≤ ∑ y, Complex.normSq (χ idx y) :=
        Finset.single_le_sum (fun y _ => Complex.normSq_nonneg _) (Finset.mem_univ s)
      exact Complex.normSq_eq_zero.mp (le_antisymm (hle_s.trans_eq hz) (Complex.normSq_nonneg _))
    rw [hχz] at hidx_lt
    simp [rayleigh, normSq] at hidx_lt
  obtain ⟨hns_w, hray_w, hsw_w⟩ := exists_rescale_normSq N.ham (χ idx) hidx_pos (normSq v) hv
  refine ⟨((Real.sqrt (normSq v / normSq (χ idx)) : ℝ) : ℂ) • χ idx, hns_w, ?_, fun δ => ?_⟩
  · rw [hray_w]
    have hmul := mul_lt_mul_of_pos_left hidx_lt (div_pos hv hidx_pos)
    have hsimp : normSq v / normSq (χ idx) * (rayleigh N.ham v / normSq v * normSq (χ idx)) = rayleigh N.ham v := by
      field_simp [hv.ne', hidx_pos.ne']
    linarith only [hmul, hsimp]
  · exact hsw_w _ _ _ (hχ_sec idx δ)

/-- **Drop Lemma C (Adjacent Inactive–Active Pair, Either Orientation)**:
    On any wire `w₀`, if diamonds `d` and `d + 1` have opposite activity in sector `σ`,
    activating the inactive one lowers the energy strictly while preserving every other diamond's sector. -/
lemma drop_adjacent_pair {σ : N.DIdx → Bool} (w₀ : Fin N.numWires)
    (d : ℕ) (hd : d + 1 < N.len w₀)
    (hopp : (σ ⟨w₀, ⟨d, by omega⟩⟩ = false ∧ σ ⟨w₀, ⟨d + 1, hd⟩⟩ = true) ∨
            (σ ⟨w₀, ⟨d, by omega⟩⟩ = true ∧ σ ⟨w₀, ⟨d + 1, hd⟩⟩ = false))
    {v : Fin (2 ^ n) → ℂ} (hv : 0 < normSq v) (hsec : N.IsInSector σ v) :
    ∃ σ' : N.DIdx → Bool,
      N.inactiveCount σ' < N.inactiveCount σ ∧
      ∃ w : Fin (2 ^ n) → ℂ,
        normSq w = normSq v ∧
        rayleigh N.ham w < rayleigh N.ham v ∧
        N.IsInSector σ' w := by
  have hm4 : 4 ≤ N.len w₀ := N.len_ge_four w₀
  let δL : N.DIdx := ⟨w₀, ⟨d, by omega⟩⟩
  let δR : N.DIdx := ⟨w₀, ⟨d + 1, hd⟩⟩
  have hδLR : δL ≠ δR := fun h => by
    have := congrArg (fun x : N.DIdx => x.2.val) h; dsimp [δL, δR] at this; omega
  let j0 : Fin (N.len w₀ + 1) := ⟨d, by omega⟩
  let j1 : Fin (N.len w₀ + 1) := ⟨d + 1, by omega⟩
  let j2 : Fin (N.len w₀ + 1) := ⟨d + 2, by omega⟩
  have hj01 : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
  have hj02 : j0 ≠ j2 := fun h => by have := congrArg Fin.val h; dsimp [j0, j2] at this; omega
  have hj12 : j1 ≠ j2 := fun h => by have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
  let uL : Fin n := N.connLeft w₀ j0
  let uR : Fin n := N.connRight w₀ j2
  have huL_out : ∀ s : Fin 4, N.dSite δL s ≠ uL ∧ N.dSite δR s ≠ uL := by
    intro s; unfold uL connLeft; split_ifs with h0
    · exact ⟨(N.leftEnd_ne_dSite w₀ δL s).symm, (N.leftEnd_ne_dSite w₀ δR s).symm⟩
    · refine ⟨N.dSite_ne (δ₁ := δL) (s₁ := s) (δ₂ := ⟨w₀, ⟨d - 1, by omega⟩⟩) (s₂ := 3) ?_,
              N.dSite_ne (δ₁ := δR) (s₁ := s) (δ₂ := ⟨w₀, ⟨d - 1, by omega⟩⟩) (s₂ := 3) ?_⟩
      · intro h; have := congrArg (fun p : N.DIdx × Fin 4 => p.1.2.val) h; dsimp [δL, j0] at this h0; omega
      · intro h; have := congrArg (fun p : N.DIdx × Fin 4 => p.1.2.val) h; dsimp [δR, j0] at this h0; omega
  have huR_out : ∀ s : Fin 4, N.dSite δL s ≠ uR ∧ N.dSite δR s ≠ uR := by
    intro s; unfold uR connRight; split_ifs with hlt
    · refine ⟨N.dSite_ne (δ₁ := δL) (s₁ := s) (δ₂ := ⟨w₀, ⟨d + 2, hlt⟩⟩) (s₂ := 2) ?_,
              N.dSite_ne (δ₁ := δR) (s₁ := s) (δ₂ := ⟨w₀, ⟨d + 2, hlt⟩⟩) (s₂ := 2) ?_⟩
      · intro h; have := congrArg (fun p : N.DIdx × Fin 4 => p.1.2.val) h; dsimp [δL, j2] at this; omega
      · intro h; have := congrArg (fun p : N.DIdx × Fin 4 => p.1.2.val) h; dsimp [δR, j2] at this; omega
    · exact ⟨(N.rightEnd_ne_dSite w₀ δL s).symm, (N.rightEnd_ne_dSite w₀ δR s).symm⟩
  have huL_ne_uR : uL ≠ uR := by
    unfold uL uR connLeft connRight
    by_cases h0 : j0.val = 0
    · have hlt : j2.val < N.len w₀ := by dsimp [j0, j2] at h0 ⊢; omega
      rw [dite_eq_left h0, dite_eq_left hlt]
      exact N.leftEnd_ne_dSite w₀ ⟨w₀, ⟨j2.val, hlt⟩⟩ 2
    · rw [dite_eq_right h0]
      by_cases hlt : j2.val < N.len w₀
      · rw [dite_eq_left hlt]
        exact N.dSite_ne (δ₁ := ⟨w₀, ⟨j0.val - 1, by omega⟩⟩) (s₁ := 3)
          (δ₂ := ⟨w₀, ⟨j2.val, hlt⟩⟩) (s₂ := 2) (by intro h; have := congrArg (fun p : N.DIdx × Fin 4 => p.2) h; simp at this)
      · rw [dite_eq_right hlt]
        exact (N.rightEnd_ne_dSite w₀ ⟨w₀, ⟨j0.val - 1, by omega⟩⟩ 3).symm
  have huL_no_diag : ∀ δ : N.DIdx, N.diagA δ.1 δ.2 ≠ uL ∧ N.diagB δ.1 δ.2 ≠ uL := by
    intro δ; unfold uL connLeft; split_ifs
    · exact ⟨(N.leftEnd_ne_dSite w₀ δ 0).symm, (N.leftEnd_ne_dSite w₀ δ 1).symm⟩
    · exact ⟨N.dSite_ne (δ₁ := δ) (s₁ := 0) (δ₂ := ⟨w₀, _⟩) (s₂ := 3) (by simp),
             N.dSite_ne (δ₁ := δ) (s₁ := 1) (δ₂ := ⟨w₀, _⟩) (s₂ := 3) (by simp)⟩
  have huR_no_diag : ∀ δ : N.DIdx, N.diagA δ.1 δ.2 ≠ uR ∧ N.diagB δ.1 δ.2 ≠ uR := by
    intro δ; unfold uR connRight; split_ifs
    · exact ⟨N.dSite_ne (δ₁ := δ) (s₁ := 0) (δ₂ := ⟨w₀, _⟩) (s₂ := 2) (by simp),
             N.dSite_ne (δ₁ := δ) (s₁ := 1) (δ₂ := ⟨w₀, _⟩) (s₂ := 2) (by simp)⟩
    · exact ⟨(N.rightEnd_ne_dSite w₀ δ 0).symm, (N.rightEnd_ne_dSite w₀ δ 1).symm⟩
  have hother_j : ∀ j : Fin (N.len w₀ + 1), j ≠ j0 → j ≠ j1 → j ≠ j2 →
      ∀ s : Fin 4, N.dSite δL s ≠ N.connLeft w₀ j ∧ N.dSite δR s ≠ N.connLeft w₀ j ∧
                   N.dSite δL s ≠ N.connRight w₀ j ∧ N.dSite δR s ≠ N.connRight w₀ j := by
    intro j hj0 hj1 hj2 s
    have hval0 : j.val ≠ d := fun h => hj0 (Fin.ext h)
    have hval1 : j.val ≠ d + 1 := fun h => hj1 (Fin.ext h)
    have hval2 : j.val ≠ d + 2 := fun h => hj2 (Fin.ext h)
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold connLeft; split_ifs with h0
      · exact (N.leftEnd_ne_dSite w₀ δL s).symm
      · exact N.dSite_ne (δ₁ := δL) (s₁ := s) (δ₂ := ⟨w₀, ⟨j.val - 1, by have := j.isLt; omega⟩⟩) (s₂ := 3)
          (by intro h; have := congrArg (fun p : N.DIdx × Fin 4 => p.1.2.val) h; dsimp [δL] at this; omega)
    · unfold connLeft; split_ifs with h0
      · exact (N.leftEnd_ne_dSite w₀ δR s).symm
      · exact N.dSite_ne (δ₁ := δR) (s₁ := s) (δ₂ := ⟨w₀, ⟨j.val - 1, by have := j.isLt; omega⟩⟩) (s₂ := 3)
          (by intro h; have := congrArg (fun p : N.DIdx × Fin 4 => p.1.2.val) h; dsimp [δR] at this; omega)
    · unfold connRight; split_ifs with hlt
      · exact N.dSite_ne (δ₁ := δL) (s₁ := s) (δ₂ := ⟨w₀, ⟨j.val, hlt⟩⟩) (s₂ := 2)
          (by intro h; have := congrArg (fun p : N.DIdx × Fin 4 => p.1.2.val) h; dsimp [δL] at this; omega)
      · exact (N.rightEnd_ne_dSite w₀ δL s).symm
    · unfold connRight; split_ifs with hlt
      · exact N.dSite_ne (δ₁ := δR) (s₁ := s) (δ₂ := ⟨w₀, ⟨j.val, hlt⟩⟩) (s₂ := 2)
          (by intro h; have := congrArg (fun p : N.DIdx × Fin 4 => p.1.2.val) h; dsimp [δR] at this; omega)
      · exact (N.rightEnd_ne_dSite w₀ δR s).symm
  have hc0 : N.connRight w₀ j0 = N.dSite δL 2 := by
    unfold connRight; rw [dite_eq_left (by dsimp [j0]; omega)]; rfl
  have hc1L : N.connLeft w₀ j1 = N.dSite δL 3 := by
    unfold connLeft; rw [dite_eq_right (by dsimp [j1]; omega)]; rfl
  have hc1R : N.connRight w₀ j1 = N.dSite δR 2 := by
    unfold connRight; rw [dite_eq_left (by dsimp [j1]; omega)]; rfl
  have hc2L : N.connLeft w₀ j2 = N.dSite δR 3 := by
    unfold connLeft; rw [dite_eq_right (by dsimp [j2]; omega)]
    have hidx : (⟨j2.val - 1, by omega⟩ : Fin (N.len w₀)) = ⟨d + 1, hd⟩ := Fin.ext (by dsimp [j2])
    simp only [dSite, δR, hidx]
  have hcard_drop : ∀ δ₀ : N.DIdx, σ δ₀ = false →
      N.inactiveCount (Function.update σ δ₀ true) < N.inactiveCount σ := by
    intro δ₀ hδ₀
    unfold inactiveCount
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro δ hδ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
      by_cases h : δ = δ₀
      · subst h; simp at hδ
      · rwa [Function.update_of_ne h] at hδ
    · intro heq
      have hmem : δ₀ ∈ Finset.univ.filter fun δ => σ δ = false := by simp [hδ₀]
      rw [← heq] at hmem
      simp at hmem
  rcases hopp with ⟨hσL, hσR⟩ | ⟨hσL, hσR⟩
  · -- Forward orientation: `δ₁ = δL` (inactive), `δ₂ = δR` (active)
    obtain ⟨w, hw_ns, hw_ray, hw_sec⟩ := N.drop_adjacent_pair_core w₀ δL δR hδLR hσL hσR
      j0 j1 j2 hj01 hj02 hj12 2 3 2 3 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      uL uR huL_ne_uR
      (fun s => (huL_out s).1) (fun s => (huL_out s).2)
      (fun s => (huR_out s).1) (fun s => (huR_out s).2)
      (fun δ _ _ => huL_no_diag δ)
      (by rw [hc0]) (by rw [hc1L, hc1R]) (by rw [hc2L])
      hother_j rfl rfl hv hsec
    exact ⟨Function.update σ δL true, hcard_drop δL hσL, w, hw_ns, hw_ray, hw_sec⟩
  · -- Reverse orientation: `δ₁ = δR` (inactive), `δ₂ = δL` (active)
    obtain ⟨w, hw_ns, hw_ray, hw_sec⟩ := N.drop_adjacent_pair_core w₀ δR δL hδLR.symm hσR hσL
      j2 j1 j0 hj12.symm hj02.symm hj01.symm 3 2 3 2 (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      uR uL huL_ne_uR.symm
      (fun s => (huR_out s).2) (fun s => (huR_out s).1)
      (fun s => (huL_out s).2) (fun s => (huL_out s).1)
      (fun δ _ _ => huR_no_diag δ)
      (by rw [hc2L, spinDot_comm])
      (by rw [hc1L, hc1R, spinDot_comm])
      (by rw [hc0, spinDot_comm])
      (fun j hj2 hj1 hj0 s =>
        let h := hother_j j hj0 hj1 hj2 s
        ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩)
      rfl rfl hv hsec
    exact ⟨Function.update σ δR true, hcard_drop δR hσR, w, hw_ns, hw_ray, hw_sec⟩

/-! ### 6E. Main Theorem (`lem_active`) and Active-Sector Ground-Energy Equality -/

private lemma discrete_ivt_bool {m : ℕ} (f : Fin m → Bool)
    (h0 : ∃ i : Fin m, f i = false) (h1 : ∃ j : Fin m, f j = true) :
    ∃ d : ℕ, ∃ hd : d + 1 < m,
      (f ⟨d, by omega⟩ = false ∧ f ⟨d + 1, hd⟩ = true) ∨
      (f ⟨d, by omega⟩ = true ∧ f ⟨d + 1, hd⟩ = false) := by
  induction m with
  | zero => rcases h0 with ⟨i, _⟩; exact Fin.elim0 i
  | succ k ih =>
      cases k with
      | zero =>
          rcases h0 with ⟨i, hi⟩; rcases h1 with ⟨j, hj⟩
          have hij : i = j := Fin.ext (by omega)
          rw [hij, hj] at hi; exact absurd hi (by decide)
      | succ k' =>
          by_cases hdiff : f ⟨0, by omega⟩ ≠ f ⟨1, by omega⟩
          · refine ⟨0, by omega, ?_⟩
            cases hA : f ⟨0, by omega⟩ <;> cases hB : f ⟨1, by omega⟩ <;> simp_all
          · push Not at hdiff
            let f' : Fin (k' + 1) → Bool := fun i => f ⟨i.val + 1, by have := i.isLt; omega⟩
            have h0' : ∃ i : Fin (k' + 1), f' i = false := by
              rcases h0 with ⟨⟨iv, hiv⟩, hi⟩
              cases iv with
              | zero => exact ⟨⟨0, by omega⟩, by change f ⟨1, by omega⟩ = false; rw [← hdiff]; exact hi⟩
              | succ iv' => exact ⟨⟨iv', by omega⟩, hi⟩
            have h1' : ∃ j : Fin (k' + 1), f' j = true := by
              rcases h1 with ⟨⟨jv, hjv⟩, hj⟩
              cases jv with
              | zero => exact ⟨⟨0, by omega⟩, by change f ⟨1, by omega⟩ = true; rw [← hdiff]; exact hj⟩
              | succ jv' => exact ⟨⟨jv', by omega⟩, hj⟩
            obtain ⟨d, hd, hres⟩ := ih f' h0' h1'
            exact ⟨d + 1, by omega, hres⟩

/-- Any nonzero pure-sector vector with at least one inactive diamond admits a vector with
    strictly fewer inactive diamonds, equal `normSq`, and strictly lower energy. -/
theorem inactive_sector_strict_drop {σ : N.DIdx → Bool} (hinact : ∃ δ : N.DIdx, σ δ = false)
    {v : Fin (2 ^ n) → ℂ} (hv : 0 < normSq v) (hsec : N.IsInSector σ v) :
    ∃ σ' : N.DIdx → Bool,
      N.inactiveCount σ' < N.inactiveCount σ ∧
      ∃ w : Fin (2 ^ n) → ℂ,
        normSq w = normSq v ∧
        rayleigh N.ham w < rayleigh N.ham v ∧
        N.IsInSector σ' w := by
  rcases hinact with ⟨⟨w₀, d₀⟩, hδ₀⟩
  by_cases hall : ∀ d : Fin (N.len w₀), σ ⟨w₀, d⟩ = false
  · obtain ⟨w, hw_ns, hw_ray, hw_sec⟩ := N.drop_all_inactive_wire w₀ hall hv hsec
    refine ⟨fun δ => if δ.1 = w₀ then true else σ δ, ?_, w, hw_ns, hw_ray, hw_sec⟩
    unfold inactiveCount
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro δ hδ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
      by_cases hw : δ.1 = w₀
      · simp [hw] at hδ
      · simpa [hw] using hδ
    · intro heq
      have hmem : (⟨w₀, d₀⟩ : N.DIdx) ∈ Finset.univ.filter fun δ => σ δ = false := by simp [hδ₀]
      rw [← heq] at hmem
      simp at hmem
  · have hex_act : ∃ d₁ : Fin (N.len w₀), σ ⟨w₀, d₁⟩ = true := by
      by_contra hnone
      exact hall fun d => by
        cases h : σ ⟨w₀, d⟩
        · rfl
        · exact absurd ⟨d, h⟩ hnone
    obtain ⟨d, hd, hopp⟩ := discrete_ivt_bool (fun d : Fin (N.len w₀) => σ ⟨w₀, d⟩) ⟨d₀, hδ₀⟩ hex_act
    exact N.drop_adjacent_pair w₀ d hd hopp hv hsec

/-- Every nonzero pure-sector vector has an all-active vector of equal norm and energy `≤`
    (strictly `<` if any diamond was inactive). -/
lemma exists_allActive_of_sector {σ : N.DIdx → Bool}
    {v : Fin (2 ^ n) → ℂ} (hv : 0 < normSq v) (hsec : N.IsInSector σ v) :
    ∃ w : Fin (2 ^ n) → ℂ,
      normSq w = normSq v ∧
      rayleigh N.ham w ≤ rayleigh N.ham v ∧
      N.IsAllActive w := by
  suffices h : ∀ k : ℕ, ∀ (σ : N.DIdx → Bool), N.inactiveCount σ ≤ k →
      ∀ v : Fin (2 ^ n) → ℂ, 0 < normSq v → N.IsInSector σ v →
      ∃ w : Fin (2 ^ n) → ℂ, normSq w = normSq v ∧ rayleigh N.ham w ≤ rayleigh N.ham v ∧ N.IsAllActive w from
    h (N.inactiveCount σ) σ le_rfl v hv hsec
  intro k
  induction k with
  | zero =>
      intro σ hle v _ hsec
      have hzero : (Finset.univ.filter fun δ : N.DIdx => σ δ = false) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
      refine ⟨v, rfl, le_rfl, fun δ => ?_⟩
      have htrue : σ δ = true := by
        cases h : σ δ
        · exfalso
          have hmem : δ ∈ Finset.univ.filter fun δ => σ δ = false := by simp [h]
          rw [hzero] at hmem; simp at hmem
        · rfl
      have hs := hsec δ; rw [htrue] at hs; simpa using hs
  | succ k ih =>
      intro σ hle v hv hsec
      by_cases hinact : ∃ δ : N.DIdx, σ δ = false
      · obtain ⟨σ', hlt, v', hv'_ns, hv'_ray, hv'_sec⟩ := N.inactive_sector_strict_drop hinact hv hsec
        obtain ⟨w, hw_ns, hw_ray, hw_act⟩ := ih σ' (by omega) v' (by linarith) hv'_sec
        exact ⟨w, by linarith, hw_ray.trans hv'_ray.le, hw_act⟩
      · refine ⟨v, rfl, le_rfl, fun δ => ?_⟩
        have htrue : σ δ = true := by
          cases h : σ δ
          · exact absurd ⟨δ, h⟩ hinact
          · rfl
        have hs := hsec δ; rw [htrue] at hs; simpa using hs

/-- Enumeration of all diagonal qubit pairs `(diagA δ, diagB δ)` in `N`. -/
private def diagList : List (Fin n × Fin n) :=
  (Finset.univ : Finset N.DIdx).toList.map fun δ => (N.diagA δ.1 δ.2, N.diagB δ.1 δ.2)

private lemma mem_diagList_iff (p : Fin n × Fin n) :
    p ∈ N.diagList ↔ ∃ δ : N.DIdx, p = (N.diagA δ.1 δ.2, N.diagB δ.1 δ.2) := by
  simp [diagList, eq_comm]

private lemma diagList_comm_ham :
    ∀ p ∈ N.diagList, swapOp n p.1 p.2 * N.ham = N.ham * swapOp n p.1 p.2 := by
  intro p hp
  obtain ⟨δ, rfl⟩ := (N.mem_diagList_iff p).mp hp
  exact N.swapOp_comm_ham δ

private lemma diagList_pair_comm :
    ∀ p ∈ N.diagList, ∀ q ∈ N.diagList,
      swapOp n p.1 p.2 * swapOp n q.1 q.2 = swapOp n q.1 q.2 * swapOp n p.1 p.2 := by
  intro p hp q hq
  obtain ⟨δ₁, rfl⟩ := (N.mem_diagList_iff p).mp hp
  obtain ⟨δ₂, rfl⟩ := (N.mem_diagList_iff q).mp hq
  by_cases h : δ₁ = δ₂
  · subst h; rfl
  · exact swapOp_comm_swapOp_disjoint
      (N.dSite_ne (δ₁ := δ₁) (s₁ := 0) (δ₂ := δ₂) (s₂ := 0) (by simp [h]))
      (N.dSite_ne (δ₁ := δ₁) (s₁ := 0) (δ₂ := δ₂) (s₂ := 1) (by simp [h]))
      (N.dSite_ne (δ₁ := δ₁) (s₁ := 1) (δ₂ := δ₂) (s₂ := 0) (by simp [h]))
      (N.dSite_ne (δ₁ := δ₁) (s₁ := 1) (δ₂ := δ₂) (s₂ := 1) (by simp [h]))

/-- **Every nonzero state has an all-active state of equal norm and energy `≤`**:
    For any `v` with `0 < normSq v`, there exists `w` with `N.IsAllActive w`, `normSq w = normSq v`,
    and `rayleigh N.ham w ≤ rayleigh N.ham v`. -/
theorem exists_allActive_le {v : Fin (2 ^ n) → ℂ} (hv : 0 < normSq v) :
    ∃ w : Fin (2 ^ n) → ℂ,
      normSq w = normSq v ∧
      rayleigh N.ham w ≤ rayleigh N.ham v ∧
      N.IsAllActive w := by
  obtain ⟨u, hu_ns, hu_ray, _, hu_pure⟩ :=
    exists_pureSector_le N.ham_isHermitian [] N.diagList N.diagList_comm_ham N.diagList_pair_comm
      (by simp) v hv (by simp)
  classical
  let σ : N.DIdx → Bool := fun δ =>
    decide (swapOp n (N.diagA δ.1 δ.2) (N.diagB δ.1 δ.2) *ᵥ u = u)
  have hu_sec : N.IsInSector σ u := by
    intro δ
    have hmem : (N.diagA δ.1 δ.2, N.diagB δ.1 δ.2) ∈ N.diagList :=
      (N.mem_diagList_iff _).mpr ⟨δ, rfl⟩
    rcases hu_pure _ hmem with hpos | hneg
    · simp only [σ, hpos, decide_true, ↓reduceIte, one_smul]
    · have hne : swapOp n (N.diagA δ.1 δ.2) (N.diagB δ.1 δ.2) *ᵥ u ≠ u := by
        intro heq
        have hz : u = 0 := by
          ext s
          have h1 := congr_fun hneg s
          have h2 := congr_fun heq s
          simp only [Pi.neg_apply] at h1
          have h2u : (2 : ℂ) * u s = 0 := by linear_combination h1 - h2
          exact (mul_eq_zero.mp h2u).resolve_left (by norm_num)
        have hz_ns : normSq u = 0 := by rw [hz]; simp [normSq]
        linarith
      have hσf : σ δ = false := by simp [σ, hne]
      rw [ite_eq_right (by rw [hσf]; decide), neg_one_smul]
      exact hneg
  obtain ⟨w, hw_ns, hw_ray, hw_act⟩ := N.exists_allActive_of_sector (by linarith) hu_sec
  exact ⟨w, by linarith, hw_ray.trans hu_ray, hw_act⟩

/-- **Main Theorem (`lem:active`, Section 4.1 of the paper)**:
    In any diamond-wire network where every wire has length at least four, every ground state
    of `N.ham` lies in the all-active triplet sector of every diamond diagonal. -/
theorem lem_active {E : ℝ} (hmin : ∀ u : Fin (2 ^ n) → ℂ, E * normSq u ≤ rayleigh N.ham u)
    {v : Fin (2 ^ n) → ℂ} (hv : 0 < normSq v) (hray : rayleigh N.ham v = E * normSq v) :
    N.IsAllActive v := by
  by_contra hnot
  have hnot_list : ¬ ∀ p ∈ N.diagList, swapOp n p.1 p.2 *ᵥ v = v := by
    intro hall; apply hnot; intro δ
    exact hall (N.diagA δ.1 δ.2, N.diagB δ.1 δ.2) ((N.mem_diagList_iff _).mpr ⟨δ, rfl⟩)
  obtain ⟨u, hu_pos, hu_ray, hu_pure, ⟨p₀, hp₀, hu_neg⟩⟩ :=
    exists_inactive_pureSector_of_min N.ham_isHermitian hmin N.diagList
      N.diagList_comm_ham N.diagList_pair_comm hv hray hnot_list
  classical
  let σ : N.DIdx → Bool := fun δ =>
    decide (swapOp n (N.diagA δ.1 δ.2) (N.diagB δ.1 δ.2) *ᵥ u = u)
  have hu_sec : N.IsInSector σ u := by
    intro δ
    have hmem : (N.diagA δ.1 δ.2, N.diagB δ.1 δ.2) ∈ N.diagList :=
      (N.mem_diagList_iff _).mpr ⟨δ, rfl⟩
    rcases hu_pure _ hmem with hpos | hneg
    · simp only [σ, hpos, decide_true, ↓reduceIte, one_smul]
    · have hne : swapOp n (N.diagA δ.1 δ.2) (N.diagB δ.1 δ.2) *ᵥ u ≠ u := by
        intro heq
        have hz : u = 0 := by
          ext s
          have h1 := congr_fun hneg s; have h2 := congr_fun heq s
          simp only [Pi.neg_apply] at h1
          have h2u : (2 : ℂ) * u s = 0 := by linear_combination h1 - h2
          exact (mul_eq_zero.mp h2u).resolve_left (by norm_num)
        have hz_ns : normSq u = 0 := by rw [hz]; simp [normSq]
        linarith
      have hσf : σ δ = false := by simp [σ, hne]
      rw [ite_eq_right (by rw [hσf]; decide), neg_one_smul]
      exact hneg
  obtain ⟨δ₀, hδ₀_eq⟩ := (N.mem_diagList_iff p₀).mp hp₀
  have hinact : ∃ δ : N.DIdx, σ δ = false := by
    refine ⟨δ₀, ?_⟩
    rw [hδ₀_eq] at hu_neg
    have hne : swapOp n (N.diagA δ₀.1 δ₀.2) (N.diagB δ₀.1 δ₀.2) *ᵥ u ≠ u := by
      intro heq
      have hz : u = 0 := by
        ext s
        have h1 := congr_fun hu_neg s; have h2 := congr_fun heq s
        simp only [Pi.neg_apply] at h1
        have h2u : (2 : ℂ) * u s = 0 := by linear_combination h1 - h2
        exact (mul_eq_zero.mp h2u).resolve_left (by norm_num)
      have hz_ns : normSq u = 0 := by rw [hz]; simp [normSq]
      linarith
    simp [σ, hne]
  obtain ⟨_, _, w, hw_ns, hw_ray, _⟩ := N.inactive_sector_strict_drop hinact hu_pos hu_sec
  have hlo := hmin w
  rw [hw_ns] at hlo
  linarith

/-- **Active-Sector Ground-Energy Equality**:
    For any isometry `V : Matrix (Fin (2 ^ n)) (Fin d_act) ℂ` (`0 < d_act`, `Vᴴ * V = 1`) whose
    range is the all-active triplet diagonal subspace `{w | N.IsAllActive w}`,
    `groundEnergy N.ham = groundEnergy (Vᴴ * N.ham * V)`. -/
theorem groundEnergy_eq_active {d_act : ℕ} (hd : 0 < d_act)
    (V : Matrix (Fin (2 ^ n)) (Fin d_act) ℂ) (hV : Vᴴ * V = 1)
    (hV_range : ∀ w : Fin (2 ^ n) → ℂ, N.IsAllActive w ↔ ∃ u : Fin d_act → ℂ, V *ᵥ u = w) :
    groundEnergy N.ham = groundEnergy (Vᴴ * N.ham * V) := by
  have hrayV : ∀ u : Fin d_act → ℂ, rayleigh (Vᴴ * N.ham * V) u = rayleigh N.ham (V *ᵥ u) := fun u => by
    unfold rayleigh
    exact congrArg Complex.re (quad_conj N.ham V u).symm
  apply le_antisymm
  · rw [le_groundEnergy_iff hd]
    intro u hu
    rw [hrayV]
    exact groundEnergy_le_rayleigh N.ham (by rw [normSq_isometry hV, hu])
  · rw [le_groundEnergy_iff (by positivity : 0 < 2 ^ n)]
    intro v hv
    obtain ⟨w, hw_ns, hw_ray, hw_act⟩ := N.exists_allActive_le (by linarith)
    obtain ⟨u, rfl⟩ := (hV_range w).mp hw_act
    have hu : normSq u = 1 := by rw [← normSq_isometry hV, hw_ns, hv]
    calc groundEnergy (Vᴴ * N.ham * V)
        ≤ rayleigh (Vᴴ * N.ham * V) u := groundEnergy_le_rayleigh _ hu
      _ = rayleigh N.ham (V *ᵥ u) := hrayV u
      _ ≤ rayleigh N.ham v := hw_ray

end DWNetwork

end

end QMC.DiamondWires.ActiveSector
