import QMC.QMA.SpectralApprox

/-!
# Section 8 Verified Matrix & Spectral `PolyRAM` Subroutines

Lifts the verified `RAMProg 28` / `RAMProg 31` matrix primitives from `QMC.QMA.SpectralApprox`
into the higher-level verified `RAMProg` subroutines needed by the Section 8 polynomial-time
parameter compiler:

1. **Register-Lifting & Signed Integer Comparison Helpers**:
   - Generic register embedding `embCast` / `projCast` and `mapRegs_execIn_cast`.
   - Signed integer `≤`, `min`, `max` subroutines (`progZLe`, `progZMin`, `progZMax`).
2. **Spectral Projector Subroutine (`progApproxSpectralProj : RAMProg 36`)**:
   - Computes `approxSpectralProj L p S τ_int H_int` in `O(S * d³)` RAM steps, leaving `H_int`
     untouched and modifying memory only in `{baseOut, baseW, baseT1, baseT2}`.
3. **Ground-Energy Bisection Subroutine (`progBisectGroundEnergy : RAMProg 48`)**:
   - Executes the `T`-step unconditional trace bisection `bisectGroundEnergy L p S T M_nat δ_int H_int`
     in `O(T * S * d³)` RAM steps, leaving `H_int` untouched.
4. **Kato Unitary & Effective Hamiltonian Subroutines**:
   - `progApproxKatoUnitary : RAMProg 41` (`O(K * d³)` steps, leaving `P0_int, P_int` untouched).
   - `progApproxHeff : RAMProg 36` (`O(d³)` steps, leaving `P0_int, U_int, H_int` untouched).
5. **Fixed-Point Pseudoinverse (`approxPseudoinv`, `opNormBound_approxPseudoinv`, `progApproxPseudoinv`)**:
   - General-gap Newton–Schulz inverse square root error bound `opNormBound_invSqrtIter_general`.
   - Operator-norm error bound `opNormBound_approxPseudoinv` against `(H + P)⁻¹ * (1 - P)`.
   - Verified `progApproxPseudoinv : RAMProg 42` in `O(K * d³)` RAM steps.
6. **Hamiltonian & Pauli Basis Construction Primitives (`RAMProg 28`)**:
   - `progMatZero` (`O(d²)`), `intMatAddHeisBond` / `progAddHeisBond` (`O(d)`),
     `intMatAddPauliZ` / `progAddPauliZ`, `intMatAddPauliX` / `progAddPauliX`,
     `intMatAddPauliZX` / `progAddPauliZX` (`O(d)` each), and `intMatAddDiagZ` / `progAddDiagZ`.
7. **Scaled Kronecker Product (`intMatKron`, `progMatKron : RAMProg 28`)**:
   - Computes `intMatKron L A B` in `O((dA * dB)²)` RAM steps.
-/

namespace QMC.QMA.Sec8MatRAM

open Matrix BigOperators Finset
open QMC.Preconditions.BDL QMC.QMA.PolyRAM QMC.QMA.SpectralApprox

/-! ## Part 1: Register-Lifting & Signed Integer Helpers -/

section Helpers

/-- Monotone register embedding `Fin R₁ ↪ Fin R₂`. -/
def embCast {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) : Fin R₁ → Fin R₂ := Fin.castLE h

@[simp] lemma embCast_val {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) (r : Fin R₁) :
    (embCast h r).val = r.val := rfl

lemma embCast_injective {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) : Function.Injective (embCast h) :=
  fun _ _ heq => Fin.ext (by simpa [embCast] using congrArg Fin.val heq)

lemma embCast_outside {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) (r : Fin R₂) (hr : R₁ ≤ r.val) :
    ∀ r₁ : Fin R₁, embCast h r₁ ≠ r := by
  intro r₁ heq
  have h1 := r₁.isLt
  have h2 : r₁.val = r.val := by simpa [embCast] using congrArg Fin.val heq
  omega

/-- Restrict a `RAMState R₂` to `RAMState R₁` along `embCast h`. -/
def projCast {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) (s : RAMState R₂) : RAMState R₁ :=
  { regs := fun r => s.regs (embCast h r), mem := s.mem, inp := s.inp, out := s.out }

lemma liftRegs_projCast {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) (s : RAMState R₂) :
    liftRegs (embCast h) s.regs (projCast h s) = s := by
  cases s with
  | mk regs mem inp out =>
      simp only [liftRegs, projCast]
      congr 1; funext r
      by_cases hex : ∃ r₁ : Fin R₁, embCast h r₁ = r
      · simp only [hex, ↓reduceDIte, Classical.choose_spec hex]
      · simp only [hex, ↓reduceDIte]

lemma projCast_bounded {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) {s : RAMState R₂} {B M : ℕ}
    (hs : s.Bounded B M) : (projCast h s).Bounded B M :=
  ⟨fun r => hs.1 (embCast h r), hs.2.1, hs.2.2⟩

lemma projCast_mem {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) (s : RAMState R₂) :
    (projCast h s).mem = s.mem := rfl

lemma projCast_inp {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) (s : RAMState R₂) :
    (projCast h s).inp = s.inp := rfl

lemma projCast_out {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) (s : RAMState R₂) :
    (projCast h s).out = s.out := rfl

lemma mapRegs_execIn_cast {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) {P : RAMProg R₁}
    {s : RAMState R₂} {s₁' : RAMState R₁} {steps B M : ℕ}
    (hs : s.Bounded B M) (hex : P.ExecIn (projCast h s) s₁' steps B M) :
    (mapRegs (embCast h) P).ExecIn s (liftRegs (embCast h) s.regs s₁') steps B M := by
  have hl := mapRegs_execIn (embCast_injective h) hex s.regs hs.1
  rwa [liftRegs_projCast] at hl

lemma mapRegs_execIn_cast_ex {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) {P : RAMProg R₁}
    {s : RAMState R₂} {s₁' : RAMState R₁} {steps B M : ℕ}
    (hs : s.Bounded B M) (hs₁' : s₁'.Bounded B M)
    (hex : P.ExecIn (projCast h s) s₁' steps B M) :
    ∃ s' : RAMState R₂,
      (mapRegs (embCast h) P).ExecIn s s' steps B M ∧
      s'.Bounded B M ∧
      (∀ r₁ : Fin R₁, s'.regs (embCast h r₁) = s₁'.regs r₁) ∧
      (∀ r₂ : Fin R₂, R₁ ≤ r₂.val → s'.regs r₂ = s.regs r₂) ∧
      s'.mem = s₁'.mem ∧ s'.inp = s₁'.inp ∧ s'.out = s₁'.out :=
  ⟨liftRegs (embCast h) s.regs s₁', mapRegs_execIn_cast h hs hex,
    liftRegs_bounded hs₁' hs.1,
    fun r₁ => liftRegs_apply_range (embCast_injective h) s.regs s₁' r₁,
    fun r₂ hr => liftRegs_apply_outside s.regs s₁' r₂ (embCast_outside h r₂ hr),
    rfl, rfl, rfl⟩

lemma setReg_regs_hi {R : ℕ} (s : RAMState R) {r r' : Fin R} {v : ℕ}
    (h : r.val < r'.val) : (s.setReg r v).regs r' = s.regs r' := by
  have hne : r'.val ≠ r.val := by omega
  simp [hne]

lemma addr_outside_of_disj {b1 b2 d i j : ℕ}
    (hdisj : b1 + d * d ≤ b2 ∨ b2 + d * d ≤ b1) (hi : i < d) (hj : j < d) :
    b1 + i * d + j < b2 ∨ b2 + d * d ≤ b1 + i * d + j := by
  have hlt := cell_addr_lt (base := b1) hi hj
  rcases hdisj with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

lemma encInt_natCast (n : ℕ) : encInt (n : ℤ) = 2 * n := by
  unfold encInt
  have hnn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  simp [hnn]

lemma encInt_neg_natCast (n : ℕ) :
    encInt (-(n : ℤ)) = if 2 * n = 0 then 0 else 2 * n + 1 := by
  unfold encInt
  cases n with
  | zero => simp
  | succ k =>
      have hneg : ¬ (0 : ℤ) ≤ -((k + 1 : ℕ) : ℤ) := by omega
      simp only [hneg, ↓reduceIte]
      have hna : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by
        rw [Int.natAbs_neg, Int.natAbs_natCast]
      rw [hna]
      have hnz : 2 * (k + 1) ≠ 0 := by omega
      simp [hnz]

lemma div2Pow_natAbs_le (x : ℤ) (p : ℕ) : (div2Pow x p).natAbs ≤ x.natAbs := by
  unfold div2Pow
  cases x with
  | ofNat n =>
      have h2 : ((2 : ℤ) ^ p) = Int.ofNat (2 ^ p) := rfl
      rw [h2]; exact Nat.div_le_self n (2 ^ p)
  | negSucc n =>
      have h2 : ((2 : ℤ) ^ p) = Int.ofNat (2 ^ p) := rfl
      have h3 : Int.tdiv (Int.negSucc n) (Int.ofNat (2 ^ p)) = -Int.ofNat ((n + 1) / 2 ^ p) := rfl
      rw [h2, h3, Int.natAbs_neg]
      exact Nat.div_le_self (n + 1) (2 ^ p)

lemma div2Pow_one_natAbs_le (x : ℤ) : (div2Pow x 1).natAbs = x.natAbs / 2 := by
  unfold div2Pow
  cases x with
  | ofNat n => rfl
  | negSucc n =>
      have h2 : ((2 : ℤ) ^ 1) = Int.ofNat 2 := rfl
      have h3 : Int.tdiv (Int.negSucc n) (Int.ofNat 2) = -Int.ofNat ((n + 1) / 2) := rfl
      rw [h2, h3, Int.natAbs_neg]; rfl

lemma natAbs_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma intMatMul_entry_natAbs_le {d : ℕ} (L V : ℕ) {A B : IntMat d}
    (hA : ∀ i j, (A i j).natAbs ≤ V) (hB : ∀ i j, (B i j).natAbs ≤ V)
    (i j : Fin d) : (intMatMul L A B i j).natAbs ≤ d * (V * V) := by
  refine (div2Pow_natAbs_le _ L).trans ?_
  calc (∑ k : Fin d, A i k * B k j).natAbs
      ≤ ∑ k : Fin d, (A i k * B k j).natAbs := natAbs_finset_sum_le _ _
    _ ≤ ∑ _k : Fin d, (V * V) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hA i k) (hB k j)
    _ = d * (V * V) := by simp

/-- Signed comparison `dst := if x ≤ y then 1 else 0` where `a = encInt x`, `b = encInt y`,
    using only scratch registers `19..27` (`rZ0..rTwo`). -/
def progZLe (a b dst : MatReg) : RAMProg 28 :=
  seqList [
    progZSub b a dst,
    .setConst rTwo 2,
    .mod dst rTwo rZ0,
    .setConst rOne 1,
    .sub rOne rZ0 dst
  ]

theorem progZLe_execIn (a b dst : MatReg) (ha : a.val < 19) (hb : b.val < 19) (hdst : dst.val < 19)
    {s : RAMState 28} {x y : ℤ} {B M : ℕ}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B)
    (hax : s.regs a = encInt x) (hby : s.regs b = encInt y)
    (hresB : 2 * (x.natAbs + y.natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      (progZLe a b dst).ExecIn s s' 26 B M ∧
      s'.Bounded B M ∧
      s'.regs dst = (if x ≤ y then 1 else 0) ∧
      (∀ r : MatReg, r.val < 19 → r ≠ dst → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 4 ≤ 2 ^ B := by calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  have h1_len : (bitsOfNat 1).length ≤ B := by simp [bitsOfNat]; omega
  obtain ⟨s1, hp1, bd1, hdst1, hlow1, hm1, hi1, ho1⟩ :=
    progZSub_execIn b a dst hb ha hdst hs_bd hB hby hax (by omega)
  let s2 := s1.setReg rTwo 2
  have hp2 : (RAMProg.setConst rTwo 2).ExecIn s1 s2 1 B M := execIn_setConst bd1 h2_len
  have bd2 : s2.Bounded B M := bd1.setReg h2_len
  have hs2_dst : s2.regs dst = encInt (y - x) := by
    have hne : dst.val ≠ 27 := by omega
    simp [s2, hne, hdst1]
  have hs2_two : s2.regs rTwo = 2 := by simp [s2]
  let s3 := s2.setReg rZ0 (if 0 ≤ y - x then 0 else 1)
  have hp3 : (RAMProg.mod dst rTwo rZ0).ExecIn s2 s3 1 B M := by
    have h := execIn_mod (a := dst) (b := rTwo) (dst := rZ0) bd2
    rwa [hs2_dst, hs2_two, encInt_mod_two] at h
  have bd3 : s3.Bounded B M := (hp3.choose_spec.2.invariants).2.1
  let s4 := s3.setReg rOne 1
  have hp4 : (RAMProg.setConst rOne 1).ExecIn s3 s4 1 B M := execIn_setConst bd3 h1_len
  have bd4 : s4.Bounded B M := bd3.setReg h1_len
  have hs4_one : s4.regs rOne = 1 := by simp [s4]
  have hs4_z0 : s4.regs rZ0 = if 0 ≤ y - x then 0 else 1 := by simp [s4, s3]
  let s5 := s4.setReg dst (1 - (if 0 ≤ y - x then 0 else 1))
  have hp5 : (RAMProg.sub rOne rZ0 dst).ExecIn s4 s5 1 B M := by
    have h := execIn_sub (a := rOne) (b := rZ0) (dst := dst) bd4
    rwa [hs4_one, hs4_z0] at h
  have bd5 : s5.Bounded B M := (hp5.choose_spec.2.invariants).2.1
  refine ⟨s5, (hp1.seq (hp2.seq (hp3.seq (hp4.seq hp5)))).mono (by omega) le_rfl le_rfl,
    bd5, by simp only [s5, setReg_regs_apply, ↓reduceIte]; split_ifs <;> omega,
    ?_, by simp [s5, s4, s3, s2, hm1],
    by simp [s5, s4, s3, s2, hi1], by simp [s5, s4, s3, s2, ho1]⟩
  intro r hr hne
  have h0 : r.val ≠ dst.val := Fin.val_ne_of_ne hne
  have h1 : r.val ≠ 26 := by omega
  have h2 : r.val ≠ 19 := by omega
  have h3 : r.val ≠ 27 := by omega
  simp [s5, s4, s3, s2, h0, h1, h2, h3, hlow1 r hr hne]

/-- Signed minimum `dst := encInt (min x y)` where `a = encInt x`, `b = encInt y`,
    assuming `dst ≠ a` and `dst ≠ b`. -/
def progZMin (a b dst : MatReg) : RAMProg 28 :=
  seqList [
    progZLe a b dst,
    .ifNz dst (.copy a dst) (.copy b dst)
  ]

theorem progZMin_execIn (a b dst : MatReg) (ha : a.val < 19) (hb : b.val < 19) (hdst : dst.val < 19)
    (hda : dst ≠ a) (hdb : dst ≠ b)
    {s : RAMState 28} {x y : ℤ} {B M : ℕ}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B)
    (hax : s.regs a = encInt x) (hby : s.regs b = encInt y)
    (hresB : 2 * (x.natAbs + y.natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      (progZMin a b dst).ExecIn s s' 28 B M ∧
      s'.Bounded B M ∧
      s'.regs dst = encInt (min x y) ∧
      (∀ r : MatReg, r.val < 19 → r ≠ dst → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  obtain ⟨s1, hp1, bd1, hdst1, hlow1, hm1, hi1, ho1⟩ :=
    progZLe_execIn a b dst ha hb hdst hs_bd hB hax hby hresB
  have hs1a : s1.regs a = encInt x := by rw [hlow1 a ha hda.symm, hax]
  have hs1b : s1.regs b = encInt y := by rw [hlow1 b hb hdb.symm, hby]
  let s2 := s1.setReg dst (encInt (min x y))
  have hp2 : (RAMProg.ifNz dst (.copy a dst) (.copy b dst)).ExecIn s1 s2 2 B M := by
    by_cases hxy : x ≤ y
    · have hc : s1.regs dst ≠ 0 := by simp [hdst1, hxy]
      have hcp := execIn_copy (src := a) (dst := dst) bd1
      rw [hs1a] at hcp
      have hmin : min x y = x := min_eq_left hxy
      simpa [s2, hmin] using execIn_ifNz_true (els := .copy b dst) hc hcp
    · have hc : s1.regs dst = 0 := by simp [hdst1, hxy]
      have hcp := execIn_copy (src := b) (dst := dst) bd1
      rw [hs1b] at hcp
      have hmin : min x y = y := min_eq_right (le_of_not_ge hxy)
      simpa [s2, hmin] using execIn_ifNz_false (thn := .copy a dst) hc hcp
  refine ⟨s2, (hp1.seq hp2).mono (by omega) le_rfl le_rfl,
    (hp2.choose_spec.2.invariants).2.1, by simp [s2],
    fun r hr hne => by simp [s2, Fin.val_ne_of_ne hne, hlow1 r hr hne],
    by simp [s2, hm1], by simp [s2, hi1], by simp [s2, ho1]⟩

/-- Signed maximum `dst := encInt (max x y)` where `a = encInt x`, `b = encInt y`,
    assuming `dst ≠ a` and `dst ≠ b`. -/
def progZMax (a b dst : MatReg) : RAMProg 28 :=
  seqList [
    progZLe a b dst,
    .ifNz dst (.copy b dst) (.copy a dst)
  ]

theorem progZMax_execIn (a b dst : MatReg) (ha : a.val < 19) (hb : b.val < 19) (hdst : dst.val < 19)
    (hda : dst ≠ a) (hdb : dst ≠ b)
    {s : RAMState 28} {x y : ℤ} {B M : ℕ}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B)
    (hax : s.regs a = encInt x) (hby : s.regs b = encInt y)
    (hresB : 2 * (x.natAbs + y.natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      (progZMax a b dst).ExecIn s s' 28 B M ∧
      s'.Bounded B M ∧
      s'.regs dst = encInt (max x y) ∧
      (∀ r : MatReg, r.val < 19 → r ≠ dst → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  obtain ⟨s1, hp1, bd1, hdst1, hlow1, hm1, hi1, ho1⟩ :=
    progZLe_execIn a b dst ha hb hdst hs_bd hB hax hby hresB
  have hs1a : s1.regs a = encInt x := by rw [hlow1 a ha hda.symm, hax]
  have hs1b : s1.regs b = encInt y := by rw [hlow1 b hb hdb.symm, hby]
  let s2 := s1.setReg dst (encInt (max x y))
  have hp2 : (RAMProg.ifNz dst (.copy b dst) (.copy a dst)).ExecIn s1 s2 2 B M := by
    by_cases hxy : x ≤ y
    · have hc : s1.regs dst ≠ 0 := by simp [hdst1, hxy]
      have hcp := execIn_copy (src := b) (dst := dst) bd1
      rw [hs1b] at hcp
      have hmax : max x y = y := max_eq_right hxy
      simpa [s2, hmax] using execIn_ifNz_true (els := .copy a dst) hc hcp
    · have hc : s1.regs dst = 0 := by simp [hdst1, hxy]
      have hcp := execIn_copy (src := a) (dst := dst) bd1
      rw [hs1a] at hcp
      have hmax : max x y = x := max_eq_left (le_of_not_ge hxy)
      simpa [s2, hmax] using execIn_ifNz_false (thn := .copy b dst) hc hcp
  refine ⟨s2, (hp1.seq hp2).mono (by omega) le_rfl le_rfl,
    (hp2.choose_spec.2.invariants).2.1, by simp [s2],
    fun r hr hne => by simp [s2, Fin.val_ne_of_ne hne, hlow1 r hr hne],
    by simp [s2, hm1], by simp [s2, hi1], by simp [s2, ho1]⟩

end Helpers

/-! ## Part 2: Verified Spectral Projector Subroutine (`progApproxSpectralProj : RAMProg 36`) -/

section SpectralProjProg

private lemma le_31_36 : 31 ≤ 36 := by decide
private lemma le_28_36 : 28 ≤ 36 := by decide

/-- Register embedding `Fin 31 ↪ Fin 36` leaving registers `31..35` free. -/
abbrev emb31 : Fin 31 → Fin 36 := embCast le_31_36

/-- Register embedding `Fin 28 ↪ Fin 36`. -/
abbrev emb28_36 : Fin 28 → Fin 36 := embCast le_28_36

lemma emb31_emb28 (r : Fin 28) : emb31 (emb28 r) = emb28_36 r := rfl

abbrev rSP_PowP : Fin 36 := 31
abbrev rSP_SavePowL : Fin 36 := 32
abbrev rSP_SaveOut : Fin 36 := 33
abbrev rSP_SaveT1 : Fin 36 := 34
abbrev rSP_SaveT2 : Fin 36 := 35

/-- Phase 1 of `progApproxSpectralProj`: saves `2^L, baseOut, baseT1, baseT2` into `32..35`,
    computes `A_int = intMatShift p (intMatSub H_int (intMatScalar d τ_int))` into `baseW`,
    and sets up registers for `progNSIter`. -/
def progSP_prep : RAMProg 36 :=
  seqList [
    seqList [.copy (emb28_36 rPow) rSP_SavePowL, .copy (emb28_36 rBaseOut) rSP_SaveOut,
      .copy (emb28_36 rBaseT1) rSP_SaveT1, .copy (emb28_36 rBaseT2) rSP_SaveT2,
      .copy rSP_SaveT1 (emb28_36 rBaseOut)],
    mapRegs emb28_36 progMatScalar,
    seqList [.copy (emb28_36 rBaseB) (emb28_36 rBaseT1), .copy rSP_SaveT1 (emb28_36 rBaseB),
      .copy rSP_SaveT2 (emb28_36 rBaseOut)],
    mapRegs emb28_36 progMatSub,
    seqList [.copy rSP_PowP (emb28_36 rPow), .copy rSP_SaveT2 (emb28_36 rBaseA),
      .copy (emb28_36 rBaseT1) (emb28_36 rBaseOut)],
    mapRegs emb28_36 progMatShift,
    seqList [.copy (emb28_36 rD) rSP_PowP, .copy rSP_SavePowL (emb28_36 rPow),
      .copy (emb28_36 rBaseOut) (emb28_36 rBaseA), .copy rSP_SaveOut (emb28_36 rBaseOut),
      .copy rSP_SaveT1 (emb28_36 rBaseT1), .copy rSP_SaveT2 (emb28_36 rBaseT2)]
  ]

/-- Phase 3 of `progApproxSpectralProj`: given `X_S` in `baseOut` and saved `d, 2^L, baseOut,
    baseT1, baseT2` in `31..35`, computes `intMatShift 1 (intMatSub (intMatId d L) X_S)` into `baseOut`. -/
def progSP_finish : RAMProg 36 :=
  seqList [
    seqList [.copy rSP_PowP (emb28_36 rD), .copy rSP_SavePowL (emb28_36 rPow),
      .setConst (emb28_36 rZ0) 2, .mul (emb28_36 rZ0) (emb28_36 rPow) (emb28_36 rScale),
      .copy rSP_SaveT1 (emb28_36 rBaseOut)],
    mapRegs emb28_36 progMatScalar,
    seqList [.copy rSP_SaveT1 (emb28_36 rBaseA), .copy rSP_SaveOut (emb28_36 rBaseB),
      .copy rSP_SaveT2 (emb28_36 rBaseOut)],
    mapRegs emb28_36 progMatSub,
    seqList [.setConst (emb28_36 rPow) 2, .copy rSP_SaveT2 (emb28_36 rBaseA),
      .copy rSP_SaveOut (emb28_36 rBaseOut)],
    mapRegs emb28_36 progMatShift
  ]

/-- Single fixed `RAMProg 36` computing `approxSpectralProj L p S τ_int H_int` in `O(S * d³)` steps.
    Entry register layout:
    - `emb28_36 rD` = `d`, `emb28_36 rPow` = `2^L`, `rSP_PowP` = `2^p`, `emb31 rIterBound` = `S`,
    - `emb28_36 rScale` = `encInt τ_int`,
    - `emb28_36 rBaseA` = `baseH` (untouched!), `emb28_36 rBaseB` = `baseW`,
    - `emb28_36 rBaseOut` = `baseOut`, `emb28_36 rBaseT1` = `baseT1`, `emb28_36 rBaseT2` = `baseT2`. -/
def progApproxSpectralProj : RAMProg 36 :=
  seqList [progSP_prep, mapRegs emb31 progNSIter, progSP_finish]

private theorem progSP_prep_execIn
    {d baseH baseW baseOut baseT1 baseT2 L p S V B M : ℕ}
    {τ_int : ℤ} {H_int : IntMat d} {s : RAMState 36}
    (hs_bd : s.Bounded B M) (hB : 3 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs (emb28_36 rD) = d)
    (hPowL : s.regs (emb28_36 rPow) = 2 ^ L)
    (hPowP : s.regs rSP_PowP = 2 ^ p)
    (hS : s.regs (emb31 rIterBound) = S)
    (hTau : s.regs (emb28_36 rScale) = encInt τ_int)
    (hBH : s.regs (emb28_36 rBaseA) = baseH)
    (hBW : s.regs (emb28_36 rBaseB) = baseW)
    (hBO : s.regs (emb28_36 rBaseOut) = baseOut)
    (hBT1 : s.regs (emb28_36 rBaseT1) = baseT1)
    (hBT2 : s.regs (emb28_36 rBaseT2) = baseT2)
    (hd_HT1 : baseH + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseH)
    (hd_HT2 : baseH + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseH)
    (hd_WT2 : baseW + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseW)
    (hd_T12 : baseT1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseT1)
    (hHB : baseH + d * d < 2 ^ B) (hWB : baseW + d * d < 2 ^ B)
    (hT1B : baseT1 + d * d < 2 ^ B) (hT2B : baseT2 + d * d < 2 ^ B)
    (hWM : baseW + d * d ≤ M) (hT1M : baseT1 + d * d ≤ M) (hT2M : baseT2 + d * d ≤ M)
    (hH : MatAt s.mem baseH d H_int)
    (hHV : ∀ i j : Fin d, (H_int i j).natAbs ≤ V)
    (hTauV : τ_int.natAbs ≤ V)
    (h4V_lt : 4 * V + 1 < 2 ^ B) :
    let prepSteps := (d * (d * 11 + 7) + 3) + (d * (d * 38 + 7) + 3) + (d * (d * 20 + 7) + 3) + 17
    ∃ s' : RAMState 36,
      progSP_prep.ExecIn s s' prepSteps B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseW d (intMatShift p (intMatSub H_int (intMatScalar d τ_int))) ∧
      (∀ addr : ℕ,
        (addr < baseW ∨ baseW + d * d ≤ addr) →
        (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
        (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
        memRead s'.mem addr = memRead s.mem addr) ∧
      s'.regs (emb28_36 rD) = d ∧ s'.regs (emb28_36 rPow) = 2 ^ L ∧
      s'.regs (emb28_36 rBaseA) = baseW ∧ s'.regs (emb28_36 rBaseOut) = baseOut ∧
      s'.regs (emb28_36 rBaseT1) = baseT1 ∧ s'.regs (emb28_36 rBaseT2) = baseT2 ∧
      s'.regs (emb31 rIterBound) = S ∧
      s'.regs rSP_PowP = d ∧ s'.regs rSP_SavePowL = 2 ^ L ∧
      s'.regs rSP_SaveOut = baseOut ∧ s'.regs rSP_SaveT1 = baseT1 ∧
      s'.regs rSP_SaveT2 = baseT2 ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro prepSteps
  set TauMat := intMatScalar d τ_int
  set Diff1 := intMatSub H_int TauMat
  have hTauMatV : ∀ i j : Fin d, (TauMat i j).natAbs ≤ V := fun i j => by
    dsimp only [TauMat, intMatScalar]; split_ifs <;> omega
  have hDiff1V : ∀ i j : Fin d, (Diff1 i j).natAbs ≤ 2 * V := fun i j => by
    dsimp only [Diff1, intMatSub]
    have h1 := Int.natAbs_sub_le (H_int i j) (TauMat i j)
    have h2 := hHV i j; have h3 := hTauMatV i j; omega
  let a1 := s.setReg rSP_SavePowL (s.regs (emb28_36 rPow))
  let a2 := a1.setReg rSP_SaveOut (a1.regs (emb28_36 rBaseOut))
  let a3 := a2.setReg rSP_SaveT1 (a2.regs (emb28_36 rBaseT1))
  let a4 := a3.setReg rSP_SaveT2 (a3.regs (emb28_36 rBaseT2))
  let a5 := a4.setReg (emb28_36 rBaseOut) (a4.regs rSP_SaveT1)
  have ha1 : (RAMProg.copy (emb28_36 rPow) rSP_SavePowL).ExecIn s a1 1 B M := execIn_copy hs_bd
  have ha2 : (RAMProg.copy (emb28_36 rBaseOut) rSP_SaveOut).ExecIn a1 a2 1 B M :=
    execIn_copy (ha1.choose_spec.2.invariants).2.1
  have ha3 : (RAMProg.copy (emb28_36 rBaseT1) rSP_SaveT1).ExecIn a2 a3 1 B M :=
    execIn_copy (ha2.choose_spec.2.invariants).2.1
  have ha4 : (RAMProg.copy (emb28_36 rBaseT2) rSP_SaveT2).ExecIn a3 a4 1 B M :=
    execIn_copy (ha3.choose_spec.2.invariants).2.1
  have ha5 : (RAMProg.copy rSP_SaveT1 (emb28_36 rBaseOut)).ExecIn a4 a5 1 B M :=
    execIn_copy (ha4.choose_spec.2.invariants).2.1
  have bda5 : a5.Bounded B M := (ha5.choose_spec.2.invariants).2.1
  obtain ⟨m1_, hm1_ex, bdm1_, hm1_T1, hm1_ag, hm1_low, hm1_in, hm1_out⟩ :=
    progMatScalar_execIn (s := projCast le_28_36 a5) (c := τ_int)
      (projCast_bounded _ bda5) (by omega) hdB
      (by simp [projCast, a5, a4, a3, a2, a1, hD])
      (by simp [projCast, a5, a4, a3, a2, a1, hBT1])
      (by simp [projCast, a5, a4, a3, a2, a1, hTau]) hT1B hT1M
  obtain ⟨m1, hm1, bdm1, hm1_inR, hm1_outR, hm1_mem, hm1_inp, hm1_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_36 bda5 bdm1_ hm1_ex
  let b1 := m1.setReg (emb28_36 rBaseT1) (m1.regs (emb28_36 rBaseB))
  let b2 := b1.setReg (emb28_36 rBaseB) (b1.regs rSP_SaveT1)
  let b3 := b2.setReg (emb28_36 rBaseOut) (b2.regs rSP_SaveT2)
  have hb1 : (RAMProg.copy (emb28_36 rBaseB) (emb28_36 rBaseT1)).ExecIn m1 b1 1 B M := execIn_copy bdm1
  have hb2 : (RAMProg.copy rSP_SaveT1 (emb28_36 rBaseB)).ExecIn b1 b2 1 B M :=
    execIn_copy (hb1.choose_spec.2.invariants).2.1
  have hb3 : (RAMProg.copy rSP_SaveT2 (emb28_36 rBaseOut)).ExecIn b2 b3 1 B M :=
    execIn_copy (hb2.choose_spec.2.invariants).2.1
  have bdb3 : b3.Bounded B M := (hb3.choose_spec.2.invariants).2.1
  have hm1_H : MatAt b3.mem baseH d H_int := by
    change MatAt m1.mem baseH d H_int; rw [hm1_mem]
    exact matAt_of_agreeOutside hd_HT1 hm1_ag hH
  have hm1_T1' : MatAt b3.mem baseT1 d TauMat := by
    change MatAt m1.mem baseT1 d TauMat; rw [hm1_mem]; exact hm1_T1
  have hm1_SavePowL : m1.regs rSP_SavePowL = 2 ^ L := by
    rw [hm1_outR _ (by decide)]; simp [a5, a4, a3, a2, a1, hPowL]
  have hm1_SaveOut : m1.regs rSP_SaveOut = baseOut := by
    rw [hm1_outR _ (by decide)]; simp [a5, a4, a3, a2, a1, hBO]
  have hm1_SaveT1 : m1.regs rSP_SaveT1 = baseT1 := by
    rw [hm1_outR _ (by decide)]; simp [a5, a4, a3, a2, a1, hBT1]
  have hm1_SaveT2 : m1.regs rSP_SaveT2 = baseT2 := by
    rw [hm1_outR _ (by decide)]; simp [a5, a4, a3, a2, a1, hBT2]
  have hm1_PowP : m1.regs rSP_PowP = 2 ^ p := by
    rw [hm1_outR _ (by decide)]; simp [a5, a4, a3, a2, a1, hPowP]
  have hm1_S : m1.regs (emb31 rIterBound) = S := by
    rw [hm1_outR _ (by decide)]; simp [a5, a4, a3, a2, a1, hS]
  have hm1_D : m1.regs (emb28_36 rD) = d := by
    rw [hm1_inR rD, hm1_low rD (by decide)]; simp [projCast, a5, a4, a3, a2, a1, hD]
  have hm1_BH : m1.regs (emb28_36 rBaseA) = baseH := by
    rw [hm1_inR rBaseA, hm1_low rBaseA (by decide)]; simp [projCast, a5, a4, a3, a2, a1, hBH]
  have hm1_BW : m1.regs (emb28_36 rBaseB) = baseW := by
    rw [hm1_inR rBaseB, hm1_low rBaseB (by decide)]; simp [projCast, a5, a4, a3, a2, a1, hBW]
  obtain ⟨m2_, hm2_ex, bdm2_, hm2_Diff1, hm2_ag, hm2_low, hm2_in, hm2_out⟩ :=
    progMatSub_execIn (s := projCast le_28_36 b3) (A := H_int) (B_mat := TauMat)
      (projCast_bounded _ bdb3) (by omega) hdB
      (by simp [projCast, b3, b2, b1, hm1_D])
      (by simp [projCast, b3, b2, b1, hm1_BH])
      (by simp [projCast, b3, b2, b1, hm1_SaveT1])
      (by simp [projCast, b3, b2, b1, hm1_SaveT2])
      hd_HT2 hd_T12 hm1_H hm1_T1' hHB hT1B hT2B hT2M
      (fun i j => by have := hHV i j; have := hTauMatV i j; omega)
  obtain ⟨m2, hm2, bdm2, hm2_inR, hm2_outR, hm2_mem, hm2_inp, hm2_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_36 bdb3 bdm2_ hm2_ex
  let c1 := m2.setReg (emb28_36 rPow) (m2.regs rSP_PowP)
  let c2 := c1.setReg (emb28_36 rBaseA) (c1.regs rSP_SaveT2)
  let c3 := c2.setReg (emb28_36 rBaseOut) (c2.regs (emb28_36 rBaseT1))
  have hc1 : (RAMProg.copy rSP_PowP (emb28_36 rPow)).ExecIn m2 c1 1 B M := execIn_copy bdm2
  have hc2 : (RAMProg.copy rSP_SaveT2 (emb28_36 rBaseA)).ExecIn c1 c2 1 B M :=
    execIn_copy (hc1.choose_spec.2.invariants).2.1
  have hc3 : (RAMProg.copy (emb28_36 rBaseT1) (emb28_36 rBaseOut)).ExecIn c2 c3 1 B M :=
    execIn_copy (hc2.choose_spec.2.invariants).2.1
  have bdc3 : c3.Bounded B M := (hc3.choose_spec.2.invariants).2.1
  have hm2_SavePowL : m2.regs rSP_SavePowL = 2 ^ L := by
    rw [hm2_outR _ (by decide)]; simp [b3, b2, b1, hm1_SavePowL]
  have hm2_SaveOut : m2.regs rSP_SaveOut = baseOut := by
    rw [hm2_outR _ (by decide)]; simp [b3, b2, b1, hm1_SaveOut]
  have hm2_SaveT1 : m2.regs rSP_SaveT1 = baseT1 := by
    rw [hm2_outR _ (by decide)]; simp [b3, b2, b1, hm1_SaveT1]
  have hm2_SaveT2 : m2.regs rSP_SaveT2 = baseT2 := by
    rw [hm2_outR _ (by decide)]; simp [b3, b2, b1, hm1_SaveT2]
  have hm2_PowP : m2.regs rSP_PowP = 2 ^ p := by
    rw [hm2_outR _ (by decide)]; simp [b3, b2, b1, hm1_PowP]
  have hm2_S : m2.regs (emb31 rIterBound) = S := by
    rw [hm2_outR _ (by decide)]; simp [b3, b2, b1, hm1_S]
  have hm2_D : m2.regs (emb28_36 rD) = d := by
    rw [hm2_inR rD, hm2_low rD (by decide)]; simp [projCast, b3, b2, b1, hm1_D]
  have hm2_T1reg : m2.regs (emb28_36 rBaseT1) = baseW := by
    rw [hm2_inR rBaseT1, hm2_low rBaseT1 (by decide)]; simp [projCast, b3, b2, b1, hm1_BW]
  have hm2_Diff1' : MatAt c3.mem baseT2 d Diff1 := by
    change MatAt m2.mem baseT2 d Diff1; rw [hm2_mem]; exact hm2_Diff1
  obtain ⟨m3_, hm3_ex, bdm3_, hm3_A, hm3_ag, hm3_low, hm3_in, hm3_out⟩ :=
    progMatShift_execIn (s := projCast le_28_36 c3) (A := Diff1) (p := p)
      (projCast_bounded _ bdc3) (by omega) hdB
      (by simp [projCast, c3, c2, c1, hm2_D])
      (by simp [projCast, c3, c2, c1, hm2_PowP])
      (by simp [projCast, c3, c2, c1, hm2_SaveT2])
      (by simp [projCast, c3, c2, c1, hm2_T1reg])
      hd_WT2.symm hm2_Diff1' hT2B hWB hWM
      (fun i j => by have := hDiff1V i j; omega)
  obtain ⟨m3, hm3, bdm3, hm3_inR, hm3_outR, hm3_mem, hm3_inp, hm3_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_36 bdc3 bdm3_ hm3_ex
  let d1 := m3.setReg rSP_PowP (m3.regs (emb28_36 rD))
  let d2 := d1.setReg (emb28_36 rPow) (d1.regs rSP_SavePowL)
  let d3 := d2.setReg (emb28_36 rBaseA) (d2.regs (emb28_36 rBaseOut))
  let d4 := d3.setReg (emb28_36 rBaseOut) (d3.regs rSP_SaveOut)
  let d5 := d4.setReg (emb28_36 rBaseT1) (d4.regs rSP_SaveT1)
  let d6 := d5.setReg (emb28_36 rBaseT2) (d5.regs rSP_SaveT2)
  have hd1 : (RAMProg.copy (emb28_36 rD) rSP_PowP).ExecIn m3 d1 1 B M := execIn_copy bdm3
  have hd2 : (RAMProg.copy rSP_SavePowL (emb28_36 rPow)).ExecIn d1 d2 1 B M :=
    execIn_copy (hd1.choose_spec.2.invariants).2.1
  have hd3 : (RAMProg.copy (emb28_36 rBaseOut) (emb28_36 rBaseA)).ExecIn d2 d3 1 B M :=
    execIn_copy (hd2.choose_spec.2.invariants).2.1
  have hd4 : (RAMProg.copy rSP_SaveOut (emb28_36 rBaseOut)).ExecIn d3 d4 1 B M :=
    execIn_copy (hd3.choose_spec.2.invariants).2.1
  have hd5 : (RAMProg.copy rSP_SaveT1 (emb28_36 rBaseT1)).ExecIn d4 d5 1 B M :=
    execIn_copy (hd4.choose_spec.2.invariants).2.1
  have hd6 : (RAMProg.copy rSP_SaveT2 (emb28_36 rBaseT2)).ExecIn d5 d6 1 B M :=
    execIn_copy (hd5.choose_spec.2.invariants).2.1
  have hm3_SavePowL : m3.regs rSP_SavePowL = 2 ^ L := by
    rw [hm3_outR _ (by decide)]; simp [c3, c2, c1, hm2_SavePowL]
  have hm3_SaveOut : m3.regs rSP_SaveOut = baseOut := by
    rw [hm3_outR _ (by decide)]; simp [c3, c2, c1, hm2_SaveOut]
  have hm3_SaveT1 : m3.regs rSP_SaveT1 = baseT1 := by
    rw [hm3_outR _ (by decide)]; simp [c3, c2, c1, hm2_SaveT1]
  have hm3_SaveT2 : m3.regs rSP_SaveT2 = baseT2 := by
    rw [hm3_outR _ (by decide)]; simp [c3, c2, c1, hm2_SaveT2]
  have hm3_S : m3.regs (emb31 rIterBound) = S := by
    rw [hm3_outR _ (by decide)]; simp [c3, c2, c1, hm2_S]
  have hm3_D : m3.regs (emb28_36 rD) = d := by
    rw [hm3_inR rD, hm3_low rD (by decide)]; simp [projCast, c3, c2, c1, hm2_D]
  have hm3_BO : m3.regs (emb28_36 rBaseOut) = baseW := by
    rw [hm3_inR rBaseOut, hm3_low rBaseOut (by decide)]; simp [projCast, c3, c2, c1, hm2_T1reg]
  have ha := ha1.seq (ha2.seq (ha3.seq (ha4.seq ha5)))
  have hb := hb1.seq (hb2.seq hb3)
  have hc := hc1.seq (hc2.seq hc3)
  have hd_ := hd1.seq (hd2.seq (hd3.seq (hd4.seq (hd5.seq hd6))))
  refine ⟨d6,
    (ha.seq (hm1.seq (hb.seq (hm2.seq (hc.seq (hm3.seq hd_)))))).mono
      (by dsimp only [prepSteps]; omega) le_rfl le_rfl,
    (hd6.choose_spec.2.invariants).2.1,
    by change MatAt m3.mem baseW d _; rw [hm3_mem]; exact hm3_A,
    fun addr hW hT1 hT2 => by
      change memRead m3.mem addr = memRead s.mem addr
      rw [hm3_mem, hm3_ag addr hW]; change memRead m2.mem addr = memRead s.mem addr
      rw [hm2_mem, hm2_ag addr hT2]; change memRead m1.mem addr = memRead s.mem addr
      rw [hm1_mem]; exact hm1_ag addr hT1,
    by simp [d6, d5, d4, d3, d2, d1, hm3_D],
    by simp [d6, d5, d4, d3, d2, d1, hm3_SavePowL],
    by simp [d6, d5, d4, d3, d2, d1, hm3_BO],
    by simp [d6, d5, d4, d3, d2, d1, hm3_SaveOut],
    by simp [d6, d5, d4, d3, d2, d1, hm3_SaveT1],
    by simp [d6, d5, d4, d3, d2, d1, hm3_SaveT2],
    by simp [d6, d5, d4, d3, d2, d1, hm3_S],
    by simp [d6, d5, d4, d3, d2, d1, hm3_D],
    by simp [d6, d5, d4, d3, d2, d1, hm3_SavePowL],
    by simp [d6, d5, d4, d3, d2, d1, hm3_SaveOut],
    by simp [d6, d5, d4, d3, d2, d1, hm3_SaveT1],
    by simp [d6, d5, d4, d3, d2, d1, hm3_SaveT2],
    by change m3.inp = s.inp; rw [hm3_inp, hm3_in]; change m2.inp = s.inp; rw [hm2_inp, hm2_in]
       change m1.inp = s.inp; rw [hm1_inp, hm1_in]; rfl,
    by change m3.out = s.out; rw [hm3_outp, hm3_out]; change m2.out = s.out; rw [hm2_outp, hm2_out]
       change m1.out = s.out; rw [hm1_outp, hm1_out]; rfl⟩

private theorem progSP_finish_execIn
    {d baseOut baseT1 baseT2 L V B M : ℕ}
    {X_S : IntMat d} {s : RAMState 36}
    (hs_bd : s.Bounded B M) (hB : 3 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hSaveD : s.regs rSP_PowP = d) (hSavePowL : s.regs rSP_SavePowL = 2 ^ L)
    (hSaveOut : s.regs rSP_SaveOut = baseOut) (hSaveT1 : s.regs rSP_SaveT1 = baseT1)
    (hSaveT2 : s.regs rSP_SaveT2 = baseT2)
    (hd_OT1 : baseOut + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseOut)
    (hd_OT2 : baseOut + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseOut)
    (hd_T12 : baseT1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseT1)
    (hOB : baseOut + d * d < 2 ^ B) (hT1B : baseT1 + d * d < 2 ^ B) (hT2B : baseT2 + d * d < 2 ^ B)
    (hOM : baseOut + d * d ≤ M) (hT1M : baseT1 + d * d ≤ M) (hT2M : baseT2 + d * d ≤ M)
    (hXS : MatAt s.mem baseOut d X_S)
    (hXSV : ∀ i j : Fin d, (X_S i j).natAbs ≤ V)
    (h2L_le_V : 2 ^ L ≤ V) (h4V_lt : 4 * V + 1 < 2 ^ B) :
    let finSteps := (d * (d * 11 + 7) + 3) + (d * (d * 38 + 7) + 3) + (d * (d * 20 + 7) + 3) + 11
    ∃ s' : RAMState 36,
      progSP_finish.ExecIn s s' finSteps B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut d (intMatShift 1 (intMatSub (intMatId d L) X_S)) ∧
      (∀ addr : ℕ,
        (addr < baseOut ∨ baseOut + d * d ≤ addr) →
        (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
        (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
        memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro finSteps
  set Diff2 := intMatSub (intMatId d L) X_S
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 8 ≤ 2 ^ B := by calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  have h22L_len : (bitsOfNat (2 * 2 ^ L)).length ≤ B := bitsLen_of_lt (by omega)
  have hIdV : ∀ i j : Fin d, (intMatId d L i j).natAbs ≤ V := fun i j => by
    dsimp only [intMatId, intMatScalar]; split_ifs
    · have : ((2 : ℤ) ^ L).natAbs = 2 ^ L := by rw [Int.natAbs_pow]; norm_num
      omega
    · simp
  have hDiff2V : ∀ i j : Fin d, (Diff2 i j).natAbs ≤ 2 * V := fun i j => by
    dsimp only [Diff2, intMatSub]
    have h1 := Int.natAbs_sub_le (intMatId d L i j) (X_S i j)
    have h2 := hIdV i j; have h3 := hXSV i j; omega
  let e1 := s.setReg (emb28_36 rD) (s.regs rSP_PowP)
  let e2 := e1.setReg (emb28_36 rPow) (e1.regs rSP_SavePowL)
  let e3 := e2.setReg (emb28_36 rZ0) 2
  let e4 := e3.setReg (emb28_36 rScale) (2 * 2 ^ L)
  let e5 := e4.setReg (emb28_36 rBaseOut) (e4.regs rSP_SaveT1)
  have he1 : (RAMProg.copy rSP_PowP (emb28_36 rD)).ExecIn s e1 1 B M := execIn_copy hs_bd
  have he2 : (RAMProg.copy rSP_SavePowL (emb28_36 rPow)).ExecIn e1 e2 1 B M :=
    execIn_copy (he1.choose_spec.2.invariants).2.1
  have bde2 : e2.Bounded B M := (he2.choose_spec.2.invariants).2.1
  have he3 : (RAMProg.setConst (emb28_36 rZ0) 2).ExecIn e2 e3 1 B M := execIn_setConst bde2 h2_len
  have bde3 : e3.Bounded B M := bde2.setReg h2_len
  have he3_z0 : e3.regs (emb28_36 rZ0) = 2 := by simp [e3]
  have he3_pow : e3.regs (emb28_36 rPow) = 2 ^ L := by simp [e3, e2, e1, hSavePowL]
  have he4 : (RAMProg.mul (emb28_36 rZ0) (emb28_36 rPow) (emb28_36 rScale)).ExecIn e3 e4 1 B M := by
    have h := execIn_mul (a := emb28_36 rZ0) (b := emb28_36 rPow) (dst := emb28_36 rScale)
      bde3 (by rw [he3_z0, he3_pow]; exact h22L_len)
    rwa [he3_z0, he3_pow] at h
  have he5 : (RAMProg.copy rSP_SaveT1 (emb28_36 rBaseOut)).ExecIn e4 e5 1 B M :=
    execIn_copy (he4.choose_spec.2.invariants).2.1
  have bde5 : e5.Bounded B M := (he5.choose_spec.2.invariants).2.1
  have he5_sc : (projCast le_28_36 e5).regs rScale = encInt ((2 : ℤ) ^ L) := by
    have h1 : encInt ((2 : ℤ) ^ L) = 2 * 2 ^ L := by simpa using encInt_natCast (2 ^ L)
    rw [h1]; simp [projCast, e5, e4]
  obtain ⟨m5_, hm5_ex, bdm5_, hm5_Id, hm5_ag, hm5_low, hm5_in, hm5_out⟩ :=
    progMatScalar_execIn (s := projCast le_28_36 e5) (c := (2 : ℤ) ^ L)
      (projCast_bounded _ bde5) (by omega) hdB
      (by simp [projCast, e5, e4, e3, e2, e1, hSaveD])
      (by simp [projCast, e5, e4, e3, e2, e1, hSaveT1])
      he5_sc hT1B hT1M
  obtain ⟨m5, hm5, bdm5, hm5_inR, hm5_outR, hm5_mem, hm5_inp, hm5_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_36 bde5 bdm5_ hm5_ex
  let f1 := m5.setReg (emb28_36 rBaseA) (m5.regs rSP_SaveT1)
  let f2 := f1.setReg (emb28_36 rBaseB) (f1.regs rSP_SaveOut)
  let f3 := f2.setReg (emb28_36 rBaseOut) (f2.regs rSP_SaveT2)
  have hf1 : (RAMProg.copy rSP_SaveT1 (emb28_36 rBaseA)).ExecIn m5 f1 1 B M := execIn_copy bdm5
  have hf2 : (RAMProg.copy rSP_SaveOut (emb28_36 rBaseB)).ExecIn f1 f2 1 B M :=
    execIn_copy (hf1.choose_spec.2.invariants).2.1
  have hf3 : (RAMProg.copy rSP_SaveT2 (emb28_36 rBaseOut)).ExecIn f2 f3 1 B M :=
    execIn_copy (hf2.choose_spec.2.invariants).2.1
  have bdf3 : f3.Bounded B M := (hf3.choose_spec.2.invariants).2.1
  have hm5_SaveOut : m5.regs rSP_SaveOut = baseOut := by
    rw [hm5_outR _ (by decide)]; simp [e5, e4, e3, e2, e1, hSaveOut]
  have hm5_SaveT1 : m5.regs rSP_SaveT1 = baseT1 := by
    rw [hm5_outR _ (by decide)]; simp [e5, e4, e3, e2, e1, hSaveT1]
  have hm5_SaveT2 : m5.regs rSP_SaveT2 = baseT2 := by
    rw [hm5_outR _ (by decide)]; simp [e5, e4, e3, e2, e1, hSaveT2]
  have hm5_D : m5.regs (emb28_36 rD) = d := by
    rw [hm5_inR rD, hm5_low rD (by decide)]; simp [projCast, e5, e4, e3, e2, e1, hSaveD]
  have hm5_Id' : MatAt f3.mem baseT1 d (intMatId d L) := by
    change MatAt m5.mem baseT1 d (intMatId d L); rw [hm5_mem]; exact hm5_Id
  have hm5_XS : MatAt f3.mem baseOut d X_S := by
    change MatAt m5.mem baseOut d X_S; rw [hm5_mem]
    exact matAt_of_agreeOutside hd_OT1 hm5_ag hXS
  obtain ⟨m6_, hm6_ex, bdm6_, hm6_Diff2, hm6_ag, hm6_low, hm6_in, hm6_out⟩ :=
    progMatSub_execIn (s := projCast le_28_36 f3) (A := intMatId d L) (B_mat := X_S)
      (projCast_bounded _ bdf3) (by omega) hdB
      (by simp [projCast, f3, f2, f1, hm5_D])
      (by simp [projCast, f3, f2, f1, hm5_SaveT1])
      (by simp [projCast, f3, f2, f1, hm5_SaveOut])
      (by simp [projCast, f3, f2, f1, hm5_SaveT2])
      hd_T12 hd_OT2 hm5_Id' hm5_XS hT1B hOB hT2B hT2M
      (fun i j => by have h1 := hIdV i j; have h2 := hXSV i j; omega)
  obtain ⟨m6, hm6, bdm6, hm6_inR, hm6_outR, hm6_mem, hm6_inp, hm6_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_36 bdf3 bdm6_ hm6_ex
  let g1 := m6.setReg (emb28_36 rPow) 2
  let g2 := g1.setReg (emb28_36 rBaseA) (g1.regs rSP_SaveT2)
  let g3 := g2.setReg (emb28_36 rBaseOut) (g2.regs rSP_SaveOut)
  have hg1 : (RAMProg.setConst (emb28_36 rPow) 2).ExecIn m6 g1 1 B M := execIn_setConst bdm6 h2_len
  have hg2 : (RAMProg.copy rSP_SaveT2 (emb28_36 rBaseA)).ExecIn g1 g2 1 B M :=
    execIn_copy (bdm6.setReg h2_len)
  have hg3 : (RAMProg.copy rSP_SaveOut (emb28_36 rBaseOut)).ExecIn g2 g3 1 B M :=
    execIn_copy (hg2.choose_spec.2.invariants).2.1
  have bdg3 : g3.Bounded B M := (hg3.choose_spec.2.invariants).2.1
  have hm6_SaveOut : m6.regs rSP_SaveOut = baseOut := by
    rw [hm6_outR _ (by decide)]; simp [f3, f2, f1, hm5_SaveOut]
  have hm6_SaveT2 : m6.regs rSP_SaveT2 = baseT2 := by
    rw [hm6_outR _ (by decide)]; simp [f3, f2, f1, hm5_SaveT2]
  have hm6_D : m6.regs (emb28_36 rD) = d := by
    rw [hm6_inR rD, hm6_low rD (by decide)]; simp [projCast, f3, f2, f1, hm5_D]
  have hm6_Diff2' : MatAt g3.mem baseT2 d Diff2 := by
    change MatAt m6.mem baseT2 d Diff2; rw [hm6_mem]; exact hm6_Diff2
  obtain ⟨m7_, hm7_ex, bdm7_, hm7_Out, hm7_ag, _, hm7_in, hm7_out⟩ :=
    progMatShift_execIn (s := projCast le_28_36 g3) (A := Diff2) (p := 1)
      (projCast_bounded _ bdg3) (by omega) hdB
      (by simp [projCast, g3, g2, g1, hm6_D])
      (by simp [projCast, g3, g2, g1])
      (by simp [projCast, g3, g2, g1, hm6_SaveT2])
      (by simp [projCast, g3, g2, g1, hm6_SaveOut])
      hd_OT2.symm hm6_Diff2' hT2B hOB hOM
      (fun i j => by have := hDiff2V i j; omega)
  obtain ⟨s', hm7, bds', _, _, hs'_mem, hs'_inp, hs'_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_36 bdg3 bdm7_ hm7_ex
  have he := he1.seq (he2.seq (he3.seq (he4.seq he5)))
  have hf := hf1.seq (hf2.seq hf3)
  have hg := hg1.seq (hg2.seq hg3)
  refine ⟨s',
    (he.seq (hm5.seq (hf.seq (hm6.seq (hg.seq hm7))))).mono (by dsimp only [finSteps]; omega) le_rfl le_rfl,
    bds', by rw [hs'_mem]; exact hm7_Out,
    fun addr hO hT1 hT2 => by
      rw [hs'_mem, hm7_ag addr hO]; change memRead m6.mem addr = memRead s.mem addr
      rw [hm6_mem, hm6_ag addr hT2]; change memRead m5.mem addr = memRead s.mem addr
      rw [hm5_mem]; exact hm5_ag addr hT1,
    by rw [hs'_inp, hm7_in]; change m6.inp = s.inp; rw [hm6_inp, hm6_in]
       change m5.inp = s.inp; rw [hm5_inp, hm5_in]; rfl,
    by rw [hs'_outp, hm7_out]; change m6.out = s.out; rw [hm6_outp, hm6_out]
       change m5.out = s.out; rw [hm5_outp, hm5_out]; rfl⟩

theorem progApproxSpectralProj_execIn
    {d baseH baseW baseOut baseT1 baseT2 L p S V B M : ℕ}
    {τ_int : ℤ} {H_int : IntMat d} {s : RAMState 36}
    (hd : 1 ≤ d) (hs_bd : s.Bounded B M) (hB : 3 ≤ B)
    (hdB : (bitsOfNat d).length ≤ B) (hSB : (bitsOfNat S).length ≤ B)
    (hD : s.regs (emb28_36 rD) = d)
    (hPowL : s.regs (emb28_36 rPow) = 2 ^ L)
    (hPowP : s.regs rSP_PowP = 2 ^ p)
    (hS : s.regs (emb31 rIterBound) = S)
    (hTau : s.regs (emb28_36 rScale) = encInt τ_int)
    (hBH : s.regs (emb28_36 rBaseA) = baseH)
    (hBW : s.regs (emb28_36 rBaseB) = baseW)
    (hBO : s.regs (emb28_36 rBaseOut) = baseOut)
    (hBT1 : s.regs (emb28_36 rBaseT1) = baseT1)
    (hBT2 : s.regs (emb28_36 rBaseT2) = baseT2)
    (hd_HW : baseH + d * d ≤ baseW ∨ baseW + d * d ≤ baseH)
    (hd_HO : baseH + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseH)
    (hd_HT1 : baseH + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseH)
    (hd_HT2 : baseH + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseH)
    (hd_WO : baseW + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseW)
    (hd_WT1 : baseW + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseW)
    (hd_WT2 : baseW + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseW)
    (hd_OT1 : baseOut + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseOut)
    (hd_OT2 : baseOut + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseOut)
    (hd_T12 : baseT1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseT1)
    (hHB : baseH + d * d < 2 ^ B) (hWB : baseW + d * d < 2 ^ B)
    (hOB : baseOut + d * d < 2 ^ B) (hT1B : baseT1 + d * d < 2 ^ B)
    (hT2B : baseT2 + d * d < 2 ^ B)
    (hWM : baseW + d * d ≤ M) (hOM : baseOut + d * d ≤ M)
    (hT1M : baseT1 + d * d ≤ M) (hT2M : baseT2 + d * d ≤ M)
    (hH : MatAt s.mem baseH d H_int)
    (hHV : ∀ i j : Fin d, (H_int i j).natAbs ≤ V)
    (hTauV : τ_int.natAbs ≤ V)
    (h2L_le_V : 2 ^ L ≤ V)
    (hIterV : ∀ j ≤ S, ∀ i k : Fin d,
      (nsIter L j (intMatShift p (intMatSub H_int (intMatScalar d τ_int))) i k).natAbs ≤ V)
    (hV_bound : 4 * (d * ((3 * V + d * V * V) * (3 * V + d * V * V))) + 1 < 2 ^ B) :
    let stepCost := 2 * (d * (d * (d * 42 + 20) + 7) + 3) + d * (d * 105 + 28) + 40
    let totSteps := (d * (d * 12 + 7) + 3) + (S * (stepCost + 4) + 3) +
      2 * (d * (d * 11 + 7) + 3) + 2 * (d * (d * 38 + 7) + 3) + 2 * (d * (d * 20 + 7) + 3) + 28
    ∃ s' : RAMState 36,
      progApproxSpectralProj.ExecIn s s' totSteps B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseH d H_int ∧
      MatAt s'.mem baseOut d (approxSpectralProj L p S τ_int H_int) ∧
      (∀ addr : ℕ,
        (addr < baseOut ∨ baseOut + d * d ≤ addr) →
        (addr < baseW ∨ baseW + d * d ≤ addr) →
        (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
        (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
        memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro stepCost totSteps
  set A_int := intMatShift p (intMatSub H_int (intMatScalar d τ_int))
  have hV1 : 1 ≤ V := le_trans Nat.one_le_two_pow h2L_le_V
  have h4V_lt : 4 * V + 1 < 2 ^ B := by
    have h1 : V ≤ 3 * V + d * V * V := by omega
    have h2 : V ≤ (3 * V + d * V * V) * (3 * V + d * V * V) :=
      h1.trans (Nat.le_mul_of_pos_right _ (by omega))
    have h3 : (3 * V + d * V * V) * (3 * V + d * V * V) ≤
        d * ((3 * V + d * V * V) * (3 * V + d * V * V)) := Nat.le_mul_of_pos_left _ hd
    omega
  obtain ⟨s1, hs1_ex, bds1, hs1_A, hs1_ag, hs1_D, hs1_PowL, hs1_BA, hs1_BO, hs1_BT1, hs1_BT2,
      hs1_S, hs1_sD, hs1_sPL, hs1_sO, hs1_sT1, hs1_sT2, hs1_in, hs1_out⟩ :=
    progSP_prep_execIn hs_bd hB hdB hD hPowL hPowP hS hTau hBH hBW hBO hBT1 hBT2
      hd_HT1 hd_HT2 hd_WT2 hd_T12 hHB hWB hT1B hT2B hWM hT1M hT2M hH hHV hTauV h4V_lt
  obtain ⟨m2_, hm2_ex, bdm2_, hm2_XS, hm2_ag, hm2_in, hm2_out⟩ :=
    progNSIter_execIn (s := projCast le_31_36 s1) (X₀ := A_int) (L := L) (S := S) (V := V)
      hd (projCast_bounded _ bds1) hB hdB hSB
      hs1_D hs1_PowL hs1_BA hs1_BO hs1_BT1 hs1_BT2 hs1_S
      hd_WO hd_WT1 hd_WT2 hd_OT1 hd_OT2 hd_T12 hWB hOB hT1B hT2B hWM hOM hT1M hT2M hs1_A
      (fun j hj => hIterV j (le_of_lt hj)) h2L_le_V hV_bound
  obtain ⟨s2, hs2_ex, bds2, _, hs2_outR, hs2_mem, hs2_inp, hs2_outp⟩ :=
    mapRegs_execIn_cast_ex le_31_36 bds1 bdm2_ hm2_ex
  obtain ⟨s3, hs3_ex, bds3, hs3_Out, hs3_ag, hs3_in, hs3_out⟩ :=
    progSP_finish_execIn (X_S := nsIter L S A_int) bds2 hB hdB
      (by rw [hs2_outR _ (by decide), hs1_sD])
      (by rw [hs2_outR _ (by decide), hs1_sPL])
      (by rw [hs2_outR _ (by decide), hs1_sO])
      (by rw [hs2_outR _ (by decide), hs1_sT1])
      (by rw [hs2_outR _ (by decide), hs1_sT2])
      hd_OT1 hd_OT2 hd_T12 hOB hT1B hT2B hOM hT1M hT2M
      (by rw [hs2_mem]; exact hm2_XS) (hIterV S le_rfl) h2L_le_V h4V_lt
  have hs3_ag_all : ∀ addr : ℕ,
      (addr < baseOut ∨ baseOut + d * d ≤ addr) →
      (addr < baseW ∨ baseW + d * d ≤ addr) →
      (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
      (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
      memRead s3.mem addr = memRead s.mem addr := by
    intro addr hO hW hT1 hT2
    rw [hs3_ag addr hO hT1 hT2, hs2_mem, hm2_ag addr hW hO hT1 hT2, projCast_mem,
      hs1_ag addr hW hT1 hT2]
  have hs3_H : MatAt s3.mem baseH d H_int := fun i j => by
    rw [hs3_ag_all _
      (addr_outside_of_disj hd_HO i.isLt j.isLt)
      (addr_outside_of_disj hd_HW i.isLt j.isLt)
      (addr_outside_of_disj hd_HT1 i.isLt j.isLt)
      (addr_outside_of_disj hd_HT2 i.isLt j.isLt)]
    exact hH i j
  refine ⟨s3,
    (hs1_ex.seq (hs2_ex.seq hs3_ex)).mono (by dsimp only [totSteps, stepCost]; omega) le_rfl le_rfl,
    bds3, hs3_H, hs3_Out, hs3_ag_all,
    by rw [hs3_in, hs2_inp, hm2_in, projCast_inp]; exact hs1_in,
    by rw [hs3_out, hs2_outp, hm2_out, projCast_out]; exact hs1_out⟩

end SpectralProjProg

/-! ## Part 3: Verified Ground-Energy Bisection Subroutine (`progBisectGroundEnergy : RAMProg 48`) -/

section BisectProg

private lemma le_28_48 : 28 ≤ 48 := by decide
private lemma le_31_48 : 31 ≤ 48 := by decide

/-- Register embedding `Fin 28 ↪ Fin 48`. -/
abbrev emb28_48 : Fin 28 → Fin 48 := embCast le_28_48

/-- Register embedding `Fin 31 ↪ Fin 48`. -/
abbrev emb31_48 : Fin 31 → Fin 48 := embCast le_31_48

lemma emb31_48_emb28 (r : Fin 28) : emb31_48 (emb28 r) = emb28_48 r := rfl

-- Persistent input registers `31..42` (never modified by `progBisectGroundEnergy`)
abbrev rBG_D : Fin 48 := 31
abbrev rBG_PowL : Fin 48 := 32
abbrev rBG_PowP : Fin 48 := 33
abbrev rBG_S : Fin 48 := 34
abbrev rBG_T : Fin 48 := 35
abbrev rBG_M : Fin 48 := 36
abbrev rBG_Delta : Fin 48 := 37
abbrev rBG_BaseH : Fin 48 := 38
abbrev rBG_BaseW : Fin 48 := 39
abbrev rBG_BaseOut : Fin 48 := 40
abbrev rBG_BaseT1 : Fin 48 := 41
abbrev rBG_BaseT2 : Fin 48 := 42
-- Working & output registers `43..47`
abbrev rBG_Lo : Fin 48 := 43
abbrev rBG_Hi : Fin 48 := 44
abbrev rBG_Idx : Fin 48 := 45
abbrev rBG_Cond : Fin 48 := 46
abbrev rBG_Res : Fin 48 := 47

/-- Unconditional bracket magnitude invariant: every bisection iterate stays inside `[-R, R]`. -/
lemma bisectStep_bracket_natAbs_le {d : ℕ} (L p S : ℕ) (δ_int : ℕ) (H_int : IntMat d)
    {R : ℕ} {lo hi : ℤ} (hlo : lo.natAbs ≤ R) (hhi : hi.natAbs ≤ R) :
    let st' := bisectStep L p S δ_int H_int (lo, hi)
    st'.1.natAbs ≤ R ∧ st'.2.natAbs ≤ R := by
  intro st'
  have hlo_b : -(R : ℤ) ≤ lo ∧ lo ≤ (R : ℤ) := by omega
  have hhi_b : -(R : ℤ) ≤ hi ∧ hi ≤ (R : ℤ) := by omega
  set mid := div2Pow (lo + hi) 1
  have hmid_na : mid.natAbs ≤ R := by
    rw [div2Pow_one_natAbs_le]
    have h1 : (lo + hi).natAbs ≤ lo.natAbs + hi.natAbs := Int.natAbs_add_le lo hi
    omega
  have hmid_b : -(R : ℤ) ≤ mid ∧ mid ≤ (R : ℤ) := by omega
  dsimp only [st', bisectStep]
  split_ifs
  · refine ⟨hlo, ?_⟩
    have h1 : min hi (mid + (δ_int : ℤ)) ≤ (R : ℤ) := le_trans (min_le_left _ _) hhi_b.2
    have h2 : -(R : ℤ) ≤ min hi (mid + (δ_int : ℤ)) := le_min hhi_b.1 (by omega)
    omega
  · refine ⟨?_, hhi⟩
    have h1 : -(R : ℤ) ≤ max lo (mid - (δ_int : ℤ)) := le_trans hlo_b.1 (le_max_left _ _)
    have h2 : max lo (mid - (δ_int : ℤ)) ≤ (R : ℤ) := max_le hlo_b.2 (by omega)
    omega

lemma bisectGroundEnergyBracket_natAbs_le {d : ℕ} (L p S T M_nat δ_int : ℕ) (H_int : IntMat d) :
    let br := (bisectStep L p S δ_int H_int)^[T] (-((M_nat : ℤ) * (2 : ℤ) ^ L), (M_nat : ℤ) * (2 : ℤ) ^ L)
    br.1.natAbs ≤ M_nat * 2 ^ L ∧ br.2.natAbs ≤ M_nat * 2 ^ L := by
  induction T with
  | zero =>
      simp only [Function.iterate_zero, id_eq]
      have hna : ((M_nat : ℤ) * (2 : ℤ) ^ L).natAbs = M_nat * 2 ^ L := by
        rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]; norm_num
      rw [Int.natAbs_neg, hna]
      exact ⟨le_rfl, le_rfl⟩
  | succ t ih =>
      simp only [Function.iterate_succ_apply']
      exact bisectStep_bracket_natAbs_le L p S δ_int H_int ih.1 ih.2

/-- Initialize `rBG_Lo := encInt (-M_nat * 2^L)` and `rBG_Hi := encInt (M_nat * 2^L)`. -/
def progBG_init : RAMProg 48 :=
  seqList [
    .mul rBG_M rBG_PowL (emb28_48 rValA),
    .setConst (emb28_48 rValB) 2,
    .mul (emb28_48 rValB) (emb28_48 rValA) rBG_Hi,
    .ifNz rBG_Hi
      (seqList [.setConst (emb28_48 rValB) 1, .add rBG_Hi (emb28_48 rValB) rBG_Lo])
      (.setConst rBG_Lo 0)
  ]

/-- Compute midpoint `rBG_Res := encInt (div2Pow (lo + hi) 1)` without modifying `31..46` or memory. -/
def progBG_mid : RAMProg 48 :=
  seqList [
    .copy rBG_Lo (emb28_48 rValA),
    .copy rBG_Hi (emb28_48 rValB),
    mapRegs emb28_48 (progZAdd rValA rValB rAcc),
    .setConst (emb28_48 rPow) 2,
    mapRegs emb28_48 (progZDiv2Pow rAcc rPow rAcc),
    .copy (emb28_48 rAcc) rBG_Res
  ]

/-- Compute `A_int = intMatShift p (intMatSub H_int (intMatScalar d mid))` into `baseW`
    and run `Out := nsIter L S A_int` (leaving `31..47` untouched). -/
def progBG_evalNS : RAMProg 48 :=
  seqList [
    seqList [.copy rBG_D (emb28_48 rD), .copy rBG_BaseT1 (emb28_48 rBaseOut),
      .copy rBG_Res (emb28_48 rScale)],
    mapRegs emb28_48 progMatScalar,
    seqList [.copy rBG_BaseH (emb28_48 rBaseA), .copy rBG_BaseT1 (emb28_48 rBaseB),
      .copy rBG_BaseT2 (emb28_48 rBaseOut)],
    mapRegs emb28_48 progMatSub,
    seqList [.copy rBG_PowP (emb28_48 rPow), .copy rBG_BaseT2 (emb28_48 rBaseA),
      .copy rBG_BaseW (emb28_48 rBaseOut)],
    mapRegs emb28_48 progMatShift,
    seqList [.copy rBG_D (emb28_48 rD), .copy rBG_PowL (emb28_48 rPow),
      .copy rBG_S (emb31_48 rIterBound), .copy rBG_BaseW (emb28_48 rBaseA),
      .copy rBG_BaseOut (emb28_48 rBaseOut), .copy rBG_BaseT1 (emb28_48 rBaseT1),
      .copy rBG_BaseT2 (emb28_48 rBaseT2)],
    mapRegs emb31_48 progNSIter
  ]

/-- Evaluate `tr2P = d * 2^L - intMatTrace Out` and update `(rBG_Lo, rBG_Hi)` for one bisection step. -/
def progBG_update : RAMProg 48 :=
  seqList [
    seqList [.copy rBG_D (emb28_48 rD), .copy rBG_BaseOut (emb28_48 rBaseA)],
    mapRegs emb28_48 progMatTrace,
    seqList [.mul rBG_D rBG_PowL (emb28_48 rValA), .setConst (emb28_48 rValB) 2,
      .mul (emb28_48 rValB) (emb28_48 rValA) (emb28_48 rValA)],
    mapRegs emb28_48 (progZSub rValA rAcc rProd),
    seqList [.setConst (emb28_48 rValB) 2, .mul (emb28_48 rValB) rBG_PowL (emb28_48 rValA)],
    mapRegs emb28_48 (progZLe rValA rProd rAcc),
    seqList [.setConst (emb28_48 rValB) 2, .mul (emb28_48 rValB) rBG_Delta (emb28_48 rValB),
      .copy rBG_Res (emb28_48 rValA)],
    .ifNz (emb28_48 rAcc)
      (seqList [
        mapRegs emb28_48 (progZAdd rValA rValB rProd),
        .copy rBG_Hi (emb28_48 rValA),
        mapRegs emb28_48 (progZMin rValA rProd rAcc),
        .copy (emb28_48 rAcc) rBG_Hi
      ])
      (seqList [
        mapRegs emb28_48 (progZSub rValA rValB rProd),
        .copy rBG_Lo (emb28_48 rValA),
        mapRegs emb28_48 (progZMax rValA rProd rAcc),
        .copy (emb28_48 rAcc) rBG_Lo
      ])
  ]

/-- Single verified bisection step program in `RAMProg 48`. -/
def progBisectStep : RAMProg 48 :=
  seqList [progBG_mid, progBG_evalNS, progBG_update]

/-- Single fixed `RAMProg 48` executing `bisectGroundEnergy L p S T M_nat δ_int H_int`
    in `O(T * S * d³)` RAM steps, returning `encInt (bisectGroundEnergy ...)` in `rBG_Res` (47)
    and leaving `H_int` and all input parameter registers `31..42` untouched. -/
def progBisectGroundEnergy : RAMProg 48 :=
  seqList [
    progBG_init,
    forLoop rBG_Idx rBG_T rBG_Cond progBisectStep,
    progBG_mid
  ]

private theorem progBG_init_execIn {M_nat L B M : ℕ} {s : RAMState 48}
    (hs_bd : s.Bounded B M) (hB : 3 ≤ B)
    (hM : s.regs rBG_M = M_nat) (hPowL : s.regs rBG_PowL = 2 ^ L)
    (hbound : 2 * (M_nat * 2 ^ L) + 1 < 2 ^ B) :
    ∃ s' : RAMState 48,
      progBG_init.ExecIn s s' 6 B M ∧
      s'.Bounded B M ∧
      s'.regs rBG_Lo = encInt (-((M_nat : ℤ) * (2 : ℤ) ^ L)) ∧
      s'.regs rBG_Hi = encInt ((M_nat : ℤ) * (2 : ℤ) ^ L) ∧
      (∀ r : Fin 48, 31 ≤ r.val → r ≠ rBG_Lo → r ≠ rBG_Hi → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 8 ≤ 2 ^ B := by calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  have h1_len : (bitsOfNat 1).length ≤ B := by simp [bitsOfNat]; omega
  have h0_len : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
  have hML_len : (bitsOfNat (M_nat * 2 ^ L)).length ≤ B := bitsLen_of_lt (by omega)
  have h2ML_len : (bitsOfNat (2 * (M_nat * 2 ^ L))).length ≤ B := bitsLen_of_lt (by omega)
  have h2ML1_len : (bitsOfNat (2 * (M_nat * 2 ^ L) + 1)).length ≤ B := bitsLen_of_lt (by omega)
  let s1 := s.setReg (emb28_48 rValA) (M_nat * 2 ^ L)
  have hp1 : (RAMProg.mul rBG_M rBG_PowL (emb28_48 rValA)).ExecIn s s1 1 B M := by
    have h := execIn_mul (a := rBG_M) (b := rBG_PowL) (dst := emb28_48 rValA) hs_bd
      (by rw [hM, hPowL]; exact hML_len)
    rwa [hM, hPowL] at h
  have bd1 : s1.Bounded B M := hs_bd.setReg hML_len
  let s2 := s1.setReg (emb28_48 rValB) 2
  have hp2 : (RAMProg.setConst (emb28_48 rValB) 2).ExecIn s1 s2 1 B M := execIn_setConst bd1 h2_len
  have bd2 : s2.Bounded B M := bd1.setReg h2_len
  have hs2A : s2.regs (emb28_48 rValA) = M_nat * 2 ^ L := by simp [s2, s1]
  have hs2B : s2.regs (emb28_48 rValB) = 2 := by simp [s2]
  let s3 := s2.setReg rBG_Hi (2 * (M_nat * 2 ^ L))
  have hp3 : (RAMProg.mul (emb28_48 rValB) (emb28_48 rValA) rBG_Hi).ExecIn s2 s3 1 B M := by
    have h := execIn_mul (a := emb28_48 rValB) (b := emb28_48 rValA) (dst := rBG_Hi) bd2
      (by rw [hs2B, hs2A]; exact h2ML_len)
    rwa [hs2B, hs2A] at h
  have bd3 : s3.Bounded B M := bd2.setReg h2ML_len
  have henc_pos : encInt ((M_nat : ℤ) * (2 : ℤ) ^ L) = 2 * (M_nat * 2 ^ L) := by
    simpa [Nat.cast_mul, Nat.cast_pow] using encInt_natCast (M_nat * 2 ^ L)
  have henc_neg : encInt (-((M_nat : ℤ) * (2 : ℤ) ^ L)) =
      if 2 * (M_nat * 2 ^ L) = 0 then 0 else 2 * (M_nat * 2 ^ L) + 1 := by
    simpa [Nat.cast_mul, Nat.cast_pow] using encInt_neg_natCast (M_nat * 2 ^ L)
  by_cases hz : 2 * (M_nat * 2 ^ L) = 0
  · let s4 := s3.setReg rBG_Lo 0
    have hp4 : (RAMProg.ifNz rBG_Hi
        (seqList [.setConst (emb28_48 rValB) 1, .add rBG_Hi (emb28_48 rValB) rBG_Lo])
        (.setConst rBG_Lo 0)).ExecIn s3 s4 2 B M :=
      execIn_ifNz_false (by simp [s3, hz]) (execIn_setConst bd3 h0_len)
    refine ⟨s4, (hp1.seq (hp2.seq (hp3.seq hp4))).mono (by omega) le_rfl le_rfl,
      bd3.setReg h0_len, by simp [s4, henc_neg, hz], by simp [s4, s3, henc_pos],
      fun r hr hlo hhi => by
        have h1 : r.val ≠ 43 := Fin.val_ne_of_ne hlo
        have h2 : r.val ≠ 44 := Fin.val_ne_of_ne hhi
        have h3 : r.val ≠ 17 := by omega
        have h4 : r.val ≠ 16 := by omega
        simp [s4, s3, s2, s1, h1, h2, h3, h4], rfl, rfl, rfl⟩
  · let s4a := s3.setReg (emb28_48 rValB) 1
    let s4 := s4a.setReg rBG_Lo (2 * (M_nat * 2 ^ L) + 1)
    have h4a : (RAMProg.setConst (emb28_48 rValB) 1).ExecIn s3 s4a 1 B M := execIn_setConst bd3 h1_len
    have bd4a : s4a.Bounded B M := bd3.setReg h1_len
    have h4b : (RAMProg.add rBG_Hi (emb28_48 rValB) rBG_Lo).ExecIn s4a s4 1 B M := by
      have ha : s4a.regs rBG_Hi = 2 * (M_nat * 2 ^ L) := by simp [s4a, s3]
      have hb : s4a.regs (emb28_48 rValB) = 1 := by simp [s4a]
      have h := execIn_add (a := rBG_Hi) (b := emb28_48 rValB) (dst := rBG_Lo) bd4a
        (by rw [ha, hb]; exact h2ML1_len)
      rwa [ha, hb] at h
    have hp4 : (RAMProg.ifNz rBG_Hi
        (seqList [.setConst (emb28_48 rValB) 1, .add rBG_Hi (emb28_48 rValB) rBG_Lo])
        (.setConst rBG_Lo 0)).ExecIn s3 s4 3 B M :=
      execIn_ifNz_true (by simp [s3, hz]) (h4a.seq h4b)
    refine ⟨s4, (hp1.seq (hp2.seq (hp3.seq hp4))).mono (by omega) le_rfl le_rfl,
      bd4a.setReg h2ML1_len, by simp [s4, henc_neg, hz], by simp [s4, s4a, s3, henc_pos],
      fun r hr hlo hhi => by
        have h1 : r.val ≠ 43 := Fin.val_ne_of_ne hlo
        have h2 : r.val ≠ 44 := Fin.val_ne_of_ne hhi
        have h3 : r.val ≠ 17 := by omega
        have h4 : r.val ≠ 16 := by omega
        simp [s4, s4a, s3, s2, s1, h1, h2, h3, h4], rfl, rfl, rfl⟩

private theorem progBG_mid_execIn {lo hi : ℤ} {B M : ℕ} {s : RAMState 48}
    (hs_bd : s.Bounded B M) (hB : 3 ≤ B)
    (hLo : s.regs rBG_Lo = encInt lo) (hHi : s.regs rBG_Hi = encInt hi)
    (hbound : 2 * (lo.natAbs + hi.natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 48,
      progBG_mid.ExecIn s s' 30 B M ∧
      s'.Bounded B M ∧
      s'.regs rBG_Res = encInt (div2Pow (lo + hi) 1) ∧
      (∀ r : Fin 48, 31 ≤ r.val → r ≠ rBG_Res → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 8 ≤ 2 ^ B := by calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  let s1 := s.setReg (emb28_48 rValA) (s.regs rBG_Lo)
  let s2 := s1.setReg (emb28_48 rValB) (s1.regs rBG_Hi)
  have hp1 : (RAMProg.copy rBG_Lo (emb28_48 rValA)).ExecIn s s1 1 B M := execIn_copy hs_bd
  have hp2 : (RAMProg.copy rBG_Hi (emb28_48 rValB)).ExecIn s1 s2 1 B M :=
    execIn_copy (hp1.choose_spec.2.invariants).2.1
  have bd2 : s2.Bounded B M := (hp2.choose_spec.2.invariants).2.1
  obtain ⟨m1_, hm1_ex, bdm1_, hacc1, _, hm1_m, hm1_i, hm1_o⟩ :=
    progZAdd_execIn rValA rValB rAcc (by decide) (by decide) (by decide)
      (s := projCast le_28_48 s2) (projCast_bounded _ bd2) (by omega)
      (by simp [projCast, s2, s1, hLo]) (by simp [projCast, s2, s1, hHi]) hbound
  obtain ⟨m1, hm1, bdm1, hm1_inR, hm1_outR, hm1_mem, hm1_inp, hm1_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_48 bd2 bdm1_ hm1_ex
  let s3 := m1.setReg (emb28_48 rPow) 2
  have hp3 : (RAMProg.setConst (emb28_48 rPow) 2).ExecIn m1 s3 1 B M := execIn_setConst bdm1 h2_len
  have bd3 : s3.Bounded B M := bdm1.setReg h2_len
  have hsum_bd : 2 * (lo + hi).natAbs + 1 < 2 ^ B := by
    have := Int.natAbs_add_le lo hi; omega
  obtain ⟨m2_, hm2_ex, bdm2_, hacc2, _, hm2_m, hm2_i, hm2_o⟩ :=
    progZDiv2Pow_execIn rAcc rPow rAcc (by decide) (by decide) (by decide)
      (s := projCast le_28_48 s3) (projCast_bounded _ bd3) (by omega) (L := 1)
      (by simp [projCast, s3, hm1_inR rAcc, hacc1])
      (by simp [projCast, s3]) hsum_bd
  obtain ⟨m2, hm2, bdm2, hm2_inR, hm2_outR, hm2_mem, hm2_inp, hm2_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_48 bd3 bdm2_ hm2_ex
  let s' := m2.setReg rBG_Res (m2.regs (emb28_48 rAcc))
  have hp4 : (RAMProg.copy (emb28_48 rAcc) rBG_Res).ExecIn m2 s' 1 B M := execIn_copy bdm2
  refine ⟨s',
    (hp1.seq (hp2.seq (hm1.seq (hp3.seq (hm2.seq hp4))))).mono (by omega) le_rfl le_rfl,
    (hp4.choose_spec.2.invariants).2.1,
    by simp [s', hm2_inR rAcc, hacc2],
    fun r hr hne => by
      have h0 : r.val ≠ 47 := Fin.val_ne_of_ne hne
      have h1 : r.val ≠ 1 := by omega
      have h2 : r.val ≠ 16 := by omega
      have h3 : r.val ≠ 17 := by omega
      have ha : s'.regs r = m2.regs r := by simp [s', h0]
      have hb : s3.regs r = m1.regs r := by simp [s3, h1]
      rw [ha, hm2_outR r (by omega), hb, hm1_outR r (by omega)]
      simp [s2, s1, h2, h3],
    by change m2.mem = s.mem; rw [hm2_mem, hm2_m]; change m1.mem = s.mem; rw [hm1_mem, hm1_m]; rfl,
    by change m2.inp = s.inp; rw [hm2_inp, hm2_i]; change m1.inp = s.inp; rw [hm1_inp, hm1_i]; rfl,
    by change m2.out = s.out; rw [hm2_outp, hm2_o]; change m1.out = s.out; rw [hm1_outp, hm1_o]; rfl⟩

private theorem progBG_evalNS_execIn
    {d baseH baseW baseOut baseT1 baseT2 L p S V B M : ℕ}
    {mid : ℤ} {H_int : IntMat d} {s : RAMState 48}
    (hd : 1 ≤ d) (hs_bd : s.Bounded B M) (hB : 3 ≤ B)
    (hdB : (bitsOfNat d).length ≤ B) (hSB : (bitsOfNat S).length ≤ B)
    (hD : s.regs rBG_D = d) (hPowL : s.regs rBG_PowL = 2 ^ L)
    (hPowP : s.regs rBG_PowP = 2 ^ p) (hS : s.regs rBG_S = S)
    (hBH : s.regs rBG_BaseH = baseH) (hBW : s.regs rBG_BaseW = baseW)
    (hBO : s.regs rBG_BaseOut = baseOut) (hBT1 : s.regs rBG_BaseT1 = baseT1)
    (hBT2 : s.regs rBG_BaseT2 = baseT2) (hMid : s.regs rBG_Res = encInt mid)
    (hd_HT1 : baseH + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseH)
    (hd_HT2 : baseH + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseH)
    (hd_WO : baseW + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseW)
    (hd_WT1 : baseW + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseW)
    (hd_WT2 : baseW + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseW)
    (hd_OT1 : baseOut + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseOut)
    (hd_OT2 : baseOut + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseOut)
    (hd_T12 : baseT1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseT1)
    (hHB : baseH + d * d < 2 ^ B) (hWB : baseW + d * d < 2 ^ B)
    (hOB : baseOut + d * d < 2 ^ B) (hT1B : baseT1 + d * d < 2 ^ B)
    (hT2B : baseT2 + d * d < 2 ^ B)
    (hWM : baseW + d * d ≤ M) (hOM : baseOut + d * d ≤ M)
    (hT1M : baseT1 + d * d ≤ M) (hT2M : baseT2 + d * d ≤ M)
    (hH : MatAt s.mem baseH d H_int)
    (hHV : ∀ i j : Fin d, (H_int i j).natAbs ≤ V)
    (hMidV : mid.natAbs ≤ V)
    (h2L_le_V : 2 ^ L ≤ V)
    (hIterV : ∀ j < S, ∀ i k : Fin d,
      (nsIter L j (intMatShift p (intMatSub H_int (intMatScalar d mid))) i k).natAbs ≤ V)
    (hV_bound : 4 * (d * ((3 * V + d * V * V) * (3 * V + d * V * V))) + 1 < 2 ^ B) :
    let stepCost := 2 * (d * (d * (d * 42 + 20) + 7) + 3) + d * (d * 105 + 28) + 40
    let evalSteps := (d * (d * 11 + 7) + 3) + (d * (d * 38 + 7) + 3) + (d * (d * 20 + 7) + 3) +
      ((d * (d * 12 + 7) + 3) + (S * (stepCost + 4) + 3)) + 16
    ∃ s' : RAMState 48,
      progBG_evalNS.ExecIn s s' evalSteps B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut d (nsIter L S (intMatShift p (intMatSub H_int (intMatScalar d mid)))) ∧
      (∀ addr : ℕ,
        (addr < baseOut ∨ baseOut + d * d ≤ addr) →
        (addr < baseW ∨ baseW + d * d ≤ addr) →
        (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
        (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
        memRead s'.mem addr = memRead s.mem addr) ∧
      (∀ r : Fin 48, 31 ≤ r.val → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro stepCost evalSteps
  set MidMat := intMatScalar d mid
  set Diff := intMatSub H_int MidMat
  set A_int := intMatShift p Diff
  have hV1 : 1 ≤ V := le_trans Nat.one_le_two_pow h2L_le_V
  have h4V_lt : 4 * V + 1 < 2 ^ B := by
    have h1 : V ≤ 3 * V + d * V * V := by omega
    have h2 : V ≤ (3 * V + d * V * V) * (3 * V + d * V * V) :=
      h1.trans (Nat.le_mul_of_pos_right _ (by omega))
    have h3 : (3 * V + d * V * V) * (3 * V + d * V * V) ≤
        d * ((3 * V + d * V * V) * (3 * V + d * V * V)) := Nat.le_mul_of_pos_left _ hd
    omega
  have hMidMatV : ∀ i j : Fin d, (MidMat i j).natAbs ≤ V := fun i j => by
    dsimp only [MidMat, intMatScalar]; split_ifs <;> omega
  have hDiffV : ∀ i j : Fin d, (Diff i j).natAbs ≤ 2 * V := fun i j => by
    dsimp only [Diff, intMatSub]
    have h1 := Int.natAbs_sub_le (H_int i j) (MidMat i j)
    have h2 := hHV i j; have h3 := hMidMatV i j; omega
  -- Step 1: `T1 := intMatScalar d mid`
  let a1 := s.setReg (emb28_48 rD) (s.regs rBG_D)
  let a2 := a1.setReg (emb28_48 rBaseOut) (a1.regs rBG_BaseT1)
  let a3 := a2.setReg (emb28_48 rScale) (a2.regs rBG_Res)
  have ha1 : (RAMProg.copy rBG_D (emb28_48 rD)).ExecIn s a1 1 B M := execIn_copy hs_bd
  have ha2 : (RAMProg.copy rBG_BaseT1 (emb28_48 rBaseOut)).ExecIn a1 a2 1 B M :=
    execIn_copy (ha1.choose_spec.2.invariants).2.1
  have ha3 : (RAMProg.copy rBG_Res (emb28_48 rScale)).ExecIn a2 a3 1 B M :=
    execIn_copy (ha2.choose_spec.2.invariants).2.1
  have bda3 : a3.Bounded B M := (ha3.choose_spec.2.invariants).2.1
  have ha_hi : ∀ r : Fin 48, 31 ≤ r.val → a3.regs r = s.regs r := fun r hr => by
    have h1 : r.val ≠ 7 := by omega
    have h2 : r.val ≠ 4 := by omega
    have h3 : r.val ≠ 0 := by omega
    simp [a3, a2, a1, h1, h2, h3]
  obtain ⟨m1_, hm1_ex, bdm1_, hm1_T1, hm1_ag, hm1_low, hm1_in, hm1_out⟩ :=
    progMatScalar_execIn (s := projCast le_28_48 a3) (c := mid)
      (projCast_bounded _ bda3) (by omega) hdB
      (by simp [projCast, a3, a2, a1, hD])
      (by simp [projCast, a3, a2, a1, hBT1])
      (by simp [projCast, a3, a2, a1, hMid]) hT1B hT1M
  obtain ⟨m1, hm1, bdm1, hm1_inR, hm1_outR, hm1_mem, hm1_inp, hm1_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_48 bda3 bdm1_ hm1_ex
  have hm1_hi : ∀ r : Fin 48, 31 ≤ r.val → m1.regs r = s.regs r := fun r hr => by
    rw [hm1_outR r (by omega), ha_hi r hr]
  -- Step 2: `T2 := H - T1`
  let b1 := m1.setReg (emb28_48 rBaseA) (m1.regs rBG_BaseH)
  let b2 := b1.setReg (emb28_48 rBaseB) (b1.regs rBG_BaseT1)
  let b3 := b2.setReg (emb28_48 rBaseOut) (b2.regs rBG_BaseT2)
  have hb1 : (RAMProg.copy rBG_BaseH (emb28_48 rBaseA)).ExecIn m1 b1 1 B M := execIn_copy bdm1
  have hb2 : (RAMProg.copy rBG_BaseT1 (emb28_48 rBaseB)).ExecIn b1 b2 1 B M :=
    execIn_copy (hb1.choose_spec.2.invariants).2.1
  have hb3 : (RAMProg.copy rBG_BaseT2 (emb28_48 rBaseOut)).ExecIn b2 b3 1 B M :=
    execIn_copy (hb2.choose_spec.2.invariants).2.1
  have bdb3 : b3.Bounded B M := (hb3.choose_spec.2.invariants).2.1
  have hb_hi : ∀ r : Fin 48, 31 ≤ r.val → b3.regs r = s.regs r := fun r hr => by
    have h1 : r.val ≠ 4 := by omega
    have h2 : r.val ≠ 3 := by omega
    have h3 : r.val ≠ 2 := by omega
    simp [b3, b2, b1, h1, h2, h3, hm1_hi r hr]
  have hm1_D : m1.regs (emb28_48 rD) = d := by
    rw [hm1_inR rD, hm1_low rD (by decide)]; simp [projCast, a3, a2, a1, hD]
  have hm1_H : MatAt b3.mem baseH d H_int := by
    change MatAt m1.mem baseH d H_int; rw [hm1_mem]
    exact matAt_of_agreeOutside hd_HT1 hm1_ag hH
  have hm1_T1' : MatAt b3.mem baseT1 d MidMat := by
    change MatAt m1.mem baseT1 d MidMat; rw [hm1_mem]; exact hm1_T1
  obtain ⟨m2_, hm2_ex, bdm2_, hm2_Diff, hm2_ag, hm2_low, hm2_in, hm2_out⟩ :=
    progMatSub_execIn (s := projCast le_28_48 b3) (A := H_int) (B_mat := MidMat)
      (projCast_bounded _ bdb3) (by omega) hdB
      (by simp [projCast, b3, b2, b1, hm1_D])
      (by simp [projCast, b3, b2, b1, hm1_hi rBG_BaseH (by decide), hBH])
      (by simp [projCast, b3, b2, b1, hm1_hi rBG_BaseT1 (by decide), hBT1])
      (by simp [projCast, b3, b2, b1, hm1_hi rBG_BaseT2 (by decide), hBT2])
      hd_HT2 hd_T12 hm1_H hm1_T1' hHB hT1B hT2B hT2M
      (fun i j => by have := hHV i j; have := hMidMatV i j; omega)
  obtain ⟨m2, hm2, bdm2, hm2_inR, hm2_outR, hm2_mem, hm2_inp, hm2_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_48 bdb3 bdm2_ hm2_ex
  have hm2_hi : ∀ r : Fin 48, 31 ≤ r.val → m2.regs r = s.regs r := fun r hr => by
    rw [hm2_outR r (by omega), hb_hi r hr]
  -- Step 3: `W := intMatShift p T2`
  let c1 := m2.setReg (emb28_48 rPow) (m2.regs rBG_PowP)
  let c2 := c1.setReg (emb28_48 rBaseA) (c1.regs rBG_BaseT2)
  let c3 := c2.setReg (emb28_48 rBaseOut) (c2.regs rBG_BaseW)
  have hc1 : (RAMProg.copy rBG_PowP (emb28_48 rPow)).ExecIn m2 c1 1 B M := execIn_copy bdm2
  have hc2 : (RAMProg.copy rBG_BaseT2 (emb28_48 rBaseA)).ExecIn c1 c2 1 B M :=
    execIn_copy (hc1.choose_spec.2.invariants).2.1
  have hc3 : (RAMProg.copy rBG_BaseW (emb28_48 rBaseOut)).ExecIn c2 c3 1 B M :=
    execIn_copy (hc2.choose_spec.2.invariants).2.1
  have bdc3 : c3.Bounded B M := (hc3.choose_spec.2.invariants).2.1
  have hc_hi : ∀ r : Fin 48, 31 ≤ r.val → c3.regs r = s.regs r := fun r hr => by
    have h1 : r.val ≠ 4 := by omega
    have h2 : r.val ≠ 2 := by omega
    have h3 : r.val ≠ 1 := by omega
    simp [c3, c2, c1, h1, h2, h3, hm2_hi r hr]
  have hm2_D : m2.regs (emb28_48 rD) = d := by
    rw [hm2_inR rD, hm2_low rD (by decide)]; simp [projCast, b3, b2, b1, hm1_D]
  have hm2_Diff' : MatAt c3.mem baseT2 d Diff := by
    change MatAt m2.mem baseT2 d Diff; rw [hm2_mem]; exact hm2_Diff
  obtain ⟨m3_, hm3_ex, bdm3_, hm3_A, hm3_ag, _, hm3_in, hm3_out⟩ :=
    progMatShift_execIn (s := projCast le_28_48 c3) (A := Diff) (p := p)
      (projCast_bounded _ bdc3) (by omega) hdB
      (by simp [projCast, c3, c2, c1, hm2_D])
      (by simp [projCast, c3, c2, c1, hm2_hi rBG_PowP (by decide), hPowP])
      (by simp [projCast, c3, c2, c1, hm2_hi rBG_BaseT2 (by decide), hBT2])
      (by simp [projCast, c3, c2, c1, hm2_hi rBG_BaseW (by decide), hBW])
      hd_WT2.symm hm2_Diff' hT2B hWB hWM
      (fun i j => by have := hDiffV i j; omega)
  obtain ⟨m3, hm3, bdm3, _, hm3_outR, hm3_mem, hm3_inp, hm3_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_48 bdc3 bdm3_ hm3_ex
  have hm3_hi : ∀ r : Fin 48, 31 ≤ r.val → m3.regs r = s.regs r := fun r hr => by
    rw [hm3_outR r (by omega), hc_hi r hr]
  -- Step 4: `Out := nsIter L S W`
  let d1 := m3.setReg (emb28_48 rD) (m3.regs rBG_D)
  let d2 := d1.setReg (emb28_48 rPow) (d1.regs rBG_PowL)
  let d3 := d2.setReg (emb31_48 rIterBound) (d2.regs rBG_S)
  let d4 := d3.setReg (emb28_48 rBaseA) (d3.regs rBG_BaseW)
  let d5 := d4.setReg (emb28_48 rBaseOut) (d4.regs rBG_BaseOut)
  let d6 := d5.setReg (emb28_48 rBaseT1) (d5.regs rBG_BaseT1)
  let d7 := d6.setReg (emb28_48 rBaseT2) (d6.regs rBG_BaseT2)
  have hd1 : (RAMProg.copy rBG_D (emb28_48 rD)).ExecIn m3 d1 1 B M := execIn_copy bdm3
  have hd2 : (RAMProg.copy rBG_PowL (emb28_48 rPow)).ExecIn d1 d2 1 B M :=
    execIn_copy (hd1.choose_spec.2.invariants).2.1
  have hd3 : (RAMProg.copy rBG_S (emb31_48 rIterBound)).ExecIn d2 d3 1 B M :=
    execIn_copy (hd2.choose_spec.2.invariants).2.1
  have hd4 : (RAMProg.copy rBG_BaseW (emb28_48 rBaseA)).ExecIn d3 d4 1 B M :=
    execIn_copy (hd3.choose_spec.2.invariants).2.1
  have hd5 : (RAMProg.copy rBG_BaseOut (emb28_48 rBaseOut)).ExecIn d4 d5 1 B M :=
    execIn_copy (hd4.choose_spec.2.invariants).2.1
  have hd6 : (RAMProg.copy rBG_BaseT1 (emb28_48 rBaseT1)).ExecIn d5 d6 1 B M :=
    execIn_copy (hd5.choose_spec.2.invariants).2.1
  have hd7 : (RAMProg.copy rBG_BaseT2 (emb28_48 rBaseT2)).ExecIn d6 d7 1 B M :=
    execIn_copy (hd6.choose_spec.2.invariants).2.1
  have bdd7 : d7.Bounded B M := (hd7.choose_spec.2.invariants).2.1
  have hd_hi : ∀ r : Fin 48, 31 ≤ r.val → d7.regs r = s.regs r := fun r hr => by
    have h1 : r.val ≠ 6 := by omega
    have h2 : r.val ≠ 5 := by omega
    have h3 : r.val ≠ 4 := by omega
    have h4 : r.val ≠ 2 := by omega
    have h5 : r.val ≠ 29 := by omega
    have h6 : r.val ≠ 1 := by omega
    have h7 : r.val ≠ 0 := by omega
    simp [d7, d6, d5, d4, d3, d2, d1, h1, h2, h3, h4, h5, h6, h7, hm3_hi r hr]
  have hm3_A' : MatAt d7.mem baseW d A_int := by
    change MatAt m3.mem baseW d A_int; rw [hm3_mem]; exact hm3_A
  obtain ⟨m4_, hm4_ex, bdm4_, hm4_XS, hm4_ag, hm4_in, hm4_out⟩ :=
    progNSIter_execIn (s := projCast le_31_48 d7) (X₀ := A_int) (L := L) (S := S) (V := V)
      hd (projCast_bounded _ bdd7) hB hdB hSB
      (by
        change d7.regs (emb31_48 (emb28 rD)) = d
        rw [emb31_48_emb28]
        simp [d7, d6, d5, d4, d3, d2, d1, hm3_hi rBG_D (by decide), hD])
      (by simp [projCast, d7, d6, d5, d4, d3, d2, d1, hm3_hi rBG_PowL (by decide), hPowL])
      (by simp [projCast, d7, d6, d5, d4, d3, d2, d1, hm3_hi rBG_BaseW (by decide), hBW])
      (by simp [projCast, d7, d6, d5, d4, d3, d2, d1, hm3_hi rBG_BaseOut (by decide), hBO])
      (by simp [projCast, d7, d6, d5, d4, d3, d2, d1, hm3_hi rBG_BaseT1 (by decide), hBT1])
      (by simp [projCast, d7, d6, d5, d4, d3, d2, d1, hm3_hi rBG_BaseT2 (by decide), hBT2])
      (by simp [projCast, d7, d6, d5, d4, d3, d2, d1, hm3_hi rBG_S (by decide), hS])
      hd_WO hd_WT1 hd_WT2 hd_OT1 hd_OT2 hd_T12 hWB hOB hT1B hT2B hWM hOM hT1M hT2M hm3_A'
      hIterV h2L_le_V hV_bound
  obtain ⟨s', hm4, bds', _, hs'_outR, hs'_mem, hs'_inp, hs'_outp⟩ :=
    mapRegs_execIn_cast_ex le_31_48 bdd7 bdm4_ hm4_ex
  have ha := ha1.seq (ha2.seq ha3)
  have hb := hb1.seq (hb2.seq hb3)
  have hc := hc1.seq (hc2.seq hc3)
  have hd_ := hd1.seq (hd2.seq (hd3.seq (hd4.seq (hd5.seq (hd6.seq hd7)))))
  refine ⟨s',
    (ha.seq (hm1.seq (hb.seq (hm2.seq (hc.seq (hm3.seq (hd_.seq hm4))))))).mono
      (by dsimp only [evalSteps, stepCost]; omega) le_rfl le_rfl,
    bds', by rw [hs'_mem]; exact hm4_XS,
    fun addr hO hW hT1 hT2 => by
      rw [hs'_mem, hm4_ag addr hW hO hT1 hT2, projCast_mem]
      change memRead m3.mem addr = memRead s.mem addr
      rw [hm3_mem, hm3_ag addr hW, projCast_mem]
      change memRead m2.mem addr = memRead s.mem addr
      rw [hm2_mem, hm2_ag addr hT2, projCast_mem]
      change memRead m1.mem addr = memRead s.mem addr
      rw [hm1_mem, hm1_ag addr hT1, projCast_mem]; rfl,
    fun r hr => by rw [hs'_outR r hr, hd_hi r hr],
    by rw [hs'_inp, hm4_in, projCast_inp]; change m3.inp = s.inp; rw [hm3_inp, hm3_in, projCast_inp]
       change m2.inp = s.inp; rw [hm2_inp, hm2_in, projCast_inp]
       change m1.inp = s.inp; rw [hm1_inp, hm1_in, projCast_inp]; rfl,
    by rw [hs'_outp, hm4_out, projCast_out]; change m3.out = s.out; rw [hm3_outp, hm3_out, projCast_out]
       change m2.out = s.out; rw [hm2_outp, hm2_out, projCast_out]
       change m1.out = s.out; rw [hm1_outp, hm1_out, projCast_out]; rfl⟩

private theorem progBG_update_execIn
    {d baseOut L δ_int V B M : ℕ} {lo hi mid : ℤ} {X_S : IntMat d} {s : RAMState 48}
    (hd : 1 ≤ d) (hs_bd : s.Bounded B M) (hB : 3 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rBG_D = d) (hPowL : s.regs rBG_PowL = 2 ^ L)
    (hDelta : s.regs rBG_Delta = δ_int) (hBO : s.regs rBG_BaseOut = baseOut)
    (hLo : s.regs rBG_Lo = encInt lo) (hHi : s.regs rBG_Hi = encInt hi)
    (hMid : s.regs rBG_Res = encInt mid)
    (hOB : baseOut + d * d < 2 ^ B)
    (hXS : MatAt s.mem baseOut d X_S)
    (hXSV : ∀ i : Fin d, (X_S i i).natAbs ≤ V)
    (h2L_le_V : 2 ^ L ≤ V)
    (hLoV : lo.natAbs ≤ V) (hHiV : hi.natAbs ≤ V)
    (hMidDeltaV : mid.natAbs + δ_int ≤ V)
    (hV_bound : 4 * (d * ((3 * V + d * V * V) * (3 * V + d * V * V))) + 1 < 2 ^ B) :
    let tr2P : ℤ := (d : ℤ) * (2 : ℤ) ^ L - intMatTrace X_S
    let nextLo : ℤ := if (2 : ℤ) ^ L ≤ tr2P then lo else max lo (mid - (δ_int : ℤ))
    let nextHi : ℤ := if (2 : ℤ) ^ L ≤ tr2P then min hi (mid + (δ_int : ℤ)) else hi
    ∃ s' : RAMState 48,
      progBG_update.ExecIn s s' (d * 26 + 115) B M ∧
      s'.Bounded B M ∧
      s'.regs rBG_Lo = encInt nextLo ∧
      s'.regs rBG_Hi = encInt nextHi ∧
      (∀ r : Fin 48, 31 ≤ r.val → r ≠ rBG_Lo → r ≠ rBG_Hi → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  intro tr2P nextLo nextHi
  have hV1 : 1 ≤ V := le_trans Nat.one_le_two_pow h2L_le_V
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 8 ≤ 2 ^ B := by calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  have hdV_lt : 6 * (d * V) + 1 < 2 ^ B := by
    have h1 : 3 * V ≤ 3 * V + d * V * V := by omega
    have h2 : 9 * V ≤ (3 * V) * (3 * V) := by nlinarith
    have h3 : (3 * V) * (3 * V) ≤ (3 * V + d * V * V) * (3 * V + d * V * V) := Nat.mul_le_mul h1 h1
    have h4 : d * (9 * V) ≤ d * ((3 * V + d * V * V) * (3 * V + d * V * V)) :=
      Nat.mul_le_mul_left d (h2.trans h3)
    have h5 : d * (9 * V) = 9 * (d * V) := by ring
    omega
  have hV_le_dV : V ≤ d * V := Nat.le_mul_of_pos_left V hd
  have htr_le : (intMatTrace X_S).natAbs ≤ d * V := by
    unfold intMatTrace
    calc (∑ i : Fin d, X_S i i).natAbs
        ≤ ∑ i : Fin d, (X_S i i).natAbs := natAbs_finset_sum_le _ _
      _ ≤ ∑ _i : Fin d, V := Finset.sum_le_sum fun i _ => hXSV i
      _ = d * V := by simp
  have hd2L_le : d * 2 ^ L ≤ d * V := Nat.mul_le_mul_left d h2L_le_V
  have htr2P_le : tr2P.natAbs ≤ 2 * (d * V) := by
    dsimp only [tr2P]
    have h1 := Int.natAbs_sub_le ((d : ℤ) * (2 : ℤ) ^ L) (intMatTrace X_S)
    have h2 : ((d : ℤ) * (2 : ℤ) ^ L).natAbs = d * 2 ^ L := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]; norm_num
    omega
  -- 1. Compute `rAcc := encInt (intMatTrace X_S)`
  let a1 := s.setReg (emb28_48 rD) (s.regs rBG_D)
  let a2 := a1.setReg (emb28_48 rBaseA) (a1.regs rBG_BaseOut)
  have ha1 : (RAMProg.copy rBG_D (emb28_48 rD)).ExecIn s a1 1 B M := execIn_copy hs_bd
  have ha2 : (RAMProg.copy rBG_BaseOut (emb28_48 rBaseA)).ExecIn a1 a2 1 B M :=
    execIn_copy (ha1.choose_spec.2.invariants).2.1
  have bda2 : a2.Bounded B M := (ha2.choose_spec.2.invariants).2.1
  have ha_hi : ∀ r : Fin 48, 31 ≤ r.val → a2.regs r = s.regs r := fun r hr => by
    have h1 : r.val ≠ 2 := by omega
    have h2 : r.val ≠ 0 := by omega
    simp [a2, a1, h1, h2]
  obtain ⟨m1_, hm1_ex, bdm1_, htr1, _, hm1_m, hm1_i, hm1_o⟩ :=
    progMatTrace_execIn (s := projCast le_28_48 a2) (A := X_S) (V := V)
      (projCast_bounded _ bda2) (by omega) hdB
      (by simp [projCast, a2, a1, hD]) (by simp [projCast, a2, a1, hBO])
      hXS hOB hXSV (by omega)
  obtain ⟨m1, hm1, bdm1, hm1_inR, hm1_outR, hm1_mem, hm1_inp, hm1_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_48 bda2 bdm1_ hm1_ex
  have hm1_hi : ∀ r : Fin 48, 31 ≤ r.val → m1.regs r = s.regs r := fun r hr => by
    rw [hm1_outR r (by omega), ha_hi r hr]
  -- 2. Compute `rProd := encInt tr2P`
  let b1 := m1.setReg (emb28_48 rValA) (d * 2 ^ L)
  have hb1 : (RAMProg.mul rBG_D rBG_PowL (emb28_48 rValA)).ExecIn m1 b1 1 B M := by
    have h1 : m1.regs rBG_D = d := by rw [hm1_hi _ (by decide), hD]
    have h2 : m1.regs rBG_PowL = 2 ^ L := by rw [hm1_hi _ (by decide), hPowL]
    have h := execIn_mul (a := rBG_D) (b := rBG_PowL) (dst := emb28_48 rValA) bdm1
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    rwa [h1, h2] at h
  have bdb1 : b1.Bounded B M := bdm1.setReg (bitsLen_of_lt (by omega))
  let b2 := b1.setReg (emb28_48 rValB) 2
  have hb2 : (RAMProg.setConst (emb28_48 rValB) 2).ExecIn b1 b2 1 B M := execIn_setConst bdb1 h2_len
  have bdb2 : b2.Bounded B M := bdb1.setReg h2_len
  let b3 := b2.setReg (emb28_48 rValA) (2 * (d * 2 ^ L))
  have hb3 : (RAMProg.mul (emb28_48 rValB) (emb28_48 rValA) (emb28_48 rValA)).ExecIn b2 b3 1 B M := by
    have h1 : b2.regs (emb28_48 rValB) = 2 := by simp [b2]
    have h2 : b2.regs (emb28_48 rValA) = d * 2 ^ L := by simp [b2, b1]
    have h := execIn_mul (a := emb28_48 rValB) (b := emb28_48 rValA) (dst := emb28_48 rValA) bdb2
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    rwa [h1, h2] at h
  have bdb3 : b3.Bounded B M := bdb2.setReg (bitsLen_of_lt (by omega))
  have hb_hi : ∀ r : Fin 48, 31 ≤ r.val → b3.regs r = s.regs r := fun r hr => by
    have h1 : r.val ≠ 16 := by omega
    have h2 : r.val ≠ 17 := by omega
    simp [b3, b2, b1, h1, h2, hm1_hi r hr]
  have hb3_A : (projCast le_28_48 b3).regs rValA = encInt ((d : ℤ) * (2 : ℤ) ^ L) := by
    have henc : encInt ((d : ℤ) * (2 : ℤ) ^ L) = 2 * (d * 2 ^ L) := by
      simpa [Nat.cast_mul, Nat.cast_pow] using encInt_natCast (d * 2 ^ L)
    rw [henc]; simp [projCast, b3]
  have hb3_Acc : (projCast le_28_48 b3).regs rAcc = encInt (intMatTrace X_S) := by
    simp [projCast, b3, b2, b1, hm1_inR rAcc, htr1]
  obtain ⟨m2_, hm2_ex, bdm2_, hprod2, _, hm2_m, hm2_i, hm2_o⟩ :=
    progZSub_execIn rValA rAcc rProd (by decide) (by decide) (by decide)
      (s := projCast le_28_48 b3) (projCast_bounded _ bdb3) (by omega) hb3_A hb3_Acc
      (by
        have hna : ((d : ℤ) * (2 : ℤ) ^ L).natAbs = d * 2 ^ L := by
          rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]; norm_num
        omega)
  obtain ⟨m2, hm2, bdm2, hm2_inR, hm2_outR, hm2_mem, hm2_inp, hm2_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_48 bdb3 bdm2_ hm2_ex
  have hm2_hi : ∀ r : Fin 48, 31 ≤ r.val → m2.regs r = s.regs r := fun r hr => by
    rw [hm2_outR r (by omega), hb_hi r hr]
  -- 3. Test `2^L ≤ tr2P` into `rAcc`
  let c1 := m2.setReg (emb28_48 rValB) 2
  have hc1 : (RAMProg.setConst (emb28_48 rValB) 2).ExecIn m2 c1 1 B M := execIn_setConst bdm2 h2_len
  have bdc1 : c1.Bounded B M := bdm2.setReg h2_len
  let c2 := c1.setReg (emb28_48 rValA) (2 * 2 ^ L)
  have hc2 : (RAMProg.mul (emb28_48 rValB) rBG_PowL (emb28_48 rValA)).ExecIn c1 c2 1 B M := by
    have h1 : c1.regs (emb28_48 rValB) = 2 := by simp [c1]
    have h2 : c1.regs rBG_PowL = 2 ^ L := by simp [c1, hm2_hi rBG_PowL (by decide), hPowL]
    have h := execIn_mul (a := emb28_48 rValB) (b := rBG_PowL) (dst := emb28_48 rValA) bdc1
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    rwa [h1, h2] at h
  have bdc2 : c2.Bounded B M := bdc1.setReg (bitsLen_of_lt (by omega))
  have hc_hi : ∀ r : Fin 48, 31 ≤ r.val → c2.regs r = s.regs r := fun r hr => by
    have h1 : r.val ≠ 16 := by omega
    have h2 : r.val ≠ 17 := by omega
    simp [c2, c1, h1, h2, hm2_hi r hr]
  have hc2_A : (projCast le_28_48 c2).regs rValA = encInt ((2 : ℤ) ^ L) := by
    have henc : encInt ((2 : ℤ) ^ L) = 2 * 2 ^ L := by simpa using encInt_natCast (2 ^ L)
    rw [henc]; simp [projCast, c2]
  have hc2_P : (projCast le_28_48 c2).regs rProd = encInt tr2P := by
    simp [projCast, c2, c1, hm2_inR rProd, hprod2]; rfl
  obtain ⟨m3_, hm3_ex, bdm3_, hcond3, _, hm3_m, hm3_i, hm3_o⟩ :=
    progZLe_execIn rValA rProd rAcc (by decide) (by decide) (by decide)
      (s := projCast le_28_48 c2) (projCast_bounded _ bdc2) (by omega) hc2_A hc2_P
      (by
        have hna : ((2 : ℤ) ^ L).natAbs = 2 ^ L := by rw [Int.natAbs_pow]; norm_num
        omega)
  obtain ⟨m3, hm3, bdm3, hm3_inR, hm3_outR, hm3_mem, hm3_inp, hm3_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_48 bdc2 bdm3_ hm3_ex
  have hm3_hi : ∀ r : Fin 48, 31 ≤ r.val → m3.regs r = s.regs r := fun r hr => by
    rw [hm3_outR r (by omega), hc_hi r hr]
  -- 4. Prepare `rValB := encInt δ_int`, `rValA := encInt mid`
  let e1 := m3.setReg (emb28_48 rValB) 2
  have he1 : (RAMProg.setConst (emb28_48 rValB) 2).ExecIn m3 e1 1 B M := execIn_setConst bdm3 h2_len
  have bde1 : e1.Bounded B M := bdm3.setReg h2_len
  let e2 := e1.setReg (emb28_48 rValB) (2 * δ_int)
  have he2 : (RAMProg.mul (emb28_48 rValB) rBG_Delta (emb28_48 rValB)).ExecIn e1 e2 1 B M := by
    have h1 : e1.regs (emb28_48 rValB) = 2 := by simp [e1]
    have h2 : e1.regs rBG_Delta = δ_int := by simp [e1, hm3_hi rBG_Delta (by decide), hDelta]
    have h := execIn_mul (a := emb28_48 rValB) (b := rBG_Delta) (dst := emb28_48 rValB) bde1
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    rwa [h1, h2] at h
  have bde2 : e2.Bounded B M := bde1.setReg (bitsLen_of_lt (by omega))
  let e3 := e2.setReg (emb28_48 rValA) (e2.regs rBG_Res)
  have he3 : (RAMProg.copy rBG_Res (emb28_48 rValA)).ExecIn e2 e3 1 B M := execIn_copy bde2
  have bde3 : e3.Bounded B M := (he3.choose_spec.2.invariants).2.1
  have he_hi : ∀ r : Fin 48, 31 ≤ r.val → e3.regs r = s.regs r := fun r hr => by
    have h1 : r.val ≠ 16 := by omega
    have h2 : r.val ≠ 17 := by omega
    simp [e3, e2, e1, h1, h2, hm3_hi r hr]
  have he3_A : (projCast le_28_48 e3).regs rValA = encInt mid := by
    simp [projCast, e3, e2, e1, hm3_hi rBG_Res (by decide), hMid]
  have he3_B : (projCast le_28_48 e3).regs rValB = encInt (δ_int : ℤ) := by
    rw [encInt_natCast]; simp [projCast, e3, e2]
  have he3_Acc : e3.regs (emb28_48 rAcc) = if (2 : ℤ) ^ L ≤ tr2P then 1 else 0 := by
    simp [e3, e2, e1, hm3_inR rAcc, hcond3]
  have hmem_e3 : e3.mem = s.mem := by
    change m3.mem = s.mem; rw [hm3_mem, hm3_m]; change m2.mem = s.mem; rw [hm2_mem, hm2_m]
    change m1.mem = s.mem; rw [hm1_mem, hm1_m]; rfl
  have hinp_e3 : e3.inp = s.inp := by
    change m3.inp = s.inp; rw [hm3_inp, hm3_i]; change m2.inp = s.inp; rw [hm2_inp, hm2_i]
    change m1.inp = s.inp; rw [hm1_inp, hm1_i]; rfl
  have hout_e3 : e3.out = s.out := by
    change m3.out = s.out; rw [hm3_outp, hm3_o]; change m2.out = s.out; rw [hm2_outp, hm2_o]
    change m1.out = s.out; rw [hm1_outp, hm1_o]; rfl
  have ha := ha1.seq ha2
  have hb := hb1.seq (hb2.seq hb3)
  have hc := hc1.seq hc2
  have he := he1.seq (he2.seq he3)
  -- 5. Branch on `2^L ≤ tr2P`
  by_cases hcond : (2 : ℤ) ^ L ≤ tr2P
  · obtain ⟨f1_, hf1_ex, bdf1_, hmd1, _, hf1_m, hf1_i, hf1_o⟩ :=
      progZAdd_execIn rValA rValB rProd (by decide) (by decide) (by decide)
        (s := projCast le_28_48 e3) (projCast_bounded _ bde3) (by omega) he3_A he3_B
        (by rw [Int.natAbs_natCast]; omega)
    obtain ⟨f1, hf1, bdf1, hf1_inR, hf1_outR, hf1_mem, hf1_inp, hf1_outp⟩ :=
      mapRegs_execIn_cast_ex le_28_48 bde3 bdf1_ hf1_ex
    let f2 := f1.setReg (emb28_48 rValA) (f1.regs rBG_Hi)
    have hf2 : (RAMProg.copy rBG_Hi (emb28_48 rValA)).ExecIn f1 f2 1 B M := execIn_copy bdf1
    have bdf2 : f2.Bounded B M := (hf2.choose_spec.2.invariants).2.1
    have hf2_A : (projCast le_28_48 f2).regs rValA = encInt hi := by
      simp [projCast, f2, hf1_outR rBG_Hi (by decide), he_hi rBG_Hi (by decide), hHi]
    have hf2_P : (projCast le_28_48 f2).regs rProd = encInt (mid + (δ_int : ℤ)) := by
      simp [projCast, f2, hf1_inR rProd, hmd1]
    obtain ⟨f3_, hf3_ex, bdf3_, hmin3, _, hf3_m, hf3_i, hf3_o⟩ :=
      progZMin_execIn rValA rProd rAcc (by decide) (by decide) (by decide) (by decide) (by decide)
        (s := projCast le_28_48 f2) (projCast_bounded _ bdf2) (by omega) hf2_A hf2_P
        (by
          have h1 := Int.natAbs_add_le mid (δ_int : ℤ)
          rw [Int.natAbs_natCast] at h1; omega)
    obtain ⟨f3, hf3, bdf3, hf3_inR, hf3_outR, hf3_mem, hf3_inp, hf3_outp⟩ :=
      mapRegs_execIn_cast_ex le_28_48 bdf2 bdf3_ hf3_ex
    let s' := f3.setReg rBG_Hi (f3.regs (emb28_48 rAcc))
    have hf4 : (RAMProg.copy (emb28_48 rAcc) rBG_Hi).ExecIn f3 s' 1 B M := execIn_copy bdf3
    have hif := execIn_ifNz_true (cond := emb28_48 rAcc)
      (els := seqList [mapRegs emb28_48 (progZSub rValA rValB rProd), .copy rBG_Lo (emb28_48 rValA),
        mapRegs emb28_48 (progZMax rValA rProd rAcc), .copy (emb28_48 rAcc) rBG_Lo])
      (by simp [he3_Acc, hcond]) (hf1.seq (hf2.seq (hf3.seq hf4)))
    refine ⟨s', (ha.seq (hm1.seq (hb.seq (hm2.seq (hc.seq (hm3.seq (he.seq hif))))))).mono
        (by omega) le_rfl le_rfl,
      (hf4.choose_spec.2.invariants).2.1,
      by simp [s', nextLo, hcond, hf3_outR rBG_Lo (by decide), f2, hf1_outR rBG_Lo (by decide),
          he_hi rBG_Lo (by decide), hLo],
      by simp [s', nextHi, hcond, hf3_inR rAcc, hmin3],
      fun r hr _ hhi => by
        have h1 : r.val ≠ 44 := Fin.val_ne_of_ne hhi
        have h2 : r.val ≠ 16 := by omega
        have ha : s'.regs r = f3.regs r := by simp [s', h1]
        have hb : f2.regs r = f1.regs r := by simp [f2, h2]
        rw [ha, hf3_outR r (by omega), hb, hf1_outR r (by omega), he_hi r hr],
      by change f3.mem = s.mem; rw [hf3_mem, hf3_m]; change f1.mem = s.mem; rw [hf1_mem, hf1_m]; exact hmem_e3,
      by change f3.inp = s.inp; rw [hf3_inp, hf3_i]; change f1.inp = s.inp; rw [hf1_inp, hf1_i]; exact hinp_e3,
      by change f3.out = s.out; rw [hf3_outp, hf3_o]; change f1.out = s.out; rw [hf1_outp, hf1_o]; exact hout_e3⟩
  · obtain ⟨f1_, hf1_ex, bdf1_, hmd1, _, hf1_m, hf1_i, hf1_o⟩ :=
      progZSub_execIn rValA rValB rProd (by decide) (by decide) (by decide)
        (s := projCast le_28_48 e3) (projCast_bounded _ bde3) (by omega) he3_A he3_B
        (by rw [Int.natAbs_natCast]; omega)
    obtain ⟨f1, hf1, bdf1, hf1_inR, hf1_outR, hf1_mem, hf1_inp, hf1_outp⟩ :=
      mapRegs_execIn_cast_ex le_28_48 bde3 bdf1_ hf1_ex
    let f2 := f1.setReg (emb28_48 rValA) (f1.regs rBG_Lo)
    have hf2 : (RAMProg.copy rBG_Lo (emb28_48 rValA)).ExecIn f1 f2 1 B M := execIn_copy bdf1
    have bdf2 : f2.Bounded B M := (hf2.choose_spec.2.invariants).2.1
    have hf2_A : (projCast le_28_48 f2).regs rValA = encInt lo := by
      simp [projCast, f2, hf1_outR rBG_Lo (by decide), he_hi rBG_Lo (by decide), hLo]
    have hf2_P : (projCast le_28_48 f2).regs rProd = encInt (mid - (δ_int : ℤ)) := by
      simp [projCast, f2, hf1_inR rProd, hmd1]
    obtain ⟨f3_, hf3_ex, bdf3_, hmax3, _, hf3_m, hf3_i, hf3_o⟩ :=
      progZMax_execIn rValA rProd rAcc (by decide) (by decide) (by decide) (by decide) (by decide)
        (s := projCast le_28_48 f2) (projCast_bounded _ bdf2) (by omega) hf2_A hf2_P
        (by
          have h1 := Int.natAbs_sub_le mid (δ_int : ℤ)
          rw [Int.natAbs_natCast] at h1; omega)
    obtain ⟨f3, hf3, bdf3, hf3_inR, hf3_outR, hf3_mem, hf3_inp, hf3_outp⟩ :=
      mapRegs_execIn_cast_ex le_28_48 bdf2 bdf3_ hf3_ex
    let s' := f3.setReg rBG_Lo (f3.regs (emb28_48 rAcc))
    have hf4 : (RAMProg.copy (emb28_48 rAcc) rBG_Lo).ExecIn f3 s' 1 B M := execIn_copy bdf3
    have hif := execIn_ifNz_false (cond := emb28_48 rAcc)
      (thn := seqList [mapRegs emb28_48 (progZAdd rValA rValB rProd), .copy rBG_Hi (emb28_48 rValA),
        mapRegs emb28_48 (progZMin rValA rProd rAcc), .copy (emb28_48 rAcc) rBG_Hi])
      (by simp [he3_Acc, hcond]) (hf1.seq (hf2.seq (hf3.seq hf4)))
    refine ⟨s', (ha.seq (hm1.seq (hb.seq (hm2.seq (hc.seq (hm3.seq (he.seq hif))))))).mono
        (by omega) le_rfl le_rfl,
      (hf4.choose_spec.2.invariants).2.1,
      by simp [s', nextLo, hcond, hf3_inR rAcc, hmax3],
      by simp [s', nextHi, hcond, hf3_outR rBG_Hi (by decide), f2, hf1_outR rBG_Hi (by decide),
          he_hi rBG_Hi (by decide), hHi],
      fun r hr hlo _ => by
        have h1 : r.val ≠ 43 := Fin.val_ne_of_ne hlo
        have h2 : r.val ≠ 16 := by omega
        have ha : s'.regs r = f3.regs r := by simp [s', h1]
        have hb : f2.regs r = f1.regs r := by simp [f2, h2]
        rw [ha, hf3_outR r (by omega), hb, hf1_outR r (by omega), he_hi r hr],
      by change f3.mem = s.mem; rw [hf3_mem, hf3_m]; change f1.mem = s.mem; rw [hf1_mem, hf1_m]; exact hmem_e3,
      by change f3.inp = s.inp; rw [hf3_inp, hf3_i]; change f1.inp = s.inp; rw [hf1_inp, hf1_i]; exact hinp_e3,
      by change f3.out = s.out; rw [hf3_outp, hf3_o]; change f1.out = s.out; rw [hf1_outp, hf1_o]; exact hout_e3⟩

/-- **Verified Dynamic Ground-Energy Bisection Theorem (`progBisectGroundEnergy_execIn`)**:
    One single fixed `RAMProg 48` executes `bisectGroundEnergy L p S T M_nat δ_int H_int`
    in `O(T * S * d³)` RAM steps, returning `encInt (bisectGroundEnergy ...)` in `rBG_Res` (47),
    leaving `H_int` and all input registers `31..42` untouched, and agreeing with initial memory
    outside `{baseOut, baseW, baseT1, baseT2}`! -/
theorem progBisectGroundEnergy_execIn
    {d baseH baseW baseOut baseT1 baseT2 L p S T M_nat δ_int V B M : ℕ}
    {H_int : IntMat d} {s : RAMState 48}
    (hd : 1 ≤ d) (hs_bd : s.Bounded B M) (hB : 3 ≤ B)
    (hdB : (bitsOfNat d).length ≤ B) (hSB : (bitsOfNat S).length ≤ B)
    (hTB : (bitsOfNat T).length ≤ B)
    (hD : s.regs rBG_D = d) (hPowL : s.regs rBG_PowL = 2 ^ L)
    (hPowP : s.regs rBG_PowP = 2 ^ p) (hS : s.regs rBG_S = S)
    (hT : s.regs rBG_T = T) (hM : s.regs rBG_M = M_nat) (hDelta : s.regs rBG_Delta = δ_int)
    (hBH : s.regs rBG_BaseH = baseH) (hBW : s.regs rBG_BaseW = baseW)
    (hBO : s.regs rBG_BaseOut = baseOut) (hBT1 : s.regs rBG_BaseT1 = baseT1)
    (hBT2 : s.regs rBG_BaseT2 = baseT2)
    (hd_HW : baseH + d * d ≤ baseW ∨ baseW + d * d ≤ baseH)
    (hd_HO : baseH + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseH)
    (hd_HT1 : baseH + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseH)
    (hd_HT2 : baseH + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseH)
    (hd_WO : baseW + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseW)
    (hd_WT1 : baseW + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseW)
    (hd_WT2 : baseW + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseW)
    (hd_OT1 : baseOut + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseOut)
    (hd_OT2 : baseOut + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseOut)
    (hd_T12 : baseT1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseT1)
    (hHB : baseH + d * d < 2 ^ B) (hWB : baseW + d * d < 2 ^ B)
    (hOB : baseOut + d * d < 2 ^ B) (hT1B : baseT1 + d * d < 2 ^ B)
    (hT2B : baseT2 + d * d < 2 ^ B)
    (hWM : baseW + d * d ≤ M) (hOM : baseOut + d * d ≤ M)
    (hT1M : baseT1 + d * d ≤ M) (hT2M : baseT2 + d * d ≤ M)
    (hH : MatAt s.mem baseH d H_int)
    (hHV : ∀ i j : Fin d, (H_int i j).natAbs ≤ V)
    (h2L_le_V : 2 ^ L ≤ V)
    (hMD_le_V : M_nat * 2 ^ L + δ_int ≤ V)
    (hIterV : ∀ t < T,
      let br := (bisectStep L p S δ_int H_int)^[t] (-((M_nat : ℤ) * (2 : ℤ) ^ L), (M_nat : ℤ) * (2 : ℤ) ^ L)
      let mid := div2Pow (br.1 + br.2) 1
      ∀ j ≤ S, ∀ i k : Fin d,
        (nsIter L j (intMatShift p (intMatSub H_int (intMatScalar d mid))) i k).natAbs ≤ V)
    (hV_bound : 4 * (d * ((3 * V + d * V * V) * (3 * V + d * V * V))) + 1 < 2 ^ B) :
    let nsStepCost := 2 * (d * (d * (d * 42 + 20) + 7) + 3) + d * (d * 105 + 28) + 40
    let bisStepCost := 30 +
      ((d * (d * 11 + 7) + 3) + (d * (d * 38 + 7) + 3) + (d * (d * 20 + 7) + 3) +
        ((d * (d * 12 + 7) + 3) + (S * (nsStepCost + 4) + 3)) + 16) +
      (d * 26 + 115)
    let totSteps := 6 + (T * (bisStepCost + 4) + 3) + 30
    ∃ s' : RAMState 48,
      progBisectGroundEnergy.ExecIn s s' totSteps B M ∧
      s'.Bounded B M ∧
      s'.regs rBG_Res = encInt (bisectGroundEnergy L p S T M_nat δ_int H_int) ∧
      MatAt s'.mem baseH d H_int ∧
      (∀ r : Fin 48, 31 ≤ r.val → r.val ≤ 42 → s'.regs r = s.regs r) ∧
      (∀ addr : ℕ,
        (addr < baseOut ∨ baseOut + d * d ≤ addr) →
        (addr < baseW ∨ baseW + d * d ≤ addr) →
        (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
        (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
        memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro nsStepCost bisStepCost totSteps
  have hV1 : 1 ≤ V := le_trans Nat.one_le_two_pow h2L_le_V
  have h4V_lt : 4 * V + 1 < 2 ^ B := by
    have h1 : V ≤ 3 * V + d * V * V := by omega
    have h2 : V ≤ (3 * V + d * V * V) * (3 * V + d * V * V) :=
      h1.trans (Nat.le_mul_of_pos_right _ (by omega))
    have h3 : (3 * V + d * V * V) * (3 * V + d * V * V) ≤
        d * ((3 * V + d * V * V) * (3 * V + d * V * V)) := Nat.le_mul_of_pos_left _ hd
    omega
  -- 1. Init bracket
  obtain ⟨s0, hs0_ex, bds0, hs0_lo, hs0_hi, hs0_pres, hs0_mem, hs0_inp, hs0_out⟩ :=
    progBG_init_execIn hs_bd hB hM hPowL (by omega)
  have hs0_in : ∀ r : Fin 48, 31 ≤ r.val → r.val ≤ 42 → s0.regs r = s.regs r := fun r hr1 hr2 =>
    hs0_pres r hr1 (by intro h; rw [h] at hr2; simp [rBG_Lo] at hr2)
      (by intro h; rw [h] at hr2; simp [rBG_Hi] at hr2)
  -- 2. Loop over `t = 0..T`
  let brAt : ℕ → ℤ × ℤ := fun t =>
    (bisectStep L p S δ_int H_int)^[t] (-((M_nat : ℤ) * (2 : ℤ) ^ L), (M_nat : ℤ) * (2 : ℤ) ^ L)
  let Inv : ℕ → RAMState 48 → Prop := fun t u =>
    u.Bounded B M ∧ u.regs rBG_Idx = t ∧ u.regs rBG_T = T ∧
    u.regs rBG_Cond = (if t < T then 1 else 0) ∧
    u.regs rBG_Lo = encInt (brAt t).1 ∧ u.regs rBG_Hi = encInt (brAt t).2 ∧
    (∀ r : Fin 48, 31 ≤ r.val → r.val ≤ 42 → u.regs r = s.regs r) ∧
    (∀ addr : ℕ,
      (addr < baseOut ∨ baseOut + d * d ≤ addr) →
      (addr < baseW ∨ baseW + d * d ≤ addr) →
      (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
      (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
      memRead u.mem addr = memRead s.mem addr) ∧
    u.inp = s.inp ∧ u.out = s.out
  have hloop := forLoop_execIn rBG_Idx rBG_T rBG_Cond (by decide) (by decide) (by decide)
    progBisectStep T bisStepCost B M (by omega) hTB Inv
    (by
      intro t ht u hU
      obtain ⟨ubd, uIdx, uT, uCond, uLo, uHi, uInRegs, uAg, uIn, uOut⟩ := hU
      have uCond1 : u.regs rBG_Cond = 1 := by simp [uCond, ht]
      refine ⟨ubd, uIdx, uT, uCond1, ?_⟩
      have hbr_bd := bisectGroundEnergyBracket_natAbs_le L p S t M_nat δ_int H_int
      have hbr1 : (brAt t).1.natAbs ≤ M_nat * 2 ^ L := hbr_bd.1
      have hbr2 : (brAt t).2.natAbs ≤ M_nat * 2 ^ L := hbr_bd.2
      have hlo_V : (brAt t).1.natAbs ≤ V := by omega
      have hhi_V : (brAt t).2.natAbs ≤ V := by omega
      set mid := div2Pow ((brAt t).1 + (brAt t).2) 1
      have hmid_na : mid.natAbs ≤ M_nat * 2 ^ L := by
        dsimp only [mid]; rw [div2Pow_one_natAbs_le]
        have := Int.natAbs_add_le (brAt t).1 (brAt t).2
        omega
      have hmid_V : mid.natAbs ≤ V := by omega
      -- Step a: `progBG_mid`
      obtain ⟨u1, hu1_ex, bdu1, hu1_res, hu1_pres, hu1_mem, hu1_in, hu1_out⟩ :=
        progBG_mid_execIn ubd hB uLo uHi (by omega)
      have hu1_H : MatAt u1.mem baseH d H_int := fun i j => by
        rw [hu1_mem, uAg _
          (addr_outside_of_disj hd_HO i.isLt j.isLt)
          (addr_outside_of_disj hd_HW i.isLt j.isLt)
          (addr_outside_of_disj hd_HT1 i.isLt j.isLt)
          (addr_outside_of_disj hd_HT2 i.isLt j.isLt)]
        exact hH i j
      have hu1_inR : ∀ r : Fin 48, 31 ≤ r.val → r.val ≤ 42 → u1.regs r = s.regs r := fun r hr1 hr2 => by
        rw [hu1_pres r hr1 (by intro h; rw [h] at hr2; simp [rBG_Res] at hr2), uInRegs r hr1 hr2]
      -- Step b: `progBG_evalNS`
      obtain ⟨u2, hu2_ex, bdu2, hu2_XS, hu2_ag, hu2_hi, hu2_in, hu2_out⟩ :=
        progBG_evalNS_execIn (mid := mid) (H_int := H_int) (V := V) hd bdu1 hB hdB hSB
          (by rw [hu1_inR _ (by decide) (by decide), hD])
          (by rw [hu1_inR _ (by decide) (by decide), hPowL])
          (by rw [hu1_inR _ (by decide) (by decide), hPowP])
          (by rw [hu1_inR _ (by decide) (by decide), hS])
          (by rw [hu1_inR _ (by decide) (by decide), hBH])
          (by rw [hu1_inR _ (by decide) (by decide), hBW])
          (by rw [hu1_inR _ (by decide) (by decide), hBO])
          (by rw [hu1_inR _ (by decide) (by decide), hBT1])
          (by rw [hu1_inR _ (by decide) (by decide), hBT2])
          hu1_res hd_HT1 hd_HT2 hd_WO hd_WT1 hd_WT2 hd_OT1 hd_OT2 hd_T12
          hHB hWB hOB hT1B hT2B hWM hOM hT1M hT2M hu1_H hHV hmid_V h2L_le_V
          (fun j hj => hIterV t ht j (le_of_lt hj)) hV_bound
      -- Step c: `progBG_update`
      obtain ⟨u3, hu3_ex, bdu3, hu3_lo, hu3_hi, hu3_pres, hu3_mem, hu3_in, hu3_out⟩ :=
        progBG_update_execIn (lo := (brAt t).1) (hi := (brAt t).2) (mid := mid) (V := V)
          hd bdu2 hB hdB
          (by rw [hu2_hi _ (by decide), hu1_inR _ (by decide) (by decide), hD])
          (by rw [hu2_hi _ (by decide), hu1_inR _ (by decide) (by decide), hPowL])
          (by rw [hu2_hi _ (by decide), hu1_inR _ (by decide) (by decide), hDelta])
          (by rw [hu2_hi _ (by decide), hu1_inR _ (by decide) (by decide), hBO])
          (by rw [hu2_hi _ (by decide), hu1_pres _ (by decide) (by decide), uLo])
          (by rw [hu2_hi _ (by decide), hu1_pres _ (by decide) (by decide), uHi])
          (by rw [hu2_hi _ (by decide), hu1_res])
          hOB hu2_XS (fun i => hIterV t ht S le_rfl i i) h2L_le_V hlo_V hhi_V (by omega) hV_bound
      have hu3_idx : u3.regs rBG_Idx = t := by
        rw [hu3_pres _ (by decide) (by decide) (by decide), hu2_hi _ (by decide),
          hu1_pres _ (by decide) (by decide), uIdx]
      have hu3_T : u3.regs rBG_T = T := by
        rw [hu3_pres _ (by decide) (by decide) (by decide), hu2_hi _ (by decide),
          hu1_inR _ (by decide) (by decide), hT]
      refine ⟨u3, (hu1_ex.seq (hu2_ex.seq hu3_ex)).mono
          (by dsimp only [bisStepCost, nsStepCost]; omega) le_rfl le_rfl,
        bdu3, hu3_idx, hu3_T, ?_⟩
      have h1_len : (bitsOfNat 1).length ≤ B := by simp [bitsOfNat]; omega
      have ht1_len : (bitsOfNat (t + 1)).length ≤ B := (bitsOfNat_length_mono (by omega : t + 1 ≤ T)).trans hTB
      have hct_len : (bitsOfNat (if t + 1 < T then 1 else 0)).length ≤ B := by
        split_ifs <;> simp [bitsOfNat]; omega
      have hsucc : brAt (t + 1) = bisectStep L p S δ_int H_int (brAt t) := by
        dsimp only [brAt]; rw [Function.iterate_succ_apply']
      refine ⟨((bdu3.setReg h1_len).setReg ht1_len).setReg hct_len,
        by simp, by simp [hu3_T], by simp,
        by simp [hu3_lo, hsucc, bisectStep, mid]; split_ifs <;> rfl,
        by simp [hu3_hi, hsucc, bisectStep, mid]; split_ifs <;> rfl,
        fun r hr1 hr2 => by
          have h1 : r.val ≠ 46 := by omega
          have h2 : r.val ≠ 45 := by omega
          have h3 : r ≠ rBG_Lo := by intro h; rw [h] at hr2; simp [rBG_Lo] at hr2
          have h4 : r ≠ rBG_Hi := by intro h; rw [h] at hr2; simp [rBG_Hi] at hr2
          have hset : (((u3.setReg rBG_Cond 1).setReg rBG_Idx (t + 1)).setReg rBG_Cond
              (if t + 1 < T then 1 else 0)).regs r = u3.regs r := by simp [h1, h2]
          rw [hset, hu3_pres r hr1 h3 h4, hu2_hi r hr1, hu1_inR r hr1 hr2],
        fun addr hO hW hT1 hT2 => by
          simp only [setReg_mem]
          rw [hu3_mem, hu2_ag addr hO hW hT1 hT2, hu1_mem, uAg addr hO hW hT1 hT2],
        by simp [hu3_in, hu2_in, hu1_in, uIn],
        by simp [hu3_out, hu2_out, hu1_out, uOut]⟩)
    (fun u hU => ⟨hU.1, by simp [hU.2.2.2.1]⟩)
    bds0 (by rw [hs0_in rBG_T (by decide) (by decide), hT])
    (by
      have h0_len : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
      have hc0_len : (bitsOfNat (if 0 < T then 1 else 0)).length ≤ B := by
        split_ifs <;> simp [bitsOfNat]; omega
      refine ⟨(bds0.setReg h0_len).setReg hc0_len,
        by simp, by simp [hs0_in rBG_T (by decide) (by decide), hT], by simp,
        by simp [hs0_lo, brAt], by simp [hs0_hi, brAt],
        fun r hr1 hr2 => by
          have h1 : r.val ≠ 46 := by omega
          have h2 : r.val ≠ 45 := by omega
          simp [h1, h2, hs0_in r hr1 hr2],
        fun addr _ _ _ _ => by simp [hs0_mem],
        by simp [hs0_inp], by simp [hs0_out]⟩)
  obtain ⟨s1, hI1, hloop_ex⟩ := hloop
  obtain ⟨bds1, _, _, _, hs1_lo, hs1_hi, hs1_inR, hs1_ag, hs1_inp, hs1_out⟩ := hI1
  -- 3. Final midpoint
  have hbrT := bisectGroundEnergyBracket_natAbs_le L p S T M_nat δ_int H_int
  have hbrT1 : (brAt T).1.natAbs ≤ M_nat * 2 ^ L := hbrT.1
  have hbrT2 : (brAt T).2.natAbs ≤ M_nat * 2 ^ L := hbrT.2
  obtain ⟨s', hs'_ex, bds', hs'_res, hs'_pres, hs'_mem, hs'_inp, hs'_out⟩ :=
    progBG_mid_execIn bds1 hB hs1_lo hs1_hi (by omega)
  have hs'_ag : ∀ addr : ℕ,
      (addr < baseOut ∨ baseOut + d * d ≤ addr) →
      (addr < baseW ∨ baseW + d * d ≤ addr) →
      (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
      (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
      memRead s'.mem addr = memRead s.mem addr := fun addr hO hW hT1 hT2 => by
    rw [hs'_mem, hs1_ag addr hO hW hT1 hT2]
  have hs'_H : MatAt s'.mem baseH d H_int := fun i j => by
    rw [hs'_ag _
      (addr_outside_of_disj hd_HO i.isLt j.isLt)
      (addr_outside_of_disj hd_HW i.isLt j.isLt)
      (addr_outside_of_disj hd_HT1 i.isLt j.isLt)
      (addr_outside_of_disj hd_HT2 i.isLt j.isLt)]
    exact hH i j
  refine ⟨s',
    (hs0_ex.seq (hloop_ex.seq hs'_ex)).mono (by dsimp only [totSteps, bisStepCost]; omega) le_rfl le_rfl,
    bds', hs'_res, hs'_H,
    fun r hr1 hr2 => by
      rw [hs'_pres r hr1 (by intro h; rw [h] at hr2; simp [rBG_Res] at hr2), hs1_inR r hr1 hr2],
    hs'_ag, by rw [hs'_inp, hs1_inp], by rw [hs'_out, hs1_out]⟩

end BisectProg

/-! ## Part 4: Verified Kato Unitary (`progApproxKatoUnitary`) & Effective Hamiltonian (`progApproxHeff`) -/

section KatoAndHeffProg

private lemma le_28_41 : 28 ≤ 41 := by decide
private lemma le_31_41 : 31 ≤ 41 := by decide

/-- Register embedding `Fin 28 ↪ Fin 41`. -/
abbrev emb28_41 : Fin 28 → Fin 41 := embCast le_28_41

/-- Register embedding `Fin 31 ↪ Fin 41`. -/
abbrev emb31_41 : Fin 31 → Fin 41 := embCast le_31_41

lemma emb31_41_emb28 (r : Fin 28) : emb31_41 (emb28 r) = emb28_41 r := rfl

-- Persistent input registers `31..40` for `progApproxKatoUnitary` (never modified!)
abbrev rKU_D : Fin 41 := 31
abbrev rKU_PowL : Fin 41 := 32
abbrev rKU_K : Fin 41 := 33
abbrev rKU_BaseP0 : Fin 41 := 34
abbrev rKU_BaseP : Fin 41 := 35
abbrev rKU_BaseOut : Fin 41 := 36
abbrev rKU_BaseW1 : Fin 41 := 37
abbrev rKU_BaseW2 : Fin 41 := 38
abbrev rKU_BaseT1 : Fin 41 := 39
abbrev rKU_BaseT2 : Fin 41 := 40

/-- Phase 1 of `progApproxKatoUnitary`: computes `A_int = I - (P0 - P)²` into `baseW1`. -/
def progKU_prepA : RAMProg 41 :=
  seqList [
    seqList [.copy rKU_D (emb28_41 rD), .copy rKU_PowL (emb28_41 rPow),
      .copy rKU_BaseP0 (emb28_41 rBaseA), .copy rKU_BaseP (emb28_41 rBaseB),
      .copy rKU_BaseT1 (emb28_41 rBaseOut)],
    mapRegs emb28_41 progMatSub,
    seqList [.copy rKU_BaseT1 (emb28_41 rBaseA), .copy rKU_BaseT1 (emb28_41 rBaseB),
      .copy rKU_BaseT2 (emb28_41 rBaseOut)],
    mapRegs emb28_41 progMatMul,
    seqList [.setConst (emb28_41 rZ0) 2, .mul (emb28_41 rZ0) rKU_PowL (emb28_41 rScale),
      .copy rKU_BaseT1 (emb28_41 rBaseOut)],
    mapRegs emb28_41 progMatScalar,
    seqList [.copy rKU_BaseT1 (emb28_41 rBaseA), .copy rKU_BaseT2 (emb28_41 rBaseB),
      .copy rKU_BaseW1 (emb28_41 rBaseOut)],
    mapRegs emb28_41 progMatSub
  ]

/-- Phase 2 of `progApproxKatoUnitary`: computes `S_inv = invSqrtIter L K W1` into `baseW2`
    using `baseOut, baseT1, baseT2` as scratch. -/
def progKU_invSqrt : RAMProg 41 :=
  seqList [
    seqList [.copy rKU_D (emb28_41 rD), .copy rKU_PowL (emb28_41 rPow),
      .copy rKU_K (emb31_41 rIterBound), .copy rKU_BaseW1 (emb28_41 rBaseA),
      .copy rKU_BaseOut (emb28_41 rBaseB), .copy rKU_BaseW2 (emb28_41 rBaseOut),
      .copy rKU_BaseT1 (emb28_41 rBaseT1), .copy rKU_BaseT2 (emb28_41 rBaseT2)],
    mapRegs emb31_41 progInvSqrtIter
  ]

/-- Phase 3 of `progApproxKatoUnitary`: computes `B_int = P0*P + (I - P0)*(I - P)` into `baseT2`,
    then `Out := S_inv * B_int` into `baseOut`. -/
def progKU_finish : RAMProg 41 :=
  seqList [
    seqList [.copy rKU_D (emb28_41 rD), .copy rKU_PowL (emb28_41 rPow),
      .setConst (emb28_41 rZ0) 2, .mul (emb28_41 rZ0) rKU_PowL (emb28_41 rScale),
      .copy rKU_BaseOut (emb28_41 rBaseOut)],
    mapRegs emb28_41 progMatScalar,
    seqList [.copy rKU_BaseOut (emb28_41 rBaseA), .copy rKU_BaseP0 (emb28_41 rBaseB),
      .copy rKU_BaseT1 (emb28_41 rBaseOut)],
    mapRegs emb28_41 progMatSub,
    seqList [.copy rKU_BaseOut (emb28_41 rBaseA), .copy rKU_BaseP (emb28_41 rBaseB),
      .copy rKU_BaseT2 (emb28_41 rBaseOut)],
    mapRegs emb28_41 progMatSub,
    seqList [.copy rKU_BaseT1 (emb28_41 rBaseA), .copy rKU_BaseT2 (emb28_41 rBaseB),
      .copy rKU_BaseW1 (emb28_41 rBaseOut)],
    mapRegs emb28_41 progMatMul,
    seqList [.copy rKU_BaseP0 (emb28_41 rBaseA), .copy rKU_BaseP (emb28_41 rBaseB),
      .copy rKU_BaseT1 (emb28_41 rBaseOut)],
    mapRegs emb28_41 progMatMul,
    seqList [.copy rKU_BaseT1 (emb28_41 rBaseA), .copy rKU_BaseW1 (emb28_41 rBaseB),
      .copy rKU_BaseT2 (emb28_41 rBaseOut)],
    mapRegs emb28_41 progMatAdd,
    seqList [.copy rKU_BaseW2 (emb28_41 rBaseA), .copy rKU_BaseT2 (emb28_41 rBaseB),
      .copy rKU_BaseOut (emb28_41 rBaseOut)],
    mapRegs emb28_41 progMatMul
  ]

/-- Single fixed `RAMProg 41` computing `approxKatoUnitary L K P0_int P_int` in `O(K * d³)` steps,
    leaving `P0_int`, `P_int`, and all input registers `31..40` untouched. -/
def progApproxKatoUnitary : RAMProg 41 :=
  seqList [progKU_prepA, progKU_invSqrt, progKU_finish]

private theorem progKU_prepA_execIn
    {d baseP0 baseP baseW1 baseT1 baseT2 L V B M : ℕ}
    {P0_int P_int : IntMat d} {s : RAMState 41}
    (hd : 1 ≤ d) (hs_bd : s.Bounded B M) (hB : 3 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rKU_D = d) (hPowL : s.regs rKU_PowL = 2 ^ L)
    (hBP0 : s.regs rKU_BaseP0 = baseP0) (hBP : s.regs rKU_BaseP = baseP)
    (hBW1 : s.regs rKU_BaseW1 = baseW1) (hBT1 : s.regs rKU_BaseT1 = baseT1)
    (hBT2 : s.regs rKU_BaseT2 = baseT2)
    (hd_P0T1 : baseP0 + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseP0)
    (hd_PT1 : baseP + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseP)
    (hd_W1T1 : baseW1 + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseW1)
    (hd_W1T2 : baseW1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseW1)
    (hd_T12 : baseT1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseT1)
    (hP0B : baseP0 + d * d < 2 ^ B) (hPB : baseP + d * d < 2 ^ B)
    (hW1B : baseW1 + d * d < 2 ^ B) (hT1B : baseT1 + d * d < 2 ^ B)
    (hT2B : baseT2 + d * d < 2 ^ B)
    (hW1M : baseW1 + d * d ≤ M) (hT1M : baseT1 + d * d ≤ M) (hT2M : baseT2 + d * d ≤ M)
    (hP0 : MatAt s.mem baseP0 d P0_int) (hP : MatAt s.mem baseP d P_int)
    (hP0V : ∀ i j : Fin d, (P0_int i j).natAbs ≤ V)
    (hPV : ∀ i j : Fin d, (P_int i j).natAbs ≤ V)
    (h2L_le_V : 2 ^ L ≤ V)
    (hBound : 2 * (d * ((2 * V) * (2 * V))) + 2 * V + 1 < 2 ^ B) :
    let prepSteps := 2 * (d * (d * 38 + 7) + 3) + (d * (d * (d * 42 + 20) + 7) + 3) +
      (d * (d * 11 + 7) + 3) + 14
    ∃ s' : RAMState 41,
      progKU_prepA.ExecIn s s' prepSteps B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseW1 d (intMatSub (intMatId d L) (intMatMul L (intMatSub P0_int P_int) (intMatSub P0_int P_int))) ∧
      (∀ addr : ℕ,
        (addr < baseW1 ∨ baseW1 + d * d ≤ addr) →
        (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
        (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
        memRead s'.mem addr = memRead s.mem addr) ∧
      (∀ r : Fin 41, 31 ≤ r.val → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro prepSteps
  set D := intMatSub P0_int P_int
  set D2 := intMatMul L D D
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 8 ≤ 2 ^ B := by calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  have hV1 : 1 ≤ V := le_trans Nat.one_le_two_pow h2L_le_V
  have h4V_lt : 4 * V + 1 < 2 ^ B := by
    have h1 : 2 * V ≤ (2 * V) * (2 * V) := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (2 * V) * (2 * V) ≤ d * ((2 * V) * (2 * V)) := Nat.le_mul_of_pos_left _ hd
    omega
  have hDV : ∀ i j : Fin d, (D i j).natAbs ≤ 2 * V := fun i j => by
    dsimp only [D, intMatSub]
    have h1 := Int.natAbs_sub_le (P0_int i j) (P_int i j)
    have h2 := hP0V i j; have h3 := hPV i j; omega
  have hD2V : ∀ i j : Fin d, (D2 i j).natAbs ≤ d * ((2 * V) * (2 * V)) :=
    intMatMul_entry_natAbs_le L (2 * V) hDV hDV
  have hIdV : ∀ i j : Fin d, (intMatId d L i j).natAbs ≤ V := fun i j => by
    dsimp only [intMatId, intMatScalar]; split_ifs
    · have : ((2 : ℤ) ^ L).natAbs = 2 ^ L := by rw [Int.natAbs_pow]; norm_num
      omega
    · simp
  -- Step 1: `T1 := P0 - P`
  let a1 := s.setReg (emb28_41 rD) (s.regs rKU_D)
  let a2 := a1.setReg (emb28_41 rPow) (a1.regs rKU_PowL)
  let a3 := a2.setReg (emb28_41 rBaseA) (a2.regs rKU_BaseP0)
  let a4 := a3.setReg (emb28_41 rBaseB) (a3.regs rKU_BaseP)
  let a5 := a4.setReg (emb28_41 rBaseOut) (a4.regs rKU_BaseT1)
  have ha1 : (RAMProg.copy rKU_D (emb28_41 rD)).ExecIn s a1 1 B M := execIn_copy hs_bd
  have ha2 : (RAMProg.copy rKU_PowL (emb28_41 rPow)).ExecIn a1 a2 1 B M := execIn_copy (ha1.choose_spec.2.invariants).2.1
  have ha3 : (RAMProg.copy rKU_BaseP0 (emb28_41 rBaseA)).ExecIn a2 a3 1 B M := execIn_copy (ha2.choose_spec.2.invariants).2.1
  have ha4 : (RAMProg.copy rKU_BaseP (emb28_41 rBaseB)).ExecIn a3 a4 1 B M := execIn_copy (ha3.choose_spec.2.invariants).2.1
  have ha5 : (RAMProg.copy rKU_BaseT1 (emb28_41 rBaseOut)).ExecIn a4 a5 1 B M := execIn_copy (ha4.choose_spec.2.invariants).2.1
  have bda5 : a5.Bounded B M := (ha5.choose_spec.2.invariants).2.1
  have ha_hi : ∀ r : Fin 41, 31 ≤ r.val → a5.regs r = s.regs r := fun r hr => by
    simp only [a5, a4, a3, a2, a1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
  obtain ⟨m1_, hm1_ex, bdm1_, hm1_D, hm1_ag, hm1_low, hm1_in, hm1_out⟩ :=
    progMatSub_execIn (s := projCast le_28_41 a5) (A := P0_int) (B_mat := P_int)
      (projCast_bounded _ bda5) (by omega) hdB
      (by simp [projCast, a5, a4, a3, a2, a1, hD])
      (by simp [projCast, a5, a4, a3, a2, a1, hBP0])
      (by simp [projCast, a5, a4, a3, a2, a1, hBP])
      (by simp [projCast, a5, a4, a3, a2, a1, hBT1])
      hd_P0T1 hd_PT1 hP0 hP hP0B hPB hT1B hT1M
      (fun i j => by have := hP0V i j; have := hPV i j; omega)
  obtain ⟨m1, hm1, bdm1, hm1_inR, hm1_outR, hm1_mem, hm1_inp, hm1_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_41 bda5 bdm1_ hm1_ex
  have hm1_hi : ∀ r : Fin 41, 31 ≤ r.val → m1.regs r = s.regs r := fun r hr => by
    rw [hm1_outR r (by omega), ha_hi r hr]
  have hm1_d : m1.regs (emb28_41 rD) = d := by
    rw [hm1_inR rD, hm1_low rD (by decide)]; simp [projCast, a5, a4, a3, a2, a1, hD]
  have hm1_p : m1.regs (emb28_41 rPow) = 2 ^ L := by
    rw [hm1_inR rPow, hm1_low rPow (by decide)]; simp [projCast, a5, a4, a3, a2, a1, hPowL]
  -- Step 2: `T2 := T1 * T1`
  let b1 := m1.setReg (emb28_41 rBaseA) (m1.regs rKU_BaseT1)
  let b2 := b1.setReg (emb28_41 rBaseB) (b1.regs rKU_BaseT1)
  let b3 := b2.setReg (emb28_41 rBaseOut) (b2.regs rKU_BaseT2)
  have hb1 : (RAMProg.copy rKU_BaseT1 (emb28_41 rBaseA)).ExecIn m1 b1 1 B M := execIn_copy bdm1
  have hb2 : (RAMProg.copy rKU_BaseT1 (emb28_41 rBaseB)).ExecIn b1 b2 1 B M := execIn_copy (hb1.choose_spec.2.invariants).2.1
  have hb3 : (RAMProg.copy rKU_BaseT2 (emb28_41 rBaseOut)).ExecIn b2 b3 1 B M := execIn_copy (hb2.choose_spec.2.invariants).2.1
  have bdb3 : b3.Bounded B M := (hb3.choose_spec.2.invariants).2.1
  have hb_hi : ∀ r : Fin 41, 31 ≤ r.val → b3.regs r = s.regs r := fun r hr => by
    simp only [b3, b2, b1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm1_hi r hr
  have hm1_D' : MatAt b3.mem baseT1 d D := by change MatAt m1.mem baseT1 d D; rw [hm1_mem]; exact hm1_D
  obtain ⟨m2_, hm2_ex, bdm2_, hm2_D2, hm2_ag, hm2_low, hm2_in, hm2_out⟩ :=
    progMatMul_execIn (s := projCast le_28_41 b3) (A := D) (B_mat := D) (L := L) (V := 2 * V)
      (projCast_bounded _ bdb3) (by omega) hdB
      (by simp [projCast, b3, b2, b1, hm1_d]) (by simp [projCast, b3, b2, b1, hm1_p])
      (by simp [projCast, b3, b2, b1, hm1_hi rKU_BaseT1 (by decide), hBT1])
      (by simp [projCast, b3, b2, b1, hm1_hi rKU_BaseT1 (by decide), hBT1])
      (by simp [projCast, b3, b2, b1, hm1_hi rKU_BaseT2 (by decide), hBT2])
      hd_T12 hd_T12 hm1_D' hm1_D' hT1B hT1B hT2B hT2M hDV hDV (by omega)
  obtain ⟨m2, hm2, bdm2, hm2_inR, hm2_outR, hm2_mem, hm2_inp, hm2_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_41 bdb3 bdm2_ hm2_ex
  have hm2_hi : ∀ r : Fin 41, 31 ≤ r.val → m2.regs r = s.regs r := fun r hr => by
    rw [hm2_outR r (by omega), hb_hi r hr]
  have hm2_d : m2.regs (emb28_41 rD) = d := by
    rw [hm2_inR rD, hm2_low rD (by decide)]; simp [projCast, b3, b2, b1, hm1_d]
  -- Step 3: `T1 := intMatId d L`
  let c1 := m2.setReg (emb28_41 rZ0) 2
  have hc1 : (RAMProg.setConst (emb28_41 rZ0) 2).ExecIn m2 c1 1 B M := execIn_setConst bdm2 h2_len
  have bdc1 : c1.Bounded B M := bdm2.setReg h2_len
  let c2 := c1.setReg (emb28_41 rScale) (2 * 2 ^ L)
  have hc2 : (RAMProg.mul (emb28_41 rZ0) rKU_PowL (emb28_41 rScale)).ExecIn c1 c2 1 B M := by
    have h1 : c1.regs (emb28_41 rZ0) = 2 := by simp [c1]
    have h2 : c1.regs rKU_PowL = 2 ^ L := by simp [c1, hm2_hi rKU_PowL (by decide), hPowL]
    have h := execIn_mul (a := emb28_41 rZ0) (b := rKU_PowL) (dst := emb28_41 rScale) bdc1
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    rwa [h1, h2] at h
  have bdc2 : c2.Bounded B M := bdc1.setReg (bitsLen_of_lt (by omega))
  let c3 := c2.setReg (emb28_41 rBaseOut) (c2.regs rKU_BaseT1)
  have hc3 : (RAMProg.copy rKU_BaseT1 (emb28_41 rBaseOut)).ExecIn c2 c3 1 B M := execIn_copy bdc2
  have bdc3 : c3.Bounded B M := (hc3.choose_spec.2.invariants).2.1
  have hc_hi : ∀ r : Fin 41, 31 ≤ r.val → c3.regs r = s.regs r := fun r hr => by
    simp only [c3, c2, c1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm2_hi r hr
  have hc3_sc : (projCast le_28_41 c3).regs rScale = encInt ((2 : ℤ) ^ L) := by
    have henc : encInt ((2 : ℤ) ^ L) = 2 * 2 ^ L := by simpa using encInt_natCast (2 ^ L)
    rw [henc]; simp [projCast, c3, c2]
  obtain ⟨m3_, hm3_ex, bdm3_, hm3_Id, hm3_ag, hm3_low, hm3_in, hm3_out⟩ :=
    progMatScalar_execIn (s := projCast le_28_41 c3) (c := (2 : ℤ) ^ L)
      (projCast_bounded _ bdc3) (by omega) hdB
      (by simp [projCast, c3, c2, c1, hm2_d])
      (by simp [projCast, c3, c2, c1, hm2_hi rKU_BaseT1 (by decide), hBT1])
      hc3_sc hT1B hT1M
  obtain ⟨m3, hm3, bdm3, hm3_inR, hm3_outR, hm3_mem, hm3_inp, hm3_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_41 bdc3 bdm3_ hm3_ex
  have hm3_hi : ∀ r : Fin 41, 31 ≤ r.val → m3.regs r = s.regs r := fun r hr => by
    rw [hm3_outR r (by omega), hc_hi r hr]
  have hm3_d : m3.regs (emb28_41 rD) = d := by
    rw [hm3_inR rD, hm3_low rD (by decide)]; simp [projCast, c3, c2, c1, hm2_d]
  -- Step 4: `W1 := T1 - T2`
  let e1 := m3.setReg (emb28_41 rBaseA) (m3.regs rKU_BaseT1)
  let e2 := e1.setReg (emb28_41 rBaseB) (e1.regs rKU_BaseT2)
  let e3 := e2.setReg (emb28_41 rBaseOut) (e2.regs rKU_BaseW1)
  have he1 : (RAMProg.copy rKU_BaseT1 (emb28_41 rBaseA)).ExecIn m3 e1 1 B M := execIn_copy bdm3
  have he2 : (RAMProg.copy rKU_BaseT2 (emb28_41 rBaseB)).ExecIn e1 e2 1 B M := execIn_copy (he1.choose_spec.2.invariants).2.1
  have he3 : (RAMProg.copy rKU_BaseW1 (emb28_41 rBaseOut)).ExecIn e2 e3 1 B M := execIn_copy (he2.choose_spec.2.invariants).2.1
  have bde3 : e3.Bounded B M := (he3.choose_spec.2.invariants).2.1
  have he_hi : ∀ r : Fin 41, 31 ≤ r.val → e3.regs r = s.regs r := fun r hr => by
    simp only [e3, e2, e1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm3_hi r hr
  have hm3_Id' : MatAt e3.mem baseT1 d (intMatId d L) := by
    change MatAt m3.mem baseT1 d (intMatId d L); rw [hm3_mem]; exact hm3_Id
  have hm3_D2' : MatAt e3.mem baseT2 d D2 := by
    change MatAt m3.mem baseT2 d D2; rw [hm3_mem]
    have h2 : MatAt (projCast le_28_41 c3).mem baseT2 d D2 := by
      change MatAt m2.mem baseT2 d D2; rw [hm2_mem]; exact hm2_D2
    exact matAt_of_agreeOutside hd_T12.symm hm3_ag h2
  obtain ⟨m4_, hm4_ex, bdm4_, hm4_A, hm4_ag, _, hm4_in, hm4_out⟩ :=
    progMatSub_execIn (s := projCast le_28_41 e3) (A := intMatId d L) (B_mat := D2)
      (projCast_bounded _ bde3) (by omega) hdB
      (by simp [projCast, e3, e2, e1, hm3_d])
      (by simp [projCast, e3, e2, e1, hm3_hi rKU_BaseT1 (by decide), hBT1])
      (by simp [projCast, e3, e2, e1, hm3_hi rKU_BaseT2 (by decide), hBT2])
      (by simp [projCast, e3, e2, e1, hm3_hi rKU_BaseW1 (by decide), hBW1])
      hd_W1T1.symm hd_W1T2.symm hm3_Id' hm3_D2' hT1B hT2B hW1B hW1M
      (fun i j => by have := hIdV i j; have := hD2V i j; omega)
  obtain ⟨s', hm4, bds', _, hs'_outR, hs'_mem, hs'_inp, hs'_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_41 bde3 bdm4_ hm4_ex
  have ha := ha1.seq (ha2.seq (ha3.seq (ha4.seq ha5)))
  have hb := hb1.seq (hb2.seq hb3)
  have hc := hc1.seq (hc2.seq hc3)
  have he := he1.seq (he2.seq he3)
  refine ⟨s',
    (ha.seq (hm1.seq (hb.seq (hm2.seq (hc.seq (hm3.seq (he.seq hm4))))))).mono
      (by dsimp only [prepSteps]; omega) le_rfl le_rfl,
    bds', by rw [hs'_mem]; exact hm4_A,
    fun addr hW1 hT1 hT2 => by
      rw [hs'_mem, hm4_ag addr hW1, projCast_mem]
      change memRead m3.mem addr = memRead s.mem addr
      rw [hm3_mem, hm3_ag addr hT1, projCast_mem]
      change memRead m2.mem addr = memRead s.mem addr
      rw [hm2_mem, hm2_ag addr hT2, projCast_mem]
      change memRead m1.mem addr = memRead s.mem addr
      rw [hm1_mem, hm1_ag addr hT1, projCast_mem]; rfl,
    fun r hr => by rw [hs'_outR r (by omega), he_hi r hr],
    by rw [hs'_inp, hm4_in, projCast_inp]; change m3.inp = s.inp; rw [hm3_inp, hm3_in, projCast_inp]
       change m2.inp = s.inp; rw [hm2_inp, hm2_in, projCast_inp]
       change m1.inp = s.inp; rw [hm1_inp, hm1_in, projCast_inp]; rfl,
    by rw [hs'_outp, hm4_out, projCast_out]; change m3.out = s.out; rw [hm3_outp, hm3_out, projCast_out]
       change m2.out = s.out; rw [hm2_outp, hm2_out, projCast_out]
       change m1.out = s.out; rw [hm1_outp, hm1_out, projCast_out]; rfl⟩

private theorem progKU_finish_execIn
    {d baseP0 baseP baseOut baseW1 baseW2 baseT1 baseT2 L V B M : ℕ}
    {P0_int P_int S_inv : IntMat d} {s : RAMState 41}
    (hd : 1 ≤ d) (hs_bd : s.Bounded B M) (hB : 3 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rKU_D = d) (hPowL : s.regs rKU_PowL = 2 ^ L)
    (hBP0 : s.regs rKU_BaseP0 = baseP0) (hBP : s.regs rKU_BaseP = baseP)
    (hBO : s.regs rKU_BaseOut = baseOut) (hBW1 : s.regs rKU_BaseW1 = baseW1)
    (hBW2 : s.regs rKU_BaseW2 = baseW2) (hBT1 : s.regs rKU_BaseT1 = baseT1)
    (hBT2 : s.regs rKU_BaseT2 = baseT2)
    (hd_P0T1 : baseP0 + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseP0)
    (hd_P0T2 : baseP0 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseP0)
    (hd_P0O : baseP0 + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseP0)
    (hd_P0W1 : baseP0 + d * d ≤ baseW1 ∨ baseW1 + d * d ≤ baseP0)
    (hd_PT1 : baseP + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseP)
    (hd_PT2 : baseP + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseP)
    (hd_PO : baseP + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseP)
    (hd_PW1 : baseP + d * d ≤ baseW1 ∨ baseW1 + d * d ≤ baseP)
    (hd_W2O : baseW2 + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseW2)
    (hd_W2W1 : baseW2 + d * d ≤ baseW1 ∨ baseW1 + d * d ≤ baseW2)
    (hd_W2T1 : baseW2 + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseW2)
    (hd_W2T2 : baseW2 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseW2)
    (hd_OT1 : baseOut + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseOut)
    (hd_OT2 : baseOut + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseOut)
    (hd_W1T1 : baseW1 + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseW1)
    (hd_W1T2 : baseW1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseW1)
    (hd_T12 : baseT1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseT1)
    (hP0B : baseP0 + d * d < 2 ^ B) (hPB : baseP + d * d < 2 ^ B)
    (hOB : baseOut + d * d < 2 ^ B) (hW1B : baseW1 + d * d < 2 ^ B)
    (hW2B : baseW2 + d * d < 2 ^ B) (hT1B : baseT1 + d * d < 2 ^ B)
    (hT2B : baseT2 + d * d < 2 ^ B)
    (hOM : baseOut + d * d ≤ M) (hW1M : baseW1 + d * d ≤ M)
    (hT1M : baseT1 + d * d ≤ M) (hT2M : baseT2 + d * d ≤ M)
    (hP0 : MatAt s.mem baseP0 d P0_int) (hP : MatAt s.mem baseP d P_int)
    (hSinv : MatAt s.mem baseW2 d S_inv)
    (hP0V : ∀ i j : Fin d, (P0_int i j).natAbs ≤ V)
    (hPV : ∀ i j : Fin d, (P_int i j).natAbs ≤ V)
    (hSV : ∀ i j : Fin d, (S_inv i j).natAbs ≤ V)
    (h2L_le_V : 2 ^ L ≤ V)
    (hBound : 2 * (d * ((5 * d * (V * V)) * (5 * d * (V * V)))) + 1 < 2 ^ B) :
    let finSteps := (d * (d * 11 + 7) + 3) + 2 * (d * (d * 38 + 7) + 3) +
      3 * (d * (d * (d * 42 + 20) + 7) + 3) + (d * (d * 34 + 7) + 3) + 23
    ∃ s' : RAMState 41,
      progKU_finish.ExecIn s s' finSteps B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut d
        (intMatMul L S_inv (intMatAdd (intMatMul L P0_int P_int)
          (intMatMul L (intMatSub (intMatId d L) P0_int) (intMatSub (intMatId d L) P_int)))) ∧
      (∀ addr : ℕ,
        (addr < baseOut ∨ baseOut + d * d ≤ addr) →
        (addr < baseW1 ∨ baseW1 + d * d ≤ addr) →
        (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
        (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
        memRead s'.mem addr = memRead s.mem addr) ∧
      (∀ r : Fin 41, 31 ≤ r.val → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro finSteps
  set Q0 := intMatSub (intMatId d L) P0_int
  set Q := intMatSub (intMatId d L) P_int
  set QQ := intMatMul L Q0 Q
  set PP := intMatMul L P0_int P_int
  set B_int := intMatAdd PP QQ
  have hV1 : 1 ≤ V := le_trans Nat.one_le_two_pow h2L_le_V
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 8 ≤ 2 ^ B := by calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  set Vbig := 5 * d * (V * V)
  have hV_le_Vbig : V ≤ Vbig := by
    have h1 : V ≤ V * V := Nat.le_mul_of_pos_right V hV1
    have h2 : V * V ≤ d * (V * V) := Nat.le_mul_of_pos_left _ hd
    have h3 : 5 * d * (V * V) = 5 * (d * (V * V)) := by ring
    dsimp only [Vbig]; omega
  have h2V_le_Vbig : 2 * V ≤ Vbig := by
    have h1 : V ≤ V * V := Nat.le_mul_of_pos_right V hV1
    have h2 : V * V ≤ d * (V * V) := Nat.le_mul_of_pos_left _ hd
    have h3 : 5 * d * (V * V) = 5 * (d * (V * V)) := by ring
    dsimp only [Vbig]; omega
  have hVbig1 : 1 ≤ Vbig := le_trans hV1 hV_le_Vbig
  have hVbig_sq : Vbig ≤ d * (Vbig * Vbig) :=
    (Nat.le_mul_of_pos_right Vbig hVbig1).trans (Nat.le_mul_of_pos_left _ hd)
  have h2V_sq_le : d * ((2 * V) * (2 * V)) ≤ d * (Vbig * Vbig) :=
    Nat.mul_le_mul_left d (Nat.mul_le_mul h2V_le_Vbig h2V_le_Vbig)
  have hV_sq_le : d * (V * V) ≤ d * (Vbig * Vbig) :=
    Nat.mul_le_mul_left d (Nat.mul_le_mul hV_le_Vbig hV_le_Vbig)
  have hIdV : ∀ i j : Fin d, (intMatId d L i j).natAbs ≤ V := fun i j => by
    dsimp only [intMatId, intMatScalar]; split_ifs
    · have : ((2 : ℤ) ^ L).natAbs = 2 ^ L := by rw [Int.natAbs_pow]; norm_num
      omega
    · simp
  have hQ0V : ∀ i j : Fin d, (Q0 i j).natAbs ≤ 2 * V := fun i j => by
    dsimp only [Q0, intMatSub]
    have h1 := Int.natAbs_sub_le (intMatId d L i j) (P0_int i j)
    have h2 := hIdV i j; have h3 := hP0V i j; omega
  have hQV : ∀ i j : Fin d, (Q i j).natAbs ≤ 2 * V := fun i j => by
    dsimp only [Q, intMatSub]
    have h1 := Int.natAbs_sub_le (intMatId d L i j) (P_int i j)
    have h2 := hIdV i j; have h3 := hPV i j; omega
  have hQQV : ∀ i j : Fin d, (QQ i j).natAbs ≤ 4 * d * (V * V) := fun i j => by
    dsimp only [QQ]
    calc (intMatMul L Q0 Q i j).natAbs
        ≤ d * ((2 * V) * (2 * V)) := intMatMul_entry_natAbs_le L (2 * V) hQ0V hQV i j
      _ = 4 * d * (V * V) := by ring
  have hPPV : ∀ i j : Fin d, (PP i j).natAbs ≤ d * (V * V) := intMatMul_entry_natAbs_le L V hP0V hPV
  have hBV : ∀ i j : Fin d, (B_int i j).natAbs ≤ Vbig := fun i j => by
    dsimp only [B_int, intMatAdd]
    calc (PP i j + QQ i j).natAbs
        ≤ (PP i j).natAbs + (QQ i j).natAbs := Int.natAbs_add_le _ _
      _ ≤ d * (V * V) + 4 * d * (V * V) := Nat.add_le_add (hPPV i j) (hQQV i j)
      _ = Vbig := by dsimp only [Vbig]; ring
  have hSVbig : ∀ i j : Fin d, (S_inv i j).natAbs ≤ Vbig := fun i j => (hSV i j).trans hV_le_Vbig
  -- Step 1: `Out := intMatId d L`
  let a1 := s.setReg (emb28_41 rD) (s.regs rKU_D)
  let a2 := a1.setReg (emb28_41 rPow) (a1.regs rKU_PowL)
  let a3 := a2.setReg (emb28_41 rZ0) 2
  have ha1 : (RAMProg.copy rKU_D (emb28_41 rD)).ExecIn s a1 1 B M := execIn_copy hs_bd
  have ha2 : (RAMProg.copy rKU_PowL (emb28_41 rPow)).ExecIn a1 a2 1 B M := execIn_copy (ha1.choose_spec.2.invariants).2.1
  have bda2 : a2.Bounded B M := (ha2.choose_spec.2.invariants).2.1
  have ha3 : (RAMProg.setConst (emb28_41 rZ0) 2).ExecIn a2 a3 1 B M := execIn_setConst bda2 h2_len
  have bda3 : a3.Bounded B M := bda2.setReg h2_len
  let a4 := a3.setReg (emb28_41 rScale) (2 * 2 ^ L)
  have ha4 : (RAMProg.mul (emb28_41 rZ0) rKU_PowL (emb28_41 rScale)).ExecIn a3 a4 1 B M := by
    have h1 : a3.regs (emb28_41 rZ0) = 2 := by simp [a3]
    have h2 : a3.regs rKU_PowL = 2 ^ L := by simp [a3, a2, a1, hPowL]
    have h := execIn_mul (a := emb28_41 rZ0) (b := rKU_PowL) (dst := emb28_41 rScale) bda3
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    rwa [h1, h2] at h
  have bda4 : a4.Bounded B M := bda3.setReg (bitsLen_of_lt (by omega))
  let a5 := a4.setReg (emb28_41 rBaseOut) (a4.regs rKU_BaseOut)
  have ha5 : (RAMProg.copy rKU_BaseOut (emb28_41 rBaseOut)).ExecIn a4 a5 1 B M := execIn_copy bda4
  have bda5 : a5.Bounded B M := (ha5.choose_spec.2.invariants).2.1
  have ha_hi : ∀ r : Fin 41, 31 ≤ r.val → a5.regs r = s.regs r := fun r hr => by
    simp only [a5, a4, a3, a2, a1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
  have ha5_sc : (projCast le_28_41 a5).regs rScale = encInt ((2 : ℤ) ^ L) := by
    have henc : encInt ((2 : ℤ) ^ L) = 2 * 2 ^ L := by simpa using encInt_natCast (2 ^ L)
    rw [henc]; simp [projCast, a5, a4]
  obtain ⟨m1_, hm1_ex, bdm1_, hm1_Id, hm1_ag, hm1_low, hm1_in, hm1_out⟩ :=
    progMatScalar_execIn (s := projCast le_28_41 a5) (c := (2 : ℤ) ^ L)
      (projCast_bounded _ bda5) (by omega) hdB
      (by simp [projCast, a5, a4, a3, a2, a1, hD])
      (by simp [projCast, a5, a4, a3, a2, a1, hBO]) ha5_sc hOB hOM
  obtain ⟨m1, hm1, bdm1, hm1_inR, hm1_outR, hm1_mem, hm1_inp, hm1_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_41 bda5 bdm1_ hm1_ex
  have hm1_hi : ∀ r : Fin 41, 31 ≤ r.val → m1.regs r = s.regs r := fun r hr => by
    rw [hm1_outR r (by omega), ha_hi r hr]
  have hm1_d : m1.regs (emb28_41 rD) = d := by
    rw [hm1_inR rD, hm1_low rD (by decide)]; simp [projCast, a5, a4, a3, a2, a1, hD]
  have hm1_p : m1.regs (emb28_41 rPow) = 2 ^ L := by
    rw [hm1_inR rPow, hm1_low rPow (by decide)]; simp [projCast, a5, a4, a3, a2, a1, hPowL]
  -- Step 2: `T1 := Out - P0` (`Q0`)
  let b1 := m1.setReg (emb28_41 rBaseA) (m1.regs rKU_BaseOut)
  let b2 := b1.setReg (emb28_41 rBaseB) (b1.regs rKU_BaseP0)
  let b3 := b2.setReg (emb28_41 rBaseOut) (b2.regs rKU_BaseT1)
  have hb1 : (RAMProg.copy rKU_BaseOut (emb28_41 rBaseA)).ExecIn m1 b1 1 B M := execIn_copy bdm1
  have hb2 : (RAMProg.copy rKU_BaseP0 (emb28_41 rBaseB)).ExecIn b1 b2 1 B M := execIn_copy (hb1.choose_spec.2.invariants).2.1
  have hb3 : (RAMProg.copy rKU_BaseT1 (emb28_41 rBaseOut)).ExecIn b2 b3 1 B M := execIn_copy (hb2.choose_spec.2.invariants).2.1
  have bdb3 : b3.Bounded B M := (hb3.choose_spec.2.invariants).2.1
  have hb_hi : ∀ r : Fin 41, 31 ≤ r.val → b3.regs r = s.regs r := fun r hr => by
    simp only [b3, b2, b1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm1_hi r hr
  have hm1_P0 : MatAt b3.mem baseP0 d P0_int := by
    change MatAt m1.mem baseP0 d P0_int; rw [hm1_mem]
    exact matAt_of_agreeOutside hd_P0O hm1_ag hP0
  have hm1_Id' : MatAt b3.mem baseOut d (intMatId d L) := by
    change MatAt m1.mem baseOut d (intMatId d L); rw [hm1_mem]; exact hm1_Id
  obtain ⟨m2_, hm2_ex, bdm2_, hm2_Q0, hm2_ag, hm2_low, hm2_in, hm2_out⟩ :=
    progMatSub_execIn (s := projCast le_28_41 b3) (A := intMatId d L) (B_mat := P0_int)
      (projCast_bounded _ bdb3) (by omega) hdB
      (by simp [projCast, b3, b2, b1, hm1_d])
      (by simp [projCast, b3, b2, b1, hm1_hi rKU_BaseOut (by decide), hBO])
      (by simp [projCast, b3, b2, b1, hm1_hi rKU_BaseP0 (by decide), hBP0])
      (by simp [projCast, b3, b2, b1, hm1_hi rKU_BaseT1 (by decide), hBT1])
      hd_OT1 hd_P0T1 hm1_Id' hm1_P0 hOB hP0B hT1B hT1M
      (fun i j => by have := hIdV i j; have := hP0V i j; omega)
  obtain ⟨m2, hm2, bdm2, hm2_inR, hm2_outR, hm2_mem, hm2_inp, hm2_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_41 bdb3 bdm2_ hm2_ex
  have hm2_hi : ∀ r : Fin 41, 31 ≤ r.val → m2.regs r = s.regs r := fun r hr => by
    rw [hm2_outR r (by omega), hb_hi r hr]
  have hm2_d : m2.regs (emb28_41 rD) = d := by
    rw [hm2_inR rD, hm2_low rD (by decide)]; simp [projCast, b3, b2, b1, hm1_d]
  have hm2_p : m2.regs (emb28_41 rPow) = 2 ^ L := by
    rw [hm2_inR rPow, hm2_low rPow (by decide)]; simp [projCast, b3, b2, b1, hm1_p]
  -- Step 3: `T2 := Out - P` (`Q`)
  let c1 := m2.setReg (emb28_41 rBaseA) (m2.regs rKU_BaseOut)
  let c2 := c1.setReg (emb28_41 rBaseB) (c1.regs rKU_BaseP)
  let c3 := c2.setReg (emb28_41 rBaseOut) (c2.regs rKU_BaseT2)
  have hc1 : (RAMProg.copy rKU_BaseOut (emb28_41 rBaseA)).ExecIn m2 c1 1 B M := execIn_copy bdm2
  have hc2 : (RAMProg.copy rKU_BaseP (emb28_41 rBaseB)).ExecIn c1 c2 1 B M := execIn_copy (hc1.choose_spec.2.invariants).2.1
  have hc3 : (RAMProg.copy rKU_BaseT2 (emb28_41 rBaseOut)).ExecIn c2 c3 1 B M := execIn_copy (hc2.choose_spec.2.invariants).2.1
  have bdc3 : c3.Bounded B M := (hc3.choose_spec.2.invariants).2.1
  have hc_hi : ∀ r : Fin 41, 31 ≤ r.val → c3.regs r = s.regs r := fun r hr => by
    simp only [c3, c2, c1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm2_hi r hr
  have hm2_Id' : MatAt c3.mem baseOut d (intMatId d L) := by
    change MatAt m2.mem baseOut d (intMatId d L); rw [hm2_mem]
    exact matAt_of_agreeOutside hd_OT1 hm2_ag hm1_Id'
  have hm2_P : MatAt c3.mem baseP d P_int := by
    change MatAt m2.mem baseP d P_int; rw [hm2_mem]
    have h1 : MatAt (projCast le_28_41 b3).mem baseP d P_int := by
      change MatAt m1.mem baseP d P_int; rw [hm1_mem]
      exact matAt_of_agreeOutside hd_PO hm1_ag hP
    exact matAt_of_agreeOutside hd_PT1 hm2_ag h1
  obtain ⟨m3_, hm3_ex, bdm3_, hm3_Q, hm3_ag, hm3_low, hm3_in, hm3_out⟩ :=
    progMatSub_execIn (s := projCast le_28_41 c3) (A := intMatId d L) (B_mat := P_int)
      (projCast_bounded _ bdc3) (by omega) hdB
      (by simp [projCast, c3, c2, c1, hm2_d])
      (by simp [projCast, c3, c2, c1, hm2_hi rKU_BaseOut (by decide), hBO])
      (by simp [projCast, c3, c2, c1, hm2_hi rKU_BaseP (by decide), hBP])
      (by simp [projCast, c3, c2, c1, hm2_hi rKU_BaseT2 (by decide), hBT2])
      hd_OT2 hd_PT2 hm2_Id' hm2_P hOB hPB hT2B hT2M
      (fun i j => by have := hIdV i j; have := hPV i j; omega)
  obtain ⟨m3, hm3, bdm3, hm3_inR, hm3_outR, hm3_mem, hm3_inp, hm3_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_41 bdc3 bdm3_ hm3_ex
  have hm3_hi : ∀ r : Fin 41, 31 ≤ r.val → m3.regs r = s.regs r := fun r hr => by
    rw [hm3_outR r (by omega), hc_hi r hr]
  have hm3_d : m3.regs (emb28_41 rD) = d := by
    rw [hm3_inR rD, hm3_low rD (by decide)]; simp [projCast, c3, c2, c1, hm2_d]
  have hm3_p : m3.regs (emb28_41 rPow) = 2 ^ L := by
    rw [hm3_inR rPow, hm3_low rPow (by decide)]; simp [projCast, c3, c2, c1, hm2_p]
  -- Step 4: `W1 := T1 * T2` (`Q0 * Q`)
  let d1 := m3.setReg (emb28_41 rBaseA) (m3.regs rKU_BaseT1)
  let d2 := d1.setReg (emb28_41 rBaseB) (d1.regs rKU_BaseT2)
  let d3 := d2.setReg (emb28_41 rBaseOut) (d2.regs rKU_BaseW1)
  have hd1 : (RAMProg.copy rKU_BaseT1 (emb28_41 rBaseA)).ExecIn m3 d1 1 B M := execIn_copy bdm3
  have hd2 : (RAMProg.copy rKU_BaseT2 (emb28_41 rBaseB)).ExecIn d1 d2 1 B M := execIn_copy (hd1.choose_spec.2.invariants).2.1
  have hd3 : (RAMProg.copy rKU_BaseW1 (emb28_41 rBaseOut)).ExecIn d2 d3 1 B M := execIn_copy (hd2.choose_spec.2.invariants).2.1
  have bdd3 : d3.Bounded B M := (hd3.choose_spec.2.invariants).2.1
  have hd_hi : ∀ r : Fin 41, 31 ≤ r.val → d3.regs r = s.regs r := fun r hr => by
    simp only [d3, d2, d1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm3_hi r hr
  have hm3_Q0' : MatAt d3.mem baseT1 d Q0 := by
    change MatAt m3.mem baseT1 d Q0; rw [hm3_mem]
    have h2 : MatAt (projCast le_28_41 c3).mem baseT1 d Q0 := by
      change MatAt m2.mem baseT1 d Q0; rw [hm2_mem]; exact hm2_Q0
    exact matAt_of_agreeOutside hd_T12 hm3_ag h2
  have hm3_Q' : MatAt d3.mem baseT2 d Q := by
    change MatAt m3.mem baseT2 d Q; rw [hm3_mem]; exact hm3_Q
  obtain ⟨m4_, hm4_ex, bdm4_, hm4_QQ, hm4_ag, hm4_low, hm4_in, hm4_out⟩ :=
    progMatMul_execIn (s := projCast le_28_41 d3) (A := Q0) (B_mat := Q) (L := L) (V := 2 * V)
      (projCast_bounded _ bdd3) (by omega) hdB
      (by simp [projCast, d3, d2, d1, hm3_d]) (by simp [projCast, d3, d2, d1, hm3_p])
      (by simp [projCast, d3, d2, d1, hm3_hi rKU_BaseT1 (by decide), hBT1])
      (by simp [projCast, d3, d2, d1, hm3_hi rKU_BaseT2 (by decide), hBT2])
      (by simp [projCast, d3, d2, d1, hm3_hi rKU_BaseW1 (by decide), hBW1])
      hd_W1T1.symm hd_W1T2.symm hm3_Q0' hm3_Q' hT1B hT2B hW1B hW1M hQ0V hQV (by omega)
  obtain ⟨m4, hm4, bdm4, hm4_inR, hm4_outR, hm4_mem, hm4_inp, hm4_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_41 bdd3 bdm4_ hm4_ex
  have hm4_hi : ∀ r : Fin 41, 31 ≤ r.val → m4.regs r = s.regs r := fun r hr => by
    rw [hm4_outR r (by omega), hd_hi r hr]
  have hm4_d : m4.regs (emb28_41 rD) = d := by
    rw [hm4_inR rD, hm4_low rD (by decide)]; simp [projCast, d3, d2, d1, hm3_d]
  have hm4_p : m4.regs (emb28_41 rPow) = 2 ^ L := by
    rw [hm4_inR rPow, hm4_low rPow (by decide)]; simp [projCast, d3, d2, d1, hm3_p]
  -- Step 5: `T1 := P0 * P` (`PP`)
  let e1 := m4.setReg (emb28_41 rBaseA) (m4.regs rKU_BaseP0)
  let e2 := e1.setReg (emb28_41 rBaseB) (e1.regs rKU_BaseP)
  let e3 := e2.setReg (emb28_41 rBaseOut) (e2.regs rKU_BaseT1)
  have he1 : (RAMProg.copy rKU_BaseP0 (emb28_41 rBaseA)).ExecIn m4 e1 1 B M := execIn_copy bdm4
  have he2 : (RAMProg.copy rKU_BaseP (emb28_41 rBaseB)).ExecIn e1 e2 1 B M := execIn_copy (he1.choose_spec.2.invariants).2.1
  have he3 : (RAMProg.copy rKU_BaseT1 (emb28_41 rBaseOut)).ExecIn e2 e3 1 B M := execIn_copy (he2.choose_spec.2.invariants).2.1
  have bde3 : e3.Bounded B M := (he3.choose_spec.2.invariants).2.1
  have he_hi : ∀ r : Fin 41, 31 ≤ r.val → e3.regs r = s.regs r := fun r hr => by
    simp only [e3, e2, e1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm4_hi r hr
  have hm4_ag_all : ∀ addr : ℕ,
      (addr < baseOut ∨ baseOut + d * d ≤ addr) →
      (addr < baseW1 ∨ baseW1 + d * d ≤ addr) →
      (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
      (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
      memRead m4.mem addr = memRead s.mem addr := fun addr hO hW1 hT1 hT2 => by
    rw [hm4_mem, hm4_ag addr hW1, projCast_mem]
    change memRead m3.mem addr = memRead s.mem addr
    rw [hm3_mem, hm3_ag addr hT2, projCast_mem]
    change memRead m2.mem addr = memRead s.mem addr
    rw [hm2_mem, hm2_ag addr hT1, projCast_mem]
    change memRead m1.mem addr = memRead s.mem addr
    rw [hm1_mem, hm1_ag addr hO, projCast_mem]; rfl
  have hm4_P0 : MatAt e3.mem baseP0 d P0_int := fun i j => by
    change memRead m4.mem _ = _
    rw [hm4_ag_all _ (addr_outside_of_disj hd_P0O i.isLt j.isLt)
      (addr_outside_of_disj hd_P0W1 i.isLt j.isLt)
      (addr_outside_of_disj hd_P0T1 i.isLt j.isLt)
      (addr_outside_of_disj hd_P0T2 i.isLt j.isLt)]
    exact hP0 i j
  have hm4_P : MatAt e3.mem baseP d P_int := fun i j => by
    change memRead m4.mem _ = _
    rw [hm4_ag_all _ (addr_outside_of_disj hd_PO i.isLt j.isLt)
      (addr_outside_of_disj hd_PW1 i.isLt j.isLt)
      (addr_outside_of_disj hd_PT1 i.isLt j.isLt)
      (addr_outside_of_disj hd_PT2 i.isLt j.isLt)]
    exact hP i j
  obtain ⟨m5_, hm5_ex, bdm5_, hm5_PP, hm5_ag, hm5_low, hm5_in, hm5_out⟩ :=
    progMatMul_execIn (s := projCast le_28_41 e3) (A := P0_int) (B_mat := P_int) (L := L) (V := V)
      (projCast_bounded _ bde3) (by omega) hdB
      (by simp [projCast, e3, e2, e1, hm4_d]) (by simp [projCast, e3, e2, e1, hm4_p])
      (by simp [projCast, e3, e2, e1, hm4_hi rKU_BaseP0 (by decide), hBP0])
      (by simp [projCast, e3, e2, e1, hm4_hi rKU_BaseP (by decide), hBP])
      (by simp [projCast, e3, e2, e1, hm4_hi rKU_BaseT1 (by decide), hBT1])
      hd_P0T1 hd_PT1 hm4_P0 hm4_P hP0B hPB hT1B hT1M hP0V hPV (by omega)
  obtain ⟨m5, hm5, bdm5, hm5_inR, hm5_outR, hm5_mem, hm5_inp, hm5_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_41 bde3 bdm5_ hm5_ex
  have hm5_hi : ∀ r : Fin 41, 31 ≤ r.val → m5.regs r = s.regs r := fun r hr => by
    rw [hm5_outR r (by omega), he_hi r hr]
  have hm5_d : m5.regs (emb28_41 rD) = d := by
    rw [hm5_inR rD, hm5_low rD (by decide)]; simp [projCast, e3, e2, e1, hm4_d]
  have hm5_p : m5.regs (emb28_41 rPow) = 2 ^ L := by
    rw [hm5_inR rPow, hm5_low rPow (by decide)]; simp [projCast, e3, e2, e1, hm4_p]
  -- Step 6: `T2 := T1 + W1` (`B_int`)
  let f1 := m5.setReg (emb28_41 rBaseA) (m5.regs rKU_BaseT1)
  let f2 := f1.setReg (emb28_41 rBaseB) (f1.regs rKU_BaseW1)
  let f3 := f2.setReg (emb28_41 rBaseOut) (f2.regs rKU_BaseT2)
  have hf1 : (RAMProg.copy rKU_BaseT1 (emb28_41 rBaseA)).ExecIn m5 f1 1 B M := execIn_copy bdm5
  have hf2 : (RAMProg.copy rKU_BaseW1 (emb28_41 rBaseB)).ExecIn f1 f2 1 B M := execIn_copy (hf1.choose_spec.2.invariants).2.1
  have hf3 : (RAMProg.copy rKU_BaseT2 (emb28_41 rBaseOut)).ExecIn f2 f3 1 B M := execIn_copy (hf2.choose_spec.2.invariants).2.1
  have bdf3 : f3.Bounded B M := (hf3.choose_spec.2.invariants).2.1
  have hf_hi : ∀ r : Fin 41, 31 ≤ r.val → f3.regs r = s.regs r := fun r hr => by
    simp only [f3, f2, f1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm5_hi r hr
  have hm5_PP' : MatAt f3.mem baseT1 d PP := by change MatAt m5.mem baseT1 d PP; rw [hm5_mem]; exact hm5_PP
  have hm5_QQ' : MatAt f3.mem baseW1 d QQ := by
    change MatAt m5.mem baseW1 d QQ; rw [hm5_mem]
    have h4 : MatAt (projCast le_28_41 e3).mem baseW1 d QQ := by
      change MatAt m4.mem baseW1 d QQ; rw [hm4_mem]; exact hm4_QQ
    exact matAt_of_agreeOutside hd_W1T1 hm5_ag h4
  obtain ⟨m6_, hm6_ex, bdm6_, hm6_B, hm6_ag, hm6_low, hm6_in, hm6_out⟩ :=
    progMatAdd_execIn (s := projCast le_28_41 f3) (A := PP) (B_mat := QQ)
      (projCast_bounded _ bdf3) (by omega) hdB
      (by simp [projCast, f3, f2, f1, hm5_d])
      (by simp [projCast, f3, f2, f1, hm5_hi rKU_BaseT1 (by decide), hBT1])
      (by simp [projCast, f3, f2, f1, hm5_hi rKU_BaseW1 (by decide), hBW1])
      (by simp [projCast, f3, f2, f1, hm5_hi rKU_BaseT2 (by decide), hBT2])
      hd_T12 hd_W1T2 hm5_PP' hm5_QQ' hT1B hW1B hT2B hT2M
      (fun i j => by
        have h1 := hPPV i j; have h2 := hQQV i j
        have h3 : d * (V * V) + 4 * d * (V * V) = Vbig := by dsimp only [Vbig]; ring
        omega)
  obtain ⟨m6, hm6, bdm6, hm6_inR, hm6_outR, hm6_mem, hm6_inp, hm6_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_41 bdf3 bdm6_ hm6_ex
  have hm6_hi : ∀ r : Fin 41, 31 ≤ r.val → m6.regs r = s.regs r := fun r hr => by
    rw [hm6_outR r (by omega), hf_hi r hr]
  have hm6_d : m6.regs (emb28_41 rD) = d := by
    rw [hm6_inR rD, hm6_low rD (by decide)]; simp [projCast, f3, f2, f1, hm5_d]
  have hm6_p : m6.regs (emb28_41 rPow) = 2 ^ L := by
    rw [hm6_inR rPow, hm6_low rPow (by decide)]; simp [projCast, f3, f2, f1, hm5_p]
  -- Step 7: `Out := W2 * T2` (`S_inv * B_int`)
  let g1 := m6.setReg (emb28_41 rBaseA) (m6.regs rKU_BaseW2)
  let g2 := g1.setReg (emb28_41 rBaseB) (g1.regs rKU_BaseT2)
  let g3 := g2.setReg (emb28_41 rBaseOut) (g2.regs rKU_BaseOut)
  have hg1 : (RAMProg.copy rKU_BaseW2 (emb28_41 rBaseA)).ExecIn m6 g1 1 B M := execIn_copy bdm6
  have hg2 : (RAMProg.copy rKU_BaseT2 (emb28_41 rBaseB)).ExecIn g1 g2 1 B M := execIn_copy (hg1.choose_spec.2.invariants).2.1
  have hg3 : (RAMProg.copy rKU_BaseOut (emb28_41 rBaseOut)).ExecIn g2 g3 1 B M := execIn_copy (hg2.choose_spec.2.invariants).2.1
  have bdg3 : g3.Bounded B M := (hg3.choose_spec.2.invariants).2.1
  have hg_hi : ∀ r : Fin 41, 31 ≤ r.val → g3.regs r = s.regs r := fun r hr => by
    simp only [g3, g2, g1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm6_hi r hr
  have hm6_Sinv : MatAt g3.mem baseW2 d S_inv := fun i j => by
    change memRead m6.mem _ = _
    rw [hm6_mem, hm6_ag _ (addr_outside_of_disj hd_W2T2 i.isLt j.isLt), projCast_mem]
    change memRead m5.mem _ = _
    rw [hm5_mem, hm5_ag _ (addr_outside_of_disj hd_W2T1 i.isLt j.isLt), projCast_mem]
    change memRead m4.mem _ = _
    rw [hm4_ag_all _ (addr_outside_of_disj hd_W2O i.isLt j.isLt)
      (addr_outside_of_disj hd_W2W1 i.isLt j.isLt)
      (addr_outside_of_disj hd_W2T1 i.isLt j.isLt)
      (addr_outside_of_disj hd_W2T2 i.isLt j.isLt)]
    exact hSinv i j
  have hm6_B' : MatAt g3.mem baseT2 d B_int := by change MatAt m6.mem baseT2 d B_int; rw [hm6_mem]; exact hm6_B
  obtain ⟨m7_, hm7_ex, bdm7_, hm7_Out, hm7_ag, _, hm7_in, hm7_out⟩ :=
    progMatMul_execIn (s := projCast le_28_41 g3) (A := S_inv) (B_mat := B_int) (L := L) (V := Vbig)
      (projCast_bounded _ bdg3) (by omega) hdB
      (by simp [projCast, g3, g2, g1, hm6_d]) (by simp [projCast, g3, g2, g1, hm6_p])
      (by simp [projCast, g3, g2, g1, hm6_hi rKU_BaseW2 (by decide), hBW2])
      (by simp [projCast, g3, g2, g1, hm6_hi rKU_BaseT2 (by decide), hBT2])
      (by simp [projCast, g3, g2, g1, hm6_hi rKU_BaseOut (by decide), hBO])
      hd_W2O hd_OT2.symm hm6_Sinv hm6_B' hW2B hT2B hOB hOM hSVbig hBV hBound
  obtain ⟨s', hm7, bds', _, hs'_outR, hs'_mem, hs'_inp, hs'_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_41 bdg3 bdm7_ hm7_ex
  have ha := ha1.seq (ha2.seq (ha3.seq (ha4.seq ha5)))
  have hb := hb1.seq (hb2.seq hb3)
  have hc := hc1.seq (hc2.seq hc3)
  have hd_ := hd1.seq (hd2.seq hd3)
  have he := he1.seq (he2.seq he3)
  have hf := hf1.seq (hf2.seq hf3)
  have hg := hg1.seq (hg2.seq hg3)
  refine ⟨s',
    (ha.seq (hm1.seq (hb.seq (hm2.seq (hc.seq (hm3.seq (hd_.seq (hm4.seq
      (he.seq (hm5.seq (hf.seq (hm6.seq (hg.seq hm7))))))))))))).mono
      (by dsimp only [finSteps]; omega) le_rfl le_rfl,
    bds', by rw [hs'_mem]; exact hm7_Out,
    fun addr hO hW1 hT1 hT2 => by
      rw [hs'_mem, hm7_ag addr hO, projCast_mem]
      change memRead m6.mem addr = memRead s.mem addr
      rw [hm6_mem, hm6_ag addr hT2, projCast_mem]
      change memRead m5.mem addr = memRead s.mem addr
      rw [hm5_mem, hm5_ag addr hT1, projCast_mem]
      exact hm4_ag_all addr hO hW1 hT1 hT2,
    fun r hr => by rw [hs'_outR r (by omega), hg_hi r hr],
    by rw [hs'_inp, hm7_in, projCast_inp]; change m6.inp = s.inp; rw [hm6_inp, hm6_in, projCast_inp]
       change m5.inp = s.inp; rw [hm5_inp, hm5_in, projCast_inp]; change m4.inp = s.inp; rw [hm4_inp, hm4_in, projCast_inp]
       change m3.inp = s.inp; rw [hm3_inp, hm3_in, projCast_inp]; change m2.inp = s.inp; rw [hm2_inp, hm2_in, projCast_inp]
       change m1.inp = s.inp; rw [hm1_inp, hm1_in, projCast_inp]; rfl,
    by rw [hs'_outp, hm7_out, projCast_out]; change m6.out = s.out; rw [hm6_outp, hm6_out, projCast_out]
       change m5.out = s.out; rw [hm5_outp, hm5_out, projCast_out]; change m4.out = s.out; rw [hm4_outp, hm4_out, projCast_out]
       change m3.out = s.out; rw [hm3_outp, hm3_out, projCast_out]; change m2.out = s.out; rw [hm2_outp, hm2_out, projCast_out]
       change m1.out = s.out; rw [hm1_outp, hm1_out, projCast_out]; rfl⟩

/-- **Verified Kato / Sz.-Nagy Unitary Subroutine Theorem (`progApproxKatoUnitary_execIn`)**:
    Computes `approxKatoUnitary L K P0_int P_int` into `baseOut` in `O(K * d³)` RAM steps,
    leaving `P0_int`, `P_int`, and all input parameter registers `31..40` untouched, and
    agreeing with initial memory outside `{baseOut, baseW1, baseW2, baseT1, baseT2}`! -/
theorem progApproxKatoUnitary_execIn
    {d baseP0 baseP baseOut baseW1 baseW2 baseT1 baseT2 L K V B M : ℕ}
    {P0_int P_int : IntMat d} {s : RAMState 41}
    (hd : 1 ≤ d) (hs_bd : s.Bounded B M) (hB : 3 ≤ B)
    (hdB : (bitsOfNat d).length ≤ B) (hKB : (bitsOfNat K).length ≤ B)
    (hD : s.regs rKU_D = d) (hPowL : s.regs rKU_PowL = 2 ^ L) (hK : s.regs rKU_K = K)
    (hBP0 : s.regs rKU_BaseP0 = baseP0) (hBP : s.regs rKU_BaseP = baseP)
    (hBO : s.regs rKU_BaseOut = baseOut) (hBW1 : s.regs rKU_BaseW1 = baseW1)
    (hBW2 : s.regs rKU_BaseW2 = baseW2) (hBT1 : s.regs rKU_BaseT1 = baseT1)
    (hBT2 : s.regs rKU_BaseT2 = baseT2)
    -- Disjointness of writable `{Out, W1, W2, T1, T2}` from read-only `{P0, P}` and pairwise
    (hd_P0O : baseP0 + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseP0)
    (hd_P0W1 : baseP0 + d * d ≤ baseW1 ∨ baseW1 + d * d ≤ baseP0)
    (hd_P0W2 : baseP0 + d * d ≤ baseW2 ∨ baseW2 + d * d ≤ baseP0)
    (hd_P0T1 : baseP0 + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseP0)
    (hd_P0T2 : baseP0 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseP0)
    (hd_PO : baseP + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseP)
    (hd_PW1 : baseP + d * d ≤ baseW1 ∨ baseW1 + d * d ≤ baseP)
    (hd_PW2 : baseP + d * d ≤ baseW2 ∨ baseW2 + d * d ≤ baseP)
    (hd_PT1 : baseP + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseP)
    (hd_PT2 : baseP + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseP)
    (hd_OW1 : baseOut + d * d ≤ baseW1 ∨ baseW1 + d * d ≤ baseOut)
    (hd_OW2 : baseOut + d * d ≤ baseW2 ∨ baseW2 + d * d ≤ baseOut)
    (hd_OT1 : baseOut + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseOut)
    (hd_OT2 : baseOut + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseOut)
    (hd_W12 : baseW1 + d * d ≤ baseW2 ∨ baseW2 + d * d ≤ baseW1)
    (hd_W1T1 : baseW1 + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseW1)
    (hd_W1T2 : baseW1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseW1)
    (hd_W2T1 : baseW2 + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseW2)
    (hd_W2T2 : baseW2 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseW2)
    (hd_T12 : baseT1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseT1)
    (hP0B : baseP0 + d * d < 2 ^ B) (hPB : baseP + d * d < 2 ^ B)
    (hOB : baseOut + d * d < 2 ^ B) (hW1B : baseW1 + d * d < 2 ^ B)
    (hW2B : baseW2 + d * d < 2 ^ B) (hT1B : baseT1 + d * d < 2 ^ B)
    (hT2B : baseT2 + d * d < 2 ^ B)
    (hOM : baseOut + d * d ≤ M) (hW1M : baseW1 + d * d ≤ M)
    (hW2M : baseW2 + d * d ≤ M) (hT1M : baseT1 + d * d ≤ M) (hT2M : baseT2 + d * d ≤ M)
    (hP0 : MatAt s.mem baseP0 d P0_int) (hP : MatAt s.mem baseP d P_int)
    (hP0V : ∀ i j : Fin d, (P0_int i j).natAbs ≤ V)
    (hPV : ∀ i j : Fin d, (P_int i j).natAbs ≤ V)
    (hAV : ∀ i j : Fin d,
      (intMatSub (intMatId d L) (intMatMul L (intMatSub P0_int P_int) (intMatSub P0_int P_int)) i j).natAbs ≤ V)
    (hIterV : ∀ j ≤ K, ∀ i k : Fin d,
      (invSqrtIter L j
        (intMatSub (intMatId d L) (intMatMul L (intMatSub P0_int P_int) (intMatSub P0_int P_int))) i k).natAbs ≤ V)
    (h2L_le_V : 2 ^ L ≤ V) (hV_ge3 : 3 ≤ V)
    (hV_bound :
      let V1 := d * (V * V)
      let V2 := 3 * V + d * (V1 * V1)
      4 * (d * (V2 * V2)) + 1 < 2 ^ B) :
    let invStepCost := 3 * (d * (d * (d * 42 + 20) + 7) + 3) + d * (d * 105 + 28) + 47
    let totSteps :=
      (2 * (d * (d * 38 + 7) + 3) + (d * (d * (d * 42 + 20) + 7) + 3) + (d * (d * 11 + 7) + 3) + 14) +
      (8 + ((d * (d * 23 + 14) + 13) + (K * (invStepCost + 4) + 3))) +
      ((d * (d * 11 + 7) + 3) + 2 * (d * (d * 38 + 7) + 3) +
        3 * (d * (d * (d * 42 + 20) + 7) + 3) + (d * (d * 34 + 7) + 3) + 23)
    ∃ s' : RAMState 41,
      progApproxKatoUnitary.ExecIn s s' totSteps B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseP0 d P0_int ∧
      MatAt s'.mem baseP d P_int ∧
      MatAt s'.mem baseOut d (approxKatoUnitary L K P0_int P_int) ∧
      (∀ r : Fin 41, 31 ≤ r.val → s'.regs r = s.regs r) ∧
      (∀ addr : ℕ,
        (addr < baseOut ∨ baseOut + d * d ≤ addr) →
        (addr < baseW1 ∨ baseW1 + d * d ≤ addr) →
        (addr < baseW2 ∨ baseW2 + d * d ≤ addr) →
        (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
        (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
        memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro invStepCost totSteps
  dsimp only at hV_bound
  set V1 := d * (V * V)
  set V2 := 3 * V + d * (V1 * V1)
  set A_int := intMatSub (intMatId d L) (intMatMul L (intMatSub P0_int P_int) (intMatSub P0_int P_int))
  have h5_le_V2 : 5 * d * (V * V) ≤ V2 := by
    have h1 : 5 ≤ V * V := Nat.le_trans (by decide : 5 ≤ 3 * 3) (Nat.mul_le_mul hV_ge3 hV_ge3)
    have h2 : 5 * V1 ≤ (V * V) * V1 := Nat.mul_le_mul_right V1 h1
    have h3 : (V * V) * V1 ≤ V1 * V1 := Nat.mul_le_mul_right V1 (Nat.le_mul_of_pos_left _ hd)
    have h4 : V1 * V1 ≤ d * (V1 * V1) := Nat.le_mul_of_pos_left _ hd
    have h5 : 5 * d * (V * V) = 5 * V1 := by dsimp only [V1]; ring
    exact h5 ▸ (h2.trans (h3.trans (h4.trans (Nat.le_add_left _ _))))
  have hBound_fin : 2 * (d * ((5 * d * (V * V)) * (5 * d * (V * V)))) + 1 < 2 ^ B := by
    have h1 := Nat.mul_le_mul_left d (Nat.mul_le_mul h5_le_V2 h5_le_V2)
    have h2 : 2 * (d * ((5 * d * (V * V)) * (5 * d * (V * V)))) + 1 ≤ 4 * (d * (V2 * V2)) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul (by decide : 2 ≤ 4) h1) 1
    exact lt_of_le_of_lt h2 hV_bound
  have hBound_prep : 2 * (d * ((2 * V) * (2 * V))) + 2 * V + 1 < 2 ^ B := by
    have h1 : 2 * V ≤ V1 :=
      (Nat.mul_le_mul_right V (le_trans (by decide : 2 ≤ 3) hV_ge3)).trans (Nat.le_mul_of_pos_left _ hd)
    have h2 : d * ((2 * V) * (2 * V)) ≤ d * (V1 * V1) := Nat.mul_le_mul_left d (Nat.mul_le_mul h1 h1)
    have hV2_ge1 : 1 ≤ V2 := le_trans (le_trans (by decide : 1 ≤ 3) hV_ge3)
      (le_trans (Nat.le_mul_of_pos_left V (by decide : 0 < 3)) (Nat.le_add_right _ _))
    have h3 : V2 ≤ d * (V2 * V2) :=
      (Nat.le_mul_of_pos_right V2 hV2_ge1).trans (Nat.le_mul_of_pos_left _ hd)
    have h4 : 2 * (d * ((2 * V) * (2 * V))) + 2 * V + 1 ≤ 4 * V2 + 1 := by
      have : d * ((2 * V) * (2 * V)) + V ≤ V2 := by
        dsimp only [V2]; linarith
      linarith
    exact lt_of_le_of_lt (by linarith) hV_bound
  -- Phase 1: `W1 := A_int`
  obtain ⟨s1, hs1_ex, bds1, hs1_A, hs1_ag, hs1_hi, hs1_in, hs1_out⟩ :=
    progKU_prepA_execIn hd hs_bd hB hdB hD hPowL hBP0 hBP hBW1 hBT1 hBT2
      hd_P0T1 hd_PT1 hd_W1T1 hd_W1T2 hd_T12 hP0B hPB hW1B hT1B hT2B hW1M hT1M hT2M
      hP0 hP hP0V hPV h2L_le_V hBound_prep
  -- Phase 2: `W2 := invSqrtIter L K W1`
  let q1 := s1.setReg (emb28_41 rD) (s1.regs rKU_D)
  let q2 := q1.setReg (emb28_41 rPow) (q1.regs rKU_PowL)
  let q3 := q2.setReg (emb31_41 rIterBound) (q2.regs rKU_K)
  let q4 := q3.setReg (emb28_41 rBaseA) (q3.regs rKU_BaseW1)
  let q5 := q4.setReg (emb28_41 rBaseB) (q4.regs rKU_BaseOut)
  let q6 := q5.setReg (emb28_41 rBaseOut) (q5.regs rKU_BaseW2)
  let q7 := q6.setReg (emb28_41 rBaseT1) (q6.regs rKU_BaseT1)
  let q8 := q7.setReg (emb28_41 rBaseT2) (q7.regs rKU_BaseT2)
  have hq1 : (RAMProg.copy rKU_D (emb28_41 rD)).ExecIn s1 q1 1 B M := execIn_copy bds1
  have hq2 : (RAMProg.copy rKU_PowL (emb28_41 rPow)).ExecIn q1 q2 1 B M := execIn_copy (hq1.choose_spec.2.invariants).2.1
  have hq3 : (RAMProg.copy rKU_K (emb31_41 rIterBound)).ExecIn q2 q3 1 B M := execIn_copy (hq2.choose_spec.2.invariants).2.1
  have hq4 : (RAMProg.copy rKU_BaseW1 (emb28_41 rBaseA)).ExecIn q3 q4 1 B M := execIn_copy (hq3.choose_spec.2.invariants).2.1
  have hq5 : (RAMProg.copy rKU_BaseOut (emb28_41 rBaseB)).ExecIn q4 q5 1 B M := execIn_copy (hq4.choose_spec.2.invariants).2.1
  have hq6 : (RAMProg.copy rKU_BaseW2 (emb28_41 rBaseOut)).ExecIn q5 q6 1 B M := execIn_copy (hq5.choose_spec.2.invariants).2.1
  have hq7 : (RAMProg.copy rKU_BaseT1 (emb28_41 rBaseT1)).ExecIn q6 q7 1 B M := execIn_copy (hq6.choose_spec.2.invariants).2.1
  have hq8 : (RAMProg.copy rKU_BaseT2 (emb28_41 rBaseT2)).ExecIn q7 q8 1 B M := execIn_copy (hq7.choose_spec.2.invariants).2.1
  have bdq8 : q8.Bounded B M := (hq8.choose_spec.2.invariants).2.1
  have hq_hi : ∀ r : Fin 41, 31 ≤ r.val → q8.regs r = s.regs r := fun r hr => by
    simp only [q8, q7, q6, q5, q4, q3, q2, q1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hs1_hi r hr
  obtain ⟨m2_, hm2_ex, bdm2_, _, hm2_Sinv, hm2_ag, hm2_in, hm2_out⟩ :=
    progInvSqrtIter_execIn (s := projCast le_31_41 q8) (A_int := A_int) (L := L) (K := K) (V := V)
      hd (projCast_bounded _ bdq8) hB hdB hKB
      (by change q8.regs (emb31_41 (emb28 rD)) = d; rw [emb31_41_emb28]
          simp [q8, q7, q6, q5, q4, q3, q2, q1, hs1_hi rKU_D (by decide), hD])
      (by simp [projCast, q8, q7, q6, q5, q4, q3, q2, q1, hs1_hi rKU_PowL (by decide), hPowL])
      (by simp [projCast, q8, q7, q6, q5, q4, q3, q2, q1, hs1_hi rKU_BaseW1 (by decide), hBW1])
      (by simp [projCast, q8, q7, q6, q5, q4, q3, q2, q1, hs1_hi rKU_BaseOut (by decide), hBO])
      (by simp [projCast, q8, q7, q6, q5, q4, q3, q2, q1, hs1_hi rKU_BaseW2 (by decide), hBW2])
      (by simp [projCast, q8, q7, q6, q5, q4, q3, q2, q1, hs1_hi rKU_BaseT1 (by decide), hBT1])
      (by simp [projCast, q8, q7, q6, q5, q4, q3, q2, q1, hs1_hi rKU_BaseT2 (by decide), hBT2])
      (by simp [projCast, q8, q7, q6, q5, q4, q3, q2, q1, hs1_hi rKU_K (by decide), hK])
      hd_W12 hd_W1T1 hd_W1T2 hd_OW1.symm hd_OW2 hd_OT1 hd_OT2 hd_W2T1 hd_W2T2 hd_T12
      hW1B hOB hW2B hT1B hT2B hOM hW2M hT1M hT2M hs1_A hAV
      (fun j hj => hIterV j (le_of_lt hj)) h2L_le_V hV_bound
  obtain ⟨s2, hm2, bds2, _, hs2_outR, hs2_mem, hs2_inp, hs2_outp⟩ :=
    mapRegs_execIn_cast_ex le_31_41 bdq8 bdm2_ hm2_ex
  have hs2_hi : ∀ r : Fin 41, 31 ≤ r.val → s2.regs r = s.regs r := fun r hr => by
    rw [hs2_outR r hr, hq_hi r hr]
  have hs2_ag : ∀ addr : ℕ,
      (addr < baseOut ∨ baseOut + d * d ≤ addr) →
      (addr < baseW1 ∨ baseW1 + d * d ≤ addr) →
      (addr < baseW2 ∨ baseW2 + d * d ≤ addr) →
      (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
      (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
      memRead s2.mem addr = memRead s.mem addr := fun addr hO hW1 hW2 hT1 hT2 => by
    rw [hs2_mem, hm2_ag addr hO hW2 hT1 hT2, projCast_mem]
    exact hs1_ag addr hW1 hT1 hT2
  have hs2_P0 : MatAt s2.mem baseP0 d P0_int := fun i j => by
    rw [hs2_ag _ (addr_outside_of_disj hd_P0O i.isLt j.isLt)
      (addr_outside_of_disj hd_P0W1 i.isLt j.isLt) (addr_outside_of_disj hd_P0W2 i.isLt j.isLt)
      (addr_outside_of_disj hd_P0T1 i.isLt j.isLt) (addr_outside_of_disj hd_P0T2 i.isLt j.isLt)]
    exact hP0 i j
  have hs2_P : MatAt s2.mem baseP d P_int := fun i j => by
    rw [hs2_ag _ (addr_outside_of_disj hd_PO i.isLt j.isLt)
      (addr_outside_of_disj hd_PW1 i.isLt j.isLt) (addr_outside_of_disj hd_PW2 i.isLt j.isLt)
      (addr_outside_of_disj hd_PT1 i.isLt j.isLt) (addr_outside_of_disj hd_PT2 i.isLt j.isLt)]
    exact hP i j
  have hs2_Sinv : MatAt s2.mem baseW2 d (invSqrtIter L K A_int) := by rw [hs2_mem]; exact hm2_Sinv
  -- Phase 3: `Out := S_inv * B_int`
  obtain ⟨s3, hs3_ex, bds3, hs3_Out, hs3_ag, hs3_hi, hs3_in, hs3_out⟩ :=
    progKU_finish_execIn (S_inv := invSqrtIter L K A_int) hd bds2 hB hdB
      (by rw [hs2_hi _ (by decide), hD]) (by rw [hs2_hi _ (by decide), hPowL])
      (by rw [hs2_hi _ (by decide), hBP0]) (by rw [hs2_hi _ (by decide), hBP])
      (by rw [hs2_hi _ (by decide), hBO]) (by rw [hs2_hi _ (by decide), hBW1])
      (by rw [hs2_hi _ (by decide), hBW2]) (by rw [hs2_hi _ (by decide), hBT1])
      (by rw [hs2_hi _ (by decide), hBT2])
      hd_P0T1 hd_P0T2 hd_P0O hd_P0W1 hd_PT1 hd_PT2 hd_PO hd_PW1
      hd_OW2.symm hd_W12.symm hd_W2T1 hd_W2T2 hd_OT1 hd_OT2 hd_W1T1 hd_W1T2 hd_T12
      hP0B hPB hOB hW1B hW2B hT1B hT2B hOM hW1M hT1M hT2M
      hs2_P0 hs2_P hs2_Sinv hP0V hPV (hIterV K le_rfl) h2L_le_V hBound_fin
  have hs3_ag_all : ∀ addr : ℕ,
      (addr < baseOut ∨ baseOut + d * d ≤ addr) →
      (addr < baseW1 ∨ baseW1 + d * d ≤ addr) →
      (addr < baseW2 ∨ baseW2 + d * d ≤ addr) →
      (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
      (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
      memRead s3.mem addr = memRead s.mem addr := fun addr hO hW1 hW2 hT1 hT2 => by
    rw [hs3_ag addr hO hW1 hT1 hT2, hs2_ag addr hO hW1 hW2 hT1 hT2]
  have hs3_P0 : MatAt s3.mem baseP0 d P0_int := fun i j => by
    rw [hs3_ag_all _ (addr_outside_of_disj hd_P0O i.isLt j.isLt)
      (addr_outside_of_disj hd_P0W1 i.isLt j.isLt) (addr_outside_of_disj hd_P0W2 i.isLt j.isLt)
      (addr_outside_of_disj hd_P0T1 i.isLt j.isLt) (addr_outside_of_disj hd_P0T2 i.isLt j.isLt)]
    exact hP0 i j
  have hs3_P : MatAt s3.mem baseP d P_int := fun i j => by
    rw [hs3_ag_all _ (addr_outside_of_disj hd_PO i.isLt j.isLt)
      (addr_outside_of_disj hd_PW1 i.isLt j.isLt) (addr_outside_of_disj hd_PW2 i.isLt j.isLt)
      (addr_outside_of_disj hd_PT1 i.isLt j.isLt) (addr_outside_of_disj hd_PT2 i.isLt j.isLt)]
    exact hP i j
  have hq := hq1.seq (hq2.seq (hq3.seq (hq4.seq (hq5.seq (hq6.seq (hq7.seq hq8))))))
  have hs2_ex := hq.seq hm2
  refine ⟨s3,
    (hs1_ex.seq (hs2_ex.seq hs3_ex)).mono (by dsimp only [totSteps, invStepCost]; omega) le_rfl le_rfl,
    bds3, hs3_P0, hs3_P, hs3_Out,
    fun r hr => by rw [hs3_hi r hr, hs2_hi r hr],
    hs3_ag_all,
    by rw [hs3_in, hs2_inp, hm2_in, projCast_inp]; exact hs1_in,
    by rw [hs3_out, hs2_outp, hm2_out, projCast_out]; exact hs1_out⟩

/-! ### Effective Hamiltonian Subroutine (`progApproxHeff : RAMProg 36`) -/

abbrev rHE_D : Fin 36 := 28
abbrev rHE_PowL : Fin 36 := 29
abbrev rHE_BaseP0 : Fin 36 := 30
abbrev rHE_BaseU : Fin 36 := 31
abbrev rHE_BaseH : Fin 36 := 32
abbrev rHE_BaseOut : Fin 36 := 33
abbrev rHE_BaseT1 : Fin 36 := 34
abbrev rHE_BaseT2 : Fin 36 := 35

/-- Single fixed `RAMProg 36` computing `approxHeff L P0_int U_int H_int` in `O(d³)` RAM steps,
    leaving `P0_int`, `U_int`, `H_int`, and all input registers `28..35` untouched. -/
def progApproxHeff : RAMProg 36 :=
  seqList [
    seqList [.copy rHE_D (emb28_36 rD), .copy rHE_PowL (emb28_36 rPow),
      .copy rHE_BaseU (emb28_36 rBaseA), .copy rHE_BaseH (emb28_36 rBaseB),
      .copy rHE_BaseT1 (emb28_36 rBaseOut)],
    mapRegs emb28_36 progMatMul,
    seqList [.copy rHE_BaseU (emb28_36 rBaseA), .copy rHE_BaseT2 (emb28_36 rBaseOut)],
    mapRegs emb28_36 progMatTrans,
    seqList [.copy rHE_BaseT1 (emb28_36 rBaseA), .copy rHE_BaseT2 (emb28_36 rBaseB),
      .copy rHE_BaseOut (emb28_36 rBaseOut)],
    mapRegs emb28_36 progMatMul,
    seqList [.copy rHE_BaseP0 (emb28_36 rBaseA), .copy rHE_BaseOut (emb28_36 rBaseB),
      .copy rHE_BaseT1 (emb28_36 rBaseOut)],
    mapRegs emb28_36 progMatMul,
    seqList [.copy rHE_BaseT1 (emb28_36 rBaseA), .copy rHE_BaseP0 (emb28_36 rBaseB),
      .copy rHE_BaseOut (emb28_36 rBaseOut)],
    mapRegs emb28_36 progMatMul
  ]

/-- **Verified Effective Hamiltonian Subroutine Theorem (`progApproxHeff_execIn`)**:
    Computes `approxHeff L P0_int U_int H_int` into `baseOut` in `O(d³)` RAM steps,
    leaving `P0_int`, `U_int`, `H_int`, and all input registers `28..35` untouched, and
    agreeing with initial memory outside `{baseOut, baseT1, baseT2}`! -/
theorem progApproxHeff_execIn
    {d baseP0 baseU baseH baseOut baseT1 baseT2 L V B M : ℕ}
    {P0_int U_int H_int : IntMat d} {s : RAMState 36}
    (hd : 1 ≤ d) (hV1 : 1 ≤ V) (hs_bd : s.Bounded B M) (hB : 2 ≤ B)
    (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rHE_D = d) (hPowL : s.regs rHE_PowL = 2 ^ L)
    (hBP0 : s.regs rHE_BaseP0 = baseP0) (hBU : s.regs rHE_BaseU = baseU)
    (hBH : s.regs rHE_BaseH = baseH) (hBO : s.regs rHE_BaseOut = baseOut)
    (hBT1 : s.regs rHE_BaseT1 = baseT1) (hBT2 : s.regs rHE_BaseT2 = baseT2)
    (hd_P0O : baseP0 + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseP0)
    (hd_P0T1 : baseP0 + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseP0)
    (hd_P0T2 : baseP0 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseP0)
    (hd_UO : baseU + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseU)
    (hd_UT1 : baseU + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseU)
    (hd_UT2 : baseU + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseU)
    (hd_HO : baseH + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseH)
    (hd_HT1 : baseH + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseH)
    (hd_HT2 : baseH + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseH)
    (hd_OT1 : baseOut + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseOut)
    (hd_OT2 : baseOut + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseOut)
    (hd_T12 : baseT1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseT1)
    (hP0B : baseP0 + d * d < 2 ^ B) (hUB : baseU + d * d < 2 ^ B) (hHB : baseH + d * d < 2 ^ B)
    (hOB : baseOut + d * d < 2 ^ B) (hT1B : baseT1 + d * d < 2 ^ B) (hT2B : baseT2 + d * d < 2 ^ B)
    (hOM : baseOut + d * d ≤ M) (hT1M : baseT1 + d * d ≤ M) (hT2M : baseT2 + d * d ≤ M)
    (hP0 : MatAt s.mem baseP0 d P0_int) (hU : MatAt s.mem baseU d U_int) (hH : MatAt s.mem baseH d H_int)
    (hP0V : ∀ i j : Fin d, (P0_int i j).natAbs ≤ V)
    (hUV : ∀ i j : Fin d, (U_int i j).natAbs ≤ V)
    (hHV : ∀ i j : Fin d, (H_int i j).natAbs ≤ V)
    (hV_bound :
      let V1 := d * (V * V)
      let V2 := d * (V1 * V1)
      let V3 := d * (V2 * V2)
      2 * (d * (V3 * V3)) + 1 < 2 ^ B) :
    let totSteps := 4 * (d * (d * (d * 42 + 20) + 7) + 3) + (d * (d * 12 + 7) + 3) + 16
    ∃ s' : RAMState 36,
      progApproxHeff.ExecIn s s' totSteps B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseP0 d P0_int ∧
      MatAt s'.mem baseU d U_int ∧
      MatAt s'.mem baseH d H_int ∧
      MatAt s'.mem baseOut d (approxHeff L P0_int U_int H_int) ∧
      (∀ r : Fin 36, 28 ≤ r.val → s'.regs r = s.regs r) ∧
      (∀ addr : ℕ,
        (addr < baseOut ∨ baseOut + d * d ≤ addr) →
        (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
        (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
        memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro totSteps
  dsimp only at hV_bound
  set V1 := d * (V * V)
  set V2 := d * (V1 * V1)
  set V3 := d * (V2 * V2)
  have hV_le_V1 : V ≤ V1 :=
    (Nat.le_mul_of_pos_right V hV1).trans (Nat.le_mul_of_pos_left _ hd)
  have hV1_ge1 : 1 ≤ V1 := le_trans hV1 hV_le_V1
  have hV1_le_V2 : V1 ≤ V2 :=
    (Nat.le_mul_of_pos_right V1 hV1_ge1).trans (Nat.le_mul_of_pos_left _ hd)
  have hV2_ge1 : 1 ≤ V2 := le_trans hV1_ge1 hV1_le_V2
  have hV2_le_V3 : V2 ≤ V3 :=
    (Nat.le_mul_of_pos_right V2 hV2_ge1).trans (Nat.le_mul_of_pos_left _ hd)
  have hV_le_V2 : V ≤ V2 := hV_le_V1.trans hV1_le_V2
  have hV_le_V3 : V ≤ V3 := hV_le_V2.trans hV2_le_V3
  have hB1 : 2 * (d * (V * V)) + 1 < 2 ^ B := by
    have := Nat.mul_le_mul_left d (Nat.mul_le_mul hV_le_V3 hV_le_V3); omega
  have hB2 : 2 * (d * (V1 * V1)) + 1 < 2 ^ B := by
    have h1 := hV1_le_V2.trans hV2_le_V3
    have := Nat.mul_le_mul_left d (Nat.mul_le_mul h1 h1); omega
  have hB3 : 2 * (d * (V2 * V2)) + 1 < 2 ^ B := by
    have := Nat.mul_le_mul_left d (Nat.mul_le_mul hV2_le_V3 hV2_le_V3); omega
  set UH := intMatMul L U_int H_int
  set Ut := intMatTrans U_int
  set UHUh := intMatMul L UH Ut
  set P0_UHUh := intMatMul L P0_int UHUh
  have hUHV : ∀ i j : Fin d, (UH i j).natAbs ≤ V1 := intMatMul_entry_natAbs_le L V hUV hHV
  have hUtV : ∀ i j : Fin d, (Ut i j).natAbs ≤ V1 := fun i j => (hUV j i).trans hV_le_V1
  have hUHUhV : ∀ i j : Fin d, (UHUh i j).natAbs ≤ V2 := intMatMul_entry_natAbs_le L V1 hUHV hUtV
  have hP0V2 : ∀ i j : Fin d, (P0_int i j).natAbs ≤ V2 := fun i j => (hP0V i j).trans hV_le_V2
  have hP0_UHUhV : ∀ i j : Fin d, (P0_UHUh i j).natAbs ≤ V3 := intMatMul_entry_natAbs_le L V2 hP0V2 hUHUhV
  have hP0V3 : ∀ i j : Fin d, (P0_int i j).natAbs ≤ V3 := fun i j => (hP0V i j).trans hV_le_V3
  -- Step 1: `T1 := U * H`
  let a1 := s.setReg (emb28_36 rD) (s.regs rHE_D)
  let a2 := a1.setReg (emb28_36 rPow) (a1.regs rHE_PowL)
  let a3 := a2.setReg (emb28_36 rBaseA) (a2.regs rHE_BaseU)
  let a4 := a3.setReg (emb28_36 rBaseB) (a3.regs rHE_BaseH)
  let a5 := a4.setReg (emb28_36 rBaseOut) (a4.regs rHE_BaseT1)
  have ha1 : (RAMProg.copy rHE_D (emb28_36 rD)).ExecIn s a1 1 B M := execIn_copy hs_bd
  have ha2 : (RAMProg.copy rHE_PowL (emb28_36 rPow)).ExecIn a1 a2 1 B M := execIn_copy (ha1.choose_spec.2.invariants).2.1
  have ha3 : (RAMProg.copy rHE_BaseU (emb28_36 rBaseA)).ExecIn a2 a3 1 B M := execIn_copy (ha2.choose_spec.2.invariants).2.1
  have ha4 : (RAMProg.copy rHE_BaseH (emb28_36 rBaseB)).ExecIn a3 a4 1 B M := execIn_copy (ha3.choose_spec.2.invariants).2.1
  have ha5 : (RAMProg.copy rHE_BaseT1 (emb28_36 rBaseOut)).ExecIn a4 a5 1 B M := execIn_copy (ha4.choose_spec.2.invariants).2.1
  have bda5 : a5.Bounded B M := (ha5.choose_spec.2.invariants).2.1
  have ha_hi : ∀ r : Fin 36, 28 ≤ r.val → a5.regs r = s.regs r := fun r hr => by
    simp only [a5, a4, a3, a2, a1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
  obtain ⟨m1_, hm1_ex, bdm1_, hm1_UH, hm1_ag, hm1_low, hm1_in, hm1_out⟩ :=
    progMatMul_execIn (s := projCast le_28_36 a5) (A := U_int) (B_mat := H_int) (L := L) (V := V)
      (projCast_bounded _ bda5) hB hdB
      (by simp [projCast, a5, a4, a3, a2, a1, hD]) (by simp [projCast, a5, a4, a3, a2, a1, hPowL])
      (by simp [projCast, a5, a4, a3, a2, a1, hBU]) (by simp [projCast, a5, a4, a3, a2, a1, hBH])
      (by simp [projCast, a5, a4, a3, a2, a1, hBT1])
      hd_UT1 hd_HT1 hU hH hUB hHB hT1B hT1M hUV hHV hB1
  obtain ⟨m1, hm1, bdm1, hm1_inR, hm1_outR, hm1_mem, hm1_inp, hm1_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_36 bda5 bdm1_ hm1_ex
  have hm1_hi : ∀ r : Fin 36, 28 ≤ r.val → m1.regs r = s.regs r := fun r hr => by
    rw [hm1_outR r hr, ha_hi r hr]
  have hm1_d : m1.regs (emb28_36 rD) = d := by
    rw [hm1_inR rD, hm1_low rD (by decide)]; simp [projCast, a5, a4, a3, a2, a1, hD]
  have hm1_p : m1.regs (emb28_36 rPow) = 2 ^ L := by
    rw [hm1_inR rPow, hm1_low rPow (by decide)]; simp [projCast, a5, a4, a3, a2, a1, hPowL]
  -- Step 2: `T2 := trans U`
  let b1 := m1.setReg (emb28_36 rBaseA) (m1.regs rHE_BaseU)
  let b2 := b1.setReg (emb28_36 rBaseOut) (b1.regs rHE_BaseT2)
  have hb1 : (RAMProg.copy rHE_BaseU (emb28_36 rBaseA)).ExecIn m1 b1 1 B M := execIn_copy bdm1
  have hb2 : (RAMProg.copy rHE_BaseT2 (emb28_36 rBaseOut)).ExecIn b1 b2 1 B M := execIn_copy (hb1.choose_spec.2.invariants).2.1
  have bdb2 : b2.Bounded B M := (hb2.choose_spec.2.invariants).2.1
  have hb_hi : ∀ r : Fin 36, 28 ≤ r.val → b2.regs r = s.regs r := fun r hr => by
    simp only [b2, b1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm1_hi r hr
  have hm1_U : MatAt b2.mem baseU d U_int := by
    change MatAt m1.mem baseU d U_int; rw [hm1_mem]
    exact matAt_of_agreeOutside hd_UT1 hm1_ag hU
  obtain ⟨m2_, hm2_ex, bdm2_, hm2_Ut, hm2_ag, hm2_low, hm2_in, hm2_out⟩ :=
    progMatTrans_execIn (s := projCast le_28_36 b2) (A := U_int)
      (projCast_bounded _ bdb2) (by omega) hdB
      (by simp [projCast, b2, b1, hm1_d])
      (by simp [projCast, b2, b1, hm1_hi rHE_BaseU (by decide), hBU])
      (by simp [projCast, b2, b1, hm1_hi rHE_BaseT2 (by decide), hBT2])
      hd_UT2 hm1_U hUB hT2B hT2M
  obtain ⟨m2, hm2, bdm2, hm2_inR, hm2_outR, hm2_mem, hm2_inp, hm2_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_36 bdb2 bdm2_ hm2_ex
  have hm2_hi : ∀ r : Fin 36, 28 ≤ r.val → m2.regs r = s.regs r := fun r hr => by
    rw [hm2_outR r hr, hb_hi r hr]
  have hm2_d : m2.regs (emb28_36 rD) = d := by
    rw [hm2_inR rD, hm2_low rD (by decide)]; simp [projCast, b2, b1, hm1_d]
  have hm2_p : m2.regs (emb28_36 rPow) = 2 ^ L := by
    rw [hm2_inR rPow, hm2_low rPow (by decide)]; simp [projCast, b2, b1, hm1_p]
  -- Step 3: `Out := T1 * T2` (`UHUh`)
  let c1 := m2.setReg (emb28_36 rBaseA) (m2.regs rHE_BaseT1)
  let c2 := c1.setReg (emb28_36 rBaseB) (c1.regs rHE_BaseT2)
  let c3 := c2.setReg (emb28_36 rBaseOut) (c2.regs rHE_BaseOut)
  have hc1 : (RAMProg.copy rHE_BaseT1 (emb28_36 rBaseA)).ExecIn m2 c1 1 B M := execIn_copy bdm2
  have hc2 : (RAMProg.copy rHE_BaseT2 (emb28_36 rBaseB)).ExecIn c1 c2 1 B M := execIn_copy (hc1.choose_spec.2.invariants).2.1
  have hc3 : (RAMProg.copy rHE_BaseOut (emb28_36 rBaseOut)).ExecIn c2 c3 1 B M := execIn_copy (hc2.choose_spec.2.invariants).2.1
  have bdc3 : c3.Bounded B M := (hc3.choose_spec.2.invariants).2.1
  have hc_hi : ∀ r : Fin 36, 28 ≤ r.val → c3.regs r = s.regs r := fun r hr => by
    simp only [c3, c2, c1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm2_hi r hr
  have hm2_UH' : MatAt c3.mem baseT1 d UH := by
    change MatAt m2.mem baseT1 d UH; rw [hm2_mem]
    have h1 : MatAt (projCast le_28_36 b2).mem baseT1 d UH := by
      change MatAt m1.mem baseT1 d UH; rw [hm1_mem]; exact hm1_UH
    exact matAt_of_agreeOutside hd_T12 hm2_ag h1
  have hm2_Ut' : MatAt c3.mem baseT2 d Ut := by change MatAt m2.mem baseT2 d Ut; rw [hm2_mem]; exact hm2_Ut
  obtain ⟨m3_, hm3_ex, bdm3_, hm3_UHUh, hm3_ag, hm3_low, hm3_in, hm3_out⟩ :=
    progMatMul_execIn (s := projCast le_28_36 c3) (A := UH) (B_mat := Ut) (L := L) (V := V1)
      (projCast_bounded _ bdc3) hB hdB
      (by simp [projCast, c3, c2, c1, hm2_d]) (by simp [projCast, c3, c2, c1, hm2_p])
      (by simp [projCast, c3, c2, c1, hm2_hi rHE_BaseT1 (by decide), hBT1])
      (by simp [projCast, c3, c2, c1, hm2_hi rHE_BaseT2 (by decide), hBT2])
      (by simp [projCast, c3, c2, c1, hm2_hi rHE_BaseOut (by decide), hBO])
      hd_OT1.symm hd_OT2.symm hm2_UH' hm2_Ut' hT1B hT2B hOB hOM hUHV hUtV hB2
  obtain ⟨m3, hm3, bdm3, hm3_inR, hm3_outR, hm3_mem, hm3_inp, hm3_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_36 bdc3 bdm3_ hm3_ex
  have hm3_hi : ∀ r : Fin 36, 28 ≤ r.val → m3.regs r = s.regs r := fun r hr => by
    rw [hm3_outR r hr, hc_hi r hr]
  have hm3_d : m3.regs (emb28_36 rD) = d := by
    rw [hm3_inR rD, hm3_low rD (by decide)]; simp [projCast, c3, c2, c1, hm2_d]
  have hm3_p : m3.regs (emb28_36 rPow) = 2 ^ L := by
    rw [hm3_inR rPow, hm3_low rPow (by decide)]; simp [projCast, c3, c2, c1, hm2_p]
  have hm3_ag_all : ∀ addr : ℕ,
      (addr < baseOut ∨ baseOut + d * d ≤ addr) →
      (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
      (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
      memRead m3.mem addr = memRead s.mem addr := fun addr hO hT1 hT2 => by
    rw [hm3_mem, hm3_ag addr hO, projCast_mem]
    change memRead m2.mem addr = memRead s.mem addr
    rw [hm2_mem, hm2_ag addr hT2, projCast_mem]
    change memRead m1.mem addr = memRead s.mem addr
    rw [hm1_mem, hm1_ag addr hT1, projCast_mem]; rfl
  -- Step 4: `T1 := P0 * Out` (`P0_UHUh`)
  let e1 := m3.setReg (emb28_36 rBaseA) (m3.regs rHE_BaseP0)
  let e2 := e1.setReg (emb28_36 rBaseB) (e1.regs rHE_BaseOut)
  let e3 := e2.setReg (emb28_36 rBaseOut) (e2.regs rHE_BaseT1)
  have he1 : (RAMProg.copy rHE_BaseP0 (emb28_36 rBaseA)).ExecIn m3 e1 1 B M := execIn_copy bdm3
  have he2 : (RAMProg.copy rHE_BaseOut (emb28_36 rBaseB)).ExecIn e1 e2 1 B M := execIn_copy (he1.choose_spec.2.invariants).2.1
  have he3 : (RAMProg.copy rHE_BaseT1 (emb28_36 rBaseOut)).ExecIn e2 e3 1 B M := execIn_copy (he2.choose_spec.2.invariants).2.1
  have bde3 : e3.Bounded B M := (he3.choose_spec.2.invariants).2.1
  have he_hi : ∀ r : Fin 36, 28 ≤ r.val → e3.regs r = s.regs r := fun r hr => by
    simp only [e3, e2, e1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm3_hi r hr
  have hm3_P0 : MatAt e3.mem baseP0 d P0_int := fun i j => by
    change memRead m3.mem _ = _
    rw [hm3_ag_all _ (addr_outside_of_disj hd_P0O i.isLt j.isLt)
      (addr_outside_of_disj hd_P0T1 i.isLt j.isLt) (addr_outside_of_disj hd_P0T2 i.isLt j.isLt)]
    exact hP0 i j
  have hm3_UHUh' : MatAt e3.mem baseOut d UHUh := by change MatAt m3.mem baseOut d UHUh; rw [hm3_mem]; exact hm3_UHUh
  obtain ⟨m4_, hm4_ex, bdm4_, hm4_P0U, hm4_ag, hm4_low, hm4_in, hm4_out⟩ :=
    progMatMul_execIn (s := projCast le_28_36 e3) (A := P0_int) (B_mat := UHUh) (L := L) (V := V2)
      (projCast_bounded _ bde3) hB hdB
      (by simp [projCast, e3, e2, e1, hm3_d]) (by simp [projCast, e3, e2, e1, hm3_p])
      (by simp [projCast, e3, e2, e1, hm3_hi rHE_BaseP0 (by decide), hBP0])
      (by simp [projCast, e3, e2, e1, hm3_hi rHE_BaseOut (by decide), hBO])
      (by simp [projCast, e3, e2, e1, hm3_hi rHE_BaseT1 (by decide), hBT1])
      hd_P0T1 hd_OT1 hm3_P0 hm3_UHUh' hP0B hOB hT1B hT1M hP0V2 hUHUhV hB3
  obtain ⟨m4, hm4, bdm4, hm4_inR, hm4_outR, hm4_mem, hm4_inp, hm4_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_36 bde3 bdm4_ hm4_ex
  have hm4_hi : ∀ r : Fin 36, 28 ≤ r.val → m4.regs r = s.regs r := fun r hr => by
    rw [hm4_outR r hr, he_hi r hr]
  have hm4_d : m4.regs (emb28_36 rD) = d := by
    rw [hm4_inR rD, hm4_low rD (by decide)]; simp [projCast, e3, e2, e1, hm3_d]
  have hm4_p : m4.regs (emb28_36 rPow) = 2 ^ L := by
    rw [hm4_inR rPow, hm4_low rPow (by decide)]; simp [projCast, e3, e2, e1, hm3_p]
  -- Step 5: `Out := T1 * P0` (`approxHeff`)
  let f1 := m4.setReg (emb28_36 rBaseA) (m4.regs rHE_BaseT1)
  let f2 := f1.setReg (emb28_36 rBaseB) (f1.regs rHE_BaseP0)
  let f3 := f2.setReg (emb28_36 rBaseOut) (f2.regs rHE_BaseOut)
  have hf1 : (RAMProg.copy rHE_BaseT1 (emb28_36 rBaseA)).ExecIn m4 f1 1 B M := execIn_copy bdm4
  have hf2 : (RAMProg.copy rHE_BaseP0 (emb28_36 rBaseB)).ExecIn f1 f2 1 B M := execIn_copy (hf1.choose_spec.2.invariants).2.1
  have hf3 : (RAMProg.copy rHE_BaseOut (emb28_36 rBaseOut)).ExecIn f2 f3 1 B M := execIn_copy (hf2.choose_spec.2.invariants).2.1
  have bdf3 : f3.Bounded B M := (hf3.choose_spec.2.invariants).2.1
  have hf_hi : ∀ r : Fin 36, 28 ≤ r.val → f3.regs r = s.regs r := fun r hr => by
    simp only [f3, f2, f1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm4_hi r hr
  have hm4_P0U' : MatAt f3.mem baseT1 d P0_UHUh := by change MatAt m4.mem baseT1 d P0_UHUh; rw [hm4_mem]; exact hm4_P0U
  have hm4_P0 : MatAt f3.mem baseP0 d P0_int := by
    change MatAt m4.mem baseP0 d P0_int; rw [hm4_mem]
    exact matAt_of_agreeOutside hd_P0T1 hm4_ag hm3_P0
  obtain ⟨m5_, hm5_ex, bdm5_, hm5_Out, hm5_ag, _, hm5_in, hm5_out⟩ :=
    progMatMul_execIn (s := projCast le_28_36 f3) (A := P0_UHUh) (B_mat := P0_int) (L := L) (V := V3)
      (projCast_bounded _ bdf3) hB hdB
      (by simp [projCast, f3, f2, f1, hm4_d]) (by simp [projCast, f3, f2, f1, hm4_p])
      (by simp [projCast, f3, f2, f1, hm4_hi rHE_BaseT1 (by decide), hBT1])
      (by simp [projCast, f3, f2, f1, hm4_hi rHE_BaseP0 (by decide), hBP0])
      (by simp [projCast, f3, f2, f1, hm4_hi rHE_BaseOut (by decide), hBO])
      hd_OT1.symm hd_P0O hm4_P0U' hm4_P0 hT1B hP0B hOB hOM hP0_UHUhV hP0V3 hV_bound
  obtain ⟨s', hm5, bds', _, hs'_outR, hs'_mem, hs'_inp, hs'_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_36 bdf3 bdm5_ hm5_ex
  have hs'_ag : ∀ addr : ℕ,
      (addr < baseOut ∨ baseOut + d * d ≤ addr) →
      (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
      (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
      memRead s'.mem addr = memRead s.mem addr := fun addr hO hT1 hT2 => by
    rw [hs'_mem, hm5_ag addr hO, projCast_mem]
    change memRead m4.mem addr = memRead s.mem addr
    rw [hm4_mem, hm4_ag addr hT1, projCast_mem]
    exact hm3_ag_all addr hO hT1 hT2
  have hs'_P0 : MatAt s'.mem baseP0 d P0_int := fun i j => by
    rw [hs'_ag _ (addr_outside_of_disj hd_P0O i.isLt j.isLt)
      (addr_outside_of_disj hd_P0T1 i.isLt j.isLt) (addr_outside_of_disj hd_P0T2 i.isLt j.isLt)]
    exact hP0 i j
  have hs'_U : MatAt s'.mem baseU d U_int := fun i j => by
    rw [hs'_ag _ (addr_outside_of_disj hd_UO i.isLt j.isLt)
      (addr_outside_of_disj hd_UT1 i.isLt j.isLt) (addr_outside_of_disj hd_UT2 i.isLt j.isLt)]
    exact hU i j
  have hs'_H : MatAt s'.mem baseH d H_int := fun i j => by
    rw [hs'_ag _ (addr_outside_of_disj hd_HO i.isLt j.isLt)
      (addr_outside_of_disj hd_HT1 i.isLt j.isLt) (addr_outside_of_disj hd_HT2 i.isLt j.isLt)]
    exact hH i j
  have ha := ha1.seq (ha2.seq (ha3.seq (ha4.seq ha5)))
  have hb := hb1.seq hb2
  have hc := hc1.seq (hc2.seq hc3)
  have he := he1.seq (he2.seq he3)
  have hf := hf1.seq (hf2.seq hf3)
  refine ⟨s',
    (ha.seq (hm1.seq (hb.seq (hm2.seq (hc.seq (hm3.seq (he.seq (hm4.seq (hf.seq hm5))))))))).mono
      (by dsimp only [totSteps]; omega) le_rfl le_rfl,
    bds', hs'_P0, hs'_U, hs'_H, by rw [hs'_mem]; exact hm5_Out,
    fun r hr => by rw [hs'_outR r hr, hf_hi r hr],
    hs'_ag,
    by rw [hs'_inp, hm5_in, projCast_inp]; change m4.inp = s.inp; rw [hm4_inp, hm4_in, projCast_inp]
       change m3.inp = s.inp; rw [hm3_inp, hm3_in, projCast_inp]; change m2.inp = s.inp; rw [hm2_inp, hm2_in, projCast_inp]
       change m1.inp = s.inp; rw [hm1_inp, hm1_in, projCast_inp]; rfl,
    by rw [hs'_outp, hm5_out, projCast_out]; change m4.out = s.out; rw [hm4_outp, hm4_out, projCast_out]
       change m3.out = s.out; rw [hm3_outp, hm3_out, projCast_out]; change m2.out = s.out; rw [hm2_outp, hm2_out, projCast_out]
       change m1.out = s.out; rw [hm1_outp, hm1_out, projCast_out]; rfl⟩

end KatoAndHeffProg

/-! ## Part 5: Fixed-Point Pseudoinverse (`approxPseudoinv`, `opNormBound_approxPseudoinv`, `progApproxPseudoinv`) -/

section Pseudoinv

/-- Computable fixed-point pseudoinverse approximation for Hermitian PSD `H` with kernel projector `P`
    and `‖H + P‖ ≤ 2^p`:
    - `Q := I - P`,
    - `M := (H + P) / 2^p` (SPD with eigenvalues in `(0, 1]`),
    - `Y := invSqrtIter L K M ≈ 2^{p/2} (H + P)^{-1/2}`,
    - `Minv := Y * Y ≈ 2^p (H + P)^{-1}`,
    - `R := Q * (Minv * Q) ≈ 2^p (1 - P) (H + P)^{-1} (1 - P)`,
    - returns `intMatShift p R ≈ (H + P)^{-1} (1 - P)`. -/
def approxPseudoinv {d : ℕ} (L p K : ℕ) (H_int P_int : IntMat d) : IntMat d :=
  let Q := intMatSub (intMatId d L) P_int
  let M := intMatShift p (intMatAdd H_int P_int)
  let Y := invSqrtIter L K M
  let Minv := intMatMul L Y Y
  let R := intMatMul L Q (intMatMul L Minv Q)
  intMatShift p R

/-! ### 5.1. General-Gap Inverse Square Root & Pseudoinverse Operator-Norm Bounds -/

private lemma invSqrtScalar_iter_bounds_general (k_gap S₂ B_cv : ℕ) (hB : 3 * B_cv ≤ 2 ^ S₂)
    {a : ℝ} (halo : (2 : ℝ)⁻¹ ^ (2 * k_gap) ≤ a) (hahi : a ≤ 1) :
    (∀ k : ℕ, |(invSqrtScalar a)^[k] 1| ≤ (2 : ℝ) ^ k_gap) ∧
    |(invSqrtScalar a)^[4 * k_gap + S₂] 1 - (Real.sqrt a)⁻¹| ≤
      (2 : ℝ) ^ k_gap * (2 : ℝ)⁻¹ ^ B_cv := by
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) halo
  have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha_pos
  have hsq_lo : (2 : ℝ)⁻¹ ^ k_gap ≤ Real.sqrt a := by
    have hsq : ((2 : ℝ)⁻¹ ^ k_gap) ^ 2 ≤ (Real.sqrt a) ^ 2 := by
      rw [Real.sq_sqrt ha_pos.le, ← pow_mul, mul_comm]
      exact halo
    nlinarith [Real.sqrt_nonneg a, pow_nonneg (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num) k_gap]
  have hsq_hi : Real.sqrt a ≤ 1 := Real.sqrt_le_one.mpr hahi
  have hR_inv : (Real.sqrt a)⁻¹ ≤ (2 : ℝ) ^ k_gap := by
    rw [inv_le_comm₀ hsq_pos (by positivity)]
    rwa [← inv_pow]
  have hval : ∀ k : ℕ, (invSqrtScalar a)^[k] 1 = nsScalarIter k (Real.sqrt a) / Real.sqrt a := fun k => by
    have hrel := sqrt_mul_invSqrtScalar_iter ha_pos.le k
    rw [← hrel, mul_div_cancel_left₀ _ (ne_of_gt hsq_pos)]
  constructor
  · intro k
    have ⟨hns_lo, hns_hi⟩ := nsScalarIter_nonneg_bounds k hsq_pos.le hsq_hi
    have hns_nn : 0 ≤ nsScalarIter k (Real.sqrt a) := le_trans hsq_pos.le hns_lo
    rw [hval k, abs_of_nonneg (div_nonneg hns_nn hsq_pos.le), div_eq_mul_inv]
    calc nsScalarIter k (Real.sqrt a) * (Real.sqrt a)⁻¹
        ≤ 1 * (Real.sqrt a)⁻¹ := mul_le_mul_of_nonneg_right hns_hi (inv_nonneg.mpr hsq_pos.le)
      _ = (Real.sqrt a)⁻¹ := one_mul _
      _ ≤ (2 : ℝ) ^ k_gap := hR_inv
  · have hconv := nsScalarIter_converge k_gap S₂ B_cv hB
      (by rwa [abs_of_pos hsq_pos]) (by rwa [abs_of_pos hsq_pos])
    simp only [hsq_pos, ↓reduceIte] at hconv
    rw [hval (4 * k_gap + S₂), inv_eq_one_div, ← sub_div, abs_div, abs_of_pos hsq_pos, div_eq_mul_inv]
    calc |nsScalarIter (4 * k_gap + S₂) (Real.sqrt a) - 1| * (Real.sqrt a)⁻¹
        ≤ (2 : ℝ)⁻¹ ^ B_cv * (2 : ℝ) ^ k_gap :=
          mul_le_mul hconv hR_inv (inv_nonneg.mpr hsq_pos.le) (by positivity)
      _ = (2 : ℝ) ^ k_gap * (2 : ℝ)⁻¹ ^ B_cv := mul_comm _ _

private lemma invSqrt_inner_perturb_general {d : ℕ} {A A' Y Yex : Matrix (Fin d) (Fin d) ℂ}
    {R eA eY : ℝ} (hR : 1 ≤ R)
    (hA : opNormBound A 1) (hA' : opNormBound A' 2) (hdA : opNormBound (A' - A) eA)
    (hY : opNormBound Y (2 * R)) (hYex : opNormBound Yex R) (hdY : opNormBound (Y - Yex) eY) :
    opNormBound
      (Y * ((3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A' * (Y * Y)) -
        Yex * ((3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A * (Yex * Yex)))
      (14 * R ^ 2 * eY + 4 * R ^ 3 * eA) := by
  have halg : Y * ((3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A' * (Y * Y)) -
      Yex * ((3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A * (Yex * Yex)) =
      (3 : ℂ) • (Y - Yex) -
        ((Y - Yex) * (A' * (Y * Y)) + Yex * ((A' - A) * (Y * Y)) +
          Yex * (A * ((Y - Yex) * Y)) + Yex * (A * (Yex * (Y - Yex)))) := by
    have h1 : Y * ((3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) = (3 : ℂ) • Y := by
      rw [Matrix.mul_smul, Matrix.mul_one]
    have h2 : Yex * ((3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) = (3 : ℂ) • Yex := by
      rw [Matrix.mul_smul, Matrix.mul_one]
    rw [Matrix.mul_sub, Matrix.mul_sub, h1, h2, sub_sub_sub_comm, ← smul_sub]
    congr 1; noncomm_ring
  rw [halg]
  have h1 : opNormBound ((3 : ℂ) • (Y - Yex)) (3 * eY) := by
    have h := opNormBound_smul_real_abs 3 hdY
    rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at h
  have hY2 : opNormBound (Y * Y) (4 * R ^ 2) := by
    have h := opNormBound_mul hY hY
    exact opNormBound_mono h (by nlinarith)
  have ht1 := opNormBound_mul hdY (opNormBound_mul hA' hY2)
  have ht2 := opNormBound_mul hYex (opNormBound_mul hdA hY2)
  have ht3 := opNormBound_mul hYex (opNormBound_mul hA (opNormBound_mul hdY hY))
  have ht4 := opNormBound_mul hYex (opNormBound_mul hA (opNormBound_mul hYex hdY))
  have hsum := opNormBound_add (opNormBound_add (opNormBound_add ht1 ht2) ht3) ht4
  refine opNormBound_mono (opNormBound_sub h1 hsum) ?_
  have heY0 : 0 ≤ eY := hdY.1
  have heA0 : 0 ≤ eA := hdA.1
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  nlinarith

/-- Reusable step-tracking induction for general-gap fixed-point inverse square root iteration:
    for ANY `k : ℕ` with `(10 * R^2)^k * (2 R^3 eA + 5 R d / 2^L) ≤ R`,
    `invSqrtIter L k A_int` tracks the exact iterate `hermFun hA (fun x => (invSqrtScalar x)^[k] 1)`
    within `(10 * R^2)^k * (2 R^3 eA + 5 R d / 2^L)`! -/
theorem opNormBound_invSqrtIter_step_general {d : ℕ} (L k_gap k : ℕ)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (hAeig : ∀ i : Fin d, (2 : ℝ)⁻¹ ^ (2 * k_gap) ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1)
    {A_int : IntMat d} {eA : ℝ}
    (hA_approx : opNormBound (toComplexMat L A_int - A) eA) (heA_le : eA ≤ 1)
    (hsmall :
      let R : ℝ := (2 : ℝ) ^ k_gap
      (10 * R ^ 2) ^ k * (2 * R ^ 3 * eA + 5 * R * ((d : ℝ) / (2 : ℝ) ^ L)) ≤ R) :
    let R : ℝ := (2 : ℝ) ^ k_gap
    opNormBound
      (toComplexMat L (invSqrtIter L k A_int) - hermFun hA (fun x => (invSqrtScalar x)^[k] 1))
      ((10 * R ^ 2) ^ k * (2 * R ^ 3 * eA + 5 * R * ((d : ℝ) / (2 : ℝ) ^ L))) := by
  intro R
  dsimp only at hsmall
  set δ : ℝ := (d : ℝ) / (2 : ℝ) ^ L
  set C : ℝ := 2 * R ^ 3 * eA + 5 * R * δ
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR0 : 0 ≤ R := by linarith
  have hδ0 : 0 ≤ δ := by positivity
  have heA0 : 0 ≤ eA := hA_approx.1
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  have hA1 : opNormBound A 1 := by
    rw [← hermFun_id hA]
    refine hermFun_opNormBound hA zero_le_one fun i => ?_
    have ⟨hlo, hhi⟩ := hAeig i
    have h0 : 0 ≤ hA.eigenvalues i := le_trans (by positivity) hlo
    dsimp only [id]; rw [abs_le]; exact ⟨by linarith, hhi⟩
  have hA'2 : opNormBound (toComplexMat L A_int) 2 := by
    rw [(sub_add_cancel (toComplexMat L A_int) A).symm]
    exact opNormBound_mono (opNormBound_add hA_approx hA1) (by linarith)
  have h3I : toComplexMat L (intMatScalar d (3 * (2 : ℤ) ^ L)) =
      (3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [toComplexMat_scalar]
    have hpow : (2 : ℝ) ^ L ≠ 0 := pow_ne_zero L (by norm_num)
    have h3 : ((3 * (2 : ℤ) ^ L : ℤ) : ℝ) / (2 : ℝ) ^ L = 3 := by push_cast; field_simp [hpow]
    rw [h3]; norm_num
  have h10R2_ge1 : 1 ≤ 10 * R ^ 2 := by nlinarith
  have hiter : ∀ m : ℕ, (10 * R ^ 2) ^ m * C ≤ R →
      opNormBound
        (toComplexMat L (invSqrtIter L m A_int) - hermFun hA (fun x => (invSqrtScalar x)^[m] 1))
        ((10 * R ^ 2) ^ m * C) := by
    intro m
    induction m with
    | zero =>
        intro _
        simp only [invSqrtIter, Function.iterate_zero, id_eq, pow_zero, one_mul, toComplexMat_id,
          hermFun_one hA, sub_self]
        exact opNormBound_mono opNormBound_zero hC0
    | succ m ih =>
        intro hm_small
        have hm_prev : (10 * R ^ 2) ^ m * C ≤ R := by
          have : (10 * R ^ 2) ^ m * C ≤ (10 * R ^ 2) ^ (m + 1) * C := by
            rw [pow_succ (10 * R ^ 2) m]
            have hpm : 0 ≤ (10 * R ^ 2) ^ m := pow_nonneg (by positivity) m
            have h1 : (10 * R ^ 2) ^ m * 1 ≤ (10 * R ^ 2) ^ m * (10 * R ^ 2) :=
              mul_le_mul_of_nonneg_left h10R2_ge1 hpm
            simpa [mul_one] using mul_le_mul_of_nonneg_right h1 hC0
          exact this.trans hm_small
        have hprev := ih hm_prev
        set Y_int := invSqrtIter L m A_int
        set Y := toComplexMat L Y_int
        set Yex := hermFun hA (fun x => (invSqrtScalar x)^[m] 1)
        have hYex_norm : opNormBound Yex R :=
          hermFun_opNormBound hA hR0 fun i =>
            (invSqrtScalar_iter_bounds_general k_gap 0 0 (by decide) (hAeig i).1 (hAeig i).2).1 m
        have hY_norm : opNormBound Y (2 * R) := by
          rw [(sub_add_cancel Y Yex).symm]
          exact opNormBound_mono (opNormBound_add hprev hYex_norm) (by linarith)
        set Y2 := intMatMul L Y_int Y_int
        set AY2 := intMatMul L A_int Y2
        set W := intMatSub (intMatScalar d (3 * (2 : ℤ) ^ L)) AY2
        set Z := intMatMul L Y_int W
        have hY2 : opNormBound (toComplexMat L Y2 - Y * Y) δ := opNormBound_intMatMul L Y_int Y_int
        have hAY2_1 : opNormBound (toComplexMat L AY2 - toComplexMat L A_int * toComplexMat L Y2) δ :=
          opNormBound_intMatMul L A_int Y2
        have hAY2_2 : opNormBound (toComplexMat L A_int * toComplexMat L Y2 - toComplexMat L A_int * (Y * Y))
            (2 * δ) := by
          rw [← Matrix.mul_sub]; exact opNormBound_mul hA'2 hY2
        have hAY2 : opNormBound (toComplexMat L AY2 - toComplexMat L A_int * (Y * Y)) (3 * δ) := by
          rw [(sub_add_sub_cancel _ _ _).symm]
          exact opNormBound_mono (opNormBound_add hAY2_1 hAY2_2) (by linarith)
        have hW : opNormBound (toComplexMat L W - ((3 : ℂ) • 1 - toComplexMat L A_int * (Y * Y))) (3 * δ) := by
          have heq : toComplexMat L W - ((3 : ℂ) • 1 - toComplexMat L A_int * (Y * Y)) =
              -(toComplexMat L AY2 - toComplexMat L A_int * (Y * Y)) := by
            dsimp only [W]; rw [toComplexMat_sub, h3I, sub_sub_sub_cancel_left, neg_sub]
          rw [heq]; exact opNormBound_neg hAY2
        have hZ1 : opNormBound (toComplexMat L Z - Y * toComplexMat L W) δ := opNormBound_intMatMul L Y_int W
        have hZ2 : opNormBound (Y * toComplexMat L W - Y * ((3 : ℂ) • 1 - toComplexMat L A_int * (Y * Y)))
            ((2 * R) * (3 * δ)) := by
          rw [← Matrix.mul_sub]; exact opNormBound_mul hY_norm hW
        have hZ_round : opNormBound (toComplexMat L Z - Y * ((3 : ℂ) • 1 - toComplexMat L A_int * (Y * Y)))
            (7 * R * δ) := by
          rw [(sub_add_sub_cancel _ _ _).symm]
          exact opNormBound_mono (opNormBound_add hZ1 hZ2) (by nlinarith)
        have hZ_pert := invSqrt_inner_perturb_general hR1 hA1 hA'2 hA_approx hY_norm hYex_norm hprev
        set Target := Yex * ((3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A * (Yex * Yex))
        have hZ_tot : opNormBound (toComplexMat L Z - Target)
            (7 * R * δ + (14 * R ^ 2 * ((10 * R ^ 2) ^ m * C) + 4 * R ^ 3 * eA)) := by
          rw [(sub_add_sub_cancel (toComplexMat L Z) (Y * ((3 : ℂ) • 1 - toComplexMat L A_int * (Y * Y))) Target).symm]
          exact opNormBound_add hZ_round hZ_pert
        have hTarget_eq : Target = hermFun hA (fun x => (invSqrtScalar x)^[m] 1 * (3 - x * ((invSqrtScalar x)^[m] 1) ^ 2)) := by
          dsimp only [Target, Yex]
          have h3 : (3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = hermFun hA (fun _ => 3) := by
            rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, ← hermFun_one hA, hermFun_smul_real]
            exact hermFun_congr hA fun _ => by ring
          conv_lhs => arg 2; arg 2; arg 1; rw [← hermFun_id hA]
          rw [h3, hermFun_mul, hermFun_mul, hermFun_sub, hermFun_mul]
          exact hermFun_congr hA fun i => by dsimp only [id]; ring
        have hTarget_herm : Target.IsHermitian := by rw [hTarget_eq]; exact hermFun_isHermitian hA _
        have hZh_tot : opNormBound ((toComplexMat L Z)ᴴ - Target)
            (7 * R * δ + (14 * R ^ 2 * ((10 * R ^ 2) ^ m * C) + 4 * R ^ 3 * eA)) := by
          have heq : (toComplexMat L Z)ᴴ - Target = (toComplexMat L Z - Target)ᴴ := by
            rw [conjTranspose_sub, hTarget_herm.eq]
          rw [heq]; exact SpectralApprox.opNormBound_conjTranspose hZ_tot
        have hNext_eq : hermFun hA (fun x => (invSqrtScalar x)^[m + 1] 1) =
            Complex.ofReal (2⁻¹ : ℝ) • Target := by
          rw [hTarget_eq, hermFun_smul_real]
          exact hermFun_congr hA fun i => by
            simp only [Function.iterate_succ_apply', invSqrtScalar]; ring
        have hSym : opNormBound
            (Complex.ofReal (4 : ℝ)⁻¹ • (toComplexMat L Z + (toComplexMat L Z)ᴴ) -
              hermFun hA (fun x => (invSqrtScalar x)^[m + 1] 1))
            ((4 : ℝ)⁻¹ * ((7 * R * δ + (14 * R ^ 2 * ((10 * R ^ 2) ^ m * C) + 4 * R ^ 3 * eA)) +
              (7 * R * δ + (14 * R ^ 2 * ((10 * R ^ 2) ^ m * C) + 4 * R ^ 3 * eA)))) := by
          have heq : Complex.ofReal (4 : ℝ)⁻¹ • (toComplexMat L Z + (toComplexMat L Z)ᴴ) -
              hermFun hA (fun x => (invSqrtScalar x)^[m + 1] 1) =
              Complex.ofReal (4 : ℝ)⁻¹ • ((toComplexMat L Z - Target) + ((toComplexMat L Z)ᴴ - Target)) := by
            rw [hNext_eq]
            have hhalf : Complex.ofReal (2⁻¹ : ℝ) = Complex.ofReal (4 : ℝ)⁻¹ + Complex.ofReal (4 : ℝ)⁻¹ := by
              rw [← Complex.ofReal_add]; congr 1; norm_num
            rw [hhalf, add_smul, smul_add, smul_add, smul_sub, smul_sub]; abel
          rw [heq]
          have h := opNormBound_smul_real_abs (4 : ℝ)⁻¹ (opNormBound_add hZ_tot hZh_tot)
          rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)] at h
        have hDiv := opNormBound_intMatSymDiv4 L Z
        have hstep_eq : invSqrtIter L (m + 1) A_int = intMatSymDiv4 Z := by
          unfold invSqrtIter; rw [Function.iterate_succ_apply']; rfl
        rw [hstep_eq]
        rw [(sub_add_sub_cancel (toComplexMat L (intMatSymDiv4 Z))
          (Complex.ofReal (4 : ℝ)⁻¹ • (toComplexMat L Z + (toComplexMat L Z)ᴴ)) _).symm]
        refine opNormBound_mono (opNormBound_add hDiv hSym) ?_
        have hpow_ge1 : 1 ≤ (10 * R ^ 2) ^ m := one_le_pow₀ h10R2_ge1
        have h1δ : (d : ℝ) / (2 : ℝ) ^ L = δ := rfl
        rw [pow_succ (10 * R ^ 2) m, h1δ]
        have hR2 : 1 ≤ R ^ 2 := by nlinarith
        have hC_le : C ≤ (10 * R ^ 2) ^ m * C := by nlinarith
        have hR2C_le : C ≤ R ^ 2 * ((10 * R ^ 2) ^ m * C) := by
          nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (10 * R ^ 2) ^ m) hC0]
        have hstep_le : δ + 4⁻¹ * (7 * R * δ + (14 * R ^ 2 * ((10 * R ^ 2) ^ m * C) + 4 * R ^ 3 * eA) +
            (7 * R * δ + (14 * R ^ 2 * ((10 * R ^ 2) ^ m * C) + 4 * R ^ 3 * eA))) ≤
            7 * R ^ 2 * ((10 * R ^ 2) ^ m * C) + C := by
          dsimp only [C]; nlinarith
        nlinarith
  exact hiter k hsmall

/-- **General-Gap Multi-Step Fixed-Point Inverse Square Root Error Theorem**:
    Extends `opNormBound_invSqrtIter` from `[1/2, 1]` to ANY spectral lower bound
    `2^{-2 k_gap} ≤ λ_i(A) ≤ 1`, with `R = 2^{k_gap}` and `K = 4 * k_gap + S₂`! -/
theorem opNormBound_invSqrtIter_general {d : ℕ} (L k_gap S₂ B_cv : ℕ)
    (hB : 3 * B_cv ≤ 2 ^ S₂) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian)
    (hAeig : ∀ i : Fin d, (2 : ℝ)⁻¹ ^ (2 * k_gap) ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1)
    {A_int : IntMat d} {eA : ℝ}
    (hA_approx : opNormBound (toComplexMat L A_int - A) eA) (heA_le : eA ≤ 1)
    (hsmall :
      let R : ℝ := (2 : ℝ) ^ k_gap
      let K : ℕ := 4 * k_gap + S₂
      (10 * R ^ 2) ^ K * (2 * R ^ 3 * eA + 5 * R * ((d : ℝ) / (2 : ℝ) ^ L)) ≤ R) :
    let R : ℝ := (2 : ℝ) ^ k_gap
    let K : ℕ := 4 * k_gap + S₂
    opNormBound
      (toComplexMat L (invSqrtIter L K A_int) - hermFun hA (fun x => (Real.sqrt x)⁻¹))
      ((10 * R ^ 2) ^ K * (2 * R ^ 3 * eA + 5 * R * ((d : ℝ) / (2 : ℝ) ^ L)) +
        R * (2 : ℝ)⁻¹ ^ B_cv) := by
  intro R K
  have h1 := opNormBound_invSqrtIter_step_general L k_gap K hA hAeig hA_approx heA_le hsmall
  have h2 : opNormBound
      (hermFun hA (fun x => (invSqrtScalar x)^[K] 1) - hermFun hA (fun x => (Real.sqrt x)⁻¹))
      (R * (2 : ℝ)⁻¹ ^ B_cv) := by
    rw [hermFun_sub]
    refine hermFun_opNormBound hA (by positivity) fun i =>
      (invSqrtScalar_iter_bounds_general k_gap S₂ B_cv hB (hAeig i).1 (hAeig i).2).2
  rw [(sub_add_sub_cancel (toComplexMat L (invSqrtIter L K A_int))
    (hermFun hA (fun x => (invSqrtScalar x)^[K] 1)) _).symm]
  exact opNormBound_add h1 h2

/-- Uniform integer entry bound along general-gap inverse square root iterates:
    every intermediate iterate `invSqrtIter L j A_int` (`j ≤ K`) has all entries bounded in
    absolute value by `2 * 2^k_gap * 2^L`! -/
lemma invSqrtIter_entry_bound_general {d : ℕ} (L k_gap K : ℕ)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (hAeig : ∀ i : Fin d, (2 : ℝ)⁻¹ ^ (2 * k_gap) ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1)
    {A_int : IntMat d} {eA : ℝ}
    (hA_approx : opNormBound (toComplexMat L A_int - A) eA) (heA_le : eA ≤ 1)
    (hsmall :
      let R : ℝ := (2 : ℝ) ^ k_gap
      (10 * R ^ 2) ^ K * (2 * R ^ 3 * eA + 5 * R * ((d : ℝ) / (2 : ℝ) ^ L)) ≤ R) :
    ∀ j ≤ K, ∀ i k : Fin d, (invSqrtIter L j A_int i k).natAbs ≤ 2 * 2 ^ k_gap * 2 ^ L := by
  intro j hj i k
  dsimp only at hsmall
  set R : ℝ := (2 : ℝ) ^ k_gap
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have h10R2_ge1 : 1 ≤ 10 * R ^ 2 := by nlinarith
  have hC0 : 0 ≤ 2 * R ^ 3 * eA + 5 * R * ((d : ℝ) / (2 : ℝ) ^ L) := by
    have := hA_approx.1; positivity
  have hj_small : (10 * R ^ 2) ^ j * (2 * R ^ 3 * eA + 5 * R * ((d : ℝ) / (2 : ℝ) ^ L)) ≤ R := by
    have hpow : (10 * R ^ 2) ^ j ≤ (10 * R ^ 2) ^ K := pow_le_pow_right₀ h10R2_ge1 hj
    exact (mul_le_mul_of_nonneg_right hpow hC0).trans hsmall
  have hdiff := opNormBound_invSqrtIter_step_general L k_gap j hA hAeig hA_approx heA_le hj_small
  have hex : opNormBound (hermFun hA (fun x => (invSqrtScalar x)^[j] 1)) R :=
    hermFun_opNormBound hA (by linarith) fun idx =>
      (invSqrtScalar_iter_bounds_general k_gap 0 0 (by decide) (hAeig idx).1 (hAeig idx).2).1 j
  have hnorm : opNormBound (toComplexMat L (invSqrtIter L j A_int)) (2 * R) := by
    rw [(sub_add_cancel (toComplexMat L (invSqrtIter L j A_int)) _).symm]
    exact opNormBound_mono (opNormBound_add hdiff hex) (by linarith)
  have hna := intMat_entry_natAbs_le_of_opNormBound L hnorm i k
  have hle : ((invSqrtIter L j A_int i k).natAbs : ℝ) ≤ ((2 * 2 ^ k_gap * 2 ^ L : ℕ) : ℝ) := by
    push_cast; dsimp only [R] at hna; linarith
  exact_mod_cast hle

/-- **Master Fixed-Point Pseudoinverse Operator-Norm Theorem (`opNormBound_approxPseudoinv`)**:
    Given Hermitian `H` with orthogonal projector `P` (`Pᴴ = P`, `P² = P`) such that:
    - `H * P = 0`,
    - `H` has spectral gap `Δ > 0` on `1 - P`: `Δ ‖(1 - P) v‖² ≤ Re ⟨(1 - P) v, H (1 - P) v⟩`,
    - `opNormBound (H + P) (2^p)` and `(2 : ℝ)⁻¹ ^ (2 * k_gap) ≤ min Δ 1 / 2^p`,
    - `H_int ≈ H` within `ε_H`, `P_int ≈ P` within `ε_P ≤ 1/2`,
    - `K = 4 * k_gap + S₂` with `3 * B_cv ≤ 2^{S₂}`,
    then `approxPseudoinv L p K H_int P_int` approximates the reduced resolvent
    `(H + P)⁻¹ * (1 - P)` (which satisfies `H * ((H + P)⁻¹ * (1 - P)) = 1 - P`) in operator norm! -/
theorem opNormBound_approxPseudoinv {d : ℕ} (L p k_gap S₂ B_cv : ℕ)
    (hB_cv : 3 * B_cv ≤ 2 ^ S₂)
    {H P : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (hP : P.IsHermitian) (hP2 : P * P = P)
    (hHP_zero : H * P = 0)
    {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ v : Fin d → ℂ,
      Δ * vNormSq ((1 - P) *ᵥ v) ≤ (star ((1 - P) *ᵥ v) ⬝ᵥ (H *ᵥ ((1 - P) *ᵥ v))).re)
    (hscale : opNormBound (H + P) ((2 : ℝ) ^ p))
    (hk_gap : (2 : ℝ)⁻¹ ^ (2 * k_gap) ≤ min Δ 1 / (2 : ℝ) ^ p)
    {H_int P_int : IntMat d} {εH εP : ℝ}
    (hH_approx : opNormBound (toComplexMat L H_int - H) εH)
    (hP_approx : opNormBound (toComplexMat L P_int - P) εP)
    (hεP_le : εP ≤ 1 / 2)
    (heA_le : (2 : ℝ)⁻¹ ^ p * (εH + εP) + (d : ℝ) / (2 : ℝ) ^ L ≤ 1)
    (hsmall :
      let R : ℝ := (2 : ℝ) ^ k_gap
      let K : ℕ := 4 * k_gap + S₂
      let eA : ℝ := (2 : ℝ)⁻¹ ^ p * (εH + εP) + (d : ℝ) / (2 : ℝ) ^ L
      (10 * R ^ 2) ^ K * (2 * R ^ 3 * eA + 5 * R * ((d : ℝ) / (2 : ℝ) ^ L)) +
        R * (2 : ℝ)⁻¹ ^ B_cv ≤ R) :
    let R : ℝ := (2 : ℝ) ^ k_gap
    let K : ℕ := 4 * k_gap + S₂
    let δ : ℝ := (d : ℝ) / (2 : ℝ) ^ L
    let eA : ℝ := (2 : ℝ)⁻¹ ^ p * (εH + εP) + δ
    let eY : ℝ := (10 * R ^ 2) ^ K * (2 * R ^ 3 * eA + 5 * R * δ) + R * (2 : ℝ)⁻¹ ^ B_cv
    opNormBound
      (toComplexMat L (approxPseudoinv L p K H_int P_int) - (H + P)⁻¹ * (1 - P))
      ((2 : ℝ)⁻¹ ^ p * ((27 / 4) * R * eY + (5 / 2) * R ^ 2 * εP + (19 / 4) * δ) + δ) := by
  intro R K δ eA eY
  dsimp only at hsmall
  have _ := hΔ
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := pow_pos (by norm_num) p
  have hR1 : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hR0 : 0 ≤ R := by linarith
  have hδ0 : 0 ≤ δ := by positivity
  have hεP0 : 0 ≤ εP := hP_approx.1
  have heA0 : 0 ≤ eA := by
    have := hH_approx.1; dsimp only [eA]; positivity
  have heY0 : 0 ≤ eY := by dsimp only [eY]; positivity
  have heY_le_R : eY ≤ R := hsmall
  have hsmall_step : (10 * R ^ 2) ^ K * (2 * R ^ 3 * eA + 5 * R * δ) ≤ R := by
    have hnn : 0 ≤ R * (2 : ℝ)⁻¹ ^ B_cv := by positivity
    dsimp only [eY] at heY_le_R; linarith
  -- 1. Spectral properties of `A = 2^{-p} (H + P)`
  set Q : Matrix (Fin d) (Fin d) ℂ := 1 - P
  have hPH_zero : P * H = 0 := by
    have h := congrArg Matrix.conjTranspose hHP_zero
    rwa [conjTranspose_mul, hP.eq, hH.eq, conjTranspose_zero] at h
  have hQh : Q.IsHermitian := by rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hP.eq]
  have hQ2 : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hP2]
  have hQP_zero : Q * P = 0 := by simp [Q, sub_mul, hP2]
  have hPQ_zero : P * Q = 0 := by simp [Q, mul_sub, hP2]
  have hQ1 : opNormBound Q 1 := opNormBound_proj hQh hQ2
  set A : Matrix (Fin d) (Fin d) ℂ := Complex.ofReal ((2 : ℝ) ^ p)⁻¹ • (H + P)
  have hHP_herm : (H + P).IsHermitian := hH.add hP
  have hAh : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hHP_herm.eq]
  have hA1 : opNormBound A 1 := by
    have h := opNormBound_smul_real_abs (((2 : ℝ) ^ p)⁻¹) hscale
    rw [abs_of_pos (inv_pos.mpr h2p_pos), inv_mul_cancel₀ (ne_of_gt h2p_pos)] at h
    exact h
  have hAeig : ∀ i : Fin d, (2 : ℝ)⁻¹ ^ (2 * k_gap) ≤ hAh.eigenvalues i ∧ hAh.eigenvalues i ≤ 1 := by
    intro i
    have hhi : hAh.eigenvalues i ≤ 1 :=
      (le_abs_self _).trans (eigenvalues_abs_le_of_opNormBound hAh hA1 i)
    refine ⟨?_, hhi⟩
    set v : Fin d → ℂ := ⇑(hAh.eigenvectorBasis i)
    have hv1 : vNormSq v = 1 := vNormSq_eigenvectorBasis hAh i
    have heig : (star v ⬝ᵥ (A *ᵥ v)).re = hAh.eigenvalues i := by
      have hAv : A *ᵥ v = ((hAh.eigenvalues i : ℝ) : ℂ) • v := by
        simpa [v, RCLike.real_smul_eq_coe_smul] using hAh.mulVec_eigenvectorBasis i
      rw [hAv, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, ← vNormSq_eq_re_dot, hv1, mul_one]
    -- Orthogonal decomposition `v = P v + Q v`
    have hdecomp : v = P *ᵥ v + Q *ᵥ v := by
      simp [Q, sub_mulVec, one_mulVec]
    have hnorm_add : vNormSq v = vNormSq (P *ᵥ v) + vNormSq (Q *ᵥ v) := by
      have hcross : star (P *ᵥ v) ⬝ᵥ (Q *ᵥ v) = 0 := by
        rw [star_mulVec, ← dotProduct_mulVec, hP.eq, mulVec_mulVec, hPQ_zero, zero_mulVec, dotProduct_zero]
      have hcross2 : star (Q *ᵥ v) ⬝ᵥ (P *ᵥ v) = 0 := by
        rw [star_mulVec, ← dotProduct_mulVec, hQh.eq, mulVec_mulVec, hQP_zero, zero_mulVec, dotProduct_zero]
      conv_lhs => rw [hdecomp]
      rw [vNormSq_eq_re_dot, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
        hcross, hcross2, add_zero, zero_add, Complex.add_re, ← vNormSq_eq_re_dot, ← vNormSq_eq_re_dot]
    have hquad_HP : (star v ⬝ᵥ ((H + P) *ᵥ v)).re =
        (star (Q *ᵥ v) ⬝ᵥ (H *ᵥ (Q *ᵥ v))).re + vNormSq (P *ᵥ v) := by
      have hHQ : H * Q = H := by simp [Q, mul_sub, hHP_zero]
      have hQH : Q * H = H := by simp [Q, sub_mul, hPH_zero]
      have h1 : star v ⬝ᵥ (H *ᵥ v) = star (Q *ᵥ v) ⬝ᵥ (H *ᵥ (Q *ᵥ v)) := by
        rw [star_mulVec, ← dotProduct_mulVec, hQh.eq, mulVec_mulVec, mulVec_mulVec, hQH, hHQ]
      have h2 : (star v ⬝ᵥ (P *ᵥ v)).re = vNormSq (P *ᵥ v) := by
        rw [vNormSq_eq_re_dot, star_mulVec, ← dotProduct_mulVec, hP.eq, mulVec_mulVec, hP2]
      rw [add_mulVec, dotProduct_add, Complex.add_re, h1, h2]
    have hquad_A : (star v ⬝ᵥ (A *ᵥ v)).re = ((2 : ℝ) ^ p)⁻¹ * (star v ⬝ᵥ ((H + P) *ᵥ v)).re := by
      dsimp only [A]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hlo_HP : min Δ 1 ≤ (star v ⬝ᵥ ((H + P) *ᵥ v)).re := by
      rw [hquad_HP]
      have hg := hgap v
      have hm1 : min Δ 1 ≤ Δ := min_le_left Δ 1
      have hm2 : min Δ 1 ≤ 1 := min_le_right Δ 1
      have hnnP := vNormSq_nonneg (P *ᵥ v)
      have hnnQ := vNormSq_nonneg (Q *ᵥ v)
      have h1 : min Δ 1 * vNormSq (Q *ᵥ v) ≤ Δ * vNormSq (Q *ᵥ v) :=
        mul_le_mul_of_nonneg_right hm1 hnnQ
      have h2 : min Δ 1 * vNormSq (P *ᵥ v) ≤ 1 * vNormSq (P *ᵥ v) :=
        mul_le_mul_of_nonneg_right hm2 hnnP
      have hsum : min Δ 1 * (vNormSq (P *ᵥ v) + vNormSq (Q *ᵥ v)) = min Δ 1 := by
        rw [← hnorm_add, hv1, mul_one]
      linarith
    rw [← heig, hquad_A]
    refine hk_gap.trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hlo_HP (inv_nonneg.mpr h2p_pos.le)
  -- 2. Exact inverse identity `(H + P)⁻¹ = 2^{-p} • Ainv` and `Q * (H + P)⁻¹ * Q = (H + P)⁻¹ * Q`
  set Ainv : Matrix (Fin d) (Fin d) ℂ := hermFun hAh (fun x => x⁻¹)
  set AinvSqrt : Matrix (Fin d) (Fin d) ℂ := hermFun hAh (fun x => (Real.sqrt x)⁻¹)
  have hAinvSqrt_sq : AinvSqrt * AinvSqrt = Ainv := by
    dsimp only [AinvSqrt, Ainv]
    rw [hermFun_mul]
    refine hermFun_congr hAh fun i => ?_
    have hpos : 0 < hAh.eigenvalues i := lt_of_lt_of_le (by positivity) (hAeig i).1
    rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  have hAinv_mul_A : Ainv * A = 1 := by
    dsimp only [Ainv]
    conv_lhs => arg 2; rw [← hermFun_id hAh]
    rw [hermFun_mul, ← hermFun_one hAh]
    refine hermFun_congr hAh fun i => ?_
    have hpos : 0 < hAh.eigenvalues i := lt_of_lt_of_le (by positivity) (hAeig i).1
    exact inv_mul_cancel₀ (ne_of_gt hpos)
  have hHP_inv_eq : (H + P)⁻¹ = Complex.ofReal ((2 : ℝ) ^ p)⁻¹ • Ainv := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, ← Matrix.mul_smul]
    exact hAinv_mul_A
  have hHP_inv_mul : (H + P)⁻¹ * (H + P) = 1 := by
    rw [hHP_inv_eq, Matrix.smul_mul, ← Matrix.mul_smul]; exact hAinv_mul_A
  have hHP_mul_inv : (H + P) * (H + P)⁻¹ = 1 := by
    have hA_mul_Ainv : A * Ainv = 1 := by
      dsimp only [Ainv]
      conv_lhs => arg 1; rw [← hermFun_id hAh]
      rw [hermFun_mul, ← hermFun_one hAh]
      refine hermFun_congr hAh fun i => ?_
      have hpos : 0 < hAh.eigenvalues i := lt_of_lt_of_le (by positivity) (hAeig i).1
      exact mul_inv_cancel₀ (ne_of_gt hpos)
    rw [hHP_inv_eq, Matrix.mul_smul, ← Matrix.smul_mul]
    exact hA_mul_Ainv
  have hQ_comm_HP : (H + P) * Q = Q * (H + P) := by
    rw [add_mul, mul_add, show H * Q = H by simp [Q, mul_sub, hHP_zero],
      show Q * H = H by simp [Q, sub_mul, hPH_zero], hPQ_zero, hQP_zero]
  have hQ_comm_inv : Q * (H + P)⁻¹ = (H + P)⁻¹ * Q := by
    calc Q * (H + P)⁻¹
        = ((H + P)⁻¹ * (H + P)) * Q * (H + P)⁻¹ := by rw [hHP_inv_mul, Matrix.one_mul]
      _ = (H + P)⁻¹ * ((H + P) * Q) * (H + P)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (H + P)⁻¹ * (Q * (H + P)) * (H + P)⁻¹ := by rw [hQ_comm_HP]
      _ = (H + P)⁻¹ * Q * ((H + P) * (H + P)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (H + P)⁻¹ * Q := by rw [hHP_mul_inv, Matrix.mul_one]
  have hQAinvQ_eq : Complex.ofReal ((2 : ℝ) ^ p)⁻¹ • (Q * (Ainv * Q)) = (H + P)⁻¹ * Q := by
    rw [← Matrix.mul_smul, ← Matrix.smul_mul, ← hHP_inv_eq,
      ← Matrix.mul_assoc, hQ_comm_inv, Matrix.mul_assoc, hQ2]
  -- 3. Bound `M = intMatShift p (H_int + P_int) ≈ A` within `eA`
  set M_int := intMatShift p (intMatAdd H_int P_int)
  have hM_err : opNormBound (toComplexMat L M_int - A) eA := by
    have hadd_err : opNormBound (toComplexMat L (intMatAdd H_int P_int) - (H + P)) (εH + εP) := by
      have heq : toComplexMat L (intMatAdd H_int P_int) - (H + P) =
          (toComplexMat L H_int - H) + (toComplexMat L P_int - P) := by
        rw [toComplexMat_add]; abel
      rw [heq]; exact opNormBound_add hH_approx hP_approx
    have hshift := opNormBound_intMatShift L p (intMatAdd H_int P_int)
    have hsc : opNormBound
        (Complex.ofReal ((2 : ℝ) ^ p)⁻¹ • toComplexMat L (intMatAdd H_int P_int) - A)
        ((2 : ℝ)⁻¹ ^ p * (εH + εP)) := by
      have heq : Complex.ofReal ((2 : ℝ) ^ p)⁻¹ • toComplexMat L (intMatAdd H_int P_int) - A =
          Complex.ofReal ((2 : ℝ) ^ p)⁻¹ • (toComplexMat L (intMatAdd H_int P_int) - (H + P)) := by
        dsimp only [A]; rw [smul_sub]
      rw [heq]
      have h := opNormBound_smul_real_abs (((2 : ℝ) ^ p)⁻¹) hadd_err
      exact opNormBound_mono h (by rw [abs_of_pos (inv_pos.mpr h2p_pos), ← inv_pow])
    rw [(sub_add_sub_cancel (toComplexMat L M_int)
      (Complex.ofReal ((2 : ℝ) ^ p)⁻¹ • toComplexMat L (intMatAdd H_int P_int)) A).symm]
    exact opNormBound_mono (opNormBound_add hshift hsc) (by dsimp only [eA, δ]; linarith)
  -- 4. Apply `opNormBound_invSqrtIter_general`
  set Y_int := invSqrtIter L K M_int
  have hY_err : opNormBound (toComplexMat L Y_int - AinvSqrt) eY :=
    opNormBound_invSqrtIter_general L k_gap S₂ B_cv hB_cv hAh hAeig hM_err heA_le hsmall_step
  have hAinvSqrt_norm : opNormBound AinvSqrt R := by
    refine hermFun_opNormBound hAh hR0 fun i => ?_
    have hlo := (hAeig i).1
    have hpos : 0 < hAh.eigenvalues i := lt_of_lt_of_le (by positivity) hlo
    have hsq_pos : 0 < Real.sqrt (hAh.eigenvalues i) := Real.sqrt_pos.mpr hpos
    rw [abs_of_pos (inv_pos.mpr hsq_pos), inv_le_comm₀ hsq_pos (by linarith)]
    have hsq : ((2 : ℝ) ^ k_gap)⁻¹ ^ 2 ≤ (Real.sqrt (hAh.eigenvalues i)) ^ 2 := by
      rw [Real.sq_sqrt hpos.le, ← inv_pow, ← pow_mul, mul_comm]
      exact hlo
    nlinarith [Real.sqrt_nonneg (hAh.eigenvalues i), inv_nonneg.mpr hR0]
  have hAinv_norm : opNormBound Ainv (R ^ 2) := by
    rw [← hAinvSqrt_sq]
    exact opNormBound_mono (opNormBound_mul hAinvSqrt_norm hAinvSqrt_norm) (by rw [sq])
  have hY_norm : opNormBound (toComplexMat L Y_int) (2 * R) := by
    rw [(sub_add_cancel (toComplexMat L Y_int) AinvSqrt).symm]
    exact opNormBound_mono (opNormBound_add hY_err hAinvSqrt_norm) (by linarith)
  -- 5. `Minv = Y * Y ≈ Ainv`
  set Minv := intMatMul L Y_int Y_int
  have hMinv_err : opNormBound (toComplexMat L Minv - Ainv) (3 * R * eY + δ) := by
    have h1 := opNormBound_intMatMul L Y_int Y_int
    have h2 : opNormBound (toComplexMat L Y_int * toComplexMat L Y_int - Ainv) (3 * R * eY) := by
      have heq : toComplexMat L Y_int * toComplexMat L Y_int - Ainv =
          toComplexMat L Y_int * (toComplexMat L Y_int - AinvSqrt) +
          (toComplexMat L Y_int - AinvSqrt) * AinvSqrt := by
        rw [← hAinvSqrt_sq]; noncomm_ring
      rw [heq]
      exact opNormBound_mono
        (opNormBound_add (opNormBound_mul hY_norm hY_err) (opNormBound_mul hY_err hAinvSqrt_norm))
        (by linarith)
    rw [(sub_add_sub_cancel (toComplexMat L Minv) (toComplexMat L Y_int * toComplexMat L Y_int) Ainv).symm]
    exact opNormBound_mono (opNormBound_add h1 h2) (by dsimp only [δ]; linarith)
  -- 6. `Q_int = I - P_int ≈ Q`
  set Q_int := intMatSub (intMatId d L) P_int
  have hQ_err : opNormBound (toComplexMat L Q_int - Q) εP := by
    have heq : toComplexMat L Q_int - Q = -(toComplexMat L P_int - P) := by
      dsimp only [Q_int, Q]; rw [toComplexMat_sub, toComplexMat_id, sub_sub_sub_cancel_left, neg_sub]
    rw [heq]; exact opNormBound_neg hP_approx
  have hQ_int_norm : opNormBound (toComplexMat L Q_int) (3 / 2) := by
    rw [(sub_add_cancel (toComplexMat L Q_int) Q).symm]
    exact opNormBound_mono (opNormBound_add hQ_err hQ1) (by linarith)
  -- 7. `MinvQ = intMatMul L Minv Q_int ≈ Ainv * Q`
  set MinvQ := intMatMul L Minv Q_int
  have hMinvQ_err : opNormBound (toComplexMat L MinvQ - Ainv * Q)
      ((3 / 2) * (3 * R * eY + δ) + R ^ 2 * εP + δ) := by
    have h1 := opNormBound_intMatMul L Minv Q_int
    have h2 : opNormBound (toComplexMat L Minv * toComplexMat L Q_int - Ainv * Q)
        ((3 * R * eY + δ) * (3 / 2) + R ^ 2 * εP) := by
      have heq : toComplexMat L Minv * toComplexMat L Q_int - Ainv * Q =
          (toComplexMat L Minv - Ainv) * toComplexMat L Q_int +
          Ainv * (toComplexMat L Q_int - Q) := by noncomm_ring
      rw [heq]
      exact opNormBound_add (opNormBound_mul hMinv_err hQ_int_norm) (opNormBound_mul hAinv_norm hQ_err)
    rw [(sub_add_sub_cancel (toComplexMat L MinvQ) (toComplexMat L Minv * toComplexMat L Q_int) _).symm]
    exact opNormBound_mono (opNormBound_add h1 h2) (by dsimp only [δ]; linarith)
  -- 8. `R_int = intMatMul L Q_int MinvQ ≈ Q * (Ainv * Q)`
  set R_int := intMatMul L Q_int MinvQ
  have hAinvQ_norm : opNormBound (Ainv * Q) (R ^ 2) := by
    simpa [mul_one] using opNormBound_mul hAinv_norm hQ1
  have hR_err : opNormBound (toComplexMat L R_int - Q * (Ainv * Q))
      ((27 / 4) * R * eY + (5 / 2) * R ^ 2 * εP + (19 / 4) * δ) := by
    have h1 := opNormBound_intMatMul L Q_int MinvQ
    have h2 : opNormBound (toComplexMat L Q_int * toComplexMat L MinvQ - Q * (Ainv * Q))
        ((3 / 2) * ((3 / 2) * (3 * R * eY + δ) + R ^ 2 * εP + δ) + εP * R ^ 2) := by
      have heq : toComplexMat L Q_int * toComplexMat L MinvQ - Q * (Ainv * Q) =
          toComplexMat L Q_int * (toComplexMat L MinvQ - Ainv * Q) +
          (toComplexMat L Q_int - Q) * (Ainv * Q) := by noncomm_ring
      rw [heq]
      exact opNormBound_add (opNormBound_mul hQ_int_norm hMinvQ_err) (opNormBound_mul hQ_err hAinvQ_norm)
    rw [(sub_add_sub_cancel (toComplexMat L R_int) (toComplexMat L Q_int * toComplexMat L MinvQ) _).symm]
    exact opNormBound_mono (opNormBound_add h1 h2) (by dsimp only [δ]; linarith)
  -- 9. Final right shift `approxPseudoinv = intMatShift p R_int ≈ 2^{-p} * Q * (Ainv * Q) = (H + P)⁻¹ * Q`
  have hfin_shift := opNormBound_intMatShift L p R_int
  have hfin_sc : opNormBound
      (Complex.ofReal ((2 : ℝ) ^ p)⁻¹ • toComplexMat L R_int - (H + P)⁻¹ * Q)
      ((2 : ℝ)⁻¹ ^ p * ((27 / 4) * R * eY + (5 / 2) * R ^ 2 * εP + (19 / 4) * δ)) := by
    rw [← hQAinvQ_eq, ← smul_sub]
    have h := opNormBound_smul_real_abs (((2 : ℝ) ^ p)⁻¹) hR_err
    exact opNormBound_mono h (by rw [abs_of_pos (inv_pos.mpr h2p_pos), ← inv_pow])
  have hfinal_eq : toComplexMat L (approxPseudoinv L p K H_int P_int) - (H + P)⁻¹ * Q =
      (toComplexMat L (intMatShift p R_int) -
        Complex.ofReal ((2 : ℝ) ^ p)⁻¹ • toComplexMat L R_int) +
      (Complex.ofReal ((2 : ℝ) ^ p)⁻¹ • toComplexMat L R_int - (H + P)⁻¹ * Q) :=
    (sub_add_sub_cancel _ _ _).symm
  rw [hfinal_eq]
  exact opNormBound_mono (opNormBound_add hfin_shift hfin_sc) (by dsimp only [δ]; linarith)

/-! ### 5.2. Verified Pseudoinverse `RAMProg 42` Subroutine (`progApproxPseudoinv`) -/

private lemma le_28_42 : 28 ≤ 42 := by decide
private lemma le_31_42 : 31 ≤ 42 := by decide

/-- Register embedding `Fin 28 ↪ Fin 42`. -/
abbrev emb28_42 : Fin 28 → Fin 42 := embCast le_28_42

/-- Register embedding `Fin 31 ↪ Fin 42`. -/
abbrev emb31_42 : Fin 31 → Fin 42 := embCast le_31_42

lemma emb31_42_emb28 (r : Fin 28) : emb31_42 (emb28 r) = emb28_42 r := rfl

-- Persistent input registers `31..41` (never modified by `progApproxPseudoinv`)
abbrev rPI_D : Fin 42 := 31
abbrev rPI_PowL : Fin 42 := 32
abbrev rPI_PowP : Fin 42 := 33
abbrev rPI_K : Fin 42 := 34
abbrev rPI_BaseH : Fin 42 := 35
abbrev rPI_BaseP : Fin 42 := 36
abbrev rPI_BaseOut : Fin 42 := 37
abbrev rPI_BaseW1 : Fin 42 := 38
abbrev rPI_BaseW2 : Fin 42 := 39
abbrev rPI_BaseT1 : Fin 42 := 40
abbrev rPI_BaseT2 : Fin 42 := 41

/-- Phase 1 of `progApproxPseudoinv`: computes `M = intMatShift p (intMatAdd H_int P_int)` into `baseW1`. -/
def progPI_prepM : RAMProg 42 :=
  seqList [
    seqList [.copy rPI_D (emb28_42 rD), .copy rPI_BaseH (emb28_42 rBaseA),
      .copy rPI_BaseP (emb28_42 rBaseB), .copy rPI_BaseT1 (emb28_42 rBaseOut)],
    mapRegs emb28_42 progMatAdd,
    seqList [.copy rPI_PowP (emb28_42 rPow), .copy rPI_BaseT1 (emb28_42 rBaseA),
      .copy rPI_BaseW1 (emb28_42 rBaseOut)],
    mapRegs emb28_42 progMatShift
  ]

/-- Phase 2 of `progApproxPseudoinv`: computes `Y = invSqrtIter L K M` into `baseW2`
    using `baseOut, baseT1, baseT2` as scratch. -/
def progPI_invSqrt : RAMProg 42 :=
  seqList [
    seqList [.copy rPI_D (emb28_42 rD), .copy rPI_PowL (emb28_42 rPow),
      .copy rPI_K (emb31_42 rIterBound), .copy rPI_BaseW1 (emb28_42 rBaseA),
      .copy rPI_BaseOut (emb28_42 rBaseB), .copy rPI_BaseW2 (emb28_42 rBaseOut),
      .copy rPI_BaseT1 (emb28_42 rBaseT1), .copy rPI_BaseT2 (emb28_42 rBaseT2)],
    mapRegs emb31_42 progInvSqrtIter
  ]

/-- Phase 3 of `progApproxPseudoinv`: computes `Minv = Y * Y`, `Q = I - P`,
    `R = Q * (Minv * Q)`, and `Out := intMatShift p R`. -/
def progPI_finish : RAMProg 42 :=
  seqList [
    seqList [.copy rPI_D (emb28_42 rD), .copy rPI_PowL (emb28_42 rPow),
      .copy rPI_BaseW2 (emb28_42 rBaseA), .copy rPI_BaseW2 (emb28_42 rBaseB),
      .copy rPI_BaseW1 (emb28_42 rBaseOut)],
    mapRegs emb28_42 progMatMul,
    seqList [.setConst (emb28_42 rZ0) 2, .mul (emb28_42 rZ0) rPI_PowL (emb28_42 rScale),
      .copy rPI_BaseT1 (emb28_42 rBaseOut)],
    mapRegs emb28_42 progMatScalar,
    seqList [.copy rPI_BaseT1 (emb28_42 rBaseA), .copy rPI_BaseP (emb28_42 rBaseB),
      .copy rPI_BaseW2 (emb28_42 rBaseOut)],
    mapRegs emb28_42 progMatSub,
    seqList [.copy rPI_BaseW1 (emb28_42 rBaseA), .copy rPI_BaseW2 (emb28_42 rBaseB),
      .copy rPI_BaseT1 (emb28_42 rBaseOut)],
    mapRegs emb28_42 progMatMul,
    seqList [.copy rPI_BaseW2 (emb28_42 rBaseA), .copy rPI_BaseT1 (emb28_42 rBaseB),
      .copy rPI_BaseT2 (emb28_42 rBaseOut)],
    mapRegs emb28_42 progMatMul,
    seqList [.copy rPI_PowP (emb28_42 rPow), .copy rPI_BaseT2 (emb28_42 rBaseA),
      .copy rPI_BaseOut (emb28_42 rBaseOut)],
    mapRegs emb28_42 progMatShift
  ]

/-- Single fixed `RAMProg 42` computing `approxPseudoinv L p K H_int P_int` in `O(K * d³)` RAM steps,
    leaving `H_int`, `P_int`, and all input registers `31..41` untouched. -/
def progApproxPseudoinv : RAMProg 42 :=
  seqList [progPI_prepM, progPI_invSqrt, progPI_finish]

private theorem progPI_prepM_execIn
    {d baseH baseP baseW1 baseT1 p V B M : ℕ}
    {H_int P_int : IntMat d} {s : RAMState 42}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rPI_D = d) (hPowP : s.regs rPI_PowP = 2 ^ p)
    (hBH : s.regs rPI_BaseH = baseH) (hBP : s.regs rPI_BaseP = baseP)
    (hBW1 : s.regs rPI_BaseW1 = baseW1) (hBT1 : s.regs rPI_BaseT1 = baseT1)
    (hd_HT1 : baseH + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseH)
    (hd_PT1 : baseP + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseP)
    (hd_W1T1 : baseW1 + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseW1)
    (hHB : baseH + d * d < 2 ^ B) (hPB : baseP + d * d < 2 ^ B)
    (hW1B : baseW1 + d * d < 2 ^ B) (hT1B : baseT1 + d * d < 2 ^ B)
    (hW1M : baseW1 + d * d ≤ M) (hT1M : baseT1 + d * d ≤ M)
    (hH : MatAt s.mem baseH d H_int) (hP : MatAt s.mem baseP d P_int)
    (hHV : ∀ i j : Fin d, (H_int i j).natAbs ≤ V)
    (hPV : ∀ i j : Fin d, (P_int i j).natAbs ≤ V)
    (h4V_lt : 4 * V + 1 < 2 ^ B) :
    let prepSteps := (d * (d * 34 + 7) + 3) + (d * (d * 20 + 7) + 3) + 7
    ∃ s' : RAMState 42,
      progPI_prepM.ExecIn s s' prepSteps B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseW1 d (intMatShift p (intMatAdd H_int P_int)) ∧
      (∀ addr : ℕ,
        (addr < baseW1 ∨ baseW1 + d * d ≤ addr) →
        (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
        memRead s'.mem addr = memRead s.mem addr) ∧
      (∀ r : Fin 42, 31 ≤ r.val → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro prepSteps
  set HP := intMatAdd H_int P_int
  have hHPV : ∀ i j : Fin d, (HP i j).natAbs ≤ 2 * V := fun i j => by
    dsimp only [HP, intMatAdd]
    have h1 := Int.natAbs_add_le (H_int i j) (P_int i j)
    have h2 := hHV i j; have h3 := hPV i j; omega
  let a1 := s.setReg (emb28_42 rD) (s.regs rPI_D)
  let a2 := a1.setReg (emb28_42 rBaseA) (a1.regs rPI_BaseH)
  let a3 := a2.setReg (emb28_42 rBaseB) (a2.regs rPI_BaseP)
  let a4 := a3.setReg (emb28_42 rBaseOut) (a3.regs rPI_BaseT1)
  have ha1 : (RAMProg.copy rPI_D (emb28_42 rD)).ExecIn s a1 1 B M := execIn_copy hs_bd
  have ha2 : (RAMProg.copy rPI_BaseH (emb28_42 rBaseA)).ExecIn a1 a2 1 B M := execIn_copy (ha1.choose_spec.2.invariants).2.1
  have ha3 : (RAMProg.copy rPI_BaseP (emb28_42 rBaseB)).ExecIn a2 a3 1 B M := execIn_copy (ha2.choose_spec.2.invariants).2.1
  have ha4 : (RAMProg.copy rPI_BaseT1 (emb28_42 rBaseOut)).ExecIn a3 a4 1 B M := execIn_copy (ha3.choose_spec.2.invariants).2.1
  have bda4 : a4.Bounded B M := (ha4.choose_spec.2.invariants).2.1
  have ha_hi : ∀ r : Fin 42, 31 ≤ r.val → a4.regs r = s.regs r := fun r hr => by
    simp only [a4, a3, a2, a1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
  obtain ⟨m1_, hm1_ex, bdm1_, hm1_HP, hm1_ag, hm1_low, hm1_in, hm1_out⟩ :=
    progMatAdd_execIn (s := projCast le_28_42 a4) (A := H_int) (B_mat := P_int)
      (projCast_bounded _ bda4) hB hdB
      (by simp [projCast, a4, a3, a2, a1, hD]) (by simp [projCast, a4, a3, a2, a1, hBH])
      (by simp [projCast, a4, a3, a2, a1, hBP]) (by simp [projCast, a4, a3, a2, a1, hBT1])
      hd_HT1 hd_PT1 hH hP hHB hPB hT1B hT1M
      (fun i j => by have := hHV i j; have := hPV i j; omega)
  obtain ⟨m1, hm1, bdm1, hm1_inR, hm1_outR, hm1_mem, hm1_inp, hm1_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_42 bda4 bdm1_ hm1_ex
  have hm1_hi : ∀ r : Fin 42, 31 ≤ r.val → m1.regs r = s.regs r := fun r hr => by
    rw [hm1_outR r (by omega), ha_hi r hr]
  have hm1_d : m1.regs (emb28_42 rD) = d := by
    rw [hm1_inR rD, hm1_low rD (by decide)]; simp [projCast, a4, a3, a2, a1, hD]
  let b1 := m1.setReg (emb28_42 rPow) (m1.regs rPI_PowP)
  let b2 := b1.setReg (emb28_42 rBaseA) (b1.regs rPI_BaseT1)
  let b3 := b2.setReg (emb28_42 rBaseOut) (b2.regs rPI_BaseW1)
  have hb1 : (RAMProg.copy rPI_PowP (emb28_42 rPow)).ExecIn m1 b1 1 B M := execIn_copy bdm1
  have hb2 : (RAMProg.copy rPI_BaseT1 (emb28_42 rBaseA)).ExecIn b1 b2 1 B M := execIn_copy (hb1.choose_spec.2.invariants).2.1
  have hb3 : (RAMProg.copy rPI_BaseW1 (emb28_42 rBaseOut)).ExecIn b2 b3 1 B M := execIn_copy (hb2.choose_spec.2.invariants).2.1
  have bdb3 : b3.Bounded B M := (hb3.choose_spec.2.invariants).2.1
  have hb_hi : ∀ r : Fin 42, 31 ≤ r.val → b3.regs r = s.regs r := fun r hr => by
    simp only [b3, b2, b1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm1_hi r hr
  have hm1_HP' : MatAt b3.mem baseT1 d HP := by change MatAt m1.mem baseT1 d HP; rw [hm1_mem]; exact hm1_HP
  obtain ⟨m2_, hm2_ex, bdm2_, hm2_M, hm2_ag, _, hm2_in, hm2_out⟩ :=
    progMatShift_execIn (s := projCast le_28_42 b3) (A := HP) (p := p)
      (projCast_bounded _ bdb3) hB hdB
      (by simp [projCast, b3, b2, b1, hm1_d])
      (by simp [projCast, b3, b2, b1, hm1_hi rPI_PowP (by decide), hPowP])
      (by simp [projCast, b3, b2, b1, hm1_hi rPI_BaseT1 (by decide), hBT1])
      (by simp [projCast, b3, b2, b1, hm1_hi rPI_BaseW1 (by decide), hBW1])
      hd_W1T1.symm hm1_HP' hT1B hW1B hW1M
      (fun i j => by have := hHPV i j; omega)
  obtain ⟨s', hm2, bds', _, hs'_outR, hs'_mem, hs'_inp, hs'_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_42 bdb3 bdm2_ hm2_ex
  have ha := ha1.seq (ha2.seq (ha3.seq ha4))
  have hb := hb1.seq (hb2.seq hb3)
  refine ⟨s', (ha.seq (hm1.seq (hb.seq hm2))).mono (by dsimp only [prepSteps]; omega) le_rfl le_rfl,
    bds', by rw [hs'_mem]; exact hm2_M,
    fun addr hW1 hT1 => by
      rw [hs'_mem, hm2_ag addr hW1, projCast_mem]
      change memRead m1.mem addr = memRead s.mem addr
      rw [hm1_mem, hm1_ag addr hT1, projCast_mem]; rfl,
    fun r hr => by rw [hs'_outR r (by omega), hb_hi r hr],
    by rw [hs'_inp, hm2_in, projCast_inp]; change m1.inp = s.inp; rw [hm1_inp, hm1_in, projCast_inp]; rfl,
    by rw [hs'_outp, hm2_out, projCast_out]; change m1.out = s.out; rw [hm1_outp, hm1_out, projCast_out]; rfl⟩

private theorem progPI_finish_execIn
    {d baseP baseOut baseW1 baseW2 baseT1 baseT2 L p V B M : ℕ}
    {P_int Y_int : IntMat d} {s : RAMState 42}
    (hd : 1 ≤ d) (hs_bd : s.Bounded B M) (hB : 3 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rPI_D = d) (hPowL : s.regs rPI_PowL = 2 ^ L) (hPowP : s.regs rPI_PowP = 2 ^ p)
    (hBP : s.regs rPI_BaseP = baseP) (hBO : s.regs rPI_BaseOut = baseOut)
    (hBW1 : s.regs rPI_BaseW1 = baseW1) (hBW2 : s.regs rPI_BaseW2 = baseW2)
    (hBT1 : s.regs rPI_BaseT1 = baseT1) (hBT2 : s.regs rPI_BaseT2 = baseT2)
    (hd_PW1 : baseP + d * d ≤ baseW1 ∨ baseW1 + d * d ≤ baseP)
    (hd_PW2 : baseP + d * d ≤ baseW2 ∨ baseW2 + d * d ≤ baseP)
    (hd_PT1 : baseP + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseP)
    (hd_OT2 : baseOut + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseOut)
    (hd_W12 : baseW1 + d * d ≤ baseW2 ∨ baseW2 + d * d ≤ baseW1)
    (hd_W1T1 : baseW1 + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseW1)
    (hd_W2T1 : baseW2 + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseW2)
    (hd_W2T2 : baseW2 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseW2)
    (hd_T12 : baseT1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseT1)
    (hPB : baseP + d * d < 2 ^ B) (hOB : baseOut + d * d < 2 ^ B)
    (hW1B : baseW1 + d * d < 2 ^ B) (hW2B : baseW2 + d * d < 2 ^ B)
    (hT1B : baseT1 + d * d < 2 ^ B) (hT2B : baseT2 + d * d < 2 ^ B)
    (hOM : baseOut + d * d ≤ M) (hW1M : baseW1 + d * d ≤ M) (hW2M : baseW2 + d * d ≤ M)
    (hT1M : baseT1 + d * d ≤ M) (hT2M : baseT2 + d * d ≤ M)
    (hP : MatAt s.mem baseP d P_int) (hY : MatAt s.mem baseW2 d Y_int)
    (hPV : ∀ i j : Fin d, (P_int i j).natAbs ≤ V)
    (hYV : ∀ i j : Fin d, (Y_int i j).natAbs ≤ V)
    (h2L_le_V : 2 ^ L ≤ V) (hV_ge3 : 3 ≤ V)
    (hV_bound :
      let V1 := d * (V * V)
      let V2 := 3 * V + d * (V1 * V1)
      4 * (d * (V2 * V2)) + 1 < 2 ^ B) :
    let finSteps := 3 * (d * (d * (d * 42 + 20) + 7) + 3) + (d * (d * 11 + 7) + 3) +
      (d * (d * 38 + 7) + 3) + (d * (d * 20 + 7) + 3) + 20
    ∃ s' : RAMState 42,
      progPI_finish.ExecIn s s' finSteps B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut d
        (intMatShift p (intMatMul L (intMatSub (intMatId d L) P_int)
          (intMatMul L (intMatMul L Y_int Y_int) (intMatSub (intMatId d L) P_int)))) ∧
      (∀ addr : ℕ,
        (addr < baseOut ∨ baseOut + d * d ≤ addr) →
        (addr < baseW1 ∨ baseW1 + d * d ≤ addr) →
        (addr < baseW2 ∨ baseW2 + d * d ≤ addr) →
        (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
        (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
        memRead s'.mem addr = memRead s.mem addr) ∧
      (∀ r : Fin 42, 31 ≤ r.val → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro finSteps
  dsimp only at hV_bound
  set V1 := d * (V * V)
  set V2 := 3 * V + d * (V1 * V1)
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 8 ≤ 2 ^ B := by calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  have hV1_ge1 : 1 ≤ V := le_trans (by decide : 1 ≤ 3) hV_ge3
  have h2V_le_V1 : 2 * V ≤ V1 :=
    (Nat.mul_le_mul_right V (le_trans (by decide : 2 ≤ 3) hV_ge3)).trans (Nat.le_mul_of_pos_left _ hd)
  have hV_le_V1 : V ≤ V1 := le_trans (by omega) h2V_le_V1
  have hV1_ge1' : 1 ≤ V1 := le_trans hV1_ge1 hV_le_V1
  have hV1_le_V2 : V1 ≤ V2 :=
    (Nat.le_mul_of_pos_right V1 hV1_ge1').trans ((Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_left _ _))
  have hV2_ge1 : 1 ≤ V2 := le_trans hV1_ge1' hV1_le_V2
  have hV2_sq : V2 ≤ d * (V2 * V2) :=
    (Nat.le_mul_of_pos_right V2 hV2_ge1).trans (Nat.le_mul_of_pos_left _ hd)
  have hB_V : 2 * (d * (V * V)) + 1 < 2 ^ B := by
    have h1 := Nat.mul_le_mul_left d (Nat.mul_le_mul (hV_le_V1.trans hV1_le_V2) (hV_le_V1.trans hV1_le_V2))
    have h2 : 2 * (d * (V * V)) + 1 ≤ 4 * (d * (V2 * V2)) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul (by decide : 2 ≤ 4) h1) 1
    exact lt_of_le_of_lt h2 hV_bound
  have hB_V1 : 2 * (d * (V1 * V1)) + 1 < 2 ^ B := by
    have h1 := Nat.mul_le_mul_left d (Nat.mul_le_mul hV1_le_V2 hV1_le_V2)
    have h2 : 2 * (d * (V1 * V1)) + 1 ≤ 4 * (d * (V2 * V2)) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul (by decide : 2 ≤ 4) h1) 1
    exact lt_of_le_of_lt h2 hV_bound
  have hB_V2 : 2 * (d * (V2 * V2)) + 1 < 2 ^ B := by
    have h2 : 2 * (d * (V2 * V2)) + 1 ≤ 4 * (d * (V2 * V2)) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) 1
    exact lt_of_le_of_lt h2 hV_bound
  have h4V_lt : 4 * V + 1 < 2 ^ B := by
    have h1 : V ≤ V2 := hV_le_V1.trans hV1_le_V2
    have h2 : 4 * V + 1 ≤ 4 * (d * (V2 * V2)) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 4 (h1.trans hV2_sq)) 1
    exact lt_of_le_of_lt h2 hV_bound
  set Minv := intMatMul L Y_int Y_int
  set Q := intMatSub (intMatId d L) P_int
  set MinvQ := intMatMul L Minv Q
  set R_mat := intMatMul L Q MinvQ
  have hMinvV : ∀ i j : Fin d, (Minv i j).natAbs ≤ V1 := intMatMul_entry_natAbs_le L V hYV hYV
  have hIdV : ∀ i j : Fin d, (intMatId d L i j).natAbs ≤ V := fun i j => by
    dsimp only [intMatId, intMatScalar]; split_ifs
    · have : ((2 : ℤ) ^ L).natAbs = 2 ^ L := by rw [Int.natAbs_pow]; norm_num
      omega
    · simp
  have hQV : ∀ i j : Fin d, (Q i j).natAbs ≤ 2 * V := fun i j => by
    dsimp only [Q, intMatSub]
    have h1 := Int.natAbs_sub_le (intMatId d L i j) (P_int i j)
    have h2 := hIdV i j; have h3 := hPV i j; omega
  have hQV1 : ∀ i j : Fin d, (Q i j).natAbs ≤ V1 := fun i j => (hQV i j).trans h2V_le_V1
  have hQV2 : ∀ i j : Fin d, (Q i j).natAbs ≤ V2 := fun i j => (hQV1 i j).trans hV1_le_V2
  have hMinvQV : ∀ i j : Fin d, (MinvQ i j).natAbs ≤ V2 := fun i j =>
    (intMatMul_entry_natAbs_le L V1 hMinvV hQV1 i j).trans (Nat.le_add_left _ _)
  have hRV : ∀ i j : Fin d, (R_mat i j).natAbs ≤ d * (V2 * V2) :=
    intMatMul_entry_natAbs_le L V2 hQV2 hMinvQV
  -- Step 1: `W1 := W2 * W2` (`Minv`)
  let a1 := s.setReg (emb28_42 rD) (s.regs rPI_D)
  let a2 := a1.setReg (emb28_42 rPow) (a1.regs rPI_PowL)
  let a3 := a2.setReg (emb28_42 rBaseA) (a2.regs rPI_BaseW2)
  let a4 := a3.setReg (emb28_42 rBaseB) (a3.regs rPI_BaseW2)
  let a5 := a4.setReg (emb28_42 rBaseOut) (a4.regs rPI_BaseW1)
  have ha1 : (RAMProg.copy rPI_D (emb28_42 rD)).ExecIn s a1 1 B M := execIn_copy hs_bd
  have ha2 : (RAMProg.copy rPI_PowL (emb28_42 rPow)).ExecIn a1 a2 1 B M := execIn_copy (ha1.choose_spec.2.invariants).2.1
  have ha3 : (RAMProg.copy rPI_BaseW2 (emb28_42 rBaseA)).ExecIn a2 a3 1 B M := execIn_copy (ha2.choose_spec.2.invariants).2.1
  have ha4 : (RAMProg.copy rPI_BaseW2 (emb28_42 rBaseB)).ExecIn a3 a4 1 B M := execIn_copy (ha3.choose_spec.2.invariants).2.1
  have ha5 : (RAMProg.copy rPI_BaseW1 (emb28_42 rBaseOut)).ExecIn a4 a5 1 B M := execIn_copy (ha4.choose_spec.2.invariants).2.1
  have bda5 : a5.Bounded B M := (ha5.choose_spec.2.invariants).2.1
  have ha_hi : ∀ r : Fin 42, 31 ≤ r.val → a5.regs r = s.regs r := fun r hr => by
    simp only [a5, a4, a3, a2, a1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
  obtain ⟨m1_, hm1_ex, bdm1_, hm1_Minv, hm1_ag, hm1_low, hm1_in, hm1_out⟩ :=
    progMatMul_execIn (s := projCast le_28_42 a5) (A := Y_int) (B_mat := Y_int) (L := L) (V := V)
      (projCast_bounded _ bda5) (by omega) hdB
      (by simp [projCast, a5, a4, a3, a2, a1, hD]) (by simp [projCast, a5, a4, a3, a2, a1, hPowL])
      (by simp [projCast, a5, a4, a3, a2, a1, hBW2]) (by simp [projCast, a5, a4, a3, a2, a1, hBW2])
      (by simp [projCast, a5, a4, a3, a2, a1, hBW1])
      hd_W12.symm hd_W12.symm hY hY hW2B hW2B hW1B hW1M hYV hYV hB_V
  obtain ⟨m1, hm1, bdm1, hm1_inR, hm1_outR, hm1_mem, hm1_inp, hm1_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_42 bda5 bdm1_ hm1_ex
  have hm1_hi : ∀ r : Fin 42, 31 ≤ r.val → m1.regs r = s.regs r := fun r hr => by
    rw [hm1_outR r (by omega), ha_hi r hr]
  have hm1_d : m1.regs (emb28_42 rD) = d := by
    rw [hm1_inR rD, hm1_low rD (by decide)]; simp [projCast, a5, a4, a3, a2, a1, hD]
  have hm1_p : m1.regs (emb28_42 rPow) = 2 ^ L := by
    rw [hm1_inR rPow, hm1_low rPow (by decide)]; simp [projCast, a5, a4, a3, a2, a1, hPowL]
  -- Step 2: `T1 := intMatId d L`
  let b1 := m1.setReg (emb28_42 rZ0) 2
  have hb1 : (RAMProg.setConst (emb28_42 rZ0) 2).ExecIn m1 b1 1 B M := execIn_setConst bdm1 h2_len
  have bdb1 : b1.Bounded B M := bdm1.setReg h2_len
  let b2 := b1.setReg (emb28_42 rScale) (2 * 2 ^ L)
  have hb2 : (RAMProg.mul (emb28_42 rZ0) rPI_PowL (emb28_42 rScale)).ExecIn b1 b2 1 B M := by
    have h1 : b1.regs (emb28_42 rZ0) = 2 := by simp [b1]
    have h2 : b1.regs rPI_PowL = 2 ^ L := by simp [b1, hm1_hi rPI_PowL (by decide), hPowL]
    have h := execIn_mul (a := emb28_42 rZ0) (b := rPI_PowL) (dst := emb28_42 rScale) bdb1
      (by rw [h1, h2]; exact bitsLen_of_lt (by omega))
    rwa [h1, h2] at h
  have bdb2 : b2.Bounded B M := bdb1.setReg (bitsLen_of_lt (by omega))
  let b3 := b2.setReg (emb28_42 rBaseOut) (b2.regs rPI_BaseT1)
  have hb3 : (RAMProg.copy rPI_BaseT1 (emb28_42 rBaseOut)).ExecIn b2 b3 1 B M := execIn_copy bdb2
  have bdb3 : b3.Bounded B M := (hb3.choose_spec.2.invariants).2.1
  have hb_hi : ∀ r : Fin 42, 31 ≤ r.val → b3.regs r = s.regs r := fun r hr => by
    simp only [b3, b2, b1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm1_hi r hr
  have hb3_sc : (projCast le_28_42 b3).regs rScale = encInt ((2 : ℤ) ^ L) := by
    have henc : encInt ((2 : ℤ) ^ L) = 2 * 2 ^ L := by simpa using encInt_natCast (2 ^ L)
    rw [henc]; simp [projCast, b3, b2]
  obtain ⟨m2_, hm2_ex, bdm2_, hm2_Id, hm2_ag, hm2_low, hm2_in, hm2_out⟩ :=
    progMatScalar_execIn (s := projCast le_28_42 b3) (c := (2 : ℤ) ^ L)
      (projCast_bounded _ bdb3) (by omega) hdB
      (by simp [projCast, b3, b2, b1, hm1_d])
      (by simp [projCast, b3, b2, b1, hm1_hi rPI_BaseT1 (by decide), hBT1]) hb3_sc hT1B hT1M
  obtain ⟨m2, hm2, bdm2, hm2_inR, hm2_outR, hm2_mem, hm2_inp, hm2_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_42 bdb3 bdm2_ hm2_ex
  have hm2_hi : ∀ r : Fin 42, 31 ≤ r.val → m2.regs r = s.regs r := fun r hr => by
    rw [hm2_outR r (by omega), hb_hi r hr]
  have hm2_d : m2.regs (emb28_42 rD) = d := by
    rw [hm2_inR rD, hm2_low rD (by decide)]; simp [projCast, b3, b2, b1, hm1_d]
  have hm2_p : m2.regs (emb28_42 rPow) = 2 ^ L := by
    rw [hm2_inR rPow, hm2_low rPow (by decide)]; simp [projCast, b3, b2, b1, hm1_p]
  -- Step 3: `W2 := T1 - P` (`Q`)
  let c1 := m2.setReg (emb28_42 rBaseA) (m2.regs rPI_BaseT1)
  let c2 := c1.setReg (emb28_42 rBaseB) (c1.regs rPI_BaseP)
  let c3 := c2.setReg (emb28_42 rBaseOut) (c2.regs rPI_BaseW2)
  have hc1 : (RAMProg.copy rPI_BaseT1 (emb28_42 rBaseA)).ExecIn m2 c1 1 B M := execIn_copy bdm2
  have hc2 : (RAMProg.copy rPI_BaseP (emb28_42 rBaseB)).ExecIn c1 c2 1 B M := execIn_copy (hc1.choose_spec.2.invariants).2.1
  have hc3 : (RAMProg.copy rPI_BaseW2 (emb28_42 rBaseOut)).ExecIn c2 c3 1 B M := execIn_copy (hc2.choose_spec.2.invariants).2.1
  have bdc3 : c3.Bounded B M := (hc3.choose_spec.2.invariants).2.1
  have hc_hi : ∀ r : Fin 42, 31 ≤ r.val → c3.regs r = s.regs r := fun r hr => by
    simp only [c3, c2, c1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm2_hi r hr
  have hm2_Id' : MatAt c3.mem baseT1 d (intMatId d L) := by
    change MatAt m2.mem baseT1 d (intMatId d L); rw [hm2_mem]; exact hm2_Id
  have hm2_P : MatAt c3.mem baseP d P_int := by
    change MatAt m2.mem baseP d P_int; rw [hm2_mem]
    have h1 : MatAt (projCast le_28_42 b3).mem baseP d P_int := by
      change MatAt m1.mem baseP d P_int; rw [hm1_mem]
      exact matAt_of_agreeOutside hd_PW1 hm1_ag hP
    exact matAt_of_agreeOutside hd_PT1 hm2_ag h1
  obtain ⟨m3_, hm3_ex, bdm3_, hm3_Q, hm3_ag, hm3_low, hm3_in, hm3_out⟩ :=
    progMatSub_execIn (s := projCast le_28_42 c3) (A := intMatId d L) (B_mat := P_int)
      (projCast_bounded _ bdc3) (by omega) hdB
      (by simp [projCast, c3, c2, c1, hm2_d])
      (by simp [projCast, c3, c2, c1, hm2_hi rPI_BaseT1 (by decide), hBT1])
      (by simp [projCast, c3, c2, c1, hm2_hi rPI_BaseP (by decide), hBP])
      (by simp [projCast, c3, c2, c1, hm2_hi rPI_BaseW2 (by decide), hBW2])
      hd_W2T1.symm hd_PW2 hm2_Id' hm2_P hT1B hPB hW2B hW2M
      (fun i j => by have := hIdV i j; have := hPV i j; omega)
  obtain ⟨m3, hm3, bdm3, hm3_inR, hm3_outR, hm3_mem, hm3_inp, hm3_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_42 bdc3 bdm3_ hm3_ex
  have hm3_hi : ∀ r : Fin 42, 31 ≤ r.val → m3.regs r = s.regs r := fun r hr => by
    rw [hm3_outR r (by omega), hc_hi r hr]
  have hm3_d : m3.regs (emb28_42 rD) = d := by
    rw [hm3_inR rD, hm3_low rD (by decide)]; simp [projCast, c3, c2, c1, hm2_d]
  have hm3_p : m3.regs (emb28_42 rPow) = 2 ^ L := by
    rw [hm3_inR rPow, hm3_low rPow (by decide)]; simp [projCast, c3, c2, c1, hm2_p]
  -- Step 4: `T1 := W1 * W2` (`Minv * Q`)
  let d1 := m3.setReg (emb28_42 rBaseA) (m3.regs rPI_BaseW1)
  let d2 := d1.setReg (emb28_42 rBaseB) (d1.regs rPI_BaseW2)
  let d3 := d2.setReg (emb28_42 rBaseOut) (d2.regs rPI_BaseT1)
  have hd1 : (RAMProg.copy rPI_BaseW1 (emb28_42 rBaseA)).ExecIn m3 d1 1 B M := execIn_copy bdm3
  have hd2 : (RAMProg.copy rPI_BaseW2 (emb28_42 rBaseB)).ExecIn d1 d2 1 B M := execIn_copy (hd1.choose_spec.2.invariants).2.1
  have hd3 : (RAMProg.copy rPI_BaseT1 (emb28_42 rBaseOut)).ExecIn d2 d3 1 B M := execIn_copy (hd2.choose_spec.2.invariants).2.1
  have bdd3 : d3.Bounded B M := (hd3.choose_spec.2.invariants).2.1
  have hd_hi : ∀ r : Fin 42, 31 ≤ r.val → d3.regs r = s.regs r := fun r hr => by
    simp only [d3, d2, d1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm3_hi r hr
  have hm3_Minv' : MatAt d3.mem baseW1 d Minv := by
    change MatAt m3.mem baseW1 d Minv; rw [hm3_mem]
    have h2 : MatAt (projCast le_28_42 c3).mem baseW1 d Minv := by
      change MatAt m2.mem baseW1 d Minv; rw [hm2_mem]
      have h1 : MatAt (projCast le_28_42 b3).mem baseW1 d Minv := by
        change MatAt m1.mem baseW1 d Minv; rw [hm1_mem]; exact hm1_Minv
      exact matAt_of_agreeOutside hd_W1T1 hm2_ag h1
    exact matAt_of_agreeOutside hd_W12 hm3_ag h2
  have hm3_Q' : MatAt d3.mem baseW2 d Q := by change MatAt m3.mem baseW2 d Q; rw [hm3_mem]; exact hm3_Q
  obtain ⟨m4_, hm4_ex, bdm4_, hm4_MinvQ, hm4_ag, hm4_low, hm4_in, hm4_out⟩ :=
    progMatMul_execIn (s := projCast le_28_42 d3) (A := Minv) (B_mat := Q) (L := L) (V := V1)
      (projCast_bounded _ bdd3) (by omega) hdB
      (by simp [projCast, d3, d2, d1, hm3_d]) (by simp [projCast, d3, d2, d1, hm3_p])
      (by simp [projCast, d3, d2, d1, hm3_hi rPI_BaseW1 (by decide), hBW1])
      (by simp [projCast, d3, d2, d1, hm3_hi rPI_BaseW2 (by decide), hBW2])
      (by simp [projCast, d3, d2, d1, hm3_hi rPI_BaseT1 (by decide), hBT1])
      hd_W1T1 hd_W2T1 hm3_Minv' hm3_Q' hW1B hW2B hT1B hT1M hMinvV hQV1 hB_V1
  obtain ⟨m4, hm4, bdm4, hm4_inR, hm4_outR, hm4_mem, hm4_inp, hm4_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_42 bdd3 bdm4_ hm4_ex
  have hm4_hi : ∀ r : Fin 42, 31 ≤ r.val → m4.regs r = s.regs r := fun r hr => by
    rw [hm4_outR r (by omega), hd_hi r hr]
  have hm4_d : m4.regs (emb28_42 rD) = d := by
    rw [hm4_inR rD, hm4_low rD (by decide)]; simp [projCast, d3, d2, d1, hm3_d]
  have hm4_p : m4.regs (emb28_42 rPow) = 2 ^ L := by
    rw [hm4_inR rPow, hm4_low rPow (by decide)]; simp [projCast, d3, d2, d1, hm3_p]
  -- Step 5: `T2 := W2 * T1` (`Q * (Minv * Q)`)
  let e1 := m4.setReg (emb28_42 rBaseA) (m4.regs rPI_BaseW2)
  let e2 := e1.setReg (emb28_42 rBaseB) (e1.regs rPI_BaseT1)
  let e3 := e2.setReg (emb28_42 rBaseOut) (e2.regs rPI_BaseT2)
  have he1 : (RAMProg.copy rPI_BaseW2 (emb28_42 rBaseA)).ExecIn m4 e1 1 B M := execIn_copy bdm4
  have he2 : (RAMProg.copy rPI_BaseT1 (emb28_42 rBaseB)).ExecIn e1 e2 1 B M := execIn_copy (he1.choose_spec.2.invariants).2.1
  have he3 : (RAMProg.copy rPI_BaseT2 (emb28_42 rBaseOut)).ExecIn e2 e3 1 B M := execIn_copy (he2.choose_spec.2.invariants).2.1
  have bde3 : e3.Bounded B M := (he3.choose_spec.2.invariants).2.1
  have he_hi : ∀ r : Fin 42, 31 ≤ r.val → e3.regs r = s.regs r := fun r hr => by
    simp only [e3, e2, e1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm4_hi r hr
  have hm4_Q' : MatAt e3.mem baseW2 d Q := by
    change MatAt m4.mem baseW2 d Q; rw [hm4_mem]
    exact matAt_of_agreeOutside hd_W2T1 hm4_ag hm3_Q'
  have hm4_MinvQ' : MatAt e3.mem baseT1 d MinvQ := by
    change MatAt m4.mem baseT1 d MinvQ; rw [hm4_mem]; exact hm4_MinvQ
  obtain ⟨m5_, hm5_ex, bdm5_, hm5_R, hm5_ag, hm5_low, hm5_in, hm5_out⟩ :=
    progMatMul_execIn (s := projCast le_28_42 e3) (A := Q) (B_mat := MinvQ) (L := L) (V := V2)
      (projCast_bounded _ bde3) (by omega) hdB
      (by simp [projCast, e3, e2, e1, hm4_d]) (by simp [projCast, e3, e2, e1, hm4_p])
      (by simp [projCast, e3, e2, e1, hm4_hi rPI_BaseW2 (by decide), hBW2])
      (by simp [projCast, e3, e2, e1, hm4_hi rPI_BaseT1 (by decide), hBT1])
      (by simp [projCast, e3, e2, e1, hm4_hi rPI_BaseT2 (by decide), hBT2])
      hd_W2T2 hd_T12 hm4_Q' hm4_MinvQ' hW2B hT1B hT2B hT2M hQV2 hMinvQV hB_V2
  obtain ⟨m5, hm5, bdm5, hm5_inR, hm5_outR, hm5_mem, hm5_inp, hm5_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_42 bde3 bdm5_ hm5_ex
  have hm5_hi : ∀ r : Fin 42, 31 ≤ r.val → m5.regs r = s.regs r := fun r hr => by
    rw [hm5_outR r (by omega), he_hi r hr]
  have hm5_d : m5.regs (emb28_42 rD) = d := by
    rw [hm5_inR rD, hm5_low rD (by decide)]; simp [projCast, e3, e2, e1, hm4_d]
  -- Step 6: `Out := intMatShift p T2`
  let f1 := m5.setReg (emb28_42 rPow) (m5.regs rPI_PowP)
  let f2 := f1.setReg (emb28_42 rBaseA) (f1.regs rPI_BaseT2)
  let f3 := f2.setReg (emb28_42 rBaseOut) (f2.regs rPI_BaseOut)
  have hf1 : (RAMProg.copy rPI_PowP (emb28_42 rPow)).ExecIn m5 f1 1 B M := execIn_copy bdm5
  have hf2 : (RAMProg.copy rPI_BaseT2 (emb28_42 rBaseA)).ExecIn f1 f2 1 B M := execIn_copy (hf1.choose_spec.2.invariants).2.1
  have hf3 : (RAMProg.copy rPI_BaseOut (emb28_42 rBaseOut)).ExecIn f2 f3 1 B M := execIn_copy (hf2.choose_spec.2.invariants).2.1
  have bdf3 : f3.Bounded B M := (hf3.choose_spec.2.invariants).2.1
  have hf_hi : ∀ r : Fin 42, 31 ≤ r.val → f3.regs r = s.regs r := fun r hr => by
    simp only [f3, f2, f1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hm5_hi r hr
  have hm5_R' : MatAt f3.mem baseT2 d R_mat := by change MatAt m5.mem baseT2 d R_mat; rw [hm5_mem]; exact hm5_R
  obtain ⟨m6_, hm6_ex, bdm6_, hm6_Out, hm6_ag, _, hm6_in, hm6_out⟩ :=
    progMatShift_execIn (s := projCast le_28_42 f3) (A := R_mat) (p := p)
      (projCast_bounded _ bdf3) (by omega) hdB
      (by simp [projCast, f3, f2, f1, hm5_d])
      (by simp [projCast, f3, f2, f1, hm5_hi rPI_PowP (by decide), hPowP])
      (by simp [projCast, f3, f2, f1, hm5_hi rPI_BaseT2 (by decide), hBT2])
      (by simp [projCast, f3, f2, f1, hm5_hi rPI_BaseOut (by decide), hBO])
      hd_OT2.symm hm5_R' hT2B hOB hOM
      (fun i j => by have h1 := hRV i j; exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h1) 1) hB_V2)
  obtain ⟨s', hm6, bds', _, hs'_outR, hs'_mem, hs'_inp, hs'_outp⟩ :=
    mapRegs_execIn_cast_ex le_28_42 bdf3 bdm6_ hm6_ex
  have ha := ha1.seq (ha2.seq (ha3.seq (ha4.seq ha5)))
  have hb := hb1.seq (hb2.seq hb3)
  have hc := hc1.seq (hc2.seq hc3)
  have hd_ := hd1.seq (hd2.seq hd3)
  have he := he1.seq (he2.seq he3)
  have hf := hf1.seq (hf2.seq hf3)
  refine ⟨s',
    (ha.seq (hm1.seq (hb.seq (hm2.seq (hc.seq (hm3.seq (hd_.seq (hm4.seq (he.seq (hm5.seq (hf.seq hm6))))))))))).mono
      (by dsimp only [finSteps]; omega) le_rfl le_rfl,
    bds', by rw [hs'_mem]; exact hm6_Out,
    fun addr hO hW1 hW2 hT1 hT2 => by
      rw [hs'_mem, hm6_ag addr hO, projCast_mem]
      change memRead m5.mem addr = memRead s.mem addr
      rw [hm5_mem, hm5_ag addr hT2, projCast_mem]
      change memRead m4.mem addr = memRead s.mem addr
      rw [hm4_mem, hm4_ag addr hT1, projCast_mem]
      change memRead m3.mem addr = memRead s.mem addr
      rw [hm3_mem, hm3_ag addr hW2, projCast_mem]
      change memRead m2.mem addr = memRead s.mem addr
      rw [hm2_mem, hm2_ag addr hT1, projCast_mem]
      change memRead m1.mem addr = memRead s.mem addr
      rw [hm1_mem, hm1_ag addr hW1, projCast_mem]; rfl,
    fun r hr => by rw [hs'_outR r (by omega), hf_hi r hr],
    by rw [hs'_inp, hm6_in, projCast_inp]; change m5.inp = s.inp; rw [hm5_inp, hm5_in, projCast_inp]
       change m4.inp = s.inp; rw [hm4_inp, hm4_in, projCast_inp]; change m3.inp = s.inp; rw [hm3_inp, hm3_in, projCast_inp]
       change m2.inp = s.inp; rw [hm2_inp, hm2_in, projCast_inp]; change m1.inp = s.inp; rw [hm1_inp, hm1_in, projCast_inp]; rfl,
    by rw [hs'_outp, hm6_out, projCast_out]; change m5.out = s.out; rw [hm5_outp, hm5_out, projCast_out]
       change m4.out = s.out; rw [hm4_outp, hm4_out, projCast_out]; change m3.out = s.out; rw [hm3_outp, hm3_out, projCast_out]
       change m2.out = s.out; rw [hm2_outp, hm2_out, projCast_out]; change m1.out = s.out; rw [hm1_outp, hm1_out, projCast_out]; rfl⟩

/-- **Verified Fixed-Point Pseudoinverse Subroutine Theorem (`progApproxPseudoinv_execIn`)**:
    Computes `approxPseudoinv L p K H_int P_int` into `baseOut` in `O(K * d³)` RAM steps,
    leaving `H_int`, `P_int`, and all input registers `31..41` untouched, and agreeing with
    initial memory outside `{baseOut, baseW1, baseW2, baseT1, baseT2}`! -/
theorem progApproxPseudoinv_execIn
    {d baseH baseP baseOut baseW1 baseW2 baseT1 baseT2 L p K V B M : ℕ}
    {H_int P_int : IntMat d} {s : RAMState 42}
    (hd : 1 ≤ d) (hs_bd : s.Bounded B M) (hB : 3 ≤ B)
    (hdB : (bitsOfNat d).length ≤ B) (hKB : (bitsOfNat K).length ≤ B)
    (hD : s.regs rPI_D = d) (hPowL : s.regs rPI_PowL = 2 ^ L)
    (hPowP : s.regs rPI_PowP = 2 ^ p) (hK : s.regs rPI_K = K)
    (hBH : s.regs rPI_BaseH = baseH) (hBP : s.regs rPI_BaseP = baseP)
    (hBO : s.regs rPI_BaseOut = baseOut) (hBW1 : s.regs rPI_BaseW1 = baseW1)
    (hBW2 : s.regs rPI_BaseW2 = baseW2) (hBT1 : s.regs rPI_BaseT1 = baseT1)
    (hBT2 : s.regs rPI_BaseT2 = baseT2)
    (hd_HO : baseH + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseH)
    (hd_HW1 : baseH + d * d ≤ baseW1 ∨ baseW1 + d * d ≤ baseH)
    (hd_HW2 : baseH + d * d ≤ baseW2 ∨ baseW2 + d * d ≤ baseH)
    (hd_HT1 : baseH + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseH)
    (hd_HT2 : baseH + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseH)
    (hd_PO : baseP + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseP)
    (hd_PW1 : baseP + d * d ≤ baseW1 ∨ baseW1 + d * d ≤ baseP)
    (hd_PW2 : baseP + d * d ≤ baseW2 ∨ baseW2 + d * d ≤ baseP)
    (hd_PT1 : baseP + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseP)
    (hd_PT2 : baseP + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseP)
    (hd_OW1 : baseOut + d * d ≤ baseW1 ∨ baseW1 + d * d ≤ baseOut)
    (hd_OW2 : baseOut + d * d ≤ baseW2 ∨ baseW2 + d * d ≤ baseOut)
    (hd_OT1 : baseOut + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseOut)
    (hd_OT2 : baseOut + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseOut)
    (hd_W12 : baseW1 + d * d ≤ baseW2 ∨ baseW2 + d * d ≤ baseW1)
    (hd_W1T1 : baseW1 + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseW1)
    (hd_W1T2 : baseW1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseW1)
    (hd_W2T1 : baseW2 + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseW2)
    (hd_W2T2 : baseW2 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseW2)
    (hd_T12 : baseT1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseT1)
    (hHB : baseH + d * d < 2 ^ B) (hPB : baseP + d * d < 2 ^ B)
    (hOB : baseOut + d * d < 2 ^ B) (hW1B : baseW1 + d * d < 2 ^ B)
    (hW2B : baseW2 + d * d < 2 ^ B) (hT1B : baseT1 + d * d < 2 ^ B)
    (hT2B : baseT2 + d * d < 2 ^ B)
    (hOM : baseOut + d * d ≤ M) (hW1M : baseW1 + d * d ≤ M) (hW2M : baseW2 + d * d ≤ M)
    (hT1M : baseT1 + d * d ≤ M) (hT2M : baseT2 + d * d ≤ M)
    (hH : MatAt s.mem baseH d H_int) (hP : MatAt s.mem baseP d P_int)
    (hHV : ∀ i j : Fin d, (H_int i j).natAbs ≤ V)
    (hPV : ∀ i j : Fin d, (P_int i j).natAbs ≤ V)
    (hMV : ∀ i j : Fin d, (intMatShift p (intMatAdd H_int P_int) i j).natAbs ≤ V)
    (hIterV : ∀ j ≤ K, ∀ i k : Fin d,
      (invSqrtIter L j (intMatShift p (intMatAdd H_int P_int)) i k).natAbs ≤ V)
    (h2L_le_V : 2 ^ L ≤ V) (hV_ge3 : 3 ≤ V)
    (hV_bound :
      let V1 := d * (V * V)
      let V2 := 3 * V + d * (V1 * V1)
      4 * (d * (V2 * V2)) + 1 < 2 ^ B) :
    let invStepCost := 3 * (d * (d * (d * 42 + 20) + 7) + 3) + d * (d * 105 + 28) + 47
    let totSteps :=
      ((d * (d * 34 + 7) + 3) + (d * (d * 20 + 7) + 3) + 7) +
      (8 + ((d * (d * 23 + 14) + 13) + (K * (invStepCost + 4) + 3))) +
      (3 * (d * (d * (d * 42 + 20) + 7) + 3) + (d * (d * 11 + 7) + 3) +
        (d * (d * 38 + 7) + 3) + (d * (d * 20 + 7) + 3) + 20)
    ∃ s' : RAMState 42,
      progApproxPseudoinv.ExecIn s s' totSteps B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseH d H_int ∧
      MatAt s'.mem baseP d P_int ∧
      MatAt s'.mem baseOut d (approxPseudoinv L p K H_int P_int) ∧
      (∀ r : Fin 42, 31 ≤ r.val → s'.regs r = s.regs r) ∧
      (∀ addr : ℕ,
        (addr < baseOut ∨ baseOut + d * d ≤ addr) →
        (addr < baseW1 ∨ baseW1 + d * d ≤ addr) →
        (addr < baseW2 ∨ baseW2 + d * d ≤ addr) →
        (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
        (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
        memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro invStepCost totSteps
  dsimp only at hV_bound
  set V1 := d * (V * V)
  set V2 := 3 * V + d * (V1 * V1)
  set M_int := intMatShift p (intMatAdd H_int P_int)
  have h4V_lt : 4 * V + 1 < 2 ^ B := by
    have hV1 : 1 ≤ V := le_trans (by decide : 1 ≤ 3) hV_ge3
    have hV_le_V2 : V ≤ V2 :=
      le_trans (Nat.le_mul_of_pos_left V (by decide : 0 < 3)) (Nat.le_add_right _ _)
    have hV2_ge1 : 1 ≤ V2 := le_trans hV1 hV_le_V2
    have hV2_sq : V2 ≤ d * (V2 * V2) :=
      (Nat.le_mul_of_pos_right V2 hV2_ge1).trans (Nat.le_mul_of_pos_left _ hd)
    have h2 : 4 * V + 1 ≤ 4 * (d * (V2 * V2)) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 4 (hV_le_V2.trans hV2_sq)) 1
    exact lt_of_le_of_lt h2 hV_bound
  -- Phase 1: `W1 := M_int`
  obtain ⟨s1, hs1_ex, bds1, hs1_M, hs1_ag, hs1_hi, hs1_in, hs1_out⟩ :=
    progPI_prepM_execIn hs_bd (by omega) hdB hD hPowP hBH hBP hBW1 hBT1
      hd_HT1 hd_PT1 hd_W1T1 hHB hPB hW1B hT1B hW1M hT1M hH hP hHV hPV h4V_lt
  -- Phase 2: `W2 := invSqrtIter L K W1`
  let q1 := s1.setReg (emb28_42 rD) (s1.regs rPI_D)
  let q2 := q1.setReg (emb28_42 rPow) (q1.regs rPI_PowL)
  let q3 := q2.setReg (emb31_42 rIterBound) (q2.regs rPI_K)
  let q4 := q3.setReg (emb28_42 rBaseA) (q3.regs rPI_BaseW1)
  let q5 := q4.setReg (emb28_42 rBaseB) (q4.regs rPI_BaseOut)
  let q6 := q5.setReg (emb28_42 rBaseOut) (q5.regs rPI_BaseW2)
  let q7 := q6.setReg (emb28_42 rBaseT1) (q6.regs rPI_BaseT1)
  let q8 := q7.setReg (emb28_42 rBaseT2) (q7.regs rPI_BaseT2)
  have hq1 : (RAMProg.copy rPI_D (emb28_42 rD)).ExecIn s1 q1 1 B M := execIn_copy bds1
  have hq2 : (RAMProg.copy rPI_PowL (emb28_42 rPow)).ExecIn q1 q2 1 B M := execIn_copy (hq1.choose_spec.2.invariants).2.1
  have hq3 : (RAMProg.copy rPI_K (emb31_42 rIterBound)).ExecIn q2 q3 1 B M := execIn_copy (hq2.choose_spec.2.invariants).2.1
  have hq4 : (RAMProg.copy rPI_BaseW1 (emb28_42 rBaseA)).ExecIn q3 q4 1 B M := execIn_copy (hq3.choose_spec.2.invariants).2.1
  have hq5 : (RAMProg.copy rPI_BaseOut (emb28_42 rBaseB)).ExecIn q4 q5 1 B M := execIn_copy (hq4.choose_spec.2.invariants).2.1
  have hq6 : (RAMProg.copy rPI_BaseW2 (emb28_42 rBaseOut)).ExecIn q5 q6 1 B M := execIn_copy (hq5.choose_spec.2.invariants).2.1
  have hq7 : (RAMProg.copy rPI_BaseT1 (emb28_42 rBaseT1)).ExecIn q6 q7 1 B M := execIn_copy (hq6.choose_spec.2.invariants).2.1
  have hq8 : (RAMProg.copy rPI_BaseT2 (emb28_42 rBaseT2)).ExecIn q7 q8 1 B M := execIn_copy (hq7.choose_spec.2.invariants).2.1
  have bdq8 : q8.Bounded B M := (hq8.choose_spec.2.invariants).2.1
  have hq_hi : ∀ r : Fin 42, 31 ≤ r.val → q8.regs r = s.regs r := fun r hr => by
    simp only [q8, q7, q6, q5, q4, q3, q2, q1]
    repeat rw [setReg_regs_hi _ (by show _ < r.val; simp; omega)]
    exact hs1_hi r hr
  obtain ⟨m2_, hm2_ex, bdm2_, _, hm2_Y, hm2_ag, hm2_in, hm2_out⟩ :=
    progInvSqrtIter_execIn (s := projCast le_31_42 q8) (A_int := M_int) (L := L) (K := K) (V := V)
      hd (projCast_bounded _ bdq8) hB hdB hKB
      (by change q8.regs (emb31_42 (emb28 rD)) = d; rw [emb31_42_emb28]
          simp [q8, q7, q6, q5, q4, q3, q2, q1, hs1_hi rPI_D (by decide), hD])
      (by simp [projCast, q8, q7, q6, q5, q4, q3, q2, q1, hs1_hi rPI_PowL (by decide), hPowL])
      (by simp [projCast, q8, q7, q6, q5, q4, q3, q2, q1, hs1_hi rPI_BaseW1 (by decide), hBW1])
      (by simp [projCast, q8, q7, q6, q5, q4, q3, q2, q1, hs1_hi rPI_BaseOut (by decide), hBO])
      (by simp [projCast, q8, q7, q6, q5, q4, q3, q2, q1, hs1_hi rPI_BaseW2 (by decide), hBW2])
      (by simp [projCast, q8, q7, q6, q5, q4, q3, q2, q1, hs1_hi rPI_BaseT1 (by decide), hBT1])
      (by simp [projCast, q8, q7, q6, q5, q4, q3, q2, q1, hs1_hi rPI_BaseT2 (by decide), hBT2])
      (by simp [projCast, q8, q7, q6, q5, q4, q3, q2, q1, hs1_hi rPI_K (by decide), hK])
      hd_W12 hd_W1T1 hd_W1T2 hd_OW1.symm hd_OW2 hd_OT1 hd_OT2 hd_W2T1 hd_W2T2 hd_T12
      hW1B hOB hW2B hT1B hT2B hOM hW2M hT1M hT2M hs1_M hMV
      (fun j hj => hIterV j (le_of_lt hj)) h2L_le_V hV_bound
  obtain ⟨s2, hm2, bds2, _, hs2_outR, hs2_mem, hs2_inp, hs2_outp⟩ :=
    mapRegs_execIn_cast_ex le_31_42 bdq8 bdm2_ hm2_ex
  have hs2_hi : ∀ r : Fin 42, 31 ≤ r.val → s2.regs r = s.regs r := fun r hr => by
    rw [hs2_outR r hr, hq_hi r hr]
  have hs2_ag : ∀ addr : ℕ,
      (addr < baseOut ∨ baseOut + d * d ≤ addr) →
      (addr < baseW1 ∨ baseW1 + d * d ≤ addr) →
      (addr < baseW2 ∨ baseW2 + d * d ≤ addr) →
      (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
      (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
      memRead s2.mem addr = memRead s.mem addr := fun addr hO hW1 hW2 hT1 hT2 => by
    rw [hs2_mem, hm2_ag addr hO hW2 hT1 hT2, projCast_mem]
    exact hs1_ag addr hW1 hT1
  have hs2_P : MatAt s2.mem baseP d P_int := fun i j => by
    rw [hs2_ag _ (addr_outside_of_disj hd_PO i.isLt j.isLt)
      (addr_outside_of_disj hd_PW1 i.isLt j.isLt) (addr_outside_of_disj hd_PW2 i.isLt j.isLt)
      (addr_outside_of_disj hd_PT1 i.isLt j.isLt) (addr_outside_of_disj hd_PT2 i.isLt j.isLt)]
    exact hP i j
  have hs2_Y : MatAt s2.mem baseW2 d (invSqrtIter L K M_int) := by rw [hs2_mem]; exact hm2_Y
  -- Phase 3: `Out := approxPseudoinv`
  obtain ⟨s3, hs3_ex, bds3, hs3_Out, hs3_ag, hs3_hi, hs3_in, hs3_out⟩ :=
    progPI_finish_execIn (Y_int := invSqrtIter L K M_int) hd bds2 hB hdB
      (by rw [hs2_hi _ (by decide), hD]) (by rw [hs2_hi _ (by decide), hPowL])
      (by rw [hs2_hi _ (by decide), hPowP]) (by rw [hs2_hi _ (by decide), hBP])
      (by rw [hs2_hi _ (by decide), hBO]) (by rw [hs2_hi _ (by decide), hBW1])
      (by rw [hs2_hi _ (by decide), hBW2]) (by rw [hs2_hi _ (by decide), hBT1])
      (by rw [hs2_hi _ (by decide), hBT2])
      hd_PW1 hd_PW2 hd_PT1 hd_OT2 hd_W12 hd_W1T1 hd_W2T1 hd_W2T2 hd_T12
      hPB hOB hW1B hW2B hT1B hT2B hOM hW1M hW2M hT1M hT2M
      hs2_P hs2_Y hPV (hIterV K le_rfl) h2L_le_V hV_ge3 hV_bound
  have hs3_ag_all : ∀ addr : ℕ,
      (addr < baseOut ∨ baseOut + d * d ≤ addr) →
      (addr < baseW1 ∨ baseW1 + d * d ≤ addr) →
      (addr < baseW2 ∨ baseW2 + d * d ≤ addr) →
      (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
      (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
      memRead s3.mem addr = memRead s.mem addr := fun addr hO hW1 hW2 hT1 hT2 => by
    rw [hs3_ag addr hO hW1 hW2 hT1 hT2, hs2_ag addr hO hW1 hW2 hT1 hT2]
  have hs3_H : MatAt s3.mem baseH d H_int := fun i j => by
    rw [hs3_ag_all _ (addr_outside_of_disj hd_HO i.isLt j.isLt)
      (addr_outside_of_disj hd_HW1 i.isLt j.isLt) (addr_outside_of_disj hd_HW2 i.isLt j.isLt)
      (addr_outside_of_disj hd_HT1 i.isLt j.isLt) (addr_outside_of_disj hd_HT2 i.isLt j.isLt)]
    exact hH i j
  have hs3_P : MatAt s3.mem baseP d P_int := fun i j => by
    rw [hs3_ag_all _ (addr_outside_of_disj hd_PO i.isLt j.isLt)
      (addr_outside_of_disj hd_PW1 i.isLt j.isLt) (addr_outside_of_disj hd_PW2 i.isLt j.isLt)
      (addr_outside_of_disj hd_PT1 i.isLt j.isLt) (addr_outside_of_disj hd_PT2 i.isLt j.isLt)]
    exact hP i j
  have hq := hq1.seq (hq2.seq (hq3.seq (hq4.seq (hq5.seq (hq6.seq (hq7.seq hq8))))))
  have hs2_ex := hq.seq hm2
  refine ⟨s3,
    (hs1_ex.seq (hs2_ex.seq hs3_ex)).mono (by dsimp only [totSteps, invStepCost]; omega) le_rfl le_rfl,
    bds3, hs3_H, hs3_P, hs3_Out,
    fun r hr => by rw [hs3_hi r hr, hs2_hi r hr],
    hs3_ag_all,
    by rw [hs3_in, hs2_inp, hm2_in, projCast_inp]; exact hs1_in,
    by rw [hs3_out, hs2_outp, hm2_out, projCast_out]; exact hs1_out⟩

end Pseudoinv

/-! ## Part 6: Matrix Zero, Pauli & Heisenberg Bond Builders (Requirement e) -/

section SpinBuilders

/-! ### 6.1. Matrix Zero (`progMatZero`) -/

/-- Fill `d × d` matrix at `rBaseOut` with `encInt 0 = 0` (`O(d²)` steps). -/
def progMatZero : RAMProg 28 :=
  matEntryLoop (seqList [
    .setConst rValA 0,
    progCellAddr rBaseOut rI rJ,
    .storeArr rAddr rValA
  ])

/-- Verified execution of `progMatZero`: writes the zero `d × d` matrix in `d * (d * 9 + 7) + 3` steps. -/
theorem progMatZero_execIn {d baseOut B M : ℕ} {s : RAMState 28}
    (hs_bd : s.Bounded B M) (hB : 1 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rD = d) (hBO : s.regs rBaseOut = baseOut)
    (hOB : baseOut + d * d < 2 ^ B) (hOM : baseOut + d * d ≤ M) :
    ∃ s' : RAMState 28,
      progMatZero.ExecIn s s' (d * (d * 9 + 7) + 3) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut d (fun _ _ => 0) ∧
      MemAgreeOutside s.mem s'.mem baseOut (baseOut + d * d) ∧
      (∀ r : MatReg, r.val < 8 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  have hcell : ∀ (i j : Fin d) (t : RAMState 28),
      t.Bounded B M → t.regs rD = d → t.regs rBaseOut = baseOut →
      t.regs rI = i.val → t.regs rJ = j.val →
      (∀ i' j' : Fin d, (i'.val < i.val ∨ (i'.val = i.val ∧ j'.val < j.val)) →
        memRead t.mem (baseOut + i'.val * d + j'.val) = encInt 0) →
      MemAgreeOutside s.mem t.mem baseOut (baseOut + d * d) →
      (∀ r : MatReg, r.val < 8 → t.regs r = s.regs r) →
      ∃ t' : RAMState 28,
        (seqList [.setConst rValA 0, progCellAddr rBaseOut rI rJ, .storeArr rAddr rValA]).ExecIn
          t t' 5 B M ∧
        t'.Bounded B M ∧
        memRead t'.mem (baseOut + i.val * d + j.val) = encInt 0 ∧
        (∀ addr : ℕ, addr ≠ baseOut + i.val * d + j.val → memRead t'.mem addr = memRead t.mem addr) ∧
        (∀ r : MatReg, r.val < 8 → t'.regs r = t.regs r) ∧
        t'.regs rI = i.val ∧ t'.regs rJ = j.val ∧ t'.regs rCondI = t.regs rCondI ∧
        t'.inp = t.inp ∧ t'.out = t.out := by
    intro i j t tbd tD tBO tI tJ _ _ _
    let t1 := t.setReg rValA 0
    have hp1 : (RAMProg.setConst rValA 0).ExecIn t t1 1 B M :=
      execIn_setConst tbd (by simp [bitsOfNat])
    have bdt1 : t1.Bounded B M := tbd.setReg (by simp [bitsOfNat])
    obtain ⟨t2, hp2, bdt2, ht2_addr, ht2_oth, ht2_mem, ht2_in, ht2_out⟩ :=
      progCellAddr_execIn rBaseOut rI rJ (by decide) (by decide) (by decide) bdt1
        (by simp [t1, RAMState.setReg, show rD ≠ rValA by decide, tD])
        (by simp [t1, RAMState.setReg, show rBaseOut ≠ rValA by decide, tBO])
        (by simp [t1, RAMState.setReg, show rI ≠ rValA by decide, tI])
        (by simp [t1, RAMState.setReg, show rJ ≠ rValA by decide, tJ])
        i.isLt j.isLt hOB
    have hlt_addr : baseOut + i.val * d + j.val < M :=
      lt_of_lt_of_le (cell_addr_lt i.isLt j.isLt) hOM
    have ht2_valA : t2.regs rValA = 0 := by
      rw [ht2_oth rValA (by decide)]; simp [t1, RAMState.setReg]
    let t3 : RAMState 28 := { t2 with mem := memWrite t2.mem (baseOut + i.val * d + j.val) 0 }
    have hp3 : (RAMProg.storeArr rAddr rValA).ExecIn t2 t3 1 B M := by
      have h := execIn_storeArr (addr := rAddr) (val := rValA) bdt2 (by rw [ht2_addr]; exact hlt_addr)
      rwa [ht2_addr, ht2_valA] at h
    have bdt3 : t3.Bounded B M := (hp3.choose_spec.2.invariants).2.1
    refine ⟨t3, (hp1.seq (hp2.seq hp3)).mono (by omega) le_rfl le_rfl, bdt3,
      by simp [t3, memRead_memWrite, encInt],
      fun addr hne => by simp only [t3, memRead_memWrite, hne, ↓reduceIte, ht2_mem]; rfl,
      fun r hr => by
        have h1 : r ≠ rAddr := fun h => by subst h; simp [rAddr] at hr
        have h2 : r ≠ rValA := fun h => by subst h; simp [rValA] at hr
        simp [t3, ht2_oth r h1, t1, RAMState.setReg, h2],
      by simp [t3, ht2_oth rI (by decide), t1, RAMState.setReg, show rI ≠ rValA by decide, tI],
      by simp [t3, ht2_oth rJ (by decide), t1, RAMState.setReg, show rJ ≠ rValA by decide, tJ],
      by simp [t3, ht2_oth rCondI (by decide), t1, RAMState.setReg, show rCondI ≠ rValA by decide],
      by dsimp only [t3]; rw [ht2_in]; rfl, by dsimp only [t3]; rw [ht2_out]; rfl⟩
  exact matEntryLoop_execIn _ d baseOut 5 B M (fun _ _ => 0) hB hdB hcell rfl rfl hs_bd hD hBO

/-! ### 6.2. Row-Update Loop Combinator & Bit-Manipulation Lemmas -/

/-- Row-major in-place loop combinator: runs `rowProg` for `rI = 0, ..., d - 1`, where iteration `i`
    updates row `i` from `A i ·` to `Out i ·` while keeping all other memory cells and
    parameter registers `< 8` intact (`d * (rowSteps + 4) + 3` steps). -/
theorem rowUpdateLoop_execIn (rowProg : RAMProg 28) (d baseOut rowSteps B M : ℕ)
    (A Out : IntMat d) (hB : 1 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    {s₀ : RAMState 28} (hs₀_bd : s₀.Bounded B M)
    (hs₀_d : s₀.regs rD = d) (hs₀_out : s₀.regs rBaseOut = baseOut)
    (hA : MatAt s₀.mem baseOut d A)
    (hrow : ∀ (i : Fin d) (t : RAMState 28),
      t.Bounded B M →
      t.regs rD = d → t.regs rBaseOut = baseOut →
      t.regs rI = i.val → t.regs rCondI = 1 →
      (∀ j : Fin d, memRead t.mem (baseOut + i.val * d + j.val) = encInt (A i j)) →
      (∀ r : MatReg, r.val < 8 → t.regs r = s₀.regs r) →
      ∃ t' : RAMState 28,
        rowProg.ExecIn t t' rowSteps B M ∧
        t'.Bounded B M ∧
        (∀ j : Fin d, memRead t'.mem (baseOut + i.val * d + j.val) = encInt (Out i j)) ∧
        MemAgreeOutside t.mem t'.mem (baseOut + i.val * d) (baseOut + i.val * d + d) ∧
        (∀ r : MatReg, r.val < 8 → t'.regs r = t.regs r) ∧
        t'.regs rI = i.val ∧ t'.regs rCondI = t.regs rCondI ∧
        t'.inp = t.inp ∧ t'.out = t.out) :
    ∃ s' : RAMState 28,
      (forLoop rI rD rCondI rowProg).ExecIn s₀ s' (d * (rowSteps + 4) + 3) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut d Out ∧
      MemAgreeOutside s₀.mem s'.mem baseOut (baseOut + d * d) ∧
      (∀ r : MatReg, r.val < 8 → s'.regs r = s₀.regs r) ∧
      s'.inp = s₀.inp ∧ s'.out = s₀.out := by
  let Inv : ℕ → RAMState 28 → Prop := fun i t =>
    t.Bounded B M ∧ t.regs rI = i ∧ t.regs rD = d ∧
    t.regs rCondI = (if i < d then 1 else 0) ∧
    (∀ r : MatReg, r.val < 8 → t.regs r = s₀.regs r) ∧
    MemAgreeOutside s₀.mem t.mem baseOut (baseOut + d * d) ∧
    (∀ i' j' : Fin d, memRead t.mem (baseOut + i'.val * d + j'.val) =
      encInt (if i'.val < i then Out i' j' else A i' j')) ∧
    t.inp = s₀.inp ∧ t.out = s₀.out
  have hloop := forLoop_execIn rI rD rCondI (by decide) (by decide) (by decide)
    rowProg d rowSteps B M hB hdB Inv
    (by
      intro i hi t hI
      obtain ⟨tbd, trI, trD, trCI, tlow, tagree, tmat, tinp, tout⟩ := hI
      have trCI1 : t.regs rCondI = 1 := by simp [trCI, hi]
      have trBO : t.regs rBaseOut = baseOut := by rw [tlow rBaseOut (by decide)]; exact hs₀_out
      refine ⟨tbd, trI, trD, trCI1, ?_⟩
      have hrowA : ∀ j : Fin d, memRead t.mem (baseOut + i * d + j.val) = encInt (A ⟨i, hi⟩ j) := by
        intro j; simpa using tmat ⟨i, hi⟩ j
      obtain ⟨t', hrex, t'bd, hrowOut, hrowAg, t'low, t'I, t'CI, t'inp, t'out⟩ :=
        hrow ⟨i, hi⟩ t tbd trD trBO trI trCI1 hrowA tlow
      refine ⟨t', hrex, t'bd, t'I, by rw [t'low rD (by decide)]; exact trD, ?_⟩
      have hi1_len : (bitsOfNat (i + 1)).length ≤ B :=
        (bitsOfNat_length_mono (by omega : i + 1 ≤ d)).trans hdB
      have h1_len : (bitsOfNat 1).length ≤ B := by simp [bitsOfNat, hB]
      have hci_len : (bitsOfNat (if i + 1 < d then 1 else 0)).length ≤ B := by
        split_ifs <;> simp [bitsOfNat, hB]
      have hrow_hi : baseOut + i * d + d ≤ baseOut + d * d := by
        have h1 : (i + 1) * d ≤ d * d := Nat.mul_le_mul_right d hi
        have h2 : i * d + d ≤ d * d := by simpa [Nat.add_mul, one_mul] using h1
        omega
      refine ⟨((t'bd.setReg h1_len).setReg hi1_len).setReg hci_len,
        by simp [RAMState.setReg, show rI ≠ rCondI by decide],
        by simp [RAMState.setReg, show rD ≠ rCondI by decide, show rD ≠ rI by decide, t'low rD (by decide), trD],
        by simp [RAMState.setReg],
        fun r hr => by
          have h1 : r ≠ rCondI := fun h => by subst h; simp [rCondI] at hr
          have h2 : r ≠ rI := fun h => by subst h; simp [rI] at hr
          simp [RAMState.setReg, h1, h2, t'low r hr, tlow r hr],
        ?_, ?_, by simp [RAMState.setReg, t'inp, tinp], by simp [RAMState.setReg, t'out, tout]⟩
      · exact memAgreeOutside_trans tagree
          (memAgreeOutside_mono hrowAg (Nat.le_add_right baseOut (i * d)) hrow_hi)
      · intro i' j'
        simp only [RAMState.setReg]
        by_cases heq : i'.val = i
        · have hi' : i' = ⟨i, hi⟩ := Fin.ext heq
          subst hi'
          have hlt : i < i + 1 := Nat.lt_succ_self i
          simp only [hlt, ↓reduceIte]
          exact hrowOut j'
        · have hout_row : baseOut + i'.val * d + j'.val < baseOut + i * d ∨
              baseOut + i * d + d ≤ baseOut + i'.val * d + j'.val := by
            rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
            · left
              have h1 : (i'.val + 1) * d ≤ i * d := Nat.mul_le_mul_right d hlt
              have h2 : i'.val * d + d ≤ i * d := by simpa [Nat.add_mul, one_mul] using h1
              have := j'.isLt
              omega
            · right
              have h1 : (i + 1) * d ≤ i'.val * d := Nat.mul_le_mul_right d hgt
              have h2 : i * d + d ≤ i'.val * d := by simpa [Nat.add_mul, one_mul] using h1
              omega
          rw [hrowAg _ hout_row, tmat i' j']
          have hiff : (i'.val < i + 1) ↔ (i'.val < i) := by omega
          simp only [hiff])
    (fun t hI => ⟨hI.1, by simp [hI.2.2.2.1]⟩)
    hs₀_bd hs₀_d
    ⟨(hs₀_bd.setReg (by simp [bitsOfNat])).setReg (by split_ifs <;> simp [bitsOfNat, hB]),
      by simp [RAMState.setReg, show rI ≠ rCondI by decide],
      by simp [RAMState.setReg, show rD ≠ rCondI by decide, show rD ≠ rI by decide, hs₀_d],
      by simp [RAMState.setReg],
      fun r hr => by
        have h1 : r ≠ rCondI := fun h => by subst h; simp [rCondI] at hr
        have h2 : r ≠ rI := fun h => by subst h; simp [rI] at hr
        simp [RAMState.setReg, h1, h2],
      memAgreeOutside_refl _ _ _,
      fun i' j' => by simp [RAMState.setReg, hA i' j'],
      rfl, rfl⟩
  obtain ⟨s', hI', hex⟩ := hloop
  refine ⟨s', hex, hI'.1, fun i j => by simpa [i.isLt] using hI'.2.2.2.2.2.2.1 i j,
    hI'.2.2.2.2.2.1, hI'.2.2.2.2.1, hI'.2.2.2.2.2.2.2.1, hI'.2.2.2.2.2.2.2.2⟩

/-- Bit test via natural division and modulo: `(r / 2^u) % 2 = if r.testBit u then 1 else 0`. -/
lemma nat_div_two_pow_mod_two (r u : ℕ) :
    (r / 2 ^ u) % 2 = if r.testBit u then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hmod : (r / 2 ^ u) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : (r / 2 ^ u) % 2 = 1
  · simp [h]
  · simp [h]; omega

/-- Adding `2^u` when bit `u` is `0` equals XOR with `2^u`. -/
lemma nat_add_two_pow_eq_xor {a u : ℕ} (h : a.testBit u = false) :
    a + 2 ^ u = a ^^^ 2 ^ u := by
  have hbit : (a / 2 ^ u) % 2 = 0 := by
    have := nat_div_two_pow_mod_two a u; rw [h] at this; exact this
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq]
  rcases lt_trichotomy k u with hlt | rfl | hgt
  · have hpow : 2 ^ u = 2 ^ k * 2 ^ (u - k) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have hge1 : 1 ≤ u - k := by omega
    have heven : 2 ∣ 2 ^ (u - k) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hge1
      rw [hm, pow_succ]; exact dvd_mul_left 2 _
    have hdiv : (a + 2 ^ u) / 2 ^ k = a / 2 ^ k + 2 ^ (u - k) := by
      rw [hpow, Nat.add_mul_div_left _ _ (by positivity)]
    have hmod : (a + 2 ^ u) / 2 ^ k % 2 = a / 2 ^ k % 2 := by
      rw [hdiv, Nat.add_mod, Nat.mod_eq_zero_of_dvd heven, add_zero, Nat.mod_mod]
    simp [hmod, ne_of_gt hlt]
  · have hdiv : (a + 2 ^ k) / 2 ^ k = a / 2 ^ k + 1 := by
      have := Nat.add_mul_div_left a 1 (pow_pos (by decide : 0 < 2) k)
      rwa [mul_one] at this
    rw [hdiv, Nat.add_mod, hbit]
    simp
  · have hpow : 2 ^ k = 2 ^ u * 2 ^ (k - u) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
    have hdiv1 : (a + 2 ^ u) / 2 ^ k = (a / 2 ^ u + 1) / 2 ^ (k - u) := by
      rw [hpow, ← Nat.div_div_eq_div_mul]
      congr 1
      have := Nat.add_mul_div_left a 1 (pow_pos (by decide : 0 < 2) u)
      rwa [mul_one] at this
    have hdiv2 : a / 2 ^ k = (a / 2 ^ u) / 2 ^ (k - u) := by
      rw [hpow, ← Nat.div_div_eq_div_mul]
    have hge1 : 1 ≤ k - u := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hge1
    have hstep : (a / 2 ^ u + 1) / 2 = (a / 2 ^ u) / 2 := by omega
    have heq_div : (a / 2 ^ u + 1) / 2 ^ (k - u) = (a / 2 ^ u) / 2 ^ (k - u) := by
      rw [hm, pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hstep]
    simp [hdiv1, hdiv2, heq_div, ne_of_lt hgt]

/-- Subtracting `2^u` when bit `u` is `1` equals XOR with `2^u` (and `2^u ≤ r`). -/
lemma nat_sub_two_pow_eq_xor {r u : ℕ} (h : r.testBit u = true) :
    2 ^ u ≤ r ∧ r - 2 ^ u = r ^^^ 2 ^ u := by
  let a := r ^^^ 2 ^ u
  have ha : a.testBit u = false := by
    simp [a, Nat.testBit_xor, h]
  have hadd : a + 2 ^ u = r := by
    rw [nat_add_two_pow_eq_xor ha]
    simp [a]
  exact ⟨by omega, by omega⟩

/-- Arithmetic formula for XOR with `2^u` using division/modulo. -/
lemma nat_xor_two_pow_eq (r u : ℕ) :
    r ^^^ 2 ^ u = if (r / 2 ^ u) % 2 = 1 then r - 2 ^ u else r + 2 ^ u := by
  rw [nat_div_two_pow_mod_two]
  cases h : r.testBit u
  · simp [(nat_add_two_pow_eq_xor h).symm]
  · simp [(nat_sub_two_pow_eq_xor h).2.symm]

/-- XOR with `2^u` stays below `2^n` when `r < 2^n` and `u < n`. -/
lemma nat_xor_two_pow_lt {r n u : ℕ} (hr : r < 2 ^ n) (hu : u < n) :
    r ^^^ 2 ^ u < 2 ^ n :=
  Nat.xor_lt_two_pow hr (Nat.pow_lt_pow_right (by decide) hu)

/-- Distinct-qubit XOR flips `u` and `v` without colliding with `r`. -/
lemma nat_xor_two_pow_pair_ne {u v : ℕ} (huv : u ≠ v) (r : ℕ) :
    (r ^^^ 2 ^ u) ^^^ 2 ^ v ≠ r := by
  intro heq
  have hbit := congrArg (fun x => x.testBit u) heq
  simp [Nat.testBit_xor, huv.symm] at hbit

/-! ### 6.3. Single-Qubit Pauli Adders (`progAddPauliZ`, `progAddPauliX`, `progAddPauliZX`) -/

/-- Pure matrix update adding `c_int • σZ_u` to `A : IntMat (2 ^ n)`. -/
def intMatAddPauliZ (n u : ℕ) (c_int : ℤ) (A : IntMat (2 ^ n)) : IntMat (2 ^ n) :=
  fun i j => A i j + if i = j then (if i.val.testBit u then -c_int else c_int) else 0

/-- Pure matrix update adding `c_int • σX_u` to `A : IntMat (2 ^ n)`. -/
def intMatAddPauliX (n u : ℕ) (c_int : ℤ) (A : IntMat (2 ^ n)) : IntMat (2 ^ n) :=
  fun i j => A i j + if j.val = i.val ^^^ 2 ^ u then c_int else 0

/-- Pure matrix update adding `c_int • (σZ_u * σX_u)` to `A : IntMat (2 ^ n)`. -/
def intMatAddPauliZX (n u : ℕ) (c_int : ℤ) (A : IntMat (2 ^ n)) : IntMat (2 ^ n) :=
  fun i j => A i j + if j.val = i.val ^^^ 2 ^ u then (if i.val.testBit u then -c_int else c_int) else 0

/-- In-place `RAMProg 28` adding `c_int • σZ_u` (`rD = 2^n`, `rPow = 2^u`, `rBaseOut = baseOut`,
    `rScale = encInt c_int`) in `O(2^n)` steps. -/
def progAddPauliZ : RAMProg 28 :=
  forLoop rI rD rCondI (seqList [
    .setConst rTwo 2,
    .div rI rPow rValB,
    .mod rValB rTwo rValB,
    progCellAddr rBaseOut rI rI,
    .loadArr rAddr rValA,
    .ifNz rValB (progZSub rValA rScale rAcc) (progZAdd rValA rScale rAcc),
    .storeArr rAddr rAcc
  ])

/-- Verified execution of `progAddPauliZ` in `2^n * 35 + 3` steps (`O(d)` steps). -/
theorem progAddPauliZ_execIn {n u baseOut V B M : ℕ} {c_int : ℤ} {A : IntMat (2 ^ n)}
    {s : RAMState 28}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (hdB : (bitsOfNat (2 ^ n)).length ≤ B)
    (hD : s.regs rD = 2 ^ n) (hPow : s.regs rPow = 2 ^ u)
    (hBO : s.regs rBaseOut = baseOut) (hSc : s.regs rScale = encInt c_int)
    (hOB : baseOut + 2 ^ n * 2 ^ n < 2 ^ B) (hOM : baseOut + 2 ^ n * 2 ^ n ≤ M)
    (hA : MatAt s.mem baseOut (2 ^ n) A)
    (hAV : ∀ i j : Fin (2 ^ n), (A i j).natAbs ≤ V)
    (hVB : 2 * (V + c_int.natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      progAddPauliZ.ExecIn s s' (2 ^ n * 35 + 3) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut (2 ^ n) (intMatAddPauliZ n u c_int A) ∧
      MemAgreeOutside s.mem s'.mem baseOut (baseOut + 2 ^ n * 2 ^ n) ∧
      (∀ r : MatReg, r.val < 8 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 4 ≤ 2 ^ B := by calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  refine rowUpdateLoop_execIn _ (2 ^ n) baseOut 31 B M A (intMatAddPauliZ n u c_int A)
    (by omega) hdB hs_bd hD hBO hA ?_
  intro i t tbd tD tBO tI tCI hrowA tlow
  have tPow : t.regs rPow = 2 ^ u := by rw [tlow rPow (by decide)]; exact hPow
  have tSc : t.regs rScale = encInt c_int := by rw [tlow rScale (by decide)]; exact hSc
  let t1 := t.setReg rTwo 2
  let t2 := t1.setReg rValB (i.val / 2 ^ u)
  let t3 := t2.setReg rValB ((i.val / 2 ^ u) % 2)
  have hp1 : (RAMProg.setConst rTwo 2).ExecIn t t1 1 B M := execIn_setConst tbd h2_len
  have bdt1 : t1.Bounded B M := tbd.setReg h2_len
  have hp2 : (RAMProg.div rI rPow rValB).ExecIn t1 t2 1 B M := by
    have h := execIn_div (a := rI) (b := rPow) (dst := rValB) bdt1
    have h1 : t1.regs rI = i.val := by simp [t1, RAMState.setReg, show rI ≠ rTwo by decide, tI]
    have h2 : t1.regs rPow = 2 ^ u := by simp [t1, RAMState.setReg, show rPow ≠ rTwo by decide, tPow]
    rwa [h1, h2] at h
  have bdt2 : t2.Bounded B M := (hp2.choose_spec.2.invariants).2.1
  have hp3 : (RAMProg.mod rValB rTwo rValB).ExecIn t2 t3 1 B M := by
    have h := execIn_mod (a := rValB) (b := rTwo) (dst := rValB) bdt2
    have h1 : t2.regs rValB = i.val / 2 ^ u := by simp [t2, RAMState.setReg]
    have h2 : t2.regs rTwo = 2 := by simp [t2, t1, RAMState.setReg, show rTwo ≠ rValB by decide]
    rwa [h1, h2] at h
  have bdt3 : t3.Bounded B M := (hp3.choose_spec.2.invariants).2.1
  have ht3_low : ∀ r : MatReg, r.val < 8 → t3.regs r = t.regs r := fun r hr => by
    have h1 : r ≠ rValB := fun h => by subst h; simp [rValB] at hr
    have h2 : r ≠ rTwo := fun h => by subst h; simp [rTwo] at hr
    simp [t3, t2, t1, RAMState.setReg, h1, h2]
  have ht3_I : t3.regs rI = i.val := by
    simp [t3, t2, t1, RAMState.setReg, show rI ≠ rValB by decide, show rI ≠ rTwo by decide, tI]
  have ht3_CI : t3.regs rCondI = t.regs rCondI := by
    simp [t3, t2, t1, RAMState.setReg, show rCondI ≠ rValB by decide, show rCondI ≠ rTwo by decide]
  obtain ⟨t4, hp4, bdt4, ht4_addr, ht4_oth, ht4_mem, ht4_in, ht4_out⟩ :=
    progCellAddr_execIn rBaseOut rI rI (by decide) (by decide) (by decide) bdt3
      (by rw [ht3_low rD (by decide), tD]) (by rw [ht3_low rBaseOut (by decide), tBO])
      ht3_I ht3_I i.isLt i.isLt hOB
  have haddr_lt : baseOut + i.val * 2 ^ n + i.val < M :=
    lt_of_lt_of_le (cell_addr_lt i.isLt i.isLt) hOM
  let t5 := t4.setReg rValA (encInt (A i i))
  have hp5 : (RAMProg.loadArr rAddr rValA).ExecIn t4 t5 1 B M := by
    have h := execIn_loadArr (addr := rAddr) (dst := rValA) bdt4
    rw [ht4_addr, ht4_mem] at h
    change (RAMProg.loadArr rAddr rValA).ExecIn t4 (t4.setReg rValA (memRead t.mem _)) 1 B M at h
    rwa [hrowA i] at h
  have bdt5 : t5.Bounded B M := (hp5.choose_spec.2.invariants).2.1
  have ht5_valA : t5.regs rValA = encInt (A i i) := by simp [t5, RAMState.setReg]
  have ht5_sc : t5.regs rScale = encInt c_int := by
    simp [t5, RAMState.setReg, show rScale ≠ rValA by decide, ht4_oth rScale (by decide),
      ht3_low rScale (by decide), tSc]
  have ht5_valB : t5.regs rValB = if i.val.testBit u then 1 else 0 := by
    simp [t5, RAMState.setReg, show rValB ≠ rValA by decide, ht4_oth rValB (by decide),
      t3, nat_div_two_pow_mod_two]
  have ht5_addr : t5.regs rAddr = baseOut + i.val * 2 ^ n + i.val := by
    simp [t5, RAMState.setReg, show rAddr ≠ rValA by decide, ht4_addr]
  have hsumB : 2 * ((A i i).natAbs + c_int.natAbs) + 1 < 2 ^ B := by
    have := hAV i i; omega
  have hbranch : ∃ t6 : RAMState 28,
      (RAMProg.ifNz rValB (progZSub rValA rScale rAcc) (progZAdd rValA rScale rAcc)).ExecIn t5 t6 23 B M ∧
      t6.Bounded B M ∧
      t6.regs rAcc = encInt (A i i + if i.val.testBit u then -c_int else c_int) ∧
      (∀ r : MatReg, r.val < 19 → r ≠ rAcc → t6.regs r = t5.regs r) ∧
      t6.mem = t5.mem ∧ t6.inp = t5.inp ∧ t6.out = t5.out := by
    cases hbit : i.val.testBit u
    · obtain ⟨t6, h6, bd6, hr6, hoth6, hm6, hi6, ho6⟩ :=
        progZAdd_execIn rValA rScale rAcc (by decide) (by decide) (by decide) bdt5 hB ht5_valA ht5_sc hsumB
      refine ⟨t6, (execIn_ifNz_false (by simp [ht5_valB, hbit]) h6).mono (by omega) le_rfl le_rfl,
        bd6, by simpa [hbit] using hr6, hoth6, hm6, hi6, ho6⟩
    · obtain ⟨t6, h6, bd6, hr6, hoth6, hm6, hi6, ho6⟩ :=
        progZSub_execIn rValA rScale rAcc (by decide) (by decide) (by decide) bdt5 hB ht5_valA ht5_sc hsumB
      refine ⟨t6, (execIn_ifNz_true (by simp [ht5_valB, hbit]) h6).mono (by omega) le_rfl le_rfl,
        bd6, by simpa [hbit, sub_eq_add_neg] using hr6, hoth6, hm6, hi6, ho6⟩
  obtain ⟨t6, hp6, bdt6, ht6_acc, ht6_oth, ht6_mem, ht6_in, ht6_out⟩ := hbranch
  have ht6_addr : t6.regs rAddr = baseOut + i.val * 2 ^ n + i.val := by
    rw [ht6_oth rAddr (by decide) (by decide), ht5_addr]
  let t7 : RAMState 28 := { t6 with mem := memWrite t6.mem (baseOut + i.val * 2 ^ n + i.val) (t6.regs rAcc) }
  have hp7 : (RAMProg.storeArr rAddr rAcc).ExecIn t6 t7 1 B M := by
    have h := execIn_storeArr (addr := rAddr) (val := rAcc) bdt6 (by rw [ht6_addr]; exact haddr_lt)
    rwa [ht6_addr] at h
  have bdt7 : t7.Bounded B M := (hp7.choose_spec.2.invariants).2.1
  have ht6_mem_t : t6.mem = t.mem := by rw [ht6_mem]; exact ht4_mem
  refine ⟨t7,
    (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq hp7)))))).mono (by omega) le_rfl le_rfl,
    bdt7, ?_, ?_, ?_, ?_, ?_,
    by dsimp only [t7]; rw [ht6_in]; change t4.inp = t.inp; rw [ht4_in]; rfl,
    by dsimp only [t7]; rw [ht6_out]; change t4.out = t.out; rw [ht4_out]; rfl⟩
  · intro j
    simp only [t7, memRead_memWrite, intMatAddPauliZ]
    by_cases hij : i = j
    · subst hij; simp [ht6_acc]
    · have hne : baseOut + i.val * 2 ^ n + j.val ≠ baseOut + i.val * 2 ^ n + i.val := by
        intro h; exact hij (Fin.ext (by omega))
      simp only [hne, ↓reduceIte, hij, add_zero]
      rw [ht6_mem_t]; exact hrowA j
  · have hlo : baseOut + i.val * 2 ^ n ≤ baseOut + i.val * 2 ^ n + i.val := Nat.le_add_right _ _
    have hhi : baseOut + i.val * 2 ^ n + i.val < baseOut + i.val * 2 ^ n + 2 ^ n :=
      Nat.add_lt_add_left i.isLt _
    simpa [t7, ht6_mem_t] using memAgreeOutside_write t.mem hlo hhi
  · intro r hr
    have h1 : r ≠ rAcc := fun h => by subst h; simp [rAcc] at hr
    have h2 : r ≠ rValA := fun h => by subst h; simp [rValA] at hr
    have h3 : r ≠ rAddr := fun h => by subst h; simp [rAddr] at hr
    simp [t7, ht6_oth r (by omega) h1, t5, RAMState.setReg, h2,
      ht4_oth r h3, ht3_low r hr]
  · simp [t7, ht6_oth rI (by decide) (by decide), t5, RAMState.setReg,
      show rI ≠ rValA by decide, ht4_oth rI (by decide), ht3_I]
  · simp [t7, ht6_oth rCondI (by decide) (by decide), t5, RAMState.setReg,
      show rCondI ≠ rValA by decide, ht4_oth rCondI (by decide), ht3_CI]

/-- In-place `RAMProg 28` adding `c_int • σX_u` (`rD = 2^n`, `rPow = 2^u`, `rBaseOut = baseOut`,
    `rScale = encInt c_int`) in `O(2^n)` steps. -/
def progAddPauliX : RAMProg 28 :=
  forLoop rI rD rCondI (seqList [
    .setConst rTwo 2,
    .div rI rPow rValB,
    .mod rValB rTwo rValB,
    .ifNz rValB (.sub rI rPow rJ) (.add rI rPow rJ),
    progCellAddr rBaseOut rI rJ,
    .loadArr rAddr rValA,
    progZAdd rValA rScale rAcc,
    .storeArr rAddr rAcc
  ])

/-- Verified execution of `progAddPauliX` in `2^n * 33 + 3` steps (`O(d)` steps). -/
theorem progAddPauliX_execIn {n u baseOut V B M : ℕ} {c_int : ℤ} {A : IntMat (2 ^ n)}
    {s : RAMState 28}
    (hu : u < n)
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (hdB : (bitsOfNat (2 ^ n)).length ≤ B)
    (hD : s.regs rD = 2 ^ n) (hPow : s.regs rPow = 2 ^ u)
    (hBO : s.regs rBaseOut = baseOut) (hSc : s.regs rScale = encInt c_int)
    (hOB : baseOut + 2 ^ n * 2 ^ n < 2 ^ B) (hOM : baseOut + 2 ^ n * 2 ^ n ≤ M)
    (hA : MatAt s.mem baseOut (2 ^ n) A)
    (hAV : ∀ i j : Fin (2 ^ n), (A i j).natAbs ≤ V)
    (hVB : 2 * (V + c_int.natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      progAddPauliX.ExecIn s s' (2 ^ n * 33 + 3) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut (2 ^ n) (intMatAddPauliX n u c_int A) ∧
      MemAgreeOutside s.mem s'.mem baseOut (baseOut + 2 ^ n * 2 ^ n) ∧
      (∀ r : MatReg, r.val < 8 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 4 ≤ 2 ^ B := by calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  refine rowUpdateLoop_execIn _ (2 ^ n) baseOut 29 B M A (intMatAddPauliX n u c_int A)
    (by omega) hdB hs_bd hD hBO hA ?_
  intro i t tbd tD tBO tI tCI hrowA tlow
  have tPow : t.regs rPow = 2 ^ u := by rw [tlow rPow (by decide)]; exact hPow
  have tSc : t.regs rScale = encInt c_int := by rw [tlow rScale (by decide)]; exact hSc
  let col : Fin (2 ^ n) := ⟨i.val ^^^ 2 ^ u, nat_xor_two_pow_lt i.isLt hu⟩
  let t1 := t.setReg rTwo 2
  let t2 := t1.setReg rValB (i.val / 2 ^ u)
  let t3 := t2.setReg rValB ((i.val / 2 ^ u) % 2)
  have hp1 : (RAMProg.setConst rTwo 2).ExecIn t t1 1 B M := execIn_setConst tbd h2_len
  have bdt1 : t1.Bounded B M := tbd.setReg h2_len
  have hp2 : (RAMProg.div rI rPow rValB).ExecIn t1 t2 1 B M := by
    have h := execIn_div (a := rI) (b := rPow) (dst := rValB) bdt1
    have h1 : t1.regs rI = i.val := by simp [t1, RAMState.setReg, show rI ≠ rTwo by decide, tI]
    have h2 : t1.regs rPow = 2 ^ u := by simp [t1, RAMState.setReg, show rPow ≠ rTwo by decide, tPow]
    rwa [h1, h2] at h
  have bdt2 : t2.Bounded B M := (hp2.choose_spec.2.invariants).2.1
  have hp3 : (RAMProg.mod rValB rTwo rValB).ExecIn t2 t3 1 B M := by
    have h := execIn_mod (a := rValB) (b := rTwo) (dst := rValB) bdt2
    have h1 : t2.regs rValB = i.val / 2 ^ u := by simp [t2, RAMState.setReg]
    have h2 : t2.regs rTwo = 2 := by simp [t2, t1, RAMState.setReg, show rTwo ≠ rValB by decide]
    rwa [h1, h2] at h
  have bdt3 : t3.Bounded B M := (hp3.choose_spec.2.invariants).2.1
  have ht3_low : ∀ r : MatReg, r.val < 8 → t3.regs r = t.regs r := fun r hr => by
    have h1 : r ≠ rValB := fun h => by subst h; simp [rValB] at hr
    have h2 : r ≠ rTwo := fun h => by subst h; simp [rTwo] at hr
    simp [t3, t2, t1, RAMState.setReg, h1, h2]
  have ht3_I : t3.regs rI = i.val := by
    simp [t3, t2, t1, RAMState.setReg, show rI ≠ rValB by decide, show rI ≠ rTwo by decide, tI]
  have ht3_Pow : t3.regs rPow = 2 ^ u := by rw [ht3_low rPow (by decide), tPow]
  have ht3_valB : t3.regs rValB = if i.val.testBit u then 1 else 0 := by
    simp [t3, RAMState.setReg, nat_div_two_pow_mod_two]
  have hcol_len : (bitsOfNat col.val).length ≤ B :=
    (bitsOfNat_length_mono (le_of_lt col.isLt)).trans hdB
  let t4 := t3.setReg rJ col.val
  have hp4 : (RAMProg.ifNz rValB (.sub rI rPow rJ) (.add rI rPow rJ)).ExecIn t3 t4 2 B M := by
    cases hbit : i.val.testBit u
    · have hadd : i.val + 2 ^ u = col.val := nat_add_two_pow_eq_xor hbit
      have h := execIn_add (a := rI) (b := rPow) (dst := rJ) bdt3 (by rw [ht3_I, ht3_Pow, hadd]; exact hcol_len)
      rw [ht3_I, ht3_Pow, hadd] at h
      exact execIn_ifNz_false (by simp [ht3_valB, hbit]) h
    · have hsub : i.val - 2 ^ u = col.val := (nat_sub_two_pow_eq_xor hbit).2
      have h := execIn_sub (a := rI) (b := rPow) (dst := rJ) bdt3
      rw [ht3_I, ht3_Pow, hsub] at h
      exact execIn_ifNz_true (by simp [ht3_valB, hbit]) h
  have bdt4 : t4.Bounded B M := bdt3.setReg hcol_len
  obtain ⟨t5, hp5, bdt5, ht5_addr, ht5_oth, ht5_mem, ht5_in, ht5_out⟩ :=
    progCellAddr_execIn rBaseOut rI rJ (by decide) (by decide) (by decide) bdt4
      (by simp [t4, RAMState.setReg, show rD ≠ rJ by decide, ht3_low rD (by decide), tD])
      (by simp [t4, RAMState.setReg, show rBaseOut ≠ rJ by decide, ht3_low rBaseOut (by decide), tBO])
      (by simp [t4, RAMState.setReg, show rI ≠ rJ by decide, ht3_I])
      (by simp [t4, RAMState.setReg])
      i.isLt col.isLt hOB
  have haddr_lt : baseOut + i.val * 2 ^ n + col.val < M :=
    lt_of_lt_of_le (cell_addr_lt i.isLt col.isLt) hOM
  let t6 := t5.setReg rValA (encInt (A i col))
  have hp6 : (RAMProg.loadArr rAddr rValA).ExecIn t5 t6 1 B M := by
    have h := execIn_loadArr (addr := rAddr) (dst := rValA) bdt5
    rw [ht5_addr, ht5_mem] at h
    change (RAMProg.loadArr rAddr rValA).ExecIn t5 (t5.setReg rValA (memRead t.mem _)) 1 B M at h
    rwa [hrowA col] at h
  have bdt6 : t6.Bounded B M := (hp6.choose_spec.2.invariants).2.1
  have ht6_valA : t6.regs rValA = encInt (A i col) := by simp [t6, RAMState.setReg]
  have ht6_sc : t6.regs rScale = encInt c_int := by
    simp [t6, RAMState.setReg, show rScale ≠ rValA by decide, ht5_oth rScale (by decide),
      t4, show rScale ≠ rJ by decide, ht3_low rScale (by decide), tSc]
  have ht6_addr : t6.regs rAddr = baseOut + i.val * 2 ^ n + col.val := by
    simp [t6, RAMState.setReg, show rAddr ≠ rValA by decide, ht5_addr]
  obtain ⟨t7, hp7, bdt7, ht7_acc, ht7_oth, ht7_mem, ht7_in, ht7_out⟩ :=
    progZAdd_execIn rValA rScale rAcc (by decide) (by decide) (by decide) bdt6 hB ht6_valA ht6_sc
      (by have := hAV i col; omega)
  have ht7_addr : t7.regs rAddr = baseOut + i.val * 2 ^ n + col.val := by
    rw [ht7_oth rAddr (by decide) (by decide), ht6_addr]
  let t8 : RAMState 28 := { t7 with mem := memWrite t7.mem (baseOut + i.val * 2 ^ n + col.val) (t7.regs rAcc) }
  have hp8 : (RAMProg.storeArr rAddr rAcc).ExecIn t7 t8 1 B M := by
    have h := execIn_storeArr (addr := rAddr) (val := rAcc) bdt7 (by rw [ht7_addr]; exact haddr_lt)
    rwa [ht7_addr] at h
  have bdt8 : t8.Bounded B M := (hp8.choose_spec.2.invariants).2.1
  have ht7_mem_t : t7.mem = t.mem := by rw [ht7_mem]; exact ht5_mem
  refine ⟨t8,
    (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq (hp7.seq hp8))))))).mono (by omega) le_rfl le_rfl,
    bdt8, ?_, ?_, ?_, ?_, ?_,
    by dsimp only [t8]; rw [ht7_in]; change t5.inp = t.inp; rw [ht5_in]; rfl,
    by dsimp only [t8]; rw [ht7_out]; change t5.out = t.out; rw [ht5_out]; rfl⟩
  · intro j
    simp only [t8, memRead_memWrite, intMatAddPauliX]
    by_cases hcj : j.val = i.val ^^^ 2 ^ u
    · have hjc : j = col := Fin.ext hcj
      subst hjc; simp [col, ht7_acc]
    · have hne : baseOut + i.val * 2 ^ n + j.val ≠ baseOut + i.val * 2 ^ n + col.val := by
        intro h; exact hcj (by dsimp [col] at h; omega)
      simp only [hne, ↓reduceIte, hcj, add_zero]
      rw [ht7_mem_t]; exact hrowA j
  · have hlo : baseOut + i.val * 2 ^ n ≤ baseOut + i.val * 2 ^ n + col.val := Nat.le_add_right _ _
    have hhi : baseOut + i.val * 2 ^ n + col.val < baseOut + i.val * 2 ^ n + 2 ^ n :=
      Nat.add_lt_add_left col.isLt _
    simpa [t8, ht7_mem_t] using memAgreeOutside_write t.mem hlo hhi
  · intro r hr
    have h1 : r ≠ rAcc := fun h => by subst h; simp [rAcc] at hr
    have h2 : r ≠ rValA := fun h => by subst h; simp [rValA] at hr
    have h3 : r ≠ rAddr := fun h => by subst h; simp [rAddr] at hr
    have h4 : r ≠ rJ := fun h => by subst h; simp [rJ] at hr
    simp [t8, ht7_oth r (by omega) h1, t6, RAMState.setReg, h2,
      ht5_oth r h3, t4, h4, ht3_low r hr]
  · simp [t8, ht7_oth rI (by decide) (by decide), t6, RAMState.setReg,
      show rI ≠ rValA by decide, ht5_oth rI (by decide), t4, show rI ≠ rJ by decide, ht3_I]
  · simp [t8, ht7_oth rCondI (by decide) (by decide), t6, RAMState.setReg,
      show rCondI ≠ rValA by decide, ht5_oth rCondI (by decide), t4, show rCondI ≠ rJ by decide,
      t3, t2, t1, show rCondI ≠ rValB by decide, show rCondI ≠ rTwo by decide]

/-- In-place `RAMProg 28` adding `c_int • (σZ_u * σX_u)` (`rD = 2^n`, `rPow = 2^u`,
    `rBaseOut = baseOut`, `rScale = encInt c_int`) in `O(2^n)` steps. -/
def progAddPauliZX : RAMProg 28 :=
  forLoop rI rD rCondI (seqList [
    .setConst rTwo 2,
    .div rI rPow rValB,
    .mod rValB rTwo rValB,
    .ifNz rValB (.sub rI rPow rJ) (.add rI rPow rJ),
    progCellAddr rBaseOut rI rJ,
    .loadArr rAddr rValA,
    .ifNz rValB (progZSub rValA rScale rAcc) (progZAdd rValA rScale rAcc),
    .storeArr rAddr rAcc
  ])

/-- Verified execution of `progAddPauliZX` in `2^n * 37 + 3` steps (`O(d)` steps). -/
theorem progAddPauliZX_execIn {n u baseOut V B M : ℕ} {c_int : ℤ} {A : IntMat (2 ^ n)}
    {s : RAMState 28}
    (hu : u < n)
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (hdB : (bitsOfNat (2 ^ n)).length ≤ B)
    (hD : s.regs rD = 2 ^ n) (hPow : s.regs rPow = 2 ^ u)
    (hBO : s.regs rBaseOut = baseOut) (hSc : s.regs rScale = encInt c_int)
    (hOB : baseOut + 2 ^ n * 2 ^ n < 2 ^ B) (hOM : baseOut + 2 ^ n * 2 ^ n ≤ M)
    (hA : MatAt s.mem baseOut (2 ^ n) A)
    (hAV : ∀ i j : Fin (2 ^ n), (A i j).natAbs ≤ V)
    (hVB : 2 * (V + c_int.natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      progAddPauliZX.ExecIn s s' (2 ^ n * 37 + 3) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut (2 ^ n) (intMatAddPauliZX n u c_int A) ∧
      MemAgreeOutside s.mem s'.mem baseOut (baseOut + 2 ^ n * 2 ^ n) ∧
      (∀ r : MatReg, r.val < 8 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 4 ≤ 2 ^ B := by calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  refine rowUpdateLoop_execIn _ (2 ^ n) baseOut 33 B M A (intMatAddPauliZX n u c_int A)
    (by omega) hdB hs_bd hD hBO hA ?_
  intro i t tbd tD tBO tI tCI hrowA tlow
  have tPow : t.regs rPow = 2 ^ u := by rw [tlow rPow (by decide)]; exact hPow
  have tSc : t.regs rScale = encInt c_int := by rw [tlow rScale (by decide)]; exact hSc
  let col : Fin (2 ^ n) := ⟨i.val ^^^ 2 ^ u, nat_xor_two_pow_lt i.isLt hu⟩
  let t1 := t.setReg rTwo 2
  let t2 := t1.setReg rValB (i.val / 2 ^ u)
  let t3 := t2.setReg rValB ((i.val / 2 ^ u) % 2)
  have hp1 : (RAMProg.setConst rTwo 2).ExecIn t t1 1 B M := execIn_setConst tbd h2_len
  have bdt1 : t1.Bounded B M := tbd.setReg h2_len
  have hp2 : (RAMProg.div rI rPow rValB).ExecIn t1 t2 1 B M := by
    have h := execIn_div (a := rI) (b := rPow) (dst := rValB) bdt1
    have h1 : t1.regs rI = i.val := by simp [t1, RAMState.setReg, show rI ≠ rTwo by decide, tI]
    have h2 : t1.regs rPow = 2 ^ u := by simp [t1, RAMState.setReg, show rPow ≠ rTwo by decide, tPow]
    rwa [h1, h2] at h
  have bdt2 : t2.Bounded B M := (hp2.choose_spec.2.invariants).2.1
  have hp3 : (RAMProg.mod rValB rTwo rValB).ExecIn t2 t3 1 B M := by
    have h := execIn_mod (a := rValB) (b := rTwo) (dst := rValB) bdt2
    have h1 : t2.regs rValB = i.val / 2 ^ u := by simp [t2, RAMState.setReg]
    have h2 : t2.regs rTwo = 2 := by simp [t2, t1, RAMState.setReg, show rTwo ≠ rValB by decide]
    rwa [h1, h2] at h
  have bdt3 : t3.Bounded B M := (hp3.choose_spec.2.invariants).2.1
  have ht3_low : ∀ r : MatReg, r.val < 8 → t3.regs r = t.regs r := fun r hr => by
    have h1 : r ≠ rValB := fun h => by subst h; simp [rValB] at hr
    have h2 : r ≠ rTwo := fun h => by subst h; simp [rTwo] at hr
    simp [t3, t2, t1, RAMState.setReg, h1, h2]
  have ht3_I : t3.regs rI = i.val := by
    simp [t3, t2, t1, RAMState.setReg, show rI ≠ rValB by decide, show rI ≠ rTwo by decide, tI]
  have ht3_Pow : t3.regs rPow = 2 ^ u := by rw [ht3_low rPow (by decide), tPow]
  have ht3_valB : t3.regs rValB = if i.val.testBit u then 1 else 0 := by
    simp [t3, RAMState.setReg, nat_div_two_pow_mod_two]
  have hcol_len : (bitsOfNat col.val).length ≤ B :=
    (bitsOfNat_length_mono (le_of_lt col.isLt)).trans hdB
  let t4 := t3.setReg rJ col.val
  have hp4 : (RAMProg.ifNz rValB (.sub rI rPow rJ) (.add rI rPow rJ)).ExecIn t3 t4 2 B M := by
    cases hbit : i.val.testBit u
    · have hadd : i.val + 2 ^ u = col.val := nat_add_two_pow_eq_xor hbit
      have h := execIn_add (a := rI) (b := rPow) (dst := rJ) bdt3 (by rw [ht3_I, ht3_Pow, hadd]; exact hcol_len)
      rw [ht3_I, ht3_Pow, hadd] at h
      exact execIn_ifNz_false (by simp [ht3_valB, hbit]) h
    · have hsub : i.val - 2 ^ u = col.val := (nat_sub_two_pow_eq_xor hbit).2
      have h := execIn_sub (a := rI) (b := rPow) (dst := rJ) bdt3
      rw [ht3_I, ht3_Pow, hsub] at h
      exact execIn_ifNz_true (by simp [ht3_valB, hbit]) h
  have bdt4 : t4.Bounded B M := bdt3.setReg hcol_len
  obtain ⟨t5, hp5, bdt5, ht5_addr, ht5_oth, ht5_mem, ht5_in, ht5_out⟩ :=
    progCellAddr_execIn rBaseOut rI rJ (by decide) (by decide) (by decide) bdt4
      (by simp [t4, RAMState.setReg, show rD ≠ rJ by decide, ht3_low rD (by decide), tD])
      (by simp [t4, RAMState.setReg, show rBaseOut ≠ rJ by decide, ht3_low rBaseOut (by decide), tBO])
      (by simp [t4, RAMState.setReg, show rI ≠ rJ by decide, ht3_I])
      (by simp [t4, RAMState.setReg])
      i.isLt col.isLt hOB
  have haddr_lt : baseOut + i.val * 2 ^ n + col.val < M :=
    lt_of_lt_of_le (cell_addr_lt i.isLt col.isLt) hOM
  let t6 := t5.setReg rValA (encInt (A i col))
  have hp6 : (RAMProg.loadArr rAddr rValA).ExecIn t5 t6 1 B M := by
    have h := execIn_loadArr (addr := rAddr) (dst := rValA) bdt5
    rw [ht5_addr, ht5_mem] at h
    change (RAMProg.loadArr rAddr rValA).ExecIn t5 (t5.setReg rValA (memRead t.mem _)) 1 B M at h
    rwa [hrowA col] at h
  have bdt6 : t6.Bounded B M := (hp6.choose_spec.2.invariants).2.1
  have ht6_valA : t6.regs rValA = encInt (A i col) := by simp [t6, RAMState.setReg]
  have ht6_sc : t6.regs rScale = encInt c_int := by
    simp [t6, RAMState.setReg, show rScale ≠ rValA by decide, ht5_oth rScale (by decide),
      t4, show rScale ≠ rJ by decide, ht3_low rScale (by decide), tSc]
  have ht6_valB : t6.regs rValB = if i.val.testBit u then 1 else 0 := by
    simp [t6, RAMState.setReg, show rValB ≠ rValA by decide, ht5_oth rValB (by decide),
      t4, show rValB ≠ rJ by decide, ht3_valB]
  have ht6_addr : t6.regs rAddr = baseOut + i.val * 2 ^ n + col.val := by
    simp [t6, RAMState.setReg, show rAddr ≠ rValA by decide, ht5_addr]
  have hsumB : 2 * ((A i col).natAbs + c_int.natAbs) + 1 < 2 ^ B := by
    have := hAV i col; omega
  have hbranch : ∃ t7 : RAMState 28,
      (RAMProg.ifNz rValB (progZSub rValA rScale rAcc) (progZAdd rValA rScale rAcc)).ExecIn t6 t7 23 B M ∧
      t7.Bounded B M ∧
      t7.regs rAcc = encInt (A i col + if i.val.testBit u then -c_int else c_int) ∧
      (∀ r : MatReg, r.val < 19 → r ≠ rAcc → t7.regs r = t6.regs r) ∧
      t7.mem = t6.mem ∧ t7.inp = t6.inp ∧ t7.out = t6.out := by
    cases hbit : i.val.testBit u
    · obtain ⟨t7, h7, bd7, hr7, hoth7, hm7, hi7, ho7⟩ :=
        progZAdd_execIn rValA rScale rAcc (by decide) (by decide) (by decide) bdt6 hB ht6_valA ht6_sc hsumB
      refine ⟨t7, (execIn_ifNz_false (by simp [ht6_valB, hbit]) h7).mono (by omega) le_rfl le_rfl,
        bd7, by simpa [hbit] using hr7, hoth7, hm7, hi7, ho7⟩
    · obtain ⟨t7, h7, bd7, hr7, hoth7, hm7, hi7, ho7⟩ :=
        progZSub_execIn rValA rScale rAcc (by decide) (by decide) (by decide) bdt6 hB ht6_valA ht6_sc hsumB
      refine ⟨t7, (execIn_ifNz_true (by simp [ht6_valB, hbit]) h7).mono (by omega) le_rfl le_rfl,
        bd7, by simpa [hbit, sub_eq_add_neg] using hr7, hoth7, hm7, hi7, ho7⟩
  obtain ⟨t7, hp7, bdt7, ht7_acc, ht7_oth, ht7_mem, ht7_in, ht7_out⟩ := hbranch
  have ht7_addr : t7.regs rAddr = baseOut + i.val * 2 ^ n + col.val := by
    rw [ht7_oth rAddr (by decide) (by decide), ht6_addr]
  let t8 : RAMState 28 := { t7 with mem := memWrite t7.mem (baseOut + i.val * 2 ^ n + col.val) (t7.regs rAcc) }
  have hp8 : (RAMProg.storeArr rAddr rAcc).ExecIn t7 t8 1 B M := by
    have h := execIn_storeArr (addr := rAddr) (val := rAcc) bdt7 (by rw [ht7_addr]; exact haddr_lt)
    rwa [ht7_addr] at h
  have bdt8 : t8.Bounded B M := (hp8.choose_spec.2.invariants).2.1
  have ht7_mem_t : t7.mem = t.mem := by rw [ht7_mem]; exact ht5_mem
  refine ⟨t8,
    (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq (hp7.seq hp8))))))).mono (by omega) le_rfl le_rfl,
    bdt8, ?_, ?_, ?_, ?_, ?_,
    by dsimp only [t8]; rw [ht7_in]; change t5.inp = t.inp; rw [ht5_in]; rfl,
    by dsimp only [t8]; rw [ht7_out]; change t5.out = t.out; rw [ht5_out]; rfl⟩
  · intro j
    simp only [t8, memRead_memWrite, intMatAddPauliZX]
    by_cases hcj : j.val = i.val ^^^ 2 ^ u
    · have hjc : j = col := Fin.ext hcj
      subst hjc; simp [col, ht7_acc]
    · have hne : baseOut + i.val * 2 ^ n + j.val ≠ baseOut + i.val * 2 ^ n + col.val := by
        intro h; exact hcj (by dsimp [col] at h; omega)
      simp only [hne, ↓reduceIte, hcj, add_zero]
      rw [ht7_mem_t]; exact hrowA j
  · have hlo : baseOut + i.val * 2 ^ n ≤ baseOut + i.val * 2 ^ n + col.val := Nat.le_add_right _ _
    have hhi : baseOut + i.val * 2 ^ n + col.val < baseOut + i.val * 2 ^ n + 2 ^ n :=
      Nat.add_lt_add_left col.isLt _
    simpa [t8, ht7_mem_t] using memAgreeOutside_write t.mem hlo hhi
  · intro r hr
    have h1 : r ≠ rAcc := fun h => by subst h; simp [rAcc] at hr
    have h2 : r ≠ rValA := fun h => by subst h; simp [rValA] at hr
    have h3 : r ≠ rAddr := fun h => by subst h; simp [rAddr] at hr
    have h4 : r ≠ rJ := fun h => by subst h; simp [rJ] at hr
    simp [t8, ht7_oth r (by omega) h1, t6, RAMState.setReg, h2,
      ht5_oth r h3, t4, h4, ht3_low r hr]
  · simp [t8, ht7_oth rI (by decide) (by decide), t6, RAMState.setReg,
      show rI ≠ rValA by decide, ht5_oth rI (by decide), t4, show rI ≠ rJ by decide, ht3_I]
  · simp [t8, ht7_oth rCondI (by decide) (by decide), t6, RAMState.setReg,
      show rCondI ≠ rValA by decide, ht5_oth rCondI (by decide), t4, show rCondI ≠ rJ by decide,
      t3, t2, t1, show rCondI ≠ rValB by decide, show rCondI ≠ rTwo by decide]

/-! ### 6.4. Heisenberg Bond Adder (`intMatAddHeisBond`, `progAddHeisBond`) -/

/-- Entry `(i, j)` of the integer Heisenberg bond operator `H_{u,v} = σX_u σX_v + σY_u σY_v + σZ_u σZ_v`:
    - diagonal `+1` if `bit(i, u) = bit(i, v)`, else `-1`;
    - off-diagonal `+2` at `j = (i ⊕ 2^u) ⊕ 2^v` when `bit(i, u) ≠ bit(i, v)`. -/
def heisBondEntry (u v i j : ℕ) : ℤ :=
  if i = j then
    if i.testBit u = i.testBit v then 1 else -1
  else if i.testBit u ≠ i.testBit v ∧ j = (i ^^^ 2 ^ u) ^^^ 2 ^ v then
    2
  else 0

/-- Pure matrix update adding `c_int • heisBond(u, v)` to `A : IntMat (2 ^ n)`. -/
def intMatAddHeisBond (n u v : ℕ) (c_int : ℤ) (A : IntMat (2 ^ n)) : IntMat (2 ^ n) :=
  fun i j => A i j + c_int * heisBondEntry u v i.val j.val

/-- In-place `RAMProg 28` adding `c_int • heisBond(u, v)` (`u ≠ v`) to the `2^n × 2^n` matrix at
    `rBaseOut`, with inputs `rD = 2^n`, `rPow = 2^u`, `rBaseA = 2^v`, `rBaseOut = baseOut`,
    `rScale = encInt c_int`, in `O(2^n)` steps. -/
def progAddHeisBond : RAMProg 28 :=
  forLoop rI rD rCondI (seqList [
    .setConst rTwo 2,
    .div rI rPow rK,
    .mod rK rTwo rK,
    .div rI rBaseA rProd,
    .mod rProd rTwo rProd,
    .eq rK rProd rValB,
    .ifNz rValB
      (seqList [
        progCellAddr rBaseOut rI rI,
        .loadArr rAddr rValA,
        progZAdd rValA rScale rAcc,
        .storeArr rAddr rAcc
      ])
      (seqList [
        progCellAddr rBaseOut rI rI,
        .loadArr rAddr rValA,
        progZSub rValA rScale rAcc,
        .storeArr rAddr rAcc,
        .ifNz rK (.sub rI rPow rJ) (.add rI rPow rJ),
        .ifNz rProd (.sub rJ rBaseA rJ) (.add rJ rBaseA rJ),
        progCellAddr rBaseOut rI rJ,
        .loadArr rAddr rValA,
        progZAdd rValA rScale rAcc,
        progZAdd rAcc rScale rAcc,
        .storeArr rAddr rAcc
      ])
  ])

/-- Verified execution of `progAddHeisBond` in `2^n * 84 + 3` steps (`O(d)` steps). -/
theorem progAddHeisBond_execIn {n u v baseOut V B M : ℕ} {c_int : ℤ} {A : IntMat (2 ^ n)}
    {s : RAMState 28}
    (hu : u < n) (hv : v < n) (huv : u ≠ v)
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (hdB : (bitsOfNat (2 ^ n)).length ≤ B)
    (hD : s.regs rD = 2 ^ n) (hPow : s.regs rPow = 2 ^ u) (hBA : s.regs rBaseA = 2 ^ v)
    (hBO : s.regs rBaseOut = baseOut) (hSc : s.regs rScale = encInt c_int)
    (hOB : baseOut + 2 ^ n * 2 ^ n < 2 ^ B) (hOM : baseOut + 2 ^ n * 2 ^ n ≤ M)
    (hA : MatAt s.mem baseOut (2 ^ n) A)
    (hAV : ∀ i j : Fin (2 ^ n), (A i j).natAbs ≤ V)
    (hVB : 2 * (V + 2 * c_int.natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      progAddHeisBond.ExecIn s s' (2 ^ n * 84 + 3) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut (2 ^ n) (intMatAddHeisBond n u v c_int A) ∧
      MemAgreeOutside s.mem s'.mem baseOut (baseOut + 2 ^ n * 2 ^ n) ∧
      (∀ r : MatReg, r.val < 8 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 4 ≤ 2 ^ B := by calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  refine rowUpdateLoop_execIn _ (2 ^ n) baseOut 80 B M A (intMatAddHeisBond n u v c_int A)
    (by omega) hdB hs_bd hD hBO hA ?_
  intro i t tbd tD tBO tI tCI hrowA tlow
  have tPow : t.regs rPow = 2 ^ u := by rw [tlow rPow (by decide)]; exact hPow
  have tBA : t.regs rBaseA = 2 ^ v := by rw [tlow rBaseA (by decide)]; exact hBA
  have tSc : t.regs rScale = encInt c_int := by rw [tlow rScale (by decide)]; exact hSc
  -- Preamble: compute `rK = bit(i, u)`, `rProd = bit(i, v)`, `rValB = (rK == rProd)`
  let t1 := t.setReg rTwo 2
  let t2 := t1.setReg rK (i.val / 2 ^ u)
  let t3 := t2.setReg rK ((i.val / 2 ^ u) % 2)
  let t4 := t3.setReg rProd (i.val / 2 ^ v)
  let t5 := t4.setReg rProd ((i.val / 2 ^ v) % 2)
  let t6 := t5.setReg rValB (if (i.val / 2 ^ u) % 2 = (i.val / 2 ^ v) % 2 then 1 else 0)
  have hp1 : (RAMProg.setConst rTwo 2).ExecIn t t1 1 B M := execIn_setConst tbd h2_len
  have bdt1 : t1.Bounded B M := tbd.setReg h2_len
  have hp2 : (RAMProg.div rI rPow rK).ExecIn t1 t2 1 B M := by
    have h := execIn_div (a := rI) (b := rPow) (dst := rK) bdt1
    have h1 : t1.regs rI = i.val := by simp [t1, RAMState.setReg, show rI ≠ rTwo by decide, tI]
    have h2 : t1.regs rPow = 2 ^ u := by simp [t1, RAMState.setReg, show rPow ≠ rTwo by decide, tPow]
    rwa [h1, h2] at h
  have bdt2 : t2.Bounded B M := (hp2.choose_spec.2.invariants).2.1
  have hp3 : (RAMProg.mod rK rTwo rK).ExecIn t2 t3 1 B M := by
    have h := execIn_mod (a := rK) (b := rTwo) (dst := rK) bdt2
    have h1 : t2.regs rK = i.val / 2 ^ u := by simp [t2, RAMState.setReg]
    have h2 : t2.regs rTwo = 2 := by simp [t2, t1, RAMState.setReg, show rTwo ≠ rK by decide]
    rwa [h1, h2] at h
  have bdt3 : t3.Bounded B M := (hp3.choose_spec.2.invariants).2.1
  have hp4 : (RAMProg.div rI rBaseA rProd).ExecIn t3 t4 1 B M := by
    have h := execIn_div (a := rI) (b := rBaseA) (dst := rProd) bdt3
    have h1 : t3.regs rI = i.val := by
      simp [t3, t2, t1, RAMState.setReg, show rI ≠ rK by decide, show rI ≠ rTwo by decide, tI]
    have h2 : t3.regs rBaseA = 2 ^ v := by
      simp [t3, t2, t1, RAMState.setReg, show rBaseA ≠ rK by decide, show rBaseA ≠ rTwo by decide, tBA]
    rwa [h1, h2] at h
  have bdt4 : t4.Bounded B M := (hp4.choose_spec.2.invariants).2.1
  have hp5 : (RAMProg.mod rProd rTwo rProd).ExecIn t4 t5 1 B M := by
    have h := execIn_mod (a := rProd) (b := rTwo) (dst := rProd) bdt4
    have h1 : t4.regs rProd = i.val / 2 ^ v := by simp [t4, RAMState.setReg]
    have h2 : t4.regs rTwo = 2 := by
      simp [t4, t3, t2, t1, RAMState.setReg, show rTwo ≠ rProd by decide, show rTwo ≠ rK by decide]
    rwa [h1, h2] at h
  have bdt5 : t5.Bounded B M := (hp5.choose_spec.2.invariants).2.1
  have hp6 : (RAMProg.eq rK rProd rValB).ExecIn t5 t6 1 B M := by
    have h := execIn_eq (a := rK) (b := rProd) (dst := rValB) bdt5 (by omega)
    have h1 : t5.regs rK = (i.val / 2 ^ u) % 2 := by
      simp [t5, t4, t3, RAMState.setReg, show rK ≠ rProd by decide]
    have h2 : t5.regs rProd = (i.val / 2 ^ v) % 2 := by simp [t5, RAMState.setReg]
    rwa [h1, h2] at h
  have bdt6 : t6.Bounded B M := (hp6.choose_spec.2.invariants).2.1
  have ht6_low : ∀ r : MatReg, r.val < 8 → t6.regs r = t.regs r := fun r hr => by
    have h1 : r ≠ rValB := fun h => by subst h; simp [rValB] at hr
    have h2 : r ≠ rProd := fun h => by subst h; simp [rProd] at hr
    have h3 : r ≠ rK := fun h => by subst h; simp [rK] at hr
    have h4 : r ≠ rTwo := fun h => by subst h; simp [rTwo] at hr
    simp [t6, t5, t4, t3, t2, t1, RAMState.setReg, h1, h2, h3, h4]
  have ht6_I : t6.regs rI = i.val := by
    simp [t6, t5, t4, t3, t2, t1, RAMState.setReg, show rI ≠ rValB by decide,
      show rI ≠ rProd by decide, show rI ≠ rK by decide, show rI ≠ rTwo by decide, tI]
  have ht6_CI : t6.regs rCondI = t.regs rCondI := by
    simp [t6, t5, t4, t3, t2, t1, RAMState.setReg, show rCondI ≠ rValB by decide,
      show rCondI ≠ rProd by decide, show rCondI ≠ rK by decide, show rCondI ≠ rTwo by decide]
  have ht6_K : t6.regs rK = if i.val.testBit u then 1 else 0 := by
    simp [t6, t5, t4, t3, RAMState.setReg, show rK ≠ rValB by decide, show rK ≠ rProd by decide,
      nat_div_two_pow_mod_two]
  have ht6_Prod : t6.regs rProd = if i.val.testBit v then 1 else 0 := by
    simp [t6, t5, RAMState.setReg, show rProd ≠ rValB by decide, nat_div_two_pow_mod_two]
  have ht6_valB : t6.regs rValB = if i.val.testBit u = i.val.testBit v then 1 else 0 := by
    simp only [t6, RAMState.setReg, Function.update_self, nat_div_two_pow_mod_two]
    cases i.val.testBit u <;> cases i.val.testBit v <;> decide
  have hdiag_lt : baseOut + i.val * 2 ^ n + i.val < M :=
    lt_of_lt_of_le (cell_addr_lt i.isLt i.isLt) hOM
  have hpre : (seqList [.setConst rTwo 2, .div rI rPow rK, .mod rK rTwo rK,
      .div rI rBaseA rProd, .mod rProd rTwo rProd, .eq rK rProd rValB]).ExecIn t t6 6 B M :=
    (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq hp6))))).mono (by omega) le_rfl le_rfl
  by_cases hsame : i.val.testBit u = i.val.testBit v
  · -- Branch 1: `bit(i, u) = bit(i, v)` → add `+c_int` to `(i, i)` only
    obtain ⟨u1, hu1, bdu1, hu1_addr, hu1_oth, hu1_mem, hu1_in, hu1_out⟩ :=
      progCellAddr_execIn rBaseOut rI rI (by decide) (by decide) (by decide) bdt6
        (by rw [ht6_low rD (by decide), tD]) (by rw [ht6_low rBaseOut (by decide), tBO])
        ht6_I ht6_I i.isLt i.isLt hOB
    let u2 := u1.setReg rValA (encInt (A i i))
    have hu2 : (RAMProg.loadArr rAddr rValA).ExecIn u1 u2 1 B M := by
      have h := execIn_loadArr (addr := rAddr) (dst := rValA) bdu1
      rw [hu1_addr, hu1_mem] at h
      change (RAMProg.loadArr rAddr rValA).ExecIn u1 (u1.setReg rValA (memRead t.mem _)) 1 B M at h
      rwa [hrowA i] at h
    have bdu2 : u2.Bounded B M := (hu2.choose_spec.2.invariants).2.1
    obtain ⟨u3, hu3, bdu3, hu3_acc, hu3_oth, hu3_mem, hu3_in, hu3_out⟩ :=
      progZAdd_execIn rValA rScale rAcc (by decide) (by decide) (by decide) (x := A i i) (y := c_int) bdu2 hB
        (by simp [u2, RAMState.setReg])
        (by simp [u2, RAMState.setReg, show rScale ≠ rValA by decide, hu1_oth rScale (by decide),
              ht6_low rScale (by decide), tSc])
        (by have := hAV i i; omega)
    have hu3_addr : u3.regs rAddr = baseOut + i.val * 2 ^ n + i.val := by
      rw [hu3_oth rAddr (by decide) (by decide)]
      simp [u2, RAMState.setReg, show rAddr ≠ rValA by decide, hu1_addr]
    let u4 : RAMState 28 := { u3 with mem := memWrite u3.mem (baseOut + i.val * 2 ^ n + i.val) (u3.regs rAcc) }
    have hu4 : (RAMProg.storeArr rAddr rAcc).ExecIn u3 u4 1 B M := by
      have h := execIn_storeArr (addr := rAddr) (val := rAcc) bdu3 (by rw [hu3_addr]; exact hdiag_lt)
      rwa [hu3_addr] at h
    have bdu4 : u4.Bounded B M := (hu4.choose_spec.2.invariants).2.1
    have hif := execIn_ifNz_true (cond := rValB) (els := seqList [
        progCellAddr rBaseOut rI rI, .loadArr rAddr rValA, progZSub rValA rScale rAcc,
        .storeArr rAddr rAcc, .ifNz rK (.sub rI rPow rJ) (.add rI rPow rJ),
        .ifNz rProd (.sub rJ rBaseA rJ) (.add rJ rBaseA rJ),
        progCellAddr rBaseOut rI rJ, .loadArr rAddr rValA,
        progZAdd rValA rScale rAcc, progZAdd rAcc rScale rAcc, .storeArr rAddr rAcc])
      (by simp [ht6_valB, hsame]) (hu1.seq (hu2.seq (hu3.seq hu4)))
    have hu3_mem_t : u3.mem = t.mem := by rw [hu3_mem]; exact hu1_mem
    refine ⟨u4,
      (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq hif)))))).mono (by omega) le_rfl le_rfl,
      bdu4, ?_, ?_, ?_, ?_, ?_,
      by dsimp only [u4]; rw [hu3_in]; change u1.inp = t.inp; rw [hu1_in]; rfl,
      by dsimp only [u4]; rw [hu3_out]; change u1.out = t.out; rw [hu1_out]; rfl⟩
    · intro j
      simp only [u4, memRead_memWrite, intMatAddHeisBond, heisBondEntry]
      by_cases hij : i = j
      · subst hij; simp [hsame, hu3_acc]
      · have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have hne : baseOut + i.val * 2 ^ n + j.val ≠ baseOut + i.val * 2 ^ n + i.val := by omega
        simp only [hne, ↓reduceIte, hij_val, hsame, ne_eq, not_true_eq_false, false_and, mul_zero, add_zero]
        rw [hu3_mem_t]; exact hrowA j
    · simpa [u4, hu3_mem_t] using
        memAgreeOutside_write t.mem (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)
    · intro r hr
      have h1 : r ≠ rAcc := fun h => by subst h; simp [rAcc] at hr
      have h2 : r ≠ rValA := fun h => by subst h; simp [rValA] at hr
      have h3 : r ≠ rAddr := fun h => by subst h; simp [rAddr] at hr
      simp [u4, hu3_oth r (by omega) h1, u2, RAMState.setReg, h2,
        hu1_oth r h3, ht6_low r hr]
    · simp [u4, hu3_oth rI (by decide) (by decide), u2, RAMState.setReg,
        show rI ≠ rValA by decide, hu1_oth rI (by decide), ht6_I]
    · simp [u4, hu3_oth rCondI (by decide) (by decide), u2, RAMState.setReg,
        show rCondI ≠ rValA by decide, hu1_oth rCondI (by decide), ht6_CI]
  · -- Branch 2: `bit(i, u) ≠ bit(i, v)` → add `-c_int` to `(i, i)` AND `+2*c_int` to `(i, col)`
    let iFlipU : ℕ := i.val ^^^ 2 ^ u
    have hiFlipU_lt : iFlipU < 2 ^ n := nat_xor_two_pow_lt i.isLt hu
    let col : Fin (2 ^ n) := ⟨iFlipU ^^^ 2 ^ v, nat_xor_two_pow_lt hiFlipU_lt hv⟩
    have hcol_ne_i : col.val ≠ i.val := nat_xor_two_pow_pair_ne huv i.val
    -- 2a. Diagonal update `(i, i) += -c_int`
    obtain ⟨v1, hv1, bdv1, hv1_addr, hv1_oth, hv1_mem, hv1_in, hv1_out⟩ :=
      progCellAddr_execIn rBaseOut rI rI (by decide) (by decide) (by decide) bdt6
        (by rw [ht6_low rD (by decide), tD]) (by rw [ht6_low rBaseOut (by decide), tBO])
        ht6_I ht6_I i.isLt i.isLt hOB
    let v2 := v1.setReg rValA (encInt (A i i))
    have hv2 : (RAMProg.loadArr rAddr rValA).ExecIn v1 v2 1 B M := by
      have h := execIn_loadArr (addr := rAddr) (dst := rValA) bdv1
      rw [hv1_addr, hv1_mem] at h
      change (RAMProg.loadArr rAddr rValA).ExecIn v1 (v1.setReg rValA (memRead t.mem _)) 1 B M at h
      rwa [hrowA i] at h
    have bdv2 : v2.Bounded B M := (hv2.choose_spec.2.invariants).2.1
    obtain ⟨v3, hv3, bdv3, hv3_acc, hv3_oth, hv3_mem, hv3_in, hv3_out⟩ :=
      progZSub_execIn rValA rScale rAcc (by decide) (by decide) (by decide) (x := A i i) (y := c_int) bdv2 hB
        (by simp [v2, RAMState.setReg])
        (by simp [v2, RAMState.setReg, show rScale ≠ rValA by decide, hv1_oth rScale (by decide),
              ht6_low rScale (by decide), tSc])
        (by have := hAV i i; omega)
    have hv3_addr : v3.regs rAddr = baseOut + i.val * 2 ^ n + i.val := by
      rw [hv3_oth rAddr (by decide) (by decide)]
      simp [v2, RAMState.setReg, show rAddr ≠ rValA by decide, hv1_addr]
    let v4 : RAMState 28 := { v3 with mem := memWrite v3.mem (baseOut + i.val * 2 ^ n + i.val) (v3.regs rAcc) }
    have hv4 : (RAMProg.storeArr rAddr rAcc).ExecIn v3 v4 1 B M := by
      have h := execIn_storeArr (addr := rAddr) (val := rAcc) bdv3 (by rw [hv3_addr]; exact hdiag_lt)
      rwa [hv3_addr] at h
    have bdv4 : v4.Bounded B M := (hv4.choose_spec.2.invariants).2.1
    have hv4_mem_eq : v4.mem = memWrite t.mem (baseOut + i.val * 2 ^ n + i.val) (encInt (A i i - c_int)) := by
      dsimp only [v4]; rw [hv3_acc, hv3_mem]; change memWrite v1.mem _ _ = _; rw [hv1_mem]; rfl
    have hv4_reg : ∀ r : MatReg, r.val < 19 → r ≠ rAcc → r ≠ rValA → r ≠ rAddr →
        v4.regs r = t6.regs r := fun r hr h1 h2 h3 => by
      simp [v4, hv3_oth r hr h1, v2, RAMState.setReg, h2, hv1_oth r h3]
    -- 2b. Compute `rJ := (i ^^^ 2^u) ^^^ 2^v = col.val`
    have hiFlipU_len : (bitsOfNat iFlipU).length ≤ B :=
      (bitsOfNat_length_mono (le_of_lt hiFlipU_lt)).trans hdB
    have hcol_len : (bitsOfNat col.val).length ≤ B :=
      (bitsOfNat_length_mono (le_of_lt col.isLt)).trans hdB
    let v5 := v4.setReg rJ iFlipU
    have hv5 : (RAMProg.ifNz rK (.sub rI rPow rJ) (.add rI rPow rJ)).ExecIn v4 v5 2 B M := by
      have hK : v4.regs rK = if i.val.testBit u then 1 else 0 := by
        rw [hv4_reg rK (by decide) (by decide) (by decide) (by decide), ht6_K]
      have hI : v4.regs rI = i.val := by
        rw [hv4_reg rI (by decide) (by decide) (by decide) (by decide), ht6_I]
      have hP : v4.regs rPow = 2 ^ u := by
        rw [hv4_reg rPow (by decide) (by decide) (by decide) (by decide), ht6_low rPow (by decide), tPow]
      cases hbit : i.val.testBit u
      · have hadd : i.val + 2 ^ u = iFlipU := nat_add_two_pow_eq_xor hbit
        have h := execIn_add (a := rI) (b := rPow) (dst := rJ) bdv4 (by rw [hI, hP, hadd]; exact hiFlipU_len)
        rw [hI, hP, hadd] at h
        exact execIn_ifNz_false (by simp [hK, hbit]) h
      · have hsub : i.val - 2 ^ u = iFlipU := (nat_sub_two_pow_eq_xor hbit).2
        have h := execIn_sub (a := rI) (b := rPow) (dst := rJ) bdv4
        rw [hI, hP, hsub] at h
        exact execIn_ifNz_true (by simp [hK, hbit]) h
    have bdv5 : v5.Bounded B M := bdv4.setReg hiFlipU_len
    let v6 := v5.setReg rJ col.val
    have hv6 : (RAMProg.ifNz rProd (.sub rJ rBaseA rJ) (.add rJ rBaseA rJ)).ExecIn v5 v6 2 B M := by
      have hProd : v5.regs rProd = if i.val.testBit v then 1 else 0 := by
        simp [v5, RAMState.setReg, show rProd ≠ rJ by decide,
          hv4_reg rProd (by decide) (by decide) (by decide) (by decide), ht6_Prod]
      have hJ : v5.regs rJ = iFlipU := by simp [v5, RAMState.setReg]
      have hB_reg : v5.regs rBaseA = 2 ^ v := by
        simp [v5, RAMState.setReg, show rBaseA ≠ rJ by decide,
          hv4_reg rBaseA (by decide) (by decide) (by decide) (by decide), ht6_low rBaseA (by decide), tBA]
      have hbit_eq : iFlipU.testBit v = i.val.testBit v := by
        simp [iFlipU, Nat.testBit_xor, huv]
      cases hbit : i.val.testBit v
      · have hbit' : iFlipU.testBit v = false := by rw [hbit_eq, hbit]
        have hadd : iFlipU + 2 ^ v = col.val := nat_add_two_pow_eq_xor hbit'
        have h := execIn_add (a := rJ) (b := rBaseA) (dst := rJ) bdv5 (by rw [hJ, hB_reg, hadd]; exact hcol_len)
        rw [hJ, hB_reg, hadd] at h
        exact execIn_ifNz_false (by simp [hProd, hbit]) h
      · have hbit' : iFlipU.testBit v = true := by rw [hbit_eq, hbit]
        have hsub : iFlipU - 2 ^ v = col.val := (nat_sub_two_pow_eq_xor hbit').2
        have h := execIn_sub (a := rJ) (b := rBaseA) (dst := rJ) bdv5
        rw [hJ, hB_reg, hsub] at h
        exact execIn_ifNz_true (by simp [hProd, hbit]) h
    have bdv6 : v6.Bounded B M := bdv5.setReg hcol_len
    -- 2c. Off-diagonal update `(i, col) += 2 * c_int`
    obtain ⟨v7, hv7, bdv7, hv7_addr, hv7_oth, hv7_mem, hv7_in, hv7_out⟩ :=
      progCellAddr_execIn rBaseOut rI rJ (by decide) (by decide) (by decide) bdv6
        (by simp [v6, v5, RAMState.setReg, show rD ≠ rJ by decide,
              hv4_reg rD (by decide) (by decide) (by decide) (by decide), ht6_low rD (by decide), tD])
        (by simp [v6, v5, RAMState.setReg, show rBaseOut ≠ rJ by decide,
              hv4_reg rBaseOut (by decide) (by decide) (by decide) (by decide), ht6_low rBaseOut (by decide), tBO])
        (by simp [v6, v5, RAMState.setReg, show rI ≠ rJ by decide,
              hv4_reg rI (by decide) (by decide) (by decide) (by decide), ht6_I])
        (by simp [v6, RAMState.setReg])
        i.isLt col.isLt hOB
    have hoff_lt : baseOut + i.val * 2 ^ n + col.val < M :=
      lt_of_lt_of_le (cell_addr_lt i.isLt col.isLt) hOM
    have hread_col : memRead v7.mem (baseOut + i.val * 2 ^ n + col.val) = encInt (A i col) := by
      rw [hv7_mem]
      change memRead v4.mem _ = _
      rw [hv4_mem_eq, memRead_memWrite]
      have hne : baseOut + i.val * 2 ^ n + col.val ≠ baseOut + i.val * 2 ^ n + i.val := by omega
      simp only [hne, ↓reduceIte]
      exact hrowA col
    let v8 := v7.setReg rValA (encInt (A i col))
    have hv8 : (RAMProg.loadArr rAddr rValA).ExecIn v7 v8 1 B M := by
      have h := execIn_loadArr (addr := rAddr) (dst := rValA) bdv7
      rw [hv7_addr, hread_col] at h; exact h
    have bdv8 : v8.Bounded B M := (hv8.choose_spec.2.invariants).2.1
    have hv8_sc : v8.regs rScale = encInt c_int := by
      simp [v8, RAMState.setReg, show rScale ≠ rValA by decide, hv7_oth rScale (by decide),
        v6, v5, show rScale ≠ rJ by decide,
        hv4_reg rScale (by decide) (by decide) (by decide) (by decide), ht6_low rScale (by decide), tSc]
    obtain ⟨v9, hv9, bdv9, hv9_acc, hv9_oth, hv9_mem, hv9_in, hv9_out⟩ :=
      progZAdd_execIn rValA rScale rAcc (by decide) (by decide) (by decide) (x := A i col) (y := c_int) bdv8 hB
        (by simp [v8, RAMState.setReg]) hv8_sc (by have := hAV i col; omega)
    have hv9_sc : v9.regs rScale = encInt c_int := by
      rw [hv9_oth rScale (by decide) (by decide), hv8_sc]
    have hsum2B : 2 * ((A i col + c_int).natAbs + c_int.natAbs) + 1 < 2 ^ B := by
      have h1 : (A i col + c_int).natAbs ≤ (A i col).natAbs + c_int.natAbs := Int.natAbs_add_le _ _
      have h2 := hAV i col
      omega
    obtain ⟨v10, hv10, bdv10, hv10_acc, hv10_oth, hv10_mem, hv10_in, hv10_out⟩ :=
      progZAdd_execIn rAcc rScale rAcc (by decide) (by decide) (by decide) bdv9 hB
        hv9_acc hv9_sc hsum2B
    have hv10_addr : v10.regs rAddr = baseOut + i.val * 2 ^ n + col.val := by
      rw [hv10_oth rAddr (by decide) (by decide), hv9_oth rAddr (by decide) (by decide)]
      simp [v8, RAMState.setReg, show rAddr ≠ rValA by decide, hv7_addr]
    let v11 : RAMState 28 := { v10 with mem := memWrite v10.mem (baseOut + i.val * 2 ^ n + col.val) (v10.regs rAcc) }
    have hv11 : (RAMProg.storeArr rAddr rAcc).ExecIn v10 v11 1 B M := by
      have h := execIn_storeArr (addr := rAddr) (val := rAcc) bdv10 (by rw [hv10_addr]; exact hoff_lt)
      rwa [hv10_addr] at h
    have bdv11 : v11.Bounded B M := (hv11.choose_spec.2.invariants).2.1
    have hv10_mem_eq : v10.mem = v4.mem := by
      rw [hv10_mem, hv9_mem]; change v7.mem = v4.mem; exact hv7_mem
    have hif := execIn_ifNz_false (cond := rValB)
      (thn := seqList [progCellAddr rBaseOut rI rI, .loadArr rAddr rValA,
        progZAdd rValA rScale rAcc, .storeArr rAddr rAcc])
      (by simp [ht6_valB, hsame])
      (hv1.seq (hv2.seq (hv3.seq (hv4.seq (hv5.seq (hv6.seq (hv7.seq (hv8.seq (hv9.seq (hv10.seq hv11))))))))))
    refine ⟨v11,
      (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq hif)))))).mono (by omega) le_rfl le_rfl,
      bdv11, ?_, ?_, ?_, ?_, ?_,
      by dsimp only [v11]; rw [hv10_in, hv9_in]; change v7.inp = t.inp; rw [hv7_in]
         change v4.inp = t.inp; dsimp only [v4]; rw [hv3_in]; change v1.inp = t.inp; rw [hv1_in]; rfl,
      by dsimp only [v11]; rw [hv10_out, hv9_out]; change v7.out = t.out; rw [hv7_out]
         change v4.out = t.out; dsimp only [v4]; rw [hv3_out]; change v1.out = t.out; rw [hv1_out]; rfl⟩
    · intro j
      simp only [v11, hv10_mem_eq, hv4_mem_eq, memRead_memWrite,
        intMatAddHeisBond, heisBondEntry]
      by_cases hjcol : j.val = col.val
      · have hjc : j = col := Fin.ext hjcol
        subst hjc
        have hne : i.val ≠ col.val := hcol_ne_i.symm
        simp only [↓reduceIte, hne, hsame, ne_eq, not_false_eq_true, true_and, hv10_acc]
        dsimp only [col, iFlipU]
        simp only [↓reduceIte]
        congr 1; ring
      · have hne1 : baseOut + i.val * 2 ^ n + j.val ≠ baseOut + i.val * 2 ^ n + col.val := by omega
        simp only [hne1, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, hsame]; congr 1; ring
        · have hij_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
          have hne2 : baseOut + i.val * 2 ^ n + j.val ≠ baseOut + i.val * 2 ^ n + i.val := by omega
          simp only [hne2, ↓reduceIte, hij_val, show j.val ≠ (i.val ^^^ 2 ^ u) ^^^ 2 ^ v from hjcol,
            and_false, mul_zero, add_zero]
          exact hrowA j
    · have hag1 : MemAgreeOutside t.mem v4.mem (baseOut + i.val * 2 ^ n) (baseOut + i.val * 2 ^ n + 2 ^ n) := by
        rw [hv4_mem_eq]
        exact memAgreeOutside_write t.mem (Nat.le_add_right _ _) (Nat.add_lt_add_left i.isLt _)
      have hag2 : MemAgreeOutside v4.mem v11.mem (baseOut + i.val * 2 ^ n) (baseOut + i.val * 2 ^ n + 2 ^ n) := by
        simp only [v11, hv10_mem_eq]
        exact memAgreeOutside_write v4.mem (Nat.le_add_right _ _) (Nat.add_lt_add_left col.isLt _)
      exact memAgreeOutside_trans hag1 hag2
    · intro r hr
      have h1 : r ≠ rAcc := fun h => by subst h; simp [rAcc] at hr
      have h2 : r ≠ rValA := fun h => by subst h; simp [rValA] at hr
      have h3 : r ≠ rAddr := fun h => by subst h; simp [rAddr] at hr
      have h4 : r ≠ rJ := fun h => by subst h; simp [rJ] at hr
      simp [v11, hv10_oth r (by omega) h1, hv9_oth r (by omega) h1,
        v8, RAMState.setReg, h2, hv7_oth r h3, v6, v5, h4,
        hv4_reg r (by omega) h1 h2 h3, ht6_low r hr]
    · simp [v11, hv10_oth rI (by decide) (by decide), hv9_oth rI (by decide) (by decide),
        v8, RAMState.setReg, show rI ≠ rValA by decide, hv7_oth rI (by decide),
        v6, v5, show rI ≠ rJ by decide,
        hv4_reg rI (by decide) (by decide) (by decide) (by decide), ht6_I]
    · simp [v11, hv10_oth rCondI (by decide) (by decide), hv9_oth rCondI (by decide) (by decide),
        v8, RAMState.setReg, show rCondI ≠ rValA by decide, hv7_oth rCondI (by decide),
        v6, v5, show rCondI ≠ rJ by decide,
        hv4_reg rCondI (by decide) (by decide) (by decide) (by decide), ht6_CI]

/-! ### 6.5. Total Diagonal Z Adder (`intMatAddDiagZ`, `progAddDiagZ`) -/

/-- Pure matrix update adding `c_int • (∑_{u < n} σZ_u)` to `A : IntMat (2 ^ n)`. -/
def intMatAddDiagZ (n : ℕ) (c_int : ℤ) (A : IntMat (2 ^ n)) : IntMat (2 ^ n) :=
  fun i j =>
    A i j + if i = j then
      (Finset.range n).sum (fun u => if i.val.testBit u then -c_int else c_int)
    else 0

/-- Partial sum up to `k` qubits for `intMatAddDiagZ`. -/
private def intMatAddDiagZPartial (n k : ℕ) (c_int : ℤ) (A : IntMat (2 ^ n)) : IntMat (2 ^ n) :=
  fun i j =>
    A i j + if i = j then
      (Finset.range k).sum (fun u => if i.val.testBit u then -c_int else c_int)
    else 0

private lemma intMatAddDiagZPartial_zero (n : ℕ) (c_int : ℤ) (A : IntMat (2 ^ n)) :
    intMatAddDiagZPartial n 0 c_int A = A := by
  funext i j; simp [intMatAddDiagZPartial]

private lemma intMatAddDiagZPartial_succ (n k : ℕ) (c_int : ℤ) (A : IntMat (2 ^ n)) :
    intMatAddPauliZ n k c_int (intMatAddDiagZPartial n k c_int A) =
      intMatAddDiagZPartial n (k + 1) c_int A := by
  funext i j
  simp only [intMatAddPauliZ, intMatAddDiagZPartial, Finset.sum_range_succ]
  split_ifs <;> ring

private lemma le_28_31 : 28 ≤ 31 := by decide

/-- In-place `RAMProg 31` adding `c_int • (∑_{u < n} σZ_u)` to the `2^n × 2^n` matrix at
    `emb28 rBaseOut`, with inputs `emb28 rD = 2^n`, `emb28 rBaseOut = baseOut`,
    `emb28 rScale = encInt c_int`, `rIterBound = n`, in `O(n * 2^n)` steps. -/
def progAddDiagZ : RAMProg 31 :=
  seqList [
    .setConst (emb28 rPow) 1,
    forLoop rIterIdx rIterBound rIterCond (seqList [
      mapRegs emb28 progAddPauliZ,
      .setConst (emb28 rTwo) 2,
      .mul (emb28 rPow) (emb28 rTwo) (emb28 rPow)
    ])
  ]

/-- Verified execution of `progAddDiagZ` in `n * (2^n * 35 + 9) + 4` steps (`O(n * d)` steps). -/
theorem progAddDiagZ_execIn {n baseOut V B M : ℕ} {c_int : ℤ} {A : IntMat (2 ^ n)}
    {s : RAMState 31}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (hdB : (bitsOfNat (2 ^ n)).length ≤ B)
    (hD : s.regs (emb28 rD) = 2 ^ n) (hBO : s.regs (emb28 rBaseOut) = baseOut)
    (hSc : s.regs (emb28 rScale) = encInt c_int) (hN : s.regs rIterBound = n)
    (hOB : baseOut + 2 ^ n * 2 ^ n < 2 ^ B) (hOM : baseOut + 2 ^ n * 2 ^ n ≤ M)
    (hA : MatAt s.mem baseOut (2 ^ n) A)
    (hAV : ∀ i j : Fin (2 ^ n), (A i j).natAbs ≤ V)
    (hVB : 2 * (V + n * c_int.natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 31,
      progAddDiagZ.ExecIn s s' (n * (2 ^ n * 35 + 9) + 4) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut (2 ^ n) (intMatAddDiagZ n c_int A) ∧
      MemAgreeOutside s.mem s'.mem baseOut (baseOut + 2 ^ n * 2 ^ n) ∧
      s'.regs (emb28 rD) = 2 ^ n ∧
      s'.regs (emb28 rBaseOut) = baseOut ∧
      s'.regs (emb28 rScale) = encInt c_int ∧
      s'.regs rIterBound = n ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  have h1_len : (bitsOfNat 1).length ≤ B := by simp [bitsOfNat]; omega
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 4 ≤ 2 ^ B := by calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  have hn_le_2n : n ≤ 2 ^ n := le_of_lt Nat.lt_two_pow_self
  have hnB : (bitsOfNat n).length ≤ B := (bitsOfNat_length_mono hn_le_2n).trans hdB
  let s1 := s.setReg (emb28 rPow) 1
  have hp1 : (RAMProg.setConst (emb28 rPow) 1).ExecIn s s1 1 B M := execIn_setConst hs_bd h1_len
  have bds1 : s1.Bounded B M := hs_bd.setReg h1_len
  let Inv : ℕ → RAMState 31 → Prop := fun k t =>
    t.Bounded B M ∧ t.regs rIterIdx = k ∧ t.regs rIterBound = n ∧
    t.regs rIterCond = (if k < n then 1 else 0) ∧
    t.regs (emb28 rD) = 2 ^ n ∧ t.regs (emb28 rPow) = 2 ^ k ∧
    t.regs (emb28 rBaseOut) = baseOut ∧ t.regs (emb28 rScale) = encInt c_int ∧
    MatAt t.mem baseOut (2 ^ n) (intMatAddDiagZPartial n k c_int A) ∧
    MemAgreeOutside s.mem t.mem baseOut (baseOut + 2 ^ n * 2 ^ n) ∧
    t.inp = s.inp ∧ t.out = s.out
  have hloop := forLoop_execIn rIterIdx rIterBound rIterCond (by decide) (by decide) (by decide)
    (seqList [mapRegs emb28 progAddPauliZ, .setConst (emb28 rTwo) 2,
      .mul (emb28 rPow) (emb28 rTwo) (emb28 rPow)])
    n (2 ^ n * 35 + 5) B M (by omega) hnB Inv
    (by
      intro k hk t hI
      obtain ⟨tbd, trIdx, trN, trCond, trD, trPow, trBO, trSc, trMat, trAg, trIn, trOut⟩ := hI
      have trCond1 : t.regs rIterCond = 1 := by simp [trCond, hk]
      refine ⟨tbd, trIdx, trN, trCond1, ?_⟩
      have hAVk : ∀ i j : Fin (2 ^ n),
          (intMatAddDiagZPartial n k c_int A i j).natAbs ≤ V + k * c_int.natAbs := by
        intro i j
        dsimp only [intMatAddDiagZPartial]
        have hsum : ((Finset.range k).sum (fun u => if i.val.testBit u then -c_int else c_int)).natAbs ≤
            k * c_int.natAbs := by
          calc _ ≤ (Finset.range k).sum (fun u => (if i.val.testBit u then -c_int else c_int).natAbs) :=
                natAbs_finset_sum_le _ _
            _ = (Finset.range k).sum (fun _ => c_int.natAbs) := by
                refine Finset.sum_congr rfl fun u _ => ?_; split_ifs <;> simp
            _ = k * c_int.natAbs := by simp
        calc (A i j + _).natAbs ≤ (A i j).natAbs + _ := Int.natAbs_add_le _ _
          _ ≤ V + k * c_int.natAbs := by
              have := hAV i j; split_ifs <;> omega
      have hVBk : 2 * (V + k * c_int.natAbs + c_int.natAbs) + 1 < 2 ^ B := by
        have hk1 : k + 1 ≤ n := hk
        have hmul : (k + 1) * c_int.natAbs ≤ n * c_int.natAbs := Nat.mul_le_mul_right _ hk1
        have : k * c_int.natAbs + c_int.natAbs ≤ n * c_int.natAbs := by
          simpa [Nat.add_mul, one_mul] using hmul
        omega
      obtain ⟨m1_, hm1_ex, bdm1_, hm1_mat, hm1_ag, hm1_low, hm1_in, hm1_out⟩ :=
        progAddPauliZ_execIn (s := projCast le_28_31 t) (u := k) (V := V + k * c_int.natAbs)
          (projCast_bounded _ tbd) hB hdB trD trPow trBO trSc hOB hOM trMat hAVk hVBk
      obtain ⟨t1, ht1_ex, bdt1, ht1_inR, ht1_outR, ht1_mem, ht1_in, ht1_out⟩ :=
        mapRegs_execIn_cast_ex le_28_31 tbd bdm1_ hm1_ex
      have ht1_D : t1.regs (emb28 rD) = 2 ^ n := by
        change t1.regs (embCast le_28_31 rD) = _; rw [ht1_inR, hm1_low rD (by decide)]; exact trD
      have ht1_Pow : t1.regs (emb28 rPow) = 2 ^ k := by
        change t1.regs (embCast le_28_31 rPow) = _; rw [ht1_inR, hm1_low rPow (by decide)]; exact trPow
      have ht1_BO : t1.regs (emb28 rBaseOut) = baseOut := by
        change t1.regs (embCast le_28_31 rBaseOut) = _; rw [ht1_inR, hm1_low rBaseOut (by decide)]; exact trBO
      have ht1_Sc : t1.regs (emb28 rScale) = encInt c_int := by
        change t1.regs (embCast le_28_31 rScale) = _; rw [ht1_inR, hm1_low rScale (by decide)]; exact trSc
      let t2 := t1.setReg (emb28 rTwo) 2
      have hp2 : (RAMProg.setConst (emb28 rTwo) 2).ExecIn t1 t2 1 B M := execIn_setConst bdt1 h2_len
      have bdt2 : t2.Bounded B M := bdt1.setReg h2_len
      have h2k1_len : (bitsOfNat (2 ^ k * 2)).length ≤ B := by
        have hle : 2 ^ k * 2 ≤ 2 ^ n := by
          rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) hk
        exact (bitsOfNat_length_mono hle).trans hdB
      let t3 := t2.setReg (emb28 rPow) (2 ^ k * 2)
      have hp3 : (RAMProg.mul (emb28 rPow) (emb28 rTwo) (emb28 rPow)).ExecIn t2 t3 1 B M := by
        have h := execIn_mul (a := emb28 rPow) (b := emb28 rTwo) (dst := emb28 rPow) bdt2
          (by simp [t2, RAMState.setReg, show emb28 rPow ≠ emb28 rTwo by decide, ht1_Pow, h2k1_len])
        simpa [t3, t2, RAMState.setReg, show emb28 rPow ≠ emb28 rTwo by decide, ht1_Pow] using h
      have bdt3 : t3.Bounded B M := bdt2.setReg h2k1_len
      have ht3_idx : t3.regs rIterIdx = k := by
        simp [t3, t2, RAMState.setReg, show rIterIdx ≠ emb28 rPow by decide,
          show rIterIdx ≠ emb28 rTwo by decide, ht1_outR rIterIdx (by decide), trIdx]
      have ht3_N : t3.regs rIterBound = n := by
        simp [t3, t2, RAMState.setReg, show rIterBound ≠ emb28 rPow by decide,
          show rIterBound ≠ emb28 rTwo by decide, ht1_outR rIterBound (by decide), trN]
      refine ⟨t3, (ht1_ex.seq (hp2.seq hp3)).mono (by omega) le_rfl le_rfl, bdt3, ht3_idx, ht3_N, ?_⟩
      have hk1_len : (bitsOfNat (k + 1)).length ≤ B :=
        (bitsOfNat_length_mono (by omega : k + 1 ≤ n)).trans hnB
      have hci_len : (bitsOfNat (if k + 1 < n then 1 else 0)).length ≤ B := by
        split_ifs <;> simp [bitsOfNat]; omega
      refine ⟨((bdt3.setReg h1_len).setReg hk1_len).setReg hci_len,
        by simp [RAMState.setReg, show rIterIdx ≠ rIterCond by decide],
        by simp [RAMState.setReg, show rIterBound ≠ rIterCond by decide,
             show rIterBound ≠ rIterIdx by decide, ht3_N],
        by simp [RAMState.setReg],
        by simp [RAMState.setReg, show emb28 rD ≠ rIterCond by decide, show emb28 rD ≠ rIterIdx by decide,
             t3, t2, show emb28 rD ≠ emb28 rPow by decide, show emb28 rD ≠ emb28 rTwo by decide, ht1_D],
        by simp [RAMState.setReg, show emb28 rPow ≠ rIterCond by decide, show emb28 rPow ≠ rIterIdx by decide,
             t3, pow_succ],
        by simp [RAMState.setReg, show emb28 rBaseOut ≠ rIterCond by decide, show emb28 rBaseOut ≠ rIterIdx by decide,
             t3, t2, show emb28 rBaseOut ≠ emb28 rPow by decide, show emb28 rBaseOut ≠ emb28 rTwo by decide, ht1_BO],
        by simp [RAMState.setReg, show emb28 rScale ≠ rIterCond by decide, show emb28 rScale ≠ rIterIdx by decide,
             t3, t2, show emb28 rScale ≠ emb28 rPow by decide, show emb28 rScale ≠ emb28 rTwo by decide, ht1_Sc],
        ?_, ?_,
        by simp [RAMState.setReg, t3, t2, ht1_in, hm1_in, projCast_inp, trIn],
        by simp [RAMState.setReg, t3, t2, ht1_out, hm1_out, projCast_out, trOut]⟩
      · simp only [RAMState.setReg, t3, t2, ht1_mem]
        rw [← intMatAddDiagZPartial_succ]; exact hm1_mat
      · simp only [RAMState.setReg, t3, t2, ht1_mem]
        exact memAgreeOutside_trans trAg hm1_ag)
    (fun t hI => ⟨hI.1, by simp [hI.2.2.2.1]⟩)
    bds1 (by simp [s1, RAMState.setReg, show rIterBound ≠ emb28 rPow by decide, hN])
    ⟨(bds1.setReg (by simp [bitsOfNat])).setReg (by split_ifs <;> simp [bitsOfNat]; omega),
      by simp [RAMState.setReg, show rIterIdx ≠ rIterCond by decide],
      by simp [RAMState.setReg, show rIterBound ≠ rIterCond by decide, show rIterBound ≠ rIterIdx by decide,
           s1, show rIterBound ≠ emb28 rPow by decide, hN],
      by simp [RAMState.setReg],
      by simp [RAMState.setReg, show emb28 rD ≠ rIterCond by decide, show emb28 rD ≠ rIterIdx by decide,
           s1, show emb28 rD ≠ emb28 rPow by decide, hD],
      by simp [RAMState.setReg, show emb28 rPow ≠ rIterCond by decide, show emb28 rPow ≠ rIterIdx by decide, s1],
      by simp [RAMState.setReg, show emb28 rBaseOut ≠ rIterCond by decide, show emb28 rBaseOut ≠ rIterIdx by decide,
           s1, show emb28 rBaseOut ≠ emb28 rPow by decide, hBO],
      by simp [RAMState.setReg, show emb28 rScale ≠ rIterCond by decide, show emb28 rScale ≠ rIterIdx by decide,
           s1, show emb28 rScale ≠ emb28 rPow by decide, hSc],
      by simp [RAMState.setReg, s1, intMatAddDiagZPartial_zero, hA],
      memAgreeOutside_refl _ _ _, rfl, rfl⟩
  obtain ⟨s', hI', hex⟩ := hloop
  obtain ⟨bds', _, hrN, _, hrD, _, hrBO, hrSc, hrMat, hrAg, hrIn, hrOut⟩ := hI'
  exact ⟨s', (hp1.seq hex).mono (by
      have h : 2 ^ n * 35 + 5 + 4 = 2 ^ n * 35 + 9 := by omega
      rw [h]; omega) le_rfl le_rfl,
    bds', hrMat, hrAg, hrD, hrBO, hrSc, hrN, hrIn, hrOut⟩

end SpinBuilders

/-! ## Part 7: Scaled Kronecker Product (`intMatKron`, `progMatKron`) (Requirement f) -/

section Kron

/-- Scaled fixed-point Kronecker product `intMatKron L A B : IntMat (dA * dB)`:
    entry `(iA * dB + iB, jA * dB + jB)` is `div2Pow (A iA jA * B iB jB) L`. -/
def intMatKron {dA dB : ℕ} (L : ℕ) (A : IntMat dA) (B : IntMat dB) : IntMat (dA * dB) :=
  fun i j =>
    if hB : 0 < dB then
      div2Pow
        (A ⟨i.val / dB, Nat.div_lt_of_lt_mul (mul_comm dA dB ▸ i.isLt)⟩
           ⟨j.val / dB, Nat.div_lt_of_lt_mul (mul_comm dA dB ▸ j.isLt)⟩ *
         B ⟨i.val % dB, Nat.mod_lt _ hB⟩
           ⟨j.val % dB, Nat.mod_lt _ hB⟩) L
    else 0

/-- Index formula for `intMatKron`: `(iA * dB + iB, jA * dB + jB) ↦ div2Pow (A iA jA * B iB jB) L`. -/
lemma intMatKron_apply {dA dB : ℕ} (L : ℕ) (A : IntMat dA) (B : IntMat dB)
    (iA jA : Fin dA) (iB jB : Fin dB) :
    intMatKron L A B
      ⟨iA.val * dB + iB.val, by
        have h1 : (iA.val + 1) * dB ≤ dA * dB := Nat.mul_le_mul_right dB iA.isLt
        have h2 : iA.val * dB + dB ≤ dA * dB := by simpa [Nat.add_mul, one_mul] using h1
        have := iB.isLt; omega⟩
      ⟨jA.val * dB + jB.val, by
        have h1 : (jA.val + 1) * dB ≤ dA * dB := Nat.mul_le_mul_right dB jA.isLt
        have h2 : jA.val * dB + dB ≤ dA * dB := by simpa [Nat.add_mul, one_mul] using h1
        have := jB.isLt; omega⟩ =
    div2Pow (A iA jA * B iB jB) L := by
  have hdB : 0 < dB := Nat.pos_of_ne_zero (by intro h; have := iB.isLt; omega)
  simp only [intMatKron, hdB, ↓reduceDIte]
  have hdivI : (iA.val * dB + iB.val) / dB = iA.val := by
    rw [mul_comm iA.val dB, Nat.mul_add_div hdB, Nat.div_eq_of_lt iB.isLt, add_zero]
  have hdivJ : (jA.val * dB + jB.val) / dB = jA.val := by
    rw [mul_comm jA.val dB, Nat.mul_add_div hdB, Nat.div_eq_of_lt jB.isLt, add_zero]
  have hmodI : (iA.val * dB + iB.val) % dB = iB.val := by
    rw [mul_comm iA.val dB, Nat.mul_add_mod, Nat.mod_eq_of_lt iB.isLt]
  have hmodJ : (jA.val * dB + jB.val) % dB = jB.val := by
    rw [mul_comm jA.val dB, Nat.mul_add_mod, Nat.mod_eq_of_lt jB.isLt]
  congr 1
  congr 1
  · congr 1 <;> exact Fin.ext (by assumption)
  · congr 1 <;> exact Fin.ext (by assumption)

/-- Entrywise rounding error bound for `intMatKron`:
    `‖toComplexMat L (intMatKron L A B) i j - toComplexMat L A iA jA * toComplexMat L B iB jB‖ ≤ 1 / 2^L`. -/
lemma intMatKron_entry_error {dA dB : ℕ} (L : ℕ) (A : IntMat dA) (B : IntMat dB)
    (i j : Fin (dA * dB)) (hdB : 0 < dB) :
    let iA : Fin dA := ⟨i.val / dB, Nat.div_lt_of_lt_mul (mul_comm dA dB ▸ i.isLt)⟩
    let jA : Fin dA := ⟨j.val / dB, Nat.div_lt_of_lt_mul (mul_comm dA dB ▸ j.isLt)⟩
    let iB : Fin dB := ⟨i.val % dB, Nat.mod_lt _ hdB⟩
    let jB : Fin dB := ⟨j.val % dB, Nat.mod_lt _ hdB⟩
    ‖toComplexMat L (intMatKron L A B) i j -
      toComplexMat L A iA jA * toComplexMat L B iB jB‖ ≤ 1 / (2 : ℝ) ^ L := by
  intro iA jA iB jB
  simp only [toComplexMat, Matrix.of_apply, intMatKron, hdB, ↓reduceDIte]
  dsimp only [iA, jA, iB, jB]
  have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have herr := div2Pow_error (A iA jA * B iB jB) L
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsub : ((div2Pow (A iA jA * B iB jB) L : ℝ) / (2 : ℝ) ^ L) -
      ((A iA jA : ℝ) / (2 : ℝ) ^ L) * ((B iB jB : ℝ) / (2 : ℝ) ^ L) =
      ((div2Pow (A iA jA * B iB jB) L : ℝ) -
        ((A iA jA * B iB jB : ℤ) : ℝ) / (2 : ℝ) ^ L) / (2 : ℝ) ^ L := by
    push_cast; field_simp
  rw [show ((div2Pow (A ⟨i.val / dB, _⟩ ⟨j.val / dB, _⟩ * B ⟨i.val % dB, _⟩ ⟨j.val % dB, _⟩) L : ℝ) / (2 : ℝ) ^ L) -
      ((A ⟨i.val / dB, _⟩ ⟨j.val / dB, _⟩ : ℝ) / (2 : ℝ) ^ L) *
        ((B ⟨i.val % dB, _⟩ ⟨j.val % dB, _⟩ : ℝ) / (2 : ℝ) ^ L) =
      ((div2Pow (A iA jA * B iB jB) L : ℝ) / (2 : ℝ) ^ L) -
        ((A iA jA : ℝ) / (2 : ℝ) ^ L) * ((B iB jB : ℝ) / (2 : ℝ) ^ L) from rfl,
    hsub, abs_div, abs_of_pos h2L]
  exact div_le_div_of_nonneg_right herr h2L.le

/-- `RAMProg 28` computing `Out := intMatKron L A B` (`rD = dA * dB`, `rPow = 2^L`,
    `rBaseA = baseA`, `rBaseB = baseB`, `rBaseOut = baseOut`, `rBaseT1 = dA`, `rBaseT2 = dB`)
    in `O((dA * dB)²)` steps. -/
def progMatKron : RAMProg 28 :=
  matEntryLoop (seqList [
    .div rI rBaseT2 rK,
    .div rJ rBaseT2 rCondK,
    .mul rK rBaseT1 rAddr,
    .add rBaseA rAddr rAddr,
    .add rAddr rCondK rAddr,
    .loadArr rAddr rValA,
    .mod rI rBaseT2 rK,
    .mod rJ rBaseT2 rCondK,
    .mul rK rBaseT2 rAddr,
    .add rBaseB rAddr rAddr,
    .add rAddr rCondK rAddr,
    .loadArr rAddr rValB,
    progZMul rValA rValB rProd,
    progZDiv2Pow rProd rPow rAcc,
    progCellAddr rBaseOut rI rJ,
    .storeArr rAddr rAcc
  ])

/-- Verified execution of `progMatKron`: writes `intMatKron L A B` to `baseOut` in
    `(dA * dB) * ((dA * dB) * 40 + 7) + 3` steps (`O((dA * dB)²)` steps),
    leaving `A` and `B` untouched. -/
theorem progMatKron_execIn {dA dB L baseA baseB baseOut V B M : ℕ}
    {A : IntMat dA} {Bmat : IntMat dB} {s : RAMState 28}
    (hdB : 0 < dB)
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (hd_bd : (bitsOfNat (dA * dB)).length ≤ B)
    (hD : s.regs rD = dA * dB) (hPow : s.regs rPow = 2 ^ L)
    (hBA : s.regs rBaseA = baseA) (hBB : s.regs rBaseB = baseB) (hBO : s.regs rBaseOut = baseOut)
    (hT1 : s.regs rBaseT1 = dA) (hT2 : s.regs rBaseT2 = dB)
    (hdisjA : baseA + dA * dA ≤ baseOut ∨ baseOut + (dA * dB) * (dA * dB) ≤ baseA)
    (hdisjB : baseB + dB * dB ≤ baseOut ∨ baseOut + (dA * dB) * (dA * dB) ≤ baseB)
    (hAB : baseA + dA * dA < 2 ^ B)
    (hBB_bd : baseB + dB * dB < 2 ^ B)
    (hOB : baseOut + (dA * dB) * (dA * dB) < 2 ^ B) (hOM : baseOut + (dA * dB) * (dA * dB) ≤ M)
    (hA : MatAt s.mem baseA dA A) (hBmat : MatAt s.mem baseB dB Bmat)
    (hAV : ∀ i j : Fin dA, (A i j).natAbs ≤ V)
    (hBV : ∀ i j : Fin dB, (Bmat i j).natAbs ≤ V)
    (hVB : 2 * (V * V) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      progMatKron.ExecIn s s' ((dA * dB) * ((dA * dB) * 40 + 7) + 3) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseA dA A ∧
      MatAt s'.mem baseB dB Bmat ∧
      MatAt s'.mem baseOut (dA * dB) (intMatKron L A Bmat) ∧
      MemAgreeOutside s.mem s'.mem baseOut (baseOut + (dA * dB) * (dA * dB)) ∧
      (∀ r : MatReg, r.val < 8 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  have hcell : ∀ (i j : Fin (dA * dB)) (t : RAMState 28),
      t.Bounded B M → t.regs rD = dA * dB → t.regs rBaseOut = baseOut →
      t.regs rI = i.val → t.regs rJ = j.val →
      (∀ i' j' : Fin (dA * dB), (i'.val < i.val ∨ (i'.val = i.val ∧ j'.val < j.val)) →
        memRead t.mem (baseOut + i'.val * (dA * dB) + j'.val) = encInt (intMatKron L A Bmat i' j')) →
      MemAgreeOutside s.mem t.mem baseOut (baseOut + (dA * dB) * (dA * dB)) →
      (∀ r : MatReg, r.val < 8 → t.regs r = s.regs r) →
      ∃ t' : RAMState 28,
        (seqList [
          .div rI rBaseT2 rK, .div rJ rBaseT2 rCondK,
          .mul rK rBaseT1 rAddr, .add rBaseA rAddr rAddr, .add rAddr rCondK rAddr, .loadArr rAddr rValA,
          .mod rI rBaseT2 rK, .mod rJ rBaseT2 rCondK,
          .mul rK rBaseT2 rAddr, .add rBaseB rAddr rAddr, .add rAddr rCondK rAddr, .loadArr rAddr rValB,
          progZMul rValA rValB rProd, progZDiv2Pow rProd rPow rAcc,
          progCellAddr rBaseOut rI rJ, .storeArr rAddr rAcc
        ]).ExecIn t t' 36 B M ∧
        t'.Bounded B M ∧
        memRead t'.mem (baseOut + i.val * (dA * dB) + j.val) = encInt (intMatKron L A Bmat i j) ∧
        (∀ addr : ℕ, addr ≠ baseOut + i.val * (dA * dB) + j.val → memRead t'.mem addr = memRead t.mem addr) ∧
        (∀ r : MatReg, r.val < 8 → t'.regs r = t.regs r) ∧
        t'.regs rI = i.val ∧ t'.regs rJ = j.val ∧ t'.regs rCondI = t.regs rCondI ∧
        t'.inp = t.inp ∧ t'.out = t.out := by
    intro i j t tbd tD tBO tI tJ _ tagree tlow
    let iA : Fin dA := ⟨i.val / dB, Nat.div_lt_of_lt_mul (mul_comm dA dB ▸ i.isLt)⟩
    let jA : Fin dA := ⟨j.val / dB, Nat.div_lt_of_lt_mul (mul_comm dA dB ▸ j.isLt)⟩
    let iB : Fin dB := ⟨i.val % dB, Nat.mod_lt _ hdB⟩
    let jB : Fin dB := ⟨j.val % dB, Nat.mod_lt _ hdB⟩
    have tPow : t.regs rPow = 2 ^ L := by rw [tlow rPow (by decide)]; exact hPow
    have tBA : t.regs rBaseA = baseA := by rw [tlow rBaseA (by decide)]; exact hBA
    have tBB : t.regs rBaseB = baseB := by rw [tlow rBaseB (by decide)]; exact hBB
    have tT1 : t.regs rBaseT1 = dA := by rw [tlow rBaseT1 (by decide)]; exact hT1
    have tT2 : t.regs rBaseT2 = dB := by rw [tlow rBaseT2 (by decide)]; exact hT2
    -- Load `A iA jA` into `rValA`
    have haddrA_lt := cell_addr_lt (base := baseA) iA.isLt jA.isLt
    have hlenA1 : (bitsOfNat (iA.val * dA)).length ≤ B := bitsLen_of_lt (by omega)
    have hlenA2 : (bitsOfNat (baseA + iA.val * dA)).length ≤ B := bitsLen_of_lt (by omega)
    have hlenA3 : (bitsOfNat (baseA + iA.val * dA + jA.val)).length ≤ B := bitsLen_of_lt (by omega)
    have ht_A : memRead t.mem (baseA + iA.val * dA + jA.val) = encInt (A iA jA) := by
      rw [tagree _ (by cases hdisjA <;> omega)]; exact hA iA jA
    let t1 := t.setReg rK iA.val
    let t2 := t1.setReg rCondK jA.val
    let t3 := t2.setReg rAddr (iA.val * dA)
    let t4 := t3.setReg rAddr (baseA + iA.val * dA)
    let t5 := t4.setReg rAddr (baseA + iA.val * dA + jA.val)
    let t6 := t5.setReg rValA (encInt (A iA jA))
    have hp1 : (RAMProg.div rI rBaseT2 rK).ExecIn t t1 1 B M := by
      have h := execIn_div (a := rI) (b := rBaseT2) (dst := rK) tbd
      rwa [tI, tT2] at h
    have bdt1 : t1.Bounded B M := (hp1.choose_spec.2.invariants).2.1
    have hp2 : (RAMProg.div rJ rBaseT2 rCondK).ExecIn t1 t2 1 B M := by
      have h := execIn_div (a := rJ) (b := rBaseT2) (dst := rCondK) bdt1
      have h1 : t1.regs rJ = j.val := by simp [t1, RAMState.setReg, show rJ ≠ rK by decide, tJ]
      have h2 : t1.regs rBaseT2 = dB := by simp [t1, RAMState.setReg, show rBaseT2 ≠ rK by decide, tT2]
      rwa [h1, h2] at h
    have bdt2 : t2.Bounded B M := (hp2.choose_spec.2.invariants).2.1
    have hp3 : (RAMProg.mul rK rBaseT1 rAddr).ExecIn t2 t3 1 B M := by
      have h := execIn_mul (a := rK) (b := rBaseT1) (dst := rAddr) bdt2
        (by simp [t2, t1, RAMState.setReg, show rK ≠ rCondK by decide, show rBaseT1 ≠ rCondK by decide,
              show rBaseT1 ≠ rK by decide, tT1, hlenA1])
      simpa [t3, t2, t1, RAMState.setReg, show rK ≠ rCondK by decide, show rBaseT1 ≠ rCondK by decide,
        show rBaseT1 ≠ rK by decide, tT1] using h
    have bdt3 : t3.Bounded B M := bdt2.setReg hlenA1
    have hp4 : (RAMProg.add rBaseA rAddr rAddr).ExecIn t3 t4 1 B M := by
      have h := execIn_add (a := rBaseA) (b := rAddr) (dst := rAddr) bdt3
        (by simp [t3, t2, t1, RAMState.setReg, show rBaseA ≠ rAddr by decide, show rBaseA ≠ rCondK by decide,
              show rBaseA ≠ rK by decide, tBA, hlenA2])
      simpa [t4, t3, t2, t1, RAMState.setReg, show rBaseA ≠ rAddr by decide, show rBaseA ≠ rCondK by decide,
        show rBaseA ≠ rK by decide, tBA] using h
    have bdt4 : t4.Bounded B M := bdt3.setReg hlenA2
    have hp5 : (RAMProg.add rAddr rCondK rAddr).ExecIn t4 t5 1 B M := by
      have h := execIn_add (a := rAddr) (b := rCondK) (dst := rAddr) bdt4
        (by simp [t4, t3, t2, RAMState.setReg, show rCondK ≠ rAddr by decide, hlenA3])
      simpa [t5, t4, t3, t2, RAMState.setReg, show rCondK ≠ rAddr by decide] using h
    have bdt5 : t5.Bounded B M := bdt4.setReg hlenA3
    have hp6 : (RAMProg.loadArr rAddr rValA).ExecIn t5 t6 1 B M := by
      have h := execIn_loadArr (addr := rAddr) (dst := rValA) bdt5
      simpa [t6, t5, t4, t3, t2, t1, RAMState.setReg, ht_A] using h
    have bdt6 : t6.Bounded B M := (hp6.choose_spec.2.invariants).2.1
    -- Load `Bmat iB jB` into `rValB`
    have haddrB_lt := cell_addr_lt (base := baseB) iB.isLt jB.isLt
    have hlenB1 : (bitsOfNat (iB.val * dB)).length ≤ B := bitsLen_of_lt (by omega)
    have hlenB2 : (bitsOfNat (baseB + iB.val * dB)).length ≤ B := bitsLen_of_lt (by omega)
    have hlenB3 : (bitsOfNat (baseB + iB.val * dB + jB.val)).length ≤ B := bitsLen_of_lt (by omega)
    have ht_B : memRead t.mem (baseB + iB.val * dB + jB.val) = encInt (Bmat iB jB) := by
      rw [tagree _ (by cases hdisjB <;> omega)]; exact hBmat iB jB
    have ht6_reg : ∀ r : MatReg, r ≠ rValA → r ≠ rAddr → r ≠ rCondK → r ≠ rK → t6.regs r = t.regs r :=
      fun r h1 h2 h3 h4 => by simp [t6, t5, t4, t3, t2, t1, RAMState.setReg, h1, h2, h3, h4]
    let t7 := t6.setReg rK iB.val
    let t8 := t7.setReg rCondK jB.val
    let t9 := t8.setReg rAddr (iB.val * dB)
    let t10 := t9.setReg rAddr (baseB + iB.val * dB)
    let t11 := t10.setReg rAddr (baseB + iB.val * dB + jB.val)
    let t12 := t11.setReg rValB (encInt (Bmat iB jB))
    have hp7 : (RAMProg.mod rI rBaseT2 rK).ExecIn t6 t7 1 B M := by
      have h := execIn_mod (a := rI) (b := rBaseT2) (dst := rK) bdt6
      rw [ht6_reg rI (by decide) (by decide) (by decide) (by decide),
          ht6_reg rBaseT2 (by decide) (by decide) (by decide) (by decide), tI, tT2] at h
      exact h
    have bdt7 : t7.Bounded B M := (hp7.choose_spec.2.invariants).2.1
    have hp8 : (RAMProg.mod rJ rBaseT2 rCondK).ExecIn t7 t8 1 B M := by
      have h := execIn_mod (a := rJ) (b := rBaseT2) (dst := rCondK) bdt7
      have h1 : t7.regs rJ = j.val := by
        simp [t7, RAMState.setReg, show rJ ≠ rK by decide,
          ht6_reg rJ (by decide) (by decide) (by decide) (by decide), tJ]
      have h2 : t7.regs rBaseT2 = dB := by
        simp [t7, RAMState.setReg, show rBaseT2 ≠ rK by decide,
          ht6_reg rBaseT2 (by decide) (by decide) (by decide) (by decide), tT2]
      rwa [h1, h2] at h
    have bdt8 : t8.Bounded B M := (hp8.choose_spec.2.invariants).2.1
    have hp9 : (RAMProg.mul rK rBaseT2 rAddr).ExecIn t8 t9 1 B M := by
      have h1 : t8.regs rK = iB.val := by
        simp [t8, t7, RAMState.setReg, show rK ≠ rCondK by decide]
      have h2 : t8.regs rBaseT2 = dB := by
        simp [t8, t7, RAMState.setReg, show rBaseT2 ≠ rCondK by decide, show rBaseT2 ≠ rK by decide,
          ht6_reg rBaseT2 (by decide) (by decide) (by decide) (by decide), tT2]
      have h := execIn_mul (a := rK) (b := rBaseT2) (dst := rAddr) bdt8
        (by rw [h1, h2]; exact hlenB1)
      rwa [h1, h2] at h
    have bdt9 : t9.Bounded B M := bdt8.setReg hlenB1
    have hp10 : (RAMProg.add rBaseB rAddr rAddr).ExecIn t9 t10 1 B M := by
      have hB_r : t9.regs rBaseB = baseB := by
        simp [t9, t8, t7, RAMState.setReg, show rBaseB ≠ rAddr by decide, show rBaseB ≠ rCondK by decide,
          show rBaseB ≠ rK by decide, ht6_reg rBaseB (by decide) (by decide) (by decide) (by decide), tBB]
      have hA_r : t9.regs rAddr = iB.val * dB := by simp [t9, RAMState.setReg]
      have h := execIn_add (a := rBaseB) (b := rAddr) (dst := rAddr) bdt9
        (by rw [hB_r, hA_r]; exact hlenB2)
      rwa [hB_r, hA_r] at h
    have bdt10 : t10.Bounded B M := bdt9.setReg hlenB2
    have hp11 : (RAMProg.add rAddr rCondK rAddr).ExecIn t10 t11 1 B M := by
      have h := execIn_add (a := rAddr) (b := rCondK) (dst := rAddr) bdt10
        (by simp [t10, t9, t8, RAMState.setReg, show rCondK ≠ rAddr by decide, hlenB3])
      simpa [t11, t10, t9, t8, RAMState.setReg, show rCondK ≠ rAddr by decide] using h
    have bdt11 : t11.Bounded B M := bdt10.setReg hlenB3
    have hp12 : (RAMProg.loadArr rAddr rValB).ExecIn t11 t12 1 B M := by
      have h := execIn_loadArr (addr := rAddr) (dst := rValB) bdt11
      simpa [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, RAMState.setReg, ht_B] using h
    have bdt12 : t12.Bounded B M := (hp12.choose_spec.2.invariants).2.1
    have ht12_reg : ∀ r : MatReg, r ≠ rValB → r ≠ rValA → r ≠ rAddr → r ≠ rCondK → r ≠ rK →
        t12.regs r = t.regs r := fun r h0 h1 h2 h3 h4 => by
      simp [t12, t11, t10, t9, t8, t7, RAMState.setReg, h0, h2, h3, h4, ht6_reg r h1 h2 h3 h4]
    have ht12_valA : t12.regs rValA = encInt (A iA jA) := by
      simp [t12, t11, t10, t9, t8, t7, t6, RAMState.setReg, show rValA ≠ rValB by decide,
        show rValA ≠ rAddr by decide, show rValA ≠ rCondK by decide, show rValA ≠ rK by decide]
    have ht12_valB : t12.regs rValB = encInt (Bmat iB jB) := by simp [t12, RAMState.setReg]
    -- Multiply and shift right by `L`
    have hmulB : 2 * ((A iA jA).natAbs * (Bmat iB jB).natAbs) + 1 < 2 ^ B := by
      have h1 : (A iA jA).natAbs * (Bmat iB jB).natAbs ≤ V * V :=
        Nat.mul_le_mul (hAV iA jA) (hBV iB jB)
      omega
    obtain ⟨t13, hp13, bdt13, ht13_prod, ht13_oth, ht13_mem, ht13_in, ht13_out⟩ :=
      progZMul_execIn rValA rValB rProd (by decide) (by decide) (by decide) bdt12 hB
        ht12_valA ht12_valB hmulB
    have hdivB : 2 * (A iA jA * Bmat iB jB).natAbs + 1 < 2 ^ B := by
      rw [Int.natAbs_mul]; exact hmulB
    obtain ⟨t14, hp14, bdt14, ht14_acc, ht14_oth, ht14_mem, ht14_in, ht14_out⟩ :=
      progZDiv2Pow_execIn rProd rPow rAcc (by decide) (by decide) (by decide) bdt13 hB
        ht13_prod
        (by rw [ht13_oth rPow (by decide) (by decide),
              ht12_reg rPow (by decide) (by decide) (by decide) (by decide) (by decide), tPow])
        hdivB
    -- Store `rAcc` at `baseOut + i * (dA * dB) + j`
    obtain ⟨t15, hp15, bdt15, ht15_addr, ht15_oth, ht15_mem, ht15_in, ht15_out⟩ :=
      progCellAddr_execIn rBaseOut rI rJ (by decide) (by decide) (by decide) bdt14
        (by rw [ht14_oth rD (by decide) (by decide), ht13_oth rD (by decide) (by decide),
              ht12_reg rD (by decide) (by decide) (by decide) (by decide) (by decide), tD])
        (by rw [ht14_oth rBaseOut (by decide) (by decide), ht13_oth rBaseOut (by decide) (by decide),
              ht12_reg rBaseOut (by decide) (by decide) (by decide) (by decide) (by decide), tBO])
        (by rw [ht14_oth rI (by decide) (by decide), ht13_oth rI (by decide) (by decide),
              ht12_reg rI (by decide) (by decide) (by decide) (by decide) (by decide), tI])
        (by rw [ht14_oth rJ (by decide) (by decide), ht13_oth rJ (by decide) (by decide),
              ht12_reg rJ (by decide) (by decide) (by decide) (by decide) (by decide), tJ])
        i.isLt j.isLt hOB
    have hout_lt : baseOut + i.val * (dA * dB) + j.val < M :=
      lt_of_lt_of_le (cell_addr_lt i.isLt j.isLt) hOM
    have ht15_acc : t15.regs rAcc = encInt (intMatKron L A Bmat i j) := by
      rw [ht15_oth rAcc (by decide), ht14_acc]
      simp only [intMatKron, hdB, ↓reduceDIte, iA, jA, iB, jB]
    let t16 : RAMState 28 := { t15 with mem := memWrite t15.mem (baseOut + i.val * (dA * dB) + j.val) (t15.regs rAcc) }
    have hp16 : (RAMProg.storeArr rAddr rAcc).ExecIn t15 t16 1 B M := by
      have h := execIn_storeArr (addr := rAddr) (val := rAcc) bdt15 (by rw [ht15_addr]; exact hout_lt)
      rwa [ht15_addr] at h
    have bdt16 : t16.Bounded B M := (hp16.choose_spec.2.invariants).2.1
    have ht15_mem_t : t15.mem = t.mem := by rw [ht15_mem, ht14_mem, ht13_mem]; rfl
    refine ⟨t16,
      (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq (hp7.seq (hp8.seq
        (hp9.seq (hp10.seq (hp11.seq (hp12.seq (hp13.seq (hp14.seq (hp15.seq hp16))))))))))))))).mono
        (by omega) le_rfl le_rfl,
      bdt16,
      by simp [t16, memRead_memWrite, ht15_acc],
      fun addr hne => by simp [t16, memRead_memWrite, hne, ht15_mem_t],
      fun r hr => by
        have h1 : r ≠ rAddr := fun h => by subst h; simp [rAddr] at hr
        have h2 : r ≠ rAcc := fun h => by subst h; simp [rAcc] at hr
        have h3 : r ≠ rProd := fun h => by subst h; simp [rProd] at hr
        have h4 : r ≠ rValB := fun h => by subst h; simp [rValB] at hr
        have h5 : r ≠ rValA := fun h => by subst h; simp [rValA] at hr
        have h6 : r ≠ rCondK := fun h => by subst h; simp [rCondK] at hr
        have h7 : r ≠ rK := fun h => by subst h; simp [rK] at hr
        simp [t16, ht15_oth r h1, ht14_oth r (by omega) h2,
          ht13_oth r (by omega) h3, ht12_reg r h4 h5 h1 h6 h7],
      by simp [t16, ht15_oth rI (by decide), ht14_oth rI (by decide) (by decide),
           ht13_oth rI (by decide) (by decide),
           ht12_reg rI (by decide) (by decide) (by decide) (by decide) (by decide), tI],
      by simp [t16, ht15_oth rJ (by decide), ht14_oth rJ (by decide) (by decide),
           ht13_oth rJ (by decide) (by decide),
           ht12_reg rJ (by decide) (by decide) (by decide) (by decide) (by decide), tJ],
      by simp [t16, ht15_oth rCondI (by decide), ht14_oth rCondI (by decide) (by decide),
           ht13_oth rCondI (by decide) (by decide),
           ht12_reg rCondI (by decide) (by decide) (by decide) (by decide) (by decide)],
      by dsimp only [t16]; rw [ht15_in, ht14_in, ht13_in]; rfl,
      by dsimp only [t16]; rw [ht15_out, ht14_out, ht13_out]; rfl⟩
  obtain ⟨s', hex, bds', hs'_Out, hs'_ag, hs'_low, hs'_in, hs'_out⟩ :=
    matEntryLoop_execIn _ (dA * dB) baseOut 36 B M (intMatKron L A Bmat)
      (by omega) hd_bd hcell rfl rfl hs_bd hD hBO
  exact ⟨s', hex, bds',
    matAt_of_agreeOutside hdisjA hs'_ag hA,
    matAt_of_agreeOutside hdisjB hs'_ag hBmat,
    hs'_Out, hs'_ag, hs'_low, hs'_in, hs'_out⟩

end Kron

end QMC.QMA.Sec8MatRAM
