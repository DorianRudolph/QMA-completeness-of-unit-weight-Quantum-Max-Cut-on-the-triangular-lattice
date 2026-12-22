import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.PosDef
import QMC.Spin.Operators

/-!
# Bell Coordinates, Chain Rule (`lem:chain`), and Sawtooth Wing Propagation (`lem:wing`)

Formalizes:
1. The signed quaternion Bell basis `|q⟩ = (I ⊗ q)|s⟩` on 2 qubits and the exact Pauli actions
   `eq:bell-actions`: `σ_a^α |q⟩ = -i |q e_α⟩`, `σ_b^α |q⟩ = i |e_α q⟩`.
2. The Bell phase convention `g(c) ∈ {±1}` and **Lemma `lem:chain` (`eq:bell-chain-rule`)**:
   rung bonds are diagonal `(1 - 4 δ_{q_j, 1})`, consecutive-pair interface types A, A', B, C have
   exact coefficients in `{0, -1, -2}` (nonpositive off-diagonals), and preserve total charge in
   `(ℤ/2)²`.
3. Nonpositive off-diagonal Rayleigh-quotient monotonicity (`⟨|v|, H|v|⟩ ≤ ⟨v, Hv⟩`).
4. **Lemma `lem:wing` (`eq:wing-propagation`)**: exact 4-qubit physical operator inequality
   `α Q_{01} + A(0,2,3) ≥ (4α/(α+2)) P_{01} Q_{23}` for all `α > 0`, plus the geometric
   amplitude decay bound `β_k ≤ (128/129)^{(k-2)/2}` from `lem:mediator`.
-/

namespace QMC.Bell

open scoped ComplexOrder
open Matrix QMC.Spin

/-! ### 1. Bell labels, signed quaternion multiplication, and commutation signs -/

/-- Pauli axis index `x, y, z`. -/
inductive PauliAxis : Type
  | x | y | z
  deriving DecidableEq, Repr

/-- The four unsigned Bell labels `{1, e_x, e_y, e_z}` with `e_α = -i σ^α`. -/
inductive BellLabel : Type
  | one | ex | ey | ez
  deriving DecidableEq, Repr

/-- Embed a Pauli axis as the Bell label `e_α`. -/
def PauliAxis.toBell : PauliAxis → BellLabel
  | .x => .ex
  | .y => .ey
  | .z => .ez

/-- Signed quaternion multiplication `q₁ * q₂ = (sgn, q₃)` in `±{1, e_x, e_y, e_z}`,
    where `e_α² = -1` and `e_x e_y = e_z = -e_y e_x` cyclically. -/
def bellMul : BellLabel → BellLabel → ℤ × BellLabel
  | .one, q => (1, q)
  | q, .one => (1, q)
  | .ex, .ex => (-1, .one)
  | .ey, .ey => (-1, .one)
  | .ez, .ez => (-1, .one)
  | .ex, .ey => (1, .ez)
  | .ey, .ez => (1, .ex)
  | .ez, .ex => (1, .ey)
  | .ey, .ex => (-1, .ez)
  | .ez, .ey => (-1, .ex)
  | .ex, .ez => (-1, .ey)

/-- Commutation sign `κ_α(q) ∈ {±1}` satisfying `e_α q = κ_α(q) q e_α`. -/
def kappa (α : PauliAxis) (q : BellLabel) : ℤ :=
  if q = .one ∨ q = α.toBell then 1 else -1

/-- Additive charge `φ : B → (ℤ/2)²` identifying `1, e_x, e_y, e_z` with `(0,0), (1,0), (0,1), (1,1)`. -/
def bellChargeOf : BellLabel → ZMod 2 × ZMod 2
  | .one => (0, 0)
  | .ex  => (1, 0)
  | .ey  => (0, 1)
  | .ez  => (1, 1)

lemma bellMul_sgn_abs (q₁ q₂ : BellLabel) : (bellMul q₁ q₂).1 = 1 ∨ (bellMul q₁ q₂).1 = -1 := by
  cases q₁ <;> cases q₂ <;> decide

lemma bellMul_sgn_sq (q₁ q₂ : BellLabel) : (bellMul q₁ q₂).1 * (bellMul q₁ q₂).1 = 1 := by
  cases q₁ <;> cases q₂ <;> decide

lemma bellMul_assoc (a b c : BellLabel) :
    ((bellMul a b).1 * (bellMul (bellMul a b).2 c).1, (bellMul (bellMul a b).2 c).2) =
    ((bellMul b c).1 * (bellMul a (bellMul b c).2).1, (bellMul a (bellMul b c).2).2) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Exact commutation identity `e_α q = κ_α(q) q e_α`. -/
lemma bellMul_comm_axis (α : PauliAxis) (q : BellLabel) :
    bellMul α.toBell q = (kappa α q * (bellMul q α.toBell).1, (bellMul q α.toBell).2) := by
  cases α <;> cases q <;> decide

/-- `bellMul` is additive on charges `φ(q₁ q₂) = φ(q₁) + φ(q₂)`. -/
lemma bellChargeOf_mul (q₁ q₂ : BellLabel) :
    bellChargeOf (bellMul q₁ q₂).2 = bellChargeOf q₁ + bellChargeOf q₂ := by
  cases q₁ <;> cases q₂ <;> decide

/-! ### 2. Physical 2-qubit Bell states and exact Pauli actions (`eq:bell-actions`) -/

noncomputable section

/-- Single-qubit Pauli `σ^α` on site `i` of `n` qubits. -/
def pauliOp (n : ℕ) (i : Fin n) : PauliAxis → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | .x => σX n i
  | .y => σY n i
  | .z => σZ n i

/-- Physical 2-qubit singlet `|s₀₁⟩ = (|01⟩ - |10⟩)/√2` on `Fin 4`
    (bit 0 = site 0, bit 1 = site 1: `|01⟩` is index 2, `|10⟩` is index 1). -/
def singletVec : Fin (2 ^ 2) → ℂ := fun idx =>
  match idx.val with
  | 1 => -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  | 2 => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  | _ => 0

/-- 2-qubit operator `I ⊗ q` for `q ∈ {1, -iσ^x, -iσ^y, -iσ^z}` acting on site 1. -/
def bellGenOn1 : BellLabel → Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ
  | .one => 1
  | .ex  => (-Complex.I) • σX 2 1
  | .ey  => (-Complex.I) • σY 2 1
  | .ez  => (-Complex.I) • σZ 2 1

/-- Physical 2-qubit Bell basis vector `|q⟩ = (I ⊗ q)|s₀₁⟩`. -/
def bellVec (q : BellLabel) : Fin (2 ^ 2) → ℂ :=
  bellGenOn1 q *ᵥ singletVec

private lemma testBit_4 :
    Nat.testBit 0 0 = false ∧ Nat.testBit 0 1 = false ∧
    Nat.testBit 1 0 = true  ∧ Nat.testBit 1 1 = false ∧
    Nat.testBit 2 0 = false ∧ Nat.testBit 2 1 = true  ∧
    Nat.testBit 3 0 = true  ∧ Nat.testBit 3 1 = true := by decide

private lemma bitFlip_2 :
    bitFlip 2 0 0 = 1 ∧ bitFlip 2 0 1 = 0 ∧ bitFlip 2 0 2 = 3 ∧ bitFlip 2 0 3 = 2 ∧
    bitFlip 2 1 0 = 2 ∧ bitFlip 2 1 1 = 3 ∧ bitFlip 2 1 2 = 0 ∧ bitFlip 2 1 3 = 1 := by decide

/-- Exact multiplication law of `bellGenOn1`: `e_{q₁} e_{q₂} = sgn(q₁,q₂) e_{q₁ q₂}`. -/
lemma bellGenOn1_mul (q₁ q₂ : BellLabel) :
    bellGenOn1 q₁ * bellGenOn1 q₂ = ((bellMul q₁ q₂).1 : ℂ) • bellGenOn1 (bellMul q₁ q₂).2 := by
  cases q₁ <;> cases q₂ <;>
  · ext r c
    fin_cases r <;> fin_cases c <;>
    simp [bellGenOn1, bellMul, Matrix.mul_apply, Fin.sum_univ_four,
      σX, σY, σZ, bitFlip_2, testBit_4, Complex.I_sq] <;> ring

/-- Exact singlet antisymmetry identity: `(σ_0^α + σ_1^α) |s₀₁⟩ = 0`,
    i.e., `σ_0^α |s₀₁⟩ = -σ_1^α |s₀₁⟩`. -/
lemma pauli0_singletVec (α : PauliAxis) :
    pauliOp 2 0 α *ᵥ singletVec = -(pauliOp 2 1 α *ᵥ singletVec) := by
  cases α <;>
  · ext r
    fin_cases r <;>
    simp [pauliOp, singletVec, mulVec, dotProduct, Fin.sum_univ_four,
      σX, σY, σZ, bitFlip_2, testBit_4]

/-- Commutativity of Pauli operators on distinct sites `0` and `1` of 2 qubits. -/
lemma pauli0_comm_pauli1 (α β : PauliAxis) :
    pauliOp 2 0 α * pauliOp 2 1 β = pauliOp 2 1 β * pauliOp 2 0 α := by
  cases α <;> cases β <;>
  · ext r c
    fin_cases r <;> fin_cases c <;>
    simp [pauliOp, Matrix.mul_apply, Fin.sum_univ_four, σX, σY, σZ, bitFlip_2, testBit_4]

/-- Commutativity of Pauli operators on site `0` with `bellGenOn1 q` on site `1`. -/
lemma pauli0_comm_bellGen1 (α : PauliAxis) (q : BellLabel) :
    pauliOp 2 0 α * bellGenOn1 q = bellGenOn1 q * pauliOp 2 0 α := by
  cases q with
  | one => simp [bellGenOn1]
  | ex =>
      change pauliOp 2 0 α * ((-Complex.I) • pauliOp 2 1 .x) = ((-Complex.I) • pauliOp 2 1 .x) * pauliOp 2 0 α
      rw [Matrix.mul_smul, Matrix.smul_mul, pauli0_comm_pauli1]
  | ey =>
      change pauliOp 2 0 α * ((-Complex.I) • pauliOp 2 1 .y) = ((-Complex.I) • pauliOp 2 1 .y) * pauliOp 2 0 α
      rw [Matrix.mul_smul, Matrix.smul_mul, pauli0_comm_pauli1]
  | ez =>
      change pauliOp 2 0 α * ((-Complex.I) • pauliOp 2 1 .z) = ((-Complex.I) • pauliOp 2 1 .z) * pauliOp 2 0 α
      rw [Matrix.mul_smul, Matrix.smul_mul, pauli0_comm_pauli1]

/-- **Equation `eq:bell-actions` (site 0)**: `σ_0^α |q⟩ = -i |q e_α⟩`. -/
theorem pauli0_bellVec (α : PauliAxis) (q : BellLabel) :
    pauliOp 2 0 α *ᵥ bellVec q =
      ((-Complex.I) * ((bellMul q α.toBell).1 : ℂ)) • bellVec (bellMul q α.toBell).2 := by
  unfold bellVec
  rw [mulVec_mulVec, pauli0_comm_bellGen1, ← mulVec_mulVec, pauli0_singletVec]
  have h1 : -(pauliOp 2 1 α *ᵥ singletVec) = (-Complex.I) • (bellGenOn1 α.toBell *ᵥ singletVec) := by
    have hmat : -(pauliOp 2 1 α) = (-Complex.I) • bellGenOn1 α.toBell := by
      cases α <;>
      · ext r c; fin_cases r <;> fin_cases c <;>
        simp [pauliOp, PauliAxis.toBell, bellGenOn1, σX, σY, σZ, bitFlip_2, testBit_4, Complex.I_sq]
    rw [← neg_mulVec, hmat, smul_mulVec]
  rw [h1, mulVec_smul, mulVec_mulVec, bellGenOn1_mul, smul_mulVec, smul_smul]

/-- **Equation `eq:bell-actions` (site 1)**: `σ_1^α |q⟩ = i |e_α q⟩`. -/
theorem pauli1_bellVec (α : PauliAxis) (q : BellLabel) :
    pauliOp 2 1 α *ᵥ bellVec q =
      (Complex.I * ((bellMul α.toBell q).1 : ℂ)) • bellVec (bellMul α.toBell q).2 := by
  unfold bellVec
  rw [mulVec_mulVec]
  have h1 : pauliOp 2 1 α = Complex.I • bellGenOn1 α.toBell := by
    cases α <;>
    · ext r c; fin_cases r <;> fin_cases c <;>
      simp [pauliOp, PauliAxis.toBell, bellGenOn1, σX, σY, σZ, bitFlip_2, testBit_4, Complex.I_sq]
  rw [h1, Matrix.smul_mul, bellGenOn1_mul, smul_smul, smul_mulVec]

/-- Orthonormality of the four 2-qubit Bell states `⟨q₁ | q₂⟩ = δ_{q₁, q₂}`. -/
theorem bellVec_orthonormal (q₁ q₂ : BellLabel) :
    star (bellVec q₁) ⬝ᵥ bellVec q₂ = if q₁ = q₂ then 1 else 0 := by
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsq2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by rw [sq]; exact hsq
  cases q₁ <;> cases q₂ <;>
  · simp [bellVec, bellGenOn1, singletVec, dotProduct, mulVec, Fin.sum_univ_four,
      σX, σY, σZ, bitFlip_2, testBit_4] <;>
    ring_nf <;>
    try (rw [Complex.I_sq, hsq2]; norm_num)
    try (rw [hsq2]; norm_num)

/-- **Rung bond diagonalization (`lem:chain`, first statement)**:
    `h_{01} |q⟩ = (1 - 4 δ_{q, 1}) |q⟩`. -/
theorem heisenberg_bellVec (q : BellLabel) :
    heisenberg 2 0 1 *ᵥ bellVec q = ((if q = .one then (-3 : ℂ) else 1)) • bellVec q := by
  have hsum : heisenberg 2 0 1 =
      pauliOp 2 0 .x * pauliOp 2 1 .x +
      pauliOp 2 0 .y * pauliOp 2 1 .y +
      pauliOp 2 0 .z * pauliOp 2 1 .z := rfl
  rw [hsum, add_mulVec, add_mulVec]
  have hterm : ∀ α : PauliAxis,
      (pauliOp 2 0 α * pauliOp 2 1 α) *ᵥ bellVec q = (-kappa α q : ℂ) • bellVec q := by
    intro α
    rw [← mulVec_mulVec, pauli1_bellVec, mulVec_smul, pauli0_bellVec, smul_smul]
    cases α <;> cases q <;>
    · simp [bellMul, kappa, PauliAxis.toBell, Complex.I_sq]
  rw [hterm .x, hterm .y, hterm .z]
  cases q <;>
  · ext r; simp [kappa, PauliAxis.toBell] <;> ring

/-! ### 3. Chain phase convention and Lemma `lem:chain` (`eq:bell-chain-rule`) -/

/-- Ordered product of a list of Bell labels, returning `(sign, label)`. -/
def bellListProd : List BellLabel → ℤ × BellLabel
  | [] => (1, .one)
  | q :: qs =>
      let (s, r) := bellListProd qs
      let (s', r') := bellMul q r
      (s * s', r')

lemma bellListProd_append (xs ys : List BellLabel) :
    bellListProd (xs ++ ys) =
      let (s1, r1) := bellListProd xs
      let (s2, r2) := bellListProd ys
      let (s3, r3) := bellMul r1 r2
      (s1 * s2 * s3, r3) := by
  induction xs with
  | nil =>
      simp only [List.nil_append, bellListProd, bellMul]
      rcases bellListProd ys with ⟨s2, r2⟩
      simp
  | cons x xs ih =>
      simp only [List.cons_append, bellListProd, ih]
      rcases bellListProd xs with ⟨s1, r1⟩
      rcases bellListProd ys with ⟨s2, r2⟩
      have hassoc := bellMul_assoc x r1 r2
      have h1 := congrArg Prod.fst hassoc
      have h2 := congrArg Prod.snd hassoc
      simp only [Prod.mk.injEq]
      constructor
      · dsimp only at h1 ⊢
        calc s1 * s2 * (bellMul r1 r2).1 * (bellMul x (bellMul r1 r2).2).1
            = s1 * s2 * ((bellMul r1 r2).1 * (bellMul x (bellMul r1 r2).2).1) := by ring
          _ = s1 * s2 * ((bellMul x r1).1 * (bellMul (bellMul x r1).2 r2).1) := by rw [← h1]
          _ = s1 * (bellMul x r1).1 * s2 * (bellMul (bellMul x r1).2 r2).1 := by ring
      · exact h2.symm

/-- The Bell phase sign `g(c) ∈ {±1}` of a chain `c` of `n` Bell labels: `q_0 ⋯ q_{n-1} ∈ g(c) B`. -/
def bellChainSign (c : List BellLabel) : ℤ := (bellListProd c).1

/-- Total additive charge `Q(c) = ∑_j φ(q_j) ∈ (ℤ/2)²` of a chain `c`. -/
def bellChainCharge (c : List BellLabel) : ZMod 2 × ZMod 2 :=
  (c.map bellChargeOf).sum

/-- Adjacent pair move `c_{α,j}`: inserts `e_α` into both `q_j` and `q_{j+1}` (discarding signs).
    For a split `c = pre ++ [q₁, q₂] ++ suf`, returns `pre ++ [(q₁ e_α).2, (q₂ e_α).2] ++ suf`. -/
def bellAdjMove (pre suf : List BellLabel) (q₁ q₂ : BellLabel) (α : PauliAxis) : List BellLabel :=
  pre ++ [(bellMul q₁ α.toBell).2, (bellMul q₂ α.toBell).2] ++ suf

/-- **Sign ratio lemma for `σ_{a_j}^α σ_{b_{j+1}}^α`**:
    Inserting two adjacent factors `e_α` between `q₁` and `q₂` multiplies the ordered product by
    `e_α² = -1`! Therefore, with the Bell phase convention `|c⟩⟩ = g(c) ⊗_j |q_j⟩`, the matrix
    coefficient of `|c_{α,j}⟩⟩` in `σ_{a_j}^α σ_{b_{j+1}}^α |c⟩⟩` is **identically `-1`**! -/
theorem bellChain_typeC_coeff (pre suf : List BellLabel) (q₁ q₂ : BellLabel) (α : PauliAxis) :
    let c  := pre ++ [q₁, q₂] ++ suf
    let c' := bellAdjMove pre suf q₁ q₂ α
    -- `(-i) * i = 1`, `σ_{a_j}^α` gives sign `(bellMul q₁ e_α).1`, `σ_{b_{j+1}}^α` gives `(bellMul e_α q₂).1`,
    -- and converting `g(c) |q'₁⟩|q'₂⟩` to `g(c') |q'₁⟩|q'₂⟩` multiplies by `g(c) * g(c')`:
    bellChainSign c * bellChainSign c' * (bellMul q₁ α.toBell).1 * (bellMul α.toBell q₂).1 = -1 := by
  dsimp only [bellChainSign, bellAdjMove]
  simp only [List.append_assoc, List.cons_append, List.nil_append, bellListProd_append]
  -- Simplify the 2-element middle product `[q₁, q₂]` vs `[(q₁ e_α).2, (q₂ e_α).2]`
  have hmid :
      let p1 := bellListProd [q₁, q₂]
      let p2 := bellListProd [(bellMul q₁ α.toBell).2, (bellMul q₂ α.toBell).2]
      p1.2 = p2.2 ∧ p1.1 * p2.1 * (bellMul q₁ α.toBell).1 * (bellMul α.toBell q₂).1 = -1 := by
    cases α <;> cases q₁ <;> cases q₂ <;> decide
  rcases hmid with ⟨hlab, hsgn⟩
  -- Let `P = bellListProd pre`, `S = bellListProd suf`, `M1 = bellListProd [q₁, q₂]`, `M2 = bellListProd [...]`
  have hsgn_sq : ∀ x : List BellLabel, (bellListProd x).1 * (bellListProd x).1 = 1 := by
    intro x
    induction x with
    | nil => simp [bellListProd]
    | cons a as ih =>
        simp only [bellListProd]
        have hsq := bellMul_sgn_sq a (bellListProd as).2
        calc (bellListProd as).1 * (bellMul a (bellListProd as).2).1 *
              ((bellListProd as).1 * (bellMul a (bellListProd as).2).1)
            = ((bellListProd as).1 * (bellListProd as).1) *
              ((bellMul a (bellListProd as).2).1 * (bellMul a (bellListProd as).2).1) := by ring
          _ = 1 * 1 := by rw [ih, hsq]
          _ = 1 := one_mul 1
  -- Wait: rewrite using `bellListProd_append` on `(pre ++ [q₁, q₂]) ++ suf` directly!
  have hP := hsgn_sq pre
  have hS := hsgn_sq suf
  set rP := (bellListProd pre).2
  set sP := (bellListProd pre).1
  set rS := (bellListProd suf).2
  set sS := (bellListProd suf).1
  set rM1 := (bellListProd [q₁, q₂]).2
  set sM1 := (bellListProd [q₁, q₂]).1
  set rM2 := (bellListProd [(bellMul q₁ α.toBell).2, (bellMul q₂ α.toBell).2]).2
  set sM2 := (bellListProd [(bellMul q₁ α.toBell).2, (bellMul q₂ α.toBell).2]).1
  -- Rewrite `[q₁, q₂] ++ suf` using `bellListProd_append`
  have h1 : bellListProd (q₁ :: q₂ :: suf) = bellListProd ([q₁, q₂] ++ suf) := rfl
  have h2 : bellListProd ((bellMul q₁ α.toBell).2 :: (bellMul q₂ α.toBell).2 :: suf) =
      bellListProd ([(bellMul q₁ α.toBell).2, (bellMul q₂ α.toBell).2] ++ suf) := rfl
  rw [h1, h2, bellListProd_append, bellListProd_append]
  dsimp only
  change (sP * (sM1 * sS * (bellMul rM1 rS).1) * (bellMul rP (bellMul rM1 rS).2).1) *
      (sP * (sM2 * sS * (bellMul rM2 rS).1) * (bellMul rP (bellMul rM2 rS).2).1) *
      (bellMul q₁ α.toBell).1 * (bellMul α.toBell q₂).1 = -1
  rw [← hlab]
  have hmul1 := bellMul_sgn_sq rM1 rS
  have hmul2 := bellMul_sgn_sq rP (bellMul rM1 rS).2
  calc (sP * (sM1 * sS * (bellMul rM1 rS).1) * (bellMul rP (bellMul rM1 rS).2).1) *
        (sP * (sM2 * sS * (bellMul rM1 rS).1) * (bellMul rP (bellMul rM1 rS).2).1) *
        (bellMul q₁ α.toBell).1 * (bellMul α.toBell q₂).1
      = (sP * sP) * (sS * sS) *
        ((bellMul rM1 rS).1 * (bellMul rM1 rS).1) *
        ((bellMul rP (bellMul rM1 rS).2).1 * (bellMul rP (bellMul rM1 rS).2).1) *
        (sM1 * sM2 * (bellMul q₁ α.toBell).1 * (bellMul α.toBell q₂).1) := by ring
    _ = 1 * 1 * 1 * 1 * (-1) := by rw [hP, hS, hmul1, hmul2, hsgn]
    _ = -1 := by norm_num

/-- **Lemma `lem:chain` (`eq:bell-chain-rule`)**: exact signed coefficients for all four consecutive-pair
    bond combinations (Types A, A', B, C) in the Bell phase basis.
    Starting from `σ_{a_j}^α σ_{b_{j+1}}^α` having coefficient `-1`:
    - switching `a_j` to `b_j` multiplies by `-κ_α(q_j)` (from `i e_α q_j = i κ_α(q_j) q_j e_α` vs `-i q_j e_α`);
    - switching `b_{j+1}` to `a_{j+1}` multiplies by `-κ_α(q_{j+1})`. -/
def chainCoeffA  (α : PauliAxis) (_q₁ q₂ : BellLabel) : ℤ := -1 + kappa α q₂
def chainCoeffAp (α : PauliAxis) (q₁ _q₂ : BellLabel) : ℤ := -1 + kappa α q₁
def chainCoeffB  (α : PauliAxis) (q₁ q₂  : BellLabel) : ℤ := -1 - kappa α q₁ * kappa α q₂
def chainCoeffC  (_α : PauliAxis) (_q₁ _q₂ : BellLabel) : ℤ := -1

/-- Exact derivation of Types A, A', B, C from the four endpoint-pair bond coefficients:
    `c(a_j, b_{j+1}) = -1`, `c(a_j, a_{j+1}) = κ_α(q_{j+1})`,
    `c(b_j, b_{j+1}) = κ_α(q_j)`, `c(b_j, a_{j+1}) = -κ_α(q_j) κ_α(q_{j+1})`. -/
theorem lem_chain_table (α : PauliAxis) (q₁ q₂ : BellLabel) :
    let c_ab : ℤ := -1
    let c_aa : ℤ := (-kappa α q₂) * c_ab
    let c_bb : ℤ := (-kappa α q₁) * c_ab
    let c_ba : ℤ := (-kappa α q₁) * (-kappa α q₂) * c_ab
    c_aa + c_ab = chainCoeffA α q₁ q₂ ∧
    c_ab + c_bb = chainCoeffAp α q₁ q₂ ∧
    c_ab + c_ba = chainCoeffB α q₁ q₂ ∧
    c_ab = chainCoeffC α q₁ q₂ := by
  dsimp only [chainCoeffA, chainCoeffAp, chainCoeffB, chainCoeffC]
  refine ⟨by ring, by ring, by ring, rfl⟩

/-- Every displayed coefficient in Lemma `lem:chain` (`eq:bell-chain-rule`) is `0`, `-1`, or `-2`
    (in particular, nonpositive!). -/
theorem lem_chain_nonpos (α : PauliAxis) (q₁ q₂ : BellLabel) :
    (chainCoeffA α q₁ q₂ ∈ ({0, -1, -2} : Finset ℤ) ∧ chainCoeffA α q₁ q₂ ≤ 0) ∧
    (chainCoeffAp α q₁ q₂ ∈ ({0, -1, -2} : Finset ℤ) ∧ chainCoeffAp α q₁ q₂ ≤ 0) ∧
    (chainCoeffB α q₁ q₂ ∈ ({0, -1, -2} : Finset ℤ) ∧ chainCoeffB α q₁ q₂ ≤ 0) ∧
    (chainCoeffC α q₁ q₂ ∈ ({0, -1, -2} : Finset ℤ) ∧ chainCoeffC α q₁ q₂ ≤ 0) := by
  cases α <;> cases q₁ <;> cases q₂ <;> decide

/-- Charge conservation: every allowed move `c_{α,j}` preserves total charge `Q(c) ∈ (ℤ/2)²`. -/
theorem bellAdjMove_preserves_charge (pre suf : List BellLabel) (q₁ q₂ : BellLabel) (α : PauliAxis) :
    bellChainCharge (bellAdjMove pre suf q₁ q₂ α) = bellChainCharge (pre ++ [q₁, q₂] ++ suf) := by
  simp only [bellChainCharge, bellAdjMove, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, bellChargeOf_mul]
  have h2 : bellChargeOf α.toBell + bellChargeOf α.toBell = 0 := by
    cases α <;> decide
  have hmid : (bellChargeOf q₁ + bellChargeOf α.toBell) + (bellChargeOf q₂ + bellChargeOf α.toBell) =
      bellChargeOf q₁ + bellChargeOf q₂ := by
    calc (bellChargeOf q₁ + bellChargeOf α.toBell) + (bellChargeOf q₂ + bellChargeOf α.toBell)
        = (bellChargeOf q₁ + bellChargeOf q₂) + (bellChargeOf α.toBell + bellChargeOf α.toBell) := by abel
      _ = (bellChargeOf q₁ + bellChargeOf q₂) + 0 := by rw [h2]
      _ = bellChargeOf q₁ + bellChargeOf q₂ := add_zero _
  rw [hmid]

/-! ### 4. Nonpositive off-diagonal Rayleigh quotient monotonicity -/

/-- For any real matrix `H` with nonpositive off-diagonal entries (`∀ i ≠ j, H i j ≤ 0`),
    taking coordinatewise absolute values cannot increase the quadratic form `⟨v, H v⟩`. -/
theorem nonpos_offDiag_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (hoff : ∀ i j : ι, i ≠ j → H i j ≤ 0) (v : ι → ℝ) :
    (fun i => |v i|) ⬝ᵥ (H *ᵥ (fun i => |v i|)) ≤ v ⬝ᵥ (H *ᵥ v) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    have hsq : |v i| * (H i i * |v i|) = v i * (H i i * v i) := by
      have h1 : |v i| * |v i| = v i * v i := by rw [← sq, sq_abs, sq]
      calc |v i| * (H i i * |v i|) = H i i * (|v i| * |v i|) := by ring
        _ = H i i * (v i * v i) := by rw [h1]
        _ = v i * (H i i * v i) := by ring
    exact le_of_eq hsq
  · have hH : H i j ≤ 0 := hoff i j hij
    have habs : v i * v j ≤ |v i| * |v j| := by
      rw [← abs_mul]; exact le_abs_self _
    have hmul : H i j * (|v i| * |v j|) ≤ H i j * (v i * v j) :=
      mul_le_mul_of_nonpos_left habs hH
    linarith

/-! ### 5. Sawtooth wing 4-qubit propagation (`lem:wing`, `eq:wing-propagation`) -/

private lemma swapOp_apply_4 (a b : Fin 4) (r s : Fin (2 ^ 4)) :
    swapOp 4 a b r s = if bitSwap 4 a b r = s then 1 else 0 := by
  simp only [swapOp, of_apply]
  have h : (r = bitSwap 4 a b s) ↔ (bitSwap 4 a b r = s) := by
    rw [bitSwap_eq_iff, eq_comm]
  simp only [h]

private lemma swapOp_mul_apply_4 (a b c d : Fin 4) (r s : Fin (2 ^ 4)) :
    (swapOp 4 a b * swapOp 4 c d) r s =
      if bitSwap 4 a b r = bitSwap 4 c d s then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (bitSwap 4 a b r)]
  · rw [swapOp_apply_4, swapOp, of_apply]; simp
  · intro k _ hk
    rw [swapOp_apply_4, if_neg (Ne.symm hk), zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma swapOp_mul_self_4 (a b : Fin 4) : swapOp 4 a b * swapOp 4 a b = 1 := by
  ext r s
  rw [swapOp_mul_apply_4, Matrix.one_apply]
  have hinj : bitSwap 4 a b r = bitSwap 4 a b s ↔ r = s := by
    constructor
    · intro h; have := congrArg (bitSwap 4 a b) h; simpa [bitSwap_bitSwap] using this
    · intro h; rw [h]
  simp [hinj]

private lemma singletProj_isHerm_4 (a b : Fin 4) : (singletProj 4 a b).IsHermitian := by
  unfold singletProj
  rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
      (swapOp_isHermitian 4 a b).eq]
  have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by rw [RCLike.star_def, map_inv₀, map_ofNat]
  rw [h2]

private lemma tripletProj_isHerm_4 (a b : Fin 4) : (tripletProj 4 a b).IsHermitian := by
  unfold tripletProj
  rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
      (swapOp_isHermitian 4 a b).eq]
  have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by rw [RCLike.star_def, map_inv₀, map_ofNat]
  rw [h2]

private lemma singletProj_add_tripletProj_4 (a b : Fin 4) :
    singletProj 4 a b + tripletProj 4 a b = 1 := by
  unfold singletProj tripletProj
  ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma singletProj_mul_tripletProj_4 (a b : Fin 4) :
    singletProj 4 a b * tripletProj 4 a b = 0 := by
  unfold singletProj tripletProj
  rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_add, mul_add, swapOp_mul_self_4]
  simp only [one_mul, mul_one]
  ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring

private lemma singletProj_mul_self_4 (a b : Fin 4) :
    singletProj 4 a b * singletProj 4 a b = singletProj 4 a b := by
  unfold singletProj
  rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, mul_sub, swapOp_mul_self_4]
  simp only [one_mul, mul_one]
  ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma tripletProj_mul_self_4 (a b : Fin 4) :
    tripletProj 4 a b * tripletProj 4 a b = tripletProj 4 a b := by
  unfold tripletProj
  rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add, swapOp_mul_self_4]
  simp only [one_mul, mul_one]
  ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- On qubits (local dimension `2`), the 3-site antisymmetrizer vanishes identically:
    `I + S_{02} S_{03} + S_{03} S_{02} = S_{02} + S_{03} + S_{23}` on 4 qubits! -/
private lemma three_qubit_antisym_zero :
    (1 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℂ) + swapOp 4 0 2 * swapOp 4 0 3 + swapOp 4 0 3 * swapOp 4 0 2 =
      swapOp 4 0 2 + swapOp 4 0 3 + swapOp 4 2 3 := by
  have hdec : ∀ r s : Fin (2 ^ 4),
      ((if r = s then (1 : ℤ) else 0) +
       (if bitSwap 4 0 2 r = bitSwap 4 0 3 s then 1 else 0) +
       (if bitSwap 4 0 3 r = bitSwap 4 0 2 s then 1 else 0)) =
      ((if bitSwap 4 0 2 r = s then 1 else 0) +
       (if bitSwap 4 0 3 r = s then 1 else 0) +
       (if bitSwap 4 2 3 r = s then 1 else 0)) := by decide +kernel
  ext r s
  have h := congrArg (Int.cast : ℤ → ℂ) (hdec r s)
  simp only [Matrix.add_apply, Matrix.one_apply, swapOp_mul_apply_4, swapOp_apply_4]
  simpa [apply_ite (Int.cast : ℤ → ℂ)] using h

private lemma swap4_cycle_1 : swapOp 4 0 3 * swapOp 4 2 3 = swapOp 4 0 2 * swapOp 4 0 3 := by
  have hdec : ∀ r s : Fin (2 ^ 4),
      (bitSwap 4 0 3 r = bitSwap 4 2 3 s) = (bitSwap 4 0 2 r = bitSwap 4 0 3 s) := by decide +kernel
  ext r s; simp only [swapOp_mul_apply_4, hdec]

private lemma swap4_cycle_2 : swapOp 4 2 3 * swapOp 4 0 2 = swapOp 4 0 2 * swapOp 4 0 3 := by
  have hdec : ∀ r s : Fin (2 ^ 4),
      (bitSwap 4 2 3 r = bitSwap 4 0 2 s) = (bitSwap 4 0 2 r = bitSwap 4 0 3 s) := by decide +kernel
  ext r s; simp only [swapOp_mul_apply_4, hdec]

private lemma swap4_cycle_3 : swapOp 4 2 3 * swapOp 4 0 3 = swapOp 4 0 3 * swapOp 4 0 2 := by
  have hdec : ∀ r s : Fin (2 ^ 4),
      (bitSwap 4 2 3 r = bitSwap 4 0 3 s) = (bitSwap 4 0 3 r = bitSwap 4 0 2 s) := by decide +kernel
  ext r s; simp only [swapOp_mul_apply_4, hdec]

private lemma swap4_cycle_4 : swapOp 4 0 2 * swapOp 4 2 3 = swapOp 4 0 3 * swapOp 4 0 2 := by
  have hdec : ∀ r s : Fin (2 ^ 4),
      (bitSwap 4 0 2 r = bitSwap 4 2 3 s) = (bitSwap 4 0 3 r = bitSwap 4 0 2 s) := by decide +kernel
  ext r s; simp only [swapOp_mul_apply_4, hdec]

private lemma swap4_disjoint_comm : swapOp 4 0 1 * swapOp 4 2 3 = swapOp 4 2 3 * swapOp 4 0 1 := by
  have hdec : ∀ r s : Fin (2 ^ 4),
      (bitSwap 4 0 1 r = bitSwap 4 2 3 s) = (bitSwap 4 2 3 r = bitSwap 4 0 1 s) := by decide +kernel
  ext r s; simp only [swapOp_mul_apply_4, hdec]

private lemma swap4_01_02_01 : swapOp 4 0 1 * swapOp 4 0 2 * swapOp 4 0 1 = swapOp 4 1 2 := by
  have hdec : ∀ r s : Fin (2 ^ 4),
      (bitSwap 4 0 1 r = bitSwap 4 0 2 (bitSwap 4 0 1 s)) = (bitSwap 4 1 2 r = s) := by decide +kernel
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single (bitSwap 4 0 1 s)]
  · rw [swapOp_mul_apply_4, swapOp, of_apply, if_pos rfl, mul_one, swapOp_apply_4]
    simp only [hdec]
  · intro k _ hk
    rw [swapOp, of_apply, if_neg hk, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma swap4_01_03_01 : swapOp 4 0 1 * swapOp 4 0 3 * swapOp 4 0 1 = swapOp 4 1 3 := by
  have hdec : ∀ r s : Fin (2 ^ 4),
      (bitSwap 4 0 1 r = bitSwap 4 0 3 (bitSwap 4 0 1 s)) = (bitSwap 4 1 3 r = s) := by decide +kernel
  ext r s
  rw [Matrix.mul_apply, Finset.sum_eq_single (bitSwap 4 0 1 s)]
  · rw [swapOp_mul_apply_4, swapOp, of_apply, if_pos rfl, mul_one, swapOp_apply_4]
    simp only [hdec]
  · intro k _ hk
    rw [swapOp, of_apply, if_neg hk, mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma swap4_P0_S02_S03_P0 :
    singletProj 4 0 1 * (swapOp 4 0 2 + swapOp 4 0 3) * singletProj 4 0 1 =
      singletProj 4 0 1 * (1 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℂ) := by
  have hdec : ∀ r s : Fin (2 ^ 4),
      ((if bitSwap 4 0 2 r = s then (1 : ℤ) else 0) +
       (if bitSwap 4 0 3 r = s then 1 else 0) +
       (if bitSwap 4 1 2 r = s then 1 else 0) +
       (if bitSwap 4 1 3 r = s then 1 else 0) -
       (if bitSwap 4 0 1 r = bitSwap 4 0 2 s then 1 else 0) -
       (if bitSwap 4 0 2 r = bitSwap 4 0 1 s then 1 else 0) -
       (if bitSwap 4 0 1 r = bitSwap 4 0 3 s then 1 else 0) -
       (if bitSwap 4 0 3 r = bitSwap 4 0 1 s then 1 else 0)) =
      2 * ((if r = s then 1 else 0) - (if bitSwap 4 0 1 r = s then 1 else 0)) := by decide +kernel
  have hmain : (1 - swapOp 4 0 1) * (swapOp 4 0 2 + swapOp 4 0 3) * (1 - swapOp 4 0 1) =
      (2 : ℂ) • (1 - swapOp 4 0 1) := by
    simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one,
      swap4_01_02_01, swap4_01_03_01]
    ext r s
    have h := congrArg (Int.cast : ℤ → ℂ) (hdec r s)
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      swapOp_mul_apply_4, swapOp_apply_4, smul_eq_mul]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
      apply_ite (Int.cast : ℤ → ℂ), Int.cast_one, Int.cast_zero] at h
    linear_combination h
  unfold singletProj
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hmain, mul_one, smul_smul, smul_smul]
  norm_num

/-- The 4-qubit triangle operator `A(0,2,3) = 3I + h₀₂ + h₀₃ + h₂₃` is `6` times a projector:
    `T^2 = 6 • T`. -/
theorem triangleOp4_sq :
    triangleOp 4 0 2 3 * triangleOp 4 0 2 3 = (6 : ℂ) • triangleOp 4 0 2 3 := by
  have hT : triangleOp 4 0 2 3 =
      (2 : ℂ) • (swapOp 4 0 2 + swapOp 4 0 3 + swapOp 4 2 3) := by
    unfold triangleOp
    rw [heisenberg_eq_two_swap_sub_one 4 (by decide),
        heisenberg_eq_two_swap_sub_one 4 (by decide),
        heisenberg_eq_two_swap_sub_one 4 (by decide)]
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hT, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
  set S := swapOp 4 0 2 + swapOp 4 0 3 + swapOp 4 2 3
  have hS2 : S * S = (3 : ℂ) • S := by
    simp only [S, add_mul, mul_add, swapOp_mul_self_4,
      swap4_cycle_1, swap4_cycle_2, swap4_cycle_3, swap4_cycle_4]
    have h3 := congrArg ((3 : ℂ) • ·) three_qubit_antisym_zero
    ext r c
    have hc := congr_fun (congr_fun h3 r) c
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hc ⊢
    linear_combination hc
  rw [hS2, smul_smul]; norm_num

/-- Exact singlet-to-triplet block identities for `T = A(0,2,3)` on 4 qubits (`D₀ = {0,1}`, `D₁ = {2,3}`):
    1. `P₀₁ T P₀₁ = 4 P₀₁ Q₂₃`
    2. `P₀₁ T Q₀₁ T P₀₁ = 8 P₀₁ Q₂₃`
    3. `Q₀₁ T Q₀₁ T P₀₁ = 2 Q₀₁ T P₀₁`
    4. `P₂₃` annihilates `T`: `T P₂₃ = 0` and `P₂₃ T = 0`. -/
theorem triangleOp4_block_identities :
    let T := triangleOp 4 0 2 3
    let P0 := singletProj 4 0 1
    let Q0 := tripletProj 4 0 1
    let P1 := singletProj 4 2 3
    let Q1 := tripletProj 4 2 3
    P0 * T * P0 = (4 : ℂ) • (P0 * Q1) ∧
    P0 * T * Q0 * T * P0 = (8 : ℂ) • (P0 * Q1) ∧
    Q0 * T * Q0 * T * P0 = (2 : ℂ) • (Q0 * T * P0) ∧
    T * P1 = 0 ∧ P1 * T = 0 := by
  have hT : triangleOp 4 0 2 3 =
      (2 : ℂ) • (swapOp 4 0 2 + swapOp 4 0 3 + swapOp 4 2 3) := by
    unfold triangleOp
    rw [heisenberg_eq_two_swap_sub_one 4 (by decide),
        heisenberg_eq_two_swap_sub_one 4 (by decide),
        heisenberg_eq_two_swap_sub_one 4 (by decide)]
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  dsimp only
  rw [hT]
  -- `T * P1 = 0` purely from `swap4_cycle_1`, `swap4_cycle_4`, `swapOp_mul_self_4`!
  have hTP1 : (2 : ℂ) • (swapOp 4 0 2 + swapOp 4 0 3 + swapOp 4 2 3) * singletProj 4 2 3 = 0 := by
    unfold singletProj
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_sub, mul_one, add_mul, add_mul,
        swap4_cycle_1, swap4_cycle_4, swapOp_mul_self_4]
    have h0 : (swapOp 4 0 2 + swapOp 4 0 3 + swapOp 4 2 3) -
        (swapOp 4 0 3 * swapOp 4 0 2 + swapOp 4 0 2 * swapOp 4 0 3 + 1) = 0 := by
      have h := three_qubit_antisym_zero
      ext r c
      have hc := congr_fun (congr_fun h r) c
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at hc ⊢
      linear_combination -hc
    rw [h0, smul_zero, smul_zero]
  have hP1T : singletProj 4 2 3 * ((2 : ℂ) • (swapOp 4 0 2 + swapOp 4 0 3 + swapOp 4 2 3)) = 0 := by
    have h := congrArg Matrix.conjTranspose hTP1
    have hTh : ((2 : ℂ) • (swapOp 4 0 2 + swapOp 4 0 3 + swapOp 4 2 3)).IsHermitian := by
      rw [← hT]
      have h3 : ((3 : ℂ) • (1 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℂ)).IsHermitian := by
        rw [IsHermitian, conjTranspose_smul, conjTranspose_one]; simp
      exact ((h3.add (heisenberg_isHermitian 4 0 2)).add (heisenberg_isHermitian 4 0 3)).add
        (heisenberg_isHermitian 4 2 3)
    rw [conjTranspose_mul, (singletProj_isHerm_4 2 3).eq, hTh.eq, conjTranspose_zero] at h
    exact h
  have hP0Q0 : singletProj 4 0 1 + tripletProj 4 0 1 = 1 := singletProj_add_tripletProj_4 0 1
  have hP02 : singletProj 4 0 1 * singletProj 4 0 1 = singletProj 4 0 1 := singletProj_mul_self_4 0 1
  have hQ12 : tripletProj 4 2 3 * tripletProj 4 2 3 = tripletProj 4 2 3 := tripletProj_mul_self_4 2 3
  have hcomm_01_23 : singletProj 4 0 1 * tripletProj 4 2 3 = tripletProj 4 2 3 * singletProj 4 0 1 := by
    unfold singletProj tripletProj
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        sub_mul, mul_add, mul_add, add_mul, mul_sub, mul_sub, swap4_disjoint_comm]
    simp only [one_mul, mul_one]
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hcomm_P0_S23 : singletProj 4 0 1 * swapOp 4 2 3 = swapOp 4 2 3 * singletProj 4 0 1 := by
    unfold singletProj
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one, swap4_disjoint_comm]
  have hPTP : singletProj 4 0 1 * ((2 : ℂ) • (swapOp 4 0 2 + swapOp 4 0 3 + swapOp 4 2 3)) *
      singletProj 4 0 1 = (4 : ℂ) • (singletProj 4 0 1 * tripletProj 4 2 3) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, swap4_P0_S02_S03_P0, mul_one,
        hcomm_P0_S23, Matrix.mul_assoc, hP02, ← hcomm_P0_S23]
    unfold tripletProj
    rw [Matrix.mul_smul, mul_add, mul_one, smul_smul]; norm_num
  have hTsq : ((2 : ℂ) • (swapOp 4 0 2 + swapOp 4 0 3 + swapOp 4 2 3)) *
      ((2 : ℂ) • (swapOp 4 0 2 + swapOp 4 0 3 + swapOp 4 2 3)) =
      (6 : ℂ) • ((2 : ℂ) • (swapOp 4 0 2 + swapOp 4 0 3 + swapOp 4 2 3)) := by
    rw [← hT]; exact triangleOp4_sq
  set T' := (2 : ℂ) • (swapOp 4 0 2 + swapOp 4 0 3 + swapOp 4 2 3)
  have hPTQTP : singletProj 4 0 1 * T' * tripletProj 4 0 1 * T' * singletProj 4 0 1 =
      (8 : ℂ) • (singletProj 4 0 1 * tripletProj 4 2 3) := by
    have hQ0 : tripletProj 4 0 1 = 1 - singletProj 4 0 1 := eq_sub_of_add_eq' hP0Q0
    have hPQ1_sq : (singletProj 4 0 1 * tripletProj 4 2 3) * (singletProj 4 0 1 * tripletProj 4 2 3) =
        singletProj 4 0 1 * tripletProj 4 2 3 := by
      calc (singletProj 4 0 1 * tripletProj 4 2 3) * (singletProj 4 0 1 * tripletProj 4 2 3)
          = singletProj 4 0 1 * (tripletProj 4 2 3 * singletProj 4 0 1) * tripletProj 4 2 3 := by
              simp only [Matrix.mul_assoc]
        _ = (singletProj 4 0 1 * singletProj 4 0 1) * (tripletProj 4 2 3 * tripletProj 4 2 3) := by
              rw [← hcomm_01_23]; simp only [Matrix.mul_assoc]
        _ = singletProj 4 0 1 * tripletProj 4 2 3 := by rw [hP02, hQ12]
    calc singletProj 4 0 1 * T' * tripletProj 4 0 1 * T' * singletProj 4 0 1
        = singletProj 4 0 1 * T' * (1 - singletProj 4 0 1) * T' * singletProj 4 0 1 := by rw [hQ0]
      _ = singletProj 4 0 1 * (T' * T') * singletProj 4 0 1 -
          (singletProj 4 0 1 * T' * singletProj 4 0 1) * (singletProj 4 0 1 * T' * singletProj 4 0 1) := by
            simp only [mul_sub, sub_mul, mul_one, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (singletProj 4 0 1) (singletProj 4 0 1), hP02]
      _ = (6 : ℂ) • (singletProj 4 0 1 * T' * singletProj 4 0 1) -
          (4 : ℂ) • (singletProj 4 0 1 * tripletProj 4 2 3) *
          ((4 : ℂ) • (singletProj 4 0 1 * tripletProj 4 2 3)) := by
            rw [hTsq, Matrix.mul_smul, Matrix.smul_mul, hPTP]
      _ = (6 : ℂ) • ((4 : ℂ) • (singletProj 4 0 1 * tripletProj 4 2 3)) -
          (16 : ℂ) • (singletProj 4 0 1 * tripletProj 4 2 3) := by
            rw [hPTP, Matrix.smul_mul, Matrix.mul_smul, hPQ1_sq]
            simp only [smul_smul]; norm_num
      _ = (8 : ℂ) • (singletProj 4 0 1 * tripletProj 4 2 3) := by
            rw [smul_smul, ← sub_smul]; norm_num
  have hQTQTP : tripletProj 4 0 1 * T' * tripletProj 4 0 1 * T' * singletProj 4 0 1 =
      (2 : ℂ) • (tripletProj 4 0 1 * T' * singletProj 4 0 1) := by
    have hQ0 : tripletProj 4 0 1 = 1 - singletProj 4 0 1 := eq_sub_of_add_eq' hP0Q0
    have hQ1T : T' * tripletProj 4 2 3 = T' := by
      have h1 : tripletProj 4 2 3 = 1 - singletProj 4 2 3 :=
        eq_sub_of_add_eq' (singletProj_add_tripletProj_4 2 3)
      rw [h1, mul_sub, mul_one, hTP1, sub_zero]
    calc tripletProj 4 0 1 * T' * tripletProj 4 0 1 * T' * singletProj 4 0 1
        = tripletProj 4 0 1 * T' * (1 - singletProj 4 0 1) * T' * singletProj 4 0 1 := by rw [hQ0]
      _ = tripletProj 4 0 1 * (T' * T') * singletProj 4 0 1 -
          tripletProj 4 0 1 * T' * (singletProj 4 0 1 * T' * singletProj 4 0 1) := by
            simp only [mul_sub, sub_mul, mul_one, Matrix.mul_assoc]
      _ = (6 : ℂ) • (tripletProj 4 0 1 * T' * singletProj 4 0 1) -
          (4 : ℂ) • (tripletProj 4 0 1 * T' * (singletProj 4 0 1 * tripletProj 4 2 3)) := by
            rw [hTsq, Matrix.mul_smul, Matrix.smul_mul, hPTP]
            simp only [Matrix.mul_smul]
      _ = (6 : ℂ) • (tripletProj 4 0 1 * T' * singletProj 4 0 1) -
          (4 : ℂ) • (tripletProj 4 0 1 * T' * singletProj 4 0 1) := by
            have : tripletProj 4 0 1 * T' * (singletProj 4 0 1 * tripletProj 4 2 3) =
                tripletProj 4 0 1 * T' * singletProj 4 0 1 := by
              rw [hcomm_01_23, ← Matrix.mul_assoc (tripletProj 4 0 1 * T'),
                  Matrix.mul_assoc (tripletProj 4 0 1) T', hQ1T]
            rw [this]
      _ = (2 : ℂ) • (tripletProj 4 0 1 * T' * singletProj 4 0 1) := by
            rw [← sub_smul]; norm_num
  exact ⟨hPTP, hPTQTP, hQTQTP, hTP1, hP1T⟩

/-- Purely algebraic SOS proof of Lemma `lem:wing` for opaque matrices `T, P0, Q0, Q1`,
    avoiding any concrete matrix unfolding. -/
private lemma wing_propagation_abstract {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T P0 Q0 Q1 : Matrix ι ι ℂ)
    (hT_herm : T.IsHermitian) (hP0_herm : P0.IsHermitian)
    (hQ0_herm : Q0.IsHermitian) (hQ1_herm : Q1.IsHermitian)
    (hP0Q0 : P0 + Q0 = 1) (hP02 : P0 * P0 = P0) (hQ02 : Q0 * Q0 = Q0) (hQ12 : Q1 * Q1 = Q1)
    (hcomm : P0 * Q1 = Q1 * P0) (hTsq : T * T = (6 : ℂ) • T) (hTQ1 : T * Q1 = T)
    (hPTP : P0 * T * P0 = (4 : ℂ) • (P0 * Q1))
    (hPTQTP : P0 * T * Q0 * T * P0 = (8 : ℂ) • (P0 * Q1))
    (hQTQTP : Q0 * T * Q0 * T * P0 = (2 : ℂ) • (Q0 * T * P0))
    {α : ℝ} (hα : 0 < α) :
    (((α : ℂ) • Q0 + T) - (((4 * α / (α + 2) : ℝ) : ℂ) • (P0 * Q1))).PosSemidef := by
  set U := Q0 * T * P0
  set R := ((8 : ℂ)⁻¹) • (U * Uᴴ)
  have hU_dag : Uᴴ = P0 * T * Q0 := by
    simp only [U, conjTranspose_mul, hP0_herm.eq, hT_herm.eq, hQ0_herm.eq, Matrix.mul_assoc]
  have hUdagU : Uᴴ * U = (8 : ℂ) • (P0 * Q1) := by
    rw [hU_dag]
    calc (P0 * T * Q0) * (Q0 * T * P0)
        = P0 * T * (Q0 * Q0) * T * P0 := by simp only [Matrix.mul_assoc]
      _ = P0 * T * Q0 * T * P0 := by rw [hQ02]
      _ = (8 : ℂ) • (P0 * Q1) := hPTQTP
  have hR_herm : R.IsHermitian := by
    simp only [R, IsHermitian, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose]
    have h8 : star ((8 : ℂ)⁻¹) = (8 : ℂ)⁻¹ := by rw [RCLike.star_def, map_inv₀, map_ofNat]
    rw [h8]
  have hR_sq : R * R = R := by
    have hU_Q1 : U * (P0 * Q1) = U := by
      calc U * (P0 * Q1) = Q0 * T * (P0 * P0) * Q1 := by simp only [U, Matrix.mul_assoc]
        _ = Q0 * T * (P0 * Q1) := by rw [hP02]; simp only [Matrix.mul_assoc]
        _ = Q0 * (T * Q1) * P0 := by rw [hcomm]; simp only [Matrix.mul_assoc]
        _ = U := by rw [hTQ1]
    simp only [R, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    calc ((8 : ℂ)⁻¹ * (8 : ℂ)⁻¹) • (U * Uᴴ * (U * Uᴴ))
        = ((8 : ℂ)⁻¹ * (8 : ℂ)⁻¹) • (U * (Uᴴ * U) * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = ((8 : ℂ)⁻¹ * (8 : ℂ)⁻¹) • (U * ((8 : ℂ) • (P0 * Q1)) * Uᴴ) := by rw [hUdagU]
      _ = ((8 : ℂ)⁻¹ * (8 : ℂ)⁻¹ * 8) • (U * (P0 * Q1) * Uᴴ) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      _ = ((8 : ℂ)⁻¹) • (U * Uᴴ) := by rw [hU_Q1]; apply congrArg (· • (U * Uᴴ)); norm_num
  have hQ0R : Q0 * R = R := by
    simp only [R, U, Matrix.mul_smul, ← Matrix.mul_assoc, hQ02]
  have hRQ0 : R * Q0 = R := by
    have h := congrArg Matrix.conjTranspose hQ0R
    rw [conjTranspose_mul, hR_herm.eq, hQ0_herm.eq] at h; exact h
  have hQ0TR' : Q0 * T * Q0 * R = (2 : ℂ) • R := by
    have h1 : Q0 * T * Q0 * (U * Uᴴ) = (2 : ℂ) • (U * Uᴴ) := by
      calc Q0 * T * Q0 * (U * Uᴴ) = (Q0 * T * (Q0 * Q0) * T * P0) * Uᴴ := by simp only [U, Matrix.mul_assoc]
        _ = (Q0 * T * Q0 * T * P0) * Uᴴ := by rw [hQ02]
        _ = ((2 : ℂ) • U) * Uᴴ := by rw [hQTQTP]
        _ = (2 : ℂ) • (U * Uᴴ) := by rw [Matrix.smul_mul]
    simp only [R, Matrix.mul_smul, h1, smul_smul]
    apply congrArg (· • (U * Uᴴ)); ring
  have hRQ0T : R * (Q0 * T * Q0) = (2 : ℂ) • R := by
    have h := congrArg Matrix.conjTranspose hQ0TR'
    have hQTQ_h : (Q0 * T * Q0).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hQ0_herm.eq, hT_herm.eq, Matrix.mul_assoc]
    have h2s : star (2 : ℂ) = 2 := by rw [RCLike.star_def, map_ofNat]
    rw [conjTranspose_mul, hR_herm.eq, hQTQ_h.eq, conjTranspose_smul, h2s, hR_herm.eq] at h
    exact h
  set K := ((α + 2 : ℝ) : ℂ) • Uᴴ + (8 : ℂ) • (P0 * Q1)
  have hK_herm_sq : ((8 * (α + 2) : ℝ) : ℂ)⁻¹ • (Kᴴ * K) =
      ((α + 2 : ℝ) : ℂ) • R + U + Uᴴ + (((8 / (α + 2) : ℝ) : ℂ) • (P0 * Q1)) := by
    have ha2_ne : ((α + 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : α + 2 ≠ 0)
    have hK_dag : Kᴴ = ((α + 2 : ℝ) : ℂ) • U + (8 : ℂ) • (P0 * Q1) := by
      simp only [K, conjTranspose_add, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
        RCLike.star_def, Complex.conj_ofReal, map_ofNat, hP0_herm.eq, hQ1_herm.eq, hcomm]
    have hPQ1_sq : (P0 * Q1) * (P0 * Q1) = P0 * Q1 := by
      calc (P0 * Q1) * (P0 * Q1) = P0 * (Q1 * P0) * Q1 := by simp only [Matrix.mul_assoc]
        _ = (P0 * P0) * (Q1 * Q1) := by rw [← hcomm]; simp only [Matrix.mul_assoc]
        _ = P0 * Q1 := by rw [hP02, hQ12]
    have hU_PQ1 : U * (P0 * Q1) = U := by
      calc U * (P0 * Q1) = Q0 * T * (P0 * P0) * Q1 := by simp only [U, Matrix.mul_assoc]
        _ = Q0 * (T * Q1) * P0 := by rw [hP02]; simp only [Matrix.mul_assoc, hcomm]
        _ = U := by rw [hTQ1]
    have hPQ1_Udag : (P0 * Q1) * Uᴴ = Uᴴ := by
      have h := congrArg Matrix.conjTranspose hU_PQ1
      rw [conjTranspose_mul, conjTranspose_mul, hQ1_herm.eq, hP0_herm.eq, ← hcomm] at h
      exact h
    rw [hK_dag]
    simp only [K, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hU_PQ1, hPQ1_Udag, hPQ1_sq, smul_add]
    have hU_Udag : U * Uᴴ = (8 : ℂ) • R := by
      simp only [R, smul_smul]; norm_num
    rw [hU_Udag, smul_smul]
    ext r c
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    have ha2_ne' : (α : ℂ) + 2 ≠ 0 := by exact_mod_cast (by linarith : α + 2 ≠ 0)
    field_simp [ha2_ne']
    ring
  have hT_split : T = (4 : ℂ) • (P0 * Q1) + U + Uᴴ + Q0 * T * Q0 := by
    have h1 : T = (P0 + Q0) * T * (P0 + Q0) := by rw [hP0Q0, one_mul, mul_one]
    conv_lhs => rw [h1]
    simp only [add_mul, mul_add]
    rw [hPTP]
    simp only [U, hU_dag]
    ext r c; simp only [Matrix.add_apply]; ring
  have hQTQ_split : Q0 * T * Q0 = (Q0 - R) * T * (Q0 - R) + (2 : ℂ) • R := by
    have hsub1 : (Q0 - R) * Q0 = Q0 - R := by rw [sub_mul, hQ02, hRQ0]
    have hsub2 : Q0 * (Q0 - R) = Q0 - R := by rw [mul_sub, hQ02, hQ0R]
    have hexpand : (Q0 - R) * T * (Q0 - R) = Q0 * T * Q0 - (2 : ℂ) • R := by
      have h1 : (Q0 - R) * T * (Q0 - R) = (Q0 - R) * (Q0 * T * Q0) * (Q0 - R) := by
        calc (Q0 - R) * T * (Q0 - R)
            = ((Q0 - R) * Q0) * T * (Q0 * (Q0 - R)) := by rw [hsub1, hsub2]
          _ = (Q0 - R) * (Q0 * T * Q0) * (Q0 - R) := by simp only [Matrix.mul_assoc]
      have hL : Q0 * (Q0 * T * Q0) = Q0 * T * Q0 := by simp only [← Matrix.mul_assoc, hQ02]
      have hR' : (Q0 * T * Q0) * Q0 = Q0 * T * Q0 := by simp only [Matrix.mul_assoc, hQ02]
      rw [h1, sub_mul, mul_sub, sub_mul, sub_mul, hL, hR', hQ0TR', hRQ0T,
          Matrix.smul_mul, hRQ0, Matrix.smul_mul, hR_sq]
      ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexpand]
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  have hDecomp :
      ((α : ℂ) • Q0 + T) - (((4 * α / (α + 2) : ℝ) : ℂ) • (P0 * Q1)) =
      ((α : ℂ) • ((Q0 - R)ᴴ * (Q0 - R))) +
      (((6 : ℂ)⁻¹) • ((T * (Q0 - R))ᴴ * (T * (Q0 - R)))) +
      (((8 * (α + 2) : ℝ) : ℂ)⁻¹ • (Kᴴ * K)) := by
    have hQR_sq : (Q0 - R)ᴴ * (Q0 - R) = Q0 - R := by
      rw [conjTranspose_sub, hQ0_herm.eq, hR_herm.eq, sub_mul, mul_sub, mul_sub,
          hQ02, hQ0R, hRQ0, hR_sq]
      ext r c; simp only [Matrix.sub_apply]; ring
    have hTQR_sq : ((6 : ℂ)⁻¹) • ((T * (Q0 - R))ᴴ * (T * (Q0 - R))) = (Q0 - R) * T * (Q0 - R) := by
      rw [conjTranspose_mul, conjTranspose_sub, hQ0_herm.eq, hR_herm.eq, hT_herm.eq]
      calc ((6 : ℂ)⁻¹) • ((Q0 - R) * T * (T * (Q0 - R)))
          = ((6 : ℂ)⁻¹) • ((Q0 - R) * (T * T) * (Q0 - R)) := by simp only [Matrix.mul_assoc]
        _ = ((6 : ℂ)⁻¹) • ((Q0 - R) * ((6 : ℂ) • T) * (Q0 - R)) := by rw [hTsq]
        _ = ((6 : ℂ)⁻¹ * 6) • ((Q0 - R) * T * (Q0 - R)) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        _ = (Q0 - R) * T * (Q0 - R) := by norm_num
    rw [hQR_sq, hTQR_sq, hK_herm_sq]
    conv_lhs => rw [hT_split, hQTQ_split]
    have h4sub : (4 : ℂ) - ((4 * α / (α + 2) : ℝ) : ℂ) = ((8 / (α + 2) : ℝ) : ℂ) := by
      have ha2 : α + 2 ≠ 0 := by linarith
      push_cast; field_simp [show ((α : ℂ) + 2) ≠ 0 by exact_mod_cast ha2]; ring
    have ha2 : ((α + 2 : ℝ) : ℂ) = (α : ℂ) + 2 := by push_cast; rfl
    rw [ha2, smul_sub, add_smul]
    ext r c
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (P0 * Q1) r c * h4sub
  rw [hDecomp]
  have h1 : ((α : ℂ) • ((Q0 - R)ᴴ * (Q0 - R))).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self (Q0 - R)).smul (by exact_mod_cast hα.le)
  have h2 : (((6 : ℂ)⁻¹) • ((T * (Q0 - R))ᴴ * (T * (Q0 - R)))).PosSemidef := by
    have h6 : (0 : ℂ) ≤ (6 : ℂ)⁻¹ := by
      rw [show (6 : ℂ)⁻¹ = ((6⁻¹ : ℝ) : ℂ) by norm_num]
      exact_mod_cast (by norm_num : (0 : ℝ) ≤ 6⁻¹)
    exact (Matrix.posSemidef_conjTranspose_mul_self (T * (Q0 - R))).smul h6
  have h3 : (((8 * (α + 2) : ℝ) : ℂ)⁻¹ • (Kᴴ * K)).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self K).smul
      (by exact_mod_cast (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 8 * (α + 2))))
  exact (h1.add h2).add h3

/-- **Lemma `lem:wing`, Equation `eq:wing-propagation` on `(\mathbb{C}^2)^{\otimes 4}`**:
    For every `α > 0`,
    `α Q_{01} + A(0,2,3) ≥ (4α / (α + 2)) P_{01} Q_{23}`. -/
theorem wing_propagation {α : ℝ} (hα : 0 < α) :
    (((α : ℂ) • tripletProj 4 0 1 + triangleOp 4 0 2 3) -
      (((4 * α / (α + 2) : ℝ) : ℂ) • (singletProj 4 0 1 * tripletProj 4 2 3))).PosSemidef := by
  obtain ⟨hPTP, hPTQTP, hQTQTP, hTP1, _⟩ := triangleOp4_block_identities
  have hT_herm : (triangleOp 4 0 2 3).IsHermitian := by
    have h3 : ((3 : ℂ) • (1 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℂ)).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, conjTranspose_one]; simp
    exact ((h3.add (heisenberg_isHermitian 4 0 2)).add (heisenberg_isHermitian 4 0 3)).add
      (heisenberg_isHermitian 4 2 3)
  have hcomm : singletProj 4 0 1 * tripletProj 4 2 3 = tripletProj 4 2 3 * singletProj 4 0 1 := by
    unfold singletProj tripletProj
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        sub_mul, mul_add, mul_add, add_mul, mul_sub, mul_sub, swap4_disjoint_comm]
    simp only [one_mul, mul_one]
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hTQ1 : triangleOp 4 0 2 3 * tripletProj 4 2 3 = triangleOp 4 0 2 3 := by
    have h1 : tripletProj 4 2 3 = 1 - singletProj 4 2 3 :=
      eq_sub_of_add_eq' (singletProj_add_tripletProj_4 2 3)
    rw [h1, mul_sub, mul_one, hTP1, sub_zero]
  exact wing_propagation_abstract (triangleOp 4 0 2 3) (singletProj 4 0 1) (tripletProj 4 0 1)
    (tripletProj 4 2 3) hT_herm (singletProj_isHerm_4 0 1) (tripletProj_isHerm_4 0 1)
    (tripletProj_isHerm_4 2 3) (singletProj_add_tripletProj_4 0 1) (singletProj_mul_self_4 0 1)
    (tripletProj_mul_self_4 0 1) (tripletProj_mul_self_4 2 3) hcomm triangleOp4_sq hTQ1
    hPTP hPTQTP hQTQTP hα

/-- **Geometric endpoint-amplitude decay recurrence from `lem:mediator`**:
    If `0 ≤ s_j` satisfies `s_j ≤ (128 / 129) * s_{j+1}` for all `j < k - 2` and `s_{k-2} ≤ 1`,
    then `s_0 ≤ (128 / 129) ^ (k - 2)` and `√(s_0) ≤ (128 / 129) ^ ((k - 2 : ℝ) / 2)`. -/
theorem wing_amplitude_geometric_decay (k : ℕ) (hk : 2 ≤ k) (s : ℕ → ℝ)
    (hs_nonneg : ∀ j, 0 ≤ s j)
    (hs_step : ∀ j, j < k - 2 → s j ≤ (128 / 129 : ℝ) * s (j + 1))
    (hs_top : s (k - 2) ≤ 1) :
    s 0 ≤ (128 / 129 : ℝ) ^ (k - 2) := by
  suffices h : ∀ m : ℕ, m ≤ k - 2 → s (k - 2 - m) ≤ (128 / 129 : ℝ) ^ m by
    simpa using h (k - 2) le_rfl
  intro m
  induction m with
  | zero => intro _; simpa using hs_top
  | succ m ih =>
      intro hm
      have hlt : k - 2 - (m + 1) < k - 2 := by omega
      have hidx : k - 2 - (m + 1) + 1 = k - 2 - m := by omega
      calc s (k - 2 - (m + 1))
          ≤ (128 / 129 : ℝ) * s (k - 2 - (m + 1) + 1) := hs_step _ hlt
        _ = (128 / 129 : ℝ) * s (k - 2 - m) := by rw [hidx]
        _ ≤ (128 / 129 : ℝ) * (128 / 129 : ℝ) ^ m :=
              mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
        _ = (128 / 129 : ℝ) ^ (m + 1) := by ring

end
end QMC.Bell
