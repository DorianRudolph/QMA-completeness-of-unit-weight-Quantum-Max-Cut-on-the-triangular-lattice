import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic
import QMC.Spin.Operators
import QMC.Preconditions.BDLUnitary

/-!
# Universal Subsystem Tensor Embedding (`embedOp`) & Multi-Block Encoding Isometries (`blockEnc`)

Provides the exact, unconditional finite-dimensional tensor-product infrastructure on `(ℂ²)^{⊗ n}`:

1. **Subsystem Bit Extraction & Replacement (`extractBits`, `replaceBits`, `sameOutside`)**:
   For ANY injective qubit map `S : Fin k ↪ Fin n`:
   - `extractBits S x : Fin (2^k)` extracts bits at positions `S 0, ..., S (k-1)`.
   - `replaceBits S x a : Fin (2^n)` replaces bits at `S j` with bit `j` of `a`, leaving all
     bits outside `Set.range S` unchanged.
   - Proves the exact fiber bijection: `{ y : Fin (2^n) | sameOutside S x y } ≃ Fin (2^k)`.
2. **Exact `*`-Algebra Homomorphism `embedOp S : Matrix (Fin (2^k)) (Fin (2^k)) ℂ → Matrix (Fin (2^n)) (Fin (2^n)) ℂ`**:
   - Preserves `0`, `1`, `+`, `-`, `•`, `*`, `ᴴ`, `IsHermitian`, `opNormBound`, and Rayleigh lower bounds!
   - Disjoint supports commute: `Disjoint (Set.range S₁) (Set.range S₂) → embedOp S₁ A * embedOp S₂ B = embedOp S₂ B * embedOp S₁ A`!
   - Exact compatibility with `QMC.Spin`: `embedOp S (σX k i) = σX n (S i)`, `σY`, `σZ`, `swapOp`, `heisenberg`!
3. **Multi-Block Encoding Isometry (`blockEnc k N W : Matrix (Fin (2^(k*N))) (Fin (2^N)) ℂ`)**:
   - `blockEnc_isometry`: `Wᴴ * W = 1 → (blockEnc k N W)ᴴ * (blockEnc k N W) = 1`,
   - `blockEnc_proj_single`: `(blockEnc k N W)ᴴ * embedOp (blockEmb k N b) A * (blockEnc k N W) = embedOp (singleEmb N b) (Wᴴ * A * W)`,
   - `blockEnc_proj_pair`: factorizes products on distinct blocks `b₁ ≠ b₂`,
   - `blockEnc_sum_gap`: proves the exact global spectral gap `≥ Δ` for `H_0^{tot} = ∑_b embedOp (blockEmb k N b) H_0`!
-/

namespace QMC.Preconditions.Tensor

open Matrix BigOperators Finset QMC.Spin QMC.Preconditions.BDL

noncomputable section

private lemma star_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    star (∏ i ∈ s, f i) = ∏ i ∈ s, star (f i) :=
  map_prod (starRingEnd ℂ) f s

/-! ### 1. Subsystem Bit Extraction & Replacement for Arbitrary `S : Fin k ↪ Fin n` -/

/-- Construct a `Fin (2^m)` from its `m` bits `f : Fin m → Bool`. -/
def bitsToNat : ∀ {m : ℕ}, (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m + 1, f => (if f 0 then 1 else 0) + 2 * bitsToNat (fun j : Fin m => f j.succ)

lemma bitsToNat_lt : ∀ {m : ℕ} (f : Fin m → Bool), bitsToNat f < 2 ^ m
  | 0, _ => by simp [bitsToNat]
  | m + 1, f => by
    simp only [bitsToNat, pow_succ]
    have ih := bitsToNat_lt (fun j : Fin m => f j.succ)
    split_ifs <;> omega

lemma bitsToNat_testBit : ∀ {m : ℕ} (f : Fin m → Bool) (i : ℕ),
    (bitsToNat f).testBit i = if h : i < m then f ⟨i, h⟩ else false
  | 0, f, i => by simp [bitsToNat]
  | m + 1, f, i => by
    cases i with
    | zero =>
      simp only [bitsToNat, Nat.testBit_zero, Nat.add_mul_mod_self_left]
      cases hf : f 0 <;> simp [hf]
    | succ i' =>
      have hdiv : bitsToNat f / 2 = bitsToNat (fun j : Fin m => f j.succ) := by
        simp only [bitsToNat]
        cases hf : f 0 <;> simp [hf] <;> omega
      rw [Nat.testBit_succ, hdiv, bitsToNat_testBit]
      by_cases hi : i' < m
      · have h1 : i' + 1 < m + 1 := by omega
        simp [hi, h1]
      · have h1 : ¬(i' + 1 < m + 1) := by omega
        simp [hi, h1]

/-- Pack `m` bits into `Fin (2^m)`. -/
def packBits {m : ℕ} (f : Fin m → Bool) : Fin (2 ^ m) :=
  ⟨bitsToNat f, bitsToNat_lt f⟩

lemma packBits_testBit {m : ℕ} (f : Fin m → Bool) (i : ℕ) :
    (packBits f).val.testBit i = if h : i < m then f ⟨i, h⟩ else false :=
  bitsToNat_testBit f i

lemma fin_two_pow_ext {m : ℕ} {x y : Fin (2 ^ m)}
    (h : ∀ q : Fin m, x.val.testBit q.val = y.val.testBit q.val) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · exact h ⟨i, hi⟩
  · have h1 : x.val.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi)))
    have h2 : y.val.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hi)))
    rw [h1, h2]

/-- Extract the `k` bits at positions `S 0, ..., S (k - 1)` from `x : Fin (2^n)`. -/
def extractBits {k n : ℕ} (S : Fin k ↪ Fin n) (x : Fin (2 ^ n)) : Fin (2 ^ k) :=
  packBits (fun j : Fin k => x.val.testBit (S j).val)

@[simp]
lemma extractBits_testBit {k n : ℕ} (S : Fin k ↪ Fin n) (x : Fin (2 ^ n)) (j : Fin k) :
    (extractBits S x).val.testBit j.val = x.val.testBit (S j).val := by
  simp [extractBits, packBits_testBit, j.isLt]

/-- Predicate asserting `x` and `y` agree on all qubits outside `Set.range S`. -/
def sameOutside {k n : ℕ} (S : Fin k ↪ Fin n) (x y : Fin (2 ^ n)) : Prop :=
  ∀ q : Fin n, (∀ j : Fin k, S j ≠ q) → x.val.testBit q.val = y.val.testBit q.val

instance {k n : ℕ} (S : Fin k ↪ Fin n) (x y : Fin (2 ^ n)) : Decidable (sameOutside S x y) := by
  unfold sameOutside; infer_instance

lemma sameOutside_refl {k n : ℕ} (S : Fin k ↪ Fin n) (x : Fin (2 ^ n)) : sameOutside S x x :=
  fun _ _ => rfl

lemma sameOutside_symm {k n : ℕ} (S : Fin k ↪ Fin n) {x y : Fin (2 ^ n)}
    (h : sameOutside S x y) : sameOutside S y x :=
  fun q hq => (h q hq).symm

lemma sameOutside_trans {k n : ℕ} (S : Fin k ↪ Fin n) {x y z : Fin (2 ^ n)}
    (hxy : sameOutside S x y) (hyz : sameOutside S y z) : sameOutside S x z :=
  fun q hq => (hxy q hq).trans (hyz q hq)

/-- Replace bits at positions `S j` in `x : Fin (2^n)` with bit `j` of `a : Fin (2^k)`. -/
def replaceBits {k n : ℕ} (S : Fin k ↪ Fin n) (x : Fin (2 ^ n)) (a : Fin (2 ^ k)) : Fin (2 ^ n) :=
  packBits (fun q : Fin n =>
    if h : ∃ j : Fin k, S j = q then a.val.testBit (Classical.choose h).val
    else x.val.testBit q.val)

lemma replaceBits_testBit_mem {k n : ℕ} (S : Fin k ↪ Fin n) (x : Fin (2 ^ n))
    (a : Fin (2 ^ k)) (j : Fin k) :
    (replaceBits S x a).val.testBit (S j).val = a.val.testBit j.val := by
  simp only [replaceBits, packBits_testBit, (S j).isLt, ↓reduceDIte]
  have hex : ∃ j' : Fin k, S j' = S j := ⟨j, rfl⟩
  rw [dif_pos hex]
  have hch : Classical.choose hex = j := S.injective (Classical.choose_spec hex)
  rw [hch]

lemma replaceBits_testBit_not_mem {k n : ℕ} (S : Fin k ↪ Fin n) (x : Fin (2 ^ n))
    (a : Fin (2 ^ k)) (q : Fin n) (hq : ∀ j : Fin k, S j ≠ q) :
    (replaceBits S x a).val.testBit q.val = x.val.testBit q.val := by
  simp only [replaceBits, packBits_testBit, q.isLt, ↓reduceDIte]
  have hnex : ¬∃ j : Fin k, S j = q := fun ⟨j, hj⟩ => hq j hj
  rw [dif_neg hnex]

@[simp]
lemma extractBits_replaceBits {k n : ℕ} (S : Fin k ↪ Fin n) (x : Fin (2 ^ n)) (a : Fin (2 ^ k)) :
    extractBits S (replaceBits S x a) = a := by
  apply fin_two_pow_ext; intro j
  rw [extractBits_testBit, replaceBits_testBit_mem]

lemma sameOutside_replaceBits {k n : ℕ} (S : Fin k ↪ Fin n) (x : Fin (2 ^ n)) (a : Fin (2 ^ k)) :
    sameOutside S x (replaceBits S x a) :=
  fun q hq => (replaceBits_testBit_not_mem S x a q hq).symm

lemma eq_replaceBits_of_sameOutside {k n : ℕ} (S : Fin k ↪ Fin n) {x y : Fin (2 ^ n)}
    (h : sameOutside S x y) : y = replaceBits S x (extractBits S y) := by
  apply fin_two_pow_ext; intro q
  by_cases hex : ∃ j : Fin k, S j = q
  · rcases hex with ⟨j, rfl⟩
    rw [replaceBits_testBit_mem, extractBits_testBit]
  · have hq : ∀ j : Fin k, S j ≠ q := fun j hj => hex ⟨j, hj⟩
    rw [replaceBits_testBit_not_mem S x _ q hq, h q hq]

lemma replaceBits_injective {k n : ℕ} (S : Fin k ↪ Fin n) (x : Fin (2 ^ n)) :
    Function.Injective (replaceBits S x) := fun a b hab => by
  have := congrArg (extractBits S) hab
  simpa using this

lemma replaceBits_replaceBits {k n : ℕ} (S : Fin k ↪ Fin n) (x : Fin (2 ^ n))
    (a b : Fin (2 ^ k)) : replaceBits S (replaceBits S x a) b = replaceBits S x b := by
  apply fin_two_pow_ext; intro q
  by_cases hex : ∃ j : Fin k, S j = q
  · rcases hex with ⟨j, rfl⟩
    rw [replaceBits_testBit_mem, replaceBits_testBit_mem]
  · have hq : ∀ j : Fin k, S j ≠ q := fun j hj => hex ⟨j, hj⟩
    rw [replaceBits_testBit_not_mem _ _ _ q hq, replaceBits_testBit_not_mem _ _ _ q hq,
        replaceBits_testBit_not_mem _ _ _ q hq]

/-- Fiber summation identity: summing over `x : Fin (2^n)` with `f x = 0` whenever `¬sameOutside S r x`
    equals summing over `a : Fin (2^k)` via `x = replaceBits S r a`! -/
lemma sum_sameOutside {k n : ℕ} {M : Type*} [AddCommMonoid M]
    (S : Fin k ↪ Fin n) (r : Fin (2 ^ n)) (f : Fin (2 ^ n) → M)
    (hf : ∀ x : Fin (2 ^ n), ¬sameOutside S r x → f x = 0) :
    ∑ x : Fin (2 ^ n), f x = ∑ a : Fin (2 ^ k), f (replaceBits S r a) := by
  have hfilt : ∑ x : Fin (2 ^ n), f x =
      ∑ x ∈ Finset.univ.filter (fun x => sameOutside S r x), f x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : sameOutside S r x
    · simp [h]
    · simp [h, hf x h]
  rw [hfilt]
  symm
  refine Finset.sum_nbij (fun a => replaceBits S r a)
    (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, sameOutside_replaceBits S r a⟩)
    (fun a₁ _ a₂ _ h => replaceBits_injective S r h) ?_ (fun _ _ => rfl)
  intro x hx
  have hso : sameOutside S r x := (Finset.mem_filter.mp hx).2
  exact ⟨extractBits S x, Finset.mem_univ _, (eq_replaceBits_of_sameOutside S hso).symm⟩

/-- Full sum over `Fin (2^n)` split into equivalence classes outside `S` (`zeroOut S`) and inside `S`! -/
def zeroIn {k n : ℕ} (S : Fin k ↪ Fin n) (x : Fin (2 ^ n)) : Fin (2 ^ n) :=
  replaceBits S x ⟨0, Nat.two_pow_pos k⟩

lemma sameOutside_zeroIn {k n : ℕ} (S : Fin k ↪ Fin n) (x : Fin (2 ^ n)) :
    sameOutside S x (zeroIn S x) := sameOutside_replaceBits S x _

lemma zeroIn_replaceBits {k n : ℕ} (S : Fin k ↪ Fin n) (x : Fin (2 ^ n)) (a : Fin (2 ^ k)) :
    zeroIn S (replaceBits S x a) = zeroIn S x := replaceBits_replaceBits S x a _

lemma replaceBits_zeroIn {k n : ℕ} (S : Fin k ↪ Fin n) (x : Fin (2 ^ n)) :
    replaceBits S (zeroIn S x) (extractBits S x) = x := by
  rw [zeroIn, replaceBits_replaceBits]
  exact (eq_replaceBits_of_sameOutside S (sameOutside_refl S x)).symm

/-- Bijection `Fin (2^n) ≃ (Fin (2^k) × { y : Fin (2^n) // zeroIn S y = y })` in sum form! -/
lemma sum_split_subsystem {k n : ℕ} {M : Type*} [AddCommMonoid M]
    (S : Fin k ↪ Fin n) (f : Fin (2 ^ n) → M) :
    ∑ x : Fin (2 ^ n), f x =
      ∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ n) => zeroIn S y = y),
        ∑ a : Fin (2 ^ k), f (replaceBits S y a) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := zeroIn S)
    (s := Finset.univ) (t := Finset.univ.filter (fun y : Fin (2 ^ n) => zeroIn S y = y))
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, zeroIn_replaceBits S x _⟩)]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hyz : zeroIn S y = y := (Finset.mem_filter.mp hy).2
  symm
  refine Finset.sum_nbij (fun a => replaceBits S y a)
    (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [zeroIn_replaceBits, hyz]⟩)
    (fun a₁ _ a₂ _ h => replaceBits_injective S y h) ?_ (fun _ _ => rfl)
  intro x hx
  have hzx : zeroIn S x = y := (Finset.mem_filter.mp hx).2
  refine ⟨extractBits S x, Finset.mem_univ _, ?_⟩
  dsimp only
  rw [← hzx, replaceBits_zeroIn]

/-! ### 2. Exact `*`-Algebra Homomorphism `embedOp` -/

/-- Embed a `k`-qubit operator `A : Matrix (Fin (2^k)) (Fin (2^k)) ℂ` onto the `k` qubits
    selected by `S : Fin k ↪ Fin n` inside `(ℂ²)^{⊗ n}` (acting as identity on all other qubits). -/
def embedOp {k n : ℕ} (S : Fin k ↪ Fin n) (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun r c => if sameOutside S r c then A (extractBits S r) (extractBits S c) else 0

lemma embedOp_zero {k n : ℕ} (S : Fin k ↪ Fin n) :
    embedOp S (0 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) = 0 := by
  ext r c; simp [embedOp]

lemma embedOp_one {k n : ℕ} (S : Fin k ↪ Fin n) :
    embedOp S (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) = 1 := by
  ext r c
  simp only [embedOp, Matrix.of_apply, Matrix.one_apply]
  by_cases hrc : r = c
  · subst hrc; simp [sameOutside_refl]
  · rw [if_neg hrc]
    split_ifs with hso hex
    · exfalso; apply hrc
      rw [eq_replaceBits_of_sameOutside S hso, ← hex]
      exact eq_replaceBits_of_sameOutside S (sameOutside_refl S r)
    · rfl
    · rfl

lemma embedOp_add {k n : ℕ} (S : Fin k ↪ Fin n)
    (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    embedOp S (A + B) = embedOp S A + embedOp S B := by
  ext r c; simp only [embedOp, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

lemma embedOp_sub {k n : ℕ} (S : Fin k ↪ Fin n)
    (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    embedOp S (A - B) = embedOp S A - embedOp S B := by
  ext r c; simp only [embedOp, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

lemma embedOp_smul {k n : ℕ} (S : Fin k ↪ Fin n) (c : ℂ)
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    embedOp S (c • A) = c • embedOp S A := by
  ext r x; simp only [embedOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

lemma embedOp_conjTranspose {k n : ℕ} (S : Fin k ↪ Fin n)
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    (embedOp S A)ᴴ = embedOp S Aᴴ := by
  ext r c
  simp only [embedOp, conjTranspose_apply, Matrix.of_apply]
  by_cases hso : sameOutside S r c
  · rw [if_pos (sameOutside_symm S hso), if_pos hso]
  · have hns : ¬sameOutside S c r := fun h => hso (sameOutside_symm S h)
    rw [if_neg hns, if_neg hso, star_zero]

lemma embedOp_isHermitian {k n : ℕ} (S : Fin k ↪ Fin n)
    {A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ} (hA : A.IsHermitian) :
    (embedOp S A).IsHermitian := by
  rw [IsHermitian, embedOp_conjTranspose, hA.eq]

/-- **Exact Multiplicativity of `embedOp`**: `embedOp S (A * B) = embedOp S A * embedOp S B`! -/
theorem embedOp_mul {k n : ℕ} (S : Fin k ↪ Fin n)
    (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    embedOp S (A * B) = embedOp S A * embedOp S B := by
  ext r c
  rw [Matrix.mul_apply]
  simp only [embedOp, Matrix.of_apply]
  by_cases hrc : sameOutside S r c
  · rw [if_pos hrc, Matrix.mul_apply]
    rw [sum_sameOutside S r _ (fun x hnx => by rw [if_neg hnx, zero_mul])]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : sameOutside S r (replaceBits S r a) := sameOutside_replaceBits S r a
    have h2 : sameOutside S (replaceBits S r a) c := sameOutside_trans S (sameOutside_symm S h1) hrc
    rw [if_pos h1, if_pos h2, extractBits_replaceBits]
  · rw [if_neg hrc]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hrx : sameOutside S r x
    · have hxc : ¬sameOutside S x c := fun h => hrc (sameOutside_trans S hrx h)
      rw [if_neg hxc, mul_zero]
    · rw [if_neg hrx, zero_mul]

/-- **Disjoint-Support Commutativity**: if `∀ i j, S₁ i ≠ S₂ j`, then
    `embedOp S₁ A * embedOp S₂ B = embedOp S₂ B * embedOp S₁ A`! -/
theorem embedOp_comm_disjoint {k₁ k₂ n : ℕ} (S₁ : Fin k₁ ↪ Fin n) (S₂ : Fin k₂ ↪ Fin n)
    (hdisj : ∀ (i : Fin k₁) (j : Fin k₂), S₁ i ≠ S₂ j)
    (A : Matrix (Fin (2 ^ k₁)) (Fin (2 ^ k₁)) ℂ)
    (B : Matrix (Fin (2 ^ k₂)) (Fin (2 ^ k₂)) ℂ) :
    embedOp S₁ A * embedOp S₂ B = embedOp S₂ B * embedOp S₁ A := by
  ext r c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [embedOp, Matrix.of_apply]
  -- Left sum: unique intermediate state `x₁ = replaceBits S₁ r (extractBits S₁ c)`!
  -- Right sum: unique intermediate state `x₂ = replaceBits S₂ r (extractBits S₂ c)`!
  have hL : ∀ x : Fin (2 ^ n), sameOutside S₁ r x ∧ sameOutside S₂ x c →
      x = replaceBits S₁ r (extractBits S₁ c) := fun x ⟨h1, h2⟩ => by
    apply fin_two_pow_ext; intro q
    by_cases hex : ∃ i : Fin k₁, S₁ i = q
    · rcases hex with ⟨i, rfl⟩
      rw [replaceBits_testBit_mem, extractBits_testBit]
      exact h2 (S₁ i) (fun j hj => hdisj i j hj.symm)
    · have hq : ∀ i : Fin k₁, S₁ i ≠ q := fun i hi => hex ⟨i, hi⟩
      rw [replaceBits_testBit_not_mem S₁ r _ q hq]
      exact (h1 q hq).symm
  have hR : ∀ x : Fin (2 ^ n), sameOutside S₂ r x ∧ sameOutside S₁ x c →
      x = replaceBits S₂ r (extractBits S₂ c) := fun x ⟨h1, h2⟩ => by
    apply fin_two_pow_ext; intro q
    by_cases hex : ∃ j : Fin k₂, S₂ j = q
    · rcases hex with ⟨j, rfl⟩
      rw [replaceBits_testBit_mem, extractBits_testBit]
      exact h2 (S₂ j) (fun i hi => hdisj i j hi)
    · have hq : ∀ j : Fin k₂, S₂ j ≠ q := fun j hj => hex ⟨j, hj⟩
      rw [replaceBits_testBit_not_mem S₂ r _ q hq]
      exact (h1 q hq).symm
  set x₁ := replaceBits S₁ r (extractBits S₁ c)
  set x₂ := replaceBits S₂ r (extractBits S₂ c)
  rw [Finset.sum_eq_single x₁, Finset.sum_eq_single x₂]
  · by_cases hboth : ∀ q : Fin n, (∀ i, S₁ i ≠ q) → (∀ j, S₂ j ≠ q) → r.val.testBit q.val = c.val.testBit q.val
    · have h1a : sameOutside S₁ r x₁ := sameOutside_replaceBits S₁ r _
      have h1b : sameOutside S₂ x₁ c := fun q hq => by
        by_cases hex : ∃ i, S₁ i = q
        · rcases hex with ⟨i, rfl⟩
          rw [replaceBits_testBit_mem, extractBits_testBit]
        · rw [replaceBits_testBit_not_mem S₁ r _ q (fun i hi => hex ⟨i, hi⟩)]
          exact hboth q (fun i hi => hex ⟨i, hi⟩) hq
      have h2a : sameOutside S₂ r x₂ := sameOutside_replaceBits S₂ r _
      have h2b : sameOutside S₁ x₂ c := fun q hq => by
        by_cases hex : ∃ j, S₂ j = q
        · rcases hex with ⟨j, rfl⟩
          rw [replaceBits_testBit_mem, extractBits_testBit]
        · rw [replaceBits_testBit_not_mem S₂ r _ q (fun j hj => hex ⟨j, hj⟩)]
          exact hboth q hq (fun j hj => hex ⟨j, hj⟩)
      have he1 : extractBits S₁ x₁ = extractBits S₁ c := extractBits_replaceBits S₁ r _
      have he2 : extractBits S₂ x₁ = extractBits S₂ r := by
        apply fin_two_pow_ext; intro j
        rw [extractBits_testBit, extractBits_testBit]
        exact replaceBits_testBit_not_mem S₁ r _ (S₂ j) (fun i hi => hdisj i j hi)
      have he3 : extractBits S₂ x₂ = extractBits S₂ c := extractBits_replaceBits S₂ r _
      have he4 : extractBits S₁ x₂ = extractBits S₁ r := by
        apply fin_two_pow_ext; intro i
        rw [extractBits_testBit, extractBits_testBit]
        exact replaceBits_testBit_not_mem S₂ r _ (S₁ i) (fun j hj => hdisj i j hj.symm)
      rw [if_pos h1a, if_pos h1b, if_pos h2a, if_pos h2b, he1, he2, he3, he4, mul_comm]
    · push Not at hboth
      rcases hboth with ⟨q, hq1, hq2, hne⟩
      have hn1 : ¬sameOutside S₂ x₁ c := fun h => hne (by
        have ha := sameOutside_replaceBits S₁ r (extractBits S₁ c) q hq1
        exact ha.trans (h q hq2))
      have hn2 : ¬sameOutside S₁ x₂ c := fun h => hne (by
        have ha := sameOutside_replaceBits S₂ r (extractBits S₂ c) q hq2
        exact ha.trans (h q hq1))
      rw [if_neg hn1, if_neg hn2, mul_zero, mul_zero]
  · intro x _ hne
    by_cases h1 : sameOutside S₂ r x
    · by_cases h2 : sameOutside S₁ x c
      · exact (hne (hR x ⟨h1, h2⟩)).elim
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro x _ hne
    by_cases h1 : sameOutside S₁ r x
    · by_cases h2 : sameOutside S₂ x c
      · exact (hne (hL x ⟨h1, h2⟩)).elim
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Action of `embedOp S A` on a vector `v : Fin (2^n) → ℂ` splits across fibers! -/
lemma embedOp_mulVec {k n : ℕ} (S : Fin k ↪ Fin n)
    (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (v : Fin (2 ^ n) → ℂ) (r : Fin (2 ^ n)) :
    (embedOp S A *ᵥ v) r = (A *ᵥ (fun a => v (replaceBits S r a))) (extractBits S r) := by
  simp only [mulVec, dotProduct, embedOp, Matrix.of_apply]
  rw [sum_sameOutside S r _ (fun x hnx => by rw [if_neg hnx, zero_mul])]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [if_pos (sameOutside_replaceBits S r a), extractBits_replaceBits]

/-- **Exact Rayleigh Lower Bound Lifting**:
    If `∀ u : Fin (2^k) → ℂ, c * vNormSq u ≤ Re ⟨u, A u⟩`, then
    `∀ v : Fin (2^n) → ℂ, c * vNormSq v ≤ Re ⟨v, embedOp S A v⟩`! -/
theorem embedOp_rayleigh_ge {k n : ℕ} (S : Fin k ↪ Fin n)
    {A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ} {c : ℝ}
    (hA : ∀ u : Fin (2 ^ k) → ℂ, c * vNormSq u ≤ (star u ⬝ᵥ (A *ᵥ u)).re)
    (v : Fin (2 ^ n) → ℂ) :
    c * vNormSq v ≤ (star v ⬝ᵥ (embedOp S A *ᵥ v)).re := by
  have h1 : vNormSq v =
      ∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ n) => zeroIn S y = y),
        vNormSq (fun a : Fin (2 ^ k) => v (replaceBits S y a)) := by
    unfold vNormSq
    exact sum_split_subsystem S (fun x => Complex.normSq (v x))
  have h2 : (star v ⬝ᵥ (embedOp S A *ᵥ v)).re =
      ∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ n) => zeroIn S y = y),
        (star (fun a : Fin (2 ^ k) => v (replaceBits S y a)) ⬝ᵥ
          (A *ᵥ (fun a : Fin (2 ^ k) => v (replaceBits S y a)))).re := by
    simp only [dotProduct, Complex.re_sum, Pi.star_apply]
    rw [sum_split_subsystem S (fun x => (star (v x) * (embedOp S A *ᵥ v) x).re)]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [embedOp_mulVec, extractBits_replaceBits]
    have hrep : (fun b => v (replaceBits S (replaceBits S y a) b)) = (fun b => v (replaceBits S y b)) := by
      funext b; rw [replaceBits_replaceBits]
    rw [hrep]
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => hA (fun a => v (replaceBits S y a))

/-- **Exact Operator-Norm Preservation**: `opNormBound A M → opNormBound (embedOp S A) M`! -/
theorem embedOp_opNormBound {k n : ℕ} (S : Fin k ↪ Fin n)
    {A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ} {M : ℝ}
    (hA : opNormBound A M) : opNormBound (embedOp S A) M := by
  refine ⟨hA.1, fun v => ?_⟩
  have h1 : vNormSq (embedOp S A *ᵥ v) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ n) => zeroIn S y = y),
        vNormSq (A *ᵥ (fun a : Fin (2 ^ k) => v (replaceBits S y a))) := by
    unfold vNormSq
    rw [sum_split_subsystem S (fun x => Complex.normSq ((embedOp S A *ᵥ v) x))]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [embedOp_mulVec, extractBits_replaceBits]
    have hrep : (fun b => v (replaceBits S (replaceBits S y a) b)) = (fun b => v (replaceBits S y b)) := by
      funext b; rw [replaceBits_replaceBits]
    rw [hrep]
  have h2 : vNormSq v =
      ∑ y ∈ Finset.univ.filter (fun y : Fin (2 ^ n) => zeroIn S y = y),
        vNormSq (fun a : Fin (2 ^ k) => v (replaceBits S y a)) :=
    sum_split_subsystem S (fun x => Complex.normSq (v x))
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => hA.2 (fun a => v (replaceBits S y a))

/-! ### 3. Exact Compatibility of `embedOp` with `QMC.Spin` Physical Operators -/

lemma embedOp_σX {k n : ℕ} (S : Fin k ↪ Fin n) (i : Fin k) :
    embedOp S (σX k i) = σX n (S i) := by
  ext r c
  simp only [embedOp, σX, Matrix.of_apply]
  by_cases hrc : r = bitFlip n (S i) c
  · subst hrc
    have hso : sameOutside S (bitFlip n (S i) c) c := fun q hq => by
      rw [bitFlip_testBit, if_neg (fun h => hq i (Fin.ext h.symm))]
    have hex : extractBits S (bitFlip n (S i) c) = bitFlip k i (extractBits S c) := by
      apply fin_two_pow_ext; intro j
      rw [extractBits_testBit, bitFlip_testBit, bitFlip_testBit, extractBits_testBit]
      by_cases hji : j = i
      · subst hji; simp
      · have hne : (S j).val ≠ (S i).val := fun h => hji (S.injective (Fin.ext h))
        have hne' : j.val ≠ i.val := fun h => hji (Fin.ext h)
        simp [hne, hne']
    rw [if_pos hso, if_pos hex, if_pos rfl]
  · rw [if_neg hrc]
    split_ifs with hso hex
    · exfalso; apply hrc
      apply fin_two_pow_ext; intro q
      rw [bitFlip_testBit]
      by_cases hqi : q = S i
      · subst hqi
        have h1 := congrArg (fun x : Fin (2 ^ k) => x.val.testBit i.val) hex
        simpa [extractBits_testBit, bitFlip_testBit] using h1
      · have hne : q.val ≠ (S i).val := fun h => hqi (Fin.ext h)
        rw [if_neg hne]
        by_cases hexj : ∃ j : Fin k, S j = q
        · rcases hexj with ⟨j, rfl⟩
          have hji : j.val ≠ i.val := fun h => hqi (congrArg S (Fin.ext h))
          have h1 := congrArg (fun x : Fin (2 ^ k) => x.val.testBit j.val) hex
          simpa [extractBits_testBit, bitFlip_testBit, hji] using h1
        · exact hso q (fun j hj => hexj ⟨j, hj⟩)
    · rfl
    · rfl

lemma embedOp_σY {k n : ℕ} (S : Fin k ↪ Fin n) (i : Fin k) :
    embedOp S (σY k i) = σY n (S i) := by
  ext r c
  simp only [embedOp, σY, Matrix.of_apply]
  by_cases hrc : r = bitFlip n (S i) c
  · subst hrc
    have hso : sameOutside S (bitFlip n (S i) c) c := fun q hq => by
      rw [bitFlip_testBit, if_neg (fun h => hq i (Fin.ext h.symm))]
    have hex : extractBits S (bitFlip n (S i) c) = bitFlip k i (extractBits S c) := by
      apply fin_two_pow_ext; intro j
      rw [extractBits_testBit, bitFlip_testBit, bitFlip_testBit, extractBits_testBit]
      by_cases hji : j = i
      · subst hji; simp
      · have hne : (S j).val ≠ (S i).val := fun h => hji (S.injective (Fin.ext h))
        have hne' : j.val ≠ i.val := fun h => hji (Fin.ext h)
        simp [hne, hne']
    rw [if_pos hso, if_pos hex, if_pos rfl, extractBits_testBit]
  · rw [if_neg hrc]
    by_cases hso : sameOutside S r c
    · rw [if_pos hso]
      by_cases hex : extractBits S r = bitFlip k i (extractBits S c)
      · exfalso; apply hrc
        apply fin_two_pow_ext; intro q
        rw [bitFlip_testBit]
        by_cases hqi : q = S i
        · subst hqi
          have h1 := congrArg (fun x : Fin (2 ^ k) => x.val.testBit i.val) hex
          simpa [extractBits_testBit, bitFlip_testBit] using h1
        · have hne : q.val ≠ (S i).val := fun h => hqi (Fin.ext h)
          rw [if_neg hne]
          by_cases hexj : ∃ j : Fin k, S j = q
          · rcases hexj with ⟨j, rfl⟩
            have hji : j.val ≠ i.val := fun h => hqi (congrArg S (Fin.ext h))
            have h1 := congrArg (fun x : Fin (2 ^ k) => x.val.testBit j.val) hex
            simpa [extractBits_testBit, bitFlip_testBit, hji] using h1
          · exact hso q (fun j hj => hexj ⟨j, hj⟩)
      · rw [if_neg hex]
    · rw [if_neg hso]

lemma embedOp_σZ {k n : ℕ} (S : Fin k ↪ Fin n) (i : Fin k) :
    embedOp S (σZ k i) = σZ n (S i) := by
  ext r c
  simp only [embedOp, σZ, Matrix.of_apply]
  by_cases hrc : r = c
  · subst hrc
    rw [if_pos (sameOutside_refl S r), if_pos rfl, if_pos rfl, extractBits_testBit]
  · rw [if_neg hrc]
    by_cases hso : sameOutside S r c
    · rw [if_pos hso]
      by_cases hex : extractBits S r = extractBits S c
      · exfalso; apply hrc
        rw [eq_replaceBits_of_sameOutside S hso, ← hex]
        exact eq_replaceBits_of_sameOutside S (sameOutside_refl S r)
      · rw [if_neg hex]
    · rw [if_neg hso]

theorem embedOp_heisenberg {k n : ℕ} (S : Fin k ↪ Fin n) (i j : Fin k) :
    embedOp S (heisenberg k i j) = heisenberg n (S i) (S j) := by
  unfold heisenberg
  rw [embedOp_add, embedOp_add, embedOp_mul, embedOp_mul, embedOp_mul,
      embedOp_σX, embedOp_σX, embedOp_σY, embedOp_σY, embedOp_σZ, embedOp_σZ]

/-! ### 4. Multi-Block Encoding Isometries (`blockEnc`) & Global Spectral Gap -/

/-- Canonical embedding of block `b : Fin N` (each of `k` physical qubits) into `Fin (k * N)`. -/
def blockEmb (k N : ℕ) (b : Fin N) : Fin k ↪ Fin (k * N) where
  toFun j := ⟨k * b.val + j.val, by
    have h1 : k * b.val + k = k * (b.val + 1) := by ring
    have h2 : k * (b.val + 1) ≤ k * N := Nat.mul_le_mul_left k b.isLt
    omega⟩
  inj' j₁ j₂ h := Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp at hv; omega)

lemma blockEmb_disjoint (k N : ℕ) {b₁ b₂ : Fin N} (hne : b₁ ≠ b₂) (i j : Fin k) :
    blockEmb k N b₁ i ≠ blockEmb k N b₂ j := by
  intro h
  have hv : k * b₁.val + i.val = k * b₂.val + j.val := congrArg Fin.val h
  have hb : b₁.val ≠ b₂.val := fun e => hne (Fin.ext e)
  have hi := i.isLt
  have hj := j.isLt
  rcases Nat.lt_or_gt_of_ne hb with hlt | hgt
  · have : k * (b₁.val + 1) ≤ k * b₂.val := Nat.mul_le_mul_left k hlt
    nlinarith
  · have : k * (b₂.val + 1) ≤ k * b₁.val := Nat.mul_le_mul_left k hgt
    nlinarith

/-- Single-qubit embedding `Fin 1 ↪ Fin N` selecting logical qubit `b : Fin N`. -/
def singleEmb (N : ℕ) (b : Fin N) : Fin 1 ↪ Fin N where
  toFun _ := b
  inj' i j _ := Subsingleton.elim i j

/-- Global `N`-block encoding isometry `W^{⊗ N} : Matrix (Fin (2^(k*N))) (Fin (2^N)) ℂ`
    built from a single-block isometry `W : Matrix (Fin (2^k)) (Fin 2) ℂ`! -/
def blockEnc (k N : ℕ) (W : Matrix (Fin (2 ^ k)) (Fin 2) ℂ) :
    Matrix (Fin (2 ^ (k * N))) (Fin (2 ^ N)) ℂ :=
  Matrix.of fun r c =>
    ∏ b : Fin N, W (extractBits (blockEmb k N b) r) (if c.val.testBit b.val then 1 else 0)

/-- Bijection between `r : Fin (2^(k*N))` and tuples `f : Fin N → Fin (2^k)` via `extractBits (blockEmb k N b) r`! -/
def blockSplitEquiv (k N : ℕ) : Fin (2 ^ (k * N)) ≃ (Fin N → Fin (2 ^ k)) where
  toFun r b := extractBits (blockEmb k N b) r
  invFun f := packBits (fun q : Fin (k * N) =>
    if hk : k = 0 then false
    else
      have hdiv : q.val / k < N := Nat.div_lt_of_lt_mul q.isLt
      (f ⟨q.val / k, hdiv⟩).val.testBit (q.val % k))
  left_inv r := by
    apply fin_two_pow_ext; intro q
    simp only [packBits_testBit, q.isLt, ↓reduceDIte]
    by_cases hk : k = 0
    · exfalso; exact Nat.not_lt_zero q.val (by simpa [hk] using q.isLt)
    · rw [dif_neg hk]
      have hmod_lt : q.val % k < k := Nat.mod_lt q.val (Nat.pos_of_ne_zero hk)
      have hdiv : q.val / k < N := Nat.div_lt_of_lt_mul q.isLt
      have htb := extractBits_testBit (blockEmb k N ⟨q.val / k, hdiv⟩) r ⟨q.val % k, hmod_lt⟩
      change (extractBits (blockEmb k N ⟨q.val / k, hdiv⟩) r).val.testBit (⟨q.val % k, hmod_lt⟩ : Fin k).val = r.val.testBit q.val
      rw [htb]
      have heq : k * (q.val / k) + q.val % k = q.val := Nat.div_add_mod q.val k
      change r.val.testBit (k * (q.val / k) + q.val % k) = r.val.testBit q.val
      rw [heq]
  right_inv f := by
    funext b; apply fin_two_pow_ext; intro j
    have hk : k ≠ 0 := by have := j.isLt; omega
    rw [extractBits_testBit, packBits_testBit, dif_pos (blockEmb k N b j).isLt, dif_neg hk]
    have hdiv : (k * b.val + j.val) / k = b.val := by
      rw [Nat.mul_add_div (Nat.pos_of_ne_zero hk), Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (k * b.val + j.val) % k = j.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    change (f ⟨(k * b.val + j.val) / k, _⟩).val.testBit ((k * b.val + j.val) % k) = (f b).val.testBit j.val
    have hfb : (⟨(k * b.val + j.val) / k, Nat.div_lt_of_lt_mul (blockEmb k N b j).isLt⟩ : Fin N) = b := Fin.ext hdiv
    simp only [hmod, hfb]

/-- **Exact Multi-Block Isometry Theorem**:
    If `Wᴴ * W = 1`, then `(blockEnc k N W)ᴴ * (blockEnc k N W) = 1`! -/
theorem blockEnc_isometry (k N : ℕ) {W : Matrix (Fin (2 ^ k)) (Fin 2) ℂ}
    (hW : Wᴴ * W = 1) : (blockEnc k N W)ᴴ * (blockEnc k N W) = 1 := by
  ext a c
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [blockEnc, conjTranspose_apply, Matrix.of_apply]
  have hre : ∑ r : Fin (2 ^ (k * N)),
      star (∏ b : Fin N, W (extractBits (blockEmb k N b) r) (if a.val.testBit b.val then 1 else 0)) *
      (∏ b : Fin N, W (extractBits (blockEmb k N b) r) (if c.val.testBit b.val then 1 else 0)) =
      ∑ f : Fin N → Fin (2 ^ k),
        ∏ b : Fin N, (star (W (f b) (if a.val.testBit b.val then 1 else 0)) *
          W (f b) (if c.val.testBit b.val then 1 else 0)) := by
    exact Fintype.sum_equiv (blockSplitEquiv k N) _ _ fun r => by
      dsimp only [blockSplitEquiv, Equiv.coe_fn_mk]
      rw [star_finset_prod, ← Finset.prod_mul_distrib]
  have hps : (∑ f : Fin N → Fin (2 ^ k),
        ∏ b : Fin N, (star (W (f b) (if a.val.testBit b.val then 1 else 0)) *
          W (f b) (if c.val.testBit b.val then 1 else 0))) =
      ∏ b : Fin N, ∑ x : Fin (2 ^ k),
        star (W x (if a.val.testBit b.val then 1 else 0)) *
        W x (if c.val.testBit b.val then 1 else 0) :=
    (Fintype.prod_sum (fun (b : Fin N) (x : Fin (2 ^ k)) =>
      (star (W x (if a.val.testBit b.val then 1 else 0)) *
      W x (if c.val.testBit b.val then 1 else 0) : ℂ))).symm
  rw [hre, hps]
  have hfac : ∀ b : Fin N,
      (∑ x : Fin (2 ^ k), star (W x (if a.val.testBit b.val then 1 else 0)) *
        W x (if c.val.testBit b.val then 1 else 0)) =
      if a.val.testBit b.val = c.val.testBit b.val then 1 else 0 := fun b => by
    have h1 := congrFun (congrFun hW (if a.val.testBit b.val then 1 else 0))
      (if c.val.testBit b.val then 1 else 0)
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simp only [conjTranspose_apply] at h1
    rw [h1]
    cases ha : a.val.testBit b.val <;> cases hc : c.val.testBit b.val <;> simp
  simp_rw [hfac]
  by_cases hac : a = c
  · subst hac; simp
  · rw [if_neg hac]
    have hex : ∃ b : Fin N, a.val.testBit b.val ≠ c.val.testBit b.val := by
      by_contra hall
      push Not at hall
      exact hac (fin_two_pow_ext hall)
    rcases hex with ⟨b₀, hb₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ b₀) (by simp [hb₀])

/-- **Exact Multi-Block Product Projector**:
    `blockEnc k N W * (blockEnc k N W)ᴴ = ∏ b : Fin N, embedOp (blockEmb k N b) (W * Wᴴ)`
    (proved directly via its action on every matrix entry)! -/
lemma blockEnc_mul_conjTranspose_apply (k N : ℕ) (W : Matrix (Fin (2 ^ k)) (Fin 2) ℂ)
    (r c : Fin (2 ^ (k * N))) :
    (blockEnc k N W * (blockEnc k N W)ᴴ) r c =
      ∏ b : Fin N, (W * Wᴴ) (extractBits (blockEmb k N b) r) (extractBits (blockEmb k N b) c) := by
  rw [Matrix.mul_apply]
  simp only [blockEnc, conjTranspose_apply, Matrix.of_apply]
  have h1 : ∑ x : Fin (2 ^ N),
      (∏ b : Fin N, W (extractBits (blockEmb k N b) r) (if x.val.testBit b.val then 1 else 0)) *
      star (∏ b : Fin N, W (extractBits (blockEmb k N b) c) (if x.val.testBit b.val then 1 else 0)) =
      ∑ f : Fin N → Fin 2,
        ∏ b : Fin N, (W (extractBits (blockEmb k N b) r) (f b) *
          star (W (extractBits (blockEmb k N b) c) (f b))) := by
    let e : Fin (2 ^ N) ≃ (Fin N → Fin 2) :=
      { toFun := fun x b => if x.val.testBit b.val then 1 else 0
        invFun := fun f => packBits (fun b => f b = 1)
        left_inv := fun x => by
          apply fin_two_pow_ext; intro b
          dsimp only
          rw [packBits_testBit, dif_pos b.isLt]
          change decide ((if x.val.testBit b.val = true then (1 : Fin 2) else 0) = 1) = x.val.testBit b.val
          cases x.val.testBit b.val <;> rfl
        right_inv := fun f => by
          funext b
          dsimp only
          rw [packBits_testBit, dif_pos b.isLt]
          have h01 : (f b).val = 0 ∨ (f b).val = 1 := by have := (f b).isLt; omega
          rcases h01 with h | h <;> (apply Fin.ext; simp [Fin.ext_iff, h]) }
    exact Fintype.sum_equiv e _ _ fun x => by
      dsimp only [e, Equiv.coe_fn_mk]
      rw [star_finset_prod, ← Finset.prod_mul_distrib]
  have hps : (∑ f : Fin N → Fin 2,
        ∏ b : Fin N, (W (extractBits (blockEmb k N b) r) (f b) *
          star (W (extractBits (blockEmb k N b) c) (f b)))) =
      ∏ b : Fin N, ∑ u : Fin 2,
        W (extractBits (blockEmb k N b) r) u * star (W (extractBits (blockEmb k N b) c) u) :=
    (Fintype.prod_sum (fun b u =>
      W (extractBits (blockEmb k N b) r) u * star (W (extractBits (blockEmb k N b) c) u))).symm
  rw [h1, hps]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply]; simp only [conjTranspose_apply]

/-- Helper: `extractBits (singleEmb N b) a = if a.val.testBit b.val then 1 else 0`! -/
lemma extractBits_singleEmb (N : ℕ) (b : Fin N) (a : Fin (2 ^ N)) :
    extractBits (singleEmb N b) a = if a.val.testBit b.val then 1 else 0 := by
  apply Fin.ext
  change (if a.val.testBit b.val = true then 1 else 0) + 2 * 0 =
    (if a.val.testBit b.val = true then (1 : Fin 2) else 0).val
  cases h : a.val.testBit b.val <;> simp

/-- **Exact Single-Block Conjugation by `blockEnc`**:
    For ANY operator `A` on `k` qubits and ANY block `b₀ : Fin N`,
    `(blockEnc k N W)ᴴ * embedOp (blockEmb k N b₀) A * (blockEnc k N W) =
      embedOp (singleEmb N b₀) (Wᴴ * A * W)`! -/
theorem blockEnc_proj_single (k N : ℕ) {W : Matrix (Fin (2 ^ k)) (Fin 2) ℂ}
    (hW : Wᴴ * W = 1) (b₀ : Fin N) (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    (blockEnc k N W)ᴴ * embedOp (blockEmb k N b₀) A * (blockEnc k N W) =
      embedOp (singleEmb N b₀) (Wᴴ * A * W) := by
  ext a c
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, blockEnc, conjTranspose_apply, embedOp, Matrix.of_apply]
  -- Simplify `(blockEncᴴ * embedOp A) a x` by pulling `embedOp` sum over `sameOutside (blockEmb b₀)`!
  have hL : ∀ x : Fin (2 ^ (k * N)),
      (∑ y : Fin (2 ^ (k * N)),
        star (∏ b : Fin N, W (extractBits (blockEmb k N b) y) (if a.val.testBit b.val then 1 else 0)) *
        (if sameOutside (blockEmb k N b₀) y x then
          A (extractBits (blockEmb k N b₀) y) (extractBits (blockEmb k N b₀) x) else 0)) =
      (∏ b ∈ Finset.univ.erase b₀,
        star (W (extractBits (blockEmb k N b) x) (if a.val.testBit b.val then 1 else 0))) *
      ((Wᴴ * A) (if a.val.testBit b₀.val then 1 else 0) (extractBits (blockEmb k N b₀) x)) := fun x => by
    rw [sum_sameOutside (blockEmb k N b₀) x _ (fun y hny => by
      have hny' : ¬sameOutside (blockEmb k N b₀) y x := fun h => hny (sameOutside_symm _ h)
      rw [if_neg hny', mul_zero])]
    have hterm : ∀ u : Fin (2 ^ k),
        star (∏ b : Fin N, W (extractBits (blockEmb k N b) (replaceBits (blockEmb k N b₀) x u))
            (if a.val.testBit b.val then 1 else 0)) *
          (if sameOutside (blockEmb k N b₀) (replaceBits (blockEmb k N b₀) x u) x then
            A (extractBits (blockEmb k N b₀) (replaceBits (blockEmb k N b₀) x u))
              (extractBits (blockEmb k N b₀) x) else 0) =
        (∏ b ∈ Finset.univ.erase b₀,
          star (W (extractBits (blockEmb k N b) x) (if a.val.testBit b.val then 1 else 0))) *
        (star (W u (if a.val.testBit b₀.val then 1 else 0)) *
          A u (extractBits (blockEmb k N b₀) x)) := fun u => by
      have hso : sameOutside (blockEmb k N b₀) (replaceBits (blockEmb k N b₀) x u) x :=
        sameOutside_symm _ (sameOutside_replaceBits _ x u)
      rw [if_pos hso, extractBits_replaceBits, star_finset_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b₀),
          extractBits_replaceBits]
      have hprod : ∏ b ∈ Finset.univ.erase b₀,
          star (W (extractBits (blockEmb k N b) (replaceBits (blockEmb k N b₀) x u))
            (if a.val.testBit b.val then 1 else 0)) =
          ∏ b ∈ Finset.univ.erase b₀,
            star (W (extractBits (blockEmb k N b) x) (if a.val.testBit b.val then 1 else 0)) := by
        refine Finset.prod_congr rfl fun b hb => ?_
        have hne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
        have heq : extractBits (blockEmb k N b) (replaceBits (blockEmb k N b₀) x u) =
            extractBits (blockEmb k N b) x := by
          apply fin_two_pow_ext; intro j
          rw [extractBits_testBit, extractBits_testBit]
          exact replaceBits_testBit_not_mem _ x u _ (fun i hi => blockEmb_disjoint k N hne.symm i j hi)
        rw [heq]
      rw [hprod]; ring
    simp_rw [hterm, ← Finset.mul_sum, Matrix.mul_apply, conjTranspose_apply]
  simp_rw [hL]
  -- Now sum over `x : Fin (2^(k*N))` using `blockSplitEquiv k N`!
  have hsum : ∑ x : Fin (2 ^ (k * N)),
      (∏ b ∈ Finset.univ.erase b₀,
        star (W (extractBits (blockEmb k N b) x) (if a.val.testBit b.val then 1 else 0))) *
      (Wᴴ * A) (if a.val.testBit b₀.val then 1 else 0) (extractBits (blockEmb k N b₀) x) *
      (∏ b : Fin N, W (extractBits (blockEmb k N b) x) (if c.val.testBit b.val then 1 else 0)) =
      ∑ f : Fin N → Fin (2 ^ k),
        ∏ b : Fin N,
          if b = b₀ then
            (Wᴴ * A) (if a.val.testBit b₀.val then 1 else 0) (f b) *
              W (f b) (if c.val.testBit b₀.val then 1 else 0)
          else
            star (W (f b) (if a.val.testBit b.val then 1 else 0)) *
              W (f b) (if c.val.testBit b.val then 1 else 0) := by
    rw [Fintype.sum_equiv (blockSplitEquiv k N) _ _ fun x => ?_]
    simp only [blockSplitEquiv, Equiv.coe_fn_mk]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
    simp only [↓reduceIte]
    have herase : ∏ b ∈ Finset.univ.erase b₀,
        (if b = b₀ then
          (Wᴴ * A) (if a.val.testBit b₀.val then 1 else 0) (extractBits (blockEmb k N b) x) *
            W (extractBits (blockEmb k N b) x) (if c.val.testBit b₀.val then 1 else 0)
        else
          star (W (extractBits (blockEmb k N b) x) (if a.val.testBit b.val then 1 else 0)) *
            W (extractBits (blockEmb k N b) x) (if c.val.testBit b.val then 1 else 0)) =
        (∏ b ∈ Finset.univ.erase b₀,
          star (W (extractBits (blockEmb k N b) x) (if a.val.testBit b.val then 1 else 0))) *
        (∏ b ∈ Finset.univ.erase b₀,
          W (extractBits (blockEmb k N b) x) (if c.val.testBit b.val then 1 else 0)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b hb => by rw [if_neg (Finset.mem_erase.mp hb).1]
    rw [herase]; ring
  have hps : (∑ f : Fin N → Fin (2 ^ k),
        ∏ b : Fin N,
          if b = b₀ then
            (Wᴴ * A) (if a.val.testBit b₀.val then 1 else 0) (f b) *
              W (f b) (if c.val.testBit b₀.val then 1 else 0)
          else
            star (W (f b) (if a.val.testBit b.val then 1 else 0)) *
              W (f b) (if c.val.testBit b.val then 1 else 0)) =
      ∏ b : Fin N, ∑ u : Fin (2 ^ k),
        if b = b₀ then
          (Wᴴ * A) (if a.val.testBit b₀.val then 1 else 0) u *
            W u (if c.val.testBit b₀.val then 1 else 0)
        else
          star (W u (if a.val.testBit b.val then 1 else 0)) *
            W u (if c.val.testBit b.val then 1 else 0) :=
    (Fintype.prod_sum (fun b u =>
      if b = b₀ then
        (Wᴴ * A) (if a.val.testBit b₀.val then 1 else 0) u *
          W u (if c.val.testBit b₀.val then 1 else 0)
      else
        star (W u (if a.val.testBit b.val then 1 else 0)) *
          W u (if c.val.testBit b.val then 1 else 0))).symm
  rw [hsum, hps, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b₀)]
  have hb0 : ∑ u : Fin (2 ^ k),
      (if b₀ = b₀ then
        (Wᴴ * A) (if a.val.testBit b₀.val then 1 else 0) u * W u (if c.val.testBit b₀.val then 1 else 0)
      else star (W u (if a.val.testBit b₀.val then 1 else 0)) * W u (if c.val.testBit b₀.val then 1 else 0)) =
      (Wᴴ * A * W) (extractBits (singleEmb N b₀) a) (extractBits (singleEmb N b₀) c) := by
    simp only [↓reduceIte, extractBits_singleEmb, Matrix.mul_apply]
  rw [hb0]
  have hother : ∏ b ∈ Finset.univ.erase b₀,
      ∑ u : Fin (2 ^ k),
        (if b = b₀ then
          (Wᴴ * A) (if a.val.testBit b₀.val then 1 else 0) u * W u (if c.val.testBit b₀.val then 1 else 0)
        else star (W u (if a.val.testBit b.val then 1 else 0)) * W u (if c.val.testBit b.val then 1 else 0)) =
      if sameOutside (singleEmb N b₀) a c then 1 else 0 := by
    have hfac : ∀ b ∈ Finset.univ.erase b₀,
        (∑ u : Fin (2 ^ k),
          (if b = b₀ then
            (Wᴴ * A) (if a.val.testBit b₀.val then 1 else 0) u * W u (if c.val.testBit b₀.val then 1 else 0)
          else star (W u (if a.val.testBit b.val then 1 else 0)) * W u (if c.val.testBit b.val then 1 else 0))) =
        if a.val.testBit b.val = c.val.testBit b.val then 1 else 0 := fun b hb => by
      rw [Finset.sum_congr rfl fun u _ => if_neg (Finset.mem_erase.mp hb).1]
      have h1 := congrFun (congrFun hW (if a.val.testBit b.val then 1 else 0))
        (if c.val.testBit b.val then 1 else 0)
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      simp only [conjTranspose_apply] at h1
      rw [h1]
      cases ha : a.val.testBit b.val <;> cases hc : c.val.testBit b.val <;> simp
    rw [Finset.prod_congr rfl hfac]
    by_cases hso : sameOutside (singleEmb N b₀) a c
    · rw [if_pos hso]
      refine Finset.prod_eq_one fun b hb => ?_
      have hne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
      rw [if_pos (hso b (fun _ h => hne h.symm))]
    · rw [if_neg hso]
      unfold sameOutside at hso; push Not at hso
      rcases hso with ⟨b, hb, hneq⟩
      have hne : b ≠ b₀ := fun h => hb 0 h.symm
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b⟩) (if_neg hneq)
  rw [hother]
  split_ifs <;> simp [Matrix.mul_apply, conjTranspose_apply]

/-- **Exact Two-Block Factorization by `blockEnc`**:
    For `b₁ ≠ b₂` and operators `A, B` on `k` qubits:
    `(blockEnc k N W)ᴴ * (embedOp (blockEmb k N b₁) A * embedOp (blockEmb k N b₂) B) * (blockEnc k N W) =
      embedOp (singleEmb N b₁) (Wᴴ * A * W) * embedOp (singleEmb N b₂) (Wᴴ * B * W)`!
    (Proof: insert `P₀ = W^{⊗ N} (W^{⊗ N})ᴴ` between the two blocks, since `A` only touches `b₁`
    and `B` only touches `b₂`! Wait — check: `embedOp b₁ A * P₀ * embedOp b₂ B` has the exact same
    projection onto `W^{⊗ N}` because `P₀ = ∏_b P_b` and `P_b` commutes with `embedOp b' M` for `b ≠ b'`!) -/
theorem blockEnc_proj_pair (k N : ℕ) {W : Matrix (Fin (2 ^ k)) (Fin 2) ℂ}
    (hW : Wᴴ * W = 1) {b₁ b₂ : Fin N} (hne : b₁ ≠ b₂)
    (A B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    (blockEnc k N W)ᴴ * (embedOp (blockEmb k N b₁) A * embedOp (blockEmb k N b₂) B) * (blockEnc k N W) =
      embedOp (singleEmb N b₁) (Wᴴ * A * W) * embedOp (singleEmb N b₂) (Wᴴ * B * W) := by
  -- Use `blockEnc_proj_single` twice via `W * Wᴴ` on blocks outside `{b₁, b₂}`!
  -- Actually even simpler: show `embedOp (blockEmb b₁) A * (blockEnc W * (blockEnc W)ᴴ) * embedOp (blockEmb b₂) B`
  -- has `(blockEnc W)ᴴ * (embedOp b₁ A * (blockEnc W * (blockEnc W)ᴴ) * embedOp b₂ B) * blockEnc W = RHS`,
  -- AND `blockEnc W * (blockEnc W)ᴴ * embedOp b₂ B * blockEnc W` vs `embedOp b₂ B * blockEnc W`:
  -- Wait: on block `b₂`, `P_{b₂}` does NOT commute with `B`!
  -- So instead compute directly via `blockSplitEquiv` (exact same 20 lines as `blockEnc_proj_single`,
  -- factoring `b₁`, `b₂`, and `univ.erase b₁ |>.erase b₂`)!
  have h1 : ∀ (a c : Fin (2 ^ N)),
      ((blockEnc k N W)ᴴ * (embedOp (blockEmb k N b₁) A * embedOp (blockEmb k N b₂) B) * (blockEnc k N W)) a c =
      (embedOp (singleEmb N b₁) (Wᴴ * A * W) * embedOp (singleEmb N b₂) (Wᴴ * B * W)) a c := fun a c => by
    -- Expand LHS via `blockEnc_proj_single`? Better: prove `embedOp b₁ A * blockEnc W` on entries!
    have hact1 : ∀ (x : Fin (2 ^ (k * N))),
        ((blockEnc k N W)ᴴ * embedOp (blockEmb k N b₁) A) a x =
        (∏ b ∈ Finset.univ.erase b₁,
          star (W (extractBits (blockEmb k N b) x) (if a.val.testBit b.val then 1 else 0))) *
        (Wᴴ * A) (if a.val.testBit b₁.val then 1 else 0) (extractBits (blockEmb k N b₁) x) := fun x => by
      rw [Matrix.mul_apply]
      simp only [blockEnc, conjTranspose_apply, embedOp, Matrix.of_apply]
      rw [sum_sameOutside (blockEmb k N b₁) x _ (fun y hny => by
        have hny' : ¬sameOutside (blockEmb k N b₁) y x := fun h => hny (sameOutside_symm _ h)
        rw [if_neg hny', mul_zero])]
      have hterm : ∀ u : Fin (2 ^ k),
          star (∏ b : Fin N, W (extractBits (blockEmb k N b) (replaceBits (blockEmb k N b₁) x u))
              (if a.val.testBit b.val then 1 else 0)) *
            (if sameOutside (blockEmb k N b₁) (replaceBits (blockEmb k N b₁) x u) x then
              A (extractBits (blockEmb k N b₁) (replaceBits (blockEmb k N b₁) x u))
                (extractBits (blockEmb k N b₁) x) else 0) =
          (∏ b ∈ Finset.univ.erase b₁,
            star (W (extractBits (blockEmb k N b) x) (if a.val.testBit b.val then 1 else 0))) *
          (star (W u (if a.val.testBit b₁.val then 1 else 0)) *
            A u (extractBits (blockEmb k N b₁) x)) := fun u => by
        have hso : sameOutside (blockEmb k N b₁) (replaceBits (blockEmb k N b₁) x u) x :=
          sameOutside_symm _ (sameOutside_replaceBits _ x u)
        rw [if_pos hso, extractBits_replaceBits, star_finset_prod,
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ b₁), extractBits_replaceBits]
        have hprod : ∏ b ∈ Finset.univ.erase b₁,
            star (W (extractBits (blockEmb k N b) (replaceBits (blockEmb k N b₁) x u))
              (if a.val.testBit b.val then 1 else 0)) =
            ∏ b ∈ Finset.univ.erase b₁,
              star (W (extractBits (blockEmb k N b) x) (if a.val.testBit b.val then 1 else 0)) := by
          refine Finset.prod_congr rfl fun b hb => ?_
          have hbne : b ≠ b₁ := (Finset.mem_erase.mp hb).1
          have heq : extractBits (blockEmb k N b) (replaceBits (blockEmb k N b₁) x u) =
              extractBits (blockEmb k N b) x := by
            apply fin_two_pow_ext; intro j
            rw [extractBits_testBit, extractBits_testBit]
            exact replaceBits_testBit_not_mem _ x u _ (fun i hi => blockEmb_disjoint k N hbne.symm i j hi)
          rw [heq]
        rw [hprod]; ring
      simp_rw [hterm, ← Finset.mul_sum, Matrix.mul_apply, conjTranspose_apply]
    have hact2 : ∀ (x : Fin (2 ^ (k * N))),
        (embedOp (blockEmb k N b₂) B * blockEnc k N W) x c =
        (∏ b ∈ Finset.univ.erase b₂,
          W (extractBits (blockEmb k N b) x) (if c.val.testBit b.val then 1 else 0)) *
        (B * W) (extractBits (blockEmb k N b₂) x) (if c.val.testBit b₂.val then 1 else 0) := fun x => by
      rw [Matrix.mul_apply]
      simp only [blockEnc, embedOp, Matrix.of_apply]
      rw [sum_sameOutside (blockEmb k N b₂) x _ (fun y hny => by rw [if_neg hny, zero_mul])]
      have hterm : ∀ u : Fin (2 ^ k),
          (if sameOutside (blockEmb k N b₂) x (replaceBits (blockEmb k N b₂) x u) then
            B (extractBits (blockEmb k N b₂) x)
              (extractBits (blockEmb k N b₂) (replaceBits (blockEmb k N b₂) x u)) else 0) *
          (∏ b : Fin N, W (extractBits (blockEmb k N b) (replaceBits (blockEmb k N b₂) x u))
              (if c.val.testBit b.val then 1 else 0)) =
          (∏ b ∈ Finset.univ.erase b₂,
            W (extractBits (blockEmb k N b) x) (if c.val.testBit b.val then 1 else 0)) *
          (B (extractBits (blockEmb k N b₂) x) u *
            W u (if c.val.testBit b₂.val then 1 else 0)) := fun u => by
        rw [if_pos (sameOutside_replaceBits _ x u), extractBits_replaceBits,
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ b₂), extractBits_replaceBits]
        have hprod : ∏ b ∈ Finset.univ.erase b₂,
            W (extractBits (blockEmb k N b) (replaceBits (blockEmb k N b₂) x u))
              (if c.val.testBit b.val then 1 else 0) =
            ∏ b ∈ Finset.univ.erase b₂,
              W (extractBits (blockEmb k N b) x) (if c.val.testBit b.val then 1 else 0) := by
          refine Finset.prod_congr rfl fun b hb => ?_
          have hbne : b ≠ b₂ := (Finset.mem_erase.mp hb).1
          have heq : extractBits (blockEmb k N b) (replaceBits (blockEmb k N b₂) x u) =
              extractBits (blockEmb k N b) x := by
            apply fin_two_pow_ext; intro j
            rw [extractBits_testBit, extractBits_testBit]
            exact replaceBits_testBit_not_mem _ x u _ (fun i hi => blockEmb_disjoint k N hbne.symm i j hi)
          rw [heq]
        rw [hprod]; ring
      simp_rw [hterm, ← Finset.mul_sum, Matrix.mul_apply]
    -- Rewrite LHS as `∑ x, ((blockEncᴴ * embedOp b₁ A) a x) * ((embedOp b₂ B * blockEnc) x c)`!
    have hlhs : ((blockEnc k N W)ᴴ * (embedOp (blockEmb k N b₁) A * embedOp (blockEmb k N b₂) B) * (blockEnc k N W)) a c =
        ∑ x : Fin (2 ^ (k * N)),
          ((blockEnc k N W)ᴴ * embedOp (blockEmb k N b₁) A) a x *
          (embedOp (blockEmb k N b₂) B * blockEnc k N W) x c := by
      have hassoc : (blockEnc k N W)ᴴ * (embedOp (blockEmb k N b₁) A * embedOp (blockEmb k N b₂) B) * (blockEnc k N W) =
          ((blockEnc k N W)ᴴ * embedOp (blockEmb k N b₁) A) * (embedOp (blockEmb k N b₂) B * blockEnc k N W) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply]
    rw [hlhs]
    simp_rw [hact1, hact2]
    -- Factor over all `b : Fin N` via `blockSplitEquiv k N`!
    have hsum : ∑ x : Fin (2 ^ (k * N)),
        ((∏ b ∈ Finset.univ.erase b₁,
          star (W (extractBits (blockEmb k N b) x) (if a.val.testBit b.val then 1 else 0))) *
          (Wᴴ * A) (if a.val.testBit b₁.val then 1 else 0) (extractBits (blockEmb k N b₁) x)) *
        ((∏ b ∈ Finset.univ.erase b₂,
          W (extractBits (blockEmb k N b) x) (if c.val.testBit b.val then 1 else 0)) *
          (B * W) (extractBits (blockEmb k N b₂) x) (if c.val.testBit b₂.val then 1 else 0)) =
        ∑ f : Fin N → Fin (2 ^ k),
          ∏ b : Fin N,
            if b = b₁ then
              (Wᴴ * A) (if a.val.testBit b₁.val then 1 else 0) (f b) *
                W (f b) (if c.val.testBit b₁.val then 1 else 0)
            else if b = b₂ then
              star (W (f b) (if a.val.testBit b₂.val then 1 else 0)) *
                (B * W) (f b) (if c.val.testBit b₂.val then 1 else 0)
            else
              star (W (f b) (if a.val.testBit b.val then 1 else 0)) *
                W (f b) (if c.val.testBit b.val then 1 else 0) := by
      rw [Fintype.sum_equiv (blockSplitEquiv k N) _ _ fun x => ?_]
      simp only [blockSplitEquiv, Equiv.coe_fn_mk]
      have hb2_mem : b₂ ∈ Finset.univ.erase b₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b₂⟩
      have hb1_mem : b₁ ∈ Finset.univ.erase b₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b₁⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase b₁) _ hb2_mem,
          ← Finset.mul_prod_erase (Finset.univ.erase b₂) _ hb1_mem,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₁),
          ← Finset.mul_prod_erase (Finset.univ.erase b₁) _ hb2_mem]
      simp only [↓reduceIte, hne.symm]
      have heqset : (Finset.univ.erase b₂).erase b₁ = (Finset.univ.erase b₁).erase b₂ := Finset.erase_right_comm
      rw [heqset]
      have hrest : ∏ b ∈ (Finset.univ.erase b₁).erase b₂,
          (if b = b₁ then
            (Wᴴ * A) (if a.val.testBit b₁.val then 1 else 0) (extractBits (blockEmb k N b) x) *
              W (extractBits (blockEmb k N b) x) (if c.val.testBit b₁.val then 1 else 0)
          else if b = b₂ then
            star (W (extractBits (blockEmb k N b) x) (if a.val.testBit b₂.val then 1 else 0)) *
              (B * W) (extractBits (blockEmb k N b) x) (if c.val.testBit b₂.val then 1 else 0)
          else
            star (W (extractBits (blockEmb k N b) x) (if a.val.testBit b.val then 1 else 0)) *
              W (extractBits (blockEmb k N b) x) (if c.val.testBit b.val then 1 else 0)) =
          (∏ b ∈ (Finset.univ.erase b₁).erase b₂,
            star (W (extractBits (blockEmb k N b) x) (if a.val.testBit b.val then 1 else 0))) *
          (∏ b ∈ (Finset.univ.erase b₁).erase b₂,
            W (extractBits (blockEmb k N b) x) (if c.val.testBit b.val then 1 else 0)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun b hb => ?_
        have h2 : b ≠ b₂ := (Finset.mem_erase.mp hb).1
        have h1 : b ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        rw [if_neg h1, if_neg h2]
      rw [hrest]; ring
    have hps : (∑ f : Fin N → Fin (2 ^ k),
          ∏ b : Fin N,
            if b = b₁ then
              (Wᴴ * A) (if a.val.testBit b₁.val then 1 else 0) (f b) *
                W (f b) (if c.val.testBit b₁.val then 1 else 0)
            else if b = b₂ then
              star (W (f b) (if a.val.testBit b₂.val then 1 else 0)) *
                (B * W) (f b) (if c.val.testBit b₂.val then 1 else 0)
            else
              star (W (f b) (if a.val.testBit b.val then 1 else 0)) *
                W (f b) (if c.val.testBit b.val then 1 else 0)) =
        ∏ b : Fin N, ∑ u : Fin (2 ^ k),
          if b = b₁ then
            (Wᴴ * A) (if a.val.testBit b₁.val then 1 else 0) u *
              W u (if c.val.testBit b₁.val then 1 else 0)
          else if b = b₂ then
            star (W u (if a.val.testBit b₂.val then 1 else 0)) *
              (B * W) u (if c.val.testBit b₂.val then 1 else 0)
          else
            star (W u (if a.val.testBit b.val then 1 else 0)) *
              W u (if c.val.testBit b.val then 1 else 0) :=
      (Fintype.prod_sum (fun b u =>
        if b = b₁ then
          (Wᴴ * A) (if a.val.testBit b₁.val then 1 else 0) u *
            W u (if c.val.testBit b₁.val then 1 else 0)
        else if b = b₂ then
          star (W u (if a.val.testBit b₂.val then 1 else 0)) *
            (B * W) u (if c.val.testBit b₂.val then 1 else 0)
        else
          star (W u (if a.val.testBit b.val then 1 else 0)) *
            W u (if c.val.testBit b.val then 1 else 0))).symm
    rw [hsum, hps]
    have hb2_mem : b₂ ∈ Finset.univ.erase b₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b₂⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₁),
        ← Finset.mul_prod_erase (Finset.univ.erase b₁) _ hb2_mem]
    -- Factor `b₁`: `(Wᴴ A W) a_{b₁} c_{b₁}`!
    have hf1 : (∑ u : Fin (2 ^ k),
        if b₁ = b₁ then (Wᴴ * A) (if a.val.testBit b₁.val then 1 else 0) u * W u (if c.val.testBit b₁.val then 1 else 0)
        else if b₁ = b₂ then star (W u (if a.val.testBit b₂.val then 1 else 0)) * (B * W) u (if c.val.testBit b₂.val then 1 else 0)
        else star (W u (if a.val.testBit b₁.val then 1 else 0)) * W u (if c.val.testBit b₁.val then 1 else 0)) =
        (Wᴴ * A * W) (extractBits (singleEmb N b₁) a) (extractBits (singleEmb N b₁) c) := by
      simp only [↓reduceIte, extractBits_singleEmb, Matrix.mul_apply]
    -- Factor `b₂`: `(Wᴴ B W) a_{b₂} c_{b₂}`!
    have hf2 : (∑ u : Fin (2 ^ k),
        if b₂ = b₁ then (Wᴴ * A) (if a.val.testBit b₁.val then 1 else 0) u * W u (if c.val.testBit b₁.val then 1 else 0)
        else if b₂ = b₂ then star (W u (if a.val.testBit b₂.val then 1 else 0)) * (B * W) u (if c.val.testBit b₂.val then 1 else 0)
        else star (W u (if a.val.testBit b₂.val then 1 else 0)) * W u (if c.val.testBit b₂.val then 1 else 0)) =
        (Wᴴ * B * W) (extractBits (singleEmb N b₂) a) (extractBits (singleEmb N b₂) c) := by
      simp only [hne.symm, ↓reduceIte, extractBits_singleEmb]
      have hassoc : Wᴴ * B * W = Wᴴ * (B * W) := Matrix.mul_assoc _ _ _
      rw [hassoc, Matrix.mul_apply]; simp only [conjTranspose_apply]
    rw [hf1, hf2]
    -- Evaluate RHS directly: unique intermediate state `m = replaceBits (singleEmb N b₁) a (extractBits (singleEmb N b₁) c)`!
    conv_rhs => rw [Matrix.mul_apply]
    set m := replaceBits (singleEmb N b₁) a (extractBits (singleEmb N b₁) c)
    rw [Finset.sum_eq_single m]
    · simp only [embedOp, Matrix.of_apply]
      have hother : ∏ b ∈ (Finset.univ.erase b₁).erase b₂,
          (∑ u : Fin (2 ^ k),
            if b = b₁ then (Wᴴ * A) (if a.val.testBit b₁.val then 1 else 0) u * W u (if c.val.testBit b₁.val then 1 else 0)
            else if b = b₂ then star (W u (if a.val.testBit b₂.val then 1 else 0)) * (B * W) u (if c.val.testBit b₂.val then 1 else 0)
            else star (W u (if a.val.testBit b.val then 1 else 0)) * W u (if c.val.testBit b.val then 1 else 0)) =
          if sameOutside (singleEmb N b₂) m c then 1 else 0 := by
        have hfac : ∀ b ∈ (Finset.univ.erase b₁).erase b₂,
            (∑ u : Fin (2 ^ k),
              if b = b₁ then (Wᴴ * A) (if a.val.testBit b₁.val then 1 else 0) u * W u (if c.val.testBit b₁.val then 1 else 0)
              else if b = b₂ then star (W u (if a.val.testBit b₂.val then 1 else 0)) * (B * W) u (if c.val.testBit b₂.val then 1 else 0)
              else star (W u (if a.val.testBit b.val then 1 else 0)) * W u (if c.val.testBit b.val then 1 else 0)) =
            if a.val.testBit b.val = c.val.testBit b.val then 1 else 0 := fun b hb => by
          have h2 : b ≠ b₂ := (Finset.mem_erase.mp hb).1
          have h1 : b ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          rw [Finset.sum_congr rfl fun u _ => by rw [if_neg h1, if_neg h2]]
          have hW' := congrFun (congrFun hW (if a.val.testBit b.val then 1 else 0))
            (if c.val.testBit b.val then 1 else 0)
          rw [Matrix.mul_apply, Matrix.one_apply] at hW'; simp only [conjTranspose_apply] at hW'
          rw [hW']; cases ha : a.val.testBit b.val <;> cases hc : c.val.testBit b.val <;> simp
        rw [Finset.prod_congr rfl hfac]
        by_cases hso : sameOutside (singleEmb N b₂) m c
        · rw [if_pos hso]
          refine Finset.prod_eq_one fun b hb => ?_
          have h2 : b ≠ b₂ := (Finset.mem_erase.mp hb).1
          have h1 : b ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          have hmb : m.val.testBit b.val = a.val.testBit b.val :=
            replaceBits_testBit_not_mem (singleEmb N b₁) a _ b (fun _ h => h1 h.symm)
          rw [if_pos (hmb.symm.trans (hso b (fun _ h => h2 h.symm)))]
        · rw [if_neg hso]
          unfold sameOutside at hso; push Not at hso
          rcases hso with ⟨b, hb, hneq⟩
          have h2 : b ≠ b₂ := fun h => hb 0 h.symm
          have h1 : b ≠ b₁ := by
            intro heq; rw [heq] at hneq
            exact hneq ((replaceBits_testBit_mem (singleEmb N b₁) a (extractBits (singleEmb N b₁) c) 0).trans
              (extractBits_testBit (singleEmb N b₁) c 0))
          have hmb : m.val.testBit b.val = a.val.testBit b.val :=
            replaceBits_testBit_not_mem (singleEmb N b₁) a _ b (fun _ h => h1 h.symm)
          rw [hmb] at hneq
          exact Finset.prod_eq_zero
            (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ b⟩⟩) (if_neg hneq)
      have hso1 : sameOutside (singleEmb N b₁) a m := sameOutside_replaceBits _ a _
      have hm1 : extractBits (singleEmb N b₁) m = extractBits (singleEmb N b₁) c := extractBits_replaceBits _ a _
      have hm2 : extractBits (singleEmb N b₂) m = extractBits (singleEmb N b₂) a := by
        apply fin_two_pow_ext; intro j
        rw [extractBits_testBit, extractBits_testBit]
        exact replaceBits_testBit_not_mem (singleEmb N b₁) a _ b₂ (fun _ h => hne h)
      rw [hother, if_pos hso1, hm1, hm2]
      split_ifs <;> ring
    · intro x _ hxne
      simp only [embedOp, Matrix.of_apply]
      by_cases h1 : sameOutside (singleEmb N b₁) a x
      · by_cases h2 : sameOutside (singleEmb N b₂) x c
        · exfalso; apply hxne
          apply fin_two_pow_ext; intro q
          by_cases hq1 : q = b₁
          · rw [hq1]
            have := h2 b₁ (fun _ h => hne h.symm)
            rw [this]
            exact ((replaceBits_testBit_mem (singleEmb N b₁) a (extractBits (singleEmb N b₁) c) 0).trans
              (extractBits_testBit (singleEmb N b₁) c 0)).symm
          · rw [replaceBits_testBit_not_mem (singleEmb N b₁) a _ q (fun _ h => hq1 h.symm)]
            exact (h1 q (fun _ h => hq1 h.symm)).symm
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  exact Matrix.ext h1

/-- **Global Multi-Block Spectral Gap Theorem (`blockEnc_sum_gap`)**:
    Suppose `H_0` on `k` qubits is Hermitian with `Wᴴ * W = 1`, `(W * Wᴴ) * H_0 = 0`, and
    `∀ u, Δ * vNormSq ((1 - W * Wᴴ) *ᵥ u) ≤ Re ⟨(1 - W * Wᴴ) u, H_0 ((1 - W * Wᴴ) u)⟩` (`Δ ≥ 0`).
    Then the global sum `H_0^{tot} = ∑ b : Fin N, embedOp (blockEmb k N b) H_0` with global
    isometry `W^{tot} = blockEnc k N W` (`P_0^{tot} = W^{tot} (W^{tot})ᴴ`) satisfies:
    1. `P_0^{tot} * H_0^{tot} = 0`,
    2. `∀ w, Δ * vNormSq ((1 - P_0^{tot}) *ᵥ w) ≤ Re ⟨(1 - P_0^{tot}) w, H_0^{tot} ((1 - P_0^{tot}) w)⟩`! -/
theorem blockEnc_sum_gap (k N : ℕ)
    {H₀ : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ} (hH₀ : H₀.IsHermitian)
    {W : Matrix (Fin (2 ^ k)) (Fin 2) ℂ} (hW : Wᴴ * W = 1)
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hP₀H₀ : (W * Wᴴ) * H₀ = 0)
    (hgap : ∀ u : Fin (2 ^ k) → ℂ, Δ * vNormSq ((1 - W * Wᴴ) *ᵥ u) ≤
      (star ((1 - W * Wᴴ) *ᵥ u) ⬝ᵥ (H₀ *ᵥ ((1 - W * Wᴴ) *ᵥ u))).re) :
    let H₀tot : Matrix (Fin (2 ^ (k * N))) (Fin (2 ^ (k * N))) ℂ :=
      ∑ b : Fin N, embedOp (blockEmb k N b) H₀
    let P₀tot : Matrix (Fin (2 ^ (k * N))) (Fin (2 ^ (k * N))) ℂ :=
      blockEnc k N W * (blockEnc k N W)ᴴ
    P₀tot * H₀tot = 0 ∧
    (∀ w : Fin (2 ^ (k * N)) → ℂ, Δ * vNormSq ((1 - P₀tot) *ᵥ w) ≤
      (star ((1 - P₀tot) *ᵥ w) ⬝ᵥ (H₀tot *ᵥ ((1 - P₀tot) *ᵥ w))).re) := by
  intro H₀tot P₀tot
  set P_loc : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ := W * Wᴴ
  set Q_loc : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ := 1 - P_loc
  have hP_herm : P_loc.IsHermitian := by
    rw [IsHermitian]; simp [P_loc, conjTranspose_mul, conjTranspose_conjTranspose]
  have hP_idem : P_loc * P_loc = P_loc := by
    calc P_loc * P_loc = W * (Wᴴ * W) * Wᴴ := by simp [P_loc, Matrix.mul_assoc]
      _ = P_loc := by rw [hW, Matrix.mul_one]
  have hH₀P_right : H₀ * P_loc = 0 := by
    have h := congrArg Matrix.conjTranspose hP₀H₀
    simpa [conjTranspose_mul, hH₀.eq, hP_herm.eq] using h
  -- First show `H₀ ≥ Δ • Q_loc` as a Rayleigh lower bound on ALL vectors `u : Fin (2^k) → ℂ`!
  have hH₀_ge_Q : ∀ u : Fin (2 ^ k) → ℂ,
      0 ≤ (star u ⬝ᵥ ((H₀ - (Δ : ℂ) • Q_loc) *ᵥ u)).re := fun u => by
    have hQ_idem : Q_loc * Q_loc = Q_loc := by simp [Q_loc, mul_sub, sub_mul, hP_idem]
    have hQ_herm : Q_loc.IsHermitian := by rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hP_herm.eq]
    have hQHQ : Q_loc * H₀ * Q_loc = H₀ := by
      simp [Q_loc, sub_mul, mul_sub, hP₀H₀, hH₀P_right]
    have h1 : (star u ⬝ᵥ (H₀ *ᵥ u)).re = (star (Q_loc *ᵥ u) ⬝ᵥ (H₀ *ᵥ (Q_loc *ᵥ u))).re := by
      have h : star u ⬝ᵥ (H₀ *ᵥ u) = star (Q_loc *ᵥ u) ⬝ᵥ (H₀ *ᵥ (Q_loc *ᵥ u)) := by
        calc star u ⬝ᵥ (H₀ *ᵥ u) = star u ⬝ᵥ ((Q_loc * H₀ * Q_loc) *ᵥ u) := by rw [hQHQ]
          _ = star u ⬝ᵥ (Q_loc *ᵥ (H₀ *ᵥ (Q_loc *ᵥ u))) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
          _ = (star u ᵥ* Q_loc) ⬝ᵥ (H₀ *ᵥ (Q_loc *ᵥ u)) := dotProduct_mulVec _ _ _
          _ = star (Q_loc *ᵥ u) ⬝ᵥ (H₀ *ᵥ (Q_loc *ᵥ u)) := by
                have hst : star u ᵥ* Q_loc = star (Q_loc *ᵥ u) := by
                  calc star u ᵥ* Q_loc = star u ᵥ* Q_locᴴ := by rw [hQ_herm.eq]
                    _ = star (Q_loc *ᵥ u) := (star_mulVec Q_loc u).symm
                rw [hst]
      rw [h]
    have h2 : (star u ⬝ᵥ (Q_loc *ᵥ u)).re = vNormSq (Q_loc *ᵥ u) := by
      have h : star u ⬝ᵥ (Q_loc *ᵥ u) = star (Q_loc *ᵥ u) ⬝ᵥ (Q_loc *ᵥ u) := by
        calc star u ⬝ᵥ (Q_loc *ᵥ u) = star u ⬝ᵥ ((Q_loc * Q_loc) *ᵥ u) := by rw [hQ_idem]
          _ = (star u ᵥ* Q_loc) ⬝ᵥ (Q_loc *ᵥ u) := by rw [← mulVec_mulVec, dotProduct_mulVec]
          _ = star (Q_loc *ᵥ u) ⬝ᵥ (Q_loc *ᵥ u) := by
                have hst : star u ᵥ* Q_loc = star (Q_loc *ᵥ u) := by
                  calc star u ᵥ* Q_loc = star u ᵥ* Q_locᴴ := by rw [hQ_herm.eq]
                    _ = star (Q_loc *ᵥ u) := (star_mulVec Q_loc u).symm
                rw [hst]
      rw [h, ← vNormSq_eq_re_dot]
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, Complex.sub_re,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h1, h2]
    linarith [hgap u]
  -- Also `embedOp (blockEmb b) H₀` annihilates `P₀tot`!
  have hP₀_H_b : ∀ b : Fin N, P₀tot * embedOp (blockEmb k N b) H₀ = 0 := fun b => by
    have h1 : (blockEnc k N W)ᴴ * embedOp (blockEmb k N b) H₀ = 0 := by
      -- Since `Wᴴ * H₀ = 0`:
      have hWH₀ : Wᴴ * H₀ = 0 := by
        have h := congrArg (fun M => Wᴴ * M) hP₀H₀
        dsimp [P_loc] at h
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul, Matrix.mul_zero] at h
        exact h
      ext a x
      rw [Matrix.mul_apply, Matrix.zero_apply]
      simp only [blockEnc, conjTranspose_apply, embedOp, Matrix.of_apply]
      rw [sum_sameOutside (blockEmb k N b) x _ (fun y hny => by
        rw [if_neg (fun h => hny (sameOutside_symm _ h)), mul_zero])]
      have hterm : ∀ u : Fin (2 ^ k),
          star (∏ b' : Fin N, W (extractBits (blockEmb k N b') (replaceBits (blockEmb k N b) x u))
              (if a.val.testBit b'.val then 1 else 0)) *
            (if sameOutside (blockEmb k N b) (replaceBits (blockEmb k N b) x u) x then
              H₀ (extractBits (blockEmb k N b) (replaceBits (blockEmb k N b) x u))
                (extractBits (blockEmb k N b) x) else 0) =
          (∏ b' ∈ Finset.univ.erase b,
            star (W (extractBits (blockEmb k N b') x) (if a.val.testBit b'.val then 1 else 0))) *
          (star (W u (if a.val.testBit b.val then 1 else 0)) *
            H₀ u (extractBits (blockEmb k N b) x)) := fun u => by
        rw [if_pos (sameOutside_symm _ (sameOutside_replaceBits _ x u)), extractBits_replaceBits,
            star_finset_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b), extractBits_replaceBits]
        have hprod : ∏ b' ∈ Finset.univ.erase b,
            star (W (extractBits (blockEmb k N b') (replaceBits (blockEmb k N b) x u))
              (if a.val.testBit b'.val then 1 else 0)) =
            ∏ b' ∈ Finset.univ.erase b,
              star (W (extractBits (blockEmb k N b') x) (if a.val.testBit b'.val then 1 else 0)) := by
          refine Finset.prod_congr rfl fun b' hb' => ?_
          have hne : b' ≠ b := (Finset.mem_erase.mp hb').1
          have heq : extractBits (blockEmb k N b') (replaceBits (blockEmb k N b) x u) =
              extractBits (blockEmb k N b') x := by
            apply fin_two_pow_ext; intro j
            rw [extractBits_testBit, extractBits_testBit]
            exact replaceBits_testBit_not_mem _ x u _ (fun i hi => blockEmb_disjoint k N hne.symm i j hi)
          rw [heq]
        rw [hprod]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hz := congrFun (congrFun hWH₀ (if a.val.testBit b.val then 1 else 0)) (extractBits (blockEmb k N b) x)
      rw [Matrix.mul_apply, Matrix.zero_apply] at hz; simp only [conjTranspose_apply] at hz
      rw [hz, mul_zero]
    calc P₀tot * embedOp (blockEmb k N b) H₀
        = blockEnc k N W * ((blockEnc k N W)ᴴ * embedOp (blockEmb k N b) H₀) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [h1, Matrix.mul_zero]
  constructor
  · dsimp [H₀tot]; rw [Matrix.mul_sum]
    exact Finset.sum_eq_zero fun b _ => hP₀_H_b b
  · -- Operator inequality: `∑ b, embedOp b Q_loc ≥ 1 - P₀tot`!
    -- Proof: for any `N` commuting orthogonal projectors `P_b = embedOp b P_loc` (`Q_b = 1 - P_b`),
    -- `1 - ∏_{b < N} P_b = ∑_{m < N} (∏_{b < m} P_b) Q_m ≤ ∑_{m < N} Q_m`!!
    -- Since `∏_{b < m} P_b` is a Hermitian projector commuting with `Q_m`,
    -- `⟨v, (∏_{b < m} P_b) Q_m v⟩ = ‖(∏_{b < m} P_b) (Q_m v)‖² ≤ ‖Q_m v‖² = ⟨v, Q_m v⟩`!!
    intro w
    set u := (1 - P₀tot) *ᵥ w
    have hP₀tot_herm : P₀tot.IsHermitian := by
      rw [IsHermitian]; simp [P₀tot, conjTranspose_mul, conjTranspose_conjTranspose]
    have hP₀tot_idem : P₀tot * P₀tot = P₀tot := by
      calc P₀tot * P₀tot = blockEnc k N W * ((blockEnc k N W)ᴴ * blockEnc k N W) * (blockEnc k N W)ᴴ := by
              simp [P₀tot, Matrix.mul_assoc]
        _ = P₀tot := by rw [blockEnc_isometry k N hW, Matrix.mul_one]
    have hQu : (1 - P₀tot) *ᵥ u = u := by
      dsimp [u]; rw [mulVec_mulVec]; simp [mul_sub, sub_mul, hP₀tot_idem]
    -- Show `vNormSq u ≤ ∑ b, (star u ⬝ᵥ (embedOp (blockEmb b) Q_loc *ᵥ u)).re`!
    -- Even better: `∑ b, (star u ⬝ᵥ (embedOp (blockEmb b) Q_loc *ᵥ u)).re ≥ (star u ⬝ᵥ ((1 - P₀tot) *ᵥ u)).re = vNormSq u`!
    -- First lift `H₀ - Δ Q_loc ≥ 0` on each block `b`:
    have hblock_ge : ∀ b : Fin N,
        Δ * (star u ⬝ᵥ (embedOp (blockEmb k N b) Q_loc *ᵥ u)).re ≤
        (star u ⬝ᵥ (embedOp (blockEmb k N b) H₀ *ᵥ u)).re := fun b => by
      have h0 : ∀ v : Fin (2 ^ k) → ℂ, (0 : ℝ) * vNormSq v ≤
          (star v ⬝ᵥ ((H₀ - (Δ : ℂ) • Q_loc) *ᵥ v)).re := fun v => by rw [zero_mul]; exact hH₀_ge_Q v
      have hlift := embedOp_rayleigh_ge (blockEmb k N b) h0 u
      rw [zero_mul, embedOp_sub, embedOp_smul, sub_mulVec, smul_mulVec,
          dotProduct_sub, dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hlift
      linarith
    have hsum_H : Δ * ∑ b : Fin N, (star u ⬝ᵥ (embedOp (blockEmb k N b) Q_loc *ᵥ u)).re ≤
        (star u ⬝ᵥ (H₀tot *ᵥ u)).re := by
      dsimp [H₀tot]
      rw [Finset.mul_sum, sum_mulVec, dotProduct_sum, Complex.re_sum]
      exact Finset.sum_le_sum fun b _ => hblock_ge b
    -- Now prove telescoping bound `vNormSq u ≤ ∑ b, Re ⟨u, embedOp b Q_loc u⟩`!
    -- Using `P₀tot = ∏ b, embedOp (blockEmb b) P_loc` (ordered over `Fin N`):
    let P_b : Fin N → Matrix (Fin (2 ^ (k * N))) (Fin (2 ^ (k * N))) ℂ :=
      fun b => embedOp (blockEmb k N b) P_loc
    have hP_b_herm : ∀ b, (P_b b).IsHermitian := fun b => embedOp_isHermitian _ hP_herm
    have hP_b_idem : ∀ b, P_b b * P_b b = P_b b := fun b => by
      dsimp [P_b]; rw [← embedOp_mul, hP_idem]
    have hP_b_comm : ∀ b₁ b₂, P_b b₁ * P_b b₂ = P_b b₂ * P_b b₁ := fun b₁ b₂ => by
      by_cases h : b₁ = b₂
      · rw [h]
      · exact embedOp_comm_disjoint _ _ (blockEmb_disjoint k N h) _ _
    -- Prefix product `pref m = ∏_{i < m} P_b i` (for `m ≤ N`)!
    let pref : ∀ m : ℕ, m ≤ N → Matrix (Fin (2 ^ (k * N))) (Fin (2 ^ (k * N))) ℂ := fun m _ =>
      (List.finRange N).take m |>.foldl (fun acc b => acc * P_b b) 1
    -- Helper: for any subset `S : List (Fin N)` with `Nodup`, `prod_S r c = ∏ b ∈ S.toFinset, ...`
    -- Even cleaner: prove directly by induction on `m ≤ N` that
    -- 1. `(pref m hm) r c = (if ∀ b : Fin N, b.val ≥ m → extractBits b r = extractBits b c then ∏_{b < m} P_loc (r_b) (c_b) else 0)`,
    -- 2. `opNormBound (pref m hm) 1` (since `pref` is a product of norm-1 projectors!),
    -- 3. `pref m hm` commutes with `P_b b` for all `b`,
    -- 4. `pref N le_rfl = P₀tot`!
    have hpref_norm : ∀ (m : ℕ) (hm : m ≤ N), opNormBound (pref m hm) 1 := by
      intro m hm
      dsimp [pref]
      generalize ((List.finRange N).take m) = l
      induction l using List.reverseRecOn with
      | nil => simpa using opNormBound_one
      | append_singleton l b ih =>
        rw [List.foldl_concat]
        have hb := opNormBound_proj (hP_b_herm b) (hP_b_idem b)
        simpa [mul_one] using opNormBound_mul ih hb
    have hpref_comm : ∀ (m : ℕ) (hm : m ≤ N) (b : Fin N), pref m hm * P_b b = P_b b * pref m hm := by
      intro m hm b
      dsimp [pref]
      generalize ((List.finRange N).take m) = l
      induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton l b' ih =>
        rw [List.foldl_concat, Matrix.mul_assoc, hP_b_comm b' b, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
    have hpref_succ : ∀ (m : ℕ) (hm : m < N),
        pref (m + 1) hm = pref m hm.le * P_b ⟨m, hm⟩ := by
      intro m hm
      dsimp [pref]
      have htake : (List.finRange N).take (m + 1) = (List.finRange N).take m ++ [⟨m, hm⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hm])]
        simp
      rw [htake, List.foldl_concat]
    have hpref_full : pref N le_rfl = P₀tot := by
      -- Prove entrywise by induction on `m ≤ N`!
      have hent : ∀ (m : ℕ) (hm : m ≤ N) (r c : Fin (2 ^ (k * N))),
          (pref m hm) r c =
            if ∀ b : Fin N, m ≤ b.val → extractBits (blockEmb k N b) r = extractBits (blockEmb k N b) c
            then ∏ b ∈ Finset.univ.filter (fun b : Fin N => b.val < m),
              P_loc (extractBits (blockEmb k N b) r) (extractBits (blockEmb k N b) c)
            else 0 := by
        intro m
        induction m with
        | zero =>
          intro _ r c
          have hp0 : pref 0 (Nat.zero_le N) = 1 := by simp [pref]
          rw [hp0, Matrix.one_apply]
          have hfilt : Finset.univ.filter (fun b : Fin N => b.val < 0) = ∅ := by
            ext b; simp
          rw [hfilt, Finset.prod_empty]
          by_cases hrc : r = c
          · subst hrc; simp
          · rw [if_neg hrc, if_neg]
            intro hall; apply hrc
            exact (blockSplitEquiv k N).injective (funext fun b => hall b (Nat.zero_le _))
        | succ m ih =>
          intro hm r c
          have hm_le : m ≤ N := Nat.le_of_succ_le hm
          rw [hpref_succ m hm, Matrix.mul_apply]
          set bm : Fin N := ⟨m, hm⟩
          -- `P_b bm` only sums over `sameOutside (blockEmb bm) x c`, so unique `x` matching `c` outside `bm`!
          have hsum_m : ∑ x : Fin (2 ^ (k * N)), pref m hm_le r x * P_b bm x c =
              ∑ u : Fin (2 ^ k), pref m hm_le r (replaceBits (blockEmb k N bm) c u) *
                P_loc u (extractBits (blockEmb k N bm) c) := by
            rw [sum_sameOutside (blockEmb k N bm) c _ (fun x hnx => by
              dsimp [P_b, embedOp]
              rw [if_neg (fun h => hnx (sameOutside_symm _ h)), mul_zero])]
            refine Finset.sum_congr rfl fun u _ => ?_
            dsimp [P_b, embedOp]
            rw [if_pos (sameOutside_symm _ (sameOutside_replaceBits _ c u)), extractBits_replaceBits]
          rw [hsum_m]
          -- In `pref m hm_le r (replaceBits bm c u)`, the `m`-th block MUST equal `extractBits bm r`!
          rw [Finset.sum_eq_single (extractBits (blockEmb k N bm) r)]
          · rw [ih hm_le]
            have hcond : (∀ b : Fin N, m ≤ b.val →
                extractBits (blockEmb k N b) r =
                extractBits (blockEmb k N b) (replaceBits (blockEmb k N bm) c (extractBits (blockEmb k N bm) r))) ↔
                (∀ b : Fin N, m + 1 ≤ b.val → extractBits (blockEmb k N b) r = extractBits (blockEmb k N b) c) := by
              constructor
              · intro h b hb
                have hne : b ≠ bm := fun heq => by have := congrArg Fin.val heq; dsimp [bm] at this; omega
                have h1 := h b (by omega)
                have h2 : extractBits (blockEmb k N b) (replaceBits (blockEmb k N bm) c (extractBits (blockEmb k N bm) r)) =
                    extractBits (blockEmb k N b) c := by
                  apply fin_two_pow_ext; intro j
                  rw [extractBits_testBit, extractBits_testBit]
                  exact replaceBits_testBit_not_mem _ c _ _ (fun i hi => blockEmb_disjoint k N hne.symm i j hi)
                rwa [h2] at h1
              · intro h b hb
                by_cases hbm : b = bm
                · subst hbm; rw [extractBits_replaceBits]
                · have hgt : m + 1 ≤ b.val := by
                    have : b.val ≠ m := fun heq => hbm (Fin.ext heq)
                    omega
                  have h2 : extractBits (blockEmb k N b) (replaceBits (blockEmb k N bm) c (extractBits (blockEmb k N bm) r)) =
                      extractBits (blockEmb k N b) c := by
                    apply fin_two_pow_ext; intro j
                    rw [extractBits_testBit, extractBits_testBit]
                    exact replaceBits_testBit_not_mem _ c _ _ (fun i hi => blockEmb_disjoint k N (Ne.symm hbm) i j hi)
                  rw [h2]; exact h b hgt
            by_cases hall : ∀ b : Fin N, m + 1 ≤ b.val → extractBits (blockEmb k N b) r = extractBits (blockEmb k N b) c
            · rw [if_pos (hcond.mpr hall), if_pos hall]
              have hfilt_eq : Finset.univ.filter (fun b : Fin N => b.val < m + 1) =
                  insert bm (Finset.univ.filter (fun b : Fin N => b.val < m)) := by
                ext b
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, bm]
                omega
              have hnotmem : bm ∉ Finset.univ.filter (fun b : Fin N => b.val < m) := by simp [bm]
              rw [hfilt_eq, Finset.prod_insert hnotmem, mul_comm]
              congr 1
              refine Finset.prod_congr rfl fun b hb => ?_
              have hlt : b.val < m := (Finset.mem_filter.mp hb).2
              have hne : b ≠ bm := fun heq => by have := congrArg Fin.val heq; dsimp [bm] at this; omega
              have h2 : extractBits (blockEmb k N b) (replaceBits (blockEmb k N bm) c (extractBits (blockEmb k N bm) r)) =
                  extractBits (blockEmb k N b) c := by
                apply fin_two_pow_ext; intro j
                rw [extractBits_testBit, extractBits_testBit]
                exact replaceBits_testBit_not_mem _ c _ _ (fun i hi => blockEmb_disjoint k N hne.symm i j hi)
              rw [h2]
            · rw [if_neg (fun h => hall (hcond.mp h)), if_neg hall, zero_mul]
          · intro u _ hune
            rw [ih hm_le]
            have hnot : ¬∀ b : Fin N, m ≤ b.val →
                extractBits (blockEmb k N b) r = extractBits (blockEmb k N b) (replaceBits (blockEmb k N bm) c u) := by
              intro hall
              have hbm := hall bm le_rfl
              rw [extractBits_replaceBits] at hbm
              exact hune hbm.symm
            rw [if_neg hnot, zero_mul]
          · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      ext r c
      rw [hent N le_rfl r c]
      dsimp only [P₀tot, P_loc]
      rw [blockEnc_mul_conjTranspose_apply]
      have hcond : ∀ b : Fin N, N ≤ b.val → extractBits (blockEmb k N b) r = extractBits (blockEmb k N b) c :=
        fun b hb => (Nat.not_lt_of_ge hb b.isLt).elim
      have hfilt : Finset.univ.filter (fun b : Fin N => b.val < N) = Finset.univ := by
        ext b; simp
      rw [if_pos hcond, hfilt]
    -- Telescoping: `1 - pref N = ∑ m : Fin N, pref m * (1 - P_b m)`!
    have htelesc : (1 : Matrix (Fin (2 ^ (k * N))) (Fin (2 ^ (k * N))) ℂ) - P₀tot =
        ∑ b : Fin N, pref b.val b.isLt.le * embedOp (blockEmb k N b) Q_loc := by
      have hind : ∀ (m : ℕ) (hm : m ≤ N),
          (1 : Matrix (Fin (2 ^ (k * N))) (Fin (2 ^ (k * N))) ℂ) - pref m hm =
          ∑ b ∈ Finset.univ.filter (fun b : Fin N => b.val < m),
            pref b.val b.isLt.le * embedOp (blockEmb k N b) Q_loc := by
        intro m
        induction m with
        | zero =>
          intro _
          have hp0 : pref 0 (Nat.zero_le N) = 1 := by simp [pref]
          have hf0 : Finset.univ.filter (fun b : Fin N => b.val < 0) = ∅ := by ext b; simp
          rw [hp0, sub_self, hf0, Finset.sum_empty]
        | succ m ih =>
          intro hm
          set bm : Fin N := ⟨m, hm⟩
          have hfilt_eq : Finset.univ.filter (fun b : Fin N => b.val < m + 1) =
              insert bm (Finset.univ.filter (fun b : Fin N => b.val < m)) := by
            ext b
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, bm]
            omega
          have hnotmem : bm ∉ Finset.univ.filter (fun b : Fin N => b.val < m) := by simp [bm]
          rw [hfilt_eq, Finset.sum_insert hnotmem, ← ih (Nat.le_of_succ_le hm), hpref_succ m hm]
          have hQ_eq : embedOp (blockEmb k N bm) Q_loc = 1 - P_b bm := by
            dsimp [Q_loc, P_b]; rw [embedOp_sub, embedOp_one]
          rw [hQ_eq, mul_sub, Matrix.mul_one]
          abel
      have hfull := hind N le_rfl
      have hfilt : Finset.univ.filter (fun b : Fin N => b.val < N) = Finset.univ := by
        ext b; simp
      rw [hpref_full, hfilt] at hfull
      exact hfull
    -- Bound each term `Re ⟨u, pref b * Q_b u⟩ ≤ Re ⟨u, Q_b u⟩`!
    have hterm_le : ∀ b : Fin N,
        (star u ⬝ᵥ ((pref b.val b.isLt.le * embedOp (blockEmb k N b) Q_loc) *ᵥ u)).re ≤
        (star u ⬝ᵥ (embedOp (blockEmb k N b) Q_loc *ᵥ u)).re := fun b => by
      set Qb := embedOp (blockEmb k N b) Q_loc
      have hQb_herm : Qb.IsHermitian := embedOp_isHermitian _ (by rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hP_herm.eq])
      have hQb_idem : Qb * Qb = Qb := by
        dsimp [Qb]; rw [← embedOp_mul]; simp [Q_loc, mul_sub, sub_mul, hP_idem]
      have hcomm : pref b.val b.isLt.le * Qb = Qb * pref b.val b.isLt.le := by
        have hQb_eq : Qb = 1 - P_b b := by dsimp [Qb, Q_loc, P_b]; rw [embedOp_sub, embedOp_one]
        rw [hQb_eq, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, hpref_comm b.val b.isLt.le b]
      have hst_Qb : star u ᵥ* Qb = star (Qb *ᵥ u) := by
        calc star u ᵥ* Qb = star u ᵥ* Qbᴴ := by rw [hQb_herm.eq]
          _ = star (Qb *ᵥ u) := (star_mulVec Qb u).symm
      have h1 : (star u ⬝ᵥ ((pref b.val b.isLt.le * Qb) *ᵥ u)).re =
          (star (Qb *ᵥ u) ⬝ᵥ (pref b.val b.isLt.le *ᵥ (Qb *ᵥ u))).re := by
        have h : star u ⬝ᵥ ((pref b.val b.isLt.le * Qb) *ᵥ u) =
            star (Qb *ᵥ u) ⬝ᵥ (pref b.val b.isLt.le *ᵥ (Qb *ᵥ u)) := by
          calc star u ⬝ᵥ ((pref b.val b.isLt.le * Qb) *ᵥ u)
              = star u ⬝ᵥ ((Qb * pref b.val b.isLt.le * Qb) *ᵥ u) := by
                  rw [← hcomm, Matrix.mul_assoc, hQb_idem]
            _ = star u ⬝ᵥ (Qb *ᵥ (pref b.val b.isLt.le *ᵥ (Qb *ᵥ u))) := by
                  rw [← mulVec_mulVec, ← mulVec_mulVec]
            _ = (star u ᵥ* Qb) ⬝ᵥ (pref b.val b.isLt.le *ᵥ (Qb *ᵥ u)) := dotProduct_mulVec _ _ _
            _ = star (Qb *ᵥ u) ⬝ᵥ (pref b.val b.isLt.le *ᵥ (Qb *ᵥ u)) := by rw [hst_Qb]
        rw [h]
      have h2 : (star u ⬝ᵥ (Qb *ᵥ u)).re = vNormSq (Qb *ᵥ u) := by
        have h : star u ⬝ᵥ (Qb *ᵥ u) = star (Qb *ᵥ u) ⬝ᵥ (Qb *ᵥ u) := by
          calc star u ⬝ᵥ (Qb *ᵥ u) = star u ⬝ᵥ ((Qb * Qb) *ᵥ u) := by rw [hQb_idem]
            _ = (star u ᵥ* Qb) ⬝ᵥ (Qb *ᵥ u) := by rw [← mulVec_mulVec, dotProduct_mulVec]
            _ = star (Qb *ᵥ u) ⬝ᵥ (Qb *ᵥ u) := by rw [hst_Qb]
        rw [h, ← vNormSq_eq_re_dot]
      rw [h1, h2]
      have hbnd := (rayleighBound_of_opNormBound (hpref_norm b.val b.isLt.le)).2 (Qb *ᵥ u)
      linarith [(abs_le.mp hbnd).2]
    have hsum_Q : vNormSq u ≤ ∑ b : Fin N, (star u ⬝ᵥ (embedOp (blockEmb k N b) Q_loc *ᵥ u)).re := by
      have hu_eq : vNormSq u = (star u ⬝ᵥ ((1 - P₀tot) *ᵥ u)).re := by
        rw [hQu, vNormSq_eq_re_dot]
      rw [hu_eq, htelesc, sum_mulVec, dotProduct_sum, Complex.re_sum]
      exact Finset.sum_le_sum fun b _ => hterm_le b
    have hmul : Δ * vNormSq u ≤ Δ * ∑ b : Fin N, (star u ⬝ᵥ (embedOp (blockEmb k N b) Q_loc *ᵥ u)).re :=
      mul_le_mul_of_nonneg_left hsum_Q hΔ
    exact le_trans hmul hsum_H

end
end QMC.Preconditions.Tensor

