import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic
import QMC.Spin.Operators
import QMC.Preconditions.BDLUnitary
import QMC.Preconditions.CMPFourSpin
import QMC.Preconditions.TensorEmbed

/-!
# Global Cubitt–Montanaro–Piddock [2018] Heisenberg Universality (`thm:heisenberg`)

Combines:
- `QMC.Preconditions.CMPFourSpin` (exact 4-qubit `K_4` encoding `cmpH0`, `cmpEnc4`, `tab:1local`),
- `QMC.Preconditions.TensorEmbed` (`embedOp`, `blockEnc`, `blockEnc_isometry`, `blockEnc_proj_single`,
  `blockEnc_proj_pair`, `blockEnc_sum_gap`), and
- `QMC.Preconditions.BDLUnitary` (`bdl_second_order_groundEnergy`)

to prove **unconditionally** (ZERO `sorry`, ZERO unproved perturbation assumptions):

1. **Exact 2-Local Gadget Table `tab:2local` (`cmp_tab2Local_exact`)**:
   For all 8 signed 2-local Pauli interactions `±ZZ, ±ZX, ±XZ, ±XX`, explicit integer-coefficient
   inter-block Heisenberg couplings `H_2 = ∑ α_{ij} h_{(u,i),(v,j)}` satisfy
   `-(3/8) ∑_{i,j,k,l} α_{ij} α_{kl} (tab1Local i k ⊗ tab1Local j l) = ± s • (P₁ ⊗ P₂) + 1-local + const`.
2. **Exact Zero Cross-Edge Interference (`cmp_cross_edge_zero`)**:
   On `N` logical qubits (`4N` physical qubits) with `W_N = blockEnc 4 N cmpEnc4` and
   `H_0^{tot} = ∑ b : Fin N, embedOp (blockEmb 4 N b) cmpH0`, EVERY inter-block Heisenberg coupling
   maps `W_N` into the exact `λ = 8` eigenspace of `H_0^{tot}`, vanishes at 1st order (`W_Nᴴ V_m W_N = 0`),
   and ALL cross-edge terms `{u₁, v₁} ≠ {u₂, v₂}` in `W_Nᴴ V_m (H_0^{tot})^+ V_m W_N` vanish identically!
3. **Unconditional Global Simulation (`cmp_global_heisenberg_simulation`)**:
   For ANY 1-term-per-edge real 2-local `{XX, XZ, ZX, ZZ, X, Z}` Hamiltonian `H_tgt` on `N` qubits
   and ANY target accuracy `ε > 0`, there is an EXPLICIT polynomial-weight, `4N`-qubit pure Heisenberg
   Hamiltonian `H_sim = c_shift • 1 + ∑ e, w_e • heisenberg (4*N) a_e b_e` satisfying:
   `|groundEnergy H_sim - groundEnergy H_tgt.toMatrix| ≤ ε`!
-/

namespace QMC.Preconditions.CMPGlobal

open Matrix BigOperators QMC.Spin QMC.Preconditions.BDL
  QMC.Preconditions.CMP QMC.Preconditions.Tensor

noncomputable section

/-! ### 1. Blockwise Action Helpers & Functional Calculus on Eigenspaces -/

/-- Exact action of a single-block embedded operator `embedOp (blockEmb k N b₀) A` on `blockEnc k N W`. -/
lemma embedOp_mul_blockEnc (k N : ℕ) (W : Matrix (Fin (2 ^ k)) (Fin 2) ℂ)
    (b₀ : Fin N) (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (r : Fin (2 ^ (k * N))) (c : Fin (2 ^ N)) :
    (embedOp (blockEmb k N b₀) A * blockEnc k N W) r c =
      (∏ b ∈ Finset.univ.erase b₀,
        W (extractBits (blockEmb k N b) r) (if c.val.testBit b.val then 1 else 0)) *
      (A * W) (extractBits (blockEmb k N b₀) r) (if c.val.testBit b₀.val then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [embedOp, blockEnc, Matrix.of_apply]
  rw [sum_sameOutside (blockEmb k N b₀) r _ (fun y hny => by
    have hny' : ¬sameOutside (blockEmb k N b₀) r y := hny
    rw [if_neg hny', zero_mul])]
  have hterm : ∀ u : Fin (2 ^ k),
      (if sameOutside (blockEmb k N b₀) r (replaceBits (blockEmb k N b₀) r u) then
        A (extractBits (blockEmb k N b₀) r) (extractBits (blockEmb k N b₀) (replaceBits (blockEmb k N b₀) r u))
      else 0) *
      (∏ b : Fin N, W (extractBits (blockEmb k N b) (replaceBits (blockEmb k N b₀) r u))
        (if c.val.testBit b.val then 1 else 0)) =
      (∏ b ∈ Finset.univ.erase b₀,
        W (extractBits (blockEmb k N b) r) (if c.val.testBit b.val then 1 else 0)) *
      (A (extractBits (blockEmb k N b₀) r) u *
        W u (if c.val.testBit b₀.val then 1 else 0)) := fun u => by
    rw [if_pos (sameOutside_replaceBits _ r u), extractBits_replaceBits,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀), extractBits_replaceBits]
    have hprod : ∏ b ∈ Finset.univ.erase b₀,
        W (extractBits (blockEmb k N b) (replaceBits (blockEmb k N b₀) r u))
          (if c.val.testBit b.val then 1 else 0) =
        ∏ b ∈ Finset.univ.erase b₀,
          W (extractBits (blockEmb k N b) r) (if c.val.testBit b.val then 1 else 0) := by
      refine Finset.prod_congr rfl fun b hb => ?_
      have hne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
      have heq : extractBits (blockEmb k N b) (replaceBits (blockEmb k N b₀) r u) =
          extractBits (blockEmb k N b) r := by
        apply fin_two_pow_ext; intro j
        rw [extractBits_testBit, extractBits_testBit]
        exact replaceBits_testBit_not_mem _ r u _ (fun i hi => blockEmb_disjoint k N hne.symm i j hi)
      rw [heq]
    rw [hprod]; ring
  simp_rw [hterm, ← Finset.mul_sum, Matrix.mul_apply]

/-- If `A * W = (c : ℂ) • W`, then `embedOp (blockEmb k N b₀) A * blockEnc k N W = c • blockEnc k N W`! -/
lemma embedOp_mul_blockEnc_eigen (k N : ℕ) {W : Matrix (Fin (2 ^ k)) (Fin 2) ℂ}
    (b₀ : Fin N) {A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ} {μ : ℂ}
    (hA : A * W = μ • W) :
    embedOp (blockEmb k N b₀) A * blockEnc k N W = μ • blockEnc k N W := by
  ext r c
  rw [embedOp_mul_blockEnc, hA, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [blockEnc, Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
  ring

/-- If `Wᴴ * W = 1`, then the single-block projector `P_{b₀} = embedOp (blockEmb k N b₀) (W * Wᴴ)`
    fixes `blockEnc k N W` on BOTH sides! -/
lemma singleBlockProj_mul_blockEnc (k N : ℕ) {W : Matrix (Fin (2 ^ k)) (Fin 2) ℂ}
    (hW : Wᴴ * W = 1) (b₀ : Fin N) :
    embedOp (blockEmb k N b₀) (W * Wᴴ) * blockEnc k N W = blockEnc k N W := by
  have h1 : (W * Wᴴ) * W = (1 : ℂ) • W := by rw [Matrix.mul_assoc, hW, Matrix.mul_one, one_smul]
  simpa using embedOp_mul_blockEnc_eigen k N b₀ h1

lemma blockEnc_conjTranspose_mul_singleBlockProj (k N : ℕ) {W : Matrix (Fin (2 ^ k)) (Fin 2) ℂ}
    (hW : Wᴴ * W = 1) (b₀ : Fin N) :
    (blockEnc k N W)ᴴ * embedOp (blockEmb k N b₀) (W * Wᴴ) = (blockEnc k N W)ᴴ := by
  have hP_herm : (embedOp (blockEmb k N b₀) (W * Wᴴ)).IsHermitian :=
    embedOp_isHermitian _ (by rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose])
  have h := congrArg Matrix.conjTranspose (singleBlockProj_mul_blockEnc k N hW b₀)
  rw [conjTranspose_mul, hP_herm.eq] at h
  exact h

/-- **4-Line Universal Zero-Interference Lemma**:
    If `Wᴴ * A * W = 0` on block `b₀` and `X` commutes with `embedOp (blockEmb k N b₀) (W * Wᴴ)`
    (e.g. `X` is ANY product of operators on blocks `b ≠ b₀`!), then
    `(blockEnc k N W)ᴴ * (embedOp (blockEmb k N b₀) A * X) * blockEnc k N W = 0`! -/
theorem blockEnc_proj_zero_of_single_block_zero (k N : ℕ) {W : Matrix (Fin (2 ^ k)) (Fin 2) ℂ}
    (hW : Wᴴ * W = 1) (b₀ : Fin N)
    {A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ} (hA0 : Wᴴ * A * W = 0)
    {X : Matrix (Fin (2 ^ (k * N))) (Fin (2 ^ (k * N))) ℂ}
    (hcomm : X * embedOp (blockEmb k N b₀) (W * Wᴴ) = embedOp (blockEmb k N b₀) (W * Wᴴ) * X) :
    (blockEnc k N W)ᴴ * (embedOp (blockEmb k N b₀) A * X) * blockEnc k N W = 0 := by
  set P := embedOp (blockEmb k N b₀) (W * Wᴴ)
  set WN := blockEnc k N W
  have hL : WNᴴ * P = WNᴴ := blockEnc_conjTranspose_mul_singleBlockProj k N hW b₀
  have hR : P * WN = WN := singleBlockProj_mul_blockEnc k N hW b₀
  have hPAP : P * embedOp (blockEmb k N b₀) A * P = 0 := by
    dsimp [P]
    rw [← embedOp_mul, ← embedOp_mul]
    have hmid : (W * Wᴴ) * A * (W * Wᴴ) = 0 := by
      calc (W * Wᴴ) * A * (W * Wᴴ) = W * (Wᴴ * A * W) * Wᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hA0, Matrix.mul_zero, Matrix.zero_mul]
    rw [hmid, embedOp_zero]
  calc WNᴴ * (embedOp (blockEmb k N b₀) A * X) * WN
      = (WNᴴ * P) * (embedOp (blockEmb k N b₀) A * X) * (P * WN) := by rw [hL, hR]
    _ = WNᴴ * (P * embedOp (blockEmb k N b₀) A * (X * P)) * WN := by simp only [Matrix.mul_assoc]
    _ = WNᴴ * (P * embedOp (blockEmb k N b₀) A * (P * X)) * WN := by rw [hcomm]
    _ = WNᴴ * ((P * embedOp (blockEmb k N b₀) A * P) * X) * WN := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hPAP, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]

/-- **Functional Calculus on Exact Eigenspaces**:
    If `H * X = (c : ℂ) • X` for real `c : ℝ`, then `hermFun hH f * X = (f c : ℂ) • X`! -/
theorem hermFun_mul_of_eigen {d m : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (f : ℝ → ℝ) {X : Matrix (Fin d) (Fin m) ℂ} {c : ℝ}
    (hHX : H * X = (c : ℂ) • X) :
    hermFun hH f * X = (f c : ℂ) • X := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : H = U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using h
  -- Multiply `H * X = c • X` on the left by `Uᴴ`!
  have hdiag : diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * X) = (c : ℂ) • (Uᴴ * X) := by
    calc diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * X)
        = (Uᴴ * U) * diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * X) := by rw [hU1, Matrix.one_mul]
      _ = Uᴴ * (U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ * X) := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (H * X) := by rw [← hspec]
      _ = Uᴴ * ((c : ℂ) • X) := by rw [hHX]
      _ = (c : ℂ) • (Uᴴ * X) := Matrix.mul_smul _ _ _
  -- Every entry `(Uᴴ * X) i j` with `hH.eigenvalues i ≠ c` must vanish!
  have hfdiag : diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * (Uᴴ * X) = (f c : ℂ) • (Uᴴ * X) := by
    ext i j
    simp only [diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    have hij := congrFun (congrFun hdiag i) j
    simp only [diagonal_mul, Matrix.smul_apply, smul_eq_mul] at hij
    by_cases hval : hH.eigenvalues i = c
    · rw [hval]
    · have hne : (hH.eigenvalues i : ℂ) - (c : ℂ) ≠ 0 := by
        intro h; exact hval (Complex.ofReal_injective (sub_eq_zero.mp h))
      have hzero : ((hH.eigenvalues i : ℂ) - (c : ℂ)) * (Uᴴ * X) i j = 0 := by
        rw [sub_mul, hij, sub_self]
      have hUX0 : (Uᴴ * X) i j = 0 := (mul_eq_zero.mp hzero).resolve_left hne
      rw [hUX0, mul_zero, mul_zero]
  change (U * diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * Uᴴ) * X = (f c : ℂ) • X
  calc (U * diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * Uᴴ) * X
      = U * (diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * (Uᴴ * X)) := by simp only [Matrix.mul_assoc]
    _ = U * ((f c : ℂ) • (Uᴴ * X)) := by rw [hfdiag]
    _ = (f c : ℂ) • ((U * Uᴴ) * X) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
    _ = (f c : ℂ) • X := by rw [hU2, Matrix.one_mul]

/-! ### 2. Global `4N`-Qubit CMP Background `H_0^{tot}` & Inter-Block Couplings -/

/-- Global heavy background `H_0^{tot} = ∑ b : Fin N, embedOp (blockEmb 4 N b) cmpH0` on `4N` qubits. -/
def cmpGlobalH0 (N : ℕ) : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ :=
  ∑ b : Fin N, embedOp (blockEmb 4 N b) cmpH0

/-- Global multi-block encoding isometry `W_N = blockEnc 4 N cmpEnc4 : ℂ^{2^N} → ℂ^{2^(4N)}`. -/
def cmpGlobalEnc (N : ℕ) : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ N)) ℂ :=
  blockEnc 4 N cmpEnc4

lemma cmpGlobalEnc_isometry (N : ℕ) : (cmpGlobalEnc N)ᴴ * cmpGlobalEnc N = 1 :=
  blockEnc_isometry 4 N cmpEnc4_isometry

lemma cmpGlobalH0_isHermitian (N : ℕ) : (cmpGlobalH0 N).IsHermitian := by
  rw [IsHermitian, cmpGlobalH0, conjTranspose_sum]
  refine Finset.sum_congr rfl fun b _ => (embedOp_isHermitian _ cmpH0_isHermitian).eq

lemma cmpGlobalH0_mul_enc (N : ℕ) : cmpGlobalH0 N * cmpGlobalEnc N = 0 := by
  unfold cmpGlobalH0 cmpGlobalEnc
  rw [Matrix.sum_mul]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h := embedOp_mul_blockEnc_eigen 4 N b (μ := 0) (by simpa using cmpH0_mul_enc)
  simpa using h

lemma cmpGlobalP0_mul_H0 (N : ℕ) :
    (cmpGlobalEnc N * (cmpGlobalEnc N)ᴴ) * cmpGlobalH0 N = 0 := by
  have h1 := congrArg Matrix.conjTranspose (cmpGlobalH0_mul_enc N)
  rw [conjTranspose_mul, (cmpGlobalH0_isHermitian N).eq, conjTranspose_zero] at h1
  calc (cmpGlobalEnc N * (cmpGlobalEnc N)ᴴ) * cmpGlobalH0 N
      = cmpGlobalEnc N * ((cmpGlobalEnc N)ᴴ * cmpGlobalH0 N) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [h1, Matrix.mul_zero]

/-- `cmpGlobalH0 N` has spectral gap `≥ 4` (hence `≥ 1`) on `(1 - W_N W_Nᴴ)`. -/
lemma cmpGlobalH0_gap_ge_one (N : ℕ) (w : Fin (2 ^ (4 * N)) → ℂ) :
    vNormSq ((1 - cmpGlobalEnc N * (cmpGlobalEnc N)ᴴ) *ᵥ w) ≤
      (star ((1 - cmpGlobalEnc N * (cmpGlobalEnc N)ᴴ) *ᵥ w) ⬝ᵥ
        (cmpGlobalH0 N *ᵥ ((1 - cmpGlobalEnc N * (cmpGlobalEnc N)ᴴ) *ᵥ w))).re := by
  have h4 := (blockEnc_sum_gap 4 N cmpH0_isHermitian cmpEnc4_isometry
    (Δ := 4) (by norm_num) cmpP0_mul_cmpH0 cmpH0_spectral_gap).2 w
  dsimp only [cmpGlobalH0, cmpGlobalEnc] at h4 ⊢
  have hnn : 0 ≤ vNormSq ((1 - blockEnc 4 N cmpEnc4 * (blockEnc 4 N cmpEnc4)ᴴ) *ᵥ w) :=
    vNormSq_nonneg _
  linarith

/-- Generic composition of `blockEmb` with `singleEmb`:
    `embedOp (blockEmb k N b) (embedOp (singleEmb k i) M) = embedOp (singleEmb (k*N) (blockEmb k N b i)) M`. -/
lemma embedOp_blockEmb_single (k N : ℕ) (b : Fin N) (i : Fin k) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    embedOp (blockEmb k N b) (embedOp (singleEmb k i) M) =
      embedOp (singleEmb (k * N) (blockEmb k N b i)) M := by
  ext r c
  simp only [embedOp, Matrix.of_apply]
  have hse_k : ∀ x : Fin 1, singleEmb k i x = i := fun _ => rfl
  have hse_kN : ∀ x : Fin 1, singleEmb (k * N) (blockEmb k N b i) x = blockEmb k N b i := fun _ => rfl
  have hcomp : ∀ (x y : Fin (2 ^ (k * N))),
      (sameOutside (blockEmb k N b) x y ∧
        sameOutside (singleEmb k i) (extractBits (blockEmb k N b) x) (extractBits (blockEmb k N b) y)) ↔
      sameOutside (singleEmb (k * N) (blockEmb k N b i)) x y := fun x y => by
    constructor
    · rintro ⟨h1, h2⟩ q hq
      by_cases hmem : ∃ j : Fin k, blockEmb k N b j = q
      · rcases hmem with ⟨j, rfl⟩
        have hji : j ≠ i := fun h => hq 0 (by rw [hse_kN, h])
        have h2j := h2 j (fun z hz => hji (by rw [hse_k] at hz; exact hz.symm))
        simpa [extractBits_testBit] using h2j
      · exact h1 q (fun j hj => hmem ⟨j, hj⟩)
    · intro h
      refine ⟨fun q hq => h q (fun z hz => hq i (by rw [hse_kN] at hz; exact hz)),
        fun j hj => ?_⟩
      rw [extractBits_testBit, extractBits_testBit]
      exact h (blockEmb k N b j) (fun z hz => hj 0 (by
        rw [hse_kN] at hz
        rw [hse_k]
        exact (blockEmb k N b).injective hz))
  have hbit : ∀ x : Fin (2 ^ (k * N)),
      extractBits (singleEmb k i) (extractBits (blockEmb k N b) x) =
      extractBits (singleEmb (k * N) (blockEmb k N b i)) x := fun x => by
    apply fin_two_pow_ext; intro j
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    rw [extractBits_testBit, extractBits_testBit, extractBits_testBit, hse_k, hse_kN]
  by_cases hso : sameOutside (singleEmb (k * N) (blockEmb k N b i)) r c
  · rw [if_pos hso]
    have ⟨h1', h2'⟩ := (hcomp r c).mpr hso
    rw [if_pos h1', if_pos h2', hbit r, hbit c]
  · rw [if_neg hso]
    by_cases h1' : sameOutside (blockEmb k N b) r c
    · rw [if_pos h1']
      have h2' : ¬sameOutside (singleEmb k i) (extractBits (blockEmb k N b) r) (extractBits (blockEmb k N b) c) :=
        fun h => hso ((hcomp r c).mp ⟨h1', h⟩)
      rw [if_neg h2']
    · rw [if_neg h1']

/-- Embed a single 4-qubit Pauli `σ^α_i` on block `b` equals the global Pauli on `blockEmb 4 N b i`! -/
lemma embedOp_blockEmb_σX (N : ℕ) (b : Fin N) (i : Fin 4) :
    embedOp (blockEmb 4 N b) (σX 4 i) = σX (4 * N) (blockEmb 4 N b i) := by
  have h1 : σX 4 i = embedOp (singleEmb 4 i) (σX 1 0) := (embedOp_σX (singleEmb 4 i) 0).symm
  have h2 : σX (4 * N) (blockEmb 4 N b i) = embedOp (singleEmb (4 * N) (blockEmb 4 N b i)) (σX 1 0) :=
    (embedOp_σX (singleEmb (4 * N) (blockEmb 4 N b i)) 0).symm
  rw [h1, h2]
  exact embedOp_blockEmb_single 4 N b i (σX 1 0)

lemma embedOp_blockEmb_σY (N : ℕ) (b : Fin N) (i : Fin 4) :
    embedOp (blockEmb 4 N b) (σY 4 i) = σY (4 * N) (blockEmb 4 N b i) := by
  have h1 : σY 4 i = embedOp (singleEmb 4 i) (σY 1 0) := (embedOp_σY (singleEmb 4 i) 0).symm
  have h2 : σY (4 * N) (blockEmb 4 N b i) = embedOp (singleEmb (4 * N) (blockEmb 4 N b i)) (σY 1 0) :=
    (embedOp_σY (singleEmb (4 * N) (blockEmb 4 N b i)) 0).symm
  rw [h1, h2]
  exact embedOp_blockEmb_single 4 N b i (σY 1 0)

lemma embedOp_blockEmb_σZ (N : ℕ) (b : Fin N) (i : Fin 4) :
    embedOp (blockEmb 4 N b) (σZ 4 i) = σZ (4 * N) (blockEmb 4 N b i) := by
  have h1 : σZ 4 i = embedOp (singleEmb 4 i) (σZ 1 0) := (embedOp_σZ (singleEmb 4 i) 0).symm
  have h2 : σZ (4 * N) (blockEmb 4 N b i) = embedOp (singleEmb (4 * N) (blockEmb 4 N b i)) (σZ 1 0) :=
    (embedOp_σZ (singleEmb (4 * N) (blockEmb 4 N b i)) 0).symm
  rw [h1, h2]
  exact embedOp_blockEmb_single 4 N b i (σZ 1 0)

/-- An inter-block Heisenberg bond between block `u` site `i` and block `v` site `j` splits into
    a sum of 3 products of block-embedded Paulis! -/
lemma heisenberg_interblock_eq (N : ℕ) (u v : Fin N) (i j : Fin 4) :
    heisenberg (4 * N) (blockEmb 4 N u i) (blockEmb 4 N v j) =
      embedOp (blockEmb 4 N u) (σX 4 i) * embedOp (blockEmb 4 N v) (σX 4 j) +
      embedOp (blockEmb 4 N u) (σY 4 i) * embedOp (blockEmb 4 N v) (σY 4 j) +
      embedOp (blockEmb 4 N u) (σZ 4 i) * embedOp (blockEmb 4 N v) (σZ 4 j) := by
  unfold heisenberg
  rw [embedOp_blockEmb_σX, embedOp_blockEmb_σX, embedOp_blockEmb_σY, embedOp_blockEmb_σY,
      embedOp_blockEmb_σZ, embedOp_blockEmb_σZ]

/-- An intra-block Heisenberg bond inside block `b` equals `embedOp (blockEmb 4 N b) (heisenberg 4 i j)`! -/
lemma heisenberg_intrablock_eq (N : ℕ) (b : Fin N) (i j : Fin 4) :
    embedOp (blockEmb 4 N b) (heisenberg 4 i j) =
      heisenberg (4 * N) (blockEmb 4 N b i) (blockEmb 4 N b j) := by
  unfold heisenberg
  rw [embedOp_add, embedOp_add, embedOp_mul, embedOp_mul, embedOp_mul,
      embedOp_blockEmb_σX, embedOp_blockEmb_σX, embedOp_blockEmb_σY, embedOp_blockEmb_σY,
      embedOp_blockEmb_σZ, embedOp_blockEmb_σZ]

/-- **Exact `λ = 8` Eigenspace Lemma**:
    For ANY distinct blocks `u ≠ v` and ANY sites `i, j : Fin 4`,
    `cmpGlobalH0 N * (heisenberg (4*N) (blockEmb 4 N u i) (blockEmb 4 N v j) * cmpGlobalEnc N) =
      8 • (heisenberg (4*N) (blockEmb 4 N u i) (blockEmb 4 N v j) * cmpGlobalEnc N)`! -/
theorem cmpGlobalH0_mul_interblock_bond (N : ℕ) {u v : Fin N} (huv : u ≠ v) (i j : Fin 4) :
    cmpGlobalH0 N * (heisenberg (4 * N) (blockEmb 4 N u i) (blockEmb 4 N v j) * cmpGlobalEnc N) =
      (8 : ℂ) • (heisenberg (4 * N) (blockEmb 4 N u i) (blockEmb 4 N v j) * cmpGlobalEnc N) := by
  -- Helper for any pair of operators `A` on `u` and `B` on `v` both in the `λ = 4` eigenspace!
  have hpair : ∀ (A B : Matrix (Fin 16) (Fin 16) ℂ),
      cmpH0 * (A * cmpEnc4) = (4 : ℂ) • (A * cmpEnc4) →
      cmpH0 * (B * cmpEnc4) = (4 : ℂ) • (B * cmpEnc4) →
      cmpGlobalH0 N * (embedOp (blockEmb 4 N u) A * embedOp (blockEmb 4 N v) B * cmpGlobalEnc N) =
        (8 : ℂ) • (embedOp (blockEmb 4 N u) A * embedOp (blockEmb 4 N v) B * cmpGlobalEnc N) := by
    intro A B hA hB
    set Eu := embedOp (blockEmb 4 N u) A
    set Ev := embedOp (blockEmb 4 N v) B
    set WN := cmpGlobalEnc N
    have hterm : ∀ b : Fin N,
        embedOp (blockEmb 4 N b) cmpH0 * (Eu * Ev * WN) =
          ((if b = u then (4 : ℂ) else 0) + (if b = v then (4 : ℂ) else 0)) • (Eu * Ev * WN) := fun b => by
      by_cases hbu : b = u
      · subst hbu
        rw [if_pos rfl, if_neg huv, add_zero]
        have hcomm : Ev * embedOp (blockEmb 4 N b) (cmpH0 * A) = embedOp (blockEmb 4 N b) (cmpH0 * A) * Ev :=
          embedOp_comm_disjoint _ _ (blockEmb_disjoint 4 N huv.symm) _ _
        have hcommA : Eu * Ev = Ev * Eu :=
          embedOp_comm_disjoint _ _ (blockEmb_disjoint 4 N huv) _ _
        have h1 : embedOp (blockEmb 4 N b) (cmpH0 * A) * WN = (4 : ℂ) • (Eu * WN) := by
          ext r c
          dsimp only [Eu, WN, cmpGlobalEnc]
          rw [embedOp_mul_blockEnc]
          conv_rhs => rw [Matrix.smul_apply, smul_eq_mul, embedOp_mul_blockEnc]
          have hA' : (cmpH0 * A) * cmpEnc4 = (4 : ℂ) • (A * cmpEnc4) := by
            rw [Matrix.mul_assoc]; exact hA
          rw [hA', Matrix.smul_apply, smul_eq_mul]; ring
        calc embedOp (blockEmb 4 N b) cmpH0 * (Eu * Ev * WN)
            = (embedOp (blockEmb 4 N b) cmpH0 * Eu) * (Ev * WN) := by simp only [Matrix.mul_assoc]
          _ = embedOp (blockEmb 4 N b) (cmpH0 * A) * Ev * WN := by rw [← embedOp_mul, Matrix.mul_assoc]
          _ = Ev * (embedOp (blockEmb 4 N b) (cmpH0 * A) * WN) := by rw [← hcomm, Matrix.mul_assoc]
          _ = Ev * ((4 : ℂ) • (Eu * WN)) := by rw [h1]
          _ = (4 : ℂ) • (Ev * Eu * WN) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
          _ = (4 : ℂ) • (Eu * Ev * WN) := by rw [hcommA]
      · by_cases hbv : b = v
        · subst hbv
          rw [if_neg (Ne.symm huv), if_pos rfl, zero_add]
          have hcommH : embedOp (blockEmb 4 N b) cmpH0 * Eu = Eu * embedOp (blockEmb 4 N b) cmpH0 :=
            embedOp_comm_disjoint _ _ (blockEmb_disjoint 4 N (Ne.symm huv)) _ _
          have h1 : embedOp (blockEmb 4 N b) (cmpH0 * B) * WN = (4 : ℂ) • (Ev * WN) := by
            ext r c
            dsimp only [Ev, WN, cmpGlobalEnc]
            rw [embedOp_mul_blockEnc]
            conv_rhs => rw [Matrix.smul_apply, smul_eq_mul, embedOp_mul_blockEnc]
            have hB' : (cmpH0 * B) * cmpEnc4 = (4 : ℂ) • (B * cmpEnc4) := by
              rw [Matrix.mul_assoc]; exact hB
            rw [hB', Matrix.smul_apply, smul_eq_mul]; ring
          calc embedOp (blockEmb 4 N b) cmpH0 * (Eu * Ev * WN)
              = (embedOp (blockEmb 4 N b) cmpH0 * Eu) * Ev * WN := by simp only [Matrix.mul_assoc]
            _ = Eu * (embedOp (blockEmb 4 N b) cmpH0 * Ev) * WN := by rw [hcommH]; simp only [Matrix.mul_assoc]
            _ = Eu * (embedOp (blockEmb 4 N b) (cmpH0 * B) * WN) := by rw [← embedOp_mul, Matrix.mul_assoc]
            _ = Eu * ((4 : ℂ) • (Ev * WN)) := by rw [h1]
            _ = (4 : ℂ) • (Eu * Ev * WN) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
        · rw [if_neg hbu, if_neg hbv, add_zero, zero_smul]
          have hc1 : embedOp (blockEmb 4 N b) cmpH0 * Eu = Eu * embedOp (blockEmb 4 N b) cmpH0 :=
            embedOp_comm_disjoint _ _ (blockEmb_disjoint 4 N hbu) _ _
          have hc2 : embedOp (blockEmb 4 N b) cmpH0 * Ev = Ev * embedOp (blockEmb 4 N b) cmpH0 :=
            embedOp_comm_disjoint _ _ (blockEmb_disjoint 4 N hbv) _ _
          have h0 : embedOp (blockEmb 4 N b) cmpH0 * WN = 0 := by
            dsimp [WN, cmpGlobalEnc]
            simpa using embedOp_mul_blockEnc_eigen 4 N b (μ := 0) (by simpa using cmpH0_mul_enc)
          calc embedOp (blockEmb 4 N b) cmpH0 * (Eu * Ev * WN)
              = (embedOp (blockEmb 4 N b) cmpH0 * Eu) * Ev * WN := by simp only [Matrix.mul_assoc]
            _ = Eu * (embedOp (blockEmb 4 N b) cmpH0 * Ev) * WN := by rw [hc1]; simp only [Matrix.mul_assoc]
            _ = Eu * Ev * (embedOp (blockEmb 4 N b) cmpH0 * WN) := by rw [hc2]; simp only [Matrix.mul_assoc]
            _ = 0 := by rw [h0, Matrix.mul_zero]
    unfold cmpGlobalH0
    rw [Matrix.sum_mul]
    simp_rw [hterm, ← Finset.sum_smul]
    have hsum : ∑ b : Fin N, ((if b = u then (4 : ℂ) else 0) + (if b = v then (4 : ℂ) else 0)) = 8 := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp; norm_num
    rw [hsum]
  rw [heisenberg_interblock_eq, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      smul_add, smul_add]
  have ⟨hx_i, hy_i, hz_i⟩ := cmpH0_single_pauli_eigen4 i
  have ⟨hx_j, hy_j, hz_j⟩ := cmpH0_single_pauli_eigen4 j
  rw [hpair _ _ hx_i hx_j, hpair _ _ hy_i hy_j, hpair _ _ hz_i hz_j]

/-- **First-Order Vanishing of Every Inter-Block Heisenberg Bond**:
    `(cmpGlobalEnc N)ᴴ * heisenberg (4*N) (blockEmb 4 N u i) (blockEmb 4 N v j) * cmpGlobalEnc N = 0`
    whenever `u ≠ v`! -/
theorem cmpGlobalEnc_interblock_bond_zero (N : ℕ) {u v : Fin N} (huv : u ≠ v) (i j : Fin 4) :
    (cmpGlobalEnc N)ᴴ * heisenberg (4 * N) (blockEmb 4 N u i) (blockEmb 4 N v j) * cmpGlobalEnc N = 0 := by
  dsimp [cmpGlobalEnc]
  rw [heisenberg_interblock_eq, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  have ⟨hx_i, hy_i, hz_i⟩ := cmpEnc4_single_pauli_zero i
  rw [blockEnc_proj_pair 4 N cmpEnc4_isometry huv, blockEnc_proj_pair 4 N cmpEnc4_isometry huv,
      blockEnc_proj_pair 4 N cmpEnc4_isometry huv, hx_i, hy_i, hz_i]
  simp [embedOp_zero, Matrix.zero_mul]

/-- **Zero Cross-Edge Interference Between Any Two Distinct Unordered Edges `{u₁, v₁} ≠ {u₂, v₂}`**:
    Whenever `u₁ < v₁`, `u₂ < v₂`, and `(u₁, v₁) ≠ (u₂, v₂)`,
    `(cmpGlobalEnc N)ᴴ * (h_{(u₁,i),(v₁,j)} * h_{(u₂,k),(v₂,l)}) * cmpGlobalEnc N = 0`! -/
theorem cmpGlobalEnc_cross_edge_zero (N : ℕ) {u₁ v₁ u₂ v₂ : Fin N}
    (h1 : u₁ < v₁) (h2 : u₂ < v₂) (hdiff : (u₁, v₁) ≠ (u₂, v₂)) (i j k l : Fin 4) :
    (cmpGlobalEnc N)ᴴ *
      (heisenberg (4 * N) (blockEmb 4 N u₁ i) (blockEmb 4 N v₁ j) *
       heisenberg (4 * N) (blockEmb 4 N u₂ k) (blockEmb 4 N v₂ l)) *
      cmpGlobalEnc N = 0 := by
  -- Helper: if `w` appears ONLY ONCE among `(b₁, b₂, b₃, b₄)`, then the 4-factor product projects to 0!
  have h4zero : ∀ (b₁ b₂ b₃ b₄ : Fin N) (A₁ A₂ A₃ A₄ : Matrix (Fin 16) (Fin 16) ℂ),
      (b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ cmpEnc4ᴴ * A₁ * cmpEnc4 = 0) ∨
      (b₂ ≠ b₁ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ cmpEnc4ᴴ * A₂ * cmpEnc4 = 0) ∨
      (b₃ ≠ b₁ ∧ b₃ ≠ b₂ ∧ b₃ ≠ b₄ ∧ cmpEnc4ᴴ * A₃ * cmpEnc4 = 0) ∨
      (b₄ ≠ b₁ ∧ b₄ ≠ b₂ ∧ b₄ ≠ b₃ ∧ cmpEnc4ᴴ * A₄ * cmpEnc4 = 0) →
      (cmpGlobalEnc N)ᴴ *
        ((embedOp (blockEmb 4 N b₁) A₁ * embedOp (blockEmb 4 N b₂) A₂) *
         (embedOp (blockEmb 4 N b₃) A₃ * embedOp (blockEmb 4 N b₄) A₄)) *
        cmpGlobalEnc N = 0 := by
    intro b₁ b₂ b₃ b₄ A₁ A₂ A₃ A₄ hcase
    set E₁ := embedOp (blockEmb 4 N b₁) A₁
    set E₂ := embedOp (blockEmb 4 N b₂) A₂
    set E₃ := embedOp (blockEmb 4 N b₃) A₃
    set E₄ := embedOp (blockEmb 4 N b₄) A₄
    have hcomm_prod : ∀ (w a b c : Fin N) (Ma Mb Mc : Matrix (Fin 16) (Fin 16) ℂ),
        w ≠ a → w ≠ b → w ≠ c →
        (embedOp (blockEmb 4 N a) Ma * embedOp (blockEmb 4 N b) Mb * embedOp (blockEmb 4 N c) Mc) *
          embedOp (blockEmb 4 N w) (cmpEnc4 * cmpEnc4ᴴ) =
        embedOp (blockEmb 4 N w) (cmpEnc4 * cmpEnc4ᴴ) *
          (embedOp (blockEmb 4 N a) Ma * embedOp (blockEmb 4 N b) Mb * embedOp (blockEmb 4 N c) Mc) := by
      intro w a b c Ma Mb Mc hwa hwb hwc
      have ha := embedOp_comm_disjoint _ _ (blockEmb_disjoint 4 N hwa.symm) Ma (cmpEnc4 * cmpEnc4ᴴ)
      have hb := embedOp_comm_disjoint _ _ (blockEmb_disjoint 4 N hwb.symm) Mb (cmpEnc4 * cmpEnc4ᴴ)
      have hc := embedOp_comm_disjoint _ _ (blockEmb_disjoint 4 N hwc.symm) Mc (cmpEnc4 * cmpEnc4ᴴ)
      calc (embedOp (blockEmb 4 N a) Ma * embedOp (blockEmb 4 N b) Mb * embedOp (blockEmb 4 N c) Mc) *
            embedOp (blockEmb 4 N w) (cmpEnc4 * cmpEnc4ᴴ)
          = embedOp (blockEmb 4 N a) Ma * embedOp (blockEmb 4 N b) Mb *
            (embedOp (blockEmb 4 N c) Mc * embedOp (blockEmb 4 N w) (cmpEnc4 * cmpEnc4ᴴ)) := by
              simp only [Matrix.mul_assoc]
        _ = embedOp (blockEmb 4 N a) Ma * (embedOp (blockEmb 4 N b) Mb *
            embedOp (blockEmb 4 N w) (cmpEnc4 * cmpEnc4ᴴ)) * embedOp (blockEmb 4 N c) Mc := by
              rw [hc]; simp only [Matrix.mul_assoc]
        _ = (embedOp (blockEmb 4 N a) Ma * embedOp (blockEmb 4 N w) (cmpEnc4 * cmpEnc4ᴴ)) *
            embedOp (blockEmb 4 N b) Mb * embedOp (blockEmb 4 N c) Mc := by
              rw [hb]; simp only [Matrix.mul_assoc]
        _ = embedOp (blockEmb 4 N w) (cmpEnc4 * cmpEnc4ᴴ) *
            (embedOp (blockEmb 4 N a) Ma * embedOp (blockEmb 4 N b) Mb * embedOp (blockEmb 4 N c) Mc) := by
              rw [ha]; simp only [Matrix.mul_assoc]
    rcases hcase with ⟨h12, h13, h14, h0⟩ | ⟨h21, h23, h24, h0⟩ | ⟨h31, h32, h34, h0⟩ | ⟨h41, h42, h43, h0⟩
    · have hrew : (E₁ * E₂) * (E₃ * E₄) = E₁ * (E₂ * E₃ * E₄) := by simp only [Matrix.mul_assoc]
      rw [hrew]
      exact blockEnc_proj_zero_of_single_block_zero 4 N cmpEnc4_isometry b₁ h0
        (hcomm_prod b₁ b₂ b₃ b₄ A₂ A₃ A₄ h12 h13 h14)
    · have h12 : E₁ * E₂ = E₂ * E₁ := embedOp_comm_disjoint _ _ (blockEmb_disjoint 4 N h21.symm) _ _
      have hrew : (E₁ * E₂) * (E₃ * E₄) = E₂ * (E₁ * E₃ * E₄) := by rw [h12]; simp only [Matrix.mul_assoc]
      rw [hrew]
      exact blockEnc_proj_zero_of_single_block_zero 4 N cmpEnc4_isometry b₂ h0
        (hcomm_prod b₂ b₁ b₃ b₄ A₁ A₃ A₄ h21 h23 h24)
    · have h13 : E₁ * E₃ = E₃ * E₁ := embedOp_comm_disjoint _ _ (blockEmb_disjoint 4 N h31.symm) _ _
      have h23 : E₂ * E₃ = E₃ * E₂ := embedOp_comm_disjoint _ _ (blockEmb_disjoint 4 N h32.symm) _ _
      have hrew : (E₁ * E₂) * (E₃ * E₄) = E₃ * (E₁ * E₂ * E₄) := by
        calc (E₁ * E₂) * (E₃ * E₄) = E₁ * (E₂ * E₃) * E₄ := by simp only [Matrix.mul_assoc]
          _ = (E₁ * E₃) * E₂ * E₄ := by rw [h23]; simp only [Matrix.mul_assoc]
          _ = E₃ * (E₁ * E₂ * E₄) := by rw [h13]; simp only [Matrix.mul_assoc]
      rw [hrew]
      exact blockEnc_proj_zero_of_single_block_zero 4 N cmpEnc4_isometry b₃ h0
        (hcomm_prod b₃ b₁ b₂ b₄ A₁ A₂ A₄ h31 h32 h34)
    · have h14 : E₁ * E₄ = E₄ * E₁ := embedOp_comm_disjoint _ _ (blockEmb_disjoint 4 N h41.symm) _ _
      have h24 : E₂ * E₄ = E₄ * E₂ := embedOp_comm_disjoint _ _ (blockEmb_disjoint 4 N h42.symm) _ _
      have h34 : E₃ * E₄ = E₄ * E₃ := embedOp_comm_disjoint _ _ (blockEmb_disjoint 4 N h43.symm) _ _
      have hrew : (E₁ * E₂) * (E₃ * E₄) = E₄ * (E₁ * E₂ * E₃) := by
        calc (E₁ * E₂) * (E₃ * E₄) = E₁ * E₂ * (E₄ * E₃) := by rw [h34]
          _ = E₁ * (E₂ * E₄) * E₃ := by simp only [Matrix.mul_assoc]
          _ = (E₁ * E₄) * E₂ * E₃ := by rw [h24]; simp only [Matrix.mul_assoc]
          _ = E₄ * (E₁ * E₂ * E₃) := by rw [h14]; simp only [Matrix.mul_assoc]
      rw [hrew]
      exact blockEnc_proj_zero_of_single_block_zero 4 N cmpEnc4_isometry b₄ h0
        (hcomm_prod b₄ b₁ b₂ b₃ A₁ A₂ A₃ h41 h42 h43)
  -- Since `u₁ < v₁`, `u₂ < v₂`, and `(u₁, v₁) ≠ (u₂, v₂)`, at least one of the 4 indices is unique!
  have hunique : (u₁ ≠ v₁ ∧ u₁ ≠ u₂ ∧ u₁ ≠ v₂) ∨ (v₁ ≠ u₁ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂) ∨
      (u₂ ≠ u₁ ∧ u₂ ≠ v₁ ∧ u₂ ≠ v₂) ∨ (v₂ ≠ u₁ ∧ v₂ ≠ v₁ ∧ v₂ ≠ u₂) := by
    by_cases hA : u₁ ≠ u₂ ∧ u₁ ≠ v₂
    · exact Or.inl ⟨ne_of_lt h1, hA.1, hA.2⟩
    · by_cases hB : v₁ ≠ u₂ ∧ v₁ ≠ v₂
      · exact Or.inr (Or.inl ⟨ne_of_gt h1, hB.1, hB.2⟩)
      · exfalso
        have hu1 : u₁ = u₂ ∨ u₁ = v₂ := by tauto
        have hv1 : v₁ = u₂ ∨ v₁ = v₂ := by tauto
        rcases hu1 with h1' | h1' <;> rcases hv1 with h2' | h2'
        · have : u₁.val < v₁.val := h1
          have : u₁.val = v₁.val := by rw [h1', h2']
          omega
        · exact hdiff (Prod.ext h1' h2')
        · have hv1' : u₁.val < v₁.val := h1
          have hv2' : u₂.val < v₂.val := h2
          have e1 : u₁.val = v₂.val := congrArg Fin.val h1'
          have e2 : v₁.val = u₂.val := congrArg Fin.val h2'
          omega
        · have : u₁.val < v₁.val := h1
          have : u₁.val = v₁.val := by rw [h1', h2']
          omega
  -- Expand the product of two interblock Heisenberg bonds into 9 terms and kill each by `h4zero`!
  rw [heisenberg_interblock_eq, heisenberg_interblock_eq]
  simp only [Matrix.add_mul, Matrix.mul_add]
  have ⟨hxi, hyi, hzi⟩ := cmpEnc4_single_pauli_zero i
  have ⟨hxj, hyj, hzj⟩ := cmpEnc4_single_pauli_zero j
  have ⟨hxk, hyk, hzk⟩ := cmpEnc4_single_pauli_zero k
  have ⟨hxl, hyl, hzl⟩ := cmpEnc4_single_pauli_zero l
  have hkill : ∀ (A₁ A₂ A₃ A₄ : Matrix (Fin 16) (Fin 16) ℂ),
      cmpEnc4ᴴ * A₁ * cmpEnc4 = 0 → cmpEnc4ᴴ * A₂ * cmpEnc4 = 0 →
      cmpEnc4ᴴ * A₃ * cmpEnc4 = 0 → cmpEnc4ᴴ * A₄ * cmpEnc4 = 0 →
      (cmpGlobalEnc N)ᴴ *
        ((embedOp (blockEmb 4 N u₁) A₁ * embedOp (blockEmb 4 N v₁) A₂) *
         (embedOp (blockEmb 4 N u₂) A₃ * embedOp (blockEmb 4 N v₂) A₄)) *
        cmpGlobalEnc N = 0 := fun A₁ A₂ A₃ A₄ ha1 ha2 ha3 ha4 => by
    apply h4zero u₁ v₁ u₂ v₂ A₁ A₂ A₃ A₄
    rcases hunique with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact Or.inl ⟨a, b, c, ha1⟩
    · exact Or.inr (Or.inl ⟨a, b, c, ha2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, c, ha3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, b, c, ha4⟩))
  rw [hkill _ _ _ _ hxi hxj hxk hxl, hkill _ _ _ _ hxi hxj hyk hyl, hkill _ _ _ _ hxi hxj hzk hzl,
      hkill _ _ _ _ hyi hyj hxk hxl, hkill _ _ _ _ hyi hyj hyk hyl, hkill _ _ _ _ hyi hyj hzk hzl,
      hkill _ _ _ _ hzi hzj hxk hxl, hkill _ _ _ _ hzi hzj hyk hyl, hkill _ _ _ _ hzi hzj hzk hzl]
  simp

/-- **Same-Edge Second-Order Projection Formula**:
    For `u ≠ v` and ANY `i, j, k, l : Fin 4`:
    `(cmpGlobalEnc N)ᴴ * (h_{(u,i),(v,j)} * h_{(u,k),(v,l)}) * cmpGlobalEnc N =
      3 • (embedOp (singleEmb N u) (tab1Local i k) * embedOp (singleEmb N v) (tab1Local j l))`! -/
theorem cmpGlobalEnc_same_edge_prod (N : ℕ) {u v : Fin N} (huv : u ≠ v) (i j k l : Fin 4) :
    (cmpGlobalEnc N)ᴴ *
      (heisenberg (4 * N) (blockEmb 4 N u i) (blockEmb 4 N v j) *
       heisenberg (4 * N) (blockEmb 4 N u k) (blockEmb 4 N v l)) *
      cmpGlobalEnc N =
      (3 : ℂ) • (embedOp (singleEmb N u) (tab1Local i k) * embedOp (singleEmb N v) (tab1Local j l)) := by
  have hterm : ∀ (A₁ A₂ B₁ B₂ : Matrix (Fin 16) (Fin 16) ℂ),
      (cmpGlobalEnc N)ᴴ *
        ((embedOp (blockEmb 4 N u) A₁ * embedOp (blockEmb 4 N v) B₁) *
         (embedOp (blockEmb 4 N u) A₂ * embedOp (blockEmb 4 N v) B₂)) *
        cmpGlobalEnc N =
      embedOp (singleEmb N u) (cmpEnc4ᴴ * (A₁ * A₂) * cmpEnc4) *
      embedOp (singleEmb N v) (cmpEnc4ᴴ * (B₁ * B₂) * cmpEnc4) := fun A₁ A₂ B₁ B₂ => by
    have hcomm : embedOp (blockEmb 4 N v) B₁ * embedOp (blockEmb 4 N u) A₂ =
        embedOp (blockEmb 4 N u) A₂ * embedOp (blockEmb 4 N v) B₁ :=
      embedOp_comm_disjoint _ _ (blockEmb_disjoint 4 N huv.symm) _ _
    have hrew : (embedOp (blockEmb 4 N u) A₁ * embedOp (blockEmb 4 N v) B₁) *
        (embedOp (blockEmb 4 N u) A₂ * embedOp (blockEmb 4 N v) B₂) =
        embedOp (blockEmb 4 N u) (A₁ * A₂) * embedOp (blockEmb 4 N v) (B₁ * B₂) := by
      calc (embedOp (blockEmb 4 N u) A₁ * embedOp (blockEmb 4 N v) B₁) *
            (embedOp (blockEmb 4 N u) A₂ * embedOp (blockEmb 4 N v) B₂)
          = embedOp (blockEmb 4 N u) A₁ * (embedOp (blockEmb 4 N v) B₁ * embedOp (blockEmb 4 N u) A₂) *
            embedOp (blockEmb 4 N v) B₂ := by simp only [Matrix.mul_assoc]
        _ = (embedOp (blockEmb 4 N u) A₁ * embedOp (blockEmb 4 N u) A₂) *
            (embedOp (blockEmb 4 N v) B₁ * embedOp (blockEmb 4 N v) B₂) := by
              rw [hcomm]; simp only [Matrix.mul_assoc]
        _ = embedOp (blockEmb 4 N u) (A₁ * A₂) * embedOp (blockEmb 4 N v) (B₁ * B₂) := by
              rw [← embedOp_mul, ← embedOp_mul]
    rw [hrew]
    exact blockEnc_proj_pair 4 N cmpEnc4_isometry huv (A₁ * A₂) (B₁ * B₂)
  rw [heisenberg_interblock_eq, heisenberg_interblock_eq]
  simp only [Matrix.add_mul, Matrix.mul_add]
  rw [hterm, hterm, hterm, hterm, hterm, hterm, hterm, hterm, hterm]
  have ⟨hxy, hxz, hyx, hyz, hzx, hzy⟩ := cmpEnc4_pauli_cross_zero i k
  have ⟨hisoX, hisoY⟩ := cmpEnc4_pauli_isotropy i k
  have ⟨hisoX', hisoY'⟩ := cmpEnc4_pauli_isotropy j l
  rw [hxy, hxz, hyx, hyz, hzx, hzy, hisoX, hisoY, hisoX', hisoY',
      cmpEnc4_tab1Local i k, cmpEnc4_tab1Local j l]
  simp only [embedOp_zero, Matrix.zero_mul, add_zero, zero_add]
  ext r c; simp [smul_eq_mul]; ring

/-! ### 3. Exact 2-Local Gadget Table `tab:2local` (`±ZZ, ±ZX, ±XZ, ±XX`) -/

/-- Single-qubit real Pauli label (`X` or `Z`). -/
inductive PauliXZ : Type
  | X | Z
  deriving DecidableEq, Repr

/-- `2 × 2` matrix of `PauliXZ`. -/
def pauliXZMat : PauliXZ → Matrix (Fin 2) (Fin 2) ℂ
  | .X => matX2
  | .Z => matZ2

lemma pauliXZMat_isHermitian : ∀ p : PauliXZ, (pauliXZMat p).IsHermitian
  | .X => by
    rw [IsHermitian]; ext r c; fin_cases r <;> fin_cases c <;> simp [pauliXZMat, matX2]
  | .Z => by
    rw [IsHermitian]; ext r c; fin_cases r <;> fin_cases c <;> simp [pauliXZMat, matZ2]

lemma embedOp_singleEmb_pauliXZ (N : ℕ) (b : Fin N) : ∀ p : PauliXZ,
    embedOp (singleEmb N b) (pauliXZMat p) = match p with | .X => σX N b | .Z => σZ N b
  | .X => by
    have hX : matX2 = σX 1 0 := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [matX2, σX, bitFlip, Fin.val_zero, Fin.val_one]
    rw [pauliXZMat, hX, embedOp_σX (singleEmb N b) 0]; rfl
  | .Z => by
    have hZ : matZ2 = σZ 1 0 := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [matZ2, σZ, Fin.val_zero, Fin.val_one]
    rw [pauliXZMat, hZ, embedOp_σZ (singleEmb N b) 0]; rfl

/-- Exact integer-weight inter-block coupling matrix `α : Fin 4 → Fin 4 → ℝ` for all 8 signed
    2-local Pauli types `(p₁, p₂, sgn)` (`sgn = true` for `+`, `sgn = false` for `-`). -/
def cmp2LocalAlpha : PauliXZ → PauliXZ → Bool → Fin 4 → Fin 4 → ℝ
  | .Z, .Z, true,  i, j => if i = 0 ∧ j = 0 then 1 else if i = 2 ∧ j = 2 then -1 else 0
  | .Z, .Z, false, i, j => if i = 0 ∧ j = 0 then 1 else if i = 2 ∧ j = 2 then 1 else 0
  | .Z, .X, true,  i, j => if i = 0 ∧ j = 0 then 1 else if i = 2 ∧ j = 3 then 1 else if i = 2 ∧ j = 1 then -1 else 0
  | .Z, .X, false, i, j => if i = 0 ∧ j = 0 then 1 else if i = 2 ∧ j = 3 then -1 else if i = 2 ∧ j = 1 then 1 else 0
  | .X, .Z, true,  i, j => if i = 0 ∧ j = 0 then 1 else if i = 3 ∧ j = 2 then 1 else if i = 1 ∧ j = 2 then -1 else 0
  | .X, .Z, false, i, j => if i = 0 ∧ j = 0 then 1 else if i = 3 ∧ j = 2 then -1 else if i = 1 ∧ j = 2 then 1 else 0
  | .X, .X, true,  i, j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -2 else if i = 2 ∧ j = 2 then 1 else 0
  | .X, .X, false, i, j =>
      if i = 0 ∧ j = 0 then 35 else if i = 1 ∧ j = 1 then 5
      else if i = 2 ∧ j = 2 then -3 else if i = 3 ∧ j = 3 then 5 else 0

/-- Positive scale factor `s > 0` produced by `-(1/8) W_Nᴴ H_2² W_N` for each gadget in `tab:2local`. -/
def cmp2LocalScale : PauliXZ → PauliXZ → Bool → ℝ
  | .Z, .Z, _ => 1 / 3
  | .Z, .X, _ => 1 / Real.sqrt 3
  | .X, .Z, _ => 1 / Real.sqrt 3
  | .X, .X, true => 1
  | .X, .X, false => 80

lemma cmp2LocalScale_pos (p₁ p₂ : PauliXZ) (sgn : Bool) : 0 < cmp2LocalScale p₁ p₂ sgn := by
  cases p₁ <;> cases p₂ <;> cases sgn <;> simp only [cmp2LocalScale] <;> positivity

/-- Exact 1-local side-effects `(x₁, z₁, x₂, z₂, c₀)` produced by `-(1/8) W_Nᴴ H_2² W_N` for each
    unit-normalized gadget `(p₁, p₂, sgn)` so we can cancel them EXACTLY in `V_e`! -/
def cmp2LocalSideEffect : PauliXZ → PauliXZ → Bool → ℝ × ℝ × ℝ × ℝ × ℝ
  | .Z, .Z, true  => (0, 1 / 6, 0, 1 / 6, -(2 / 3))
  | .Z, .Z, false => (0, -(1 / 6), 0, -(1 / 6), -(5 / 6))
  | .Z, .X, true  => (0, 0, 1 / (2 * Real.sqrt 3), -(1 / 2), -(11 / 8))
  | .Z, .X, false => (0, 0, -(1 / (2 * Real.sqrt 3)), -(1 / 2), -(11 / 8))
  | .X, .Z, true  => (1 / (2 * Real.sqrt 3), -(1 / 2), 0, 0, -(11 / 8))
  | .X, .Z, false => (-(1 / (2 * Real.sqrt 3)), -(1 / 2), 0, 0, -(11 / 8))
  | .X, .X, true  => (0, -(1 / 2), 0, -(1 / 2), -2)
  | .X, .X, false => (0, 40, 0, 40, -(1003 / 2))

/-- Integer `X`-coefficient of `tab1Local a b` (scaled by `1 / √3`). -/
def tab1CX (a b : Fin 4) : ℤ :=
  if a = b then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 0
  else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then -1
  else 1

/-- Integer `Z`-coefficient of `tab1Local a b` (scaled by `1 / 3`). -/
def tab1CZ (a b : Fin 4) : ℤ :=
  if a = b then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then -2
  else 1

/-- Integer `I`-coefficient of `tab1Local a b` (scaled by `1 / 3`). -/
def tab1CI (a b : Fin 4) : ℤ :=
  if a = b then 3 else -1

lemma tab1Local_decomp (a b : Fin 4) :
    tab1Local a b =
      (((tab1CX a b : ℂ) * (Real.sqrt 3 : ℂ)⁻¹) • matX2 +
       ((tab1CZ a b : ℂ) * (1 / 3 : ℂ)) • matZ2 +
       ((tab1CI a b : ℂ) * (1 / 3 : ℂ)) • matI2) := by
  fin_cases a <;> fin_cases b <;>
  · simp only [tab1Local, tab1CX, tab1CZ, tab1CI, Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, or_self, or_true, true_or, or_false, false_or, ↓reduceIte,
      Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, zero_smul,
      one_mul, neg_mul, add_zero, zero_add, sub_eq_add_neg, neg_smul]
    try ring_nf
    ext r c; fin_cases r <;> fin_cases c <;> simp [matX2, matZ2, matI2] <;> ring

/-- Integer-valued version of `cmp2LocalAlpha` for fast kernel verification of `tab:2local`. -/
def cmp2LocalAlphaInt : PauliXZ → PauliXZ → Bool → Fin 4 → Fin 4 → ℤ
  | .Z, .Z, true,  i, j => if i = 0 ∧ j = 0 then 1 else if i = 2 ∧ j = 2 then -1 else 0
  | .Z, .Z, false, i, j => if i = 0 ∧ j = 0 then 1 else if i = 2 ∧ j = 2 then 1 else 0
  | .Z, .X, true,  i, j => if i = 0 ∧ j = 0 then 1 else if i = 2 ∧ j = 3 then 1 else if i = 2 ∧ j = 1 then -1 else 0
  | .Z, .X, false, i, j => if i = 0 ∧ j = 0 then 1 else if i = 2 ∧ j = 3 then -1 else if i = 2 ∧ j = 1 then 1 else 0
  | .X, .Z, true,  i, j => if i = 0 ∧ j = 0 then 1 else if i = 3 ∧ j = 2 then 1 else if i = 1 ∧ j = 2 then -1 else 0
  | .X, .Z, false, i, j => if i = 0 ∧ j = 0 then 1 else if i = 3 ∧ j = 2 then -1 else if i = 1 ∧ j = 2 then 1 else 0
  | .X, .X, true,  i, j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -2 else if i = 2 ∧ j = 2 then 1 else 0
  | .X, .X, false, i, j =>
      if i = 0 ∧ j = 0 then 35 else if i = 1 ∧ j = 1 then 5
      else if i = 2 ∧ j = 2 then -3 else if i = 3 ∧ j = 3 then 5 else 0

lemma cmp2LocalAlpha_eq_int (p₁ p₂ : PauliXZ) (sgn : Bool) (i j : Fin 4) :
    cmp2LocalAlpha p₁ p₂ sgn i j = (cmp2LocalAlphaInt p₁ p₂ sgn i j : ℝ) := by
  cases p₁ <;> cases p₂ <;> cases sgn <;>
    simp only [cmp2LocalAlpha, cmp2LocalAlphaInt] <;> split_ifs <;> norm_num

/-- Fast integer contraction `∑_{i,j,k,l} α(i,j) α(k,l) f(i,k) g(j,l)`. -/
def tab2IntSum (α f g : Fin 4 → Fin 4 → ℤ) : ℤ :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, α i j * α k l * f i k * g j l

/-- Expected 9-tuple `(XX, XZ, XI, ZX, ZZ, ZI, IX, IZ, II)` of integer contractions `tab2IntSum`. -/
def tab2ExpectedInt : PauliXZ → PauliXZ → Bool → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
  | .Z, .Z, true  => (0, 0, 0, 0, -8, -4, 0, -4, 16)
  | .Z, .Z, false => (0, 0, 0, 0, 8, 4, 0, 4, 20)
  | .Z, .X, true  => (0, 0, 0, -8, 0, 0, -4, 12, 33)
  | .Z, .X, false => (0, 0, 0, 8, 0, 0, 4, 12, 33)
  | .X, .Z, true  => (0, -8, -4, 0, 0, 12, 0, 0, 33)
  | .X, .Z, false => (0, 8, 4, 0, 0, 12, 0, 0, 33)
  | .X, .X, true  => (-8, 0, 0, 0, 0, 12, 0, 12, 48)
  | .X, .X, false => (640, 0, 0, 0, 0, -960, 0, -960, 12036)

lemma tab2IntSum_verified (p₁ p₂ : PauliXZ) (sgn : Bool) :
    let α := cmp2LocalAlphaInt p₁ p₂ sgn
    let e := tab2ExpectedInt p₁ p₂ sgn
    tab2IntSum α tab1CX tab1CX = e.1 ∧
    tab2IntSum α tab1CX tab1CZ = e.2.1 ∧
    tab2IntSum α tab1CX tab1CI = e.2.2.1 ∧
    tab2IntSum α tab1CZ tab1CX = e.2.2.2.1 ∧
    tab2IntSum α tab1CZ tab1CZ = e.2.2.2.2.1 ∧
    tab2IntSum α tab1CZ tab1CI = e.2.2.2.2.2.1 ∧
    tab2IntSum α tab1CI tab1CX = e.2.2.2.2.2.2.1 ∧
    tab2IntSum α tab1CI tab1CZ = e.2.2.2.2.2.2.2.1 ∧
    tab2IntSum α tab1CI tab1CI = e.2.2.2.2.2.2.2.2 := by
  cases p₁ <;> cases p₂ <;> cases sgn <;> decide +kernel

/-- **Exact `tab:2local` Algebraic Identity on Any Pair of Distinct Logical Qubits `u ≠ v`**:
    For ALL 8 signed Pauli types `(p₁, p₂, sgn)` and ANY distinct logical qubits `u ≠ v : Fin N`,
    let `H2 := ∑ i j, (cmp2LocalAlpha p₁ p₂ sgn i j : ℂ) • h_{(u,i),(v,j)}`. Then:
    `(-(1 / 8 : ℂ)) • ((cmpGlobalEnc N)ᴴ * (H2 * H2) * cmpGlobalEnc N) =
      ((if sgn then 1 else -1) * cmp2LocalScale p₁ p₂ sgn : ℂ) • (E_u(P₁) * E_v(P₂))
      + E_u(x₁ X + z₁ Z) + E_v(x₂ X + z₂ Z) + c₀ • 1`! -/
theorem cmp_tab2Local_exact (N : ℕ) {u v : Fin N} (huv : u ≠ v)
    (p₁ p₂ : PauliXZ) (sgn : Bool) :
    let α := cmp2LocalAlpha p₁ p₂ sgn
    let H2 := ∑ i : Fin 4, ∑ j : Fin 4,
      (α i j : ℂ) • heisenberg (4 * N) (blockEmb 4 N u i) (blockEmb 4 N v j)
    let se := cmp2LocalSideEffect p₁ p₂ sgn
    (-(1 / 8 : ℂ)) • ((cmpGlobalEnc N)ᴴ * (H2 * H2) * cmpGlobalEnc N) =
      (((if sgn then (1 : ℝ) else -1) * cmp2LocalScale p₁ p₂ sgn : ℝ) : ℂ) •
        (embedOp (singleEmb N u) (pauliXZMat p₁) * embedOp (singleEmb N v) (pauliXZMat p₂)) +
      embedOp (singleEmb N u) ((se.1 : ℂ) • matX2 + (se.2.1 : ℂ) • matZ2) +
      embedOp (singleEmb N v) ((se.2.2.1 : ℂ) • matX2 + (se.2.2.2.1 : ℂ) • matZ2) +
      (se.2.2.2.2 : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) := by
  intro α H2 se
  -- Step 1: Reduce LHS to `-(3/8) ∑_{i,j,k,l} (α i j * α k l) • (E_u(T_{ik}) * E_v(T_{jl}))`!
  have hLHS : (-(1 / 8 : ℂ)) • ((cmpGlobalEnc N)ᴴ * (H2 * H2) * cmpGlobalEnc N) =
      (-(3 / 8 : ℂ)) • ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        ((cmp2LocalAlphaInt p₁ p₂ sgn i j * cmp2LocalAlphaInt p₁ p₂ sgn k l : ℤ) : ℂ) •
          (embedOp (singleEmb N u) (tab1Local i k) * embedOp (singleEmb N v) (tab1Local j l)) := by
    dsimp only [H2]
    have hexp :
        (cmpGlobalEnc N)ᴴ *
          ((∑ i : Fin 4, ∑ j : Fin 4, (α i j : ℂ) • heisenberg (4 * N) (blockEmb 4 N u i) (blockEmb 4 N v j)) *
           (∑ k : Fin 4, ∑ l : Fin 4, (α k l : ℂ) • heisenberg (4 * N) (blockEmb 4 N u k) (blockEmb 4 N v l))) *
          cmpGlobalEnc N =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          ((cmp2LocalAlphaInt p₁ p₂ sgn i j * cmp2LocalAlphaInt p₁ p₂ sgn k l : ℤ) : ℂ) •
            ((cmpGlobalEnc N)ᴴ *
              (heisenberg (4 * N) (blockEmb 4 N u i) (blockEmb 4 N v j) *
               heisenberg (4 * N) (blockEmb 4 N u k) (blockEmb 4 N v l)) *
              cmpGlobalEnc N) := by
      have hprod :
          (∑ i : Fin 4, ∑ j : Fin 4, (α i j : ℂ) • heisenberg (4 * N) (blockEmb 4 N u i) (blockEmb 4 N v j)) *
          (∑ k : Fin 4, ∑ l : Fin 4, (α k l : ℂ) • heisenberg (4 * N) (blockEmb 4 N u k) (blockEmb 4 N v l)) =
          ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
            ((cmp2LocalAlphaInt p₁ p₂ sgn i j * cmp2LocalAlphaInt p₁ p₂ sgn k l : ℤ) : ℂ) •
              (heisenberg (4 * N) (blockEmb 4 N u i) (blockEmb 4 N v j) *
               heisenberg (4 * N) (blockEmb 4 N u k) (blockEmb 4 N v l)) := by
        rw [Matrix.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
        rw [show (α i j : ℂ) = (cmp2LocalAlphaInt p₁ p₂ sgn i j : ℂ) by
              dsimp [α]; rw [cmp2LocalAlpha_eq_int]; push_cast; rfl,
            show (α k l : ℂ) = (cmp2LocalAlphaInt p₁ p₂ sgn k l : ℂ) by
              dsimp [α]; rw [cmp2LocalAlpha_eq_int]; push_cast; rfl]
        push_cast; rfl
      rw [hprod]
      rw [Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hexp]
    simp_rw [cmpGlobalEnc_same_edge_prod N huv]
    rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul, smul_smul, smul_smul]; congr 1; ring
  rw [hLHS]
  -- Step 2: Expand the 4-fold sum into the 9 basis operators with integer coefficients `tab2IntSum`!
  set EuX := embedOp (singleEmb N u) matX2
  set EuZ := embedOp (singleEmb N u) matZ2
  set EvX := embedOp (singleEmb N v) matX2
  set EvZ := embedOp (singleEmb N v) matZ2
  set I_N : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ := 1
  set s3 : ℂ := (Real.sqrt 3 : ℂ)⁻¹
  set t3 : ℂ := (1 / 3 : ℂ)
  set αI := cmp2LocalAlphaInt p₁ p₂ sgn
  have hI2 : matI2 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [matI2]
  have hEuT : ∀ a b : Fin 4, embedOp (singleEmb N u) (tab1Local a b) =
      ((tab1CX a b : ℂ) * s3) • EuX + ((tab1CZ a b : ℂ) * t3) • EuZ + ((tab1CI a b : ℂ) * t3) • I_N := by
    intro a b; rw [tab1Local_decomp, embedOp_add, embedOp_add, embedOp_smul, embedOp_smul,
      embedOp_smul, hI2, embedOp_one]
  have hEvT : ∀ a b : Fin 4, embedOp (singleEmb N v) (tab1Local a b) =
      ((tab1CX a b : ℂ) * s3) • EvX + ((tab1CZ a b : ℂ) * t3) • EvZ + ((tab1CI a b : ℂ) * t3) • I_N := by
    intro a b; rw [tab1Local_decomp, embedOp_add, embedOp_add, embedOp_smul, embedOp_smul,
      embedOp_smul, hI2, embedOp_one]
  have h9 :
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
        ((αI i j * αI k l : ℤ) : ℂ) •
          (embedOp (singleEmb N u) (tab1Local i k) * embedOp (singleEmb N v) (tab1Local j l))) =
      (((tab2IntSum αI tab1CX tab1CX : ℤ) : ℂ) * (s3 * s3)) • (EuX * EvX) +
      (((tab2IntSum αI tab1CX tab1CZ : ℤ) : ℂ) * (s3 * t3)) • (EuX * EvZ) +
      (((tab2IntSum αI tab1CX tab1CI : ℤ) : ℂ) * (s3 * t3)) • EuX +
      (((tab2IntSum αI tab1CZ tab1CX : ℤ) : ℂ) * (t3 * s3)) • (EuZ * EvX) +
      (((tab2IntSum αI tab1CZ tab1CZ : ℤ) : ℂ) * (t3 * t3)) • (EuZ * EvZ) +
      (((tab2IntSum αI tab1CZ tab1CI : ℤ) : ℂ) * (t3 * t3)) • EuZ +
      (((tab2IntSum αI tab1CI tab1CX : ℤ) : ℂ) * (t3 * s3)) • EvX +
      (((tab2IntSum αI tab1CI tab1CZ : ℤ) : ℂ) * (t3 * t3)) • EvZ +
      (((tab2IntSum αI tab1CI tab1CI : ℤ) : ℂ) * (t3 * t3)) • I_N := by
    simp_rw [hEuT, hEvT]
    have hfactor : ∀ (f g : Fin 4 → Fin 4 → ℤ) (sc : ℂ) (M : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ),
        (((tab2IntSum αI f g : ℤ) : ℂ) * sc) • M =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          (((αI i j * αI k l : ℤ) : ℂ) * (((f i k : ℂ) * (g j l : ℂ)) * sc)) • M := fun f g sc M => by
      unfold tab2IntSum
      simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      congr 1; ring
    rw [hfactor tab1CX tab1CX (s3 * s3), hfactor tab1CX tab1CZ (s3 * t3), hfactor tab1CX tab1CI (s3 * t3),
        hfactor tab1CZ tab1CX (t3 * s3), hfactor tab1CZ tab1CZ (t3 * t3), hfactor tab1CZ tab1CI (t3 * t3),
        hfactor tab1CI tab1CX (t3 * s3), hfactor tab1CI tab1CZ (t3 * t3), hfactor tab1CI tab1CI (t3 * t3)]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hexp3 : ∀ (c a₁ a₂ a₃ b₁ b₂ b₃ : ℂ)
        (X₁ X₂ X₃ Y₁ Y₂ Y₃ : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ),
        c • ((a₁ • X₁ + a₂ • X₂ + a₃ • X₃) * (b₁ • Y₁ + b₂ • Y₂ + b₃ • Y₃)) =
        (c * (a₁ * b₁)) • (X₁ * Y₁) + (c * (a₁ * b₂)) • (X₁ * Y₂) + (c * (a₁ * b₃)) • (X₁ * Y₃) +
        (c * (a₂ * b₁)) • (X₂ * Y₁) + (c * (a₂ * b₂)) • (X₂ * Y₂) + (c * (a₂ * b₃)) • (X₂ * Y₃) +
        (c * (a₃ * b₁)) • (X₃ * Y₁) + (c * (a₃ * b₂)) • (X₃ * Y₂) + (c * (a₃ * b₃)) • (X₃ * Y₃) := by
      intro c a₁ a₂ a₃ b₁ b₂ b₃ X₁ X₂ X₃ Y₁ Y₂ Y₃
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
      have hc : ∀ (u v w : ℂ) (M : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ),
          (u * (v * w)) • M = (u * (w * v)) • M := fun u v w M => by rw [mul_comm v w]
      rw [hc c b₁ a₁, hc c b₂ a₁, hc c b₃ a₁, hc c b₁ a₂, hc c b₂ a₂, hc c b₃ a₂,
          hc c b₁ a₃, hc c b₂ a₃, hc c b₃ a₃]
      abel
    rw [hexp3]
    simp only [I_N, Matrix.one_mul, Matrix.mul_one]
    have hmul9 : ∀ (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ : ℂ)
        (M₁ M₂ M₃ M₄ M₅ M₆ M₇ M₈ M₉ : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ),
        a₁ = b₁ → a₂ = b₂ → a₃ = b₃ → a₄ = b₄ → a₅ = b₅ → a₆ = b₆ → a₇ = b₇ → a₈ = b₈ → a₉ = b₉ →
        a₁ • M₁ + a₂ • M₂ + a₃ • M₃ + a₄ • M₄ + a₅ • M₅ + a₆ • M₆ + a₇ • M₇ + a₈ • M₈ + a₉ • M₉ =
        b₁ • M₁ + b₂ • M₂ + b₃ • M₃ + b₄ • M₄ + b₅ • M₅ + b₆ • M₆ + b₇ • M₇ + b₈ • M₈ + b₉ • M₉ := by
      intros; subst_vars; rfl
    exact hmul9 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
  rw [h9]
  -- Step 3: Substitute the 9 kernel-verified integer values for each of the 8 gadgets!
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9v⟩ := tab2IntSum_verified p₁ p₂ sgn
  dsimp only [αI] at h1 h2 h3 h4 h5 h6 h7 h8 h9v ⊢
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9v]
  have hne3 : (Real.sqrt 3 : ℂ) ≠ 0 := sqrt3_ne_zero_c
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := sqrt3_sq_c
  have hs3_sq : s3 * s3 = (1 / 3 : ℂ) := by
    dsimp [s3]; rw [← mul_inv, ← sq, hsq3]; norm_num
  have hlin9 : ∀ (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ : ℂ),
      a₁ = b₁ → a₂ = b₂ → a₃ = b₃ → a₄ = b₄ → a₅ = b₅ → a₆ = b₆ → a₇ = b₇ → a₈ = b₈ → a₉ = b₉ →
      a₁ • (EuX * EvX) + a₂ • (EuX * EvZ) + a₃ • EuX + a₄ • (EuZ * EvX) + a₅ • (EuZ * EvZ) +
        a₆ • EuZ + a₇ • EvX + a₈ • EvZ + a₉ • I_N =
      b₁ • (EuX * EvX) + b₂ • (EuX * EvZ) + b₃ • EuX + b₄ • (EuZ * EvX) + b₅ • (EuZ * EvZ) +
        b₆ • EuZ + b₇ • EvX + b₈ • EvZ + b₉ • I_N := by
    intros; subst_vars; rfl
  have hmatch : ∀ (cXX cXZ cZX cZZ cXI cZI cIX cIZ cII : ℂ),
      cXX = (-(3 / 8 : ℂ)) * (((tab2ExpectedInt p₁ p₂ sgn).1 : ℤ) : ℂ) * (s3 * s3) →
      cXZ = (-(3 / 8 : ℂ)) * (((tab2ExpectedInt p₁ p₂ sgn).2.1 : ℤ) : ℂ) * (s3 * t3) →
      cXI = (-(3 / 8 : ℂ)) * (((tab2ExpectedInt p₁ p₂ sgn).2.2.1 : ℤ) : ℂ) * (s3 * t3) →
      cZX = (-(3 / 8 : ℂ)) * (((tab2ExpectedInt p₁ p₂ sgn).2.2.2.1 : ℤ) : ℂ) * (t3 * s3) →
      cZZ = (-(3 / 8 : ℂ)) * (((tab2ExpectedInt p₁ p₂ sgn).2.2.2.2.1 : ℤ) : ℂ) * (t3 * t3) →
      cZI = (-(3 / 8 : ℂ)) * (((tab2ExpectedInt p₁ p₂ sgn).2.2.2.2.2.1 : ℤ) : ℂ) * (t3 * t3) →
      cIX = (-(3 / 8 : ℂ)) * (((tab2ExpectedInt p₁ p₂ sgn).2.2.2.2.2.2.1 : ℤ) : ℂ) * (t3 * s3) →
      cIZ = (-(3 / 8 : ℂ)) * (((tab2ExpectedInt p₁ p₂ sgn).2.2.2.2.2.2.2.1 : ℤ) : ℂ) * (t3 * t3) →
      cII = (-(3 / 8 : ℂ)) * (((tab2ExpectedInt p₁ p₂ sgn).2.2.2.2.2.2.2.2 : ℤ) : ℂ) * (t3 * t3) →
      (-(3 / 8 : ℂ)) •
        (((((tab2ExpectedInt p₁ p₂ sgn).1 : ℤ) : ℂ) * (s3 * s3)) • (EuX * EvX) +
         ((((tab2ExpectedInt p₁ p₂ sgn).2.1 : ℤ) : ℂ) * (s3 * t3)) • (EuX * EvZ) +
         ((((tab2ExpectedInt p₁ p₂ sgn).2.2.1 : ℤ) : ℂ) * (s3 * t3)) • EuX +
         ((((tab2ExpectedInt p₁ p₂ sgn).2.2.2.1 : ℤ) : ℂ) * (t3 * s3)) • (EuZ * EvX) +
         ((((tab2ExpectedInt p₁ p₂ sgn).2.2.2.2.1 : ℤ) : ℂ) * (t3 * t3)) • (EuZ * EvZ) +
         ((((tab2ExpectedInt p₁ p₂ sgn).2.2.2.2.2.1 : ℤ) : ℂ) * (t3 * t3)) • EuZ +
         ((((tab2ExpectedInt p₁ p₂ sgn).2.2.2.2.2.2.1 : ℤ) : ℂ) * (t3 * s3)) • EvX +
         ((((tab2ExpectedInt p₁ p₂ sgn).2.2.2.2.2.2.2.1 : ℤ) : ℂ) * (t3 * t3)) • EvZ +
         ((((tab2ExpectedInt p₁ p₂ sgn).2.2.2.2.2.2.2.2 : ℤ) : ℂ) * (t3 * t3)) • I_N) =
      cXX • (EuX * EvX) + cXZ • (EuX * EvZ) + cXI • EuX + cZX • (EuZ * EvX) + cZZ • (EuZ * EvZ) +
        cZI • EuZ + cIX • EvX + cIZ • EvZ + cII • I_N := by
    intro cXX cXZ cZX cZZ cXI cZI cIX cIZ cII e1 e2 e3 e4 e5 e6 e7 e8 e9
    simp only [smul_add, smul_smul]
    exact hlin9 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by rw [e1]; ring) (by rw [e2]; ring) (by rw [e3]; ring)
      (by rw [e4]; ring) (by rw [e5]; ring) (by rw [e6]; ring)
      (by rw [e7]; ring) (by rw [e8]; ring) (by rw [e9]; ring)
  cases p₁ <;> cases p₂ <;> cases sgn
  · -- `X, X, false`
    dsimp only [se, cmp2LocalScale, cmp2LocalSideEffect, pauliXZMat]
    rw [embedOp_add, embedOp_add, embedOp_smul, embedOp_smul, embedOp_smul, embedOp_smul]
    change _ = _ • (EuX * EvX) + (_ • EuX + _ • EuZ) + (_ • EvX + _ • EvZ) + _ • I_N
    rw [hmatch ((((if false then (1:ℝ) else -1) * 80 : ℝ) : ℂ)) 0 0 0 0 ((40 : ℝ) : ℂ) 0 ((40 : ℝ) : ℂ) ((-(1003/2 : ℝ) : ℝ) : ℂ)]
    · simp only [Complex.ofReal_zero, zero_smul, add_zero, zero_add]; try abel
    all_goals (dsimp [tab2ExpectedInt, t3]; (try rw [hs3_sq]); (try dsimp [s3]); push_cast; norm_num; (try field_simp [hne3]); (try ring))
  · -- `X, X, true`
    dsimp only [se, cmp2LocalScale, cmp2LocalSideEffect, pauliXZMat]
    rw [embedOp_add, embedOp_add, embedOp_smul, embedOp_smul, embedOp_smul, embedOp_smul]
    change _ = _ • (EuX * EvX) + (_ • EuX + _ • EuZ) + (_ • EvX + _ • EvZ) + _ • I_N
    rw [hmatch ((((if true then (1:ℝ) else -1) * 1 : ℝ) : ℂ)) 0 0 0 0 ((-(1/2 : ℝ) : ℝ) : ℂ) 0 ((-(1/2 : ℝ) : ℝ) : ℂ) ((-2 : ℝ) : ℂ)]
    · simp only [Complex.ofReal_zero, zero_smul, add_zero, zero_add]; try abel
    all_goals (dsimp [tab2ExpectedInt, t3]; (try rw [hs3_sq]); (try dsimp [s3]); push_cast; norm_num; (try field_simp [hne3]); (try ring))
  · -- `X, Z, false`
    dsimp only [se, cmp2LocalScale, cmp2LocalSideEffect, pauliXZMat]
    rw [embedOp_add, embedOp_add, embedOp_smul, embedOp_smul, embedOp_smul, embedOp_smul]
    change _ = _ • (EuX * EvZ) + (_ • EuX + _ • EuZ) + (_ • EvX + _ • EvZ) + _ • I_N
    rw [hmatch 0 ((((if false then (1:ℝ) else -1) * (1 / Real.sqrt 3) : ℝ) : ℂ)) 0 0 ((-(1 / (2 * Real.sqrt 3)) : ℝ) : ℂ) ((-(1/2 : ℝ) : ℝ) : ℂ) 0 0 ((-(11/8 : ℝ) : ℝ) : ℂ)]
    · simp only [Complex.ofReal_zero, zero_smul, add_zero, zero_add]; try abel
    all_goals (dsimp [tab2ExpectedInt, t3, s3]; push_cast; norm_num; try (field_simp [hne3]; try ring))
  · -- `X, Z, true`
    dsimp only [se, cmp2LocalScale, cmp2LocalSideEffect, pauliXZMat]
    rw [embedOp_add, embedOp_add, embedOp_smul, embedOp_smul, embedOp_smul, embedOp_smul]
    change _ = _ • (EuX * EvZ) + (_ • EuX + _ • EuZ) + (_ • EvX + _ • EvZ) + _ • I_N
    rw [hmatch 0 ((((if true then (1:ℝ) else -1) * (1 / Real.sqrt 3) : ℝ) : ℂ)) 0 0 ((1 / (2 * Real.sqrt 3) : ℝ) : ℂ) ((-(1/2 : ℝ) : ℝ) : ℂ) 0 0 ((-(11/8 : ℝ) : ℝ) : ℂ)]
    · simp only [Complex.ofReal_zero, zero_smul, add_zero, zero_add]; try abel
    all_goals (dsimp [tab2ExpectedInt, t3, s3]; push_cast; norm_num; try (field_simp [hne3]; try ring))
  · -- `Z, X, false`
    dsimp only [se, cmp2LocalScale, cmp2LocalSideEffect, pauliXZMat]
    rw [embedOp_add, embedOp_add, embedOp_smul, embedOp_smul, embedOp_smul, embedOp_smul]
    change _ = _ • (EuZ * EvX) + (_ • EuX + _ • EuZ) + (_ • EvX + _ • EvZ) + _ • I_N
    rw [hmatch 0 0 ((((if false then (1:ℝ) else -1) * (1 / Real.sqrt 3) : ℝ) : ℂ)) 0 0 0 ((-(1 / (2 * Real.sqrt 3)) : ℝ) : ℂ) ((-(1/2 : ℝ) : ℝ) : ℂ) ((-(11/8 : ℝ) : ℝ) : ℂ)]
    · simp only [Complex.ofReal_zero, zero_smul, add_zero, zero_add]; try abel
    all_goals (dsimp [tab2ExpectedInt, t3, s3]; push_cast; norm_num; try (field_simp [hne3]; try ring))
  · -- `Z, X, true`
    dsimp only [se, cmp2LocalScale, cmp2LocalSideEffect, pauliXZMat]
    rw [embedOp_add, embedOp_add, embedOp_smul, embedOp_smul, embedOp_smul, embedOp_smul]
    change _ = _ • (EuZ * EvX) + (_ • EuX + _ • EuZ) + (_ • EvX + _ • EvZ) + _ • I_N
    rw [hmatch 0 0 ((((if true then (1:ℝ) else -1) * (1 / Real.sqrt 3) : ℝ) : ℂ)) 0 0 0 ((1 / (2 * Real.sqrt 3) : ℝ) : ℂ) ((-(1/2 : ℝ) : ℝ) : ℂ) ((-(11/8 : ℝ) : ℝ) : ℂ)]
    · simp only [Complex.ofReal_zero, zero_smul, add_zero, zero_add]; try abel
    all_goals (dsimp [tab2ExpectedInt, t3, s3]; push_cast; norm_num; try (field_simp [hne3]; try ring))
  · -- `Z, Z, false`
    dsimp only [se, cmp2LocalScale, cmp2LocalSideEffect, pauliXZMat]
    rw [embedOp_add, embedOp_add, embedOp_smul, embedOp_smul, embedOp_smul, embedOp_smul]
    change _ = _ • (EuZ * EvZ) + (_ • EuX + _ • EuZ) + (_ • EvX + _ • EvZ) + _ • I_N
    rw [hmatch 0 0 0 ((((if false then (1:ℝ) else -1) * (1 / 3) : ℝ) : ℂ)) 0 ((-(1/6 : ℝ) : ℝ) : ℂ) 0 ((-(1/6 : ℝ) : ℝ) : ℂ) ((-(5/6 : ℝ) : ℝ) : ℂ)]
    · simp only [Complex.ofReal_zero, zero_smul, add_zero, zero_add]; try abel
    all_goals (dsimp [tab2ExpectedInt, t3, s3]; push_cast; norm_num; try (field_simp [hne3]; try ring))
  · -- `Z, Z, true`
    dsimp only [se, cmp2LocalScale, cmp2LocalSideEffect, pauliXZMat]
    rw [embedOp_add, embedOp_add, embedOp_smul, embedOp_smul, embedOp_smul, embedOp_smul]
    change _ = _ • (EuZ * EvZ) + (_ • EuX + _ • EuZ) + (_ • EvX + _ • EvZ) + _ • I_N
    rw [hmatch 0 0 0 ((((if true then (1:ℝ) else -1) * (1 / 3) : ℝ) : ℂ)) 0 ((1/6 : ℝ) : ℂ) 0 ((1/6 : ℝ) : ℂ) ((-(2/3 : ℝ) : ℝ) : ℂ)]
    · simp only [Complex.ofReal_zero, zero_smul, add_zero, zero_add]; try abel
    all_goals (dsimp [tab2ExpectedInt, t3, s3]; push_cast; norm_num; try (field_simp [hne3]; try ring))

/-! ### 4. Global 1-Term-Per-Edge Real `{XX, XZ, ZX, ZZ, X, Z}` Hamiltonian & Full CMP Theorem -/

/-- A single 2-local real `{X, Z}` interaction term `coeff • (P₁_u * P₂_v)` on `u < v`. -/
structure TwoLocalXZTerm (N : ℕ) where
  u : Fin N
  v : Fin N
  huv : u < v
  p₁ : PauliXZ
  p₂ : PauliXZ
  coeff : ℝ

/-- A real 2-local `{XX, XZ, ZX, ZZ, X, Z}` Hamiltonian on `N` qubits with at most ONE 2-local term
    per unordered pair `{u, v}` (`distinct_edges`). -/
structure RealXZHam (N : ℕ) where
  constShift : ℝ
  oneLocalX : Fin N → ℝ
  oneLocalZ : Fin N → ℝ
  twoLocal : List (TwoLocalXZTerm N)
  distinct_edges : (twoLocal.map fun t => (t.u, t.v)).Nodup

/-- Physical `2^N × 2^N` Hermitian matrix of a `RealXZHam N`. -/
def RealXZHam.toMatrix {N : ℕ} (H : RealXZHam N) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  (H.constShift : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) +
  (∑ b : Fin N, ((H.oneLocalX b : ℂ) • embedOp (singleEmb N b) matX2 +
                 (H.oneLocalZ b : ℂ) • embedOp (singleEmb N b) matZ2)) +
  (H.twoLocal.map fun t =>
    (t.coeff : ℂ) • (embedOp (singleEmb N t.u) (pauliXZMat t.p₁) *
                     embedOp (singleEmb N t.v) (pauliXZMat t.p₂))).sum

/-- Scaling amplitude `√(|t.coeff| / cmp2LocalScale t.p₁ t.p₂ (0 ≤ t.coeff))` for term `t`. -/
def termAmp {N : ℕ} (t : TwoLocalXZTerm N) : ℝ :=
  Real.sqrt (|t.coeff| / cmp2LocalScale t.p₁ t.p₂ (decide (0 ≤ t.coeff)))

lemma termAmp_sq {N : ℕ} (t : TwoLocalXZTerm N) :
    (termAmp t) ^ 2 * ((if decide (0 ≤ t.coeff) then (1 : ℝ) else -1) *
      cmp2LocalScale t.p₁ t.p₂ (decide (0 ≤ t.coeff))) = t.coeff := by
  have hs : 0 < cmp2LocalScale t.p₁ t.p₂ (decide (0 ≤ t.coeff)) := cmp2LocalScale_pos _ _ _
  have hnn : 0 ≤ |t.coeff| / cmp2LocalScale t.p₁ t.p₂ (decide (0 ≤ t.coeff)) :=
    div_nonneg (abs_nonneg _) (le_of_lt hs)
  rw [termAmp, Real.sq_sqrt hnn]
  have hsne : cmp2LocalScale t.p₁ t.p₂ (decide (0 ≤ t.coeff)) ≠ 0 := ne_of_gt hs
  by_cases hc : 0 ≤ t.coeff
  · have h1 : (if decide (0 ≤ t.coeff) then (1 : ℝ) else -1) = 1 := by simp [hc]
    rw [h1, one_mul, abs_of_nonneg hc]
    exact div_mul_cancel₀ _ hsne
  · have h1 : (if decide (0 ≤ t.coeff) then (1 : ℝ) else -1) = -1 := by simp [hc]
    rw [h1, neg_mul, one_mul, abs_of_neg (lt_of_not_ge hc), mul_neg, div_mul_cancel₀ _ hsne, neg_neg]

/-- Inter-block Heisenberg perturbation `V_m(t)` for a single 2-local term `t`. -/
def termVm {N : ℕ} (t : TwoLocalXZTerm N) : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ :=
  (termAmp t : ℂ) • ∑ i : Fin 4, ∑ j : Fin 4,
    (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
      heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j)

/-- Global `O(√Δ)` inter-block Heisenberg perturbation `V_m = ∑_{t ∈ twoLocal} V_m(t)`. -/
def cmpGlobalVm {N : ℕ} (H : RealXZHam N) : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ :=
  (H.twoLocal.map termVm).sum

/-- Net 1-local `X` coefficient needed on block `b` (target `oneLocalX b` minus all 2nd-order side effects). -/
def netOneLocalX {N : ℕ} (H : RealXZHam N) (b : Fin N) : ℝ :=
  H.oneLocalX b -
    (H.twoLocal.map fun t =>
      (termAmp t) ^ 2 *
        ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) +
         (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0))).sum

/-- Net 1-local `Z` coefficient needed on block `b` (target `oneLocalZ b` minus all 2nd-order side effects). -/
def netOneLocalZ {N : ℕ} (H : RealXZHam N) (b : Fin N) : ℝ :=
  H.oneLocalZ b -
    (H.twoLocal.map fun t =>
      (termAmp t) ^ 2 *
        ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) +
         (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0))).sum

/-- Net constant shift needed in `V_e` (cancelling both 2nd-order constant shifts and `cmpEnc4_one_local_universal` shifts). -/
def netConstShift {N : ℕ} (H : RealXZHam N) : ℝ :=
  H.constShift -
    (H.twoLocal.map fun t =>
      (termAmp t) ^ 2 * (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.2).sum -
    ∑ b : Fin N, (netOneLocalZ H b - Real.sqrt 3 * netOneLocalX H b) / 2

/-- Intra-block Heisenberg perturbation `V_e` implementing all net 1-local terms + exact constant shift! -/
def cmpGlobalVe {N : ℕ} (H : RealXZHam N) : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ :=
  (netConstShift H : ℂ) • (1 : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ) +
  ∑ b : Fin N,
    ((((netOneLocalX H b / Real.sqrt 3 : ℝ) : ℂ)) •
        heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 3) +
     ((((netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2 : ℝ) : ℂ)) •
        heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 2))

lemma cmpGlobalVm_isHermitian {N : ℕ} (H : RealXZHam N) : (cmpGlobalVm H).IsHermitian := by
  unfold cmpGlobalVm
  have hlist : ∀ l : List (TwoLocalXZTerm N), ((l.map termVm).sum).IsHermitian := by
    intro l; induction l with
    | nil => simp [IsHermitian]
    | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons]
      refine IsHermitian.add ?_ ih
      unfold termVm
      refine isHermitian_real_smul ?_ _
      rw [IsHermitian, conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [conjTranspose_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (isHermitian_real_smul (heisenberg_isHermitian _ _ _) _).eq
  exact hlist H.twoLocal

lemma cmpGlobalVe_isHermitian {N : ℕ} (H : RealXZHam N) : (cmpGlobalVe H).IsHermitian := by
  unfold cmpGlobalVe
  refine IsHermitian.add (isHermitian_real_smul isHermitian_one _) ?_
  rw [IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact ((isHermitian_real_smul (heisenberg_isHermitian _ _ _) _).add
         (isHermitian_real_smul (heisenberg_isHermitian _ _ _) _)).eq

lemma cmpGlobalVm_first_order_zero {N : ℕ} (H : RealXZHam N) :
    (cmpGlobalEnc N * (cmpGlobalEnc N)ᴴ) * cmpGlobalVm H * (cmpGlobalEnc N * (cmpGlobalEnc N)ᴴ) = 0 := by
  suffices h0 : (cmpGlobalEnc N)ᴴ * cmpGlobalVm H * cmpGlobalEnc N = 0 by
    calc (cmpGlobalEnc N * (cmpGlobalEnc N)ᴴ) * cmpGlobalVm H * (cmpGlobalEnc N * (cmpGlobalEnc N)ᴴ)
        = cmpGlobalEnc N * ((cmpGlobalEnc N)ᴴ * cmpGlobalVm H * cmpGlobalEnc N) * (cmpGlobalEnc N)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  unfold cmpGlobalVm
  have hlist : ∀ l : List (TwoLocalXZTerm N),
      (cmpGlobalEnc N)ᴴ * (l.map termVm).sum * cmpGlobalEnc N = 0 := by
    intro l; induction l with
    | nil => simp
    | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.add_mul, ih, add_zero]
      unfold termVm
      rw [Matrix.mul_smul, Matrix.smul_mul]
      suffices hinner : (cmpGlobalEnc N)ᴴ *
          (∑ i : Fin 4, ∑ j : Fin 4,
            (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
              heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j)) *
          cmpGlobalEnc N = 0 by rw [hinner, smul_zero]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, cmpGlobalEnc_interblock_bond_zero N (ne_of_lt t.huv), smul_zero]
  exact hlist H.twoLocal

lemma cmpGlobalH0_mul_Vm_enc {N : ℕ} (H : RealXZHam N) :
    cmpGlobalH0 N * (cmpGlobalVm H * cmpGlobalEnc N) = (8 : ℂ) • (cmpGlobalVm H * cmpGlobalEnc N) := by
  unfold cmpGlobalVm
  have hlist : ∀ l : List (TwoLocalXZTerm N),
      cmpGlobalH0 N * ((l.map termVm).sum * cmpGlobalEnc N) =
        (8 : ℂ) • ((l.map termVm).sum * cmpGlobalEnc N) := by
    intro l; induction l with
    | nil => simp
    | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.add_mul, Matrix.mul_add, ih, smul_add]
      apply congrArg (· + (8 : ℂ) • ((rest.map termVm).sum * cmpGlobalEnc N))
      unfold termVm
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_comm]
      apply congrArg ((termAmp t : ℂ) • ·)
      rw [Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, cmpGlobalH0_mul_interblock_bond N (ne_of_lt t.huv) i j, smul_comm]
  exact hlist H.twoLocal

/-- **Exact Effective Hamiltonian Identity (`thm:heisenberg`)**:
    For ANY 1-term-per-edge real `{XX, XZ, ZX, ZZ, X, Z}` Hamiltonian `H : RealXZHam N`,
    `W_Nᴴ * (V_e - V_m * (H_0^{tot})^+ * V_m) * W_N = H.toMatrix` **EXACTLY**! -/
theorem cmpGlobal_effective_eq {N : ℕ} (H : RealXZHam N) :
    let H₀ := cmpGlobalH0 N
    let hH₀ := cmpGlobalH0_isHermitian N
    let H₀inv := hermFun hH₀ (fun x => if x < 1 / 2 then 0 else x⁻¹)
    (cmpGlobalEnc N)ᴴ * (cmpGlobalVe H - cmpGlobalVm H * H₀inv * cmpGlobalVm H) * cmpGlobalEnc N =
      H.toMatrix := by
  intro H₀ hH₀ H₀inv
  -- Step 1: `H₀inv * (V_m * W_N) = (1 / 8) • (V_m * W_N)`!
  have hpinv : H₀inv * (cmpGlobalVm H * cmpGlobalEnc N) = (1 / 8 : ℂ) • (cmpGlobalVm H * cmpGlobalEnc N) := by
    have h := hermFun_mul_of_eigen hH₀ (fun x => if x < 1 / 2 then 0 else x⁻¹)
      (c := 8) (cmpGlobalH0_mul_Vm_enc H)
    have h8 : ((if (8 : ℝ) < 1 / 2 then (0 : ℝ) else (8 : ℝ)⁻¹ : ℝ) : ℂ) = (1 / 8 : ℂ) := by
      have : ¬((8 : ℝ) < 1 / 2) := by norm_num
      rw [if_neg this]; push_cast; ring
    rw [h8] at h; exact h
  -- Step 2: Expand `-(1/8) W_Nᴴ V_m² W_N` using `distinct_edges` + `cmpGlobalEnc_cross_edge_zero`!
  have hVm2 : (cmpGlobalEnc N)ᴴ * (cmpGlobalVm H * H₀inv * cmpGlobalVm H) * cmpGlobalEnc N =
      (1 / 8 : ℂ) • ((H.twoLocal.map fun t =>
        (cmpGlobalEnc N)ᴴ * (termVm t * termVm t) * cmpGlobalEnc N).sum) := by
    have hstep1 : (cmpGlobalEnc N)ᴴ * (cmpGlobalVm H * H₀inv * cmpGlobalVm H) * cmpGlobalEnc N =
        (1 / 8 : ℂ) • ((cmpGlobalEnc N)ᴴ * (cmpGlobalVm H * cmpGlobalVm H) * cmpGlobalEnc N) := by
      calc (cmpGlobalEnc N)ᴴ * (cmpGlobalVm H * H₀inv * cmpGlobalVm H) * cmpGlobalEnc N
          = (cmpGlobalEnc N)ᴴ * cmpGlobalVm H * (H₀inv * (cmpGlobalVm H * cmpGlobalEnc N)) := by
              simp only [Matrix.mul_assoc]
        _ = (cmpGlobalEnc N)ᴴ * cmpGlobalVm H * ((1 / 8 : ℂ) • (cmpGlobalVm H * cmpGlobalEnc N)) := by
              rw [hpinv]
        _ = (1 / 8 : ℂ) • ((cmpGlobalEnc N)ᴴ * (cmpGlobalVm H * cmpGlobalVm H) * cmpGlobalEnc N) := by
              rw [Matrix.mul_smul]; simp only [Matrix.mul_assoc]
    rw [hstep1]
    apply congrArg ((1 / 8 : ℂ) • ·)
    -- Helper: cross product of two distinct terms vanishes!
    have hcross : ∀ (t₁ t₂ : TwoLocalXZTerm N), (t₁.u, t₁.v) ≠ (t₂.u, t₂.v) →
        (cmpGlobalEnc N)ᴴ * (termVm t₁ * termVm t₂) * cmpGlobalEnc N = 0 := by
      intro t₁ t₂ hne
      unfold termVm
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul]
      suffices hinner : (cmpGlobalEnc N)ᴴ *
          ((∑ i : Fin 4, ∑ j : Fin 4, (cmp2LocalAlpha t₁.p₁ t₁.p₂ (decide (0 ≤ t₁.coeff)) i j : ℂ) •
              heisenberg (4 * N) (blockEmb 4 N t₁.u i) (blockEmb 4 N t₁.v j)) *
           (∑ k : Fin 4, ∑ l : Fin 4, (cmp2LocalAlpha t₂.p₁ t₂.p₂ (decide (0 ≤ t₂.coeff)) k l : ℂ) •
              heisenberg (4 * N) (blockEmb 4 N t₂.u k) (blockEmb 4 N t₂.v l))) *
          cmpGlobalEnc N = 0 by rw [hinner, smul_zero, smul_zero]
      rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_eq_zero fun j _ => ?_
      rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_eq_zero fun k _ => ?_
      rw [Matrix.mul_sum, Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_eq_zero fun l _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [cmpGlobalEnc_cross_edge_zero N t₁.huv t₂.huv hne i j k l, smul_zero, smul_zero]
    -- Prove by induction on `l : List (TwoLocalXZTerm N)` with `(l.map (fun t => (t.u, t.v))).Nodup`!
    have hdiag : ∀ l : List (TwoLocalXZTerm N),
        (l.map fun t => (t.u, t.v)).Nodup →
        (cmpGlobalEnc N)ᴴ * ((l.map termVm).sum * (l.map termVm).sum) * cmpGlobalEnc N =
          (l.map fun t => (cmpGlobalEnc N)ᴴ * (termVm t * termVm t) * cmpGlobalEnc N).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons t rest ih =>
        intro hnd
        simp only [List.map_cons, List.nodup_cons] at hnd
        rcases hnd with ⟨hnotmem, hnd_rest⟩
        have hcross_r : ∀ r ∈ rest, (t.u, t.v) ≠ (r.u, r.v) := fun r hr heq =>
          hnotmem (List.mem_map.mpr ⟨r, hr, heq.symm⟩)
        have hsum_lr : ∀ (xs : List (TwoLocalXZTerm N)),
            (∀ r ∈ xs, (t.u, t.v) ≠ (r.u, r.v)) →
            (cmpGlobalEnc N)ᴴ * (termVm t * (xs.map termVm).sum) * cmpGlobalEnc N = 0 ∧
            (cmpGlobalEnc N)ᴴ * ((xs.map termVm).sum * termVm t) * cmpGlobalEnc N = 0 := by
          intro xs hxs
          induction xs with
          | nil => simp
          | cons r ys ihys =>
            have h1 := hxs r (List.mem_cons_self ..)
            have h2 := ihys (fun y hy => hxs y (List.mem_cons_of_mem r hy))
            simp only [List.map_cons, List.sum_cons, Matrix.mul_add, Matrix.add_mul]
            rw [hcross t r h1, hcross r t h1.symm, h2.1, h2.2]
            exact ⟨add_zero 0, add_zero 0⟩
        have ⟨hl, hr⟩ := hsum_lr rest hcross_r
        simp only [List.map_cons, List.sum_cons, Matrix.add_mul, Matrix.mul_add, hl, hr,
          ih hnd_rest, add_zero, zero_add]
    exact hdiag H.twoLocal H.distinct_edges
  -- Step 3: Evaluate each diagonal term `-(1/8) W_Nᴴ (termVm t)² W_N` via `cmp_tab2Local_exact`!
  have hneg_Vm2 :
      -((cmpGlobalEnc N)ᴴ * (cmpGlobalVm H * H₀inv * cmpGlobalVm H) * cmpGlobalEnc N) =
      (H.twoLocal.map fun t =>
        (t.coeff : ℂ) • (embedOp (singleEmb N t.u) (pauliXZMat t.p₁) *
                         embedOp (singleEmb N t.v) (pauliXZMat t.p₂)) +
        (((termAmp t) ^ 2 : ℝ) : ℂ) • (
          embedOp (singleEmb N t.u) (((cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 : ℂ) • matX2 +
            ((cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 : ℂ) • matZ2) +
          embedOp (singleEmb N t.v) (((cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 : ℂ) • matX2 +
            ((cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 : ℂ) • matZ2) +
          ((cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.2 : ℂ) •
            (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ))).sum := by
    rw [hVm2]
    have hsmul_list : ∀ (c : ℂ) (ls : List (Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)),
        c • ls.sum = (ls.map (c • ·)).sum := by
      intro c ls; induction ls with
      | nil => simp
      | cons x xs ih => simp [ih, smul_add]
    rw [← neg_smul, hsmul_list, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    dsimp only [Function.comp_def, termVm]
    have hamp : (termAmp t : ℂ) * (termAmp t : ℂ) = (((termAmp t) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hpull : (-(1 / 8 : ℂ)) • ((cmpGlobalEnc N)ᴴ *
        (((termAmp t : ℂ) • ∑ i : Fin 4, ∑ j : Fin 4,
            (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
              heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j)) *
         ((termAmp t : ℂ) • ∑ i : Fin 4, ∑ j : Fin 4,
            (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
              heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j))) *
        cmpGlobalEnc N) =
        (((termAmp t) ^ 2 : ℝ) : ℂ) •
          ((-(1 / 8 : ℂ)) • ((cmpGlobalEnc N)ᴴ *
            ((∑ i : Fin 4, ∑ j : Fin 4,
                (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
                  heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j)) *
             (∑ i : Fin 4, ∑ j : Fin 4,
                (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
                  heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j))) *
            cmpGlobalEnc N)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hamp]
      congr 1; ring
    rw [hpull, cmp_tab2Local_exact N (ne_of_lt t.huv) t.p₁ t.p₂ (decide (0 ≤ t.coeff))]
    rw [smul_add, smul_add, smul_add, smul_smul]
    have hcoeff : (((termAmp t) ^ 2 : ℝ) : ℂ) *
        (((if decide (0 ≤ t.coeff) then (1 : ℝ) else -1) *
          cmp2LocalScale t.p₁ t.p₂ (decide (0 ≤ t.coeff)) : ℝ) : ℂ) = (t.coeff : ℂ) := by
      rw [← Complex.ofReal_mul, termAmp_sq t]
    rw [hcoeff]
    simp only [smul_add, add_assoc]
  -- Step 4: Evaluate `W_Nᴴ * V_e * W_N` via `blockEnc_proj_single` + `cmpEnc4_one_local_universal`!
  have hVe : (cmpGlobalEnc N)ᴴ * cmpGlobalVe H * cmpGlobalEnc N =
      (netConstShift H : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) +
      ∑ b : Fin N,
        ((netOneLocalX H b : ℂ) • embedOp (singleEmb N b) matX2 +
         (netOneLocalZ H b : ℂ) • embedOp (singleEmb N b) matZ2 +
         ((((netOneLocalZ H b - Real.sqrt 3 * netOneLocalX H b) / 2 : ℝ) : ℂ)) •
           (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)) := by
    unfold cmpGlobalVe
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        cmpGlobalEnc_isometry N]
    apply congrArg ((netConstShift H : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) + ·)
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [cmpGlobalEnc]
    rw [← heisenberg_intrablock_eq N b 0 3, ← heisenberg_intrablock_eq N b 0 2,
        ← embedOp_smul, ← embedOp_smul, ← embedOp_add,
        blockEnc_proj_single 4 N cmpEnc4_isometry b]
    have h1 := cmpEnc4_one_local_universal (netOneLocalX H b) (netOneLocalZ H b)
    dsimp only at h1
    rw [h1, embedOp_add, embedOp_add, embedOp_smul, embedOp_smul, embedOp_smul]
    have hI : matI2 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext r c; fin_cases r <;> fin_cases c <;> simp [matI2]
    rw [hI, embedOp_one]
  -- Step 5: Sum `hVe` and `hneg_Vm2` — EVERY side-effect and constant cancels identically to `H.toMatrix`!
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_eq_add_neg, hVe, hneg_Vm2]
  -- Split the list sum in `hneg_Vm2` into 2-local + 1-local-u + 1-local-v + const!
  have hlist_split : ∀ (ls : List (TwoLocalXZTerm N)),
      (ls.map fun t =>
        (t.coeff : ℂ) • (embedOp (singleEmb N t.u) (pauliXZMat t.p₁) *
                         embedOp (singleEmb N t.v) (pauliXZMat t.p₂)) +
        (((termAmp t) ^ 2 : ℝ) : ℂ) • (
          embedOp (singleEmb N t.u) (((cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 : ℂ) • matX2 +
            ((cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 : ℂ) • matZ2) +
          embedOp (singleEmb N t.v) (((cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 : ℂ) • matX2 +
            ((cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 : ℂ) • matZ2) +
          ((cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.2 : ℂ) •
            (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ))).sum =
      (ls.map fun t =>
        (t.coeff : ℂ) • (embedOp (singleEmb N t.u) (pauliXZMat t.p₁) *
                         embedOp (singleEmb N t.v) (pauliXZMat t.p₂))).sum +
      (∑ b : Fin N,
        ((((ls.map fun t => (termAmp t) ^ 2 *
          ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) +
           (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0))).sum : ℝ) : ℂ) •
          embedOp (singleEmb N b) matX2 +
        (((ls.map fun t => (termAmp t) ^ 2 *
          ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) +
           (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0))).sum : ℝ) : ℂ) •
          embedOp (singleEmb N b) matZ2)) +
      (((ls.map fun t => (termAmp t) ^ 2 *
        (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.2).sum : ℝ) : ℂ) •
          (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) := by
    intro ls
    induction ls with
    | nil => simp
    | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      -- Pull the single-term `t` side-effect into `∑ b : Fin N` using `Finset.sum_ite_eq`!
      have ht_side :
          (((termAmp t) ^ 2 : ℝ) : ℂ) • (
            embedOp (singleEmb N t.u) (((cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 : ℂ) • matX2 +
              ((cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 : ℂ) • matZ2) +
            embedOp (singleEmb N t.v) (((cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 : ℂ) • matX2 +
              ((cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 : ℂ) • matZ2)) =
          ∑ b : Fin N,
            (((((termAmp t) ^ 2 *
              ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) +
               (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0)) : ℝ) : ℂ)) •
              embedOp (singleEmb N b) matX2 +
            ((((termAmp t) ^ 2 *
              ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) +
               (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0)) : ℝ) : ℂ)) •
              embedOp (singleEmb N b) matZ2) := by
        simp only [embedOp_add, embedOp_smul, smul_add, smul_smul, Finset.sum_add_distrib]
        have hsum_ite : ∀ (w : Fin N) (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ),
            (∑ b : Fin N, ((((termAmp t) ^ 2 * (if w = b then c else 0) : ℝ) : ℂ)) • embedOp (singleEmb N b) M) =
            (((termAmp t) ^ 2 : ℝ) : ℂ) • ((c : ℂ) • embedOp (singleEmb N w) M) := fun w c M => by
          rw [Finset.sum_eq_single w]
          · simp only [↓reduceIte, Complex.ofReal_mul, smul_smul]
          · intro b _ hbw; simp [Ne.symm hbw]
          · intro h; exact (h (Finset.mem_univ w)).elim
        have hXsplit : ∀ b : Fin N,
            ((((termAmp t) ^ 2 *
              ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) +
               (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0)) : ℝ) : ℂ)) •
              embedOp (singleEmb N b) matX2 =
            ((((termAmp t) ^ 2 * (if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) : ℝ) : ℂ)) •
              embedOp (singleEmb N b) matX2 +
            ((((termAmp t) ^ 2 * (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0) : ℝ) : ℂ)) •
              embedOp (singleEmb N b) matX2 := fun b => by
          rw [← add_smul, ← Complex.ofReal_add, mul_add]
        have hZsplit : ∀ b : Fin N,
            ((((termAmp t) ^ 2 *
              ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) +
               (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0)) : ℝ) : ℂ)) •
              embedOp (singleEmb N b) matZ2 =
            ((((termAmp t) ^ 2 * (if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) : ℝ) : ℂ)) •
              embedOp (singleEmb N b) matZ2 +
            ((((termAmp t) ^ 2 * (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0) : ℝ) : ℂ)) •
              embedOp (singleEmb N b) matZ2 := fun b => by
          rw [← add_smul, ← Complex.ofReal_add, mul_add]
        simp_rw [hXsplit, hZsplit, Finset.sum_add_distrib, hsum_ite]
        rw [embedOp_add, embedOp_add, embedOp_smul, embedOp_smul, embedOp_smul, embedOp_smul]
        simp only [smul_add, smul_smul]; abel
      -- Combine the `∑ b` and constant terms cleanly!
      rw [smul_add, smul_smul, ← Complex.ofReal_mul, ht_side]
      have hsum_add :
          (∑ b : Fin N,
            (((((termAmp t) ^ 2 *
              ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) +
               (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0)) +
              (rest.map fun t => (termAmp t) ^ 2 *
                ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) +
                 (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0))).sum : ℝ) : ℂ)) •
              embedOp (singleEmb N b) matX2 +
            ((((termAmp t) ^ 2 *
              ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) +
               (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0)) +
              (rest.map fun t => (termAmp t) ^ 2 *
                ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) +
                 (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0))).sum : ℝ) : ℂ)) •
              embedOp (singleEmb N b) matZ2)) =
          (∑ b : Fin N,
            (((((termAmp t) ^ 2 *
              ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) +
               (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0)) : ℝ) : ℂ)) •
              embedOp (singleEmb N b) matX2 +
            ((((termAmp t) ^ 2 *
              ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) +
               (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0)) : ℝ) : ℂ)) •
              embedOp (singleEmb N b) matZ2)) +
          (∑ b : Fin N,
            ((((rest.map fun t => (termAmp t) ^ 2 *
              ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) +
               (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0))).sum : ℝ) : ℂ) •
              embedOp (singleEmb N b) matX2 +
            (((rest.map fun t => (termAmp t) ^ 2 *
              ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) +
               (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0))).sum : ℝ) : ℂ) •
              embedOp (singleEmb N b) matZ2)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        push_cast; simp only [add_smul]; abel
      rw [hsum_add]
      push_cast; simp only [add_smul]; abel
  rw [hlist_split H.twoLocal]
  -- Cancel `netOneLocalX`, `netOneLocalZ`, and `netConstShift` identically!
  unfold RealXZHam.toMatrix
  have h1loc :
      (∑ b : Fin N,
        ((netOneLocalX H b : ℂ) • embedOp (singleEmb N b) matX2 +
         (netOneLocalZ H b : ℂ) • embedOp (singleEmb N b) matZ2 +
         ((((netOneLocalZ H b - Real.sqrt 3 * netOneLocalX H b) / 2 : ℝ) : ℂ)) •
           (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ))) +
      (∑ b : Fin N,
        ((((H.twoLocal.map fun t => (termAmp t) ^ 2 *
          ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) +
           (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0))).sum : ℝ) : ℂ) •
          embedOp (singleEmb N b) matX2 +
        (((H.twoLocal.map fun t => (termAmp t) ^ 2 *
          ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) +
           (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0))).sum : ℝ) : ℂ) •
          embedOp (singleEmb N b) matZ2)) =
      (∑ b : Fin N,
        ((H.oneLocalX b : ℂ) • embedOp (singleEmb N b) matX2 +
         (H.oneLocalZ b : ℂ) • embedOp (singleEmb N b) matZ2)) +
      ((∑ b : Fin N, (netOneLocalZ H b - Real.sqrt 3 * netOneLocalX H b) / 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) := by
    rw [← Finset.sum_add_distrib, Complex.ofReal_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    set sX : ℂ := (((H.twoLocal.map fun t => (termAmp t) ^ 2 *
      ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) +
       (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0))).sum : ℝ) : ℂ)
    set sZ : ℂ := (((H.twoLocal.map fun t => (termAmp t) ^ 2 *
      ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) +
       (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0))).sum : ℝ) : ℂ)
    have hx : (netOneLocalX H b : ℂ) + sX = (H.oneLocalX b : ℂ) := by
      dsimp [sX]; rw [← Complex.ofReal_add]; congr 1; unfold netOneLocalX; ring
    have hz : (netOneLocalZ H b : ℂ) + sZ = (H.oneLocalZ b : ℂ) := by
      dsimp [sZ]; rw [← Complex.ofReal_add]; congr 1; unfold netOneLocalZ; ring
    calc ((netOneLocalX H b : ℂ) • embedOp (singleEmb N b) matX2 +
           (netOneLocalZ H b : ℂ) • embedOp (singleEmb N b) matZ2 +
           ((((netOneLocalZ H b - Real.sqrt 3 * netOneLocalX H b) / 2 : ℝ) : ℂ)) •
             (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)) +
          (sX • embedOp (singleEmb N b) matX2 + sZ • embedOp (singleEmb N b) matZ2)
        = ((netOneLocalX H b : ℂ) + sX) • embedOp (singleEmb N b) matX2 +
          ((netOneLocalZ H b : ℂ) + sZ) • embedOp (singleEmb N b) matZ2 +
          ((((netOneLocalZ H b - Real.sqrt 3 * netOneLocalX H b) / 2 : ℝ) : ℂ)) •
            (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) := by
          simp only [add_smul]; abel
      _ = ((H.oneLocalX b : ℂ) • embedOp (singleEmb N b) matX2 +
           (H.oneLocalZ b : ℂ) • embedOp (singleEmb N b) matZ2) +
          ((((netOneLocalZ H b - Real.sqrt 3 * netOneLocalX H b) / 2 : ℝ) : ℂ)) •
            (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) := by rw [hx, hz]
  have hconst : (netConstShift H : ℂ) +
      ((∑ b : Fin N, (netOneLocalZ H b - Real.sqrt 3 * netOneLocalX H b) / 2 : ℝ) : ℂ) +
      (((H.twoLocal.map fun t => (termAmp t) ^ 2 *
        (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.2).sum : ℝ) : ℂ) =
      (H.constShift : ℂ) := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_add]; congr 1; unfold netConstShift; ring
  calc (netConstShift H : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) +
        (∑ b : Fin N,
          ((netOneLocalX H b : ℂ) • embedOp (singleEmb N b) matX2 +
           (netOneLocalZ H b : ℂ) • embedOp (singleEmb N b) matZ2 +
           ((((netOneLocalZ H b - Real.sqrt 3 * netOneLocalX H b) / 2 : ℝ) : ℂ)) • 1)) +
        ((H.twoLocal.map fun t =>
          (t.coeff : ℂ) • (embedOp (singleEmb N t.u) (pauliXZMat t.p₁) *
                           embedOp (singleEmb N t.v) (pauliXZMat t.p₂))).sum +
         (∑ b : Fin N,
          ((((H.twoLocal.map fun t => (termAmp t) ^ 2 *
            ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) +
             (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0))).sum : ℝ) : ℂ) •
            embedOp (singleEmb N b) matX2 +
          (((H.twoLocal.map fun t => (termAmp t) ^ 2 *
            ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) +
             (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0))).sum : ℝ) : ℂ) •
            embedOp (singleEmb N b) matZ2)) +
         (((H.twoLocal.map fun t => (termAmp t) ^ 2 *
           (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.2).sum : ℝ) : ℂ) • 1)
      = ((netConstShift H : ℂ) • 1 +
          (((H.twoLocal.map fun t => (termAmp t) ^ 2 *
            (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.2).sum : ℝ) : ℂ) • 1) +
        ((∑ b : Fin N,
          ((netOneLocalX H b : ℂ) • embedOp (singleEmb N b) matX2 +
           (netOneLocalZ H b : ℂ) • embedOp (singleEmb N b) matZ2 +
           ((((netOneLocalZ H b - Real.sqrt 3 * netOneLocalX H b) / 2 : ℝ) : ℂ)) • 1)) +
         (∑ b : Fin N,
          ((((H.twoLocal.map fun t => (termAmp t) ^ 2 *
            ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) +
             (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0))).sum : ℝ) : ℂ) •
            embedOp (singleEmb N b) matX2 +
          (((H.twoLocal.map fun t => (termAmp t) ^ 2 *
            ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) +
             (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0))).sum : ℝ) : ℂ) •
            embedOp (singleEmb N b) matZ2))) +
        (H.twoLocal.map fun t =>
          (t.coeff : ℂ) • (embedOp (singleEmb N t.u) (pauliXZMat t.p₁) *
                           embedOp (singleEmb N t.v) (pauliXZMat t.p₂))).sum := by abel
    _ = ((netConstShift H : ℂ) +
          ((∑ b : Fin N, (netOneLocalZ H b - Real.sqrt 3 * netOneLocalX H b) / 2 : ℝ) : ℂ) +
          (((H.twoLocal.map fun t => (termAmp t) ^ 2 *
            (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.2).sum : ℝ) : ℂ)) • 1 +
        (∑ b : Fin N, ((H.oneLocalX b : ℂ) • embedOp (singleEmb N b) matX2 +
                       (H.oneLocalZ b : ℂ) • embedOp (singleEmb N b) matZ2)) +
        (H.twoLocal.map fun t =>
          (t.coeff : ℂ) • (embedOp (singleEmb N t.u) (pauliXZMat t.p₁) *
                           embedOp (singleEmb N t.v) (pauliXZMat t.p₂))).sum := by
        rw [h1loc]; simp only [add_smul]; abel
    _ = (H.constShift : ℂ) • 1 +
        (∑ b : Fin N, ((H.oneLocalX b : ℂ) • embedOp (singleEmb N b) matX2 +
                       (H.oneLocalZ b : ℂ) • embedOp (singleEmb N b) matZ2)) +
        (H.twoLocal.map fun t =>
          (t.coeff : ℂ) • (embedOp (singleEmb N t.u) (pauliXZMat t.p₁) *
                           embedOp (singleEmb N t.v) (pauliXZMat t.p₂))).sum := by rw [hconst]

/-! ### 5. Explicit Operator Norm Bounds & Unconditional Global CMP Theorem -/

lemma opNormBound_csmul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {M : ℝ}
    (c : ℂ) (hA : opNormBound A M) : opNormBound (c • A) (‖c‖ * M) := by
  refine ⟨mul_nonneg (norm_nonneg c) hA.1, fun v => ?_⟩
  have h1 : vNormSq ((c • A) *ᵥ v) = ‖c‖ ^ 2 * vNormSq (A *ᵥ v) := by
    rw [smul_mulVec]
    unfold vNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_eq_norm_sq]
  rw [h1, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA.2 v) (sq_nonneg _)

/-- Operator norm bound `3` for a single Heisenberg bond `heisenberg n i j` (since `‖σ^α‖ ≤ 1`). -/
lemma heisenberg_opNormBound (n : ℕ) (i j : Fin n) : opNormBound (heisenberg n i j) 3 := by
  have hX : ∀ k : Fin n, opNormBound (σX n k) 1 := fun k => by
    rw [show σX n k = embedOp (singleEmb n k) (σX 1 0) from (embedOp_σX (singleEmb n k) 0).symm]
    refine embedOp_opNormBound _ ⟨by norm_num, fun v => ?_⟩
    simp only [one_pow, one_mul]
    have hsq : σX 1 0 * σX 1 0 = 1 := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [Matrix.mul_apply, σX, bitFlip, Fin.val_zero, Fin.val_one]
    have hh : (σX 1 0).IsHermitian := σX_isHermitian 1 0
    have hv : vNormSq (σX 1 0 *ᵥ v) = vNormSq v := by
      rw [vNormSq_eq_re_dot, vNormSq_eq_re_dot]
      congr 1
      calc star (σX 1 0 *ᵥ v) ⬝ᵥ (σX 1 0 *ᵥ v)
          = (star v ᵥ* (σX 1 0)ᴴ) ⬝ᵥ (σX 1 0 *ᵥ v) := by rw [star_mulVec]
        _ = star v ⬝ᵥ ((σX 1 0)ᴴ *ᵥ (σX 1 0 *ᵥ v)) := (dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ (((σX 1 0)ᴴ * σX 1 0) *ᵥ v) := by rw [mulVec_mulVec]
        _ = star v ⬝ᵥ v := by rw [hh.eq, hsq, one_mulVec]
    rw [hv]
  have hY : ∀ k : Fin n, opNormBound (σY n k) 1 := fun k => by
    rw [show σY n k = embedOp (singleEmb n k) (σY 1 0) from (embedOp_σY (singleEmb n k) 0).symm]
    refine embedOp_opNormBound _ ⟨by norm_num, fun v => ?_⟩
    simp only [one_pow, one_mul]
    have hsq : σY 1 0 * σY 1 0 = 1 := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [Matrix.mul_apply, σY, bitFlip, Fin.val_zero, Fin.val_one]
    have hh : (σY 1 0).IsHermitian := σY_isHermitian 1 0
    have hv : vNormSq (σY 1 0 *ᵥ v) = vNormSq v := by
      rw [vNormSq_eq_re_dot, vNormSq_eq_re_dot]
      congr 1
      calc star (σY 1 0 *ᵥ v) ⬝ᵥ (σY 1 0 *ᵥ v)
          = (star v ᵥ* (σY 1 0)ᴴ) ⬝ᵥ (σY 1 0 *ᵥ v) := by rw [star_mulVec]
        _ = star v ⬝ᵥ ((σY 1 0)ᴴ *ᵥ (σY 1 0 *ᵥ v)) := (dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ (((σY 1 0)ᴴ * σY 1 0) *ᵥ v) := by rw [mulVec_mulVec]
        _ = star v ⬝ᵥ v := by rw [hh.eq, hsq, one_mulVec]
    rw [hv]
  have hZ : ∀ k : Fin n, opNormBound (σZ n k) 1 := fun k => by
    rw [show σZ n k = embedOp (singleEmb n k) (σZ 1 0) from (embedOp_σZ (singleEmb n k) 0).symm]
    refine embedOp_opNormBound _ ⟨by norm_num, fun v => ?_⟩
    simp only [one_pow, one_mul]
    have hsq : σZ 1 0 * σZ 1 0 = 1 := by
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [Matrix.mul_apply, σZ, Fin.val_zero, Fin.val_one]
    have hh : (σZ 1 0).IsHermitian := σZ_isHermitian 1 0
    have hv : vNormSq (σZ 1 0 *ᵥ v) = vNormSq v := by
      rw [vNormSq_eq_re_dot, vNormSq_eq_re_dot]
      congr 1
      calc star (σZ 1 0 *ᵥ v) ⬝ᵥ (σZ 1 0 *ᵥ v)
          = (star v ᵥ* (σZ 1 0)ᴴ) ⬝ᵥ (σZ 1 0 *ᵥ v) := by rw [star_mulVec]
        _ = star v ⬝ᵥ ((σZ 1 0)ᴴ *ᵥ (σZ 1 0 *ᵥ v)) := (dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ (((σZ 1 0)ᴴ * σZ 1 0) *ᵥ v) := by rw [mulVec_mulVec]
        _ = star v ⬝ᵥ v := by rw [hh.eq, hsq, one_mulVec]
    rw [hv]
  have hXX : opNormBound (σX n i * σX n j) 1 := by
    simpa using opNormBound_mul (hX i) (hX j)
  have hYY : opNormBound (σY n i * σY n j) 1 := by
    simpa using opNormBound_mul (hY i) (hY j)
  have hZZ : opNormBound (σZ n i * σZ n j) 1 := by
    simpa using opNormBound_mul (hZ i) (hZ j)
  unfold heisenberg
  have h1 := opNormBound_add hXX hYY
  have h2 := opNormBound_add h1 hZZ
  simpa [show (1 : ℝ) + 1 + 1 = 3 by norm_num] using h2

/-- Explicit computable upper bound `cmpPertNorm H` on BOTH `‖V_m‖` and `‖V_e‖` and `‖H.toMatrix‖`! -/
def cmpPertNorm {N : ℕ} (H : RealXZHam N) : ℝ :=
  1 + |netConstShift H| + |H.constShift| +
  (∑ b : Fin N, (|H.oneLocalX b| + |H.oneLocalZ b| +
    3 * |netOneLocalX H b / Real.sqrt 3| + 3 * |(netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2|)) +
  (H.twoLocal.map fun t => |t.coeff| + 3 * |termAmp t| *
    ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|).sum

lemma cmpPertNorm_pos {N : ℕ} (H : RealXZHam N) : 0 < cmpPertNorm H := by
  unfold cmpPertNorm
  have h1 : 0 ≤ ∑ b : Fin N, (|H.oneLocalX b| + |H.oneLocalZ b| +
      3 * |netOneLocalX H b / Real.sqrt 3| + 3 * |(netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2|) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have h2 : 0 ≤ (H.twoLocal.map fun t => |t.coeff| + 3 * |termAmp t| *
      ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|).sum := by
    have hnn : ∀ l : List (TwoLocalXZTerm N), 0 ≤ (l.map fun t => |t.coeff| + 3 * |termAmp t| *
        ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|).sum := by
      intro l; induction l with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hs : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j| :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith [abs_nonneg t.coeff, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg (termAmp t))) hs]
    exact hnn H.twoLocal
  linarith [abs_nonneg (netConstShift H), abs_nonneg H.constShift]

lemma opNormBound_mono {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {c₁ c₂ : ℝ}
    (h : opNormBound A c₁) (hle : c₁ ≤ c₂) : opNormBound A c₂ :=
  ⟨le_trans h.1 hle, fun v => by
    have hsq : c₁ ^ 2 ≤ c₂ ^ 2 := by nlinarith [h.1]
    exact le_trans (h.2 v) (mul_le_mul_of_nonneg_right hsq (vNormSq_nonneg v))⟩

lemma opNormBound_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin d) (Fin d) ℂ) (c : ι → ℝ)
    (hA : ∀ i ∈ s, opNormBound (A i) (c i)) :
    opNormBound (∑ i ∈ s, A i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨by simp, fun v => by simp [vNormSq]⟩
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact opNormBound_add (hA a (Finset.mem_insert_self a t))
      (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)))

lemma opNormBound_list_sum {d : ℕ} {α : Type*} (l : List α)
    (A : α → Matrix (Fin d) (Fin d) ℂ) (c : α → ℝ)
    (hA : ∀ a ∈ l, opNormBound (A a) (c a)) :
    opNormBound ((l.map A).sum) ((l.map c).sum) := by
  induction l with
  | nil => exact ⟨by simp, fun v => by simp [vNormSq]⟩
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact opNormBound_add (hA a (List.mem_cons_self ..))
      (ih (fun x hx => hA x (List.mem_cons_of_mem a hx)))

lemma cmpGlobalVm_opNormBound {N : ℕ} (H : RealXZHam N) :
    opNormBound (cmpGlobalVm H) (cmpPertNorm H) := by
  have h1 : opNormBound (cmpGlobalVm H)
      ((H.twoLocal.map fun t => 3 * |termAmp t| *
        ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|).sum) := by
    unfold cmpGlobalVm
    refine opNormBound_list_sum H.twoLocal termVm _ (fun t _ => ?_)
    unfold termVm
    have hsum : opNormBound
        (∑ i : Fin 4, ∑ j : Fin 4, (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
          heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j))
        (∑ i : Fin 4, ∑ j : Fin 4, 3 * |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|) := by
      refine opNormBound_finset_sum Finset.univ _ _ (fun i _ => ?_)
      refine opNormBound_finset_sum Finset.univ _ _ (fun j _ => ?_)
      have h := opNormBound_csmul (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ)
        (heisenberg_opNormBound (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j))
      simpa [Complex.norm_real, Real.norm_eq_abs, mul_comm] using h
    have hsm := opNormBound_csmul (termAmp t : ℂ) hsum
    have heq : ‖(termAmp t : ℂ)‖ * (∑ i : Fin 4, ∑ j : Fin 4, 3 * |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|) =
        3 * |termAmp t| * ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      simp only [← Finset.mul_sum]; ring
    rwa [heq] at hsm
  refine opNormBound_mono h1 ?_
  unfold cmpPertNorm
  have hlist_le : ∀ l : List (TwoLocalXZTerm N),
      (l.map fun t => 3 * |termAmp t| *
        ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|).sum ≤
      (l.map fun t => |t.coeff| + 3 * |termAmp t| *
        ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|).sum := by
    intro l; induction l with
    | nil => simp
    | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons]
      linarith [abs_nonneg t.coeff]
  have hsum_nn : 0 ≤ ∑ b : Fin N, (|H.oneLocalX b| + |H.oneLocalZ b| +
      3 * |netOneLocalX H b / Real.sqrt 3| + 3 * |(netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2|) :=
    Finset.sum_nonneg fun _ _ => by positivity
  linarith [hlist_le H.twoLocal, abs_nonneg (netConstShift H), abs_nonneg H.constShift]

lemma cmpGlobalVe_opNormBound {N : ℕ} (H : RealXZHam N) :
    opNormBound (cmpGlobalVe H) (cmpPertNorm H) := by
  have h1 : opNormBound (cmpGlobalVe H)
      (|netConstShift H| + ∑ b : Fin N,
        (3 * |netOneLocalX H b / Real.sqrt 3| + 3 * |(netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2|)) := by
    unfold cmpGlobalVe
    refine opNormBound_add ?_ ?_
    · have h := opNormBound_csmul (netConstShift H : ℂ) (opNormBound_one (d := 2 ^ (4 * N)))
      simpa [Complex.norm_real, Real.norm_eq_abs] using h
    · refine opNormBound_finset_sum Finset.univ _ _ (fun b _ => ?_)
      refine opNormBound_add ?_ ?_
      · have h := opNormBound_csmul ((netOneLocalX H b / Real.sqrt 3 : ℝ) : ℂ)
          (heisenberg_opNormBound (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 3))
        rw [Complex.norm_real, Real.norm_eq_abs] at h
        rwa [mul_comm (|netOneLocalX H b / Real.sqrt 3|) 3] at h
      · have h := opNormBound_csmul (((netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2 : ℝ) : ℂ)
          (heisenberg_opNormBound (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 2))
        rw [Complex.norm_real, Real.norm_eq_abs] at h
        rwa [mul_comm (|(netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2|) 3] at h
  refine opNormBound_mono h1 ?_
  unfold cmpPertNorm
  have hsum_le : ∑ b : Fin N,
      (3 * |netOneLocalX H b / Real.sqrt 3| + 3 * |(netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2|) ≤
      ∑ b : Fin N, (|H.oneLocalX b| + |H.oneLocalZ b| +
        3 * |netOneLocalX H b / Real.sqrt 3| + 3 * |(netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2|) :=
    Finset.sum_le_sum fun b _ => by linarith [abs_nonneg (H.oneLocalX b), abs_nonneg (H.oneLocalZ b)]
  have h2 : 0 ≤ (H.twoLocal.map fun t => |t.coeff| + 3 * |termAmp t| *
      ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|).sum := by
    have hnn : ∀ l : List (TwoLocalXZTerm N), 0 ≤ (l.map fun t => |t.coeff| + 3 * |termAmp t| *
        ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|).sum := by
      intro l; induction l with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hs : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j| :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith [abs_nonneg t.coeff, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg (termAmp t))) hs]
    exact hnn H.twoLocal
  linarith [abs_nonneg H.constShift]

lemma realXZHam_opNormBound {N : ℕ} (H : RealXZHam N) :
    opNormBound H.toMatrix (cmpPertNorm H) := by
  have hX2 : opNormBound matX2 1 := ⟨by norm_num, fun v => by
    simp only [one_pow, one_mul, vNormSq, Fin.sum_univ_two, mulVec, dotProduct, matX2,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    simp; linarith⟩
  have hZ2 : opNormBound matZ2 1 := ⟨by norm_num, fun v => by
    simp only [one_pow, one_mul, vNormSq, Fin.sum_univ_two, mulVec, dotProduct, matZ2,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    simp⟩
  have hP2 : ∀ p : PauliXZ, opNormBound (pauliXZMat p) 1 := fun p => by
    cases p; exact hX2; exact hZ2
  have h1 : opNormBound H.toMatrix
      (|H.constShift| + (∑ b : Fin N, (|H.oneLocalX b| + |H.oneLocalZ b|)) +
        (H.twoLocal.map fun t => |t.coeff|).sum) := by
    unfold RealXZHam.toMatrix
    refine opNormBound_add (opNormBound_add ?_ ?_) ?_
    · have h := opNormBound_csmul (H.constShift : ℂ) (opNormBound_one (d := 2 ^ N))
      simpa [Complex.norm_real, Real.norm_eq_abs] using h
    · refine opNormBound_finset_sum Finset.univ _ _ (fun b _ => ?_)
      refine opNormBound_add ?_ ?_
      · have h := opNormBound_csmul (H.oneLocalX b : ℂ) (embedOp_opNormBound (singleEmb N b) hX2)
        simpa [Complex.norm_real, Real.norm_eq_abs] using h
      · have h := opNormBound_csmul (H.oneLocalZ b : ℂ) (embedOp_opNormBound (singleEmb N b) hZ2)
        simpa [Complex.norm_real, Real.norm_eq_abs] using h
    · refine opNormBound_list_sum H.twoLocal _ _ (fun t _ => ?_)
      have hmul := opNormBound_mul (embedOp_opNormBound (singleEmb N t.u) (hP2 t.p₁))
        (embedOp_opNormBound (singleEmb N t.v) (hP2 t.p₂))
      have hsm := opNormBound_csmul (t.coeff : ℂ) hmul
      simpa [Complex.norm_real, Real.norm_eq_abs] using hsm
  refine opNormBound_mono h1 ?_
  unfold cmpPertNorm
  have hsum_le : ∑ b : Fin N, (|H.oneLocalX b| + |H.oneLocalZ b|) ≤
      ∑ b : Fin N, (|H.oneLocalX b| + |H.oneLocalZ b| +
        3 * |netOneLocalX H b / Real.sqrt 3| + 3 * |(netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2|) :=
    Finset.sum_le_sum fun b _ => by
      have h1' : 0 ≤ 3 * |netOneLocalX H b / Real.sqrt 3| := by positivity
      have h2' : 0 ≤ 3 * |(netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2| := by positivity
      linarith
  have hlist_le : ∀ l : List (TwoLocalXZTerm N), (l.map fun t => |t.coeff|).sum ≤
      (l.map fun t => |t.coeff| + 3 * |termAmp t| *
        ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j|).sum := by
    intro l; induction l with
    | nil => simp
    | cons t rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hs : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (abs_nonneg (termAmp t))) hs]
  linarith [abs_nonneg (netConstShift H), hlist_le H.twoLocal]

/-- **Unconditional Global Cubitt–Montanaro–Piddock [2018] Heisenberg Simulation Theorem (`thm:heisenberg`)**:
    For ANY `N`-qubit 1-term-per-edge real `{XX, XZ, ZX, ZZ, X, Z}` Hamiltonian `H : RealXZHam N`
    and ANY target accuracy `ε > 0`, let `Λ := cmpPertNorm H` and
    `Δ := ((75 * Λ^2 + 624 * Λ^3) / ε + 16 * Λ + 2 * ε + 2)^2`.
    Then the explicit `4N`-qubit weighted Heisenberg simulator
    `H_sim := Δ • cmpGlobalH0 N + √Δ • cmpGlobalVm H + cmpGlobalVe H`
    satisfies **UNCONDITIONALLY**:
    `|groundEnergy H_sim - groundEnergy H.toMatrix| ≤ ε`! -/
theorem cmp_global_heisenberg_simulation {N : ℕ} (H : RealXZHam N) {ε : ℝ} (hε : 0 < ε) :
    let Λ : ℝ := cmpPertNorm H
    let Δ : ℝ := ((75 * Λ ^ 2 + 624 * Λ ^ 3) / ε + 16 * Λ + 2 * ε + 2) ^ 2
    let H_sim := (Δ : ℂ) • cmpGlobalH0 N + ((Real.sqrt Δ : ℝ) : ℂ) • cmpGlobalVm H + cmpGlobalVe H
    |QMC.Reduction.groundEnergy H_sim - QMC.Reduction.groundEnergy H.toMatrix| ≤ ε := by
  intro Λ Δ H_sim
  have hΛ : 0 < Λ := cmpPertNorm_pos H
  set s := (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε + 16 * Λ + 2 * ε + 2
  have hs_ge2 : 2 ≤ s := by
    have h1 : 0 ≤ (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε := by positivity
    linarith
  have hsqrtΔ : Real.sqrt Δ = s := Real.sqrt_sq (by linarith)
  have hΔ1 : 1 ≤ Δ := by
    have : (1 : ℝ) ≤ s ^ 2 := by nlinarith
    exact this
  have hgap : 16 * Λ < Real.sqrt Δ := by
    rw [hsqrtΔ]
    have h1 : 0 ≤ (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε := by positivity
    linarith
  have hδ_le : (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ ≤ ε := by
    rw [hsqrtΔ, div_le_iff₀ (by linarith)]
    have h1 : (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε ≤ s := by dsimp [s]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hε)
    rw [div_mul_cancel₀ _ (ne_of_gt hε)] at h2
    linarith
  have hge_le : QMC.Reduction.groundEnergy H.toMatrix ≤ Λ := by
    have hray := (rayleighBound_of_opNormBound (realXZHam_opNormBound H)).2
    set z0 : Fin (2 ^ N) := ⟨0, Nat.two_pow_pos N⟩
    set e0 : Fin (2 ^ N) → ℂ := fun i => if i = z0 then 1 else 0
    have he0 : QMC.Reduction.normSq e0 = 1 := by
      unfold QMC.Reduction.normSq
      rw [Finset.sum_eq_single z0]
      · simp [e0]
      · intro b _ hb; simp [e0, hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hle1 := QMC.Reduction.groundEnergy_le_rayleigh H.toMatrix he0
    have hle2 := (abs_le.mp (hray e0)).2
    have hvn : vNormSq e0 = 1 := by simpa [vNormSq, QMC.Reduction.normSq] using he0
    rw [hvn, mul_one] at hle2
    exact le_trans hle1 hle2
  have hexc_le : QMC.Reduction.groundEnergy H.toMatrix + (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ ≤ Δ / 2 := by
    have hΔ_ge : 2 * (Λ + ε) ≤ Δ := by
      dsimp [Δ]
      have : 2 * (Λ + ε) ≤ s := by
        have h1 : 0 ≤ (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε := by positivity
        dsimp [s]; linarith
      nlinarith
    linarith
  have hmain := bdl_second_order_groundEnergy
    (Nat.two_pow_pos (4 * N)) (Nat.two_pow_pos N)
    (cmpGlobalH0_isHermitian N) (cmpGlobalVm_isHermitian H) (cmpGlobalVe_isHermitian H)
    (cmpGlobalEnc N) (cmpGlobalEnc_isometry N)
    hΔ1 (le_of_lt hΛ) hgap
    (cmpGlobalP0_mul_H0 N) (cmpGlobalH0_gap_ge_one N)
    (cmpGlobalVm_first_order_zero H) (cmpGlobalVm_opNormBound H) (cmpGlobalVe_opNormBound H)
    (by rw [cmpGlobal_effective_eq H]; exact hexc_le)
  rw [cmpGlobal_effective_eq H] at hmain
  exact le_trans hmain hδ_le

end
end QMC.Preconditions.CMPGlobal
