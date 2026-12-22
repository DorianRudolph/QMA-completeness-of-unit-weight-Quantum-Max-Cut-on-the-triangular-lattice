import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import QMC.Spin.Operators
import QMC.Preconditions.BDLUnitary
import QMC.Preconditions.TensorEmbed
import QMC.Preconditions.CMPGlobal
import QMC.Preconditions.MediatorReduce
import QMC.Preconditions.PiddockReduction

/-!
# Parallel Singlet-Dimer 2nd-Order BDL Simulation Engine (`Piddock–Montanaro [2017]`)

Lifts ALL four universal `n`-qubit perturbative gadgets of `PiddockReduction.lean` (`posSub`,
`negSub`, `fork`, `crossing`) into a single parallel 2nd-order Bravyi–DiVincenzo–Loss (BDL)
simulation theorem (`parallel_dimer_bdl_simulation`) operating directly on explicit signed
Heisenberg Hamiltonians `SignedHeisHam N`:

1. **Signed Heisenberg Hamiltonians (`SignedHeisHam N`)**:
   - Exact list of weighted edges `(u, v, hne, w)` plus scalar offset `const : ℝ`.
   - Proves `heisenberg_opNormBound` (`‖h_{uv}‖ ≤ 3`), `SignedHeisHam.toMatrix_opNormBound`,
     `groundEnergy_add_const`, and `signedHeisHam_rational_round` (positive real weights rounded
     to positive rationals via Weyl's inequality).
2. **Exact Parallel Singlet-Dimer Encoding (`dimerEnc N M`)**:
   - Isometric embedding `|x⟩ ↦ |x⟩ ⊗ |Ψ⁻⟩^{\otimes M}` on `N + 2M` qubits.
   - Exact ground projector `dimerEnc * dimerEncᴴ = ∏_k singletProj a_k b_k` and heavy Hamiltonian
     `dimerH0 = 2 ∑_k tripletProj a_k b_k = (3M/2) I + (1/2) ∑_k h_{a_k, b_k}` (purely POSITIVE
     Heisenberg weights `+1/2`!), with exact gap `2`, `dimerH0 * W = 0`, and exact inverse
     `(1/2) I` on every single-dimer excitation!
3. **Parallel 2nd-Order BDL Theorem (`parallel_dimer_bdl_simulation`)**:
   - Zero first-order shift (`Wᴴ V_m W = 0`), zero cross-dimer interference (`k ≠ k'`), and exact
     effective Hamiltonian matching `H_keep + ∑_k (gs k).target`!
   - Returns an explicit `SignedHeisHam (N + 2 * M)` with explicit polynomial `Δ` and guaranteed
     ground-state energy approximation `|E_0(H_sim) - E_0(H_target)| ≤ ε`!
-/

namespace QMC.Preconditions.SingletDimer

open Matrix BigOperators Finset QMC.Spin QMC.Preconditions QMC.Preconditions.BDL
  QMC.Preconditions.Tensor QMC.Preconditions.CMPGlobal QMC.Preconditions.Mediator QMC.Reduction

noncomputable section

/-! ### 1. Signed Heisenberg Hamiltonians & Operator Norm Bounds -/

/-- A single weighted Heisenberg edge `w • h_{u, v}` on `N` qubits (`u ≠ v`). -/
structure SignedHeisEdge (N : ℕ) where
  u : Fin N
  v : Fin N
  hne : u ≠ v
  w : ℝ

/-- An explicit signed Heisenberg Hamiltonian `const • I + ∑_e w_e • h_{u_e, v_e}` on `N` qubits. -/
structure SignedHeisHam (N : ℕ) where
  const : ℝ
  edges : List (SignedHeisEdge N)

/-- Matrix of a `SignedHeisHam N` on `(ℂ²)^{⊗ N}`. -/
def SignedHeisHam.toMatrix {N : ℕ} (H : SignedHeisHam N) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  (H.const : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) +
  (H.edges.map fun e => (e.w : ℂ) • heisenberg N e.u e.v).sum

/-- Edge-sum operator norm bound `∑_e 3 |w_e|`. -/
def SignedHeisHam.edgeNorm {N : ℕ} (H : SignedHeisHam N) : ℝ :=
  (H.edges.map fun e => 3 * |e.w|).sum

/-- Total operator norm bound `|const| + ∑_e 3 |w_e|`. -/
def SignedHeisHam.totNorm {N : ℕ} (H : SignedHeisHam N) : ℝ :=
  |H.const| + H.edgeNorm

lemma list_sum_nonneg_real (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.sum_cons]
      linarith [hl a (List.mem_cons_self ..), ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]

lemma SignedHeisHam.edgeNorm_nonneg {N : ℕ} (H : SignedHeisHam N) : 0 ≤ H.edgeNorm := by
  unfold edgeNorm
  refine list_sum_nonneg_real _ fun r hr => ?_
  rcases List.mem_map.mp hr with ⟨e, _, rfl⟩
  positivity

lemma SignedHeisHam.totNorm_nonneg {N : ℕ} (H : SignedHeisHam N) : 0 ≤ H.totNorm := by
  unfold totNorm; linarith [abs_nonneg H.const, H.edgeNorm_nonneg]

lemma swapOp_opNormBound (N : ℕ) (u v : Fin N) : opNormBound (swapOp N u v) 1 := by
  refine ⟨by norm_num, fun x => ?_⟩
  have h1 : vNormSq (swapOp N u v *ᵥ x) = vNormSq x := by
    have hsw : ∀ r : Fin (2 ^ N), (swapOp N u v *ᵥ x) r = x (bitSwap N u v r) := fun r => by
      rw [mulVec, dotProduct, Finset.sum_eq_single (bitSwap N u v r)]
      · simp [swapOp, bitSwap_bitSwap]
      · intro k _ hk
        have hne : r ≠ bitSwap N u v k := fun h => by
          apply hk; have := congrArg (bitSwap N u v) h; simpa [bitSwap_bitSwap] using this.symm
        simp [swapOp, hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    unfold vNormSq
    simp_rw [hsw]
    let e : Fin (2 ^ N) ≃ Fin (2 ^ N) :=
      { toFun := bitSwap N u v
        invFun := bitSwap N u v
        left_inv := bitSwap_bitSwap N u v
        right_inv := bitSwap_bitSwap N u v }
    exact Fintype.sum_equiv e (fun r => Complex.normSq (x (bitSwap N u v r)))
      (fun r => Complex.normSq (x r)) (fun _ => rfl)
  rw [h1]; norm_num

/-- Every 2-qubit Heisenberg operator satisfies `‖h_{u, v}‖ ≤ 3` (`u ≠ v`). -/
theorem heisenberg_opNormBound {N : ℕ} {u v : Fin N} (huv : u ≠ v) :
    opNormBound (heisenberg N u v) 3 := by
  rw [heisenberg_eq_two_swap_sub_one N huv]
  have h1 : opNormBound (((2 : ℝ) : ℂ) • swapOp N u v) 2 := by
    have h := opNormBound_smul_real 2 (swapOp_opNormBound N u v)
    simpa using h
  have h2 : opNormBound (((-1 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)) 1 := by
    have h := opNormBound_smul_real (-1) (opNormBound_one (d := 2 ^ N))
    simpa using h
  have h3 := opNormBound_add h1 h2
  have hsub : (2 : ℂ) • swapOp N u v - 1 =
      ((2 : ℝ) : ℂ) • swapOp N u v + ((-1 : ℝ) : ℂ) • 1 := by
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  rw [hsub]
  simpa [show (2 : ℝ) + 1 = 3 by norm_num] using h3

lemma SignedHeisHam.toMatrix_isHermitian {N : ℕ} (H : SignedHeisHam N) :
    H.toMatrix.IsHermitian := by
  unfold toMatrix
  refine IsHermitian.add (isHermitian_real_smul isHermitian_one H.const) ?_
  have hgen : ∀ l : List (SignedHeisEdge N),
      (l.map fun e => (e.w : ℂ) • heisenberg N e.u e.v).sum.IsHermitian := by
    intro l; induction l with
    | nil => simp [IsHermitian]
    | cons e tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact IsHermitian.add (isHermitian_real_smul (heisenberg_isHermitian N e.u e.v) e.w) ih
  exact hgen H.edges

lemma SignedHeisHam.edges_opNormBound {N : ℕ} (H : SignedHeisHam N) :
    opNormBound ((H.edges.map fun e => (e.w : ℂ) • heisenberg N e.u e.v).sum) H.edgeNorm := by
  unfold edgeNorm
  have hgen : ∀ l : List (SignedHeisEdge N),
      opNormBound ((l.map fun e => (e.w : ℂ) • heisenberg N e.u e.v).sum)
        ((l.map fun e => 3 * |e.w|).sum) := by
    intro l; induction l with
    | nil =>
        simp only [List.map_nil, List.sum_nil]
        exact ⟨le_refl 0, fun v => by simp [vNormSq]⟩
    | cons e tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have he : opNormBound ((e.w : ℂ) • heisenberg N e.u e.v) (3 * |e.w|) := by
          have h := opNormBound_smul_real e.w (heisenberg_opNormBound e.hne)
          rw [mul_comm] at h; exact h
        exact opNormBound_add he ih
  exact hgen H.edges

lemma SignedHeisHam.toMatrix_opNormBound {N : ℕ} (H : SignedHeisHam N) :
    opNormBound H.toMatrix H.totNorm := by
  unfold toMatrix totNorm
  have hc : opNormBound ((H.const : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)) |H.const| := by
    have h := opNormBound_smul_real H.const (opNormBound_one (d := 2 ^ N))
    simpa using h
  exact opNormBound_add hc H.edges_opNormBound

/-- Shifting a Hermitian matrix by `(c : ℂ) • 1` shifts `groundEnergy` by exactly `c`. -/
theorem groundEnergy_add_const {d : ℕ} (hd : 0 < d)
    (H : Matrix (Fin d) (Fin d) ℂ) (c : ℝ) :
    groundEnergy ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + H) = c + groundEnergy H := by
  have hray : ∀ v : Fin d → ℂ, normSq v = 1 →
      rayleigh ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + H) v = c + rayleigh H v := fun v hv => by
    unfold rayleigh
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hre : (star v ⬝ᵥ v).re = 1 := by
      have h1 : (star v ⬝ᵥ v).re = normSq v := by
        unfold normSq; simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def,
          Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, hv]
    rw [hre, mul_one]
  unfold groundEnergy
  have hne : { r : ℝ | ∃ v : Fin d → ℂ, normSq v = 1 ∧ rayleigh H v = r }.Nonempty := by
    obtain ⟨v0, hv0⟩ := exists_unit_vec hd
    exact ⟨rayleigh H v0, v0, hv0, rfl⟩
  have hset : { r : ℝ | ∃ v : Fin d → ℂ, normSq v = 1 ∧
      rayleigh ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + H) v = r } =
      (fun x => c + x) '' { r : ℝ | ∃ v : Fin d → ℂ, normSq v = 1 ∧ rayleigh H v = r } := by
    ext r; constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨rayleigh H v, ⟨v, hv, rfl⟩, (hray v hv).symm⟩
    · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, hray v hv⟩
  rw [hset]
  -- `sInf ((c + ·) '' S) = c + sInf S` for nonempty `S` bounded below!
  have hbdd : BddBelow { r : ℝ | ∃ v : Fin d → ℂ, normSq v = 1 ∧ rayleigh H v = r } := by
    let B : ℝ := ∑ i : Fin d, ∑ j : Fin d, ‖H i j‖ + 1
    refine ⟨-B, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    have hvle : ∀ i : Fin d, ‖v i‖ ≤ 1 := fun i => by
      have hsq : ‖v i‖ ^ 2 ≤ 1 := by
        have hns : Complex.normSq (v i) ≤ normSq v :=
          Finset.single_le_sum (f := fun j => Complex.normSq (v j))
            (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
        rw [hv, Complex.normSq_eq_norm_sq] at hns; exact hns
      nlinarith [norm_nonneg (v i)]
    have hnorm : |rayleigh H v| ≤ B := by
      unfold rayleigh
      calc |(star v ⬝ᵥ (H *ᵥ v)).re| ≤ ‖star v ⬝ᵥ (H *ᵥ v)‖ := Complex.abs_re_le_norm _
        _ = ‖∑ i : Fin d, star (v i) * ∑ j : Fin d, H i j * v j‖ := by
              simp [dotProduct, mulVec]
        _ ≤ ∑ i : Fin d, ‖star (v i) * ∑ j : Fin d, H i j * v j‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖H i j‖ := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [norm_mul, norm_star]
              calc ‖v i‖ * ‖∑ j : Fin d, H i j * v j‖
                  ≤ 1 * ‖∑ j : Fin d, H i j * v j‖ := mul_le_mul_of_nonneg_right (hvle i) (norm_nonneg _)
                _ = ‖∑ j : Fin d, H i j * v j‖ := one_mul _
                _ ≤ ∑ j : Fin d, ‖H i j * v j‖ := norm_sum_le _ _
                _ ≤ ∑ j : Fin d, ‖H i j‖ := by
                      refine Finset.sum_le_sum fun j _ => ?_
                      rw [norm_mul]
                      calc ‖H i j‖ * ‖v j‖ ≤ ‖H i j‖ * 1 := mul_le_mul_of_nonneg_left (hvle j) (norm_nonneg _)
                        _ = ‖H i j‖ := mul_one _
        _ ≤ B := by dsimp [B]; linarith
    linarith [(abs_le.mp hnorm).1]
  have hbdd' : BddBelow ((fun x => c + x) '' { r : ℝ | ∃ v : Fin d → ℂ, normSq v = 1 ∧ rayleigh H v = r }) := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨c + m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩; linarith [hm hx]
  apply le_antisymm
  · rw [← sub_le_iff_le_add']
    refine le_csInf hne fun x hx => ?_
    rw [sub_le_iff_le_add']
    exact csInf_le hbdd' ⟨x, hx, rfl⟩
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [csInf_le hbdd hx]

/-- Weyl's ground-state energy perturbation inequality: `|E_0(A) - E_0(B)| ≤ M` whenever `‖A - B‖ ≤ M`. -/
lemma weyl_groundEnergy_le {d : ℕ} (hd : 0 < d)
    {A B : Matrix (Fin d) (Fin d) ℂ} {M : ℝ}
    (hAB : opNormBound (A - B) M) :
    |groundEnergy A - groundEnergy B| ≤ M := by
  have hray := (rayleighBound_of_opNormBound hAB).2
  have hbdd : ∀ C : Matrix (Fin d) (Fin d) ℂ,
      BddBelow { r : ℝ | ∃ v : Fin d → ℂ, normSq v = 1 ∧ rayleigh C v = r } := fun C => by
    let K : ℝ := ∑ i : Fin d, ∑ j : Fin d, ‖C i j‖ + 1
    refine ⟨-K, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    have hvle : ∀ i : Fin d, ‖v i‖ ≤ 1 := fun i => by
      have hsq : ‖v i‖ ^ 2 ≤ 1 := by
        have hns : Complex.normSq (v i) ≤ normSq v :=
          Finset.single_le_sum (f := fun j => Complex.normSq (v j))
            (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
        rw [hv, Complex.normSq_eq_norm_sq] at hns; exact hns
      nlinarith [norm_nonneg (v i)]
    have hnorm : |rayleigh C v| ≤ K := by
      unfold rayleigh
      calc |(star v ⬝ᵥ (C *ᵥ v)).re| ≤ ‖star v ⬝ᵥ (C *ᵥ v)‖ := Complex.abs_re_le_norm _
        _ = ‖∑ i : Fin d, star (v i) * ∑ j : Fin d, C i j * v j‖ := by simp [dotProduct, mulVec]
        _ ≤ ∑ i : Fin d, ‖star (v i) * ∑ j : Fin d, C i j * v j‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖C i j‖ := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [norm_mul, norm_star]
              calc ‖v i‖ * ‖∑ j : Fin d, C i j * v j‖
                  ≤ 1 * ‖∑ j : Fin d, C i j * v j‖ := mul_le_mul_of_nonneg_right (hvle i) (norm_nonneg _)
                _ = ‖∑ j : Fin d, C i j * v j‖ := one_mul _
                _ ≤ ∑ j : Fin d, ‖C i j * v j‖ := norm_sum_le _ _
                _ ≤ ∑ j : Fin d, ‖C i j‖ := by
                      refine Finset.sum_le_sum fun j _ => ?_
                      rw [norm_mul]
                      calc ‖C i j‖ * ‖v j‖ ≤ ‖C i j‖ * 1 := mul_le_mul_of_nonneg_left (hvle j) (norm_nonneg _)
                        _ = ‖C i j‖ := mul_one _
        _ ≤ K := by dsimp [K]; linarith
    linarith [(abs_le.mp hnorm).1]
  have hne : ∀ C : Matrix (Fin d) (Fin d) ℂ,
      { r : ℝ | ∃ v : Fin d → ℂ, normSq v = 1 ∧ rayleigh C v = r }.Nonempty := fun C => by
    obtain ⟨v0, hv0⟩ := exists_unit_vec hd
    exact ⟨rayleigh C v0, v0, hv0, rfl⟩
  have hdiff : ∀ v : Fin d → ℂ, normSq v = 1 → |rayleigh A v - rayleigh B v| ≤ M := fun v hv => by
    have h1 := hray v
    rw [show vNormSq v = 1 from hv, mul_one] at h1
    have hsub : (star v ⬝ᵥ ((A - B) *ᵥ v)).re = rayleigh A v - rayleigh B v := by
      unfold rayleigh; rw [sub_mulVec, dotProduct_sub, Complex.sub_re]
    rwa [hsub] at h1
  rw [abs_le]; constructor
  · have hle : groundEnergy B - M ≤ groundEnergy A := by
      unfold groundEnergy
      refine le_csInf (hne A) ?_
      rintro r ⟨v, hv, rfl⟩
      have hB : groundEnergy B ≤ rayleigh B v := csInf_le (hbdd B) ⟨v, hv, rfl⟩
      unfold groundEnergy at hB
      linarith [(abs_le.mp (hdiff v hv)).1]
    linarith
  · have hle : groundEnergy A - M ≤ groundEnergy B := by
      unfold groundEnergy
      refine le_csInf (hne B) ?_
      rintro r ⟨v, hv, rfl⟩
      have hA : groundEnergy A ≤ rayleigh A v := csInf_le (hbdd A) ⟨v, hv, rfl⟩
      unfold groundEnergy at hA
      linarith [(abs_le.mp (hdiff v hv)).2]
    linarith

/-- **Positive Rational Weight Rounding (Weyl's Inequality)**:
    Given ANY positive-weight `SignedHeisHam N` (`∀ e ∈ H.edges, 0 < e.w`) and ANY `ε > 0`,
    there exists a matching list of strictly positive rational weights `q_e : ℚ` with the
    EXACT same edges `(u_e, v_e)` whose Heisenberg matrix approximates `H.toMatrix - H.const • 1`
    in ground-state energy to within `ε`! -/
theorem signedHeisHam_rational_round {N : ℕ} (H : SignedHeisHam N)
    (hpos : ∀ e ∈ H.edges, 0 < e.w) {ε : ℝ} (hε : 0 < ε) :
    ∃ (qs : List (Fin N × Fin N × ℚ)),
      ∃ (hlen : qs.length = H.edges.length),
      (∀ (i : ℕ) (hi : i < qs.length),
        qs[i].1 = (H.edges[i]'(by omega)).u ∧
        qs[i].2.1 = (H.edges[i]'(by omega)).v ∧
        0 < qs[i].2.2) ∧
      |groundEnergy ((qs.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg N e.1 e.2.1).sum) -
       groundEnergy ((H.edges.map fun e => (e.w : ℂ) • heisenberg N e.u e.v).sum)| ≤ ε := by
  let δ : ℝ := ε / (3 * ((H.edges.length : ℝ) + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hround_one : ∀ w : ℝ, 0 < w → ∃ q : ℚ, 0 < q ∧ |(q : ℝ) - w| ≤ δ := fun w hw => by
    let lo : ℝ := max (w / 2) (w - δ)
    have hlo_lt : lo < w := by
      dsimp only [lo]; rw [max_lt_iff]; exact ⟨by linarith, by linarith⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo_lt
    have hq_pos : 0 < q := by
      have : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hq1.le)
      exact_mod_cast this
    have hq_lo : w - δ ≤ (q : ℝ) := le_trans (le_max_right _ _) hq1.le
    refine ⟨q, hq_pos, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hgen : ∀ l : List (SignedHeisEdge N), (∀ e ∈ l, 0 < e.w) →
      ∃ qs : List (Fin N × Fin N × ℚ),
        ∃ (hlen : qs.length = l.length),
        (∀ (i : ℕ) (hi : i < qs.length),
          qs[i].1 = (l[i]'(by omega)).u ∧
          qs[i].2.1 = (l[i]'(by omega)).v ∧
          0 < qs[i].2.2) ∧
        opNormBound
          ((qs.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg N e.1 e.2.1).sum -
           (l.map fun e => (e.w : ℂ) • heisenberg N e.u e.v).sum)
          (3 * (l.length : ℝ) * δ) := by
    intro l hl
    induction l with
    | nil =>
        refine ⟨[], rfl, fun i hi => by simp at hi, ?_⟩
        simp only [List.map_nil, List.sum_nil, sub_self, List.length_nil, Nat.cast_zero, mul_zero, zero_mul]
        exact ⟨le_refl 0, fun v => by simp [vNormSq]⟩
    | cons e tl ih =>
        obtain ⟨q, hq_pos, hq_err⟩ := hround_one e.w (hl e (List.mem_cons_self ..))
        obtain ⟨qtl, hlen, hmatch, hnorm⟩ := ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
        refine ⟨(e.u, e.v, q) :: qtl, by simp [hlen], ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => exact ⟨rfl, rfl, hq_pos⟩
          | succ k =>
              have hk : k < qtl.length := by simp at hi; omega
              exact hmatch k hk
        · simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hsplit : (((q : ℝ) : ℂ) • heisenberg N e.u e.v +
              (qtl.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg N e.1 e.2.1).sum) -
              ((e.w : ℂ) • heisenberg N e.u e.v +
              (tl.map fun e => (e.w : ℂ) • heisenberg N e.u e.v).sum) =
              ((((q : ℝ) - e.w) : ℝ) : ℂ) • heisenberg N e.u e.v +
              ((qtl.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg N e.1 e.2.1).sum -
               (tl.map fun e => (e.w : ℂ) • heisenberg N e.u e.v).sum) := by
            push_cast; rw [sub_smul]; abel
          rw [hsplit]
          have h1 : opNormBound (((((q : ℝ) - e.w) : ℝ) : ℂ) • heisenberg N e.u e.v) (3 * δ) := by
            have h := opNormBound_smul_real ((q : ℝ) - e.w) (heisenberg_opNormBound e.hne)
            refine ⟨by positivity, fun v => le_trans (h.2 v) (mul_le_mul_of_nonneg_right ?_ (vNormSq_nonneg v))⟩
            have : |(q : ℝ) - e.w| * 3 ≤ 3 * δ := by linarith
            exact pow_le_pow_left₀ (by positivity) this 2
          have hsum := opNormBound_add h1 hnorm
          have hnum : 3 * δ + 3 * (tl.length : ℝ) * δ = 3 * ((tl.length : ℝ) + 1) * δ := by ring
          rwa [hnum] at hsum
  obtain ⟨qs, hlen, hmatch, hnorm⟩ := hgen H.edges hpos
  refine ⟨qs, hlen, hmatch, ?_⟩
  have hweyl := weyl_groundEnergy_le (Nat.two_pow_pos N) hnorm
  have hle : 3 * (H.edges.length : ℝ) * δ ≤ ε := by
    dsimp only [δ]
    have hden : (0 : ℝ) < 3 * ((H.edges.length : ℝ) + 1) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden]
    nlinarith
  exact le_trans hweyl hle

/-! ### 2. Exact Parallel Singlet-Dimer Encoding `dimerEnc N M` & Heavy `dimerH0 N M` -/

/-- First qubit `a_k = N + 2 k` of mediator singlet dimer `k : Fin M`. -/
def dimerA (N M : ℕ) (k : Fin M) : Fin (N + 2 * M) := ⟨N + 2 * k.val, by omega⟩

/-- Second qubit `b_k = N + 2 k + 1` of mediator singlet dimer `k : Fin M`. -/
def dimerB (N M : ℕ) (k : Fin M) : Fin (N + 2 * M) := ⟨N + 2 * k.val + 1, by omega⟩

lemma dimerA_ne_dimerB (N M : ℕ) (k : Fin M) : dimerA N M k ≠ dimerB N M k := by
  intro h; have := congrArg Fin.val h; simp [dimerA, dimerB] at this

lemma origEmb_ne_dimerA (N M : ℕ) (u : Fin N) (k : Fin M) :
    origEmb N (2 * M) u ≠ dimerA N M k := by
  intro h; have := congrArg Fin.val h; simp [origEmb_val, dimerA] at this; omega

lemma origEmb_ne_dimerB (N M : ℕ) (u : Fin N) (k : Fin M) :
    origEmb N (2 * M) u ≠ dimerB N M k := by
  intro h; have := congrArg Fin.val h; simp [origEmb_val, dimerB] at this; omega

lemma dimerA_ne_dimerA {N M : ℕ} {k k' : Fin M} (h : k ≠ k') : dimerA N M k ≠ dimerA N M k' := by
  intro heq; apply h; apply Fin.ext
  have := congrArg Fin.val heq; simp [dimerA] at this; omega

lemma dimerB_ne_dimerB {N M : ℕ} {k k' : Fin M} (h : k ≠ k') : dimerB N M k ≠ dimerB N M k' := by
  intro heq; apply h; apply Fin.ext
  have := congrArg Fin.val heq; simp [dimerB] at this; omega

lemma dimerA_ne_dimerB' {N M : ℕ} (k k' : Fin M) : dimerA N M k ≠ dimerB N M k' := by
  intro heq; have := congrArg Fin.val heq; simp [dimerA, dimerB] at this; omega

/-- Predicate: computational basis state `r : Fin (2^(N + 2M))` has every mediator pair
    `(a_k, b_k)` in `{01, 10}` (opposite bits). -/
def isDimerValid (N M : ℕ) (r : Fin (2 ^ (N + 2 * M))) : Prop :=
  ∀ k : Fin M, r.val.testBit (N + 2 * k.val) ≠ r.val.testBit (N + 2 * k.val + 1)

instance (N M : ℕ) (r : Fin (2 ^ (N + 2 * M))) : Decidable (isDimerValid N M r) := by
  unfold isDimerValid; infer_instance

/-- Number of mediator pairs `k : Fin M` with `bA = true` (`|10⟩` state, contributing `-1` sign). -/
def dimerNegCount (N M : ℕ) (r : Fin (2 ^ (N + 2 * M))) : ℕ :=
  (Finset.univ.filter fun k : Fin M => r.val.testBit (N + 2 * k.val) = true).card

/-- Exact parallel singlet-dimer encoding isometry `W : ℂ^{2^N} → ℂ^{2^{N + 2M}}`,
    mapping `|x⟩ ↦ |x⟩ ⊗ |Ψ⁻⟩^{\otimes M}` with `|Ψ⁻⟩ = (|01⟩ - |10⟩) / √2`! -/
def dimerEnc (N M : ℕ) : Matrix (Fin (2 ^ (N + 2 * M))) (Fin (2 ^ N)) ℂ :=
  Matrix.of fun r c =>
    if r.val % 2 ^ N = c.val ∧ isDimerValid N M r then
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ M) * ((-1 : ℂ) ^ dimerNegCount N M r)
    else 0

/-- Construct the unique basis state `r = dimerRow N M c f` with data bits `c : Fin (2^N)` and
    dimer `k` in state `|f k, !f k⟩`. -/
def dimerRowVal (N M : ℕ) (c : Fin (2 ^ N)) (f : Fin M → Bool) : ℕ :=
  c.val + 2 ^ N * ∑ k : Fin M, (if f k then 1 else 2) * 4 ^ k.val

lemma dimerRowVal_lt (N M : ℕ) (c : Fin (2 ^ N)) (f : Fin M → Bool) :
    dimerRowVal N M c f < 2 ^ (N + 2 * M) := by
  unfold dimerRowVal
  have hsum : ∑ k : Fin M, (if f k then 1 else 2) * 4 ^ k.val < 4 ^ M := by
    clear c N
    induction M with
    | zero => simp
    | succ M ih =>
        rw [Fin.sum_univ_castSucc]
        have h1 : ∑ k : Fin M, (if f k.castSucc then 1 else 2) * 4 ^ k.val < 4 ^ M := ih (fun k => f k.castSucc)
        have h2 : (if f (Fin.last M) then 1 else 2) ≤ 2 := by split_ifs <;> norm_num
        rw [pow_succ]
        have hlast : (if f (Fin.last M) then 1 else 2) * 4 ^ (Fin.last M).val ≤ 2 * 4 ^ M := by
          simpa using Nat.mul_le_mul_right (4 ^ M) h2
        have hpos : 0 < 4 ^ M := Nat.pow_pos (by norm_num)
        simp only [Fin.val_castSucc]
        nlinarith
  have h4 : 4 ^ M = 2 ^ (2 * M) := by rw [pow_mul]; norm_num
  rw [h4] at hsum
  rw [pow_add]
  have hc := c.isLt
  have hle : ∑ k : Fin M, (if f k then 1 else 2) * 4 ^ k.val + 1 ≤ 2 ^ (2 * M) := by omega
  calc c.val + 2 ^ N * ∑ k : Fin M, (if f k then 1 else 2) * 4 ^ k.val
      < 2 ^ N + 2 ^ N * ∑ k : Fin M, (if f k then 1 else 2) * 4 ^ k.val := by omega
    _ = 2 ^ N * (∑ k : Fin M, (if f k then 1 else 2) * 4 ^ k.val + 1) := by ring
    _ ≤ 2 ^ N * 2 ^ (2 * M) := Nat.mul_le_mul_left _ hle

def dimerRow (N M : ℕ) (c : Fin (2 ^ N)) (f : Fin M → Bool) : Fin (2 ^ (N + 2 * M)) :=
  ⟨dimerRowVal N M c f, dimerRowVal_lt N M c f⟩

lemma testBit_sum_four_pow {M : ℕ} (g : Fin M → ℕ) (hg : ∀ k, g k < 4) (j : ℕ) :
    (∑ k : Fin M, g k * 4 ^ k.val).testBit j =
      if h : j / 2 < M then (g ⟨j / 2, h⟩).testBit (j % 2) else false := by
  induction M generalizing j with
  | zero => simp
  | succ M ih =>
      rw [Fin.sum_univ_succ]
      have h0 : g 0 * 4 ^ (0 : Fin (M + 1)).val = g 0 := by simp
      have hrest : ∑ x : Fin M, g x.succ * 4 ^ x.succ.val =
          4 * ∑ x : Fin M, g x.succ * 4 ^ x.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Fin.val_succ, pow_succ]; ring
      rw [h0, hrest]
      have hg0 : g 0 < 2 ^ 2 := by have := hg 0; omega
      by_cases hj : j < 2
      · have hmod : (g 0 + 4 * ∑ x : Fin M, g x.succ * 4 ^ x.val) % 2 ^ 2 = g 0 := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg0]
        have htb := congrArg (fun m => m.testBit j) hmod
        rw [Nat.testBit_mod_two_pow] at htb
        simp only [hj, decide_true, Bool.true_and] at htb
        rw [htb]
        have hdiv0 : j / 2 = 0 := by omega
        have hmodj : j % 2 = j := by omega
        simp [hdiv0, hmodj]
      · have hge2 : 2 ≤ j := by omega
        obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hge2
        have hdiv : (g 0 + 4 * ∑ x : Fin M, g x.succ * 4 ^ x.val) / 2 ^ 2 =
            ∑ x : Fin M, g x.succ * 4 ^ x.val := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.add_mul_div_left _ _ (by norm_num),
              Nat.div_eq_of_lt hg0, zero_add]
        have htb : (g 0 + 4 * ∑ x : Fin M, g x.succ * 4 ^ x.val).testBit (2 + j') =
            ((g 0 + 4 * ∑ x : Fin M, g x.succ * 4 ^ x.val) / 2 ^ 2).testBit j' := by
          rw [Nat.testBit_div_two_pow, show 2 + j' = j' + 2 from Nat.add_comm _ _]
        rw [htb, hdiv, ih (fun x => g x.succ) (fun x => hg x.succ) j']
        have hd : (2 + j') / 2 = j' / 2 + 1 := by omega
        have hm : (2 + j') % 2 = j' % 2 := by omega
        by_cases hlt : j' / 2 < M
        · have hlt' : (2 + j') / 2 < M + 1 := by omega
          simp only [hlt, hlt', ↓reduceDIte, hm]
          congr 2; apply Fin.ext; simp [hd]
        · have hlt' : ¬((2 + j') / 2 < M + 1) := by omega
          simp only [hlt, hlt', ↓reduceDIte]

lemma dimerRow_props (N M : ℕ) (c : Fin (2 ^ N)) (f : Fin M → Bool) :
    (dimerRow N M c f).val % 2 ^ N = c.val ∧
    (∀ k : Fin M, (dimerRow N M c f).val.testBit (N + 2 * k.val) = f k ∧
                  (dimerRow N M c f).val.testBit (N + 2 * k.val + 1) = !f k) ∧
    isDimerValid N M (dimerRow N M c f) := by
  have hmod : (dimerRow N M c f).val % 2 ^ N = c.val := by
    dsimp only [dimerRow, dimerRowVal]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
  have hdiv : (dimerRow N M c f).val / 2 ^ N = ∑ k : Fin M, (if f k then 1 else 2) * 4 ^ k.val := by
    dsimp only [dimerRow, dimerRowVal]
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos N), Nat.div_eq_of_lt c.isLt, zero_add]
  have hbits : ∀ k : Fin M, (dimerRow N M c f).val.testBit (N + 2 * k.val) = f k ∧
      (dimerRow N M c f).val.testBit (N + 2 * k.val + 1) = !f k := fun k => by
    have h1 : (dimerRow N M c f).val.testBit (N + 2 * k.val) =
        ((dimerRow N M c f).val / 2 ^ N).testBit (2 * k.val) := by
      rw [Nat.testBit_div_two_pow, show N + 2 * k.val = 2 * k.val + N from Nat.add_comm _ _]
    have h2 : (dimerRow N M c f).val.testBit (N + 2 * k.val + 1) =
        ((dimerRow N M c f).val / 2 ^ N).testBit (2 * k.val + 1) := by
      rw [show N + 2 * k.val + 1 = (2 * k.val + 1) + N by omega, Nat.testBit_div_two_pow]
    rw [h1, h2, hdiv,
        testBit_sum_four_pow (fun j => if f j then 1 else 2) (fun j => by split_ifs <;> norm_num),
        testBit_sum_four_pow (fun j => if f j then 1 else 2) (fun j => by split_ifs <;> norm_num)]
    have hd1 : 2 * k.val / 2 = k.val := by omega
    have hm1 : 2 * k.val % 2 = 0 := by omega
    have hd2 : (2 * k.val + 1) / 2 = k.val := by omega
    have hm2 : (2 * k.val + 1) % 2 = 1 := by omega
    have hlt1 : 2 * k.val / 2 < M := by omega
    have hlt2 : (2 * k.val + 1) / 2 < M := by omega
    simp only [hlt1, hlt2, ↓reduceDIte, hm1, hm2]
    have hk1 : (⟨2 * k.val / 2, hlt1⟩ : Fin M) = k := Fin.ext hd1
    have hk2 : (⟨(2 * k.val + 1) / 2, hlt2⟩ : Fin M) = k := Fin.ext hd2
    rw [hk1, hk2]
    cases f k <;> decide
  refine ⟨hmod, hbits, fun k => ?_⟩
  rw [(hbits k).1, (hbits k).2]
  cases f k <;> decide

lemma dimerRow_inj (N M : ℕ) (c : Fin (2 ^ N)) {f₁ f₂ : Fin M → Bool}
    (h : dimerRow N M c f₁ = dimerRow N M c f₂) : f₁ = f₂ := by
  ext k
  have h1 := (dimerRow_props N M c f₁).2.1 k
  have h2 := (dimerRow_props N M c f₂).2.1 k
  rw [h] at h1
  exact h1.1.symm.trans h2.1

lemma exists_dimerRow_of_valid {N M : ℕ} {r : Fin (2 ^ (N + 2 * M))} {c : Fin (2 ^ N)}
    (hmod : r.val % 2 ^ N = c.val) (hval : isDimerValid N M r) :
    ∃ f : Fin M → Bool, dimerRow N M c f = r := by
  refine ⟨fun k => r.val.testBit (N + 2 * k.val), ?_⟩
  apply Fin.ext
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < N
  · have h1 := congrArg (fun m => m.testBit j) (dimerRow_props N M c (fun k => r.val.testBit (N + 2 * k.val))).1
    have h2 := congrArg (fun m => m.testBit j) hmod
    rw [Nat.testBit_mod_two_pow] at h1 h2
    simp only [hj, decide_true, Bool.true_and] at h1 h2
    exact h1.trans h2.symm
  · by_cases hlt : j < N + 2 * M
    · let k : Fin M := ⟨(j - N) / 2, by omega⟩
      have hbits := (dimerRow_props N M c (fun k => r.val.testBit (N + 2 * k.val))).2.1 k
      by_cases hev : (j - N) % 2 = 0
      · have hj_eq : j = N + 2 * k.val := by dsimp [k]; omega
        rw [hj_eq, hbits.1]
      · have hj_eq : j = N + 2 * k.val + 1 := by dsimp [k]; omega
        rw [hj_eq, hbits.2]
        have hne := hval k
        cases h1 : r.val.testBit (N + 2 * k.val) <;> cases h2 : r.val.testBit (N + 2 * k.val + 1) <;>
          simp_all
    · rw [testBit_lt_two_pow (dimerRow N M c _).isLt (by omega),
          testBit_lt_two_pow r.isLt (by omega)]

/-- `dimerEnc N M` is an exact isometry: `(dimerEnc N M)ᴴ * dimerEnc N M = 1`. -/
theorem dimerEnc_isometry (N M : ℕ) : (dimerEnc N M)ᴴ * dimerEnc N M = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    let img : Finset (Fin (2 ^ (N + 2 * M))) :=
      (Finset.univ : Finset (Fin M → Bool)).image (dimerRow N M a)
    have hsub : ∑ r : Fin (2 ^ (N + 2 * M)), (dimerEnc N M)ᴴ a r * dimerEnc N M r a =
        ∑ r ∈ img, (dimerEnc N M)ᴴ a r * dimerEnc N M r a := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
      by_cases hcond : r.val % 2 ^ N = a.val ∧ isDimerValid N M r
      · exfalso; apply hr
        obtain ⟨f, rfl⟩ := exists_dimerRow_of_valid hcond.1 hcond.2
        exact Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩
      · simp [dimerEnc, hcond]
    rw [hsub, Finset.sum_image (fun f₁ _ f₂ _ h => dimerRow_inj N M a h)]
    have hterm : ∀ f : Fin M → Bool,
        (dimerEnc N M)ᴴ a (dimerRow N M a f) * dimerEnc N M (dimerRow N M a f) a = ((2 : ℂ)⁻¹) ^ M := fun f => by
      have hp := dimerRow_props N M a f
      simp only [conjTranspose_apply, dimerEnc, Matrix.of_apply, hp.1, hp.2.2, and_self, ↓reduceIte,
        star_mul', star_pow]
      have hst1 : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_ofReal]
      have hst2 : star (-1 : ℂ) = (-1 : ℂ) := by simp
      rw [hst1, hst2]
      have hsign : (-1 : ℂ) ^ dimerNegCount N M (dimerRow N M a f) *
          (-1 : ℂ) ^ dimerNegCount N M (dimerRow N M a f) = 1 := by
        rw [← mul_pow]; norm_num
      have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast; rfl
      calc ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ M * (-1 : ℂ) ^ dimerNegCount N M (dimerRow N M a f)) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ M * (-1 : ℂ) ^ dimerNegCount N M (dimerRow N M a f))
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ M *
            ((-1 : ℂ) ^ dimerNegCount N M (dimerRow N M a f) * (-1 : ℂ) ^ dimerNegCount N M (dimerRow N M a f)) := by
              rw [mul_pow]; ring
        _ = ((2 : ℂ)⁻¹) ^ M := by rw [hsq, hsign, mul_one]
    rw [Finset.sum_congr rfl (fun f _ => hterm f), Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, ← mul_pow]
    norm_num
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [conjTranspose_apply, dimerEnc, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso; exact hab (Fin.ext (h1.1.symm.trans h2.1))
    · simp
    · simp
    · simp

private lemma swapOp_mul_rect_apply {n : ℕ} {β : Type*} (i j : Fin n)
    (M : Matrix (Fin (2 ^ n)) β ℂ) (r : Fin (2 ^ n)) (c : β) :
    (swapOp n i j * M) r c = M (bitSwap n i j r) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (bitSwap n i j r)]
  · simp [swapOp, bitSwap_bitSwap]
  · intro k _ hk
    have hne : r ≠ bitSwap n i j k := fun h => by
      apply hk; have := congrArg (bitSwap n i j) h; simpa [bitSwap_bitSwap] using this.symm
    simp [swapOp, hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma singletProj_isHermitian' (n : ℕ) (a b : Fin n) : (singletProj n a b).IsHermitian := by
  rw [IsHermitian]; ext r c
  simp only [conjTranspose_apply, singletProj, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, swapOp, Matrix.of_apply, smul_eq_mul, star_mul', star_sub, star_one]
  have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by rw [RCLike.star_def, map_inv₀, map_ofNat]
  have hsw_iff : (c = bitSwap n a b r) ↔ (r = bitSwap n a b c) := by
    constructor <;> intro h
    · have := congrArg (bitSwap n a b) h; simpa [bitSwap_bitSwap] using this.symm
    · have := congrArg (bitSwap n a b) h; simpa [bitSwap_bitSwap] using this.symm
  rw [h2]
  by_cases hrc : r = c
  · subst hrc
    by_cases hsw : r = bitSwap n a b r
    · rw [if_pos rfl, if_pos hsw, star_one]
    · rw [if_pos rfl, if_neg hsw, star_one, star_zero]
  · have hcr : c ≠ r := Ne.symm hrc
    by_cases hsw : r = bitSwap n a b c
    · have hsw' : c = bitSwap n a b r := hsw_iff.mpr hsw
      rw [if_neg hcr, if_neg hrc, if_pos hsw', if_pos hsw, star_one, star_zero]
    · have hsw' : c ≠ bitSwap n a b r := fun h => hsw (hsw_iff.mp h)
      rw [if_neg hcr, if_neg hrc, if_neg hsw', if_neg hsw, star_zero]

/-- Swapping mediator pair `(a_k, b_k)` acts as `-1` on `dimerEnc N M` (singlet eigenstate!). -/
theorem swapOp_dimer_mul_dimerEnc (N M : ℕ) (k : Fin M) :
    swapOp (N + 2 * M) (dimerA N M k) (dimerB N M k) * dimerEnc N M = -dimerEnc N M := by
  ext r c
  rw [swapOp_mul_rect_apply, Matrix.neg_apply]
  set r' := bitSwap (N + 2 * M) (dimerA N M k) (dimerB N M k) r
  have hmod : r'.val % 2 ^ N = r.val % 2 ^ N := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hj : j < N
    · simp only [hj, decide_true, Bool.true_and]
      dsimp only [r']; rw [testBit_bitSwap]
      have h1 : j ≠ (dimerA N M k).val := by simp [dimerA]; omega
      have h2 : j ≠ (dimerB N M k).val := by simp [dimerB]; omega
      simp [h1, h2]
    · simp [hj]
  have hval_iff : isDimerValid N M r' ↔ isDimerValid N M r := by
    constructor <;> intro hv j
    · have hj := hv j
      dsimp only [r'] at hj
      rw [testBit_bitSwap, testBit_bitSwap] at hj
      by_cases hjk : j = k
      · subst hjk; simp [dimerA, dimerB] at hj; exact Ne.symm hj
      · have h1 : N + 2 * j.val ≠ (dimerA N M k).val := by simp [dimerA]; intro h; exact hjk (Fin.ext (by omega))
        have h2 : N + 2 * j.val ≠ (dimerB N M k).val := by simp [dimerB]; omega
        have h3 : N + 2 * j.val + 1 ≠ (dimerA N M k).val := by simp [dimerA]; omega
        have h4 : N + 2 * j.val + 1 ≠ (dimerB N M k).val := by simp [dimerB]; intro h; exact hjk (Fin.ext (by omega))
        simpa [h1, h2, h3, h4] using hj
    · dsimp only [r']
      rw [testBit_bitSwap, testBit_bitSwap]
      by_cases hjk : j = k
      · subst hjk; simp [dimerA, dimerB]; exact Ne.symm (hv j)
      · have h1 : N + 2 * j.val ≠ (dimerA N M k).val := by simp [dimerA]; intro h; exact hjk (Fin.ext (by omega))
        have h2 : N + 2 * j.val ≠ (dimerB N M k).val := by simp [dimerB]; omega
        have h3 : N + 2 * j.val + 1 ≠ (dimerA N M k).val := by simp [dimerA]; omega
        have h4 : N + 2 * j.val + 1 ≠ (dimerB N M k).val := by simp [dimerB]; intro h; exact hjk (Fin.ext (by omega))
        simpa [h1, h2, h3, h4] using hv j
  simp only [dimerEnc, Matrix.of_apply, hmod, hval_iff]
  by_cases hcond : r.val % 2 ^ N = c.val ∧ isDimerValid N M r
  · rw [if_pos hcond, if_pos hcond]
    -- `dimerNegCount N M r'` differs from `dimerNegCount N M r` by `±1`!
    have hflip : (-1 : ℂ) ^ dimerNegCount N M r' = -((-1 : ℂ) ^ dimerNegCount N M r) := by
      let S := Finset.univ.filter fun j : Fin M => r.val.testBit (N + 2 * j.val) = true
      let S' := Finset.univ.filter fun j : Fin M => r'.val.testBit (N + 2 * j.val) = true
      have hoth : ∀ j : Fin M, j ≠ k → (j ∈ S' ↔ j ∈ S) := fun j hjk => by
        simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, r', testBit_bitSwap]
        have h1 : N + 2 * j.val ≠ (dimerA N M k).val := by simp [dimerA]; intro h; exact hjk (Fin.ext (by omega))
        have h2 : N + 2 * j.val ≠ (dimerB N M k).val := by simp [dimerB]; omega
        simp [h1, h2]
      have hk_flip : r'.val.testBit (N + 2 * k.val) = !r.val.testBit (N + 2 * k.val) := by
        dsimp only [r']; rw [testBit_bitSwap]; simp only [dimerA, dimerB, ↓reduceIte]
        have hne := hcond.2 k
        cases h1 : r.val.testBit (N + 2 * k.val) <;> cases h2 : r.val.testBit (N + 2 * k.val + 1) <;> simp_all
      change (-1 : ℂ) ^ S'.card = -((-1 : ℂ) ^ S.card)
      cases hk : r.val.testBit (N + 2 * k.val)
      · -- `k ∉ S`, `k ∈ S'`, so `S' = insert k S`!
        have hnot : k ∉ S := by simp [S, hk]
        have hEq : S' = insert k S := by
          ext j; by_cases hjk : j = k
          · subst hjk; simp [S', hk_flip, hk]
          · rw [Finset.mem_insert]; simp [hjk, hoth j hjk]
        rw [hEq, Finset.card_insert_of_notMem hnot, pow_succ]; ring
      · -- `k ∈ S`, `k ∉ S'`, so `S = insert k S'`!
        have hnot : k ∉ S' := by simp [S', hk_flip, hk]
        have hEq : S = insert k S' := by
          ext j; by_cases hjk : j = k
          · subst hjk; simp [S, hk]
          · rw [Finset.mem_insert]; simp [hjk, (hoth j hjk).symm]
        rw [hEq, Finset.card_insert_of_notMem hnot, pow_succ]; ring
    rw [hflip]; ring
  · simp [hcond]

lemma singletProj_mul_dimerEnc (N M : ℕ) (k : Fin M) :
    singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) * dimerEnc N M = dimerEnc N M := by
  unfold singletProj
  rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, swapOp_dimer_mul_dimerEnc]
  ext r c; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma tripletProj_mul_dimerEnc (N M : ℕ) (k : Fin M) :
    tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) * dimerEnc N M = 0 := by
  unfold tripletProj
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, swapOp_dimer_mul_dimerEnc]
  ext r c; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]; ring

lemma dimerEncH_mul_singletProj (N M : ℕ) (k : Fin M) :
    (dimerEnc N M)ᴴ * singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) = (dimerEnc N M)ᴴ := by
  have h := congrArg Matrix.conjTranspose (singletProj_mul_dimerEnc N M k)
  rw [conjTranspose_mul, (singletProj_isHermitian' (N + 2 * M) (dimerA N M k) (dimerB N M k)).eq] at h
  exact h

/-- `embedOp (origEmb N (2 * M)) A * dimerEnc N M = dimerEnc N M * A` for any `A` on `N` qubits! -/
theorem embedOp_origEmb_mul_dimerEnc {N M : ℕ}
    (A : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) :
    embedOp (origEmb N (2 * M)) A * dimerEnc N M = dimerEnc N M * A := by
  ext r c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hval : isDimerValid N M r
  · -- Only terms with `sameOutside` (`k / 2^N = r / 2^N`) survive on LHS!
    let mkRow : Fin (2 ^ N) → Fin (2 ^ (N + 2 * M)) := fun d =>
      ⟨d.val + 2 ^ N * (r.val / 2 ^ N), by
        have hr := r.isLt
        have hdiv := Nat.div_add_mod r.val (2 ^ N)
        have hd := d.isLt
        have hlt : 2 ^ N * (r.val / 2 ^ N) + 2 ^ N ≤ 2 ^ (N + 2 * M) := by
          have : r.val / 2 ^ N < 2 ^ (2 * M) := by
            have hr' : r.val < 2 ^ N * 2 ^ (2 * M) := by rw [← pow_add]; exact hr
            exact Nat.div_lt_of_lt_mul hr'
          have h1 : r.val / 2 ^ N + 1 ≤ 2 ^ (2 * M) := by omega
          calc 2 ^ N * (r.val / 2 ^ N) + 2 ^ N = 2 ^ N * (r.val / 2 ^ N + 1) := by ring
            _ ≤ 2 ^ N * 2 ^ (2 * M) := Nat.mul_le_mul_left _ h1
            _ = 2 ^ (N + 2 * M) := (pow_add 2 N (2 * M)).symm
        omega⟩
    have hmk_div : ∀ d : Fin (2 ^ N), (mkRow d).val / 2 ^ N = r.val / 2 ^ N := fun d => by
      dsimp only [mkRow]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos N), Nat.div_eq_of_lt d.isLt, zero_add]
    have hmk_mod : ∀ d : Fin (2 ^ N), (mkRow d).val % 2 ^ N = d.val := fun d => by
      dsimp only [mkRow]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
    have hmk_bit : ∀ (d : Fin (2 ^ N)) (j : ℕ), (mkRow d).val.testBit (N + j) = r.val.testBit (N + j) := fun d j => by
      have h1 : (mkRow d).val.testBit (N + j) = ((mkRow d).val / 2 ^ N).testBit j := by
        rw [Nat.testBit_div_two_pow, show N + j = j + N from Nat.add_comm _ _]
      have h2 : r.val.testBit (N + j) = (r.val / 2 ^ N).testBit j := by
        rw [Nat.testBit_div_two_pow, show N + j = j + N from Nat.add_comm _ _]
      rw [h1, h2, hmk_div]
    have hmk_val : ∀ d : Fin (2 ^ N), isDimerValid N M (mkRow d) := fun d k => by
      rw [hmk_bit d (2 * k.val), show N + 2 * k.val + 1 = N + (2 * k.val + 1) by omega, hmk_bit d (2 * k.val + 1)]
      exact hval k
    have hmk_cnt : ∀ d : Fin (2 ^ N), dimerNegCount N M (mkRow d) = dimerNegCount N M r := fun d => by
      unfold dimerNegCount; congr 1; ext k; simp [hmk_bit d (2 * k.val)]
    have hLHS : ∑ k : Fin (2 ^ (N + 2 * M)), embedOp (origEmb N (2 * M)) A r k * dimerEnc N M k c =
        embedOp (origEmb N (2 * M)) A r (mkRow c) * dimerEnc N M (mkRow c) c := by
      rw [Finset.sum_eq_single (mkRow c)]
      · intro k _ hk
        by_cases hout : sameOutside (origEmb N (2 * M)) r k
        · rw [origEmb_eq_outside_iff] at hout
          by_cases hkm : k.val % 2 ^ N = c.val
          · exfalso; apply hk; apply Fin.ext; dsimp only [mkRow]
            have := Nat.div_add_mod k.val (2 ^ N); rw [← hout, hkm] at this; omega
          · simp [dimerEnc, hkm]
        · simp [embedOp, hout]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hRHS : ∑ k : Fin (2 ^ N), dimerEnc N M r k * A k c =
        dimerEnc N M r ⟨r.val % 2 ^ N, Nat.mod_lt _ (Nat.two_pow_pos N)⟩ *
          A ⟨r.val % 2 ^ N, Nat.mod_lt _ (Nat.two_pow_pos N)⟩ c := by
      rw [Finset.sum_eq_single ⟨r.val % 2 ^ N, Nat.mod_lt _ (Nat.two_pow_pos N)⟩]
      · intro k _ hk
        have hne : r.val % 2 ^ N ≠ k.val := fun h => hk (Fin.ext h.symm)
        simp [dimerEnc, hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hLHS, hRHS]
    have hout : sameOutside (origEmb N (2 * M)) r (mkRow c) := by
      rw [origEmb_eq_outside_iff, hmk_div]
    have her : extractBits (origEmb N (2 * M)) r = ⟨r.val % 2 ^ N, Nat.mod_lt _ (Nat.two_pow_pos N)⟩ := by
      apply Fin.ext; exact extractBits_origEmb N (2 * M) r
    have hec : extractBits (origEmb N (2 * M)) (mkRow c) = c := by
      apply Fin.ext; rw [extractBits_origEmb N (2 * M), hmk_mod]
    simp only [embedOp, Matrix.of_apply, hout, ↓reduceIte, her, hec, dimerEnc, hmk_mod, hmk_val,
      hval, and_self, hmk_cnt]
    ring
  · -- Off `isDimerValid`, BOTH sides are `0`!
    have hLHS : ∑ k : Fin (2 ^ (N + 2 * M)), embedOp (origEmb N (2 * M)) A r k * dimerEnc N M k c = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hout : sameOutside (origEmb N (2 * M)) r k
      · rw [origEmb_eq_outside_iff] at hout
        have hkval : ¬isDimerValid N M k := fun hk => hval fun j => by
          have h1 : r.val.testBit (N + 2 * j.val) = k.val.testBit (N + 2 * j.val) := by
            have ha := Nat.testBit_div_two_pow (x := r.val) (i := 2 * j.val) (n := N)
            have hb := Nat.testBit_div_two_pow (x := k.val) (i := 2 * j.val) (n := N)
            rw [show N + 2 * j.val = 2 * j.val + N from Nat.add_comm _ _, ← ha, ← hb, hout]
          have h2 : r.val.testBit (N + 2 * j.val + 1) = k.val.testBit (N + 2 * j.val + 1) := by
            have ha := Nat.testBit_div_two_pow (x := r.val) (i := 2 * j.val + 1) (n := N)
            have hb := Nat.testBit_div_two_pow (x := k.val) (i := 2 * j.val + 1) (n := N)
            rw [show N + 2 * j.val + 1 = (2 * j.val + 1) + N by omega, ← ha, ← hb, hout]
          rw [h1, h2]; exact hk j
        simp [dimerEnc, hkval]
      · simp [embedOp, hout]
    have hRHS : ∑ k : Fin (2 ^ N), dimerEnc N M r k * A k c = 0 := by
      refine Finset.sum_eq_zero fun k _ => by simp [dimerEnc, hval]
    rw [hLHS, hRHS]

lemma dimerEncH_embedOp_origEmb_dimerEnc {N M : ℕ}
    (A : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) :
    (dimerEnc N M)ᴴ * embedOp (origEmb N (2 * M)) A * dimerEnc N M = A := by
  rw [Matrix.mul_assoc, embedOp_origEmb_mul_dimerEnc, ← Matrix.mul_assoc, dimerEnc_isometry, Matrix.one_mul]

/-- Heavy dimer Hamiltonian `H_0 = 2 ∑_{k : Fin M} Q_{a_k, b_k}` on `N + 2 M` qubits:
    equals `(3M/2) I + (1/2) ∑_k h_{a_k, b_k}` (purely POSITIVE Heisenberg weights `+1/2`!),
    has exact ground space `im(dimerEnc N M)` with energy `0`, and exact gap `2`! -/
def dimerH0 (N M : ℕ) : Matrix (Fin (2 ^ (N + 2 * M))) (Fin (2 ^ (N + 2 * M))) ℂ :=
  (2 : ℂ) • ∑ k : Fin M, tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k)

lemma tripletProj_eq_quarter_three_add_heisenberg (n : ℕ) {a b : Fin n} (hab : a ≠ b) :
    tripletProj n a b = ((4 : ℂ)⁻¹) • ((3 : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) + heisenberg n a b) := by
  rw [heisenberg_eq_two_swap_sub_one n hab]
  unfold tripletProj
  ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- `dimerH0 N M` as a positive-weight `SignedHeisHam (N + 2 * M)`! -/
def dimerH0Ham (N M : ℕ) : SignedHeisHam (N + 2 * M) where
  const := (3 * (M : ℝ)) / 2
  edges := (List.finRange M).map fun k =>
    ⟨dimerA N M k, dimerB N M k, dimerA_ne_dimerB N M k, 1 / 2⟩

lemma dimerH0Ham_toMatrix (N M : ℕ) : (dimerH0Ham N M).toMatrix = dimerH0 N M := by
  unfold dimerH0Ham SignedHeisHam.toMatrix dimerH0
  dsimp only
  have hsum : ((List.finRange M).map fun k => ((1 / 2 : ℝ) : ℂ) • heisenberg (N + 2 * M) (dimerA N M k) (dimerB N M k)).sum =
      ∑ k : Fin M, ((1 / 2 : ℝ) : ℂ) • heisenberg (N + 2 * M) (dimerA N M k) (dimerB N M k) := by
    rw [← List.sum_ofFn]
    congr 1; apply List.ext_getElem (by simp)
    intro i hi _; simp [List.getElem_ofFn]
  rw [List.map_map, show ((fun e : SignedHeisEdge (N + 2 * M) => (e.w : ℂ) • heisenberg (N + 2 * M) e.u e.v) ∘
      fun k : Fin M => ⟨dimerA N M k, dimerB N M k, dimerA_ne_dimerB N M k, 1 / 2⟩) =
      (fun k : Fin M => ((1 / 2 : ℝ) : ℂ) • heisenberg (N + 2 * M) (dimerA N M k) (dimerB N M k)) from rfl,
      hsum, Finset.smul_sum]
  have hterm : ∀ k : Fin M,
      (2 : ℂ) • tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) =
      ((3 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (N + 2 * M))) (Fin (2 ^ (N + 2 * M))) ℂ) +
      ((1 / 2 : ℝ) : ℂ) • heisenberg (N + 2 * M) (dimerA N M k) (dimerB N M k) := fun k => by
    rw [tripletProj_eq_quarter_three_add_heisenberg (N + 2 * M) (dimerA_ne_dimerB N M k)]
    ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 2; push_cast; ring

lemma dimerH0_isHermitian (N M : ℕ) : (dimerH0 N M).IsHermitian := by
  rw [← dimerH0Ham_toMatrix]; exact (dimerH0Ham N M).toMatrix_isHermitian

lemma dimerH0_mul_dimerEnc (N M : ℕ) : dimerH0 N M * dimerEnc N M = 0 := by
  unfold dimerH0
  rw [Matrix.smul_mul, Matrix.sum_mul]
  have h0 : ∑ k : Fin M, tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) * dimerEnc N M = 0 :=
    Finset.sum_eq_zero fun k _ => tripletProj_mul_dimerEnc N M k
  rw [h0, smul_zero]

lemma dimerEnc_proj_mul_dimerH0 (N M : ℕ) :
    (dimerEnc N M * (dimerEnc N M)ᴴ) * dimerH0 N M = 0 := by
  have h1 : (dimerEnc N M)ᴴ * dimerH0 N M = 0 := by
    have h := congrArg Matrix.conjTranspose (dimerH0_mul_dimerEnc N M)
    rwa [conjTranspose_mul, (dimerH0_isHermitian N M).eq, conjTranspose_zero] at h
  rw [Matrix.mul_assoc, h1, Matrix.mul_zero]

/-- Product of the first `m ≤ M` singlet projectors `∏_{k < m} P_{a_k, b_k}`. -/
def singletProd (N M : ℕ) : ∀ m ≤ M, Matrix (Fin (2 ^ (N + 2 * M))) (Fin (2 ^ (N + 2 * M))) ℂ
  | 0, _ => 1
  | m + 1, hm => singletProj (N + 2 * M) (dimerA N M ⟨m, hm⟩) (dimerB N M ⟨m, hm⟩) *
                 singletProd N M m (by omega)

lemma singletProj_comm_disjoint' {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n}
    (h1 : a₁ ≠ a₂) (h2 : a₁ ≠ b₂) (h3 : b₁ ≠ a₂) (h4 : b₁ ≠ b₂) :
    singletProj n a₁ b₁ * singletProj n a₂ b₂ = singletProj n a₂ b₂ * singletProj n a₁ b₁ := by
  unfold singletProj
  simp only [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one]
  rw [swapOp_comm_disjoint h1 h2 h3 h4]
  ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma tripletProj_comm_singletProj_disjoint {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n}
    (h1 : a₁ ≠ a₂) (h2 : a₁ ≠ b₂) (h3 : b₁ ≠ a₂) (h4 : b₁ ≠ b₂) :
    tripletProj n a₁ b₁ * singletProj n a₂ b₂ = singletProj n a₂ b₂ * tripletProj n a₁ b₁ := by
  unfold tripletProj singletProj
  simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one]
  rw [swapOp_comm_disjoint h1 h2 h3 h4]
  ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma singletProj_idemp (n : ℕ) (a b : Fin n) :
    singletProj n a b * singletProj n a b = singletProj n a b := by
  unfold singletProj
  rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, mul_sub, swapOp_sq]
  simp only [one_mul, mul_one]
  ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma tripletProj_idemp (n : ℕ) (a b : Fin n) :
    tripletProj n a b * tripletProj n a b = tripletProj n a b := by
  unfold tripletProj
  rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add, swapOp_sq]
  simp only [one_mul, mul_one]
  ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma tripletProj_isHermitian (n : ℕ) (a b : Fin n) : (tripletProj n a b).IsHermitian := by
  have h : tripletProj n a b = 1 - singletProj n a b :=
    eq_sub_of_add_eq' (singletProj_add_tripletProj n a b)
  rw [h]; exact IsHermitian.sub isHermitian_one (singletProj_isHermitian' n a b)

lemma singletProj_mul_tripletProj (n : ℕ) (a b : Fin n) :
    singletProj n a b * tripletProj n a b = 0 := by
  have h : tripletProj n a b = 1 - singletProj n a b :=
    eq_sub_of_add_eq' (singletProj_add_tripletProj n a b)
  rw [h, mul_sub, mul_one, singletProj_idemp, sub_self]

lemma tripletProj_mul_singletProj (n : ℕ) (a b : Fin n) :
    tripletProj n a b * singletProj n a b = 0 := by
  have h : tripletProj n a b = 1 - singletProj n a b :=
    eq_sub_of_add_eq' (singletProj_add_tripletProj n a b)
  rw [h, sub_mul, one_mul, singletProj_idemp, sub_self]

lemma singletProd_mul_dimerEnc (N M : ℕ) (m : ℕ) (hm : m ≤ M) :
    singletProd N M m hm * dimerEnc N M = dimerEnc N M := by
  induction m with
  | zero => simp [singletProd]
  | succ m ih =>
      simp only [singletProd, Matrix.mul_assoc]
      rw [ih (by omega), singletProj_mul_dimerEnc]

lemma singletProd_isHermitian (N M : ℕ) (m : ℕ) (hm : m ≤ M) :
    (singletProd N M m hm).IsHermitian := by
  induction m with
  | zero => exact isHermitian_one
  | succ m ih =>
      have hcomm : ∀ (k : ℕ) (hk : k ≤ m),
          singletProj (N + 2 * M) (dimerA N M ⟨m, hm⟩) (dimerB N M ⟨m, hm⟩) * singletProd N M k (by omega) =
          singletProd N M k (by omega) * singletProj (N + 2 * M) (dimerA N M ⟨m, hm⟩) (dimerB N M ⟨m, hm⟩) := by
        intro k hk; induction k with
        | zero => simp [singletProd]
        | succ k ihk =>
            simp only [singletProd]
            have hne : (⟨m, hm⟩ : Fin M) ≠ ⟨k, by omega⟩ := fun h => by
              have := congrArg Fin.val h; simp at this; omega
            rw [← Matrix.mul_assoc,
                singletProj_comm_disjoint' (dimerA_ne_dimerA hne) (dimerA_ne_dimerB' _ _)
                  (dimerA_ne_dimerB' _ _).symm (dimerB_ne_dimerB hne),
                Matrix.mul_assoc, ihk (by omega), ← Matrix.mul_assoc]
      simp only [singletProd]
      rw [IsHermitian, conjTranspose_mul, (ih (by omega)).eq,
          (singletProj_isHermitian' (N + 2 * M) _ _).eq]
      exact (hcomm m (le_refl m)).symm

lemma singletProd_idemp (N M : ℕ) (m : ℕ) (hm : m ≤ M) :
    singletProd N M m hm * singletProd N M m hm = singletProd N M m hm := by
  induction m with
  | zero => simp [singletProd]
  | succ m ih =>
      have hcomm : singletProj (N + 2 * M) (dimerA N M ⟨m, hm⟩) (dimerB N M ⟨m, hm⟩) *
          singletProd N M m (by omega) =
          singletProd N M m (by omega) * singletProj (N + 2 * M) (dimerA N M ⟨m, hm⟩) (dimerB N M ⟨m, hm⟩) := by
        have hh := singletProd_isHermitian N M (m + 1) hm
        rw [IsHermitian, singletProd, conjTranspose_mul, (singletProd_isHermitian N M m (by omega)).eq,
            (singletProj_isHermitian' (N + 2 * M) _ _).eq] at hh
        exact hh.symm
      simp only [singletProd]
      calc (singletProj (N + 2 * M) (dimerA N M ⟨m, hm⟩) (dimerB N M ⟨m, hm⟩) * singletProd N M m (by omega)) *
            (singletProj (N + 2 * M) (dimerA N M ⟨m, hm⟩) (dimerB N M ⟨m, hm⟩) * singletProd N M m (by omega))
          = (singletProj (N + 2 * M) (dimerA N M ⟨m, hm⟩) (dimerB N M ⟨m, hm⟩) *
              singletProj (N + 2 * M) (dimerA N M ⟨m, hm⟩) (dimerB N M ⟨m, hm⟩)) *
            (singletProd N M m (by omega) * singletProd N M m (by omega)) := by
              rw [Matrix.mul_assoc, ← Matrix.mul_assoc (singletProd N M m _), ← hcomm,
                  Matrix.mul_assoc, ← Matrix.mul_assoc]
        _ = singletProj (N + 2 * M) (dimerA N M ⟨m, hm⟩) (dimerB N M ⟨m, hm⟩) * singletProd N M m (by omega) := by
              rw [singletProj_idemp, ih (by omega)]

private lemma bool_ne_eq_of_eq {b1 b2 b3 b4 : Bool} (h12 : b1 ≠ b2) (h34 : b3 ≠ b4) (h13 : b1 = b3) :
    b2 = b4 := by revert h12 h34 h13; cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private lemma bool_ne_eq_of_ne {b1 b2 b3 b4 : Bool} (h12 : b1 ≠ b2) (h34 : b3 ≠ b4) (h13 : b1 ≠ b3) :
    b2 = b3 ∧ b1 = b4 := by revert h12 h34 h13; cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

/-- Exact entry-by-entry formula for `singletProd N M k hk`! -/
lemma singletProd_apply (N M : ℕ) : ∀ (k : ℕ) (hk : k ≤ M) (r c : Fin (2 ^ (N + 2 * M))),
    singletProd N M k hk r c =
      @ite ℂ ((∀ p : ℕ, (∀ j : Fin k, p ≠ N + 2 * j.val ∧ p ≠ N + 2 * j.val + 1) →
            r.val.testBit p = c.val.testBit p) ∧
         (∀ j : Fin k, r.val.testBit (N + 2 * j.val) ≠ r.val.testBit (N + 2 * j.val + 1) ∧
                       c.val.testBit (N + 2 * j.val) ≠ c.val.testBit (N + 2 * j.val + 1)))
        (Classical.propDecidable _)
        (((2 : ℂ)⁻¹) ^ k *
          (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin k =>
            r.val.testBit (N + 2 * j.val) ≠ c.val.testBit (N + 2 * j.val)).card)
        0 := by
  classical
  intro k hk; induction k with
  | zero =>
      intro r c
      simp only [singletProd, Matrix.one_apply,
        Finset.filter_eq_empty_iff.mpr (fun j : Fin 0 => Fin.elim0 j), Finset.card_empty, pow_zero,
        mul_one, IsEmpty.forall_iff, and_true, implies_true]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hne : ¬∀ p, r.val.testBit p = c.val.testBit p := fun h => hrc (Fin.ext (Nat.eq_of_testBit_eq h))
        simp [hrc, hne]
  | succ k ihk =>
      intro r c
      simp only [singletProd]
      unfold singletProj
      rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.sub_apply,
          swapOp_mul_apply', smul_eq_mul, ihk (by omega), ihk (by omega)]
      set r' := bitSwap (N + 2 * M) (dimerA N M ⟨k, hk⟩) (dimerB N M ⟨k, hk⟩) r
      have hr'_bit : ∀ p : ℕ, r'.val.testBit p =
          if p = N + 2 * k then r.val.testBit (N + 2 * k + 1)
          else if p = N + 2 * k + 1 then r.val.testBit (N + 2 * k)
          else r.val.testBit p := fun p => by
        dsimp only [r']; rw [testBit_bitSwap]; rfl
      by_cases hcond : (∀ p, (∀ j : Fin (k + 1), p ≠ N + 2 * j.val ∧ p ≠ N + 2 * j.val + 1) →
          r.val.testBit p = c.val.testBit p) ∧
        (∀ j : Fin (k + 1), r.val.testBit (N + 2 * j.val) ≠ r.val.testBit (N + 2 * j.val + 1) ∧
                            c.val.testBit (N + 2 * j.val) ≠ c.val.testBit (N + 2 * j.val + 1))
      · rw [if_pos hcond]
        have hk_ne := hcond.2 ⟨k, Nat.lt_succ_self k⟩
        have hlt_ok : ∀ j : Fin k, r.val.testBit (N + 2 * j.val) ≠ r.val.testBit (N + 2 * j.val + 1) ∧
            c.val.testBit (N + 2 * j.val) ≠ c.val.testBit (N + 2 * j.val + 1) :=
          fun j => hcond.2 ⟨j.val, by omega⟩
        have hr'_lt : ∀ j : Fin k, r'.val.testBit (N + 2 * j.val) = r.val.testBit (N + 2 * j.val) ∧
            r'.val.testBit (N + 2 * j.val + 1) = r.val.testBit (N + 2 * j.val + 1) := fun j => by
          rw [hr'_bit, hr'_bit]
          have h1 : N + 2 * j.val ≠ N + 2 * k := by omega
          have h2 : N + 2 * j.val ≠ N + 2 * k + 1 := by omega
          have h3 : N + 2 * j.val + 1 ≠ N + 2 * k := by omega
          have h4 : N + 2 * j.val + 1 ≠ N + 2 * k + 1 := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte, and_self]
        by_cases heqk : r.val.testBit (N + 2 * k) = c.val.testBit (N + 2 * k)
        · have heqk1 : r.val.testBit (N + 2 * k + 1) = c.val.testBit (N + 2 * k + 1) :=
            bool_ne_eq_of_eq hk_ne.1 hk_ne.2 heqk
          have hc1 : (∀ p, (∀ j : Fin k, p ≠ N + 2 * j.val ∧ p ≠ N + 2 * j.val + 1) →
              r.val.testBit p = c.val.testBit p) ∧
              (∀ j : Fin k, r.val.testBit (N + 2 * j.val) ≠ r.val.testBit (N + 2 * j.val + 1) ∧
                            c.val.testBit (N + 2 * j.val) ≠ c.val.testBit (N + 2 * j.val + 1)) := by
            refine ⟨fun p hp => ?_, hlt_ok⟩
            by_cases hp1 : p = N + 2 * k
            · subst hp1; exact heqk
            · by_cases hp2 : p = N + 2 * k + 1
              · subst hp2; exact heqk1
              · exact hcond.1 p fun j => by
                  by_cases hjk : j.val < k
                  · exact hp ⟨j.val, hjk⟩
                  · have : j.val = k := by omega
                    rw [this]; exact ⟨hp1, hp2⟩
          have hc2 : ¬((∀ p, (∀ j : Fin k, p ≠ N + 2 * j.val ∧ p ≠ N + 2 * j.val + 1) →
              r'.val.testBit p = c.val.testBit p) ∧
              (∀ j : Fin k, r'.val.testBit (N + 2 * j.val) ≠ r'.val.testBit (N + 2 * j.val + 1) ∧
                            c.val.testBit (N + 2 * j.val) ≠ c.val.testBit (N + 2 * j.val + 1))) := by
            rintro ⟨hp, _⟩
            have := hp (N + 2 * k) (fun j => ⟨by omega, by omega⟩)
            rw [hr'_bit, if_pos rfl, ← heqk] at this
            exact hk_ne.1 this.symm
          rw [if_pos hc1, if_neg hc2, sub_zero]
          have hcard : (Finset.univ.filter fun j : Fin (k + 1) =>
              r.val.testBit (N + 2 * j.val) ≠ c.val.testBit (N + 2 * j.val)).card =
              (Finset.univ.filter fun j : Fin k =>
              r.val.testBit (N + 2 * j.val) ≠ c.val.testBit (N + 2 * j.val)).card := by
            refine Finset.card_bij (fun j hj => ⟨j.val, ?_⟩) ?_ ?_ ?_
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              by_contra hge
              have hjk : j.val = k := by omega
              rw [hjk] at hj; exact hj heqk
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
            · intro j₁ _ j₂ _ h; apply Fin.ext; simpa using congrArg Fin.val h
            · intro j hj
              refine ⟨⟨j.val, by omega⟩, ?_, by apply Fin.ext; rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
          rw [hcard, pow_succ']; ring
        · have heqk' : r'.val.testBit (N + 2 * k) = c.val.testBit (N + 2 * k) := by
            rw [hr'_bit, if_pos rfl]
            exact (bool_ne_eq_of_ne hk_ne.1 hk_ne.2 heqk).1
          have heqk1' : r'.val.testBit (N + 2 * k + 1) = c.val.testBit (N + 2 * k + 1) := by
            rw [hr'_bit, if_neg (by omega), if_pos rfl]
            exact (bool_ne_eq_of_ne hk_ne.1 hk_ne.2 heqk).2
          have hc1 : ¬((∀ p, (∀ j : Fin k, p ≠ N + 2 * j.val ∧ p ≠ N + 2 * j.val + 1) →
              r.val.testBit p = c.val.testBit p) ∧
              (∀ j : Fin k, r.val.testBit (N + 2 * j.val) ≠ r.val.testBit (N + 2 * j.val + 1) ∧
                            c.val.testBit (N + 2 * j.val) ≠ c.val.testBit (N + 2 * j.val + 1))) := by
            rintro ⟨hp, _⟩
            exact heqk (hp (N + 2 * k) (fun j => ⟨by omega, by omega⟩))
          have hc2 : (∀ p, (∀ j : Fin k, p ≠ N + 2 * j.val ∧ p ≠ N + 2 * j.val + 1) →
              r'.val.testBit p = c.val.testBit p) ∧
              (∀ j : Fin k, r'.val.testBit (N + 2 * j.val) ≠ r'.val.testBit (N + 2 * j.val + 1) ∧
                            c.val.testBit (N + 2 * j.val) ≠ c.val.testBit (N + 2 * j.val + 1)) := by
            refine ⟨fun p hp => ?_, fun j => by rw [(hr'_lt j).1, (hr'_lt j).2]; exact hlt_ok j⟩
            by_cases hp1 : p = N + 2 * k
            · subst hp1; exact heqk'
            · by_cases hp2 : p = N + 2 * k + 1
              · subst hp2; exact heqk1'
              · rw [hr'_bit, if_neg hp1, if_neg hp2]
                exact hcond.1 p fun j => by
                  by_cases hjk : j.val < k
                  · exact hp ⟨j.val, hjk⟩
                  · have : j.val = k := by omega
                    rw [this]; exact ⟨hp1, hp2⟩
          rw [if_neg hc1, if_pos hc2, zero_sub]
          have hcard : (Finset.univ.filter fun j : Fin (k + 1) =>
              r.val.testBit (N + 2 * j.val) ≠ c.val.testBit (N + 2 * j.val)).card =
              (Finset.univ.filter fun j : Fin k =>
              r'.val.testBit (N + 2 * j.val) ≠ c.val.testBit (N + 2 * j.val)).card + 1 := by
            let Sbig := Finset.univ.filter fun j : Fin (k + 1) =>
              r.val.testBit (N + 2 * j.val) ≠ c.val.testBit (N + 2 * j.val)
            let Ssmall := Finset.univ.filter fun j : Fin k =>
              r'.val.testBit (N + 2 * j.val) ≠ c.val.testBit (N + 2 * j.val)
            have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ∈ Sbig := by
              simp [Sbig, heqk]
            have hbi : (Sbig.erase ⟨k, Nat.lt_succ_self k⟩).card = Ssmall.card := by
              refine Finset.card_bij (fun j hj => ⟨j.val, by
                have hne := (Finset.mem_erase.mp hj).1
                have : j.val ≠ k := fun h => hne (Fin.ext h)
                omega⟩) ?_ ?_ ?_
              · intro j hj
                have hne := (Finset.mem_erase.mp hj).1
                have hjlt : j.val < k := by have : j.val ≠ k := fun h => hne (Fin.ext h); omega
                have hmem := (Finset.mem_erase.mp hj).2
                simp only [Sbig, Ssmall, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
                rw [(hr'_lt ⟨j.val, hjlt⟩).1]; exact hmem
              · intro j₁ _ j₂ _ h; apply Fin.ext; simpa using congrArg Fin.val h
              · intro j hj
                refine ⟨⟨j.val, by omega⟩, ?_, by apply Fin.ext; rfl⟩
                rw [Finset.mem_erase]
                refine ⟨fun h => by have := congrArg Fin.val h; simp at this; omega, ?_⟩
                simp only [Sbig, Ssmall, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                rwa [(hr'_lt j).1] at hj
            have hce := Finset.card_erase_add_one hlast
            change Sbig.card = Ssmall.card + 1
            omega
          rw [hcard, pow_succ', pow_succ]; ring
      · rw [if_neg hcond]
        by_cases h1 : (∀ p, (∀ j : Fin k, p ≠ N + 2 * j.val ∧ p ≠ N + 2 * j.val + 1) →
            r.val.testBit p = c.val.testBit p) ∧
            (∀ j : Fin k, r.val.testBit (N + 2 * j.val) ≠ r.val.testBit (N + 2 * j.val + 1) ∧
                          c.val.testBit (N + 2 * j.val) ≠ c.val.testBit (N + 2 * j.val + 1))
        · have heq1 := h1.1 (N + 2 * k) (fun j => ⟨by omega, by omega⟩)
          have heq2 := h1.1 (N + 2 * k + 1) (fun j => ⟨by omega, by omega⟩)
          have hsame : r.val.testBit (N + 2 * k) = r.val.testBit (N + 2 * k + 1) := by
            by_contra hne
            apply hcond
            refine ⟨fun p hp => h1.1 p (fun j => hp ⟨j.val, by omega⟩), fun j => ?_⟩
            by_cases hjk : j.val < k
            · exact h1.2 ⟨j.val, hjk⟩
            · have : j.val = k := by omega
              rw [this]; exact ⟨hne, by rwa [← heq1, ← heq2]⟩
          have hrr' : r' = r := by
            apply Fin.ext; apply Nat.eq_of_testBit_eq; intro p
            rw [hr'_bit]; split_ifs with hpa hpb
            · rw [hpa, hsame]
            · rw [hpb, ← hsame]
            · rfl
          rw [hrr']; simp
        · by_cases h2 : (∀ p, (∀ j : Fin k, p ≠ N + 2 * j.val ∧ p ≠ N + 2 * j.val + 1) →
              r'.val.testBit p = c.val.testBit p) ∧
              (∀ j : Fin k, r'.val.testBit (N + 2 * j.val) ≠ r'.val.testBit (N + 2 * j.val + 1) ∧
                            c.val.testBit (N + 2 * j.val) ≠ c.val.testBit (N + 2 * j.val + 1))
          · have heq1 := h2.1 (N + 2 * k) (fun j => ⟨by omega, by omega⟩)
            have heq2 := h2.1 (N + 2 * k + 1) (fun j => ⟨by omega, by omega⟩)
            rw [hr'_bit, if_pos rfl] at heq1
            rw [hr'_bit, if_neg (by omega), if_pos rfl] at heq2
            have hsame : r.val.testBit (N + 2 * k) = r.val.testBit (N + 2 * k + 1) := by
              by_contra hne
              apply hcond
              refine ⟨fun p hp => ?_, fun j => ?_⟩
              · have hpa : p ≠ N + 2 * k := (hp ⟨k, Nat.lt_succ_self k⟩).1
                have hpb : p ≠ N + 2 * k + 1 := (hp ⟨k, Nat.lt_succ_self k⟩).2
                have := h2.1 p (fun j => hp ⟨j.val, by omega⟩)
                rwa [hr'_bit, if_neg hpa, if_neg hpb] at this
              · by_cases hjk : j.val < k
                · have h2j := h2.2 ⟨j.val, hjk⟩
                  have ha : N + 2 * j.val ≠ N + 2 * k := by omega
                  have hb : N + 2 * j.val ≠ N + 2 * k + 1 := by omega
                  have hc : N + 2 * j.val + 1 ≠ N + 2 * k := by omega
                  have hd : N + 2 * j.val + 1 ≠ N + 2 * k + 1 := by omega
                  rw [hr'_bit, hr'_bit, if_neg ha, if_neg hb, if_neg hc, if_neg hd] at h2j
                  exact h2j
                · have : j.val = k := by omega
                  rw [this]; exact ⟨hne, by rw [← heq1, ← heq2]; exact Ne.symm hne⟩
            have hrr' : r' = r := by
              apply Fin.ext; apply Nat.eq_of_testBit_eq; intro p
              rw [hr'_bit]; split_ifs with hpa hpb
              · rw [hpa, hsame]
              · rw [hpb, ← hsame]
              · rfl
            rw [hrr'] at h2; exact (h1 h2).elim
          · simp only [h1, h2, ↓reduceIte, sub_self, mul_zero]

private lemma neg_one_pow_xor_card {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → Bool) :
    (-1 : ℂ) ^ (s.filter fun x => f x ≠ g x).card =
    (-1 : ℂ) ^ (s.filter fun x => f x = true).card *
    (-1 : ℂ) ^ (s.filter fun x => g x = true).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_insert]
      have h1 : a ∉ s.filter (fun x => f x ≠ g x) := fun h => ha (Finset.mem_filter.mp h).1
      have h2 : a ∉ s.filter (fun x => f x = true) := fun h => ha (Finset.mem_filter.mp h).1
      have h3 : a ∉ s.filter (fun x => g x = true) := fun h => ha (Finset.mem_filter.mp h).1
      cases hf : f a <;> cases hg : g a <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_true_eq_false,
          not_false_eq_true, ↓reduceIte, Finset.card_insert_of_notMem h1,
          Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h3, pow_succ, ih] <;> ring

/-- **Exact Ground Projector Identity**:
    `dimerEnc N M * (dimerEnc N M)ᴴ = ∏_{k < M} singletProj a_k b_k`! -/
theorem dimerEnc_proj_eq_singletProd (N M : ℕ) :
    dimerEnc N M * (dimerEnc N M)ᴴ = singletProd N M M (le_refl M) := by
  ext r c
  rw [Matrix.mul_apply, singletProd_apply]
  have hiff : (r.val % 2 ^ N = c.val % 2 ^ N ∧ isDimerValid N M r ∧ isDimerValid N M c) ↔
      ((∀ p : ℕ, (∀ j : Fin M, p ≠ N + 2 * j.val ∧ p ≠ N + 2 * j.val + 1) →
          r.val.testBit p = c.val.testBit p) ∧
       (∀ j : Fin M, r.val.testBit (N + 2 * j.val) ≠ r.val.testBit (N + 2 * j.val + 1) ∧
                     c.val.testBit (N + 2 * j.val) ≠ c.val.testBit (N + 2 * j.val + 1))) := by
    constructor
    · rintro ⟨hmod, hvr, hvc⟩
      refine ⟨fun p hp => ?_, fun j => ⟨hvr j, hvc j⟩⟩
      by_cases hpN : p < N
      · have h1 := congrArg (fun m => m.testBit p) hmod
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
        simpa [hpN] using h1
      · by_cases hlt : p < N + 2 * M
        · exfalso
          let j : Fin M := ⟨(p - N) / 2, by omega⟩
          have := hp j
          dsimp [j] at this; omega
        · rw [testBit_lt_two_pow r.isLt (by omega), testBit_lt_two_pow c.isLt (by omega)]
    · rintro ⟨hp, hv⟩
      refine ⟨?_, fun j => (hv j).1, fun j => (hv j).2⟩
      apply Nat.eq_of_testBit_eq; intro p
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hpN : p < N
      · simp only [hpN, decide_true, Bool.true_and]
        exact hp p fun j => ⟨by omega, by omega⟩
      · simp [hpN]
  have hLHS : ∑ k : Fin (2 ^ N), dimerEnc N M r k * (dimerEnc N M)ᴴ k c =
      if r.val % 2 ^ N = c.val % 2 ^ N ∧ isDimerValid N M r ∧ isDimerValid N M c then
        ((2 : ℂ)⁻¹) ^ M * (-1 : ℂ) ^ dimerNegCount N M r * (-1 : ℂ) ^ dimerNegCount N M c
      else 0 := by
    let k0 : Fin (2 ^ N) := ⟨r.val % 2 ^ N, Nat.mod_lt _ (Nat.two_pow_pos N)⟩
    rw [Finset.sum_eq_single k0]
    · simp only [conjTranspose_apply, dimerEnc, Matrix.of_apply, k0, true_and]
      by_cases hcond : r.val % 2 ^ N = c.val % 2 ^ N ∧ isDimerValid N M r ∧ isDimerValid N M c
      · have h1 : isDimerValid N M r := hcond.2.1
        have h2 : c.val % 2 ^ N = r.val % 2 ^ N ∧ isDimerValid N M c := ⟨hcond.1.symm, hcond.2.2⟩
        rw [if_pos hcond, if_pos h1, if_pos h2, star_mul', star_pow, star_pow]
        have hst1 : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.conj_ofReal]
        have hst2 : star (-1 : ℂ) = (-1 : ℂ) := by simp
        have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          push_cast; rfl
        rw [hst1, hst2]
        calc ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ M * (-1 : ℂ) ^ dimerNegCount N M r) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ M * (-1 : ℂ) ^ dimerNegCount N M c)
            = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ M *
              (-1 : ℂ) ^ dimerNegCount N M r * (-1 : ℂ) ^ dimerNegCount N M c := by rw [mul_pow]; ring
          _ = ((2 : ℂ)⁻¹) ^ M * (-1 : ℂ) ^ dimerNegCount N M r * (-1 : ℂ) ^ dimerNegCount N M c := by rw [hsq]
      · rw [if_neg hcond]
        by_cases h1 : isDimerValid N M r <;> by_cases h2 : c.val % 2 ^ N = r.val % 2 ^ N ∧ isDimerValid N M c
        · exfalso; exact hcond ⟨h2.1.symm, h1, h2.2⟩
        · simp only [h1, h2, ↓reduceIte, star_zero, mul_zero]
        · simp only [h1, h2, ↓reduceIte, zero_mul]
        · simp only [h1, h2, ↓reduceIte, zero_mul]
    · intro k _ hk
      have hne : r.val % 2 ^ N ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp only [dimerEnc, Matrix.of_apply, hne, false_and, ↓reduceIte, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hLHS]
  by_cases hc1 : r.val % 2 ^ N = c.val % 2 ^ N ∧ isDimerValid N M r ∧ isDimerValid N M c
  · have hc2 := hiff.mp hc1
    rw [if_pos hc1, if_pos hc2]
    rw [neg_one_pow_xor_card Finset.univ (fun j : Fin M => r.val.testBit (N + 2 * j.val))
          (fun j : Fin M => c.val.testBit (N + 2 * j.val))]
    unfold dimerNegCount; ring
  · have hc2 : ¬((∀ p : ℕ, (∀ j : Fin M, p ≠ N + 2 * j.val ∧ p ≠ N + 2 * j.val + 1) →
          r.val.testBit p = c.val.testBit p) ∧
        (∀ j : Fin M, r.val.testBit (N + 2 * j.val) ≠ r.val.testBit (N + 2 * j.val + 1) ∧
                      c.val.testBit (N + 2 * j.val) ≠ c.val.testBit (N + 2 * j.val + 1))) :=
      fun h => hc1 (hiff.mpr h)
    rw [if_neg hc1, if_neg hc2]

/-- **Exact Spectral Gap `≥ 2` of `dimerH0 N M` on `im(dimerEnc N M)⊥`**:
    Proved directly via the telescoping orthogonal projector identity
    `1 - ∏_k P_k = ∑_k (∏_{j<k} P_j) Q_k ≤ ∑_k Q_k = (1/2) dimerH0`! -/
theorem dimerH0_gap (N M : ℕ) (w : Fin (2 ^ (N + 2 * M)) → ℂ) :
    2 * vNormSq ((1 - dimerEnc N M * (dimerEnc N M)ᴴ) *ᵥ w) ≤
    (star ((1 - dimerEnc N M * (dimerEnc N M)ᴴ) *ᵥ w) ⬝ᵥ
      (dimerH0 N M *ᵥ ((1 - dimerEnc N M * (dimerEnc N M)ᴴ) *ᵥ w))).re := by
  set u := (1 - dimerEnc N M * (dimerEnc N M)ᴴ) *ᵥ w
  have hre_self : ∀ z : Fin (2 ^ (N + 2 * M)) → ℂ, (star z ⬝ᵥ z).re = vNormSq z := fun z => by
    unfold vNormSq; simp only [dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hQ_norm : ∀ (k : Fin M) (z : Fin (2 ^ (N + 2 * M)) → ℂ),
      (star z ⬝ᵥ (tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) *ᵥ z)).re =
      vNormSq (tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) *ᵥ z) := fun k z => by
    rw [← hre_self, star_mulVec, (tripletProj_isHermitian _ _ _).eq, ← dotProduct_mulVec,
        mulVec_mulVec, tripletProj_idemp]
  have hP_le : ∀ (m : ℕ) (hm : m ≤ M) (z : Fin (2 ^ (N + 2 * M)) → ℂ),
      (star z ⬝ᵥ (singletProd N M m hm *ᵥ z)).re ≤ vNormSq z := fun m hm z => by
    set S := singletProd N M m hm
    have hSh := singletProd_isHermitian N M m hm
    have hS2 := singletProd_idemp N M m hm
    have h1 : (star z ⬝ᵥ ((1 - S) *ᵥ z)).re = vNormSq ((1 - S) *ᵥ z) := by
      have h1h : (1 - S).IsHermitian := IsHermitian.sub isHermitian_one hSh
      have h12 : (1 - S) * (1 - S) = 1 - S := by
        rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hS2]; abel
      rw [← hre_self, star_mulVec, h1h.eq, ← dotProduct_mulVec, mulVec_mulVec, h12]
    have hsub : (star z ⬝ᵥ ((1 - S) *ᵥ z)).re = vNormSq z - (star z ⬝ᵥ (S *ᵥ z)).re := by
      rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, hre_self]
    linarith [vNormSq_nonneg ((1 - S) *ᵥ z)]
  -- Telescoping: `(star u ⬝ᵥ ((1 - singletProd N M m hm) *ᵥ u)).re ≤ ∑_{k < m} (star u ⬝ᵥ (Q_k *ᵥ u)).re`!
  have htele : ∀ (m : ℕ) (hm : m ≤ M),
      (star u ⬝ᵥ ((1 - singletProd N M m hm) *ᵥ u)).re ≤
      ∑ k : Fin M, if k.val < m then
        (star u ⬝ᵥ (tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) *ᵥ u)).re else 0 := by
    intro m hm; induction m with
    | zero =>
        simp [singletProd]
    | succ m ih =>
        let km : Fin M := ⟨m, hm⟩
        have hstep : (1 : Matrix (Fin (2 ^ (N + 2 * M))) (Fin (2 ^ (N + 2 * M))) ℂ) - singletProd N M (m + 1) hm =
            (1 - singletProd N M m (by omega)) +
            tripletProj (N + 2 * M) (dimerA N M km) (dimerB N M km) * singletProd N M m (by omega) := by
          simp only [singletProd]
          have hQ : tripletProj (N + 2 * M) (dimerA N M km) (dimerB N M km) =
              1 - singletProj (N + 2 * M) (dimerA N M km) (dimerB N M km) :=
            eq_sub_of_add_eq' (singletProj_add_tripletProj _ _ _)
          rw [hQ, sub_mul, one_mul]; abel
        have hcomm : tripletProj (N + 2 * M) (dimerA N M km) (dimerB N M km) * singletProd N M m (by omega) =
            singletProd N M m (by omega) * tripletProj (N + 2 * M) (dimerA N M km) (dimerB N M km) := by
          have hgen : ∀ (k : ℕ) (hk : k ≤ m),
              tripletProj (N + 2 * M) (dimerA N M km) (dimerB N M km) * singletProd N M k (by omega) =
              singletProd N M k (by omega) * tripletProj (N + 2 * M) (dimerA N M km) (dimerB N M km) := by
            intro k hk; induction k with
            | zero => simp [singletProd]
            | succ k ihk =>
                simp only [singletProd]
                have hne : km ≠ ⟨k, by omega⟩ := fun h => by
                  have := congrArg Fin.val h; simp [km] at this; omega
                rw [← Matrix.mul_assoc,
                    tripletProj_comm_singletProj_disjoint (dimerA_ne_dimerA hne) (dimerA_ne_dimerB' _ _)
                      (dimerA_ne_dimerB' _ _).symm (dimerB_ne_dimerB hne),
                    Matrix.mul_assoc, ihk (by omega), ← Matrix.mul_assoc]
          exact hgen m (le_refl m)
        have hterm_le : (star u ⬝ᵥ ((tripletProj (N + 2 * M) (dimerA N M km) (dimerB N M km) *
              singletProd N M m (by omega)) *ᵥ u)).re ≤
            (star u ⬝ᵥ (tripletProj (N + 2 * M) (dimerA N M km) (dimerB N M km) *ᵥ u)).re := by
          set Qm := tripletProj (N + 2 * M) (dimerA N M km) (dimerB N M km)
          have h1 : star u ⬝ᵥ ((Qm * singletProd N M m (by omega)) *ᵥ u) =
              star (Qm *ᵥ u) ⬝ᵥ (singletProd N M m (by omega) *ᵥ (Qm *ᵥ u)) := by
            conv_rhs =>
              rw [star_mulVec, (tripletProj_isHermitian _ _ _).eq, ← dotProduct_mulVec,
                  mulVec_mulVec, mulVec_mulVec]
            congr 2
            change Qm * singletProd N M m (by omega) = Qm * singletProd N M m (by omega) * Qm
            rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, tripletProj_idemp]
          rw [h1, hQ_norm km u]
          exact hP_le m (by omega) (Qm *ᵥ u)
        have hsum_step : (∑ k : Fin M, if k.val < m + 1 then
              (star u ⬝ᵥ (tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) *ᵥ u)).re else 0) =
            (∑ k : Fin M, if k.val < m then
              (star u ⬝ᵥ (tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) *ᵥ u)).re else 0) +
            (star u ⬝ᵥ (tripletProj (N + 2 * M) (dimerA N M km) (dimerB N M km) *ᵥ u)).re := by
          have hsplit : ∀ k : Fin M,
              (if k.val < m + 1 then (star u ⬝ᵥ (tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) *ᵥ u)).re else 0) =
              (if k.val < m then (star u ⬝ᵥ (tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) *ᵥ u)).re else 0) +
              (if k = km then (star u ⬝ᵥ (tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) *ᵥ u)).re else 0) := fun k => by
            by_cases hkm : k = km
            · subst hkm; simp [km]
            · have hne : k.val ≠ m := fun h => hkm (Fin.ext h)
              have hiff : (k.val < m + 1) ↔ (k.val < m) := by omega
              simp [hkm, hiff]
          simp_rw [hsplit]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ km]
          simp
        rw [hstep, add_mulVec, dotProduct_add, Complex.add_re, hsum_step]
        linarith [ih (by omega)]
  have h1 := htele M (le_refl M)
  have hM : ∀ k : Fin M, k.val < M := fun k => k.isLt
  simp only [hM, ↓reduceIte] at h1
  have hu_fix : (1 - singletProd N M M (le_refl M)) *ᵥ u = u := by
    rw [← dimerEnc_proj_eq_singletProd]
    dsimp only [u]; rw [mulVec_mulVec]
    set P := dimerEnc N M * (dimerEnc N M)ᴴ
    have hP2 : P * P = P := by
      dsimp only [P]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc (dimerEnc N M)ᴴ, dimerEnc_isometry, Matrix.one_mul]
    rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP2, sub_self, sub_zero]
  rw [hu_fix, hre_self] at h1
  have hH0 : (star u ⬝ᵥ (dimerH0 N M *ᵥ u)).re =
      2 * ∑ k : Fin M, (star u ⬝ᵥ (tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) *ᵥ u)).re := by
    unfold dimerH0
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hsum : (star u ⬝ᵥ ((∑ k : Fin M, tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k)) *ᵥ u)).re =
        ∑ k : Fin M, (star u ⬝ᵥ (tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) *ᵥ u)).re := by
      have hgen : ∀ (s : Finset (Fin M)) (f : Fin M → Matrix (Fin (2 ^ (N + 2 * M))) (Fin (2 ^ (N + 2 * M))) ℂ),
          (star u ⬝ᵥ ((∑ k ∈ s, f k) *ᵥ u)).re = ∑ k ∈ s, (star u ⬝ᵥ (f k *ᵥ u)).re := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, add_mulVec, dotProduct_add, Complex.add_re, ih]
      exact hgen Finset.univ _
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hsum]
  rw [hH0]; linarith

/-- Exact resolvent action on a single-dimer excitation `h_{u, a_k} * dimerEnc` or `h_{u, b_k} * dimerEnc`! -/
lemma dimerH0_inv_mul_single_heis_a {N M : ℕ} (k : Fin M) (u : Fin N) :
    hermFun (dimerH0_isHermitian N M) (fun x => if x < 1 / 2 then 0 else x⁻¹) *
      (heisenberg (N + 2 * M) (origEmb N (2 * M) u) (dimerA N M k) * dimerEnc N M) =
    ((2 : ℂ)⁻¹) • (heisenberg (N + 2 * M) (origEmb N (2 * M) u) (dimerA N M k) * dimerEnc N M) := by
  set T := heisenberg (N + 2 * M) (origEmb N (2 * M) u) (dimerA N M k) * dimerEnc N M
  have heig : dimerH0 N M * T = ((2 : ℝ) : ℂ) • T := by
    unfold dimerH0
    rw [Matrix.smul_mul, Matrix.sum_mul]
    rw [Finset.sum_eq_single k]
    · -- `Q_k * h_{u, a_k} * W = h_{u, a_k} * W` because `P_k * h_{u, a_k} * W = P_k * h_{u, a_k} * P_k * W = 0`!
      have hP0 : singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) * T = 0 := by
        dsimp only [T]
        rw [← singletProj_mul_dimerEnc N M k, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            singlet_heis_diag_zero_any_n (origEmb_ne_dimerA N M u k) (origEmb_ne_dimerB N M u k)
              (dimerA_ne_dimerB N M k), Matrix.zero_mul]
      have hQ1 : tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) * T = T := by
        have hQ : tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) =
            1 - singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) :=
          eq_sub_of_add_eq' (singletProj_add_tripletProj _ _ _)
        rw [hQ, Matrix.sub_mul, Matrix.one_mul, hP0, sub_zero]
      rw [hQ1]; norm_cast
    · intro k' _ hk'
      dsimp only [T]
      have hcomm : tripletProj (N + 2 * M) (dimerA N M k') (dimerB N M k') *
          heisenberg (N + 2 * M) (origEmb N (2 * M) u) (dimerA N M k) =
          heisenberg (N + 2 * M) (origEmb N (2 * M) u) (dimerA N M k) *
          tripletProj (N + 2 * M) (dimerA N M k') (dimerB N M k') := by
        rw [heisenberg_eq_two_swap_sub_one _ (origEmb_ne_dimerA N M u k)]
        unfold tripletProj
        simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one]
        rw [swapOp_comm_disjoint (origEmb_ne_dimerA N M u k').symm (dimerA_ne_dimerA hk')
              (origEmb_ne_dimerB N M u k').symm (dimerA_ne_dimerB' k k').symm]
        ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, tripletProj_mul_dimerEnc, Matrix.mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hf := hermFun_mul_of_eigen (dimerH0_isHermitian N M) (fun x => if x < 1 / 2 then 0 else x⁻¹) heig
  have hval : (if (2 : ℝ) < 1 / 2 then (0 : ℝ) else (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ := by norm_num
  rw [hval] at hf; simpa using hf

lemma dimerH0_inv_mul_single_heis_b {N M : ℕ} (k : Fin M) (u : Fin N) :
    hermFun (dimerH0_isHermitian N M) (fun x => if x < 1 / 2 then 0 else x⁻¹) *
      (heisenberg (N + 2 * M) (origEmb N (2 * M) u) (dimerB N M k) * dimerEnc N M) =
    ((2 : ℂ)⁻¹) • (heisenberg (N + 2 * M) (origEmb N (2 * M) u) (dimerB N M k) * dimerEnc N M) := by
  set T := heisenberg (N + 2 * M) (origEmb N (2 * M) u) (dimerB N M k) * dimerEnc N M
  have heig : dimerH0 N M * T = ((2 : ℝ) : ℂ) • T := by
    unfold dimerH0
    rw [Matrix.smul_mul, Matrix.sum_mul]
    rw [Finset.sum_eq_single k]
    · have hP0 : singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) * T = 0 := by
        dsimp only [T]
        rw [← singletProj_mul_dimerEnc N M k, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            singlet_heis_diag_zero_b_any_n (origEmb_ne_dimerA N M u k) (origEmb_ne_dimerB N M u k)
              (dimerA_ne_dimerB N M k), Matrix.zero_mul]
      have hQ1 : tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) * T = T := by
        have hQ : tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) =
            1 - singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) :=
          eq_sub_of_add_eq' (singletProj_add_tripletProj _ _ _)
        rw [hQ, Matrix.sub_mul, Matrix.one_mul, hP0, sub_zero]
      rw [hQ1]; norm_cast
    · intro k' _ hk'
      dsimp only [T]
      have hcomm : tripletProj (N + 2 * M) (dimerA N M k') (dimerB N M k') *
          heisenberg (N + 2 * M) (origEmb N (2 * M) u) (dimerB N M k) =
          heisenberg (N + 2 * M) (origEmb N (2 * M) u) (dimerB N M k) *
          tripletProj (N + 2 * M) (dimerA N M k') (dimerB N M k') := by
        rw [heisenberg_eq_two_swap_sub_one _ (origEmb_ne_dimerB N M u k)]
        unfold tripletProj
        simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one]
        rw [swapOp_comm_disjoint (origEmb_ne_dimerA N M u k').symm (dimerA_ne_dimerB' k' k)
              (origEmb_ne_dimerB N M u k').symm (dimerB_ne_dimerB hk')]
        ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, tripletProj_mul_dimerEnc, Matrix.mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hf := hermFun_mul_of_eigen (dimerH0_isHermitian N M) (fun x => if x < 1 / 2 then 0 else x⁻¹) heig
  have hval : (if (2 : ℝ) < 1 / 2 then (0 : ℝ) else (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ := by norm_num
  rw [hval] at hf; simpa using hf

/-! ### 3. Universal Four-Gadget Parallel BDL Simulation (`posSub`, `negSub`, `fork`, `crossing`) -/

/-- One parallel singlet-dimer gadget acting on original qubits `Fin N` via fresh dimer `(a_k, b_k)`. -/
inductive DimerGadget (N : ℕ) where
  /-- Positive subdivision: `V_m = lam h_{u, a} + mu h_{v, b}` → simulates `+(lam*mu) h_{u, v}`. -/
  | posSub (u v : Fin N) (huv : u ≠ v) (lam mu : ℝ)
  /-- Negative sign-flip: `V_m = lam h_{u, a} + mu h_{v, a}` → simulates `-(lam*mu) h_{u, v}`. -/
  | negSub (u v : Fin N) (huv : u ≠ v) (lam mu : ℝ)
  /-- Fork gadget: `V_m = lam₀ h_{i₀, a} + lam₁ h_{i₁, a} + mu h_{k, b}`, `V_e = (lam₀*lam₁) h_{i₀, i₁}`
      → simulates `+(lam₀*mu) h_{i₀, k} + (lam₁*mu) h_{i₁, k}`. -/
  | fork (i₀ i₁ k : Fin N) (h01 : i₀ ≠ i₁) (h0k : i₀ ≠ k) (h1k : i₁ ≠ k) (lam₀ lam₁ mu : ℝ)
  /-- Crossing gadget: `V_m = c₀ h_{q₀, a} + c₁ h_{q₁, a} + c₂ h_{q₂, b} + c₃ h_{q₃, b}`,
      `V_e = (c₀*c₁) h_{q₀, q₁} + (c₂*c₃) h_{q₂, q₃} - (c₀*c₂) h_{q₀, q₂} - (c₁*c₃) h_{q₁, q₃}`
      → simulates `+(c₀*c₃) h_{q₀, q₃} + (c₁*c₂) h_{q₁, q₂}`. -/
  | crossing (q₀ q₁ q₂ q₃ : Fin N)
      (h01 : q₀ ≠ q₁) (h02 : q₀ ≠ q₂) (h03 : q₀ ≠ q₃)
      (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
      (c₀ c₁ c₂ c₃ : ℝ)

/-- `V_m` edges for gadget `g` assigned to dimer `k : Fin M`. -/
def DimerGadget.vmEdges {N M : ℕ} (k : Fin M) : DimerGadget N → List (SignedHeisEdge (N + 2 * M))
  | .posSub u v _ lam mu =>
      [ ⟨origEmb N (2 * M) u, dimerA N M k, origEmb_ne_dimerA N M u k, lam⟩,
        ⟨origEmb N (2 * M) v, dimerB N M k, origEmb_ne_dimerB N M v k, mu⟩ ]
  | .negSub u v _ lam mu =>
      [ ⟨origEmb N (2 * M) u, dimerA N M k, origEmb_ne_dimerA N M u k, lam⟩,
        ⟨origEmb N (2 * M) v, dimerA N M k, origEmb_ne_dimerA N M v k, mu⟩ ]
  | .fork i₀ i₁ q _ _ _ lam₀ lam₁ mu =>
      [ ⟨origEmb N (2 * M) i₀, dimerA N M k, origEmb_ne_dimerA N M i₀ k, lam₀⟩,
        ⟨origEmb N (2 * M) i₁, dimerA N M k, origEmb_ne_dimerA N M i₁ k, lam₁⟩,
        ⟨origEmb N (2 * M) q, dimerB N M k, origEmb_ne_dimerB N M q k, mu⟩ ]
  | .crossing q₀ q₁ q₂ q₃ _ _ _ _ _ _ c₀ c₁ c₂ c₃ =>
      [ ⟨origEmb N (2 * M) q₀, dimerA N M k, origEmb_ne_dimerA N M q₀ k, c₀⟩,
        ⟨origEmb N (2 * M) q₁, dimerA N M k, origEmb_ne_dimerA N M q₁ k, c₁⟩,
        ⟨origEmb N (2 * M) q₂, dimerB N M k, origEmb_ne_dimerB N M q₂ k, c₂⟩,
        ⟨origEmb N (2 * M) q₃, dimerB N M k, origEmb_ne_dimerB N M q₃ k, c₃⟩ ]

/-- `V_e` correction edges (on original qubits `< N`) for gadget `g`. -/
def DimerGadget.veEdges {N : ℕ} : DimerGadget N → List (SignedHeisEdge N)
  | .posSub _ _ _ _ _ => []
  | .negSub _ _ _ _ _ => []
  | .fork i₀ i₁ _ h01 _ _ lam₀ lam₁ _ =>
      [ ⟨i₀, i₁, h01, lam₀ * lam₁⟩ ]
  | .crossing q₀ q₁ q₂ q₃ h01 h02 _ _ h13 h23 c₀ c₁ c₂ c₃ =>
      [ ⟨q₀, q₁, h01, c₀ * c₁⟩,
        ⟨q₂, q₃, h23, c₂ * c₃⟩,
        ⟨q₀, q₂, h02, -(c₀ * c₂)⟩,
        ⟨q₁, q₃, h13, -(c₁ * c₃)⟩ ]

/-- Exact constant shift `+(3/2)(∑ λ²)` added to `V_e` so the effective target has ZERO constant shift! -/
def DimerGadget.selfShift {N : ℕ} : DimerGadget N → ℝ
  | .posSub _ _ _ lam mu => (3 / 2 : ℝ) * (lam ^ 2 + mu ^ 2)
  | .negSub _ _ _ lam mu => (3 / 2 : ℝ) * (lam ^ 2 + mu ^ 2)
  | .fork _ _ _ _ _ _ lam₀ lam₁ mu => (3 / 2 : ℝ) * (lam₀ ^ 2 + lam₁ ^ 2 + mu ^ 2)
  | .crossing _ _ _ _ _ _ _ _ _ _ c₀ c₁ c₂ c₃ => (3 / 2 : ℝ) * (c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2)

/-- Target simulated edges on `Fin N` for gadget `g`! -/
def DimerGadget.targetEdges {N : ℕ} : DimerGadget N → List (SignedHeisEdge N)
  | .posSub u v huv lam mu => [ ⟨u, v, huv, lam * mu⟩ ]
  | .negSub u v huv lam mu => [ ⟨u, v, huv, -(lam * mu)⟩ ]
  | .fork i₀ i₁ q _ h0k h1k lam₀ lam₁ mu =>
      [ ⟨i₀, q, h0k, lam₀ * mu⟩, ⟨i₁, q, h1k, lam₁ * mu⟩ ]
  | .crossing q₀ q₁ q₂ q₃ _ _ h03 h12 _ _ c₀ c₁ c₂ c₃ =>
      [ ⟨q₀, q₃, h03, c₀ * c₃⟩, ⟨q₁, q₂, h12, c₁ * c₂⟩ ]

/-- Lift an edge on `Fin N` to `Fin (N + 2 * M)` via `origEmb`. -/
def SignedHeisEdge.liftOrig {N M : ℕ} (e : SignedHeisEdge N) : SignedHeisEdge (N + 2 * M) where
  u := origEmb N (2 * M) e.u
  v := origEmb N (2 * M) e.v
  hne := fun h => e.hne (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this))
  w := e.w

lemma heisenberg_liftOrig_eq_embedOp {N M : ℕ} {u v : Fin N} (huv : u ≠ v) :
    heisenberg (N + 2 * M) (origEmb N (2 * M) u) (origEmb N (2 * M) v) =
    embedOp (origEmb N (2 * M)) (heisenberg N u v) := by
  have huv' : origEmb N (2 * M) u ≠ origEmb N (2 * M) v :=
    fun h => huv (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this))
  rw [heisenberg_eq_two_swap_sub_one _ huv', heisenberg_eq_two_swap_sub_one _ huv,
      embedOp_sub, embedOp_smul, embedOp_one]
  congr 2
  ext r c
  simp only [swapOp, embedOp, Matrix.of_apply]
  by_cases hcond : sameOutside (origEmb N (2 * M)) r c
  · simp only [hcond, ↓reduceIte]
    rw [origEmb_eq_outside_iff] at hcond
    have hiff : (r = bitSwap (N + 2 * M) (origEmb N (2 * M) u) (origEmb N (2 * M) v) c) ↔
        (extractBits (origEmb N (2 * M)) r = bitSwap N u v (extractBits (origEmb N (2 * M)) c)) := by
      constructor <;> intro h
      · apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j
        by_cases hj : j < N
        · rw [extractBits_origEmb, testBit_bitSwap, extractBits_origEmb]
          have hr := congrArg (fun x : Fin (2 ^ (N + 2 * M)) => x.val.testBit j) h
          rw [testBit_bitSwap] at hr
          have h1 : (r.val % 2 ^ N).testBit j = r.val.testBit j := by
            rw [Nat.testBit_mod_two_pow]; simp [hj]
          have h2 : (c.val % 2 ^ N).testBit j = c.val.testBit j := by
            rw [Nat.testBit_mod_two_pow]; simp [hj]
          have h3 : (c.val % 2 ^ N).testBit u.val = c.val.testBit u.val := by
            rw [Nat.testBit_mod_two_pow]; simp [u.isLt]
          have h4 : (c.val % 2 ^ N).testBit v.val = c.val.testBit v.val := by
            rw [Nat.testBit_mod_two_pow]; simp [v.isLt]
          simp only [origEmb_val] at hr
          rw [h1, h2, h3, h4]; exact hr
        · rw [testBit_lt_two_pow (extractBits _ r).isLt (by omega),
              testBit_lt_two_pow (bitSwap N u v _).isLt (by omega)]
      · apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j
        rw [testBit_bitSwap]; simp only [origEmb_val]
        by_cases hj : j < N
        · have heq := congrArg (fun x : Fin (2 ^ N) => x.val.testBit j) h
          rw [extractBits_origEmb, testBit_bitSwap, extractBits_origEmb] at heq
          have h1 : (r.val % 2 ^ N).testBit j = r.val.testBit j := by
            rw [Nat.testBit_mod_two_pow]; simp [hj]
          have h2 : (c.val % 2 ^ N).testBit j = c.val.testBit j := by
            rw [Nat.testBit_mod_two_pow]; simp [hj]
          have h3 : (c.val % 2 ^ N).testBit u.val = c.val.testBit u.val := by
            rw [Nat.testBit_mod_two_pow]; simp [u.isLt]
          have h4 : (c.val % 2 ^ N).testBit v.val = c.val.testBit v.val := by
            rw [Nat.testBit_mod_two_pow]; simp [v.isLt]
          rwa [h1, h2, h3, h4] at heq
        · have hne1 : j ≠ u.val := by omega
          have hne2 : j ≠ v.val := by omega
          simp only [hne1, hne2, ↓reduceIte]
          obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (by omega : N ≤ j)
          have ha := Nat.testBit_div_two_pow (x := r.val) (i := j') (n := N)
          have hb := Nat.testBit_div_two_pow (x := c.val) (i := j') (n := N)
          rw [show N + j' = j' + N from Nat.add_comm _ _, ← ha, ← hb, hcond]
    simp [hiff]
  · simp only [hcond, ↓reduceIte]
    have hne : r ≠ bitSwap (N + 2 * M) (origEmb N (2 * M) u) (origEmb N (2 * M) v) c := by
      intro heq; apply hcond; rw [origEmb_eq_outside_iff]
      apply Nat.eq_of_testBit_eq; intro j
      have ha := Nat.testBit_div_two_pow (x := r.val) (i := j) (n := N)
      have hb := Nat.testBit_div_two_pow (x := c.val) (i := j) (n := N)
      rw [ha, hb, heq, testBit_bitSwap]
      simp only [origEmb_val]
      have h1 : j + N ≠ u.val := by omega
      have h2 : j + N ≠ v.val := by omega
      simp [h1, h2]
    simp [hne]

/-- Helper: edge list matrix on `N` qubits. -/
def edgeListMat {N : ℕ} (es : List (SignedHeisEdge N)) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  (es.map fun e => (e.w : ℂ) • heisenberg N e.u e.v).sum

lemma edgeListMat_append {N : ℕ} (l₁ l₂ : List (SignedHeisEdge N)) :
    edgeListMat (l₁ ++ l₂) = edgeListMat l₁ + edgeListMat l₂ := by
  simp [edgeListMat, List.map_append, List.sum_append]

lemma edgeListMat_liftOrig {N M : ℕ} (es : List (SignedHeisEdge N)) :
    edgeListMat (es.map (SignedHeisEdge.liftOrig (M := M))) =
    embedOp (origEmb N (2 * M)) (edgeListMat es) := by
  induction es with
  | nil => simp [edgeListMat, embedOp_zero]
  | cons e tl ih =>
      simp only [edgeListMat, List.map_cons, List.sum_cons, embedOp_add, embedOp_smul] at ih ⊢
      rw [ih, show (e.liftOrig (M := M)).w = e.w from rfl,
          show (e.liftOrig (M := M)).u = origEmb N (2 * M) e.u from rfl,
          show (e.liftOrig (M := M)).v = origEmb N (2 * M) e.v from rfl,
          heisenberg_liftOrig_eq_embedOp e.hne]

/-- Parallel `V_m` Hamiltonian for `gs : Fin M → DimerGadget N`. -/
def parallelDimerVmHam {N M : ℕ} (gs : Fin M → DimerGadget N) : SignedHeisHam (N + 2 * M) where
  const := 0
  edges := (List.finRange M).flatMap fun k => (gs k).vmEdges k

/-- Parallel `V_e` Hamiltonian for `H_keep` + `gs : Fin M → DimerGadget N`. -/
def parallelDimerVeHam {N M : ℕ} (H_keep : SignedHeisHam N) (gs : Fin M → DimerGadget N) :
    SignedHeisHam (N + 2 * M) where
  const := H_keep.const + ∑ k : Fin M, (gs k).selfShift
  edges := (H_keep.edges ++ (List.finRange M).flatMap fun k => (gs k).veEdges).map
    (SignedHeisEdge.liftOrig (M := M))

/-- Target Hamiltonian `H_keep + ∑_k (gs k).targetEdges` on `Fin N`. -/
def parallelDimerTargetHam {N M : ℕ} (H_keep : SignedHeisHam N) (gs : Fin M → DimerGadget N) :
    SignedHeisHam N where
  const := H_keep.const
  edges := H_keep.edges ++ (List.finRange M).flatMap fun k => (gs k).targetEdges

lemma edgeListMat_flatMap_finRange {N M : ℕ} (f : Fin M → List (SignedHeisEdge N)) :
    edgeListMat ((List.finRange M).flatMap f) = ∑ k : Fin M, edgeListMat (f k) := by
  have hgen : ∀ l : List (Fin M), edgeListMat (l.flatMap f) = (l.map fun k => edgeListMat (f k)).sum := by
    intro l; induction l with
    | nil => simp [edgeListMat]
    | cons a tl ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, edgeListMat_append, ih]
  rw [hgen (List.finRange M), ← List.sum_ofFn]
  congr 1; apply List.ext_getElem (by simp)
  intro i hi _; simp [List.getElem_ofFn]

/-- Single-gadget `V_m^{(k)}` properties:
    1. `P_k V_m^{(k)} P_k = 0`,
    2. `H0inv * (V_m^{(k)} * W) = (1/2) • (V_m^{(k)} * W)`,
    3. `V_m^{(k)}` commutes with `P_{k'}` for all `k' ≠ k`! -/
lemma dimerGadget_single_props {N M : ℕ} (k : Fin M) (g : DimerGadget N) :
    let W := dimerEnc N M
    let Pk := singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k)
    let Qk := tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k)
    let Vmk := edgeListMat (g.vmEdges k)
    let Vek := embedOp (origEmb N (2 * M)) (edgeListMat g.veEdges)
    Pk * Vmk * Pk = 0 ∧
    hermFun (dimerH0_isHermitian N M) (fun x => if x < 1 / 2 then 0 else x⁻¹) * (Vmk * W) =
      ((2 : ℂ)⁻¹) • (Vmk * W) ∧
    (∀ k' : Fin M, k' ≠ k →
      singletProj (N + 2 * M) (dimerA N M k') (dimerB N M k') * Vmk =
      Vmk * singletProj (N + 2 * M) (dimerA N M k') (dimerB N M k')) ∧
    Pk * Vek * Pk - Pk * Vmk * (((2 : ℂ)⁻¹) • Qk) * Vmk * Pk =
      (-(g.selfShift : ℂ)) • Pk + embedOp (origEmb N (2 * M)) (edgeListMat g.targetEdges) * Pk := by
  intro W Pk Qk Vmk Vek
  have hcomm_a : ∀ (u : Fin N) (k' : Fin M), k' ≠ k →
      singletProj (N + 2 * M) (dimerA N M k') (dimerB N M k') *
        heisenberg (N + 2 * M) (origEmb N (2 * M) u) (dimerA N M k) =
      heisenberg (N + 2 * M) (origEmb N (2 * M) u) (dimerA N M k) *
        singletProj (N + 2 * M) (dimerA N M k') (dimerB N M k') := fun u k' hkk' =>
    singletProj_comm_heisenberg_disjoint (origEmb_ne_dimerA N M u k)
      (origEmb_ne_dimerA N M u k') (origEmb_ne_dimerB N M u k')
      (dimerA_ne_dimerA hkk'.symm) (dimerA_ne_dimerB' k k')
  have hcomm_b : ∀ (u : Fin N) (k' : Fin M), k' ≠ k →
      singletProj (N + 2 * M) (dimerA N M k') (dimerB N M k') *
        heisenberg (N + 2 * M) (origEmb N (2 * M) u) (dimerB N M k) =
      heisenberg (N + 2 * M) (origEmb N (2 * M) u) (dimerB N M k) *
        singletProj (N + 2 * M) (dimerA N M k') (dimerB N M k') := fun u k' hkk' =>
    singletProj_comm_heisenberg_disjoint (origEmb_ne_dimerB N M u k)
      (origEmb_ne_dimerA N M u k') (origEmb_ne_dimerB N M u k')
      (dimerA_ne_dimerB' k' k).symm (dimerB_ne_dimerB hkk'.symm)
  cases g with
  | posSub u v huv lam mu =>
      have hVmk : Vmk = (lam : ℂ) • heisenberg (N + 2 * M) (origEmb N (2 * M) u) (dimerA N M k) +
          (mu : ℂ) • heisenberg (N + 2 * M) (origEmb N (2 * M) v) (dimerB N M k) := by
        simp [Vmk, DimerGadget.vmEdges, edgeListMat]
      have hVek : Vek = 0 := by simp [Vek, DimerGadget.veEdges, edgeListMat, embedOp_zero]
      have hTgt : embedOp (origEmb N (2 * M)) (edgeListMat (DimerGadget.posSub u v huv lam mu).targetEdges) =
          ((lam * mu : ℝ) : ℂ) • heisenberg (N + 2 * M) (origEmb N (2 * M) u) (origEmb N (2 * M) v) := by
        simp only [DimerGadget.targetEdges, edgeListMat, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, embedOp_smul, heisenberg_liftOrig_eq_embedOp huv]
      have huv' : origEmb N (2 * M) u ≠ origEmb N (2 * M) v :=
        fun h => huv (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this))
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hVmk]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Pk,
          singlet_heis_diag_zero_any_n (origEmb_ne_dimerA N M u k) (origEmb_ne_dimerB N M u k) (dimerA_ne_dimerB N M k),
          singlet_heis_diag_zero_b_any_n (origEmb_ne_dimerA N M v k) (origEmb_ne_dimerB N M v k) (dimerA_ne_dimerB N M k),
          smul_zero, add_zero]
      · rw [hVmk, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_add,
            Matrix.mul_smul, Matrix.mul_smul, dimerH0_inv_mul_single_heis_a, dimerH0_inv_mul_single_heis_b,
            smul_add, smul_comm ((lam : ℂ)), smul_comm ((mu : ℂ))]
      · intro k' hk'; rw [hVmk, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.smul_mul, hcomm_a u k' hk', hcomm_b v k' hk']
      · rw [hVek, hVmk, hTgt, Matrix.mul_zero, Matrix.zero_mul, zero_sub]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Pk, Qk,
          singlet_heis_self_any_n (origEmb_ne_dimerA N M u k) (origEmb_ne_dimerB N M u k) (dimerA_ne_dimerB N M k),
          singlet_heis_self_b_any_n (origEmb_ne_dimerA N M v k) (origEmb_ne_dimerB N M v k) (dimerA_ne_dimerB N M k),
          singlet_heis_opp_cross_any_n huv' (origEmb_ne_dimerA N M u k) (origEmb_ne_dimerB N M u k)
            (origEmb_ne_dimerA N M v k) (origEmb_ne_dimerB N M v k) (dimerA_ne_dimerB N M k),
          singlet_heis_opp_cross_rev_any_n huv' (origEmb_ne_dimerA N M u k) (origEmb_ne_dimerB N M u k)
            (origEmb_ne_dimerA N M v k) (origEmb_ne_dimerB N M v k) (dimerA_ne_dimerB N M k)]
        dsimp only [DimerGadget.selfShift]
        ext r c; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  | negSub u v huv lam mu =>
      have hVmk : Vmk = (lam : ℂ) • heisenberg (N + 2 * M) (origEmb N (2 * M) u) (dimerA N M k) +
          (mu : ℂ) • heisenberg (N + 2 * M) (origEmb N (2 * M) v) (dimerA N M k) := by
        simp [Vmk, DimerGadget.vmEdges, edgeListMat]
      have hVek : Vek = 0 := by simp [Vek, DimerGadget.veEdges, edgeListMat, embedOp_zero]
      have hTgt : embedOp (origEmb N (2 * M)) (edgeListMat (DimerGadget.negSub u v huv lam mu).targetEdges) =
          ((-(lam * mu) : ℝ) : ℂ) • heisenberg (N + 2 * M) (origEmb N (2 * M) u) (origEmb N (2 * M) v) := by
        simp only [DimerGadget.targetEdges, edgeListMat, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, embedOp_smul, heisenberg_liftOrig_eq_embedOp huv]
      have huv' : origEmb N (2 * M) u ≠ origEmb N (2 * M) v :=
        fun h => huv (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this))
      have hsym : heisenberg (N + 2 * M) (origEmb N (2 * M) v) (origEmb N (2 * M) u) =
          heisenberg (N + 2 * M) (origEmb N (2 * M) u) (origEmb N (2 * M) v) := by
        rw [heisenberg_eq_two_swap_sub_one _ huv'.symm, heisenberg_eq_two_swap_sub_one _ huv', swapOp_symm]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hVmk]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Pk,
          singlet_heis_diag_zero_any_n (origEmb_ne_dimerA N M u k) (origEmb_ne_dimerB N M u k) (dimerA_ne_dimerB N M k),
          singlet_heis_diag_zero_any_n (origEmb_ne_dimerA N M v k) (origEmb_ne_dimerB N M v k) (dimerA_ne_dimerB N M k),
          smul_zero, add_zero]
      · rw [hVmk, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_add,
            Matrix.mul_smul, Matrix.mul_smul, dimerH0_inv_mul_single_heis_a, dimerH0_inv_mul_single_heis_a,
            smul_add, smul_comm ((lam : ℂ)), smul_comm ((mu : ℂ))]
      · intro k' hk'; rw [hVmk, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.smul_mul, hcomm_a u k' hk', hcomm_a v k' hk']
      · rw [hVek, hVmk, hTgt, Matrix.mul_zero, Matrix.zero_mul, zero_sub]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Pk, Qk,
          singlet_heis_self_any_n (origEmb_ne_dimerA N M u k) (origEmb_ne_dimerB N M u k) (dimerA_ne_dimerB N M k),
          singlet_heis_self_any_n (origEmb_ne_dimerA N M v k) (origEmb_ne_dimerB N M v k) (dimerA_ne_dimerB N M k),
          singlet_heis_same_cross_any_n huv' (origEmb_ne_dimerA N M u k) (origEmb_ne_dimerB N M u k)
            (origEmb_ne_dimerA N M v k) (origEmb_ne_dimerB N M v k) (dimerA_ne_dimerB N M k),
          singlet_heis_same_cross_any_n huv'.symm (origEmb_ne_dimerA N M v k) (origEmb_ne_dimerB N M v k)
            (origEmb_ne_dimerA N M u k) (origEmb_ne_dimerB N M u k) (dimerA_ne_dimerB N M k), hsym]
        dsimp only [DimerGadget.selfShift]
        ext r c; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  | fork i₀ i₁ q h01 h0k h1k lam₀ lam₁ mu =>
      have h01' : origEmb N (2 * M) i₀ ≠ origEmb N (2 * M) i₁ :=
        fun h => h01 (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this))
      have h0k' : origEmb N (2 * M) i₀ ≠ origEmb N (2 * M) q :=
        fun h => h0k (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this))
      have h1k' : origEmb N (2 * M) i₁ ≠ origEmb N (2 * M) q :=
        fun h => h1k (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this))
      have hVmk : Vmk = (lam₀ : ℂ) • heisenberg (N + 2 * M) (origEmb N (2 * M) i₀) (dimerA N M k) +
          (lam₁ : ℂ) • heisenberg (N + 2 * M) (origEmb N (2 * M) i₁) (dimerA N M k) +
          (mu : ℂ) • heisenberg (N + 2 * M) (origEmb N (2 * M) q) (dimerB N M k) := by
        simp [Vmk, DimerGadget.vmEdges, edgeListMat, add_assoc]
      have hVek : Vek = ((lam₀ : ℂ) * (lam₁ : ℂ)) •
          heisenberg (N + 2 * M) (origEmb N (2 * M) i₀) (origEmb N (2 * M) i₁) := by
        simp only [Vek, DimerGadget.veEdges, edgeListMat, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, embedOp_smul, heisenberg_liftOrig_eq_embedOp h01, Complex.ofReal_mul]
      have hTgt : embedOp (origEmb N (2 * M)) (edgeListMat (DimerGadget.fork i₀ i₁ q h01 h0k h1k lam₀ lam₁ mu).targetEdges) =
          ((lam₀ : ℂ) * (mu : ℂ)) • heisenberg (N + 2 * M) (origEmb N (2 * M) i₀) (origEmb N (2 * M) q) +
          ((lam₁ : ℂ) * (mu : ℂ)) • heisenberg (N + 2 * M) (origEmb N (2 * M) i₁) (origEmb N (2 * M) q) := by
        simp only [DimerGadget.targetEdges, edgeListMat, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, embedOp_add, embedOp_smul,
          heisenberg_liftOrig_eq_embedOp h0k, heisenberg_liftOrig_eq_embedOp h1k, Complex.ofReal_mul]
      have hpm := pm_fork_gadget_any_n h01' h0k' h1k'
        (origEmb_ne_dimerA N M i₀ k) (origEmb_ne_dimerB N M i₀ k)
        (origEmb_ne_dimerA N M i₁ k) (origEmb_ne_dimerB N M i₁ k)
        (origEmb_ne_dimerA N M q k) (origEmb_ne_dimerB N M q k)
        (dimerA_ne_dimerB N M k) (lam₀ : ℂ) (lam₁ : ℂ) (mu : ℂ)
      refine ⟨by rw [hVmk]; exact hpm.1, ?_, ?_, ?_⟩
      · rw [hVmk, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
            dimerH0_inv_mul_single_heis_a, dimerH0_inv_mul_single_heis_a, dimerH0_inv_mul_single_heis_b,
            smul_add, smul_add, smul_comm ((lam₀ : ℂ)), smul_comm ((lam₁ : ℂ)), smul_comm ((mu : ℂ))]
      · intro k' hk'
        rw [hVmk, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
            Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
            hcomm_a i₀ k' hk', hcomm_a i₁ k' hk', hcomm_b q k' hk']
      · rw [hVek, hVmk, hTgt, hpm.2]
        dsimp only [DimerGadget.selfShift]
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
        ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  | crossing q₀ q₁ q₂ q₃ h01 h02 h03 h12 h13 h23 c₀ c₁ c₂ c₃ =>
      have h01' : origEmb N (2 * M) q₀ ≠ origEmb N (2 * M) q₁ := fun h => h01 (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this))
      have h02' : origEmb N (2 * M) q₀ ≠ origEmb N (2 * M) q₂ := fun h => h02 (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this))
      have h03' : origEmb N (2 * M) q₀ ≠ origEmb N (2 * M) q₃ := fun h => h03 (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this))
      have h12' : origEmb N (2 * M) q₁ ≠ origEmb N (2 * M) q₂ := fun h => h12 (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this))
      have h13' : origEmb N (2 * M) q₁ ≠ origEmb N (2 * M) q₃ := fun h => h13 (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this))
      have h23' : origEmb N (2 * M) q₂ ≠ origEmb N (2 * M) q₃ := fun h => h23 (Fin.ext (by have := congrArg Fin.val h; simpa [origEmb_val] using this))
      have hVmk : Vmk = (c₀ : ℂ) • heisenberg (N + 2 * M) (origEmb N (2 * M) q₀) (dimerA N M k) +
          (c₁ : ℂ) • heisenberg (N + 2 * M) (origEmb N (2 * M) q₁) (dimerA N M k) +
          (c₂ : ℂ) • heisenberg (N + 2 * M) (origEmb N (2 * M) q₂) (dimerB N M k) +
          (c₃ : ℂ) • heisenberg (N + 2 * M) (origEmb N (2 * M) q₃) (dimerB N M k) := by
        simp [Vmk, DimerGadget.vmEdges, edgeListMat, add_assoc]
      have hVek : Vek = ((c₀ : ℂ) * (c₁ : ℂ)) • heisenberg (N + 2 * M) (origEmb N (2 * M) q₀) (origEmb N (2 * M) q₁) +
          ((c₂ : ℂ) * (c₃ : ℂ)) • heisenberg (N + 2 * M) (origEmb N (2 * M) q₂) (origEmb N (2 * M) q₃) -
          ((c₀ : ℂ) * (c₂ : ℂ)) • heisenberg (N + 2 * M) (origEmb N (2 * M) q₀) (origEmb N (2 * M) q₂) -
          ((c₁ : ℂ) * (c₃ : ℂ)) • heisenberg (N + 2 * M) (origEmb N (2 * M) q₁) (origEmb N (2 * M) q₃) := by
        simp only [Vek, DimerGadget.veEdges, edgeListMat, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, embedOp_add, embedOp_smul,
          heisenberg_liftOrig_eq_embedOp h01, heisenberg_liftOrig_eq_embedOp h23,
          heisenberg_liftOrig_eq_embedOp h02, heisenberg_liftOrig_eq_embedOp h13]
        ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      have hTgt : embedOp (origEmb N (2 * M)) (edgeListMat (DimerGadget.crossing q₀ q₁ q₂ q₃ h01 h02 h03 h12 h13 h23 c₀ c₁ c₂ c₃).targetEdges) =
          ((c₀ : ℂ) * (c₃ : ℂ)) • heisenberg (N + 2 * M) (origEmb N (2 * M) q₀) (origEmb N (2 * M) q₃) +
          ((c₁ : ℂ) * (c₂ : ℂ)) • heisenberg (N + 2 * M) (origEmb N (2 * M) q₁) (origEmb N (2 * M) q₂) := by
        simp only [DimerGadget.targetEdges, edgeListMat, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, embedOp_add, embedOp_smul,
          heisenberg_liftOrig_eq_embedOp h03, heisenberg_liftOrig_eq_embedOp h12, Complex.ofReal_mul]
      have hpm := pm_crossing_gadget_any_n h01' h02' h03' h12' h13' h23'
        (origEmb_ne_dimerA N M q₀ k) (origEmb_ne_dimerB N M q₀ k)
        (origEmb_ne_dimerA N M q₁ k) (origEmb_ne_dimerB N M q₁ k)
        (origEmb_ne_dimerA N M q₂ k) (origEmb_ne_dimerB N M q₂ k)
        (origEmb_ne_dimerA N M q₃ k) (origEmb_ne_dimerB N M q₃ k)
        (dimerA_ne_dimerB N M k) (c₀ : ℂ) (c₁ : ℂ) (c₂ : ℂ) (c₃ : ℂ)
      refine ⟨by rw [hVmk]; exact hpm.1, ?_, ?_, ?_⟩
      · rw [hVmk, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
            Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
            Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
            dimerH0_inv_mul_single_heis_a, dimerH0_inv_mul_single_heis_a,
            dimerH0_inv_mul_single_heis_b, dimerH0_inv_mul_single_heis_b,
            smul_add, smul_add, smul_add,
            smul_comm ((c₀ : ℂ)), smul_comm ((c₁ : ℂ)), smul_comm ((c₂ : ℂ)), smul_comm ((c₃ : ℂ))]
      · intro k' hk'
        rw [hVmk, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
            Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
            hcomm_a q₀ k' hk', hcomm_a q₁ k' hk', hcomm_b q₂ k' hk', hcomm_b q₃ k' hk']
      · rw [hVek, hVmk, hTgt, hpm.2]
        dsimp only [DimerGadget.selfShift]
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
        ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring

/-- **Exact Parallel Singlet-Dimer First-Order Vanishing & Second-Order Effective Hamiltonian**:
    `Wᴴ V_m W = 0` AND `Wᴴ (V_e - V_m H_0^{-1} V_m) W = (parallelDimerTargetHam H_keep gs).toMatrix`! -/
theorem parallel_dimer_effective_eq {N M : ℕ}
    (H_keep : SignedHeisHam N) (gs : Fin M → DimerGadget N) :
    let W := dimerEnc N M
    let Vm := (parallelDimerVmHam gs).toMatrix
    let Ve := (parallelDimerVeHam H_keep gs).toMatrix
    let H0inv := hermFun (dimerH0_isHermitian N M) (fun x => if x < 1 / 2 then 0 else x⁻¹)
    Wᴴ * Vm * W = 0 ∧
    Wᴴ * (Ve - Vm * H0inv * Vm) * W = (parallelDimerTargetHam H_keep gs).toMatrix := by
  intro W Vm Ve H0inv
  have hVm_sum : Vm = ∑ k : Fin M, edgeListMat ((gs k).vmEdges k) := by
    dsimp only [Vm, parallelDimerVmHam, SignedHeisHam.toMatrix]
    simp only [Complex.ofReal_zero, zero_smul, zero_add]
    exact edgeListMat_flatMap_finRange (fun k => (gs k).vmEdges k)
  have hVe_eq : Ve = ((H_keep.const + ∑ k : Fin M, (gs k).selfShift : ℝ) : ℂ) • 1 +
      embedOp (origEmb N (2 * M)) (edgeListMat H_keep.edges) +
      ∑ k : Fin M, embedOp (origEmb N (2 * M)) (edgeListMat (gs k).veEdges) := by
    dsimp only [Ve, parallelDimerVeHam, SignedHeisHam.toMatrix]
    change _ + edgeListMat _ = _
    rw [edgeListMat_liftOrig, edgeListMat_append, embedOp_add, edgeListMat_flatMap_finRange]
    have hsum : embedOp (origEmb N (2 * M)) (∑ k : Fin M, edgeListMat (gs k).veEdges) =
        ∑ k : Fin M, embedOp (origEmb N (2 * M)) (edgeListMat (gs k).veEdges) := by
      have hgen : ∀ (s : Finset (Fin M)) (f : Fin M → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ),
          embedOp (origEmb N (2 * M)) (∑ k ∈ s, f k) = ∑ k ∈ s, embedOp (origEmb N (2 * M)) (f k) := by
        intro s f; classical
        induction s using Finset.induction_on with
        | empty => simp [embedOp_zero]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, embedOp_add, ih]
      exact hgen Finset.univ _
    rw [hsum, add_assoc]
  constructor
  · -- Part 1: `Wᴴ V_m W = 0`!
    rw [hVm_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 := (dimerGadget_single_props k (gs k)).1
    calc Wᴴ * edgeListMat ((gs k).vmEdges k) * W
        = (Wᴴ * singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k)) *
            edgeListMat ((gs k).vmEdges k) *
            (singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) * W) := by
              rw [dimerEncH_mul_singletProj, singletProj_mul_dimerEnc]
      _ = Wᴴ * (singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) *
            edgeListMat ((gs k).vmEdges k) *
            singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k)) * W := by
              simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]
  · -- Part 2: `Wᴴ (V_e - V_m H0inv V_m) W = (parallelDimerTargetHam H_keep gs).toMatrix`!
    have hcross : ∀ k k' : Fin M, k ≠ k' →
        Wᴴ * edgeListMat ((gs k).vmEdges k) * (H0inv * (edgeListMat ((gs k').vmEdges k') * W)) = 0 := by
      intro k k' hkk'
      rw [(dimerGadget_single_props k' (gs k')).2.1, Matrix.mul_smul]
      have h0 : Wᴴ * edgeListMat ((gs k).vmEdges k) * (edgeListMat ((gs k').vmEdges k') * W) = 0 := by
        calc Wᴴ * edgeListMat ((gs k).vmEdges k) * (edgeListMat ((gs k').vmEdges k') * W)
            = (Wᴴ * singletProj (N + 2 * M) (dimerA N M k') (dimerB N M k')) *
                edgeListMat ((gs k).vmEdges k) *
                (edgeListMat ((gs k').vmEdges k') * (singletProj (N + 2 * M) (dimerA N M k') (dimerB N M k') * W)) := by
                  rw [dimerEncH_mul_singletProj, singletProj_mul_dimerEnc]
          _ = Wᴴ * (singletProj (N + 2 * M) (dimerA N M k') (dimerB N M k') * edgeListMat ((gs k).vmEdges k)) *
                (edgeListMat ((gs k').vmEdges k') * singletProj (N + 2 * M) (dimerA N M k') (dimerB N M k') * W) := by
                  simp only [Matrix.mul_assoc]
          _ = Wᴴ * (edgeListMat ((gs k).vmEdges k) * singletProj (N + 2 * M) (dimerA N M k') (dimerB N M k')) *
                (edgeListMat ((gs k').vmEdges k') * singletProj (N + 2 * M) (dimerA N M k') (dimerB N M k') * W) := by
                  rw [(dimerGadget_single_props k (gs k)).2.2.1 k' hkk'.symm]
          _ = Wᴴ * edgeListMat ((gs k).vmEdges k) *
                (singletProj (N + 2 * M) (dimerA N M k') (dimerB N M k') *
                 edgeListMat ((gs k').vmEdges k') *
                 singletProj (N + 2 * M) (dimerA N M k') (dimerB N M k')) * W := by
                  simp only [Matrix.mul_assoc]
          _ = 0 := by rw [(dimerGadget_single_props k' (gs k')).1, Matrix.mul_zero, Matrix.zero_mul]
      rw [h0, smul_zero]
    have hquad : Wᴴ * (Vm * H0inv * Vm) * W =
        ∑ k : Fin M, Wᴴ * (singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) *
          edgeListMat ((gs k).vmEdges k) *
          (((2 : ℂ)⁻¹) • tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k)) *
          edgeListMat ((gs k).vmEdges k) *
          singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k)) * W := by
      have h1 : Wᴴ * (Vm * H0inv * Vm) * W =
          ∑ k : Fin M, ∑ k' : Fin M,
            Wᴴ * edgeListMat ((gs k).vmEdges k) * (H0inv * (edgeListMat ((gs k').vmEdges k') * W)) := by
        rw [hVm_sum]
        have hstep1 : (∑ k : Fin M, edgeListMat ((gs k).vmEdges k)) * H0inv *
            (∑ k' : Fin M, edgeListMat ((gs k').vmEdges k')) * W =
            ∑ k : Fin M, ∑ k' : Fin M,
              edgeListMat ((gs k).vmEdges k) * (H0inv * (edgeListMat ((gs k').vmEdges k') * W)) := by
          rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_assoc (edgeListMat ((gs k).vmEdges k) * H0inv), Matrix.sum_mul, Matrix.mul_sum]
          refine Finset.sum_congr rfl fun k' _ => ?_
          simp only [Matrix.mul_assoc]
        rw [Matrix.mul_assoc Wᴴ, hstep1, Matrix.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        simp only [Matrix.mul_assoc]
      rw [h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · rw [(dimerGadget_single_props k (gs k)).2.1, Matrix.mul_smul]
        have hQ : tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) *
            (edgeListMat ((gs k).vmEdges k) * W) = edgeListMat ((gs k).vmEdges k) * W := by
          have hP0 : singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) *
              (edgeListMat ((gs k).vmEdges k) * W) = 0 := by
            dsimp only [W]
            rw [← singletProj_mul_dimerEnc N M k, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
                (dimerGadget_single_props k (gs k)).1, Matrix.zero_mul]
          have hQe : tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) =
              1 - singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) :=
            eq_sub_of_add_eq' (singletProj_add_tripletProj _ _ _)
          rw [hQe, Matrix.sub_mul, Matrix.one_mul, hP0, sub_zero]
        calc ((2 : ℂ)⁻¹) • (Wᴴ * edgeListMat ((gs k).vmEdges k) * (edgeListMat ((gs k).vmEdges k) * W))
            = ((2 : ℂ)⁻¹) • ((Wᴴ * singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k)) *
                edgeListMat ((gs k).vmEdges k) *
                (tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) *
                  (edgeListMat ((gs k).vmEdges k) *
                    (singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) * W)))) := by
                rw [dimerEncH_mul_singletProj, singletProj_mul_dimerEnc, hQ]
          _ = Wᴴ * (singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) *
                edgeListMat ((gs k).vmEdges k) *
                (((2 : ℂ)⁻¹) • tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k)) *
                edgeListMat ((gs k).vmEdges k) *
                singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k)) * W := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      · intro k' _ hk'; exact hcross k k' hk'.symm
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [Matrix.mul_sub, Matrix.sub_mul, hquad, hVe_eq]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, dimerEnc_isometry,
        dimerEncH_embedOp_origEmb_dimerEnc, Matrix.mul_sum, Matrix.sum_mul]
    have hcomb : (∑ k : Fin M, Wᴴ * embedOp (origEmb N (2 * M)) (edgeListMat (gs k).veEdges) * W) -
        (∑ k : Fin M, Wᴴ * (singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) *
          edgeListMat ((gs k).vmEdges k) *
          (((2 : ℂ)⁻¹) • tripletProj (N + 2 * M) (dimerA N M k) (dimerB N M k)) *
          edgeListMat ((gs k).vmEdges k) *
          singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k)) * W) =
        ∑ k : Fin M, ((-(gs k).selfShift : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) +
          edgeListMat (gs k).targetEdges) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hVe_k : Wᴴ * embedOp (origEmb N (2 * M)) (edgeListMat (gs k).veEdges) * W =
          Wᴴ * (singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) *
            embedOp (origEmb N (2 * M)) (edgeListMat (gs k).veEdges) *
            singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k)) * W := by
        calc Wᴴ * embedOp (origEmb N (2 * M)) (edgeListMat (gs k).veEdges) * W
            = (Wᴴ * singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k)) *
                embedOp (origEmb N (2 * M)) (edgeListMat (gs k).veEdges) *
                (singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) * W) := by
                  rw [dimerEncH_mul_singletProj, singletProj_mul_dimerEnc]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hVe_k, ← Matrix.sub_mul, ← Matrix.mul_sub, (dimerGadget_single_props k (gs k)).2.2.2,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hWPW : Wᴴ * singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k) * W = 1 := by
        rw [Matrix.mul_assoc, singletProj_mul_dimerEnc, dimerEnc_isometry]
      have hWTgt : Wᴴ * (embedOp (origEmb N (2 * M)) (edgeListMat (gs k).targetEdges) *
            singletProj (N + 2 * M) (dimerA N M k) (dimerB N M k)) * W =
          edgeListMat (gs k).targetEdges := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, singletProj_mul_dimerEnc, ← Matrix.mul_assoc,
            dimerEncH_embedOp_origEmb_dimerEnc]
      rw [hWPW, hWTgt]
    rw [add_sub_assoc, hcomb, Finset.sum_add_distrib]
    dsimp only [parallelDimerTargetHam, SignedHeisHam.toMatrix]
    change _ = (H_keep.const : ℂ) • 1 + edgeListMat _
    rw [edgeListMat_append, edgeListMat_flatMap_finRange]
    have hconst_cancel : (((H_keep.const + ∑ k : Fin M, (gs k).selfShift : ℝ) : ℂ) •
        (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)) +
        ∑ k : Fin M, ((-(gs k).selfShift : ℂ) • (1 : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)) =
        (H_keep.const : ℂ) • 1 := by
      rw [← Finset.sum_smul, ← add_smul]
      congr 1
      push_cast; rw [Finset.sum_neg_distrib]; ring
    calc (((H_keep.const + ∑ k : Fin M, (gs k).selfShift : ℝ) : ℂ) • 1 + edgeListMat H_keep.edges) +
          ((∑ k : Fin M, (-(gs k).selfShift : ℂ) • 1) + ∑ k : Fin M, edgeListMat (gs k).targetEdges)
        = ((((H_keep.const + ∑ k : Fin M, (gs k).selfShift : ℝ) : ℂ) • 1 +
            ∑ k : Fin M, (-(gs k).selfShift : ℂ) • 1) +
            (edgeListMat H_keep.edges + ∑ k : Fin M, edgeListMat (gs k).targetEdges)) := by abel
      _ = (H_keep.const : ℂ) • 1 + (edgeListMat H_keep.edges + ∑ k : Fin M, edgeListMat (gs k).targetEdges) := by
            rw [hconst_cancel]

/-- Explicit simulated `SignedHeisHam (N + 2 * M)` for one parallel singlet-dimer BDL round
    at scale `Δ > 0`: `Δ • dimerH0Ham + √Δ • parallelDimerVmHam + parallelDimerVeHam`! -/
def parallelDimerSimHam {N M : ℕ} (H_keep : SignedHeisHam N) (gs : Fin M → DimerGadget N)
    (Δ : ℝ) : SignedHeisHam (N + 2 * M) where
  const := Δ * (dimerH0Ham N M).const + (parallelDimerVeHam H_keep gs).const
  edges := ((dimerH0Ham N M).edges.map fun e => { e with w := Δ * e.w }) ++
           ((parallelDimerVmHam gs).edges.map fun e => { e with w := Real.sqrt Δ * e.w }) ++
           (parallelDimerVeHam H_keep gs).edges

lemma parallelDimerSimHam_toMatrix {N M : ℕ} (H_keep : SignedHeisHam N) (gs : Fin M → DimerGadget N)
    (Δ : ℝ) :
    (parallelDimerSimHam H_keep gs Δ).toMatrix =
    (Δ : ℂ) • dimerH0 N M + ((Real.sqrt Δ : ℝ) : ℂ) • (parallelDimerVmHam gs).toMatrix +
      (parallelDimerVeHam H_keep gs).toMatrix := by
  have hscale : ∀ (s : ℝ) (es : List (SignedHeisEdge (N + 2 * M))),
      edgeListMat (es.map fun e => { e with w := s * e.w }) = (s : ℂ) • edgeListMat es := by
    intro s es; induction es with
    | nil => simp [edgeListMat]
    | cons e tl ih =>
        simp only [edgeListMat, List.map_cons, List.sum_cons, smul_add] at ih ⊢
        rw [ih]; congr 1; push_cast; rw [smul_smul]
  dsimp only [parallelDimerSimHam, SignedHeisHam.toMatrix]
  change _ + edgeListMat _ = _
  rw [edgeListMat_append, edgeListMat_append, hscale Δ, hscale (Real.sqrt Δ), ← dimerH0Ham_toMatrix]
  dsimp only [SignedHeisHam.toMatrix, parallelDimerVmHam]
  simp only [Complex.ofReal_zero, zero_smul, zero_add]
  change _ = (Δ : ℂ) • (((dimerH0Ham N M).const : ℂ) • 1 + edgeListMat (dimerH0Ham N M).edges) +
      ((Real.sqrt Δ : ℝ) : ℂ) • edgeListMat _ +
      (((parallelDimerVeHam H_keep gs).const : ℂ) • 1 + edgeListMat (parallelDimerVeHam H_keep gs).edges)
  rw [smul_add, smul_smul, Complex.ofReal_add, Complex.ofReal_mul, add_smul]
  abel

/-- Explicit polynomial scale `Δ` for one parallel singlet-dimer BDL round. -/
def parallelDimerDelta {N M : ℕ} (H_keep : SignedHeisHam N) (gs : Fin M → DimerGadget N)
    (ε : ℝ) : ℝ :=
  let Λ : ℝ := max (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm)
                   (parallelDimerTargetHam H_keep gs).totNorm + 1
  ((75 * Λ ^ 2 + 624 * Λ ^ 3) / ε + 16 * Λ + 2 * ε + 2) ^ 2

/-- **MASTER THEOREM: UNCONDITIONAL PARALLEL SINGLET-DIMER 2ND-ORDER BDL SIMULATION**:
    For ANY `N, M`, ANY `H_keep : SignedHeisHam N`, ANY `gs : Fin M → DimerGadget N`, and ANY `ε > 0`,
    `parallelDimerSimHam H_keep gs (parallelDimerDelta H_keep gs ε)` is an EXPLICIT signed
    Heisenberg Hamiltonian on `N + 2 * M` qubits whose ground-state energy approximates
    `(parallelDimerTargetHam H_keep gs).toMatrix` to within `ε`! -/
theorem parallel_dimer_bdl_simulation {N M : ℕ}
    (H_keep : SignedHeisHam N) (gs : Fin M → DimerGadget N) {ε : ℝ} (hε : 0 < ε) :
    let Δ := parallelDimerDelta H_keep gs ε
    |groundEnergy (parallelDimerSimHam H_keep gs Δ).toMatrix -
     groundEnergy (parallelDimerTargetHam H_keep gs).toMatrix| ≤ ε := by
  intro Δ
  rw [parallelDimerSimHam_toMatrix]
  set Λ : ℝ := max (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm)
                   (parallelDimerTargetHam H_keep gs).totNorm + 1
  have hΛ_ge_vm : (parallelDimerVmHam gs).totNorm ≤ Λ := by
    dsimp only [Λ]
    have h1 := le_max_left (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm
    have h2 := le_max_left (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm)
                           (parallelDimerTargetHam H_keep gs).totNorm
    linarith
  have hΛ_ge_ve : (parallelDimerVeHam H_keep gs).totNorm ≤ Λ := by
    dsimp only [Λ]
    have h1 := le_max_right (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm
    have h2 := le_max_left (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm)
                           (parallelDimerTargetHam H_keep gs).totNorm
    linarith
  have hΛ_ge_tgt : (parallelDimerTargetHam H_keep gs).totNorm ≤ Λ := by
    dsimp only [Λ]
    have h2 := le_max_right (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm)
                            (parallelDimerTargetHam H_keep gs).totNorm
    linarith
  have hΛ_pos : 0 < Λ := by
    have h0 := (parallelDimerVmHam gs).totNorm_nonneg
    have h1 := le_max_left (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm
    have h2 := le_max_left (max (parallelDimerVmHam gs).totNorm (parallelDimerVeHam H_keep gs).totNorm)
                           (parallelDimerTargetHam H_keep gs).totNorm
    dsimp only [Λ]; linarith
  have hVm_norm : opNormBound (parallelDimerVmHam gs).toMatrix Λ := by
    have h0 := (parallelDimerVmHam gs).toMatrix_opNormBound
    refine ⟨hΛ_pos.le, fun v => le_trans (h0.2 v) (mul_le_mul_of_nonneg_right ?_ (vNormSq_nonneg v))⟩
    exact pow_le_pow_left₀ h0.1 hΛ_ge_vm 2
  have hVe_norm : opNormBound (parallelDimerVeHam H_keep gs).toMatrix Λ := by
    have h0 := (parallelDimerVeHam H_keep gs).toMatrix_opNormBound
    refine ⟨hΛ_pos.le, fun v => le_trans (h0.2 v) (mul_le_mul_of_nonneg_right ?_ (vNormSq_nonneg v))⟩
    exact pow_le_pow_left₀ h0.1 hΛ_ge_ve 2
  have hTgt_norm : opNormBound (parallelDimerTargetHam H_keep gs).toMatrix Λ := by
    have h0 := (parallelDimerTargetHam H_keep gs).toMatrix_opNormBound
    refine ⟨hΛ_pos.le, fun v => le_trans (h0.2 v) (mul_le_mul_of_nonneg_right ?_ (vNormSq_nonneg v))⟩
    exact pow_le_pow_left₀ h0.1 hΛ_ge_tgt 2
  set s : ℝ := (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε + 16 * Λ + 2 * ε + 2
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hs_ge2 : 2 ≤ s := by
    have h1 : 0 ≤ (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε := by positivity
    dsimp only [s]; linarith
  have hΔ_eq : Δ = s ^ 2 := rfl
  have hΔ1 : 1 ≤ Δ := by rw [hΔ_eq]; nlinarith
  have hsqrtΔ : Real.sqrt Δ = s := by rw [hΔ_eq, Real.sqrt_sq hs_pos.le]
  have hgap16 : 16 * Λ < Real.sqrt Δ := by
    rw [hsqrtΔ]
    have h1 : 0 < (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε := by positivity
    dsimp only [s]; linarith
  have hH0_gap1 : ∀ w : Fin (2 ^ (N + 2 * M)) → ℂ,
      vNormSq ((1 - dimerEnc N M * (dimerEnc N M)ᴴ) *ᵥ w) ≤
      (star ((1 - dimerEnc N M * (dimerEnc N M)ᴴ) *ᵥ w) ⬝ᵥ
        (dimerH0 N M *ᵥ ((1 - dimerEnc N M * (dimerEnc N M)ᴴ) *ᵥ w))).re := fun w => by
    have h2 := dimerH0_gap N M w
    linarith [vNormSq_nonneg ((1 - dimerEnc N M * (dimerEnc N M)ᴴ) *ᵥ w)]
  have hVm_diag : (dimerEnc N M * (dimerEnc N M)ᴴ) * (parallelDimerVmHam gs).toMatrix *
      (dimerEnc N M * (dimerEnc N M)ᴴ) = 0 := by
    have h0 := (parallel_dimer_effective_eq H_keep gs).1
    calc (dimerEnc N M * (dimerEnc N M)ᴴ) * (parallelDimerVmHam gs).toMatrix * (dimerEnc N M * (dimerEnc N M)ᴴ)
        = dimerEnc N M * ((dimerEnc N M)ᴴ * (parallelDimerVmHam gs).toMatrix * dimerEnc N M) * (dimerEnc N M)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have herr_le : (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ ≤ ε := by
    rw [hsqrtΔ, div_le_iff₀ hs_pos]
    have hs_ge : (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε ≤ s := by dsimp only [s]; linarith
    have hmul := mul_le_mul_of_nonneg_left hs_ge hε.le
    rw [mul_div_cancel₀ _ (ne_of_gt hε)] at hmul; linarith
  have hE_le : groundEnergy (parallelDimerTargetHam H_keep gs).toMatrix ≤ Λ := by
    have hray := (rayleighBound_of_opNormBound hTgt_norm).2
    obtain ⟨u0, hu0⟩ := exists_unit_vec (Nat.two_pow_pos N)
    have hbdd : BddBelow { r : ℝ | ∃ u : Fin (2 ^ N) → ℂ, normSq u = 1 ∧
        rayleigh (parallelDimerTargetHam H_keep gs).toMatrix u = r } := by
      refine ⟨-Λ, ?_⟩
      rintro r ⟨u, hu1, rfl⟩
      have h1 := hray u
      rw [show vNormSq u = 1 from hu1, mul_one] at h1
      simpa [rayleigh] using (abs_le.mp h1).1
    have h1 := hray u0
    rw [show vNormSq u0 = 1 from hu0, mul_one] at h1
    exact le_trans (csInf_le hbdd ⟨u0, hu0, rfl⟩) (by simpa [rayleigh] using (abs_le.mp h1).2)
  have heff := (parallel_dimer_effective_eq H_keep gs).2
  have hexc_le : groundEnergy ((dimerEnc N M)ᴴ * ((parallelDimerVeHam H_keep gs).toMatrix -
      (parallelDimerVmHam gs).toMatrix *
        hermFun (dimerH0_isHermitian N M) (fun x => if x < 1 / 2 then 0 else x⁻¹) *
        (parallelDimerVmHam gs).toMatrix) * dimerEnc N M) +
      (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ ≤ Δ / 2 := by
    rw [heff]
    have h1 : 16 * Λ + 2 * ε + 2 ≤ s := by
      have : 0 ≤ (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε := by positivity
      dsimp only [s]; linarith
    have h2 : Λ + ε ≤ s ^ 2 / 2 := by nlinarith
    have h3 : (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt Δ ≤ ε := herr_le
    rw [hΔ_eq] at h3 ⊢; linarith
  have hbdl := bdl_second_order_groundEnergy (Nat.two_pow_pos (N + 2 * M)) (Nat.two_pow_pos N)
    (dimerH0_isHermitian N M) (parallelDimerVmHam gs).toMatrix_isHermitian
    (parallelDimerVeHam H_keep gs).toMatrix_isHermitian
    (dimerEnc N M) (dimerEnc_isometry N M) hΔ1 hΛ_pos.le hgap16
    (dimerEnc_proj_mul_dimerH0 N M) hH0_gap1 hVm_diag hVm_norm hVe_norm hexc_le
  rw [heff] at hbdl
  exact le_trans hbdl herr_le

end
end QMC.Preconditions.SingletDimer

