import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic
import QMC.Preconditions.KatoSeries
import QMC.QMA.PolyRAM

/-!
# Verified Computable Fixed-Point Linear Algebra, Spectral & Kato Approximation Engine

Provides a standalone, zero-sorry, zero-axiom, zero-`native_decide` fixed-point rational
linear algebra and spectral approximation engine together with verified `PolyRAM` (`RAMProg`)
subroutines for `ComputableSection8.lean`:

1. **Operator-Norm, Trace & Eigenvalue Calculus**:
   - `opNormBound_conjTranspose`, `opNormBound_pow`, `entry_norm_le_of_opNormBound`,
     `opNormBound_of_entry_bound`, `trace_re_abs_le_of_opNormBound`, `hermFun_trace`,
     `eigenvalues_abs_le_of_opNormBound`, `matGroundEnergy_le_eigenvalue`,
     `exists_eigenvalue_eq_matGroundEnergy`.
2. **Fixed-Point Dyadic Matrix Algebra (`IntMat d` at precision `2^{-L}`)**:
   - Exact addition/subtraction/identity/scaling/transpose and `Int.tdiv`-rounded multiplication
     `intMatMul` and symmetrized division `intMatSymDiv4` with verified operator-norm error
     `≤ d / 2^L` and exact trace/Frobenius inner product identities.
3. **Newton–Schulz Sign Iteration & Spectral Projector Approximation (`nsIter`, `approxSpectralProj`)**:
   - Exact 2-phase scalar convergence (geometric growth `(5/4)^k` up to `1/2`, then quadratic
     convergence `(2/3) * (3/4)^{2^k}` to `1`), matrix Lipschitz constant `≤ 5` on `‖X‖ ≤ 3/2`,
     and full fixed-point rounding error bound `opNormBound_approxSpectralProj`.
4. **Ground-State Energy Approximation (`bisectGroundEnergy`, `approxGroundEnergyGapped`,
   `approxGroundEnergyFromGap`)**:
   - Unconditional Newton–Schulz trace-bisection (works for ANY Hermitian matrix without prior
     knowledge of `E_0` or a spectral gap!) and 2-stage gapped high-precision refinement to `2^{-B}`.
5. **Kato / Sz.-Nagy Unitary & Effective Hamiltonian Approximation (`invSqrtIter`,
   `approxKatoUnitary`, `approxHeff`)**:
   - Quadratically convergent Newton–Schulz inverse square root `A^{-1/2}` (`O(log B)` steps),
     full operator-norm approximation of `katoSWUnitary hH P0 hP0 Δ`, effective Hamiltonian
     `P₀ (U H Uᴴ) P₀`, rectangular isometry conjugation `Vᴴ A V`, and normalized trace.
6. **Verified `PolyRAM` (`RAMProg`) Matrix & Spectral Subroutines**:
   - Register-lifting (`RAMProg.mapRegs`), sign-magnitude `ℤ` arithmetic (`encInt`/`decInt`),
     in-memory `d × d` matrix operations (`progMatAdd`, `progMatSub`, `progMatId`, `progMatCopy`,
     `progMatMul`, `progMatSymDiv4`, `progMatTrace`, `progMatFrobInner`), and verified
     `progNSStep`, `progNSIter`, `progInvSqrtStep`, `progInvSqrtIter`, `progKatoUnitary`,
     `progBisectStep`, `progBisect` ready for direct composition into `RAMProg.polyTimeComputable`.
-/

namespace QMC.QMA.SpectralApprox

open Matrix BigOperators Finset
open QMC.Preconditions.BDL QMC.QMA.PolyRAM

/-! ## Part 1: Operator-Norm, Trace & Spectral Calculus Helpers -/

section MatrixNormHelpers

lemma opNormBound_conjTranspose {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {M : ℝ}
    (hA : opNormBound A M) : opNormBound Aᴴ M := by
  refine ⟨hA.1, fun v => ?_⟩
  set w := Aᴴ *ᵥ v
  have hw_nn : 0 ≤ vNormSq w := vNormSq_nonneg w
  by_cases hw0 : vNormSq w = 0
  · rw [hw0]
    exact mul_nonneg (sq_nonneg M) (vNormSq_nonneg v)
  · have hw_pos : 0 < vNormSq w := lt_of_le_of_ne hw_nn (Ne.symm hw0)
    have hdot : (star v ⬝ᵥ (A *ᵥ w)).re = vNormSq w := by
      have h1 : star v ⬝ᵥ (A *ᵥ (Aᴴ *ᵥ v)) = star (Aᴴ *ᵥ v) ⬝ᵥ (Aᴴ *ᵥ v) := by
        rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
      rw [h1, vNormSq_eq_re_dot]
    have hcs := re_dot_sq_le_vNormSq_mul v (A *ᵥ w)
    rw [hdot] at hcs
    have hAw := hA.2 w
    have hsq : vNormSq w * vNormSq w ≤ vNormSq v * (M ^ 2 * vNormSq w) := by
      calc vNormSq w * vNormSq w
          = (vNormSq w) ^ 2 := (sq _).symm
        _ ≤ vNormSq v * vNormSq (A *ᵥ w) := hcs
        _ ≤ vNormSq v * (M ^ 2 * vNormSq w) :=
            mul_le_mul_of_nonneg_left hAw (vNormSq_nonneg v)
    have hsq' : vNormSq w * vNormSq w ≤ (M ^ 2 * vNormSq v) * vNormSq w := by
      linarith
    exact le_of_mul_le_mul_right hsq' hw_pos

lemma opNormBound_pow {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {M : ℝ}
    (hA : opNormBound A M) : ∀ k : ℕ, opNormBound (A ^ k) (M ^ k)
  | 0 => by simpa using (opNormBound_one (d := d))
  | k + 1 => by
      rw [pow_succ, pow_succ]
      exact opNormBound_mul (opNormBound_pow hA k) hA

lemma opNormBound_smul_real_abs {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {M : ℝ} (c : ℝ)
    (hA : opNormBound A M) : opNormBound ((c : ℂ) • A) (|c| * M) := by
  refine ⟨mul_nonneg (abs_nonneg c) hA.1, fun v => ?_⟩
  have hact : ((c : ℂ) • A) *ᵥ v = (c : ℂ) • (A *ᵥ v) := by
    ext i; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hact]
  have hns : vNormSq ((c : ℂ) • (A *ᵥ v)) = c ^ 2 * vNormSq (A *ᵥ v) := by
    unfold vNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [map_mul, Complex.normSq_ofReal, sq]
  rw [hns, mul_pow, sq_abs]
  nlinarith [hA.2 v, sq_nonneg c]

lemma entry_norm_le_of_opNormBound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {M : ℝ}
    (hA : opNormBound A M) (i j : Fin d) : ‖A i j‖ ≤ M := by
  let ej : Fin d → ℂ := fun k => if k = j then 1 else 0
  have hej : vNormSq ej = 1 := by
    unfold vNormSq ej
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hcol : ∀ k, (A *ᵥ ej) k = A k j := by
    intro k
    simp only [mulVec, dotProduct, ej]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl; simp [hl]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have h1 : Complex.normSq (A i j) ≤ vNormSq (A *ᵥ ej) := by
    unfold vNormSq
    have := Finset.single_le_sum (f := fun k => Complex.normSq ((A *ᵥ ej) k))
      (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    rwa [hcol i] at this
  have h2 := hA.2 ej
  rw [hej, mul_one] at h2
  have hsq : ‖A i j‖ ^ 2 ≤ M ^ 2 := by
    rw [Complex.sq_norm]
    exact h1.trans h2
  nlinarith [norm_nonneg (A i j), hA.1]

lemma opNormBound_of_entry_bound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (hent : ∀ i j : Fin d, ‖A i j‖ ≤ ε) :
    opNormBound A ((d : ℝ) * ε) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg d) hε, fun v => ?_⟩
  unfold vNormSq
  have hrow : ∀ i : Fin d, Complex.normSq ((A *ᵥ v) i) ≤ (d : ℝ) * ε ^ 2 * ∑ j : Fin d, Complex.normSq (v j) := by
    intro i
    rw [← Complex.sq_norm]
    have htri : ‖(A *ᵥ v) i‖ ≤ ∑ j : Fin d, ε * ‖v j‖ := by
      calc ‖(A *ᵥ v) i‖
          = ‖∑ j : Fin d, A i j * v j‖ := rfl
        _ ≤ ∑ j : Fin d, ‖A i j * v j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin d, ε * ‖v j‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hent i j) (norm_nonneg _)
    have hsum_nn : 0 ≤ ∑ j : Fin d, ε * ‖v j‖ :=
      Finset.sum_nonneg fun j _ => mul_nonneg hε (norm_nonneg _)
    have hsq1 : ‖(A *ᵥ v) i‖ ^ 2 ≤ (∑ j : Fin d, ε * ‖v j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ => ε) (fun j => ‖v j‖)
    have hconst : ∑ _j : Fin d, ε ^ 2 = (d : ℝ) * ε ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hnorm : ∑ j : Fin d, ‖v j‖ ^ 2 = ∑ j : Fin d, Complex.normSq (v j) :=
      Finset.sum_congr rfl fun j _ => Complex.sq_norm (v j)
    rw [hconst, hnorm] at hcs
    exact hsq1.trans hcs
  calc ∑ i : Fin d, Complex.normSq ((A *ᵥ v) i)
      ≤ ∑ _i : Fin d, ((d : ℝ) * ε ^ 2 * ∑ j : Fin d, Complex.normSq (v j)) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = ((d : ℝ) * ε) ^ 2 * ∑ j : Fin d, Complex.normSq (v j) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

lemma trace_norm_le_of_opNormBound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {M : ℝ}
    (hA : opNormBound A M) : ‖A.trace‖ ≤ (d : ℝ) * M := by
  calc ‖A.trace‖
      = ‖∑ i : Fin d, A i i‖ := rfl
    _ ≤ ∑ i : Fin d, ‖A i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, M := Finset.sum_le_sum fun i _ => entry_norm_le_of_opNormBound hA i i
    _ = (d : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]

lemma trace_re_abs_le_of_opNormBound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {M : ℝ}
    (hA : opNormBound A M) : |(A.trace).re| ≤ (d : ℝ) * M :=
  (Complex.abs_re_le_norm A.trace).trans (trace_norm_le_of_opNormBound hA)

lemma hermFun_trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hermFun hA f).trace = ∑ i : Fin d, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
  unfold hermFun
  set U := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set D := Matrix.diagonal (fun i : Fin d => ((f (hA.eigenvalues i) : ℝ) : ℂ))
  have hU : Uᴴ * U = 1 := eigUnitary_star_mul hA
  calc (U * D * Uᴴ).trace
      = (Uᴴ * (U * D)).trace := Matrix.trace_mul_comm (U * D) Uᴴ
    _ = ((Uᴴ * U) * D).trace := by rw [Matrix.mul_assoc]
    _ = D.trace := by rw [hU, Matrix.one_mul]
    _ = ∑ i : Fin d, ((f (hA.eigenvalues i) : ℝ) : ℂ) := by
          simp [Matrix.trace, Matrix.diag, D]

lemma hermFun_trace_re {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ((hermFun hA f).trace).re = ∑ i : Fin d, f (hA.eigenvalues i) := by
  rw [hermFun_trace hA f, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

lemma hermFun_smul_real {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (c : ℝ) (f : ℝ → ℝ) :
    (c : ℂ) • hermFun hA f = hermFun hA (fun x => c * f x) := by
  unfold hermFun
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> simp

lemma eigenvalues_abs_le_of_opNormBound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {M : ℝ} (hM : opNormBound A M) (i : Fin d) :
    |hA.eigenvalues i| ≤ M := by
  set u : Fin d → ℂ := ⇑(hA.eigenvectorBasis i)
  have hu1 : vNormSq u = 1 := vNormSq_eigenvectorBasis hA i
  have heig : A *ᵥ u = ((hA.eigenvalues i : ℝ) : ℂ) • u := by
    simpa [u, RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis i
  have h1 : vNormSq (A *ᵥ u) = (hA.eigenvalues i) ^ 2 := by
    rw [heig]
    unfold vNormSq
    have : ∑ k : Fin d, Complex.normSq (((hA.eigenvalues i : ℝ) : ℂ) * u k) =
        (hA.eigenvalues i) ^ 2 * vNormSq u := by
      unfold vNormSq; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by simp [map_mul, Complex.normSq_ofReal, sq]
    simpa [hu1] using this
  have h2 := hM.2 u
  rw [hu1, mul_one, h1] at h2
  have hsq : |hA.eigenvalues i| ^ 2 ≤ M ^ 2 := by rwa [sq_abs]
  nlinarith [abs_nonneg (hA.eigenvalues i), hM.1]

lemma matGroundEnergy_le_eigenvalue {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (i : Fin d) :
    matGroundEnergy H ≤ hH.eigenvalues i := by
  unfold matGroundEnergy
  have hbdd : BddBelow { r : ℝ | ∃ v : Fin d → ℂ, vNormSq v = 1 ∧ (star v ⬝ᵥ (H *ᵥ v)).re = r } := by
    set M := ∑ r : Fin d, ∑ c : Fin d, ‖H r c‖
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hop : opNormBound H ((d : ℝ) * M) := opNormBound_of_entry_bound hM fun r c => by
      calc ‖H r c‖
          ≤ ∑ c' : Fin d, ‖H r c'‖ :=
            Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ c)
        _ ≤ M := Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
            (Finset.mem_univ r)
    refine ⟨-((d : ℝ) * M), ?_⟩
    rintro r ⟨v, hv1, rfl⟩
    have hrb := (rayleighBound_of_opNormBound hop).2 v
    rw [hv1, mul_one] at hrb
    linarith [(abs_le.mp hrb).1]
  refine csInf_le hbdd ⟨⇑(hH.eigenvectorBasis i), vNormSq_eigenvectorBasis hH i, ?_⟩
  have heig : H *ᵥ ⇑(hH.eigenvectorBasis i) = ((hH.eigenvalues i : ℝ) : ℂ) • ⇑(hH.eigenvectorBasis i) := by
    simpa [RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis i
  rw [heig, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ← vNormSq_eq_re_dot, vNormSq_eigenvectorBasis hH i, mul_one]

lemma exists_eigenvalue_eq_matGroundEnergy {d : ℕ} (hd : 0 < d) {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) :
    ∃ i : Fin d, hH.eigenvalues i = matGroundEnergy H := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues hne
  refine ⟨i₀, le_antisymm ?_ (matGroundEnergy_le_eigenvalue hH i₀)⟩
  unfold matGroundEnergy
  have hset_ne : { r : ℝ | ∃ v : Fin d → ℂ, vNormSq v = 1 ∧ (star v ⬝ᵥ (H *ᵥ v)).re = r }.Nonempty :=
    ⟨_, ⇑(hH.eigenvectorBasis i₀), vNormSq_eigenvectorBasis hH i₀, rfl⟩
  refine le_csInf hset_ne ?_
  rintro r ⟨v, hv1, rfl⟩
  have hray := hermFun_rayleigh_ge hH (f := id) (c := hH.eigenvalues i₀)
    (fun j => hi₀ j (Finset.mem_univ j)) v
  rw [hermFun_id hH, hv1, mul_one] at hray
  exact hray

lemma matGroundEnergy_abs_le_of_opNormBound {d : ℕ} (hd : 0 < d) {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) {M : ℝ} (hM : opNormBound H M) :
    |matGroundEnergy H| ≤ M := by
  obtain ⟨i, hi⟩ := exists_eigenvalue_eq_matGroundEnergy hd hH
  rw [← hi]
  exact eigenvalues_abs_le_of_opNormBound hH hM i

end MatrixNormHelpers

/-! ## Part 2: Fixed-Point Dyadic Matrix Algebra (`IntMat d` at precision `2^{-L}`) -/

section FixedPointMat

/-- Fixed-point `d × d` integer matrix representing entries scaled by `2^{-L}`. -/
abbrev IntMat (d : ℕ) := Fin d → Fin d → ℤ

/-- Truncating division by `2^L` (odd, matches sign-magnitude `RAMProg` division bit-for-bit). -/
def div2Pow (x : ℤ) (L : ℕ) : ℤ :=
  Int.tdiv x ((2 : ℤ) ^ L)

lemma div2Pow_neg (x : ℤ) (L : ℕ) : div2Pow (-x) L = -div2Pow x L := by
  unfold div2Pow
  exact Int.neg_tdiv x ((2 : ℤ) ^ L)

lemma div2Pow_error (x : ℤ) (L : ℕ) :
    |((div2Pow x L : ℝ) - (x : ℝ) / (2 : ℝ) ^ L)| ≤ 1 := by
  unfold div2Pow
  set m : ℤ := (2 : ℤ) ^ L
  have hm_pos : (0 : ℤ) < m := pow_pos (by norm_num) L
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hmod : m * Int.tdiv x m + Int.tmod x m = x := Int.mul_tdiv_add_tmod x m
  have hrem_abs : |Int.tmod x m| < m := by
    have hna : (Int.tmod x m).natAbs < m.natAbs := by
      cases x with
      | ofNat n =>
          have hm0 : (0 : ℕ) < m.natAbs := Int.natAbs_pos.mpr (ne_of_gt hm_pos)
          have h1 : Int.tmod (Int.ofNat n) m = Int.ofNat (n % m.natAbs) := by
            have hm_eq : m = Int.ofNat m.natAbs := (Int.natAbs_of_nonneg (le_of_lt hm_pos)).symm
            rw [hm_eq]; rfl
          rw [h1]
          exact Nat.mod_lt n hm0
      | negSucc n =>
          have hm0 : (0 : ℕ) < m.natAbs := Int.natAbs_pos.mpr (ne_of_gt hm_pos)
          have h1 : Int.tmod (Int.negSucc n) m = -Int.ofNat ((n + 1) % m.natAbs) := by
            have hm_eq : m = Int.ofNat m.natAbs := (Int.natAbs_of_nonneg (le_of_lt hm_pos)).symm
            rw [hm_eq]; rfl
          rw [h1, Int.natAbs_neg]
          exact Nat.mod_lt (n + 1) hm0
    have hm_na : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg (le_of_lt hm_pos)
    have hltz : ((Int.tmod x m).natAbs : ℤ) < (m.natAbs : ℤ) := by exact_mod_cast hna
    rw [hm_na] at hltz
    rwa [← Int.abs_eq_natAbs] at hltz
  have hrem_r : |(Int.tmod x m : ℝ)| ≤ (m : ℝ) := by
    have : |(Int.tmod x m : ℤ)| ≤ m := le_of_lt hrem_abs
    exact_mod_cast this
  have hdiff : ((Int.tdiv x m : ℝ) - (x : ℝ) / (m : ℝ)) = -((Int.tmod x m : ℝ) / (m : ℝ)) := by
    have hcast : (m : ℝ) * (Int.tdiv x m : ℝ) + (Int.tmod x m : ℝ) = (x : ℝ) := by
      exact_mod_cast hmod
    field_simp [ne_of_gt hm_r_pos]
    linarith
  have hm_cast : ((2 : ℝ) ^ L) = (m : ℝ) := by simp [m]
  rw [hm_cast, hdiff, abs_neg, abs_div, abs_of_pos hm_r_pos, div_le_one hm_r_pos]
  exact hrem_r

/-- Interpret `M : IntMat d` at precision `2^{-L}` as a complex `d × d` matrix (with real entries). -/
noncomputable def toComplexMat {d : ℕ} (L : ℕ) (M : IntMat d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => (((M i j : ℝ) / (2 : ℝ) ^ L : ℝ) : ℂ)

/-- Symmetry predicate on `IntMat d`. -/
def IsSymmIntMat {d : ℕ} (M : IntMat d) : Prop :=
  ∀ i j : Fin d, M i j = M j i

lemma toComplexMat_isHermitian {d : ℕ} (L : ℕ) {M : IntMat d} (hs : IsSymmIntMat M) :
    (toComplexMat L M).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, toComplexMat, of_apply, RCLike.star_def, Complex.conj_ofReal, hs j i]

def intMatZero (d : ℕ) : IntMat d := fun _ _ => 0
def intMatAdd {d : ℕ} (A B : IntMat d) : IntMat d := fun i j => A i j + B i j
def intMatSub {d : ℕ} (A B : IntMat d) : IntMat d := fun i j => A i j - B i j
def intMatNeg {d : ℕ} (A : IntMat d) : IntMat d := fun i j => -A i j
def intMatTrans {d : ℕ} (A : IntMat d) : IntMat d := fun i j => A j i
def intMatScalar (d : ℕ) (c : ℤ) : IntMat d := fun i j => if i = j then c else 0
def intMatId (d L : ℕ) : IntMat d := intMatScalar d ((2 : ℤ) ^ L)

/-- Fixed-point rounded matrix multiplication at precision `2^{-L}`. -/
def intMatMul {d : ℕ} (L : ℕ) (A B : IntMat d) : IntMat d :=
  fun i j => div2Pow (∑ k : Fin d, A i k * B k j) L

/-- Symmetrize and divide by 4: `((A + Aᵀ) / 4)` rounded at precision `2^{-L}`. -/
def intMatSymDiv4 {d : ℕ} (A : IntMat d) : IntMat d :=
  fun i j => div2Pow (A i j + A j i) 2

/-- Right-shift every entry by `p` bits (`A / 2^p` rounded). -/
def intMatShift {d : ℕ} (p : ℕ) (A : IntMat d) : IntMat d :=
  fun i j => div2Pow (A i j) p

/-- Integer trace of `A : IntMat d` (equals `2^L * Tr(toComplexMat L A)`). -/
def intMatTrace {d : ℕ} (A : IntMat d) : ℤ :=
  ∑ i : Fin d, A i i

/-- Integer Frobenius inner product `∑_{i,j} A_{ij} B_{ji}` (equals `2^{2L} * Tr(A * B)`). -/
def intMatFrobInner {d : ℕ} (A B : IntMat d) : ℤ :=
  ∑ i : Fin d, ∑ j : Fin d, A i j * B j i

lemma toComplexMat_zero {d : ℕ} (L : ℕ) :
    toComplexMat L (intMatZero d) = 0 := by
  ext i j; simp [toComplexMat, intMatZero]

lemma toComplexMat_add {d : ℕ} (L : ℕ) (A B : IntMat d) :
    toComplexMat L (intMatAdd A B) = toComplexMat L A + toComplexMat L B := by
  ext i j
  simp only [toComplexMat, intMatAdd, of_apply, Matrix.add_apply, Int.cast_add, add_div,
    Complex.ofReal_add]

lemma toComplexMat_sub {d : ℕ} (L : ℕ) (A B : IntMat d) :
    toComplexMat L (intMatSub A B) = toComplexMat L A - toComplexMat L B := by
  ext i j
  simp only [toComplexMat, intMatSub, of_apply, Matrix.sub_apply, Int.cast_sub, sub_div,
    Complex.ofReal_sub]

lemma toComplexMat_neg {d : ℕ} (L : ℕ) (A : IntMat d) :
    toComplexMat L (intMatNeg A) = -toComplexMat L A := by
  ext i j
  simp only [toComplexMat, intMatNeg, of_apply, Matrix.neg_apply, Int.cast_neg, neg_div,
    Complex.ofReal_neg]

lemma toComplexMat_trans {d : ℕ} (L : ℕ) (A : IntMat d) :
    toComplexMat L (intMatTrans A) = (toComplexMat L A)ᴴ := by
  ext i j
  simp only [toComplexMat, intMatTrans, of_apply, conjTranspose_apply, RCLike.star_def,
    Complex.conj_ofReal]

lemma toComplexMat_scalar {d : ℕ} (L : ℕ) (c : ℤ) :
    toComplexMat L (intMatScalar d c) = (((c : ℝ) / (2 : ℝ) ^ L : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i j
  simp only [toComplexMat, intMatScalar, of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

lemma toComplexMat_id {d : ℕ} (L : ℕ) :
    toComplexMat L (intMatId d L) = (1 : Matrix (Fin d) (Fin d) ℂ) := by
  unfold intMatId
  rw [toComplexMat_scalar]
  have hpos : (2 : ℝ) ^ L ≠ 0 := pow_ne_zero L (by norm_num)
  have h1 : (((2 : ℤ) ^ L : ℤ) : ℝ) / (2 : ℝ) ^ L = 1 := by
    push_cast; exact div_self hpos
  rw [h1]; simp

lemma isSymm_intMatAdd {d : ℕ} {A B : IntMat d} (hA : IsSymmIntMat A) (hB : IsSymmIntMat B) :
    IsSymmIntMat (intMatAdd A B) := fun i j => by simp [intMatAdd, hA i j, hB i j]

lemma isSymm_intMatSub {d : ℕ} {A B : IntMat d} (hA : IsSymmIntMat A) (hB : IsSymmIntMat B) :
    IsSymmIntMat (intMatSub A B) := fun i j => by simp [intMatSub, hA i j, hB i j]

lemma isSymm_intMatScalar {d : ℕ} (c : ℤ) : IsSymmIntMat (intMatScalar d c) := fun i j => by
  simp only [intMatScalar]; by_cases h : i = j <;> simp [h, eq_comm]

lemma isSymm_intMatId {d L : ℕ} : IsSymmIntMat (intMatId d L) := isSymm_intMatScalar _

lemma isSymm_intMatSymDiv4 {d : ℕ} (A : IntMat d) : IsSymmIntMat (intMatSymDiv4 A) := fun i j => by
  simp only [intMatSymDiv4, add_comm]

lemma isSymm_intMatShift {d : ℕ} (p : ℕ) {A : IntMat d} (hA : IsSymmIntMat A) :
    IsSymmIntMat (intMatShift p A) := fun i j => by simp [intMatShift, hA i j]

lemma opNormBound_intMatMul {d : ℕ} (L : ℕ) (A B : IntMat d) :
    opNormBound (toComplexMat L (intMatMul L A B) - toComplexMat L A * toComplexMat L B)
      ((d : ℝ) / (2 : ℝ) ^ L) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L := pow_pos (by norm_num) L
  have h := opNormBound_of_entry_bound (d := d)
    (A := toComplexMat L (intMatMul L A B) - toComplexMat L A * toComplexMat L B)
    (ε := (1 : ℝ) / (2 : ℝ) ^ L) (by positivity) fun i j => ?_
  · rw [mul_one_div] at h; exact h
  · simp only [Matrix.sub_apply, toComplexMat, intMatMul, of_apply, Matrix.mul_apply]
    have hmul : ∑ k : Fin d, (((A i k : ℝ) / (2 : ℝ) ^ L : ℝ) : ℂ) *
        (((B k j : ℝ) / (2 : ℝ) ^ L : ℝ) : ℂ) =
        ((((∑ k : Fin d, A i k * B k j : ℤ) : ℝ) / (2 : ℝ) ^ L / (2 : ℝ) ^ L : ℝ) : ℂ) := by
      push_cast
      rw [Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hmul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_div, abs_div,
      abs_of_pos hpow]
    exact div_le_div_of_nonneg_right (div2Pow_error (∑ k : Fin d, A i k * B k j) L) (le_of_lt hpow)

lemma opNormBound_intMatSymDiv4 {d : ℕ} (L : ℕ) (A : IntMat d) :
    opNormBound
      (toComplexMat L (intMatSymDiv4 A) -
        Complex.ofReal (4 : ℝ)⁻¹ • (toComplexMat L A + (toComplexMat L A)ᴴ))
      ((d : ℝ) / (2 : ℝ) ^ L) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L := pow_pos (by norm_num) L
  have h := opNormBound_of_entry_bound (d := d)
    (A := toComplexMat L (intMatSymDiv4 A) -
      Complex.ofReal (4 : ℝ)⁻¹ • (toComplexMat L A + (toComplexMat L A)ᴴ))
    (ε := (1 : ℝ) / (2 : ℝ) ^ L) (by positivity) fun i j => ?_
  · rw [mul_one_div] at h; exact h
  · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply,
      toComplexMat, intMatSymDiv4, of_apply, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
    have hrhs : Complex.ofReal (4 : ℝ)⁻¹ * (Complex.ofReal ((A i j : ℝ) / (2 : ℝ) ^ L) +
        Complex.ofReal ((A j i : ℝ) / (2 : ℝ) ^ L)) =
        Complex.ofReal (((A i j + A j i : ℤ) : ℝ) / (2 : ℝ) ^ 2 / (2 : ℝ) ^ L) := by
      rw [← Complex.ofReal_add, ← Complex.ofReal_mul]
      congr 1; push_cast; ring
    rw [hrhs, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_div, abs_div,
      abs_of_pos hpow]
    exact div_le_div_of_nonneg_right (div2Pow_error (A i j + A j i) 2) (le_of_lt hpow)

lemma opNormBound_intMatShift {d : ℕ} (L p : ℕ) (A : IntMat d) :
    opNormBound
      (toComplexMat L (intMatShift p A) - Complex.ofReal ((2 : ℝ) ^ p)⁻¹ • toComplexMat L A)
      ((d : ℝ) / (2 : ℝ) ^ L) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L := pow_pos (by norm_num) L
  have h := opNormBound_of_entry_bound (d := d)
    (A := toComplexMat L (intMatShift p A) - Complex.ofReal ((2 : ℝ) ^ p)⁻¹ • toComplexMat L A)
    (ε := (1 : ℝ) / (2 : ℝ) ^ L) (by positivity) fun i j => ?_
  · rw [mul_one_div] at h; exact h
  · simp only [Matrix.sub_apply, Matrix.smul_apply, toComplexMat, intMatShift, of_apply, smul_eq_mul]
    have hrhs : Complex.ofReal ((2 : ℝ) ^ p)⁻¹ * Complex.ofReal ((A i j : ℝ) / (2 : ℝ) ^ L) =
        Complex.ofReal (((A i j : ℝ) / (2 : ℝ) ^ p) / (2 : ℝ) ^ L) := by
      rw [← Complex.ofReal_mul]; congr 1; ring
    rw [hrhs, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_div, abs_div,
      abs_of_pos hpow]
    exact div_le_div_of_nonneg_right (div2Pow_error (A i j) p) (le_of_lt hpow)

lemma intMatTrace_eq {d : ℕ} (L : ℕ) (A : IntMat d) :
    ((intMatTrace A : ℝ) / (2 : ℝ) ^ L) = ((toComplexMat L A).trace).re := by
  simp only [intMatTrace, Matrix.trace, Matrix.diag, toComplexMat, of_apply,
    Complex.re_sum, Complex.ofReal_re, Int.cast_sum, Finset.sum_div]

lemma intMatFrobInner_eq {d : ℕ} (L : ℕ) (A B : IntMat d) :
    ((intMatFrobInner A B : ℝ) / (2 : ℝ) ^ (2 * L)) =
      ((toComplexMat L A * toComplexMat L B).trace).re := by
  simp only [intMatFrobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, toComplexMat, of_apply,
    Complex.re_sum, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re, two_mul, pow_add]
  ring

lemma intMat_entry_natAbs_le_of_opNormBound {d : ℕ} (L : ℕ) {A : IntMat d} {M : ℝ}
    (hA : opNormBound (toComplexMat L A) M) (i j : Fin d) :
    ((A i j).natAbs : ℝ) ≤ M * (2 : ℝ) ^ L := by
  have h := entry_norm_le_of_opNormBound hA i j
  simp only [toComplexMat, of_apply, Complex.norm_real, Real.norm_eq_abs] at h
  have hpow : (0 : ℝ) < (2 : ℝ) ^ L := pow_pos (by norm_num) L
  rw [abs_div, abs_of_pos hpow, div_le_iff₀ hpow] at h
  have hcast : ((A i j).natAbs : ℝ) = |(A i j : ℝ)| := by
    have : (((A i j).natAbs : ℤ) : ℝ) = ((|A i j| : ℤ) : ℝ) := by rw [Int.abs_eq_natAbs]
    simp [Int.cast_abs]
  linarith

end FixedPointMat

/-! ## Part 3: Newton–Schulz Sign Iteration & Spectral Projector Approximation -/

section NewtonSchulz

/-- Scalar Newton–Schulz sign step `f(x) = x (3 - x^2) / 2`. -/
noncomputable def nsScalar (x : ℝ) : ℝ := x * (3 - x ^ 2) / 2

/-- `k`-fold iterate of the scalar Newton–Schulz map. -/
noncomputable def nsScalarIter (k : ℕ) (x : ℝ) : ℝ := nsScalar^[k] x

lemma nsScalar_neg (x : ℝ) : nsScalar (-x) = -nsScalar x := by
  unfold nsScalar; ring

lemma nsScalarIter_neg (k : ℕ) (x : ℝ) : nsScalarIter k (-x) = -nsScalarIter k x := by
  induction k generalizing x with
  | zero => simp [nsScalarIter]
  | succ k ih =>
      simp only [nsScalarIter, Function.iterate_succ_apply] at ih ⊢
      rw [nsScalar_neg, ih]

lemma nsScalar_one_sub (x : ℝ) :
    1 - nsScalar x = (1 - x) ^ 2 * (2 + x) / 2 := by
  unfold nsScalar; ring

lemma nsScalar_bounds_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ nsScalar x ∧ nsScalar x ≤ 1 := by
  constructor
  · unfold nsScalar; nlinarith
  · have h := nsScalar_one_sub x
    have hnn : 0 ≤ (1 - x) ^ 2 * (2 + x) / 2 := by positivity
    linarith

lemma nsScalar_mem_Icc {x : ℝ} (hx : |x| ≤ 1) : |nsScalar x| ≤ 1 := by
  rw [abs_le] at hx ⊢
  by_cases h0 : 0 ≤ x
  · have ⟨h1, h2⟩ := nsScalar_bounds_nonneg h0 hx.2
    exact ⟨by linarith, h2⟩
  · have hneg : 0 ≤ -x := by linarith
    have ⟨h1, h2⟩ := nsScalar_bounds_nonneg hneg (by linarith)
    rw [nsScalar_neg] at h1 h2
    exact ⟨by linarith, by linarith⟩

lemma nsScalarIter_mem_Icc (k : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |nsScalarIter k x| ≤ 1 := by
  induction k generalizing x with
  | zero => simpa [nsScalarIter] using hx
  | succ k ih =>
      simp only [nsScalarIter, Function.iterate_succ_apply]
      exact ih (nsScalar_mem_Icc hx)

lemma nsScalarIter_nonneg_bounds (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ nsScalarIter k x ∧ nsScalarIter k x ≤ 1 := by
  induction k generalizing x with
  | zero => exact ⟨le_rfl, hx1⟩
  | succ k ih =>
      simp only [nsScalarIter, Function.iterate_succ_apply]
      have ⟨h1, h2⟩ := nsScalar_bounds_nonneg hx0 hx1
      have ⟨h3, h4⟩ := ih (hx0.trans h1) h2
      exact ⟨h1.trans h3, h4⟩

lemma nsScalar_mono {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≤ y) :
    nsScalar x ≤ nsScalar y := by
  rw [abs_le] at hx hy
  have hdiff : nsScalar y - nsScalar x = (y - x) * (3 - (y ^ 2 + y * x + x ^ 2)) / 2 := by
    unfold nsScalar; ring
  have hle3 : y ^ 2 + y * x + x ^ 2 ≤ 3 := by nlinarith
  have hnn : 0 ≤ (y - x) * (3 - (y ^ 2 + y * x + x ^ 2)) / 2 := by nlinarith
  linarith

lemma nsScalarIter_mono (k : ℕ) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≤ y) :
    nsScalarIter k x ≤ nsScalarIter k y := by
  induction k generalizing x y with
  | zero => exact hxy
  | succ k ih =>
      simp only [nsScalarIter, Function.iterate_succ_apply]
      exact ih (nsScalar_mem_Icc hx) (nsScalar_mem_Icc hy) (nsScalar_mono hx hy hxy)

lemma nsScalar_phase1 {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (5 / 4 : ℝ) * x ≤ nsScalar x := by
  unfold nsScalar; nlinarith

lemma nsScalarIter_phase1_aux (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    min (1 / 2 : ℝ) ((5 / 4 : ℝ) ^ m * x) ≤ nsScalarIter m x := by
  induction m generalizing x with
  | zero =>
      simp [nsScalarIter]
  | succ m ih =>
      simp only [nsScalarIter, Function.iterate_succ_apply]
      have ⟨hx_le, hx_1⟩ := nsScalar_bounds_nonneg hx0 hx1
      by_cases hhalf : 1 / 2 ≤ x
      · have hge := (nsScalarIter_nonneg_bounds m (hx0.trans hx_le) hx_1).1
        exact (min_le_left _ _).trans (hhalf.trans (hx_le.trans hge))
      · have hlt : x ≤ 1 / 2 := le_of_not_ge hhalf
        have hstep := nsScalar_phase1 hx0 hlt
        have hih := ih (hx0.trans hx_le) hx_1
        have hmul : (5 / 4 : ℝ) ^ (m + 1) * x ≤ (5 / 4 : ℝ) ^ m * nsScalar x := by
          rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 5 / 4 by norm_num) m]
        exact (min_le_min_left (1 / 2 : ℝ) hmul).trans hih

lemma nsScalarIter_phase1 (k : ℕ) {x : ℝ} (hxlo : (2 : ℝ)⁻¹ ^ k ≤ x) (hx1 : x ≤ 1) :
    (1 / 2 : ℝ) ≤ nsScalarIter (4 * k) x := by
  have hx0 : 0 ≤ x := le_trans (by positivity) hxlo
  have h := nsScalarIter_phase1_aux (4 * k) hx0 hx1
  have hpow : (2 : ℝ) ^ k ≤ (5 / 4 : ℝ) ^ (4 * k) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ (5 / 4 : ℝ) ^ 4) k
  have hprod : (1 : ℝ) ≤ (5 / 4 : ℝ) ^ (4 * k) * x := by
    calc (1 : ℝ)
        = (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k := by rw [← mul_pow]; norm_num
      _ ≤ (5 / 4 : ℝ) ^ (4 * k) * x :=
          mul_le_mul hpow hxlo (by positivity) (by positivity)
  have hmin : (1 / 2 : ℝ) ≤ min (1 / 2 : ℝ) ((5 / 4 : ℝ) ^ (4 * k) * x) :=
    le_min le_rfl (by linarith)
  exact hmin.trans h

lemma nsScalar_phase2 {x : ℝ} (hxlo : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ 1 - nsScalar x ∧ 1 - nsScalar x ≤ (3 / 2 : ℝ) * (1 - x) ^ 2 := by
  rw [nsScalar_one_sub]
  constructor
  · positivity
  · nlinarith [sq_nonneg (1 - x)]

lemma nsScalarIter_phase2 (k : ℕ) {x : ℝ} (hxlo : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ 1 - nsScalarIter k x ∧ 1 - nsScalarIter k x ≤ (2 / 3 : ℝ) * (3 / 4 : ℝ) ^ (2 ^ k) := by
  induction k generalizing x with
  | zero =>
      simp only [nsScalarIter, Function.iterate_zero, id_eq, pow_zero, pow_one]
      constructor <;> linarith
  | succ k ih =>
      simp only [nsScalarIter, Function.iterate_succ_apply']
      have ⟨h0, h1⟩ := ih hxlo hx1
      have hge_half : 1 / 2 ≤ nsScalarIter k x :=
        hxlo.trans (nsScalarIter_nonneg_bounds k (by linarith) hx1).1
      have hle_one : nsScalarIter k x ≤ 1 := by linarith
      have ⟨hs0, hs1⟩ := nsScalar_phase2 hge_half hle_one
      refine ⟨hs0, ?_⟩
      calc 1 - nsScalar (nsScalarIter k x)
          ≤ (3 / 2 : ℝ) * (1 - nsScalarIter k x) ^ 2 := hs1
        _ ≤ (3 / 2 : ℝ) * ((2 / 3 : ℝ) * (3 / 4 : ℝ) ^ (2 ^ k)) ^ 2 := by
            gcongr
        _ = (2 / 3 : ℝ) * (3 / 4 : ℝ) ^ (2 ^ (k + 1)) := by
            rw [pow_succ 2 k, mul_two, pow_add]; ring

lemma three_fourths_pow_le_two_inv_pow {B m : ℕ} (hm : 3 * B ≤ m) :
    (3 / 4 : ℝ) ^ m ≤ (2 : ℝ)⁻¹ ^ B := by
  calc (3 / 4 : ℝ) ^ m
      ≤ (3 / 4 : ℝ) ^ (3 * B) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    _ = ((3 / 4 : ℝ) ^ 3) ^ B := by rw [pow_mul]
    _ ≤ (2 : ℝ)⁻¹ ^ B :=
        pow_le_pow_left₀ (by norm_num) (by norm_num : (3 / 4 : ℝ) ^ 3 ≤ (2 : ℝ)⁻¹) B

/-- **Master Scalar Newton–Schulz Convergence Theorem**:
    For any `x` with `2^{-k_gap} ≤ |x| ≤ 1`, `S = 4 * k_gap + S₂`, and `3 * B ≤ 2^{S₂}`,
    `|nsScalarIter S x - sgn(x)| ≤ 2^{-B}`! -/
theorem nsScalarIter_converge (k_gap S₂ B : ℕ) (hB : 3 * B ≤ 2 ^ S₂) {x : ℝ}
    (hlo : (2 : ℝ)⁻¹ ^ k_gap ≤ |x|) (hhi : |x| ≤ 1) :
    |nsScalarIter (4 * k_gap + S₂) x - (if 0 < x then 1 else -1)| ≤ (2 : ℝ)⁻¹ ^ B := by
  have hcomp : ∀ y : ℝ, nsScalarIter (4 * k_gap + S₂) y =
      nsScalarIter S₂ (nsScalarIter (4 * k_gap) y) := fun y => by
    unfold nsScalarIter
    rw [add_comm, Function.iterate_add_apply]
  by_cases hxpos : 0 < x
  · simp only [hxpos, ↓reduceIte]
    rw [hcomp]
    have hxlo : (2 : ℝ)⁻¹ ^ k_gap ≤ x := by rwa [abs_of_pos hxpos] at hlo
    have hx1 : x ≤ 1 := (le_abs_self x).trans hhi
    have hy_lo : 1 / 2 ≤ nsScalarIter (4 * k_gap) x := nsScalarIter_phase1 k_gap hxlo hx1
    have hy_hi : nsScalarIter (4 * k_gap) x ≤ 1 :=
      (nsScalarIter_nonneg_bounds (4 * k_gap) hxpos.le hx1).2
    have ⟨h0, h1⟩ := nsScalarIter_phase2 S₂ hy_lo hy_hi
    rw [abs_sub_comm, abs_of_nonneg h0]
    calc 1 - nsScalarIter S₂ (nsScalarIter (4 * k_gap) x)
        ≤ (2 / 3 : ℝ) * (3 / 4 : ℝ) ^ (2 ^ S₂) := h1
      _ ≤ (3 / 4 : ℝ) ^ (2 ^ S₂) := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) (2 ^ S₂)]
      _ ≤ (2 : ℝ)⁻¹ ^ B := three_fourths_pow_le_two_inv_pow hB
  · have hx_neg : x < 0 := by
      have hne : x ≠ 0 := by
        intro h0
        have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k_gap := by positivity
        rw [h0, abs_zero] at hlo
        linarith
      exact lt_of_le_of_ne (le_of_not_gt hxpos) hne
    simp only [hxpos, ↓reduceIte]
    have hnx_pos : 0 < -x := neg_pos.mpr hx_neg
    have hnx_lo : (2 : ℝ)⁻¹ ^ k_gap ≤ -x := by rwa [abs_of_neg hx_neg] at hlo
    have hnx_hi : -x ≤ 1 := by rwa [abs_of_neg hx_neg] at hhi
    have hsub : nsScalarIter (4 * k_gap + S₂) x - (-1) =
        -(nsScalarIter (4 * k_gap + S₂) (-x) - 1) := by
      rw [nsScalarIter_neg]; ring
    rw [hsub, abs_neg, hcomp]
    have hy_lo : 1 / 2 ≤ nsScalarIter (4 * k_gap) (-x) := nsScalarIter_phase1 k_gap hnx_lo hnx_hi
    have hy_hi : nsScalarIter (4 * k_gap) (-x) ≤ 1 :=
      (nsScalarIter_nonneg_bounds (4 * k_gap) hnx_pos.le hnx_hi).2
    have ⟨h0, h1⟩ := nsScalarIter_phase2 S₂ hy_lo hy_hi
    rw [abs_sub_comm, abs_of_nonneg h0]
    calc 1 - nsScalarIter S₂ (nsScalarIter (4 * k_gap) (-x))
        ≤ (2 / 3 : ℝ) * (3 / 4 : ℝ) ^ (2 ^ S₂) := h1
      _ ≤ (3 / 4 : ℝ) ^ (2 ^ S₂) := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) (2 ^ S₂)]
      _ ≤ (2 : ℝ)⁻¹ ^ B := three_fourths_pow_le_two_inv_pow hB

/-- Exact complex matrix Newton–Schulz step `F(X) = (1/2) X (3 I - X^2)`. -/
noncomputable def nsMatStep {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((2⁻¹ : ℝ) : ℂ) • (X * ((3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - X * X))

lemma nsMatStep_hermFun {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    nsMatStep (hermFun hA f) = hermFun hA (fun x => nsScalar (f x)) := by
  unfold nsMatStep
  have h3 : (3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = hermFun hA (fun _ => 3) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, ← hermFun_one hA, hermFun_smul_real]
    exact hermFun_congr hA fun _ => by ring
  rw [h3, hermFun_mul, hermFun_sub, hermFun_mul, hermFun_smul_real]
  exact hermFun_congr hA fun i => by unfold nsScalar; ring

lemma nsMatStep_iter_hermFun {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    ∀ k : ℕ, nsMatStep^[k] A = hermFun hA (nsScalarIter k)
  | 0 => by
      have h0 : nsScalarIter 0 = id := rfl
      rw [h0, Function.iterate_zero, id_eq, hermFun_id hA]
  | k + 1 => by
      rw [Function.iterate_succ_apply', nsMatStep_iter_hermFun hA k, nsMatStep_hermFun]
      exact hermFun_congr hA fun i => by simp [nsScalarIter, Function.iterate_succ_apply']

/-- **Lipschitz bound for `nsMatStep` on `‖X‖ ≤ 3/2`**: `‖F(X) - F(Y)‖ ≤ 5 ‖X - Y‖`. -/
theorem nsMatStep_lipschitz {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ} {e : ℝ}
    (hX : opNormBound X (3 / 2)) (hY : opNormBound Y (3 / 2))
    (hXY : opNormBound (X - Y) e) :
    opNormBound (nsMatStep X - nsMatStep Y) (5 * e) := by
  have halg : nsMatStep X - nsMatStep Y =
      ((3 / 2 : ℝ) : ℂ) • (X - Y) -
        ((2⁻¹ : ℝ) : ℂ) • ((X - Y) * (X * X) + Y * (X - Y) * X + (Y * Y) * (X - Y)) := by
    unfold nsMatStep
    have hdiff : X * ((3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - X * X) -
        Y * ((3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - Y * Y) =
        (3 : ℂ) • (X - Y) - ((X - Y) * (X * X) + Y * (X - Y) * X + (Y * Y) * (X - Y)) := by
      have h1 : X * ((3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) = (3 : ℂ) • X := by
        rw [Matrix.mul_smul, Matrix.mul_one]
      have h2 : Y * ((3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) = (3 : ℂ) • Y := by
        rw [Matrix.mul_smul, Matrix.mul_one]
      rw [Matrix.mul_sub, Matrix.mul_sub, h1, h2]
      have hcub : X * (X * X) - Y * (Y * Y) =
          (X - Y) * (X * X) + Y * (X - Y) * X + Y * Y * (X - Y) := by
        noncomm_ring
      rw [sub_sub_sub_comm, ← smul_sub, hcub]
    rw [← smul_sub, hdiff, smul_sub, smul_smul]
    have h32 : ((2⁻¹ : ℝ) : ℂ) * (3 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h32]
  rw [halg]
  have h1 := opNormBound_smul_real_abs (3 / 2) hXY
  have hX2 : opNormBound (X * X) ((3 / 2) * (3 / 2)) := opNormBound_mul hX hX
  have hY2 : opNormBound (Y * Y) ((3 / 2) * (3 / 2)) := opNormBound_mul hY hY
  have ht1 := opNormBound_mul hXY hX2
  have ht2 := opNormBound_mul (opNormBound_mul hY hXY) hX
  have ht3 := opNormBound_mul hY2 hXY
  have hsum := opNormBound_add (opNormBound_add ht1 ht2) ht3
  have h2 := opNormBound_smul_real_abs (2⁻¹ : ℝ) hsum
  have htot := opNormBound_sub h1 h2
  refine opNormBound_mono htot ?_
  have he0 : 0 ≤ e := hXY.1
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  linarith

/-- Computable fixed-point Newton–Schulz step on `IntMat d` at precision `2^{-L}`.
    Always produces an exact symmetric matrix (`isSymm_nsStep`). -/
def nsStep {d : ℕ} (L : ℕ) (X : IntMat d) : IntMat d :=
  let Y := intMatMul L X X
  let W := intMatSub (intMatScalar d (3 * (2 : ℤ) ^ L)) Y
  let Z := intMatMul L X W
  intMatSymDiv4 Z

/-- `S`-step computable fixed-point Newton–Schulz sign iteration. -/
def nsIter {d : ℕ} (L S : ℕ) (X : IntMat d) : IntMat d :=
  (nsStep L)^[S] X

lemma isSymm_nsStep {d : ℕ} (L : ℕ) (X : IntMat d) : IsSymmIntMat (nsStep L X) :=
  isSymm_intMatSymDiv4 _

lemma isSymm_nsIter {d : ℕ} (L S : ℕ) {X : IntMat d} (hX : IsSymmIntMat X) :
    IsSymmIntMat (nsIter L S X) := by
  induction S with
  | zero => exact hX
  | succ S _ =>
      unfold nsIter
      rw [Function.iterate_succ_apply']
      exact isSymm_nsStep L _

/-- Single-step fixed-point rounding error of `nsStep`:
    for symmetric `X` with `‖X‖ ≤ 3/2`, `‖nsStep L X - nsMatStep X‖ ≤ 3 d / 2^L`. -/
theorem opNormBound_nsStep_round {d : ℕ} (L : ℕ) {X : IntMat d} (hs : IsSymmIntMat X)
    (hX : opNormBound (toComplexMat L X) (3 / 2)) :
    opNormBound (toComplexMat L (nsStep L X) - nsMatStep (toComplexMat L X))
      (3 * (d : ℝ) / (2 : ℝ) ^ L) := by
  set M := toComplexMat L X
  have hMh : M.IsHermitian := toComplexMat_isHermitian L hs
  set Y := intMatMul L X X
  set W := intMatSub (intMatScalar d (3 * (2 : ℤ) ^ L)) Y
  set Z := intMatMul L X W
  set δ : ℝ := (d : ℝ) / (2 : ℝ) ^ L
  have hδ0 : 0 ≤ δ := by positivity
  -- 1. `toComplexMat L Y ≈ M * M` within `δ`
  have hY : opNormBound (toComplexMat L Y - M * M) δ := opNormBound_intMatMul L X X
  -- 2. `toComplexMat L W ≈ 3 I - M * M` within `δ`
  have h3I : toComplexMat L (intMatScalar d (3 * (2 : ℤ) ^ L)) = (3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [toComplexMat_scalar]
    have hpow : (2 : ℝ) ^ L ≠ 0 := pow_ne_zero L (by norm_num)
    have h3 : ((3 * (2 : ℤ) ^ L : ℤ) : ℝ) / (2 : ℝ) ^ L = 3 := by
      push_cast; field_simp [hpow]
    rw [h3]; norm_num
  have hW : opNormBound (toComplexMat L W - ((3 : ℂ) • 1 - M * M)) δ := by
    have heq : toComplexMat L W - ((3 : ℂ) • 1 - M * M) = -(toComplexMat L Y - M * M) := by
      dsimp only [W]; rw [toComplexMat_sub, h3I, sub_sub_sub_cancel_left, neg_sub]
    rw [heq]
    exact opNormBound_neg hY
  -- 3. `toComplexMat L Z ≈ M * (3 I - M * M)` within `(5/2) δ`
  have hZ1 : opNormBound (toComplexMat L Z - M * toComplexMat L W) δ := opNormBound_intMatMul L X W
  have hZ2 : opNormBound (M * toComplexMat L W - M * ((3 : ℂ) • 1 - M * M)) ((3 / 2) * δ) := by
    rw [← Matrix.mul_sub]
    exact opNormBound_mul hX hW
  have hZ : opNormBound (toComplexMat L Z - M * ((3 : ℂ) • 1 - M * M)) (δ + (3 / 2) * δ) := by
    have heq : toComplexMat L Z - M * ((3 : ℂ) • 1 - M * M) =
        (toComplexMat L Z - M * toComplexMat L W) +
          (M * toComplexMat L W - M * ((3 : ℂ) • 1 - M * M)) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [heq]
    exact opNormBound_add hZ1 hZ2
  -- 4. Since `M * (3 I - M * M)` is Hermitian, `(Z + Zᴴ) / 4 ≈ nsMatStep M` within `(5/4) δ`
  have hTarget_herm : (M * ((3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - M * M)).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
      conjTranspose_mul, hMh.eq]
    simp only [RCLike.star_def, map_ofNat]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  have hZh : opNormBound ((toComplexMat L Z)ᴴ - M * ((3 : ℂ) • 1 - M * M)) (δ + (3 / 2) * δ) := by
    have heq : (toComplexMat L Z)ᴴ - M * ((3 : ℂ) • 1 - M * M) =
        (toComplexMat L Z - M * ((3 : ℂ) • 1 - M * M))ᴴ := by
      rw [conjTranspose_sub, hTarget_herm.eq]
    rw [heq]
    exact opNormBound_conjTranspose hZ
  have hSym : opNormBound
      (Complex.ofReal (4 : ℝ)⁻¹ • (toComplexMat L Z + (toComplexMat L Z)ᴴ) - nsMatStep M)
      ((4 : ℝ)⁻¹ * ((δ + (3 / 2) * δ) + (δ + (3 / 2) * δ))) := by
    have heq : Complex.ofReal (4 : ℝ)⁻¹ • (toComplexMat L Z + (toComplexMat L Z)ᴴ) - nsMatStep M =
        Complex.ofReal (4 : ℝ)⁻¹ • ((toComplexMat L Z - M * ((3 : ℂ) • 1 - M * M)) +
          ((toComplexMat L Z)ᴴ - M * ((3 : ℂ) • 1 - M * M))) := by
      unfold nsMatStep
      set T := M * ((3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - M * M)
      set ZC := toComplexMat L Z
      have hhalf : ((2⁻¹ : ℝ) : ℂ) = Complex.ofReal (4 : ℝ)⁻¹ + Complex.ofReal (4 : ℝ)⁻¹ := by
        rw [← Complex.ofReal_add]; congr 1; norm_num
      rw [hhalf, add_smul, smul_add, smul_add, smul_sub, smul_sub]
      abel
    rw [heq]
    have h := opNormBound_smul_real_abs (4 : ℝ)⁻¹ (opNormBound_add hZ hZh)
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)] at h
    exact h
  -- 5. Combine with `intMatSymDiv4` rounding error `δ`
  have hDiv := opNormBound_intMatSymDiv4 L Z
  have htot : toComplexMat L (nsStep L X) - nsMatStep M =
      (toComplexMat L (intMatSymDiv4 Z) - Complex.ofReal (4 : ℝ)⁻¹ • (toComplexMat L Z + (toComplexMat L Z)ᴴ)) +
      (Complex.ofReal (4 : ℝ)⁻¹ • (toComplexMat L Z + (toComplexMat L Z)ᴴ) - nsMatStep M) :=
    (sub_add_sub_cancel _ _ _).symm
  rw [htot]
  refine opNormBound_mono (opNormBound_add hDiv hSym) ?_
  have h3 : 3 * (d : ℝ) / (2 : ℝ) ^ L = 3 * δ := mul_div_assoc 3 (d : ℝ) ((2 : ℝ) ^ L)
  have h1 : (d : ℝ) / (2 : ℝ) ^ L = δ := rfl
  linarith

/-- **Full Multi-Step Fixed-Point Newton–Schulz Error Bound**:
    If `A` is Hermitian with `‖A‖ ≤ 1`, `X₀` is symmetric with `‖X₀ - A‖ ≤ e₀`, and
    `6^S * (e₀ + 3 d / 2^L) ≤ 1/2`, then after `S` fixed-point iterations:
    `‖nsIter L S X₀ - hermFun hA (nsScalarIter S)‖ ≤ 6^S * (e₀ + 3 d / 2^L)`. -/
theorem opNormBound_nsIter {d : ℕ} (L : ℕ) {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (hA1 : opNormBound A 1) {X₀ : IntMat d} (hX₀_sym : IsSymmIntMat X₀) {e₀ : ℝ}
    (hX₀ : opNormBound (toComplexMat L X₀ - A) e₀) :
    ∀ S : ℕ, (6 : ℝ) ^ S * (e₀ + 3 * (d : ℝ) / (2 : ℝ) ^ L) ≤ 1 / 2 →
      opNormBound (toComplexMat L (nsIter L S X₀) - hermFun hA (nsScalarIter S))
        ((6 : ℝ) ^ S * (e₀ + 3 * (d : ℝ) / (2 : ℝ) ^ L)) := by
  set η : ℝ := 3 * (d : ℝ) / (2 : ℝ) ^ L
  have hη0 : 0 ≤ η := by positivity
  have he0 : 0 ≤ e₀ := hX₀.1
  intro S
  induction S with
  | zero =>
      intro _
      have h0 : nsScalarIter 0 = id := rfl
      rw [nsIter, Function.iterate_zero, id_eq, h0, hermFun_id hA, pow_zero, one_mul]
      exact opNormBound_mono hX₀ (by linarith)
  | succ S ih =>
      intro hsmall
      have hsmall_prev : (6 : ℝ) ^ S * (e₀ + η) ≤ 1 / 2 := by
        have h6 : (6 : ℝ) ^ S * (e₀ + η) ≤ (6 : ℝ) ^ (S + 1) * (e₀ + η) := by
          rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 6 by norm_num) S]
        exact h6.trans hsmall
      have hprev := ih hsmall_prev
      set X_S := nsIter L S X₀
      set A_S := hermFun hA (nsScalarIter S)
      have hX_S_sym : IsSymmIntMat X_S := isSymm_nsIter L S hX₀_sym
      have hA_S_norm : opNormBound A_S 1 :=
        hermFun_opNormBound hA zero_le_one fun i =>
          nsScalarIter_mem_Icc S (eigenvalues_abs_le_of_opNormBound hA hA1 i)
      have hX_S_norm : opNormBound (toComplexMat L X_S) (3 / 2) := by
        have heq : toComplexMat L X_S = (toComplexMat L X_S - A_S) + A_S := (sub_add_cancel _ _).symm
        rw [heq]
        refine opNormBound_mono (opNormBound_add hprev hA_S_norm) ?_
        linarith
      have hround : opNormBound (toComplexMat L (nsStep L X_S) - nsMatStep (toComplexMat L X_S)) η :=
        opNormBound_nsStep_round L hX_S_sym hX_S_norm
      have hlip : opNormBound (nsMatStep (toComplexMat L X_S) - nsMatStep A_S)
          (5 * ((6 : ℝ) ^ S * (e₀ + η))) :=
        nsMatStep_lipschitz hX_S_norm (opNormBound_mono hA_S_norm (by norm_num)) hprev
      have hstep_eq : nsMatStep A_S = hermFun hA (nsScalarIter (S + 1)) := by
        rw [nsMatStep_hermFun]
        exact hermFun_congr hA fun i => by simp [nsScalarIter, Function.iterate_succ_apply']
      have hiter_eq : nsIter L (S + 1) X₀ = nsStep L X_S := by
        simp [nsIter, X_S, Function.iterate_succ_apply']
      rw [hiter_eq]
      have hdecomp : toComplexMat L (nsStep L X_S) - hermFun hA (nsScalarIter (S + 1)) =
          (toComplexMat L (nsStep L X_S) - nsMatStep (toComplexMat L X_S)) +
          (nsMatStep (toComplexMat L X_S) - nsMatStep A_S) := by
        rw [hstep_eq]; exact (sub_add_sub_cancel _ _ _).symm
      rw [hdecomp]
      refine opNormBound_mono (opNormBound_add hround hlip) ?_
      have h6ge1 : (1 : ℝ) ≤ (6 : ℝ) ^ S := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      nlinarith

/-- Computable fixed-point spectral projector approximation onto eigenvalues `< τ`:
    shifts `H_int` by `τ_int`, scales by `2^{-p}`, runs `S` Newton–Schulz iterations,
    and returns `(I - X_S) / 2` rounded at precision `2^{-L}`. -/
def approxSpectralProj {d : ℕ} (L p S : ℕ) (τ_int : ℤ) (H_int : IntMat d) : IntMat d :=
  let A_int := intMatShift p (intMatSub H_int (intMatScalar d τ_int))
  let X_S := nsIter L S A_int
  intMatShift 1 (intMatSub (intMatId d L) X_S)

lemma isSymm_approxSpectralProj {d : ℕ} (L p S : ℕ) (τ_int : ℤ) {H_int : IntMat d}
    (hH : IsSymmIntMat H_int) :
    IsSymmIntMat (approxSpectralProj L p S τ_int H_int) := by
  unfold approxSpectralProj
  refine isSymm_intMatShift 1 (isSymm_intMatSub isSymm_intMatId ?_)
  exact isSymm_nsIter L S (isSymm_intMatShift p (isSymm_intMatSub hH (isSymm_intMatScalar _)))

/-- **Master Spectral Projector Approximation Theorem (`opNormBound_approxSpectralProj`)**:
    Given symmetric `H_int` representing `H = toComplexMat L H_int` and threshold `τ = τ_int / 2^L`:
    - `opNormBound (H - τ I) (2^p)`,
    - Every eigenvalue `λ_i` of `H` is separated from `τ` by `|λ_i - τ| ≥ 2^p * 2^{-k_gap}`,
    - `S = 4 * k_gap + S₂` with `3 * (B + 2) ≤ 2^{S₂}`,
    - `6^S * (4 * d / 2^L) ≤ (2 : ℝ)⁻¹ ^ (B + 1)` and `(d : ℝ) / 2^L ≤ (2 : ℝ)⁻¹ ^ (B + 2)`.
    Then `approxSpectralProj L p S τ_int H_int` approximates `spectralProj hH τ` to operator-norm
    error `≤ 2^{-B}`! -/
theorem opNormBound_approxSpectralProj {d : ℕ} (L p k_gap S₂ B : ℕ)
    (τ_int : ℤ) {H_int : IntMat d} (hH_sym : IsSymmIntMat H_int)
    (hscale : opNormBound
      (toComplexMat L H_int - (((τ_int : ℝ) / (2 : ℝ) ^ L : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))
      ((2 : ℝ) ^ p))
    (hgap : ∀ i : Fin d,
      (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_gap ≤
        |(toComplexMat_isHermitian L hH_sym).eigenvalues i - (τ_int : ℝ) / (2 : ℝ) ^ L|)
    (hS₂ : 3 * (B + 2) ≤ 2 ^ S₂)
    (hL1 : (6 : ℝ) ^ (4 * k_gap + S₂) * (4 * (d : ℝ) / (2 : ℝ) ^ L) ≤ (2 : ℝ)⁻¹ ^ (B + 1))
    (hL2 : (d : ℝ) / (2 : ℝ) ^ L ≤ (2 : ℝ)⁻¹ ^ (B + 2)) :
    let hH := toComplexMat_isHermitian L hH_sym
    let τ : ℝ := (τ_int : ℝ) / (2 : ℝ) ^ L
    opNormBound
      (toComplexMat L (approxSpectralProj L p (4 * k_gap + S₂) τ_int H_int) - spectralProj hH τ)
      ((2 : ℝ)⁻¹ ^ B) := by
  intro hH τ
  set H := toComplexMat L H_int
  set S := 4 * k_gap + S₂
  set A : Matrix (Fin d) (Fin d) ℂ := Complex.ofReal ((2 : ℝ) ^ p)⁻¹ • (H - (τ : ℂ) • 1)
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := pow_pos (by norm_num) p
  have hA_eq : A = hermFun hH (fun x => (x - τ) / (2 : ℝ) ^ p) := by
    have hτ1 : (τ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = hermFun hH (fun _ => τ) := by
      rw [← hermFun_one hH, hermFun_smul_real]
      exact hermFun_congr hH fun _ => by ring
    calc A = Complex.ofReal ((2 : ℝ) ^ p)⁻¹ • (hermFun hH id - hermFun hH (fun _ => τ)) := by
              rw [hermFun_id hH, ← hτ1]
      _ = hermFun hH (fun x => ((2 : ℝ) ^ p)⁻¹ * (x - τ)) := by
              rw [hermFun_sub, hermFun_smul_real]; rfl
      _ = hermFun hH (fun x => (x - τ) / (2 : ℝ) ^ p) :=
              hermFun_congr hH fun i => by ring
  have hAh : A.IsHermitian := by
    rw [hA_eq]; exact hermFun_isHermitian hH _
  have hA1 : opNormBound A 1 := by
    have h := opNormBound_smul_real_abs (((2 : ℝ) ^ p)⁻¹) hscale
    rw [abs_of_pos (inv_pos.mpr h2p_pos), inv_mul_cancel₀ (ne_of_gt h2p_pos)] at h
    exact h
  -- Note `hermFun hAh f = hermFun hH (fun x => f ((x - τ) / 2^p))` via polynomial/power identity
  -- Actually `nsMatStep^[S] A = hermFun hH (fun x => nsScalarIter S ((x - τ) / 2^p))` directly!
  have hns_H : hermFun hAh (nsScalarIter S) =
      hermFun hH (fun x => nsScalarIter S ((x - τ) / (2 : ℝ) ^ p)) := by
    rw [← nsMatStep_iter_hermFun hAh S]
    have haux : ∀ m : ℕ, nsMatStep^[m] A =
        hermFun hH (fun x => nsScalarIter m ((x - τ) / (2 : ℝ) ^ p)) := by
      intro m
      induction m with
      | zero => simpa [nsScalarIter] using hA_eq
      | succ m ih =>
          rw [Function.iterate_succ_apply', ih, nsMatStep_hermFun]
          exact hermFun_congr hH fun i => by simp [nsScalarIter, Function.iterate_succ_apply']
    exact haux S
  -- Bound initial shift rounding `A_int ≈ A` within `d / 2^L`
  set A_int := intMatShift p (intMatSub H_int (intMatScalar d τ_int))
  have hA_int_sym : IsSymmIntMat A_int :=
    isSymm_intMatShift p (isSymm_intMatSub hH_sym (isSymm_intMatScalar _))
  have hA_int_err : opNormBound (toComplexMat L A_int - A) ((d : ℝ) / (2 : ℝ) ^ L) := by
    have hsub : toComplexMat L (intMatSub H_int (intMatScalar d τ_int)) = H - (τ : ℂ) • 1 := by
      rw [toComplexMat_sub, toComplexMat_scalar]
    have h := opNormBound_intMatShift L p (intMatSub H_int (intMatScalar d τ_int))
    rw [hsub] at h
    exact h
  -- Apply `opNormBound_nsIter`
  have hsmall_half : (6 : ℝ) ^ S * ((d : ℝ) / (2 : ℝ) ^ L + 3 * (d : ℝ) / (2 : ℝ) ^ L) ≤ 1 / 2 := by
    have h4 : (d : ℝ) / (2 : ℝ) ^ L + 3 * (d : ℝ) / (2 : ℝ) ^ L = 4 * (d : ℝ) / (2 : ℝ) ^ L := by ring
    rw [h4]
    calc (6 : ℝ) ^ S * (4 * (d : ℝ) / (2 : ℝ) ^ L)
        ≤ (2 : ℝ)⁻¹ ^ (B + 1) := hL1
      _ ≤ (2 : ℝ)⁻¹ ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  have hNS := opNormBound_nsIter L hAh hA1 hA_int_sym hA_int_err S hsmall_half
  rw [hns_H] at hNS
  -- Bound exact `nsScalarIter S` vs `sgn` on eigenvalues of `H`
  have hSpec : opNormBound
      (hermFun hH (fun x => nsScalarIter S ((x - τ) / (2 : ℝ) ^ p)) -
        hermFun hH (fun x => if x < τ then -1 else 1))
      ((2 : ℝ)⁻¹ ^ (B + 2)) := by
    rw [hermFun_sub]
    refine hermFun_opNormBound hH (by positivity) fun i => ?_
    set x := (hH.eigenvalues i - τ) / (2 : ℝ) ^ p
    have hx_lo : (2 : ℝ)⁻¹ ^ k_gap ≤ |x| := by
      dsimp only [x]
      rw [abs_div, abs_of_pos h2p_pos, le_div_iff₀ h2p_pos, mul_comm]
      exact hgap i
    have hx_hi : |x| ≤ 1 := by
      set u : Fin d → ℂ := ⇑(hH.eigenvectorBasis i)
      have hu1 : vNormSq u = 1 := vNormSq_eigenvectorBasis hH i
      have hAu : A *ᵥ u = ((x : ℝ) : ℂ) • u := by
        have hHu : H *ᵥ u = ((hH.eigenvalues i : ℝ) : ℂ) • u := by
          simpa [u, RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis i
        dsimp only [A, x]
        ext k
        simp only [Matrix.smul_mulVec, sub_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, hHu]
        push_cast; ring
      have hns : vNormSq (A *ᵥ u) = x ^ 2 := by
        rw [hAu]
        unfold vNormSq
        have : ∑ k : Fin d, Complex.normSq ((x : ℂ) * u k) = x ^ 2 * vNormSq u := by
          unfold vNormSq; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by simp [map_mul, Complex.normSq_ofReal, sq]
        simpa [hu1] using this
      have h2 := hA1.2 u
      rw [hu1, mul_one, one_pow, hns] at h2
      have : |x| ^ 2 ≤ 1 ^ 2 := by rwa [sq_abs, one_pow]
      nlinarith [abs_nonneg x]
    have hconv := nsScalarIter_converge k_gap S₂ (B + 2) hS₂ hx_lo hx_hi
    have hcond : (if 0 < x then (1 : ℝ) else -1) = (if hH.eigenvalues i < τ then -1 else 1) := by
      by_cases hlt : hH.eigenvalues i < τ
      · have hxn : ¬ 0 < x := by
          dsimp only [x]; rw [not_lt]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) h2p_pos.le
        simp [hlt, hxn]
      · have hne : hH.eigenvalues i ≠ τ := by
          intro heq
          have h0 := hgap i
          rw [heq, sub_self, abs_zero] at h0
          have : (0 : ℝ) < (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_gap := by positivity
          linarith
        have hxp : 0 < x := div_pos (by linarith [lt_of_le_of_ne (le_of_not_gt hlt) hne.symm]) h2p_pos
        simp [hlt, hxp]
    rwa [← hcond]
  -- Combine `X_S` error with `P = (I - X_S) / 2`
  set X_S := nsIter L S A_int
  have hX_tot : opNormBound
      (toComplexMat L X_S - hermFun hH (fun x => if x < τ then -1 else 1))
      ((2 : ℝ)⁻¹ ^ (B + 1) + (2 : ℝ)⁻¹ ^ (B + 2)) := by
    have heq : toComplexMat L X_S - hermFun hH (fun x => if x < τ then -1 else 1) =
        (toComplexMat L X_S - hermFun hH (fun x => nsScalarIter S ((x - τ) / (2 : ℝ) ^ p))) +
        (hermFun hH (fun x => nsScalarIter S ((x - τ) / (2 : ℝ) ^ p)) -
          hermFun hH (fun x => if x < τ then -1 else 1)) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [heq]
    have hNS' : opNormBound
        (toComplexMat L X_S - hermFun hH (fun x => nsScalarIter S ((x - τ) / (2 : ℝ) ^ p)))
        ((2 : ℝ)⁻¹ ^ (B + 1)) := by
      refine opNormBound_mono hNS ?_
      have h4 : (d : ℝ) / (2 : ℝ) ^ L + 3 * (d : ℝ) / (2 : ℝ) ^ L = 4 * (d : ℝ) / (2 : ℝ) ^ L := by ring
      rw [h4]; exact hL1
    exact opNormBound_add hNS' hSpec
  -- Final shift by 1: `approxSpectralProj = intMatShift 1 (I - X_S)`
  have hP_exact : spectralProj hH τ =
      Complex.ofReal (2⁻¹ : ℝ) • ((1 : Matrix (Fin d) (Fin d) ℂ) -
        hermFun hH (fun x => if x < τ then -1 else 1)) := by
    unfold spectralProj
    rw [← hermFun_one hH, hermFun_sub, hermFun_smul_real]
    exact hermFun_congr hH fun i => by split_ifs <;> norm_num
  have hP_shift := opNormBound_intMatShift L 1 (intMatSub (intMatId d L) X_S)
  have hP_half : opNormBound
      (Complex.ofReal ((2 : ℝ) ^ 1)⁻¹ • toComplexMat L (intMatSub (intMatId d L) X_S) - spectralProj hH τ)
      ((2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (B + 1) + (2 : ℝ)⁻¹ ^ (B + 2))) := by
    have heq : Complex.ofReal ((2 : ℝ) ^ 1)⁻¹ • toComplexMat L (intMatSub (intMatId d L) X_S) - spectralProj hH τ =
        Complex.ofReal (2⁻¹ : ℝ) • (-(toComplexMat L X_S - hermFun hH (fun x => if x < τ then -1 else 1))) := by
      rw [toComplexMat_sub, toComplexMat_id, hP_exact, pow_one, ← smul_sub,
        sub_sub_sub_cancel_left, neg_sub]
    rw [heq]
    have h := opNormBound_smul_real_abs (2⁻¹ : ℝ) (opNormBound_neg hX_tot)
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2⁻¹ : ℝ))] at h
    exact h
  have hfinal_eq : toComplexMat L (approxSpectralProj L p S τ_int H_int) - spectralProj hH τ =
      (toComplexMat L (intMatShift 1 (intMatSub (intMatId d L) X_S)) -
        Complex.ofReal ((2 : ℝ) ^ 1)⁻¹ • toComplexMat L (intMatSub (intMatId d L) X_S)) +
      (Complex.ofReal ((2 : ℝ) ^ 1)⁻¹ • toComplexMat L (intMatSub (intMatId d L) X_S) - spectralProj hH τ) :=
    (sub_add_sub_cancel _ _ _).symm
  rw [hfinal_eq]
  refine opNormBound_mono (opNormBound_add hP_shift hP_half) ?_
  have hpow1 : (2 : ℝ)⁻¹ ^ (B + 1) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ B := by rw [pow_succ]; ring
  have hpow2 : (2 : ℝ)⁻¹ ^ (B + 2) = (4 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ B := by rw [pow_succ, pow_succ]; ring
  have hnn : 0 ≤ (2 : ℝ)⁻¹ ^ B := by positivity
  linarith

end NewtonSchulz

/-! ## Part 4: Ground-State Energy Approximation (Unconditional Bisection & Gapped Refinement) -/

section GroundEnergyApprox

/-- Single trace-bisection step on `[lo, hi]` (in fixed-point integer units scaled by `2^{-L}`):
    evaluates `tr2P = d * 2^L - Tr(nsIter L S ((H - mid I) / 2^p))` and updates the bracket
    preserving `lo / 2^L ≤ E_0(H) ≤ hi / 2^L`. -/
def bisectStep {d : ℕ} (L p S : ℕ) (δ_int : ℕ) (H_int : IntMat d) (st : ℤ × ℤ) : ℤ × ℤ :=
  let lo := st.1
  let hi := st.2
  let mid := div2Pow (lo + hi) 1
  let A_int := intMatShift p (intMatSub H_int (intMatScalar d mid))
  let X_S := nsIter L S A_int
  let tr2P := (d : ℤ) * (2 : ℤ) ^ L - intMatTrace X_S
  if (2 : ℤ) ^ L ≤ tr2P then
    (lo, min hi (mid + (δ_int : ℤ)))
  else
    (max lo (mid - (δ_int : ℤ)), hi)

/-- `T`-step unconditional Newton–Schulz trace-bisection for `matGroundEnergy H`, starting from
    `[-M_nat * 2^L, M_nat * 2^L]`. Returns the final integer bracket `(lo_T, hi_T)`. -/
def bisectGroundEnergyBracket {d : ℕ} (L p S T : ℕ) (M_nat δ_int : ℕ) (H_int : IntMat d) : ℤ × ℤ :=
  (bisectStep L p S δ_int H_int)^[T] (-((M_nat : ℤ) * (2 : ℤ) ^ L), (M_nat : ℤ) * (2 : ℤ) ^ L)

/-- Midpoint integer estimate of `matGroundEnergy H` (scaled by `2^{-L}`) from `T` bisection steps. -/
def bisectGroundEnergy {d : ℕ} (L p S T : ℕ) (M_nat δ_int : ℕ) (H_int : IntMat d) : ℤ :=
  let br := bisectGroundEnergyBracket L p S T M_nat δ_int H_int
  div2Pow (br.1 + br.2) 1

private lemma two_mul_div2Pow_one_bounds (z : ℤ) :
    z - 1 ≤ 2 * div2Pow z 1 ∧ 2 * div2Pow z 1 ≤ z + 1 := by
  have hmod : (2 : ℤ) * Int.tdiv z 2 + Int.tmod z 2 = z := Int.mul_tdiv_add_tmod z 2
  have hrem : |Int.tmod z 2| ≤ 1 := by
    cases z with
    | ofNat n =>
        have h1 : Int.tmod (Int.ofNat n) 2 = ((n % 2 : ℕ) : ℤ) := rfl
        have hlt : n % 2 < 2 := Nat.mod_lt n (by omega)
        rw [h1, abs_of_nonneg (Int.natCast_nonneg _)]; omega
    | negSucc n =>
        have h1 : Int.tmod (Int.negSucc n) 2 = -(((n + 1) % 2 : ℕ) : ℤ) := rfl
        have hlt : (n + 1) % 2 < 2 := Nat.mod_lt (n + 1) (by omega)
        rw [h1, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; omega
  unfold div2Pow
  simp only [pow_one]
  rw [abs_le] at hrem
  omega

/-- Key single-step trace test soundness lemma for unconditional bisection:
    for ANY `τ_int` with `|τ| ≤ M_nat` (NO gap assumption on `H`!):
    - If `τ ≤ E_0(H) - δ`, then `tr2P < 2^L`.
    - If `E_0(H) + δ ≤ τ`, then `2^L ≤ tr2P`. -/
lemma bisect_trace_test_sound {d : ℕ} (hd : 0 < d) (L p k_gap S₂ B_tr : ℕ)
    (M_nat δ_int : ℕ) (τ_int : ℤ) {H_int : IntMat d} (hH_sym : IsSymmIntMat H_int)
    (hH_bound : opNormBound (toComplexMat L H_int) (M_nat : ℝ))
    (hp : 2 * (M_nat : ℝ) ≤ (2 : ℝ) ^ p)
    (hτ_bound : |(τ_int : ℝ) / (2 : ℝ) ^ L| ≤ (M_nat : ℝ))
    (hgap_scale : (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_gap ≤ (δ_int : ℝ) / (2 : ℝ) ^ L)
    (hS₂ : 3 * B_tr ≤ 2 ^ S₂)
    (hB_tr : (d : ℝ) * (2 : ℝ)⁻¹ ^ B_tr ≤ 1 / 4)
    (hL : (d : ℝ) * ((6 : ℝ) ^ (4 * k_gap + S₂) * (4 * (d : ℝ) / (2 : ℝ) ^ L)) ≤ 1 / 4) :
    let S := 4 * k_gap + S₂
    let A_int := intMatShift p (intMatSub H_int (intMatScalar d τ_int))
    let X_S := nsIter L S A_int
    let tr2P : ℤ := (d : ℤ) * (2 : ℤ) ^ L - intMatTrace X_S
    let τ : ℝ := (τ_int : ℝ) / (2 : ℝ) ^ L
    let δ : ℝ := (δ_int : ℝ) / (2 : ℝ) ^ L
    let E0 := matGroundEnergy (toComplexMat L H_int)
    (τ ≤ E0 - δ → tr2P < (2 : ℤ) ^ L) ∧
    (E0 + δ ≤ τ → (2 : ℤ) ^ L ≤ tr2P) := by
  intro S A_int X_S tr2P τ δ E0
  have hH := toComplexMat_isHermitian L hH_sym
  set H := toComplexMat L H_int
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := pow_pos (by norm_num) L
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := pow_pos (by norm_num) p
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hHτ_bound : opNormBound (H - (τ : ℂ) • 1) ((2 : ℝ) ^ p) := by
    have hτ1 : opNormBound ((τ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) (M_nat : ℝ) := by
      have h := opNormBound_smul_real_abs τ (opNormBound_one (d := d))
      rw [mul_one] at h
      exact opNormBound_mono h hτ_bound
    exact opNormBound_mono (opNormBound_sub hH_bound hτ1) (by linarith)
  set A : Matrix (Fin d) (Fin d) ℂ := Complex.ofReal ((2 : ℝ) ^ p)⁻¹ • (H - (τ : ℂ) • 1)
  have hA_eq : A = hermFun hH (fun x => (x - τ) / (2 : ℝ) ^ p) := by
    have hτ1 : (τ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = hermFun hH (fun _ => τ) := by
      rw [← hermFun_one hH, hermFun_smul_real]
      exact hermFun_congr hH fun _ => by ring
    calc A = Complex.ofReal ((2 : ℝ) ^ p)⁻¹ • (hermFun hH id - hermFun hH (fun _ => τ)) := by
              rw [hermFun_id hH, ← hτ1]
      _ = hermFun hH (fun x => ((2 : ℝ) ^ p)⁻¹ * (x - τ)) := by
              rw [hermFun_sub, hermFun_smul_real]; rfl
      _ = hermFun hH (fun x => (x - τ) / (2 : ℝ) ^ p) :=
              hermFun_congr hH fun i => by ring
  have hAh : A.IsHermitian := by rw [hA_eq]; exact hermFun_isHermitian hH _
  have hA1 : opNormBound A 1 := by
    have h := opNormBound_smul_real_abs (((2 : ℝ) ^ p)⁻¹) hHτ_bound
    rw [abs_of_pos (inv_pos.mpr h2p_pos), inv_mul_cancel₀ (ne_of_gt h2p_pos)] at h
    exact h
  have hns_H : hermFun hAh (nsScalarIter S) =
      hermFun hH (fun x => nsScalarIter S ((x - τ) / (2 : ℝ) ^ p)) := by
    rw [← nsMatStep_iter_hermFun hAh S]
    have haux : ∀ m : ℕ, nsMatStep^[m] A =
        hermFun hH (fun x => nsScalarIter m ((x - τ) / (2 : ℝ) ^ p)) := by
      intro m
      induction m with
      | zero => simpa [nsScalarIter] using hA_eq
      | succ m ih =>
          rw [Function.iterate_succ_apply', ih, nsMatStep_hermFun]
          exact hermFun_congr hH fun i => by simp [nsScalarIter, Function.iterate_succ_apply']
    exact haux S
  have hA_int_sym : IsSymmIntMat A_int :=
    isSymm_intMatShift p (isSymm_intMatSub hH_sym (isSymm_intMatScalar _))
  have hA_int_err : opNormBound (toComplexMat L A_int - A) ((d : ℝ) / (2 : ℝ) ^ L) := by
    have hsub : toComplexMat L (intMatSub H_int (intMatScalar d τ_int)) = H - (τ : ℂ) • 1 := by
      rw [toComplexMat_sub, toComplexMat_scalar]
    have h := opNormBound_intMatShift L p (intMatSub H_int (intMatScalar d τ_int))
    rw [hsub] at h; exact h
  have hη_le : (6 : ℝ) ^ S * ((d : ℝ) / (2 : ℝ) ^ L + 3 * (d : ℝ) / (2 : ℝ) ^ L) ≤ 1 / 4 := by
    have h4 : (d : ℝ) / (2 : ℝ) ^ L + 3 * (d : ℝ) / (2 : ℝ) ^ L = 4 * (d : ℝ) / (2 : ℝ) ^ L := by ring
    rw [h4]
    have hnn : 0 ≤ (6 : ℝ) ^ S * (4 * (d : ℝ) / (2 : ℝ) ^ L) := by positivity
    nlinarith
  have hNS := opNormBound_nsIter L hAh hA1 hA_int_sym hA_int_err S (by linarith)
  rw [hns_H] at hNS
  -- Trace approximation: `|tr2P / 2^L - ∑ i, (1 - nsScalarIter S ((λ_i - τ)/2^p))| ≤ 1/4`
  have htr_diff :
      |((tr2P : ℝ) / (2 : ℝ) ^ L) -
        ∑ i : Fin d, (1 - nsScalarIter S ((hH.eigenvalues i - τ) / (2 : ℝ) ^ p))| ≤ 1 / 4 := by
    have htr_exact :
        (((1 : Matrix (Fin d) (Fin d) ℂ) - hermFun hH (fun x => nsScalarIter S ((x - τ) / (2 : ℝ) ^ p))).trace).re =
        ∑ i : Fin d, (1 - nsScalarIter S ((hH.eigenvalues i - τ) / (2 : ℝ) ^ p)) := by
      rw [← hermFun_one hH, hermFun_sub, hermFun_trace_re]
    have htr_approx :
        ((tr2P : ℝ) / (2 : ℝ) ^ L) =
        (((1 : Matrix (Fin d) (Fin d) ℂ) - toComplexMat L X_S).trace).re := by
      dsimp only [tr2P]
      rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, sub_div,
        mul_div_cancel_right₀ _ (ne_of_gt h2L_pos), intMatTrace_eq L X_S]
      simp [Matrix.trace_sub, Matrix.trace_one, Complex.sub_re]
    rw [htr_approx, ← htr_exact, ← Complex.sub_re, ← Matrix.trace_sub]
    have hsub_mat : ((1 : Matrix (Fin d) (Fin d) ℂ) - toComplexMat L X_S) -
        (1 - hermFun hH (fun x => nsScalarIter S ((x - τ) / (2 : ℝ) ^ p))) =
        -(toComplexMat L X_S - hermFun hH (fun x => nsScalarIter S ((x - τ) / (2 : ℝ) ^ p))) := by
      rw [sub_sub_sub_cancel_left, neg_sub]
    rw [hsub_mat]
    have htb := trace_re_abs_le_of_opNormBound (opNormBound_neg hNS)
    have h4 : (d : ℝ) / (2 : ℝ) ^ L + 3 * (d : ℝ) / (2 : ℝ) ^ L = 4 * (d : ℝ) / (2 : ℝ) ^ L := by ring
    rw [h4] at htb
    exact htb.trans hL
  -- Every eigenvalue `λ_i` has `|(λ_i - τ)/2^p| ≤ 1`
  have hx_le1 : ∀ i : Fin d, |(hH.eigenvalues i - τ) / (2 : ℝ) ^ p| ≤ 1 := by
    intro i
    have hi : |hH.eigenvalues i| ≤ (M_nat : ℝ) := eigenvalues_abs_le_of_opNormBound hH hH_bound i
    rw [abs_div, abs_of_pos h2p_pos, div_le_one h2p_pos]
    have h1 := abs_sub (hH.eigenvalues i) τ
    linarith
  constructor
  · -- Case 1: `τ ≤ E0 - δ` ⇒ `tr2P < 2^L`
    intro hle
    have hsum_le : ∑ i : Fin d, (1 - nsScalarIter S ((hH.eigenvalues i - τ) / (2 : ℝ) ^ p)) ≤ 1 / 4 := by
      calc ∑ i : Fin d, (1 - nsScalarIter S ((hH.eigenvalues i - τ) / (2 : ℝ) ^ p))
          ≤ ∑ _i : Fin d, (2 : ℝ)⁻¹ ^ B_tr := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hE0_le : E0 ≤ hH.eigenvalues i := matGroundEnergy_le_eigenvalue hH i
            set x := (hH.eigenvalues i - τ) / (2 : ℝ) ^ p
            have hx_pos : 0 < x := by
              have hpos : 0 < (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_gap := by positivity
              have hδ_pos : 0 < δ := lt_of_lt_of_le hpos hgap_scale
              exact div_pos (by linarith) h2p_pos
            have hx_lo : (2 : ℝ)⁻¹ ^ k_gap ≤ |x| := by
              rw [abs_of_pos hx_pos, le_div_iff₀ h2p_pos, mul_comm]
              linarith [hgap_scale]
            have hconv := nsScalarIter_converge k_gap S₂ B_tr hS₂ hx_lo (hx_le1 i)
            simp only [hx_pos, ↓reduceIte] at hconv
            linarith [(abs_le.mp hconv).1]
        _ = (d : ℝ) * (2 : ℝ)⁻¹ ^ B_tr := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 / 4 := hB_tr
    have hlt_real : (tr2P : ℝ) / (2 : ℝ) ^ L < 1 := by
      linarith [(abs_le.mp htr_diff).2]
    rw [div_lt_one h2L_pos] at hlt_real
    have : (tr2P : ℝ) < (((2 : ℤ) ^ L : ℤ) : ℝ) := by simpa using hlt_real
    exact_mod_cast this
  · -- Case 2: `E0 + δ ≤ τ` ⇒ `2^L ≤ tr2P`
    intro hge
    obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_matGroundEnergy hd hH
    have hB_single : (2 : ℝ)⁻¹ ^ B_tr ≤ 1 / 4 := by
      have hnn : 0 ≤ (2 : ℝ)⁻¹ ^ B_tr := by positivity
      nlinarith
    have hterm_i0 : 7 / 4 ≤ 1 - nsScalarIter S ((hH.eigenvalues i₀ - τ) / (2 : ℝ) ^ p) := by
      set x := (hH.eigenvalues i₀ - τ) / (2 : ℝ) ^ p
      have hx_neg : x < 0 := by
        have hpos : 0 < (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_gap := by positivity
        have hδ_pos : 0 < δ := lt_of_lt_of_le hpos hgap_scale
        exact div_neg_of_neg_of_pos (by linarith) h2p_pos
      have hx_lo : (2 : ℝ)⁻¹ ^ k_gap ≤ |x| := by
        rw [abs_of_neg hx_neg]
        dsimp only [x]
        rw [← neg_div, le_div_iff₀ h2p_pos, mul_comm]
        linarith [hgap_scale]
      have hconv := nsScalarIter_converge k_gap S₂ B_tr hS₂ hx_lo (hx_le1 i₀)
      have hnotpos : ¬ 0 < x := not_lt.mpr hx_neg.le
      simp only [hnotpos, ↓reduceIte] at hconv
      linarith [(abs_le.mp hconv).2]
    have hsum_ge : 7 / 4 ≤ ∑ i : Fin d, (1 - nsScalarIter S ((hH.eigenvalues i - τ) / (2 : ℝ) ^ p)) := by
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          0 ≤ 1 - nsScalarIter S ((hH.eigenvalues i - τ) / (2 : ℝ) ^ p) := fun i _ => by
        have hmem := nsScalarIter_mem_Icc S (hx_le1 i)
        linarith [(abs_le.mp hmem).2]
      exact hterm_i0.trans (Finset.single_le_sum hnonneg (Finset.mem_univ i₀))
    have hge_real : (1 : ℝ) ≤ (tr2P : ℝ) / (2 : ℝ) ^ L := by
      linarith [(abs_le.mp htr_diff).1]
    rw [one_le_div h2L_pos] at hge_real
    have : (((2 : ℤ) ^ L : ℤ) : ℝ) ≤ (tr2P : ℝ) := by simpa using hge_real
    exact_mod_cast this

/-- **Unconditional Ground-Energy Bisection Error Theorem (`bisectGroundEnergy_error`)**:
    For ANY real symmetric matrix `H` (`d ≥ 1`, `‖H‖ ≤ M_nat`) with ZERO spectral gap assumption,
    `T` steps of `bisectGroundEnergy` locate `matGroundEnergy H` to error:
    `|bisectGroundEnergy / 2^L - matGroundEnergy H| ≤ M_nat / 2^T + (δ_int + 2) / 2^L`! -/
theorem bisectGroundEnergy_error {d : ℕ} (hd : 0 < d) (L p k_gap S₂ B_tr T : ℕ)
    (M_nat δ_int : ℕ) {H_int : IntMat d} (hH_sym : IsSymmIntMat H_int)
    (hH_bound : opNormBound (toComplexMat L H_int) (M_nat : ℝ))
    (hp : 2 * (M_nat : ℝ) ≤ (2 : ℝ) ^ p)
    (hgap_scale : (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_gap ≤ (δ_int : ℝ) / (2 : ℝ) ^ L)
    (hS₂ : 3 * B_tr ≤ 2 ^ S₂)
    (hB_tr : (d : ℝ) * (2 : ℝ)⁻¹ ^ B_tr ≤ 1 / 4)
    (hL : (d : ℝ) * ((6 : ℝ) ^ (4 * k_gap + S₂) * (4 * (d : ℝ) / (2 : ℝ) ^ L)) ≤ 1 / 4) :
    let S := 4 * k_gap + S₂
    |(bisectGroundEnergy L p S T M_nat δ_int H_int : ℝ) / (2 : ℝ) ^ L -
      matGroundEnergy (toComplexMat L H_int)| ≤
      (M_nat : ℝ) / (2 : ℝ) ^ T + ((δ_int : ℝ) + 2) / (2 : ℝ) ^ L := by
  intro S
  have hH := toComplexMat_isHermitian L hH_sym
  set E0 := matGroundEnergy (toComplexMat L H_int)
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := pow_pos (by norm_num) L
  set M_int : ℤ := (M_nat : ℤ) * (2 : ℤ) ^ L
  -- Loop invariant on bracket `(lo, hi)` after `t` steps:
  have hinv : ∀ t : ℕ,
      let br := (bisectStep L p S δ_int H_int)^[t] (-M_int, M_int);
      -M_int ≤ br.1 ∧ br.2 ≤ M_int ∧
      (br.1 : ℝ) / (2 : ℝ) ^ L ≤ E0 ∧ E0 ≤ (br.2 : ℝ) / (2 : ℝ) ^ L ∧
      ((br.2 - br.1 : ℤ) : ℝ) ≤ (2 * (M_int : ℝ)) / (2 : ℝ) ^ t + 2 * ((δ_int : ℝ) + 1) := by
    intro t
    induction t with
    | zero =>
        simp only [Function.iterate_zero, id_eq, pow_zero, div_one]
        have hE0 := matGroundEnergy_abs_le_of_opNormBound hd hH hH_bound
        rw [abs_le] at hE0
        have hM_eq : (M_int : ℝ) / (2 : ℝ) ^ L = (M_nat : ℝ) := by
          dsimp only [M_int]; push_cast; exact mul_div_cancel_right₀ _ (ne_of_gt h2L_pos)
        refine ⟨le_rfl, le_rfl, ?_, ?_, ?_⟩
        · rw [Int.cast_neg, neg_div, hM_eq]; exact hE0.1
        · rw [hM_eq]; exact hE0.2
        · push_cast; linarith [show (0 : ℝ) ≤ (δ_int : ℝ) + 1 by positivity]
    | succ t ih =>
        set br := (bisectStep L p S δ_int H_int)^[t] (-M_int, M_int)
        obtain ⟨hlo_M, hhi_M, hlo_E, hhi_E, hwidth⟩ := ih
        have hstep_eq : (bisectStep L p S δ_int H_int)^[t + 1] (-M_int, M_int) =
            bisectStep L p S δ_int H_int br := Function.iterate_succ_apply' _ _ _
        rw [hstep_eq]
        set lo := br.1
        set hi := br.2
        set mid := div2Pow (lo + hi) 1
        have ⟨hmid_lo, hmid_hi⟩ := two_mul_div2Pow_one_bounds (lo + hi)
        have hlo_le_hi : lo ≤ hi := by
          have hr : (lo : ℝ) / (2 : ℝ) ^ L ≤ (hi : ℝ) / (2 : ℝ) ^ L := hlo_E.trans hhi_E
          have hr' : (lo : ℝ) ≤ (hi : ℝ) := (div_le_div_iff_of_pos_right h2L_pos).mp hr
          exact_mod_cast hr'
        -- `|mid| ≤ M_int`
        have hmid_bound : |(mid : ℝ) / (2 : ℝ) ^ L| ≤ (M_nat : ℝ) := by
          have h1 : -M_int ≤ mid := by omega
          have h2 : mid ≤ M_int := by omega
          have h1r : -(M_int : ℝ) ≤ (mid : ℝ) := by exact_mod_cast h1
          have h2r : (mid : ℝ) ≤ (M_int : ℝ) := by exact_mod_cast h2
          rw [abs_div, abs_of_pos h2L_pos, div_le_iff₀ h2L_pos, abs_le]
          have hMcast : (M_nat : ℝ) * (2 : ℝ) ^ L = (M_int : ℝ) := by dsimp only [M_int]; push_cast; rfl
          rw [hMcast]; exact ⟨h1r, h2r⟩
        have hsound := bisect_trace_test_sound hd L p k_gap S₂ B_tr M_nat δ_int mid hH_sym
          hH_bound hp hmid_bound hgap_scale hS₂ hB_tr hL
        unfold bisectStep
        dsimp only
        split_ifs with htr
        · -- `2^L ≤ tr2P`: `E0 < mid/2^L + δ`, so `hi' = min hi (mid + δ_int)`
          have hE0_le_mid : E0 ≤ ((mid + (δ_int : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ L := by
            by_contra hlt
            push Not at hlt
            have hle : (mid : ℝ) / (2 : ℝ) ^ L ≤ E0 - (δ_int : ℝ) / (2 : ℝ) ^ L := by
              rw [Int.cast_add, Int.cast_natCast, add_div] at hlt; linarith
            have hcontra : (d : ℤ) * (2 : ℤ) ^ L - intMatTrace (nsIter L S
                (intMatShift p (intMatSub H_int (intMatScalar d mid)))) < (2 : ℤ) ^ L :=
              hsound.1 hle
            exact not_lt_of_ge htr hcontra
          refine ⟨hlo_M, (min_le_left _ _).trans hhi_M, hlo_E, ?_, ?_⟩
          · rw [le_div_iff₀ h2L_pos, Int.cast_min]
            exact le_min ((le_div_iff₀ h2L_pos).mp hhi_E) ((le_div_iff₀ h2L_pos).mp hE0_le_mid)
          · have h2w : (2 : ℤ) * (min hi (mid + (δ_int : ℤ)) - lo) ≤ (hi - lo) + 2 * (δ_int : ℤ) + 1 := by
              have hmin : min hi (mid + (δ_int : ℤ)) ≤ mid + (δ_int : ℤ) := min_le_right _ _
              omega
            have h2wr : 2 * ((min hi (mid + (δ_int : ℤ)) - lo : ℤ) : ℝ) ≤
                ((hi - lo : ℤ) : ℝ) + 2 * (δ_int : ℝ) + 1 := by exact_mod_cast h2w
            have hpow : (2 : ℝ) ^ (t + 1) = (2 : ℝ) ^ t * 2 := pow_succ 2 t
            rw [hpow, ← div_div]
            linarith
        · -- `tr2P < 2^L`: `mid/2^L - δ < E0`, so `lo' = max lo (mid - δ_int)`
          have hmid_le_E0 : ((mid - (δ_int : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ L ≤ E0 := by
            by_contra hlt
            push Not at hlt
            have hge : E0 + (δ_int : ℝ) / (2 : ℝ) ^ L ≤ (mid : ℝ) / (2 : ℝ) ^ L := by
              rw [Int.cast_sub, Int.cast_natCast, sub_div] at hlt; linarith
            have hcontra : (2 : ℤ) ^ L ≤ (d : ℤ) * (2 : ℤ) ^ L - intMatTrace (nsIter L S
                (intMatShift p (intMatSub H_int (intMatScalar d mid)))) :=
              hsound.2 hge
            exact htr hcontra
          refine ⟨le_trans hlo_M (le_max_left _ _), hhi_M, ?_, hhi_E, ?_⟩
          · rw [div_le_iff₀ h2L_pos, Int.cast_max]
            exact max_le ((div_le_iff₀ h2L_pos).mp hlo_E) ((div_le_iff₀ h2L_pos).mp hmid_le_E0)
          · have h2w : (2 : ℤ) * (hi - max lo (mid - (δ_int : ℤ))) ≤ (hi - lo) + 2 * (δ_int : ℤ) + 1 := by
              have hmax : mid - (δ_int : ℤ) ≤ max lo (mid - (δ_int : ℤ)) := le_max_right _ _
              omega
            have h2wr : 2 * ((hi - max lo (mid - (δ_int : ℤ)) : ℤ) : ℝ) ≤
                ((hi - lo : ℤ) : ℝ) + 2 * (δ_int : ℝ) + 1 := by exact_mod_cast h2w
            have hpow : (2 : ℝ) ^ (t + 1) = (2 : ℝ) ^ t * 2 := pow_succ 2 t
            rw [hpow, ← div_div]
            linarith
  obtain ⟨_, _, hlo_E, hhi_E, hwidth⟩ := hinv T
  set br := bisectGroundEnergyBracket L p S T M_nat δ_int H_int
  have hmid_err := div2Pow_error (br.1 + br.2) 1
  rw [pow_one] at hmid_err
  -- `|div2Pow (lo+hi) 1 / 2^L - (lo+hi)/(2*2^L)| ≤ 1 / 2^L`
  have h1 : |(bisectGroundEnergy L p S T M_nat δ_int H_int : ℝ) / (2 : ℝ) ^ L -
      ((br.1 : ℝ) + (br.2 : ℝ)) / (2 * (2 : ℝ) ^ L)| ≤ 1 / (2 : ℝ) ^ L := by
    have heq : (bisectGroundEnergy L p S T M_nat δ_int H_int : ℝ) / (2 : ℝ) ^ L -
        ((br.1 : ℝ) + (br.2 : ℝ)) / (2 * (2 : ℝ) ^ L) =
        ((div2Pow (br.1 + br.2) 1 : ℝ) - ((br.1 + br.2 : ℤ) : ℝ) / 2) / (2 : ℝ) ^ L := by
      unfold bisectGroundEnergy; push_cast; ring
    rw [heq, abs_div, abs_of_pos h2L_pos]
    exact div_le_div_of_nonneg_right hmid_err (le_of_lt h2L_pos)
  -- `|(lo+hi)/(2*2^L) - E0| ≤ (hi - lo)/(2*2^L)`
  have h2 : |((br.1 : ℝ) + (br.2 : ℝ)) / (2 * (2 : ℝ) ^ L) - E0| ≤
      ((br.2 - br.1 : ℤ) : ℝ) / (2 * (2 : ℝ) ^ L) := by
    have hlo' : (br.1 : ℝ) / (2 : ℝ) ^ L ≤ E0 := hlo_E
    have hhi' : E0 ≤ (br.2 : ℝ) / (2 : ℝ) ^ L := hhi_E
    rw [abs_le, Int.cast_sub]
    have hdiv : ∀ a b : ℝ, (a + b) / (2 * (2 : ℝ) ^ L) = (a / (2 : ℝ) ^ L + b / (2 : ℝ) ^ L) / 2 := by
      intro a b; ring
    have hdiv2 : ((br.2 : ℝ) - (br.1 : ℝ)) / (2 * (2 : ℝ) ^ L) =
        ((br.2 : ℝ) / (2 : ℝ) ^ L - (br.1 : ℝ) / (2 : ℝ) ^ L) / 2 := by ring
    rw [hdiv, hdiv2]
    constructor <;> linarith
  have h3 : ((br.2 - br.1 : ℤ) : ℝ) / (2 * (2 : ℝ) ^ L) ≤
      (M_nat : ℝ) / (2 : ℝ) ^ T + ((δ_int : ℝ) + 1) / (2 : ℝ) ^ L := by
    have hden : 0 < 2 * (2 : ℝ) ^ L := by positivity
    have hMcast : (M_int : ℝ) = (M_nat : ℝ) * (2 : ℝ) ^ L := by dsimp only [M_int]; push_cast; rfl
    rw [hMcast] at hwidth
    calc ((br.2 - br.1 : ℤ) : ℝ) / (2 * (2 : ℝ) ^ L)
        ≤ (2 * ((M_nat : ℝ) * (2 : ℝ) ^ L) / (2 : ℝ) ^ T + 2 * ((δ_int : ℝ) + 1)) / (2 * (2 : ℝ) ^ L) :=
          div_le_div_of_nonneg_right hwidth (le_of_lt hden)
      _ = (M_nat : ℝ) / (2 : ℝ) ^ T + ((δ_int : ℝ) + 1) / (2 : ℝ) ^ L := by
          field_simp [ne_of_gt h2L_pos]
  have htri := abs_sub_le ((bisectGroundEnergy L p S T M_nat δ_int H_int : ℝ) / (2 : ℝ) ^ L)
    (((br.1 : ℝ) + (br.2 : ℝ)) / (2 * (2 : ℝ) ^ L)) E0
  have hadd : 1 / (2 : ℝ) ^ L + ((δ_int : ℝ) + 1) / (2 : ℝ) ^ L = ((δ_int : ℝ) + 2) / (2 : ℝ) ^ L := by ring
  linarith

/-- Rounded ground-space degeneracy `round(Tr(P̃))` computed from fixed-point `P_int`. -/
def approxDegeneracy {d : ℕ} (L : ℕ) (P_int : IntMat d) : ℕ :=
  ((2 * intMatTrace P_int + (2 : ℤ) ^ L) / ((2 : ℤ) ^ (L + 1))).toNat

/-- **Gapped High-Precision Ground-Energy Recovery (`approxGroundEnergyGapped_error`)**:
    Given `P_int` approximating `spectralProj hH τ` to operator-norm error `ε` (with `d * ε < 1/2`),
    where `τ` strictly separates the ground energy `E₀` from all excited eigenvalues:
    1. `approxDegeneracy L P_int` recovers the EXACT ground-space degeneracy `r ≥ 1`, AND
    2. `intMatFrobInner P_int H_int / (r * 2^{2L})` approximates `matGroundEnergy H` to error
       `≤ d * M * ε`! -/
theorem approxGroundEnergyGapped_error {d : ℕ} (hd : 0 < d) (L : ℕ) {H_int P_int : IntMat d}
    (hH_sym : IsSymmIntMat H_int) {M ε τ : ℝ}
    (hH_bound : opNormBound (toComplexMat L H_int) M)
    (hE0_lt : matGroundEnergy (toComplexMat L H_int) < τ)
    (hsep : ∀ i : Fin d, (toComplexMat_isHermitian L hH_sym).eigenvalues i < τ →
      (toComplexMat_isHermitian L hH_sym).eigenvalues i = matGroundEnergy (toComplexMat L H_int))
    (hP_approx : opNormBound
      (toComplexMat L P_int - spectralProj (toComplexMat_isHermitian L hH_sym) τ) ε)
    (hε_small : (d : ℝ) * ε < 1 / 2) :
    let hH := toComplexMat_isHermitian L hH_sym
    let r := approxDegeneracy L P_int
    r = (Finset.univ.filter fun i : Fin d => hH.eigenvalues i < τ).card ∧
    1 ≤ r ∧
    |(intMatFrobInner P_int H_int : ℝ) / ((r : ℝ) * (2 : ℝ) ^ (2 * L)) -
      matGroundEnergy (toComplexMat L H_int)| ≤ (d : ℝ) * M * ε := by
  intro hH r
  set H := toComplexMat L H_int
  set P := spectralProj hH τ
  set E0 := matGroundEnergy H
  set S_low := Finset.univ.filter fun i : Fin d => hH.eigenvalues i < τ
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := pow_pos (by norm_num) L
  -- 1. `S_low.card ≥ 1`
  have hcard_ge1 : 1 ≤ S_low.card := by
    obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_matGroundEnergy hd hH
    have hmem : i₀ ∈ S_low := by
      simp only [S_low, Finset.mem_filter, Finset.mem_univ, true_and, hi₀]; exact hE0_lt
    exact Finset.one_le_card.mpr ⟨i₀, hmem⟩
  -- 2. `Tr(P) = S_low.card`
  have htrP : (P.trace).re = (S_low.card : ℝ) := by
    unfold P spectralProj
    rw [hermFun_trace_re]
    simp only [S_low, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  -- 3. `|Tr(P_int) - S_low.card| ≤ d * ε < 1/2` ⇒ `r = S_low.card`
  have htr_err : |((intMatTrace P_int : ℝ) / (2 : ℝ) ^ L) - (S_low.card : ℝ)| ≤ (d : ℝ) * ε := by
    rw [intMatTrace_eq L P_int, ← htrP, ← Complex.sub_re, ← Matrix.trace_sub]
    exact trace_re_abs_le_of_opNormBound hP_approx
  have hr_eq : r = S_low.card := by
    have hlt : |((intMatTrace P_int : ℝ) / (2 : ℝ) ^ L) - (S_low.card : ℝ)| < 1 / 2 :=
      lt_of_le_of_lt htr_err hε_small
    rw [abs_lt] at hlt
    have hlo : (S_low.card : ℝ) * (2 : ℝ) ^ (L + 1) <
        2 * (intMatTrace P_int : ℝ) + (2 : ℝ) ^ L := by
      rw [pow_succ]; have := hlt.1; rw [lt_sub_iff_add_lt, lt_div_iff₀ h2L_pos] at this; linarith
    have hhi : 2 * (intMatTrace P_int : ℝ) + (2 : ℝ) ^ L <
        ((S_low.card : ℝ) + 1) * (2 : ℝ) ^ (L + 1) := by
      rw [pow_succ]; have := hlt.2; rw [sub_lt_iff_lt_add, div_lt_iff₀ h2L_pos] at this; linarith
    have hlo_z : (S_low.card : ℤ) * (2 : ℤ) ^ (L + 1) < 2 * intMatTrace P_int + (2 : ℤ) ^ L := by
      exact_mod_cast hlo
    have hhi_z : 2 * intMatTrace P_int + (2 : ℤ) ^ L < ((S_low.card : ℤ) + 1) * (2 : ℤ) ^ (L + 1) := by
      exact_mod_cast hhi
    have hm_pos : (0 : ℤ) < (2 : ℤ) ^ (L + 1) := pow_pos (by norm_num) (L + 1)
    have hdiv_eq : (2 * intMatTrace P_int + (2 : ℤ) ^ L) / ((2 : ℤ) ^ (L + 1)) =
        (S_low.card : ℤ) := by
      have h1 := Int.mul_ediv_add_emod (2 * intMatTrace P_int + (2 : ℤ) ^ L) ((2 : ℤ) ^ (L + 1))
      have h2 := Int.emod_nonneg (2 * intMatTrace P_int + (2 : ℤ) ^ L) (ne_of_gt hm_pos)
      have h3 := Int.emod_lt_of_pos (2 * intMatTrace P_int + (2 : ℤ) ^ L) hm_pos
      nlinarith
    dsimp only [r, approxDegeneracy]
    rw [hdiv_eq]
    simp
  -- 4. `Tr(P * H) = S_low.card * E0`
  have htrPH : ((P * H).trace).re = (S_low.card : ℝ) * E0 := by
    have hPH : P * H = hermFun hH (fun x => (if x < τ then 1 else 0) * x) := by
      calc P * H
          = hermFun hH (fun x => if x < τ then 1 else 0) * hermFun hH id := by
              rw [hermFun_id hH]; rfl
        _ = hermFun hH (fun x => (if x < τ then 1 else 0) * x) := by
              rw [hermFun_mul]; rfl
    rw [hPH, hermFun_trace_re]
    have hsum : ∑ i : Fin d, (if hH.eigenvalues i < τ then (1 : ℝ) else 0) * hH.eigenvalues i =
        ∑ i : Fin d, if hH.eigenvalues i < τ then E0 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hlt
      · rw [one_mul, hsep i hlt]
      · rw [zero_mul]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  -- 5. `|Tr(P_int * H) - r * E0| ≤ d * ε * M` ⇒ divide by `r ≥ 1`
  have hPH_err : opNormBound (toComplexMat L P_int * H - P * H) (ε * M) := by
    rw [← Matrix.sub_mul]
    exact opNormBound_mul hP_approx hH_bound
  have htrPH_err :
      |((intMatFrobInner P_int H_int : ℝ) / (2 : ℝ) ^ (2 * L)) - (S_low.card : ℝ) * E0| ≤
      (d : ℝ) * (ε * M) := by
    rw [intMatFrobInner_eq L P_int H_int, ← htrPH, ← Complex.sub_re, ← Matrix.trace_sub]
    exact trace_re_abs_le_of_opNormBound hPH_err
  refine ⟨hr_eq, hr_eq ▸ hcard_ge1, ?_⟩
  rw [hr_eq]
  have hr_pos : (0 : ℝ) < (S_low.card : ℝ) := by exact_mod_cast hcard_ge1
  have hr_ge1 : (1 : ℝ) ≤ (S_low.card : ℝ) := by exact_mod_cast hcard_ge1
  have hrew : (intMatFrobInner P_int H_int : ℝ) / ((S_low.card : ℝ) * (2 : ℝ) ^ (2 * L)) - E0 =
      ((intMatFrobInner P_int H_int : ℝ) / (2 : ℝ) ^ (2 * L) - (S_low.card : ℝ) * E0) / (S_low.card : ℝ) := by
    field_simp [ne_of_gt hr_pos]
  rw [hrew, abs_div, abs_of_pos hr_pos]
  have hnn : 0 ≤ (d : ℝ) * (ε * M) := mul_nonneg (Nat.cast_nonneg d) (mul_nonneg hP_approx.1 hH_bound.1)
  calc |((intMatFrobInner P_int H_int : ℝ) / (2 : ℝ) ^ (2 * L)) - (S_low.card : ℝ) * E0| / (S_low.card : ℝ)
      ≤ ((d : ℝ) * (ε * M)) / (S_low.card : ℝ) := div_le_div_of_nonneg_right htrPH_err hr_pos.le
    _ ≤ (d : ℝ) * (ε * M) := div_le_self hnn hr_ge1
    _ = (d : ℝ) * M * ε := by ring

/-- **Two-Stage Gap-Only Ground-Energy Approximation (`approxGroundEnergyFromGap_error`)**:
    Given ONLY `‖H‖ ≤ M_nat` and a spectral gap `Δ > 0` above `E₀` (NO prior knowledge of `E₀`
    or the ground-space degeneracy `r`!):
    1. Stage 1 (`bisectGroundEnergy`) locates `E_est` within `Δ / 4` of `E₀`.
    2. Stage 2 (`approxSpectralProj` at `τ = E_est + Δ/2` + `approxGroundEnergyGapped`)
       recovers the exact ground-space degeneracy `r ≥ 1` and approximates `matGroundEnergy H`
       to exponential precision `(d * M_nat) * 2^{-B}` in `O(log(M/Δ) + log B)` steps! -/
theorem approxGroundEnergyFromGap_error {d : ℕ} (hd : 0 < d)
    (L p k_bis S₂_bis B_tr T k_ref S₂_ref B : ℕ)
    (M_nat δ_int Δ_half_int : ℕ) {Δ : ℝ}
    {H_int : IntMat d} (hH_sym : IsSymmIntMat H_int)
    (hH_bound : opNormBound (toComplexMat L H_int) (M_nat : ℝ))
    (hΔ_pos : 0 < Δ)
    (hgap : ∀ i : Fin d,
      (toComplexMat_isHermitian L hH_sym).eigenvalues i = matGroundEnergy (toComplexMat L H_int) ∨
      matGroundEnergy (toComplexMat L H_int) + Δ ≤ (toComplexMat_isHermitian L hH_sym).eigenvalues i)
    (hp : 2 * (M_nat : ℝ) + Δ ≤ (2 : ℝ) ^ p)
    (hΔ_half : |(Δ_half_int : ℝ) / (2 : ℝ) ^ L - Δ / 2| ≤ Δ / 8)
    -- Stage 1 (bisection) hypotheses: locates `E₀` within `Δ / 4`
    (hbis_gap : (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_bis ≤ (δ_int : ℝ) / (2 : ℝ) ^ L)
    (hbis_S2 : 3 * B_tr ≤ 2 ^ S₂_bis)
    (hbis_Btr : (d : ℝ) * (2 : ℝ)⁻¹ ^ B_tr ≤ 1 / 4)
    (hbis_L : (d : ℝ) * ((6 : ℝ) ^ (4 * k_bis + S₂_bis) * (4 * (d : ℝ) / (2 : ℝ) ^ L)) ≤ 1 / 4)
    (hbis_tol : (M_nat : ℝ) / (2 : ℝ) ^ T + ((δ_int : ℝ) + 2) / (2 : ℝ) ^ L ≤ Δ / 4)
    -- Stage 2 (Newton–Schulz refinement) hypotheses: projector to `2^{-B}`
    (href_gap : (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_ref ≤ Δ / 8)
    (href_S2 : 3 * (B + 2) ≤ 2 ^ S₂_ref)
    (href_L1 : (6 : ℝ) ^ (4 * k_ref + S₂_ref) * (4 * (d : ℝ) / (2 : ℝ) ^ L) ≤ (2 : ℝ)⁻¹ ^ (B + 1))
    (href_L2 : (d : ℝ) / (2 : ℝ) ^ L ≤ (2 : ℝ)⁻¹ ^ (B + 2))
    (hdB : (d : ℝ) * (2 : ℝ)⁻¹ ^ B < 1 / 2) :
    let E_est_int := bisectGroundEnergy L p (4 * k_bis + S₂_bis) T M_nat δ_int H_int
    let τ_int := E_est_int + (Δ_half_int : ℤ)
    let P_int := approxSpectralProj L p (4 * k_ref + S₂_ref) τ_int H_int
    let r := approxDegeneracy L P_int
    1 ≤ r ∧
    |(intMatFrobInner P_int H_int : ℝ) / ((r : ℝ) * (2 : ℝ) ^ (2 * L)) -
      matGroundEnergy (toComplexMat L H_int)| ≤ (d : ℝ) * (M_nat : ℝ) * (2 : ℝ)⁻¹ ^ B := by
  intro E_est_int τ_int P_int r
  have hH := toComplexMat_isHermitian L hH_sym
  set H := toComplexMat L H_int
  set E0 := matGroundEnergy H
  -- Stage 1: `|E_est - E0| ≤ Δ / 4`
  have hbis := bisectGroundEnergy_error hd L p k_bis S₂_bis B_tr T M_nat δ_int hH_sym
    hH_bound (by linarith) hbis_gap hbis_S2 hbis_Btr hbis_L
  have hE_est : |(E_est_int : ℝ) / (2 : ℝ) ^ L - E0| ≤ Δ / 4 := hbis.trans hbis_tol
  -- Therefore `τ = τ_int / 2^L ∈ [E0 + Δ/8, E0 + 7Δ/8]`
  set τ : ℝ := (τ_int : ℝ) / (2 : ℝ) ^ L
  have hτ_eq : τ = (E_est_int : ℝ) / (2 : ℝ) ^ L + (Δ_half_int : ℝ) / (2 : ℝ) ^ L := by
    dsimp only [τ, τ_int]; push_cast; ring
  have hτ_lo : E0 + Δ / 8 ≤ τ := by
    rw [hτ_eq]; linarith [(abs_le.mp hE_est).1, (abs_le.mp hΔ_half).1]
  have hτ_hi : τ ≤ E0 + 7 * Δ / 8 := by
    rw [hτ_eq]; linarith [(abs_le.mp hE_est).2, (abs_le.mp hΔ_half).2]
  -- `opNormBound (H - τ I) (2^p)`
  have hE0_abs : |E0| ≤ (M_nat : ℝ) := matGroundEnergy_abs_le_of_opNormBound hd hH hH_bound
  have hτ_abs : |τ| ≤ (M_nat : ℝ) + Δ := by
    rw [abs_le] at hE0_abs ⊢; constructor <;> linarith
  have hscale : opNormBound (H - (τ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) ((2 : ℝ) ^ p) := by
    have hτ1 : opNormBound ((τ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) ((M_nat : ℝ) + Δ) := by
      have h := opNormBound_smul_real_abs τ (opNormBound_one (d := d))
      rw [mul_one] at h; exact opNormBound_mono h hτ_abs
    exact opNormBound_mono (opNormBound_sub hH_bound hτ1) (by linarith)
  -- Every eigenvalue is separated from `τ` by `Δ / 8 ≥ 2^p * 2^{-k_ref}`
  have hgap_τ : ∀ i : Fin d, (2 : ℝ) ^ p * (2 : ℝ)⁻¹ ^ k_ref ≤ |hH.eigenvalues i - τ| := by
    intro i
    rcases hgap i with heq | hge
    · rw [heq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  -- Stage 2: `P_int` approximates `spectralProj hH τ` to `2^{-B}`
  have hP := opNormBound_approxSpectralProj L p k_ref S₂_ref B τ_int hH_sym hscale hgap_τ
    href_S2 href_L1 href_L2
  have hsep : ∀ i : Fin d, hH.eigenvalues i < τ → hH.eigenvalues i = E0 := by
    intro i hlt
    rcases hgap i with heq | hge
    · exact heq
    · linarith
  have hres := approxGroundEnergyGapped_error hd L hH_sym hH_bound (by linarith) hsep hP hdB
  exact ⟨hres.2.1, hres.2.2⟩

end GroundEnergyApprox

/-! ## Part 5: Kato / Sz.-Nagy Unitary, Effective Hamiltonian & Normalized Trace Approximation -/

section KatoApprox

/-- Scalar Newton–Schulz inverse square root map `g_a(y) = y (3 - a y^2) / 2`. -/
noncomputable def invSqrtScalar (a y : ℝ) : ℝ := y * (3 - a * y ^ 2) / 2

lemma sqrt_mul_invSqrtScalar {a : ℝ} (ha : 0 ≤ a) (y : ℝ) :
    Real.sqrt a * invSqrtScalar a y = nsScalar (Real.sqrt a * y) := by
  unfold invSqrtScalar nsScalar
  have hsq : (Real.sqrt a * y) ^ 2 = a * y ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ha]
  rw [hsq]; ring

lemma sqrt_mul_invSqrtScalar_iter {a : ℝ} (ha : 0 ≤ a) :
    ∀ k : ℕ, Real.sqrt a * (invSqrtScalar a)^[k] 1 = nsScalarIter k (Real.sqrt a)
  | 0 => by simp [nsScalarIter]
  | k + 1 => by
      rw [Function.iterate_succ_apply', sqrt_mul_invSqrtScalar ha,
        sqrt_mul_invSqrtScalar_iter ha k]
      simp [nsScalarIter, Function.iterate_succ_apply']

lemma invSqrtScalar_iter_bounds (k : ℕ) {a : ℝ} (halo : 1 / 2 ≤ a) (hahi : a ≤ 1) :
    |(invSqrtScalar a)^[k] 1| ≤ 3 / 2 ∧
    |(invSqrtScalar a)^[k] 1 - (Real.sqrt a)⁻¹| ≤ 2 * (3 / 4 : ℝ) ^ (2 ^ k) := by
  have ha0 : 0 ≤ a := by linarith
  have hsq_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by linarith)
  have hsq_lo : 1 / 2 ≤ Real.sqrt a := by
    have : (1 / 2 : ℝ) ^ 2 ≤ (Real.sqrt a) ^ 2 := by rw [Real.sq_sqrt ha0]; linarith
    nlinarith [Real.sqrt_nonneg a]
  have hsq_hi : Real.sqrt a ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hahi
  have hrel := sqrt_mul_invSqrtScalar_iter ha0 k
  have hval : (invSqrtScalar a)^[k] 1 = nsScalarIter k (Real.sqrt a) / Real.sqrt a := by
    rw [← hrel, mul_div_cancel_left₀ _ (ne_of_gt hsq_pos)]
  have ⟨h0, h1⟩ := nsScalarIter_phase2 k hsq_lo hsq_hi
  have hns_nn : 0 ≤ nsScalarIter k (Real.sqrt a) :=
    (by linarith : (0 : ℝ) ≤ 1 / 2).trans (hsq_lo.trans (nsScalarIter_nonneg_bounds k (by linarith) hsq_hi).1)
  have hns_le1 : nsScalarIter k (Real.sqrt a) ≤ 1 := by linarith
  constructor
  · rw [hval, abs_of_nonneg (div_nonneg hns_nn hsq_pos.le), div_le_iff₀ hsq_pos]
    have h32 : 1 ≤ (3 / 2 : ℝ) * Real.sqrt a := by
      have hsq : (1 : ℝ) ^ 2 ≤ ((3 / 2 : ℝ) * Real.sqrt a) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ha0]; linarith
      nlinarith [Real.sqrt_nonneg a]
    linarith
  · rw [hval, inv_eq_one_div, ← sub_div, abs_div, abs_of_pos hsq_pos, abs_sub_comm,
      abs_of_nonneg h0, div_le_iff₀ hsq_pos]
    have hpow_nn : 0 ≤ (3 / 4 : ℝ) ^ (2 ^ k) := by positivity
    nlinarith

/-- Exact complex matrix inverse square root Newton–Schulz step `G_A(Y) = (1/2) Y (3 I - A Y^2)`. -/
noncomputable def invSqrtMatStep {d : ℕ} (A Y : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Complex.ofReal (2⁻¹ : ℝ) • (Y * ((3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A * (Y * Y)))

lemma invSqrtMatStep_hermFun {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    invSqrtMatStep A (hermFun hA f) = hermFun hA (fun x => invSqrtScalar x (f x)) := by
  unfold invSqrtMatStep
  have h3 : (3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = hermFun hA (fun _ => 3) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, ← hermFun_one hA, hermFun_smul_real]
    exact hermFun_congr hA fun _ => by ring
  conv_lhs => arg 2; arg 2; arg 2; arg 1; rw [← hermFun_id hA]
  rw [h3, hermFun_mul, hermFun_mul, hermFun_sub, hermFun_mul, hermFun_smul_real]
  exact hermFun_congr hA fun i => by unfold invSqrtScalar; simp; ring

lemma invSqrtMatStep_iter_hermFun {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    ∀ k : ℕ, (invSqrtMatStep A)^[k] 1 = hermFun hA (fun x => (invSqrtScalar x)^[k] 1)
  | 0 => by simpa using (hermFun_one hA).symm
  | k + 1 => by
      rw [Function.iterate_succ_apply', invSqrtMatStep_iter_hermFun hA k, invSqrtMatStep_hermFun]
      exact hermFun_congr hA fun i => by simp [Function.iterate_succ_apply']

/-- Computable fixed-point Newton–Schulz inverse square root step at precision `2^{-L}`. -/
def invSqrtStep {d : ℕ} (L : ℕ) (A_int Y : IntMat d) : IntMat d :=
  let Y2 := intMatMul L Y Y
  let AY2 := intMatMul L A_int Y2
  let W := intMatSub (intMatScalar d (3 * (2 : ℤ) ^ L)) AY2
  let Z := intMatMul L Y W
  intMatSymDiv4 Z

/-- `K`-step computable fixed-point inverse square root `A^{-1/2}` starting from `I`. -/
def invSqrtIter {d : ℕ} (L K : ℕ) (A_int : IntMat d) : IntMat d :=
  (invSqrtStep L A_int)^[K] (intMatId d L)

lemma isSymm_invSqrtStep {d : ℕ} (L : ℕ) (A_int Y : IntMat d) :
    IsSymmIntMat (invSqrtStep L A_int Y) :=
  isSymm_intMatSymDiv4 _

lemma isSymm_invSqrtIter {d : ℕ} (L K : ℕ) (A_int : IntMat d) :
    IsSymmIntMat (invSqrtIter L K A_int) := by
  induction K with
  | zero => exact isSymm_intMatId
  | succ K _ =>
      unfold invSqrtIter
      rw [Function.iterate_succ_apply']
      exact isSymm_invSqrtStep L A_int _

/-- Perturbation + Lipschitz bound for `Y * (3 I - Ã Y^2)` against Hermitian target `Y_ex * (3 I - A Y_ex^2)`. -/
private lemma invSqrt_inner_perturb {d : ℕ} {A A' Y Yex : Matrix (Fin d) (Fin d) ℂ}
    {eA eY : ℝ}
    (hA : opNormBound A 1) (hA' : opNormBound A' 2) (hdA : opNormBound (A' - A) eA)
    (hY : opNormBound Y 2) (hYex : opNormBound Yex (3 / 2)) (hdY : opNormBound (Y - Yex) eY) :
    opNormBound
      (Y * ((3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A' * (Y * Y)) -
        Yex * ((3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A * (Yex * Yex)))
      (18 * eY + 6 * eA) := by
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
    congr 1
    noncomm_ring
  rw [halg]
  have h1 : opNormBound ((3 : ℂ) • (Y - Yex)) (3 * eY) := by
    have h := opNormBound_smul_real_abs 3 hdY
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at h
    exact h
  have hY2 : opNormBound (Y * Y) 4 := by
    simpa [show (2 : ℝ) * 2 = 4 by norm_num] using opNormBound_mul hY hY
  have ht1 := opNormBound_mul hdY (opNormBound_mul hA' hY2)
  have ht2 := opNormBound_mul hYex (opNormBound_mul hdA hY2)
  have ht3 := opNormBound_mul hYex (opNormBound_mul hA (opNormBound_mul hdY hY))
  have ht4 := opNormBound_mul hYex (opNormBound_mul hA (opNormBound_mul hYex hdY))
  have hsum := opNormBound_add (opNormBound_add (opNormBound_add ht1 ht2) ht3) ht4
  refine opNormBound_mono (opNormBound_sub h1 hsum) ?_
  have heY0 : 0 ≤ eY := hdY.1
  have heA0 : 0 ≤ eA := hdA.1
  linarith

/-- **Multi-Step Fixed-Point Inverse Square Root Error Theorem (`opNormBound_invSqrtIter`)**:
    If `A` is Hermitian with eigenvalues in `[1/2, 1]`, `A_int` approximates `A` to error `eA ≤ 1`,
    and `10^K * (3 * eA + 5 * d / 2^L) ≤ 1/2`, then `invSqrtIter L K A_int` approximates
    `A^{-1/2} = hermFun hA (fun x => (Real.sqrt x)⁻¹)` to operator-norm error:
    `10^K * (3 * eA + 5 * d / 2^L) + 2 * (3/4)^{2^K}`! -/
theorem opNormBound_invSqrtIter {d : ℕ} (L K : ℕ) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hAeig : ∀ i : Fin d, 1 / 2 ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1)
    {A_int : IntMat d} {eA : ℝ}
    (hA_approx : opNormBound (toComplexMat L A_int - A) eA) (heA_le : eA ≤ 1)
    (hsmall : (10 : ℝ) ^ K * (3 * eA + 5 * (d : ℝ) / (2 : ℝ) ^ L) ≤ 1 / 2) :
    opNormBound
      (toComplexMat L (invSqrtIter L K A_int) - hermFun hA (fun x => (Real.sqrt x)⁻¹))
      ((10 : ℝ) ^ K * (3 * eA + 5 * (d : ℝ) / (2 : ℝ) ^ L) + 2 * (3 / 4 : ℝ) ^ (2 ^ K)) := by
  set δ : ℝ := (d : ℝ) / (2 : ℝ) ^ L
  set C : ℝ := 3 * eA + 5 * δ
  have hδ0 : 0 ≤ δ := by positivity
  have heA0 : 0 ≤ eA := hA_approx.1
  have hC0 : 0 ≤ C := by dsimp only [C]; linarith
  have hA1 : opNormBound A 1 := by
    rw [← hermFun_id hA]
    refine hermFun_opNormBound hA zero_le_one fun i => ?_
    have ⟨hlo, hhi⟩ := hAeig i
    dsimp only [id]
    rw [abs_le]; exact ⟨by linarith, hhi⟩
  have hA'2 : opNormBound (toComplexMat L A_int) 2 := by
    have heq : toComplexMat L A_int = (toComplexMat L A_int - A) + A := (sub_add_cancel _ _).symm
    rw [heq]
    exact opNormBound_mono (opNormBound_add hA_approx hA1) (by linarith)
  have h3I : toComplexMat L (intMatScalar d (3 * (2 : ℤ) ^ L)) =
      (3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [toComplexMat_scalar]
    have hpow : (2 : ℝ) ^ L ≠ 0 := pow_ne_zero L (by norm_num)
    have h3 : ((3 * (2 : ℤ) ^ L : ℤ) : ℝ) / (2 : ℝ) ^ L = 3 := by push_cast; field_simp [hpow]
    rw [h3]; norm_num
  -- Induction on `k ≤ K` bounding `‖invSqrtIter L k A_int - exact_k‖ ≤ 10^k * C`
  have hiter : ∀ k : ℕ, (10 : ℝ) ^ k * C ≤ 1 / 2 →
      opNormBound
        (toComplexMat L (invSqrtIter L k A_int) - hermFun hA (fun x => (invSqrtScalar x)^[k] 1))
        ((10 : ℝ) ^ k * C) := by
    intro k
    induction k with
    | zero =>
        intro _
        simp only [invSqrtIter, Function.iterate_zero, id_eq, pow_zero, one_mul, toComplexMat_id,
          hermFun_one hA, sub_self]
        exact opNormBound_mono opNormBound_zero hC0
    | succ k ih =>
        intro hk_small
        have hk_prev : (10 : ℝ) ^ k * C ≤ 1 / 2 := by
          have : (10 : ℝ) ^ k * C ≤ (10 : ℝ) ^ (k + 1) * C := by
            rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 10 by norm_num) k]
          exact this.trans hk_small
        have hprev := ih hk_prev
        set Y_int := invSqrtIter L k A_int
        set Y := toComplexMat L Y_int
        set Yex := hermFun hA (fun x => (invSqrtScalar x)^[k] 1)
        have hYex_norm : opNormBound Yex (3 / 2) :=
          hermFun_opNormBound hA (by norm_num) fun i =>
            (invSqrtScalar_iter_bounds k (hAeig i).1 (hAeig i).2).1
        have hY_norm : opNormBound Y 2 := by
          have heq : Y = (Y - Yex) + Yex := (sub_add_cancel _ _).symm
          rw [heq]
          exact opNormBound_mono (opNormBound_add hprev hYex_norm) (by linarith)
        -- Step rounding: `Z ≈ Y * (3 I - Ã Y^2)` within `7 δ`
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
        have hZ1 : opNormBound (toComplexMat L Z - Y * toComplexMat L W) δ :=
          opNormBound_intMatMul L Y_int W
        have hZ2 : opNormBound (Y * toComplexMat L W - Y * ((3 : ℂ) • 1 - toComplexMat L A_int * (Y * Y)))
            (2 * (3 * δ)) := by
          rw [← Matrix.mul_sub]; exact opNormBound_mul hY_norm hW
        have hZ_round : opNormBound (toComplexMat L Z - Y * ((3 : ℂ) • 1 - toComplexMat L A_int * (Y * Y)))
            (7 * δ) := by
          rw [(sub_add_sub_cancel _ _ _).symm]
          exact opNormBound_mono (opNormBound_add hZ1 hZ2) (by linarith)
        have hZ_pert := invSqrt_inner_perturb hA1 hA'2 hA_approx hY_norm hYex_norm hprev
        set Target := Yex * ((3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A * (Yex * Yex))
        have hZ_tot : opNormBound (toComplexMat L Z - Target)
            (7 * δ + (18 * ((10 : ℝ) ^ k * C) + 6 * eA)) := by
          rw [(sub_add_sub_cancel (toComplexMat L Z) (Y * ((3 : ℂ) • 1 - toComplexMat L A_int * (Y * Y))) Target).symm]
          exact opNormBound_add hZ_round hZ_pert
        -- Target is Hermitian because `A` and `Yex = hermFun hA _` commute and are Hermitian!
        have hTarget_eq : Target = hermFun hA (fun x => (invSqrtScalar x)^[k] 1 * (3 - x * ((invSqrtScalar x)^[k] 1) ^ 2)) := by
          dsimp only [Target, Yex]
          have h3 : (3 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = hermFun hA (fun _ => 3) := by
            rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, ← hermFun_one hA, hermFun_smul_real]
            exact hermFun_congr hA fun _ => by ring
          conv_lhs => arg 2; arg 2; arg 1; rw [← hermFun_id hA]
          rw [h3, hermFun_mul, hermFun_mul, hermFun_sub, hermFun_mul]
          exact hermFun_congr hA fun i => by dsimp only [id]; ring
        have hTarget_herm : Target.IsHermitian := by rw [hTarget_eq]; exact hermFun_isHermitian hA _
        have hZh_tot : opNormBound ((toComplexMat L Z)ᴴ - Target)
            (7 * δ + (18 * ((10 : ℝ) ^ k * C) + 6 * eA)) := by
          have heq : (toComplexMat L Z)ᴴ - Target = (toComplexMat L Z - Target)ᴴ := by
            rw [conjTranspose_sub, hTarget_herm.eq]
          rw [heq]; exact opNormBound_conjTranspose hZ_tot
        have hNext_eq : hermFun hA (fun x => (invSqrtScalar x)^[k + 1] 1) =
            Complex.ofReal (2⁻¹ : ℝ) • Target := by
          rw [hTarget_eq, hermFun_smul_real]
          exact hermFun_congr hA fun i => by
            simp only [Function.iterate_succ_apply', invSqrtScalar]; ring
        have hSym : opNormBound
            (Complex.ofReal (4 : ℝ)⁻¹ • (toComplexMat L Z + (toComplexMat L Z)ᴴ) -
              hermFun hA (fun x => (invSqrtScalar x)^[k + 1] 1))
            ((4 : ℝ)⁻¹ * ((7 * δ + (18 * ((10 : ℝ) ^ k * C) + 6 * eA)) +
              (7 * δ + (18 * ((10 : ℝ) ^ k * C) + 6 * eA)))) := by
          have heq : Complex.ofReal (4 : ℝ)⁻¹ • (toComplexMat L Z + (toComplexMat L Z)ᴴ) -
              hermFun hA (fun x => (invSqrtScalar x)^[k + 1] 1) =
              Complex.ofReal (4 : ℝ)⁻¹ • ((toComplexMat L Z - Target) + ((toComplexMat L Z)ᴴ - Target)) := by
            rw [hNext_eq]
            have hhalf : Complex.ofReal (2⁻¹ : ℝ) = Complex.ofReal (4 : ℝ)⁻¹ + Complex.ofReal (4 : ℝ)⁻¹ := by
              rw [← Complex.ofReal_add]; congr 1; norm_num
            rw [hhalf, add_smul, smul_add, smul_add, smul_sub, smul_sub]
            abel
          rw [heq]
          have h := opNormBound_smul_real_abs (4 : ℝ)⁻¹ (opNormBound_add hZ_tot hZh_tot)
          rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)] at h
          exact h
        have hDiv := opNormBound_intMatSymDiv4 L Z
        have hstep_eq : invSqrtIter L (k + 1) A_int = intMatSymDiv4 Z := by
          unfold invSqrtIter
          rw [Function.iterate_succ_apply']
          rfl
        rw [hstep_eq]
        rw [(sub_add_sub_cancel (toComplexMat L (intMatSymDiv4 Z))
          (Complex.ofReal (4 : ℝ)⁻¹ • (toComplexMat L Z + (toComplexMat L Z)ᴴ)) _).symm]
        refine opNormBound_mono (opNormBound_add hDiv hSym) ?_
        have h10ge1 : (1 : ℝ) ≤ (10 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have h1δ : (d : ℝ) / (2 : ℝ) ^ L = δ := rfl
        rw [pow_succ]
        dsimp only [C]
        nlinarith
  have hC_eq : 3 * eA + 5 * (d : ℝ) / (2 : ℝ) ^ L = C := by
    dsimp only [C, δ]; ring
  rw [hC_eq] at hsmall ⊢
  have h1 := hiter K hsmall
  have h2 : opNormBound
      (hermFun hA (fun x => (invSqrtScalar x)^[K] 1) - hermFun hA (fun x => (Real.sqrt x)⁻¹))
      (2 * (3 / 4 : ℝ) ^ (2 ^ K)) := by
    rw [hermFun_sub]
    refine hermFun_opNormBound hA (by positivity) fun i =>
      (invSqrtScalar_iter_bounds K (hAeig i).1 (hAeig i).2).2
  rw [(sub_add_sub_cancel (toComplexMat L (invSqrtIter L K A_int))
    (hermFun hA (fun x => (invSqrtScalar x)^[K] 1)) _).symm]
  exact opNormBound_add h1 h2

/-- Computable fixed-point Kato / Sz.-Nagy unitary approximation:
    `Ũ = invSqrtIter L K (I - (P₀ - P)²) * (P₀ P + (I - P₀)(I - P))`. -/
def approxKatoUnitary {d : ℕ} (L K : ℕ) (P0_int P_int : IntMat d) : IntMat d :=
  let D := intMatSub P0_int P_int
  let D2 := intMatMul L D D
  let A_int := intMatSub (intMatId d L) D2
  let S_inv := invSqrtIter L K A_int
  let Q0 := intMatSub (intMatId d L) P0_int
  let Q := intMatSub (intMatId d L) P_int
  let B_int := intMatAdd (intMatMul L P0_int P_int) (intMatMul L Q0 Q)
  intMatMul L S_inv B_int

/-- **Master Kato / Sz.-Nagy Unitary Approximation Theorem (`opNormBound_approxKatoUnitary`)**:
    Given `P0_int, P_int` approximating orthogonal projectors `P₀` and `P = spectralProj hH (Δ/2)`
    with `opNormBound (P₀ - P) (1/2)`, `‖P0_int - P₀‖ ≤ ε₀`, `‖P_int - P‖ ≤ ε₁` (`ε := ε₀ + ε₁ ≤ 1/4`),
    and `10^K * (6 * ε + 8 * d / 2^L) ≤ 1/2`:
    `approxKatoUnitary L K P0_int P_int` approximates `QMC.Preconditions.Kato.katoSWUnitary hH P0 hP0 Δ`
    in operator norm to error:
    `2 * (10^K * (6 * ε + 8 * d / 2^L) + 2 * (3/4)^{2^K}) + 12 * ε + 6 * d / 2^L`! -/
theorem opNormBound_approxKatoUnitary {d : ℕ} (L K : ℕ)
    {H P0 : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (hP0 : P0.IsHermitian) (hP02 : P0 * P0 = P0) (Δ : ℝ)
    (hPP0 : opNormBound (P0 - spectralProj hH (Δ / 2)) (1 / 2))
    {P0_int P_int : IntMat d} {ε₀ ε₁ : ℝ}
    (hP0_approx : opNormBound (toComplexMat L P0_int - P0) ε₀)
    (hP_approx : opNormBound (toComplexMat L P_int - spectralProj hH (Δ / 2)) ε₁)
    (hε_le : ε₀ + ε₁ ≤ 1 / 4)
    (hsmall : (10 : ℝ) ^ K * (6 * (ε₀ + ε₁) + 8 * (d : ℝ) / (2 : ℝ) ^ L) ≤ 1 / 2) :
    opNormBound
      (toComplexMat L (approxKatoUnitary L K P0_int P_int) -
        QMC.Preconditions.Kato.katoSWUnitary hH P0 hP0 Δ)
      (2 * ((10 : ℝ) ^ K * (6 * (ε₀ + ε₁) + 8 * (d : ℝ) / (2 : ℝ) ^ L) +
          2 * (3 / 4 : ℝ) ^ (2 ^ K)) +
        10 * (ε₀ + ε₁) + 9 * (d : ℝ) / (2 : ℝ) ^ L) := by
  set P := spectralProj hH (Δ / 2)
  have hPh : P.IsHermitian := spectralProj_isHermitian hH (Δ / 2)
  have hP2 : P * P = P := spectralProj_idem hH (Δ / 2)
  set Q0 : Matrix (Fin d) (Fin d) ℂ := 1 - P0
  set Q : Matrix (Fin d) (Fin d) ℂ := 1 - P
  have hQ0h : Q0.IsHermitian := by rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hP0.eq]
  have hQ02 : Q0 * Q0 = Q0 := by simp [Q0, mul_sub, sub_mul, hP02]
  have hQh : Q.IsHermitian := by rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hPh.eq]
  have hQ2 : Q * Q = Q := by simp [Q, mul_sub, sub_mul, hP2]
  have hP0_1 : opNormBound P0 1 := opNormBound_proj hP0 hP02
  have hP_1 : opNormBound P 1 := opNormBound_proj hPh hP2
  have hQ0_1 : opNormBound Q0 1 := opNormBound_proj hQ0h hQ02
  have hQ_1 : opNormBound Q 1 := opNormBound_proj hQh hQ2
  set ε : ℝ := ε₀ + ε₁
  set δ : ℝ := (d : ℝ) / (2 : ℝ) ^ L
  have hε0 : 0 ≤ ε := add_nonneg hP0_approx.1 hP_approx.1
  have hδ0 : 0 ≤ δ := by positivity
  -- 1. Spectral bounds on `A = 1 - (P0 - P)^2`: eigenvalues in `[3/4, 1] ⊆ [1/2, 1]`
  set A : Matrix (Fin d) (Fin d) ℂ := 1 - (P0 - P) * (P0 - P)
  have hAh : A.IsHermitian := by
    have hd : (P0 - P).IsHermitian := by rw [IsHermitian, conjTranspose_sub, hP0.eq, hPh.eq]
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hd.eq]
  have hAeig : ∀ i : Fin d, 1 / 2 ≤ hAh.eigenvalues i ∧ hAh.eigenvalues i ≤ 1 := by
    intro i
    set v : Fin d → ℂ := ⇑(hAh.eigenvectorBasis i)
    have hv1 : vNormSq v = 1 := vNormSq_eigenvectorBasis hAh i
    have heig : (star v ⬝ᵥ (A *ᵥ v)).re = hAh.eigenvalues i := by
      have hAv : A *ᵥ v = ((hAh.eigenvalues i : ℝ) : ℂ) • v := by
        simpa [v, RCLike.real_smul_eq_coe_smul] using hAh.mulVec_eigenvectorBasis i
      rw [hAv, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, ← vNormSq_eq_re_dot, hv1, mul_one]
    have hquad : (star v ⬝ᵥ (A *ᵥ v)).re = 1 - vNormSq ((P0 - P) *ᵥ v) := by
      have hd : (P0 - P) * (P0 - P) = (P0 - P)ᴴ * (P0 - P) := by
        rw [conjTranspose_sub, hP0.eq, hPh.eq]
      dsimp only [A]
      rw [hd, sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, ← vNormSq_eq_re_dot, hv1]
      have h2 : (star v ⬝ᵥ (((P0 - P)ᴴ * (P0 - P)) *ᵥ v)).re = vNormSq ((P0 - P) *ᵥ v) := by
        rw [vNormSq_eq_re_dot, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
      rw [h2]
    have hbd := hPP0.2 v
    rw [hv1, mul_one] at hbd
    have hnn := vNormSq_nonneg ((P0 - P) *ᵥ v)
    rw [← heig, hquad]
    exact ⟨by linarith, by linarith⟩
  -- 2. Bound `A_int ≈ A` within `eA = 2 * ε + δ`
  set D := intMatSub P0_int P_int
  set D2 := intMatMul L D D
  set A_int := intMatSub (intMatId d L) D2
  have hD_err : opNormBound (toComplexMat L D - (P0 - P)) ε := by
    have heq : toComplexMat L D - (P0 - P) = (toComplexMat L P0_int - P0) - (toComplexMat L P_int - P) := by
      dsimp only [D]; rw [toComplexMat_sub]; abel
    rw [heq]; exact opNormBound_sub hP0_approx hP_approx
  have hD_norm : opNormBound (toComplexMat L D) (3 / 4) := by
    rw [(sub_add_cancel (toComplexMat L D) (P0 - P)).symm]
    exact opNormBound_mono (opNormBound_add hD_err hPP0) (by linarith)
  have hD2_err : opNormBound (toComplexMat L D2 - (P0 - P) * (P0 - P)) (2 * ε + δ) := by
    have h1 := opNormBound_intMatMul L D D
    have h2 : opNormBound (toComplexMat L D * toComplexMat L D - (P0 - P) * (P0 - P))
        ((3 / 4) * ε + (1 / 2) * ε) := by
      have heq : toComplexMat L D * toComplexMat L D - (P0 - P) * (P0 - P) =
          toComplexMat L D * (toComplexMat L D - (P0 - P)) + (toComplexMat L D - (P0 - P)) * (P0 - P) := by
        noncomm_ring
      rw [heq]
      have ha := opNormBound_mul hD_norm hD_err
      have hb := opNormBound_mul hD_err hPP0
      exact opNormBound_mono (opNormBound_add ha hb) (by linarith)
    rw [(sub_add_sub_cancel (toComplexMat L D2) (toComplexMat L D * toComplexMat L D) _).symm]
    exact opNormBound_mono (opNormBound_add h1 h2) (by linarith)
  have hA_err : opNormBound (toComplexMat L A_int - A) (2 * ε + δ) := by
    have heq : toComplexMat L A_int - A = -(toComplexMat L D2 - (P0 - P) * (P0 - P)) := by
      dsimp only [A_int, A]; rw [toComplexMat_sub, toComplexMat_id, sub_sub_sub_cancel_left, neg_sub]
    rw [heq]; exact opNormBound_neg hD2_err
  -- 3. Apply `opNormBound_invSqrtIter`
  have h3eA5 : 3 * (2 * ε + δ) + 5 * (d : ℝ) / (2 : ℝ) ^ L = 6 * ε + 8 * (d : ℝ) / (2 : ℝ) ^ L := by
    dsimp only [δ]; ring
  have heA_le1 : 2 * ε + δ ≤ 1 := by
    have h10 : (1 : ℝ) ≤ (10 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    have hnn : 0 ≤ 6 * ε + 8 * (d : ℝ) / (2 : ℝ) ^ L := by positivity
    have hle : 6 * ε + 8 * δ ≤ 1 / 2 := by
      have : 6 * ε + 8 * (d : ℝ) / (2 : ℝ) ^ L ≤ (10 : ℝ) ^ K * (6 * ε + 8 * (d : ℝ) / (2 : ℝ) ^ L) := by
        nlinarith
      have h8 : 8 * (d : ℝ) / (2 : ℝ) ^ L = 8 * δ := mul_div_assoc 8 (d : ℝ) ((2 : ℝ) ^ L)
      linarith
    linarith
  have hS_inv := opNormBound_invSqrtIter L K hAh hAeig hA_err heA_le1 (by rwa [h3eA5])
  rw [h3eA5] at hS_inv
  set S_inv := invSqrtIter L K A_int
  set Ainv := hermFun hAh (fun x => (Real.sqrt x)⁻¹)
  set eS : ℝ := (10 : ℝ) ^ K * (6 * ε + 8 * (d : ℝ) / (2 : ℝ) ^ L) + 2 * (3 / 4 : ℝ) ^ (2 ^ K)
  have hAinv_norm : opNormBound Ainv (3 / 2) := by
    refine hermFun_opNormBound hAh (by norm_num) fun i => ?_
    have ⟨hlo, _⟩ := hAeig i
    have hpos : 0 < Real.sqrt (hAh.eigenvalues i) := Real.sqrt_pos.mpr (by linarith)
    rw [abs_of_pos (inv_pos.mpr hpos), inv_le_iff_one_le_mul₀ hpos]
    have hsq : (1 : ℝ) ^ 2 ≤ ((3 / 2 : ℝ) * Real.sqrt (hAh.eigenvalues i)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
    nlinarith [Real.sqrt_nonneg (hAh.eigenvalues i)]
  have hS_norm : opNormBound (toComplexMat L S_inv) 4 := by
    have hpow : (3 / 4 : ℝ) ^ (2 ^ K) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have heS_le : eS ≤ 5 / 2 := by dsimp only [eS]; linarith
    rw [(sub_add_cancel (toComplexMat L S_inv) Ainv).symm]
    exact opNormBound_mono (opNormBound_add hS_inv hAinv_norm) (by linarith)
  -- 4. Bound `B_int ≈ B = P0 * P + Q0 * Q` within `(5/2) * ε + 2 * δ`
  set Q0_int := intMatSub (intMatId d L) P0_int
  set Q_int := intMatSub (intMatId d L) P_int
  set B_int := intMatAdd (intMatMul L P0_int P_int) (intMatMul L Q0_int Q_int)
  set B_mat : Matrix (Fin d) (Fin d) ℂ := P0 * P + Q0 * Q
  have hB_norm : opNormBound B_mat 2 := by
    have h1 := opNormBound_mul hP0_1 hP_1
    have h2 := opNormBound_mul hQ0_1 hQ_1
    exact opNormBound_mono (opNormBound_add h1 h2) (by norm_num)
  have hP0_int_norm : opNormBound (toComplexMat L P0_int) (5 / 4) := by
    rw [(sub_add_cancel (toComplexMat L P0_int) P0).symm]
    exact opNormBound_mono (opNormBound_add hP0_approx hP0_1) (by linarith [hP_approx.1])
  have hQ0_err : opNormBound (toComplexMat L Q0_int - Q0) ε₀ := by
    have heq : toComplexMat L Q0_int - Q0 = -(toComplexMat L P0_int - P0) := by
      dsimp only [Q0_int, Q0]; rw [toComplexMat_sub, toComplexMat_id, sub_sub_sub_cancel_left, neg_sub]
    rw [heq]; exact opNormBound_neg hP0_approx
  have hQ_err : opNormBound (toComplexMat L Q_int - Q) ε₁ := by
    have heq : toComplexMat L Q_int - Q = -(toComplexMat L P_int - P) := by
      dsimp only [Q_int, Q]; rw [toComplexMat_sub, toComplexMat_id, sub_sub_sub_cancel_left, neg_sub]
    rw [heq]; exact opNormBound_neg hP_approx
  have hQ0_int_norm : opNormBound (toComplexMat L Q0_int) (5 / 4) := by
    rw [(sub_add_cancel (toComplexMat L Q0_int) Q0).symm]
    exact opNormBound_mono (opNormBound_add hQ0_err hQ0_1) (by linarith [hP_approx.1])
  have hPP_err : opNormBound (toComplexMat L (intMatMul L P0_int P_int) - P0 * P) ((5 / 4) * ε + δ) := by
    have h1 := opNormBound_intMatMul L P0_int P_int
    have h2 : opNormBound (toComplexMat L P0_int * toComplexMat L P_int - P0 * P) ((5 / 4) * ε) := by
      have heq : toComplexMat L P0_int * toComplexMat L P_int - P0 * P =
          toComplexMat L P0_int * (toComplexMat L P_int - P) + (toComplexMat L P0_int - P0) * P := by
        noncomm_ring
      rw [heq]
      exact opNormBound_mono
        (opNormBound_add (opNormBound_mul hP0_int_norm hP_approx) (opNormBound_mul hP0_approx hP_1))
        (by linarith [hP0_approx.1, hP_approx.1])
    rw [(sub_add_sub_cancel (toComplexMat L (intMatMul L P0_int P_int))
      (toComplexMat L P0_int * toComplexMat L P_int) _).symm]
    exact opNormBound_mono (opNormBound_add h1 h2) (by linarith)
  have hQQ_err : opNormBound (toComplexMat L (intMatMul L Q0_int Q_int) - Q0 * Q) ((5 / 4) * ε + δ) := by
    have h1 := opNormBound_intMatMul L Q0_int Q_int
    have h2 : opNormBound (toComplexMat L Q0_int * toComplexMat L Q_int - Q0 * Q) ((5 / 4) * ε) := by
      have heq : toComplexMat L Q0_int * toComplexMat L Q_int - Q0 * Q =
          toComplexMat L Q0_int * (toComplexMat L Q_int - Q) + (toComplexMat L Q0_int - Q0) * Q := by
        noncomm_ring
      rw [heq]
      exact opNormBound_mono
        (opNormBound_add (opNormBound_mul hQ0_int_norm hQ_err) (opNormBound_mul hQ0_err hQ_1))
        (by linarith [hP0_approx.1, hP_approx.1])
    rw [(sub_add_sub_cancel (toComplexMat L (intMatMul L Q0_int Q_int))
      (toComplexMat L Q0_int * toComplexMat L Q_int) _).symm]
    exact opNormBound_mono (opNormBound_add h1 h2) (by linarith)
  have hB_err : opNormBound (toComplexMat L B_int - B_mat) ((5 / 2) * ε + 2 * δ) := by
    have heq : toComplexMat L B_int - B_mat =
        (toComplexMat L (intMatMul L P0_int P_int) - P0 * P) +
        (toComplexMat L (intMatMul L Q0_int Q_int) - Q0 * Q) := by
      dsimp only [B_int, B_mat]; rw [toComplexMat_add]; abel
    rw [heq]
    exact opNormBound_mono (opNormBound_add hPP_err hQQ_err) (by linarith)
  -- 5. Combine `intMatMul L S_inv B_int` against `katoSWUnitary = Ainv * B_mat`
  have hU_eq : QMC.Preconditions.Kato.katoSWUnitary hH P0 hP0 Δ = Ainv * B_mat := rfl
  rw [hU_eq]
  have hmul_round := opNormBound_intMatMul L S_inv B_int
  have hmul_alg : opNormBound (toComplexMat L S_inv * toComplexMat L B_int - Ainv * B_mat)
      (2 * eS + 10 * ε + 8 * δ) := by
    have heq : toComplexMat L S_inv * toComplexMat L B_int - Ainv * B_mat =
        (toComplexMat L S_inv - Ainv) * B_mat + toComplexMat L S_inv * (toComplexMat L B_int - B_mat) := by
      noncomm_ring
    rw [heq]
    have ht1 := opNormBound_mul hS_inv hB_norm
    have ht2 := opNormBound_mul hS_norm hB_err
    exact opNormBound_mono (opNormBound_add ht1 ht2) (by linarith)
  have hfinal_eq : toComplexMat L (approxKatoUnitary L K P0_int P_int) - Ainv * B_mat =
      (toComplexMat L (intMatMul L S_inv B_int) - toComplexMat L S_inv * toComplexMat L B_int) +
      (toComplexMat L S_inv * toComplexMat L B_int - Ainv * B_mat) :=
    (sub_add_sub_cancel _ _ _).symm
  rw [hfinal_eq]
  refine opNormBound_mono (opNormBound_add hmul_round hmul_alg) ?_
  have h9δ : 9 * (d : ℝ) / (2 : ℝ) ^ L = 9 * δ := mul_div_assoc 9 (d : ℝ) ((2 : ℝ) ^ L)
  have h1δ : (d : ℝ) / (2 : ℝ) ^ L = δ := rfl
  dsimp only [eS, ε]
  linarith

/-- Computable fixed-point effective Hamiltonian `P₀ * (U * H * Uᴴ) * P₀` at precision `2^{-L}`. -/
def approxHeff {d : ℕ} (L : ℕ) (P0_int U_int H_int : IntMat d) : IntMat d :=
  let UH := intMatMul L U_int H_int
  let UHUh := intMatMul L UH (intMatTrans U_int)
  let P0_UHUh := intMatMul L P0_int UHUh
  intMatMul L P0_UHUh P0_int

/-- **Effective Hamiltonian Approximation Theorem (`opNormBound_approxHeff`)**:
    Given fixed-point approximations `P0_int ≈ P₀` (within `ε_P ≤ 1/2`), `U_int ≈ U` (unitary,
    within `ε_U ≤ 1/2`), and `H_int ≈ H` (`‖H‖ ≤ M`, within `ε_H`):
    `approxHeff L P0_int U_int H_int` approximates `P₀ * (U * H * Uᴴ) * P₀` in operator norm to
    error `≤ 6 * M * ε_P + 6 * M * ε_U + 6 * ε_H + 9 * d / 2^L`! -/
theorem opNormBound_approxHeff {d : ℕ} (L : ℕ)
    {P0 U H : Matrix (Fin d) (Fin d) ℂ}
    (hP0_1 : opNormBound P0 1) (hU_1 : opNormBound U 1) {M : ℝ} (hH_M : opNormBound H M)
    {P0_int U_int H_int : IntMat d} {εP εU εH : ℝ}
    (hP0_err : opNormBound (toComplexMat L P0_int - P0) εP) (hεP : εP ≤ 1 / 2)
    (hU_err : opNormBound (toComplexMat L U_int - U) εU) (hεU : εU ≤ 1 / 2)
    (hH_err : opNormBound (toComplexMat L H_int - H) εH) :
    opNormBound
      (toComplexMat L (approxHeff L P0_int U_int H_int) - P0 * (U * H * Uᴴ) * P0)
      (6 * M * εP + 6 * M * εU + 6 * εH + 9 * ((d : ℝ) / (2 : ℝ) ^ L)) := by
  set δ : ℝ := (d : ℝ) / (2 : ℝ) ^ L
  have hδ0 : 0 ≤ δ := by positivity
  have hM0 : 0 ≤ M := hH_M.1
  have hεP0 : 0 ≤ εP := hP0_err.1
  have hεU0 : 0 ≤ εU := hU_err.1
  have hεH0 : 0 ≤ εH := hH_err.1
  have hUh_1 : opNormBound Uᴴ 1 := opNormBound_conjTranspose hU_1
  have hUh_err : opNormBound (toComplexMat L (intMatTrans U_int) - Uᴴ) εU := by
    rw [toComplexMat_trans, ← conjTranspose_sub]
    exact opNormBound_conjTranspose hU_err
  have hP0i : opNormBound (toComplexMat L P0_int) (3 / 2) := by
    rw [(sub_add_cancel (toComplexMat L P0_int) P0).symm]
    exact opNormBound_mono (opNormBound_add hP0_err hP0_1) (by linarith)
  have hUi : opNormBound (toComplexMat L U_int) (3 / 2) := by
    rw [(sub_add_cancel (toComplexMat L U_int) U).symm]
    exact opNormBound_mono (opNormBound_add hU_err hU_1) (by linarith)
  have hUhi : opNormBound (toComplexMat L (intMatTrans U_int)) (3 / 2) := by
    rw [toComplexMat_trans]; exact opNormBound_conjTranspose hUi
  -- Step 1: `UH ≈ U * H`
  set UH := intMatMul L U_int H_int
  have hUH_err : opNormBound (toComplexMat L UH - U * H) (M * εU + (3 / 2) * εH + δ) := by
    have h1 := opNormBound_intMatMul L U_int H_int
    have h2 : opNormBound (toComplexMat L U_int * toComplexMat L H_int - U * H)
        ((3 / 2) * εH + M * εU) := by
      have heq : toComplexMat L U_int * toComplexMat L H_int - U * H =
          toComplexMat L U_int * (toComplexMat L H_int - H) + (toComplexMat L U_int - U) * H := by
        noncomm_ring
      rw [heq]
      exact opNormBound_mono
        (opNormBound_add (opNormBound_mul hUi hH_err) (opNormBound_mul hU_err hH_M))
        (by linarith)
    rw [(sub_add_sub_cancel (toComplexMat L UH) (toComplexMat L U_int * toComplexMat L H_int) _).symm]
    exact opNormBound_mono (opNormBound_add h1 h2) (by linarith)
  -- Step 2: `UHUh ≈ U * H * Uᴴ`
  set UHUh := intMatMul L UH (intMatTrans U_int)
  have hUH_M : opNormBound (U * H) M := by
    simpa [one_mul] using opNormBound_mul hU_1 hH_M
  have hUHUh_M : opNormBound (U * H * Uᴴ) M := by
    simpa [mul_one] using opNormBound_mul hUH_M hUh_1
  have hUHUh_err : opNormBound (toComplexMat L UHUh - U * H * Uᴴ)
      ((5 / 2) * M * εU + (9 / 4) * εH + (5 / 2) * δ) := by
    have h1 := opNormBound_intMatMul L UH (intMatTrans U_int)
    have h2 : opNormBound (toComplexMat L UH * toComplexMat L (intMatTrans U_int) - U * H * Uᴴ)
        ((M * εU + (3 / 2) * εH + δ) * (3 / 2) + M * εU) := by
      have heq : toComplexMat L UH * toComplexMat L (intMatTrans U_int) - U * H * Uᴴ =
          (toComplexMat L UH - U * H) * toComplexMat L (intMatTrans U_int) +
          (U * H) * (toComplexMat L (intMatTrans U_int) - Uᴴ) := by noncomm_ring
      rw [heq]
      exact opNormBound_add (opNormBound_mul hUH_err hUhi) (opNormBound_mul hUH_M hUh_err)
    rw [(sub_add_sub_cancel (toComplexMat L UHUh)
      (toComplexMat L UH * toComplexMat L (intMatTrans U_int)) _).symm]
    exact opNormBound_mono (opNormBound_add h1 h2) (by linarith)
  -- Step 3: `P0_UHUh ≈ P0 * (U * H * Uᴴ)`
  set P0_UHUh := intMatMul L P0_int UHUh
  have hP0_UHUh_M : opNormBound (P0 * (U * H * Uᴴ)) M := by
    simpa [one_mul] using opNormBound_mul hP0_1 hUHUh_M
  have hP0_UHUh_err : opNormBound (toComplexMat L P0_UHUh - P0 * (U * H * Uᴴ))
      (M * εP + (15 / 4) * M * εU + (27 / 8) * εH + (19 / 4) * δ) := by
    have h1 := opNormBound_intMatMul L P0_int UHUh
    have h2 : opNormBound (toComplexMat L P0_int * toComplexMat L UHUh - P0 * (U * H * Uᴴ))
        ((3 / 2) * ((5 / 2) * M * εU + (9 / 4) * εH + (5 / 2) * δ) + εP * M) := by
      have heq : toComplexMat L P0_int * toComplexMat L UHUh - P0 * (U * H * Uᴴ) =
          toComplexMat L P0_int * (toComplexMat L UHUh - U * H * Uᴴ) +
          (toComplexMat L P0_int - P0) * (U * H * Uᴴ) := by noncomm_ring
      rw [heq]
      exact opNormBound_add (opNormBound_mul hP0i hUHUh_err) (opNormBound_mul hP0_err hUHUh_M)
    rw [(sub_add_sub_cancel (toComplexMat L P0_UHUh)
      (toComplexMat L P0_int * toComplexMat L UHUh) _).symm]
    exact opNormBound_mono (opNormBound_add h1 h2) (by linarith)
  -- Step 4: `approxHeff = intMatMul L P0_UHUh P0_int ≈ P0 * (U * H * Uᴴ) * P0`
  -- Wait: keep `‖P0_UHUh * P0_int - P0 * (U H Uᴴ) * P0‖` using `P0` on the right (`‖P0‖ = 1`)
  -- and `P0_int` on the left (`‖P0_int‖ ≤ 3/2`)! Let's bound:
  have hfinal_round := opNormBound_intMatMul L P0_UHUh P0_int
  have hfinal_alg : opNormBound
      (toComplexMat L P0_UHUh * toComplexMat L P0_int - P0 * (U * H * Uᴴ) * P0)
      ((M * εP + (15 / 4) * M * εU + (27 / 8) * εH + (19 / 4) * δ) * (3 / 2) + M * εP) := by
    have heq : toComplexMat L P0_UHUh * toComplexMat L P0_int - P0 * (U * H * Uᴴ) * P0 =
        (toComplexMat L P0_UHUh - P0 * (U * H * Uᴴ)) * toComplexMat L P0_int +
        (P0 * (U * H * Uᴴ)) * (toComplexMat L P0_int - P0) := by noncomm_ring
    rw [heq]
    exact opNormBound_add (opNormBound_mul hP0_UHUh_err hP0i) (opNormBound_mul hP0_UHUh_M hP0_err)
  rw [(sub_add_sub_cancel (toComplexMat L (approxHeff L P0_int U_int H_int))
    (toComplexMat L P0_UHUh * toComplexMat L P0_int) _).symm]
  refine opNormBound_mono (opNormBound_add hfinal_round hfinal_alg) ?_
  have h1δ : (d : ℝ) / (2 : ℝ) ^ L = δ := rfl
  have hMεP : 0 ≤ M * εP := mul_nonneg hM0 hεP0
  have hMεU : 0 ≤ M * εU := mul_nonneg hM0 hεU0
  linarith

/-- Rectangular isometry conjugation preserves `opNormBound`:
    for any `V : Matrix (Fin d) (Fin m) ℂ` with `Vᴴ * V = 1` (such as `V_log`),
    `opNormBound (Ã - A) ε → opNormBound (Vᴴ * Ã * V - Vᴴ * A * V) ε`! -/
theorem opNormBound_rect_isometry_conj {d m : ℕ} {V : Matrix (Fin d) (Fin m) ℂ}
    (hV : Vᴴ * V = 1) {A B : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}
    (hAB : opNormBound (A - B) ε) :
    opNormBound (Vᴴ * A * V - Vᴴ * B * V) ε := by
  have hVv : ∀ v : Fin m → ℂ, vNormSq (V *ᵥ v) = vNormSq v := fun v => by
    rw [vNormSq_eq_re_dot, vNormSq_eq_re_dot]
    congr 1
    calc star (V *ᵥ v) ⬝ᵥ (V *ᵥ v)
        = (star v ᵥ* Vᴴ) ⬝ᵥ (V *ᵥ v) := by rw [star_mulVec]
      _ = star v ⬝ᵥ ((Vᴴ * V) *ᵥ v) := by rw [← dotProduct_mulVec, mulVec_mulVec]
      _ = star v ⬝ᵥ v := by rw [hV, one_mulVec]
  have hVh_le : ∀ w : Fin d → ℂ, vNormSq (Vᴴ *ᵥ w) ≤ vNormSq w := fun w => by
    set u := Vᴴ *ᵥ w
    have hu_nn : 0 ≤ vNormSq u := vNormSq_nonneg u
    by_cases hu0 : vNormSq u = 0
    · rw [hu0]; exact vNormSq_nonneg w
    · have hu_pos : 0 < vNormSq u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
      have hdot : (star w ⬝ᵥ (V *ᵥ u)).re = vNormSq u := by
        have h1 : star w ⬝ᵥ (V *ᵥ (Vᴴ *ᵥ w)) = star (Vᴴ *ᵥ w) ⬝ᵥ (Vᴴ *ᵥ w) := by
          rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
        rw [h1, vNormSq_eq_re_dot]
      have hcs := re_dot_sq_le_vNormSq_mul w (V *ᵥ u)
      rw [hdot, hVv u] at hcs
      have hsq : vNormSq u * vNormSq u ≤ vNormSq w * vNormSq u := by linarith [sq (vNormSq u)]
      exact le_of_mul_le_mul_right hsq hu_pos
  have heq : Vᴴ * A * V - Vᴴ * B * V = Vᴴ * (A - B) * V := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [heq]
  refine ⟨hAB.1, fun v => ?_⟩
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  calc vNormSq (Vᴴ *ᵥ ((A - B) *ᵥ (V *ᵥ v)))
      ≤ vNormSq ((A - B) *ᵥ (V *ᵥ v)) := hVh_le _
    _ ≤ ε ^ 2 * vNormSq (V *ᵥ v) := hAB.2 (V *ᵥ v)
    _ = ε ^ 2 * vNormSq v := by rw [hVv v]

/-- Normalized trace stability: `|(Ã.trace).re / d - (A.trace).re / d| ≤ ε` whenever
    `opNormBound (Ã - A) ε` and `0 < d`. -/
theorem normTrace_abs_sub_le {d : ℕ} (hd : 0 < d) {A B : Matrix (Fin d) (Fin d) ℂ} {ε : ℝ}
    (hAB : opNormBound (A - B) ε) :
    |(A.trace).re / (d : ℝ) - (B.trace).re / (d : ℝ)| ≤ ε := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [← sub_div, abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos, mul_comm,
    ← Complex.sub_re, ← Matrix.trace_sub]
  exact trace_re_abs_le_of_opNormBound hAB

end KatoApprox

/-! ## Part 6: Verified `PolyRAM` (`RAMProg`) Matrix & Spectral Approximation Subroutines -/

section PolyRAMInfra

/-! ### 6.1. Memory Lemmas, Sequential Step Helpers, Loop Rule & Register Lifting -/

lemma memRead_memWrite (mem : List ℕ) (i j v : ℕ) :
    memRead (memWrite mem i v) j = if j = i then v else memRead mem j := by
  induction mem generalizing i j with
  | nil =>
      induction i generalizing j with
      | zero =>
          cases j with
          | zero => simp [memWrite, memRead]
          | succ j => simp [memWrite, memRead]
      | succ i ih =>
          cases j with
          | zero => simp [memWrite_succ_nil, memRead_zero_cons, memRead_nil]
          | succ j =>
              rw [memWrite_succ_nil, memRead_succ_cons, ih j]
              by_cases h : j = i
              · subst h; simp
              · simp [h, memRead_nil]
  | cons u us ih =>
      cases i with
      | zero =>
          cases j with
          | zero => simp [memWrite_zero_cons, memRead_zero_cons]
          | succ j => simp [memWrite_zero_cons, memRead_succ_cons]
      | succ i =>
          cases j with
          | zero => simp [memWrite_succ_cons, memRead_zero_cons]
          | succ j =>
              rw [memWrite_succ_cons, memRead_succ_cons, memRead_succ_cons, ih i j]
              by_cases h : j = i <;> simp [h]

lemma memWrite_bitsOfNat_le {mem : List ℕ} {i v B : ℕ}
    (hmem : ∀ x ∈ mem, (bitsOfNat x).length ≤ B)
    (hv : (bitsOfNat v).length ≤ B) :
    ∀ x ∈ memWrite mem i v, (bitsOfNat x).length ≤ B := by
  induction mem generalizing i with
  | nil =>
      induction i with
      | zero =>
          intro x hx
          rw [memWrite_zero_nil] at hx
          simp only [List.mem_singleton] at hx
          subst hx; exact hv
      | succ i ih =>
          intro x hx
          rw [memWrite_succ_nil] at hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · simp [bitsOfNat]
          · exact ih x hx'
  | cons u us ih =>
      cases i with
      | zero =>
          intro x hx
          rw [memWrite_zero_cons] at hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hv
          · exact hmem x (List.mem_cons_of_mem u hx')
      | succ i =>
          intro x hx
          rw [memWrite_succ_cons] at hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hmem x List.mem_cons_self
          · exact ih (fun y hy => hmem y (List.mem_cons_of_mem u hy)) x hx'

lemma RAMState.Bounded.writeMem {R : ℕ} {s : RAMState R} {i v B M : ℕ}
    (h : s.Bounded B M) (hi : i < M) (hv : (bitsOfNat v).length ≤ B) :
    ({ s with mem := memWrite s.mem i v }).Bounded B M := by
  refine ⟨h.1, ?_, memWrite_bitsOfNat_le h.2.2 hv⟩
  rw [memWrite_length]
  exact max_le h.2.1 hi

lemma bitsLen_of_lt {n B : ℕ} (h : n < 2 ^ B) : (bitsOfNat n).length ≤ B :=
  bitsOfNat_length_le_of_lt_two_pow h

@[simp] lemma setReg_mem {R : ℕ} (s : RAMState R) (r : Fin R) (v : ℕ) :
    (s.setReg r v).mem = s.mem := rfl

@[simp] lemma setReg_inp {R : ℕ} (s : RAMState R) (r : Fin R) (v : ℕ) :
    (s.setReg r v).inp = s.inp := rfl

@[simp] lemma setReg_out {R : ℕ} (s : RAMState R) (r : Fin R) (v : ℕ) :
    (s.setReg r v).out = s.out := rfl

@[simp] lemma setReg_regs_apply {R : ℕ} (s : RAMState R) (r r' : Fin R) (v : ℕ) :
    (s.setReg r v).regs r' = if r'.val = r.val then v else s.regs r' := by
  dsimp only [RAMState.setReg]
  rw [Function.update_apply]
  by_cases h : r' = r
  · subst h; simp
  · have hval : r'.val ≠ r.val := fun hv => h (Fin.ext hv)
    simp [h, hval]

/-- Sequential composition of a list of `RAMProg R` instructions. -/
def seqList {R : ℕ} : List (RAMProg R) → RAMProg R
  | [] => .skip
  | [p] => p
  | p :: ps => .seq p (seqList ps)

/-- Relocate a `RAMProg R₁` into a larger register file `Fin R₂` along `f : Fin R₁ → Fin R₂`. -/
def mapRegs {R₁ R₂ : ℕ} (f : Fin R₁ → Fin R₂) : RAMProg R₁ → RAMProg R₂
  | .skip => .skip
  | .seq p q => .seq (mapRegs f p) (mapRegs f q)
  | .setConst dst val => .setConst (f dst) val
  | .copy src dst => .copy (f src) (f dst)
  | .add a b dst => .add (f a) (f b) (f dst)
  | .sub a b dst => .sub (f a) (f b) (f dst)
  | .mul a b dst => .mul (f a) (f b) (f dst)
  | .div a b dst => .div (f a) (f b) (f dst)
  | .mod a b dst => .mod (f a) (f b) (f dst)
  | .lt a b dst => .lt (f a) (f b) (f dst)
  | .eq a b dst => .eq (f a) (f b) (f dst)
  | .loadArr addr dst => .loadArr (f addr) (f dst)
  | .storeArr addr val => .storeArr (f addr) (f val)
  | .readInp dst => .readInp (f dst)
  | .writeOut src => .writeOut (f src)
  | .ifNz cond thn els => .ifNz (f cond) (mapRegs f thn) (mapRegs f els)
  | .whileNz cond body => .whileNz (f cond) (mapRegs f body)

/-- Lift a `RAMState R₁` into a `RAMState R₂` preserving outside registers from `base`. -/
noncomputable def liftRegs {R₁ R₂ : ℕ} (f : Fin R₁ → Fin R₂)
    (base : Fin R₂ → ℕ) (s₁ : RAMState R₁) : RAMState R₂ :=
  { regs := fun r₂ =>
      if h : ∃ r₁ : Fin R₁, f r₁ = r₂ then s₁.regs (Classical.choose h) else base r₂
    mem := s₁.mem
    inp := s₁.inp
    out := s₁.out }

lemma liftRegs_apply_range {R₁ R₂ : ℕ} {f : Fin R₁ → Fin R₂} (hf : Function.Injective f)
    (base : Fin R₂ → ℕ) (s₁ : RAMState R₁) (r₁ : Fin R₁) :
    (liftRegs f base s₁).regs (f r₁) = s₁.regs r₁ := by
  dsimp only [liftRegs]
  have hex : ∃ r, f r = f r₁ := ⟨r₁, rfl⟩
  rw [dif_pos hex]
  congr 1
  exact hf (Classical.choose_spec hex)

lemma liftRegs_apply_outside {R₁ R₂ : ℕ} {f : Fin R₁ → Fin R₂}
    (base : Fin R₂ → ℕ) (s₁ : RAMState R₁) (r₂ : Fin R₂) (hout : ∀ r₁, f r₁ ≠ r₂) :
    (liftRegs f base s₁).regs r₂ = base r₂ := by
  dsimp only [liftRegs]
  have hnex : ¬ ∃ r₁, f r₁ = r₂ := by rintro ⟨r₁, hr⟩; exact hout r₁ hr
  rw [dif_neg hnex]

lemma liftRegs_setReg {R₁ R₂ : ℕ} {f : Fin R₁ → Fin R₂} (hf : Function.Injective f)
    (base : Fin R₂ → ℕ) (s₁ : RAMState R₁) (r : Fin R₁) (v : ℕ) :
    (liftRegs f base s₁).setReg (f r) v = liftRegs f base (s₁.setReg r v) := by
  cases s₁ with
  | mk regs mem inp out =>
      simp only [RAMState.setReg, liftRegs]
      congr 1
      funext r₂
      by_cases h : r₂ = f r
      · subst h
        have hex : ∃ r₁, f r₁ = f r := ⟨r, rfl⟩
        rw [Function.update_self, dif_pos hex, hf (Classical.choose_spec hex), Function.update_self]
      · rw [Function.update_of_ne h]
        by_cases hex : ∃ r₁, f r₁ = r₂
        · rw [dif_pos hex, dif_pos hex]
          have hne : Classical.choose hex ≠ r := fun heq => h (heq ▸ (Classical.choose_spec hex).symm)
          rw [Function.update_of_ne hne]
        · rw [dif_neg hex, dif_neg hex]

lemma liftRegs_bounded {R₁ R₂ : ℕ} {f : Fin R₁ → Fin R₂}
    {base : Fin R₂ → ℕ} {s₁ : RAMState R₁} {B M : ℕ}
    (hs₁ : s₁.Bounded B M) (hbase : ∀ r₂, (bitsOfNat (base r₂)).length ≤ B) :
    (liftRegs f base s₁).Bounded B M := by
  refine ⟨fun r₂ => ?_, hs₁.2.1, hs₁.2.2⟩
  dsimp only [liftRegs]
  split_ifs with h
  · exact hs₁.1 _
  · exact hbase r₂

/-- **Register-Lifting Theorem (`mapRegs_execExact`)**:
    Any verified `RAMProg R₁` embeds cleanly into ANY larger register file `Fin R₂` along an
    injective register map `f : Fin R₁ → Fin R₂`, leaving all registers outside `range f` intact! -/
theorem mapRegs_execExact {R₁ R₂ : ℕ} {f : Fin R₁ → Fin R₂} (hf : Function.Injective f)
    {P : RAMProg R₁} {s₁ s₁' : RAMState R₁} {k B M : ℕ}
    (hex : P.ExecExact s₁ s₁' k B M) (base : Fin R₂ → ℕ)
    (hbase : ∀ r₂, (bitsOfNat (base r₂)).length ≤ B) :
    (mapRegs f P).ExecExact (liftRegs f base s₁) (liftRegs f base s₁') k B M := by
  induction hex with
  | skip hb => exact .skip (liftRegs_bounded hb hbase)
  | seq _ _ ih1 ih2 => exact .seq (ih1 hbase) (ih2 hbase)
  | @setConst s dst val B M hb1 hb2 =>
      rw [← liftRegs_setReg hf base s dst val]
      exact .setConst (liftRegs_bounded hb1 hbase)
        (by rw [liftRegs_setReg hf]; exact liftRegs_bounded hb2 hbase)
  | @copy s src dst B M hb =>
      rw [← liftRegs_apply_range hf base s src, ← liftRegs_setReg hf base s dst]
      exact .copy (liftRegs_bounded hb hbase)
  | @add s a b dst B M hb1 hb2 =>
      have ha := liftRegs_apply_range hf base s a
      have hb := liftRegs_apply_range hf base s b
      rw [← liftRegs_setReg hf base s dst, ← ha, ← hb]
      exact .add (liftRegs_bounded hb1 hbase)
        (by rw [ha, hb, liftRegs_setReg hf]; exact liftRegs_bounded hb2 hbase)
  | @sub s a b dst B M hb1 hb2 =>
      have ha := liftRegs_apply_range hf base s a
      have hb := liftRegs_apply_range hf base s b
      rw [← liftRegs_setReg hf base s dst, ← ha, ← hb]
      exact .sub (liftRegs_bounded hb1 hbase)
        (by rw [ha, hb, liftRegs_setReg hf]; exact liftRegs_bounded hb2 hbase)
  | @mul s a b dst B M hb1 hb2 =>
      have ha := liftRegs_apply_range hf base s a
      have hb := liftRegs_apply_range hf base s b
      rw [← liftRegs_setReg hf base s dst, ← ha, ← hb]
      exact .mul (liftRegs_bounded hb1 hbase)
        (by rw [ha, hb, liftRegs_setReg hf]; exact liftRegs_bounded hb2 hbase)
  | @div s a b dst B M hb1 hb2 =>
      have ha := liftRegs_apply_range hf base s a
      have hb := liftRegs_apply_range hf base s b
      rw [← liftRegs_setReg hf base s dst, ← ha, ← hb]
      exact .div (liftRegs_bounded hb1 hbase)
        (by rw [ha, hb, liftRegs_setReg hf]; exact liftRegs_bounded hb2 hbase)
  | @mod s a b dst B M hb1 hb2 =>
      have ha := liftRegs_apply_range hf base s a
      have hb := liftRegs_apply_range hf base s b
      rw [← liftRegs_setReg hf base s dst, ← ha, ← hb]
      exact .mod (liftRegs_bounded hb1 hbase)
        (by rw [ha, hb, liftRegs_setReg hf]; exact liftRegs_bounded hb2 hbase)
  | @lt s a b dst B M hb1 hb2 =>
      have ha := liftRegs_apply_range hf base s a
      have hb := liftRegs_apply_range hf base s b
      rw [← liftRegs_setReg hf base s dst, ← ha, ← hb]
      exact .lt (liftRegs_bounded hb1 hbase)
        (by rw [ha, hb, liftRegs_setReg hf]; exact liftRegs_bounded hb2 hbase)
  | @eq s a b dst B M hb1 hb2 =>
      have ha := liftRegs_apply_range hf base s a
      have hb := liftRegs_apply_range hf base s b
      rw [← liftRegs_setReg hf base s dst, ← ha, ← hb]
      exact .eq (liftRegs_bounded hb1 hbase)
        (by rw [ha, hb, liftRegs_setReg hf]; exact liftRegs_bounded hb2 hbase)
  | @loadArr s addr dst B M hb =>
      have haddr := liftRegs_apply_range hf base s addr
      have hmem : (liftRegs f base s).mem = s.mem := rfl
      rw [← liftRegs_setReg hf base s dst, ← haddr, ← hmem]
      exact .loadArr (liftRegs_bounded hb hbase)
  | @storeArr s addr val B M hb1 hb2 =>
      have haddr := liftRegs_apply_range hf base s addr
      have hval := liftRegs_apply_range hf base s val
      have hst : liftRegs f base { s with mem := memWrite s.mem (s.regs addr) (s.regs val) } =
          { liftRegs f base s with
              mem := memWrite (liftRegs f base s).mem
                ((liftRegs f base s).regs (f addr)) ((liftRegs f base s).regs (f val)) } := by
        rw [haddr, hval]; rfl
      rw [hst]
      exact .storeArr (liftRegs_bounded hb1 hbase)
        (by rw [← hst]; exact liftRegs_bounded hb2 hbase)
  | @readInp s dst B M hb1 hb2 =>
      have hst : liftRegs f base
            { s with regs := Function.update s.regs dst (readInpVal s.inp), inp := s.inp.tail } =
          { liftRegs f base s with
              regs := Function.update (liftRegs f base s).regs (f dst)
                (readInpVal (liftRegs f base s).inp),
              inp := (liftRegs f base s).inp.tail } := by
        have hsr := liftRegs_setReg hf base s dst (readInpVal s.inp)
        simpa [RAMState.setReg, liftRegs] using hsr.symm
      rw [hst]
      exact .readInp (liftRegs_bounded hb1 hbase)
        (by rw [← hst]; exact liftRegs_bounded hb2 hbase)
  | @writeOut s src B M hb =>
      have hsrc := liftRegs_apply_range hf base s src
      have hst : liftRegs f base { s with out := s.out ++ [decide (s.regs src ≠ 0)] } =
          { liftRegs f base s with
              out := (liftRegs f base s).out ++ [decide ((liftRegs f base s).regs (f src) ≠ 0)] } := by
        rw [hsrc]; rfl
      rw [hst]
      exact .writeOut (liftRegs_bounded hb hbase)
  | @ifNz_true s s' cond thn els k B M hc _ ih =>
      exact .ifNz_true (by rwa [liftRegs_apply_range hf]) (ih hbase)
  | @ifNz_false s s' cond thn els k B M hc _ ih =>
      exact .ifNz_false (by rwa [liftRegs_apply_range hf]) (ih hbase)
  | @whileNz_false s cond body B M hb hc =>
      exact .whileNz_false (liftRegs_bounded hb hbase) (by rwa [liftRegs_apply_range hf])
  | @whileNz_true s sMid s' cond body k1 k2 B M hc _ _ ih1 ih2 =>
      exact .whileNz_true (by rwa [liftRegs_apply_range hf]) (ih1 hbase) (ih2 hbase)

theorem mapRegs_execIn {R₁ R₂ : ℕ} {f : Fin R₁ → Fin R₂} (hf : Function.Injective f)
    {P : RAMProg R₁} {s₁ s₁' : RAMState R₁} {steps B M : ℕ}
    (hex : P.ExecIn s₁ s₁' steps B M) (base : Fin R₂ → ℕ)
    (hbase : ∀ r₂, (bitsOfNat (base r₂)).length ≤ B) :
    (mapRegs f P).ExecIn (liftRegs f base s₁) (liftRegs f base s₁') steps B M := by
  obtain ⟨k, hk, h⟩ := hex
  exact ⟨k, hk, mapRegs_execExact hf h base hbase⟩

/-! ### 6.2. Structured `ExecIn` Primitives & `forLoop` Rule -/

lemma execIn_skip {R : ℕ} {s : RAMState R} {B M : ℕ} (hb : s.Bounded B M) :
    (RAMProg.skip : RAMProg R).ExecIn s s 1 B M :=
  ⟨1, le_rfl, .skip hb⟩

lemma execIn_setConst {R : ℕ} {s : RAMState R} {dst : Fin R} {val B M : ℕ}
    (hb : s.Bounded B M) (hval : (bitsOfNat val).length ≤ B) :
    (RAMProg.setConst dst val).ExecIn s (s.setReg dst val) 1 B M :=
  ⟨1, le_rfl, .setConst hb (hb.setReg hval)⟩

lemma execIn_copy {R : ℕ} {s : RAMState R} {src dst : Fin R} {B M : ℕ}
    (hb : s.Bounded B M) :
    (RAMProg.copy src dst).ExecIn s (s.setReg dst (s.regs src)) 1 B M :=
  ⟨1, le_rfl, .copy hb⟩

lemma execIn_add {R : ℕ} {s : RAMState R} {a b dst : Fin R} {B M : ℕ}
    (hb : s.Bounded B M) (hres : (bitsOfNat (s.regs a + s.regs b)).length ≤ B) :
    (RAMProg.add a b dst).ExecIn s (s.setReg dst (s.regs a + s.regs b)) 1 B M :=
  ⟨1, le_rfl, .add hb (hb.setReg hres)⟩

lemma execIn_sub {R : ℕ} {s : RAMState R} {a b dst : Fin R} {B M : ℕ}
    (hb : s.Bounded B M) :
    (RAMProg.sub a b dst).ExecIn s (s.setReg dst (s.regs a - s.regs b)) 1 B M :=
  ⟨1, le_rfl, .sub hb (hb.setReg ((bitsOfNat_length_mono (Nat.sub_le _ _)).trans (hb.1 a)))⟩

lemma execIn_mul {R : ℕ} {s : RAMState R} {a b dst : Fin R} {B M : ℕ}
    (hb : s.Bounded B M) (hres : (bitsOfNat (s.regs a * s.regs b)).length ≤ B) :
    (RAMProg.mul a b dst).ExecIn s (s.setReg dst (s.regs a * s.regs b)) 1 B M :=
  ⟨1, le_rfl, .mul hb (hb.setReg hres)⟩

lemma execIn_div {R : ℕ} {s : RAMState R} {a b dst : Fin R} {B M : ℕ}
    (hb : s.Bounded B M) :
    (RAMProg.div a b dst).ExecIn s (s.setReg dst (s.regs a / s.regs b)) 1 B M :=
  ⟨1, le_rfl, .div hb (hb.setReg ((bitsOfNat_length_mono (Nat.div_le_self _ _)).trans (hb.1 a)))⟩

lemma execIn_mod {R : ℕ} {s : RAMState R} {a b dst : Fin R} {B M : ℕ}
    (hb : s.Bounded B M) :
    (RAMProg.mod a b dst).ExecIn s (s.setReg dst (s.regs a % s.regs b)) 1 B M :=
  ⟨1, le_rfl, .mod hb (hb.setReg ((bitsOfNat_length_mono (Nat.mod_le _ _)).trans (hb.1 a)))⟩

lemma execIn_lt {R : ℕ} {s : RAMState R} {a b dst : Fin R} {B M : ℕ}
    (hb : s.Bounded B M) (hB : 1 ≤ B) :
    (RAMProg.lt a b dst).ExecIn s (s.setReg dst (if s.regs a < s.regs b then 1 else 0)) 1 B M :=
  ⟨1, le_rfl, .lt hb (hb.setReg (by split_ifs <;> simp [bitsOfNat, hB]))⟩

lemma execIn_eq {R : ℕ} {s : RAMState R} {a b dst : Fin R} {B M : ℕ}
    (hb : s.Bounded B M) (hB : 1 ≤ B) :
    (RAMProg.eq a b dst).ExecIn s (s.setReg dst (if s.regs a = s.regs b then 1 else 0)) 1 B M :=
  ⟨1, le_rfl, .eq hb (hb.setReg (by split_ifs <;> simp [bitsOfNat, hB]))⟩

lemma execIn_loadArr {R : ℕ} {s : RAMState R} {addr dst : Fin R} {B M : ℕ}
    (hb : s.Bounded B M) :
    (RAMProg.loadArr addr dst).ExecIn s (s.setReg dst (memRead s.mem (s.regs addr))) 1 B M :=
  ⟨1, le_rfl, .loadArr hb⟩

lemma execIn_storeArr {R : ℕ} {s : RAMState R} {addr val : Fin R} {B M : ℕ}
    (hb : s.Bounded B M) (haddr : s.regs addr < M) :
    (RAMProg.storeArr addr val).ExecIn s
      { s with mem := memWrite s.mem (s.regs addr) (s.regs val) } 1 B M :=
  ⟨1, le_rfl, .storeArr hb (RAMState.Bounded.writeMem hb haddr (hb.1 val))⟩

lemma execIn_ifNz_true {R : ℕ} {cond : Fin R} {thn els : RAMProg R} {s s' : RAMState R}
    {k B M : ℕ} (hc : s.regs cond ≠ 0) (ht : thn.ExecIn s s' k B M) :
    (RAMProg.ifNz cond thn els).ExecIn s s' (k + 1) B M := by
  obtain ⟨m, hm, hex⟩ := ht
  exact ⟨m + 1, Nat.add_le_add_right hm 1, .ifNz_true hc hex⟩

lemma execIn_ifNz_false {R : ℕ} {cond : Fin R} {thn els : RAMProg R} {s s' : RAMState R}
    {k B M : ℕ} (hc : s.regs cond = 0) (he : els.ExecIn s s' k B M) :
    (RAMProg.ifNz cond thn els).ExecIn s s' (k + 1) B M := by
  obtain ⟨m, hm, hex⟩ := he
  exact ⟨m + 1, Nat.add_le_add_right hm 1, .ifNz_false hc hex⟩

/-- Standard counted `for (rIdx = 0; rIdx < rBound; rIdx++) body` loop in `RAMProg R`. -/
def forLoop {R : ℕ} (rIdx rBound rCond : Fin R) (body : RAMProg R) : RAMProg R :=
  .seq (.setConst rIdx 0)
    (.seq (.lt rIdx rBound rCond)
      (.whileNz rCond
        (.seq body
          (.seq (.setConst rCond 1)
            (.seq (.add rIdx rCond rIdx) (.lt rIdx rBound rCond))))))

/-- General invariant rule for `forLoop rIdx rBound rCond body`:
    If `Inv i s` implies `s.Bounded B M`, `s.regs rIdx = i`, `s.regs rBound = n`,
    `s.regs rCond = (if i < n then 1 else 0)`, and for every `i < n`, `body` maps `Inv i s`
    to `sMid` in `≤ stepCost` steps keeping `rIdx = i`, `rBound = n` such that incrementing `rIdx`
    and re-testing `rIdx < rBound` restores `Inv (i + 1)`, then `forLoop` finishes with `Inv n s'`
    in `≤ 2 + n * (stepCost + 4) + 1` steps! -/
theorem forLoop_execIn {R : ℕ} (rIdx rBound rCond : Fin R)
    (h1 : rIdx ≠ rBound) (h2 : rIdx ≠ rCond) (h3 : rBound ≠ rCond)
    (body : RAMProg R) (n stepCost B M : ℕ) (hB : 1 ≤ B) (hnB : (bitsOfNat n).length ≤ B)
    (Inv : ℕ → RAMState R → Prop)
    (hstep : ∀ i < n, ∀ s : RAMState R, Inv i s →
      s.Bounded B M ∧ s.regs rIdx = i ∧ s.regs rBound = n ∧ s.regs rCond = 1 ∧
      ∃ sMid : RAMState R, body.ExecIn s sMid stepCost B M ∧
        sMid.Bounded B M ∧ sMid.regs rIdx = i ∧ sMid.regs rBound = n ∧
        Inv (i + 1) (((sMid.setReg rCond 1).setReg rIdx (i + 1)).setReg rCond
          (if i + 1 < n then 1 else 0)))
    (hend : ∀ s : RAMState R, Inv n s → s.Bounded B M ∧ s.regs rCond = 0)
    {s₀ : RAMState R} (hs₀_bd : s₀.Bounded B M) (hs₀_n : s₀.regs rBound = n)
    (hinit : Inv 0 ((s₀.setReg rIdx 0).setReg rCond (if 0 < n then 1 else 0))) :
    ∃ s' : RAMState R, Inv n s' ∧
      (forLoop rIdx rBound rCond body).ExecIn s₀ s' (n * (stepCost + 4) + 3) B M := by
  -- Prove the tail loop for remaining iterations `rem = n - i`
  have hloop : ∀ rem i : ℕ, i + rem = n → ∀ s : RAMState R, Inv i s →
      ∃ s' : RAMState R, Inv n s' ∧
        (RAMProg.whileNz rCond (.seq body (.seq (.setConst rCond 1)
          (.seq (.add rIdx rCond rIdx) (.lt rIdx rBound rCond))))).ExecIn s s'
          (rem * (stepCost + 4) + 1) B M := by
    intro rem
    induction rem with
    | zero =>
        intro i hi s hI
        have hin : i = n := by omega
        subst hin
        have ⟨hbd, hc0⟩ := hend s hI
        exact ⟨s, hI, 1, by omega, .whileNz_false hbd hc0⟩
    | succ rem ih =>
        intro i hi s hI
        have hilt : i < n := by omega
        obtain ⟨_, _, _, hc1, sMid, hbody, hMid_bd, hMid_i, hMid_n, hI_next⟩ := hstep i hilt s hI
        have h1_len : (bitsOfNat 1).length ≤ B := by simp [bitsOfNat, hB]
        have hi1_len : (bitsOfNat (i + 1)).length ≤ B :=
          (bitsOfNat_length_mono (by omega : i + 1 ≤ n)).trans hnB
        let s1 := sMid.setReg rCond 1
        let s2 := s1.setReg rIdx (i + 1)
        let s3 := s2.setReg rCond (if i + 1 < n then 1 else 0)
        have hp1 : (RAMProg.setConst rCond 1).ExecIn sMid s1 1 B M := execIn_setConst hMid_bd h1_len
        have hs1_bd : s1.Bounded B M := hMid_bd.setReg h1_len
        have hs1_idx : s1.regs rIdx = i := by simp [s1, RAMState.setReg, h2] ; exact hMid_i
        have hs1_cond : s1.regs rCond = 1 := by simp [s1, RAMState.setReg]
        have hp2 : (RAMProg.add rIdx rCond rIdx).ExecIn s1 s2 1 B M := by
          have h := execIn_add (a := rIdx) (b := rCond) (dst := rIdx) hs1_bd (by rw [hs1_idx, hs1_cond]; exact hi1_len)
          rwa [hs1_idx, hs1_cond] at h
        have hs2_bd : s2.Bounded B M := hs1_bd.setReg hi1_len
        have hs2_idx : s2.regs rIdx = i + 1 := by simp [s2, RAMState.setReg]
        have hs2_bnd : s2.regs rBound = n := by
          simp [s2, s1, RAMState.setReg, h1.symm, h3] ; exact hMid_n
        have hp3 : (RAMProg.lt rIdx rBound rCond).ExecIn s2 s3 1 B M := by
          have h := execIn_lt (a := rIdx) (b := rBound) (dst := rCond) hs2_bd hB
          rwa [hs2_idx, hs2_bnd] at h
        have hiter : (RAMProg.seq body (.seq (.setConst rCond 1)
            (.seq (.add rIdx rCond rIdx) (.lt rIdx rBound rCond)))).ExecIn s s3 (stepCost + 3) B M :=
          (hbody.seq (hp1.seq (hp2.seq hp3))).mono (by omega) le_rfl le_rfl
        obtain ⟨s', hI', htail⟩ := ih (i + 1) (by omega) s3 hI_next
        obtain ⟨k1, hk1, e1⟩ := hiter
        obtain ⟨k2, hk2, e2⟩ := htail
        refine ⟨s', hI', 1 + k1 + k2, ?_, .whileNz_true (by omega) e1 e2⟩
        calc 1 + k1 + k2 ≤ 1 + (stepCost + 3) + (rem * (stepCost + 4) + 1) := by omega
          _ = (rem + 1) * (stepCost + 4) + 1 := by ring
  -- Run initialization + while loop
  let sA := s₀.setReg rIdx 0
  let sB := sA.setReg rCond (if 0 < n then 1 else 0)
  have h0_len : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
  have hpA : (RAMProg.setConst rIdx 0).ExecIn s₀ sA 1 B M := execIn_setConst hs₀_bd h0_len
  have hsA_bd : sA.Bounded B M := hs₀_bd.setReg h0_len
  have hsA_idx : sA.regs rIdx = 0 := by simp [sA, RAMState.setReg]
  have hsA_bnd : sA.regs rBound = n := by simp [sA, RAMState.setReg, h1.symm, hs₀_n]
  have hpB : (RAMProg.lt rIdx rBound rCond).ExecIn sA sB 1 B M := by
    have h := execIn_lt (a := rIdx) (b := rBound) (dst := rCond) hsA_bd hB
    rwa [hsA_idx, hsA_bnd] at h
  obtain ⟨s', hI', hwhile⟩ := hloop n 0 (by omega) sB hinit
  refine ⟨s', hI', (hpA.seq (hpB.seq hwhile)).mono ?_ le_rfl le_rfl⟩
  omega

/-! ### 6.3. Sign-Magnitude Signed Integer Encoding & Verified `RAMProg` Arithmetic -/

/-- Sign-magnitude encoding `ℤ → ℕ`: `0 ↦ 0`, `+m ↦ 2m`, `-m ↦ 2m + 1`.
    Default zero memory (`0`) automatically represents `0 : ℤ`! -/
def encInt (z : ℤ) : ℕ :=
  if 0 ≤ z then 2 * z.natAbs else 2 * z.natAbs + 1

/-- Left inverse `ℕ → ℤ` of `encInt`. -/
def decInt (n : ℕ) : ℤ :=
  if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n / 2 : ℕ) : ℤ))

@[simp] lemma encInt_zero : encInt 0 = 0 := rfl

lemma decInt_encInt (z : ℤ) : decInt (encInt z) = z := by
  unfold encInt decInt
  by_cases h : 0 ≤ z
  · have hmod : (2 * z.natAbs) % 2 = 0 := by omega
    have hdiv : (2 * z.natAbs) / 2 = z.natAbs := by omega
    simp only [h, hmod, hdiv, ↓reduceIte]
    exact Int.natAbs_of_nonneg h
  · have hmod : (2 * z.natAbs + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * z.natAbs + 1) / 2 = z.natAbs := by omega
    simp only [h, hmod, hdiv, ↓reduceIte]
    have hneg : z < 0 := not_le.mp h
    have habs : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hneg.le
    omega

lemma encInt_div_two (z : ℤ) : encInt z / 2 = z.natAbs := by
  unfold encInt; split_ifs <;> omega

lemma encInt_mod_two (z : ℤ) : encInt z % 2 = if 0 ≤ z then 0 else 1 := by
  unfold encInt; split_ifs <;> omega

lemma encInt_le (z : ℤ) : encInt z ≤ 2 * z.natAbs + 1 := by
  unfold encInt; split_ifs <;> omega

lemma encInt_eq_zero_iff (z : ℤ) : encInt z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have := decInt_encInt z
    rw [h] at this
    simpa [decInt] using this.symm
  · rintro rfl; rfl

/-- Fixed 28-register layout for the verified matrix & spectral RAM engine. -/
abbrev MatReg := Fin 28

abbrev rD : MatReg := 0
abbrev rPow : MatReg := 1
abbrev rBaseA : MatReg := 2
abbrev rBaseB : MatReg := 3
abbrev rBaseOut : MatReg := 4
abbrev rBaseT1 : MatReg := 5
abbrev rBaseT2 : MatReg := 6
abbrev rScale : MatReg := 7
abbrev rI : MatReg := 8
abbrev rJ : MatReg := 9
abbrev rK : MatReg := 10
abbrev rAddr : MatReg := 11
abbrev rCondI : MatReg := 12
abbrev rCondJ : MatReg := 13
abbrev rCondK : MatReg := 14
abbrev rAcc : MatReg := 15
abbrev rValA : MatReg := 16
abbrev rValB : MatReg := 17
abbrev rProd : MatReg := 18
abbrev rZ0 : MatReg := 19
abbrev rZ1 : MatReg := 20
abbrev rZ2 : MatReg := 21
abbrev rZ3 : MatReg := 22
abbrev rZ4 : MatReg := 23
abbrev rZ5 : MatReg := 24
abbrev rZ6 : MatReg := 25
abbrev rOne : MatReg := 26
abbrev rTwo : MatReg := 27

/-- Signed addition `dst := encInt (x + y)` where `a = encInt x`, `b = encInt y`,
    using only scratch registers `19..27` (`rZ0..rTwo`). -/
def progZAdd (a b dst : MatReg) : RAMProg 28 :=
  seqList [
    .setConst rTwo 2,
    .div a rTwo rZ0, .mod a rTwo rZ1,
    .div b rTwo rZ2, .mod b rTwo rZ3,
    .eq rZ1 rZ3 rZ4,
    .ifNz rZ4
      (seqList [
        .add rZ0 rZ2 rZ5,
        .ifNz rZ5
          (seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst])
          (.setConst dst 0)
      ])
      (seqList [
        .lt rZ0 rZ2 rZ4,
        .ifNz rZ4
          (seqList [.sub rZ2 rZ0 rZ5, .mul rTwo rZ5 rZ6, .add rZ6 rZ3 dst])
          (seqList [
            .sub rZ0 rZ2 rZ5,
            .ifNz rZ5
              (seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst])
              (.setConst dst 0)
          ])
      ])
  ]

/-- Signed subtraction `dst := encInt (x - y)` where `a = encInt x`, `b = encInt y`,
    using only scratch registers `19..27`. -/
def progZSub (a b dst : MatReg) : RAMProg 28 :=
  seqList [
    .setConst rTwo 2,
    .div a rTwo rZ0, .mod a rTwo rZ1,
    .div b rTwo rZ2, .mod b rTwo rZ3,
    -- Flip sign of `b` if `b ≠ 0` (i.e. `rZ2 ≠ 0`): `rZ3 := 1 - rZ3`
    .ifNz rZ2 (seqList [.setConst rOne 1, .sub rOne rZ3 rZ3]) .skip,
    .eq rZ1 rZ3 rZ4,
    .ifNz rZ4
      (seqList [
        .add rZ0 rZ2 rZ5,
        .ifNz rZ5
          (seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst])
          (.setConst dst 0)
      ])
      (seqList [
        .lt rZ0 rZ2 rZ4,
        .ifNz rZ4
          (seqList [.sub rZ2 rZ0 rZ5, .mul rTwo rZ5 rZ6, .add rZ6 rZ3 dst])
          (seqList [
            .sub rZ0 rZ2 rZ5,
            .ifNz rZ5
              (seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst])
              (.setConst dst 0)
          ])
      ])
  ]

/-- Signed multiplication `dst := encInt (x * y)` where `a = encInt x`, `b = encInt y`,
    using only scratch registers `19..27`. -/
def progZMul (a b dst : MatReg) : RAMProg 28 :=
  seqList [
    .setConst rTwo 2,
    .div a rTwo rZ0, .mod a rTwo rZ1,
    .div b rTwo rZ2, .mod b rTwo rZ3,
    .mul rZ0 rZ2 rZ5,
    .ifNz rZ5
      (seqList [.add rZ1 rZ3 rZ4, .mod rZ4 rTwo rZ4, .mul rTwo rZ5 rZ6, .add rZ6 rZ4 dst])
      (.setConst dst 0)
  ]

/-- Signed truncating division by `2^L`: `dst := encInt (div2Pow x L)` where `a = encInt x`
    and `powReg = 2^L`, using only scratch registers `19..27`. -/
def progZDiv2Pow (a powReg dst : MatReg) : RAMProg 28 :=
  seqList [
    .setConst rTwo 2,
    .div a rTwo rZ0, .mod a rTwo rZ1,
    .div rZ0 powReg rZ5,
    .ifNz rZ5
      (seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst])
      (.setConst dst 0)
  ]

/-- Helper: exact algebraic identity behind `progZAdd`. -/
private lemma encInt_add_cases (x y : ℤ) :
    encInt (x + y) =
      if (if 0 ≤ x then 0 else 1) = (if 0 ≤ y then 0 else 1) then
        if x.natAbs + y.natAbs ≠ 0 then
          2 * (x.natAbs + y.natAbs) + (if 0 ≤ x then 0 else 1)
        else 0
      else if x.natAbs < y.natAbs then
        2 * (y.natAbs - x.natAbs) + (if 0 ≤ y then 0 else 1)
      else if x.natAbs - y.natAbs ≠ 0 then
        2 * (x.natAbs - y.natAbs) + (if 0 ≤ x then 0 else 1)
      else 0 := by
  unfold encInt
  cases x with
  | ofNat a =>
      cases y with
      | ofNat b =>
          simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, ↓reduceIte, Int.natAbs_natCast]
          have hnn : (0 : ℤ) ≤ (a : ℤ) + (b : ℤ) := by omega
          rw [if_pos hnn]
          have hna : ((a : ℤ) + (b : ℤ)).natAbs = a + b := by
            rw [← Int.natCast_add, Int.natAbs_natCast]
          rw [hna]
          split_ifs <;> omega
      | negSucc b =>
          have hnb : ¬ (0 : ℤ) ≤ Int.negSucc b := by intro h; cases h
          simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, hnb, ↓reduceIte, Int.natAbs_natCast,
            Int.natAbs_negSucc, show (0 : ℕ) ≠ 1 by decide]
          have hval : (a : ℤ) + Int.negSucc b = (a : ℤ) - ((b + 1 : ℕ) : ℤ) := by
            rw [Int.negSucc_eq]; omega
          rw [hval]
          by_cases hlt : a < b + 1
          · have hneg : ¬ (0 : ℤ) ≤ (a : ℤ) - ((b + 1 : ℕ) : ℤ) := by omega
            have hna : ((a : ℤ) - ((b + 1 : ℕ) : ℤ)).natAbs = b + 1 - a := by omega
            simp only [hneg, hlt, ↓reduceIte, hna]
          · have hnn : (0 : ℤ) ≤ (a : ℤ) - ((b + 1 : ℕ) : ℤ) := by omega
            have hna : ((a : ℤ) - ((b + 1 : ℕ) : ℤ)).natAbs = a - (b + 1) := by omega
            simp only [hnn, hlt, ↓reduceIte, hna, add_zero]
            split_ifs <;> omega
  | negSucc a =>
      cases y with
      | ofNat b =>
          have hna_n : ¬ (0 : ℤ) ≤ Int.negSucc a := by intro h; cases h
          simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, hna_n, ↓reduceIte, Int.natAbs_natCast,
            Int.natAbs_negSucc, show (1 : ℕ) ≠ 0 by decide]
          have hval : Int.negSucc a + (b : ℤ) = (b : ℤ) - ((a + 1 : ℕ) : ℤ) := by
            rw [Int.negSucc_eq]; omega
          rw [hval]
          by_cases hlt : a + 1 < b
          · have hnn : (0 : ℤ) ≤ (b : ℤ) - ((a + 1 : ℕ) : ℤ) := by omega
            have hna : ((b : ℤ) - ((a + 1 : ℕ) : ℤ)).natAbs = b - (a + 1) := by omega
            simp only [hnn, hlt, ↓reduceIte, hna, add_zero]
          · by_cases heq : a + 1 = b
            · subst heq; simp
            · have hneg : ¬ (0 : ℤ) ≤ (b : ℤ) - ((a + 1 : ℕ) : ℤ) := by omega
              have hna : ((b : ℤ) - ((a + 1 : ℕ) : ℤ)).natAbs = a + 1 - b := by omega
              have hnz : a + 1 - b ≠ 0 := by omega
              simp only [hneg, hlt, Nat.succ_eq_add_one, ↓reduceIte, hna]
              split_ifs <;> omega
      | negSucc b =>
          have hna_n : ¬ (0 : ℤ) ≤ Int.negSucc a := by intro h; cases h
          have hnb_n : ¬ (0 : ℤ) ≤ Int.negSucc b := by intro h; cases h
          have hsum_n : ¬ (0 : ℤ) ≤ Int.negSucc a + Int.negSucc b := by
            rw [Int.negSucc_eq, Int.negSucc_eq]; omega
          have hna : (Int.negSucc a + Int.negSucc b).natAbs = a + 1 + (b + 1) := by
            rw [Int.negSucc_eq, Int.negSucc_eq]; omega
          simp only [hna_n, hnb_n, hsum_n, Nat.succ_eq_add_one, ↓reduceIte, Int.natAbs_negSucc, hna]
          split_ifs <;> omega

/-- Helper: exact algebraic identity behind `progZMul`. -/
private lemma encInt_mul_cases (x y : ℤ) :
    encInt (x * y) =
      if x.natAbs * y.natAbs ≠ 0 then
        2 * (x.natAbs * y.natAbs) + ((if 0 ≤ x then 0 else 1) + (if 0 ≤ y then 0 else 1)) % 2
      else 0 := by
  unfold encInt
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hy : y = 0
    · subst hy; simp
    · have hprod_ne : x.natAbs * y.natAbs ≠ 0 :=
        Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr hx) (Int.natAbs_ne_zero.mpr hy)
      have hna : (x * y).natAbs = x.natAbs * y.natAbs := Int.natAbs_mul x y
      rw [if_pos hprod_ne, hna]
      by_cases hx0 : 0 ≤ x <;> by_cases hy0 : 0 ≤ y
      · have hxy : 0 ≤ x * y := mul_nonneg hx0 hy0
        simp [hx0, hy0, hxy]
      · have hxy : ¬ 0 ≤ x * y := not_le.mpr (mul_neg_of_pos_of_neg (lt_of_le_of_ne hx0 (Ne.symm hx)) (not_le.mp hy0))
        simp [hx0, hy0, hxy]
      · have hxy : ¬ 0 ≤ x * y := not_le.mpr (mul_neg_of_neg_of_pos (not_le.mp hx0) (lt_of_le_of_ne hy0 (Ne.symm hy)))
        simp [hx0, hy0, hxy]
      · have hxy : 0 ≤ x * y := mul_nonneg_of_nonpos_of_nonpos (le_of_lt (not_le.mp hx0)) (le_of_lt (not_le.mp hy0))
        simp [hx0, hy0, hxy]

/-- Helper: exact algebraic identity behind `progZDiv2Pow`. -/
private lemma encInt_div2Pow_cases (x : ℤ) (L : ℕ) :
    encInt (div2Pow x L) =
      if x.natAbs / (2 ^ L) ≠ 0 then
        2 * (x.natAbs / (2 ^ L)) + (if 0 ≤ x then 0 else 1)
      else 0 := by
  unfold encInt div2Pow
  cases x with
  | ofNat n =>
      have h1 : Int.tdiv (Int.ofNat n) ((2 : ℤ) ^ L) = Int.ofNat (n / 2 ^ L) := by
        have h2 : ((2 : ℤ) ^ L) = Int.ofNat (2 ^ L) := by push_cast; rfl
        rw [h2]; rfl
      rw [h1]
      simp only [Int.ofNat_eq_natCast, Int.natCast_nonneg, ↓reduceIte, Int.natAbs_natCast, add_zero]
      by_cases h : n / 2 ^ L = 0
      · simp [h]
      · simp [h]
  | negSucc n =>
      have h1 : Int.tdiv (Int.negSucc n) ((2 : ℤ) ^ L) = -Int.ofNat ((n + 1) / 2 ^ L) := by
        have h2 : ((2 : ℤ) ^ L) = Int.ofNat (2 ^ L) := by push_cast; rfl
        rw [h2]; rfl
      rw [h1]
      have hns : ¬ (0 : ℤ) ≤ Int.negSucc n := by intro h; cases h
      simp only [hns, ↓reduceIte, Int.natAbs_negSucc, Int.natAbs_neg, Int.ofNat_eq_natCast,
        Int.natAbs_natCast]
      by_cases h0 : (n + 1) / 2 ^ L = 0
      · simp [h0]
      · have hpos : 0 < (n + 1) / 2 ^ L := Nat.pos_of_ne_zero h0
        have hneg : ¬ (0 : ℤ) ≤ -(((n + 1) / 2 ^ L : ℕ) : ℤ) :=
          not_le.mpr (neg_lt_zero.mpr (Int.natCast_pos.mpr hpos))
        simp only [hneg, Nat.succ_eq_add_one, ↓reduceIte]
        split_ifs <;> omega

/-- Verified execution of `progZAdd`: computes `dst := encInt (x + y)` in `≤ 18` steps,
    preserving `mem`, `inp`, `out`, and all registers `< 19` except `dst`. -/
theorem progZAdd_execIn (a b dst : MatReg) (ha : a.val < 19) (hb : b.val < 19) (hdst : dst.val < 19)
    {s : RAMState 28} {x y : ℤ} {B M : ℕ}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B)
    (hax : s.regs a = encInt x) (hby : s.regs b = encInt y)
    (hresB : 2 * (x.natAbs + y.natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      (progZAdd a b dst).ExecIn s s' 18 B M ∧
      s'.Bounded B M ∧
      s'.regs dst = encInt (x + y) ∧
      (∀ r : MatReg, r.val < 19 → r ≠ dst → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 4 ≤ 2 ^ B := by calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  have h0_len : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
  have hB1 : 1 ≤ B := by omega
  have ha_ne_z : ∀ z : MatReg, 19 ≤ z.val → a ≠ z := fun z hz h => by rw [h] at ha; omega
  have hb_ne_z : ∀ z : MatReg, 19 ≤ z.val → b ≠ z := fun z hz h => by rw [h] at hb; omega
  -- Step 1..6: unpack `a` and `b`
  let s1 := s.setReg rTwo 2
  let s2 := s1.setReg rZ0 (x.natAbs)
  let s3 := s2.setReg rZ1 (if 0 ≤ x then 0 else 1)
  let s4 := s3.setReg rZ2 (y.natAbs)
  let s5 := s4.setReg rZ3 (if 0 ≤ y then 0 else 1)
  let s6 := s5.setReg rZ4 (if (if 0 ≤ x then 0 else 1) = (if 0 ≤ y then 0 else 1) then 1 else 0)
  have hp1 : (RAMProg.setConst rTwo 2).ExecIn s s1 1 B M := execIn_setConst hs_bd h2_len
  have hbd1 : s1.Bounded B M := hs_bd.setReg h2_len
  have hs1a : s1.regs a = encInt x := by simp [s1, RAMState.setReg, ha_ne_z rTwo (by decide), hax]
  have hs1_2 : s1.regs rTwo = 2 := by simp [s1, RAMState.setReg]
  have hp2 : (RAMProg.div a rTwo rZ0).ExecIn s1 s2 1 B M := by
    have h := execIn_div (a := a) (b := rTwo) (dst := rZ0) hbd1
    rwa [hs1a, hs1_2, encInt_div_two] at h
  have hbd2 : s2.Bounded B M := (hp2.choose_spec.2.invariants).2.1
  have hs2a : s2.regs a = encInt x := by simp [s2, RAMState.setReg, ha_ne_z rZ0 (by decide), hs1a]
  have hs2_2 : s2.regs rTwo = 2 := by simp [s2, RAMState.setReg, show rTwo ≠ rZ0 by decide, hs1_2]
  have hp3 : (RAMProg.mod a rTwo rZ1).ExecIn s2 s3 1 B M := by
    have h := execIn_mod (a := a) (b := rTwo) (dst := rZ1) hbd2
    rwa [hs2a, hs2_2, encInt_mod_two] at h
  have hbd3 : s3.Bounded B M := (hp3.choose_spec.2.invariants).2.1
  have hs3b : s3.regs b = encInt y := by
    simp [s3, s2, s1, RAMState.setReg, hb_ne_z rZ1 (by decide), hb_ne_z rZ0 (by decide),
      hb_ne_z rTwo (by decide), hby]
  have hs3_2 : s3.regs rTwo = 2 := by simp [s3, RAMState.setReg, show rTwo ≠ rZ1 by decide, hs2_2]
  have hp4 : (RAMProg.div b rTwo rZ2).ExecIn s3 s4 1 B M := by
    have h := execIn_div (a := b) (b := rTwo) (dst := rZ2) hbd3
    rwa [hs3b, hs3_2, encInt_div_two] at h
  have hbd4 : s4.Bounded B M := (hp4.choose_spec.2.invariants).2.1
  have hs4b : s4.regs b = encInt y := by simp [s4, RAMState.setReg, hb_ne_z rZ2 (by decide), hs3b]
  have hs4_2 : s4.regs rTwo = 2 := by simp [s4, RAMState.setReg, show rTwo ≠ rZ2 by decide, hs3_2]
  have hp5 : (RAMProg.mod b rTwo rZ3).ExecIn s4 s5 1 B M := by
    have h := execIn_mod (a := b) (b := rTwo) (dst := rZ3) hbd4
    rwa [hs4b, hs4_2, encInt_mod_two] at h
  have hbd5 : s5.Bounded B M := (hp5.choose_spec.2.invariants).2.1
  have hs5_z1 : s5.regs rZ1 = if 0 ≤ x then 0 else 1 := by
    simp [s5, s4, s3, RAMState.setReg, show rZ1 ≠ rZ3 by decide, show rZ1 ≠ rZ2 by decide]
  have hs5_z3 : s5.regs rZ3 = if 0 ≤ y then 0 else 1 := by simp [s5, RAMState.setReg]
  have hp6 : (RAMProg.eq rZ1 rZ3 rZ4).ExecIn s5 s6 1 B M := by
    have h := execIn_eq (a := rZ1) (b := rZ3) (dst := rZ4) hbd5 hB1
    rwa [hs5_z1, hs5_z3] at h
  have hbd6 : s6.Bounded B M := (hp6.choose_spec.2.invariants).2.1
  have hpre : (seqList [.setConst rTwo 2, .div a rTwo rZ0, .mod a rTwo rZ1,
      .div b rTwo rZ2, .mod b rTwo rZ3, .eq rZ1 rZ3 rZ4]).ExecIn s s6 6 B M :=
    (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq hp6))))).mono (by omega) le_rfl le_rfl
  have hs6_z0 : s6.regs rZ0 = x.natAbs := by
    simp [s6, s5, s4, s3, s2, RAMState.setReg, show rZ0 ≠ rZ4 by decide, show rZ0 ≠ rZ3 by decide,
      show rZ0 ≠ rZ2 by decide, show rZ0 ≠ rZ1 by decide]
  have hs6_z1 : s6.regs rZ1 = if 0 ≤ x then 0 else 1 := by
    simp [s6, RAMState.setReg, show rZ1 ≠ rZ4 by decide, hs5_z1]
  have hs6_z2 : s6.regs rZ2 = y.natAbs := by
    simp [s6, s5, s4, RAMState.setReg, show rZ2 ≠ rZ4 by decide, show rZ2 ≠ rZ3 by decide]
  have hs6_z3 : s6.regs rZ3 = if 0 ≤ y then 0 else 1 := by
    simp [s6, RAMState.setReg, show rZ3 ≠ rZ4 by decide, hs5_z3]
  have hs6_2 : s6.regs rTwo = 2 := by
    simp [s6, s5, RAMState.setReg, show rTwo ≠ rZ4 by decide, show rTwo ≠ rZ3 by decide, hs4_2]
  have hs6_low : ∀ r : MatReg, r.val < 19 → s6.regs r = s.regs r := by
    intro r hr
    have hne : ∀ z : MatReg, 19 ≤ z.val → r ≠ z := fun z hz h => by rw [h] at hr; omega
    simp [s6, s5, s4, s3, s2, s1, RAMState.setReg, hne rZ4 (by decide), hne rZ3 (by decide),
      hne rZ2 (by decide), hne rZ1 (by decide), hne rZ0 (by decide), hne rTwo (by decide)]
  -- Branch on sign equality
  rw [encInt_add_cases x y]
  by_cases hsgn : (if 0 ≤ x then 0 else 1) = (if 0 ≤ y then 0 else 1)
  · simp only [hsgn, ↓reduceIte]
    have hc6 : s6.regs rZ4 ≠ 0 := by simp [s6, RAMState.setReg, hsgn]
    let s7 := s6.setReg rZ5 (x.natAbs + y.natAbs)
    have hsum_len : (bitsOfNat (x.natAbs + y.natAbs)).length ≤ B := bitsLen_of_lt (by omega)
    have hp7 : (RAMProg.add rZ0 rZ2 rZ5).ExecIn s6 s7 1 B M := by
      have h := execIn_add (a := rZ0) (b := rZ2) (dst := rZ5) hbd6 (by rw [hs6_z0, hs6_z2]; exact hsum_len)
      rwa [hs6_z0, hs6_z2] at h
    have hbd7 : s7.Bounded B M := hbd6.setReg hsum_len
    by_cases hnz : x.natAbs + y.natAbs ≠ 0
    · rw [ite_eq_left_iff.mpr (fun h => (h hnz).elim)]
      let s8 := s7.setReg rZ6 (2 * (x.natAbs + y.natAbs))
      let s9 := s8.setReg dst (2 * (x.natAbs + y.natAbs) + (if 0 ≤ x then 0 else 1))
      have h2m_len : (bitsOfNat (2 * (x.natAbs + y.natAbs))).length ≤ B := bitsLen_of_lt (by omega)
      have hres_len : (bitsOfNat (2 * (x.natAbs + y.natAbs) + (if 0 ≤ x then 0 else 1))).length ≤ B :=
        bitsLen_of_lt (by split_ifs <;> omega)
      have hs7_2 : s7.regs rTwo = 2 := by simp [s7, RAMState.setReg, show rTwo ≠ rZ5 by decide, hs6_2]
      have hs7_z5 : s7.regs rZ5 = x.natAbs + y.natAbs := by simp [s7, RAMState.setReg]
      have hp8 : (RAMProg.mul rTwo rZ5 rZ6).ExecIn s7 s8 1 B M := by
        have h := execIn_mul (a := rTwo) (b := rZ5) (dst := rZ6) hbd7 (by rw [hs7_2, hs7_z5]; exact h2m_len)
        rwa [hs7_2, hs7_z5] at h
      have hbd8 : s8.Bounded B M := hbd7.setReg h2m_len
      have hs8_z6 : s8.regs rZ6 = 2 * (x.natAbs + y.natAbs) := by simp [s8, RAMState.setReg]
      have hs8_z1 : s8.regs rZ1 = if 0 ≤ x then 0 else 1 := by
        simp [s8, s7, RAMState.setReg, show rZ1 ≠ rZ6 by decide, show rZ1 ≠ rZ5 by decide, hs6_z1]
      have hp9 : (RAMProg.add rZ6 rZ1 dst).ExecIn s8 s9 1 B M := by
        have h := execIn_add (a := rZ6) (b := rZ1) (dst := dst) hbd8 (by rw [hs8_z6, hs8_z1]; exact hres_len)
        rwa [hs8_z6, hs8_z1] at h
      have hif2 := execIn_ifNz_true (els := .setConst dst 0) (by rw [hs7_z5]; exact hnz) (hp8.seq hp9)
      have hif1 := execIn_ifNz_true (cond := rZ4) (els := seqList [
        .lt rZ0 rZ2 rZ4,
        .ifNz rZ4
          (seqList [.sub rZ2 rZ0 rZ5, .mul rTwo rZ5 rZ6, .add rZ6 rZ3 dst])
          (seqList [.sub rZ0 rZ2 rZ5,
            .ifNz rZ5 (seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst]) (.setConst dst 0)])]) hc6 (hp7.seq hif2)
      refine ⟨s9, ?_, hbd8.setReg hres_len, by dsimp only [s9, RAMState.setReg]; rw [Function.update_self, hsgn], ?_, rfl, rfl, rfl⟩
      · exact (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq hif1)))))).mono (by omega) le_rfl le_rfl
      · intro r hr hne
        have hnz5 : r ≠ rZ5 := fun h => by subst h; simp at hr
        have hnz6 : r ≠ rZ6 := fun h => by subst h; simp at hr
        simp [s9, s8, s7, RAMState.setReg, hne, hnz6, hnz5, hs6_low r hr]
    · simp only [hnz, ↓reduceIte]
      have hz : x.natAbs + y.natAbs = 0 := not_ne_iff.mp hnz
      let s8 := s7.setReg dst 0
      have hp8 : (RAMProg.setConst dst 0).ExecIn s7 s8 1 B M := execIn_setConst hbd7 h0_len
      have hs7_z5 : s7.regs rZ5 = 0 := by dsimp only [s7, RAMState.setReg]; rw [Function.update_self, hz]
      have hif2 := execIn_ifNz_false (thn := seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst]) hs7_z5 hp8
      have hif1 := execIn_ifNz_true (cond := rZ4) (els := seqList [
        .lt rZ0 rZ2 rZ4,
        .ifNz rZ4
          (seqList [.sub rZ2 rZ0 rZ5, .mul rTwo rZ5 rZ6, .add rZ6 rZ3 dst])
          (seqList [.sub rZ0 rZ2 rZ5,
            .ifNz rZ5 (seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst]) (.setConst dst 0)])]) hc6 (hp7.seq hif2)
      refine ⟨s8, ?_, hbd7.setReg h0_len, by simp [s8, RAMState.setReg], ?_, rfl, rfl, rfl⟩
      · exact (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq hif1)))))).mono (by omega) le_rfl le_rfl
      · intro r hr hne
        have hnz5 : r ≠ rZ5 := fun h => by subst h; simp [rZ5] at hr
        simp [s8, s7, RAMState.setReg, hne, hnz5, hs6_low r hr]
  · simp only [hsgn, ↓reduceIte]
    have hc6 : s6.regs rZ4 = 0 := by simp [s6, RAMState.setReg, hsgn]
    let s7 := s6.setReg rZ4 (if x.natAbs < y.natAbs then 1 else 0)
    have hp7 : (RAMProg.lt rZ0 rZ2 rZ4).ExecIn s6 s7 1 B M := by
      have h := execIn_lt (a := rZ0) (b := rZ2) (dst := rZ4) hbd6 hB1
      rwa [hs6_z0, hs6_z2] at h
    have hbd7 : s7.Bounded B M := (hp7.choose_spec.2.invariants).2.1
    have hs7_z0 : s7.regs rZ0 = x.natAbs := by simp [s7, RAMState.setReg, show rZ0 ≠ rZ4 by decide, hs6_z0]
    have hs7_z1 : s7.regs rZ1 = if 0 ≤ x then 0 else 1 := by simp [s7, RAMState.setReg, show rZ1 ≠ rZ4 by decide, hs6_z1]
    have hs7_z2 : s7.regs rZ2 = y.natAbs := by simp [s7, RAMState.setReg, show rZ2 ≠ rZ4 by decide, hs6_z2]
    have hs7_z3 : s7.regs rZ3 = if 0 ≤ y then 0 else 1 := by simp [s7, RAMState.setReg, show rZ3 ≠ rZ4 by decide, hs6_z3]
    have hs7_2 : s7.regs rTwo = 2 := by simp [s7, RAMState.setReg, show rTwo ≠ rZ4 by decide, hs6_2]
    by_cases hlt : x.natAbs < y.natAbs
    · simp only [hlt, ↓reduceIte]
      have hc7 : s7.regs rZ4 ≠ 0 := by simp [s7, RAMState.setReg, hlt]
      let s8 := s7.setReg rZ5 (y.natAbs - x.natAbs)
      let s9 := s8.setReg rZ6 (2 * (y.natAbs - x.natAbs))
      let s10 := s9.setReg dst (2 * (y.natAbs - x.natAbs) + (if 0 ≤ y then 0 else 1))
      have hp8 : (RAMProg.sub rZ2 rZ0 rZ5).ExecIn s7 s8 1 B M := by
        have h := execIn_sub (a := rZ2) (b := rZ0) (dst := rZ5) hbd7
        rwa [hs7_z2, hs7_z0] at h
      have hbd8 : s8.Bounded B M := (hp8.choose_spec.2.invariants).2.1
      have h2m_len : (bitsOfNat (2 * (y.natAbs - x.natAbs))).length ≤ B := bitsLen_of_lt (by omega)
      have hres_len : (bitsOfNat (2 * (y.natAbs - x.natAbs) + (if 0 ≤ y then 0 else 1))).length ≤ B :=
        bitsLen_of_lt (by split_ifs <;> omega)
      have hs8_2 : s8.regs rTwo = 2 := by simp [s8, RAMState.setReg, show rTwo ≠ rZ5 by decide, hs7_2]
      have hs8_z5 : s8.regs rZ5 = y.natAbs - x.natAbs := by simp [s8, RAMState.setReg]
      have hp9 : (RAMProg.mul rTwo rZ5 rZ6).ExecIn s8 s9 1 B M := by
        have h := execIn_mul (a := rTwo) (b := rZ5) (dst := rZ6) hbd8 (by rw [hs8_2, hs8_z5]; exact h2m_len)
        rwa [hs8_2, hs8_z5] at h
      have hbd9 : s9.Bounded B M := hbd8.setReg h2m_len
      have hs9_z6 : s9.regs rZ6 = 2 * (y.natAbs - x.natAbs) := by simp [s9, RAMState.setReg]
      have hs9_z3 : s9.regs rZ3 = if 0 ≤ y then 0 else 1 := by
        simp [s9, s8, RAMState.setReg, show rZ3 ≠ rZ6 by decide, show rZ3 ≠ rZ5 by decide, hs7_z3]
      have hp10 : (RAMProg.add rZ6 rZ3 dst).ExecIn s9 s10 1 B M := by
        have h := execIn_add (a := rZ6) (b := rZ3) (dst := dst) hbd9 (by rw [hs9_z6, hs9_z3]; exact hres_len)
        rwa [hs9_z6, hs9_z3] at h
      have hif2 := execIn_ifNz_true (els := seqList [
        .sub rZ0 rZ2 rZ5,
        .ifNz rZ5 (seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst]) (.setConst dst 0)])
        hc7 (hp8.seq (hp9.seq hp10))
      have hif1 := execIn_ifNz_false (cond := rZ4) (thn := seqList [
        .add rZ0 rZ2 rZ5,
        .ifNz rZ5 (seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst]) (.setConst dst 0)])
        hc6 (hp7.seq hif2)
      refine ⟨s10, ?_, hbd9.setReg hres_len, by simp [s10, RAMState.setReg], ?_, rfl, rfl, rfl⟩
      · exact (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq hif1)))))).mono (by omega) le_rfl le_rfl
      · intro r hr hne
        have hnz4 : r ≠ rZ4 := fun h => by subst h; simp at hr
        have hnz5 : r ≠ rZ5 := fun h => by subst h; simp at hr
        have hnz6 : r ≠ rZ6 := fun h => by subst h; simp at hr
        simp [s10, s9, s8, s7, RAMState.setReg, hne, hnz6, hnz5, hnz4, hs6_low r hr]
    · simp only [hlt, ↓reduceIte]
      have hc7 : s7.regs rZ4 = 0 := by simp [s7, RAMState.setReg, hlt]
      let s8 := s7.setReg rZ5 (x.natAbs - y.natAbs)
      have hp8 : (RAMProg.sub rZ0 rZ2 rZ5).ExecIn s7 s8 1 B M := by
        have h := execIn_sub (a := rZ0) (b := rZ2) (dst := rZ5) hbd7
        rwa [hs7_z0, hs7_z2] at h
      have hbd8 : s8.Bounded B M := (hp8.choose_spec.2.invariants).2.1
      by_cases hnz : x.natAbs - y.natAbs ≠ 0
      · rw [ite_eq_left_iff.mpr (fun h => (h hnz).elim)]
        let s9 := s8.setReg rZ6 (2 * (x.natAbs - y.natAbs))
        let s10 := s9.setReg dst (2 * (x.natAbs - y.natAbs) + (if 0 ≤ x then 0 else 1))
        have h2m_len : (bitsOfNat (2 * (x.natAbs - y.natAbs))).length ≤ B := bitsLen_of_lt (by omega)
        have hres_len : (bitsOfNat (2 * (x.natAbs - y.natAbs) + (if 0 ≤ x then 0 else 1))).length ≤ B :=
          bitsLen_of_lt (by split_ifs <;> omega)
        have hs8_2 : s8.regs rTwo = 2 := by simp [s8, RAMState.setReg, show rTwo ≠ rZ5 by decide, hs7_2]
        have hs8_z5 : s8.regs rZ5 = x.natAbs - y.natAbs := by simp [s8, RAMState.setReg]
        have hp9 : (RAMProg.mul rTwo rZ5 rZ6).ExecIn s8 s9 1 B M := by
          have h := execIn_mul (a := rTwo) (b := rZ5) (dst := rZ6) hbd8 (by rw [hs8_2, hs8_z5]; exact h2m_len)
          rwa [hs8_2, hs8_z5] at h
        have hbd9 : s9.Bounded B M := hbd8.setReg h2m_len
        have hs9_z6 : s9.regs rZ6 = 2 * (x.natAbs - y.natAbs) := by simp [s9, RAMState.setReg]
        have hs9_z1 : s9.regs rZ1 = if 0 ≤ x then 0 else 1 := by
          simp [s9, s8, RAMState.setReg, show rZ1 ≠ rZ6 by decide, show rZ1 ≠ rZ5 by decide, hs7_z1]
        have hp10 : (RAMProg.add rZ6 rZ1 dst).ExecIn s9 s10 1 B M := by
          have h := execIn_add (a := rZ6) (b := rZ1) (dst := dst) hbd9 (by rw [hs9_z6, hs9_z1]; exact hres_len)
          rwa [hs9_z6, hs9_z1] at h
        have hif3 := execIn_ifNz_true (els := .setConst dst 0) (by rw [hs8_z5]; exact hnz) (hp9.seq hp10)
        have hif2 := execIn_ifNz_false (thn := seqList [.sub rZ2 rZ0 rZ5, .mul rTwo rZ5 rZ6, .add rZ6 rZ3 dst])
          hc7 (hp8.seq hif3)
        have hif1 := execIn_ifNz_false (cond := rZ4) (thn := seqList [
          .add rZ0 rZ2 rZ5,
          .ifNz rZ5 (seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst]) (.setConst dst 0)])
          hc6 (hp7.seq hif2)
        refine ⟨s10, ?_, hbd9.setReg hres_len, by simp [s10, RAMState.setReg], ?_, rfl, rfl, rfl⟩
        · exact (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq hif1)))))).mono (by omega) le_rfl le_rfl
        · intro r hr hne
          have hnz4 : r ≠ rZ4 := fun h => by subst h; simp at hr
          have hnz5 : r ≠ rZ5 := fun h => by subst h; simp at hr
          have hnz6 : r ≠ rZ6 := fun h => by subst h; simp at hr
          simp [s10, s9, s8, s7, RAMState.setReg, hne, hnz6, hnz5, hnz4, hs6_low r hr]
      · simp only [hnz, ↓reduceIte]
        have hz : x.natAbs - y.natAbs = 0 := not_ne_iff.mp hnz
        let s9 := s8.setReg dst 0
        have hp9 : (RAMProg.setConst dst 0).ExecIn s8 s9 1 B M := execIn_setConst hbd8 h0_len
        have hs8_z5 : s8.regs rZ5 = 0 := by dsimp only [s8, RAMState.setReg]; rw [Function.update_self, hz]
        have hif3 := execIn_ifNz_false (thn := seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst]) hs8_z5 hp9
        have hif2 := execIn_ifNz_false (thn := seqList [.sub rZ2 rZ0 rZ5, .mul rTwo rZ5 rZ6, .add rZ6 rZ3 dst])
          hc7 (hp8.seq hif3)
        have hif1 := execIn_ifNz_false (cond := rZ4) (thn := seqList [
          .add rZ0 rZ2 rZ5,
          .ifNz rZ5 (seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst]) (.setConst dst 0)])
          hc6 (hp7.seq hif2)
        refine ⟨s9, ?_, hbd8.setReg h0_len, by simp [s9, RAMState.setReg], ?_, rfl, rfl, rfl⟩
        · exact (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq hif1)))))).mono (by omega) le_rfl le_rfl
        · intro r hr hne
          have hnz4 : r ≠ rZ4 := fun h => by subst h; simp [rZ4] at hr
          have hnz5 : r ≠ rZ5 := fun h => by subst h; simp [rZ5] at hr
          simp [s9, s8, s7, RAMState.setReg, hne, hnz5, hnz4, hs6_low r hr]

/-- Verified execution of `progZSub`: computes `dst := encInt (x - y)` in `≤ 22` steps. -/
theorem progZSub_execIn (a b dst : MatReg) (ha : a.val < 19) (hb : b.val < 19) (hdst : dst.val < 19)
    {s : RAMState 28} {x y : ℤ} {B M : ℕ}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B)
    (hax : s.regs a = encInt x) (hby : s.regs b = encInt y)
    (hresB : 2 * (x.natAbs + y.natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      (progZSub a b dst).ExecIn s s' 22 B M ∧
      s'.Bounded B M ∧
      s'.regs dst = encInt (x - y) ∧
      (∀ r : MatReg, r.val < 19 → r ≠ dst → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  -- Notice `progZSub` unpacks `(a, b)`, flips `rZ3` iff `y.natAbs ≠ 0` (turning `(y.natAbs, s_y)` into
  -- `((-y).natAbs, s_{-y})`), then runs the exact tail of `progZAdd`!
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 4 ≤ 2 ^ B := by calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  have h1_len : (bitsOfNat 1).length ≤ B := by simp [bitsOfNat]; omega
  have h0_len : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
  have hB1 : 1 ≤ B := by omega
  have ha_ne_z : ∀ z : MatReg, 19 ≤ z.val → a ≠ z := fun z hz h => by rw [h] at ha; omega
  have hb_ne_z : ∀ z : MatReg, 19 ≤ z.val → b ≠ z := fun z hz h => by rw [h] at hb; omega
  let s1 := s.setReg rTwo 2
  let s2 := s1.setReg rZ0 x.natAbs
  let s3 := s2.setReg rZ1 (if 0 ≤ x then 0 else 1)
  let s4 := s3.setReg rZ2 y.natAbs
  let s5 := s4.setReg rZ3 (if 0 ≤ y then 0 else 1)
  have hp1 : (RAMProg.setConst rTwo 2).ExecIn s s1 1 B M := execIn_setConst hs_bd h2_len
  have hbd1 : s1.Bounded B M := hs_bd.setReg h2_len
  have hs1a : s1.regs a = encInt x := by simp [s1, RAMState.setReg, ha_ne_z rTwo (by decide), hax]
  have hs1_2 : s1.regs rTwo = 2 := by simp [s1, RAMState.setReg]
  have hp2 : (RAMProg.div a rTwo rZ0).ExecIn s1 s2 1 B M := by
    have h := execIn_div (a := a) (b := rTwo) (dst := rZ0) hbd1
    rwa [hs1a, hs1_2, encInt_div_two] at h
  have hbd2 : s2.Bounded B M := (hp2.choose_spec.2.invariants).2.1
  have hs2a : s2.regs a = encInt x := by simp [s2, RAMState.setReg, ha_ne_z rZ0 (by decide), hs1a]
  have hs2_2 : s2.regs rTwo = 2 := by simp [s2, RAMState.setReg, show rTwo ≠ rZ0 by decide, hs1_2]
  have hp3 : (RAMProg.mod a rTwo rZ1).ExecIn s2 s3 1 B M := by
    have h := execIn_mod (a := a) (b := rTwo) (dst := rZ1) hbd2
    rwa [hs2a, hs2_2, encInt_mod_two] at h
  have hbd3 : s3.Bounded B M := (hp3.choose_spec.2.invariants).2.1
  have hs3b : s3.regs b = encInt y := by
    simp [s3, s2, s1, RAMState.setReg, hb_ne_z rZ1 (by decide), hb_ne_z rZ0 (by decide),
      hb_ne_z rTwo (by decide), hby]
  have hs3_2 : s3.regs rTwo = 2 := by simp [s3, RAMState.setReg, show rTwo ≠ rZ1 by decide, hs2_2]
  have hp4 : (RAMProg.div b rTwo rZ2).ExecIn s3 s4 1 B M := by
    have h := execIn_div (a := b) (b := rTwo) (dst := rZ2) hbd3
    rwa [hs3b, hs3_2, encInt_div_two] at h
  have hbd4 : s4.Bounded B M := (hp4.choose_spec.2.invariants).2.1
  have hs4b : s4.regs b = encInt y := by simp [s4, RAMState.setReg, hb_ne_z rZ2 (by decide), hs3b]
  have hs4_2 : s4.regs rTwo = 2 := by simp [s4, RAMState.setReg, show rTwo ≠ rZ2 by decide, hs3_2]
  have hp5 : (RAMProg.mod b rTwo rZ3).ExecIn s4 s5 1 B M := by
    have h := execIn_mod (a := b) (b := rTwo) (dst := rZ3) hbd4
    rwa [hs4b, hs4_2, encInt_mod_two] at h
  have hbd5 : s5.Bounded B M := (hp5.choose_spec.2.invariants).2.1
  have hs5_z0 : s5.regs rZ0 = x.natAbs := by
    simp [s5, s4, s3, s2, RAMState.setReg, show rZ0 ≠ rZ3 by decide, show rZ0 ≠ rZ2 by decide,
      show rZ0 ≠ rZ1 by decide]
  have hs5_z1 : s5.regs rZ1 = if 0 ≤ x then 0 else 1 := by
    simp [s5, s4, s3, RAMState.setReg, show rZ1 ≠ rZ3 by decide, show rZ1 ≠ rZ2 by decide]
  have hs5_z2 : s5.regs rZ2 = y.natAbs := by
    simp [s5, s4, RAMState.setReg, show rZ2 ≠ rZ3 by decide]
  have hs5_z3 : s5.regs rZ3 = if 0 ≤ y then 0 else 1 := by simp [s5, RAMState.setReg]
  have hs5_2 : s5.regs rTwo = 2 := by
    simp [s5, RAMState.setReg, show rTwo ≠ rZ3 by decide, hs4_2]
  -- Sign-flip block produces `s5f` with `rZ3 = if 0 ≤ -y then 0 else 1`
  have hflip : ∃ s5f : RAMState 28,
      (RAMProg.ifNz rZ2 (seqList [.setConst rOne 1, .sub rOne rZ3 rZ3]) .skip).ExecIn s5 s5f 3 B M ∧
      s5f.Bounded B M ∧
      s5f.regs rZ0 = x.natAbs ∧ s5f.regs rZ1 = (if 0 ≤ x then 0 else 1) ∧
      s5f.regs rZ2 = (-y).natAbs ∧ s5f.regs rZ3 = (if 0 ≤ -y then 0 else 1) ∧
      s5f.regs rTwo = 2 ∧
      (∀ r : MatReg, r.val < 19 → s5f.regs r = s.regs r) ∧
      s5f.mem = s.mem ∧ s5f.inp = s.inp ∧ s5f.out = s.out := by
    have hs5_low : ∀ r : MatReg, r.val < 19 → s5.regs r = s.regs r := by
      intro r hr
      have hne : ∀ z : MatReg, 19 ≤ z.val → r ≠ z := fun z hz h => by rw [h] at hr; omega
      simp [s5, s4, s3, s2, s1, RAMState.setReg, hne rZ3 (by decide), hne rZ2 (by decide),
        hne rZ1 (by decide), hne rZ0 (by decide), hne rTwo (by decide)]
    by_cases hy0 : y = 0
    · subst hy0
      refine ⟨s5, (execIn_ifNz_false (by simp [hs5_z2]) (execIn_skip hbd5)).mono (by omega) le_rfl le_rfl,
        hbd5, hs5_z0, hs5_z1, by simp [hs5_z2], by simp [hs5_z3], hs5_2, hs5_low, rfl, rfl, rfl⟩
    · have hynz : y.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hy0
      let sf1 := s5.setReg rOne 1
      let sf2 := sf1.setReg rZ3 (1 - (if 0 ≤ y then 0 else 1))
      have hf1 : (RAMProg.setConst rOne 1).ExecIn s5 sf1 1 B M := execIn_setConst hbd5 h1_len
      have hbdf1 : sf1.Bounded B M := hbd5.setReg h1_len
      have hf2 : (RAMProg.sub rOne rZ3 rZ3).ExecIn sf1 sf2 1 B M := by
        have h := execIn_sub (a := rOne) (b := rZ3) (dst := rZ3) hbdf1
        have h1 : sf1.regs rOne = 1 := by simp [sf1, RAMState.setReg]
        have h2 : sf1.regs rZ3 = if 0 ≤ y then 0 else 1 := by
          simp [sf1, RAMState.setReg, show rZ3 ≠ rOne by decide, hs5_z3]
        rwa [h1, h2] at h
      have hbdf2 : sf2.Bounded B M := (hf2.choose_spec.2.invariants).2.1
      have hsf2_z3 : sf2.regs rZ3 = if 0 ≤ -y then 0 else 1 := by
        simp only [sf2, RAMState.setReg, Function.update_self]
        by_cases h : 0 ≤ y
        · have hn : ¬ 0 ≤ -y := by omega
          simp only [h, hn, ↓reduceIte]
        · have hp : 0 ≤ -y := by omega
          simp only [h, hp, ↓reduceIte]
      refine ⟨sf2, execIn_ifNz_true (by rw [hs5_z2]; exact hynz) (hf1.seq hf2), hbdf2,
        by simp [sf2, sf1, RAMState.setReg, show rZ0 ≠ rZ3 by decide, show rZ0 ≠ rOne by decide, hs5_z0],
        by simp [sf2, sf1, RAMState.setReg, show rZ1 ≠ rZ3 by decide, show rZ1 ≠ rOne by decide, hs5_z1],
        by simp [sf2, sf1, RAMState.setReg, show rZ2 ≠ rZ3 by decide, show rZ2 ≠ rOne by decide, hs5_z2],
        hsf2_z3,
        by simp [sf2, sf1, RAMState.setReg, show rTwo ≠ rZ3 by decide, show rTwo ≠ rOne by decide, hs5_2],
        ?_, rfl, rfl, rfl⟩
      intro r hr
      have hne3 : r ≠ rZ3 := fun h => by subst h; simp [rZ3] at hr
      have hne1 : r ≠ rOne := fun h => by subst h; simp [rOne] at hr
      simp [sf2, sf1, RAMState.setReg, hne3, hne1, hs5_low r hr]
  obtain ⟨s5f, hpf, hbd5f, hz0, hz1, hz2, hz3, h2f, hlowf, hmemf, hinpf, houtf⟩ := hflip
  -- Now run the remaining `add` tail for `x` and `-y`!
  let s6 := s5f.setReg rZ4 (if (if 0 ≤ x then 0 else 1) = (if 0 ≤ -y then 0 else 1) then 1 else 0)
  have hp6 : (RAMProg.eq rZ1 rZ3 rZ4).ExecIn s5f s6 1 B M := by
    have h := execIn_eq (a := rZ1) (b := rZ3) (dst := rZ4) hbd5f hB1
    rwa [hz1, hz3] at h
  have hbd6 : s6.Bounded B M := (hp6.choose_spec.2.invariants).2.1
  have hs6_z0 : s6.regs rZ0 = x.natAbs := by simp [s6, RAMState.setReg, show rZ0 ≠ rZ4 by decide, hz0]
  have hs6_z1 : s6.regs rZ1 = if 0 ≤ x then 0 else 1 := by simp [s6, RAMState.setReg, show rZ1 ≠ rZ4 by decide, hz1]
  have hs6_z2 : s6.regs rZ2 = (-y).natAbs := by simp [s6, RAMState.setReg, show rZ2 ≠ rZ4 by decide, hz2]
  have hs6_z3 : s6.regs rZ3 = if 0 ≤ -y then 0 else 1 := by simp [s6, RAMState.setReg, show rZ3 ≠ rZ4 by decide, hz3]
  have hs6_2 : s6.regs rTwo = 2 := by simp [s6, RAMState.setReg, show rTwo ≠ rZ4 by decide, h2f]
  have hs6_low : ∀ r : MatReg, r.val < 19 → s6.regs r = s.regs r := by
    intro r hr
    have hne : r ≠ rZ4 := fun h => by subst h; simp [rZ4] at hr
    simp [s6, RAMState.setReg, hne, hlowf r hr]
  have hresB' : 2 * (x.natAbs + (-y).natAbs) + 1 < 2 ^ B := by simpa using hresB
  rw [sub_eq_add_neg, encInt_add_cases x (-y)]
  by_cases hsgn : (if 0 ≤ x then 0 else 1) = (if 0 ≤ -y then 0 else 1)
  · simp only [hsgn, ↓reduceIte]
    have hc6 : s6.regs rZ4 ≠ 0 := by
      simp only [s6, RAMState.setReg, Function.update_self, hsgn, ↓reduceIte]; decide
    let s7 := s6.setReg rZ5 (x.natAbs + (-y).natAbs)
    have hsum_len : (bitsOfNat (x.natAbs + (-y).natAbs)).length ≤ B := bitsLen_of_lt (by omega)
    have hp7 : (RAMProg.add rZ0 rZ2 rZ5).ExecIn s6 s7 1 B M := by
      have h := execIn_add (a := rZ0) (b := rZ2) (dst := rZ5) hbd6 (by rw [hs6_z0, hs6_z2]; exact hsum_len)
      rwa [hs6_z0, hs6_z2] at h
    have hbd7 : s7.Bounded B M := hbd6.setReg hsum_len
    by_cases hnz : x.natAbs + (-y).natAbs ≠ 0
    · rw [ite_eq_left_iff.mpr (fun h => (h hnz).elim)]
      let s8 := s7.setReg rZ6 (2 * (x.natAbs + (-y).natAbs))
      let s9 := s8.setReg dst (2 * (x.natAbs + (-y).natAbs) + (if 0 ≤ x then 0 else 1))
      have h2m_len : (bitsOfNat (2 * (x.natAbs + (-y).natAbs))).length ≤ B := bitsLen_of_lt (by omega)
      have hres_len : (bitsOfNat (2 * (x.natAbs + (-y).natAbs) + (if 0 ≤ x then 0 else 1))).length ≤ B :=
        bitsLen_of_lt (by split_ifs <;> omega)
      have hs7_2 : s7.regs rTwo = 2 := by simp [s7, RAMState.setReg, show rTwo ≠ rZ5 by decide, hs6_2]
      have hs7_z5 : s7.regs rZ5 = x.natAbs + (-y).natAbs := by simp [s7, RAMState.setReg]
      have hp8 : (RAMProg.mul rTwo rZ5 rZ6).ExecIn s7 s8 1 B M := by
        have h := execIn_mul (a := rTwo) (b := rZ5) (dst := rZ6) hbd7 (by rw [hs7_2, hs7_z5]; exact h2m_len)
        rwa [hs7_2, hs7_z5] at h
      have hbd8 : s8.Bounded B M := hbd7.setReg h2m_len
      have hs8_z6 : s8.regs rZ6 = 2 * (x.natAbs + (-y).natAbs) := by simp [s8, RAMState.setReg]
      have hs8_z1 : s8.regs rZ1 = if 0 ≤ x then 0 else 1 := by
        simp [s8, s7, RAMState.setReg, show rZ1 ≠ rZ6 by decide, show rZ1 ≠ rZ5 by decide, hs6_z1]
      have hp9 : (RAMProg.add rZ6 rZ1 dst).ExecIn s8 s9 1 B M := by
        have h := execIn_add (a := rZ6) (b := rZ1) (dst := dst) hbd8 (by rw [hs8_z6, hs8_z1]; exact hres_len)
        rwa [hs8_z6, hs8_z1] at h
      have hif2 := execIn_ifNz_true (els := .setConst dst 0) (by rw [hs7_z5]; exact hnz) (hp8.seq hp9)
      have hif1 := execIn_ifNz_true (cond := rZ4) (els := seqList [
        .lt rZ0 rZ2 rZ4,
        .ifNz rZ4
          (seqList [.sub rZ2 rZ0 rZ5, .mul rTwo rZ5 rZ6, .add rZ6 rZ3 dst])
          (seqList [.sub rZ0 rZ2 rZ5,
            .ifNz rZ5 (seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst]) (.setConst dst 0)])]) hc6 (hp7.seq hif2)
      refine ⟨s9, ?_, hbd8.setReg hres_len, by dsimp only [s9, RAMState.setReg]; rw [Function.update_self, hsgn], ?_, hmemf, hinpf, houtf⟩
      · exact (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hpf.seq (hp6.seq hif1))))))).mono
          (by omega) le_rfl le_rfl
      · intro r hr hne
        have hnz5 : r ≠ rZ5 := fun h => by subst h; simp at hr
        have hnz6 : r ≠ rZ6 := fun h => by subst h; simp at hr
        simp [s9, s8, s7, RAMState.setReg, hne, hnz6, hnz5, hs6_low r hr]
    · simp only [hnz, ↓reduceIte]
      have hz : x.natAbs + (-y).natAbs = 0 := not_ne_iff.mp hnz
      let s8 := s7.setReg dst 0
      have hp8 : (RAMProg.setConst dst 0).ExecIn s7 s8 1 B M := execIn_setConst hbd7 h0_len
      have hs7_z5 : s7.regs rZ5 = 0 := by dsimp only [s7, RAMState.setReg]; rw [Function.update_self, hz]
      have hif2 := execIn_ifNz_false (thn := seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst]) hs7_z5 hp8
      have hif1 := execIn_ifNz_true (cond := rZ4) (els := seqList [
        .lt rZ0 rZ2 rZ4,
        .ifNz rZ4
          (seqList [.sub rZ2 rZ0 rZ5, .mul rTwo rZ5 rZ6, .add rZ6 rZ3 dst])
          (seqList [.sub rZ0 rZ2 rZ5,
            .ifNz rZ5 (seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst]) (.setConst dst 0)])]) hc6 (hp7.seq hif2)
      refine ⟨s8, ?_, hbd7.setReg h0_len, by simp [s8, RAMState.setReg], ?_, hmemf, hinpf, houtf⟩
      · exact (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hpf.seq (hp6.seq hif1))))))).mono
          (by omega) le_rfl le_rfl
      · intro r hr hne
        have hnz5 : r ≠ rZ5 := fun h => by subst h; simp [rZ5] at hr
        simp [s8, s7, RAMState.setReg, hne, hnz5, hs6_low r hr]
  · simp only [hsgn, ↓reduceIte]
    have hc6 : s6.regs rZ4 = 0 := by
      simp only [s6, RAMState.setReg, Function.update_self, hsgn, ↓reduceIte]
    let s7 := s6.setReg rZ4 (if x.natAbs < (-y).natAbs then 1 else 0)
    have hp7 : (RAMProg.lt rZ0 rZ2 rZ4).ExecIn s6 s7 1 B M := by
      have h := execIn_lt (a := rZ0) (b := rZ2) (dst := rZ4) hbd6 hB1
      rwa [hs6_z0, hs6_z2] at h
    have hbd7 : s7.Bounded B M := (hp7.choose_spec.2.invariants).2.1
    have hs7_z0 : s7.regs rZ0 = x.natAbs := by simp [s7, RAMState.setReg, show rZ0 ≠ rZ4 by decide, hs6_z0]
    have hs7_z1 : s7.regs rZ1 = if 0 ≤ x then 0 else 1 := by simp [s7, RAMState.setReg, show rZ1 ≠ rZ4 by decide, hs6_z1]
    have hs7_z2 : s7.regs rZ2 = (-y).natAbs := by simp [s7, RAMState.setReg, show rZ2 ≠ rZ4 by decide, hs6_z2]
    have hs7_z3 : s7.regs rZ3 = if 0 ≤ -y then 0 else 1 := by simp [s7, RAMState.setReg, show rZ3 ≠ rZ4 by decide, hs6_z3]
    have hs7_2 : s7.regs rTwo = 2 := by simp [s7, RAMState.setReg, show rTwo ≠ rZ4 by decide, hs6_2]
    by_cases hlt : x.natAbs < (-y).natAbs
    · simp only [hlt, ↓reduceIte]
      have hc7 : s7.regs rZ4 ≠ 0 := by
        simp only [s7, RAMState.setReg, Function.update_self, hlt, ↓reduceIte]; decide
      let s8 := s7.setReg rZ5 ((-y).natAbs - x.natAbs)
      let s9 := s8.setReg rZ6 (2 * ((-y).natAbs - x.natAbs))
      let s10 := s9.setReg dst (2 * ((-y).natAbs - x.natAbs) + (if 0 ≤ -y then 0 else 1))
      have hp8 : (RAMProg.sub rZ2 rZ0 rZ5).ExecIn s7 s8 1 B M := by
        have h := execIn_sub (a := rZ2) (b := rZ0) (dst := rZ5) hbd7
        rwa [hs7_z2, hs7_z0] at h
      have hbd8 : s8.Bounded B M := (hp8.choose_spec.2.invariants).2.1
      have h2m_len : (bitsOfNat (2 * ((-y).natAbs - x.natAbs))).length ≤ B := bitsLen_of_lt (by omega)
      have hres_len : (bitsOfNat (2 * ((-y).natAbs - x.natAbs) + (if 0 ≤ -y then 0 else 1))).length ≤ B :=
        bitsLen_of_lt (by split_ifs <;> omega)
      have hs8_2 : s8.regs rTwo = 2 := by simp [s8, RAMState.setReg, show rTwo ≠ rZ5 by decide, hs7_2]
      have hs8_z5 : s8.regs rZ5 = (-y).natAbs - x.natAbs := by simp [s8, RAMState.setReg]
      have hp9 : (RAMProg.mul rTwo rZ5 rZ6).ExecIn s8 s9 1 B M := by
        have h := execIn_mul (a := rTwo) (b := rZ5) (dst := rZ6) hbd8 (by rw [hs8_2, hs8_z5]; exact h2m_len)
        rwa [hs8_2, hs8_z5] at h
      have hbd9 : s9.Bounded B M := hbd8.setReg h2m_len
      have hs9_z6 : s9.regs rZ6 = 2 * ((-y).natAbs - x.natAbs) := by simp [s9, RAMState.setReg]
      have hs9_z3 : s9.regs rZ3 = if 0 ≤ -y then 0 else 1 := by
        simp [s9, s8, RAMState.setReg, show rZ3 ≠ rZ6 by decide, show rZ3 ≠ rZ5 by decide, hs7_z3]
      have hp10 : (RAMProg.add rZ6 rZ3 dst).ExecIn s9 s10 1 B M := by
        have h := execIn_add (a := rZ6) (b := rZ3) (dst := dst) hbd9 (by rw [hs9_z6, hs9_z3]; exact hres_len)
        rwa [hs9_z6, hs9_z3] at h
      have hif2 := execIn_ifNz_true (els := seqList [
        .sub rZ0 rZ2 rZ5,
        .ifNz rZ5 (seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst]) (.setConst dst 0)])
        hc7 (hp8.seq (hp9.seq hp10))
      have hif1 := execIn_ifNz_false (cond := rZ4) (thn := seqList [
        .add rZ0 rZ2 rZ5,
        .ifNz rZ5 (seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst]) (.setConst dst 0)])
        hc6 (hp7.seq hif2)
      refine ⟨s10, ?_, hbd9.setReg hres_len, by simp [s10, RAMState.setReg], ?_, hmemf, hinpf, houtf⟩
      · exact (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hpf.seq (hp6.seq hif1))))))).mono
          (by omega) le_rfl le_rfl
      · intro r hr hne
        have hnz4 : r ≠ rZ4 := fun h => by subst h; simp [rZ4] at hr
        have hnz5 : r ≠ rZ5 := fun h => by subst h; simp [rZ5] at hr
        have hnz6 : r ≠ rZ6 := fun h => by subst h; simp [rZ6] at hr
        simp [s10, s9, s8, s7, RAMState.setReg, hne, hnz6, hnz5, hnz4, hs6_low r hr]
    · simp only [hlt, ↓reduceIte]
      have hc7 : s7.regs rZ4 = 0 := by
        simp only [s7, RAMState.setReg, Function.update_self, hlt, ↓reduceIte]
      let s8 := s7.setReg rZ5 (x.natAbs - (-y).natAbs)
      have hp8 : (RAMProg.sub rZ0 rZ2 rZ5).ExecIn s7 s8 1 B M := by
        have h := execIn_sub (a := rZ0) (b := rZ2) (dst := rZ5) hbd7
        rwa [hs7_z0, hs7_z2] at h
      have hbd8 : s8.Bounded B M := (hp8.choose_spec.2.invariants).2.1
      by_cases hnz : x.natAbs - (-y).natAbs ≠ 0
      · rw [ite_eq_left_iff.mpr (fun h => (h hnz).elim)]
        let s9 := s8.setReg rZ6 (2 * (x.natAbs - (-y).natAbs))
        let s10 := s9.setReg dst (2 * (x.natAbs - (-y).natAbs) + (if 0 ≤ x then 0 else 1))
        have h2m_len : (bitsOfNat (2 * (x.natAbs - (-y).natAbs))).length ≤ B := bitsLen_of_lt (by omega)
        have hres_len : (bitsOfNat (2 * (x.natAbs - (-y).natAbs) + (if 0 ≤ x then 0 else 1))).length ≤ B :=
          bitsLen_of_lt (by split_ifs <;> omega)
        have hs8_2 : s8.regs rTwo = 2 := by simp [s8, RAMState.setReg, show rTwo ≠ rZ5 by decide, hs7_2]
        have hs8_z5 : s8.regs rZ5 = x.natAbs - (-y).natAbs := by simp [s8, RAMState.setReg]
        have hp9 : (RAMProg.mul rTwo rZ5 rZ6).ExecIn s8 s9 1 B M := by
          have h := execIn_mul (a := rTwo) (b := rZ5) (dst := rZ6) hbd8 (by rw [hs8_2, hs8_z5]; exact h2m_len)
          rwa [hs8_2, hs8_z5] at h
        have hbd9 : s9.Bounded B M := hbd8.setReg h2m_len
        have hs9_z6 : s9.regs rZ6 = 2 * (x.natAbs - (-y).natAbs) := by simp [s9, RAMState.setReg]
        have hs9_z1 : s9.regs rZ1 = if 0 ≤ x then 0 else 1 := by
          simp [s9, s8, RAMState.setReg, show rZ1 ≠ rZ6 by decide, show rZ1 ≠ rZ5 by decide, hs7_z1]
        have hp10 : (RAMProg.add rZ6 rZ1 dst).ExecIn s9 s10 1 B M := by
          have h := execIn_add (a := rZ6) (b := rZ1) (dst := dst) hbd9 (by rw [hs9_z6, hs9_z1]; exact hres_len)
          rwa [hs9_z6, hs9_z1] at h
        have hif3 := execIn_ifNz_true (els := .setConst dst 0) (by rw [hs8_z5]; exact hnz) (hp9.seq hp10)
        have hif2 := execIn_ifNz_false (thn := seqList [.sub rZ2 rZ0 rZ5, .mul rTwo rZ5 rZ6, .add rZ6 rZ3 dst])
          hc7 (hp8.seq hif3)
        have hif1 := execIn_ifNz_false (cond := rZ4) (thn := seqList [
          .add rZ0 rZ2 rZ5,
          .ifNz rZ5 (seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst]) (.setConst dst 0)])
          hc6 (hp7.seq hif2)
        refine ⟨s10, ?_, hbd9.setReg hres_len, by simp [s10, RAMState.setReg], ?_, hmemf, hinpf, houtf⟩
        · exact (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hpf.seq (hp6.seq hif1))))))).mono
            (by omega) le_rfl le_rfl
        · intro r hr hne
          have hnz4 : r ≠ rZ4 := fun h => by subst h; simp [rZ4] at hr
          have hnz5 : r ≠ rZ5 := fun h => by subst h; simp [rZ5] at hr
          have hnz6 : r ≠ rZ6 := fun h => by subst h; simp [rZ6] at hr
          simp [s10, s9, s8, s7, RAMState.setReg, hne, hnz6, hnz5, hnz4, hs6_low r hr]
      · simp only [hnz, ↓reduceIte]
        have hz : x.natAbs - (-y).natAbs = 0 := not_ne_iff.mp hnz
        let s9 := s8.setReg dst 0
        have hp9 : (RAMProg.setConst dst 0).ExecIn s8 s9 1 B M := execIn_setConst hbd8 h0_len
        have hs8_z5 : s8.regs rZ5 = 0 := by dsimp only [s8, RAMState.setReg]; rw [Function.update_self, hz]
        have hif3 := execIn_ifNz_false (thn := seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst]) hs8_z5 hp9
        have hif2 := execIn_ifNz_false (thn := seqList [.sub rZ2 rZ0 rZ5, .mul rTwo rZ5 rZ6, .add rZ6 rZ3 dst])
          hc7 (hp8.seq hif3)
        have hif1 := execIn_ifNz_false (cond := rZ4) (thn := seqList [
          .add rZ0 rZ2 rZ5,
          .ifNz rZ5 (seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst]) (.setConst dst 0)])
          hc6 (hp7.seq hif2)
        refine ⟨s9, ?_, hbd8.setReg h0_len, by simp [s9, RAMState.setReg], ?_, hmemf, hinpf, houtf⟩
        · exact (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hpf.seq (hp6.seq hif1))))))).mono
            (by omega) le_rfl le_rfl
        · intro r hr hne
          have hnz4 : r ≠ rZ4 := fun h => by subst h; simp [rZ4] at hr
          have hnz5 : r ≠ rZ5 := fun h => by subst h; simp [rZ5] at hr
          simp [s9, s8, s7, RAMState.setReg, hne, hnz5, hnz4, hs6_low r hr]

/-- Verified execution of `progZMul`: computes `dst := encInt (x * y)` in `≤ 12` steps. -/
theorem progZMul_execIn (a b dst : MatReg) (ha : a.val < 19) (hb : b.val < 19) (hdst : dst.val < 19)
    {s : RAMState 28} {x y : ℤ} {B M : ℕ}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B)
    (hax : s.regs a = encInt x) (hby : s.regs b = encInt y)
    (hresB : 2 * (x.natAbs * y.natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      (progZMul a b dst).ExecIn s s' 12 B M ∧
      s'.Bounded B M ∧
      s'.regs dst = encInt (x * y) ∧
      (∀ r : MatReg, r.val < 19 → r ≠ dst → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 4 ≤ 2 ^ B := by calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  have h0_len : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
  have ha_ne_z : ∀ z : MatReg, 19 ≤ z.val → a ≠ z := fun z hz h => by rw [h] at ha; omega
  have hb_ne_z : ∀ z : MatReg, 19 ≤ z.val → b ≠ z := fun z hz h => by rw [h] at hb; omega
  let s1 := s.setReg rTwo 2
  let s2 := s1.setReg rZ0 x.natAbs
  let s3 := s2.setReg rZ1 (if 0 ≤ x then 0 else 1)
  let s4 := s3.setReg rZ2 y.natAbs
  let s5 := s4.setReg rZ3 (if 0 ≤ y then 0 else 1)
  let s6 := s5.setReg rZ5 (x.natAbs * y.natAbs)
  have hp1 : (RAMProg.setConst rTwo 2).ExecIn s s1 1 B M := execIn_setConst hs_bd h2_len
  have hbd1 : s1.Bounded B M := hs_bd.setReg h2_len
  have hs1a : s1.regs a = encInt x := by simp [s1, RAMState.setReg, ha_ne_z rTwo (by decide), hax]
  have hs1_2 : s1.regs rTwo = 2 := by simp [s1, RAMState.setReg]
  have hp2 : (RAMProg.div a rTwo rZ0).ExecIn s1 s2 1 B M := by
    have h := execIn_div (a := a) (b := rTwo) (dst := rZ0) hbd1
    rwa [hs1a, hs1_2, encInt_div_two] at h
  have hbd2 : s2.Bounded B M := (hp2.choose_spec.2.invariants).2.1
  have hs2a : s2.regs a = encInt x := by simp [s2, RAMState.setReg, ha_ne_z rZ0 (by decide), hs1a]
  have hs2_2 : s2.regs rTwo = 2 := by simp [s2, RAMState.setReg, show rTwo ≠ rZ0 by decide, hs1_2]
  have hp3 : (RAMProg.mod a rTwo rZ1).ExecIn s2 s3 1 B M := by
    have h := execIn_mod (a := a) (b := rTwo) (dst := rZ1) hbd2
    rwa [hs2a, hs2_2, encInt_mod_two] at h
  have hbd3 : s3.Bounded B M := (hp3.choose_spec.2.invariants).2.1
  have hs3b : s3.regs b = encInt y := by
    simp [s3, s2, s1, RAMState.setReg, hb_ne_z rZ1 (by decide), hb_ne_z rZ0 (by decide),
      hb_ne_z rTwo (by decide), hby]
  have hs3_2 : s3.regs rTwo = 2 := by simp [s3, RAMState.setReg, show rTwo ≠ rZ1 by decide, hs2_2]
  have hp4 : (RAMProg.div b rTwo rZ2).ExecIn s3 s4 1 B M := by
    have h := execIn_div (a := b) (b := rTwo) (dst := rZ2) hbd3
    rwa [hs3b, hs3_2, encInt_div_two] at h
  have hbd4 : s4.Bounded B M := (hp4.choose_spec.2.invariants).2.1
  have hs4b : s4.regs b = encInt y := by simp [s4, RAMState.setReg, hb_ne_z rZ2 (by decide), hs3b]
  have hs4_2 : s4.regs rTwo = 2 := by simp [s4, RAMState.setReg, show rTwo ≠ rZ2 by decide, hs3_2]
  have hp5 : (RAMProg.mod b rTwo rZ3).ExecIn s4 s5 1 B M := by
    have h := execIn_mod (a := b) (b := rTwo) (dst := rZ3) hbd4
    rwa [hs4b, hs4_2, encInt_mod_two] at h
  have hbd5 : s5.Bounded B M := (hp5.choose_spec.2.invariants).2.1
  have hs5_z0 : s5.regs rZ0 = x.natAbs := by
    simp [s5, s4, s3, s2, RAMState.setReg, show rZ0 ≠ rZ3 by decide, show rZ0 ≠ rZ2 by decide,
      show rZ0 ≠ rZ1 by decide]
  have hs5_z2 : s5.regs rZ2 = y.natAbs := by simp [s5, s4, RAMState.setReg, show rZ2 ≠ rZ3 by decide]
  have hmul_len : (bitsOfNat (x.natAbs * y.natAbs)).length ≤ B := bitsLen_of_lt (by omega)
  have hp6 : (RAMProg.mul rZ0 rZ2 rZ5).ExecIn s5 s6 1 B M := by
    have h := execIn_mul (a := rZ0) (b := rZ2) (dst := rZ5) hbd5 (by rw [hs5_z0, hs5_z2]; exact hmul_len)
    rwa [hs5_z0, hs5_z2] at h
  have hbd6 : s6.Bounded B M := hbd5.setReg hmul_len
  have hs6_low : ∀ r : MatReg, r.val < 19 → s6.regs r = s.regs r := by
    intro r hr
    have hne : ∀ z : MatReg, 19 ≤ z.val → r ≠ z := fun z hz h => by rw [h] at hr; omega
    simp [s6, s5, s4, s3, s2, s1, RAMState.setReg, hne rZ5 (by decide), hne rZ3 (by decide),
      hne rZ2 (by decide), hne rZ1 (by decide), hne rZ0 (by decide), hne rTwo (by decide)]
  rw [encInt_mul_cases x y]
  by_cases hnz : x.natAbs * y.natAbs ≠ 0
  · rw [ite_eq_left_iff.mpr (fun h => (h hnz).elim)]
    have hc6 : s6.regs rZ5 ≠ 0 := by simp [s6, RAMState.setReg, hnz]
    let s7 := s6.setReg rZ4 ((if 0 ≤ x then 0 else 1) + (if 0 ≤ y then 0 else 1))
    let s8 := s7.setReg rZ4 (((if 0 ≤ x then 0 else 1) + (if 0 ≤ y then 0 else 1)) % 2)
    let s9 := s8.setReg rZ6 (2 * (x.natAbs * y.natAbs))
    let s10 := s9.setReg dst (2 * (x.natAbs * y.natAbs) + ((if 0 ≤ x then 0 else 1) + (if 0 ≤ y then 0 else 1)) % 2)
    have hs6_z1 : s6.regs rZ1 = if 0 ≤ x then 0 else 1 := by
      simp [s6, s5, s4, s3, RAMState.setReg, show rZ1 ≠ rZ5 by decide, show rZ1 ≠ rZ3 by decide,
        show rZ1 ≠ rZ2 by decide]
    have hs6_z3 : s6.regs rZ3 = if 0 ≤ y then 0 else 1 := by
      simp [s6, s5, RAMState.setReg, show rZ3 ≠ rZ5 by decide]
    have hs6_2 : s6.regs rTwo = 2 := by
      simp [s6, s5, RAMState.setReg, show rTwo ≠ rZ5 by decide, show rTwo ≠ rZ3 by decide, hs4_2]
    have hsign_len : (bitsOfNat ((if 0 ≤ x then 0 else 1) + (if 0 ≤ y then 0 else 1))).length ≤ B :=
      bitsLen_of_lt (by
        have : 4 ≤ 2 ^ B := by calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
        split_ifs <;> omega)
    have hp7 : (RAMProg.add rZ1 rZ3 rZ4).ExecIn s6 s7 1 B M := by
      have h := execIn_add (a := rZ1) (b := rZ3) (dst := rZ4) hbd6 (by rw [hs6_z1, hs6_z3]; exact hsign_len)
      rwa [hs6_z1, hs6_z3] at h
    have hbd7 : s7.Bounded B M := hbd6.setReg hsign_len
    have hs7_z4 : s7.regs rZ4 = (if 0 ≤ x then 0 else 1) + (if 0 ≤ y then 0 else 1) := by
      simp [s7, RAMState.setReg]
    have hs7_2 : s7.regs rTwo = 2 := by simp [s7, RAMState.setReg, show rTwo ≠ rZ4 by decide, hs6_2]
    have hp8 : (RAMProg.mod rZ4 rTwo rZ4).ExecIn s7 s8 1 B M := by
      have h := execIn_mod (a := rZ4) (b := rTwo) (dst := rZ4) hbd7
      rwa [hs7_z4, hs7_2] at h
    have hbd8 : s8.Bounded B M := (hp8.choose_spec.2.invariants).2.1
    have h2m_len : (bitsOfNat (2 * (x.natAbs * y.natAbs))).length ≤ B := bitsLen_of_lt (by omega)
    have hs8_2 : s8.regs rTwo = 2 := by simp [s8, RAMState.setReg, show rTwo ≠ rZ4 by decide, hs7_2]
    have hs8_z5 : s8.regs rZ5 = x.natAbs * y.natAbs := by
      simp [s8, s7, s6, RAMState.setReg, show rZ5 ≠ rZ4 by decide]
    have hp9 : (RAMProg.mul rTwo rZ5 rZ6).ExecIn s8 s9 1 B M := by
      have h := execIn_mul (a := rTwo) (b := rZ5) (dst := rZ6) hbd8 (by rw [hs8_2, hs8_z5]; exact h2m_len)
      rwa [hs8_2, hs8_z5] at h
    have hbd9 : s9.Bounded B M := hbd8.setReg h2m_len
    have hres_len : (bitsOfNat (2 * (x.natAbs * y.natAbs) +
        ((if 0 ≤ x then 0 else 1) + (if 0 ≤ y then 0 else 1)) % 2)).length ≤ B :=
      bitsLen_of_lt (by have := Nat.mod_lt ((if 0 ≤ x then 0 else 1) + (if 0 ≤ y then 0 else 1)) (by omega : 0 < 2); omega)
    have hs9_z6 : s9.regs rZ6 = 2 * (x.natAbs * y.natAbs) := by simp [s9, RAMState.setReg]
    have hs9_z4 : s9.regs rZ4 = ((if 0 ≤ x then 0 else 1) + (if 0 ≤ y then 0 else 1)) % 2 := by
      simp [s9, s8, RAMState.setReg, show rZ4 ≠ rZ6 by decide]
    have hp10 : (RAMProg.add rZ6 rZ4 dst).ExecIn s9 s10 1 B M := by
      have h := execIn_add (a := rZ6) (b := rZ4) (dst := dst) hbd9 (by rw [hs9_z6, hs9_z4]; exact hres_len)
      rwa [hs9_z6, hs9_z4] at h
    have hif := execIn_ifNz_true (els := .setConst dst 0) hc6 (hp7.seq (hp8.seq (hp9.seq hp10)))
    refine ⟨s10, ?_, hbd9.setReg hres_len, by simp [s10, RAMState.setReg], ?_, rfl, rfl, rfl⟩
    · exact (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq hif)))))).mono (by omega) le_rfl le_rfl
    · intro r hr hne
      have hnz4 : r ≠ rZ4 := fun h => by subst h; simp at hr
      have hnz6 : r ≠ rZ6 := fun h => by subst h; simp at hr
      simp [s10, s9, s8, s7, RAMState.setReg, hne, hnz6, hnz4, hs6_low r hr]
  · simp only [hnz, ↓reduceIte]
    have hz : x.natAbs * y.natAbs = 0 := not_ne_iff.mp hnz
    let s7 := s6.setReg dst 0
    have hp7 : (RAMProg.setConst dst 0).ExecIn s6 s7 1 B M := execIn_setConst hbd6 h0_len
    have hif := execIn_ifNz_false (cond := rZ5)
      (thn := seqList [.add rZ1 rZ3 rZ4, .mod rZ4 rTwo rZ4, .mul rTwo rZ5 rZ6, .add rZ6 rZ4 dst])
      (by dsimp only [s6, RAMState.setReg]; rw [Function.update_self, hz]) hp7
    refine ⟨s7, ?_, hbd6.setReg h0_len, by simp [s7, RAMState.setReg], ?_, rfl, rfl, rfl⟩
    · exact (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq hif)))))).mono (by omega) le_rfl le_rfl
    · intro r hr hne
      simp [s7, RAMState.setReg, hne, hs6_low r hr]

/-- Verified execution of `progZDiv2Pow`: computes `dst := encInt (div2Pow x L)` in `≤ 8` steps. -/
theorem progZDiv2Pow_execIn (a powReg dst : MatReg)
    (ha : a.val < 19) (hpow : powReg.val < 19) (hdst : dst.val < 19)
    {s : RAMState 28} {x : ℤ} {L B M : ℕ}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B)
    (hax : s.regs a = encInt x) (hp : s.regs powReg = 2 ^ L)
    (hresB : 2 * x.natAbs + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      (progZDiv2Pow a powReg dst).ExecIn s s' 8 B M ∧
      s'.Bounded B M ∧
      s'.regs dst = encInt (div2Pow x L) ∧
      (∀ r : MatReg, r.val < 19 → r ≠ dst → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 4 ≤ 2 ^ B := by calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  have h0_len : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
  have ha_ne_z : ∀ z : MatReg, 19 ≤ z.val → a ≠ z := fun z hz h => by rw [h] at ha; omega
  have hp_ne_z : ∀ z : MatReg, 19 ≤ z.val → powReg ≠ z := fun z hz h => by rw [h] at hpow; omega
  let s1 := s.setReg rTwo 2
  let s2 := s1.setReg rZ0 x.natAbs
  let s3 := s2.setReg rZ1 (if 0 ≤ x then 0 else 1)
  let s4 := s3.setReg rZ5 (x.natAbs / 2 ^ L)
  have hp1 : (RAMProg.setConst rTwo 2).ExecIn s s1 1 B M := execIn_setConst hs_bd h2_len
  have hbd1 : s1.Bounded B M := hs_bd.setReg h2_len
  have hs1a : s1.regs a = encInt x := by simp [s1, RAMState.setReg, ha_ne_z rTwo (by decide), hax]
  have hs1_2 : s1.regs rTwo = 2 := by simp [s1, RAMState.setReg]
  have hp2 : (RAMProg.div a rTwo rZ0).ExecIn s1 s2 1 B M := by
    have h := execIn_div (a := a) (b := rTwo) (dst := rZ0) hbd1
    rwa [hs1a, hs1_2, encInt_div_two] at h
  have hbd2 : s2.Bounded B M := (hp2.choose_spec.2.invariants).2.1
  have hs2a : s2.regs a = encInt x := by simp [s2, RAMState.setReg, ha_ne_z rZ0 (by decide), hs1a]
  have hs2_2 : s2.regs rTwo = 2 := by simp [s2, RAMState.setReg, show rTwo ≠ rZ0 by decide, hs1_2]
  have hp3 : (RAMProg.mod a rTwo rZ1).ExecIn s2 s3 1 B M := by
    have h := execIn_mod (a := a) (b := rTwo) (dst := rZ1) hbd2
    rwa [hs2a, hs2_2, encInt_mod_two] at h
  have hbd3 : s3.Bounded B M := (hp3.choose_spec.2.invariants).2.1
  have hs3_z0 : s3.regs rZ0 = x.natAbs := by simp [s3, s2, RAMState.setReg, show rZ0 ≠ rZ1 by decide]
  have hs3_p : s3.regs powReg = 2 ^ L := by
    simp [s3, s2, s1, RAMState.setReg, hp_ne_z rZ1 (by decide), hp_ne_z rZ0 (by decide),
      hp_ne_z rTwo (by decide), hp]
  have hp4 : (RAMProg.div rZ0 powReg rZ5).ExecIn s3 s4 1 B M := by
    have h := execIn_div (a := rZ0) (b := powReg) (dst := rZ5) hbd3
    rwa [hs3_z0, hs3_p] at h
  have hbd4 : s4.Bounded B M := (hp4.choose_spec.2.invariants).2.1
  have hs4_low : ∀ r : MatReg, r.val < 19 → s4.regs r = s.regs r := by
    intro r hr
    have hne : ∀ z : MatReg, 19 ≤ z.val → r ≠ z := fun z hz h => by rw [h] at hr; omega
    simp [s4, s3, s2, s1, RAMState.setReg, hne rZ5 (by decide), hne rZ1 (by decide),
      hne rZ0 (by decide), hne rTwo (by decide)]
  rw [encInt_div2Pow_cases x L]
  by_cases hnz : x.natAbs / 2 ^ L ≠ 0
  · rw [ite_eq_left_iff.mpr (fun h => (h hnz).elim)]
    have hc4 : s4.regs rZ5 ≠ 0 := by simp [s4, RAMState.setReg, hnz]
    let s5 := s4.setReg rZ6 (2 * (x.natAbs / 2 ^ L))
    let s6 := s5.setReg dst (2 * (x.natAbs / 2 ^ L) + (if 0 ≤ x then 0 else 1))
    have hdiv_le : x.natAbs / 2 ^ L ≤ x.natAbs := Nat.div_le_self _ _
    have h2m_len : (bitsOfNat (2 * (x.natAbs / 2 ^ L))).length ≤ B := bitsLen_of_lt (by omega)
    have hres_len : (bitsOfNat (2 * (x.natAbs / 2 ^ L) + (if 0 ≤ x then 0 else 1))).length ≤ B :=
      bitsLen_of_lt (by split_ifs <;> omega)
    have hs4_2 : s4.regs rTwo = 2 := by
      simp [s4, s3, RAMState.setReg, show rTwo ≠ rZ5 by decide, show rTwo ≠ rZ1 by decide, hs2_2]
    have hs4_z5 : s4.regs rZ5 = x.natAbs / 2 ^ L := by simp [s4, RAMState.setReg]
    have hp5 : (RAMProg.mul rTwo rZ5 rZ6).ExecIn s4 s5 1 B M := by
      have h := execIn_mul (a := rTwo) (b := rZ5) (dst := rZ6) hbd4 (by rw [hs4_2, hs4_z5]; exact h2m_len)
      rwa [hs4_2, hs4_z5] at h
    have hbd5 : s5.Bounded B M := hbd4.setReg h2m_len
    have hs5_z6 : s5.regs rZ6 = 2 * (x.natAbs / 2 ^ L) := by simp [s5, RAMState.setReg]
    have hs5_z1 : s5.regs rZ1 = if 0 ≤ x then 0 else 1 := by
      simp [s5, s4, s3, RAMState.setReg, show rZ1 ≠ rZ6 by decide, show rZ1 ≠ rZ5 by decide]
    have hp6 : (RAMProg.add rZ6 rZ1 dst).ExecIn s5 s6 1 B M := by
      have h := execIn_add (a := rZ6) (b := rZ1) (dst := dst) hbd5 (by rw [hs5_z6, hs5_z1]; exact hres_len)
      rwa [hs5_z6, hs5_z1] at h
    have hif := execIn_ifNz_true (els := .setConst dst 0) hc4 (hp5.seq hp6)
    refine ⟨s6, ?_, hbd5.setReg hres_len, by simp [s6, RAMState.setReg], ?_, rfl, rfl, rfl⟩
    · exact (hp1.seq (hp2.seq (hp3.seq (hp4.seq hif)))).mono (by omega) le_rfl le_rfl
    · intro r hr hne
      have hnz6 : r ≠ rZ6 := fun h => by subst h; simp at hr
      simp [s6, s5, RAMState.setReg, hne, hnz6, hs4_low r hr]
  · simp only [hnz, ↓reduceIte]
    have hz : x.natAbs / 2 ^ L = 0 := not_ne_iff.mp hnz
    let s5 := s4.setReg dst 0
    have hp5 : (RAMProg.setConst dst 0).ExecIn s4 s5 1 B M := execIn_setConst hbd4 h0_len
    have hif := execIn_ifNz_false (cond := rZ5)
      (thn := seqList [.mul rTwo rZ5 rZ6, .add rZ6 rZ1 dst])
      (by dsimp only [s4, RAMState.setReg]; rw [Function.update_self, hz]) hp5
    refine ⟨s5, ?_, hbd4.setReg h0_len, by simp [s5, RAMState.setReg], ?_, rfl, rfl, rfl⟩
    · exact (hp1.seq (hp2.seq (hp3.seq (hp4.seq hif)))).mono (by omega) le_rfl le_rfl
    · intro r hr hne
      simp [s5, RAMState.setReg, hne, hs4_low r hr]

/-! ### 6.4. In-Memory `d × d` Matrix Storage, Double-Loop Combinator & Matrix Operations -/

/-- Row-major fixed-point integer matrix stored at memory addresses `[base, base + d * d)`. -/
def MatAt (mem : List ℕ) (base d : ℕ) (M : IntMat d) : Prop :=
  ∀ i j : Fin d, memRead mem (base + i.val * d + j.val) = encInt (M i j)

/-- Memory agreement outside the half-open address range `[lo, hi)`. -/
def MemAgreeOutside (mem₁ mem₂ : List ℕ) (lo hi : ℕ) : Prop :=
  ∀ addr : ℕ, (addr < lo ∨ hi ≤ addr) → memRead mem₂ addr = memRead mem₁ addr

lemma memAgreeOutside_refl (mem : List ℕ) (lo hi : ℕ) : MemAgreeOutside mem mem lo hi :=
  fun _ _ => rfl

lemma memAgreeOutside_trans {m1 m2 m3 : List ℕ} {lo hi : ℕ}
    (h12 : MemAgreeOutside m1 m2 lo hi) (h23 : MemAgreeOutside m2 m3 lo hi) :
    MemAgreeOutside m1 m3 lo hi :=
  fun a ha => (h23 a ha).trans (h12 a ha)

lemma memAgreeOutside_mono {m1 m2 : List ℕ} {lo hi lo' hi' : ℕ}
    (h : MemAgreeOutside m1 m2 lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    MemAgreeOutside m1 m2 lo' hi' :=
  fun a ha => h a (by omega)

lemma memAgreeOutside_write (mem : List ℕ) {addr v lo hi : ℕ}
    (hlo : lo ≤ addr) (hhi : addr < hi) :
    MemAgreeOutside mem (memWrite mem addr v) lo hi := by
  intro a ha
  rw [memRead_memWrite]
  have hne : a ≠ addr := by omega
  simp [hne]

lemma matAt_of_agreeOutside {m1 m2 : List ℕ} {base d lo hi : ℕ} {M : IntMat d}
    (hdisj : base + d * d ≤ lo ∨ hi ≤ base)
    (hagree : MemAgreeOutside m1 m2 lo hi)
    (hM : MatAt m1 base d M) : MatAt m2 base d M := by
  intro i j
  have hlt : i.val * d + j.val < d * d := by
    have h1 : i.val + 1 ≤ d := i.isLt
    have h2 : (i.val + 1) * d ≤ d * d := Nat.mul_le_mul_right d h1
    have h3 : i.val * d + d ≤ d * d := by simpa [Nat.add_mul, one_mul] using h2
    omega
  rw [hagree (base + i.val * d + j.val) (by omega)]
  exact hM i j

lemma cell_addr_lt {base d i j : ℕ} (hi : i < d) (hj : j < d) :
    base + i * d + j < base + d * d := by
  have h1 : (i + 1) * d ≤ d * d := Nat.mul_le_mul_right d hi
  have h2 : i * d + d ≤ d * d := by simpa [Nat.add_mul, one_mul] using h1
  omega

/-- Compute flat cell address `rAddr := baseReg + rowReg * rD + colReg` (3 steps). -/
def progCellAddr (baseReg rowReg colReg : MatReg) : RAMProg 28 :=
  seqList [.mul rowReg rD rAddr, .add baseReg rAddr rAddr, .add rAddr colReg rAddr]

theorem progCellAddr_execIn (baseReg rowReg colReg : MatReg)
    (hbase_ne : baseReg ≠ rAddr) (hrow_ne : rowReg ≠ rAddr) (hcol_ne : colReg ≠ rAddr)
    {s : RAMState 28} {base d i j B M : ℕ}
    (hs_bd : s.Bounded B M)
    (hD : s.regs rD = d) (hBase : s.regs baseReg = base)
    (hRow : s.regs rowReg = i) (hCol : s.regs colReg = j)
    (hi : i < d) (hj : j < d) (haddrB : base + d * d < 2 ^ B) :
    ∃ s' : RAMState 28,
      (progCellAddr baseReg rowReg colReg).ExecIn s s' 3 B M ∧
      s'.Bounded B M ∧
      s'.regs rAddr = base + i * d + j ∧
      (∀ r : MatReg, r ≠ rAddr → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  have hlt := cell_addr_lt (base := base) hi hj
  have hlen1 : (bitsOfNat (i * d)).length ≤ B := bitsLen_of_lt (by omega)
  have hlen2 : (bitsOfNat (base + i * d)).length ≤ B := bitsLen_of_lt (by omega)
  have hlen3 : (bitsOfNat (base + i * d + j)).length ≤ B := bitsLen_of_lt (by omega)
  let s1 := s.setReg rAddr (i * d)
  let s2 := s1.setReg rAddr (base + i * d)
  let s3 := s2.setReg rAddr (base + i * d + j)
  have hp1 : (RAMProg.mul rowReg rD rAddr).ExecIn s s1 1 B M := by
    have h := execIn_mul (a := rowReg) (b := rD) (dst := rAddr) hs_bd (by rw [hRow, hD]; exact hlen1)
    rwa [hRow, hD] at h
  have hbd1 : s1.Bounded B M := hs_bd.setReg hlen1
  have hs1_base : s1.regs baseReg = base := by simp [s1, RAMState.setReg, hbase_ne, hBase]
  have hs1_addr : s1.regs rAddr = i * d := by simp [s1, RAMState.setReg]
  have hp2 : (RAMProg.add baseReg rAddr rAddr).ExecIn s1 s2 1 B M := by
    have h := execIn_add (a := baseReg) (b := rAddr) (dst := rAddr) hbd1 (by rw [hs1_base, hs1_addr]; exact hlen2)
    rwa [hs1_base, hs1_addr] at h
  have hbd2 : s2.Bounded B M := hbd1.setReg hlen2
  have hs2_addr : s2.regs rAddr = base + i * d := by simp [s2, RAMState.setReg]
  have hs2_col : s2.regs colReg = j := by simp [s2, s1, RAMState.setReg, hcol_ne, hCol]
  have hp3 : (RAMProg.add rAddr colReg rAddr).ExecIn s2 s3 1 B M := by
    have h := execIn_add (a := rAddr) (b := colReg) (dst := rAddr) hbd2 (by rw [hs2_addr, hs2_col]; exact hlen3)
    rwa [hs2_addr, hs2_col] at h
  refine ⟨s3, (hp1.seq (hp2.seq hp3)).mono (by omega) le_rfl le_rfl, hbd2.setReg hlen3,
    by simp [s3, RAMState.setReg], ?_, rfl, rfl, rfl⟩
  intro r hr
  simp [s3, s2, s1, RAMState.setReg, hr]

/-- Generic double `for (i = 0; i < d; i++) for (j = 0; j < d; j++) cellProg` matrix writer. -/
def matEntryLoop (cellProg : RAMProg 28) : RAMProg 28 :=
  forLoop rI rD rCondI (forLoop rJ rD rCondJ cellProg)

/-- **Master Double-Loop Matrix Execution Theorem (`matEntryLoop_execIn`)**:
    Any `cellProg` that computes `Out i j` and writes it at `baseOut + i * d + j` (leaving all
    other memory cells and parameter registers `< 8` plus `rI, rJ, rCondI` intact) lifts via
    `matEntryLoop` into a verified `O(d² * cellSteps)` matrix writer! -/
theorem matEntryLoop_execIn (cellProg : RAMProg 28) (d baseOut cellSteps B M : ℕ)
    (Out : IntMat d) (hB : 1 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    {s₀_mem : List ℕ} {s₀_regs : Fin 28 → ℕ}
    (hcell : ∀ (i j : Fin d) (s : RAMState 28),
      s.Bounded B M →
      s.regs rD = d → s.regs rBaseOut = baseOut →
      s.regs rI = i.val → s.regs rJ = j.val →
      (∀ i' j' : Fin d, (i'.val < i.val ∨ (i'.val = i.val ∧ j'.val < j.val)) →
        memRead s.mem (baseOut + i'.val * d + j'.val) = encInt (Out i' j')) →
      MemAgreeOutside s₀_mem s.mem baseOut (baseOut + d * d) →
      (∀ r : MatReg, r.val < 8 → s.regs r = s₀_regs r) →
      ∃ s' : RAMState 28,
        cellProg.ExecIn s s' cellSteps B M ∧
        s'.Bounded B M ∧
        memRead s'.mem (baseOut + i.val * d + j.val) = encInt (Out i j) ∧
        (∀ addr : ℕ, addr ≠ baseOut + i.val * d + j.val → memRead s'.mem addr = memRead s.mem addr) ∧
        (∀ r : MatReg, r.val < 8 → s'.regs r = s.regs r) ∧
        s'.regs rI = i.val ∧ s'.regs rJ = j.val ∧ s'.regs rCondI = s.regs rCondI ∧
        s'.inp = s.inp ∧ s'.out = s.out)
    {s₀ : RAMState 28} (hmem0 : s₀.mem = s₀_mem) (hregs0 : s₀.regs = s₀_regs)
    (hs₀_bd : s₀.Bounded B M) (hs₀_d : s₀.regs rD = d) (hs₀_out : s₀.regs rBaseOut = baseOut) :
    ∃ s' : RAMState 28,
      (matEntryLoop cellProg).ExecIn s₀ s' (d * (d * (cellSteps + 4) + 7) + 3) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut d Out ∧
      MemAgreeOutside s₀.mem s'.mem baseOut (baseOut + d * d) ∧
      (∀ r : MatReg, r.val < 8 → s'.regs r = s₀.regs r) ∧
      s'.inp = s₀.inp ∧ s'.out = s₀.out := by
  subst hmem0; subst hregs0
  let InvI : ℕ → RAMState 28 → Prop := fun i s =>
    s.Bounded B M ∧ s.regs rI = i ∧ s.regs rD = d ∧
    s.regs rCondI = (if i < d then 1 else 0) ∧
    (∀ r : MatReg, r.val < 8 → s.regs r = s₀.regs r) ∧
    MemAgreeOutside s₀.mem s.mem baseOut (baseOut + d * d) ∧
    (∀ i' j' : Fin d, i'.val < i →
      memRead s.mem (baseOut + i'.val * d + j'.val) = encInt (Out i' j')) ∧
    s.inp = s₀.inp ∧ s.out = s₀.out
  have houter := forLoop_execIn rI rD rCondI (by decide) (by decide) (by decide)
    (forLoop rJ rD rCondJ cellProg) d (d * (cellSteps + 4) + 3) B M hB hdB InvI
    (by
      intro i hi s hI
      obtain ⟨hbd, hrI, hrD, hrCI, hlow, hagree, hdone, hinp, hout⟩ := hI
      have hrCI1 : s.regs rCondI = 1 := by simp [hrCI, hi]
      refine ⟨hbd, hrI, hrD, hrCI1, ?_⟩
      -- Inner loop over `j = 0 .. d`
      let InvJ : ℕ → RAMState 28 → Prop := fun j t =>
        t.Bounded B M ∧ t.regs rJ = j ∧ t.regs rD = d ∧ t.regs rI = i ∧
        t.regs rCondI = 1 ∧ t.regs rCondJ = (if j < d then 1 else 0) ∧
        (∀ r : MatReg, r.val < 8 → t.regs r = s₀.regs r) ∧
        MemAgreeOutside s₀.mem t.mem baseOut (baseOut + d * d) ∧
        (∀ i' j' : Fin d, (i'.val < i ∨ (i'.val = i ∧ j'.val < j)) →
          memRead t.mem (baseOut + i'.val * d + j'.val) = encInt (Out i' j')) ∧
        t.inp = s₀.inp ∧ t.out = s₀.out
      have hinner := forLoop_execIn rJ rD rCondJ (by decide) (by decide) (by decide)
        cellProg d cellSteps B M hB hdB InvJ
        (by
          intro j hj t hJ
          obtain ⟨tbd, trJ, trD, trI, trCI, trCJ, tlow, tagree, tdone, tinp, tout⟩ := hJ
          have trCJ1 : t.regs rCondJ = 1 := by simp [trCJ, hj]
          have trOut : t.regs rBaseOut = baseOut := by rw [tlow rBaseOut (by decide)]; exact hs₀_out
          refine ⟨tbd, trJ, trD, trCJ1, ?_⟩
          obtain ⟨t', hcex, t'bd, hwr, hother, t'low, t'I, t'J, t'CI, t'inp, t'out⟩ :=
            hcell ⟨i, hi⟩ ⟨j, hj⟩ t tbd trD trOut trI trJ tdone tagree tlow
          refine ⟨t', hcex, t'bd, t'J, by rw [t'low rD (by decide)]; exact trD, ?_⟩
          -- Prove `InvJ (j + 1)` on the post-increment state
          have hj1_len : (bitsOfNat (j + 1)).length ≤ B :=
            (bitsOfNat_length_mono (by omega : j + 1 ≤ d)).trans hdB
          have h1_len : (bitsOfNat 1).length ≤ B := by simp [bitsOfNat, hB]
          have hcj_len : (bitsOfNat (if j + 1 < d then 1 else 0)).length ≤ B := by
            split_ifs <;> simp [bitsOfNat, hB]
          have hbd_next : (((t'.setReg rCondJ 1).setReg rJ (j + 1)).setReg rCondJ
              (if j + 1 < d then 1 else 0)).Bounded B M :=
            ((t'bd.setReg h1_len).setReg hj1_len).setReg hcj_len
          refine ⟨hbd_next,
            by simp [RAMState.setReg, show rJ ≠ rCondJ by decide],
            by simp [RAMState.setReg, show rD ≠ rCondJ by decide, show rD ≠ rJ by decide, t'low rD (by decide), trD],
            by simp [RAMState.setReg, show rI ≠ rCondJ by decide, show rI ≠ rJ by decide, t'I],
            by simp [RAMState.setReg, show rCondI ≠ rCondJ by decide, show rCondI ≠ rJ by decide, t'CI, trCI],
            by simp [RAMState.setReg],
            fun r hr => by
              have h1 : r ≠ rCondJ := fun h => by subst h; simp [rCondJ] at hr
              have h2 : r ≠ rJ := fun h => by subst h; simp [rJ] at hr
              simp [RAMState.setReg, h1, h2, t'low r hr, tlow r hr],
            ?_, ?_, by simp [RAMState.setReg, t'inp, tinp], by simp [RAMState.setReg, t'out, tout]⟩
          · intro addr ha
            have hlt := cell_addr_lt (base := baseOut) hi hj
            have hne : addr ≠ baseOut + i * d + j := by omega
            simp only [RAMState.setReg]
            rw [hother addr hne, tagree addr ha]
          · intro i' j' hord
            simp only [RAMState.setReg]
            by_cases heq : i'.val = i ∧ j'.val = j
            · have hi' : i' = ⟨i, hi⟩ := Fin.ext heq.1
              have hj' : j' = ⟨j, hj⟩ := Fin.ext heq.2
              subst hi'; subst hj'; exact hwr
            · have hne : baseOut + i'.val * d + j'.val ≠ baseOut + i * d + j := by
                intro haddr
                have hmul : i'.val * d + j'.val = i * d + j := by omega
                by_cases hii : i'.val = i
                · exact heq ⟨hii, by rw [hii] at hmul; omega⟩
                · rcases Nat.lt_or_gt_of_ne hii with hlt1 | hlt2
                  · have : (i'.val + 1) * d ≤ i * d := Nat.mul_le_mul_right d hlt1
                    have : i'.val * d + d ≤ i * d := by simpa [Nat.add_mul, one_mul] using this
                    omega
                  · have : (i + 1) * d ≤ i'.val * d := Nat.mul_le_mul_right d hlt2
                    have : i * d + d ≤ i'.val * d := by simpa [Nat.add_mul, one_mul] using this
                    omega
              rw [hother _ hne]
              refine tdone i' j' ?_
              rcases hord with h1 | ⟨h1, h2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨h1, by omega⟩)
        (fun t hJ => ⟨hJ.1, by simp [hJ.2.2.2.2.2.1]⟩)
        hbd hrD
        ⟨(hbd.setReg (by simp [bitsOfNat])).setReg (by split_ifs <;> simp [bitsOfNat, hB]),
          by simp [RAMState.setReg, show rJ ≠ rCondJ by decide],
          by simp [RAMState.setReg, show rD ≠ rCondJ by decide, show rD ≠ rJ by decide, hrD],
          by simp [RAMState.setReg, show rI ≠ rCondJ by decide, show rI ≠ rJ by decide, hrI],
          by simp [RAMState.setReg, show rCondI ≠ rCondJ by decide, show rCondI ≠ rJ by decide, hrCI1],
          by simp [RAMState.setReg],
          fun r hr => by
            have h1 : r ≠ rCondJ := fun h => by subst h; simp [rCondJ] at hr
            have h2 : r ≠ rJ := fun h => by subst h; simp [rJ] at hr
            simp [RAMState.setReg, h1, h2, hlow r hr],
          hagree,
          fun i' j' hord => by
            simp only [RAMState.setReg]
            rcases hord with h1 | ⟨_, h2⟩
            · exact hdone i' j' h1
            · omega,
          hinp, hout⟩
      obtain ⟨sMid, hMidJ, hMid_exec⟩ := hinner
      obtain ⟨mbd, _, mrD, mrI, _, _, mlow, magree, mdone, minp, mout⟩ := hMidJ
      refine ⟨sMid, hMid_exec, mbd, mrI, mrD, ?_⟩
      have hi1_len : (bitsOfNat (i + 1)).length ≤ B :=
        (bitsOfNat_length_mono (by omega : i + 1 ≤ d)).trans hdB
      have h1_len : (bitsOfNat 1).length ≤ B := by simp [bitsOfNat, hB]
      have hci_len : (bitsOfNat (if i + 1 < d then 1 else 0)).length ≤ B := by
        split_ifs <;> simp [bitsOfNat, hB]
      refine ⟨((mbd.setReg h1_len).setReg hi1_len).setReg hci_len,
        by simp [RAMState.setReg, show rI ≠ rCondI by decide],
        by simp [RAMState.setReg, show rD ≠ rCondI by decide, show rD ≠ rI by decide, mrD],
        by simp [RAMState.setReg],
        fun r hr => by
          have h1 : r ≠ rCondI := fun h => by subst h; simp [rCondI] at hr
          have h2 : r ≠ rI := fun h => by subst h; simp [rI] at hr
          simp [RAMState.setReg, h1, h2, mlow r hr],
        magree,
        fun i' j' hi' => by
          simp only [RAMState.setReg]
          by_cases heq : i'.val = i
          · exact mdone i' j' (Or.inr ⟨heq, j'.isLt⟩)
          · exact mdone i' j' (Or.inl (by omega)),
        minp, mout⟩)
    (fun s hI => ⟨hI.1, by simp [hI.2.2.2.1]⟩)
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
      fun _ _ h => by omega,
      rfl, rfl⟩
  obtain ⟨s', hI', hex⟩ := houter
  refine ⟨s', hex, hI'.1, fun i j => hI'.2.2.2.2.2.2.1 i j i.isLt,
    hI'.2.2.2.2.2.1, hI'.2.2.2.2.1, hI'.2.2.2.2.2.2.2.1, hI'.2.2.2.2.2.2.2.2⟩

/-! ### 6.5. Concrete Verified Matrix `RAMProg 28` Subroutines -/

/-- Copy `d × d` matrix from `rBaseA` to `rBaseOut` (`O(d²)` steps). -/
def progMatCopy : RAMProg 28 :=
  matEntryLoop (seqList [
    progCellAddr rBaseA rI rJ,
    .loadArr rAddr rValA,
    progCellAddr rBaseOut rI rJ,
    .storeArr rAddr rValA
  ])

/-- Write diagonal scalar matrix `intMatScalar d c` (with `rScale = encInt c`) to `rBaseOut` (`O(d²)` steps). -/
def progMatScalar : RAMProg 28 :=
  matEntryLoop (seqList [
    .eq rI rJ rValA,
    .ifNz rValA (.copy rScale rValA) (.setConst rValA 0),
    progCellAddr rBaseOut rI rJ,
    .storeArr rAddr rValA
  ])

/-- Matrix addition `Out := intMatAdd A B` (`O(d²)` steps). -/
def progMatAdd : RAMProg 28 :=
  matEntryLoop (seqList [
    progCellAddr rBaseA rI rJ, .loadArr rAddr rValA,
    progCellAddr rBaseB rI rJ, .loadArr rAddr rValB,
    progZAdd rValA rValB rAcc,
    progCellAddr rBaseOut rI rJ, .storeArr rAddr rAcc
  ])

/-- Matrix subtraction `Out := intMatSub A B` (`O(d²)` steps). -/
def progMatSub : RAMProg 28 :=
  matEntryLoop (seqList [
    progCellAddr rBaseA rI rJ, .loadArr rAddr rValA,
    progCellAddr rBaseB rI rJ, .loadArr rAddr rValB,
    progZSub rValA rValB rAcc,
    progCellAddr rBaseOut rI rJ, .storeArr rAddr rAcc
  ])

/-- Entrywise right-shift `Out := intMatShift p A` (with `rPow = 2^p`, `O(d²)` steps). -/
def progMatShift : RAMProg 28 :=
  matEntryLoop (seqList [
    progCellAddr rBaseA rI rJ, .loadArr rAddr rValA,
    progZDiv2Pow rValA rPow rAcc,
    progCellAddr rBaseOut rI rJ, .storeArr rAddr rAcc
  ])

/-- Symmetrize and divide by 4: `Out := intMatSymDiv4 A` (`O(d²)` steps). -/
def progMatSymDiv4 : RAMProg 28 :=
  matEntryLoop (seqList [
    progCellAddr rBaseA rI rJ, .loadArr rAddr rValA,
    progCellAddr rBaseA rJ rI, .loadArr rAddr rValB,
    progZAdd rValA rValB rAcc,
    .setConst rValB 4,
    progZDiv2Pow rAcc rValB rAcc,
    progCellAddr rBaseOut rI rJ, .storeArr rAddr rAcc
  ])

/-- Matrix transpose `Out := intMatTrans A` (`O(d²)` steps). -/
def progMatTrans : RAMProg 28 :=
  matEntryLoop (seqList [
    progCellAddr rBaseA rJ rI, .loadArr rAddr rValA,
    progCellAddr rBaseOut rI rJ, .storeArr rAddr rValA
  ])

/-- Fixed-point rounded matrix multiplication `Out := intMatMul L A B` (with `rPow = 2^L`, `O(d³)` steps). -/
def progMatMul : RAMProg 28 :=
  matEntryLoop (seqList [
    .setConst rAcc 0,
    forLoop rK rD rCondK (seqList [
      progCellAddr rBaseA rI rK, .loadArr rAddr rValA,
      progCellAddr rBaseB rK rJ, .loadArr rAddr rValB,
      progZMul rValA rValB rProd,
      progZAdd rAcc rProd rAcc
    ]),
    progZDiv2Pow rAcc rPow rAcc,
    progCellAddr rBaseOut rI rJ, .storeArr rAddr rAcc
  ])

/-- Matrix trace `rAcc := encInt (intMatTrace A)` (`O(d)` steps, read-only on memory). -/
def progMatTrace : RAMProg 28 :=
  seqList [
    .setConst rAcc 0,
    forLoop rI rD rCondI (seqList [
      progCellAddr rBaseA rI rI, .loadArr rAddr rValA,
      progZAdd rAcc rValA rAcc
    ])
  ]

/-- Frobenius inner product `rAcc := encInt (intMatFrobInner A B)` (`O(d²)` steps, read-only). -/
def progMatFrobInner : RAMProg 28 :=
  seqList [
    .setConst rAcc 0,
    forLoop rI rD rCondI (forLoop rJ rD rCondJ (seqList [
      progCellAddr rBaseA rI rJ, .loadArr rAddr rValA,
      progCellAddr rBaseB rJ rI, .loadArr rAddr rValB,
      progZMul rValA rValB rProd,
      progZAdd rAcc rProd rAcc
    ]))
  ]

theorem progMatCopy_execIn {d baseA baseOut B M : ℕ} {A : IntMat d} {s : RAMState 28}
    (hs_bd : s.Bounded B M) (hB : 1 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rD = d) (hBA : s.regs rBaseA = baseA) (hBO : s.regs rBaseOut = baseOut)
    (hdisj : baseA + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseA)
    (hA : MatAt s.mem baseA d A)
    (hAB : baseA + d * d < 2 ^ B) (hOB : baseOut + d * d < 2 ^ B) (hOM : baseOut + d * d ≤ M) :
    ∃ s' : RAMState 28,
      progMatCopy.ExecIn s s' (d * (d * 12 + 7) + 3) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut d A ∧
      MemAgreeOutside s.mem s'.mem baseOut (baseOut + d * d) ∧
      (∀ r : MatReg, r.val < 8 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  refine matEntryLoop_execIn _ d baseOut 8 B M A hB hdB ?_ rfl rfl hs_bd hD hBO
  intro i j t tbd tD tBO tI tJ _ tagree tlow
  have tBA : t.regs rBaseA = baseA := by rw [tlow rBaseA (by decide)]; exact hBA
  have hAt : MatAt t.mem baseA d A := matAt_of_agreeOutside hdisj tagree hA
  obtain ⟨t1, hp1, bd1, ha1, hr1, hm1, hi1, ho1⟩ :=
    progCellAddr_execIn rBaseA rI rJ (by decide) (by decide) (by decide) tbd tD tBA tI tJ i.isLt j.isLt hAB
  let t2 := t1.setReg rValA (encInt (A i j))
  have hp2 : (RAMProg.loadArr rAddr rValA).ExecIn t1 t2 1 B M := by
    have h := execIn_loadArr (addr := rAddr) (dst := rValA) bd1
    rwa [ha1, hm1, hAt i j] at h
  have bd2 : t2.Bounded B M := (hp2.choose_spec.2.invariants).2.1
  have ht2D : t2.regs rD = d := by simp [t2, RAMState.setReg, show rD ≠ rValA by decide, hr1 rD (by decide), tD]
  have ht2BO : t2.regs rBaseOut = baseOut := by
    simp [t2, RAMState.setReg, show rBaseOut ≠ rValA by decide, hr1 rBaseOut (by decide), tBO]
  have ht2I : t2.regs rI = i.val := by simp [t2, RAMState.setReg, show rI ≠ rValA by decide, hr1 rI (by decide), tI]
  have ht2J : t2.regs rJ = j.val := by simp [t2, RAMState.setReg, show rJ ≠ rValA by decide, hr1 rJ (by decide), tJ]
  obtain ⟨t3, hp3, bd3, ha3, hr3, hm3, hi3, ho3⟩ :=
    progCellAddr_execIn rBaseOut rI rJ (by decide) (by decide) (by decide) bd2 ht2D ht2BO ht2I ht2J i.isLt j.isLt hOB
  have hlt_O := cell_addr_lt (base := baseOut) i.isLt j.isLt
  have ht3_val : t3.regs rValA = encInt (A i j) := by
    rw [hr3 rValA (by decide)]; simp [t2, RAMState.setReg]
  let t4 := { t3 with mem := memWrite t3.mem (baseOut + i.val * d + j.val) (encInt (A i j)) }
  have hp4 : (RAMProg.storeArr rAddr rValA).ExecIn t3 t4 1 B M := by
    have h := execIn_storeArr (addr := rAddr) (val := rValA) bd3 (by rw [ha3]; omega)
    rwa [ha3, ht3_val] at h
  refine ⟨t4, (hp1.seq (hp2.seq (hp3.seq hp4))).mono (by omega) le_rfl le_rfl,
    (hp4.choose_spec.2.invariants).2.1,
    by simp [t4, memRead_memWrite],
    fun addr hne => by simp [t4, memRead_memWrite, hne, hm3, t2, RAMState.setReg, hm1],
    fun r hr => by
      have h1 : r ≠ rAddr := fun h => by subst h; simp [rAddr] at hr
      have h2 : r ≠ rValA := fun h => by subst h; simp [rValA] at hr
      simp [t4, hr3 r h1, t2, RAMState.setReg, h2, hr1 r h1],
    by simp [t4, hr3 rI (by decide), ht2I],
    by simp [t4, hr3 rJ (by decide), ht2J],
    by simp [t4, hr3 rCondI (by decide), t2, RAMState.setReg, show rCondI ≠ rValA by decide, hr1 rCondI (by decide)],
    by simp [t4, hi3, t2, RAMState.setReg, hi1],
    by simp [t4, ho3, t2, RAMState.setReg, ho1]⟩

theorem progMatScalar_execIn {d baseOut B M : ℕ} {c : ℤ} {s : RAMState 28}
    (hs_bd : s.Bounded B M) (hB : 1 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rD = d) (hBO : s.regs rBaseOut = baseOut) (hSc : s.regs rScale = encInt c)
    (hOB : baseOut + d * d < 2 ^ B) (hOM : baseOut + d * d ≤ M) :
    ∃ s' : RAMState 28,
      progMatScalar.ExecIn s s' (d * (d * 11 + 7) + 3) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut d (intMatScalar d c) ∧
      MemAgreeOutside s.mem s'.mem baseOut (baseOut + d * d) ∧
      (∀ r : MatReg, r.val < 8 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  refine matEntryLoop_execIn _ d baseOut 7 B M (intMatScalar d c) hB hdB ?_ rfl rfl hs_bd hD hBO
  intro i j t tbd tD tBO tI tJ _ _ tlow
  have tSc : t.regs rScale = encInt c := by rw [tlow rScale (by decide)]; exact hSc
  let t1 := t.setReg rValA (if i.val = j.val then 1 else 0)
  have hp1 : (RAMProg.eq rI rJ rValA).ExecIn t t1 1 B M := by
    have h := execIn_eq (a := rI) (b := rJ) (dst := rValA) tbd hB
    rwa [tI, tJ] at h
  have bd1 : t1.Bounded B M := (hp1.choose_spec.2.invariants).2.1
  let t2 := t1.setReg rValA (encInt (intMatScalar d c i j))
  have hp2 : (RAMProg.ifNz rValA (.copy rScale rValA) (.setConst rValA 0)).ExecIn t1 t2 2 B M := by
    by_cases hij : i = j
    · subst hij
      have hc : t1.regs rValA ≠ 0 := by simp [t1, RAMState.setReg]
      have hcp := execIn_copy (src := rScale) (dst := rValA) bd1
      have hsc1 : t1.regs rScale = encInt c := by simp [t1, RAMState.setReg, show rScale ≠ rValA by decide, tSc]
      rw [hsc1] at hcp
      simpa [t2, intMatScalar] using execIn_ifNz_true (els := .setConst rValA 0) hc hcp
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hc : t1.regs rValA = 0 := by simp [t1, RAMState.setReg, hne]
      have hst := execIn_setConst (dst := rValA) (val := 0) bd1 (by simp [bitsOfNat])
      simpa [t2, intMatScalar, hij] using execIn_ifNz_false (thn := .copy rScale rValA) hc hst
  have bd2 : t2.Bounded B M := (hp2.choose_spec.2.invariants).2.1
  have ht2D : t2.regs rD = d := by simp [t2, t1, RAMState.setReg, show rD ≠ rValA by decide, tD]
  have ht2BO : t2.regs rBaseOut = baseOut := by simp [t2, t1, RAMState.setReg, show rBaseOut ≠ rValA by decide, tBO]
  have ht2I : t2.regs rI = i.val := by simp [t2, t1, RAMState.setReg, show rI ≠ rValA by decide, tI]
  have ht2J : t2.regs rJ = j.val := by simp [t2, t1, RAMState.setReg, show rJ ≠ rValA by decide, tJ]
  obtain ⟨t3, hp3, bd3, ha3, hr3, hm3, hi3, ho3⟩ :=
    progCellAddr_execIn rBaseOut rI rJ (by decide) (by decide) (by decide) bd2 ht2D ht2BO ht2I ht2J i.isLt j.isLt hOB
  have hlt_O := cell_addr_lt (base := baseOut) i.isLt j.isLt
  have ht3_val : t3.regs rValA = encInt (intMatScalar d c i j) := by
    rw [hr3 rValA (by decide)]; simp [t2, RAMState.setReg]
  let t4 := { t3 with mem := memWrite t3.mem (baseOut + i.val * d + j.val) (encInt (intMatScalar d c i j)) }
  have hp4 : (RAMProg.storeArr rAddr rValA).ExecIn t3 t4 1 B M := by
    have h := execIn_storeArr (addr := rAddr) (val := rValA) bd3 (by rw [ha3]; omega)
    rwa [ha3, ht3_val] at h
  refine ⟨t4, (hp1.seq (hp2.seq (hp3.seq hp4))).mono (by omega) le_rfl le_rfl,
    (hp4.choose_spec.2.invariants).2.1,
    by simp [t4, memRead_memWrite],
    fun addr hne => by simp [t4, memRead_memWrite, hne, hm3, t2, t1, RAMState.setReg],
    fun r hr => by
      have h1 : r ≠ rAddr := fun h => by subst h; simp [rAddr] at hr
      have h2 : r ≠ rValA := fun h => by subst h; simp [rValA] at hr
      simp [t4, hr3 r h1, t2, t1, RAMState.setReg, h2],
    by simp [t4, hr3 rI (by decide), ht2I],
    by simp [t4, hr3 rJ (by decide), ht2J],
    by simp [t4, hr3 rCondI (by decide), t2, t1, RAMState.setReg, show rCondI ≠ rValA by decide],
    by simp [t4, hi3, t2, t1, RAMState.setReg],
    by simp [t4, ho3, t2, t1, RAMState.setReg]⟩

theorem progMatAdd_execIn {d baseA baseB baseOut B M : ℕ} {A B_mat : IntMat d} {s : RAMState 28}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rD = d) (hBA : s.regs rBaseA = baseA) (hBB : s.regs rBaseB = baseB)
    (hBO : s.regs rBaseOut = baseOut)
    (hdisjA : baseA + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseA)
    (hdisjB : baseB + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseB)
    (hA : MatAt s.mem baseA d A) (hBm : MatAt s.mem baseB d B_mat)
    (hAB : baseA + d * d < 2 ^ B) (hBB_lt : baseB + d * d < 2 ^ B)
    (hOB : baseOut + d * d < 2 ^ B) (hOM : baseOut + d * d ≤ M)
    (hvalB : ∀ i j : Fin d, 2 * ((A i j).natAbs + (B_mat i j).natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      progMatAdd.ExecIn s s' (d * (d * 34 + 7) + 3) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut d (intMatAdd A B_mat) ∧
      MemAgreeOutside s.mem s'.mem baseOut (baseOut + d * d) ∧
      (∀ r : MatReg, r.val < 8 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  refine matEntryLoop_execIn _ d baseOut 30 B M (intMatAdd A B_mat) (by omega) hdB ?_ rfl rfl hs_bd hD hBO
  intro i j t tbd tD tBO tI tJ _ tagree tlow
  have tBA : t.regs rBaseA = baseA := by rw [tlow rBaseA (by decide)]; exact hBA
  have tBB : t.regs rBaseB = baseB := by rw [tlow rBaseB (by decide)]; exact hBB
  have hAt := matAt_of_agreeOutside hdisjA tagree hA
  have hBt := matAt_of_agreeOutside hdisjB tagree hBm
  obtain ⟨t1, hp1, bd1, ha1, hr1, hm1, hi1, ho1⟩ :=
    progCellAddr_execIn rBaseA rI rJ (by decide) (by decide) (by decide) tbd tD tBA tI tJ i.isLt j.isLt hAB
  let t2 := t1.setReg rValA (encInt (A i j))
  have hp2 : (RAMProg.loadArr rAddr rValA).ExecIn t1 t2 1 B M := by
    have h := execIn_loadArr (addr := rAddr) (dst := rValA) bd1
    rwa [ha1, hm1, hAt i j] at h
  have bd2 : t2.Bounded B M := (hp2.choose_spec.2.invariants).2.1
  obtain ⟨t3, hp3, bd3, ha3, hr3, hm3, hi3, ho3⟩ :=
    progCellAddr_execIn rBaseB rI rJ (by decide) (by decide) (by decide) bd2
      (by simp [t2, RAMState.setReg, show rD ≠ rValA by decide, hr1 rD (by decide), tD])
      (by simp [t2, RAMState.setReg, show rBaseB ≠ rValA by decide, hr1 rBaseB (by decide), tBB])
      (by simp [t2, RAMState.setReg, show rI ≠ rValA by decide, hr1 rI (by decide), tI])
      (by simp [t2, RAMState.setReg, show rJ ≠ rValA by decide, hr1 rJ (by decide), tJ]) i.isLt j.isLt hBB_lt
  let t4 := t3.setReg rValB (encInt (B_mat i j))
  have hp4 : (RAMProg.loadArr rAddr rValB).ExecIn t3 t4 1 B M := by
    have h := execIn_loadArr (addr := rAddr) (dst := rValB) bd3
    rwa [ha3, hm3, show t2.mem = t.mem from hm1, hBt i j] at h
  have bd4 : t4.Bounded B M := (hp4.choose_spec.2.invariants).2.1
  have ht4A : t4.regs rValA = encInt (A i j) := by
    simp [t4, RAMState.setReg, show rValA ≠ rValB by decide, hr3 rValA (by decide), t2]
  have ht4B : t4.regs rValB = encInt (B_mat i j) := by simp [t4, RAMState.setReg]
  obtain ⟨t5, hp5, bd5, hacc5, hlow5, hm5, hi5, ho5⟩ :=
    progZAdd_execIn rValA rValB rAcc (by decide) (by decide) (by decide) bd4 hB ht4A ht4B (hvalB i j)
  have ht4_pres : ∀ r : MatReg, r.val < 15 → r ≠ rAddr → t4.regs r = t.regs r := by
    intro r hr hna
    have h1 : r ≠ rValB := fun h => by subst h; simp [rValB] at hr
    have h2 : r ≠ rValA := fun h => by subst h; simp [rValA] at hr
    simp [t4, RAMState.setReg, h1, hr3 r hna, t2, h2, hr1 r hna]
  obtain ⟨t6, hp6, bd6, ha6, hr6, hm6, hi6, ho6⟩ :=
    progCellAddr_execIn rBaseOut rI rJ (by decide) (by decide) (by decide) bd5
      (by rw [hlow5 rD (by decide) (by decide), ht4_pres rD (by decide) (by decide), tD])
      (by rw [hlow5 rBaseOut (by decide) (by decide), ht4_pres rBaseOut (by decide) (by decide), tBO])
      (by rw [hlow5 rI (by decide) (by decide), ht4_pres rI (by decide) (by decide), tI])
      (by rw [hlow5 rJ (by decide) (by decide), ht4_pres rJ (by decide) (by decide), tJ]) i.isLt j.isLt hOB
  have hlt_O := cell_addr_lt (base := baseOut) i.isLt j.isLt
  have ht6_acc : t6.regs rAcc = encInt (intMatAdd A B_mat i j) := by
    rw [hr6 rAcc (by decide), hacc5]; rfl
  let t7 := { t6 with mem := memWrite t6.mem (baseOut + i.val * d + j.val) (encInt (intMatAdd A B_mat i j)) }
  have hp7 : (RAMProg.storeArr rAddr rAcc).ExecIn t6 t7 1 B M := by
    have h := execIn_storeArr (addr := rAddr) (val := rAcc) bd6 (by rw [ha6]; omega)
    rwa [ha6, ht6_acc] at h
  refine ⟨t7, (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq hp7)))))).mono (by omega) le_rfl le_rfl,
    (hp7.choose_spec.2.invariants).2.1,
    by simp [t7, memRead_memWrite],
    fun addr hne => by simp [t7, memRead_memWrite, hne, hm6, hm5, t4, RAMState.setReg, hm3, t2, hm1],
    fun r hr => by
      have h1 : r ≠ rAddr := fun h => by subst h; simp [rAddr] at hr
      have h2 : r ≠ rAcc := fun h => by subst h; simp [rAcc] at hr
      simp [t7, hr6 r h1, hlow5 r (by omega) h2, ht4_pres r (by omega) h1],
    by simp [t7, hr6 rI (by decide), hlow5 rI (by decide) (by decide), ht4_pres rI (by decide) (by decide), tI],
    by simp [t7, hr6 rJ (by decide), hlow5 rJ (by decide) (by decide), ht4_pres rJ (by decide) (by decide), tJ],
    by simp [t7, hr6 rCondI (by decide), hlow5 rCondI (by decide) (by decide), ht4_pres rCondI (by decide) (by decide)],
    by simp [t7, hi6, hi5, t4, RAMState.setReg, hi3, t2, hi1],
    by simp [t7, ho6, ho5, t4, RAMState.setReg, ho3, t2, ho1]⟩

theorem progMatSub_execIn {d baseA baseB baseOut B M : ℕ} {A B_mat : IntMat d} {s : RAMState 28}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rD = d) (hBA : s.regs rBaseA = baseA) (hBB : s.regs rBaseB = baseB)
    (hBO : s.regs rBaseOut = baseOut)
    (hdisjA : baseA + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseA)
    (hdisjB : baseB + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseB)
    (hA : MatAt s.mem baseA d A) (hBm : MatAt s.mem baseB d B_mat)
    (hAB : baseA + d * d < 2 ^ B) (hBB_lt : baseB + d * d < 2 ^ B)
    (hOB : baseOut + d * d < 2 ^ B) (hOM : baseOut + d * d ≤ M)
    (hvalB : ∀ i j : Fin d, 2 * ((A i j).natAbs + (B_mat i j).natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      progMatSub.ExecIn s s' (d * (d * 38 + 7) + 3) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut d (intMatSub A B_mat) ∧
      MemAgreeOutside s.mem s'.mem baseOut (baseOut + d * d) ∧
      (∀ r : MatReg, r.val < 8 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  refine matEntryLoop_execIn _ d baseOut 34 B M (intMatSub A B_mat) (by omega) hdB ?_ rfl rfl hs_bd hD hBO
  intro i j t tbd tD tBO tI tJ _ tagree tlow
  have tBA : t.regs rBaseA = baseA := by rw [tlow rBaseA (by decide)]; exact hBA
  have tBB : t.regs rBaseB = baseB := by rw [tlow rBaseB (by decide)]; exact hBB
  have hAt := matAt_of_agreeOutside hdisjA tagree hA
  have hBt := matAt_of_agreeOutside hdisjB tagree hBm
  obtain ⟨t1, hp1, bd1, ha1, hr1, hm1, hi1, ho1⟩ :=
    progCellAddr_execIn rBaseA rI rJ (by decide) (by decide) (by decide) tbd tD tBA tI tJ i.isLt j.isLt hAB
  let t2 := t1.setReg rValA (encInt (A i j))
  have hp2 : (RAMProg.loadArr rAddr rValA).ExecIn t1 t2 1 B M := by
    have h := execIn_loadArr (addr := rAddr) (dst := rValA) bd1
    rwa [ha1, hm1, hAt i j] at h
  have bd2 : t2.Bounded B M := (hp2.choose_spec.2.invariants).2.1
  obtain ⟨t3, hp3, bd3, ha3, hr3, hm3, hi3, ho3⟩ :=
    progCellAddr_execIn rBaseB rI rJ (by decide) (by decide) (by decide) bd2
      (by simp [t2, RAMState.setReg, show rD ≠ rValA by decide, hr1 rD (by decide), tD])
      (by simp [t2, RAMState.setReg, show rBaseB ≠ rValA by decide, hr1 rBaseB (by decide), tBB])
      (by simp [t2, RAMState.setReg, show rI ≠ rValA by decide, hr1 rI (by decide), tI])
      (by simp [t2, RAMState.setReg, show rJ ≠ rValA by decide, hr1 rJ (by decide), tJ]) i.isLt j.isLt hBB_lt
  let t4 := t3.setReg rValB (encInt (B_mat i j))
  have hp4 : (RAMProg.loadArr rAddr rValB).ExecIn t3 t4 1 B M := by
    have h := execIn_loadArr (addr := rAddr) (dst := rValB) bd3
    rwa [ha3, hm3, show t2.mem = t.mem from hm1, hBt i j] at h
  have bd4 : t4.Bounded B M := (hp4.choose_spec.2.invariants).2.1
  have ht4A : t4.regs rValA = encInt (A i j) := by
    simp [t4, RAMState.setReg, show rValA ≠ rValB by decide, hr3 rValA (by decide), t2]
  have ht4B : t4.regs rValB = encInt (B_mat i j) := by simp [t4, RAMState.setReg]
  obtain ⟨t5, hp5, bd5, hacc5, hlow5, hm5, hi5, ho5⟩ :=
    progZSub_execIn rValA rValB rAcc (by decide) (by decide) (by decide) bd4 hB ht4A ht4B (hvalB i j)
  have ht4_pres : ∀ r : MatReg, r.val < 15 → r ≠ rAddr → t4.regs r = t.regs r := by
    intro r hr hna
    have h1 : r ≠ rValB := fun h => by subst h; simp [rValB] at hr
    have h2 : r ≠ rValA := fun h => by subst h; simp [rValA] at hr
    simp [t4, RAMState.setReg, h1, hr3 r hna, t2, h2, hr1 r hna]
  obtain ⟨t6, hp6, bd6, ha6, hr6, hm6, hi6, ho6⟩ :=
    progCellAddr_execIn rBaseOut rI rJ (by decide) (by decide) (by decide) bd5
      (by rw [hlow5 rD (by decide) (by decide), ht4_pres rD (by decide) (by decide), tD])
      (by rw [hlow5 rBaseOut (by decide) (by decide), ht4_pres rBaseOut (by decide) (by decide), tBO])
      (by rw [hlow5 rI (by decide) (by decide), ht4_pres rI (by decide) (by decide), tI])
      (by rw [hlow5 rJ (by decide) (by decide), ht4_pres rJ (by decide) (by decide), tJ]) i.isLt j.isLt hOB
  have hlt_O := cell_addr_lt (base := baseOut) i.isLt j.isLt
  have ht6_acc : t6.regs rAcc = encInt (intMatSub A B_mat i j) := by
    rw [hr6 rAcc (by decide), hacc5]; rfl
  let t7 := { t6 with mem := memWrite t6.mem (baseOut + i.val * d + j.val) (encInt (intMatSub A B_mat i j)) }
  have hp7 : (RAMProg.storeArr rAddr rAcc).ExecIn t6 t7 1 B M := by
    have h := execIn_storeArr (addr := rAddr) (val := rAcc) bd6 (by rw [ha6]; omega)
    rwa [ha6, ht6_acc] at h
  refine ⟨t7, (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq hp7)))))).mono (by omega) le_rfl le_rfl,
    (hp7.choose_spec.2.invariants).2.1,
    by simp [t7, memRead_memWrite],
    fun addr hne => by simp [t7, memRead_memWrite, hne, hm6, hm5, t4, RAMState.setReg, hm3, t2, hm1],
    fun r hr => by
      have h1 : r ≠ rAddr := fun h => by subst h; simp [rAddr] at hr
      have h2 : r ≠ rAcc := fun h => by subst h; simp [rAcc] at hr
      simp [t7, hr6 r h1, hlow5 r (by omega) h2, ht4_pres r (by omega) h1],
    by simp [t7, hr6 rI (by decide), hlow5 rI (by decide) (by decide), ht4_pres rI (by decide) (by decide), tI],
    by simp [t7, hr6 rJ (by decide), hlow5 rJ (by decide) (by decide), ht4_pres rJ (by decide) (by decide), tJ],
    by simp [t7, hr6 rCondI (by decide), hlow5 rCondI (by decide) (by decide), ht4_pres rCondI (by decide) (by decide)],
    by simp [t7, hi6, hi5, t4, RAMState.setReg, hi3, t2, hi1],
    by simp [t7, ho6, ho5, t4, RAMState.setReg, ho3, t2, ho1]⟩

theorem progMatShift_execIn {d baseA baseOut p B M : ℕ} {A : IntMat d} {s : RAMState 28}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rD = d) (hPow : s.regs rPow = 2 ^ p)
    (hBA : s.regs rBaseA = baseA) (hBO : s.regs rBaseOut = baseOut)
    (hdisjA : baseA + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseA)
    (hA : MatAt s.mem baseA d A)
    (hAB : baseA + d * d < 2 ^ B) (hOB : baseOut + d * d < 2 ^ B) (hOM : baseOut + d * d ≤ M)
    (hvalB : ∀ i j : Fin d, 2 * (A i j).natAbs + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      progMatShift.ExecIn s s' (d * (d * 20 + 7) + 3) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut d (intMatShift p A) ∧
      MemAgreeOutside s.mem s'.mem baseOut (baseOut + d * d) ∧
      (∀ r : MatReg, r.val < 8 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  refine matEntryLoop_execIn _ d baseOut 16 B M (intMatShift p A) (by omega) hdB ?_ rfl rfl hs_bd hD hBO
  intro i j t tbd tD tBO tI tJ _ tagree tlow
  have tBA : t.regs rBaseA = baseA := by rw [tlow rBaseA (by decide)]; exact hBA
  have tPow : t.regs rPow = 2 ^ p := by rw [tlow rPow (by decide)]; exact hPow
  have hAt := matAt_of_agreeOutside hdisjA tagree hA
  obtain ⟨t1, hp1, bd1, ha1, hr1, hm1, hi1, ho1⟩ :=
    progCellAddr_execIn rBaseA rI rJ (by decide) (by decide) (by decide) tbd tD tBA tI tJ i.isLt j.isLt hAB
  let t2 := t1.setReg rValA (encInt (A i j))
  have hp2 : (RAMProg.loadArr rAddr rValA).ExecIn t1 t2 1 B M := by
    have h := execIn_loadArr (addr := rAddr) (dst := rValA) bd1
    rwa [ha1, hm1, hAt i j] at h
  have bd2 : t2.Bounded B M := (hp2.choose_spec.2.invariants).2.1
  have ht2_pres : ∀ r : MatReg, r.val < 15 → r ≠ rAddr → t2.regs r = t.regs r := by
    intro r hr hna
    have h2 : r ≠ rValA := fun h => by subst h; simp [rValA] at hr
    simp [t2, RAMState.setReg, h2, hr1 r hna]
  obtain ⟨t3, hp3, bd3, hacc3, hlow3, hm3, hi3, ho3⟩ :=
    progZDiv2Pow_execIn rValA rPow rAcc (by decide) (by decide) (by decide) bd2 hB
      (by simp [t2, RAMState.setReg]) (by rw [ht2_pres rPow (by decide) (by decide), tPow]) (hvalB i j)
  obtain ⟨t4, hp4, bd4, ha4, hr4, hm4, hi4, ho4⟩ :=
    progCellAddr_execIn rBaseOut rI rJ (by decide) (by decide) (by decide) bd3
      (by rw [hlow3 rD (by decide) (by decide), ht2_pres rD (by decide) (by decide), tD])
      (by rw [hlow3 rBaseOut (by decide) (by decide), ht2_pres rBaseOut (by decide) (by decide), tBO])
      (by rw [hlow3 rI (by decide) (by decide), ht2_pres rI (by decide) (by decide), tI])
      (by rw [hlow3 rJ (by decide) (by decide), ht2_pres rJ (by decide) (by decide), tJ]) i.isLt j.isLt hOB
  have hlt_O := cell_addr_lt (base := baseOut) i.isLt j.isLt
  have ht4_acc : t4.regs rAcc = encInt (intMatShift p A i j) := by
    rw [hr4 rAcc (by decide), hacc3]; rfl
  let t5 := { t4 with mem := memWrite t4.mem (baseOut + i.val * d + j.val) (encInt (intMatShift p A i j)) }
  have hp5 : (RAMProg.storeArr rAddr rAcc).ExecIn t4 t5 1 B M := by
    have h := execIn_storeArr (addr := rAddr) (val := rAcc) bd4 (by rw [ha4]; omega)
    rwa [ha4, ht4_acc] at h
  refine ⟨t5, (hp1.seq (hp2.seq (hp3.seq (hp4.seq hp5)))).mono (by omega) le_rfl le_rfl,
    (hp5.choose_spec.2.invariants).2.1,
    by simp [t5, memRead_memWrite],
    fun addr hne => by simp [t5, memRead_memWrite, hne, hm4, hm3, t2, RAMState.setReg, hm1],
    fun r hr => by
      have h1 : r ≠ rAddr := fun h => by subst h; simp [rAddr] at hr
      have h2 : r ≠ rAcc := fun h => by subst h; simp [rAcc] at hr
      simp [t5, hr4 r h1, hlow3 r (by omega) h2, ht2_pres r (by omega) h1],
    by simp [t5, hr4 rI (by decide), hlow3 rI (by decide) (by decide), ht2_pres rI (by decide) (by decide), tI],
    by simp [t5, hr4 rJ (by decide), hlow3 rJ (by decide) (by decide), ht2_pres rJ (by decide) (by decide), tJ],
    by simp [t5, hr4 rCondI (by decide), hlow3 rCondI (by decide) (by decide), ht2_pres rCondI (by decide) (by decide)],
    by simp [t5, hi4, hi3, t2, RAMState.setReg, hi1],
    by simp [t5, ho4, ho3, t2, RAMState.setReg, ho1]⟩

theorem progMatSymDiv4_execIn {d baseA baseOut B M : ℕ} {A : IntMat d} {s : RAMState 28}
    (hs_bd : s.Bounded B M) (hB : 3 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rD = d) (hBA : s.regs rBaseA = baseA) (hBO : s.regs rBaseOut = baseOut)
    (hdisjA : baseA + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseA)
    (hA : MatAt s.mem baseA d A)
    (hAB : baseA + d * d < 2 ^ B) (hOB : baseOut + d * d < 2 ^ B) (hOM : baseOut + d * d ≤ M)
    (hvalB : ∀ i j : Fin d, 2 * ((A i j).natAbs + (A j i).natAbs) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      progMatSymDiv4.ExecIn s s' (d * (d * 44 + 7) + 3) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut d (intMatSymDiv4 A) ∧
      MemAgreeOutside s.mem s'.mem baseOut (baseOut + d * d) ∧
      (∀ r : MatReg, r.val < 8 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  have h4_len : (bitsOfNat 4).length ≤ B := bitsLen_of_lt (by
    have : 8 ≤ 2 ^ B := by calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  refine matEntryLoop_execIn _ d baseOut 40 B M (intMatSymDiv4 A) (by omega) hdB ?_ rfl rfl hs_bd hD hBO
  intro i j t tbd tD tBO tI tJ _ tagree tlow
  have tBA : t.regs rBaseA = baseA := by rw [tlow rBaseA (by decide)]; exact hBA
  have hAt := matAt_of_agreeOutside hdisjA tagree hA
  obtain ⟨t1, hp1, bd1, ha1, hr1, hm1, hi1, ho1⟩ :=
    progCellAddr_execIn rBaseA rI rJ (by decide) (by decide) (by decide) tbd tD tBA tI tJ i.isLt j.isLt hAB
  let t2 := t1.setReg rValA (encInt (A i j))
  have hp2 : (RAMProg.loadArr rAddr rValA).ExecIn t1 t2 1 B M := by
    have h := execIn_loadArr (addr := rAddr) (dst := rValA) bd1
    rwa [ha1, hm1, hAt i j] at h
  have bd2 : t2.Bounded B M := (hp2.choose_spec.2.invariants).2.1
  obtain ⟨t3, hp3, bd3, ha3, hr3, hm3, hi3, ho3⟩ :=
    progCellAddr_execIn rBaseA rJ rI (by decide) (by decide) (by decide) bd2
      (by simp [t2, RAMState.setReg, show rD ≠ rValA by decide, hr1 rD (by decide), tD])
      (by simp [t2, RAMState.setReg, show rBaseA ≠ rValA by decide, hr1 rBaseA (by decide), tBA])
      (by simp [t2, RAMState.setReg, show rJ ≠ rValA by decide, hr1 rJ (by decide), tJ])
      (by simp [t2, RAMState.setReg, show rI ≠ rValA by decide, hr1 rI (by decide), tI]) j.isLt i.isLt hAB
  let t4 := t3.setReg rValB (encInt (A j i))
  have hp4 : (RAMProg.loadArr rAddr rValB).ExecIn t3 t4 1 B M := by
    have h := execIn_loadArr (addr := rAddr) (dst := rValB) bd3
    rwa [ha3, hm3, show t2.mem = t.mem from hm1, hAt j i] at h
  have bd4 : t4.Bounded B M := (hp4.choose_spec.2.invariants).2.1
  have ht4_pres : ∀ r : MatReg, r.val < 15 → r ≠ rAddr → t4.regs r = t.regs r := by
    intro r hr hna
    have h1 : r ≠ rValB := fun h => by subst h; simp [rValB] at hr
    have h2 : r ≠ rValA := fun h => by subst h; simp [rValA] at hr
    simp [t4, RAMState.setReg, h1, hr3 r hna, t2, h2, hr1 r hna]
  have ht4A : t4.regs rValA = encInt (A i j) := by
    simp [t4, RAMState.setReg, show rValA ≠ rValB by decide, hr3 rValA (by decide), t2]
  have ht4B : t4.regs rValB = encInt (A j i) := by simp [t4, RAMState.setReg]
  obtain ⟨t5, hp5, bd5, hacc5, hlow5, hm5, hi5, ho5⟩ :=
    progZAdd_execIn rValA rValB rAcc (by decide) (by decide) (by decide) bd4 (by omega) ht4A ht4B (hvalB i j)
  let t6 := t5.setReg rValB 4
  have hp6 : (RAMProg.setConst rValB 4).ExecIn t5 t6 1 B M := execIn_setConst bd5 h4_len
  have bd6 : t6.Bounded B M := bd5.setReg h4_len
  have hsum_na : (A i j + A j i).natAbs ≤ (A i j).natAbs + (A j i).natAbs := Int.natAbs_add_le _ _
  obtain ⟨t7, hp7, bd7, hacc7, hlow7, hm7, hi7, ho7⟩ :=
    progZDiv2Pow_execIn rAcc rValB rAcc (by decide) (by decide) (by decide) bd6 (by omega)
      (x := A i j + A j i) (L := 2)
      (by simp [t6, hacc5])
      (by simp [t6]) (by have := hvalB i j; omega)
  have ht7_pres : ∀ r : MatReg, r.val < 15 → r ≠ rAddr → t7.regs r = t.regs r := by
    intro r hr hna
    have h1 : r ≠ rAcc := fun h => by subst h; simp [rAcc] at hr
    have h2 : r ≠ rValB := fun h => by subst h; simp [rValB] at hr
    rw [hlow7 r (by omega) h1]
    simp [t6, RAMState.setReg, h2, hlow5 r (by omega) h1, ht4_pres r hr hna]
  obtain ⟨t8, hp8, bd8, ha8, hr8, hm8, hi8, ho8⟩ :=
    progCellAddr_execIn rBaseOut rI rJ (by decide) (by decide) (by decide) bd7
      (by rw [ht7_pres rD (by decide) (by decide), tD])
      (by rw [ht7_pres rBaseOut (by decide) (by decide), tBO])
      (by rw [ht7_pres rI (by decide) (by decide), tI])
      (by rw [ht7_pres rJ (by decide) (by decide), tJ]) i.isLt j.isLt hOB
  have hlt_O := cell_addr_lt (base := baseOut) i.isLt j.isLt
  have ht8_acc : t8.regs rAcc = encInt (intMatSymDiv4 A i j) := by
    rw [hr8 rAcc (by decide), hacc7]; rfl
  let t9 := { t8 with mem := memWrite t8.mem (baseOut + i.val * d + j.val) (encInt (intMatSymDiv4 A i j)) }
  have hp9 : (RAMProg.storeArr rAddr rAcc).ExecIn t8 t9 1 B M := by
    have h := execIn_storeArr (addr := rAddr) (val := rAcc) bd8 (by rw [ha8]; omega)
    rwa [ha8, ht8_acc] at h
  refine ⟨t9, (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq (hp7.seq (hp8.seq hp9)))))))).mono
      (by omega) le_rfl le_rfl,
    (hp9.choose_spec.2.invariants).2.1,
    by simp [t9, memRead_memWrite],
    fun addr hne => by simp [t9, memRead_memWrite, hne, hm8, hm7, t6, RAMState.setReg, hm5, t4, hm3, t2, hm1],
    fun r hr => by
      have h1 : r ≠ rAddr := fun h => by subst h; simp [rAddr] at hr
      simp [t9, hr8 r h1, ht7_pres r (by omega) h1],
    by simp [t9, hr8 rI (by decide), ht7_pres rI (by decide) (by decide), tI],
    by simp [t9, hr8 rJ (by decide), ht7_pres rJ (by decide) (by decide), tJ],
    by simp [t9, hr8 rCondI (by decide), ht7_pres rCondI (by decide) (by decide)],
    by simp [t9, hi8, hi7, t6, RAMState.setReg, hi5, t4, hi3, t2, hi1],
    by simp [t9, ho8, ho7, t6, RAMState.setReg, ho5, t4, ho3, t2, ho1]⟩

theorem progMatTrans_execIn {d baseA baseOut B M : ℕ} {A : IntMat d} {s : RAMState 28}
    (hs_bd : s.Bounded B M) (hB : 1 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rD = d) (hBA : s.regs rBaseA = baseA) (hBO : s.regs rBaseOut = baseOut)
    (hdisj : baseA + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseA)
    (hA : MatAt s.mem baseA d A)
    (hAB : baseA + d * d < 2 ^ B) (hOB : baseOut + d * d < 2 ^ B) (hOM : baseOut + d * d ≤ M) :
    ∃ s' : RAMState 28,
      progMatTrans.ExecIn s s' (d * (d * 12 + 7) + 3) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut d (intMatTrans A) ∧
      MemAgreeOutside s.mem s'.mem baseOut (baseOut + d * d) ∧
      (∀ r : MatReg, r.val < 8 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  refine matEntryLoop_execIn _ d baseOut 8 B M (intMatTrans A) hB hdB ?_ rfl rfl hs_bd hD hBO
  intro i j t tbd tD tBO tI tJ _ tagree tlow
  have tBA : t.regs rBaseA = baseA := by rw [tlow rBaseA (by decide)]; exact hBA
  have hAt := matAt_of_agreeOutside hdisj tagree hA
  obtain ⟨t1, hp1, bd1, ha1, hr1, hm1, hi1, ho1⟩ :=
    progCellAddr_execIn rBaseA rJ rI (by decide) (by decide) (by decide) tbd tD tBA tJ tI j.isLt i.isLt hAB
  let t2 := t1.setReg rValA (encInt (A j i))
  have hp2 : (RAMProg.loadArr rAddr rValA).ExecIn t1 t2 1 B M := by
    have h := execIn_loadArr (addr := rAddr) (dst := rValA) bd1
    rwa [ha1, hm1, hAt j i] at h
  have bd2 : t2.Bounded B M := (hp2.choose_spec.2.invariants).2.1
  obtain ⟨t3, hp3, bd3, ha3, hr3, hm3, hi3, ho3⟩ :=
    progCellAddr_execIn rBaseOut rI rJ (by decide) (by decide) (by decide) bd2
      (by simp [t2, RAMState.setReg, show rD ≠ rValA by decide, hr1 rD (by decide), tD])
      (by simp [t2, RAMState.setReg, show rBaseOut ≠ rValA by decide, hr1 rBaseOut (by decide), tBO])
      (by simp [t2, RAMState.setReg, show rI ≠ rValA by decide, hr1 rI (by decide), tI])
      (by simp [t2, RAMState.setReg, show rJ ≠ rValA by decide, hr1 rJ (by decide), tJ]) i.isLt j.isLt hOB
  have hlt_O := cell_addr_lt (base := baseOut) i.isLt j.isLt
  have ht3_val : t3.regs rValA = encInt (intMatTrans A i j) := by
    rw [hr3 rValA (by decide)]; simp [t2, RAMState.setReg, intMatTrans]
  let t4 := { t3 with mem := memWrite t3.mem (baseOut + i.val * d + j.val) (encInt (intMatTrans A i j)) }
  have hp4 : (RAMProg.storeArr rAddr rValA).ExecIn t3 t4 1 B M := by
    have h := execIn_storeArr (addr := rAddr) (val := rValA) bd3 (by rw [ha3]; omega)
    rwa [ha3, ht3_val] at h
  refine ⟨t4, (hp1.seq (hp2.seq (hp3.seq hp4))).mono (by omega) le_rfl le_rfl,
    (hp4.choose_spec.2.invariants).2.1,
    by simp [t4, memRead_memWrite],
    fun addr hne => by simp [t4, memRead_memWrite, hne, hm3, t2, RAMState.setReg, hm1],
    fun r hr => by
      have h1 : r ≠ rAddr := fun h => by subst h; simp [rAddr] at hr
      have h2 : r ≠ rValA := fun h => by subst h; simp [rValA] at hr
      simp [t4, hr3 r h1, t2, RAMState.setReg, h2, hr1 r h1],
    by simp [t4, hr3 rI (by decide), t2, RAMState.setReg, show rI ≠ rValA by decide, hr1 rI (by decide), tI],
    by simp [t4, hr3 rJ (by decide), t2, RAMState.setReg, show rJ ≠ rValA by decide, hr1 rJ (by decide), tJ],
    by simp [t4, hr3 rCondI (by decide), t2, RAMState.setReg, show rCondI ≠ rValA by decide, hr1 rCondI (by decide)],
    by simp [t4, hi3, t2, RAMState.setReg, hi1],
    by simp [t4, ho3, t2, RAMState.setReg, ho1]⟩

/-- Prefix sum helper over `Fin d`: `∑ k : Fin d with k < m, f k`. -/
private def finPrefixSum {d : ℕ} (f : Fin d → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => finPrefixSum f k + if h : k < d then f ⟨k, h⟩ else 0

private lemma finPrefixSum_eq_sum {d : ℕ} (f : Fin d → ℤ) :
    finPrefixSum f d = ∑ k : Fin d, f k := by
  have hgen : ∀ m ≤ d, finPrefixSum f m = ∑ k ∈ (Finset.univ.filter fun k : Fin d => k.val < m), f k := by
    intro m hm
    induction m with
    | zero => simp [finPrefixSum]
    | succ m ih =>
        have hlt : m < d := hm
        have hfilt : (Finset.univ.filter fun k : Fin d => k.val < m + 1) =
            insert ⟨m, hlt⟩ (Finset.univ.filter fun k : Fin d => k.val < m) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨m, hlt⟩ : Fin d) ∉ (Finset.univ.filter fun k : Fin d => k.val < m) := by
          simp
        rw [hfilt, Finset.sum_insert hnotmem, finPrefixSum, ih (by omega), add_comm]
        simp [hlt]
  rw [hgen d le_rfl]
  congr 1; ext k; simp

private lemma finPrefixSum_natAbs_le {d V : ℕ} {f : Fin d → ℤ}
    (hf : ∀ k : Fin d, (f k).natAbs ≤ V) :
    ∀ m ≤ d, (finPrefixSum f m).natAbs ≤ m * V := by
  intro m hm
  induction m with
  | zero => simp [finPrefixSum]
  | succ m ih =>
      have hlt : m < d := hm
      dsimp only [finPrefixSum]
      simp only [hlt, ↓reduceDIte]
      calc (finPrefixSum f m + f ⟨m, hlt⟩).natAbs
          ≤ (finPrefixSum f m).natAbs + (f ⟨m, hlt⟩).natAbs := Int.natAbs_add_le _ _
        _ ≤ m * V + V := Nat.add_le_add (ih (by omega)) (hf ⟨m, hlt⟩)
        _ = (m + 1) * V := by ring

/-- **Verified Fixed-Point Matrix Multiplication (`progMatMul_execIn`)**:
    Computes `Out := intMatMul L A B` in `O(d³)` RAM steps, with uniform bit-bound
    `2 * (d * V * V) + 1 < 2 ^ B` where `V` bounds `natAbs` of all entries of `A` and `B`! -/
theorem progMatMul_execIn {d baseA baseB baseOut L V B M : ℕ} {A B_mat : IntMat d}
    {s : RAMState 28}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rD = d) (hPow : s.regs rPow = 2 ^ L)
    (hBA : s.regs rBaseA = baseA) (hBB : s.regs rBaseB = baseB) (hBO : s.regs rBaseOut = baseOut)
    (hdisjA : baseA + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseA)
    (hdisjB : baseB + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseB)
    (hA : MatAt s.mem baseA d A) (hBm : MatAt s.mem baseB d B_mat)
    (hAB : baseA + d * d < 2 ^ B) (hBB_lt : baseB + d * d < 2 ^ B)
    (hOB : baseOut + d * d < 2 ^ B) (hOM : baseOut + d * d ≤ M)
    (hAV : ∀ i j : Fin d, (A i j).natAbs ≤ V) (hBV : ∀ i j : Fin d, (B_mat i j).natAbs ≤ V)
    (hvalB : 2 * (d * (V * V)) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      progMatMul.ExecIn s s' (d * (d * (d * 42 + 20) + 7) + 3) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut d (intMatMul L A B_mat) ∧
      MemAgreeOutside s.mem s'.mem baseOut (baseOut + d * d) ∧
      (∀ r : MatReg, r.val < 8 → s'.regs r = s.regs r) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  refine matEntryLoop_execIn _ d baseOut (d * 42 + 16) B M (intMatMul L A B_mat)
    (by omega) hdB ?_ rfl rfl hs_bd hD hBO
  intro i j t tbd tD tBO tI tJ _ tagree tlow
  have tBA : t.regs rBaseA = baseA := by rw [tlow rBaseA (by decide)]; exact hBA
  have tBB : t.regs rBaseB = baseB := by rw [tlow rBaseB (by decide)]; exact hBB
  have tPow : t.regs rPow = 2 ^ L := by rw [tlow rPow (by decide)]; exact hPow
  have hAt := matAt_of_agreeOutside hdisjA tagree hA
  have hBt := matAt_of_agreeOutside hdisjB tagree hBm
  let f : Fin d → ℤ := fun k => A i k * B_mat k j
  have hfV : ∀ k : Fin d, (f k).natAbs ≤ V * V := fun k => by
    dsimp only [f]; rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hAV i k) (hBV k j)
  let t0 := t.setReg rAcc 0
  have hp0 : (RAMProg.setConst rAcc 0).ExecIn t t0 1 B M := execIn_setConst tbd (by simp [bitsOfNat])
  have bd0 : t0.Bounded B M := tbd.setReg (by simp [bitsOfNat])
  -- Inner `k`-loop accumulating `finPrefixSum f k`
  let InvK : ℕ → RAMState 28 → Prop := fun k u =>
    u.Bounded B M ∧ u.regs rK = k ∧ u.regs rD = d ∧
    u.regs rI = i.val ∧ u.regs rJ = j.val ∧ u.regs rCondI = t.regs rCondI ∧
    u.regs rCondK = (if k < d then 1 else 0) ∧
    u.regs rAcc = encInt (finPrefixSum f k) ∧
    (∀ r : MatReg, r.val < 8 → u.regs r = t.regs r) ∧
    u.mem = t.mem ∧ u.inp = t.inp ∧ u.out = t.out
  have hk_loop := forLoop_execIn rK rD rCondK (by decide) (by decide) (by decide)
    (seqList [progCellAddr rBaseA rI rK, .loadArr rAddr rValA,
      progCellAddr rBaseB rK rJ, .loadArr rAddr rValB,
      progZMul rValA rValB rProd, progZAdd rAcc rProd rAcc])
    d 38 B M (by omega) hdB InvK
    (by
      intro k hk u hU
      obtain ⟨ubd, urK, urD, urI, urJ, urCI, urCK, urAcc, ulow, umem, uinp, uout⟩ := hU
      have urCK1 : u.regs rCondK = 1 := by simp [urCK, hk]
      refine ⟨ubd, urK, urD, urCK1, ?_⟩
      obtain ⟨u1, hu1, bd1, ha1, hr1, hm1, hi1, ho1⟩ :=
        progCellAddr_execIn rBaseA rI rK (by decide) (by decide) (by decide) ubd urD
          (by rw [ulow rBaseA (by decide), tBA]) urI urK i.isLt hk hAB
      let u2 := u1.setReg rValA (encInt (A i ⟨k, hk⟩))
      have hu2 : (RAMProg.loadArr rAddr rValA).ExecIn u1 u2 1 B M := by
        have h := execIn_loadArr (addr := rAddr) (dst := rValA) bd1
        rwa [ha1, hm1, umem, hAt i ⟨k, hk⟩] at h
      have bd2 : u2.Bounded B M := (hu2.choose_spec.2.invariants).2.1
      obtain ⟨u3, hu3, bd3, ha3, hr3, hm3, hi3, ho3⟩ :=
        progCellAddr_execIn rBaseB rK rJ (by decide) (by decide) (by decide) bd2
          (by simp [u2, RAMState.setReg, show rD ≠ rValA by decide, hr1 rD (by decide), urD])
          (by simp [u2, RAMState.setReg, show rBaseB ≠ rValA by decide, hr1 rBaseB (by decide), ulow rBaseB (by decide), tBB])
          (by simp [u2, RAMState.setReg, show rK ≠ rValA by decide, hr1 rK (by decide), urK])
          (by simp [u2, RAMState.setReg, show rJ ≠ rValA by decide, hr1 rJ (by decide), urJ]) hk j.isLt hBB_lt
      let u4 := u3.setReg rValB (encInt (B_mat ⟨k, hk⟩ j))
      have hu4 : (RAMProg.loadArr rAddr rValB).ExecIn u3 u4 1 B M := by
        have h := execIn_loadArr (addr := rAddr) (dst := rValB) bd3
        rwa [ha3, hm3, show u2.mem = u.mem from hm1, umem, hBt ⟨k, hk⟩ j] at h
      have bd4 : u4.Bounded B M := (hu4.choose_spec.2.invariants).2.1
      have hu4_pres : ∀ r : MatReg, r.val < 16 → r ≠ rAddr → u4.regs r = u.regs r := by
        intro r hr hna
        have h1 : r ≠ rValB := fun h => by subst h; simp [rValB] at hr
        have h2 : r ≠ rValA := fun h => by subst h; simp [rValA] at hr
        simp [u4, RAMState.setReg, h1, hr3 r hna, u2, h2, hr1 r hna]
      have hu4A : u4.regs rValA = encInt (A i ⟨k, hk⟩) := by
        simp [u4, RAMState.setReg, show rValA ≠ rValB by decide, hr3 rValA (by decide), u2]
      have hu4B : u4.regs rValB = encInt (B_mat ⟨k, hk⟩ j) := by simp [u4, RAMState.setReg]
      have hprod_le : (A i ⟨k, hk⟩).natAbs * (B_mat ⟨k, hk⟩ j).natAbs ≤ V * V :=
        Nat.mul_le_mul (hAV i ⟨k, hk⟩) (hBV ⟨k, hk⟩ j)
      have hd_ge1 : 1 ≤ d := by omega
      have hmulB : 2 * ((A i ⟨k, hk⟩).natAbs * (B_mat ⟨k, hk⟩ j).natAbs) + 1 < 2 ^ B := by
        have : V * V ≤ d * (V * V) := Nat.le_mul_of_pos_left (V * V) hd_ge1
        omega
      obtain ⟨u5, hu5, bd5, hprod5, hlow5, hm5, hi5, ho5⟩ :=
        progZMul_execIn rValA rValB rProd (by decide) (by decide) (by decide) bd4 hB hu4A hu4B hmulB
      have hacc5 : u5.regs rAcc = encInt (finPrefixSum f k) := by
        rw [hlow5 rAcc (by decide) (by decide), hu4_pres rAcc (by decide) (by decide), urAcc]
      have hsum_bd : 2 * ((finPrefixSum f k).natAbs + (f ⟨k, hk⟩).natAbs) + 1 < 2 ^ B := by
        have h1 := finPrefixSum_natAbs_le hfV k (by omega)
        have h2 := hfV ⟨k, hk⟩
        have h3 : (k + 1) * (V * V) ≤ d * (V * V) := Nat.mul_le_mul_right (V * V) hk
        have h4 : k * (V * V) + V * V = (k + 1) * (V * V) := by ring
        omega
      obtain ⟨u6, hu6, bd6, hacc6, hlow6, hm6, hi6, ho6⟩ :=
        progZAdd_execIn rAcc rProd rAcc (by decide) (by decide) (by decide) bd5 hB hacc5 hprod5 hsum_bd
      have hu6_pres : ∀ r : MatReg, r.val < 15 → r ≠ rAddr → u6.regs r = u.regs r := by
        intro r hr hna
        have h1 : r ≠ rAcc := fun h => by subst h; simp [rAcc] at hr
        have h2 : r ≠ rProd := fun h => by subst h; simp [rProd] at hr
        rw [hlow6 r (by omega) h1, hlow5 r (by omega) h2, hu4_pres r (by omega) hna]
      refine ⟨u6, (hu1.seq (hu2.seq (hu3.seq (hu4.seq (hu5.seq hu6))))).mono (by omega) le_rfl le_rfl,
        bd6, by rw [hu6_pres rK (by decide) (by decide), urK],
        by rw [hu6_pres rD (by decide) (by decide), urD], ?_⟩
      have hk1_len : (bitsOfNat (k + 1)).length ≤ B :=
        (bitsOfNat_length_mono (by omega : k + 1 ≤ d)).trans hdB
      have h1_len : (bitsOfNat 1).length ≤ B := by simp [bitsOfNat]; omega
      have hck_len : (bitsOfNat (if k + 1 < d then 1 else 0)).length ≤ B := by
        split_ifs <;> simp [bitsOfNat]; omega
      refine ⟨((bd6.setReg h1_len).setReg hk1_len).setReg hck_len,
        by simp [RAMState.setReg, show rK ≠ rCondK by decide],
        by simp [RAMState.setReg, show rD ≠ rCondK by decide, show rD ≠ rK by decide, hu6_pres rD (by decide) (by decide), urD],
        by simp [RAMState.setReg, show rI ≠ rCondK by decide, show rI ≠ rK by decide, hu6_pres rI (by decide) (by decide), urI],
        by simp [RAMState.setReg, show rJ ≠ rCondK by decide, show rJ ≠ rK by decide, hu6_pres rJ (by decide) (by decide), urJ],
        by simp [RAMState.setReg, show rCondI ≠ rCondK by decide, show rCondI ≠ rK by decide, hu6_pres rCondI (by decide) (by decide), urCI],
        by simp [RAMState.setReg],
        by simp [RAMState.setReg, show rAcc ≠ rCondK by decide, show rAcc ≠ rK by decide, hacc6, finPrefixSum, hk, f],
        fun r hr => by
          have h1 : r ≠ rCondK := fun h => by subst h; simp [rCondK] at hr
          have h2 : r ≠ rK := fun h => by subst h; simp [rK] at hr
          have h3 : r ≠ rAddr := fun h => by subst h; simp [rAddr] at hr
          simp [RAMState.setReg, h1, h2, hu6_pres r (by omega) h3, ulow r hr],
        by simp [RAMState.setReg, hm6, hm5, u4, hm3, u2, hm1, umem],
        by simp [RAMState.setReg, hi6, hi5, u4, hi3, u2, hi1, uinp],
        by simp [RAMState.setReg, ho6, ho5, u4, ho3, u2, ho1, uout]⟩)
    (fun u hU => ⟨hU.1, by simp [hU.2.2.2.2.2.2.1]⟩)
    bd0 (by simp [t0, RAMState.setReg, show rD ≠ rAcc by decide, tD])
    ⟨(bd0.setReg (by simp [bitsOfNat])).setReg (by split_ifs <;> simp [bitsOfNat]; omega),
      by simp [RAMState.setReg, show rK ≠ rCondK by decide],
      by simp [t0, RAMState.setReg, show rD ≠ rCondK by decide, show rD ≠ rK by decide, show rD ≠ rAcc by decide, tD],
      by simp [t0, RAMState.setReg, show rI ≠ rCondK by decide, show rI ≠ rK by decide, show rI ≠ rAcc by decide, tI],
      by simp [t0, RAMState.setReg, show rJ ≠ rCondK by decide, show rJ ≠ rK by decide, show rJ ≠ rAcc by decide, tJ],
      by simp [t0, RAMState.setReg, show rCondI ≠ rCondK by decide, show rCondI ≠ rK by decide, show rCondI ≠ rAcc by decide],
      by simp [RAMState.setReg],
      by simp [t0, RAMState.setReg, show rAcc ≠ rCondK by decide, show rAcc ≠ rK by decide, finPrefixSum],
      fun r hr => by
        have h1 : r ≠ rCondK := fun h => by subst h; simp [rCondK] at hr
        have h2 : r ≠ rK := fun h => by subst h; simp [rK] at hr
        have h3 : r ≠ rAcc := fun h => by subst h; simp [rAcc] at hr
        simp [t0, RAMState.setReg, h1, h2, h3],
      rfl, rfl, rfl⟩
  obtain ⟨t1, hI1, hp1⟩ := hk_loop
  obtain ⟨bd1, _, trD1, trI1, trJ1, trCI1, _, trAcc1, tlow1, tm1, ti1, to1⟩ := hI1
  rw [finPrefixSum_eq_sum] at trAcc1
  have hsum_tot_bd : 2 * (∑ k : Fin d, f k).natAbs + 1 < 2 ^ B := by
    have h1 := finPrefixSum_natAbs_le hfV d le_rfl
    rw [finPrefixSum_eq_sum] at h1
    omega
  obtain ⟨t2, hp2, bd2, hacc2, hlow2, hm2, hi2, ho2⟩ :=
    progZDiv2Pow_execIn rAcc rPow rAcc (by decide) (by decide) (by decide) bd1 hB
      trAcc1 (by rw [tlow1 rPow (by decide), tPow]) hsum_tot_bd
  obtain ⟨t3, hp3, bd3, ha3, hr3, hm3, hi3, ho3⟩ :=
    progCellAddr_execIn rBaseOut rI rJ (by decide) (by decide) (by decide) bd2
      (by rw [hlow2 rD (by decide) (by decide), trD1])
      (by rw [hlow2 rBaseOut (by decide) (by decide), tlow1 rBaseOut (by decide), tBO])
      (by rw [hlow2 rI (by decide) (by decide), trI1])
      (by rw [hlow2 rJ (by decide) (by decide), trJ1]) i.isLt j.isLt hOB
  have hlt_O := cell_addr_lt (base := baseOut) i.isLt j.isLt
  have ht3_acc : t3.regs rAcc = encInt (intMatMul L A B_mat i j) := by
    rw [hr3 rAcc (by decide), hacc2]; rfl
  let t4 := { t3 with mem := memWrite t3.mem (baseOut + i.val * d + j.val) (encInt (intMatMul L A B_mat i j)) }
  have hp4 : (RAMProg.storeArr rAddr rAcc).ExecIn t3 t4 1 B M := by
    have h := execIn_storeArr (addr := rAddr) (val := rAcc) bd3 (by rw [ha3]; omega)
    rwa [ha3, ht3_acc] at h
  refine ⟨t4, (hp0.seq (hp1.seq (hp2.seq (hp3.seq hp4)))).mono (by omega) le_rfl le_rfl,
    (hp4.choose_spec.2.invariants).2.1,
    by simp [t4, memRead_memWrite],
    fun addr hne => by simp [t4, memRead_memWrite, hne, hm3, hm2, tm1],
    fun r hr => by
      have h1 : r ≠ rAddr := fun h => by subst h; simp [rAddr] at hr
      have h2 : r ≠ rAcc := fun h => by subst h; simp [rAcc] at hr
      simp [t4, hr3 r h1, hlow2 r (by omega) h2, tlow1 r hr],
    by simp [t4, hr3 rI (by decide), hlow2 rI (by decide) (by decide), trI1],
    by simp [t4, hr3 rJ (by decide), hlow2 rJ (by decide) (by decide), trJ1],
    by simp [t4, hr3 rCondI (by decide), hlow2 rCondI (by decide) (by decide), trCI1],
    by simp [t4, hi3, hi2, ti1],
    by simp [t4, ho3, ho2, to1]⟩

/-- Verified matrix trace (`progMatTrace_execIn`): computes `rAcc := encInt (intMatTrace A)` in
    `O(d)` steps without modifying memory. -/
theorem progMatTrace_execIn {d baseA V B M : ℕ} {A : IntMat d} {s : RAMState 28}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rD = d) (hBA : s.regs rBaseA = baseA)
    (hA : MatAt s.mem baseA d A) (hAB : baseA + d * d < 2 ^ B)
    (hAV : ∀ i : Fin d, (A i i).natAbs ≤ V) (hvalB : 2 * (d * V) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      progMatTrace.ExecIn s s' (d * 26 + 4) B M ∧
      s'.Bounded B M ∧
      s'.regs rAcc = encInt (intMatTrace A) ∧
      (∀ r : MatReg, r.val < 8 → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  let f : Fin d → ℤ := fun i => A i i
  let s0 := s.setReg rAcc 0
  have hp0 : (RAMProg.setConst rAcc 0).ExecIn s s0 1 B M := execIn_setConst hs_bd (by simp [bitsOfNat])
  have bd0 : s0.Bounded B M := hs_bd.setReg (by simp [bitsOfNat])
  let Inv : ℕ → RAMState 28 → Prop := fun i u =>
    u.Bounded B M ∧ u.regs rI = i ∧ u.regs rD = d ∧
    u.regs rCondI = (if i < d then 1 else 0) ∧
    u.regs rAcc = encInt (finPrefixSum f i) ∧
    (∀ r : MatReg, r.val < 8 → u.regs r = s.regs r) ∧
    u.mem = s.mem ∧ u.inp = s.inp ∧ u.out = s.out
  have hloop := forLoop_execIn rI rD rCondI (by decide) (by decide) (by decide)
    (seqList [progCellAddr rBaseA rI rI, .loadArr rAddr rValA, progZAdd rAcc rValA rAcc])
    d 22 B M (by omega) hdB Inv
    (by
      intro i hi u hU
      obtain ⟨ubd, urI, urD, urCI, urAcc, ulow, umem, uinp, uout⟩ := hU
      have urCI1 : u.regs rCondI = 1 := by simp [urCI, hi]
      refine ⟨ubd, urI, urD, urCI1, ?_⟩
      obtain ⟨u1, hu1, bd1, ha1, hr1, hm1, hi1, ho1⟩ :=
        progCellAddr_execIn rBaseA rI rI (by decide) (by decide) (by decide) ubd urD
          (by rw [ulow rBaseA (by decide), hBA]) urI urI hi hi hAB
      let u2 := u1.setReg rValA (encInt (A ⟨i, hi⟩ ⟨i, hi⟩))
      have hu2 : (RAMProg.loadArr rAddr rValA).ExecIn u1 u2 1 B M := by
        have h := execIn_loadArr (addr := rAddr) (dst := rValA) bd1
        rwa [ha1, hm1, umem, hA ⟨i, hi⟩ ⟨i, hi⟩] at h
      have bd2 : u2.Bounded B M := (hu2.choose_spec.2.invariants).2.1
      have hsum_bd : 2 * ((finPrefixSum f i).natAbs + (f ⟨i, hi⟩).natAbs) + 1 < 2 ^ B := by
        have h1 : (finPrefixSum f i).natAbs + (f ⟨i, hi⟩).natAbs ≤ d * V := by
          calc (finPrefixSum f i).natAbs + (f ⟨i, hi⟩).natAbs
              ≤ i * V + V := Nat.add_le_add (finPrefixSum_natAbs_le hAV i (by omega)) (hAV ⟨i, hi⟩)
            _ = (i + 1) * V := by ring
            _ ≤ d * V := Nat.mul_le_mul_right V hi
        omega
      obtain ⟨u3, hu3, bd3, hacc3, hlow3, hm3, hi3, ho3⟩ :=
        progZAdd_execIn rAcc rValA rAcc (by decide) (by decide) (by decide) bd2 hB
          (by simp [u2, RAMState.setReg, show rAcc ≠ rValA by decide, hr1 rAcc (by decide), urAcc])
          (by simp [u2, RAMState.setReg]; rfl) hsum_bd
      have hu3_pres : ∀ r : MatReg, r.val < 15 → r ≠ rAddr → u3.regs r = u.regs r := by
        intro r hr hna
        have h1 : r ≠ rAcc := fun h => by subst h; simp [rAcc] at hr
        have h2 : r ≠ rValA := fun h => by subst h; simp [rValA] at hr
        rw [hlow3 r (by omega) h1]; simp [u2, RAMState.setReg, h2, hr1 r hna]
      refine ⟨u3, (hu1.seq (hu2.seq hu3)).mono (by omega) le_rfl le_rfl, bd3,
        by rw [hu3_pres rI (by decide) (by decide), urI],
        by rw [hu3_pres rD (by decide) (by decide), urD], ?_⟩
      have hi1_len : (bitsOfNat (i + 1)).length ≤ B := (bitsOfNat_length_mono (by omega : i + 1 ≤ d)).trans hdB
      have h1_len : (bitsOfNat 1).length ≤ B := by simp [bitsOfNat]; omega
      have hci_len : (bitsOfNat (if i + 1 < d then 1 else 0)).length ≤ B := by
        split_ifs <;> simp [bitsOfNat]; omega
      refine ⟨((bd3.setReg h1_len).setReg hi1_len).setReg hci_len,
        by simp [RAMState.setReg, show rI ≠ rCondI by decide],
        by simp [RAMState.setReg, show rD ≠ rCondI by decide, show rD ≠ rI by decide, hu3_pres rD (by decide) (by decide), urD],
        by simp [RAMState.setReg],
        by simp [RAMState.setReg, show rAcc ≠ rCondI by decide, show rAcc ≠ rI by decide, hacc3, finPrefixSum, hi, f],
        fun r hr => by
          have h1 : r ≠ rCondI := fun h => by subst h; simp [rCondI] at hr
          have h2 : r ≠ rI := fun h => by subst h; simp [rI] at hr
          have h3 : r ≠ rAddr := fun h => by subst h; simp [rAddr] at hr
          simp [RAMState.setReg, h1, h2, hu3_pres r (by omega) h3, ulow r hr],
        by simp [RAMState.setReg, hm3, u2, hm1, umem],
        by simp [RAMState.setReg, hi3, u2, hi1, uinp],
        by simp [RAMState.setReg, ho3, u2, ho1, uout]⟩)
    (fun u hU => ⟨hU.1, by simp [hU.2.2.2.1]⟩)
    bd0 (by simp [s0, RAMState.setReg, show rD ≠ rAcc by decide, hD])
    ⟨(bd0.setReg (by simp [bitsOfNat])).setReg (by split_ifs <;> simp [bitsOfNat]; omega),
      by simp [RAMState.setReg, show rI ≠ rCondI by decide],
      by simp [s0, RAMState.setReg, show rD ≠ rCondI by decide, show rD ≠ rI by decide, show rD ≠ rAcc by decide, hD],
      by simp [RAMState.setReg],
      by simp [s0, RAMState.setReg, show rAcc ≠ rCondI by decide, show rAcc ≠ rI by decide, finPrefixSum],
      fun r hr => by
        have h1 : r ≠ rCondI := fun h => by subst h; simp [rCondI] at hr
        have h2 : r ≠ rI := fun h => by subst h; simp [rI] at hr
        have h3 : r ≠ rAcc := fun h => by subst h; simp [rAcc] at hr
        simp [s0, RAMState.setReg, h1, h2, h3],
      rfl, rfl, rfl⟩
  obtain ⟨s', hI', hex⟩ := hloop
  refine ⟨s', (hp0.seq hex).mono (by ring_nf; omega) le_rfl le_rfl, hI'.1, ?_,
    hI'.2.2.2.2.2.1, hI'.2.2.2.2.2.2.1, hI'.2.2.2.2.2.2.2.1, hI'.2.2.2.2.2.2.2.2⟩
  rw [hI'.2.2.2.2.1, finPrefixSum_eq_sum]; rfl

/-- Verified Frobenius inner product (`progMatFrobInner_execIn`): computes
    `rAcc := encInt (intMatFrobInner A B)` in `O(d²)` steps without modifying memory. -/
theorem progMatFrobInner_execIn {d baseA baseB V B M : ℕ} {A B_mat : IntMat d} {s : RAMState 28}
    (hs_bd : s.Bounded B M) (hB : 2 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rD = d) (hBA : s.regs rBaseA = baseA) (hBB : s.regs rBaseB = baseB)
    (hA : MatAt s.mem baseA d A) (hBm : MatAt s.mem baseB d B_mat)
    (hAB : baseA + d * d < 2 ^ B) (hBB_lt : baseB + d * d < 2 ^ B)
    (hAV : ∀ i j : Fin d, (A i j).natAbs ≤ V) (hBV : ∀ i j : Fin d, (B_mat i j).natAbs ≤ V)
    (hvalB : 2 * (d * d * (V * V)) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      progMatFrobInner.ExecIn s s' (d * (d * 42 + 7) + 4) B M ∧
      s'.Bounded B M ∧
      s'.regs rAcc = encInt (intMatFrobInner A B_mat) ∧
      (∀ r : MatReg, r.val < 8 → s'.regs r = s.regs r) ∧
      s'.mem = s.mem ∧ s'.inp = s.inp ∧ s'.out = s.out := by
  let rowEntry : Fin d → Fin d → ℤ := fun i j => A i j * B_mat j i
  let rowSum : Fin d → ℤ := fun i => ∑ j : Fin d, rowEntry i j
  have hreV : ∀ i j : Fin d, (rowEntry i j).natAbs ≤ V * V := fun i j => by
    dsimp only [rowEntry]; rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hAV i j) (hBV j i)
  have hrsV : ∀ i : Fin d, (rowSum i).natAbs ≤ d * (V * V) := fun i => by
    dsimp only [rowSum]; rw [← finPrefixSum_eq_sum]
    exact finPrefixSum_natAbs_le (hreV i) d le_rfl
  let s0 := s.setReg rAcc 0
  have hp0 : (RAMProg.setConst rAcc 0).ExecIn s s0 1 B M := execIn_setConst hs_bd (by simp [bitsOfNat])
  have bd0 : s0.Bounded B M := hs_bd.setReg (by simp [bitsOfNat])
  let InvI : ℕ → RAMState 28 → Prop := fun i u =>
    u.Bounded B M ∧ u.regs rI = i ∧ u.regs rD = d ∧
    u.regs rCondI = (if i < d then 1 else 0) ∧
    u.regs rAcc = encInt (finPrefixSum rowSum i) ∧
    (∀ r : MatReg, r.val < 8 → u.regs r = s.regs r) ∧
    u.mem = s.mem ∧ u.inp = s.inp ∧ u.out = s.out
  have houter := forLoop_execIn rI rD rCondI (by decide) (by decide) (by decide)
    (forLoop rJ rD rCondJ (seqList [
      progCellAddr rBaseA rI rJ, .loadArr rAddr rValA,
      progCellAddr rBaseB rJ rI, .loadArr rAddr rValB,
      progZMul rValA rValB rProd, progZAdd rAcc rProd rAcc]))
    d (d * 42 + 3) B M (by omega) hdB InvI
    (by
      intro i hi u hUI
      obtain ⟨ubd, urI, urD, urCI, urAcc, ulow, umem, uinp, uout⟩ := hUI
      have urCI1 : u.regs rCondI = 1 := by simp [urCI, hi]
      refine ⟨ubd, urI, urD, urCI1, ?_⟩
      let InvJ : ℕ → RAMState 28 → Prop := fun j v =>
        v.Bounded B M ∧ v.regs rJ = j ∧ v.regs rD = d ∧
        v.regs rI = i ∧ v.regs rCondI = 1 ∧
        v.regs rCondJ = (if j < d then 1 else 0) ∧
        v.regs rAcc = encInt (finPrefixSum rowSum i + finPrefixSum (rowEntry ⟨i, hi⟩) j) ∧
        (∀ r : MatReg, r.val < 8 → v.regs r = s.regs r) ∧
        v.mem = s.mem ∧ v.inp = s.inp ∧ v.out = s.out
      have hinner := forLoop_execIn rJ rD rCondJ (by decide) (by decide) (by decide)
        (seqList [
          progCellAddr rBaseA rI rJ, .loadArr rAddr rValA,
          progCellAddr rBaseB rJ rI, .loadArr rAddr rValB,
          progZMul rValA rValB rProd, progZAdd rAcc rProd rAcc])
        d 38 B M (by omega) hdB InvJ
        (by
          intro j hj v hVJ
          obtain ⟨vbd, vrJ, vrD, vrI, vrCI, vrCJ, vrAcc, vlow, vmem, vinp, vout⟩ := hVJ
          have vrCJ1 : v.regs rCondJ = 1 := by simp [vrCJ, hj]
          refine ⟨vbd, vrJ, vrD, vrCJ1, ?_⟩
          obtain ⟨v1, hv1, bd1, ha1, hr1, hm1, hi1, ho1⟩ :=
            progCellAddr_execIn rBaseA rI rJ (by decide) (by decide) (by decide) vbd vrD
              (by rw [vlow rBaseA (by decide), hBA]) vrI vrJ hi hj hAB
          let v2 := v1.setReg rValA (encInt (A ⟨i, hi⟩ ⟨j, hj⟩))
          have hv2 : (RAMProg.loadArr rAddr rValA).ExecIn v1 v2 1 B M := by
            have h := execIn_loadArr (addr := rAddr) (dst := rValA) bd1
            rwa [ha1, hm1, vmem, hA ⟨i, hi⟩ ⟨j, hj⟩] at h
          have bd2 : v2.Bounded B M := (hv2.choose_spec.2.invariants).2.1
          obtain ⟨v3, hv3, bd3, ha3, hr3, hm3, hi3, ho3⟩ :=
            progCellAddr_execIn rBaseB rJ rI (by decide) (by decide) (by decide) bd2
              (by simp [v2, RAMState.setReg, show rD ≠ rValA by decide, hr1 rD (by decide), vrD])
              (by simp [v2, RAMState.setReg, show rBaseB ≠ rValA by decide, hr1 rBaseB (by decide), vlow rBaseB (by decide), hBB])
              (by simp [v2, RAMState.setReg, show rJ ≠ rValA by decide, hr1 rJ (by decide), vrJ])
              (by simp [v2, RAMState.setReg, show rI ≠ rValA by decide, hr1 rI (by decide), vrI]) hj hi hBB_lt
          let v4 := v3.setReg rValB (encInt (B_mat ⟨j, hj⟩ ⟨i, hi⟩))
          have hv4 : (RAMProg.loadArr rAddr rValB).ExecIn v3 v4 1 B M := by
            have h := execIn_loadArr (addr := rAddr) (dst := rValB) bd3
            rwa [ha3, hm3, show v2.mem = v.mem from hm1, vmem, hBm ⟨j, hj⟩ ⟨i, hi⟩] at h
          have bd4 : v4.Bounded B M := (hv4.choose_spec.2.invariants).2.1
          have hv4_pres : ∀ r : MatReg, r.val < 15 → r ≠ rAddr → v4.regs r = v.regs r := by
            intro r hr hna
            have h1 : r ≠ rValB := fun h => by subst h; simp [rValB] at hr
            have h2 : r ≠ rValA := fun h => by subst h; simp [rValA] at hr
            simp [v4, RAMState.setReg, h1, hr3 r hna, v2, h2, hr1 r hna]
          have hv4A : v4.regs rValA = encInt (A ⟨i, hi⟩ ⟨j, hj⟩) := by
            simp [v4, RAMState.setReg, show rValA ≠ rValB by decide, hr3 rValA (by decide), v2]
          have hv4B : v4.regs rValB = encInt (B_mat ⟨j, hj⟩ ⟨i, hi⟩) := by simp [v4, RAMState.setReg]
          have hmulB : 2 * ((A ⟨i, hi⟩ ⟨j, hj⟩).natAbs * (B_mat ⟨j, hj⟩ ⟨i, hi⟩).natAbs) + 1 < 2 ^ B := by
            have h1 : (A ⟨i, hi⟩ ⟨j, hj⟩).natAbs * (B_mat ⟨j, hj⟩ ⟨i, hi⟩).natAbs ≤ V * V :=
              Nat.mul_le_mul (hAV ⟨i, hi⟩ ⟨j, hj⟩) (hBV ⟨j, hj⟩ ⟨i, hi⟩)
            have hdd : 1 ≤ d * d := Nat.mul_pos (by omega) (by omega)
            have h2 : V * V ≤ d * d * (V * V) := Nat.le_mul_of_pos_left (V * V) hdd
            omega
          obtain ⟨v5, hv5, bd5, hprod5, hlow5, hm5, hi5, ho5⟩ :=
            progZMul_execIn rValA rValB rProd (by decide) (by decide) (by decide) bd4 hB hv4A hv4B hmulB
          have hacc5 : v5.regs rAcc = encInt (finPrefixSum rowSum i + finPrefixSum (rowEntry ⟨i, hi⟩) j) := by
            rw [hlow5 rAcc (by decide) (by decide)]
            simp [v4, RAMState.setReg, show rAcc ≠ rValB by decide, hr3 rAcc (by decide),
              v2, show rAcc ≠ rValA by decide, hr1 rAcc (by decide), vrAcc]
          have hsum_bd : 2 * ((finPrefixSum rowSum i + finPrefixSum (rowEntry ⟨i, hi⟩) j).natAbs +
              (rowEntry ⟨i, hi⟩ ⟨j, hj⟩).natAbs) + 1 < 2 ^ B := by
            have h1 : (finPrefixSum rowSum i).natAbs ≤ i * (d * (V * V)) :=
              finPrefixSum_natAbs_le hrsV i (by omega)
            have h2 : (finPrefixSum (rowEntry ⟨i, hi⟩) j).natAbs ≤ j * (V * V) :=
              finPrefixSum_natAbs_le (hreV ⟨i, hi⟩) j (by omega)
            have h3 := hreV ⟨i, hi⟩ ⟨j, hj⟩
            have h4 := Int.natAbs_add_le (finPrefixSum rowSum i) (finPrefixSum (rowEntry ⟨i, hi⟩) j)
            have hij : i * d + (j + 1) ≤ d * d := by
              calc i * d + (j + 1) ≤ i * d + d := Nat.add_le_add_left hj (i * d)
                _ = (i + 1) * d := by ring
                _ ≤ d * d := Nat.mul_le_mul_right d hi
            have htot : i * (d * (V * V)) + j * (V * V) + V * V ≤ d * d * (V * V) := by
              have heq : i * (d * (V * V)) + j * (V * V) + V * V = (i * d + (j + 1)) * (V * V) := by ring
              rw [heq]; exact Nat.mul_le_mul_right (V * V) hij
            omega
          obtain ⟨v6, hv6, bd6, hacc6, hlow6, hm6, hi6, ho6⟩ :=
            progZAdd_execIn rAcc rProd rAcc (by decide) (by decide) (by decide) bd5 hB hacc5 hprod5 hsum_bd
          have hv6_pres : ∀ r : MatReg, r.val < 15 → r ≠ rAddr → v6.regs r = v.regs r := by
            intro r hr hna
            have h1 : r ≠ rAcc := fun h => by subst h; simp [rAcc] at hr
            have h2 : r ≠ rProd := fun h => by subst h; simp [rProd] at hr
            rw [hlow6 r (by omega) h1, hlow5 r (by omega) h2, hv4_pres r hr hna]
          refine ⟨v6, (hv1.seq (hv2.seq (hv3.seq (hv4.seq (hv5.seq hv6))))).mono (by omega) le_rfl le_rfl,
            bd6, by rw [hv6_pres rJ (by decide) (by decide), vrJ],
            by rw [hv6_pres rD (by decide) (by decide), vrD], ?_⟩
          have hj1_len : (bitsOfNat (j + 1)).length ≤ B := (bitsOfNat_length_mono (by omega : j + 1 ≤ d)).trans hdB
          have h1_len : (bitsOfNat 1).length ≤ B := by simp [bitsOfNat]; omega
          have hcj_len : (bitsOfNat (if j + 1 < d then 1 else 0)).length ≤ B := by
            split_ifs <;> simp [bitsOfNat]; omega
          refine ⟨((bd6.setReg h1_len).setReg hj1_len).setReg hcj_len,
            by simp [RAMState.setReg, show rJ ≠ rCondJ by decide],
            by simp [RAMState.setReg, show rD ≠ rCondJ by decide, show rD ≠ rJ by decide, hv6_pres rD (by decide) (by decide), vrD],
            by simp [RAMState.setReg, show rI ≠ rCondJ by decide, show rI ≠ rJ by decide, hv6_pres rI (by decide) (by decide), vrI],
            by simp [RAMState.setReg, show rCondI ≠ rCondJ by decide, show rCondI ≠ rJ by decide, hv6_pres rCondI (by decide) (by decide), vrCI],
            by simp [RAMState.setReg],
            by
              simp [hacc6, finPrefixSum, hj, rowEntry]
              congr 1; ring,
            fun r hr => by
              have h1 : r ≠ rCondJ := fun h => by subst h; simp [rCondJ] at hr
              have h2 : r ≠ rJ := fun h => by subst h; simp [rJ] at hr
              have h3 : r ≠ rAddr := fun h => by subst h; simp [rAddr] at hr
              simp [RAMState.setReg, h1, h2, hv6_pres r (by omega) h3, vlow r hr],
            by simp [RAMState.setReg, hm6, hm5, v4, hm3, v2, hm1, vmem],
            by simp [RAMState.setReg, hi6, hi5, v4, hi3, v2, hi1, vinp],
            by simp [RAMState.setReg, ho6, ho5, v4, ho3, v2, ho1, vout]⟩)
        (fun v hVJ => ⟨hVJ.1, by simp [hVJ.2.2.2.2.2.1]⟩)
        ubd urD
        ⟨(ubd.setReg (by simp [bitsOfNat])).setReg (by split_ifs <;> simp [bitsOfNat]; omega),
          by simp [RAMState.setReg, show rJ ≠ rCondJ by decide],
          by simp [RAMState.setReg, show rD ≠ rCondJ by decide, show rD ≠ rJ by decide, urD],
          by simp [RAMState.setReg, show rI ≠ rCondJ by decide, show rI ≠ rJ by decide, urI],
          by simp [RAMState.setReg, show rCondI ≠ rCondJ by decide, show rCondI ≠ rJ by decide, urCI1],
          by simp [RAMState.setReg],
          by simp [RAMState.setReg, show rAcc ≠ rCondJ by decide, show rAcc ≠ rJ by decide, urAcc, finPrefixSum],
          fun r hr => by
            have h1 : r ≠ rCondJ := fun h => by subst h; simp [rCondJ] at hr
            have h2 : r ≠ rJ := fun h => by subst h; simp [rJ] at hr
            simp [RAMState.setReg, h1, h2, ulow r hr],
          umem, uinp, uout⟩
      obtain ⟨vEnd, hVEnd, hvEnd_ex⟩ := hinner
      obtain ⟨vbd, _, vrD, vrI, _, _, vrAcc, vlow, vmem, vinp, vout⟩ := hVEnd
      refine ⟨vEnd, hvEnd_ex, vbd, vrI, vrD, ?_⟩
      have hi1_len : (bitsOfNat (i + 1)).length ≤ B := (bitsOfNat_length_mono (by omega : i + 1 ≤ d)).trans hdB
      have h1_len : (bitsOfNat 1).length ≤ B := by simp [bitsOfNat]; omega
      have hci_len : (bitsOfNat (if i + 1 < d then 1 else 0)).length ≤ B := by
        split_ifs <;> simp [bitsOfNat]; omega
      refine ⟨((vbd.setReg h1_len).setReg hi1_len).setReg hci_len,
        by simp [RAMState.setReg, show rI ≠ rCondI by decide],
        by simp [RAMState.setReg, show rD ≠ rCondI by decide, show rD ≠ rI by decide, vrD],
        by simp [RAMState.setReg],
        by simp [vrAcc, finPrefixSum_eq_sum, finPrefixSum, hi, rowSum],
        fun r hr => by
          have h1 : r ≠ rCondI := fun h => by subst h; simp [rCondI] at hr
          have h2 : r ≠ rI := fun h => by subst h; simp [rI] at hr
          simp [RAMState.setReg, h1, h2, vlow r hr],
        vmem, vinp, vout⟩)
    (fun u hUI => ⟨hUI.1, by simp [hUI.2.2.2.1]⟩)
    bd0 (by simp [s0, RAMState.setReg, show rD ≠ rAcc by decide, hD])
    ⟨(bd0.setReg (by simp [bitsOfNat])).setReg (by split_ifs <;> simp [bitsOfNat]; omega),
      by simp [RAMState.setReg, show rI ≠ rCondI by decide],
      by simp [s0, RAMState.setReg, show rD ≠ rCondI by decide, show rD ≠ rI by decide, show rD ≠ rAcc by decide, hD],
      by simp [RAMState.setReg],
      by simp [s0, RAMState.setReg, show rAcc ≠ rCondI by decide, show rAcc ≠ rI by decide, finPrefixSum],
      fun r hr => by
        have h1 : r ≠ rCondI := fun h => by subst h; simp [rCondI] at hr
        have h2 : r ≠ rI := fun h => by subst h; simp [rI] at hr
        have h3 : r ≠ rAcc := fun h => by subst h; simp [rAcc] at hr
        simp [s0, RAMState.setReg, h1, h2, h3],
      rfl, rfl, rfl⟩
  obtain ⟨s', hI', hex⟩ := houter
  refine ⟨s', (hp0.seq hex).mono (by ring_nf; omega) le_rfl le_rfl, hI'.1, ?_,
    hI'.2.2.2.2.2.1, hI'.2.2.2.2.2.2.1, hI'.2.2.2.2.2.2.2.1, hI'.2.2.2.2.2.2.2.2⟩
  rw [hI'.2.2.2.2.1, finPrefixSum_eq_sum]; rfl

/-! ### 6.6. Verified High-Level Newton–Schulz & Inverse Square Root `RAMProg 28` Drivers -/

/-- Single Newton–Schulz step `Out := nsStep L X` (reading `X` from `rBaseA`, using `rBaseT1, rBaseT2`
    as disjoint `d²`-cell scratch matrices, `rPow = 2^L`) in `O(d³)` RAM steps. -/
def progNSStep : RAMProg 28 :=
  seqList [
    seqList [.copy rBaseOut rBaseB, .copy rBaseT1 rBaseOut, .copy rBaseB rBaseT1, .copy rBaseA rBaseB],
    progMatMul,
    seqList [.setConst rZ0 6, .mul rZ0 rPow rScale, .copy rBaseOut rBaseB, .copy rBaseT2 rBaseOut],
    progMatScalar,
    seqList [.copy rBaseA rScale, .copy rBaseT2 rBaseA, .copy rBaseT1 rBaseOut],
    progMatSub,
    seqList [.copy rScale rBaseA, .copy rBaseB rBaseT1, .copy rBaseOut rBaseB, .copy rBaseT1 rBaseOut],
    progMatMul,
    seqList [.copy rBaseA rScale, .copy rBaseT1 rBaseA, .copy rBaseB rBaseOut],
    progMatSymDiv4,
    .copy rScale rBaseA
  ]

/-- Verified single Newton–Schulz step `progNSStep_execIn`:
    computes `Out := nsStep L X` in `O(d³)` steps, leaving `A` and all memory outside
    `Out ∪ T1 ∪ T2` untouched, and preserving `rD, rPow, rBaseA, rBaseOut, rBaseT1, rBaseT2`! -/
theorem progNSStep_execIn {d baseA baseOut baseT1 baseT2 L V B M : ℕ} {X : IntMat d}
    {s : RAMState 28}
    (hd : 1 ≤ d) (hs_bd : s.Bounded B M) (hB : 3 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rD = d) (hPow : s.regs rPow = 2 ^ L)
    (hBA : s.regs rBaseA = baseA) (hBO : s.regs rBaseOut = baseOut)
    (hBT1 : s.regs rBaseT1 = baseT1) (hBT2 : s.regs rBaseT2 = baseT2)
    -- Pairwise disjointness of the 4 matrix buffers `A, Out, T1, T2`:
    (hd_AO : baseA + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseA)
    (hd_AT1 : baseA + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseA)
    (hd_AT2 : baseA + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseA)
    (hd_OT1 : baseOut + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseOut)
    (hd_OT2 : baseOut + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseOut)
    (hd_T12 : baseT1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseT1)
    -- Memory bounds:
    (hAB : baseA + d * d < 2 ^ B) (hOB : baseOut + d * d < 2 ^ B)
    (hT1B : baseT1 + d * d < 2 ^ B) (hT2B : baseT2 + d * d < 2 ^ B)
    (hOM : baseOut + d * d ≤ M) (hT1M : baseT1 + d * d ≤ M) (hT2M : baseT2 + d * d ≤ M)
    (hX : MatAt s.mem baseA d X)
    (hXV : ∀ i j : Fin d, (X i j).natAbs ≤ V)
    (h2L_le_V : 2 ^ L ≤ V)
    (hV_bound : 4 * (d * ((3 * V + d * V * V) * (3 * V + d * V * V))) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      progNSStep.ExecIn s s' (2 * (d * (d * (d * 42 + 20) + 7) + 3) +
        d * (d * 93 + 21) + 28) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseA d X ∧
      MatAt s'.mem baseOut d (nsStep L X) ∧
      (∀ addr : ℕ,
        (addr < baseOut ∨ baseOut + d * d ≤ addr) →
        (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
        (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
        memRead s'.mem addr = memRead s.mem addr) ∧
      s'.regs rD = d ∧ s'.regs rPow = 2 ^ L ∧
      s'.regs rBaseA = baseA ∧ s'.regs rBaseOut = baseOut ∧
      s'.regs rBaseT1 = baseT1 ∧ s'.regs rBaseT2 = baseT2 ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  have h6_len : (bitsOfNat 6).length ≤ B := bitsLen_of_lt (by
    have : 8 ≤ 2 ^ B := by calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  have hdiv_le : ∀ z : ℤ, (Int.tdiv z ((2 : ℤ) ^ L)).natAbs ≤ z.natAbs := fun z => by
    cases z with
    | ofNat n =>
        have h2 : ((2 : ℤ) ^ L) = Int.ofNat (2 ^ L) := rfl
        rw [h2]; exact Nat.div_le_self n (2 ^ L)
    | negSucc n =>
        have h2 : ((2 : ℤ) ^ L) = Int.ofNat (2 ^ L) := rfl
        have h3 : Int.tdiv (Int.negSucc n) (Int.ofNat (2 ^ L)) = -Int.ofNat ((n + 1) / 2 ^ L) := rfl
        rw [h2, h3, Int.natAbs_neg]
        exact Nat.div_le_self (n + 1) (2 ^ L)
  set Y := intMatMul L X X
  set W := intMatSub (intMatScalar d (3 * (2 : ℤ) ^ L)) Y
  set Z := intMatMul L X W
  have hd_le_Y : ∀ i j : Fin d, (Y i j).natAbs ≤ d * (V * V) := fun i j => by
    refine (hdiv_le _).trans ?_
    rw [← finPrefixSum_eq_sum]
    exact finPrefixSum_natAbs_le (fun k => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hXV i k) (hXV k j)) d le_rfl
  have hWV : ∀ i j : Fin d, (W i j).natAbs ≤ 3 * V + d * V * V := fun i j => by
    dsimp only [W, intMatSub, intMatScalar]
    have h1 := Int.natAbs_sub_le (if i = j then 3 * (2 : ℤ) ^ L else 0) (Y i j)
    have h2 : (if i = j then 3 * (2 : ℤ) ^ L else 0).natAbs ≤ 3 * V := by
      split_ifs
      · have : (3 * (2 : ℤ) ^ L).natAbs = 3 * 2 ^ L := by
          rw [Int.natAbs_mul, Int.natAbs_pow]; norm_num
        omega
      · simp
    have h3 := hd_le_Y i j
    have h4 : d * (V * V) = d * V * V := by ring
    omega
  have hXV' : ∀ i j : Fin d, (X i j).natAbs ≤ 3 * V + d * V * V := fun i j =>
    (hXV i j).trans (by omega)
  have hZV : ∀ i j : Fin d, (Z i j).natAbs ≤ d * ((3 * V + d * V * V) * (3 * V + d * V * V)) :=
    fun i j => by
      refine (hdiv_le _).trans ?_
      rw [← finPrefixSum_eq_sum]
      exact finPrefixSum_natAbs_le (fun k => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hXV' i k) (hWV k j)) d le_rfl
  -- Step 1: `T1 := X * X`
  let u1 := s.setReg rBaseB (s.regs rBaseOut)
  let u2 := u1.setReg rBaseOut (u1.regs rBaseT1)
  let u3 := u2.setReg rBaseT1 (u2.regs rBaseB)
  let u4 := u3.setReg rBaseB (u3.regs rBaseA)
  have hu14 : (seqList [.copy rBaseOut rBaseB, .copy rBaseT1 rBaseOut,
      .copy rBaseB rBaseT1, .copy rBaseA rBaseB]).ExecIn s u4 4 B M := by
    have p1 := execIn_copy (src := rBaseOut) (dst := rBaseB) hs_bd
    have p2 := execIn_copy (src := rBaseT1) (dst := rBaseOut) (p1.choose_spec.2.invariants).2.1
    have p3 := execIn_copy (src := rBaseB) (dst := rBaseT1) (p2.choose_spec.2.invariants).2.1
    have p4 := execIn_copy (src := rBaseA) (dst := rBaseB) (p3.choose_spec.2.invariants).2.1
    exact (p1.seq (p2.seq (p3.seq p4))).mono (by omega) le_rfl le_rfl
  have bdu4 : u4.Bounded B M := (hu14.choose_spec.2.invariants).2.1
  have hu4D : u4.regs rD = d := by simp [u4, u3, u2, u1, hD]
  have hu4P : u4.regs rPow = 2 ^ L := by simp [u4, u3, u2, u1, hPow]
  have hu4A : u4.regs rBaseA = baseA := by simp [u4, u3, u2, u1, hBA]
  have hu4B : u4.regs rBaseB = baseA := by simp [u4, u3, u2, u1, hBA]
  have hu4O : u4.regs rBaseOut = baseT1 := by simp [u4, u3, u2, u1, hBT1]
  have hu4T1 : u4.regs rBaseT1 = baseOut := by simp [u4, u3, u2, u1, hBO]
  have hu4T2 : u4.regs rBaseT2 = baseT2 := by simp [u4, u3, u2, u1, hBT2]
  have hmul1_V : 2 * (d * (V * V)) + 1 < 2 ^ B := by
    have h1 : V ≤ 3 * V + d * V * V := by omega
    have h2 : V * V ≤ (3 * V + d * V * V) * (3 * V + d * V * V) := Nat.mul_le_mul h1 h1
    have h3 : d * (V * V) ≤ d * ((3 * V + d * V * V) * (3 * V + d * V * V)) := Nat.mul_le_mul_left d h2
    omega
  obtain ⟨m1, hm1_ex, bdm1, hm1_Y, hm1_ag, hm1_low, hm1_in, hm1_out⟩ :=
    progMatMul_execIn (A := X) (B_mat := X) bdu4 (by omega) hdB hu4D hu4P hu4A hu4B hu4O
      hd_AT1 hd_AT1 hX hX hAB hAB hT1B hT1M hXV hXV hmul1_V
  -- Step 2: `T2 := (3 * 2^L) * I`
  have h62L_lt : 6 * 2 ^ L < 2 ^ B := by
    have hV1 : 1 ≤ V := le_trans Nat.one_le_two_pow h2L_le_V
    have hle1 : 3 * V ≤ 3 * V + d * V * V := Nat.le_add_right _ _
    have hle2 : 6 * 2 ^ L ≤ 6 * V := Nat.mul_le_mul_left 6 h2L_le_V
    have hle3 : 6 * V ≤ (3 * V) * (3 * V) := by nlinarith
    have hle4 : (3 * V) * (3 * V) ≤ (3 * V + d * V * V) * (3 * V + d * V * V) := Nat.mul_le_mul hle1 hle1
    have hle5 : (3 * V + d * V * V) * (3 * V + d * V * V) ≤
        d * ((3 * V + d * V * V) * (3 * V + d * V * V)) := Nat.le_mul_of_pos_left _ hd
    omega
  have h62L_len : (bitsOfNat (6 * 2 ^ L)).length ≤ B := bitsLen_of_lt h62L_lt
  let v1 := m1.setReg rZ0 6
  let v2 := v1.setReg rScale (6 * 2 ^ L)
  let v3 := v2.setReg rBaseB (v2.regs rBaseOut)
  let v4 := v3.setReg rBaseOut (v3.regs rBaseT2)
  have hv14 : (seqList [.setConst rZ0 6, .mul rZ0 rPow rScale,
      .copy rBaseOut rBaseB, .copy rBaseT2 rBaseOut]).ExecIn m1 v4 4 B M := by
    have p1 := execIn_setConst (dst := rZ0) (val := 6) bdm1 h6_len
    have bd1 : v1.Bounded B M := bdm1.setReg h6_len
    have hv1P : v1.regs rPow = 2 ^ L := by
      simp [v1, RAMState.setReg, show rPow ≠ rZ0 by decide, hm1_low rPow (by decide), hu4P]
    have hv1Z : v1.regs rZ0 = 6 := by simp [v1, RAMState.setReg]
    have p2 : (RAMProg.mul rZ0 rPow rScale).ExecIn v1 v2 1 B M := by
      have h := execIn_mul (a := rZ0) (b := rPow) (dst := rScale) bd1 (by rw [hv1Z, hv1P]; exact h62L_len)
      rwa [hv1Z, hv1P] at h
    have p3 := execIn_copy (src := rBaseOut) (dst := rBaseB) (p2.choose_spec.2.invariants).2.1
    have p4 := execIn_copy (src := rBaseT2) (dst := rBaseOut) (p3.choose_spec.2.invariants).2.1
    exact (p1.seq (p2.seq (p3.seq p4))).mono (by omega) le_rfl le_rfl
  have bdv4 : v4.Bounded B M := (hv14.choose_spec.2.invariants).2.1
  have hv4_sc : v4.regs rScale = encInt (3 * (2 : ℤ) ^ L) := by
    have henc : encInt (3 * (2 : ℤ) ^ L) = 6 * 2 ^ L := by
      unfold encInt
      have hnn : (0 : ℤ) ≤ 3 * (2 : ℤ) ^ L := by positivity
      have hna : (3 * (2 : ℤ) ^ L).natAbs = 3 * 2 ^ L := by
        rw [Int.natAbs_mul, Int.natAbs_pow]; norm_num
      simp only [hnn, ↓reduceIte, hna]; ring
    rw [henc]; simp [v4, v3, v2]
  have hv4D : v4.regs rD = d := by simp [v4, v3, v2, v1, hm1_low rD (by decide), hu4D]
  have hv4O : v4.regs rBaseOut = baseT2 := by
    simp [v4, v3, v2, v1, hm1_low rBaseT2 (by decide), hu4T2]
  obtain ⟨m2, hm2_ex, bdm2, hm2_S, hm2_ag, hm2_low, hm2_in, hm2_out⟩ :=
    progMatScalar_execIn bdv4 (by omega) hdB hv4D hv4O hv4_sc hT2B hT2M
  -- Step 3: `Out := T2 - T1`
  let w1 := m2.setReg rScale (m2.regs rBaseA)
  let w2 := w1.setReg rBaseA (w1.regs rBaseT2)
  let w3 := w2.setReg rBaseOut (w2.regs rBaseT1)
  have hw13 : (seqList [.copy rBaseA rScale, .copy rBaseT2 rBaseA, .copy rBaseT1 rBaseOut]).ExecIn m2 w3 3 B M := by
    have p1 := execIn_copy (src := rBaseA) (dst := rScale) bdm2
    have p2 := execIn_copy (src := rBaseT2) (dst := rBaseA) (p1.choose_spec.2.invariants).2.1
    have p3 := execIn_copy (src := rBaseT1) (dst := rBaseOut) (p2.choose_spec.2.invariants).2.1
    exact (p1.seq (p2.seq p3)).mono (by omega) le_rfl le_rfl
  have bdw3 : w3.Bounded B M := (hw13.choose_spec.2.invariants).2.1
  have hw3D : w3.regs rD = d := by simp [w3, w2, w1, hm2_low rD (by decide), hv4D]
  have hw3A : w3.regs rBaseA = baseT2 := by
    simp [w3, w2, w1, hm2_low rBaseT2 (by decide), v4, v3, v2, v1, hm1_low rBaseT2 (by decide), hu4T2]
  have hw3B : w3.regs rBaseB = baseT1 := by
    simp [w3, w2, w1, hm2_low rBaseB (by decide), v4, v3, v2, v1, hm1_low rBaseOut (by decide), hu4O]
  have hw3O : w3.regs rBaseOut = baseOut := by
    simp [w3, w2, w1, hm2_low rBaseT1 (by decide), v4, v3, v2, v1, hm1_low rBaseT1 (by decide), hu4T1]
  have hm2_Y : MatAt m2.mem baseT1 d Y := matAt_of_agreeOutside hd_T12 hm2_ag hm1_Y
  have hsub_valB : ∀ i j : Fin d, 2 * ((intMatScalar d (3 * (2 : ℤ) ^ L) i j).natAbs + (Y i j).natAbs) + 1 < 2 ^ B := by
    intro i j
    have h1 : (intMatScalar d (3 * (2 : ℤ) ^ L) i j).natAbs ≤ 3 * V := by
      dsimp only [intMatScalar]; split_ifs
      · have : (3 * (2 : ℤ) ^ L).natAbs = 3 * 2 ^ L := by rw [Int.natAbs_mul, Int.natAbs_pow]; norm_num
        omega
      · simp
    have h2 := hd_le_Y i j
    have hV1 : 1 ≤ V := le_trans Nat.one_le_two_pow h2L_le_V
    have h3 : 3 * V + d * (V * V) ≤ d * ((3 * V + d * V * V) * (3 * V + d * V * V)) := by
      have hmul : d * (V * V) = d * V * V := by ring
      set T := 3 * V + d * V * V
      have hT1 : 1 ≤ T := by dsimp only [T]; omega
      have ha : T ≤ T * T := Nat.le_mul_of_pos_right T hT1
      have hb : T * T ≤ d * (T * T) := Nat.le_mul_of_pos_left (T * T) hd
      omega
    omega
  obtain ⟨m3, hm3_ex, bdm3, hm3_W, hm3_ag, hm3_low, hm3_in, hm3_out⟩ :=
    progMatSub_execIn (A := intMatScalar d (3 * (2 : ℤ) ^ L)) (B_mat := Y) bdw3 (by omega) hdB
      hw3D hw3A hw3B hw3O hd_OT2.symm hd_OT1.symm hm2_S hm2_Y hT2B hT1B hOB hOM hsub_valB
  -- Step 4: `T1 := X * W`
  let q1 := m3.setReg rBaseA (m3.regs rScale)
  let q2 := q1.setReg rBaseT1 (q1.regs rBaseB)
  let q3 := q2.setReg rBaseB (q2.regs rBaseOut)
  let q4 := q3.setReg rBaseOut (q3.regs rBaseT1)
  have hq14 : (seqList [.copy rScale rBaseA, .copy rBaseB rBaseT1,
      .copy rBaseOut rBaseB, .copy rBaseT1 rBaseOut]).ExecIn m3 q4 4 B M := by
    have p1 := execIn_copy (src := rScale) (dst := rBaseA) bdm3
    have p2 := execIn_copy (src := rBaseB) (dst := rBaseT1) (p1.choose_spec.2.invariants).2.1
    have p3 := execIn_copy (src := rBaseOut) (dst := rBaseB) (p2.choose_spec.2.invariants).2.1
    have p4 := execIn_copy (src := rBaseT1) (dst := rBaseOut) (p3.choose_spec.2.invariants).2.1
    exact (p1.seq (p2.seq (p3.seq p4))).mono (by omega) le_rfl le_rfl
  have bdq4 : q4.Bounded B M := (hq14.choose_spec.2.invariants).2.1
  have hq4D : q4.regs rD = d := by simp [q4, q3, q2, q1, hm3_low rD (by decide), hw3D]
  have hq4P : q4.regs rPow = 2 ^ L := by
    simp [q4, q3, q2, q1, hm3_low rPow (by decide), w3, w2, w1,
      hm2_low rPow (by decide), v4, v3, v2, v1, hm1_low rPow (by decide), hu4P]
  have hq4A : q4.regs rBaseA = baseA := by
    simp [q4, q3, q2, q1, hm3_low rScale (by decide), w3, w2, w1,
      hm2_low rBaseA (by decide), v4, v3, v2, v1, hm1_low rBaseA (by decide), hu4A]
  have hq4B : q4.regs rBaseB = baseOut := by
    simp [q4, q3, q2, q1, hm3_low rBaseOut (by decide), hw3O]
  have hq4O : q4.regs rBaseOut = baseT1 := by
    simp [q4, q3, q2, q1, hm3_low rBaseB (by decide), hw3B]
  have hm3_X : MatAt m3.mem baseA d X :=
    matAt_of_agreeOutside hd_AO hm3_ag (matAt_of_agreeOutside hd_AT2 hm2_ag (matAt_of_agreeOutside hd_AT1 hm1_ag hX))
  obtain ⟨m4, hm4_ex, bdm4, hm4_Z, hm4_ag, hm4_low, hm4_in, hm4_out⟩ :=
    progMatMul_execIn (A := X) (B_mat := W) (V := 3 * V + d * V * V) bdq4 (by omega) hdB
      hq4D hq4P hq4A hq4B hq4O hd_AT1 hd_OT1 hm3_X hm3_W hAB hOB hT1B hT1M hXV' hWV (by omega)
  -- Step 5: `Out := symDiv4 T1`
  let r1 := m4.setReg rScale (m4.regs rBaseA)
  let r2 := r1.setReg rBaseA (r1.regs rBaseT1)
  let r3 := r2.setReg rBaseOut (r2.regs rBaseB)
  have hr13 : (seqList [.copy rBaseA rScale, .copy rBaseT1 rBaseA, .copy rBaseB rBaseOut]).ExecIn m4 r3 3 B M := by
    have p1 := execIn_copy (src := rBaseA) (dst := rScale) bdm4
    have p2 := execIn_copy (src := rBaseT1) (dst := rBaseA) (p1.choose_spec.2.invariants).2.1
    have p3 := execIn_copy (src := rBaseB) (dst := rBaseOut) (p2.choose_spec.2.invariants).2.1
    exact (p1.seq (p2.seq p3)).mono (by omega) le_rfl le_rfl
  have bdr3 : r3.Bounded B M := (hr13.choose_spec.2.invariants).2.1
  have hr3D : r3.regs rD = d := by simp [r3, r2, r1, hm4_low rD (by decide), hq4D]
  have hr3A : r3.regs rBaseA = baseT1 := by
    simp [r3, r2, r1, hm4_low rBaseT1 (by decide), q4, q3, q2, q1,
      hm3_low rBaseB (by decide), hw3B]
  have hr3O : r3.regs rBaseOut = baseOut := by
    simp [r3, r2, r1, hm4_low rBaseB (by decide), hq4B]
  have hsym_valB : ∀ i j : Fin d, 2 * ((Z i j).natAbs + (Z j i).natAbs) + 1 < 2 ^ B := by
    intro i j; have h1 := hZV i j; have h2 := hZV j i; omega
  obtain ⟨m5, hm5_ex, bdm5, hm5_Out, hm5_ag, hm5_low, hm5_in, hm5_out⟩ :=
    progMatSymDiv4_execIn (A := Z) bdr3 hB hdB hr3D hr3A hr3O hd_OT1.symm hm4_Z hT1B hOB hOM hsym_valB
  -- Step 6: restore `rBaseA := A`
  let s' := m5.setReg rBaseA (m5.regs rScale)
  have hrest : (RAMProg.copy rScale rBaseA).ExecIn m5 s' 1 B M := execIn_copy bdm5
  have hs'_X : MatAt s'.mem baseA d X :=
    matAt_of_agreeOutside hd_AO hm5_ag (matAt_of_agreeOutside hd_AT1 hm4_ag hm3_X)
  have hs'_ag : ∀ addr : ℕ,
      (addr < baseOut ∨ baseOut + d * d ≤ addr) →
      (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
      (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
      memRead s'.mem addr = memRead s.mem addr := by
    intro addr hO hT1 hT2
    change memRead m5.mem addr = memRead s.mem addr
    rw [hm5_ag addr hO]
    change memRead m4.mem addr = memRead s.mem addr
    rw [hm4_ag addr hT1]
    change memRead m3.mem addr = memRead s.mem addr
    rw [hm3_ag addr hO]
    change memRead m2.mem addr = memRead s.mem addr
    rw [hm2_ag addr hT2]
    change memRead m1.mem addr = memRead s.mem addr
    exact hm1_ag addr hT1
  refine ⟨s', ?_, (hrest.choose_spec.2.invariants).2.1, hs'_X, hm5_Out, hs'_ag,
    by simp [s', hm5_low rD (by decide), hr3D],
    by simp [s', hm5_low rPow (by decide), r3, r2, r1, hm4_low rPow (by decide), hq4P],
    by simp [s', hm5_low rScale (by decide), r3, r2, r1, hm4_low rBaseA (by decide), hq4A],
    by simp [s', hm5_low rBaseOut (by decide), hr3O],
    by simp [s', hm5_low rBaseT1 (by decide), r3, r2, r1, hm4_low rBaseT1 (by decide),
        q4, q3, q2, q1, hm3_low rBaseB (by decide), hw3B],
    by simp [s', hm5_low rBaseT2 (by decide), r3, r2, r1, hm4_low rBaseT2 (by decide),
        q4, q3, q2, q1, hm3_low rBaseT2 (by decide), w3, w2, w1, hm2_low rBaseT2 (by decide),
        v4, v3, v2, v1, hm1_low rBaseT2 (by decide), hu4T2],
    by simp [s', hm5_in, r3, r2, r1, hm4_in, q4, q3, q2, q1, hm3_in, w3, w2, w1,
        hm2_in, v4, v3, v2, v1, hm1_in, u4, u3, u2, u1],
    by simp [s', hm5_out, r3, r2, r1, hm4_out, q4, q3, q2, q1, hm3_out, w3, w2, w1,
        hm2_out, v4, v3, v2, v1, hm1_out, u4, u3, u2, u1]⟩
  -- Assemble step count cleanly
  exact (hu14.seq (hm1_ex.seq (hv14.seq (hm2_ex.seq (hw13.seq (hm3_ex.seq
    (hq14.seq (hm4_ex.seq (hr13.seq (hm5_ex.seq hrest)))))))))).mono
    (by ring_nf; omega) le_rfl le_rfl

/-- Uniform integer entry bound along Newton–Schulz iterates: under the convergence precondition
    of `opNormBound_nsIter`, every intermediate iterate `nsIter L j X₀` (`j ≤ S`) has all entries
    bounded in absolute value by `2 * 2^L`! -/
lemma nsIter_entry_bound {d : ℕ} (L S : ℕ) {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (hA1 : opNormBound A 1) {X₀ : IntMat d} (hX₀_sym : IsSymmIntMat X₀) {e₀ : ℝ}
    (hX₀ : opNormBound (toComplexMat L X₀ - A) e₀)
    (hsmall : (6 : ℝ) ^ S * (e₀ + 3 * (d : ℝ) / (2 : ℝ) ^ L) ≤ 1 / 2) :
    ∀ j ≤ S, ∀ i k : Fin d, (nsIter L j X₀ i k).natAbs ≤ 2 * 2 ^ L := by
  intro j hj i k
  have hj_small : (6 : ℝ) ^ j * (e₀ + 3 * (d : ℝ) / (2 : ℝ) ^ L) ≤ 1 / 2 := by
    have hnn : 0 ≤ e₀ + 3 * (d : ℝ) / (2 : ℝ) ^ L := add_nonneg hX₀.1 (by positivity)
    have hpow : (6 : ℝ) ^ j ≤ (6 : ℝ) ^ S := pow_le_pow_right₀ (by norm_num) hj
    exact (mul_le_mul_of_nonneg_right hpow hnn).trans hsmall
  have hdiff := opNormBound_nsIter L hA hA1 hX₀_sym hX₀ j hj_small
  have hex : opNormBound (hermFun hA (nsScalarIter j)) 1 :=
    hermFun_opNormBound hA zero_le_one fun idx =>
      nsScalarIter_mem_Icc j (eigenvalues_abs_le_of_opNormBound hA hA1 idx)
  have hnorm : opNormBound (toComplexMat L (nsIter L j X₀)) (3 / 2) := by
    rw [(sub_add_cancel (toComplexMat L (nsIter L j X₀)) (hermFun hA (nsScalarIter j))).symm]
    exact opNormBound_mono (opNormBound_add hdiff hex) (by linarith)
  have hna := intMat_entry_natAbs_le_of_opNormBound L hnorm i k
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ L := by positivity
  have hle : ((nsIter L j X₀ i k).natAbs : ℝ) ≤ ((2 * 2 ^ L : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hle

/-- Register embedding `Fin 28 ↪ Fin 31` leaving registers `28, 29, 30` free for dynamic outer loops. -/
def emb28 : Fin 28 → Fin 31 := Fin.castLE (by decide)

@[simp] lemma emb28_val (r : Fin 28) : (emb28 r).val = r.val := rfl

lemma emb28_injective : Function.Injective emb28 := fun _ _ h =>
  Fin.ext (by simpa [emb28] using congrArg Fin.val h)

abbrev rIterIdx : Fin 31 := 28
abbrev rIterBound : Fin 31 := 29
abbrev rIterCond : Fin 31 := 30

/-- Single fixed dynamic `RAMProg 31` for `S`-step Newton–Schulz iteration:
    reads `S` from `rIterBound`, `d` from `emb28 rD`, `2^L` from `emb28 rPow`, `X₀` from `emb28 rBaseA`,
    and computes `nsIter L S X₀` into `emb28 rBaseOut` (updating `emb28 rBaseA` as working copy,
    using `emb28 rBaseT1, emb28 rBaseT2` as scratch) in `O(S * d³)` RAM steps! -/
def progNSIter : RAMProg 31 :=
  .seq (mapRegs emb28 progMatCopy)
    (forLoop rIterIdx rIterBound rIterCond (mapRegs emb28 (seqList [
      progNSStep,
      seqList [.copy rBaseA rBaseB, .copy rBaseOut rBaseA, .copy rBaseB rBaseOut],
      progMatCopy,
      seqList [.copy rBaseA rBaseOut, .copy rBaseB rBaseA]
    ])))

/-- Helper: restrict a `RAMState 31` to `RAMState 28` along `emb28`. -/
def proj28 (s : RAMState 31) : RAMState 28 :=
  { regs := fun r => s.regs (emb28 r), mem := s.mem, inp := s.inp, out := s.out }

lemma liftRegs_proj28 (s : RAMState 31) : liftRegs emb28 s.regs (proj28 s) = s := by
  cases s with
  | mk regs mem inp out =>
      simp only [liftRegs, proj28]
      congr 1; funext r
      by_cases h : ∃ r₁ : Fin 28, emb28 r₁ = r
      · simp only [h, ↓reduceDIte, Classical.choose_spec h]
      · simp only [h, ↓reduceDIte]

lemma proj28_bounded {s : RAMState 31} {B M : ℕ} (h : s.Bounded B M) : (proj28 s).Bounded B M :=
  ⟨fun r => h.1 (emb28 r), h.2.1, h.2.2⟩

/-- **Verified Dynamic Newton–Schulz `RAMProg 31` Theorem (`progNSIter_execIn`)**:
    One single fixed `RAMProg 31` executes `nsIter L S X₀` for ANY `d ≥ 1`, ANY `L`, and ANY
    dynamic iteration count `S` (stored in `rIterBound`) in `O(S * d³)` RAM steps! -/
theorem progNSIter_execIn {d baseA baseOut baseT1 baseT2 L S V B M : ℕ} {X₀ : IntMat d}
    {s : RAMState 31}
    (hd : 1 ≤ d) (hs_bd : s.Bounded B M) (hB : 3 ≤ B)
    (hdB : (bitsOfNat d).length ≤ B) (hSB : (bitsOfNat S).length ≤ B)
    (hD : s.regs (emb28 rD) = d) (hPow : s.regs (emb28 rPow) = 2 ^ L)
    (hBA : s.regs (emb28 rBaseA) = baseA) (hBO : s.regs (emb28 rBaseOut) = baseOut)
    (hBT1 : s.regs (emb28 rBaseT1) = baseT1) (hBT2 : s.regs (emb28 rBaseT2) = baseT2)
    (hS : s.regs rIterBound = S)
    (hd_AO : baseA + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseA)
    (hd_AT1 : baseA + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseA)
    (hd_AT2 : baseA + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseA)
    (hd_OT1 : baseOut + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseOut)
    (hd_OT2 : baseOut + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseOut)
    (hd_T12 : baseT1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseT1)
    (hAB : baseA + d * d < 2 ^ B) (hOB : baseOut + d * d < 2 ^ B)
    (hT1B : baseT1 + d * d < 2 ^ B) (hT2B : baseT2 + d * d < 2 ^ B)
    (hAM : baseA + d * d ≤ M) (hOM : baseOut + d * d ≤ M)
    (hT1M : baseT1 + d * d ≤ M) (hT2M : baseT2 + d * d ≤ M)
    (hX₀ : MatAt s.mem baseA d X₀)
    (hIterV : ∀ j < S, ∀ i k : Fin d, (nsIter L j X₀ i k).natAbs ≤ V)
    (h2L_le_V : 2 ^ L ≤ V)
    (hV_bound : 4 * (d * ((3 * V + d * V * V) * (3 * V + d * V * V))) + 1 < 2 ^ B) :
    let stepCost := 2 * (d * (d * (d * 42 + 20) + 7) + 3) + d * (d * 105 + 28) + 40
    ∃ s' : RAMState 31,
      progNSIter.ExecIn s s' ((d * (d * 12 + 7) + 3) + (S * (stepCost + 4) + 3)) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseOut d (nsIter L S X₀) ∧
      (∀ addr : ℕ,
        (addr < baseA ∨ baseA + d * d ≤ addr) →
        (addr < baseOut ∨ baseOut + d * d ≤ addr) →
        (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
        (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
        memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro stepCost
  -- Initial copy `baseA → baseOut` (handles `S = 0` cleanly)
  obtain ⟨m0, hm0_ex, bdm0, hm0_Out, hm0_ag, hm0_low, hm0_in, hm0_out⟩ :=
    progMatCopy_execIn (s := proj28 s) (proj28_bounded hs_bd) (by omega) hdB hD hBA hBO
      hd_AO hX₀ hAB hOB hOM
  let s0 := liftRegs emb28 s.regs m0
  have hs0_ex : (mapRegs emb28 progMatCopy).ExecIn s s0 (d * (d * 12 + 7) + 3) B M := by
    have h := mapRegs_execIn emb28_injective hm0_ex s.regs hs_bd.1
    rwa [liftRegs_proj28] at h
  have hs0_bd : s0.Bounded B M := liftRegs_bounded bdm0 hs_bd.1
  have houtside : ∀ r : Fin 31, (28 ≤ r.val) → ∀ r₁ : Fin 28, emb28 r₁ ≠ r := by
    intro r hr r₁ h; have := r₁.isLt; rw [← h] at hr; simp [emb28] at hr; omega
  have hs0_S : s0.regs rIterBound = S := by
    rw [liftRegs_apply_outside _ _ _ (houtside rIterBound (by decide)), hS]
  -- Loop invariant at iteration `j ≤ S`
  let Inv : ℕ → RAMState 31 → Prop := fun j u =>
    u.Bounded B M ∧ u.regs rIterIdx = j ∧ u.regs rIterBound = S ∧
    u.regs rIterCond = (if j < S then 1 else 0) ∧
    u.regs (emb28 rD) = d ∧ u.regs (emb28 rPow) = 2 ^ L ∧
    u.regs (emb28 rBaseA) = baseA ∧ u.regs (emb28 rBaseOut) = baseOut ∧
    u.regs (emb28 rBaseT1) = baseT1 ∧ u.regs (emb28 rBaseT2) = baseT2 ∧
    MatAt u.mem baseA d (nsIter L j X₀) ∧
    MatAt u.mem baseOut d (nsIter L j X₀) ∧
    (∀ addr : ℕ,
      (addr < baseA ∨ baseA + d * d ≤ addr) →
      (addr < baseOut ∨ baseOut + d * d ≤ addr) →
      (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
      (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
      memRead u.mem addr = memRead s.mem addr) ∧
    u.inp = s.inp ∧ u.out = s.out
  have hloop := forLoop_execIn rIterIdx rIterBound rIterCond (by decide) (by decide) (by decide)
    (mapRegs emb28 (seqList [
      progNSStep,
      seqList [.copy rBaseA rBaseB, .copy rBaseOut rBaseA, .copy rBaseB rBaseOut],
      progMatCopy,
      seqList [.copy rBaseA rBaseOut, .copy rBaseB rBaseA]
    ]))
    S stepCost B M (by omega) hSB Inv
    (by
      intro j hj u hU
      obtain ⟨ubd, uIdx, uBnd, uCond, uD, uPow, uBA, uBO, uBT1, uBT2, uMatA, uMatO, uAg, uIn, uOut⟩ := hU
      have uCond1 : u.regs rIterCond = 1 := by simp [uCond, hj]
      refine ⟨ubd, uIdx, uBnd, uCond1, ?_⟩
      -- Run `progNSStep` on `proj28 u`
      obtain ⟨v1, hv1_ex, bdv1, _, hv1_Out, hv1_ag, hv1D, hv1P, hv1A, hv1O, hv1T1, hv1T2, hv1in, hv1out⟩ :=
        progNSStep_execIn (s := proj28 u) hd (proj28_bounded ubd) hB hdB uD uPow uBA uBO uBT1 uBT2
          hd_AO hd_AT1 hd_AT2 hd_OT1 hd_OT2 hd_T12 hAB hOB hT1B hT2B hOM hT1M hT2M uMatA
          (hIterV j hj) h2L_le_V hV_bound
      -- Swap `baseA ↔ baseOut`, copy `Out → A`, restore
      let w1 := v1.setReg rBaseB (v1.regs rBaseA)
      let w2 := w1.setReg rBaseA (w1.regs rBaseOut)
      let w3 := w2.setReg rBaseOut (w2.regs rBaseB)
      have hw13 : (seqList [.copy rBaseA rBaseB, .copy rBaseOut rBaseA, .copy rBaseB rBaseOut]).ExecIn v1 w3 3 B M := by
        have p1 := execIn_copy (src := rBaseA) (dst := rBaseB) bdv1
        have p2 := execIn_copy (src := rBaseOut) (dst := rBaseA) (p1.choose_spec.2.invariants).2.1
        have p3 := execIn_copy (src := rBaseB) (dst := rBaseOut) (p2.choose_spec.2.invariants).2.1
        exact (p1.seq (p2.seq p3)).mono (by omega) le_rfl le_rfl
      have bdw3 : w3.Bounded B M := (hw13.choose_spec.2.invariants).2.1
      obtain ⟨v2, hv2_ex, bdv2, hv2_A, hv2_ag, hv2_low, hv2in, hv2out⟩ :=
        progMatCopy_execIn (s := w3) (A := nsStep L (nsIter L j X₀)) bdw3 (by omega) hdB
          (by simp [w3, w2, w1, hv1D])
          (by simp [w3, w2, w1, hv1O])
          (by simp [w3, w2, w1, hv1A])
          hd_AO.symm hv1_Out hOB hAB hAM
      let z1 := v2.setReg rBaseOut (v2.regs rBaseA)
      let z2 := z1.setReg rBaseA (z1.regs rBaseB)
      have hz12 : (seqList [.copy rBaseA rBaseOut, .copy rBaseB rBaseA]).ExecIn v2 z2 2 B M := by
        have p1 := execIn_copy (src := rBaseA) (dst := rBaseOut) bdv2
        have p2 := execIn_copy (src := rBaseB) (dst := rBaseA) (p1.choose_spec.2.invariants).2.1
        exact (p1.seq p2).mono (by omega) le_rfl le_rfl
      have bdz2 : z2.Bounded B M := (hz12.choose_spec.2.invariants).2.1
      have hbody28 : (seqList [
          progNSStep,
          seqList [.copy rBaseA rBaseB, .copy rBaseOut rBaseA, .copy rBaseB rBaseOut],
          progMatCopy,
          seqList [.copy rBaseA rBaseOut, .copy rBaseB rBaseA]
        ]).ExecIn (proj28 u) z2 stepCost B M :=
        (hv1_ex.seq (hw13.seq (hv2_ex.seq hz12))).mono (by dsimp only [stepCost]; ring_nf; omega) le_rfl le_rfl
      let uMid := liftRegs emb28 u.regs z2
      have huMid_ex := mapRegs_execIn emb28_injective hbody28 u.regs ubd.1
      rw [liftRegs_proj28] at huMid_ex
      have bduMid : uMid.Bounded B M := liftRegs_bounded bdz2 ubd.1
      have huMid_idx : uMid.regs rIterIdx = j := by
        rw [liftRegs_apply_outside _ _ _ (houtside rIterIdx (by decide)), uIdx]
      have huMid_bnd : uMid.regs rIterBound = S := by
        rw [liftRegs_apply_outside _ _ _ (houtside rIterBound (by decide)), uBnd]
      refine ⟨uMid, huMid_ex, bduMid, huMid_idx, huMid_bnd, ?_⟩
      have h1_len : (bitsOfNat 1).length ≤ B := by simp [bitsOfNat]; omega
      have hj1_len : (bitsOfNat (j + 1)).length ≤ B := (bitsOfNat_length_mono (by omega : j + 1 ≤ S)).trans hSB
      have hcj_len : (bitsOfNat (if j + 1 < S then 1 else 0)).length ≤ B := by split_ifs <;> simp [bitsOfNat]; omega
      have hne_emb : ∀ r : Fin 28, emb28 r ≠ rIterIdx ∧ emb28 r ≠ rIterCond := fun r =>
        ⟨houtside rIterIdx (by decide) r, houtside rIterCond (by decide) r⟩
      have hns_succ : nsStep L (nsIter L j X₀) = nsIter L (j + 1) X₀ := by
        unfold nsIter; rw [Function.iterate_succ_apply']
      refine ⟨((bduMid.setReg h1_len).setReg hj1_len).setReg hcj_len,
        by simp,
        by simp [huMid_bnd],
        by simp,
        by simp [uMid, liftRegs_apply_range emb28_injective, z2, z1, hv2_low rD (by decide), w3, w2, w1, hv1D],
        by simp [uMid, liftRegs_apply_range emb28_injective, z2, z1, hv2_low rPow (by decide), w3, w2, w1, hv1P],
        by simp [uMid, liftRegs_apply_range emb28_injective, z2, z1, hv2_low rBaseB (by decide), w3, w2, w1, hv1A],
        by simp [uMid, liftRegs_apply_range emb28_injective, z2, z1, hv2_low rBaseA (by decide), w3, w2, w1, hv1O],
        by simp [uMid, liftRegs_apply_range emb28_injective, z2, z1, hv2_low rBaseT1 (by decide), w3, w2, w1, hv1T1],
        by simp [uMid, liftRegs_apply_range emb28_injective, z2, z1, hv2_low rBaseT2 (by decide), w3, w2, w1, hv1T2],
        by simpa [uMid, liftRegs, z2, z1, hns_succ] using hv2_A,
        by
          have hO := matAt_of_agreeOutside hd_AO.symm hv2_ag hv1_Out
          simpa [uMid, liftRegs, z2, z1, hns_succ] using hO,
        fun addr hA hO hT1 hT2 => by
          change memRead v2.mem addr = memRead s.mem addr
          rw [hv2_ag addr hA]
          change memRead v1.mem addr = memRead s.mem addr
          rw [hv1_ag addr hO hT1 hT2]
          exact uAg addr hA hO hT1 hT2,
        by simp [uMid, liftRegs, z2, z1, hv2in, w3, w2, w1, hv1in, proj28, uIn],
        by simp [uMid, liftRegs, z2, z1, hv2out, w3, w2, w1, hv1out, proj28, uOut]⟩)
    (fun u hU => ⟨hU.1, by simp [hU.2.2.2.1]⟩)
    hs0_bd hs0_S
    (by
      have h0_len : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
      have hc0_len : (bitsOfNat (if 0 < S then 1 else 0)).length ≤ B := by split_ifs <;> simp [bitsOfNat]; omega
      refine ⟨(hs0_bd.setReg h0_len).setReg hc0_len,
        by simp,
        by simp [hs0_S],
        by simp,
        by simp [s0, liftRegs_apply_range emb28_injective, hm0_low rD (by decide), proj28, hD],
        by simp [s0, liftRegs_apply_range emb28_injective, hm0_low rPow (by decide), proj28, hPow],
        by simp [s0, liftRegs_apply_range emb28_injective, hm0_low rBaseA (by decide), proj28, hBA],
        by simp [s0, liftRegs_apply_range emb28_injective, hm0_low rBaseOut (by decide), proj28, hBO],
        by simp [s0, liftRegs_apply_range emb28_injective, hm0_low rBaseT1 (by decide), proj28, hBT1],
        by simp [s0, liftRegs_apply_range emb28_injective, hm0_low rBaseT2 (by decide), proj28, hBT2],
        by simpa [s0, liftRegs, nsIter] using matAt_of_agreeOutside hd_AO hm0_ag hX₀,
        by simpa [s0, liftRegs, nsIter] using hm0_Out,
        fun addr _ hO _ _ => by change memRead m0.mem addr = memRead s.mem addr; exact hm0_ag addr hO,
        by simp [s0, liftRegs, hm0_in, proj28],
        by simp [s0, liftRegs, hm0_out, proj28]⟩)
  obtain ⟨s', hI', hex⟩ := hloop
  refine ⟨s', hs0_ex.seq hex, hI'.1, hI'.2.2.2.2.2.2.2.2.2.2.2.1,
    hI'.2.2.2.2.2.2.2.2.2.2.2.2.1, hI'.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hI'.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Uniform integer entry bound along inverse square root iterates: under the convergence
    precondition of `opNormBound_invSqrtIter`, every intermediate iterate `invSqrtIter L j A_int`
    (`j ≤ K`) has all entries bounded in absolute value by `4 * 2^L`! -/
lemma invSqrtIter_entry_bound {d : ℕ} (L K : ℕ) {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (hAeig : ∀ i : Fin d, 1 / 2 ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ 1)
    {A_int : IntMat d} {eA : ℝ}
    (hA_approx : opNormBound (toComplexMat L A_int - A) eA) (heA_le : eA ≤ 1)
    (hsmall : (10 : ℝ) ^ K * (3 * eA + 5 * (d : ℝ) / (2 : ℝ) ^ L) ≤ 1 / 2) :
    ∀ j ≤ K, ∀ i k : Fin d, (invSqrtIter L j A_int i k).natAbs ≤ 4 * 2 ^ L := by
  intro j hj i k
  have hj_small : (10 : ℝ) ^ j * (3 * eA + 5 * (d : ℝ) / (2 : ℝ) ^ L) ≤ 1 / 2 := by
    have hnn : 0 ≤ 3 * eA + 5 * (d : ℝ) / (2 : ℝ) ^ L := add_nonneg (by linarith [hA_approx.1]) (by positivity)
    have hpow : (10 : ℝ) ^ j ≤ (10 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hj
    exact (mul_le_mul_of_nonneg_right hpow hnn).trans hsmall
  have hdiff := opNormBound_invSqrtIter L j hA hAeig hA_approx heA_le hj_small
  have hinv : opNormBound (hermFun hA (fun x => (Real.sqrt x)⁻¹)) (3 / 2) := by
    refine hermFun_opNormBound hA (by norm_num) fun idx => ?_
    have ⟨hlo, _⟩ := hAeig idx
    have hpos : 0 < Real.sqrt (hA.eigenvalues idx) := Real.sqrt_pos.mpr (by linarith)
    rw [abs_of_pos (inv_pos.mpr hpos)]
    have hsq : ((Real.sqrt (hA.eigenvalues idx))⁻¹) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt (by linarith)]
      have : (hA.eigenvalues idx)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      linarith
    nlinarith [inv_pos.mpr hpos]
  have h34 : (3 / 4 : ℝ) ^ (2 ^ j) ≤ 3 / 4 := by
    calc (3 / 4 : ℝ) ^ (2 ^ j) ≤ (3 / 4 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.one_le_two_pow
      _ = 3 / 4 := pow_one _
  have hnorm : opNormBound (toComplexMat L (invSqrtIter L j A_int)) 4 := by
    rw [(sub_add_cancel (toComplexMat L (invSqrtIter L j A_int))
      (hermFun hA (fun x => (Real.sqrt x)⁻¹))).symm]
    exact opNormBound_mono (opNormBound_add hdiff hinv) (by linarith)
  have hna := intMat_entry_natAbs_le_of_opNormBound L hnorm i k
  have hle : ((invSqrtIter L j A_int i k).natAbs : ℝ) ≤ ((4 * 2 ^ L : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hle

/-- Single Newton–Schulz inverse square root step `Out := invSqrtStep L A Y`:
    reads `A` from `rBaseA`, `Y` from `rBaseB`, writes `invSqrtStep L A Y` to `rBaseOut`,
    using `rBaseT1, rBaseT2` as disjoint `d²`-cell scratch buffers, leaving `A` and `Y`
    unmodified and restoring all 5 base registers (`O(d³)` RAM steps). -/
def progInvSqrtStep : RAMProg 28 :=
  seqList [
    seqList [.copy rBaseA rScale, .copy rBaseB rBaseA, .copy rBaseOut rZ0,
      .copy rBaseT1 rBaseOut, .copy rZ0 rBaseT1],
    progMatMul,
    seqList [.copy rBaseA rZ0, .copy rScale rBaseA, .copy rBaseOut rBaseB,
      .copy rBaseT2 rBaseOut, .copy rZ0 rScale],
    progMatMul,
    seqList [.copy rBaseB rZ0, .copy rScale rBaseB, .copy rZ0 rBaseOut,
      .setConst rZ0 6, .mul rZ0 rPow rScale],
    progMatScalar,
    seqList [.copy rBaseA rScale, .copy rBaseOut rBaseA, .copy rBaseT1 rBaseOut,
      .copy rBaseB rBaseT1, .copy rBaseT2 rBaseB],
    progMatSub,
    seqList [.copy rBaseA rZ0, .copy rBaseT1 rBaseA, .copy rBaseOut rBaseB,
      .copy rZ0 rBaseOut, .copy rBaseOut rBaseT1],
    progMatMul,
    seqList [.copy rBaseA rZ0, .copy rBaseOut rBaseA, .copy rBaseB rBaseOut,
      .copy rZ0 rBaseB],
    progMatSymDiv4,
    .copy rScale rBaseA
  ]

/-- Verified single inverse square root step `progInvSqrtStep_execIn`:
    computes `Out := invSqrtStep L A Y` in `O(d³)` steps, leaving `A`, `Y`, and all memory
    outside `Out ∪ T1 ∪ T2` untouched, and restoring `rD, rPow, rBaseA, rBaseB, rBaseOut,
    rBaseT1, rBaseT2`! -/
theorem progInvSqrtStep_execIn {d baseA baseB baseOut baseT1 baseT2 L V B M : ℕ}
    {A_int Y_int : IntMat d} {s : RAMState 28}
    (hd : 1 ≤ d) (hs_bd : s.Bounded B M) (hB : 3 ≤ B) (hdB : (bitsOfNat d).length ≤ B)
    (hD : s.regs rD = d) (hPow : s.regs rPow = 2 ^ L)
    (hBA : s.regs rBaseA = baseA) (hBB : s.regs rBaseB = baseB) (hBO : s.regs rBaseOut = baseOut)
    (hBT1 : s.regs rBaseT1 = baseT1) (hBT2 : s.regs rBaseT2 = baseT2)
    -- Disjointness of `Out, T1, T2` from `A, B` and each other:
    (hd_AO : baseA + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseA)
    (hd_AT1 : baseA + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseA)
    (hd_AT2 : baseA + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseA)
    (hd_BO : baseB + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseB)
    (hd_BT1 : baseB + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseB)
    (hd_BT2 : baseB + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseB)
    (hd_OT1 : baseOut + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseOut)
    (hd_OT2 : baseOut + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseOut)
    (hd_T12 : baseT1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseT1)
    -- Memory bounds:
    (hAB : baseA + d * d < 2 ^ B) (hBB_lt : baseB + d * d < 2 ^ B)
    (hOB : baseOut + d * d < 2 ^ B) (hT1B : baseT1 + d * d < 2 ^ B) (hT2B : baseT2 + d * d < 2 ^ B)
    (hOM : baseOut + d * d ≤ M) (hT1M : baseT1 + d * d ≤ M) (hT2M : baseT2 + d * d ≤ M)
    (hA : MatAt s.mem baseA d A_int) (hY : MatAt s.mem baseB d Y_int)
    (hAV : ∀ i j : Fin d, (A_int i j).natAbs ≤ V)
    (hYV : ∀ i j : Fin d, (Y_int i j).natAbs ≤ V)
    (h2L_le_V : 2 ^ L ≤ V)
    (hV_bound :
      let V1 := d * (V * V)
      let V2 := 3 * V + d * (V1 * V1)
      4 * (d * (V2 * V2)) + 1 < 2 ^ B) :
    ∃ s' : RAMState 28,
      progInvSqrtStep.ExecIn s s' (3 * (d * (d * (d * 42 + 20) + 7) + 3) +
        d * (d * 93 + 21) + 39) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseA d A_int ∧
      MatAt s'.mem baseB d Y_int ∧
      MatAt s'.mem baseOut d (invSqrtStep L A_int Y_int) ∧
      (∀ addr : ℕ,
        (addr < baseOut ∨ baseOut + d * d ≤ addr) →
        (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
        (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
        memRead s'.mem addr = memRead s.mem addr) ∧
      s'.regs rD = d ∧ s'.regs rPow = 2 ^ L ∧
      s'.regs rBaseA = baseA ∧ s'.regs rBaseB = baseB ∧ s'.regs rBaseOut = baseOut ∧
      s'.regs rBaseT1 = baseT1 ∧ s'.regs rBaseT2 = baseT2 ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  dsimp only at hV_bound
  set V1 := d * (V * V)
  set V2 := 3 * V + d * (V1 * V1)
  have hV1_ge_1 : 1 ≤ V := le_trans Nat.one_le_two_pow h2L_le_V
  have hV_le_V1 : V ≤ V1 := by
    have h1 : V ≤ V * V := Nat.le_mul_of_pos_right V hV1_ge_1
    exact h1.trans (Nat.le_mul_of_pos_left (V * V) hd)
  have hV1_le_V2 : V1 ≤ V2 := by
    have h1 : 1 ≤ V1 := le_trans hV1_ge_1 hV_le_V1
    have h2 : V1 ≤ V1 * V1 := Nat.le_mul_of_pos_right V1 h1
    have h3 : V1 * V1 ≤ d * (V1 * V1) := Nat.le_mul_of_pos_left (V1 * V1) hd
    dsimp only [V2]; omega
  have hV_le_V2 : V ≤ V2 := hV_le_V1.trans hV1_le_V2
  have hV2_ge_1 : 1 ≤ V2 := hV1_ge_1.trans hV_le_V2
  have h6_len : (bitsOfNat 6).length ≤ B := bitsLen_of_lt (by
    have : 8 ≤ 2 ^ B := by calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  have hdiv_le : ∀ z : ℤ, (Int.tdiv z ((2 : ℤ) ^ L)).natAbs ≤ z.natAbs := fun z => by
    cases z with
    | ofNat n => exact Nat.div_le_self n (2 ^ L)
    | negSucc n =>
        have h3 : Int.tdiv (Int.negSucc n) (Int.ofNat (2 ^ L)) = -Int.ofNat ((n + 1) / 2 ^ L) := rfl
        have h2 : ((2 : ℤ) ^ L) = Int.ofNat (2 ^ L) := rfl
        rw [h2, h3, Int.natAbs_neg]; exact Nat.div_le_self (n + 1) (2 ^ L)
  set Y2 := intMatMul L Y_int Y_int
  set AY2 := intMatMul L A_int Y2
  set S_mat := intMatScalar d (3 * (2 : ℤ) ^ L)
  set W := intMatSub S_mat AY2
  set Z := intMatMul L Y_int W
  have hY2V : ∀ i j : Fin d, (Y2 i j).natAbs ≤ V1 := fun i j => by
    refine (hdiv_le _).trans ?_; rw [← finPrefixSum_eq_sum]
    exact finPrefixSum_natAbs_le (fun k => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hYV i k) (hYV k j)) d le_rfl
  have hAV1 : ∀ i j : Fin d, (A_int i j).natAbs ≤ V1 := fun i j => (hAV i j).trans hV_le_V1
  have hAY2V : ∀ i j : Fin d, (AY2 i j).natAbs ≤ d * (V1 * V1) := fun i j => by
    refine (hdiv_le _).trans ?_; rw [← finPrefixSum_eq_sum]
    exact finPrefixSum_natAbs_le (fun k => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hAV1 i k) (hY2V k j)) d le_rfl
  have hSV : ∀ i j : Fin d, (S_mat i j).natAbs ≤ 3 * V := fun i j => by
    dsimp only [S_mat, intMatScalar]; split_ifs
    · have : (3 * (2 : ℤ) ^ L).natAbs = 3 * 2 ^ L := by rw [Int.natAbs_mul, Int.natAbs_pow]; norm_num
      omega
    · simp
  have hWV : ∀ i j : Fin d, (W i j).natAbs ≤ V2 := fun i j => by
    dsimp only [W, intMatSub]
    have h1 := Int.natAbs_sub_le (S_mat i j) (AY2 i j)
    have h2 := hSV i j; have h3 := hAY2V i j; dsimp only [V2]; omega
  have hYV2 : ∀ i j : Fin d, (Y_int i j).natAbs ≤ V2 := fun i j => (hYV i j).trans hV_le_V2
  have hZV : ∀ i j : Fin d, (Z i j).natAbs ≤ d * (V2 * V2) := fun i j => by
    refine (hdiv_le _).trans ?_; rw [← finPrefixSum_eq_sum]
    exact finPrefixSum_natAbs_le (fun k => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hYV2 i k) (hWV k j)) d le_rfl
  -- Step 1: `T1 := Y * Y`
  let a1 := s.setReg rScale (s.regs rBaseA)
  let a2 := a1.setReg rBaseA (a1.regs rBaseB)
  let a3 := a2.setReg rZ0 (a2.regs rBaseOut)
  let a4 := a3.setReg rBaseOut (a3.regs rBaseT1)
  let a5 := a4.setReg rBaseT1 (a4.regs rZ0)
  have ha15 : (seqList [.copy rBaseA rScale, .copy rBaseB rBaseA, .copy rBaseOut rZ0,
      .copy rBaseT1 rBaseOut, .copy rZ0 rBaseT1]).ExecIn s a5 5 B M := by
    have p1 := execIn_copy (src := rBaseA) (dst := rScale) hs_bd
    have p2 := execIn_copy (src := rBaseB) (dst := rBaseA) (p1.choose_spec.2.invariants).2.1
    have p3 := execIn_copy (src := rBaseOut) (dst := rZ0) (p2.choose_spec.2.invariants).2.1
    have p4 := execIn_copy (src := rBaseT1) (dst := rBaseOut) (p3.choose_spec.2.invariants).2.1
    have p5 := execIn_copy (src := rZ0) (dst := rBaseT1) (p4.choose_spec.2.invariants).2.1
    exact (p1.seq (p2.seq (p3.seq (p4.seq p5)))).mono (by omega) le_rfl le_rfl
  have bda5 : a5.Bounded B M := (ha15.choose_spec.2.invariants).2.1
  have hmul1_bd : 2 * (d * (V * V)) + 1 < 2 ^ B := by
    have h1 : V * V ≤ V2 * V2 := Nat.mul_le_mul hV_le_V2 hV_le_V2
    have h2 : d * (V * V) ≤ d * (V2 * V2) := Nat.mul_le_mul_left d h1
    omega
  obtain ⟨m1, hm1_ex, bdm1, hm1_Y2, hm1_ag, hm1_low, hm1_in, hm1_out⟩ :=
    progMatMul_execIn (L := L) (A := Y_int) (B_mat := Y_int) bda5 (by omega) hdB
      (by simp [a5, a4, a3, a2, a1, hD]) (by simp [a5, a4, a3, a2, a1, hPow])
      (by simp [a5, a4, a3, a2, a1, hBB]) (by simp [a5, a4, a3, a2, a1, hBB])
      (by simp [a5, a4, a3, a2, a1, hBT1])
      hd_BT1 hd_BT1 hY hY hBB_lt hBB_lt hT1B hT1M hYV hYV hmul1_bd
  -- Step 2: `T2 := A * T1`
  let b1 := m1.setReg rZ0 (m1.regs rBaseA)
  let b2 := b1.setReg rBaseA (b1.regs rScale)
  let b3 := b2.setReg rBaseB (b2.regs rBaseOut)
  let b4 := b3.setReg rBaseOut (b3.regs rBaseT2)
  let b5 := b4.setReg rScale (b4.regs rZ0)
  have hb15 : (seqList [.copy rBaseA rZ0, .copy rScale rBaseA, .copy rBaseOut rBaseB,
      .copy rBaseT2 rBaseOut, .copy rZ0 rScale]).ExecIn m1 b5 5 B M := by
    have p1 := execIn_copy (src := rBaseA) (dst := rZ0) bdm1
    have p2 := execIn_copy (src := rScale) (dst := rBaseA) (p1.choose_spec.2.invariants).2.1
    have p3 := execIn_copy (src := rBaseOut) (dst := rBaseB) (p2.choose_spec.2.invariants).2.1
    have p4 := execIn_copy (src := rBaseT2) (dst := rBaseOut) (p3.choose_spec.2.invariants).2.1
    have p5 := execIn_copy (src := rZ0) (dst := rScale) (p4.choose_spec.2.invariants).2.1
    exact (p1.seq (p2.seq (p3.seq (p4.seq p5)))).mono (by omega) le_rfl le_rfl
  have bdb5 : b5.Bounded B M := (hb15.choose_spec.2.invariants).2.1
  have hm1_A : MatAt m1.mem baseA d A_int := matAt_of_agreeOutside hd_AT1 hm1_ag hA
  have hmul2_bd : 2 * (d * (V1 * V1)) + 1 < 2 ^ B := by
    have h1 : V1 * V1 ≤ V2 * V2 := Nat.mul_le_mul hV1_le_V2 hV1_le_V2
    have h2 : d * (V1 * V1) ≤ d * (V2 * V2) := Nat.mul_le_mul_left d h1
    omega
  obtain ⟨m2, hm2_ex, bdm2, hm2_AY2, hm2_ag, hm2_low, hm2_in, hm2_out⟩ :=
    progMatMul_execIn (L := L) (A := A_int) (B_mat := Y2) (V := V1) bdb5 (by omega) hdB
      (by simp [b5, b4, b3, b2, b1, hm1_low rD (by decide), a5, a4, a3, a2, a1, hD])
      (by simp [b5, b4, b3, b2, b1, hm1_low rPow (by decide), a5, a4, a3, a2, a1, hPow])
      (by simp [b5, b4, b3, b2, b1, hm1_low rScale (by decide), a5, a4, a3, a2, a1, hBA])
      (by simp [b5, b4, b3, b2, b1, hm1_low rBaseOut (by decide), a5, a4, a3, a2, a1, hBT1])
      (by simp [b5, b4, b3, b2, b1, hm1_low rBaseT2 (by decide), a5, a4, a3, a2, a1, hBT2])
      hd_AT2 hd_T12 hm1_A hm1_Y2 hAB hT1B hT2B hT2M hAV1 hY2V hmul2_bd
  -- Step 3: `T1 := (3 * 2^L) * I`
  have h62L_lt : 6 * 2 ^ L < 2 ^ B := by
    have h1 : 6 * 2 ^ L ≤ 6 * V := Nat.mul_le_mul_left 6 h2L_le_V
    have h2 : 6 * V ≤ (3 * V) * (3 * V) := by nlinarith
    have h3 : 3 * V ≤ V2 := by dsimp only [V2]; omega
    have h4 : (3 * V) * (3 * V) ≤ V2 * V2 := Nat.mul_le_mul h3 h3
    have h5 : V2 * V2 ≤ d * (V2 * V2) := Nat.le_mul_of_pos_left (V2 * V2) hd
    omega
  have h62L_len : (bitsOfNat (6 * 2 ^ L)).length ≤ B := bitsLen_of_lt h62L_lt
  let c1 := m2.setReg rZ0 (m2.regs rBaseB)
  let c2 := c1.setReg rBaseB (c1.regs rScale)
  let c3 := c2.setReg rBaseOut (c2.regs rZ0)
  let c4 := c3.setReg rZ0 6
  let c5 := c4.setReg rScale (6 * 2 ^ L)
  have hc15_ex : (seqList [.copy rBaseB rZ0, .copy rScale rBaseB, .copy rZ0 rBaseOut,
      .setConst rZ0 6, .mul rZ0 rPow rScale]).ExecIn m2 c5 5 B M := by
    have p1 := execIn_copy (src := rBaseB) (dst := rZ0) bdm2
    have p2 := execIn_copy (src := rScale) (dst := rBaseB) (p1.choose_spec.2.invariants).2.1
    have p3 := execIn_copy (src := rZ0) (dst := rBaseOut) (p2.choose_spec.2.invariants).2.1
    have bd3 : c3.Bounded B M := (p3.choose_spec.2.invariants).2.1
    have p4 := execIn_setConst (dst := rZ0) (val := 6) bd3 h6_len
    have bd4 : c4.Bounded B M := bd3.setReg h6_len
    have hc4P : c4.regs rPow = 2 ^ L := by
      simp [c4, c3, c2, c1, hm2_low rPow (by decide), b5, b4, b3, b2, b1,
        hm1_low rPow (by decide), a5, a4, a3, a2, a1, hPow]
    have hc4Z : c4.regs rZ0 = 6 := by simp [c4]
    have p5 : (RAMProg.mul rZ0 rPow rScale).ExecIn c4 c5 1 B M := by
      have h := execIn_mul (a := rZ0) (b := rPow) (dst := rScale) bd4 (by rw [hc4Z, hc4P]; exact h62L_len)
      rwa [hc4Z, hc4P] at h
    exact (p1.seq (p2.seq (p3.seq (p4.seq p5)))).mono (by omega) le_rfl le_rfl
  have bdc5 : c5.Bounded B M := (hc15_ex.choose_spec.2.invariants).2.1
  have hc5_sc : c5.regs rScale = encInt (3 * (2 : ℤ) ^ L) := by
    have henc : encInt (3 * (2 : ℤ) ^ L) = 6 * 2 ^ L := by
      unfold encInt
      have hnn : (0 : ℤ) ≤ 3 * (2 : ℤ) ^ L := by positivity
      have hna : (3 * (2 : ℤ) ^ L).natAbs = 3 * 2 ^ L := by
        rw [Int.natAbs_mul, Int.natAbs_pow]; norm_num
      simp only [hnn, ↓reduceIte, hna]; ring
    rw [henc]; simp [c5]
  obtain ⟨m3, hm3_ex, bdm3, hm3_S, hm3_ag, hm3_low, hm3_in, hm3_out⟩ :=
    progMatScalar_execIn bdc5 (by omega) hdB
      (by simp [c5, c4, c3, c2, c1, hm2_low rD (by decide), b5, b4, b3, b2, b1,
          hm1_low rD (by decide), a5, a4, a3, a2, a1, hD])
      (by simp [c5, c4, c3, c2, c1, hm2_low rBaseB (by decide), b5, b4, b3, b2, b1,
          hm1_low rBaseOut (by decide), a5, a4, a3, a2, a1, hBT1])
      hc5_sc hT1B hT1M
  -- Step 4: `Out := T1 - T2`
  let d1 := m3.setReg rScale (m3.regs rBaseA)
  let d2 := d1.setReg rBaseA (d1.regs rBaseOut)
  let d3 := d2.setReg rBaseOut (d2.regs rBaseT1)
  let d4 := d3.setReg rBaseT1 (d3.regs rBaseB)
  let d5 := d4.setReg rBaseB (d4.regs rBaseT2)
  have hd15 : (seqList [.copy rBaseA rScale, .copy rBaseOut rBaseA, .copy rBaseT1 rBaseOut,
      .copy rBaseB rBaseT1, .copy rBaseT2 rBaseB]).ExecIn m3 d5 5 B M := by
    have p1 := execIn_copy (src := rBaseA) (dst := rScale) bdm3
    have p2 := execIn_copy (src := rBaseOut) (dst := rBaseA) (p1.choose_spec.2.invariants).2.1
    have p3 := execIn_copy (src := rBaseT1) (dst := rBaseOut) (p2.choose_spec.2.invariants).2.1
    have p4 := execIn_copy (src := rBaseB) (dst := rBaseT1) (p3.choose_spec.2.invariants).2.1
    have p5 := execIn_copy (src := rBaseT2) (dst := rBaseB) (p4.choose_spec.2.invariants).2.1
    exact (p1.seq (p2.seq (p3.seq (p4.seq p5)))).mono (by omega) le_rfl le_rfl
  have bdd5 : d5.Bounded B M := (hd15.choose_spec.2.invariants).2.1
  have hm3_AY2 : MatAt m3.mem baseT2 d AY2 := matAt_of_agreeOutside hd_T12.symm hm3_ag hm2_AY2
  have hsub_bd : ∀ i j : Fin d, 2 * ((S_mat i j).natAbs + (AY2 i j).natAbs) + 1 < 2 ^ B := by
    intro i j; have h1 := hSV i j; have h2 := hAY2V i j
    have h3 : V2 ≤ d * (V2 * V2) :=
      (Nat.le_mul_of_pos_right V2 hV2_ge_1).trans (Nat.le_mul_of_pos_left (V2 * V2) hd)
    have h4 : (S_mat i j).natAbs + (AY2 i j).natAbs ≤ V2 := by dsimp only [V2]; omega
    have h5 : 4 * (d * (V2 * V2)) + 1 < 2 ^ B := hV_bound
    omega
  obtain ⟨m4, hm4_ex, bdm4, hm4_W, hm4_ag, hm4_low, hm4_in, hm4_out⟩ :=
    progMatSub_execIn (A := S_mat) (B_mat := AY2) bdd5 (by omega) hdB
      (by simp [d5, d4, d3, d2, d1, hm3_low rD (by decide), c5, c4, c3, c2, c1,
          hm2_low rD (by decide), b5, b4, b3, b2, b1, hm1_low rD (by decide), a5, a4, a3, a2, a1, hD])
      (by simp [d5, d4, d3, d2, d1, hm3_low rBaseOut (by decide), c5, c4, c3, c2, c1,
          hm2_low rBaseB (by decide), b5, b4, b3, b2, b1, hm1_low rBaseOut (by decide), a5, a4, a3, a2, a1, hBT1])
      (by simp [d5, d4, d3, d2, d1, hm3_low rBaseT2 (by decide), c5, c4, c3, c2, c1,
          hm2_low rBaseT2 (by decide), b5, b4, b3, b2, b1, hm1_low rBaseT2 (by decide), a5, a4, a3, a2, a1, hBT2])
      (by simp [d5, d4, d3, d2, d1, hm3_low rBaseT1 (by decide), c5, c4, c3, c2, c1,
          hm2_low rBaseT1 (by decide), b5, b4, b3, b2, b1, hm1_low rBaseT1 (by decide), a5, a4, a3, a2, a1, hBO])
      hd_OT1.symm hd_OT2.symm hm3_S hm3_AY2 hT1B hT2B hOB hOM hsub_bd
  -- Step 5: `T1 := Y * W`
  let e1 := m4.setReg rZ0 (m4.regs rBaseA)
  let e2 := e1.setReg rBaseA (e1.regs rBaseT1)
  let e3 := e2.setReg rBaseB (e2.regs rBaseOut)
  let e4 := e3.setReg rBaseOut (e3.regs rZ0)
  let e5 := e4.setReg rBaseT1 (e4.regs rBaseOut)
  have he15 : (seqList [.copy rBaseA rZ0, .copy rBaseT1 rBaseA, .copy rBaseOut rBaseB,
      .copy rZ0 rBaseOut, .copy rBaseOut rBaseT1]).ExecIn m4 e5 5 B M := by
    have p1 := execIn_copy (src := rBaseA) (dst := rZ0) bdm4
    have p2 := execIn_copy (src := rBaseT1) (dst := rBaseA) (p1.choose_spec.2.invariants).2.1
    have p3 := execIn_copy (src := rBaseOut) (dst := rBaseB) (p2.choose_spec.2.invariants).2.1
    have p4 := execIn_copy (src := rZ0) (dst := rBaseOut) (p3.choose_spec.2.invariants).2.1
    have p5 := execIn_copy (src := rBaseOut) (dst := rBaseT1) (p4.choose_spec.2.invariants).2.1
    exact (p1.seq (p2.seq (p3.seq (p4.seq p5)))).mono (by omega) le_rfl le_rfl
  have bde5 : e5.Bounded B M := (he15.choose_spec.2.invariants).2.1
  have hm4_Y : MatAt m4.mem baseB d Y_int :=
    matAt_of_agreeOutside hd_BO hm4_ag (matAt_of_agreeOutside hd_BT1 hm3_ag
      (matAt_of_agreeOutside hd_BT2 hm2_ag (matAt_of_agreeOutside hd_BT1 hm1_ag hY)))
  obtain ⟨m5, hm5_ex, bdm5, hm5_Z, hm5_ag, hm5_low, hm5_in, hm5_out⟩ :=
    progMatMul_execIn (L := L) (A := Y_int) (B_mat := W) (V := V2) bde5 (by omega) hdB
      (by simp [e5, e4, e3, e2, e1, hm4_low rD (by decide), d5, d4, d3, d2, d1,
          hm3_low rD (by decide), c5, c4, c3, c2, c1, hm2_low rD (by decide),
          b5, b4, b3, b2, b1, hm1_low rD (by decide), a5, a4, a3, a2, a1, hD])
      (by simp [e5, e4, e3, e2, e1, hm4_low rPow (by decide), d5, d4, d3, d2, d1,
          hm3_low rPow (by decide), c5, c4, c3, c2, c1, hm2_low rPow (by decide),
          b5, b4, b3, b2, b1, hm1_low rPow (by decide), a5, a4, a3, a2, a1, hPow])
      (by simp [e5, e4, e3, e2, e1, hm4_low rBaseT1 (by decide), d5, d4, d3, d2, d1,
          hm3_low rBaseB (by decide), c5, c4, c3, c2, c1, hm2_low rScale (by decide),
          b5, b4, b3, b2, b1, hm1_low rBaseA (by decide), a5, a4, a3, a2, a1, hBB])
      (by simp [e5, e4, e3, e2, e1, hm4_low rBaseOut (by decide), d5, d4, d3, d2, d1,
          hm3_low rBaseT1 (by decide), c5, c4, c3, c2, c1, hm2_low rBaseT1 (by decide),
          b5, b4, b3, b2, b1, hm1_low rBaseT1 (by decide), a5, a4, a3, a2, a1, hBO])
      (by simp [e5, e4, e3, e2, e1, hm4_low rBaseA (by decide), d5, d4, d3, d2, d1,
          hm3_low rBaseOut (by decide), c5, c4, c3, c2, c1, hm2_low rBaseB (by decide),
          b5, b4, b3, b2, b1, hm1_low rBaseOut (by decide), a5, a4, a3, a2, a1, hBT1])
      hd_BT1 hd_OT1 hm4_Y hm4_W hBB_lt hOB hT1B hT1M hYV2 hWV (by omega)
  -- Step 6: `Out := symDiv4 T1`
  let f1 := m5.setReg rZ0 (m5.regs rBaseA)
  let f2 := f1.setReg rBaseA (f1.regs rBaseOut)
  let f3 := f2.setReg rBaseOut (f2.regs rBaseB)
  let f4 := f3.setReg rBaseB (f3.regs rZ0)
  have hf14 : (seqList [.copy rBaseA rZ0, .copy rBaseOut rBaseA, .copy rBaseB rBaseOut,
      .copy rZ0 rBaseB]).ExecIn m5 f4 4 B M := by
    have p1 := execIn_copy (src := rBaseA) (dst := rZ0) bdm5
    have p2 := execIn_copy (src := rBaseOut) (dst := rBaseA) (p1.choose_spec.2.invariants).2.1
    have p3 := execIn_copy (src := rBaseB) (dst := rBaseOut) (p2.choose_spec.2.invariants).2.1
    have p4 := execIn_copy (src := rZ0) (dst := rBaseB) (p3.choose_spec.2.invariants).2.1
    exact (p1.seq (p2.seq (p3.seq p4))).mono (by omega) le_rfl le_rfl
  have bdf4 : f4.Bounded B M := (hf14.choose_spec.2.invariants).2.1
  have hsym_bd : ∀ i j : Fin d, 2 * ((Z i j).natAbs + (Z j i).natAbs) + 1 < 2 ^ B := by
    intro i j; have h1 := hZV i j; have h2 := hZV j i; omega
  obtain ⟨m6, hm6_ex, bdm6, hm6_Out, hm6_ag, hm6_low, hm6_in, hm6_out⟩ :=
    progMatSymDiv4_execIn (A := Z) bdf4 hB hdB
      (by simp [f4, f3, f2, f1, hm5_low rD (by decide), e5, e4, e3, e2, e1,
          hm4_low rD (by decide), d5, d4, d3, d2, d1, hm3_low rD (by decide),
          c5, c4, c3, c2, c1, hm2_low rD (by decide), b5, b4, b3, b2, b1,
          hm1_low rD (by decide), a5, a4, a3, a2, a1, hD])
      (by simp [f4, f3, f2, f1, hm5_low rBaseOut (by decide), e5, e4, e3, e2, e1,
          hm4_low rBaseA (by decide), d5, d4, d3, d2, d1, hm3_low rBaseOut (by decide),
          c5, c4, c3, c2, c1, hm2_low rBaseB (by decide), b5, b4, b3, b2, b1,
          hm1_low rBaseOut (by decide), a5, a4, a3, a2, a1, hBT1])
      (by simp [f4, f3, f2, f1, hm5_low rBaseB (by decide), e5, e4, e3, e2, e1,
          hm4_low rBaseOut (by decide), d5, d4, d3, d2, d1, hm3_low rBaseT1 (by decide),
          c5, c4, c3, c2, c1, hm2_low rBaseT1 (by decide), b5, b4, b3, b2, b1,
          hm1_low rBaseT1 (by decide), a5, a4, a3, a2, a1, hBO])
      hd_OT1.symm hm5_Z hT1B hOB hOM hsym_bd
  -- Step 7: restore `rBaseA := A`
  let s' := m6.setReg rBaseA (m6.regs rScale)
  have hrest : (RAMProg.copy rScale rBaseA).ExecIn m6 s' 1 B M := execIn_copy bdm6
  have hs'_ag : ∀ addr : ℕ,
      (addr < baseOut ∨ baseOut + d * d ≤ addr) →
      (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
      (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
      memRead s'.mem addr = memRead s.mem addr := by
    intro addr hO hT1 hT2
    change memRead m6.mem addr = memRead s.mem addr
    rw [hm6_ag addr hO]; change memRead m5.mem addr = memRead s.mem addr
    rw [hm5_ag addr hT1]; change memRead m4.mem addr = memRead s.mem addr
    rw [hm4_ag addr hO]; change memRead m3.mem addr = memRead s.mem addr
    rw [hm3_ag addr hT1]; change memRead m2.mem addr = memRead s.mem addr
    rw [hm2_ag addr hT2]; change memRead m1.mem addr = memRead s.mem addr
    exact hm1_ag addr hT1
  have hs'_A : MatAt s'.mem baseA d A_int := fun i j => by
    have hlt := cell_addr_lt (base := baseA) i.isLt j.isLt
    rw [hs'_ag _ (by omega) (by omega) (by omega)]; exact hA i j
  have hs'_Y : MatAt s'.mem baseB d Y_int := fun i j => by
    have hlt := cell_addr_lt (base := baseB) i.isLt j.isLt
    rw [hs'_ag _ (by omega) (by omega) (by omega)]; exact hY i j
  refine ⟨s', ?_, (hrest.choose_spec.2.invariants).2.1, hs'_A, hs'_Y, hm6_Out, hs'_ag,
    by simp [s', hm6_low rD (by decide), f4, f3, f2, f1, hm5_low rD (by decide),
        e5, e4, e3, e2, e1, hm4_low rD (by decide), d5, d4, d3, d2, d1,
        hm3_low rD (by decide), c5, c4, c3, c2, c1, hm2_low rD (by decide),
        b5, b4, b3, b2, b1, hm1_low rD (by decide), a5, a4, a3, a2, a1, hD],
    by simp [s', hm6_low rPow (by decide), f4, f3, f2, f1, hm5_low rPow (by decide),
        e5, e4, e3, e2, e1, hm4_low rPow (by decide), d5, d4, d3, d2, d1,
        hm3_low rPow (by decide), c5, c4, c3, c2, c1, hm2_low rPow (by decide),
        b5, b4, b3, b2, b1, hm1_low rPow (by decide), a5, a4, a3, a2, a1, hPow],
    by simp [s', hm6_low rScale (by decide), f4, f3, f2, f1, hm5_low rScale (by decide),
        e5, e4, e3, e2, e1, hm4_low rScale (by decide), d5, d4, d3, d2, d1,
        hm3_low rBaseA (by decide), c5, c4, c3, c2, c1, hm2_low rBaseA (by decide),
        b5, b4, b3, b2, b1, hm1_low rScale (by decide), a5, a4, a3, a2, a1, hBA],
    by simp [s', hm6_low rBaseB (by decide), f4, f3, f2, f1, hm5_low rBaseA (by decide),
        e5, e4, e3, e2, e1, hm4_low rBaseT1 (by decide), d5, d4, d3, d2, d1,
        hm3_low rBaseB (by decide), c5, c4, c3, c2, c1, hm2_low rScale (by decide),
        b5, b4, b3, b2, b1, hm1_low rBaseA (by decide), a5, a4, a3, a2, a1, hBB],
    by simp [s', hm6_low rBaseOut (by decide), f4, f3, f2, f1, hm5_low rBaseB (by decide),
        e5, e4, e3, e2, e1, hm4_low rBaseOut (by decide), d5, d4, d3, d2, d1,
        hm3_low rBaseT1 (by decide), c5, c4, c3, c2, c1, hm2_low rBaseT1 (by decide),
        b5, b4, b3, b2, b1, hm1_low rBaseT1 (by decide), a5, a4, a3, a2, a1, hBO],
    by simp [s', hm6_low rBaseT1 (by decide), f4, f3, f2, f1, hm5_low rBaseT1 (by decide),
        e5, e4, e3, e2, e1, hm4_low rBaseA (by decide), d5, d4, d3, d2, d1,
        hm3_low rBaseOut (by decide), c5, c4, c3, c2, c1, hm2_low rBaseB (by decide),
        b5, b4, b3, b2, b1, hm1_low rBaseOut (by decide), a5, a4, a3, a2, a1, hBT1],
    by simp [s', hm6_low rBaseT2 (by decide), f4, f3, f2, f1, hm5_low rBaseT2 (by decide),
        e5, e4, e3, e2, e1, hm4_low rBaseT2 (by decide), d5, d4, d3, d2, d1,
        hm3_low rBaseT2 (by decide), c5, c4, c3, c2, c1, hm2_low rBaseT2 (by decide),
        b5, b4, b3, b2, b1, hm1_low rBaseT2 (by decide), a5, a4, a3, a2, a1, hBT2],
    by simp [s', hm6_in, f4, f3, f2, f1, hm5_in, e5, e4, e3, e2, e1, hm4_in,
        d5, d4, d3, d2, d1, hm3_in, c5, c4, c3, c2, c1, hm2_in, b5, b4, b3, b2, b1,
        hm1_in, a5, a4, a3, a2, a1],
    by simp [s', hm6_out, f4, f3, f2, f1, hm5_out, e5, e4, e3, e2, e1, hm4_out,
        d5, d4, d3, d2, d1, hm3_out, c5, c4, c3, c2, c1, hm2_out, b5, b4, b3, b2, b1,
        hm1_out, a5, a4, a3, a2, a1]⟩
  exact (ha15.seq (hm1_ex.seq (hb15.seq (hm2_ex.seq (hc15_ex.seq (hm3_ex.seq
    (hd15.seq (hm4_ex.seq (he15.seq (hm5_ex.seq (hf14.seq (hm6_ex.seq hrest)))))))))))).mono
    (by ring_nf; omega) le_rfl le_rfl

/-- Single fixed dynamic `RAMProg 31` for `K`-step Newton–Schulz inverse square root:
    reads `K` from `rIterBound`, `d` from `emb28 rD`, `2^L` from `emb28 rPow`, `A_int` from
    `emb28 rBaseA` (never modified!), and computes `invSqrtIter L K A_int` into `emb28 rBaseOut`
    (using `emb28 rBaseB, emb28 rBaseT1, emb28 rBaseT2` as disjoint `d²`-cell buffers)
    in `O(K * d³)` RAM steps! -/
def progInvSqrtIter : RAMProg 31 :=
  .seq (mapRegs emb28 (seqList [
      seqList [.setConst rZ0 2, .mul rZ0 rPow rScale],
      progMatScalar,
      seqList [.copy rBaseA rScale, .copy rBaseOut rBaseA, .copy rBaseB rBaseOut],
      progMatCopy,
      seqList [.copy rBaseA rBaseOut, .copy rScale rBaseA]
    ]))
    (forLoop rIterIdx rIterBound rIterCond (mapRegs emb28 (seqList [
      progInvSqrtStep,
      seqList [.copy rBaseA rScale, .copy rBaseOut rBaseA, .copy rBaseB rBaseOut],
      progMatCopy,
      seqList [.copy rBaseA rBaseOut, .copy rScale rBaseA]
    ])))

/-- **Verified Dynamic Inverse Square Root `RAMProg 31` Theorem (`progInvSqrtIter_execIn`)**:
    One single fixed `RAMProg 31` executes `invSqrtIter L K A_int` for ANY `d ≥ 1`, ANY `L`,
    and ANY dynamic iteration count `K` (stored in `rIterBound`) in `O(K * d³)` RAM steps,
    leaving `A_int` untouched! -/
theorem progInvSqrtIter_execIn {d baseA baseB baseOut baseT1 baseT2 L K V B M : ℕ}
    {A_int : IntMat d} {s : RAMState 31}
    (hd : 1 ≤ d) (hs_bd : s.Bounded B M) (hB : 3 ≤ B)
    (hdB : (bitsOfNat d).length ≤ B) (hKB : (bitsOfNat K).length ≤ B)
    (hD : s.regs (emb28 rD) = d) (hPow : s.regs (emb28 rPow) = 2 ^ L)
    (hBA : s.regs (emb28 rBaseA) = baseA) (hBB : s.regs (emb28 rBaseB) = baseB)
    (hBO : s.regs (emb28 rBaseOut) = baseOut)
    (hBT1 : s.regs (emb28 rBaseT1) = baseT1) (hBT2 : s.regs (emb28 rBaseT2) = baseT2)
    (hK : s.regs rIterBound = K)
    (hd_AO : baseA + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseA)
    (hd_AT1 : baseA + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseA)
    (hd_AT2 : baseA + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseA)
    (hd_AB : baseA + d * d ≤ baseB ∨ baseB + d * d ≤ baseA)
    (hd_BO : baseB + d * d ≤ baseOut ∨ baseOut + d * d ≤ baseB)
    (hd_BT1 : baseB + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseB)
    (hd_BT2 : baseB + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseB)
    (hd_OT1 : baseOut + d * d ≤ baseT1 ∨ baseT1 + d * d ≤ baseOut)
    (hd_OT2 : baseOut + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseOut)
    (hd_T12 : baseT1 + d * d ≤ baseT2 ∨ baseT2 + d * d ≤ baseT1)
    (hAB : baseA + d * d < 2 ^ B) (hBB_lt : baseB + d * d < 2 ^ B)
    (hOB : baseOut + d * d < 2 ^ B) (hT1B : baseT1 + d * d < 2 ^ B) (hT2B : baseT2 + d * d < 2 ^ B)
    (hBM : baseB + d * d ≤ M) (hOM : baseOut + d * d ≤ M)
    (hT1M : baseT1 + d * d ≤ M) (hT2M : baseT2 + d * d ≤ M)
    (hA : MatAt s.mem baseA d A_int)
    (hAV : ∀ i j : Fin d, (A_int i j).natAbs ≤ V)
    (hIterV : ∀ j < K, ∀ i k : Fin d, (invSqrtIter L j A_int i k).natAbs ≤ V)
    (h2L_le_V : 2 ^ L ≤ V)
    (hV_bound :
      let V1 := d * (V * V)
      let V2 := 3 * V + d * (V1 * V1)
      4 * (d * (V2 * V2)) + 1 < 2 ^ B) :
    let stepCost := 3 * (d * (d * (d * 42 + 20) + 7) + 3) + d * (d * 105 + 28) + 47
    ∃ s' : RAMState 31,
      progInvSqrtIter.ExecIn s s' ((d * (d * 23 + 14) + 13) + (K * (stepCost + 4) + 3)) B M ∧
      s'.Bounded B M ∧
      MatAt s'.mem baseA d A_int ∧
      MatAt s'.mem baseOut d (invSqrtIter L K A_int) ∧
      (∀ addr : ℕ,
        (addr < baseB ∨ baseB + d * d ≤ addr) →
        (addr < baseOut ∨ baseOut + d * d ≤ addr) →
        (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
        (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
        memRead s'.mem addr = memRead s.mem addr) ∧
      s'.inp = s.inp ∧ s'.out = s.out := by
  intro stepCost
  dsimp only at hV_bound
  have h2_len : (bitsOfNat 2).length ≤ B := bitsLen_of_lt (by
    have : 8 ≤ 2 ^ B := by calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB
    omega)
  have h22L_lt : 2 * 2 ^ L < 2 ^ B := by
    set V1 := d * (V * V)
    set V2 := 3 * V + d * (V1 * V1)
    have hV1 : 1 ≤ V := le_trans Nat.one_le_two_pow h2L_le_V
    have h1 : 2 * 2 ^ L ≤ 2 * V := Nat.mul_le_mul_left 2 h2L_le_V
    have h2 : 2 * V ≤ V2 := by dsimp only [V2]; omega
    have h3 : V2 ≤ d * (V2 * V2) :=
      (Nat.le_mul_of_pos_right V2 (by omega)).trans (Nat.le_mul_of_pos_left (V2 * V2) hd)
    omega
  have h22L_len : (bitsOfNat (2 * 2 ^ L)).length ≤ B := bitsLen_of_lt h22L_lt
  -- Init: `Out := intMatId d L`, `B := intMatId d L`
  let p0 := proj28 s
  have bdp0 : p0.Bounded B M := proj28_bounded hs_bd
  let i1 := p0.setReg rZ0 2
  let i2 := i1.setReg rScale (2 * 2 ^ L)
  have hi12 : (seqList [.setConst rZ0 2, .mul rZ0 rPow rScale]).ExecIn p0 i2 2 B M := by
    have q1 := execIn_setConst (dst := rZ0) (val := 2) bdp0 h2_len
    have bdi1 : i1.Bounded B M := bdp0.setReg h2_len
    have hi1P : i1.regs rPow = 2 ^ L := by simp [i1, p0, proj28, hPow]
    have hi1Z : i1.regs rZ0 = 2 := by simp [i1]
    have q2 : (RAMProg.mul rZ0 rPow rScale).ExecIn i1 i2 1 B M := by
      have h := execIn_mul (a := rZ0) (b := rPow) (dst := rScale) bdi1 (by rw [hi1Z, hi1P]; exact h22L_len)
      rwa [hi1Z, hi1P] at h
    exact (q1.seq q2).mono (by omega) le_rfl le_rfl
  have bdi2 : i2.Bounded B M := (hi12.choose_spec.2.invariants).2.1
  have hi2_sc : i2.regs rScale = encInt ((2 : ℤ) ^ L) := by
    have henc : encInt ((2 : ℤ) ^ L) = 2 * 2 ^ L := by
      unfold encInt
      have hnn : (0 : ℤ) ≤ (2 : ℤ) ^ L := by positivity
      have hna : ((2 : ℤ) ^ L).natAbs = 2 ^ L := by rw [Int.natAbs_pow]; norm_num
      simp only [hnn, ↓reduceIte, hna]
    rw [henc]; simp [i2]
  obtain ⟨m0a, hm0a_ex, bdm0a, hm0a_Out, hm0a_ag, hm0a_low, hm0a_in, hm0a_out⟩ :=
    progMatScalar_execIn bdi2 (by omega) hdB
      (by simp [i2, i1, p0, proj28, hD]) (by simp [i2, i1, p0, proj28, hBO]) hi2_sc hOB hOM
  let j1 := m0a.setReg rScale (m0a.regs rBaseA)
  let j2 := j1.setReg rBaseA (j1.regs rBaseOut)
  let j3 := j2.setReg rBaseOut (j2.regs rBaseB)
  have hj13 : (seqList [.copy rBaseA rScale, .copy rBaseOut rBaseA, .copy rBaseB rBaseOut]).ExecIn m0a j3 3 B M := by
    have q1 := execIn_copy (src := rBaseA) (dst := rScale) bdm0a
    have q2 := execIn_copy (src := rBaseOut) (dst := rBaseA) (q1.choose_spec.2.invariants).2.1
    have q3 := execIn_copy (src := rBaseB) (dst := rBaseOut) (q2.choose_spec.2.invariants).2.1
    exact (q1.seq (q2.seq q3)).mono (by omega) le_rfl le_rfl
  have bdj3 : j3.Bounded B M := (hj13.choose_spec.2.invariants).2.1
  obtain ⟨m0b, hm0b_ex, bdm0b, hm0b_B, hm0b_ag, hm0b_low, hm0b_in, hm0b_out⟩ :=
    progMatCopy_execIn (s := j3) (A := intMatId d L) bdj3 (by omega) hdB
      (by simp [j3, j2, j1, hm0a_low rD (by decide), i2, i1, p0, proj28, hD])
      (by simp [j3, j2, j1, hm0a_low rBaseOut (by decide), i2, i1, p0, proj28, hBO])
      (by simp [j3, j2, j1, hm0a_low rBaseB (by decide), i2, i1, p0, proj28, hBB])
      hd_BO.symm hm0a_Out hOB hBB_lt hBM
  let m0c := m0b.setReg rBaseOut (m0b.regs rBaseA)
  let m0 := m0c.setReg rBaseA (m0c.regs rScale)
  have hm0_rest : (seqList [.copy rBaseA rBaseOut, .copy rScale rBaseA]).ExecIn m0b m0 2 B M := by
    have q1 := execIn_copy (src := rBaseA) (dst := rBaseOut) bdm0b
    have q2 := execIn_copy (src := rScale) (dst := rBaseA) (q1.choose_spec.2.invariants).2.1
    exact (q1.seq q2).mono (by omega) le_rfl le_rfl
  have bdm0 : m0.Bounded B M := (hm0_rest.choose_spec.2.invariants).2.1
  have hinit28 : (seqList [
      seqList [.setConst rZ0 2, .mul rZ0 rPow rScale],
      progMatScalar,
      seqList [.copy rBaseA rScale, .copy rBaseOut rBaseA, .copy rBaseB rBaseOut],
      progMatCopy,
      seqList [.copy rBaseA rBaseOut, .copy rScale rBaseA]
    ]).ExecIn p0 m0 (d * (d * 23 + 14) + 13) B M :=
    (hi12.seq (hm0a_ex.seq (hj13.seq (hm0b_ex.seq hm0_rest)))).mono (by ring_nf; omega) le_rfl le_rfl
  let s0 := liftRegs emb28 s.regs m0
  have hs0_ex := mapRegs_execIn emb28_injective hinit28 s.regs hs_bd.1
  rw [liftRegs_proj28] at hs0_ex
  have hs0_bd : s0.Bounded B M := liftRegs_bounded bdm0 hs_bd.1
  have houtside : ∀ r : Fin 31, (28 ≤ r.val) → ∀ r₁ : Fin 28, emb28 r₁ ≠ r := by
    intro r hr r₁ h; have := r₁.isLt; rw [← h] at hr; simp [emb28] at hr; omega
  have hs0_K : s0.regs rIterBound = K := by
    rw [liftRegs_apply_outside _ _ _ (houtside rIterBound (by decide)), hK]
  -- Loop invariant at iteration `j ≤ K`
  let Inv : ℕ → RAMState 31 → Prop := fun j u =>
    u.Bounded B M ∧ u.regs rIterIdx = j ∧ u.regs rIterBound = K ∧
    u.regs rIterCond = (if j < K then 1 else 0) ∧
    u.regs (emb28 rD) = d ∧ u.regs (emb28 rPow) = 2 ^ L ∧
    u.regs (emb28 rBaseA) = baseA ∧ u.regs (emb28 rBaseB) = baseB ∧
    u.regs (emb28 rBaseOut) = baseOut ∧
    u.regs (emb28 rBaseT1) = baseT1 ∧ u.regs (emb28 rBaseT2) = baseT2 ∧
    MatAt u.mem baseA d A_int ∧
    MatAt u.mem baseB d (invSqrtIter L j A_int) ∧
    MatAt u.mem baseOut d (invSqrtIter L j A_int) ∧
    (∀ addr : ℕ,
      (addr < baseB ∨ baseB + d * d ≤ addr) →
      (addr < baseOut ∨ baseOut + d * d ≤ addr) →
      (addr < baseT1 ∨ baseT1 + d * d ≤ addr) →
      (addr < baseT2 ∨ baseT2 + d * d ≤ addr) →
      memRead u.mem addr = memRead s.mem addr) ∧
    u.inp = s.inp ∧ u.out = s.out
  have hloop := forLoop_execIn rIterIdx rIterBound rIterCond (by decide) (by decide) (by decide)
    (mapRegs emb28 (seqList [
      progInvSqrtStep,
      seqList [.copy rBaseA rScale, .copy rBaseOut rBaseA, .copy rBaseB rBaseOut],
      progMatCopy,
      seqList [.copy rBaseA rBaseOut, .copy rScale rBaseA]
    ]))
    K stepCost B M (by omega) hKB Inv
    (by
      intro j hj u hU
      obtain ⟨ubd, uIdx, uBnd, uCond, uD, uPow, uBA, uBB, uBO, uBT1, uBT2,
        uMatA, uMatB, uMatO, uAg, uIn, uOut⟩ := hU
      have uCond1 : u.regs rIterCond = 1 := by simp [uCond, hj]
      refine ⟨ubd, uIdx, uBnd, uCond1, ?_⟩
      obtain ⟨v1, hv1_ex, bdv1, hv1_A, _, hv1_Out, hv1_ag, hv1D, hv1P, hv1A, hv1B, hv1O, hv1T1, hv1T2,
          hv1in, hv1out⟩ :=
        progInvSqrtStep_execIn (s := proj28 u) hd (proj28_bounded ubd) hB hdB
          uD uPow uBA uBB uBO uBT1 uBT2
          hd_AO hd_AT1 hd_AT2 hd_BO hd_BT1 hd_BT2 hd_OT1 hd_OT2 hd_T12
          hAB hBB_lt hOB hT1B hT2B hOM hT1M hT2M uMatA uMatB hAV (hIterV j hj) h2L_le_V hV_bound
      let w1 := v1.setReg rScale (v1.regs rBaseA)
      let w2 := w1.setReg rBaseA (w1.regs rBaseOut)
      let w3 := w2.setReg rBaseOut (w2.regs rBaseB)
      have hw13 : (seqList [.copy rBaseA rScale, .copy rBaseOut rBaseA, .copy rBaseB rBaseOut]).ExecIn v1 w3 3 B M := by
        have q1 := execIn_copy (src := rBaseA) (dst := rScale) bdv1
        have q2 := execIn_copy (src := rBaseOut) (dst := rBaseA) (q1.choose_spec.2.invariants).2.1
        have q3 := execIn_copy (src := rBaseB) (dst := rBaseOut) (q2.choose_spec.2.invariants).2.1
        exact (q1.seq (q2.seq q3)).mono (by omega) le_rfl le_rfl
      have bdw3 : w3.Bounded B M := (hw13.choose_spec.2.invariants).2.1
      obtain ⟨v2, hv2_ex, bdv2, hv2_B, hv2_ag, hv2_low, hv2in, hv2out⟩ :=
        progMatCopy_execIn (s := w3) (A := invSqrtStep L A_int (invSqrtIter L j A_int)) bdw3 (by omega) hdB
          (by simp [w3, w2, w1, hv1D]) (by simp [w3, w2, w1, hv1O]) (by simp [w3, w2, w1, hv1B])
          hd_BO.symm hv1_Out hOB hBB_lt hBM
      let z1 := v2.setReg rBaseOut (v2.regs rBaseA)
      let z2 := z1.setReg rBaseA (z1.regs rScale)
      have hz12 : (seqList [.copy rBaseA rBaseOut, .copy rScale rBaseA]).ExecIn v2 z2 2 B M := by
        have q1 := execIn_copy (src := rBaseA) (dst := rBaseOut) bdv2
        have q2 := execIn_copy (src := rScale) (dst := rBaseA) (q1.choose_spec.2.invariants).2.1
        exact (q1.seq q2).mono (by omega) le_rfl le_rfl
      have bdz2 : z2.Bounded B M := (hz12.choose_spec.2.invariants).2.1
      have hbody28 : (seqList [
          progInvSqrtStep,
          seqList [.copy rBaseA rScale, .copy rBaseOut rBaseA, .copy rBaseB rBaseOut],
          progMatCopy,
          seqList [.copy rBaseA rBaseOut, .copy rScale rBaseA]
        ]).ExecIn (proj28 u) z2 stepCost B M :=
        (hv1_ex.seq (hw13.seq (hv2_ex.seq hz12))).mono (by dsimp only [stepCost]; ring_nf; omega) le_rfl le_rfl
      let uMid := liftRegs emb28 u.regs z2
      have huMid_ex := mapRegs_execIn emb28_injective hbody28 u.regs ubd.1
      rw [liftRegs_proj28] at huMid_ex
      have bduMid : uMid.Bounded B M := liftRegs_bounded bdz2 ubd.1
      have huMid_idx : uMid.regs rIterIdx = j := by
        rw [liftRegs_apply_outside _ _ _ (houtside rIterIdx (by decide)), uIdx]
      have huMid_bnd : uMid.regs rIterBound = K := by
        rw [liftRegs_apply_outside _ _ _ (houtside rIterBound (by decide)), uBnd]
      refine ⟨uMid, huMid_ex, bduMid, huMid_idx, huMid_bnd, ?_⟩
      have h1_len : (bitsOfNat 1).length ≤ B := by simp [bitsOfNat]; omega
      have hj1_len : (bitsOfNat (j + 1)).length ≤ B := (bitsOfNat_length_mono (by omega : j + 1 ≤ K)).trans hKB
      have hcj_len : (bitsOfNat (if j + 1 < K then 1 else 0)).length ≤ B := by split_ifs <;> simp [bitsOfNat]; omega
      have hne_emb : ∀ r : Fin 28, emb28 r ≠ rIterIdx ∧ emb28 r ≠ rIterCond := fun r =>
        ⟨houtside rIterIdx (by decide) r, houtside rIterCond (by decide) r⟩
      have hstep_succ : invSqrtStep L A_int (invSqrtIter L j A_int) = invSqrtIter L (j + 1) A_int := by
        unfold invSqrtIter; rw [Function.iterate_succ_apply']
      refine ⟨((bduMid.setReg h1_len).setReg hj1_len).setReg hcj_len,
        by simp, by simp [huMid_bnd], by simp,
        by simp [uMid, liftRegs_apply_range emb28_injective, z2, z1, hv2_low rD (by decide), w3, w2, w1, hv1D],
        by simp [uMid, liftRegs_apply_range emb28_injective, z2, z1, hv2_low rPow (by decide), w3, w2, w1, hv1P],
        by simp [uMid, liftRegs_apply_range emb28_injective, z2, z1, hv2_low rScale (by decide), w3, w2, w1, hv1A],
        by simp [uMid, liftRegs_apply_range emb28_injective, z2, z1, hv2_low rBaseB (by decide), w3, w2, w1, hv1B],
        by simp [uMid, liftRegs_apply_range emb28_injective, z2, z1, hv2_low rBaseA (by decide), w3, w2, w1, hv1O],
        by simp [uMid, liftRegs_apply_range emb28_injective, z2, z1, hv2_low rBaseT1 (by decide), w3, w2, w1, hv1T1],
        by simp [uMid, liftRegs_apply_range emb28_injective, z2, z1, hv2_low rBaseT2 (by decide), w3, w2, w1, hv1T2],
        by simpa [uMid, liftRegs, z2, z1] using matAt_of_agreeOutside hd_AB hv2_ag hv1_A,
        by simpa [uMid, liftRegs, z2, z1, hstep_succ] using hv2_B,
        by
          have hO := matAt_of_agreeOutside hd_BO.symm hv2_ag hv1_Out
          simpa [uMid, liftRegs, z2, z1, hstep_succ] using hO,
        fun addr hB_out hO hT1 hT2 => by
          change memRead v2.mem addr = memRead s.mem addr
          rw [hv2_ag addr hB_out]
          change memRead v1.mem addr = memRead s.mem addr
          rw [hv1_ag addr hO hT1 hT2]
          exact uAg addr hB_out hO hT1 hT2,
        by simp [uMid, liftRegs, z2, z1, hv2in, w3, w2, w1, hv1in, proj28, uIn],
        by simp [uMid, liftRegs, z2, z1, hv2out, w3, w2, w1, hv1out, proj28, uOut]⟩)
    (fun u hU => ⟨hU.1, by simp [hU.2.2.2.1]⟩)
    hs0_bd hs0_K
    (by
      have h0_len : (bitsOfNat 0).length ≤ B := by simp [bitsOfNat]
      have hc0_len : (bitsOfNat (if 0 < K then 1 else 0)).length ≤ B := by split_ifs <;> simp [bitsOfNat]; omega
      refine ⟨(hs0_bd.setReg h0_len).setReg hc0_len,
        by simp, by simp [hs0_K], by simp,
        by simp [s0, liftRegs_apply_range emb28_injective, m0, m0c, hm0b_low rD (by decide),
            j3, j2, j1, hm0a_low rD (by decide), i2, i1, p0, proj28, hD],
        by simp [s0, liftRegs_apply_range emb28_injective, m0, m0c, hm0b_low rPow (by decide),
            j3, j2, j1, hm0a_low rPow (by decide), i2, i1, p0, proj28, hPow],
        by simp [s0, liftRegs_apply_range emb28_injective, m0, m0c, hm0b_low rScale (by decide),
            j3, j2, j1, hm0a_low rBaseA (by decide), i2, i1, p0, proj28, hBA],
        by simp [s0, liftRegs_apply_range emb28_injective, m0, m0c, hm0b_low rBaseB (by decide),
            j3, j2, j1, hm0a_low rBaseB (by decide), i2, i1, p0, proj28, hBB],
        by simp [s0, liftRegs_apply_range emb28_injective, m0, m0c, hm0b_low rBaseA (by decide),
            j3, j2, j1, hm0a_low rBaseOut (by decide), i2, i1, p0, proj28, hBO],
        by simp [s0, liftRegs_apply_range emb28_injective, m0, m0c, hm0b_low rBaseT1 (by decide),
            j3, j2, j1, hm0a_low rBaseT1 (by decide), i2, i1, p0, proj28, hBT1],
        by simp [s0, liftRegs_apply_range emb28_injective, m0, m0c, hm0b_low rBaseT2 (by decide),
            j3, j2, j1, hm0a_low rBaseT2 (by decide), i2, i1, p0, proj28, hBT2],
        by simpa [s0, liftRegs, m0, m0c] using
            matAt_of_agreeOutside hd_AB hm0b_ag (matAt_of_agreeOutside hd_AO hm0a_ag hA),
        by simpa [s0, liftRegs, m0, m0c, invSqrtIter] using hm0b_B,
        by simpa [s0, liftRegs, m0, m0c, invSqrtIter, intMatId] using matAt_of_agreeOutside hd_BO.symm hm0b_ag hm0a_Out,
        fun addr hB_out hO _ _ => by
          change memRead m0b.mem addr = memRead s.mem addr
          rw [hm0b_ag addr hB_out]
          change memRead m0a.mem addr = memRead s.mem addr
          exact hm0a_ag addr hO,
        by simp [s0, liftRegs, m0, m0c, hm0b_in, j3, j2, j1, hm0a_in, i2, i1, p0, proj28],
        by simp [s0, liftRegs, m0, m0c, hm0b_out, j3, j2, j1, hm0a_out, i2, i1, p0, proj28]⟩)
  obtain ⟨s', hI', hex⟩ := hloop
  refine ⟨s', hs0_ex.seq hex, hI'.1, hI'.2.2.2.2.2.2.2.2.2.2.2.1,
    hI'.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hI'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hI'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hI'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end PolyRAMInfra

end QMC.QMA.SpectralApprox
