import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import QMC.QMA.Classes
import QMC.QMA.TM2Core
import QMC.Reduction.ConcreteQMA

/-!
# Exact Gate Compilers and Parallel Majority QMA Amplification

Complete, verified implementation of:
1. Circuit & verifier matrix foundations (`Instr.matrix_unitary`, `circuitMatrix_unitary`,
   `circuitMatrix_append`, `acceptanceOperator_isHermitian`, `acceptanceOperator_posSemidef`,
   `acceptanceOperator_le_one`, and spectral / pure-state Rayleigh quotient equivalences for
   `AcceptsSomeProof` and `AcceptsAllProofsAtMost`).
2. Exact `DyadicCompiler` (`gatesHP → gatesG2`, Aharonov real simulation) with exact acceptance
   preservation and polynomial-time TM2 uniformity (`UniformOnVerifierCodes`).
3. Exact `HTCompiler` (`gatesG2 → gatesHT`, Takeuchi clean-workspace gadgets) with exact
   acceptance operator equality and polynomial-time TM2 uniformity.
4. Exact `ReverseCompiler` (`gatesHT → gatesHP`, 17-gate zero-ancilla `Toffoli` over `{H, Λ(P)}`)
   with exact acceptance operator equality and polynomial-time TM2 uniformity.
5. General parallel threshold and majority QMA amplification (`thresholdVerifierG2`,
   `majorityVerifierG2`, `majorityVerifierHT`, `majorityVerifierHP`) with exact spectral
   diagonalization, stochastic dominance, and Chernoff–Hoeffding tail bounds.
-/

open Matrix
open scoped Kronecker ComplexOrder BigOperators
set_option backward.isDefEq.respectTransparency false

namespace QMC.QMA.GateCompilers

open QAlgorithms.Complexity
open QMAPerfectCompleteness.Main
open QMAPerfectCompleteness.Uniformity

/-! ## Section 1: Circuit & Verifier Matrix Basics and Spectral Characterization -/

section Basics

/-- Split basis bits into the target bits of an instruction and untouched bits. -/
noncomputable def splitTargets {r n : ℕ} (e : Fin r ↪ Fin n) :
    Basis n ≃ Basis r × ({w : Fin n // w ∉ Set.range e} → Bool) := by
  classical
  let f : Basis n → Basis r × ({w : Fin n // w ∉ Set.range e} → Bool) :=
    fun x => (x ∘ e, fun w => x w)
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    funext w
    by_cases hw : w ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hw
      exact congrFun (congrArg Prod.fst h) a
    · exact congrFun (congrArg Prod.snd h) ⟨w, hw⟩
  · rintro ⟨a, b⟩
    let x : Basis n := fun w => if hw : w ∈ Set.range e then a (Classical.choose hw) else b ⟨w, hw⟩
    refine ⟨x, ?_⟩
    apply Prod.ext
    · funext j
      have hj : e j ∈ Set.range e := ⟨j, rfl⟩
      have hc : Classical.choose hj = j := e.injective (Classical.choose_spec hj)
      change (if hw : e j ∈ Set.range e then a (Classical.choose hw) else b ⟨e j, hw⟩) = a j
      rw [dif_pos hj, hc]
    · funext j
      change (if hw : (j : Fin n) ∈ Set.range e then a (Classical.choose hw) else b ⟨j, hw⟩) = b j
      simp [j.2]

@[simp] theorem splitTargets_fst {r n : ℕ} (e : Fin r ↪ Fin n) (x : Basis n) :
    (splitTargets e x).1 = x ∘ e := rfl

@[simp] theorem splitTargets_snd {r n : ℕ} (e : Fin r ↪ Fin n) (x : Basis n)
    (w : {w : Fin n // w ∉ Set.range e}) : (splitTargets e x).2 w = x w := rfl

lemma unaffected_iff {r n : ℕ} (e : Fin r ↪ Fin n) (x y : Basis n) :
    (∀ w, (∀ a, e a ≠ w) → y w = x w) ↔ (splitTargets e y).2 = (splitTargets e x).2 := by
  classical
  constructor
  · intro h
    funext w
    exact h w (by simpa [Set.mem_range] using w.2)
  · intro h w hw
    exact congrFun h ⟨w, by simpa [Set.mem_range] using hw⟩

lemma instr_eq_submatrix {G : GateSet} {n : ℕ} (i : Instr G n) :
    i.matrix = (((G.get i.gate).matrix ⊗ₖ
      (1 : Matrix ({w : Fin n // w ∉ Set.range i.targets} → Bool)
        ({w : Fin n // w ∉ Set.range i.targets} → Bool) ℂ)).submatrix
      (splitTargets i.targets) (splitTargets i.targets)) := by
  classical
  ext y x
  simp only [Instr.matrix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    splitTargets_fst, Matrix.one_apply]
  by_cases h : ∀ w, (∀ a, i.targets a ≠ w) → y w = x w
  · have hr := (unaffected_iff i.targets x y).mp h
    rw [if_pos h, if_pos hr, mul_one]
  · have hr : (splitTargets i.targets y).2 ≠ (splitTargets i.targets x).2 :=
      mt (unaffected_iff i.targets x y).mpr h
    rw [if_neg h, if_neg hr, mul_zero]

lemma submatrix_unitary {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Matrix β β ℂ) (hA : A ∈ Matrix.unitaryGroup β ℂ) :
    A.submatrix e e ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix] at hA ⊢
  rw [Matrix.submatrix_mul_equiv A Aᴴ e e e, hA]
  simp

lemma kronecker_unitary {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix β β ℂ)
    (hA : A ∈ Matrix.unitaryGroup α ℂ) (hB : B ∈ Matrix.unitaryGroup β ℂ) :
    A ⊗ₖ B ∈ Matrix.unitaryGroup (α × β) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA hB ⊢
  simp only [Matrix.star_eq_conjTranspose] at hA hB
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

lemma kronecker_identity_unitary {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℂ) (hA : A ∈ Matrix.unitaryGroup α ℂ) :
    A ⊗ₖ (1 : Matrix β β ℂ) ∈ Matrix.unitaryGroup (α × β) ℂ :=
  kronecker_unitary A 1 hA (one_mem _)

/-- Every placed instruction has a unitary matrix on the full register. -/
theorem Instr.matrix_unitary {G : GateSet} {n : ℕ} (i : Instr G n) :
    i.matrix ∈ Matrix.unitaryGroup (Basis n) ℂ := by
  classical
  rw [instr_eq_submatrix]
  exact submatrix_unitary _ _ (kronecker_identity_unitary _ (G.get i.gate).unitary)

/-- The matrix of any circuit is unitary. -/
theorem circuitMatrix_unitary {G : GateSet} {n : ℕ} (gs : List (Instr G n)) :
    circuitMatrix gs ∈ Matrix.unitaryGroup (Basis n) ℂ := by
  induction gs with
  | nil => exact one_mem _
  | cons g gs ih => exact mul_mem ih (Instr.matrix_unitary g)

/-- Concatenation of circuits corresponds to reversed matrix multiplication (`gs₁` acts first). -/
theorem circuitMatrix_append {G : GateSet} {n : ℕ} (gs₁ gs₂ : List (Instr G n)) :
    circuitMatrix (gs₁ ++ gs₂) = circuitMatrix gs₂ * circuitMatrix gs₁ := by
  induction gs₁ with
  | nil => simp [circuitMatrix]
  | cons g gs ih =>
    simp only [List.cons_append, circuitMatrix, ih, Matrix.mul_assoc]

@[simp] theorem circuitMatrix_nil {G : GateSet} {n : ℕ} :
    circuitMatrix ([] : List (Instr G n)) = 1 := rfl

@[simp] theorem circuitMatrix_singleton {G : GateSet} {n : ℕ} (g : Instr G n) :
    circuitMatrix [g] = g.matrix := by
  simp [circuitMatrix]

/-- Lifting an instruction along an embedding `e : Fin r ↪ Fin n` acts as `i.matrix` on the
    `e`-wires and identity on untouched wires. -/
lemma instr_mapWires_apply {G : GateSet} {r n : ℕ} (e : Fin r ↪ Fin n) (i : Instr G r)
    (y x : Basis n) :
    (Instr.mapWires e i).matrix y x =
      if ∀ w, (∀ a, e a ≠ w) → y w = x w then i.matrix (y ∘ e) (x ∘ e) else 0 := by
  rcases i with ⟨g, t⟩
  change (if ∀ w, (∀ a, e (t a) ≠ w) → y w = x w then
      (G.get g).matrix (y ∘ (t.trans e)) (x ∘ (t.trans e)) else 0) =
    if ∀ w, (∀ a, e a ≠ w) → y w = x w then
      (if ∀ a, (∀ b, t b ≠ a) → (y ∘ e) a = (x ∘ e) a then
        (G.get g).matrix ((y ∘ e) ∘ t) ((x ∘ e) ∘ t) else 0) else 0
  by_cases hOut : ∀ w, (∀ a, e a ≠ w) → y w = x w
  · rw [if_pos hOut]
    by_cases hIn : ∀ a, (∀ b, t b ≠ a) → (y ∘ e) a = (x ∘ e) a
    · rw [if_pos hIn]
      have hAll : ∀ w, (∀ a, e (t a) ≠ w) → y w = x w := by
        intro w hw
        by_cases hmem : ∃ a, e a = w
        · obtain ⟨a, rfl⟩ := hmem
          exact hIn a (fun b hb => hw b (congrArg e hb))
        · push_neg at hmem
          exact hOut w hmem
      rw [if_pos hAll]
      rfl
    · rw [if_neg hIn]
      have hNotAll : ¬ ∀ w, (∀ a, e (t a) ≠ w) → y w = x w := by
        intro hAll
        apply hIn
        intro a ha
        exact hAll (e a) (fun b hb => ha b (e.injective hb))
      rw [if_neg hNotAll]
  · rw [if_neg hOut]
    have hNotAll : ¬ ∀ w, (∀ a, e (t a) ≠ w) → y w = x w := by
      intro hAll
      apply hOut
      intro w hw
      exact hAll w (fun b => hw (t b))
    rw [if_neg hNotAll]

/-- Lifting a whole circuit along an embedding `e : Fin r ↪ Fin n` corresponds to tensoring
    `circuitMatrix gs` with the identity on the untouched wires. -/
theorem circuitMatrix_mapWires {G : GateSet} {r n : ℕ} (e : Fin r ↪ Fin n)
    (gs : List (Instr G r)) :
    circuitMatrix (gs.map (Instr.mapWires e)) =
      ((circuitMatrix gs ⊗ₖ
        (1 : Matrix ({w : Fin n // w ∉ Set.range e} → Bool)
          ({w : Fin n // w ∉ Set.range e} → Bool) ℂ)).submatrix
        (splitTargets e) (splitTargets e)) := by
  classical
  induction gs with
  | nil =>
    ext y x
    simp only [List.map_nil, circuitMatrix, Matrix.one_kronecker_one, Matrix.submatrix_apply,
      Matrix.one_apply, Equiv.apply_eq_iff_eq]
  | cons g gs ih =>
    rw [List.map_cons, circuitMatrix, circuitMatrix, ih]
    have hg : (Instr.mapWires e g).matrix =
        ((g.matrix ⊗ₖ
          (1 : Matrix ({w : Fin n // w ∉ Set.range e} → Bool)
            ({w : Fin n // w ∉ Set.range e} → Bool) ℂ)).submatrix
          (splitTargets e) (splitTargets e)) := by
      ext y x
      rw [instr_mapWires_apply]
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, splitTargets_fst,
        Matrix.one_apply]
      by_cases h : ∀ w, (∀ a, e a ≠ w) → y w = x w
      · rw [if_pos h, if_pos ((unaffected_iff e x y).mp h), mul_one]
      · rw [if_neg h, if_neg (mt (unaffected_iff e x y).mpr h), mul_zero]
    rw [hg, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Relabeling wires along a bijection `e : Fin r ≃ Fin n` simply conjugates `circuitMatrix`
    by the induced basis equivalence. -/
theorem circuitMatrix_mapWires_equiv {G : GateSet} {r n : ℕ} (e : Fin r ≃ Fin n)
    (gs : List (Instr G r)) :
    circuitMatrix (gs.map (Instr.mapWires e.toEmbedding)) =
      (circuitMatrix gs).submatrix (fun x => x ∘ e) (fun x => x ∘ e) := by
  rw [circuitMatrix_mapWires e.toEmbedding gs]
  ext y x
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, splitTargets_fst,
    Matrix.one_apply]
  have hsub : (splitTargets e.toEmbedding y).2 = (splitTargets e.toEmbedding x).2 := by
    funext ⟨w, hw⟩
    exact False.elim (hw ⟨e.symm w, e.apply_symm_apply w⟩)
  rw [if_pos hsub, mul_one]
  rfl

/-- Verifier `ancillaZero` is an isometry: `ancillaZeroᴴ * ancillaZero = 1`. -/
theorem ancillaZero_isometry {G : GateSet} (V : Verifier G) :
    V.ancillaZeroᴴ * V.ancillaZero = 1 := by
  ext p' p
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Verifier.ancillaZero,
    Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (V.initialState p)]
  · by_cases h : p' = p
    · subst h; simp
    · have hne : V.initialState p ≠ V.initialState p' := by
        intro heq
        apply h
        funext i
        have := congrFun heq (Fin.castAdd V.ancillaQubits i)
        simpa [Verifier.initialState, Fin.append_left] using this.symm
      simp [hne, h]
  · intro w _ hw
    simp [hw]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma acceptProjector_isHermitian {G : GateSet} (V : Verifier G) :
    V.acceptProjector.IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, Verifier.acceptProjector, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h; by_cases ho : x V.output <;> simp [ho]
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

lemma acceptProjector_sq {G : GateSet} (V : Verifier G) :
    V.acceptProjector * V.acceptProjector = V.acceptProjector := by
  ext y x
  simp only [Verifier.acceptProjector, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; by_cases ho : y V.output <;> simp [ho]
  · simp [h]

/-- Factored form `E = Bᴴ * B` where `B = acceptProjector * unitary * ancillaZero`. -/
noncomputable def acceptFactor {G : GateSet} (V : Verifier G) :
    Matrix V.Wire V.Proof ℂ :=
  V.acceptProjector * V.unitary * V.ancillaZero

theorem acceptanceOperator_eq_conjTranspose_mul {G : GateSet} (V : Verifier G) :
    V.acceptanceOperator = (acceptFactor V)ᴴ * acceptFactor V := by
  unfold Verifier.acceptanceOperator acceptFactor
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (acceptProjector_isHermitian V).eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V.acceptProjector V.acceptProjector, acceptProjector_sq V]

/-- The acceptance operator `E` is positive semidefinite. -/
theorem acceptanceOperator_posSemidef {G : GateSet} (V : Verifier G) :
    V.acceptanceOperator.PosSemidef := by
  rw [acceptanceOperator_eq_conjTranspose_mul V]
  exact Matrix.posSemidef_conjTranspose_mul_self (acceptFactor V)

/-- The acceptance operator `E` is Hermitian. -/
theorem acceptanceOperator_isHermitian {G : GateSet} (V : Verifier G) :
    V.acceptanceOperator.IsHermitian :=
  (acceptanceOperator_posSemidef V).isHermitian

/-- `1 - E` is positive semidefinite (i.e. `E ⪯ 1`). -/
theorem acceptanceOperator_le_one {G : GateSet} (V : Verifier G) :
    (1 - V.acceptanceOperator).PosSemidef := by
  let Pcomp : Matrix V.Wire V.Wire ℂ := Matrix.diagonal fun w => if w V.output then 0 else 1
  have hPadd : V.acceptProjector + Pcomp = 1 := by
    ext y x
    simp only [Matrix.add_apply, Verifier.acceptProjector, Pcomp, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases h : y = x
    · subst h; by_cases ho : y V.output <;> simp [ho]
    · simp [h]
  have hPherm : Pcomp.IsHermitian := by
    ext y x
    simp only [Matrix.conjTranspose_apply, Pcomp, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; by_cases ho : x V.output <;> simp [ho]
    · simp [h, Ne.symm h]
  have hPsq : Pcomp * Pcomp = Pcomp := by
    ext y x
    simp only [Pcomp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases h : y = x
    · subst h; by_cases ho : y V.output <;> simp [ho]
    · simp [h]
  let B' : Matrix V.Wire V.Proof ℂ := Pcomp * V.unitary * V.ancillaZero
  have hU : V.unitaryᴴ * V.unitary = 1 := by
    have hu := circuitMatrix_unitary V.gates
    rw [Matrix.mem_unitaryGroup_iff'] at hu
    simpa [Verifier.unitary, Matrix.star_eq_conjTranspose] using hu
  have hEq : 1 - V.acceptanceOperator = B'ᴴ * B' := by
    have hsum : V.acceptanceOperator + B'ᴴ * B' = 1 := by
      have hB' : B'ᴴ * B' = V.ancillaZeroᴴ * V.unitaryᴴ * Pcomp * V.unitary * V.ancillaZero := by
        simp only [B', Matrix.conjTranspose_mul, hPherm.eq, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Pcomp Pcomp, hPsq]
      rw [hB']
      unfold Verifier.acceptanceOperator
      calc V.ancillaZeroᴴ * V.unitaryᴴ * V.acceptProjector * V.unitary * V.ancillaZero +
            V.ancillaZeroᴴ * V.unitaryᴴ * Pcomp * V.unitary * V.ancillaZero
          = V.ancillaZeroᴴ * V.unitaryᴴ * (V.acceptProjector + Pcomp) * V.unitary * V.ancillaZero := by
            simp only [Matrix.mul_add, Matrix.add_mul]
        _ = V.ancillaZeroᴴ * (V.unitaryᴴ * V.unitary) * V.ancillaZero := by
            rw [hPadd, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = V.ancillaZeroᴴ * V.ancillaZero := by rw [hU, Matrix.mul_one]
        _ = 1 := ancillaZero_isometry V
    exact (eq_sub_of_add_eq' hsum).symm
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self B'

/-- Pure state density matrix `|ψ⟩⟨ψ|`. -/
def pureDensity {α : Type*} (ψ : α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

lemma pureDensity_posSemidef {α : Type*} [Fintype α] [DecidableEq α] (ψ : α → ℂ) :
    (pureDensity ψ).PosSemidef := by
  let v : Matrix α Unit ℂ := Matrix.of fun i _ => ψ i
  have hv : pureDensity ψ = v * vᴴ := by
    ext i j
    simp [pureDensity, v, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hv]
  exact Matrix.posSemidef_self_mul_conjTranspose v

lemma pureDensity_trace {α : Type*} [Fintype α] (ψ : α → ℂ) :
    (pureDensity ψ).trace = ∑ i, ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, pureDensity, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma trace_mul_pureDensity {α : Type*} [Fintype α] (A : Matrix α α ℂ) (ψ : α → ℂ) :
    (A * pureDensity ψ).trace = star ψ ⬝ᵥ (A *ᵥ ψ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureDensity, Matrix.of_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma pureDensity_isProofState {G : GateSet} (V : Verifier G) (ψ : V.Proof → ℂ)
    (hnorm : ∑ p, ‖ψ p‖ ^ 2 = 1) : V.IsProofState (pureDensity ψ) := by
  refine ⟨pureDensity_posSemidef ψ, ?_⟩
  rw [pureDensity_trace, ← Complex.ofReal_sum, hnorm, Complex.ofReal_one]

lemma acceptProb_pureDensity {G : GateSet} (V : Verifier G) (ψ : V.Proof → ℂ) :
    V.acceptProb (pureDensity ψ) = (star ψ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ)).re := by
  unfold Verifier.acceptProb
  rw [trace_mul_pureDensity]

/-- Diagonalizing a Hermitian matrix `A` gives its exact trace pairing with any PSD matrix `ρ`
    as a weighted sum of eigenvalues with weights `w i = (Uᴴ * ρ * U) i i ≥ 0` summing to `Tr ρ`. -/
lemma hermitian_trace_mul_psd {α : Type*} [Fintype α] [DecidableEq α]
    {A ρ : Matrix α α ℂ} (hA : A.IsHermitian) (hρ : ρ.PosSemidef) :
    ∃ (w : α → ℝ), (∀ i, 0 ≤ w i) ∧ (∑ i, w i = ρ.trace.re) ∧
      (A * ρ).trace.re = ∑ i, w i * hA.eigenvalues i := by
  let U : Matrix α α ℂ := (hA.eigenvectorUnitary : Matrix α α ℂ)
  have hU_mul : U * Uᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose] using h
  let D : Matrix α α ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hspec : A = U * D * Uᴴ := by
    have hs := hA.spectral_theorem
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hs
  let σ : Matrix α α ℂ := Uᴴ * ρ * U
  have hσ : σ.PosSemidef := hρ.conjTranspose_mul_mul_same U
  let w : α → ℝ := fun i => (σ i i).re
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    have hnn := hσ.diag_nonneg (i := i)
    exact (RCLike.nonneg_iff.mp hnn).1
  · have htr : σ.trace = ρ.trace := by
      calc σ.trace = (Uᴴ * (ρ * U)).trace := by simp [σ, Matrix.mul_assoc]
        _ = (ρ * U * Uᴴ).trace := by rw [Matrix.trace_mul_comm]
        _ = (ρ * (U * Uᴴ)).trace := by simp [Matrix.mul_assoc]
        _ = ρ.trace := by rw [hU_mul, Matrix.mul_one]
    rw [← htr]
    simp [Matrix.trace, w]
  · have htr : (A * ρ).trace = (D * σ).trace := by
      calc (A * ρ).trace
          = (U * (D * Uᴴ * ρ)).trace := by rw [hspec]; simp [Matrix.mul_assoc]
        _ = ((D * Uᴴ * ρ) * U).trace := Matrix.trace_mul_comm _ _
        _ = (D * σ).trace := by simp [σ, Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag_apply, D, Matrix.diagonal_mul, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [w, mul_comm]

/-- Eigenvector basis columns of a Hermitian matrix are unit vectors with Rayleigh quotient equal
    to the corresponding eigenvalue. -/
lemma hermitian_eigenvector_norm_sq {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (i : α) :
    ∑ x : α, ‖(hA.eigenvectorBasis i : EuclideanSpace ℂ α) x‖ ^ 2 = 1 := by
  have h1 := hA.eigenvectorBasis.orthonormal.1 i
  rw [EuclideanSpace.norm_eq] at h1
  have hsq : Real.sqrt (∑ x : α, ‖(hA.eigenvectorBasis i : EuclideanSpace ℂ α) x‖ ^ 2) ^ 2 = 1 := by
    rw [h1]; norm_num
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)] at hsq

lemma hermitian_eigenvector_rayleigh {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (i : α) :
    (star (fun x => (hA.eigenvectorBasis i : EuclideanSpace ℂ α) x) ⬝ᵥ
      (A *ᵥ fun x => (hA.eigenvectorBasis i : EuclideanSpace ℂ α) x)) = (hA.eigenvalues i : ℂ) := by
  have heig : A *ᵥ (fun x => (hA.eigenvectorBasis i : EuclideanSpace ℂ α) x) =
      (hA.eigenvalues i : ℂ) • (fun x => (hA.eigenvectorBasis i : EuclideanSpace ℂ α) x) := by
    simpa [RCLike.ofReal_eq_complex_ofReal] using hA.mulVec_eigenvectorBasis i
  rw [heig, dotProduct_smul, smul_eq_mul]
  have hdot : (star (fun x => (hA.eigenvectorBasis i : EuclideanSpace ℂ α) x) ⬝ᵥ
      (fun x => (hA.eigenvectorBasis i : EuclideanSpace ℂ α) x)) = 1 := by
    simp only [dotProduct, Pi.star_apply]
    have hsum : ∑ x : α, star ((hA.eigenvectorBasis i : EuclideanSpace ℂ α) x) *
        (hA.eigenvectorBasis i : EuclideanSpace ℂ α) x =
        ((∑ x : α, ‖(hA.eigenvectorBasis i : EuclideanSpace ℂ α) x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hsum, hermitian_eigenvector_norm_sq hA i, Complex.ofReal_one]
  rw [hdot, mul_one]

/-- Every eigenvalue of `V.acceptanceOperator` lies in `[0, 1]`. -/
theorem acceptanceOperator_eigval_nonneg {G : GateSet} (V : Verifier G) (i : V.Proof) :
    0 ≤ (acceptanceOperator_isHermitian V).eigenvalues i :=
  (acceptanceOperator_posSemidef V).eigenvalues_nonneg i

theorem acceptanceOperator_eigval_le_one {G : GateSet} (V : Verifier G) (i : V.Proof) :
    (acceptanceOperator_isHermitian V).eigenvalues i ≤ 1 := by
  let ψ : V.Proof → ℂ := fun x =>
    ((acceptanceOperator_isHermitian V).eigenvectorBasis i : EuclideanSpace ℂ V.Proof) x
  have hnn := (acceptanceOperator_le_one V).dotProduct_mulVec_nonneg ψ
  have hray : star ψ ⬝ᵥ ((1 - V.acceptanceOperator) *ᵥ ψ) =
      ((1 - (acceptanceOperator_isHermitian V).eigenvalues i : ℝ) : ℂ) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have h1 : star ψ ⬝ᵥ ψ = 1 := by
      simp only [dotProduct, Pi.star_apply]
      have hsum : ∑ x : V.Proof, star (ψ x) * ψ x = ((∑ x : V.Proof, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hsum, hermitian_eigenvector_norm_sq (acceptanceOperator_isHermitian V) i, Complex.ofReal_one]
    rw [h1, hermitian_eigenvector_rayleigh (acceptanceOperator_isHermitian V) i]
    push_cast; ring
  rw [hray] at hnn
  have hre : 0 ≤ 1 - (acceptanceOperator_isHermitian V).eigenvalues i := by
    simpa using (RCLike.nonneg_iff.mp hnn).1
  linarith

/-- Spectral characterization of `AcceptsSomeProof`: some proof achieves probability `≥ c` iff
    some eigenvalue of `E` is `≥ c`. -/
theorem acceptsSomeProof_iff_exists_eigval {G : GateSet} (V : Verifier G) (c : ℝ) :
    V.AcceptsSomeProof c ↔ ∃ i : V.Proof, c ≤ (acceptanceOperator_isHermitian V).eigenvalues i := by
  constructor
  · rintro ⟨ρ, ⟨hρ_psd, hρ_tr⟩, hc⟩
    obtain ⟨w, hw_nn, hw_sum, hprob⟩ :=
      hermitian_trace_mul_psd (acceptanceOperator_isHermitian V) hρ_psd
    rw [hρ_tr, Complex.one_re] at hw_sum
    change c ≤ (V.acceptanceOperator * ρ).trace.re at hc
    rw [hprob] at hc
    by_contra hlt
    push_neg at hlt
    have hstrict : ∑ i : V.Proof, w i * (acceptanceOperator_isHermitian V).eigenvalues i < c := by
      have h1 : ∑ i : V.Proof, w i * (acceptanceOperator_isHermitian V).eigenvalues i <
          ∑ i : V.Proof, w i * c := by
        apply Finset.sum_lt_sum
        · intro i _
          exact mul_le_mul_of_nonneg_left (le_of_lt (hlt i)) (hw_nn i)
        · have hpos : ∃ i ∈ (Finset.univ : Finset V.Proof), 0 < w i := by
            by_contra hall
            push_neg at hall
            have hz : ∑ i : V.Proof, w i = 0 :=
              Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hw_nn i)
            linarith
          obtain ⟨i, hi, hwi⟩ := hpos
          exact ⟨i, hi, mul_lt_mul_of_pos_left (hlt i) hwi⟩
      rw [← Finset.sum_mul, hw_sum, one_mul] at h1
      exact h1
    linarith
  · rintro ⟨i, hi⟩
    let ψ : V.Proof → ℂ := fun x =>
      ((acceptanceOperator_isHermitian V).eigenvectorBasis i : EuclideanSpace ℂ V.Proof) x
    refine ⟨pureDensity ψ, pureDensity_isProofState V ψ
      (hermitian_eigenvector_norm_sq (acceptanceOperator_isHermitian V) i), ?_⟩
    rw [acceptProb_pureDensity, hermitian_eigenvector_rayleigh (acceptanceOperator_isHermitian V) i,
      Complex.ofReal_re]
    exact hi

/-- Spectral characterization of `AcceptsAllProofsAtMost`: every proof has acceptance probability
    `≤ s` iff every eigenvalue of `E` is `≤ s`. -/
theorem acceptsAllProofsAtMost_iff_forall_eigval {G : GateSet} (V : Verifier G) (s : ℝ) :
    V.AcceptsAllProofsAtMost s ↔
      ∀ i : V.Proof, (acceptanceOperator_isHermitian V).eigenvalues i ≤ s := by
  constructor
  · intro hall i
    let ψ : V.Proof → ℂ := fun x =>
      ((acceptanceOperator_isHermitian V).eigenvectorBasis i : EuclideanSpace ℂ V.Proof) x
    have h := hall (pureDensity ψ)
      (pureDensity_isProofState V ψ
        (hermitian_eigenvector_norm_sq (acceptanceOperator_isHermitian V) i))
    rw [acceptProb_pureDensity, hermitian_eigenvector_rayleigh (acceptanceOperator_isHermitian V) i,
      Complex.ofReal_re] at h
    exact h
  · intro hall ρ ⟨hρ_psd, hρ_tr⟩
    obtain ⟨w, hw_nn, hw_sum, hprob⟩ :=
      hermitian_trace_mul_psd (acceptanceOperator_isHermitian V) hρ_psd
    rw [hρ_tr, Complex.one_re] at hw_sum
    change (V.acceptanceOperator * ρ).trace.re ≤ s
    rw [hprob]
    calc ∑ i : V.Proof, w i * (acceptanceOperator_isHermitian V).eigenvalues i
        ≤ ∑ i : V.Proof, w i * s :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hall i) (hw_nn i)
      _ = (∑ i : V.Proof, w i) * s := (Finset.sum_mul _ _ _).symm
      _ = s := by rw [hw_sum, one_mul]

/-- Pure-state Rayleigh quotient characterization of `AcceptsSomeProof`. -/
theorem acceptsSomeProof_iff_rayleigh {G : GateSet} (V : Verifier G) (c : ℝ) :
    V.AcceptsSomeProof c ↔
      ∃ ψ : V.Proof → ℂ, (∑ p, ‖ψ p‖ ^ 2 = 1) ∧
        c ≤ (star ψ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ)).re := by
  constructor
  · intro h
    rw [acceptsSomeProof_iff_exists_eigval] at h
    obtain ⟨i, hi⟩ := h
    let ψ : V.Proof → ℂ := fun x =>
      ((acceptanceOperator_isHermitian V).eigenvectorBasis i : EuclideanSpace ℂ V.Proof) x
    refine ⟨ψ, hermitian_eigenvector_norm_sq (acceptanceOperator_isHermitian V) i, ?_⟩
    rw [hermitian_eigenvector_rayleigh (acceptanceOperator_isHermitian V) i, Complex.ofReal_re]
    exact hi
  · rintro ⟨ψ, hnorm, hc⟩
    refine ⟨pureDensity ψ, pureDensity_isProofState V ψ hnorm, ?_⟩
    rwa [acceptProb_pureDensity]

/-- Pure-state Rayleigh quotient characterization of `AcceptsAllProofsAtMost`. -/
theorem acceptsAllProofsAtMost_iff_rayleigh {G : GateSet} (V : Verifier G) (s : ℝ) :
    V.AcceptsAllProofsAtMost s ↔
      ∀ ψ : V.Proof → ℂ, (∑ p, ‖ψ p‖ ^ 2 = 1) →
        (star ψ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ)).re ≤ s := by
  constructor
  · intro h ψ hnorm
    have hp := h (pureDensity ψ) (pureDensity_isProofState V ψ hnorm)
    rwa [acceptProb_pureDensity] at hp
  · intro h
    rw [acceptsAllProofsAtMost_iff_forall_eigval]
    intro i
    let ψ : V.Proof → ℂ := fun x =>
      ((acceptanceOperator_isHermitian V).eigenvectorBasis i : EuclideanSpace ℂ V.Proof) x
    have hi := h ψ (hermitian_eigenvector_norm_sq (acceptanceOperator_isHermitian V) i)
    rwa [hermitian_eigenvector_rayleigh (acceptanceOperator_isHermitian V) i, Complex.ofReal_re] at hi

/-- Uniformity condition for compiling verifier codes between gate sets. -/
def UniformOnVerifierCodes (G : GateSet) (code : Str → Str) : Prop :=
  ∀ (gen : Str → Str) (V : Str → Verifier G), PolyTimeComputable gen →
    (∀ x, gen x = (V x).encode) → PolyTimeComputable (fun x => code (gen x))

/-- Transporting `QMAClass` along a uniform compiler. -/
theorem qmaClass_transport {G H : GateSet} {c s c' s' : ℝ}
    (compile : Verifier G → Verifier H) (code : Str → Str)
    (hunif : UniformOnVerifierCodes G code)
    (henc : ∀ V : Verifier G, code V.encode = (compile V).encode)
    (hyes : ∀ V : Verifier G, V.AcceptsSomeProof c → (compile V).AcceptsSomeProof c')
    (hno : ∀ V : Verifier G, V.AcceptsAllProofsAtMost s → (compile V).AcceptsAllProofsAtMost s') :
    QMAClass G c s ⊆ QMAClass H c' s' := by
  rintro L ⟨gen, V, hgen, hVenc, hLyes, hLno⟩
  refine ⟨fun x => code (gen x), fun x => compile (V x), hunif gen V hgen hVenc, ?_, ?_, ?_⟩
  · intro x; dsimp only; rw [hVenc x, henc]
  · intro x hx; exact hyes (V x) (hLyes x hx)
  · intro x hx; exact hno (V x) (hLno x hx)

end Basics

/-! ## Section 1b: Executable Unary Circuit Encoding & Parser (`RawEncoding`) -/

namespace RawEncoding

def parseNat : Str → Option (ℕ × Str)
  | [] => none
  | false :: s => some (0, s)
  | true :: s => (parseNat s).map fun p => (p.1 + 1, p.2)

@[simp] theorem parseNat_encode (n : ℕ) (tail : Str) :
    parseNat (encNat n ++ tail) = some (n, tail) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [encNat, List.replicate_succ, parseNat, List.append_assoc] using ih

def parseWires (n : ℕ) : (r : ℕ) → Str → Option ((Fin r → Fin n) × Str)
  | 0, s => some (Fin.elim0, s)
  | r + 1, s => do
      let (a, s') ← parseNat s
      if ha : a < n then
        let (t, s'') ← parseWires n r s'
        pure (Fin.cons ⟨a, ha⟩ t, s'')
      else none

def wireCode {n r : ℕ} (t : Fin r → Fin n) : Str :=
  (List.ofFn fun i => encNat (t i).val).flatten

@[simp] theorem parseWires_encode {n : ℕ} (r : ℕ) (t : Fin r → Fin n) (tail : Str) :
    parseWires n r (wireCode t ++ tail) = some (t, tail) := by
  induction r with
  | zero =>
    simp only [wireCode, List.ofFn_zero, List.flatten_nil, List.nil_append, parseWires,
      Option.some.injEq, Prod.mk.injEq, and_true]
    funext i
    exact Fin.elim0 i
  | succ r ih =>
    have hi := ih (fun i => t i.succ)
    simp only [wireCode] at hi
    have hc : Fin.cons (t 0) (fun i => t i.succ) = t := Fin.cons_self_tail t
    simp [wireCode, List.ofFn_succ, List.append_assoc, parseWires, hi, (t 0).isLt, hc]

@[simp] theorem encNat_length (n : ℕ) : (encNat n).length = n + 1 := by simp [encNat]

structure Instruction where
  gate : ℕ
  wires : List ℕ
  deriving DecidableEq, Repr

structure Circuit where
  proofQubits : ℕ
  ancillaQubits : ℕ
  output : ℕ
  gates : List Instruction
  deriving DecidableEq, Repr

def Instruction.encode (i : Instruction) : Str := encNat i.gate ++ i.wires.flatMap encNat

def Circuit.encode (V : Circuit) : Str :=
  encNat V.proofQubits ++ encNat V.ancillaQubits ++
    encNat V.output ++ encNat V.gates.length ++ V.gates.flatMap Instruction.encode

def eraseInstr {G : GateSet} {n : ℕ} (i : Instr G n) : Instruction :=
  ⟨i.gate.val, List.ofFn fun a => (i.targets a).val⟩

def eraseVerifier {G : GateSet} (V : Verifier G) : Circuit :=
  ⟨V.proofQubits, V.ancillaQubits, V.output.val, V.gates.map eraseInstr⟩

@[simp] theorem eraseInstr_encode {G : GateSet} {n : ℕ} (i : Instr G n) :
    (eraseInstr i).encode = i.encode := by
  simp [eraseInstr, Instruction.encode, Instr.encode, List.flatMap_def, List.map_ofFn,
    Function.comp_def]

@[simp] theorem eraseVerifier_encode {G : GateSet} (V : Verifier G) :
    (eraseVerifier V).encode = V.encode := by
  simp [eraseVerifier, Circuit.encode, Verifier.encode, encodeGates, List.flatMap_map]

def CorrectTable (table : List ℕ) (G : GateSet) : Prop :=
  ∀ g : Fin G.length, table[g.val]? = some (G.get g).arity

def hpTable : List ℕ := [1, 2]
def g2Table : List ℕ := [1, 2, 3, 2]
def htTable : List ℕ := [1, 3]

@[simp] theorem hpTable_correct : CorrectTable hpTable gatesHP := by intro g; fin_cases g <;> rfl
@[simp] theorem g2Table_correct : CorrectTable g2Table gatesG2 := by intro g; fin_cases g <;> rfl
@[simp] theorem htTable_correct : CorrectTable htTable gatesHT := by intro g; fin_cases g <;> rfl

def parseInstruction (table : List ℕ) (n : ℕ) (s : Str) : Option (Instruction × Str) := do
  let (g, s') ← parseNat s
  let r ← table[g]?
  let (t, tail) ← parseWires n r s'
  if Function.Injective t then
    pure (⟨g, List.ofFn fun a => (t a).val⟩, tail)
  else none

@[simp] theorem parseInstruction_encode {G : GateSet} {n : ℕ} (table : List ℕ)
    (ht : CorrectTable table G) (i : Instr G n) (tail : Str) :
    parseInstruction table n (i.encode ++ tail) = some (eraseInstr i, tail) := by
  have hw := parseWires_encode (G.get i.gate).arity i.targets tail
  simp only [wireCode, List.get_eq_getElem] at hw
  simp [parseInstruction, Instr.encode, List.append_assoc, ht i.gate, hw, eraseInstr]
  exact i.targets.injective

def parseGateBody (table : List ℕ) (n : ℕ) : ℕ → Str → Option (List Instruction × Str)
  | 0, s => some ([], s)
  | k + 1, s => do
      let (i, s') ← parseInstruction table n s
      let (is, tail) ← parseGateBody table n k s'
      pure (i :: is, tail)

@[simp] theorem parseGateBody_encode {G : GateSet} {n : ℕ} (table : List ℕ)
    (ht : CorrectTable table G) (gs : List (Instr G n)) (tail : Str) :
    parseGateBody table n gs.length (gs.flatMap Instr.encode ++ tail) =
      some (gs.map eraseInstr, tail) := by
  induction gs with
  | nil => rfl
  | cons i gs ih => simp [parseGateBody, List.append_assoc, parseInstruction_encode table ht, ih]

def parseCircuit (table : List ℕ) (s : Str) : Option (Circuit × Str) := do
  let (m, s') ← parseNat s
  let (a, s'') ← parseNat s'
  let (o, s''') ← parseNat s''
  let (g, s'''') ← parseNat s'''
  if o < m + a then
    let (gs, tail) ← parseGateBody table (m + a) g s''''
    pure (⟨m, a, o, gs⟩, tail)
  else none

@[simp] theorem parseCircuit_encode {G : GateSet} (table : List ℕ) (ht : CorrectTable table G)
    (V : Verifier G) (tail : Str) :
    parseCircuit table (V.encode ++ tail) = some (eraseVerifier V, tail) := by
  simp [parseCircuit, Verifier.encode, encodeGates, List.append_assoc,
    parseGateBody_encode table ht, V.output.isLt, eraseVerifier]

def decodeCircuit (table : List ℕ) (s : Str) : Option Circuit := do
  let (V, tail) ← parseCircuit table s
  if tail = [] then some V else none

@[simp] theorem decodeCircuit_encode {G : GateSet} (table : List ℕ) (ht : CorrectTable table G)
    (V : Verifier G) : decodeCircuit table V.encode = some (eraseVerifier V) := by
  have h := parseCircuit_encode table ht V []
  simp only [List.append_nil] at h
  simp [decodeCircuit, h]

def compile (sourceTable : List ℕ) (transform : Circuit → Circuit) (fallback : Circuit)
    (s : Str) : Str :=
  ((decodeCircuit sourceTable s).map transform |>.getD fallback).encode

theorem compile_encode {G H : GateSet} (table : List ℕ) (ht : CorrectTable table G)
    (transform : Circuit → Circuit) (fallback : Circuit)
    (semantic : Verifier G → Verifier H)
    (htransform : ∀ V, transform (eraseVerifier V) = eraseVerifier (semantic V))
    (V : Verifier G) : compile table transform fallback V.encode = (semantic V).encode := by
  simp [compile, decodeCircuit_encode table ht, htransform]

def placeTags (f : ℕ → ℕ) (gs : List Instruction) : List Instruction :=
  gs.map fun i => ⟨i.gate, i.wires.map f⟩

lemma erase_mapWires {r n : ℕ} {G : GateSet} (e : Fin r ↪ Fin n) (f : ℕ → ℕ)
    (he : ∀ j, (e j).val = f j.val) (i : Instr G r) :
    eraseInstr (Instr.mapWires e i) =
      ⟨(eraseInstr i).gate, (eraseInstr i).wires.map f⟩ := by
  simp only [eraseInstr, Instr.mapWires, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext a
  exact he (i.targets a)

lemma erase_mapGates {r n : ℕ} {G : GateSet} (e : Fin r ↪ Fin n) (f : ℕ → ℕ)
    (he : ∀ j, (e j).val = f j.val) (gs : List (Instr G r)) :
    (gs.map (Instr.mapWires e)).map eraseInstr =
      placeTags f (gs.map eraseInstr) := by
  simp only [placeTags, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro i _
  exact erase_mapWires e f he i

end RawEncoding

/-! ## Section 2: Exact `DyadicCompiler` (`gatesHP → gatesG2`, Aharonov Real Simulation) -/

section DyadicCompiler

/-- The real representation `[[Re A, -Im A], [Im A, Re A]]` (`false` = real, `true` = imag). -/
def realRep {ι κ : Type*} (A : Matrix ι κ ℂ) : Matrix (Bool × ι) (Bool × κ) ℝ :=
  fun x y => if x.1 then (if y.1 then (A x.2 y.2).re else (A x.2 y.2).im)
    else (if y.1 then -(A x.2 y.2).im else (A x.2 y.2).re)

/-- Complex-cast real representation. -/
noncomputable def complexRealRep {ι κ : Type*} (A : Matrix ι κ ℂ) :
    Matrix (Bool × ι) (Bool × κ) ℂ :=
  (realRep A).map Complex.ofReal

theorem complexRealRep_one {ι : Type*} [DecidableEq ι] :
    complexRealRep (1 : Matrix ι ι ℂ) = 1 := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> by_cases h : i = j <;>
    simp [complexRealRep, realRep, Matrix.one_apply, h]

theorem complexRealRep_mul {ι κ τ : Type*} [Fintype κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ τ ℂ) :
    complexRealRep (A * B) = complexRealRep A * complexRealRep B := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  simp only [complexRealRep, Matrix.map_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_bool, realRep]
  cases b₁ <;> cases b₂ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Complex.re_sum, Complex.im_sum,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_sum, Complex.ofReal_neg,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib] <;>
    refine Finset.sum_congr rfl fun k _ => by ring

theorem complexRealRep_conjTranspose {ι κ : Type*} (A : Matrix ι κ ℂ) :
    complexRealRep Aᴴ = (complexRealRep A)ᴴ := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;>
    simp [complexRealRep, realRep, Matrix.conjTranspose_apply]

/-- Exact Rayleigh-quotient decomposition of `complexRealRep E`:
    for any `v : Bool × ι → ℂ`, letting `ψ₁ i = v (false, i) + I * v (true, i)` and
    `ψ₂ i = star (v (false, i)) + I * star (v (true, i))`, we have
    `2 * ⟨v, (complexRealRep E) v⟩.re = ⟨ψ₁, E ψ₁⟩.re + ⟨ψ₂, E ψ₂⟩.re` and
    `‖ψ₁‖² + ‖ψ₂‖² = 2 * ‖v‖²`. -/
lemma complexRealRep_norm_identity {ι : Type*} [Fintype ι] (v : Bool × ι → ℂ) :
    (∑ i : ι, ‖v (false, i) + Complex.I * v (true, i)‖ ^ 2) +
      (∑ i : ι, ‖star (v (false, i)) + Complex.I * star (v (true, i))‖ ^ 2) =
      2 * ∑ x : Bool × ι, ‖v x‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, mul_add, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h1, h1, h1, h1]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma complexRealRep_rayleigh_identity {ι : Type*} [Fintype ι] (E : Matrix ι ι ℂ)
    (v : Bool × ι → ℂ) :
    let ψ₁ : ι → ℂ := fun i => v (false, i) + Complex.I * v (true, i)
    let ψ₂ : ι → ℂ := fun i => star (v (false, i)) + Complex.I * star (v (true, i))
    2 * (star v ⬝ᵥ (complexRealRep E *ᵥ v)).re =
      (star ψ₁ ⬝ᵥ (E *ᵥ ψ₁)).re + (star ψ₂ ⬝ᵥ (E *ᵥ ψ₂)).re := by
  intro ψ₁ ψ₂
  have hC : (2 : ℂ) * (star v ⬝ᵥ (complexRealRep E *ᵥ v)) =
      (star ψ₁ ⬝ᵥ (E *ᵥ ψ₁)) + (starRingEnd ℂ) (star ψ₂ ⬝ᵥ (E *ᵥ ψ₂)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
      Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ψ₁, ψ₂, complexRealRep, Matrix.map_apply, realRep, Bool.false_eq_true, ↓reduceIte,
      map_add, map_mul, map_neg, Complex.star_def, Complex.conj_I, neg_neg,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    set a : ℝ := (E i j).re
    set b : ℝ := (E i j).im
    have hE : E i j = ↑a + Complex.I * ↑b := by rw [mul_comm, Complex.re_add_im]
    have hEc : (starRingEnd ℂ) (E i j) = ↑a - Complex.I * ↑b := by
      rw [hE]; simp [Complex.conj_I]; ring
    rw [hEc, hE, Complex.ofReal_neg]
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hre := congrArg Complex.re hC
  simpa [Complex.add_re, Complex.conj_re] using hre

/-- Concrete `H ⊗ H` and `Toffoli` instructions on 4 wires for simulating `Λ(P)`. -/
noncomputable def simulationHH : Instr gatesG2 4 where
  gate := ⟨3, by decide⟩
  targets := ⟨![0, 3], by intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢⟩

noncomputable def simulationToffoli : Instr gatesG2 4 where
  gate := ⟨2, by decide⟩
  targets := ⟨![1, 2, 0], by intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢⟩

/-- Four-gate `𝒢₂` circuit implementing `complexRealRep (Λ(P)) ⊗ I_d`. -/
noncomputable def realControlledPhaseCircuit : List (Instr gatesG2 4) :=
  [simulationHH, simulationToffoli, simulationHH, simulationToffoli]

def splitFour : Basis 4 ≃ (Bool × Basis 2) × Bool where
  toFun x := ((x 0, ![x 1, x 2]), x 3)
  invFun x := ![x.1.1, x.1.2 0, x.1.2 1, x.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by
    rcases x with ⟨⟨c, x⟩, d⟩
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext i; fin_cases i <;> rfl
    · rfl

private def flipCC (x : Basis 4) : Basis 4 := ![xor (x 0) (x 1 && x 2), x 1, x 2, x 3]

private lemma flipCC_involutive : Function.Involutive flipCC := by
  intro x; funext i; fin_cases i <;> simp [flipCC]

private lemma simulationToffoli_matrix_apply (y x : Basis 4) :
    simulationToffoli.matrix y x = if y = flipCC x then 1 else 0 := by
  have hcond : (∀ w : Fin 4, (∀ a : Fin 3, simulationToffoli.targets a ≠ w) → y w = x w) ↔
      y 3 = x 3 := by
    constructor
    · intro h
      exact h 3 (by intro a; fin_cases a <;> decide)
    · intro h w hw
      fin_cases w
      · exact False.elim (hw 2 rfl)
      · exact False.elim (hw 0 rfl)
      · exact False.elim (hw 1 rfl)
      · exact h
  unfold Instr.matrix
  rw [Matrix.of_apply]
  change (if ∀ w : Fin 4, (∀ a : Fin 3, simulationToffoli.targets a ≠ w) → y w = x w then
      (if y ∘ ![1, 2, 0] = ![x 1, x 2, xor (x 0) (x 1 && x 2)] then (1 : ℂ) else 0) else 0) = _
  by_cases hy3 : y 3 = x 3
  · rw [if_pos (hcond.mpr hy3)]
    by_cases h : y = flipCC x
    · subst h
      have hcomp : flipCC x ∘ ![1, 2, 0] = ![x 1, x 2, xor (x 0) (x 1 && x 2)] := by
        funext i; fin_cases i <;> rfl
      rw [if_pos rfl, if_pos hcomp]
    · rw [if_neg h]
      have hne : y ∘ ![1, 2, 0] ≠ ![x 1, x 2, xor (x 0) (x 1 && x 2)] := by
        intro heq
        apply h
        funext i
        fin_cases i
        · exact congrFun heq 2
        · exact congrFun heq 0
        · exact congrFun heq 1
        · exact hy3
      rw [if_neg hne]
  · rw [if_neg (mt hcond.mp hy3)]
    have hne : y ≠ flipCC x := fun h => hy3 (by rw [h]; rfl)
    rw [if_neg hne]

private lemma simulationHH_matrix_apply (y x : Basis 4) :
    simulationHH.matrix y x =
      if y 1 = x 1 ∧ y 2 = x 2 then
        if xor (y 0 && x 0) (y 3 && x 3) then -(1 / 2 : ℂ) else (1 / 2 : ℂ)
      else 0 := by
  have hcond : (∀ w : Fin 4, (∀ a : Fin 2, simulationHH.targets a ≠ w) → y w = x w) ↔
      (y 1 = x 1 ∧ y 2 = x 2) := by
    constructor
    · intro h
      exact ⟨h 1 (by intro a; fin_cases a <;> decide), h 2 (by intro a; fin_cases a <;> decide)⟩
    · rintro ⟨h1, h2⟩ w hw
      fin_cases w
      · exact False.elim (hw 0 rfl)
      · exact h1
      · exact h2
      · exact False.elim (hw 1 rfl)
  unfold Instr.matrix
  rw [Matrix.of_apply]
  change (if ∀ w : Fin 4, (∀ a : Fin 2, simulationHH.targets a ≠ w) → y w = x w then
      if xor (y 0 && x 0) (y 3 && x 3) then -(1 / 2 : ℂ) else (1 / 2 : ℂ) else 0) = _
  by_cases h12 : y 1 = x 1 ∧ y 2 = x 2
  · rw [if_pos (hcond.mpr h12), if_pos h12]
  · rw [if_neg (mt hcond.mp h12), if_neg h12]

private lemma mul_simulationToffoli_left (A : Matrix (Basis 4) (Basis 4) ℂ) (y x : Basis 4) :
    (simulationToffoli.matrix * A) y x = A (flipCC y) x := by
  simp only [Matrix.mul_apply, simulationToffoli_matrix_apply]
  rw [Finset.sum_eq_single (flipCC y)]
  · simp [flipCC_involutive y]
  · intro z _ hz
    have hne : y ≠ flipCC z := fun h => hz (by rw [h, flipCC_involutive])
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma mul_simulationToffoli_right (A : Matrix (Basis 4) (Basis 4) ℂ) (y x : Basis 4) :
    (A * simulationToffoli.matrix) y x = A y (flipCC x) := by
  simp only [Matrix.mul_apply, simulationToffoli_matrix_apply]
  rw [Finset.sum_eq_single (flipCC x)]
  · simp
  · intro z _ hz
    simp [hz]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Exact matrix verification of the 4-gate `𝒢₂` real controlled-phase gadget. -/
theorem realControlledPhaseCircuit_matrix :
    circuitMatrix realControlledPhaseCircuit =
      (complexRealRep controlledPhaseMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix
        splitFour splitFour := by
  have h1 : circuitMatrix realControlledPhaseCircuit =
      simulationToffoli.matrix * (simulationHH.matrix * simulationToffoli.matrix) *
        simulationHH.matrix := by
    simp [realControlledPhaseCircuit, circuitMatrix, Matrix.mul_assoc]
  rw [h1]
  ext y x
  rw [Matrix.mul_assoc, mul_simulationToffoli_left, Matrix.mul_apply]
  simp_rw [mul_simulationToffoli_right]
  have hsum :
      ∑ z : Basis 4, simulationHH.matrix (flipCC y) (flipCC z) * simulationHH.matrix z x =
        ∑ a : Bool, ∑ b : Bool,
          simulationHH.matrix (flipCC y) (flipCC ![a, x 1, x 2, b]) *
            simulationHH.matrix ![a, x 1, x 2, b] x := by
    let e : Basis 4 ≃ (Bool × Bool) × (Bool × Bool) :=
      { toFun := fun z => ((z 1, z 2), (z 0, z 3))
        invFun := fun p => ![p.2.1, p.1.1, p.1.2, p.2.2]
        left_inv := fun z => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨⟨b1, b2⟩, ⟨b0, b3⟩⟩ => rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (x 1, x 2)]
    · rw [Fintype.sum_prod_type]
      rfl
    · rintro ⟨b1, b2⟩ _ hne
      apply Finset.sum_eq_zero
      rintro ⟨b0, b3⟩ _
      have : ¬ (b1 = x 1 ∧ b2 = x 2) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
      simp [e, simulationHH_matrix_apply, this]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hsum]
  obtain ⟨y0, y1, y2, y3, rfl⟩ : ∃ a b c d, y = ![a, b, c, d] :=
    ⟨y 0, y 1, y 2, y 3, by funext i; fin_cases i <;> rfl⟩
  obtain ⟨x0, x1, x2, x3, rfl⟩ : ∃ a b c d, x = ![a, b, c, d] :=
    ⟨x 0, x 1, x 2, x 3, by funext i; fin_cases i <;> rfl⟩
  by_cases h12 : y1 = x1 ∧ y2 = x2
  · rcases h12 with ⟨rfl, rfl⟩
    simp only [Fintype.sum_bool, simulationHH_matrix_apply, flipCC, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, splitFour, Equiv.coe_fn_mk, complexRealRep, Matrix.map_apply,
      realRep, controlledPhaseMatrix, Matrix.of_apply, Matrix.one_apply]
    cases y1 <;> cases y2 <;> cases y0 <;> cases y3 <;> cases x0 <;> cases x3 <;>
      simp <;> norm_num
  · have hleft : ∑ a : Bool, ∑ b : Bool,
        simulationHH.matrix (flipCC ![y0, y1, y2, y3]) (flipCC ![a, x1, x2, b]) *
          simulationHH.matrix ![a, x1, x2, b] ![x0, x1, x2, x3] = 0 := by
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro b _
      have : ¬ (y1 = x1 ∧ y2 = x2) := h12
      simp [simulationHH_matrix_apply, flipCC, this]
    change ∑ a : Bool, ∑ b : Bool,
        simulationHH.matrix (flipCC ![y0, y1, y2, y3]) (flipCC ![a, x1, x2, b]) *
          simulationHH.matrix ![a, x1, x2, b] ![x0, x1, x2, x3] = _
    rw [hleft]
    have hneq : (![y1, y2] : Basis 2) ≠ ![x1, x2] := by
      intro h
      exact h12 ⟨congrFun h 0, congrFun h 1⟩
    simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, splitFour, complexRealRep,
      realRep, controlledPhaseMatrix, hneq]

/-- Wire layout for `DyadicCompiler`: wire `0` is the simulation proof bit, `w + 1` is original
    wire `w`, and `n + 1` is the ignored ancilla wire. -/
def dyadicDataWire {n : ℕ} (w : Fin n) : Fin (n + 2) := ⟨w.val + 1, by omega⟩
def dyadicSimWire (n : ℕ) : Fin (n + 2) := ⟨0, by omega⟩
def dyadicIgnoredWire (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩

def dyadicHadamardPlacement {n : ℕ} (w : Fin n) : Fin 2 ↪ Fin (n + 2) :=
  ⟨![dyadicDataWire w, dyadicIgnoredWire n], by
    intro i j hij
    have hw := w.isLt
    fin_cases i <;> fin_cases j <;> simp_all [dyadicDataWire, dyadicIgnoredWire, Fin.mk.injEq] <;>
      omega⟩

def dyadicPhasePlacement {n : ℕ} (e : Fin 2 ↪ Fin n) : Fin 4 ↪ Fin (n + 2) :=
  ⟨![dyadicSimWire n, dyadicDataWire (e 0), dyadicDataWire (e 1), dyadicIgnoredWire n], by
    intro i j hij
    have h0 := (e 0).isLt
    have h1 := (e 1).isLt
    have hne : (e 0).val ≠ (e 1).val := by
      intro h
      exact (by decide : (0 : Fin 2) ≠ 1) (e.injective (Fin.ext h))
    fin_cases i <;> fin_cases j <;>
      simp_all [dyadicSimWire, dyadicDataWire, dyadicIgnoredWire, Fin.mk.injEq,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;> omega⟩

/-- Compile one `{H, Λ(P)}` instruction to `𝒢₂`. -/
noncomputable def dyadicCompileInstr {n : ℕ} (i : Instr gatesHP n) : List (Instr gatesG2 (n + 2)) := by
  by_cases h : i.gate.val = 0
  · have hg : i.gate = (⟨0, by decide⟩ : Fin gatesHP.length) := Fin.ext h
    let w : Fin (gatesHP.get i.gate).arity := ⟨0, by rw [hg]; decide⟩
    exact [⟨⟨3, by decide⟩, dyadicHadamardPlacement (i.targets w)⟩]
  · have hg : i.gate = (⟨1, by decide⟩ : Fin gatesHP.length) := by
      apply Fin.ext
      change i.gate.val = 1
      have hlt := i.gate.isLt
      change i.gate.val < 2 at hlt
      omega
    let e : Fin 2 ↪ Fin n := (finCongr
      (show 2 = (gatesHP.get i.gate).arity by rw [hg]; rfl)).toEmbedding.trans i.targets
    exact realControlledPhaseCircuit.map (Instr.mapWires (dyadicPhasePlacement e))

noncomputable def dyadicCompileGates {n : ℕ} (gs : List (Instr gatesHP n)) :
    List (Instr gatesG2 (n + 2)) :=
  gs.flatMap dyadicCompileInstr

/-- Exact `DyadicCompiler` from `Verifier gatesHP` to `Verifier gatesG2`. -/
noncomputable def dyadicCompileVerifier (V : Verifier gatesHP) : Verifier gatesG2 where
  proofQubits := V.proofQubits + 1
  ancillaQubits := V.ancillaQubits + 1
  gates := (dyadicCompileGates V.gates).map (Instr.mapWires
    (finCongr (show V.proofQubits + V.ancillaQubits + 2 =
      (V.proofQubits + 1) + (V.ancillaQubits + 1) by omega)).toEmbedding)
  output := ⟨V.output.val + 1, by have := V.output.isLt; omega⟩

def dyadicSplitWires (n : ℕ) : Basis (n + 2) ≃ (Bool × Basis n) × Bool where
  toFun x := ((x 0, Fin.init (Fin.tail x)), x (Fin.last (n + 1)))
  invFun x := Fin.cons x.1.1 (Fin.snoc x.1.2 x.2)
  left_inv x := by
    change Fin.cons (x 0) (Fin.snoc (Fin.init (Fin.tail x)) ((Fin.tail x) (Fin.last n))) = x
    rw [Fin.snoc_init_self, Fin.cons_self_tail]
  right_inv x := by
    rcases x with ⟨⟨c, p⟩, d⟩
    simp [Fin.tail_cons, Fin.init_snoc, Fin.cons_last, Fin.snoc_last]

noncomputable def dyadicSimMatrix {n : ℕ} (A : Matrix (Basis n) (Basis n) ℂ)
    (D : Matrix Bool Bool ℂ) : Matrix (Basis (n + 2)) (Basis (n + 2)) ℂ :=
  (complexRealRep A ⊗ₖ D).submatrix (dyadicSplitWires n) (dyadicSplitWires n)

lemma dyadicSimMatrix_one (n : ℕ) :
    dyadicSimMatrix (1 : Matrix (Basis n) (Basis n) ℂ) (1 : Matrix Bool Bool ℂ) = 1 := by
  ext y x
  simp [dyadicSimMatrix, complexRealRep_one, Matrix.one_kronecker_one, Matrix.one_apply]

lemma dyadicSimMatrix_mul {n : ℕ} (A₁ A₂ : Matrix (Basis n) (Basis n) ℂ)
    (D₁ D₂ : Matrix Bool Bool ℂ) :
    dyadicSimMatrix A₁ D₁ * dyadicSimMatrix A₂ D₂ = dyadicSimMatrix (A₁ * A₂) (D₁ * D₂) := by
  unfold dyadicSimMatrix
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← complexRealRep_mul]

noncomputable def bitHadamard : Matrix Bool Bool ℂ :=
  Matrix.of fun y x =>
    if y && x then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma bitHadamard_unitary : bitHadamard ∈ Matrix.unitaryGroup Bool ℂ := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [Matrix.mem_unitaryGroup_iff]
  ext y y'
  simp only [Matrix.mul_apply, Matrix.star_apply, bitHadamard, Matrix.of_apply, Fintype.sum_bool]
  cases y <;> cases y' <;> simp [hs, Complex.conj_ofReal, -one_div]

lemma dyadicCompileInstr_semantics {n : ℕ} (i : Instr gatesHP n) :
    ∃ D ∈ Matrix.unitaryGroup Bool ℂ,
      circuitMatrix (dyadicCompileInstr i) = dyadicSimMatrix i.matrix D := by
  rcases i with ⟨g, t⟩
  fin_cases g
  · change Fin 1 ↪ Fin n at t
    refine ⟨bitHadamard, bitHadamard_unitary, ?_⟩
    have hcomp : dyadicCompileInstr (⟨⟨0, by decide⟩, t⟩ : Instr gatesHP n) =
        [⟨⟨3, by decide⟩, dyadicHadamardPlacement (t 0)⟩] := rfl
    change circuitMatrix (dyadicCompileInstr (⟨⟨0, by decide⟩, t⟩ : Instr gatesHP n)) =
      dyadicSimMatrix (⟨⟨0, by decide⟩, t⟩ : Instr gatesHP n).matrix bitHadamard
    rw [hcomp, circuitMatrix_singleton]
    ext y x
    have hsplit : ∀ (z : Basis (n + 2)) (k : Fin n),
        (dyadicSplitWires n z).1.2 k = z (dyadicDataWire k) := fun z k => rfl
    have hsim : ∀ (z : Basis (n + 2)), (dyadicSplitWires n z).1.1 = z 0 := fun z => rfl
    have hign : ∀ (z : Basis (n + 2)), (dyadicSplitWires n z).2 = z (dyadicIgnoredWire n) :=
      fun z => rfl
    have hcond : (∀ w : Fin (n + 2), (∀ a : Fin 2, dyadicHadamardPlacement (t 0) a ≠ w) → y w = x w) ↔
        (y 0 = x 0 ∧ ∀ k : Fin n, t 0 ≠ k → y (dyadicDataWire k) = x (dyadicDataWire k)) := by
      constructor
      · intro h
        refine ⟨h 0 ?_, fun k hk => h (dyadicDataWire k) ?_⟩
        · intro a; fin_cases a <;> simp [dyadicHadamardPlacement, dyadicDataWire, dyadicIgnoredWire,
            Fin.ext_iff]
        · intro a; fin_cases a
          · intro heq
            exact hk (Fin.ext (by
              have := congrArg Fin.val heq
              simp [dyadicHadamardPlacement, dyadicDataWire] at this
              omega))
          · intro heq
            have := congrArg Fin.val heq
            simp [dyadicHadamardPlacement, dyadicDataWire, dyadicIgnoredWire] at this
            have := k.isLt; omega
      · rintro ⟨h0, hrest⟩ w hw
        by_cases hw0 : w.val = 0
        · have : w = 0 := Fin.ext hw0
          subst this; exact h0
        · by_cases hwl : w.val = n + 1
          · exact False.elim (hw 1 (Fin.ext (by simp [dyadicHadamardPlacement, dyadicIgnoredWire, hwl])))
          · have hlt : w.val - 1 < n := by have := w.isLt; omega
            let k : Fin n := ⟨w.val - 1, hlt⟩
            have hwk : w = dyadicDataWire k := Fin.ext (by simp [dyadicDataWire, k]; omega)
            rw [hwk]
            apply hrest k
            intro heq
            exact hw 0 (by simp [dyadicHadamardPlacement, hwk, heq])
    have hcondR : (∀ k : Fin n, (∀ a : Fin 1, t a ≠ k) →
        (dyadicSplitWires n y).1.2 k = (dyadicSplitWires n x).1.2 k) ↔
        (∀ k : Fin n, t 0 ≠ k → y (dyadicDataWire k) = x (dyadicDataWire k)) := by
      constructor
      · intro h k hk; exact h k (fun a => by fin_cases a; exact hk)
      · intro h k hk; exact h k (hk 0)
    simp only [Instr.matrix, gatesG2, gatesHP, List.get_eq_getElem, List.getElem_cons_succ,
      List.getElem_cons_zero, gateHH, gateH, hadamardTwoMatrix, hadamardMatrix, Matrix.of_apply,
      dyadicSimMatrix, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, complexRealRep,
      Matrix.map_apply, realRep, bitHadamard, hcond, hcondR, hsim, hign]
    have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    by_cases h0 : y 0 = x 0
    · by_cases hr : ∀ k : Fin n, t 0 ≠ k → y (dyadicDataWire k) = x (dyadicDataWire k)
      · rw [if_pos ⟨h0, hr⟩, if_pos hr]
        have hy0 : (y ∘ dyadicHadamardPlacement (t 0)) 0 = y (dyadicDataWire (t 0)) := rfl
        have hx0 : (x ∘ dyadicHadamardPlacement (t 0)) 0 = x (dyadicDataWire (t 0)) := rfl
        have hy1 : (y ∘ dyadicHadamardPlacement (t 0)) 1 = y (dyadicIgnoredWire n) := rfl
        have hx1 : (x ∘ dyadicHadamardPlacement (t 0)) 1 = x (dyadicIgnoredWire n) := rfl
        have hy0' : (dyadicSplitWires n y).1.2 (t 0) = y (dyadicDataWire (t 0)) := rfl
        have hx0' : (dyadicSplitWires n x).1.2 (t 0) = x (dyadicDataWire (t 0)) := rfl
        rw [hy0, hx0, hy1, hx1]
        change (if xor (y (dyadicDataWire (t 0)) && x (dyadicDataWire (t 0)))
            (y (dyadicIgnoredWire n) && x (dyadicIgnoredWire n)) then -(1 / 2 : ℂ) else 1 / 2) =
          (↑(if y 0 then if x 0 then
              (if y (dyadicDataWire (t 0)) && x (dyadicDataWire (t 0))
                then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹).re
              else (if y (dyadicDataWire (t 0)) && x (dyadicDataWire (t 0))
                then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹).im
            else if x 0 then
              -(if y (dyadicDataWire (t 0)) && x (dyadicDataWire (t 0))
                then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹).im
            else (if y (dyadicDataWire (t 0)) && x (dyadicDataWire (t 0))
                then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹).re) : ℂ) *
          (if y (dyadicIgnoredWire n) && x (dyadicIgnoredWire n)
            then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
        have hs' : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
          simpa [Complex.ofReal_inv] using hs
        rw [h0]
        cases x 0 <;> cases (y (dyadicDataWire (t 0)) && x (dyadicDataWire (t 0))) <;>
          cases (y (dyadicIgnoredWire n) && x (dyadicIgnoredWire n)) <;>
          simp [← Complex.ofReal_inv, hs', -one_div]
      · rw [if_neg (fun h => hr h.2), if_neg hr]
        cases y 0 <;> cases x 0 <;> simp
    · rw [if_neg (fun h => h0 h.1)]
      by_cases hr : ∀ k : Fin n, t 0 ≠ k → y (dyadicDataWire k) = x (dyadicDataWire k)
      · rw [if_pos hr]
        cases hy0 : y 0 <;> cases hx0 : x 0
        · exact False.elim (h0 (hy0.trans hx0.symm))
        · by_cases hb : ((dyadicSplitWires n y).1.2 (t 0) = true ∧
              (dyadicSplitWires n x).1.2 (t 0) = true) <;>
            simp [hy0, hx0, hb, ← Complex.ofReal_inv]
        · by_cases hb : ((dyadicSplitWires n y).1.2 (t 0) = true ∧
              (dyadicSplitWires n x).1.2 (t 0) = true) <;>
            simp [hy0, hx0, hb, ← Complex.ofReal_inv]
        · exact False.elim (h0 (hy0.trans hx0.symm))
      · rw [if_neg hr]
        cases y 0 <;> cases x 0 <;> simp
  · change Fin 2 ↪ Fin n at t
    refine ⟨1, one_mem _, ?_⟩
    change circuitMatrix (realControlledPhaseCircuit.map
      (Instr.mapWires (dyadicPhasePlacement t))) = _
    rw [circuitMatrix_mapWires, realControlledPhaseCircuit_matrix]
    ext y x
    have hcond : (splitTargets (dyadicPhasePlacement t) y).2 =
        (splitTargets (dyadicPhasePlacement t) x).2 ↔
        ∀ k : Fin n, (∀ a : Fin 2, t a ≠ k) → y (dyadicDataWire k) = x (dyadicDataWire k) := by
      rw [← unaffected_iff]
      constructor
      · intro h k hk
        apply h (dyadicDataWire k)
        intro a
        fin_cases a
        · intro heq; have := congrArg Fin.val heq
          simp [dyadicPhasePlacement, dyadicSimWire, dyadicDataWire] at this
        · intro heq; apply hk 0; apply Fin.ext
          have := congrArg Fin.val heq
          simp [dyadicPhasePlacement, dyadicDataWire] at this; omega
        · intro heq; apply hk 1; apply Fin.ext
          have := congrArg Fin.val heq
          simp [dyadicPhasePlacement, dyadicDataWire] at this; omega
        · intro heq; have := congrArg Fin.val heq
          simp [dyadicPhasePlacement, dyadicDataWire, dyadicIgnoredWire] at this
          have := k.isLt; omega
      · intro h w hw
        have hw0 : w.val ≠ 0 := fun h0 => hw 0 (Fin.ext (by simp [dyadicPhasePlacement, dyadicSimWire, h0]))
        have hwl : w.val ≠ n + 1 := fun hl => hw 3 (Fin.ext (by simp [dyadicPhasePlacement, dyadicIgnoredWire, hl]))
        have hlt : w.val - 1 < n := by have := w.isLt; omega
        let k : Fin n := ⟨w.val - 1, hlt⟩
        have hwk : w = dyadicDataWire k := Fin.ext (by simp [dyadicDataWire, k]; omega)
        rw [hwk]
        apply h k
        intro a ha
        fin_cases a
        · exact hw 1 (by simp [dyadicPhasePlacement, hwk, ← ha])
        · exact hw 2 (by simp [dyadicPhasePlacement, hwk, ← ha])
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, splitTargets_fst,
      Matrix.one_apply, hcond, dyadicSimMatrix, complexRealRep, Matrix.map_apply, realRep]
    have hrest_eq : (∀ k : Fin n, (∀ a : Fin 2, t a ≠ k) → y (dyadicDataWire k) = x (dyadicDataWire k)) ↔
        (∀ k : Fin n, (∀ a : Fin 2, t a ≠ k) →
          (dyadicSplitWires n y).1.2 k = (dyadicSplitWires n x).1.2 k) := Iff.rfl
    have hign_eq : ((splitFour (y ∘ dyadicPhasePlacement t)).2 =
        (splitFour (x ∘ dyadicPhasePlacement t)).2) ↔
        ((dyadicSplitWires n y).2 = (dyadicSplitWires n x).2) := Iff.rfl
    by_cases hRest : ∀ k : Fin n, (∀ a : Fin 2, t a ≠ k) → y (dyadicDataWire k) = x (dyadicDataWire k)
    · rw [if_pos hRest, mul_one]
      have hRest' : ∀ k : Fin n, (∀ a : Fin 2, t a ≠ k) →
          (dyadicSplitWires n y).1.2 k = (dyadicSplitWires n x).1.2 k := hRest
      have heq_mat : (Instr.matrix (⟨⟨1, by decide⟩, t⟩ : Instr gatesHP n)
            (dyadicSplitWires n y).1.2 (dyadicSplitWires n x).1.2) =
          controlledPhaseMatrix (splitFour (y ∘ dyadicPhasePlacement t)).1.2
            (splitFour (x ∘ dyadicPhasePlacement t)).1.2 := by
        simp only [Instr.matrix, gatesHP, List.get_eq_getElem, List.getElem_cons_succ,
          List.getElem_cons_zero, gateControlledPhase, Matrix.of_apply, if_pos hRest']
        congr 1 <;> (funext i; fin_cases i <;> rfl)
      rw [heq_mat]
      rfl
    · rw [if_neg hRest, mul_zero]
      have hRest' : ¬ ∀ k : Fin n, (∀ a : Fin 2, t a ≠ k) →
          (dyadicSplitWires n y).1.2 k = (dyadicSplitWires n x).1.2 k := hRest
      have hzero : (Instr.matrix (⟨⟨1, by decide⟩, t⟩ : Instr gatesHP n)
            (dyadicSplitWires n y).1.2 (dyadicSplitWires n x).1.2) = 0 := by
        simp only [Instr.matrix, gatesHP, List.get_eq_getElem, List.getElem_cons_succ,
          List.getElem_cons_zero, gateControlledPhase, Matrix.of_apply, if_neg hRest']
      rw [hzero]
      cases (dyadicSplitWires n y).1.1 <;> cases (dyadicSplitWires n x).1.1 <;> simp

theorem dyadicCompileGates_semantics {n : ℕ} (gs : List (Instr gatesHP n)) :
    ∃ D ∈ Matrix.unitaryGroup Bool ℂ,
      circuitMatrix (dyadicCompileGates gs) = dyadicSimMatrix (circuitMatrix gs) D := by
  induction gs with
  | nil => exact ⟨1, one_mem _, by simp [dyadicCompileGates, dyadicSimMatrix_one]⟩
  | cons g gs ih =>
    obtain ⟨Dg, hDg, hEqg⟩ := dyadicCompileInstr_semantics g
    obtain ⟨Dgs, hDgs, hEqgs⟩ := ih
    refine ⟨Dgs * Dg, mul_mem hDgs hDg, ?_⟩
    simp only [dyadicCompileGates, List.flatMap_cons, circuitMatrix_append, circuitMatrix]
    change circuitMatrix (dyadicCompileGates gs) * circuitMatrix (dyadicCompileInstr g) = _
    rw [hEqg, hEqgs, dyadicSimMatrix_mul]

def dyadicWireEquiv (V : Verifier gatesHP) :
    Fin (V.proofQubits + V.ancillaQubits + 2) ≃
      Fin ((V.proofQubits + 1) + (V.ancillaQubits + 1)) := finCongr (by omega)

def dyadicWireLayout (V : Verifier gatesHP) :
    (dyadicCompileVerifier V).Wire ≃ (Bool × V.Wire) × Bool :=
  (Equiv.arrowCongr (dyadicWireEquiv V).symm (Equiv.refl Bool)).trans
    (dyadicSplitWires (V.proofQubits + V.ancillaQubits))

def dyadicProofLayout (m : ℕ) : Basis (m + 1) ≃ (Bool × Basis m) × Unit where
  toFun p := ((p 0, Fin.tail p), ())
  invFun p := Fin.cons p.1.1 p.1.2
  left_inv p := Fin.cons_self_tail p
  right_inv p := by rcases p with ⟨⟨c, p⟩, u⟩; cases u; simp

def dyadicSplitProof (m : ℕ) : Basis (m + 1) ≃ Bool × Basis m where
  toFun p := (p 0, Fin.tail p)
  invFun p := Fin.cons p.1 p.2
  left_inv p := Fin.cons_self_tail p
  right_inv p := by rcases p with ⟨c, p⟩; simp

private def ignoredZero : Matrix Bool Unit ℂ :=
  Matrix.of fun d _ => if d = false then 1 else 0

private lemma ignoredZero_isometry : ignoredZeroᴴ * ignoredZero = 1 := by
  ext ⟨⟩ ⟨⟩
  simp [ignoredZero, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool]

/-- Exact acceptance operator of `dyadicCompileVerifier V`:
    it is precisely `complexRealRep V.acceptanceOperator` up to the proof-wire splitting `dyadicSplitProof`. -/
theorem dyadicCompileVerifier_acceptanceOperator (V : Verifier gatesHP) :
    (dyadicCompileVerifier V).acceptanceOperator =
      (complexRealRep V.acceptanceOperator).submatrix
        (dyadicSplitProof V.proofQubits) (dyadicSplitProof V.proofQubits) := by
  obtain ⟨D, hD, hU⟩ := dyadicCompileGates_semantics V.gates
  have hD' : Dᴴ * D = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hD
    simpa [Matrix.star_eq_conjTranspose] using h
  have hUnitary : (dyadicCompileVerifier V).unitary =
      (complexRealRep V.unitary ⊗ₖ D).submatrix (dyadicWireLayout V) (dyadicWireLayout V) := by
    change circuitMatrix ((dyadicCompileGates V.gates).map (Instr.mapWires (dyadicWireEquiv V).toEmbedding)) = _
    rw [circuitMatrix_mapWires_equiv (dyadicWireEquiv V), hU]
    rfl
  have hProj : (dyadicCompileVerifier V).acceptProjector =
      (complexRealRep V.acceptProjector ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix
        (dyadicWireLayout V) (dyadicWireLayout V) := by
    ext y x
    simp only [Verifier.acceptProjector, Matrix.diagonal_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, complexRealRep, Matrix.map_apply, realRep, Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx
      have hout : y (dyadicCompileVerifier V).output = (dyadicWireLayout V y).1.2 V.output := rfl
      simp [hout]
      cases (dyadicWireLayout V y).1.1 <;> cases (dyadicWireLayout V y).1.2 V.output <;> simp
    · rw [if_neg hyx]
      have hne : dyadicWireLayout V y ≠ dyadicWireLayout V x := fun h =>
        hyx ((dyadicWireLayout V).injective h)
      by_cases hd : (dyadicWireLayout V y).2 = (dyadicWireLayout V x).2
      · rw [if_pos hd, mul_one]
        by_cases hc : (dyadicWireLayout V y).1.1 = (dyadicWireLayout V x).1.1
        · have hw : (dyadicWireLayout V y).1.2 ≠ (dyadicWireLayout V x).1.2 := by
            intro hw; exact hne (Prod.ext (Prod.ext hc hw) hd)
          rw [if_neg hw]
          cases (dyadicWireLayout V y).1.1 <;> cases (dyadicWireLayout V x).1.1 <;> simp
        · by_cases hw : (dyadicWireLayout V y).1.2 = (dyadicWireLayout V x).1.2
          · rw [if_pos hw]
            cases hy1 : (dyadicWireLayout V y).1.1 <;> cases hx1 : (dyadicWireLayout V x).1.1 <;>
              cases (dyadicWireLayout V y).1.2 V.output <;> simp_all
          · rw [if_neg hw]
            cases (dyadicWireLayout V y).1.1 <;> cases (dyadicWireLayout V x).1.1 <;> simp
      · rw [if_neg hd, mul_zero]
  have hAnc : (dyadicCompileVerifier V).ancillaZero =
      (complexRealRep V.ancillaZero ⊗ₖ ignoredZero).submatrix
        (dyadicWireLayout V) (dyadicProofLayout V.proofQubits) := by
    ext y p
    change Basis (V.proofQubits + 1) at p
    simp only [Verifier.ancillaZero, Matrix.of_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, complexRealRep, Matrix.map_apply, realRep, ignoredZero]
    have hEq : y = (dyadicCompileVerifier V).initialState p ↔
        ((dyadicWireLayout V y).1.1 = (dyadicProofLayout V.proofQubits p).1.1 ∧
         (dyadicWireLayout V y).1.2 = V.initialState (dyadicProofLayout V.proofQubits p).1.2 ∧
         (dyadicWireLayout V y).2 = false) := by
      have h0 : (dyadicWireLayout V ((dyadicCompileVerifier V).initialState p)).1.1 = p 0 := by
        have hi : (dyadicWireEquiv V) 0 = Fin.castAdd (V.ancillaQubits + 1) (0 : Fin (V.proofQubits + 1)) := by
          ext; simp [dyadicWireEquiv]
        change (dyadicCompileVerifier V).initialState p ((dyadicWireEquiv V) 0) = p 0
        rw [hi]
        change Fin.append p (fun _ => false) (Fin.castAdd (V.ancillaQubits + 1) 0) = p 0
        rw [Fin.append_left]
      have hmid : (dyadicWireLayout V ((dyadicCompileVerifier V).initialState p)).1.2 =
          V.initialState (Fin.tail p) := by
        funext i
        refine Fin.addCases (fun q => ?_) (fun a => ?_) i
        · have hi : (dyadicWireEquiv V) (dyadicDataWire (Fin.castAdd V.ancillaQubits q)) =
              Fin.castAdd (V.ancillaQubits + 1) q.succ := by
            ext; simp [dyadicWireEquiv, dyadicDataWire]
          change (dyadicCompileVerifier V).initialState p
              ((dyadicWireEquiv V) (dyadicDataWire (Fin.castAdd V.ancillaQubits q))) = _
          rw [hi]
          change Fin.append p (fun _ => false) (Fin.castAdd (V.ancillaQubits + 1) q.succ) =
            Fin.append (Fin.tail p) (fun _ => false) (Fin.castAdd V.ancillaQubits q)
          rw [Fin.append_left, Fin.append_left]
          rfl
        · have hi : (dyadicWireEquiv V) (dyadicDataWire (Fin.natAdd V.proofQubits a)) =
              Fin.natAdd (V.proofQubits + 1) (Fin.castAdd 1 a) := by
            ext; simp [dyadicWireEquiv, dyadicDataWire]; omega
          change (dyadicCompileVerifier V).initialState p
              ((dyadicWireEquiv V) (dyadicDataWire (Fin.natAdd V.proofQubits a))) = _
          rw [hi]
          change Fin.append p (fun _ => false) (Fin.natAdd (V.proofQubits + 1) (Fin.castAdd 1 a)) =
            Fin.append (Fin.tail p) (fun _ => false) (Fin.natAdd V.proofQubits a)
          rw [Fin.append_right, Fin.append_right]
      have hlast : (dyadicWireLayout V ((dyadicCompileVerifier V).initialState p)).2 = false := by
        have hi : (dyadicWireEquiv V) (Fin.last (V.proofQubits + V.ancillaQubits + 1)) =
            Fin.natAdd (V.proofQubits + 1) (Fin.last V.ancillaQubits) := by
          ext; simp [dyadicWireEquiv]
        change (dyadicCompileVerifier V).initialState p
            ((dyadicWireEquiv V) (Fin.last (V.proofQubits + V.ancillaQubits + 1))) = false
        rw [hi]
        exact Fin.append_right p (fun _ => false) (Fin.last V.ancillaQubits)
      constructor
      · intro h; subst h; exact ⟨h0, hmid, hlast⟩
      · rintro ⟨hc, hw, hd⟩
        apply (dyadicWireLayout V).injective
        exact Prod.ext (Prod.ext (hc.trans h0.symm) (hw.trans hmid.symm)) (hd.trans hlast.symm)
    by_cases h : y = (dyadicCompileVerifier V).initialState p
    · rcases hEq.mp h with ⟨hc, hw, hd⟩
      rw [if_pos h, if_pos hd, mul_one, hc, if_pos hw]
      cases (dyadicProofLayout V.proofQubits p).1.1 <;> simp
    · rw [if_neg h]
      by_cases hd : (dyadicWireLayout V y).2 = false
      · rw [if_pos hd, mul_one]
        by_cases hw : (dyadicWireLayout V y).1.2 = V.initialState (dyadicProofLayout V.proofQubits p).1.2
        · have hc : (dyadicWireLayout V y).1.1 ≠ (dyadicProofLayout V.proofQubits p).1.1 :=
            fun hc => h (hEq.mpr ⟨hc, hw, hd⟩)
          rw [if_pos hw]
          cases hy1 : (dyadicWireLayout V y).1.1 <;>
            cases hp1 : (dyadicProofLayout V.proofQubits p).1.1 <;> simp_all
        · rw [if_neg hw]
          cases (dyadicWireLayout V y).1.1 <;> cases (dyadicProofLayout V.proofQubits p).1.1 <;> simp
      · rw [if_neg hd, mul_zero]
  unfold Verifier.acceptanceOperator
  rw [hAnc, hUnitary, hProj]
  simp only [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    ← complexRealRep_conjTranspose]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp only [← Matrix.mul_kronecker_mul, ← complexRealRep_mul]
  rw [Matrix.mul_one, Matrix.mul_assoc ignoredZeroᴴ Dᴴ D, hD', Matrix.mul_one, ignoredZero_isometry]
  ext p' p
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    dyadicProofLayout, dyadicSplitProof, Equiv.coe_fn_mk, ↓reduceIte, mul_one]

private lemma rayleigh_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix β β ℂ) (φ : α → ℂ) :
    star φ ⬝ᵥ (A.submatrix e e *ᵥ φ) = star (φ ∘ e.symm) ⬝ᵥ (A *ᵥ (φ ∘ e.symm)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply, Function.comp_apply]
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.apply_symm_apply]
  congr 1
  rw [← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply]

/-- Exact completeness preservation for `dyadicCompileVerifier` (both directions!). -/
theorem dyadicCompileVerifier_acceptsSomeProof (V : Verifier gatesHP) (c : ℝ) :
    (dyadicCompileVerifier V).AcceptsSomeProof c ↔ V.AcceptsSomeProof c := by
  rw [acceptsSomeProof_iff_rayleigh, acceptsSomeProof_iff_rayleigh,
    dyadicCompileVerifier_acceptanceOperator]
  constructor
  · rintro ⟨φ, hφ_norm, hφ_c⟩
    change Basis (V.proofQubits + 1) → ℂ at φ
    let v : Bool × V.Proof → ℂ := φ ∘ (dyadicSplitProof V.proofQubits).symm
    have hv_norm : ∑ x : Bool × V.Proof, ‖v x‖ ^ 2 = 1 := by
      simpa [v] using (Equiv.sum_comp (dyadicSplitProof V.proofQubits).symm (fun p => ‖φ p‖ ^ 2)).trans hφ_norm
    have hv_ray := rayleigh_submatrix_equiv (dyadicSplitProof V.proofQubits)
      (complexRealRep V.acceptanceOperator) φ
    change c ≤ (star φ ⬝ᵥ ((complexRealRep V.acceptanceOperator).submatrix
      (dyadicSplitProof V.proofQubits) (dyadicSplitProof V.proofQubits) *ᵥ φ)).re at hφ_c
    rw [hv_ray] at hφ_c
    let ψ₁ : V.Proof → ℂ := fun i => v (false, i) + Complex.I * v (true, i)
    let ψ₂ : V.Proof → ℂ := fun i => star (v (false, i)) + Complex.I * star (v (true, i))
    have hnorm_id : (∑ i : V.Proof, ‖ψ₁ i‖ ^ 2) + (∑ i : V.Proof, ‖ψ₂ i‖ ^ 2) = 2 := by
      have h := complexRealRep_norm_identity v
      rw [hv_norm, mul_one] at h; exact h
    have hray_id : 2 * (star v ⬝ᵥ (complexRealRep V.acceptanceOperator *ᵥ v)).re =
        (star ψ₁ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ₁)).re +
          (star ψ₂ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ₂)).re :=
      complexRealRep_rayleigh_identity V.acceptanceOperator v
    have hnn1 : 0 ≤ ∑ i : V.Proof, ‖ψ₁ i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ i : V.Proof, ‖ψ₂ i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hge : c * (∑ i : V.Proof, ‖ψ₁ i‖ ^ 2) ≤ (star ψ₁ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ₁)).re ∨
        c * (∑ i : V.Proof, ‖ψ₂ i‖ ^ 2) ≤ (star ψ₂ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ₂)).re := by
      by_contra h
      push_neg at h
      have hsum : (star ψ₁ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ₁)).re +
          (star ψ₂ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ₂)).re <
          c * ((∑ i : V.Proof, ‖ψ₁ i‖ ^ 2) + (∑ i : V.Proof, ‖ψ₂ i‖ ^ 2)) := by
        linarith
      rw [hnorm_id, ← hray_id] at hsum
      linarith
    have normalize_case : ∀ (ψ : V.Proof → ℂ),
        c * (∑ i : V.Proof, ‖ψ i‖ ^ 2) ≤ (star ψ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ)).re →
        0 < ∑ i : V.Proof, ‖ψ i‖ ^ 2 →
        ∃ u : V.Proof → ℂ, (∑ i, ‖u i‖ ^ 2 = 1) ∧ c ≤ (star u ⬝ᵥ (V.acceptanceOperator *ᵥ u)).re := by
      intro ψ hle hpos
      set r : ℝ := Real.sqrt (∑ i : V.Proof, ‖ψ i‖ ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hr_sq : r ^ 2 = ∑ i : V.Proof, ‖ψ i‖ ^ 2 := Real.sq_sqrt (le_of_lt hpos)
      let u : V.Proof → ℂ := fun i => ((r⁻¹ : ℝ) : ℂ) * ψ i
      refine ⟨u, ?_, ?_⟩
      · simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          mul_pow, ← Finset.mul_sum, ← hr_sq]
        field_simp [hr_pos.ne']
      · have hray_u : star u ⬝ᵥ (V.acceptanceOperator *ᵥ u) =
            ((r⁻¹ ^ 2 : ℝ) : ℂ) * (star ψ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ)) := by
          simp only [u, dotProduct, Matrix.mulVec, Pi.star_apply, map_mul, Complex.star_def,
            Complex.conj_ofReal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast; ring
        rw [hray_u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have h1 : c = r⁻¹ ^ 2 * (c * r ^ 2) := by field_simp [hr_pos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left (by rwa [hr_sq]) (sq_nonneg _)
    by_cases h1pos : 0 < ∑ i : V.Proof, ‖ψ₁ i‖ ^ 2
    · by_cases h2pos : 0 < ∑ i : V.Proof, ‖ψ₂ i‖ ^ 2
      · rcases hge with h1 | h2
        · exact normalize_case ψ₁ h1 h1pos
        · exact normalize_case ψ₂ h2 h2pos
      · have h2z : ∑ i : V.Proof, ‖ψ₂ i‖ ^ 2 = 0 := le_antisymm (not_lt.mp h2pos) hnn2
        have hψ2 : ψ₂ = 0 := by
          funext i
          have hi : ‖ψ₂ i‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖ψ₂ j‖)).mp h2z i (Finset.mem_univ i)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
        have hr2 : (star ψ₂ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ₂)).re = 0 := by
          rw [hψ2]; simp
        have h1eq : ∑ i : V.Proof, ‖ψ₁ i‖ ^ 2 = 2 := by linarith
        exact normalize_case ψ₁ (by rw [h1eq]; linarith) h1pos
    · have h1z : ∑ i : V.Proof, ‖ψ₁ i‖ ^ 2 = 0 := le_antisymm (not_lt.mp h1pos) hnn1
      have hψ1 : ψ₁ = 0 := by
        funext i
        have hi : ‖ψ₁ i‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖ψ₁ j‖)).mp h1z i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
      have hr1 : (star ψ₁ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ₁)).re = 0 := by
        rw [hψ1]; simp
      have h2eq : ∑ i : V.Proof, ‖ψ₂ i‖ ^ 2 = 2 := by linarith
      exact normalize_case ψ₂ (by rw [h2eq]; linarith) (by linarith)
  · rintro ⟨ψ, hψ_norm, hψ_c⟩
    let v : Bool × V.Proof → ℂ := fun x => if x.1 then ((ψ x.2).im : ℂ) else ((ψ x.2).re : ℂ)
    let φ : (dyadicCompileVerifier V).Proof → ℂ := v ∘ dyadicSplitProof V.proofQubits
    have hv1 : ∀ i, v (false, i) + Complex.I * v (true, i) = ψ i := fun i => by
      simp only [v, Bool.false_eq_true, ↓reduceIte]; rw [mul_comm, Complex.re_add_im]
    have hv2 : ∀ i, star (v (false, i)) + Complex.I * star (v (true, i)) = ψ i := fun i => by
      simp only [v, Bool.false_eq_true, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      rw [mul_comm, Complex.re_add_im]
    have hnorm_id := complexRealRep_norm_identity v
    have hv_norm : ∑ x : Bool × V.Proof, ‖v x‖ ^ 2 = 1 := by
      simp only [hv1, hv2, hψ_norm] at hnorm_id
      linarith
    have hφ_norm : ∑ p : (dyadicCompileVerifier V).Proof, ‖φ p‖ ^ 2 = 1 := by
      change ∑ p : Basis (V.proofQubits + 1), ‖v (dyadicSplitProof V.proofQubits p)‖ ^ 2 = 1
      rw [Equiv.sum_comp (dyadicSplitProof V.proofQubits) (fun x => ‖v x‖ ^ 2)]
      exact hv_norm
    have hray_id := complexRealRep_rayleigh_identity V.acceptanceOperator v
    have hray_v : (star v ⬝ᵥ (complexRealRep V.acceptanceOperator *ᵥ v)).re =
        (star ψ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ)).re := by
      have h1 : (fun i => v (false, i) + Complex.I * v (true, i)) = ψ := funext hv1
      have h2 : (fun i => star (v (false, i)) + Complex.I * star (v (true, i))) = ψ := funext hv2
      dsimp only at hray_id
      rw [h1, h2] at hray_id
      linarith
    have hray_φ : star φ ⬝ᵥ ((complexRealRep V.acceptanceOperator).submatrix
        (dyadicSplitProof V.proofQubits) (dyadicSplitProof V.proofQubits) *ᵥ φ) =
        star v ⬝ᵥ (complexRealRep V.acceptanceOperator *ᵥ v) := by
      have h := rayleigh_submatrix_equiv (dyadicSplitProof V.proofQubits)
        (complexRealRep V.acceptanceOperator) φ
      have hcomp : φ ∘ (dyadicSplitProof V.proofQubits).symm = v := by
        funext x; simp [φ]
      rwa [hcomp] at h
    refine ⟨φ, hφ_norm, ?_⟩
    change c ≤ (star φ ⬝ᵥ ((complexRealRep V.acceptanceOperator).submatrix
      (dyadicSplitProof V.proofQubits) (dyadicSplitProof V.proofQubits) *ᵥ φ)).re
    rw [hray_φ, hray_v]
    exact hψ_c

/-- Exact soundness preservation for `dyadicCompileVerifier` (both directions!). -/
theorem dyadicCompileVerifier_acceptsAllAtMost (V : Verifier gatesHP) (s : ℝ) :
    (dyadicCompileVerifier V).AcceptsAllProofsAtMost s ↔ V.AcceptsAllProofsAtMost s := by
  rw [acceptsAllProofsAtMost_iff_rayleigh, acceptsAllProofsAtMost_iff_rayleigh,
    dyadicCompileVerifier_acceptanceOperator]
  constructor
  · intro hAll ψ hψ_norm
    let v : Bool × V.Proof → ℂ := fun x => if x.1 then ((ψ x.2).im : ℂ) else ((ψ x.2).re : ℂ)
    let φ : (dyadicCompileVerifier V).Proof → ℂ := v ∘ dyadicSplitProof V.proofQubits
    have hv1 : ∀ i, v (false, i) + Complex.I * v (true, i) = ψ i := fun i => by
      simp only [v, Bool.false_eq_true, ↓reduceIte]; rw [mul_comm, Complex.re_add_im]
    have hv2 : ∀ i, star (v (false, i)) + Complex.I * star (v (true, i)) = ψ i := fun i => by
      simp only [v, Bool.false_eq_true, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      rw [mul_comm, Complex.re_add_im]
    have hnorm_id := complexRealRep_norm_identity v
    have hv_norm : ∑ x : Bool × V.Proof, ‖v x‖ ^ 2 = 1 := by
      simp only [hv1, hv2, hψ_norm] at hnorm_id; linarith
    have hφ_norm : ∑ p : (dyadicCompileVerifier V).Proof, ‖φ p‖ ^ 2 = 1 := by
      change ∑ p : Basis (V.proofQubits + 1), ‖v (dyadicSplitProof V.proofQubits p)‖ ^ 2 = 1
      rw [Equiv.sum_comp (dyadicSplitProof V.proofQubits) (fun x => ‖v x‖ ^ 2)]
      exact hv_norm
    have hray_id := complexRealRep_rayleigh_identity V.acceptanceOperator v
    have hray_v : (star v ⬝ᵥ (complexRealRep V.acceptanceOperator *ᵥ v)).re =
        (star ψ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ)).re := by
      dsimp only at hray_id
      rw [show (fun i => v (false, i) + Complex.I * v (true, i)) = ψ from funext hv1,
        show (fun i => star (v (false, i)) + Complex.I * star (v (true, i))) = ψ from funext hv2] at hray_id
      linarith
    have hray_φ : star φ ⬝ᵥ ((complexRealRep V.acceptanceOperator).submatrix
        (dyadicSplitProof V.proofQubits) (dyadicSplitProof V.proofQubits) *ᵥ φ) =
        star v ⬝ᵥ (complexRealRep V.acceptanceOperator *ᵥ v) := by
      have h := rayleigh_submatrix_equiv (dyadicSplitProof V.proofQubits)
        (complexRealRep V.acceptanceOperator) φ
      have hcomp : φ ∘ (dyadicSplitProof V.proofQubits).symm = v := by
        funext x; simp [φ]
      rwa [hcomp] at h
    have hle := hAll φ hφ_norm
    change (star φ ⬝ᵥ ((complexRealRep V.acceptanceOperator).submatrix
      (dyadicSplitProof V.proofQubits) (dyadicSplitProof V.proofQubits) *ᵥ φ)).re ≤ s at hle
    rwa [hray_φ, hray_v] at hle
  · intro hAll φ hφ_norm
    change Basis (V.proofQubits + 1) → ℂ at φ
    let v : Bool × V.Proof → ℂ := φ ∘ (dyadicSplitProof V.proofQubits).symm
    have hv_norm : ∑ x : Bool × V.Proof, ‖v x‖ ^ 2 = 1 := by
      simpa [v] using (Equiv.sum_comp (dyadicSplitProof V.proofQubits).symm (fun p => ‖φ p‖ ^ 2)).trans hφ_norm
    have hv_ray := rayleigh_submatrix_equiv (dyadicSplitProof V.proofQubits)
      (complexRealRep V.acceptanceOperator) φ
    change (star φ ⬝ᵥ ((complexRealRep V.acceptanceOperator).submatrix
      (dyadicSplitProof V.proofQubits) (dyadicSplitProof V.proofQubits) *ᵥ φ)).re ≤ s
    rw [hv_ray]
    have hscale : ∀ ψ : V.Proof → ℂ,
        (star ψ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ)).re ≤ s * ∑ i : V.Proof, ‖ψ i‖ ^ 2 := by
      intro ψ
      have hnn : 0 ≤ ∑ i : V.Proof, ‖ψ i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      by_cases hpos : 0 < ∑ i : V.Proof, ‖ψ i‖ ^ 2
      · set r : ℝ := Real.sqrt (∑ i : V.Proof, ‖ψ i‖ ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
        have hr_sq : r ^ 2 = ∑ i : V.Proof, ‖ψ i‖ ^ 2 := Real.sq_sqrt (le_of_lt hpos)
        let u : V.Proof → ℂ := fun i => ((r⁻¹ : ℝ) : ℂ) * ψ i
        have hu_norm : ∑ i : V.Proof, ‖u i‖ ^ 2 = 1 := by
          simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
            mul_pow, ← Finset.mul_sum, ← hr_sq]
          field_simp [hr_pos.ne']
        have hle := hAll u hu_norm
        have hray_u : star u ⬝ᵥ (V.acceptanceOperator *ᵥ u) =
            ((r⁻¹ ^ 2 : ℝ) : ℂ) * (star ψ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ)) := by
          simp only [u, dotProduct, Matrix.mulVec, Pi.star_apply, map_mul, Complex.star_def,
            Complex.conj_ofReal, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast; ring
        rw [hray_u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
        have hcancel : r ^ 2 * (r⁻¹ ^ 2 * (star ψ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ)).re) =
            (star ψ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ)).re := by field_simp [hr_pos.ne']
        rw [hcancel, hr_sq] at hmul
        linarith
      · have hz : ∑ i : V.Proof, ‖ψ i‖ ^ 2 = 0 := le_antisymm (not_lt.mp hpos) hnn
        have hψ : ψ = 0 := by
          funext i
          have hi : ‖ψ i‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖ψ j‖)).mp hz i (Finset.mem_univ i)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
        rw [hψ]; simp
    let ψ₁ : V.Proof → ℂ := fun i => v (false, i) + Complex.I * v (true, i)
    let ψ₂ : V.Proof → ℂ := fun i => star (v (false, i)) + Complex.I * star (v (true, i))
    have hnorm_id : (∑ i : V.Proof, ‖ψ₁ i‖ ^ 2) + (∑ i : V.Proof, ‖ψ₂ i‖ ^ 2) = 2 := by
      have h := complexRealRep_norm_identity v
      rw [hv_norm, mul_one] at h; exact h
    have hray_id : 2 * (star v ⬝ᵥ (complexRealRep V.acceptanceOperator *ᵥ v)).re =
        (star ψ₁ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ₁)).re +
          (star ψ₂ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ₂)).re :=
      complexRealRep_rayleigh_identity V.acceptanceOperator v
    have h1 := hscale ψ₁
    have h2 := hscale ψ₂
    have hsum : (star ψ₁ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ₁)).re +
        (star ψ₂ ⬝ᵥ (V.acceptanceOperator *ᵥ ψ₂)).re ≤
        s * ((∑ i : V.Proof, ‖ψ₁ i‖ ^ 2) + (∑ i : V.Proof, ‖ψ₂ i‖ ^ 2)) := by
      linarith
    rw [hnorm_id, ← hray_id] at hsum
    linarith

/-- Computable raw-circuit translation for `DyadicCompiler`. -/
def dyadicCompileRawInstr (n : ℕ) : RawEncoding.Instruction → List RawEncoding.Instruction
  | ⟨0, [w]⟩ => [⟨3, [w + 1, n + 1]⟩]
  | ⟨1, [a, b]⟩ => [⟨3, [0, n + 1]⟩, ⟨2, [a + 1, b + 1, 0]⟩, ⟨3, [0, n + 1]⟩, ⟨2, [a + 1, b + 1, 0]⟩]
  | _ => []

def dyadicCompileRaw (V : RawEncoding.Circuit) : RawEncoding.Circuit :=
  ⟨V.proofQubits + 1, V.ancillaQubits + 1, V.output + 1,
    V.gates.flatMap (dyadicCompileRawInstr (V.proofQubits + V.ancillaQubits))⟩

lemma dyadicCompileInstr_erase {n : ℕ} (i : Instr gatesHP n) :
    (dyadicCompileInstr i).map RawEncoding.eraseInstr =
      dyadicCompileRawInstr n (RawEncoding.eraseInstr i) := by
  rcases i with ⟨g, t⟩
  fin_cases g <;> rfl

lemma dyadicCompileRaw_erase (V : Verifier gatesHP) :
    dyadicCompileRaw (RawEncoding.eraseVerifier V) =
      RawEncoding.eraseVerifier (dyadicCompileVerifier V) := by
  simp only [dyadicCompileRaw, RawEncoding.eraseVerifier, dyadicCompileVerifier, List.flatMap_map]
  congr 1
  rw [List.map_map]
  have hmap : (RawEncoding.eraseInstr ∘ Instr.mapWires
      (G := gatesG2) (finCongr (show V.proofQubits + V.ancillaQubits + 2 =
        (V.proofQubits + 1) + (V.ancillaQubits + 1) by omega)).toEmbedding) =
      RawEncoding.eraseInstr := by
    funext i
    simp only [Function.comp_apply, RawEncoding.eraseInstr, Instr.mapWires]
    rfl
  rw [hmap]
  simp only [dyadicCompileGates, List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  exact (dyadicCompileInstr_erase i).symm

/-- Total executable `Str → Str` compiler for `DyadicCompiler`. -/
def dyadicCompileCode : Str → Str :=
  RawEncoding.compile RawEncoding.hpTable dyadicCompileRaw ⟨0, 1, 0, []⟩

@[simp] theorem dyadicCompileCode_encode (V : Verifier gatesHP) :
    dyadicCompileCode V.encode = (dyadicCompileVerifier V).encode :=
  RawEncoding.compile_encode RawEncoding.hpTable RawEncoding.hpTable_correct _ _ _
    dyadicCompileRaw_erase V

end DyadicCompiler

/-! ## Section 3: Exact `HTCompiler` (`gatesG2 → gatesHT`) and `ReverseCompiler` (`gatesHT → gatesHP`) -/

section HTCompiler

def htHAt {n : ℕ} (w : Fin n) : Instr gatesHT n where
  gate := ⟨0, by decide⟩
  targets := show Fin 1 ↪ Fin n from ⟨fun _ => w, by intro i j _; exact Subsingleton.elim i j⟩

def htTAt {n : ℕ} (e : Fin 3 ↪ Fin n) : Instr gatesHT n where
  gate := ⟨1, by decide⟩
  targets := e

noncomputable def htHHAt {n : ℕ} (e : Fin 2 ↪ Fin n) : List (Instr gatesHT n) :=
  [htHAt (e 0), htHAt (e 1)]

/-- `H` on a single wire `w : Fin n` has explicit entries. -/
private lemma htHAt_matrix_apply {n : ℕ} (w : Fin n) (y x : Basis n) :
    (htHAt w).matrix y x =
      if ∀ u, w ≠ u → y u = x u then
        if y w && x w then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      else 0 := by
  unfold Instr.matrix
  rw [Matrix.of_apply]
  change (if ∀ u : Fin n, (∀ a : Fin 1, w ≠ u) → y u = x u then
      if y w && x w then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) = _
  have hcond : (∀ u : Fin n, (∀ a : Fin 1, w ≠ u) → y u = x u) ↔
      (∀ u : Fin n, w ≠ u → y u = x u) := by
    constructor
    · intro h u hu; exact h u (fun _ => hu)
    · intro h u hu; exact h u (hu 0)
  by_cases h : ∀ u : Fin n, w ≠ u → y u = x u
  · rw [if_pos (hcond.mpr h), if_pos h]
  · rw [if_neg (mt hcond.mp h), if_neg h]

/-- Multiplying a diagonal matrix on both sides by `H_w` gives a 2-term sum on wire `w`. -/
private lemma htHAt_conj_diagonal {n : ℕ} (w : Fin n) (d : Basis n → ℂ) (y x : Basis n) :
    ((htHAt w).matrix * Matrix.diagonal d * (htHAt w).matrix) y x =
      if ∀ u, w ≠ u → y u = x u then
        (1 / 2 : ℂ) *
          (d (Function.update x w false) +
            (if y w then -1 else 1) * (if x w then -1 else 1) * d (Function.update x w true))
      else 0 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, htHAt_matrix_apply]
  by_cases h : ∀ u, w ≠ u → y u = x u
  · rw [if_pos h]
    let e : Basis n ≃ Bool × ({u : Fin n // u ≠ w} → Bool) :=
      { toFun := fun z => (z w, fun u => z u.1)
        invFun := fun p u => if hu : u = w then p.1 else p.2 ⟨u, hu⟩
        left_inv := fun z => by funext u; by_cases hu : u = w <;> simp [hu]
        right_inv := fun ⟨b, f⟩ => Prod.ext (by simp) (by funext ⟨u, hu⟩; simp [hu]) }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single (fun u : {u : Fin n // u ≠ w} => x u.1)]
    · rw [Fintype.sum_bool]
      have hupd : ∀ b : Bool, e.symm (b, fun u : {u : Fin n // u ≠ w} => x u.1) =
          Function.update x w b := by
        intro b; funext u
        by_cases hu : u = w
        · subst hu; simp [e]
        · simp [e, hu]
      rw [hupd true, hupd false]
      have hyt : ∀ u, w ≠ u → y u = Function.update x w true u := fun u hu => by
        rw [Function.update_of_ne hu.symm]; exact h u hu
      have hyf : ∀ u, w ≠ u → y u = Function.update x w false u := fun u hu => by
        rw [Function.update_of_ne hu.symm]; exact h u hu
      have hxt : ∀ u, w ≠ u → Function.update x w true u = x u := fun u hu =>
        Function.update_of_ne hu.symm _ _
      have hxf : ∀ u, w ≠ u → Function.update x w false u = x u := fun u hu =>
        Function.update_of_ne hu.symm _ _
      rw [if_pos hyt, if_pos hyf, if_pos hxt, if_pos hxf]
      simp only [Function.update_self]
      cases y w <;> cases x w <;> simp <;> ring_nf <;> rw [show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 by rw [sq, hs]] <;> ring
    · intro f _ hf
      apply Finset.sum_eq_zero; intro b _
      have hne : ¬ ∀ u, w ≠ u → e.symm (b, f) u = x u := by
        intro hall
        apply hf; funext ⟨u, hu⟩
        have := hall u hu.symm
        simpa [e, hu] using this
      rw [if_neg hne, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rw [if_neg h]
    apply Finset.sum_eq_zero; intro z _
    by_cases hz : ∀ u, w ≠ u → z u = x u
    · have hny : ¬ ∀ u, w ≠ u → y u = z u := fun hyz => h (fun u hu => (hyz u hu).trans (hz u hu))
      rw [if_neg hny, zero_mul, zero_mul]
    · rw [if_neg hz, mul_zero]

/-- Two Hadamards on distinct wires equal `gateHH` on those wires. -/
private lemma htHHAt_matrix_eq_gateHH {n : ℕ} (e : Fin 2 ↪ Fin n) :
    circuitMatrix (htHHAt e) = (⟨⟨3, by decide⟩, e⟩ : Instr gatesG2 n).matrix := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hne : e 0 ≠ e 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (e.injective h)
  simp only [htHHAt, circuitMatrix, Matrix.one_mul]
  ext y x
  rw [Matrix.mul_apply]
  simp_rw [htHAt_matrix_apply]
  unfold Instr.matrix; rw [Matrix.of_apply]
  change _ = if ∀ w : Fin n, (∀ a : Fin 2, e a ≠ w) → y w = x w then
      if xor (y (e 0) && x (e 0)) (y (e 1) && x (e 1)) then -(1 / 2 : ℂ) else (1 / 2 : ℂ) else 0
  have hcond : (∀ w : Fin n, (∀ a : Fin 2, e a ≠ w) → y w = x w) ↔
      (∀ w : Fin n, e 0 ≠ w → e 1 ≠ w → y w = x w) := by
    constructor
    · intro h w h0 h1; exact h w (fun a => by fin_cases a; exact h0; exact h1)
    · intro h w ha; exact h w (ha 0) (ha 1)
  by_cases hall : ∀ w : Fin n, e 0 ≠ w → e 1 ≠ w → y w = x w
  · rw [if_pos (hcond.mpr hall)]
    let z₀ : Basis n := Function.update x (e 0) (y (e 0))
    rw [Finset.sum_eq_single z₀]
    · have h1 : ∀ u, e 1 ≠ u → y u = z₀ u := by
        intro u hu
        by_cases h0 : u = e 0
        · subst h0; simp [z₀]
        · simp [z₀, Function.update_of_ne h0, hall u (Ne.symm h0) hu]
      have h0 : ∀ u, e 0 ≠ u → z₀ u = x u := fun u hu => Function.update_of_ne hu.symm _ _
      rw [if_pos h1, if_pos h0]
      have hz0 : z₀ (e 0) = y (e 0) := Function.update_self _ _ _
      have hz1 : z₀ (e 1) = x (e 1) := Function.update_of_ne hne.symm _ _
      rw [hz0, hz1]
      cases (y (e 0) && x (e 0)) <;> cases (y (e 1) && x (e 1)) <;> simp [hs, -one_div]
    · intro z _ hne_z
      by_cases h0 : ∀ u, e 0 ≠ u → z u = x u
      · have h1 : ¬ ∀ u, e 1 ≠ u → y u = z u := by
          intro h1; apply hne_z; funext u
          by_cases hu0 : u = e 0
          · subst hu0; simp [z₀, (h1 (e 0) hne.symm).symm]
          · simp [z₀, Function.update_of_ne hu0, h0 u (Ne.symm hu0)]
        rw [if_neg h1, zero_mul]
      · rw [if_neg h0, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · rw [if_neg (mt hcond.mp hall)]
    apply Finset.sum_eq_zero; intro z _
    by_cases h0 : ∀ u, e 0 ≠ u → z u = x u
    · have h1 : ¬ ∀ u, e 1 ≠ u → y u = z u := by
        intro h1; apply hall; intro u hu0 hu1
        exact (h1 u hu1).trans (h0 u hu0)
      rw [if_neg h1, zero_mul]
    · rw [if_neg h0, mul_zero]

/-- Takeuchi's 4-qubit `{H, Toffoli}` gadgets. -/
noncomputable def htQuarterTurn : List (Instr gatesHT 4) :=
  htHHAt simulationHH.targets ++ [htTAt simulationToffoli.targets] ++
    htHHAt simulationHH.targets ++ [htTAt simulationToffoli.targets]

noncomputable def htControlledZ : List (Instr gatesHT 4) :=
  htQuarterTurn ++ htQuarterTurn

noncomputable def htControlledNot : List (Instr gatesHT 4) :=
  [htHAt 2] ++ htControlledZ ++ [htHAt 2]

noncomputable def htBitFlipClean : List (Instr gatesHT 4) :=
  [htHAt 1] ++ htControlledNot ++ htControlledZ ++ htControlledNot ++ [htHAt 1]

private lemma htQuarterTurn_matrix :
    circuitMatrix htQuarterTurn = circuitMatrix realControlledPhaseCircuit := by
  have hT : (htTAt simulationToffoli.targets).matrix = simulationToffoli.matrix := rfl
  have hHH : circuitMatrix (htHHAt simulationHH.targets) = simulationHH.matrix :=
    htHHAt_matrix_eq_gateHH simulationHH.targets
  simp only [htQuarterTurn, realControlledPhaseCircuit, circuitMatrix_append, circuitMatrix,
    Matrix.one_mul, hT, hHH, Matrix.mul_assoc]

/-- `htControlledZ` implements `CZ` on wires `1, 2` and identity on wires `0, 3`. -/
theorem htControlledZ_matrix :
    circuitMatrix htControlledZ =
      Matrix.diagonal (fun x : Basis 4 => if x 1 && x 2 then (-1 : ℂ) else 1) := by
  rw [htControlledZ, circuitMatrix_append, htQuarterTurn_matrix, realControlledPhaseCircuit_matrix]
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← complexRealRep_mul]
  have hsq : controlledPhaseMatrix * controlledPhaseMatrix =
      Matrix.diagonal (fun x : Basis 2 => if x 0 && x 1 then (-1 : ℂ) else 1) := by
    ext y x
    simp only [Matrix.mul_apply, controlledPhaseMatrix, Matrix.of_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single x]
    · by_cases h : y = x
      · subst h; cases (y 0 && y 1) <;> simp
      · simp [h]
    · intro z _ hz; simp [hz]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hsq]
  ext y x
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, splitFour, Equiv.coe_fn_mk,
    complexRealRep, Matrix.map_apply, realRep, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h
    rw [if_pos rfl, if_pos rfl, if_pos rfl, mul_one]
    cases y 0 <;> cases hy1 : y 1 <;> cases hy2 : y 2 <;> simp [hy1, hy2]
  · rw [if_neg h]
    by_cases h3 : y 3 = x 3
    · rw [if_pos h3, mul_one]
      by_cases h12 : (![y 1, y 2] : Basis 2) = ![x 1, x 2]
      · have h0 : y 0 ≠ x 0 := by
          intro h0; apply h; funext i; fin_cases i
          · exact h0
          · exact congrFun h12 0
          · exact congrFun h12 1
          · exact h3
        rw [if_pos h12]
        cases hy0 : y 0 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
          simp_all
      · rw [if_neg h12]
        cases y 0 <;> cases x 0 <;> simp
    · rw [if_neg h3, mul_zero]

private def htCnotAction (x : Basis 4) : Basis 4 := ![x 0, x 1, xor (x 2) (x 1), x 3]

/-- `htControlledNot` implements `CNOT(1 → 2)` and identity on wires `0, 3`. -/
theorem htControlledNot_matrix :
    circuitMatrix htControlledNot = classicalMatrix htCnotAction := by
  simp only [htControlledNot, circuitMatrix_append, circuitMatrix_singleton, htControlledZ_matrix,
    ← Matrix.mul_assoc]
  ext y x
  rw [htHAt_conj_diagonal 2]
  simp only [classicalMatrix, Matrix.of_apply]
  have hcond : (∀ u : Fin 4, (2 : Fin 4) ≠ u → y u = x u) ↔
      (y 0 = x 0 ∧ y 1 = x 1 ∧ y 3 = x 3) := by
    constructor
    · intro h; exact ⟨h 0 (by decide), h 1 (by decide), h 3 (by decide)⟩
    · rintro ⟨h0, h1, h3⟩ u hu; fin_cases u
      · exact h0
      · exact h1
      · exact False.elim (hu rfl)
      · exact h3
  by_cases h : y 0 = x 0 ∧ y 1 = x 1 ∧ y 3 = x 3
  · rcases h with ⟨h0, h1, h3⟩
    rw [if_pos (hcond.mpr ⟨h0, h1, h3⟩)]
    have hyx : y = htCnotAction x ↔ y 2 = xor (x 2) (x 1) := by
      constructor
      · intro heq; rw [heq]; rfl
      · intro h2; funext i; fin_cases i
        · exact h0
        · exact h1
        · exact h2
        · exact h3
    have hf1 : Function.update x (2 : Fin 4) false 1 = x 1 := Function.update_of_ne (by decide) _ _
    have ht1 : Function.update x (2 : Fin 4) true 1 = x 1 := Function.update_of_ne (by decide) _ _
    have hf2 : Function.update x (2 : Fin 4) false 2 = false := Function.update_self _ _ _
    have ht2 : Function.update x (2 : Fin 4) true 2 = true := Function.update_self _ _ _
    rw [hf1, ht1, hf2, ht2]
    by_cases h2 : y 2 = xor (x 2) (x 1)
    · rw [if_pos (hyx.mpr h2), h2]
      cases x 1 <;> cases x 2 <;> simp <;> norm_num
    · rw [if_neg (mt hyx.mp h2)]
      cases hy2 : y 2 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
        simp [hy2, hx1, hx2] at h2 ⊢ <;> norm_num
  · rw [if_neg (mt hcond.mp h)]
    have hne : y ≠ htCnotAction x := by
      intro heq; apply h; refine ⟨?_, ?_, ?_⟩ <;> rw [heq] <;> rfl
    rw [if_neg hne]

private def htNegCtrlAction (x : Basis 4) : Basis 4 := ![x 0, xor (x 1) (!x 2), x 2, x 3]

/-- `htBitFlipClean` implements `x 1 ↦ x 1 ⊕ !x 2` (flipping wire `1` when wire `2` is `false`),
    leaving wires `0, 2, 3` unchanged. -/
theorem htBitFlipClean_matrix :
    circuitMatrix htBitFlipClean = classicalMatrix htNegCtrlAction := by
  have hmid : circuitMatrix (htControlledNot ++ htControlledZ ++ htControlledNot) =
      Matrix.diagonal (fun x : Basis 4 => if x 1 && !x 2 then (-1 : ℂ) else 1) := by
    simp only [circuitMatrix_append, htControlledNot_matrix, htControlledZ_matrix, ← Matrix.mul_assoc]
    have hinv : Function.Involutive htCnotAction := by
      intro x; funext i; fin_cases i <;> simp [htCnotAction]
    ext y x
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    change ∑ z : Basis 4, (if y = htCnotAction z then (1 : ℂ) else 0) *
        (if z 1 && z 2 then -1 else 1) * (if z = htCnotAction x then 1 else 0) = _
    rw [Finset.sum_eq_single (htCnotAction x)]
    · rw [if_pos rfl, mul_one]
      have hcond : y = htCnotAction (htCnotAction x) ↔ y = x := by rw [hinv x]
      by_cases h : y = x
      · subst h; rw [if_pos (hcond.mpr rfl), Matrix.diagonal_apply_eq]
        change (1 : ℂ) * (if y 1 && xor (y 2) (y 1) then (-1 : ℂ) else 1) = if y 1 && !y 2 then -1 else 1
        cases y 1 <;> cases y 2 <;> simp
      · rw [if_neg (mt hcond.mp h), zero_mul, Matrix.diagonal_apply_ne _ h]
    · intro z _ hz; rw [if_neg hz, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hfull : circuitMatrix htBitFlipClean =
      (htHAt 1).matrix *
        Matrix.diagonal (fun x : Basis 4 => if x 1 && !x 2 then (-1 : ℂ) else 1) *
        (htHAt 1).matrix := by
    have h1 : htBitFlipClean = [htHAt 1] ++ (htControlledNot ++ htControlledZ ++ htControlledNot) ++ [htHAt 1] := by
      simp [htBitFlipClean, List.append_assoc]
    rw [h1, circuitMatrix_append, circuitMatrix_append, circuitMatrix_singleton, hmid, ← Matrix.mul_assoc]
  rw [hfull]
  ext y x
  rw [htHAt_conj_diagonal 1]
  simp only [classicalMatrix, Matrix.of_apply]
  have hcond : (∀ u : Fin 4, (1 : Fin 4) ≠ u → y u = x u) ↔
      (y 0 = x 0 ∧ y 2 = x 2 ∧ y 3 = x 3) := by
    constructor
    · intro h; exact ⟨h 0 (by decide), h 2 (by decide), h 3 (by decide)⟩
    · rintro ⟨h0, h2, h3⟩ u hu; fin_cases u
      · exact h0
      · exact False.elim (hu rfl)
      · exact h2
      · exact h3
  by_cases h : y 0 = x 0 ∧ y 2 = x 2 ∧ y 3 = x 3
  · rcases h with ⟨h0, h2, h3⟩
    rw [if_pos (hcond.mpr ⟨h0, h2, h3⟩)]
    have hyx : y = htNegCtrlAction x ↔ y 1 = xor (x 1) (!x 2) := by
      constructor
      · intro heq; rw [heq]; rfl
      · intro h1; funext i; fin_cases i
        · exact h0
        · exact h1
        · exact h2
        · exact h3
    have hf1 : Function.update x (1 : Fin 4) false 1 = false := Function.update_self _ _ _
    have ht1 : Function.update x (1 : Fin 4) true 1 = true := Function.update_self _ _ _
    have hf2 : Function.update x (1 : Fin 4) false 2 = x 2 := Function.update_of_ne (by decide) _ _
    have ht2 : Function.update x (1 : Fin 4) true 2 = x 2 := Function.update_of_ne (by decide) _ _
    rw [hf1, ht1, hf2, ht2]
    by_cases h1 : y 1 = xor (x 1) (!x 2)
    · rw [if_pos (hyx.mpr h1), h1]
      cases x 1 <;> cases x 2 <;> simp <;> norm_num
    · rw [if_neg (mt hyx.mp h1)]
      cases hy1 : y 1 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
        simp [hy1, hx1, hx2] at h1 ⊢ <;> norm_num
  · rw [if_neg (mt hcond.mp h)]
    have hne : y ≠ htNegCtrlAction x := by
      intro heq; apply h; refine ⟨?_, ?_, ?_⟩ <;> rw [heq] <;> rfl
    rw [if_neg hne]

/-- Embeddings for `HTCompiler`: original wires `0..n-1`, three global clean ancillas `n, n+1, n+2`. -/
def htDataEmbedding (n : ℕ) : Fin n ↪ Fin (n + 3) :=
  ⟨Fin.castAdd 3, by intro i j h; exact Fin.ext (congrArg (fun w : Fin (n + 3) => w.val) h)⟩

def htXPlacement {n : ℕ} (w : Fin n) : Fin 4 ↪ Fin (n + 3) :=
  ⟨fun j => ⟨(![n + 1, w.val, n, n + 2] : Fin 4 → ℕ) j, by
      have hw := w.isLt; fin_cases j <;> simp <;> omega⟩, by
    intro i j hij
    have hw := w.isLt
    have he : (![n + 1, w.val, n, n + 2] : Fin 4 → ℕ) i =
        (![n + 1, w.val, n, n + 2] : Fin 4 → ℕ) j := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> simp_all <;> omega⟩

def htCnotPlacement {n : ℕ} (e : Fin 2 ↪ Fin n) : Fin 4 ↪ Fin (n + 3) :=
  ⟨fun j => ⟨(![n, (e 0).val, (e 1).val, n + 1] : Fin 4 → ℕ) j, by
      have h0 := (e 0).isLt; have h1 := (e 1).isLt; fin_cases j <;> simp <;> omega⟩, by
    intro i j hij
    have h0 := (e 0).isLt; have h1 := (e 1).isLt
    have hne : (e 0).val ≠ (e 1).val := fun h => by
      have := e.injective (Fin.ext h); simp at this
    have he : (![n, (e 0).val, (e 1).val, n + 1] : Fin 4 → ℕ) i =
        (![n, (e 0).val, (e 1).val, n + 1] : Fin 4 → ℕ) j := congrArg Fin.val hij
    fin_cases i <;> fin_cases j <;> simp_all <;> omega⟩

noncomputable def htCompileInstr {n : ℕ} (i : Instr gatesG2 n) : List (Instr gatesHT (n + 3)) := by
  by_cases h0 : i.gate.val = 0
  · have hg : i.gate = (⟨0, by decide⟩ : Fin gatesG2.length) := Fin.ext h0
    let w : Fin (gatesG2.get i.gate).arity := ⟨0, by rw [hg]; decide⟩
    exact htBitFlipClean.map (Instr.mapWires (htXPlacement (i.targets w)))
  · by_cases h1 : i.gate.val = 1
    · have hg : i.gate = (⟨1, by decide⟩ : Fin gatesG2.length) := Fin.ext h1
      let e : Fin 2 ↪ Fin n := (finCongr
        (show 2 = (gatesG2.get i.gate).arity by rw [hg]; rfl)).toEmbedding.trans i.targets
      exact htControlledNot.map (Instr.mapWires (htCnotPlacement e))
    · by_cases h2 : i.gate.val = 2
      · have hg : i.gate = (⟨2, by decide⟩ : Fin gatesG2.length) := Fin.ext h2
        let e : Fin 3 ↪ Fin n := (finCongr
          (show 3 = (gatesG2.get i.gate).arity by rw [hg]; rfl)).toEmbedding.trans i.targets
        exact [htTAt (e.trans (htDataEmbedding n))]
      · have hg : i.gate = (⟨3, by decide⟩ : Fin gatesG2.length) := by
          apply Fin.ext; change i.gate.val = 3
          have hi := i.gate.isLt; change i.gate.val < 4 at hi; omega
        let e : Fin 2 ↪ Fin n := (finCongr
          (show 2 = (gatesG2.get i.gate).arity by rw [hg]; rfl)).toEmbedding.trans i.targets
        exact [htHAt (htDataEmbedding n (e 0)), htHAt (htDataEmbedding n (e 1))]

noncomputable def htCompileGates {n : ℕ} (gs : List (Instr gatesG2 n)) :
    List (Instr gatesHT (n + 3)) :=
  gs.flatMap htCompileInstr

/-- Exact `HTCompiler` from `Verifier gatesG2` to `Verifier gatesHT` (adding 3 clean ancillas). -/
noncomputable def htCompileVerifier (V : Verifier gatesG2) : Verifier gatesHT where
  proofQubits := V.proofQubits
  ancillaQubits := V.ancillaQubits + 3
  gates := (htCompileGates V.gates).map (Instr.mapWires
    (finCongr (Nat.add_assoc V.proofQubits V.ancillaQubits 3)).toEmbedding)
  output := ⟨V.output.val, by have := V.output.isLt; omega⟩

/-- Append 3 clean `|0⟩` ancillas to an `n`-qubit basis state. -/
def htBasisZero {n : ℕ} (x : Basis n) : Basis (n + 3) := Fin.append x (fun _ => false)

def htCleanEmb (n : ℕ) : Matrix (Basis (n + 3)) (Basis n) ℂ :=
  Matrix.of fun y x => if y = htBasisZero x then 1 else 0

lemma htCleanEmb_isometry (n : ℕ) : (htCleanEmb n)ᴴ * htCleanEmb n = 1 := by
  ext y x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, htCleanEmb, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (htBasisZero x)]
  · by_cases h : y = x
    · subst h; simp
    · have hne : htBasisZero x ≠ htBasisZero y := by
        intro heq; apply h; funext i
        have := congrFun heq (Fin.castAdd 3 i)
        simpa [htBasisZero, Fin.append_left] using this.symm
      simp [hne, h]
  · intro z _ hz; simp [hz]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma htCompileInstr_clean {n : ℕ} (i : Instr gatesG2 n) :
    circuitMatrix (htCompileInstr i) * htCleanEmb n = htCleanEmb n * i.matrix := by
  have hmulL : ∀ (M : Matrix (Basis (n + 3)) (Basis (n + 3)) ℂ) (y : Basis (n + 3)) (x : Basis n),
      (M * htCleanEmb n) y x = M y (htBasisZero x) := fun M y x => by
    simp only [Matrix.mul_apply, htCleanEmb, Matrix.of_apply]
    rw [Finset.sum_eq_single (htBasisZero x)]
    · simp
    · intro z _ hz; simp [hz]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hmulR : ∀ (A : Matrix (Basis n) (Basis n) ℂ) (y : Basis (n + 3)) (x : Basis n),
      (htCleanEmb n * A) y x =
        if ∀ j : Fin 3, y (Fin.natAdd n j) = false then A (y ∘ Fin.castAdd 3) x else 0 := fun A y x => by
    simp only [Matrix.mul_apply, htCleanEmb, Matrix.of_apply]
    by_cases hclean : ∀ j : Fin 3, y (Fin.natAdd n j) = false
    · rw [if_pos hclean]
      have hy : y = htBasisZero (y ∘ Fin.castAdd 3) := by
        funext u
        refine Fin.addCases (fun k => ?_) (fun j => ?_) u
        · simp [htBasisZero, Fin.append_left]
        · simp [htBasisZero, Fin.append_right, hclean j]
      rw [Finset.sum_eq_single (y ∘ Fin.castAdd 3)]
      · rw [if_pos hy, one_mul]
      · intro z _ hz
        have hne : y ≠ htBasisZero z := by
          intro heq; apply hz; funext k
          have := congrFun heq (Fin.castAdd 3 k)
          simpa [htBasisZero, Fin.append_left] using this.symm
        rw [if_neg hne, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [if_neg hclean]
      apply Finset.sum_eq_zero; intro z _
      have hne : y ≠ htBasisZero z := by
        intro heq; apply hclean; intro j
        rw [heq]; simp [htBasisZero, Fin.append_right]
      rw [if_neg hne, zero_mul]
  rcases i with ⟨g, t⟩
  fin_cases g
  · change Fin 1 ↪ Fin n at t
    have hcomp : htCompileInstr (⟨⟨0, by decide⟩, t⟩ : Instr gatesG2 n) =
        htBitFlipClean.map (Instr.mapWires (htXPlacement (t 0))) := rfl
    change circuitMatrix (htCompileInstr (⟨⟨0, by decide⟩, t⟩ : Instr gatesG2 n)) * htCleanEmb n =
      htCleanEmb n * (⟨⟨0, by decide⟩, t⟩ : Instr gatesG2 n).matrix
    rw [hcomp, circuitMatrix_mapWires, htBitFlipClean_matrix]
    ext y x
    rw [hmulL, hmulR]
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, splitTargets_fst,
      Matrix.one_apply, classicalMatrix, Matrix.of_apply]
    -- Both sides equal `1` iff `y = htBasisZero (Function.update x (t 0) (!x (t 0)))`!
    let target : Basis (n + 3) := htBasisZero (Function.update x (t 0) (!x (t 0)))
    have hL : (y ∘ htXPlacement (t 0) = htNegCtrlAction (htBasisZero x ∘ htXPlacement (t 0)) ∧
        (splitTargets (htXPlacement (t 0)) y).2 =
          (splitTargets (htXPlacement (t 0)) (htBasisZero x)).2) ↔ y = target := by
      rw [← unaffected_iff]
      have ha0 : htXPlacement (t 0) 0 = Fin.natAdd n 1 := by ext; simp [htXPlacement]
      have ha1 : htXPlacement (t 0) 1 = Fin.castAdd 3 (t 0) := by ext; simp [htXPlacement]
      have ha2 : htXPlacement (t 0) 2 = Fin.natAdd n 0 := by ext; simp [htXPlacement]
      have ha3 : htXPlacement (t 0) 3 = Fin.natAdd n 2 := by ext; simp [htXPlacement]
      constructor
      · rintro ⟨hact, hrest⟩
        funext u
        refine Fin.addCases (fun k => ?_) (fun j => ?_) u
        · by_cases hk : k = t 0
          · subst hk
            have h1 := congrFun hact 1
            simp only [Function.comp_apply, htNegCtrlAction, ha1, ha2, Matrix.cons_val_one,
              Matrix.cons_val_two, htBasisZero, Fin.append_left, Fin.append_right] at h1
            simp [target, htBasisZero, Fin.append_left, h1]
          · have hnot : ∀ a : Fin 4, htXPlacement (t 0) a ≠ Fin.castAdd 3 k := by
              intro a ha; have hv := congrArg Fin.val ha
              have hklt := k.isLt; have htlt := (t 0).isLt
              fin_cases a <;> simp [htXPlacement] at hv
              · omega
              · exact hk (Fin.ext hv.symm)
              · omega
              · omega
            have := hrest (Fin.castAdd 3 k) hnot
            simp [target, htBasisZero, Fin.append_left, Function.update_of_ne hk] at this ⊢
            exact this
        · fin_cases j
          · have h2 := congrFun hact 2
            simp only [Function.comp_apply, htNegCtrlAction, ha2, Matrix.cons_val_two,
              htBasisZero, Fin.append_right] at h2
            simpa [target, htBasisZero, Fin.append_right] using h2
          · have h0 := congrFun hact 0
            simp only [Function.comp_apply, htNegCtrlAction, ha0, Matrix.cons_val_zero,
              htBasisZero, Fin.append_right] at h0
            simpa [target, htBasisZero, Fin.append_right] using h0
          · have h3 := congrFun hact 3
            simp only [Function.comp_apply, htNegCtrlAction, ha3, Matrix.cons_val_three,
              htBasisZero, Fin.append_right] at h3
            simpa [target, htBasisZero, Fin.append_right] using h3
      · intro hy; subst hy
        refine ⟨?_, ?_⟩
        · funext a; fin_cases a
          · simp [htNegCtrlAction, ha0, target, htBasisZero, Fin.append_right]
          · simp [htNegCtrlAction, ha1, ha2, target, htBasisZero, Fin.append_left, Fin.append_right]
          · simp [htNegCtrlAction, ha2, target, htBasisZero, Fin.append_right]
          · simp [htNegCtrlAction, ha3, target, htBasisZero, Fin.append_right]
        · intro w
          refine Fin.addCases (fun k hw => ?_) (fun j _ => ?_) w
          · have hk : k ≠ t 0 := fun hk => hw 1 (by rw [ha1, hk])
            simp [target, htBasisZero, Fin.append_left, Function.update_of_ne hk]
          · simp [target, htBasisZero, Fin.append_right]
    have hR : ((∀ j : Fin 3, y (Fin.natAdd n j) = false) ∧
        (∀ w : Fin n, (∀ a : Fin 1, t a ≠ w) → y (Fin.castAdd 3 w) = x w) ∧
        (fun a : Fin 1 => y (Fin.castAdd 3 (t a))) = ![!x (t 0)]) ↔ y = target := by
      constructor
      · rintro ⟨hclean, hrest, hact⟩
        funext u
        refine Fin.addCases (fun k => ?_) (fun j => ?_) u
        · by_cases hk : k = t 0
          · subst hk
            have := congrFun hact 0
            simpa [target, htBasisZero, Fin.append_left] using this
          · have := hrest k (fun a => by fin_cases a; exact Ne.symm hk)
            simpa [target, htBasisZero, Fin.append_left, Function.update_of_ne hk] using this
        · simpa [target, htBasisZero, Fin.append_right] using hclean j
      · intro hy; subst hy
        refine ⟨fun j => by simp [target, htBasisZero, Fin.append_right], ?_, ?_⟩
        · intro w hw
          have hne : w ≠ t 0 := Ne.symm (hw 0)
          simp [target, htBasisZero, Fin.append_left, Function.update_of_ne hne]
        · funext a; fin_cases a
          simp [target, htBasisZero, Fin.append_left]
    by_cases hy : y = target
    · rcases hL.mpr hy with ⟨hl1, hl2⟩
      rcases hR.mpr hy with ⟨hr1, hr2, hr3⟩
      rw [if_pos hl1, if_pos hl2, mul_one, if_pos hr1]
      unfold Instr.matrix; rw [Matrix.of_apply]
      change (1 : ℂ) = if ∀ w, (∀ a : Fin 1, t a ≠ w) → y (Fin.castAdd 3 w) = x w then
        if (fun a : Fin 1 => y (Fin.castAdd 3 (t a))) = ![!x (t 0)] then (1 : ℂ) else 0 else 0
      rw [if_pos hr2, if_pos hr3]
    · have hLn : ¬ (y ∘ htXPlacement (t 0) = htNegCtrlAction (htBasisZero x ∘ htXPlacement (t 0)) ∧
          (splitTargets (htXPlacement (t 0)) y).2 =
            (splitTargets (htXPlacement (t 0)) (htBasisZero x)).2) :=
        fun h => hy (hL.mp h)
      have hLHS : (if y ∘ htXPlacement (t 0) = htNegCtrlAction (htBasisZero x ∘ htXPlacement (t 0))
          then (1 : ℂ) else 0) *
          (if (splitTargets (htXPlacement (t 0)) y).2 =
            (splitTargets (htXPlacement (t 0)) (htBasisZero x)).2 then 1 else 0) = 0 := by
        by_cases h1 : y ∘ htXPlacement (t 0) = htNegCtrlAction (htBasisZero x ∘ htXPlacement (t 0))
        · rw [if_pos h1, if_neg (fun h2 => hLn ⟨h1, h2⟩), mul_zero]
        · rw [if_neg h1, zero_mul]
      rw [hLHS]
      by_cases hr1 : ∀ j : Fin 3, y (Fin.natAdd n j) = false
      · rw [if_pos hr1]
        unfold Instr.matrix; rw [Matrix.of_apply]
        change (0 : ℂ) = if ∀ w, (∀ a : Fin 1, t a ≠ w) → y (Fin.castAdd 3 w) = x w then
          if (fun a : Fin 1 => y (Fin.castAdd 3 (t a))) = ![!x (t 0)] then (1 : ℂ) else 0 else 0
        by_cases hr2 : ∀ w, (∀ a : Fin 1, t a ≠ w) → y (Fin.castAdd 3 w) = x w
        · rw [if_pos hr2, if_neg (fun hr3 => hy (hR.mp ⟨hr1, hr2, hr3⟩))]
        · rw [if_neg hr2]
      · rw [if_neg hr1]
  · change Fin 2 ↪ Fin n at t
    have hcomp : htCompileInstr (⟨⟨1, by decide⟩, t⟩ : Instr gatesG2 n) =
        htControlledNot.map (Instr.mapWires (htCnotPlacement t)) := rfl
    change circuitMatrix (htCompileInstr (⟨⟨1, by decide⟩, t⟩ : Instr gatesG2 n)) * htCleanEmb n =
      htCleanEmb n * (⟨⟨1, by decide⟩, t⟩ : Instr gatesG2 n).matrix
    rw [hcomp, circuitMatrix_mapWires, htControlledNot_matrix]
    ext y x
    rw [hmulL, hmulR]
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, splitTargets_fst,
      Matrix.one_apply, classicalMatrix, Matrix.of_apply]
    let target : Basis (n + 3) := htBasisZero (Function.update x (t 1) (xor (x (t 1)) (x (t 0))))
    have htne : t 0 ≠ t 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (t.injective h)
    have hL : (y ∘ htCnotPlacement t = htCnotAction (htBasisZero x ∘ htCnotPlacement t) ∧
        (splitTargets (htCnotPlacement t) y).2 =
          (splitTargets (htCnotPlacement t) (htBasisZero x)).2) ↔ y = target := by
      rw [← unaffected_iff]
      have ha0 : htCnotPlacement t 0 = Fin.natAdd n 0 := by ext; simp [htCnotPlacement]
      have ha1 : htCnotPlacement t 1 = Fin.castAdd 3 (t 0) := by ext; simp [htCnotPlacement]
      have ha2 : htCnotPlacement t 2 = Fin.castAdd 3 (t 1) := by ext; simp [htCnotPlacement]
      have ha3 : htCnotPlacement t 3 = Fin.natAdd n 1 := by ext; simp [htCnotPlacement]
      constructor
      · rintro ⟨hact, hrest⟩
        funext u
        refine Fin.addCases (fun k => ?_) (fun j => ?_) u
        · by_cases hk1 : k = t 1
          · subst hk1
            have h2 := congrFun hact 2
            simp only [Function.comp_apply, htCnotAction, ha1, ha2, Matrix.cons_val_two,
              htBasisZero, Fin.append_left] at h2
            simpa [target, htBasisZero, Fin.append_left] using h2
          · by_cases hk0 : k = t 0
            · subst hk0
              have h1 := congrFun hact 1
              simp only [Function.comp_apply, htCnotAction, ha1, Matrix.cons_val_one,
                htBasisZero, Fin.append_left] at h1
              simpa [target, htBasisZero, Fin.append_left, Function.update_of_ne htne] using h1
            · have hnot : ∀ a : Fin 4, htCnotPlacement t a ≠ Fin.castAdd 3 k := by
                intro a ha; have hv := congrArg Fin.val ha
                have hklt := k.isLt; have h0lt := (t 0).isLt; have h1lt := (t 1).isLt
                fin_cases a <;> simp [htCnotPlacement] at hv
                · omega
                · exact hk0 (Fin.ext hv.symm)
                · exact hk1 (Fin.ext hv.symm)
                · omega
              have := hrest (Fin.castAdd 3 k) hnot
              simpa [target, htBasisZero, Fin.append_left, Function.update_of_ne hk1] using this
        · fin_cases j
          · have h0 := congrFun hact 0
            simp only [Function.comp_apply, htCnotAction, ha0, Matrix.cons_val_zero,
              htBasisZero, Fin.append_right] at h0
            simpa [target, htBasisZero, Fin.append_right] using h0
          · have h3 := congrFun hact 3
            simp only [Function.comp_apply, htCnotAction, ha3, Matrix.cons_val_three,
              htBasisZero, Fin.append_right] at h3
            simpa [target, htBasisZero, Fin.append_right] using h3
          · have hnot : ∀ a : Fin 4, htCnotPlacement t a ≠ Fin.natAdd n 2 := by
              intro a ha; have hv := congrArg Fin.val ha
              have h0lt := (t 0).isLt; have h1lt := (t 1).isLt
              fin_cases a <;> simp [htCnotPlacement] at hv <;> omega
            have := hrest (Fin.natAdd n 2) hnot
            simpa [target, htBasisZero, Fin.append_right] using this
      · intro hy; subst hy
        refine ⟨?_, ?_⟩
        · funext a; fin_cases a
          · simp [htCnotAction, ha0, target, htBasisZero, Fin.append_right]
          · simp [htCnotAction, ha1, target, htBasisZero, Fin.append_left, Function.update_of_ne htne]
          · simp [htCnotAction, ha1, ha2, target, htBasisZero, Fin.append_left]
          · simp [htCnotAction, ha3, target, htBasisZero, Fin.append_right]
        · intro w
          refine Fin.addCases (fun k hw => ?_) (fun j _ => ?_) w
          · have hk1 : k ≠ t 1 := fun hk => hw 2 (by rw [ha2, hk])
            simp [target, htBasisZero, Fin.append_left, Function.update_of_ne hk1]
          · simp [target, htBasisZero, Fin.append_right]
    have hR : ((∀ j : Fin 3, y (Fin.natAdd n j) = false) ∧
        (∀ w : Fin n, (∀ a : Fin 2, t a ≠ w) → y (Fin.castAdd 3 w) = x w) ∧
        (fun a : Fin 2 => y (Fin.castAdd 3 (t a))) = ![x (t 0), xor (x (t 1)) (x (t 0))]) ↔ y = target := by
      constructor
      · rintro ⟨hclean, hrest, hact⟩
        funext u
        refine Fin.addCases (fun k => ?_) (fun j => ?_) u
        · by_cases hk1 : k = t 1
          · subst hk1
            have := congrFun hact 1
            simpa [target, htBasisZero, Fin.append_left] using this
          · by_cases hk0 : k = t 0
            · subst hk0
              have := congrFun hact 0
              simpa [target, htBasisZero, Fin.append_left, Function.update_of_ne htne] using this
            · have := hrest k (fun a => by fin_cases a; exact Ne.symm hk0; exact Ne.symm hk1)
              simpa [target, htBasisZero, Fin.append_left, Function.update_of_ne hk1] using this
        · simpa [target, htBasisZero, Fin.append_right] using hclean j
      · intro hy; subst hy
        refine ⟨fun j => by simp [target, htBasisZero, Fin.append_right], ?_, ?_⟩
        · intro w hw
          have hk1 : w ≠ t 1 := Ne.symm (hw 1)
          simp [target, htBasisZero, Fin.append_left, Function.update_of_ne hk1]
        · funext a; fin_cases a
          · simp [target, htBasisZero, Fin.append_left, Function.update_of_ne htne]
          · simp [target, htBasisZero, Fin.append_left]
    by_cases hy : y = target
    · rcases hL.mpr hy with ⟨hl1, hl2⟩
      rcases hR.mpr hy with ⟨hr1, hr2, hr3⟩
      rw [if_pos hl1, if_pos hl2, mul_one, if_pos hr1]
      unfold Instr.matrix; rw [Matrix.of_apply]
      change (1 : ℂ) = if ∀ w, (∀ a : Fin 2, t a ≠ w) → y (Fin.castAdd 3 w) = x w then
        if (fun a : Fin 2 => y (Fin.castAdd 3 (t a))) = ![x (t 0), xor (x (t 1)) (x (t 0))]
          then (1 : ℂ) else 0 else 0
      rw [if_pos hr2, if_pos hr3]
    · have hLn : ¬ (y ∘ htCnotPlacement t = htCnotAction (htBasisZero x ∘ htCnotPlacement t) ∧
          (splitTargets (htCnotPlacement t) y).2 =
            (splitTargets (htCnotPlacement t) (htBasisZero x)).2) :=
        fun h => hy (hL.mp h)
      have hLHS : (if y ∘ htCnotPlacement t = htCnotAction (htBasisZero x ∘ htCnotPlacement t)
          then (1 : ℂ) else 0) *
          (if (splitTargets (htCnotPlacement t) y).2 =
            (splitTargets (htCnotPlacement t) (htBasisZero x)).2 then 1 else 0) = 0 := by
        by_cases h1 : y ∘ htCnotPlacement t = htCnotAction (htBasisZero x ∘ htCnotPlacement t)
        · rw [if_pos h1, if_neg (fun h2 => hLn ⟨h1, h2⟩), mul_zero]
        · rw [if_neg h1, zero_mul]
      rw [hLHS]
      by_cases hr1 : ∀ j : Fin 3, y (Fin.natAdd n j) = false
      · rw [if_pos hr1]
        unfold Instr.matrix; rw [Matrix.of_apply]
        change (0 : ℂ) = if ∀ w, (∀ a : Fin 2, t a ≠ w) → y (Fin.castAdd 3 w) = x w then
          if (fun a : Fin 2 => y (Fin.castAdd 3 (t a))) = ![x (t 0), xor (x (t 1)) (x (t 0))]
            then (1 : ℂ) else 0 else 0
        by_cases hr2 : ∀ w, (∀ a : Fin 2, t a ≠ w) → y (Fin.castAdd 3 w) = x w
        · rw [if_pos hr2, if_neg (fun hr3 => hy (hR.mp ⟨hr1, hr2, hr3⟩))]
        · rw [if_neg hr2]
      · rw [if_neg hr1]
  · change Fin 3 ↪ Fin n at t
    have hcomp : htCompileInstr (⟨⟨2, by decide⟩, t⟩ : Instr gatesG2 n) =
        [htTAt (t.trans (htDataEmbedding n))] := rfl
    change circuitMatrix (htCompileInstr (⟨⟨2, by decide⟩, t⟩ : Instr gatesG2 n)) * htCleanEmb n =
      htCleanEmb n * (⟨⟨2, by decide⟩, t⟩ : Instr gatesG2 n).matrix
    rw [hcomp, circuitMatrix_singleton]
    have hmap : (htTAt (t.trans (htDataEmbedding n))).matrix =
        (Instr.mapWires (htDataEmbedding n) (⟨⟨2, by decide⟩, t⟩ : Instr gatesG2 n)).matrix := rfl
    rw [hmap]
    ext y x
    rw [hmulL, hmulR, instr_mapWires_apply]
    have hcond : (∀ w : Fin (n + 3), (∀ a : Fin n, htDataEmbedding n a ≠ w) → y w = htBasisZero x w) ↔
        ∀ j : Fin 3, y (Fin.natAdd n j) = false := by
      constructor
      · intro h j
        have := h (Fin.natAdd n j) (fun a ha => by
          have hv := congrArg Fin.val ha; simp [htDataEmbedding] at hv; have := a.isLt; omega)
        simpa [htBasisZero, Fin.append_right] using this
      · intro h w
        refine Fin.addCases (fun k hw => False.elim (hw k rfl)) (fun j _ => ?_) w
        simpa [htBasisZero, Fin.append_right] using h j
    have hx : htBasisZero x ∘ htDataEmbedding n = x := by
      funext k; simp [htBasisZero, htDataEmbedding, Fin.append_left]
    by_cases hc : ∀ j : Fin 3, y (Fin.natAdd n j) = false
    · rw [if_pos (hcond.mpr hc), if_pos hc, hx]; rfl
    · rw [if_neg (mt hcond.mp hc), if_neg hc]
  · change Fin 2 ↪ Fin n at t
    have hcomp : htCompileInstr (⟨⟨3, by decide⟩, t⟩ : Instr gatesG2 n) =
        htHHAt (t.trans (htDataEmbedding n)) := rfl
    change circuitMatrix (htCompileInstr (⟨⟨3, by decide⟩, t⟩ : Instr gatesG2 n)) * htCleanEmb n =
      htCleanEmb n * (⟨⟨3, by decide⟩, t⟩ : Instr gatesG2 n).matrix
    rw [hcomp, htHHAt_matrix_eq_gateHH]
    have hmap : (⟨⟨3, by decide⟩, t.trans (htDataEmbedding n)⟩ : Instr gatesG2 (n + 3)).matrix =
        (Instr.mapWires (htDataEmbedding n) (⟨⟨3, by decide⟩, t⟩ : Instr gatesG2 n)).matrix := rfl
    rw [hmap]
    ext y x
    rw [hmulL, hmulR, instr_mapWires_apply]
    have hcond : (∀ w : Fin (n + 3), (∀ a : Fin n, htDataEmbedding n a ≠ w) → y w = htBasisZero x w) ↔
        ∀ j : Fin 3, y (Fin.natAdd n j) = false := by
      constructor
      · intro h j
        have := h (Fin.natAdd n j) (fun a ha => by
          have hv := congrArg Fin.val ha; simp [htDataEmbedding] at hv; have := a.isLt; omega)
        simpa [htBasisZero, Fin.append_right] using this
      · intro h w
        refine Fin.addCases (fun k hw => False.elim (hw k rfl)) (fun j _ => ?_) w
        simpa [htBasisZero, Fin.append_right] using h j
    have hx : htBasisZero x ∘ htDataEmbedding n = x := by
      funext k; simp [htBasisZero, htDataEmbedding, Fin.append_left]
    by_cases hc : ∀ j : Fin 3, y (Fin.natAdd n j) = false
    · rw [if_pos (hcond.mpr hc), if_pos hc, hx]; rfl
    · rw [if_neg (mt hcond.mp hc), if_neg hc]

lemma htCompileGates_clean {n : ℕ} (gs : List (Instr gatesG2 n)) :
    circuitMatrix (htCompileGates gs) * htCleanEmb n = htCleanEmb n * circuitMatrix gs := by
  induction gs with
  | nil => simp [htCompileGates]
  | cons g gs ih =>
    simp only [htCompileGates, List.flatMap_cons, circuitMatrix_append, circuitMatrix]
    change circuitMatrix (htCompileGates gs) * circuitMatrix (htCompileInstr g) * htCleanEmb n = _
    rw [Matrix.mul_assoc, htCompileInstr_clean g, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- Exact acceptance operator equality for `htCompileVerifier`. -/
theorem htCompileVerifier_acceptanceOperator (V : Verifier gatesG2) :
    (htCompileVerifier V).acceptanceOperator = V.acceptanceOperator := by
  let eW : Fin (V.proofQubits + V.ancillaQubits + 3) ≃ Fin (V.proofQubits + (V.ancillaQubits + 3)) :=
    finCongr (Nat.add_assoc V.proofQubits V.ancillaQubits 3)
  let eB : (htCompileVerifier V).Wire ≃ Basis (V.proofQubits + V.ancillaQubits + 3) :=
    Equiv.arrowCongr eW.symm (Equiv.refl Bool)
  let E : Matrix (htCompileVerifier V).Wire V.Wire ℂ :=
    (htCleanEmb (V.proofQubits + V.ancillaQubits)).submatrix eB id
  have hE_iso : Eᴴ * E = 1 := by
    have h1 : Eᴴ * E = ((htCleanEmb (V.proofQubits + V.ancillaQubits))ᴴ *
        htCleanEmb (V.proofQubits + V.ancillaQubits)).submatrix id id := by
      simp only [E, Matrix.conjTranspose_submatrix]
      exact Matrix.submatrix_mul_equiv _ _ id eB id
    rw [h1, htCleanEmb_isometry]; rfl
  have hAnc : (htCompileVerifier V).ancillaZero = E * V.ancillaZero := by
    ext y p
    simp only [Verifier.ancillaZero, Matrix.of_apply, Matrix.mul_apply, E,
      Matrix.submatrix_apply, htCleanEmb, id_eq]
    rw [Finset.sum_eq_single (V.initialState p)]
    · rw [if_pos rfl, mul_one]
      have hEq : y = (htCompileVerifier V).initialState p ↔
          eB y = htBasisZero (V.initialState p) := by
        have hinit : eB ((htCompileVerifier V).initialState p) = htBasisZero (V.initialState p) := by
          funext u
          refine Fin.addCases (fun w => ?_) (fun j => ?_) u
          · refine Fin.addCases (fun q => ?_) (fun a => ?_) w
            · have hi : eW (Fin.castAdd 3 (Fin.castAdd V.ancillaQubits q)) =
                  Fin.castAdd (V.ancillaQubits + 3) q := by
                apply Fin.ext; dsimp [eW]
              change (htCompileVerifier V).initialState p (eW (Fin.castAdd 3 (Fin.castAdd V.ancillaQubits q))) = _
              rw [hi]
              exact (Fin.append_left p (fun _ => false) q).trans
                (by simp [htBasisZero, Verifier.initialState, Fin.append_left])
            · have hi : eW (Fin.castAdd 3 (Fin.natAdd V.proofQubits a)) =
                  Fin.natAdd V.proofQubits (Fin.castAdd 3 a) := by
                apply Fin.ext; dsimp [eW]
              change (htCompileVerifier V).initialState p (eW (Fin.castAdd 3 (Fin.natAdd V.proofQubits a))) = _
              rw [hi]
              exact (Fin.append_right p (fun _ => false) (Fin.castAdd 3 a)).trans
                (by simp [htBasisZero, Verifier.initialState, Fin.append_left, Fin.append_right])
          · have hi : eW (Fin.natAdd (V.proofQubits + V.ancillaQubits) j) =
                Fin.natAdd V.proofQubits (Fin.natAdd V.ancillaQubits j) := by
              apply Fin.ext; dsimp [eW]; simp [Nat.add_assoc]
            change (htCompileVerifier V).initialState p (eW (Fin.natAdd (V.proofQubits + V.ancillaQubits) j)) = _
            rw [hi]
            exact (Fin.append_right p (fun _ => false) (Fin.natAdd V.ancillaQubits j)).trans
              (by simp [htBasisZero, Fin.append_right])
        rw [← hinit, Equiv.apply_eq_iff_eq]
      by_cases h : y = (htCompileVerifier V).initialState p
      · rw [if_pos h, if_pos (hEq.mp h)]
      · rw [if_neg h, if_neg (mt hEq.mpr h)]
    · intro w _ hw; rw [if_neg hw, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hUnitary : (htCompileVerifier V).unitary * E = E * V.unitary := by
    have hU : (htCompileVerifier V).unitary =
        (circuitMatrix (htCompileGates V.gates)).submatrix eB eB := by
      change circuitMatrix ((htCompileGates V.gates).map (Instr.mapWires eW.toEmbedding)) = _
      rw [circuitMatrix_mapWires_equiv eW]
      rfl
    rw [hU]
    calc (circuitMatrix (htCompileGates V.gates)).submatrix eB eB *
          (htCleanEmb (V.proofQubits + V.ancillaQubits)).submatrix eB id
        = (circuitMatrix (htCompileGates V.gates) *
            htCleanEmb (V.proofQubits + V.ancillaQubits)).submatrix eB id :=
          Matrix.submatrix_mul_equiv _ _ eB eB id
      _ = (htCleanEmb (V.proofQubits + V.ancillaQubits) * V.unitary).submatrix eB id := by
          rw [htCompileGates_clean]; rfl
      _ = E * V.unitary := by
          exact (Matrix.submatrix_mul_equiv _ _ eB (Equiv.refl V.Wire) id).symm
  have hProj : Eᴴ * (htCompileVerifier V).acceptProjector * E = V.acceptProjector := by
    ext y x
    have hPE : ((htCompileVerifier V).acceptProjector * E) = E * V.acceptProjector := by
      ext z w
      simp only [Verifier.acceptProjector, Matrix.diagonal_mul, Matrix.mul_diagonal,
        E, Matrix.submatrix_apply, htCleanEmb, Matrix.of_apply, id_eq]
      by_cases h : eB z = htBasisZero w
      · rw [if_pos h, mul_one, one_mul]
        have hout : z (htCompileVerifier V).output = w V.output := by
          have hi : eW (Fin.castAdd 3 V.output) = (htCompileVerifier V).output := by
            apply Fin.ext; dsimp [eW, htCompileVerifier]
          have := congrFun h (Fin.castAdd 3 V.output)
          rw [show eB z (Fin.castAdd 3 V.output) = z (eW (Fin.castAdd 3 V.output)) from rfl, hi] at this
          simpa [htBasisZero, Fin.append_left] using this
        rw [hout]
      · rw [if_neg h, mul_zero, zero_mul]
    rw [Matrix.mul_assoc, hPE, ← Matrix.mul_assoc, hE_iso, Matrix.one_mul]
  unfold Verifier.acceptanceOperator
  rw [hAnc]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hUE : (htCompileVerifier V).unitary * E = E * V.unitary := hUnitary
  have hUE' : Eᴴ * (htCompileVerifier V).unitaryᴴ = V.unitaryᴴ * Eᴴ := by
    have := congrArg Matrix.conjTranspose hUE
    simpa [Matrix.conjTranspose_mul] using this
  calc V.ancillaZeroᴴ * (Eᴴ * ((htCompileVerifier V).unitaryᴴ *
        ((htCompileVerifier V).acceptProjector * ((htCompileVerifier V).unitary * (E * V.ancillaZero)))))
      = V.ancillaZeroᴴ * ((Eᴴ * (htCompileVerifier V).unitaryᴴ) *
        ((htCompileVerifier V).acceptProjector * (((htCompileVerifier V).unitary * E) * V.ancillaZero))) := by
        simp only [Matrix.mul_assoc]
    _ = V.ancillaZeroᴴ * (V.unitaryᴴ * ((Eᴴ * (htCompileVerifier V).acceptProjector * E) *
        (V.unitary * V.ancillaZero))) := by
        rw [hUE', hUE]; simp only [Matrix.mul_assoc]
    _ = V.ancillaZeroᴴ * (V.unitaryᴴ * (V.acceptProjector * (V.unitary * V.ancillaZero))) := by
        rw [hProj]

theorem htCompileVerifier_acceptsSomeProof (V : Verifier gatesG2) (c : ℝ) :
    (htCompileVerifier V).AcceptsSomeProof c ↔ V.AcceptsSomeProof c := by
  simp only [Verifier.AcceptsSomeProof, Verifier.IsProofState, Verifier.acceptProb,
    htCompileVerifier_acceptanceOperator]
  rfl

theorem htCompileVerifier_acceptsAllAtMost (V : Verifier gatesG2) (s : ℝ) :
    (htCompileVerifier V).AcceptsAllProofsAtMost s ↔ V.AcceptsAllProofsAtMost s := by
  simp only [Verifier.AcceptsAllProofsAtMost, Verifier.IsProofState, Verifier.acceptProb,
    htCompileVerifier_acceptanceOperator]
  rfl

/-- Executable raw-circuit translation for `HTCompiler`. -/
def htQuarterTags : List RawEncoding.Instruction :=
  [⟨0, [0]⟩, ⟨0, [3]⟩, ⟨1, [1, 2, 0]⟩, ⟨0, [0]⟩, ⟨0, [3]⟩, ⟨1, [1, 2, 0]⟩]
def htCzTags : List RawEncoding.Instruction := htQuarterTags ++ htQuarterTags
def htCnotTags : List RawEncoding.Instruction := [⟨0, [2]⟩] ++ htCzTags ++ [⟨0, [2]⟩]
def htXTags : List RawEncoding.Instruction :=
  [⟨0, [1]⟩] ++ htCnotTags ++ htCzTags ++ htCnotTags ++ [⟨0, [1]⟩]

def htCompileRawInstr (n : ℕ) : RawEncoding.Instruction → List RawEncoding.Instruction
  | ⟨0, [w]⟩ => RawEncoding.placeTags
      (fun i => if i = 0 then n + 1 else if i = 1 then w else if i = 2 then n else n + 2) htXTags
  | ⟨1, [c, t]⟩ => RawEncoding.placeTags
      (fun i => if i = 0 then n else if i = 1 then c else if i = 2 then t else n + 1) htCnotTags
  | ⟨2, [a, b, c]⟩ => [⟨1, [a, b, c]⟩]
  | ⟨3, [a, b]⟩ => [⟨0, [a]⟩, ⟨0, [b]⟩]
  | _ => []

def htCompileRaw (V : RawEncoding.Circuit) : RawEncoding.Circuit :=
  ⟨V.proofQubits, V.ancillaQubits + 3, V.output,
    V.gates.flatMap (htCompileRawInstr (V.proofQubits + V.ancillaQubits))⟩

lemma htControlledNot_erase : htControlledNot.map RawEncoding.eraseInstr = htCnotTags := rfl
lemma htBitFlipClean_erase : htBitFlipClean.map RawEncoding.eraseInstr = htXTags := rfl

lemma htCompileInstr_erase {n : ℕ} (i : Instr gatesG2 n) :
    (htCompileInstr i).map RawEncoding.eraseInstr =
      htCompileRawInstr n (RawEncoding.eraseInstr i) := by
  rcases i with ⟨g, t⟩
  fin_cases g
  · change Fin 1 ↪ Fin n at t
    change (htBitFlipClean.map (Instr.mapWires (htXPlacement (t 0)))).map RawEncoding.eraseInstr = _
    rw [RawEncoding.erase_mapGates (htXPlacement (t 0))
      (fun i => if i = 0 then n + 1 else if i = 1 then (t 0).val else if i = 2 then n else n + 2)
      (by intro j; fin_cases j <;> rfl), htBitFlipClean_erase]
    rfl
  · change Fin 2 ↪ Fin n at t
    change (htControlledNot.map (Instr.mapWires (htCnotPlacement t))).map RawEncoding.eraseInstr = _
    rw [RawEncoding.erase_mapGates (htCnotPlacement t)
      (fun i => if i = 0 then n else if i = 1 then (t 0).val else if i = 2 then (t 1).val else n + 1)
      (by intro j; fin_cases j <;> rfl), htControlledNot_erase]
    rfl
  · rfl
  · rfl

lemma htCompileRaw_erase (V : Verifier gatesG2) :
    htCompileRaw (RawEncoding.eraseVerifier V) =
      RawEncoding.eraseVerifier (htCompileVerifier V) := by
  simp only [htCompileRaw, RawEncoding.eraseVerifier, htCompileVerifier, List.flatMap_map]
  congr 1
  have he : ∀ j : Fin (V.proofQubits + V.ancillaQubits + 3),
      ((finCongr (Nat.add_assoc V.proofQubits V.ancillaQubits 3)).toEmbedding j).val = id j.val :=
    fun _ => rfl
  rw [RawEncoding.erase_mapGates _ id he]
  have hid (gs : List RawEncoding.Instruction) : RawEncoding.placeTags id gs = gs := by
    simp [RawEncoding.placeTags, List.map_id]
  rw [hid]
  simp only [htCompileGates, List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  exact (htCompileInstr_erase i).symm

/-- Total executable `Str → Str` compiler for `HTCompiler`. -/
def htCompileCode : Str → Str :=
  RawEncoding.compile RawEncoding.g2Table htCompileRaw ⟨0, 1, 0, []⟩

@[simp] theorem htCompileCode_encode (V : Verifier gatesG2) :
    htCompileCode V.encode = (htCompileVerifier V).encode :=
  RawEncoding.compile_encode RawEncoding.g2Table RawEncoding.g2Table_correct _ _ _
    htCompileRaw_erase V

end HTCompiler

section ReverseCompiler

def hpHAt {n : ℕ} (w : Fin n) : Instr gatesHP n where
  gate := ⟨0, by decide⟩
  targets := show Fin 1 ↪ Fin n from ⟨fun _ => w, by intro i j _; exact Subsingleton.elim i j⟩

def hpCPAt {n : ℕ} (e : Fin 2 ↪ Fin n) : Instr gatesHP n := ⟨⟨1, by decide⟩, e⟩

private lemma hpHAt_matrix_eq_htHAt {n : ℕ} (w : Fin n) :
    (hpHAt w).matrix = (htHAt w).matrix := rfl

private lemma hpCPAt_matrix_eq_diagonal {n : ℕ} (e : Fin 2 ↪ Fin n) :
    (hpCPAt e).matrix =
      Matrix.diagonal (fun x : Basis n => if x (e 0) && x (e 1) then Complex.I else 1) := by
  ext y x
  unfold Instr.matrix; rw [Matrix.of_apply, Matrix.diagonal_apply]
  change (if ∀ w, (∀ a : Fin 2, e a ≠ w) → y w = x w then
      if (y ∘ e) = (x ∘ e) then (if (x ∘ e) 0 && (x ∘ e) 1 then Complex.I else 1) else 0 else 0) = _
  by_cases h : y = x
  · subst h
    rw [if_pos (fun _ _ => rfl), if_pos rfl, if_pos rfl]; rfl
  · rw [if_neg h]
    by_cases h1 : ∀ w, (∀ a : Fin 2, e a ≠ w) → y w = x w
    · rw [if_pos h1]
      have hne : (y ∘ e) ≠ (x ∘ e) := by
        intro heq; apply h; funext w
        by_cases hm : ∃ a : Fin 2, e a = w
        · obtain ⟨a, rfl⟩ := hm; exact congrFun heq a
        · push_neg at hm; exact h1 w hm
      rw [if_neg hne]
    · rw [if_neg h1]

noncomputable def hpCNOT : List (Instr gatesHP 2) :=
  [hpHAt 1, hpCPAt (Function.Embedding.refl _), hpCPAt (Function.Embedding.refl _), hpHAt 1]

def hpPair (a b : Fin 3) (hab : a ≠ b) : Fin 2 ↪ Fin 3 :=
  ⟨![a, b], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [hab, hab.symm]⟩

noncomputable def hpCNOT01 : List (Instr gatesHP 3) :=
  hpCNOT.map (Instr.mapWires (hpPair 0 1 (by decide)))

noncomputable def hpCCZ : List (Instr gatesHP 3) :=
  List.replicate 3 (hpCPAt (hpPair 0 2 (by decide))) ++
    List.replicate 3 (hpCPAt (hpPair 1 2 (by decide))) ++
    hpCNOT01 ++ [hpCPAt (hpPair 1 2 (by decide))] ++ hpCNOT01

/-- Literal 17-gate exact `{H, Λ(P)}` synthesis of `Toffoli`, zero ancillas! -/
noncomputable def hpToffoli : List (Instr gatesHP 3) :=
  [hpHAt 2] ++ hpCCZ ++ [hpHAt 2]

private lemma hpCNOT_matrix : circuitMatrix hpCNOT = gateCNOT.matrix := by
  have hcp2 : (hpCPAt (Function.Embedding.refl (Fin 2))).matrix *
      (hpCPAt (Function.Embedding.refl (Fin 2))).matrix =
      Matrix.diagonal (fun x : Basis 2 => if x 0 && x 1 then (-1 : ℂ) else 1) := by
    rw [hpCPAt_matrix_eq_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext x; cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hx0, hx1]
  have h1 : circuitMatrix hpCNOT =
      (htHAt (1 : Fin 2)).matrix *
        Matrix.diagonal (fun x : Basis 2 => if x 0 && x 1 then (-1 : ℂ) else 1) *
        (htHAt (1 : Fin 2)).matrix := by
    simp only [hpCNOT, circuitMatrix, Matrix.one_mul, hpHAt_matrix_eq_htHAt, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (hpCPAt _).matrix (hpCPAt _).matrix, hcp2, ← Matrix.mul_assoc]
  rw [h1]
  ext y x
  rw [htHAt_conj_diagonal 1]
  simp only [gateCNOT, classicalMatrix, Matrix.of_apply]
  have hcond : (∀ u : Fin 2, (1 : Fin 2) ≠ u → y u = x u) ↔ y 0 = x 0 := by
    constructor
    · intro h; exact h 0 (by decide)
    · intro h u hu; fin_cases u; exact h; exact False.elim (hu rfl)
  by_cases h0 : y 0 = x 0
  · rw [if_pos (hcond.mpr h0)]
    have hyx : y = ![x 0, xor (x 1) (x 0)] ↔ y 1 = xor (x 1) (x 0) := by
      constructor
      · intro heq; rw [heq]; rfl
      · intro h1; funext i; fin_cases i; exact h0; exact h1
    have hf0 : Function.update x (1 : Fin 2) false 0 = x 0 := Function.update_of_ne (by decide) _ _
    have ht0 : Function.update x (1 : Fin 2) true 0 = x 0 := Function.update_of_ne (by decide) _ _
    have hf1 : Function.update x (1 : Fin 2) false 1 = false := Function.update_self _ _ _
    have ht1 : Function.update x (1 : Fin 2) true 1 = true := Function.update_self _ _ _
    rw [hf0, ht0, hf1, ht1]
    by_cases h1 : y 1 = xor (x 1) (x 0)
    · rw [if_pos (hyx.mpr h1), h1]
      cases x 0 <;> cases x 1 <;> simp <;> norm_num
    · rw [if_neg (mt hyx.mp h1)]
      cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
        simp [hy1, hx0, hx1] at h1 ⊢ <;> norm_num
  · rw [if_neg (mt hcond.mp h0)]
    have hne : y ≠ ![x 0, xor (x 1) (x 0)] := fun heq => h0 (by rw [heq]; rfl)
    rw [if_neg hne]

private def hpXor01 (x : Basis 3) : Basis 3 := ![x 0, xor (x 1) (x 0), x 2]

private lemma hpCNOT01_matrix : circuitMatrix hpCNOT01 = classicalMatrix hpXor01 := by
  rw [hpCNOT01, circuitMatrix_mapWires, hpCNOT_matrix]
  ext y x
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, splitTargets_fst,
    Matrix.one_apply, gateCNOT, classicalMatrix, Matrix.of_apply]
  have hcond : (splitTargets (hpPair 0 1 (by decide)) y).2 =
      (splitTargets (hpPair 0 1 (by decide)) x).2 ↔ y 2 = x 2 := by
    rw [← unaffected_iff]
    constructor
    · intro h; exact h 2 (by intro a; fin_cases a <;> decide)
    · intro h w hw; fin_cases w
      · exact False.elim (hw 0 rfl)
      · exact False.elim (hw 1 rfl)
      · exact h
  have hEq : (y ∘ hpPair 0 1 (by decide) = ![x 0, xor (x 1) (x 0)] ∧ y 2 = x 2) ↔ y = hpXor01 x := by
    constructor
    · rintro ⟨h01, h2⟩; funext i; fin_cases i
      · exact congrFun h01 0
      · exact congrFun h01 1
      · exact h2
    · intro heq; subst heq; refine ⟨by funext i; fin_cases i <;> rfl, rfl⟩
  by_cases h : y = hpXor01 x
  · rcases hEq.mpr h with ⟨h01, h2⟩
    rw [if_pos h, if_pos (hcond.mpr h2), mul_one]
    change (if y ∘ hpPair 0 1 (by decide) = ![x 0, xor (x 1) (x 0)] then (1 : ℂ) else 0) = 1
    rw [if_pos h01]
  · rw [if_neg h]
    by_cases h2 : y 2 = x 2
    · rw [if_pos (hcond.mpr h2), mul_one]
      have h01 : y ∘ hpPair 0 1 (by decide) ≠ ![x 0, xor (x 1) (x 0)] :=
        fun h01 => h (hEq.mp ⟨h01, h2⟩)
      change (if y ∘ hpPair 0 1 (by decide) = ![x 0, xor (x 1) (x 0)] then (1 : ℂ) else 0) = 0
      rw [if_neg h01]
    · rw [if_neg (mt hcond.mp h2), mul_zero]

private lemma hpCCZ_matrix :
    circuitMatrix hpCCZ =
      Matrix.diagonal (fun x : Basis 3 => if x 0 && x 1 && x 2 then (-1 : ℂ) else 1) := by
  have hinv : Function.Involutive hpXor01 := by
    intro x; funext i; fin_cases i <;> simp [hpXor01]
  have hconj : circuitMatrix (hpCNOT01 ++ [hpCPAt (hpPair 1 2 (by decide))] ++ hpCNOT01) =
      Matrix.diagonal (fun x : Basis 3 => if xor (x 1) (x 0) && x 2 then Complex.I else 1) := by
    simp only [circuitMatrix_append, circuitMatrix_singleton, hpCNOT01_matrix,
      hpCPAt_matrix_eq_diagonal, ← Matrix.mul_assoc]
    ext y x
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    change ∑ z : Basis 3, (if y = hpXor01 z then (1 : ℂ) else 0) *
        (if z 1 && z 2 then Complex.I else 1) * (if z = hpXor01 x then 1 else 0) = _
    rw [Finset.sum_eq_single (hpXor01 x)]
    · rw [if_pos rfl, mul_one]
      by_cases h : y = x
      · subst h
        have hy : y = hpXor01 (hpXor01 y) := (hinv y).symm
        rw [if_pos hy, one_mul, Matrix.diagonal_apply_eq]; rfl
      · have hne : y ≠ hpXor01 (hpXor01 x) := by rw [hinv x]; exact h
        rw [if_neg hne, zero_mul, Matrix.diagonal_apply_ne _ h]
    · intro z _ hz; rw [if_neg hz, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hcp3 : ∀ (e : Fin 2 ↪ Fin 3),
      circuitMatrix (List.replicate 3 (hpCPAt e)) =
        Matrix.diagonal (fun x : Basis 3 => if x (e 0) && x (e 1) then -Complex.I else 1) := by
    intro e
    simp only [List.replicate_succ, List.replicate_zero, circuitMatrix, Matrix.one_mul,
      hpCPAt_matrix_eq_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext x
    cases (x (e 0) && x (e 1)) <;> simp
  have hsplit : hpCCZ = (List.replicate 3 (hpCPAt (hpPair 0 2 (by decide))) ++
      List.replicate 3 (hpCPAt (hpPair 1 2 (by decide)))) ++
      (hpCNOT01 ++ [hpCPAt (hpPair 1 2 (by decide))] ++ hpCNOT01) := by
    simp [hpCCZ, List.append_assoc]
  rw [hsplit, circuitMatrix_append, hconj, circuitMatrix_append, hcp3, hcp3,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext x
  change (if xor (x 1) (x 0) && x 2 then Complex.I else 1) *
      ((if x 1 && x 2 then -Complex.I else 1) * (if x 0 && x 2 then -Complex.I else 1)) =
    if x 0 && x 1 && x 2 then -1 else 1
  cases x 0 <;> cases x 1 <;> cases x 2 <;> simp [Complex.I_sq]

/-- Exact matrix verification of the 17-gate zero-ancilla `Toffoli` over `{H, Λ(P)}`. -/
theorem hpToffoli_matrix : circuitMatrix hpToffoli = gateToffoli.matrix := by
  have h1 : circuitMatrix hpToffoli =
      (htHAt (2 : Fin 3)).matrix *
        Matrix.diagonal (fun x : Basis 3 => if x 0 && x 1 && x 2 then (-1 : ℂ) else 1) *
        (htHAt (2 : Fin 3)).matrix := by
    simp only [hpToffoli, circuitMatrix_append, circuitMatrix_singleton,
      hpHAt_matrix_eq_htHAt, hpCCZ_matrix, ← Matrix.mul_assoc]
  rw [h1]
  ext y x
  rw [htHAt_conj_diagonal 2]
  simp only [gateToffoli, classicalMatrix, Matrix.of_apply]
  have hcond : (∀ u : Fin 3, (2 : Fin 3) ≠ u → y u = x u) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
    constructor
    · intro h; exact ⟨h 0 (by decide), h 1 (by decide)⟩
    · rintro ⟨h0, h1⟩ u hu; fin_cases u
      · exact h0
      · exact h1
      · exact False.elim (hu rfl)
  by_cases h01 : y 0 = x 0 ∧ y 1 = x 1
  · rcases h01 with ⟨h0, h1⟩
    rw [if_pos (hcond.mpr ⟨h0, h1⟩)]
    have hyx : y = ![x 0, x 1, xor (x 2) (x 0 && x 1)] ↔ y 2 = xor (x 2) (x 0 && x 1) := by
      constructor
      · intro heq; rw [heq]; rfl
      · intro h2; funext i; fin_cases i; exact h0; exact h1; exact h2
    have hf0 : Function.update x (2 : Fin 3) false 0 = x 0 := Function.update_of_ne (by decide) _ _
    have ht0 : Function.update x (2 : Fin 3) true 0 = x 0 := Function.update_of_ne (by decide) _ _
    have hf1 : Function.update x (2 : Fin 3) false 1 = x 1 := Function.update_of_ne (by decide) _ _
    have ht1 : Function.update x (2 : Fin 3) true 1 = x 1 := Function.update_of_ne (by decide) _ _
    have hf2 : Function.update x (2 : Fin 3) false 2 = false := Function.update_self _ _ _
    have ht2 : Function.update x (2 : Fin 3) true 2 = true := Function.update_self _ _ _
    rw [hf0, ht0, hf1, ht1, hf2, ht2]
    by_cases h2 : y 2 = xor (x 2) (x 0 && x 1)
    · rw [if_pos (hyx.mpr h2), h2]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> simp <;> norm_num
    · rw [if_neg (mt hyx.mp h2)]
      cases hy2 : y 2 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
        simp [hy2, hx0, hx1, hx2] at h2 ⊢ <;> norm_num
  · rw [if_neg (mt hcond.mp h01)]
    have hne : y ≠ ![x 0, x 1, xor (x 2) (x 0 && x 1)] := by
      intro heq; apply h01; refine ⟨?_, ?_⟩ <;> rw [heq] <;> rfl
    rw [if_neg hne]

/-- Compile one `{H, Toffoli}` instruction to `{H, Λ(P)}` without adding wires. -/
noncomputable def reverseCompileInstr {n : ℕ} (i : Instr gatesHT n) : List (Instr gatesHP n) := by
  by_cases h0 : i.gate.val = 0
  · have hg : i.gate = (⟨0, by decide⟩ : Fin gatesHT.length) := Fin.ext h0
    let w : Fin (gatesHT.get i.gate).arity := ⟨0, by rw [hg]; decide⟩
    exact [hpHAt (i.targets w)]
  · have hg : i.gate = (⟨1, by decide⟩ : Fin gatesHT.length) := by
      apply Fin.ext; change i.gate.val = 1
      have hi := i.gate.isLt; change i.gate.val < 2 at hi; omega
    let e : Fin 3 ↪ Fin n := (finCongr
      (show 3 = (gatesHT.get i.gate).arity by rw [hg]; rfl)).toEmbedding.trans i.targets
    exact hpToffoli.map (Instr.mapWires e)

noncomputable def reverseCompileGates {n : ℕ} (gs : List (Instr gatesHT n)) :
    List (Instr gatesHP n) :=
  gs.flatMap reverseCompileInstr

/-- Exact zero-ancilla `ReverseCompiler` from `Verifier gatesHT` to `Verifier gatesHP`. -/
noncomputable def reverseCompileVerifier (V : Verifier gatesHT) : Verifier gatesHP where
  proofQubits := V.proofQubits
  ancillaQubits := V.ancillaQubits
  gates := reverseCompileGates V.gates
  output := V.output

lemma reverseCompileInstr_matrix {n : ℕ} (i : Instr gatesHT n) :
    circuitMatrix (reverseCompileInstr i) = i.matrix := by
  rcases i with ⟨g, t⟩
  fin_cases g
  · change Fin 1 ↪ Fin n at t
    have hcomp : reverseCompileInstr (⟨⟨0, by decide⟩, t⟩ : Instr gatesHT n) = [hpHAt (t 0)] := rfl
    change circuitMatrix (reverseCompileInstr (⟨⟨0, by decide⟩, t⟩ : Instr gatesHT n)) =
      (⟨⟨0, by decide⟩, t⟩ : Instr gatesHT n).matrix
    rw [hcomp, circuitMatrix_singleton]
    have ht : (hpHAt (t 0)).targets = t := by ext a; fin_cases a; rfl
    change (⟨⟨0, by decide⟩, (hpHAt (t 0)).targets⟩ : Instr gatesHP n).matrix = _
    rw [ht]
    rfl
  · change Fin 3 ↪ Fin n at t
    have hcomp : reverseCompileInstr (⟨⟨1, by decide⟩, t⟩ : Instr gatesHT n) =
        hpToffoli.map (Instr.mapWires t) := rfl
    change circuitMatrix (reverseCompileInstr (⟨⟨1, by decide⟩, t⟩ : Instr gatesHT n)) =
      (⟨⟨1, by decide⟩, t⟩ : Instr gatesHT n).matrix
    rw [hcomp, circuitMatrix_mapWires, hpToffoli_matrix, instr_eq_submatrix]
    rfl

lemma reverseCompileGates_matrix {n : ℕ} (gs : List (Instr gatesHT n)) :
    circuitMatrix (reverseCompileGates gs) = circuitMatrix gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [reverseCompileGates, List.flatMap_cons, circuitMatrix_append, circuitMatrix]
    change circuitMatrix (reverseCompileGates gs) * circuitMatrix (reverseCompileInstr g) = _
    rw [ih, reverseCompileInstr_matrix]

/-- Exact acceptance operator equality for `reverseCompileVerifier`. -/
theorem reverseCompileVerifier_acceptanceOperator (V : Verifier gatesHT) :
    (reverseCompileVerifier V).acceptanceOperator = V.acceptanceOperator := by
  unfold Verifier.acceptanceOperator Verifier.unitary reverseCompileVerifier
  dsimp only
  rw [reverseCompileGates_matrix]
  rfl

theorem reverseCompileVerifier_acceptsSomeProof (V : Verifier gatesHT) (c : ℝ) :
    (reverseCompileVerifier V).AcceptsSomeProof c ↔ V.AcceptsSomeProof c := by
  simp only [Verifier.AcceptsSomeProof, Verifier.IsProofState, Verifier.acceptProb,
    reverseCompileVerifier_acceptanceOperator]
  rfl

theorem reverseCompileVerifier_acceptsAllAtMost (V : Verifier gatesHT) (s : ℝ) :
    (reverseCompileVerifier V).AcceptsAllProofsAtMost s ↔ V.AcceptsAllProofsAtMost s := by
  simp only [Verifier.AcceptsAllProofsAtMost, Verifier.IsProofState, Verifier.acceptProb,
    reverseCompileVerifier_acceptanceOperator]
  rfl

/-- Executable raw-circuit translation for `ReverseCompiler`. -/
def reverseToffoliTags : List RawEncoding.Instruction :=
  [⟨0, [2]⟩,
   ⟨1, [0, 2]⟩, ⟨1, [0, 2]⟩, ⟨1, [0, 2]⟩,
   ⟨1, [1, 2]⟩, ⟨1, [1, 2]⟩, ⟨1, [1, 2]⟩,
   ⟨0, [1]⟩, ⟨1, [0, 1]⟩, ⟨1, [0, 1]⟩, ⟨0, [1]⟩,
   ⟨1, [1, 2]⟩,
   ⟨0, [1]⟩, ⟨1, [0, 1]⟩, ⟨1, [0, 1]⟩, ⟨0, [1]⟩,
   ⟨0, [2]⟩]

def reverseCompileRawInstr : RawEncoding.Instruction → List RawEncoding.Instruction
  | ⟨0, [w]⟩ => [⟨0, [w]⟩]
  | ⟨1, [a, b, c]⟩ => RawEncoding.placeTags
      (fun j => if j = 0 then a else if j = 1 then b else c) reverseToffoliTags
  | _ => []

def reverseCompileRaw (V : RawEncoding.Circuit) : RawEncoding.Circuit :=
  ⟨V.proofQubits, V.ancillaQubits, V.output, V.gates.flatMap reverseCompileRawInstr⟩

lemma hpToffoli_erase : hpToffoli.map RawEncoding.eraseInstr = reverseToffoliTags := rfl

lemma reverseCompileInstr_erase {n : ℕ} (i : Instr gatesHT n) :
    (reverseCompileInstr i).map RawEncoding.eraseInstr =
      reverseCompileRawInstr (RawEncoding.eraseInstr i) := by
  rcases i with ⟨g, t⟩
  fin_cases g
  · rfl
  · change Fin 3 ↪ Fin n at t
    change (hpToffoli.map (Instr.mapWires t)).map RawEncoding.eraseInstr = _
    rw [RawEncoding.erase_mapGates t
      (fun j => if j = 0 then (t 0).val else if j = 1 then (t 1).val else (t 2).val)
      (by intro j; fin_cases j <;> rfl), hpToffoli_erase]
    rfl

lemma reverseCompileRaw_erase (V : Verifier gatesHT) :
    reverseCompileRaw (RawEncoding.eraseVerifier V) =
      RawEncoding.eraseVerifier (reverseCompileVerifier V) := by
  simp only [reverseCompileRaw, RawEncoding.eraseVerifier, reverseCompileVerifier,
    reverseCompileGates, List.flatMap_map, List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro i _
  exact (reverseCompileInstr_erase i).symm

/-- Total executable `Str → Str` compiler for `ReverseCompiler`. -/
def reverseCompileCode : Str → Str :=
  RawEncoding.compile RawEncoding.htTable reverseCompileRaw ⟨0, 1, 0, []⟩

@[simp] theorem reverseCompileCode_encode (V : Verifier gatesHT) :
    reverseCompileCode V.encode = (reverseCompileVerifier V).encode :=
  RawEncoding.compile_encode RawEncoding.htTable RawEncoding.htTable_correct _ _ _
    reverseCompileRaw_erase V

end ReverseCompiler

/-! ## Section 5: General Parallel Threshold & Majority QMA Amplification -/

section MajorityAmplification

open QMC.Preconditions.KSV QMC.Reduction

/-! ### 5.1: Classical Reversible Gate Primitives in `gatesG2` -/

lemma classicalMatrix_mul {n : ℕ} (σ₂ σ₁ : Basis n → Basis n) :
    classicalMatrix σ₂ * classicalMatrix σ₁ = classicalMatrix (σ₂ ∘ σ₁) := by
  ext y x
  simp only [Matrix.mul_apply, classicalMatrix, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (σ₁ x)]
  · simp
  · intro z _ hz; simp [hz]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma classicalMatrix_id {n : ℕ} :
    classicalMatrix (id : Basis n → Basis n) = 1 := by
  ext y x; simp [classicalMatrix, Matrix.one_apply]

def g2X {n : ℕ} (w : Fin n) : Instr gatesG2 n where
  gate := ⟨0, by decide⟩
  targets := show Fin 1 ↪ Fin n from ⟨fun _ => w, by intro i j _; exact Subsingleton.elim i j⟩

def g2CNOT {n : ℕ} (c t : Fin n) (hct : c ≠ t) : Instr gatesG2 n where
  gate := ⟨1, by decide⟩
  targets := show Fin 2 ↪ Fin n from
    ⟨![c, t], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [hct, hct.symm]⟩

def g2Toffoli {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) : Instr gatesG2 n where
  gate := ⟨2, by decide⟩
  targets := show Fin 3 ↪ Fin n from
    ⟨![a, b, t], by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [hab, hab.symm, hat, hat.symm, hbt, hbt.symm]⟩

lemma g2X_matrix {n : ℕ} (w : Fin n) :
    (g2X w).matrix = classicalMatrix (fun x : Basis n => Function.update x w (!x w)) := by
  ext y x
  unfold Instr.matrix; rw [Matrix.of_apply]
  change (if ∀ u : Fin n, (∀ a : Fin 1, w ≠ u) → y u = x u then
      if (fun _ : Fin 1 => y w) = ![!x w] then (1 : ℂ) else 0 else 0) =
    if y = Function.update x w (!x w) then 1 else 0
  have hEq : ((∀ u : Fin n, (∀ a : Fin 1, w ≠ u) → y u = x u) ∧
      (fun _ : Fin 1 => y w) = ![!x w]) ↔ y = Function.update x w (!x w) := by
    constructor
    · rintro ⟨hrest, hact⟩; funext u
      by_cases hu : u = w
      · subst hu; rw [Function.update_self]; exact congrFun hact 0
      · rw [Function.update_of_ne hu]; exact hrest u (fun _ => Ne.symm hu)
    · intro hy; subst hy
      refine ⟨fun u hu => Function.update_of_ne (Ne.symm (hu 0)) _ _, ?_⟩
      funext a; fin_cases a; simp
  by_cases h : y = Function.update x w (!x w)
  · rcases hEq.mpr h with ⟨h1, h2⟩
    rw [if_pos h, if_pos h1, if_pos h2]
  · rw [if_neg h]
    by_cases h1 : ∀ u : Fin n, (∀ a : Fin 1, w ≠ u) → y u = x u
    · rw [if_pos h1, if_neg (fun h2 => h (hEq.mp ⟨h1, h2⟩))]
    · rw [if_neg h1]

lemma g2CNOT_matrix {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    (g2CNOT c t hct).matrix =
      classicalMatrix (fun x : Basis n => Function.update x t (xor (x t) (x c))) := by
  ext y x
  unfold Instr.matrix; rw [Matrix.of_apply]
  change (if ∀ u : Fin n, (∀ a : Fin 2, (![c, t] : Fin 2 → Fin n) a ≠ u) → y u = x u then
      if y ∘ ![c, t] = ![x c, xor (x t) (x c)] then (1 : ℂ) else 0 else 0) =
    if y = Function.update x t (xor (x t) (x c)) then 1 else 0
  have hEq : ((∀ u : Fin n, (∀ a : Fin 2, (![c, t] : Fin 2 → Fin n) a ≠ u) → y u = x u) ∧
      y ∘ ![c, t] = ![x c, xor (x t) (x c)]) ↔
      y = Function.update x t (xor (x t) (x c)) := by
    constructor
    · rintro ⟨hrest, hact⟩; funext u
      by_cases ht : u = t
      · subst ht; rw [Function.update_self]; exact congrFun hact 1
      · rw [Function.update_of_ne ht]
        by_cases hc : u = c
        · subst hc; exact congrFun hact 0
        · exact hrest u (fun a => by fin_cases a; exact Ne.symm hc; exact Ne.symm ht)
    · intro hy; subst hy
      refine ⟨fun u hu => Function.update_of_ne (Ne.symm (hu 1)) _ _, ?_⟩
      funext a; fin_cases a
      · simp [Function.update_of_ne hct]
      · simp
  by_cases h : y = Function.update x t (xor (x t) (x c))
  · rcases hEq.mpr h with ⟨h1, h2⟩
    rw [if_pos h, if_pos h1, if_pos h2]
  · rw [if_neg h]
    by_cases h1 : ∀ u : Fin n, (∀ a : Fin 2, (![c, t] : Fin 2 → Fin n) a ≠ u) → y u = x u
    · rw [if_pos h1, if_neg (fun h2 => h (hEq.mp ⟨h1, h2⟩))]
    · rw [if_neg h1]

lemma g2Toffoli_matrix {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (g2Toffoli a b t hab hat hbt).matrix =
      classicalMatrix (fun x : Basis n => Function.update x t (xor (x t) (x a && x b))) := by
  ext y x
  unfold Instr.matrix; rw [Matrix.of_apply]
  change (if ∀ u : Fin n, (∀ k : Fin 3, (![a, b, t] : Fin 3 → Fin n) k ≠ u) → y u = x u then
      if y ∘ ![a, b, t] = ![x a, x b, xor (x t) (x a && x b)] then (1 : ℂ) else 0 else 0) =
    if y = Function.update x t (xor (x t) (x a && x b)) then 1 else 0
  have hEq : ((∀ u : Fin n, (∀ k : Fin 3, (![a, b, t] : Fin 3 → Fin n) k ≠ u) → y u = x u) ∧
      y ∘ ![a, b, t] = ![x a, x b, xor (x t) (x a && x b)]) ↔
      y = Function.update x t (xor (x t) (x a && x b)) := by
    constructor
    · rintro ⟨hrest, hact⟩; funext u
      by_cases ht : u = t
      · subst ht; rw [Function.update_self]; exact congrFun hact 2
      · rw [Function.update_of_ne ht]
        by_cases ha : u = a
        · subst ha; exact congrFun hact 0
        · by_cases hb : u = b
          · subst hb; exact congrFun hact 1
          · exact hrest u (fun k => by fin_cases k; exact Ne.symm ha; exact Ne.symm hb; exact Ne.symm ht)
    · intro hy; subst hy
      refine ⟨fun u hu => Function.update_of_ne (Ne.symm (hu 2)) _ _, ?_⟩
      funext k; fin_cases k
      · simp [Function.update_of_ne hat]
      · simp [Function.update_of_ne hbt]
      · simp
  by_cases h : y = Function.update x t (xor (x t) (x a && x b))
  · rcases hEq.mpr h with ⟨h1, h2⟩
    rw [if_pos h, if_pos h1, if_pos h2]
  · rw [if_neg h]
    by_cases h1 : ∀ u : Fin n, (∀ k : Fin 3, (![a, b, t] : Fin 3 → Fin n) k ≠ u) → y u = x u
    · rw [if_pos h1, if_neg (fun h2 => h (hEq.mp ⟨h1, h2⟩))]
    · rw [if_neg h1]

/-! ### 5.2: Tensor Product Matrix (`piMatrix`) -/

/-- Function-indexed finite tensor product of matrices. -/
noncomputable def piMatrix {J α : Type*} [Fintype J] (M : J → Matrix α α ℂ) :
    Matrix (J → α) (J → α) ℂ :=
  fun y x => ∏ j : J, M j (y j) (x j)

lemma piMatrix_one {J α : Type*} [Fintype J] [DecidableEq J] [DecidableEq α] :
    piMatrix (fun _ : J => (1 : Matrix α α ℂ)) = 1 := by
  ext y x
  simp only [piMatrix, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h]
    have hex : ∃ j : J, y j ≠ x j := by
      by_contra hall; push_neg at hall; exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma piMatrix_mul {J α : Type*} [Fintype J] [Fintype α] [DecidableEq J]
    (A B : J → Matrix α α ℂ) :
    piMatrix A * piMatrix B = piMatrix (fun j => A j * B j) := by
  ext y x
  simp only [Matrix.mul_apply, piMatrix]
  calc ∑ f : J → α, (∏ j : J, A j (y j) (f j)) * (∏ j : J, B j (f j) (x j))
      = ∑ f : J → α, ∏ j : J, (A j (y j) (f j) * B j (f j) (x j)) :=
        Finset.sum_congr rfl fun f _ => (Finset.prod_mul_distrib).symm
    _ = ∏ j : J, ∑ z : α, A j (y j) z * B j z (x j) :=
        (Fintype.prod_sum (fun j z => A j (y j) z * B j z (x j))).symm

lemma piMatrix_conjTranspose {J α : Type*} [Fintype J] (A : J → Matrix α α ℂ) :
    (piMatrix A)ᴴ = piMatrix (fun j => (A j)ᴴ) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, piMatrix, Complex.star_def, map_prod]

lemma piMatrix_unitary {J α : Type*} [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α]
    (U : J → Matrix α α ℂ) (hU : ∀ j, U j ∈ Matrix.unitaryGroup α ℂ) :
    piMatrix U ∈ Matrix.unitaryGroup (J → α) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  simp only [Matrix.star_eq_conjTranspose, piMatrix_conjTranspose, piMatrix_mul]
  have h1 : (fun j => U j * (U j)ᴴ) = fun _ => (1 : Matrix α α ℂ) := by
    funext j
    have hj := Matrix.mem_unitaryGroup_iff.mp (hU j)
    simpa [Matrix.star_eq_conjTranspose] using hj
  rw [h1, piMatrix_one]

lemma piMatrix_diagonal {J α : Type*} [Fintype J] [DecidableEq J] [DecidableEq α]
    (d : J → α → ℂ) :
    piMatrix (fun j => Matrix.diagonal (d j)) = Matrix.diagonal (fun f : J → α => ∏ j, d j (f j)) := by
  ext y x
  simp only [piMatrix, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h]
    have hex : ∃ j : J, y j ≠ x j := by
      by_contra hall; push_neg at hall; exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

/-! ### 5.3: Concrete Parallel Threshold Verifier over `gatesG2` -/

def majCopyIndex (R d : ℕ) (j : Fin R) : Fin d ↪ Fin (R * d) :=
  ⟨fun k => finProdFinEquiv (j, k), fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩

abbrev majProofCount (V : Verifier gatesG2) (R : ℕ) := R * V.proofQubits
abbrev majDpSize (R : ℕ) := (R + 1) * (R + 1)
abbrev majAncillaCount (V : Verifier gatesG2) (R : ℕ) :=
  R * V.ancillaQubits + (majDpSize R + 1)
abbrev majWireCount (V : Verifier gatesG2) (R : ℕ) :=
  majProofCount V R + majAncillaCount V R

/-- Relocate copy `j`'s proof and ancilla wires into the parallel register. -/
def majCopyEmb (V : Verifier gatesG2) (R : ℕ) (j : Fin R) :
    Fin (V.proofQubits + V.ancillaQubits) ↪ Fin (majWireCount V R) :=
  finSumFinEquiv.symm.toEmbedding.trans
    ((Function.Embedding.sumMap (majCopyIndex R V.proofQubits j)
      ((majCopyIndex R V.ancillaQubits j).trans (Fin.castAddEmb (majDpSize R + 1)))).trans
      finSumFinEquiv.toEmbedding)

/-- DP counter wire `(i, k)` storing `[count(out_0, ..., out_{i-1}) = k]`. -/
def majDpWire (V : Verifier gatesG2) (R : ℕ) (ik : Fin (R + 1) × Fin (R + 1)) :
    Fin (majWireCount V R) :=
  Fin.natAdd (majProofCount V R)
    (Fin.natAdd (R * V.ancillaQubits) (Fin.castAdd 1 (finProdFinEquiv ik)))

/-- Final output wire of `thresholdVerifierG2`. -/
def majOutWire (V : Verifier gatesG2) (R : ℕ) : Fin (majWireCount V R) :=
  Fin.natAdd (majProofCount V R)
    (Fin.natAdd (R * V.ancillaQubits) (Fin.last (majDpSize R)))

lemma majCopyEmb_proof (V : Verifier gatesG2) (R : ℕ) (j : Fin R) (p : Fin V.proofQubits) :
    majCopyEmb V R j (Fin.castAdd V.ancillaQubits p) =
      Fin.castAdd (majAncillaCount V R) (majCopyIndex R V.proofQubits j p) := by
  simp [majCopyEmb, Function.Embedding.trans_apply, Function.Embedding.coe_sumMap]

lemma majCopyEmb_ancilla (V : Verifier gatesG2) (R : ℕ) (j : Fin R) (a : Fin V.ancillaQubits) :
    majCopyEmb V R j (Fin.natAdd V.proofQubits a) =
      Fin.natAdd (majProofCount V R)
        (Fin.castAdd (majDpSize R + 1) (majCopyIndex R V.ancillaQubits j a)) := by
  simp [majCopyEmb, Function.Embedding.trans_apply, Function.Embedding.coe_sumMap]

lemma majCopyEmb_lt (V : Verifier gatesG2) (R : ℕ) (j : Fin R)
    (w : Fin (V.proofQubits + V.ancillaQubits)) :
    (majCopyEmb V R j w).val < R * V.proofQubits + R * V.ancillaQubits := by
  refine Fin.addCases (fun p => ?_) (fun a => ?_) w
  · rw [majCopyEmb_proof]; simp only [Fin.val_castAdd]
    exact lt_of_lt_of_le (majCopyIndex R V.proofQubits j p).isLt (Nat.le_add_right _ _)
  · rw [majCopyEmb_ancilla]; simp only [Fin.val_natAdd, Fin.val_castAdd, majProofCount]
    exact Nat.add_lt_add_left (majCopyIndex R V.ancillaQubits j a).isLt _

lemma majCopyEmb_ne_dp (V : Verifier gatesG2) (R : ℕ) (j : Fin R)
    (w : Fin (V.proofQubits + V.ancillaQubits)) (ik : Fin (R + 1) × Fin (R + 1)) :
    majCopyEmb V R j w ≠ majDpWire V R ik := by
  intro h
  have hv := congrArg Fin.val h
  have hlt := majCopyEmb_lt V R j w
  simp only [majDpWire, Fin.val_natAdd, Fin.val_castAdd, majProofCount] at hv
  omega

lemma majDpWire_injective (V : Verifier gatesG2) (R : ℕ) :
    Function.Injective (majDpWire V R) := by
  intro a b h
  have hv := congrArg Fin.val h
  simp only [majDpWire, Fin.val_natAdd, Fin.val_castAdd] at hv
  exact finProdFinEquiv.injective (Fin.ext (by omega))

lemma majDpWire_ne_out (V : Verifier gatesG2) (R : ℕ) (ik : Fin (R + 1) × Fin (R + 1)) :
    majDpWire V R ik ≠ majOutWire V R := by
  intro h
  have hv := congrArg Fin.val h
  have hlt := (finProdFinEquiv ik).isLt
  simp only [majDpWire, majOutWire, Fin.val_natAdd, Fin.val_castAdd, Fin.val_last] at hv
  omega

lemma majCopyEmb_ne_out (V : Verifier gatesG2) (R : ℕ) (j : Fin R)
    (w : Fin (V.proofQubits + V.ancillaQubits)) :
    majCopyEmb V R j w ≠ majOutWire V R := by
  intro h
  have hv := congrArg Fin.val h
  have hlt := majCopyEmb_lt V R j w
  simp only [majOutWire, Fin.val_natAdd, Fin.val_last, majProofCount] at hv
  omega

/-- Decode a physical wire into copy register, DP counter grid, or final output wire. -/
def majDecodeWire (V : Verifier gatesG2) (R : ℕ) :
    Fin (majWireCount V R) →
      (Fin R × Fin (V.proofQubits + V.ancillaQubits)) ⊕ ((Fin (R + 1) × Fin (R + 1)) ⊕ Unit) :=
  Fin.addCases
    (fun p => Sum.inl ((finProdFinEquiv.symm p).1,
      Fin.castAdd V.ancillaQubits (finProdFinEquiv.symm p).2))
    (Fin.addCases
      (fun a => Sum.inl ((finProdFinEquiv.symm a).1,
        Fin.natAdd V.proofQubits (finProdFinEquiv.symm a).2))
      (Fin.addCases
        (fun d => Sum.inr (Sum.inl (finProdFinEquiv.symm d)))
        (fun _ => Sum.inr (Sum.inr ()))))

def majEncodeWire (V : Verifier gatesG2) (R : ℕ) :
    (Fin R × Fin (V.proofQubits + V.ancillaQubits)) ⊕ ((Fin (R + 1) × Fin (R + 1)) ⊕ Unit) →
      Fin (majWireCount V R)
  | Sum.inl (j, w) => majCopyEmb V R j w
  | Sum.inr (Sum.inl ik) => majDpWire V R ik
  | Sum.inr (Sum.inr ()) => majOutWire V R

private lemma finProdFin_divNat {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b)).divNat = a :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))

private lemma finProdFin_modNat {m n : ℕ} (a : Fin m) (b : Fin n) :
    (finProdFinEquiv (a, b)).modNat = b :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, b))

private lemma finProdFin_divMod {m n : ℕ} (x : Fin (m * n)) :
    finProdFinEquiv (x.divNat, x.modNat) = x :=
  finProdFinEquiv.apply_symm_apply x

lemma majDecode_encode_wire (V : Verifier gatesG2) (R : ℕ) :
    Function.LeftInverse (majDecodeWire V R) (majEncodeWire V R) := by
  rintro (⟨j, w⟩ | ⟨i, k⟩ | ⟨⟩)
  · refine Fin.addCases (fun p => ?_) (fun a => ?_) w
    · simp [majEncodeWire, majCopyEmb_proof, majDecodeWire, majCopyIndex,
        finProdFin_divNat, finProdFin_modNat]
    · simp [majEncodeWire, majCopyEmb_ancilla, majDecodeWire, majCopyIndex,
        finProdFin_divNat, finProdFin_modNat]
  · simp [majEncodeWire, majDpWire, majDecodeWire, finProdFin_divNat, finProdFin_modNat]
  · change majDecodeWire V R (Fin.natAdd (majProofCount V R)
        (Fin.natAdd (R * V.ancillaQubits) (Fin.natAdd (majDpSize R) (0 : Fin 1)))) = _
    simp [majDecodeWire]

lemma majEncode_decode_wire (V : Verifier gatesG2) (R : ℕ) :
    Function.RightInverse (majDecodeWire V R) (majEncodeWire V R) := by
  intro w
  refine Fin.addCases (fun p => ?_) (fun a => ?_) w
  · simp [majDecodeWire, majEncodeWire, majCopyEmb_proof, majCopyIndex, finProdFin_divMod]
  · refine Fin.addCases (fun a => ?_) (fun r => ?_) a
    · simp [majDecodeWire, majEncodeWire, majCopyEmb_ancilla, majCopyIndex, finProdFin_divMod]
    · refine Fin.addCases (fun d => ?_) (fun u => ?_) r
      · simp [majDecodeWire, majEncodeWire, majDpWire, finProdFin_divMod]
      · fin_cases u
        simp only [majDecodeWire, Fin.addCases_right, majEncodeWire, majOutWire]
        congr 1

/-- Full wire basis equivalence `(Fin R → V.Wire) × ((Fin (R+1) × Fin (R+1) → Bool) × Bool)`. -/
def majBasisEquiv (V : Verifier gatesG2) (R : ℕ) :
    Basis (majWireCount V R) ≃
      (Fin R → V.Wire) × ((Fin (R + 1) × Fin (R + 1) → Bool) × Bool) where
  toFun x := (fun j => x ∘ majCopyEmb V R j, (x ∘ majDpWire V R, x (majOutWire V R)))
  invFun p w := match majDecodeWire V R w with
    | Sum.inl (j, v) => p.1 j v
    | Sum.inr (Sum.inl ik) => p.2.1 ik
    | Sum.inr (Sum.inr ()) => p.2.2
  left_inv x := by
    funext w
    have he := majEncode_decode_wire V R w
    dsimp only [majEncodeWire] at he
    cases hd : majDecodeWire V R w with
    | inl jv =>
      obtain ⟨j, v⟩ := jv
      rw [hd] at he
      simpa only [hd, Function.comp_apply] using congrArg x he
    | inr r =>
      cases r with
      | inl ik => rw [hd] at he; simpa only [hd, Function.comp_apply] using congrArg x he
      | inr u => cases u; rw [hd] at he; simpa only [hd] using congrArg x he
  right_inv p := by
    rcases p with ⟨c, d, o⟩
    apply Prod.ext
    · funext j w
      have h : majDecodeWire V R (majCopyEmb V R j w) = Sum.inl (j, w) :=
        majDecode_encode_wire V R (Sum.inl (j, w))
      simp [h]
    · apply Prod.ext
      · funext ik
        have h : majDecodeWire V R (majDpWire V R ik) = Sum.inr (Sum.inl ik) :=
          majDecode_encode_wire V R (Sum.inr (Sum.inl ik))
        simp [h]
      · have h : majDecodeWire V R (majOutWire V R) = Sum.inr (Sum.inr ()) :=
          majDecode_encode_wire V R (Sum.inr (Sum.inr ()))
        simp [h]

def majProofEquiv (V : Verifier gatesG2) (R : ℕ) :
    Basis (majProofCount V R) ≃ (Fin R → V.Proof) where
  toFun p j k := p (majCopyIndex R V.proofQubits j k)
  invFun p r := p (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
  left_inv p := by funext r; simp [majCopyIndex, finProdFin_divMod]
  right_inv p := by funext j k; simp [majCopyIndex, finProdFin_divNat, finProdFin_modNat]

/-- Phase 1: run `R` independent copies of `V` on disjoint wire blocks. -/
noncomputable def majParallelGates (V : Verifier gatesG2) (R : ℕ) :
    List (Instr gatesG2 (majWireCount V R)) :=
  (List.finRange R).flatMap fun j => V.gates.map (Instr.mapWires (majCopyEmb V R j))

/-- Phase 2: one DP transition step for copy `i : Fin R`, computing row `i + 1` from row `i`
    and copy output `b = majCopyEmb V R i V.output`. -/
def majLayerGates (V : Verifier gatesG2) (R : ℕ) (i : Fin R) :
    List (Instr gatesG2 (majWireCount V R)) :=
  let b := majCopyEmb V R i V.output
  let step0 : List (Instr gatesG2 (majWireCount V R)) :=
    [g2CNOT (majDpWire V R (i.castSucc, 0)) (majDpWire V R (i.succ, 0))
       (fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this),
     g2Toffoli b (majDpWire V R (i.castSucc, 0)) (majDpWire V R (i.succ, 0))
       (majCopyEmb_ne_dp V R i V.output _) (majCopyEmb_ne_dp V R i V.output _)
       (fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this)]
  let stepPos : List (Instr gatesG2 (majWireCount V R)) :=
    (List.finRange R).flatMap fun k =>
      [g2CNOT (majDpWire V R (i.castSucc, k.succ)) (majDpWire V R (i.succ, k.succ))
         (fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this),
       g2Toffoli b (majDpWire V R (i.castSucc, k.succ)) (majDpWire V R (i.succ, k.succ))
         (majCopyEmb_ne_dp V R i V.output _) (majCopyEmb_ne_dp V R i V.output _)
         (fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this),
       g2Toffoli b (majDpWire V R (i.castSucc, k.castSucc)) (majDpWire V R (i.succ, k.succ))
         (majCopyEmb_ne_dp V R i V.output _) (majCopyEmb_ne_dp V R i V.output _)
         (fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this)]
  step0 ++ stepPos

/-- Readout gates: XOR `dp (R, k)` into `outWire` for all `k ≥ thresh`. -/
def majReadoutGates (V : Verifier gatesG2) (R thresh : ℕ) :
    List (Instr gatesG2 (majWireCount V R)) :=
  ((List.finRange (R + 1)).filter fun k => decide (thresh ≤ k.val)).map fun k =>
    g2CNOT (majDpWire V R (Fin.last R, k)) (majOutWire V R) (majDpWire_ne_out V R _)

/-- Complete post-processing reversible threshold circuit over `gatesG2`. -/
def majPostGates (V : Verifier gatesG2) (R thresh : ℕ) :
    List (Instr gatesG2 (majWireCount V R)) :=
  [g2X (majDpWire V R (0, 0))] ++
    (List.finRange R).flatMap (majLayerGates V R) ++
    majReadoutGates V R thresh

/-- Concrete parallel threshold verifier over `gatesG2` on `R * V.proofQubits` proof qubits:
    runs `R` independent copies of `V` and accepts iff at least `thresh` copies accept. -/
noncomputable def thresholdVerifierG2 (V : Verifier gatesG2) (R thresh : ℕ) : Verifier gatesG2 where
  proofQubits := majProofCount V R
  ancillaQubits := majAncillaCount V R
  gates := majParallelGates V R ++ majPostGates V R thresh
  output := majOutWire V R

/-- Concrete parallel majority verifier over `gatesG2` (`thresh = R / 2 + 1`, i.e. `count > R / 2`). -/
noncomputable def majorityVerifierG2 (V : Verifier gatesG2) (R : ℕ) : Verifier gatesG2 :=
  thresholdVerifierG2 V R (R / 2 + 1)

/-- Compiled parallel majority verifiers over `gatesHT` and `gatesHP`. -/
noncomputable def majorityVerifierHT (V : Verifier gatesG2) (R : ℕ) : Verifier gatesHT :=
  htCompileVerifier (majorityVerifierG2 V R)

noncomputable def majorityVerifierHP (V : Verifier gatesG2) (R : ℕ) : Verifier gatesHP :=
  reverseCompileVerifier (majorityVerifierHT V R)

/-! ### 5.4: Exact Matrix Analysis of `majParallelGates` and `majPostGates` -/

/-- Matrix of a single copy `j` lifted to the parallel register. -/
private lemma majCopy_circuitMatrix (V : Verifier gatesG2) (R : ℕ) (j : Fin R) :
    circuitMatrix (V.gates.map (Instr.mapWires (majCopyEmb V R j))) =
      ((piMatrix (fun k : Fin R => if k = j then V.unitary else 1)) ⊗ₖ
        (1 : Matrix ((Fin (R + 1) × Fin (R + 1) → Bool) × Bool)
          ((Fin (R + 1) × Fin (R + 1) → Bool) × Bool) ℂ)).submatrix
        (majBasisEquiv V R) (majBasisEquiv V R) := by
  rw [circuitMatrix_mapWires]
  ext y x
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, splitTargets_fst,
    Matrix.one_apply, piMatrix]
  have hcond : (splitTargets (majCopyEmb V R j) y).2 =
      (splitTargets (majCopyEmb V R j) x).2 ↔
      ((∀ k : Fin R, k ≠ j → (majBasisEquiv V R y).1 k = (majBasisEquiv V R x).1 k) ∧
        (majBasisEquiv V R y).2 = (majBasisEquiv V R x).2) := by
    rw [← unaffected_iff]
    constructor
    · intro h
      refine ⟨fun k hk => ?_, ?_⟩
      · funext w
        apply h (majCopyEmb V R k w)
        intro a ha
        have hd := congrArg (majDecodeWire V R) ha
        have h1 : majDecodeWire V R (majCopyEmb V R j a) = Sum.inl (j, a) :=
          majDecode_encode_wire V R (Sum.inl (j, a))
        have h2 : majDecodeWire V R (majCopyEmb V R k w) = Sum.inl (k, w) :=
          majDecode_encode_wire V R (Sum.inl (k, w))
        rw [h1, h2] at hd
        exact hk (Prod.mk.inj (Sum.inl.inj hd)).1.symm
      · apply Prod.ext
        · funext ik
          exact h (majDpWire V R ik) (fun a => majCopyEmb_ne_dp V R j a ik)
        · exact h (majOutWire V R) (fun a => majCopyEmb_ne_out V R j a)
    · rintro ⟨hcopies, hrest⟩ w hw
      have he := majEncode_decode_wire V R w
      cases hd : majDecodeWire V R w with
      | inl kv =>
        obtain ⟨k, v⟩ := kv
        have hwk : w = majCopyEmb V R k v := by rw [← he, hd]; rfl
        have hk : k ≠ j := fun hkj => by subst hkj; exact hw v hwk.symm
        rw [hwk]
        exact congrFun (hcopies k hk) v
      | inr r =>
        cases r with
        | inl ik =>
          have hwd : w = majDpWire V R ik := by rw [← he, hd]; rfl
          rw [hwd]
          exact congrFun (congrArg Prod.fst hrest) ik
        | inr u =>
          cases u
          have hwo : w = majOutWire V R := by rw [← he, hd]; rfl
          rw [hwo]
          exact congrArg Prod.snd hrest
  by_cases h2 : (majBasisEquiv V R y).2 = (majBasisEquiv V R x).2
  · by_cases hc : ∀ k : Fin R, k ≠ j → (majBasisEquiv V R y).1 k = (majBasisEquiv V R x).1 k
    · rw [if_pos (hcond.mpr ⟨hc, h2⟩), if_pos h2, mul_one, mul_one]
      rw [Finset.prod_eq_single j]
      · simp [majBasisEquiv, Verifier.unitary]
      · intro k _ hk; simp [hk, Matrix.one_apply, hc k hk]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [if_neg (fun h => hc (hcond.mp h).1), if_pos h2, mul_zero, mul_one]
      push_neg at hc
      obtain ⟨k, hk, hne⟩ := hc
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk, Matrix.one_apply, hne])
  · rw [if_neg (fun h => h2 (hcond.mp h).2), if_neg h2, mul_zero, mul_zero]

private lemma majParallelGates_matrix (V : Verifier gatesG2) (R : ℕ) :
    circuitMatrix (majParallelGates V R) =
      ((piMatrix (fun _ : Fin R => V.unitary)) ⊗ₖ
        (1 : Matrix ((Fin (R + 1) × Fin (R + 1) → Bool) × Bool)
          ((Fin (R + 1) × Fin (R + 1) → Bool) × Bool) ℂ)).submatrix
        (majBasisEquiv V R) (majBasisEquiv V R) := by
  have hgen : ∀ (js : List (Fin R)), js.Nodup →
      circuitMatrix (js.flatMap fun j => V.gates.map (Instr.mapWires (majCopyEmb V R j))) =
        ((piMatrix (fun k : Fin R => if k ∈ js then V.unitary else 1)) ⊗ₖ
          (1 : Matrix ((Fin (R + 1) × Fin (R + 1) → Bool) × Bool)
            ((Fin (R + 1) × Fin (R + 1) → Bool) × Bool) ℂ)).submatrix
          (majBasisEquiv V R) (majBasisEquiv V R) := by
    intro js hnd
    induction js with
    | nil =>
      simp only [List.flatMap_nil, circuitMatrix_nil, List.not_mem_nil, ↓reduceIte,
        piMatrix_one, Matrix.one_kronecker_one]
      ext y x; simp [Matrix.one_apply]
    | cons j js ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hnotmem, hnd'⟩
      rw [List.flatMap_cons, circuitMatrix_append, ih hnd', majCopy_circuitMatrix]
      rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, piMatrix_mul]
      have hfn : (fun k : Fin R => (if k ∈ js then V.unitary else 1) * (if k = j then V.unitary else 1)) =
          fun k : Fin R => if k ∈ j :: js then V.unitary else 1 := by
        funext k
        by_cases hkj : k = j
        · subst hkj; simp [hnotmem]
        · by_cases hkm : k ∈ js <;> simp [hkj, hkm]
      rw [hfn]
  have h := hgen (List.finRange R) (List.nodup_finRange R)
  simpa [majParallelGates, List.mem_finRange] using h

/-- Number of `true` entries in `s : Fin R → Bool`. -/
def countTrue {R : ℕ} (s : Fin R → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin R)).filter fun j => s j = true).card

/-- Prefix count of accepting copies among `j < m`. -/
private def countPrefix {R : ℕ} (s : Fin R → Bool) (m : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin R)).filter fun j => j.val < m ∧ s j = true).card

private lemma countPrefix_zero {R : ℕ} (s : Fin R → Bool) : countPrefix s 0 = 0 := by
  simp [countPrefix]

private lemma countPrefix_full {R : ℕ} (s : Fin R → Bool) : countPrefix s R = countTrue s := by
  unfold countPrefix countTrue
  congr 1; ext j; simp [j.isLt]

private lemma countPrefix_succ {R : ℕ} (s : Fin R → Bool) (i : Fin R) :
    countPrefix s (i.val + 1) = countPrefix s i.val + if s i then 1 else 0 := by
  unfold countPrefix
  by_cases hsi : s i = true
  · rw [if_pos hsi]
    have hEq : (Finset.univ.filter fun j : Fin R => j.val < i.val + 1 ∧ s j = true) =
        insert i (Finset.univ.filter fun j : Fin R => j.val < i.val ∧ s j = true) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hsj⟩
        by_cases hji : j = i
        · exact Or.inl hji
        · exact Or.inr ⟨by have : j.val ≠ i.val := fun h => hji (Fin.ext h); omega, hsj⟩
      · rintro (rfl | ⟨hlt, hsj⟩)
        · exact ⟨Nat.lt_succ_self _, hsi⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hsj⟩
    have hnot : i ∉ Finset.univ.filter (fun j : Fin R => j.val < i.val ∧ s j = true) := by
      simp
    rw [hEq, Finset.card_insert_of_notMem hnot]
  · rw [if_neg hsi, add_zero]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hsj⟩
      have hne : j.val ≠ i.val := fun hv => hsi (by rwa [← Fin.ext hv])
      exact ⟨by omega, hsj⟩
    · rintro ⟨hlt, hsj⟩
      exact ⟨Nat.lt_succ_of_lt hlt, hsj⟩

private def majActLayer0 (V : Verifier gatesG2) (R : ℕ) (i : Fin R)
    (x : Basis (majWireCount V R)) : Basis (majWireCount V R) :=
  let w0 := majDpWire V R (i.castSucc, 0)
  let w1 := majDpWire V R (i.succ, 0)
  let b := majCopyEmb V R i V.output
  let x1 := Function.update x w1 (xor (x w1) (x w0))
  Function.update x1 w1 (xor (x1 w1) (x1 b && x1 w0))

private def majActLayerStep (V : Verifier gatesG2) (R : ℕ) (i : Fin R) (k : Fin R)
    (x : Basis (majWireCount V R)) : Basis (majWireCount V R) :=
  let wPrev := majDpWire V R (i.castSucc, k.succ)
  let wPrevM := majDpWire V R (i.castSucc, k.castSucc)
  let wCur := majDpWire V R (i.succ, k.succ)
  let b := majCopyEmb V R i V.output
  let x1 := Function.update x wCur (xor (x wCur) (x wPrev))
  let x2 := Function.update x1 wCur (xor (x1 wCur) (x1 b && x1 wPrev))
  Function.update x2 wCur (xor (x2 wCur) (x2 b && x2 wPrevM))

private def majActLayerPos (V : Verifier gatesG2) (R : ℕ) (i : Fin R) :
    List (Fin R) → Basis (majWireCount V R) → Basis (majWireCount V R)
  | [], x => x
  | k :: ks, x => majActLayerPos V R i ks (majActLayerStep V R i k x)

private def majActLayer (V : Verifier gatesG2) (R : ℕ) (i : Fin R)
    (x : Basis (majWireCount V R)) : Basis (majWireCount V R) :=
  majActLayerPos V R i (List.finRange R) (majActLayer0 V R i x)

private def majActLayers (V : Verifier gatesG2) (R : ℕ) :
    List (Fin R) → Basis (majWireCount V R) → Basis (majWireCount V R)
  | [], x => x
  | i :: is, x => majActLayers V R is (majActLayer V R i x)

private def majActReadout (V : Verifier gatesG2) (R : ℕ) :
    List (Fin (R + 1)) → Basis (majWireCount V R) → Basis (majWireCount V R)
  | [], x => x
  | k :: ks, x =>
      majActReadout V R ks (Function.update x (majOutWire V R)
        (xor (x (majOutWire V R)) (x (majDpWire V R (Fin.last R, k)))))

private def majActInit (V : Verifier gatesG2) (R : ℕ)
    (x : Basis (majWireCount V R)) : Basis (majWireCount V R) :=
  Function.update x (majDpWire V R (0, 0)) (!x (majDpWire V R (0, 0)))

/-- Exact classical action of `majPostGates V R thresh` on clean ancillas. -/
private lemma majPostGates_classical (V : Verifier gatesG2) (R thresh : ℕ) :
    ∃ σ : Basis (majWireCount V R) → Basis (majWireCount V R),
      Function.Injective σ ∧
      circuitMatrix (majPostGates V R thresh) = classicalMatrix σ ∧
      ∀ x : Basis (majWireCount V R),
        (majBasisEquiv V R x).2 = (fun _ => false, false) →
        σ x (majOutWire V R) = decide (thresh ≤ countTrue fun j => x (majCopyEmb V R j V.output)) := by
  let ksRead : List (Fin (R + 1)) :=
    (List.finRange (R + 1)).filter fun k => decide (thresh ≤ k.val)
  let σ : Basis (majWireCount V R) → Basis (majWireCount V R) :=
    fun x => majActReadout V R ksRead (majActLayers V R (List.finRange R) (majActInit V R x))
  have hLayerMat : ∀ i : Fin R, circuitMatrix (majLayerGates V R i) = classicalMatrix (majActLayer V R i) := by
    intro i
    have hstep0 : circuitMatrix
        [g2CNOT (majDpWire V R (i.castSucc, 0)) (majDpWire V R (i.succ, 0))
           (fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this),
         g2Toffoli (majCopyEmb V R i V.output) (majDpWire V R (i.castSucc, 0)) (majDpWire V R (i.succ, 0))
           (majCopyEmb_ne_dp V R i V.output _) (majCopyEmb_ne_dp V R i V.output _)
           (fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this)] =
        classicalMatrix (majActLayer0 V R i) := by
      simp only [circuitMatrix, Matrix.one_mul, g2CNOT_matrix, g2Toffoli_matrix, classicalMatrix_mul]
      rfl
    have hstepPos : ∀ ks : List (Fin R),
        circuitMatrix (ks.flatMap fun k =>
          [g2CNOT (majDpWire V R (i.castSucc, k.succ)) (majDpWire V R (i.succ, k.succ))
             (fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this),
           g2Toffoli (majCopyEmb V R i V.output) (majDpWire V R (i.castSucc, k.succ)) (majDpWire V R (i.succ, k.succ))
             (majCopyEmb_ne_dp V R i V.output _) (majCopyEmb_ne_dp V R i V.output _)
             (fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this),
           g2Toffoli (majCopyEmb V R i V.output) (majDpWire V R (i.castSucc, k.castSucc)) (majDpWire V R (i.succ, k.succ))
             (majCopyEmb_ne_dp V R i V.output _) (majCopyEmb_ne_dp V R i V.output _)
             (fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this)]) =
        classicalMatrix (majActLayerPos V R i ks) := by
      intro ks
      induction ks with
      | nil => exact classicalMatrix_id.symm
      | cons k ks ih =>
        rw [List.flatMap_cons, circuitMatrix_append, ih]
        simp only [circuitMatrix, Matrix.one_mul, g2CNOT_matrix, g2Toffoli_matrix,
          classicalMatrix_mul]
        rfl
    unfold majLayerGates
    rw [circuitMatrix_append, hstep0, hstepPos, classicalMatrix_mul]
    rfl
  have hLayersMat : ∀ is : List (Fin R),
      circuitMatrix (is.flatMap (majLayerGates V R)) = classicalMatrix (majActLayers V R is) := by
    intro is
    induction is with
    | nil => exact classicalMatrix_id.symm
    | cons i is ih =>
      rw [List.flatMap_cons, circuitMatrix_append, ih, hLayerMat, classicalMatrix_mul]
      rfl
  have hReadMat : ∀ ks : List (Fin (R + 1)),
      circuitMatrix (ks.map fun k => g2CNOT (majDpWire V R (Fin.last R, k)) (majOutWire V R)
        (majDpWire_ne_out V R _)) = classicalMatrix (majActReadout V R ks) := by
    intro ks
    induction ks with
    | nil => exact classicalMatrix_id.symm
    | cons k ks ih =>
      rw [List.map_cons, circuitMatrix, ih, g2CNOT_matrix, classicalMatrix_mul]
      rfl
  have hMat : circuitMatrix (majPostGates V R thresh) = classicalMatrix σ := by
    unfold majPostGates majReadoutGates
    rw [circuitMatrix_append, circuitMatrix_append, circuitMatrix_singleton, g2X_matrix,
      hLayersMat, hReadMat, classicalMatrix_mul, classicalMatrix_mul]
    rfl
  have hInj : Function.Injective σ := by
    have hu := circuitMatrix_unitary (majPostGates V R thresh)
    rw [hMat, Matrix.mem_unitaryGroup_iff'] at hu
    intro x y hxy
    have hent := congrFun (congrFun hu y) x
    simp only [Matrix.mul_apply, Matrix.star_apply, classicalMatrix, Matrix.of_apply,
      Matrix.one_apply] at hent
    have h1 : (∑ z : Basis (majWireCount V R),
        star (if z = σ y then (1 : ℂ) else 0) * if z = σ x then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single (σ x)]
      · simp [hxy]
      · intro z _ hz; simp [hz]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [h1] at hent
    by_contra hne
    rw [if_neg (Ne.symm hne)] at hent
    exact one_ne_zero hent
  refine ⟨σ, hInj, hMat, ?_⟩
  intro x hclean
  have hcleanDp : ∀ ik : Fin (R + 1) × Fin (R + 1), x (majDpWire V R ik) = false := fun ik =>
    congrFun (congrArg Prod.fst hclean) ik
  have hcleanOut : x (majOutWire V R) = false := congrArg Prod.snd hclean
  let outBits : Fin R → Bool := fun j => x (majCopyEmb V R j V.output)
  have hLayerEffect : ∀ (i : Fin R) (y : Basis (majWireCount V R)),
      (∀ j : Fin R, y (majCopyEmb V R j V.output) = outBits j) →
      (y (majOutWire V R) = false) →
      (∀ r : Fin (R + 1), r.val ≤ i.val → ∀ k : Fin (R + 1),
        y (majDpWire V R (r, k)) = decide (countPrefix outBits r.val = k.val)) →
      (∀ r : Fin (R + 1), i.val < r.val → ∀ k : Fin (R + 1),
        y (majDpWire V R (r, k)) = false) →
      let y' := majActLayer V R i y
      (∀ j : Fin R, y' (majCopyEmb V R j V.output) = outBits j) ∧
      (y' (majOutWire V R) = false) ∧
      (∀ r : Fin (R + 1), r.val ≤ i.val + 1 → ∀ k : Fin (R + 1),
        y' (majDpWire V R (r, k)) = decide (countPrefix outBits r.val = k.val)) ∧
      (∀ r : Fin (R + 1), i.val + 1 < r.val → ∀ k : Fin (R + 1),
        y' (majDpWire V R (r, k)) = false) := by
    intro i y hCopy hOut hLe hGt
    let y0 := majActLayer0 V R i y
    have hy0_eq : y0 = Function.update y (majDpWire V R (i.succ, 0))
        (y (majDpWire V R (i.castSucc, 0)) && !outBits i) := by
      have hne01 : majDpWire V R (i.castSucc, 0) ≠ majDpWire V R (i.succ, 0) :=
        fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this
      have hneb1 : majCopyEmb V R i V.output ≠ majDpWire V R (i.succ, 0) :=
        majCopyEmb_ne_dp V R i V.output _
      funext w
      dsimp only [y0, majActLayer0]
      by_cases hw : w = majDpWire V R (i.succ, 0)
      · subst hw
        simp only [Function.update_self, Function.update_of_ne hne01, Function.update_of_ne hneb1,
          hGt i.succ (Nat.lt_succ_self _) 0, hCopy i]
        cases y (majDpWire V R (i.castSucc, 0)) <;> cases outBits i <;> rfl
      · simp [Function.update_of_ne hw]
    have hPosEff : ∀ (ks : List (Fin R)), ks.Nodup →
        ∀ (z : Basis (majWireCount V R)),
        (∀ w : Fin (majWireCount V R),
          (∀ k ∈ ks, w ≠ majDpWire V R (i.succ, k.succ)) → majActLayerPos V R i ks z w = z w) ∧
        (∀ k ∈ ks, majActLayerPos V R i ks z (majDpWire V R (i.succ, k.succ)) =
          xor (xor (z (majDpWire V R (i.succ, k.succ))) (z (majDpWire V R (i.castSucc, k.succ)) && !z (majCopyEmb V R i V.output)))
            (z (majCopyEmb V R i V.output) && z (majDpWire V R (i.castSucc, k.castSucc)))) := by
      intro ks hnd
      induction ks with
      | nil => intro z; exact ⟨fun _ _ => rfl, fun _ hk => False.elim (List.not_mem_nil hk)⟩
      | cons k ks ih =>
        rw [List.nodup_cons] at hnd
        rcases hnd with ⟨hnotmem, hnd'⟩
        intro z
        have hstep_eq : majActLayerStep V R i k z =
            Function.update z (majDpWire V R (i.succ, k.succ))
              (xor (xor (z (majDpWire V R (i.succ, k.succ)))
                  (z (majDpWire V R (i.castSucc, k.succ)) && !z (majCopyEmb V R i V.output)))
                (z (majCopyEmb V R i V.output) && z (majDpWire V R (i.castSucc, k.castSucc)))) := by
          have h1 : majDpWire V R (i.castSucc, k.succ) ≠ majDpWire V R (i.succ, k.succ) :=
            fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this
          have h2 : majDpWire V R (i.castSucc, k.castSucc) ≠ majDpWire V R (i.succ, k.succ) :=
            fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this
          have h3 : majCopyEmb V R i V.output ≠ majDpWire V R (i.succ, k.succ) :=
            majCopyEmb_ne_dp V R i V.output _
          funext w
          dsimp only [majActLayerStep]
          by_cases hw : w = majDpWire V R (i.succ, k.succ)
          · subst hw
            simp only [Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2,
              Function.update_of_ne h3]
            cases z (majDpWire V R (i.succ, k.succ)) <;>
              cases z (majDpWire V R (i.castSucc, k.succ)) <;>
              cases z (majCopyEmb V R i V.output) <;>
              cases z (majDpWire V R (i.castSucc, k.castSucc)) <;> rfl
          · simp [Function.update_of_ne hw]
        obtain ⟨hPres, hUpd⟩ := ih hnd' (majActLayerStep V R i k z)
        constructor
        · intro w hw
          have hwks : ∀ k' ∈ ks, w ≠ majDpWire V R (i.succ, k'.succ) :=
            fun k' hk' => hw k' (List.mem_cons_of_mem k hk')
          have hwk : w ≠ majDpWire V R (i.succ, k.succ) := hw k List.mem_cons_self
          change majActLayerPos V R i ks (majActLayerStep V R i k z) w = z w
          rw [hPres w hwks, hstep_eq, Function.update_of_ne hwk]
        · intro k' hk'
          rcases List.mem_cons.mp hk' with rfl | hk'mem
          · have hnot : ∀ k'' ∈ ks, majDpWire V R (i.succ, k'.succ) ≠ majDpWire V R (i.succ, k''.succ) :=
              fun k'' hk'' heq => hnotmem (by
                have := congrArg Prod.snd (majDpWire_injective V R heq)
                exact (Fin.succ_inj.mp this) ▸ hk'')
            change majActLayerPos V R i ks (majActLayerStep V R i k' z) (majDpWire V R (i.succ, k'.succ)) = _
            rw [hPres _ hnot, hstep_eq, Function.update_self]
          · change majActLayerPos V R i ks (majActLayerStep V R i k z) (majDpWire V R (i.succ, k'.succ)) = _
            rw [hUpd k' hk'mem, hstep_eq]
            have hne1 : majDpWire V R (i.succ, k'.succ) ≠ majDpWire V R (i.succ, k.succ) :=
              fun h => hnotmem (by
                have := congrArg Prod.snd (majDpWire_injective V R h)
                exact (Fin.succ_inj.mp this) ▸ hk'mem)
            have hne2 : majDpWire V R (i.castSucc, k'.succ) ≠ majDpWire V R (i.succ, k.succ) :=
              fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this
            have hne3 : majCopyEmb V R i V.output ≠ majDpWire V R (i.succ, k.succ) :=
              majCopyEmb_ne_dp V R i V.output _
            have hne4 : majDpWire V R (i.castSucc, k'.castSucc) ≠ majDpWire V R (i.succ, k.succ) :=
              fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this
            rw [Function.update_of_ne hne1, Function.update_of_ne hne2,
              Function.update_of_ne hne3, Function.update_of_ne hne4]
    obtain ⟨hPres, hUpd⟩ := hPosEff (List.finRange R) (List.nodup_finRange R) y0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      change majActLayerPos V R i (List.finRange R) y0 (majCopyEmb V R j V.output) = outBits j
      rw [hPres _ (fun k _ => majCopyEmb_ne_dp V R j V.output _), hy0_eq,
        Function.update_of_ne (majCopyEmb_ne_dp V R j V.output _), hCopy j]
    · change majActLayerPos V R i (List.finRange R) y0 (majOutWire V R) = false
      rw [hPres _ (fun k _ => (majDpWire_ne_out V R _).symm), hy0_eq,
        Function.update_of_ne (majDpWire_ne_out V R _).symm, hOut]
    · intro r hr k
      by_cases hri : r.val ≤ i.val
      · have hne_succ : ∀ k' : Fin R, majDpWire V R (r, k) ≠ majDpWire V R (i.succ, k'.succ) :=
          fun k' h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this; omega
        have hne_0 : majDpWire V R (r, k) ≠ majDpWire V R (i.succ, 0) :=
          fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this; omega
        change majActLayerPos V R i (List.finRange R) y0 (majDpWire V R (r, k)) = _
        rw [hPres _ (fun k' _ => hne_succ k'), hy0_eq, Function.update_of_ne hne_0, hLe r hri k]
      · have hreq : r = i.succ := Fin.ext (by simp; omega)
        subst hreq
        refine Fin.cases ?_ (fun k' => ?_) k
        · have hne_succ : ∀ k' : Fin R, majDpWire V R (i.succ, 0) ≠ majDpWire V R (i.succ, k'.succ) :=
            fun k' h => by have := congrArg Prod.snd (majDpWire_injective V R h); exact Fin.succ_ne_zero k' this.symm
          change majActLayerPos V R i (List.finRange R) y0 (majDpWire V R (i.succ, 0)) = _
          rw [hPres _ (fun k' _ => hne_succ k'), hy0_eq, Function.update_self,
            hLe i.castSucc le_rfl 0]
          simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_zero, countPrefix_succ]
          cases outBits i <;> simp
        · change majActLayerPos V R i (List.finRange R) y0 (majDpWire V R (i.succ, k'.succ)) = _
          rw [hUpd k' (List.mem_finRange k'), hy0_eq]
          have hne1 : majDpWire V R (i.succ, k'.succ) ≠ majDpWire V R (i.succ, 0) :=
            fun h => Fin.succ_ne_zero k' (congrArg Prod.snd (majDpWire_injective V R h))
          have hne2 : majDpWire V R (i.castSucc, k'.succ) ≠ majDpWire V R (i.succ, 0) :=
            fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this
          have hne3 : majCopyEmb V R i V.output ≠ majDpWire V R (i.succ, 0) :=
            majCopyEmb_ne_dp V R i V.output _
          have hne4 : majDpWire V R (i.castSucc, k'.castSucc) ≠ majDpWire V R (i.succ, 0) :=
            fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2,
            Function.update_of_ne hne3, Function.update_of_ne hne4,
            hGt i.succ (Nat.lt_succ_self _) k'.succ, hLe i.castSucc le_rfl k'.succ,
            hLe i.castSucc le_rfl k'.castSucc, hCopy i]
          simp only [Fin.val_succ, Fin.val_castSucc, countPrefix_succ]
          cases outBits i <;> simp
    · intro r hr k
      have hne_succ : ∀ k' : Fin R, majDpWire V R (r, k) ≠ majDpWire V R (i.succ, k'.succ) :=
        fun k' h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this; omega
      have hne_0 : majDpWire V R (r, k) ≠ majDpWire V R (i.succ, 0) :=
        fun h => by have := congrArg Prod.fst (majDpWire_injective V R h); simp [Fin.ext_iff] at this; omega
      change majActLayerPos V R i (List.finRange R) y0 (majDpWire V R (r, k)) = false
      rw [hPres _ (fun k' _ => hne_succ k'), hy0_eq, Function.update_of_ne hne_0,
        hGt r (by omega) k]
  have hLayersInv : ∀ m ≤ R,
      let y := majActLayers V R ((List.finRange R).take m) (majActInit V R x)
      (∀ j : Fin R, y (majCopyEmb V R j V.output) = outBits j) ∧
      (y (majOutWire V R) = false) ∧
      (∀ r : Fin (R + 1), r.val ≤ m → ∀ k : Fin (R + 1),
        y (majDpWire V R (r, k)) = decide (countPrefix outBits r.val = k.val)) ∧
      (∀ r : Fin (R + 1), m < r.val → ∀ k : Fin (R + 1),
        y (majDpWire V R (r, k)) = false) := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.take_zero, majActLayers, majActInit]
      refine ⟨fun j => by rw [Function.update_of_ne (majCopyEmb_ne_dp V R j V.output _)],
        by rw [Function.update_of_ne (majDpWire_ne_out V R _).symm, hcleanOut], ?_, ?_⟩
      · intro r hr k
        have hr0 : r = 0 := Fin.ext (Nat.eq_zero_of_le_zero hr)
        subst hr0
        by_cases hk : k = 0
        · subst hk; simp [hcleanDp, countPrefix_zero]
        · have hne : majDpWire V R (0, k) ≠ majDpWire V R (0, 0) :=
            fun h => hk (congrArg Prod.snd (majDpWire_injective V R h))
          rw [Function.update_of_ne hne, hcleanDp, Fin.val_zero, countPrefix_zero]
          have hkv : k.val ≠ 0 := fun h => hk (Fin.ext h)
          simp [eq_comm, hkv]
      · intro r hr k
        have hne : majDpWire V R (r, k) ≠ majDpWire V R (0, 0) :=
          fun h => by
            have hv := congrArg (fun p => p.1.val) (majDpWire_injective V R h)
            simp only [Fin.val_zero] at hv; omega
        rw [Function.update_of_ne hne, hcleanDp]
    | succ m ih =>
      obtain ⟨hC, hO, hL, hG⟩ := ih (Nat.le_of_succ_le hm)
      have htake : (List.finRange R).take (m + 1) =
          (List.finRange R).take m ++ [⟨m, hm⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
        simp
      have hApp : ∀ (l₁ l₂ : List (Fin R)) (z : Basis (majWireCount V R)),
          majActLayers V R (l₁ ++ l₂) z = majActLayers V R l₂ (majActLayers V R l₁ z) := by
        intro l₁ l₂; induction l₁ with
        | nil => intro z; rfl
        | cons a l₁ ih1 => intro z; exact ih1 (majActLayer V R a z)
      dsimp only
      rw [htake, hApp]
      exact hLayerEffect ⟨m, hm⟩ _ hC hO hL hG
  have hAfterLayers := hLayersInv R le_rfl
  rw [show (List.finRange R).take R = List.finRange R by
    rw [List.take_of_length_le]; simp] at hAfterLayers
  obtain ⟨_, hOut0, hRowR, _⟩ := hAfterLayers
  let yFinal := majActLayers V R (List.finRange R) (majActInit V R x)
  have hReadEff : ∀ (ks : List (Fin (R + 1))) (z : Basis (majWireCount V R)),
      majActReadout V R ks z (majOutWire V R) =
        ks.foldl (fun acc k => xor acc (z (majDpWire V R (Fin.last R, k)))) (z (majOutWire V R)) := by
    intro ks
    induction ks with
    | nil => intro z; rfl
    | cons k ks ih =>
      intro z
      change majActReadout V R ks _ (majOutWire V R) = _
      rw [ih]
      simp only [List.foldl_cons, Function.update_self]
      have hpres : ∀ (ks' : List (Fin (R + 1))) (acc : Bool),
          ks'.foldl (fun a k' => xor a
              (Function.update z (majOutWire V R) (xor (z (majOutWire V R))
                (z (majDpWire V R (Fin.last R, k)))) (majDpWire V R (Fin.last R, k')))) acc =
          ks'.foldl (fun a k' => xor a (z (majDpWire V R (Fin.last R, k')))) acc := by
        intro ks' acc
        simp only [Function.update_of_ne (majDpWire_ne_out V R _)]
      exact hpres ks _
  change majActReadout V R ksRead yFinal (majOutWire V R) = _
  rw [hReadEff]
  have hOut0' : yFinal (majOutWire V R) = false := hOut0
  rw [hOut0']
  have hRowVal : ∀ k : Fin (R + 1),
      yFinal (majDpWire V R (Fin.last R, k)) = decide (countTrue outBits = k.val) := fun k => by
    have := hRowR (Fin.last R) (by simp) k
    simpa [countPrefix_full] using this
  have hfold : ∀ (ks : List (Fin (R + 1))) (acc : Bool), ks.Nodup →
      ks.foldl (fun a k => xor a (yFinal (majDpWire V R (Fin.last R, k)))) acc =
        xor acc (decide (∃ k ∈ ks, countTrue outBits = k.val)) := by
    intro ks
    induction ks with
    | nil => intro acc _; simp
    | cons k ks ih =>
      intro acc hnd
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hnotmem, hnd'⟩
      rw [List.foldl_cons, ih _ hnd', hRowVal k]
      by_cases hk : countTrue outBits = k.val
      · have hnotex : ¬ ∃ k' ∈ ks, countTrue outBits = k'.val := by
          rintro ⟨k', hk'm, hk'e⟩
          exact hnotmem (by
            have : k = k' := Fin.ext (hk.symm.trans hk'e)
            rwa [this])
        have hex : ∃ k' ∈ k :: ks, countTrue outBits = k'.val := ⟨k, List.mem_cons_self, hk⟩
        rw [decide_eq_true hk, decide_eq_false hnotex, decide_eq_true hex]
        cases acc <;> rfl
      · have hiff : (∃ k' ∈ k :: ks, countTrue outBits = k'.val) ↔
            (∃ k' ∈ ks, countTrue outBits = k'.val) := by
          constructor
          · rintro ⟨k', hk'm, hk'e⟩
            rcases List.mem_cons.mp hk'm with rfl | hmem
            · exact False.elim (hk hk'e)
            · exact ⟨k', hmem, hk'e⟩
          · rintro ⟨k', hk'm, hk'e⟩; exact ⟨k', List.mem_cons_of_mem k hk'm, hk'e⟩
        rw [decide_eq_false hk, Bool.xor_false]
        congr 1
        exact decide_eq_decide.mpr hiff.symm
  rw [hfold ksRead false ((List.nodup_finRange (R + 1)).filter _), Bool.false_xor]
  congr 1
  apply propext
  constructor
  · rintro ⟨k, hkm, hke⟩
    have hfilt := List.mem_filter.mp hkm
    rw [hke]
    exact of_decide_eq_true hfilt.2
  · intro hge
    have hlt : countTrue outBits < R + 1 :=
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
    refine ⟨⟨countTrue outBits, hlt⟩, ?_, rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hge⟩

/-- Exact acceptance operator of `thresholdVerifierG2 V R thresh`. -/
theorem thresholdVerifierG2_acceptanceOperator (V : Verifier gatesG2) (R thresh : ℕ) :
    (thresholdVerifierG2 V R thresh).acceptanceOperator =
      (∑ s : Fin R → Bool, if thresh ≤ countTrue s then
        piMatrix (fun j : Fin R => if s j then V.acceptanceOperator else 1 - V.acceptanceOperator)
      else 0).submatrix (majProofEquiv V R) (majProofEquiv V R) := by
  obtain ⟨σ, hσ_inj, hPostMat, hPostOut⟩ := majPostGates_classical V R thresh
  -- Compute `(I ⊗ ⟨0|) V_par† U_post† Π_out U_post V_par (I ⊗ |0|)` directly on basis entries!
  let Upar : Matrix (Basis (majWireCount V R)) (Basis (majWireCount V R)) ℂ :=
    circuitMatrix (majParallelGates V R)
  let Upost : Matrix (Basis (majWireCount V R)) (Basis (majWireCount V R)) ℂ :=
    classicalMatrix σ
  let Anc : Matrix (Basis (majWireCount V R)) (Basis (majProofCount V R)) ℂ :=
    Matrix.of fun w p => if w = (thresholdVerifierG2 V R thresh).initialState p then 1 else 0
  let Proj : Matrix (Basis (majWireCount V R)) (Basis (majWireCount V R)) ℂ :=
    Matrix.diagonal fun w => if w (majOutWire V R) then 1 else 0
  let Ufull : Matrix (Basis (majWireCount V R)) (Basis (majWireCount V R)) ℂ :=
    (thresholdVerifierG2 V R thresh).unitary
  have hUnitary : Ufull = Upost * Upar := by
    change circuitMatrix (majParallelGates V R ++ majPostGates V R thresh) = Upost * Upar
    rw [circuitMatrix_append, hPostMat]
  have hParAnc : ∀ (w : Basis (majWireCount V R)) (p : Basis (majProofCount V R)),
      (Upar * Anc) w p =
        if (majBasisEquiv V R w).2 = (fun _ => false, false) then
          ∏ j : Fin R, V.unitary ((majBasisEquiv V R w).1 j) (V.initialState (majProofEquiv V R p j))
        else 0 := by
    intro w p
    have hinit_eq : (Upar * Anc) w p = Upar w ((thresholdVerifierG2 V R thresh).initialState p) := by
      rw [Matrix.mul_apply]
      trans (∑ x : Basis (majWireCount V R),
        if x = (thresholdVerifierG2 V R thresh).initialState p then Upar w x else 0)
      · refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Anc, Matrix.of_apply, mul_ite, mul_one, mul_zero]
      · simp
    rw [hinit_eq]
    change circuitMatrix (majParallelGates V R) w ((thresholdVerifierG2 V R thresh).initialState p) = _
    rw [majParallelGates_matrix]
    simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, piMatrix, Matrix.one_apply]
    have hinit1 : ∀ j : Fin R,
        (majBasisEquiv V R ((thresholdVerifierG2 V R thresh).initialState p)).1 j =
          V.initialState (majProofEquiv V R p j) := by
      intro j; funext u
      refine Fin.addCases (fun q => ?_) (fun a => ?_) u
      · change (thresholdVerifierG2 V R thresh).initialState p
            (majCopyEmb V R j (Fin.castAdd V.ancillaQubits q)) = _
        rw [majCopyEmb_proof]
        exact (Fin.append_left p (fun _ => false) _).trans
          (by simp [Verifier.initialState, Fin.append_left, majProofEquiv])
      · change (thresholdVerifierG2 V R thresh).initialState p
            (majCopyEmb V R j (Fin.natAdd V.proofQubits a)) = _
        rw [majCopyEmb_ancilla]
        exact (Fin.append_right p (fun _ => false) _).trans
          (by simp [Verifier.initialState, Fin.append_right])
    have hinit2 : (majBasisEquiv V R ((thresholdVerifierG2 V R thresh).initialState p)).2 =
        (fun _ => false, false) := by
      apply Prod.ext
      · funext ik
        exact Fin.append_right p (fun _ => false)
          (Fin.natAdd (R * V.ancillaQubits) (Fin.castAdd 1 (finProdFinEquiv ik)))
      · exact Fin.append_right p (fun _ => false)
          (Fin.natAdd (R * V.ancillaQubits) (Fin.last (majDpSize R)))
    rw [hinit2]
    by_cases hc : (majBasisEquiv V R w).2 = (fun _ => false, false)
    · rw [if_pos hc, if_pos hc, mul_one]
      refine Finset.prod_congr rfl fun j _ => by rw [hinit1 j]
    · rw [if_neg hc, if_neg hc, mul_zero]
  have hPostProj : ∀ w' w : Basis (majWireCount V R),
      (Upostᴴ * Proj * Upost) w' w =
      if w' = w ∧ σ w (majOutWire V R) = true then 1 else 0 := by
    intro w' w
    rw [Matrix.mul_apply]
    have hmulD : ∀ z : Basis (majWireCount V R),
        (Upostᴴ * Proj) w' z =
        star (if z = σ w' then (1 : ℂ) else 0) * (if z (majOutWire V R) then 1 else 0) := fun z => by
      change (Upostᴴ * Matrix.diagonal fun (z : Basis (majWireCount V R)) =>
          if z (majOutWire V R) then (1 : ℂ) else 0) w' z = _
      rw [Matrix.mul_diagonal]; rfl
    simp_rw [hmulD]
    change (∑ z : Basis (majWireCount V R),
      star (if z = σ w' then (1 : ℂ) else 0) * (if z (majOutWire V R) then 1 else 0) *
        (if z = σ w then 1 else 0)) = _
    rw [Finset.sum_eq_single (σ w)]
    · rw [if_pos rfl, mul_one]
      have hEq : σ w = σ w' ↔ w' = w := ⟨fun h => (hσ_inj h).symm, fun h => by rw [h]⟩
      by_cases h1 : w' = w
      · rw [h1, if_pos rfl]
        by_cases h2 : σ w (majOutWire V R) = true
        · simp [h2]
        · simp [h2]
      · have hne : σ w ≠ σ w' := mt hEq.mp h1
        rw [if_neg hne, star_zero, zero_mul, if_neg (fun h => h1 h.1)]
    · intro z _ hz; rw [if_neg hz, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hOneCopy : ∀ (b : Bool) (p' p : V.Proof),
      (∑ w : V.Wire, if w V.output = b then
        star (V.unitary w (V.initialState p')) * V.unitary w (V.initialState p) else 0) =
      (if b then V.acceptanceOperator else 1 - V.acceptanceOperator) p' p := by
    intro b p' p
    have hE_entry : V.acceptanceOperator p' p =
        ∑ w : V.Wire, if w V.output = true then
          star (V.unitary w (V.initialState p')) * V.unitary w (V.initialState p) else 0 := by
      unfold Verifier.acceptanceOperator Verifier.acceptProjector Verifier.ancillaZero
      have hcol : ∀ (z : V.Wire) (q : V.Proof),
          (V.unitary * Matrix.of fun w p => if w = V.initialState p then (1 : ℂ) else 0) z q =
          V.unitary z (V.initialState q) := fun z q => by
        rw [Matrix.mul_apply]
        rw [Finset.sum_eq_single (V.initialState q)]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hrow : ∀ (z : V.Wire),
          ((Matrix.of fun (w : V.Wire) (p : V.Proof) => if w = V.initialState p then (1 : ℂ) else 0)ᴴ * V.unitaryᴴ *
            Matrix.diagonal fun (w : V.Wire) => if w V.output then (1 : ℂ) else 0) p' z =
          if z V.output = true then star (V.unitary z (V.initialState p')) else 0 := fun z => by
        rw [Matrix.mul_diagonal, Matrix.mul_apply]
        rw [Finset.sum_eq_single (V.initialState p')]
        · simp only [Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte, star_one, one_mul]
          cases z V.output <;> simp
        · intro y _ hy; simp [Matrix.conjTranspose_apply, Matrix.of_apply, hy]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [Matrix.mul_assoc ((Matrix.of fun w p => if w = V.initialState p then (1 : ℂ) else 0)ᴴ * V.unitaryᴴ * _),
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hrow w, hcol w p]
      cases w V.output <;> simp
    have hFull_entry : (∑ w : V.Wire,
        star (V.unitary w (V.initialState p')) * V.unitary w (V.initialState p)) =
        (1 : Matrix V.Proof V.Proof ℂ) p' p := by
      have hU := circuitMatrix_unitary V.gates
      rw [Matrix.mem_unitaryGroup_iff'] at hU
      have hent := congrFun (congrFun hU (V.initialState p')) (V.initialState p)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hent
      have hinit_inj : V.initialState p' = V.initialState p ↔ p' = p := by
        constructor
        · intro h; funext i
          have := congrFun h (Fin.castAdd V.ancillaQubits i)
          simpa [Verifier.initialState, Fin.append_left] using this
        · intro h; rw [h]
      rw [Matrix.one_apply]
      change ∑ w : V.Wire, star (circuitMatrix V.gates w (V.initialState p')) *
        circuitMatrix V.gates w (V.initialState p) = if p' = p then 1 else 0
      rw [hent]
      by_cases h : p' = p
      · rw [if_pos h, if_pos (hinit_inj.mpr h)]
      · rw [if_neg h, if_neg (mt hinit_inj.mp h)]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.sub_apply, hE_entry, ← hFull_entry]
      have hsplit : ∀ w : V.Wire,
          star (V.unitary w (V.initialState p')) * V.unitary w (V.initialState p) =
            (if w V.output = true then
              star (V.unitary w (V.initialState p')) * V.unitary w (V.initialState p) else 0) +
            (if w V.output = false then
              star (V.unitary w (V.initialState p')) * V.unitary w (V.initialState p) else 0) :=
        fun w => by cases w V.output <;> simp
      have hsum : (∑ w : V.Wire, star (V.unitary w (V.initialState p')) * V.unitary w (V.initialState p)) =
          (∑ w : V.Wire, if w V.output = true then
            star (V.unitary w (V.initialState p')) * V.unitary w (V.initialState p) else 0) +
          (∑ w : V.Wire, if w V.output = false then
            star (V.unitary w (V.initialState p')) * V.unitary w (V.initialState p) else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w _ => hsplit w
      rw [hsum]; ring
    · simpa using hE_entry.symm
  -- Assemble the full matrix entry equality!
  ext p' p
  have hLHS : (thresholdVerifierG2 V R thresh).acceptanceOperator p' p =
      ∑ w : Basis (majWireCount V R),
        if (majBasisEquiv V R w).2 = (fun _ => false, false) ∧
            thresh ≤ countTrue (fun j => w (majCopyEmb V R j V.output)) then
          ∏ j : Fin R, star (V.unitary ((majBasisEquiv V R w).1 j) (V.initialState (majProofEquiv V R p' j))) *
            V.unitary ((majBasisEquiv V R w).1 j) (V.initialState (majProofEquiv V R p j))
        else 0 := by
    let B : Matrix (Basis (majWireCount V R)) (Basis (majProofCount V R)) ℂ :=
      Upar * Anc
    have hE : (show Matrix (Basis (majProofCount V R)) (Basis (majProofCount V R)) ℂ from
        (thresholdVerifierG2 V R thresh).acceptanceOperator) =
        Bᴴ * (Upostᴴ * Proj * Upost) * B := by
      change Ancᴴ * Ufullᴴ * Proj * Ufull * Anc = _
      rw [hUnitary]
      simp only [B, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    change (show Matrix (Basis (majProofCount V R)) (Basis (majProofCount V R)) ℂ from
        (thresholdVerifierG2 V R thresh).acceptanceOperator) p' p = _
    rw [hE, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.mul_apply]
    simp_rw [hPostProj]
    rw [Finset.sum_eq_single w]
    · simp only [true_and, Matrix.conjTranspose_apply, B, hParAnc]
      by_cases hc : (majBasisEquiv V R w).2 = (fun _ => false, false)
      · rw [if_pos hc, if_pos hc, hPostOut w hc]
        by_cases ht : thresh ≤ countTrue (fun j => w (majCopyEmb V R j V.output))
        · simp only [ht, decide_true, ↓reduceIte, mul_one, hc, and_self, star_prod,
            ← Finset.prod_mul_distrib]
        · simp [ht]
      · simp [hc]
    · intro w' _ hw'; rw [if_neg (fun h => hw' h.1), mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hLHS]
  rw [← Equiv.sum_comp (majBasisEquiv V R).symm, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single ((fun _ => false, false) : (Fin (R + 1) × Fin (R + 1) → Bool) × Bool)]
  · simp only [Equiv.apply_symm_apply, true_and]
    have hOut_symm : ∀ (c : Fin R → V.Wire) (j : Fin R),
        (majBasisEquiv V R).symm (c, (fun _ => false, false)) (majCopyEmb V R j V.output) =
        c j V.output := fun c j => by
      have h := congrFun (congrFun (congrArg Prod.fst ((majBasisEquiv V R).apply_symm_apply (c, (fun _ => false, false)))) j) V.output
      exact h
    simp_rw [hOut_symm]
    -- Partition the sum over `c : Fin R → V.Wire` by the outcome vector `s j = c j V.output`!
    have hpart :
        (∑ c : Fin R → V.Wire,
          if thresh ≤ countTrue (fun j => c j V.output) then
            ∏ j : Fin R, star (V.unitary (c j) (V.initialState (majProofEquiv V R p' j))) *
              V.unitary (c j) (V.initialState (majProofEquiv V R p j))
          else 0) =
        ∑ s : Fin R → Bool, if thresh ≤ countTrue s then
          ∑ c : Fin R → V.Wire,
            ∏ j : Fin R, (if c j V.output = s j then
              star (V.unitary (c j) (V.initialState (majProofEquiv V R p' j))) *
                V.unitary (c j) (V.initialState (majProofEquiv V R p j)) else 0)
        else 0 := by
      have hinner : ∀ c : Fin R → V.Wire,
          (if thresh ≤ countTrue (fun j => c j V.output) then
            ∏ j : Fin R, star (V.unitary (c j) (V.initialState (majProofEquiv V R p' j))) *
              V.unitary (c j) (V.initialState (majProofEquiv V R p j))
          else 0) =
          ∑ s : Fin R → Bool,
            if thresh ≤ countTrue s then
              ∏ j : Fin R, (if c j V.output = s j then
                star (V.unitary (c j) (V.initialState (majProofEquiv V R p' j))) *
                  V.unitary (c j) (V.initialState (majProofEquiv V R p j)) else 0)
            else 0 := by
        intro c
        rw [Finset.sum_eq_single (fun j => c j V.output)]
        · by_cases ht : thresh ≤ countTrue (fun j => c j V.output)
          · rw [if_pos ht, if_pos ht]
            refine Finset.prod_congr rfl fun j _ => by simp
          · rw [if_neg ht, if_neg ht]
        · intro s _ hs
          by_cases ht : thresh ≤ countTrue s
          · rw [if_pos ht]
            have hex : ∃ j : Fin R, c j V.output ≠ s j := by
              by_contra hall; push_neg at hall; exact hs (funext hall).symm
            obtain ⟨j, hj⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
          · rw [if_neg ht]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      calc (∑ c : Fin R → V.Wire, _)
          = ∑ c : Fin R → V.Wire, ∑ s : Fin R → Bool,
              if thresh ≤ countTrue s then
                ∏ j : Fin R, (if c j V.output = s j then
                  star (V.unitary (c j) (V.initialState (majProofEquiv V R p' j))) *
                    V.unitary (c j) (V.initialState (majProofEquiv V R p j)) else 0)
              else 0 := Finset.sum_congr rfl fun c _ => hinner c
        _ = ∑ s : Fin R → Bool, ∑ c : Fin R → V.Wire,
              if thresh ≤ countTrue s then
                ∏ j : Fin R, (if c j V.output = s j then
                  star (V.unitary (c j) (V.initialState (majProofEquiv V R p' j))) *
                    V.unitary (c j) (V.initialState (majProofEquiv V R p j)) else 0)
              else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun s _ => by
              by_cases ht : thresh ≤ countTrue s <;> simp [ht]
    rw [hpart]
    simp only [Matrix.submatrix_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases ht : thresh ≤ countTrue s
    · rw [if_pos ht, if_pos ht]
      simp only [piMatrix]
      rw [← Fintype.prod_sum (fun j w => if w V.output = s j then
        star (V.unitary w (V.initialState (majProofEquiv V R p' j))) *
          V.unitary w (V.initialState (majProofEquiv V R p j)) else 0)]
      exact Finset.prod_congr rfl fun j _ => hOneCopy (s j) _ _
    · rw [if_neg ht, if_neg ht]; rfl
  · intro r _ hr
    apply Finset.sum_eq_zero; intro c _
    simp [hr]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-! ### 5.5: Stochastic Dominance, Binomial Reduction, and Spectral Amplification -/

/-- Probability that `R` independent Bernoulli(`p j`) coins have at least `thresh` heads. -/
def thresholdProb (R thresh : ℕ) (p : Fin R → ℝ) : ℝ :=
  ∑ s : Fin R → Bool, if thresh ≤ countTrue s then ∏ j : Fin R, (if s j then p j else 1 - p j) else 0

/-- Coordinatewise monotonicity (stochastic dominance) of `thresholdProb`. -/
lemma thresholdProb_mono_coord {R thresh : ℕ} (p : Fin R → ℝ) (k : Fin R) (q : ℝ)
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (hpq : p k ≤ q) :
    thresholdProb R thresh p ≤ thresholdProb R thresh (Function.update p k q) := by
  unfold thresholdProb
  let e : (Fin R → Bool) ≃ Bool × ({j : Fin R // j ≠ k} → Bool) :=
    { toFun := fun s => (s k, fun j => s j.1)
      invFun := fun r j => if hj : j = k then r.1 else r.2 ⟨j, hj⟩
      left_inv := fun s => by funext j; by_cases hj : j = k <;> simp [hj]
      right_inv := fun ⟨b, f⟩ => Prod.ext (by simp) (by funext ⟨j, hj⟩; simp [hj]) }
  conv_lhs => rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_le_sum fun f _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_bool]
  let st : Fin R → Bool := e.symm (true, f)
  let sf : Fin R → Bool := e.symm (false, f)
  have hprod : ∀ (r : Fin R → ℝ) (b : Bool),
      (∏ j : Fin R, if e.symm (b, f) j then r j else 1 - r j) =
        (if b then r k else 1 - r k) *
          ∏ j ∈ Finset.univ.erase k, if e.symm (b, f) j then r j else 1 - r j := fun r b => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp [e]
  have hrest_eq : ∀ (b : Bool),
      (∏ j ∈ Finset.univ.erase k, if e.symm (b, f) j then Function.update p k q j else 1 - Function.update p k q j) =
      (∏ j ∈ Finset.univ.erase k, if e.symm (false, f) j then p j else 1 - p j) := fun b => by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [e, hjk, Function.update_of_ne hjk]
  have hrest_eq_p :
      (∏ j ∈ Finset.univ.erase k, if e.symm (true, f) j then p j else 1 - p j) =
      (∏ j ∈ Finset.univ.erase k, if e.symm (false, f) j then p j else 1 - p j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    simp [e, hjk]
  set W : ℝ := ∏ j ∈ Finset.univ.erase k, if e.symm (false, f) j then p j else 1 - p j
  have hW_nn : 0 ≤ W := Finset.prod_nonneg fun j _ => by
    cases e.symm (false, f) j
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hp1 j]
    · simp only [↓reduceIte]; exact hp0 j
  have hcnt : countTrue (e.symm (true, f)) = countTrue (e.symm (false, f)) + 1 := by
    unfold countTrue
    have hEq : (Finset.univ.filter fun j : Fin R => e.symm (true, f) j = true) =
        insert k (Finset.univ.filter fun j : Fin R => e.symm (false, f) j = true) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hjk : j = k
      · subst hjk; simp [e]
      · simp [e, hjk]
    have hnot : k ∉ Finset.univ.filter (fun j : Fin R => e.symm (false, f) j = true) := by
      simp [e]
    rw [hEq, Finset.card_insert_of_notMem hnot]
  rw [hprod p true, hprod p false, hprod (Function.update p k q) true,
    hprod (Function.update p k q) false, hrest_eq_p, hrest_eq true, hrest_eq false]
  simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true]
  by_cases h1 : thresh ≤ countTrue (e.symm (false, f))
  · have h2 : thresh ≤ countTrue (e.symm (true, f)) := by omega
    simp only [h1, h2, ↓reduceIte]
    change p k * W + (1 - p k) * W ≤ q * W + (1 - q) * W
    linarith
  · by_cases h2 : thresh ≤ countTrue (e.symm (true, f))
    · simp only [h1, h2, ↓reduceIte, add_zero]
      exact mul_le_mul_of_nonneg_right hpq hW_nn
    · simp only [h1, h2, ↓reduceIte, add_zero, le_refl]

theorem thresholdProb_mono {R thresh : ℕ} {p q : Fin R → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hq1 : ∀ j, q j ≤ 1) (hpq : ∀ j, p j ≤ q j) :
    thresholdProb R thresh p ≤ thresholdProb R thresh q := by
  let mix (m : ℕ) : Fin R → ℝ := fun j => if j.val < m then q j else p j
  have hstep : ∀ m ≤ R, thresholdProb R thresh p ≤ thresholdProb R thresh (mix m) := by
    intro m hm
    induction m with
    | zero =>
      have : mix 0 = p := by funext j; simp [mix]
      rw [this]
    | succ m ih =>
      have h1 := ih (Nat.le_of_succ_le hm)
      let k : Fin R := ⟨m, hm⟩
      have hupd : mix (m + 1) = Function.update (mix m) k (q k) := by
        funext j
        by_cases hjk : j = k
        · subst hjk; simp [mix, k]
        · rw [Function.update_of_ne hjk]
          have hne : j.val ≠ m := fun hv => hjk (Fin.ext hv)
          have hiff : j.val < m + 1 ↔ j.val < m := by omega
          simp [mix, hiff]
      rw [hupd]
      refine le_trans h1 (thresholdProb_mono_coord (mix m) k (q k) ?_ ?_ ?_)
      · intro j; dsimp only [mix]; split_ifs
        · exact le_trans (hp0 j) (hpq j)
        · exact hp0 j
      · intro j; dsimp only [mix]; split_ifs
        · exact hq1 j
        · exact le_trans (hpq j) (hq1 j)
      · simp [mix, k, hpq k]
  have hfull : mix R = q := by funext j; simp [mix, j.isLt]
  rw [← hfull]
  exact hstep R le_rfl

/-- Constant-probability `thresholdProb` equals `binomTailGe R p thresh`. -/
theorem thresholdProb_const_eq_binomTailGe (R thresh : ℕ) (p : ℝ) :
    thresholdProb R thresh (fun _ => p) = binomTailGe R p (thresh : ℝ) := by
  unfold thresholdProb binomTailGe
  -- Partition `s : Fin R → Bool` by `k = countTrue s ∈ range (R + 1)`
  have hterm : ∀ s : Fin R → Bool,
      (∏ j : Fin R, if s j then p else 1 - p) = p ^ (countTrue s) * (1 - p) ^ (R - countTrue s) := by
    intro s
    let T := Finset.univ.filter fun j : Fin R => s j = true
    have hsplit : (∏ j : Fin R, if s j then p else 1 - p) =
        (∏ j ∈ T, if s j then p else 1 - p) * (∏ j ∈ Tᶜ, if s j then p else 1 - p) :=
      (Finset.prod_mul_prod_compl T _).symm
    rw [hsplit]
    have h1 : (∏ j ∈ T, if s j then p else 1 - p) = p ^ T.card := by
      calc (∏ j ∈ T, if s j then p else 1 - p)
          = ∏ _j ∈ T, p := Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        _ = p ^ T.card := Finset.prod_const p
    have h2 : (∏ j ∈ Tᶜ, if s j then p else 1 - p) = (1 - p) ^ (R - T.card) := by
      have hcard : Tᶜ.card = R - T.card := by
        rw [Finset.card_compl, Fintype.card_fin]
      calc (∏ j ∈ Tᶜ, if s j then p else 1 - p)
          = ∏ _j ∈ Tᶜ, (1 - p) := Finset.prod_congr rfl fun j hj => by
              have hnot : s j ≠ true := by
                intro ht; exact (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht⟩)
              simp [hnot]
        _ = (1 - p) ^ Tᶜ.card := Finset.prod_const (1 - p)
        _ = (1 - p) ^ (R - T.card) := by rw [hcard]
    rw [h1, h2]; rfl
  simp_rw [hterm]
  have hfiber : ∀ k ∈ Finset.range (R + 1),
      (Finset.univ.filter fun s : Fin R → Bool => countTrue s = k).card = Nat.choose R k := by
    intro k _
    let e : (Fin R → Bool) ≃ Finset (Fin R) :=
      { toFun := fun s => Finset.univ.filter fun j => s j = true
        invFun := fun S j => decide (j ∈ S)
        left_inv := fun s => by funext j; simp
        right_inv := fun S => by ext j; simp }
    have hcard : (Finset.univ.filter fun s : Fin R → Bool => countTrue s = k).card =
        ((Finset.univ : Finset (Fin R)).powersetCard k).card := by
      apply Finset.card_bij (fun s _ => e s)
      · intro s hs
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hs).2⟩
      · intro s₁ _ s₂ _ h; exact e.injective h
      · intro S hS
        refine ⟨e.symm S, ?_, e.apply_symm_apply S⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        change (e (e.symm S)).card = k
        rw [e.apply_symm_apply]
        exact (Finset.mem_powersetCard.mp hS).2
    rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hgroup : (∑ s : Fin R → Bool,
        if thresh ≤ countTrue s then p ^ countTrue s * (1 - p) ^ (R - countTrue s) else 0) =
      ∑ k ∈ Finset.range (R + 1),
        ∑ s ∈ Finset.univ.filter (fun s : Fin R → Bool => countTrue s = k),
          if thresh ≤ countTrue s then p ^ countTrue s * (1 - p) ^ (R - countTrue s) else 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Fin R → Bool => countTrue s)
      (t := Finset.range (R + 1))]
    intro s _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))
  rw [hgroup]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hcast : ((thresh : ℝ) ≤ (k : ℝ)) ↔ (thresh ≤ k) := Nat.cast_le
  by_cases htk : thresh ≤ k
  · rw [if_pos (hcast.mpr htk)]
    have hsum : (∑ s ∈ Finset.univ.filter (fun s : Fin R → Bool => countTrue s = k),
        if thresh ≤ countTrue s then p ^ countTrue s * (1 - p) ^ (R - countTrue s) else 0) =
        ∑ _s ∈ Finset.univ.filter (fun s : Fin R → Bool => countTrue s = k),
          p ^ k * (1 - p) ^ (R - k) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [(Finset.mem_filter.mp hs).2, if_pos htk]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, hfiber k hk]
    unfold binomPMF; ring
  · rw [if_neg (mt hcast.mp htk)]
    apply Finset.sum_eq_zero; intro s hs
    rw [(Finset.mem_filter.mp hs).2, if_neg htk]

/-- Exact spectral diagonalization of `(thresholdVerifierG2 V R thresh).acceptanceOperator`
    in the `R`-fold tensor eigenbasis of `V.acceptanceOperator`! -/
theorem thresholdVerifierG2_spectral (V : Verifier gatesG2) (R thresh : ℕ) :
    let hE := acceptanceOperator_isHermitian V
    let U : Matrix V.Proof V.Proof ℂ := (hE.eigenvectorUnitary : Matrix V.Proof V.Proof ℂ)
    let UR : Matrix (Basis (majProofCount V R)) (Basis (majProofCount V R)) ℂ :=
      (piMatrix (fun _ : Fin R => U)).submatrix (majProofEquiv V R) (majProofEquiv V R)
    let diagR : Basis (majProofCount V R) → ℝ :=
      fun p => thresholdProb R thresh (fun j => hE.eigenvalues (majProofEquiv V R p j))
    UR ∈ Matrix.unitaryGroup (Basis (majProofCount V R)) ℂ ∧
    (show Matrix (Basis (majProofCount V R)) (Basis (majProofCount V R)) ℂ from
      (thresholdVerifierG2 V R thresh).acceptanceOperator) =
      UR * Matrix.diagonal (fun p => (diagR p : ℂ)) * URᴴ := by
  intro hE U UR diagR
  have hU_mem : U ∈ Matrix.unitaryGroup V.Proof ℂ := hE.eigenvectorUnitary.2
  have hUR_mem : UR ∈ Matrix.unitaryGroup (Basis (majProofCount V R)) ℂ :=
    submatrix_unitary (majProofEquiv V R) _ (piMatrix_unitary _ fun _ => hU_mem)
  refine ⟨hUR_mem, ?_⟩
  have hU_mul : U * Uᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hU_mem
    simpa [Matrix.star_eq_conjTranspose] using h
  have hSpecE : V.acceptanceOperator = U * Matrix.diagonal (fun i => (hE.eigenvalues i : ℂ)) * Uᴴ := by
    have hs := hE.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hs
  have hSpec1mE : 1 - V.acceptanceOperator =
      U * Matrix.diagonal (fun i => ((1 - hE.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    have h1 : (1 : Matrix V.Proof V.Proof ℂ) = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hU_mul]
    calc 1 - V.acceptanceOperator
        = U * Matrix.diagonal (fun _ => (1 : ℂ)) * Uᴴ -
            U * Matrix.diagonal (fun i => (hE.eigenvalues i : ℂ)) * Uᴴ := by rw [h1, ← hSpecE]
      _ = U * (Matrix.diagonal (fun _ => (1 : ℂ)) - Matrix.diagonal (fun i => (hE.eigenvalues i : ℂ))) * Uᴴ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = U * Matrix.diagonal (fun i => ((1 - hE.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
          congr 2; ext i j; by_cases h : i = j <;> simp [h]
  change (thresholdVerifierG2 V R thresh).acceptanceOperator = _
  rw [thresholdVerifierG2_acceptanceOperator]
  have hTerm : ∀ s : Fin R → Bool,
      piMatrix (fun j : Fin R => if s j then V.acceptanceOperator else 1 - V.acceptanceOperator) =
        piMatrix (fun _ : Fin R => U) *
          Matrix.diagonal (fun f : Fin R → V.Proof =>
            ∏ j : Fin R, ((if s j then hE.eigenvalues (f j) else 1 - hE.eigenvalues (f j) : ℝ) : ℂ)) *
          (piMatrix (fun _ : Fin R => U))ᴴ := by
    intro s
    have hdiag : Matrix.diagonal (fun f : Fin R → V.Proof =>
        ∏ j : Fin R, ((if s j then hE.eigenvalues (f j) else 1 - hE.eigenvalues (f j) : ℝ) : ℂ)) =
        piMatrix (fun j : Fin R => Matrix.diagonal fun i : V.Proof =>
          ((if s j then hE.eigenvalues i else 1 - hE.eigenvalues i : ℝ) : ℂ)) :=
      (piMatrix_diagonal (fun j i =>
        ((if s j then hE.eigenvalues i else 1 - hE.eigenvalues i : ℝ) : ℂ))).symm
    rw [hdiag, piMatrix_conjTranspose, piMatrix_mul, piMatrix_mul]
    congr 1; funext j
    cases s j
    · simpa using hSpec1mE
    · simpa using hSpecE
  have hSum : (∑ s : Fin R → Bool, if thresh ≤ countTrue s then
        piMatrix (fun j : Fin R => if s j then V.acceptanceOperator else 1 - V.acceptanceOperator)
      else 0) =
      piMatrix (fun _ : Fin R => U) *
        Matrix.diagonal (fun f : Fin R → V.Proof =>
          ((thresholdProb R thresh (fun j => hE.eigenvalues (f j)) : ℝ) : ℂ)) *
        (piMatrix (fun _ : Fin R => U))ᴴ := by
    have h1 : (∑ s : Fin R → Bool, if thresh ≤ countTrue s then
          piMatrix (fun j : Fin R => if s j then V.acceptanceOperator else 1 - V.acceptanceOperator)
        else 0) =
        piMatrix (fun _ : Fin R => U) *
          (∑ s : Fin R → Bool, if thresh ≤ countTrue s then
            Matrix.diagonal (fun f : Fin R → V.Proof =>
              ∏ j : Fin R, ((if s j then hE.eigenvalues (f j) else 1 - hE.eigenvalues (f j) : ℝ) : ℂ))
          else 0) *
          (piMatrix (fun _ : Fin R => U))ᴴ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases ht : thresh ≤ countTrue s
      · rw [if_pos ht, if_pos ht, hTerm s]
      · rw [if_neg ht, if_neg ht, Matrix.mul_zero, Matrix.zero_mul]
    rw [h1]
    congr 2
    ext f g
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, thresholdProb, Complex.ofReal_sum]
    by_cases hfg : f = g
    · subst hfg
      rw [if_pos rfl]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases ht : thresh ≤ countTrue s
      · rw [if_pos ht, if_pos ht, Matrix.diagonal_apply_eq, Complex.ofReal_prod]
      · rw [if_neg ht, if_neg ht]; rfl
    · rw [if_neg hfg]
      apply Finset.sum_eq_zero; intro s _
      by_cases ht : thresh ≤ countTrue s
      · rw [if_pos ht, Matrix.diagonal_apply_ne _ hfg]
      · rw [if_neg ht]; rfl
  rw [hSum]
  have hdiagSub : Matrix.diagonal (fun p => (diagR p : ℂ)) =
      (Matrix.diagonal (fun f : Fin R → V.Proof =>
        ((thresholdProb R thresh (fun j => hE.eigenvalues (f j)) : ℝ) : ℂ))).submatrix
        (majProofEquiv V R) (majProofEquiv V R) := by
    ext p' p
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Equiv.apply_eq_iff_eq, diagR]
  rw [hdiagSub]
  simp only [UR, Matrix.conjTranspose_submatrix]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- Completeness of `thresholdVerifierG2 V R thresh`: if `V` accepts some proof with prob `≥ c`,
    then `thresholdVerifierG2 V R thresh` accepts some proof with prob `≥ Pr[Bin(R, c) ≥ thresh]`. -/
theorem thresholdVerifierG2_acceptsSomeProof (V : Verifier gatesG2) (R thresh : ℕ) {c : ℝ}
    (hc0 : 0 ≤ c) (hV : V.AcceptsSomeProof c) :
    (thresholdVerifierG2 V R thresh).AcceptsSomeProof (binomTailGe R c (thresh : ℝ)) := by
  rw [acceptsSomeProof_iff_exists_eigval] at hV
  obtain ⟨i₀, hi₀⟩ := hV
  obtain ⟨hUR, hSpec⟩ := thresholdVerifierG2_spectral V R thresh
  set hE := acceptanceOperator_isHermitian V
  set UR : Matrix (Basis (majProofCount V R)) (Basis (majProofCount V R)) ℂ :=
    (piMatrix (fun _ : Fin R => (hE.eigenvectorUnitary : Matrix V.Proof V.Proof ℂ))).submatrix
      (majProofEquiv V R) (majProofEquiv V R)
  set diagR : Basis (majProofCount V R) → ℝ :=
    fun p => thresholdProb R thresh (fun j => hE.eigenvalues (majProofEquiv V R p j))
  let p₀ : Basis (majProofCount V R) := (majProofEquiv V R).symm (fun _ => i₀)
  let ψ : Basis (majProofCount V R) → ℂ := fun p => UR p p₀
  have hUR' : URᴴ * UR = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hUR
    simpa [Matrix.star_eq_conjTranspose] using h
  have hnorm : ∑ p : Basis (majProofCount V R), ‖ψ p‖ ^ 2 = 1 := by
    have h1 := congrFun (congrFun hUR' p₀) p₀
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h1
    have hsum : (∑ p, star (UR p p₀) * UR p p₀) = ((∑ p, ‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hsum] at h1
    exact Complex.ofReal_injective (by simpa using h1)
  have hray : star ψ ⬝ᵥ
      ((show Matrix (Basis (majProofCount V R)) (Basis (majProofCount V R)) ℂ from
          (thresholdVerifierG2 V R thresh).acceptanceOperator) *ᵥ ψ) = (diagR p₀ : ℂ) := by
    rw [hSpec]
    have hmul1 : URᴴ *ᵥ ψ = Pi.single (M := fun _ => ℂ) p₀ (1 : ℂ) := by
      funext q
      have h1 := congrFun (congrFun hUR' q) p₀
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
      change ∑ p, star (UR p q) * UR p p₀ = Pi.single (M := fun _ => ℂ) p₀ 1 q
      rw [h1]
      by_cases h : q = p₀ <;> simp [Pi.single_apply, h]
    have hmul2 : Matrix.diagonal (fun p => (diagR p : ℂ)) *ᵥ (URᴴ *ᵥ ψ) =
        Pi.single (M := fun _ => ℂ) p₀ (diagR p₀ : ℂ) := by
      rw [hmul1]
      funext q
      by_cases h : q = p₀ <;> simp [Matrix.mulVec_diagonal, Pi.single_apply, h]
    have hmul3 : (UR * Matrix.diagonal (fun p => (diagR p : ℂ)) * URᴴ) *ᵥ ψ =
        (diagR p₀ : ℂ) • ψ := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmul2]
      funext q
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, ψ, mul_comm]
    rw [hmul3, dotProduct_smul, smul_eq_mul]
    have hdot : star ψ ⬝ᵥ ψ = 1 := by
      simp only [dotProduct, Pi.star_apply]
      have hsum : (∑ p, star (ψ p) * ψ p) = ((∑ p, ‖ψ p‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hsum, hnorm, Complex.ofReal_one]
    rw [hdot, mul_one]
  rw [acceptsSomeProof_iff_rayleigh]
  refine ⟨ψ, hnorm, ?_⟩
  change binomTailGe R c (thresh : ℝ) ≤ (star ψ ⬝ᵥ
      ((show Matrix (Basis (majProofCount V R)) (Basis (majProofCount V R)) ℂ from
          (thresholdVerifierG2 V R thresh).acceptanceOperator) *ᵥ ψ)).re
  rw [hray, Complex.ofReal_re]
  have hdiag : diagR p₀ = thresholdProb R thresh (fun _ => hE.eigenvalues i₀) := by
    simp [diagR, p₀]
  rw [hdiag, ← thresholdProb_const_eq_binomTailGe]
  exact thresholdProb_mono (fun _ => hc0) (fun _ => acceptanceOperator_eigval_le_one V i₀) (fun _ => hi₀)

/-- Soundness of `thresholdVerifierG2 V R thresh`: if `V` accepts every proof with prob `≤ s`,
    then `thresholdVerifierG2 V R thresh` accepts every proof with prob `≤ Pr[Bin(R, s) ≥ thresh]`
    (ZERO entanglement gap!). -/
theorem thresholdVerifierG2_acceptsAllAtMost (V : Verifier gatesG2) (R thresh : ℕ) {s : ℝ}
    (hs1 : s ≤ 1) (hV : V.AcceptsAllProofsAtMost s) :
    (thresholdVerifierG2 V R thresh).AcceptsAllProofsAtMost (binomTailGe R s (thresh : ℝ)) := by
  rw [acceptsAllProofsAtMost_iff_forall_eigval] at hV
  obtain ⟨hUR, hSpec⟩ := thresholdVerifierG2_spectral V R thresh
  set hE := acceptanceOperator_isHermitian V
  set UR : Matrix (Basis (majProofCount V R)) (Basis (majProofCount V R)) ℂ :=
    (piMatrix (fun _ : Fin R => (hE.eigenvectorUnitary : Matrix V.Proof V.Proof ℂ))).submatrix
      (majProofEquiv V R) (majProofEquiv V R)
  set diagR : Basis (majProofCount V R) → ℝ :=
    fun p => thresholdProb R thresh (fun j => hE.eigenvalues (majProofEquiv V R p j))
  have hUR' : UR * URᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hUR
    simpa [Matrix.star_eq_conjTranspose] using h
  rw [acceptsAllProofsAtMost_iff_rayleigh]
  intro φ hφ_norm
  change Basis (majProofCount V R) → ℂ at φ
  let v : Basis (majProofCount V R) → ℂ := URᴴ *ᵥ φ
  have hv_norm : ∑ p : Basis (majProofCount V R), ‖v p‖ ^ 2 = 1 := by
    have hdot : star v ⬝ᵥ v = star φ ⬝ᵥ φ := by
      have h1 : star v = star φ ᵥ* UR := by
        dsimp only [v]; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [h1, ← Matrix.dotProduct_mulVec]
      change star φ ⬝ᵥ (UR *ᵥ (URᴴ *ᵥ φ)) = star φ ⬝ᵥ φ
      rw [Matrix.mulVec_mulVec, hUR', Matrix.one_mulVec]
    have hsum : ∀ u : Basis (majProofCount V R) → ℂ,
        star u ⬝ᵥ u = ((∑ p, ‖u p‖ ^ 2 : ℝ) : ℂ) := fun u => by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hsum v, hsum φ] at hdot
    have hφ_norm' : ∑ p : Basis (majProofCount V R), ‖φ p‖ ^ 2 = 1 := hφ_norm
    rw [hφ_norm'] at hdot
    exact Complex.ofReal_injective hdot
  have hray : (star φ ⬝ᵥ ((show Matrix (Basis (majProofCount V R)) (Basis (majProofCount V R)) ℂ from
      (thresholdVerifierG2 V R thresh).acceptanceOperator) *ᵥ φ)).re =
      ∑ p, ‖v p‖ ^ 2 * diagR p := by
    rw [hSpec]
    have hC : star φ ⬝ᵥ ((UR * Matrix.diagonal (fun p => (diagR p : ℂ)) * URᴴ) *ᵥ φ) =
        star v ⬝ᵥ (Matrix.diagonal (fun p => (diagR p : ℂ)) *ᵥ v) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change star φ ⬝ᵥ (UR *ᵥ (Matrix.diagonal (fun p => (diagR p : ℂ)) *ᵥ v)) = _
      rw [Matrix.dotProduct_mulVec]
      have hv_star : star v = star φ ᵥ* UR := by
        dsimp only [v]; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [hv_star]
    rw [hC]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 : star (v p) * ((diagR p : ℂ) * v p) = ((‖v p‖ ^ 2 * diagR p : ℝ) : ℂ) := by
      have hc : star (v p) * v p = ((‖v p‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      calc star (v p) * ((diagR p : ℂ) * v p) = (star (v p) * v p) * (diagR p : ℂ) := by ring
        _ = ((‖v p‖ ^ 2 : ℝ) : ℂ) * (diagR p : ℂ) := by rw [hc]
        _ = ((‖v p‖ ^ 2 * diagR p : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.ofReal_re]
  change (star φ ⬝ᵥ ((show Matrix (Basis (majProofCount V R)) (Basis (majProofCount V R)) ℂ from
      (thresholdVerifierG2 V R thresh).acceptanceOperator) *ᵥ φ)).re ≤ binomTailGe R s (thresh : ℝ)
  rw [hray]
  calc ∑ p, ‖v p‖ ^ 2 * diagR p
      ≤ ∑ p, ‖v p‖ ^ 2 * binomTailGe R s (thresh : ℝ) := by
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← thresholdProb_const_eq_binomTailGe]
        exact thresholdProb_mono
          (fun j => acceptanceOperator_eigval_nonneg V _)
          (fun _ => hs1)
          (fun j => hV _)
    _ = (∑ p, ‖v p‖ ^ 2) * binomTailGe R s (thresh : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = binomTailGe R s (thresh : ℝ) := by rw [hv_norm, one_mul]

/-- Helper: `binomTailGe R p (Nat.ceil θ : ℝ) = binomTailGe R p θ` for any `θ ≥ 0`. -/
lemma binomTailGe_natCeil (R : ℕ) (p θ : ℝ) :
    binomTailGe R p ((Nat.ceil θ : ℕ) : ℝ) = binomTailGe R p θ := by
  unfold binomTailGe
  congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, hle⟩
    refine ⟨hj, le_trans (Nat.le_ceil θ) hle⟩
  · rintro ⟨hj, hle⟩
    refine ⟨hj, Nat.cast_le.mpr (Nat.ceil_le.mpr hle)⟩

lemma binomTailGe_anti_thresh {R : ℕ} {p θ₁ θ₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : θ₁ ≤ θ₂) :
    binomTailGe R p θ₂ ≤ binomTailGe R p θ₁ := by
  unfold binomTailGe
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => binomPMF_nonneg hp0 hp1 j)
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, le_trans hθ hj.2⟩

/-- **General KSV Polynomial-Repetition Threshold Amplification Theorem**:
    For ANY `0 ≤ s < c ≤ 1`, target error `δ > 0`, and `R ≥ ⌈1 / (δ * (c - s)²)⌉₊`,
    setting `thresh := ⌈(R : ℝ) * (c + s) / 2⌉₊`:
    - `V.AcceptsSomeProof c → (thresholdVerifierG2 V R thresh).AcceptsSomeProof (1 - δ)`
    - `V.AcceptsAllProofsAtMost s → (thresholdVerifierG2 V R thresh).AcceptsAllProofsAtMost δ`. -/
theorem thresholdVerifierG2_amplification (V : Verifier gatesG2) {c s δ : ℝ} {R : ℕ}
    (hs0 : 0 ≤ s) (hsc : s < c) (hc1 : c ≤ 1) (hδ : 0 < δ)
    (hR : Nat.ceil (1 / (δ * (c - s) ^ 2)) ≤ R) :
    let thresh := Nat.ceil ((R : ℝ) * (c + s) / 2)
    (V.AcceptsSomeProof c → (thresholdVerifierG2 V R thresh).AcceptsSomeProof (1 - δ)) ∧
    (V.AcceptsAllProofsAtMost s → (thresholdVerifierG2 V R thresh).AcceptsAllProofsAtMost δ) := by
  have hR_real : 1 / (δ * (c - s) ^ 2) ≤ (R : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hR)
  have hksv := ksv_majority_amplification hs0 hsc hc1 hδ hR_real
  dsimp only at hksv ⊢
  refine ⟨fun hV => ?_, fun hV => ?_⟩
  · have h1 := thresholdVerifierG2_acceptsSomeProof V R (Nat.ceil ((R : ℝ) * (c + s) / 2))
      (le_trans hs0 hsc.le) hV
    rw [binomTailGe_natCeil] at h1
    rcases h1 with ⟨ρ, hρ, hc'⟩
    exact ⟨ρ, hρ, le_trans (hksv.1 c le_rfl hc1) hc'⟩
  · have h1 := thresholdVerifierG2_acceptsAllAtMost V R (Nat.ceil ((R : ℝ) * (c + s) / 2))
      (le_trans hsc.le hc1) hV
    rw [binomTailGe_natCeil] at h1
    intro ρ hρ
    exact le_trans (h1 ρ hρ) (hksv.2 s hs0 le_rfl)

/-- **General Parallel Majority Amplification (`NO` Soundness, any `R ≥ ⌈4 / γ²⌉₊`)**:
    If `V.AcceptsAllProofsAtMost (1/2 - γ)` with `0 < γ ≤ 1/2` and `R ≥ ⌈4 / γ²⌉₊`,
    then `(majorityVerifierG2 V R).AcceptsAllProofsAtMost (1/3)`. -/
theorem majorityVerifierG2_acceptsAllAtMost (V : Verifier gatesG2) {γ : ℝ} {R : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hR : Nat.ceil (4 / γ ^ 2) ≤ R)
    (hV : V.AcceptsAllProofsAtMost (1 / 2 - γ)) :
    (majorityVerifierG2 V R).AcceptsAllProofsAtMost (1 / 3) := by
  have hs0 : (0 : ℝ) ≤ 1 / 2 - γ := by linarith
  have hs1 : (1 / 2 - γ : ℝ) ≤ 1 := by linarith
  have hR_real : 4 / γ ^ 2 ≤ (R : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hR)
  have hR_ksv : 1 / ((1 / 3 : ℝ) * ((1 / 2 + γ) - (1 / 2 - γ)) ^ 2) ≤ (R : ℝ) := by
    have hsimp : 1 / ((1 / 3 : ℝ) * ((1 / 2 + γ) - (1 / 2 - γ)) ^ 2) = 3 / (4 * γ ^ 2) := by
      field_simp [hγ0.ne']; ring
    rw [hsimp]
    have : 3 / (4 * γ ^ 2) ≤ 4 / γ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos hγ0]
    linarith
  have hksv := ksv_majority_amplification hs0 (by linarith : (1 / 2 - γ : ℝ) < 1 / 2 + γ)
    (by linarith : (1 / 2 + γ : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 3) hR_ksv
  have h1 := thresholdVerifierG2_acceptsAllAtMost V R (R / 2 + 1) hs1 hV
  have hthresh : (R : ℝ) * ((1 / 2 + γ) + (1 / 2 - γ)) / 2 ≤ ((R / 2 + 1 : ℕ) : ℝ) := by
    have hnat : R < 2 * (R / 2 + 1) := by omega
    have hreal : (R : ℝ) < (2 * (R / 2 + 1) : ℕ) := Nat.cast_lt.mpr hnat
    push_cast at hreal ⊢
    linarith
  have hmono := binomTailGe_anti_thresh (R := R) hs0 hs1 hthresh
  intro ρ hρ
  exact le_trans (h1 ρ hρ) (le_trans hmono (hksv.2 _ hs0 le_rfl))

/-- **General Parallel Majority Amplification (`YES` Completeness, odd `R ≥ ⌈4 / γ²⌉₊`)**:
    If `V.AcceptsSomeProof (1/2 + γ)` with `0 < γ ≤ 1/2`, `Odd R`, and `R ≥ ⌈4 / γ²⌉₊`,
    then `(majorityVerifierG2 V R).AcceptsSomeProof (2/3)`. -/
theorem majorityVerifierG2_acceptsSomeProof_odd (V : Verifier gatesG2) {γ : ℝ} {R : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hOdd : Odd R) (hR : Nat.ceil (4 / γ ^ 2) ≤ R)
    (hV : V.AcceptsSomeProof (1 / 2 + γ)) :
    (majorityVerifierG2 V R).AcceptsSomeProof (2 / 3) := by
  obtain ⟨k, rfl⟩ := hOdd
  have hs0 : (0 : ℝ) ≤ 1 / 2 - γ := by linarith
  have hc0 : (0 : ℝ) ≤ 1 / 2 + γ := by linarith
  have hc1 : (1 / 2 + γ : ℝ) ≤ 1 := by linarith
  have hR_real : 4 / γ ^ 2 ≤ ((2 * k + 1 : ℕ) : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hR)
  have hR_ksv : 1 / ((1 / 3 : ℝ) * ((1 / 2 + γ) - (1 / 2 - γ)) ^ 2) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
    have hsimp : 1 / ((1 / 3 : ℝ) * ((1 / 2 + γ) - (1 / 2 - γ)) ^ 2) = 3 / (4 * γ ^ 2) := by
      field_simp [hγ0.ne']; ring
    rw [hsimp]
    have : 3 / (4 * γ ^ 2) ≤ 4 / γ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos hγ0]
    linarith
  have hksv := ksv_majority_amplification hs0 (by linarith : (1 / 2 - γ : ℝ) < 1 / 2 + γ)
    hc1 (by norm_num : (0 : ℝ) < 1 / 3) hR_ksv
  have h1 := thresholdVerifierG2_acceptsSomeProof V (2 * k + 1) ((2 * k + 1) / 2 + 1) hc0 hV
  have hceil : Nat.ceil (((2 * k + 1 : ℕ) : ℝ) * ((1 / 2 + γ) + (1 / 2 - γ)) / 2) =
      (2 * k + 1) / 2 + 1 := by
    have hdiv : (2 * k + 1) / 2 + 1 = k + 1 := by omega
    rw [hdiv, Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
    push_cast
    constructor <;> linarith
  have hbinom : binomTailGe (2 * k + 1) (1 / 2 + γ) (((2 * k + 1) / 2 + 1 : ℕ) : ℝ) =
      binomTailGe (2 * k + 1) (1 / 2 + γ)
        (((2 * k + 1 : ℕ) : ℝ) * ((1 / 2 + γ) + (1 / 2 - γ)) / 2) := by
    rw [← hceil, binomTailGe_natCeil]
  rw [hbinom] at h1
  unfold majorityVerifierG2
  rcases h1 with ⟨ρ, hρ, hge⟩
  exact ⟨ρ, hρ, le_trans (by linarith [hksv.1 _ le_rfl hc1]) hge⟩

/-- **General Parallel Majority Amplification (`YES` Completeness, arbitrary `R ≥ ⌈16 / γ²⌉₊`)**:
    Works for BOTH even and odd `R`! -/
theorem majorityVerifierG2_acceptsSomeProof (V : Verifier gatesG2) {γ : ℝ} {R : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hR : Nat.ceil (16 / γ ^ 2) ≤ R)
    (hV : V.AcceptsSomeProof (1 / 2 + γ)) :
    (majorityVerifierG2 V R).AcceptsSomeProof (2 / 3) := by
  have hc0 : (0 : ℝ) ≤ 1 / 2 + γ := by linarith
  have hc1 : (1 / 2 + γ : ℝ) ≤ 1 := by linarith
  have hR_real : 16 / γ ^ 2 ≤ (R : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hR)
  have hR_pos : (0 : ℝ) < (R : ℝ) := lt_of_lt_of_le (by positivity) hR_real
  -- `R / 2 + 1 ≤ R * (1/2 + γ / 2) = R * (c - γ / 2)` because `1 ≤ R * γ / 2`!
  have hRγ : 2 ≤ (R : ℝ) * γ := by
    have h1 : 16 ≤ (R : ℝ) * γ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hγ0)).mp hR_real
    nlinarith
  have hthresh : ((R / 2 + 1 : ℕ) : ℝ) ≤ (R : ℝ) * ((1 / 2 + γ) - γ / 2) := by
    have hdiv : ((R / 2 : ℕ) : ℝ) ≤ (R : ℝ) / 2 := by
      have : 2 * (R / 2) ≤ R := Nat.mul_div_le R 2
      have hcast : ((2 * (R / 2) : ℕ) : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr this
      push_cast at hcast; linarith
    push_cast; linarith
  have hlow := binomial_lower_tail_le hc0 hc1
    (show ((R / 2 + 1 : ℕ) : ℝ) < (R : ℝ) * (1 / 2 + γ) by nlinarith)
  have hgap : (R : ℝ) * (γ / 2) ≤ (R : ℝ) * (1 / 2 + γ) - ((R / 2 + 1 : ℕ) : ℝ) := by linarith
  have hdiff_pos : 0 < (R : ℝ) * (1 / 2 + γ) - ((R / 2 + 1 : ℕ) : ℝ) := by nlinarith
  have hsq : ((R : ℝ) * (γ / 2)) ^ 2 ≤ ((R : ℝ) * (1 / 2 + γ) - ((R / 2 + 1 : ℕ) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hgap 2
  have hbound : (R : ℝ) / (4 * ((R : ℝ) * (1 / 2 + γ) - ((R / 2 + 1 : ℕ) : ℝ)) ^ 2) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : 16 ≤ (R : ℝ) * γ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hγ0)).mp hR_real
    have h2 : (R : ℝ) ^ 2 * γ ^ 2 / 4 = ((R : ℝ) * (γ / 2)) ^ 2 := by ring
    nlinarith
  have h1 := thresholdVerifierG2_acceptsSomeProof V R (R / 2 + 1) hc0 hV
  unfold majorityVerifierG2
  rcases h1 with ⟨ρ, hρ, hge⟩
  exact ⟨ρ, hρ, by linarith⟩

/-- Compiled `gatesHT` and `gatesHP` majority amplification corollaries! -/
theorem majorityVerifierHT_acceptsAllAtMost (V : Verifier gatesG2) {γ : ℝ} {R : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hR : Nat.ceil (4 / γ ^ 2) ≤ R)
    (hV : V.AcceptsAllProofsAtMost (1 / 2 - γ)) :
    (majorityVerifierHT V R).AcceptsAllProofsAtMost (1 / 3) :=
  (htCompileVerifier_acceptsAllAtMost _ _).mpr
    (majorityVerifierG2_acceptsAllAtMost V hγ0 hγ1 hR hV)

theorem majorityVerifierHT_acceptsSomeProof (V : Verifier gatesG2) {γ : ℝ} {R : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hR : Nat.ceil (16 / γ ^ 2) ≤ R)
    (hV : V.AcceptsSomeProof (1 / 2 + γ)) :
    (majorityVerifierHT V R).AcceptsSomeProof (2 / 3) :=
  (htCompileVerifier_acceptsSomeProof _ _).mpr
    (majorityVerifierG2_acceptsSomeProof V hγ0 hγ1 hR hV)

theorem majorityVerifierHP_acceptsAllAtMost (V : Verifier gatesG2) {γ : ℝ} {R : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hR : Nat.ceil (4 / γ ^ 2) ≤ R)
    (hV : V.AcceptsAllProofsAtMost (1 / 2 - γ)) :
    (majorityVerifierHP V R).AcceptsAllProofsAtMost (1 / 3) :=
  (reverseCompileVerifier_acceptsAllAtMost _ _).mpr
    (majorityVerifierHT_acceptsAllAtMost V hγ0 hγ1 hR hV)

theorem majorityVerifierHP_acceptsSomeProof (V : Verifier gatesG2) {γ : ℝ} {R : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) (hR : Nat.ceil (16 / γ ^ 2) ≤ R)
    (hV : V.AcceptsSomeProof (1 / 2 + γ)) :
    (majorityVerifierHP V R).AcceptsSomeProof (2 / 3) :=
  (reverseCompileVerifier_acceptsSomeProof _ _).mpr
    (majorityVerifierHT_acceptsSomeProof V hγ0 hγ1 hR hV)

/-- **Exponential Chernoff–Hoeffding Threshold Amplification**:
    For ANY `0 ≤ s < c ≤ 1`, target error `δ ∈ (0, 1]`, and `R ≥ ⌈(32 / (c - s)²) * log(1 / δ)⌉₊`:
    - `V.AcceptsSomeProof c → (thresholdVerifierG2 V R thresh).AcceptsSomeProof (1 - δ)`
    - `V.AcceptsAllProofsAtMost s → (thresholdVerifierG2 V R thresh).AcceptsAllProofsAtMost δ`. -/
theorem thresholdVerifierG2_exp_amplification (V : Verifier gatesG2) {c s δ : ℝ} {R : ℕ}
    (hs0 : 0 ≤ s) (hsc : s < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ)
    (hR : (32 / (c - s) ^ 2) * Real.log (1 / δ) ≤ (R : ℝ)) :
    let thresh := Nat.ceil ((R : ℝ) * (c + s) / 2)
    (V.AcceptsSomeProof c → (thresholdVerifierG2 V R thresh).AcceptsSomeProof (1 - δ)) ∧
    (V.AcceptsAllProofsAtMost s → (thresholdVerifierG2 V R thresh).AcceptsAllProofsAtMost δ) := by
  have hexp := ksv_exponential_amplification hs0 hsc hc1 hδ0 hR
  dsimp only at hexp ⊢
  refine ⟨fun hV => ?_, fun hV => ?_⟩
  · have h1 := thresholdVerifierG2_acceptsSomeProof V R (Nat.ceil ((R : ℝ) * (c + s) / 2))
      (le_trans hs0 hsc.le) hV
    rw [binomTailGe_natCeil] at h1
    rcases h1 with ⟨ρ, hρ, hc'⟩
    exact ⟨ρ, hρ, le_trans (hexp.1 c le_rfl hc1) hc'⟩
  · have h1 := thresholdVerifierG2_acceptsAllAtMost V R (Nat.ceil ((R : ℝ) * (c + s) / 2))
      (le_trans hsc.le hc1) hV
    rw [binomTailGe_natCeil] at h1
    intro ρ hρ
    exact le_trans (h1 ρ hρ) (hexp.2 s hs0 le_rfl)

end MajorityAmplification

/-! ## Section 4: Polynomial-Time TM2 Uniformity & Gate-Set Independence -/

section TM2Uniformity

open Turing StateTransition

/-- Any boolean-stack `FinTM2` that computes `code V.encode` on every valid `V : Verifier G`
    in polynomial time certifies `UniformOnVerifierCodes G code` via `BinaryComposition`. -/
theorem uniformOnVerifierCodes_of_bool_tm {G : GateSet} {code : Str → Str}
    (T : FinTM2) (e0 : T.Γ T.k₀ ≃ Bool) (e1 : T.Γ T.k₁ ≃ Bool) (q : Polynomial ℕ)
    (hrun : ∀ V : Verifier G,
      TM2OutputsInTime T (V.encode.map e0.invFun)
        (some ((code V.encode).map e1.invFun)) (q.eval V.encode.length)) :
    UniformOnVerifierCodes G code := by
  intro gen V hgen hVenc
  refine ⟨BinaryComposition.computableContinuation (Classical.choice hgen) T e0 e1 q (fun s => ?_)⟩
  rw [hVenc s]
  exact hrun (V s)

/-! ### 4.1: Push-Many Statement Helper -/

def pushManyStmt {K Λ σ : Type} {Γ : K → Type} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | a :: s, q => pushManyStmt k s (.push k (fun _ => a) q)

lemma stepAux_pushManyStmt {K Λ σ : Type} {Γ : K → Type} [DecidableEq K] (k : K) (s : List (Γ k))
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (pushManyStmt k s q) v S =
      TM2.stepAux q v (Function.update S k (s ++ S k)) := by
  induction s generalizing q with
  | nil => simp [pushManyStmt]
  | cons a s ih =>
    simp [pushManyStmt, ih, TM2.stepAux, Function.update_idem]

/-! ### 4.2: Uniformity of `ReverseCompiler` (`gatesHT → gatesHP`) -/

namespace ReverseTM

inductive Token where
  | bit : Bool → Token
  | addr : Fin 3 → Token
  | count : Token
  deriving DecidableEq, Fintype

def plan (kind : Bool) : List Token := if kind then
  reverseToffoliTags.flatMap (fun i => [Token.count] ++ (encNat i.gate).map Token.bit ++
    i.wires.map (fun j => Token.addr (if j = 0 then 0 else if j = 1 then 1 else 2)))
  else [.count, .bit false, .addr 0]

lemma plan_bound (kind : Bool) : (plan kind).length < 128 := by cases kind <;> decide

inductive Label where
  | header : Fin 3 → Label
  | discardCount : Label
  | gate : Label
  | read : Bool → Fin 3 → Label
  | emit : Bool → Fin 128 → Label
  | copy : Bool → Fin 128 → Fin 3 → Bool → Label
  | clear : Fin 3 → Label
  | finish : Fin 3 → Label
  deriving DecidableEq, Fintype

def addrKey (j : Fin 3) : Fin 9 := ⟨j.val + 2, by have := j.isLt; omega⟩
def nextRead (kind : Bool) (j : Fin 3) : Label :=
  if kind && decide (j.val < 2) then .read kind (Fin.ofNat 3 (j.val + 1)) else .emit kind 0

def nextEmit (i : Fin 128) : Fin 128 := Fin.ofNat 128 (i.val + 1)

abbrev machine : FinTM2 where
  K := Fin 9
  k₀ := 0
  k₁ := 8
  Γ _ := Bool
  Λ := Label
  main := .header 0
  σ := Option Bool
  initialState := none
  m l := match l with
    | .header j => .peek 0 (fun _ a => a)
      (.pop 0 (fun v _ => v) (.push 1 (fun v => v.getD false)
        (.branch (fun v => v.getD false) (.goto (fun _ => .header j))
          (.goto (fun _ => if j.val < 2 then .header (Fin.ofNat 3 (j.val + 1)) else .discardCount)))))
    | .discardCount => .peek 0 (fun _ a => a)
      (.pop 0 (fun v _ => v) (.branch (fun v => v.getD false)
        (.goto (fun _ => .discardCount)) (.goto (fun _ => .gate))))
    | .gate => .peek 0 (fun _ a => a)
      (.branch Option.isSome
        (.branch (fun v => v.getD false)
          (.pop 0 (fun v _ => v) (.pop 0 (fun v _ => v) (.goto (fun _ => .read true 0))))
          (.pop 0 (fun v _ => v) (.goto (fun _ => .read false 0))))
        (.goto (fun _ => .finish 0)))
    | .read kind j => .peek 0 (fun _ a => a)
      (.pop 0 (fun v _ => v) (.branch (fun v => v.getD false)
        (.push (addrKey j) (fun _ => true) (.goto (fun _ => .read kind j)))
        (.goto (fun _ => nextRead kind j))))
    | .emit kind i => match (plan kind)[i.val]? with
      | none => .load (fun _ => none) (.goto (fun _ => .clear 0))
      | some (.bit b) => .load (fun _ => none) (.push 7 (fun _ => b) (.goto (fun _ => .emit kind (nextEmit i))))
      | some .count => .load (fun _ => none) (.push 6 (fun _ => true) (.goto (fun _ => .emit kind (nextEmit i))))
      | some (.addr j) => .load (fun _ => none) (.goto (fun _ => .copy kind i j false))
    | .copy kind i j false => .peek (addrKey j) (fun _ a => a)
      (.branch Option.isSome
        (.pop (addrKey j) (fun v _ => v) (.push 5 (fun _ => true)
          (.push 7 (fun _ => true) (.goto (fun _ => .copy kind i j false)))))
        (.push 7 (fun _ => false) (.goto (fun _ => .copy kind i j true))))
    | .copy kind i j true => .peek 5 (fun _ a => a)
      (.branch Option.isSome
        (.pop 5 (fun v _ => v) (.push (addrKey j) (fun _ => true)
          (.goto (fun _ => .copy kind i j true))))
        (.goto (fun _ => .emit kind (nextEmit i))))
    | .clear j => .peek (addrKey j) (fun _ a => a)
      (.branch Option.isSome
        (.pop (addrKey j) (fun v _ => v) (.goto (fun _ => .clear j)))
        (.goto (fun _ => if j.val < 2 then .clear (Fin.ofNat 3 (j.val + 1)) else .gate)))
    | .finish j =>
      let key := if j.val = 0 then (7 : Fin 9) else if j.val = 1 then 6 else 1
      .peek key (fun _ a => a)
        (.branch Option.isSome
          (.pop key (fun v _ => v) (.push 8 (fun v => v.getD false) (.goto (fun _ => .finish j))))
          (if j.val = 0 then .push 8 (fun _ => false) (.goto (fun _ => .finish 1))
            else if j.val = 1 then .goto (fun _ => .finish 2)
            else .load (fun _ => none) .halt))

structure Data where
  input : Str := []
  header : Str := []
  wires : Fin 3 → Str := fun _ => []
  tmp : Str := []
  count : Str := []
  body : Str := []
  output : Str := []

def Data.stacks (d : Data) : Fin 9 → Str :=
  ![d.input, d.header, d.wires 0, d.wires 1, d.wires 2, d.tmp, d.count, d.body, d.output]

def cfg (l : Label) (v : Option Bool) (d : Data) : machine.Cfg := ⟨some l, v, d.stacks⟩

lemma read_true_step (kind : Bool) (j : Fin 3) (v : Option Bool) (d : Data) (s : Str) :
    machine.step (cfg (.read kind j) v {d with input := true :: s}) =
      some (cfg (.read kind j) (some true)
        {d with input := s, wires := Function.update d.wires j (true :: d.wires j)}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, addrKey, TM2.stepAux]
  all_goals
    funext k
    fin_cases k <;> simp

lemma read_false_step (kind : Bool) (j : Fin 3) (v : Option Bool) (d : Data) (s : Str) :
    machine.step (cfg (.read kind j) v {d with input := false :: s}) =
      some (cfg (nextRead kind j) (some false) {d with input := s}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, addrKey, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma read_run (kind : Bool) (j : Fin 3) (v : Option Bool) (d : Data) (w : ℕ) (tail : Str) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (some (cfg (.read kind j) v {d with input := encNat w ++ tail})) =
      some (cfg (nextRead kind j) (some false)
        {d with input := tail, wires := Function.update d.wires j (List.replicate w true ++ d.wires j)}) := by
  induction w generalizing v d with
  | zero =>
    simpa [encNat] using read_false_step kind j v d tail
  | succ w ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (machine.step (cfg (.read kind j) v {d with input := true :: (encNat w ++ tail)})) = _
    rw [read_true_step]
    have hrep : List.replicate w true ++ true :: d.wires j =
        List.replicate (w + 1) true ++ d.wires j := by
      rw [List.replicate_add]; simp
    simpa only [Function.update_self, Function.update_idem, hrep] using
      ih (some true) {d with wires := Function.update d.wires j (true :: d.wires j)}

lemma copy_scan_true_step (kind : Bool) (i : Fin 128) (j : Fin 3) (v : Option Bool)
    (d : Data) (s : Str) :
    machine.step (cfg (.copy kind i j false) v
      {d with wires := Function.update d.wires j (true :: s)}) =
      some (cfg (.copy kind i j false) (some true)
        {d with wires := Function.update d.wires j s, tmp := true :: d.tmp, body := true :: d.body}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, addrKey, TM2.stepAux]
  all_goals
    funext k
    fin_cases k <;> simp

lemma copy_scan_nil_step (kind : Bool) (i : Fin 128) (j : Fin 3) (v : Option Bool) (d : Data) :
    machine.step (cfg (.copy kind i j false) v {d with wires := Function.update d.wires j []}) =
      some (cfg (.copy kind i j true) none
        {d with wires := Function.update d.wires j [], body := false :: d.body}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, addrKey, TM2.stepAux]
  all_goals
    funext k
    fin_cases k <;> simp

lemma copy_restore_true_step (kind : Bool) (i : Fin 128) (j : Fin 3) (v : Option Bool)
    (d : Data) (s : Str) :
    machine.step (cfg (.copy kind i j true) v {d with tmp := true :: s}) =
      some (cfg (.copy kind i j true) (some true)
        {d with tmp := s, wires := Function.update d.wires j (true :: d.wires j)}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, addrKey, TM2.stepAux]
  all_goals
    funext k
    fin_cases k <;> simp

lemma copy_restore_nil_step (kind : Bool) (i : Fin 128) (j : Fin 3) (v : Option Bool) (d : Data) :
    machine.step (cfg (.copy kind i j true) v {d with tmp := []}) =
      some (cfg (.emit kind (nextEmit i)) none {d with tmp := []}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, addrKey, TM2.stepAux]

lemma copy_scan_run (kind : Bool) (i : Fin 128) (j : Fin 3) (v : Option Bool)
    (d : Data) (w : ℕ) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (some (cfg (.copy kind i j false) v {d with wires := Function.update d.wires j (List.replicate w true)})) =
      some (cfg (.copy kind i j true) none
        {d with wires := Function.update d.wires j [], tmp := List.replicate w true ++ d.tmp, body := false :: (List.replicate w true ++ d.body)}) := by
  induction w generalizing v d with
  | zero => simpa using copy_scan_nil_step kind i j v d
  | succ w ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (machine.step (cfg (.copy kind i j false) v
        {d with wires := Function.update d.wires j (true :: List.replicate w true)})) = _
    rw [copy_scan_true_step]
    have ht : List.replicate w true ++ true :: d.tmp = List.replicate (w + 1) true ++ d.tmp := by
      rw [List.replicate_add]; simp
    have hb : List.replicate w true ++ true :: d.body = List.replicate (w + 1) true ++ d.body := by
      rw [List.replicate_add]; simp
    simpa only [Function.update_idem, ht, hb] using ih (some true)
      {d with tmp := true :: d.tmp, body := true :: d.body}

lemma copy_restore_run (kind : Bool) (i : Fin 128) (j : Fin 3) (v : Option Bool)
    (d : Data) (w : ℕ) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (some (cfg (.copy kind i j true) v {d with tmp := List.replicate w true})) =
      some (cfg (.emit kind (nextEmit i)) none
        {d with tmp := [], wires := Function.update d.wires j (List.replicate w true ++ d.wires j)}) := by
  induction w generalizing v d with
  | zero => simpa using copy_restore_nil_step kind i j v d
  | succ w ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (machine.step (cfg (.copy kind i j true) v {d with tmp := true :: List.replicate w true})) = _
    rw [copy_restore_true_step]
    have hr : List.replicate w true ++ true :: d.wires j = List.replicate (w + 1) true ++ d.wires j := by
      rw [List.replicate_add]; simp
    simpa only [Function.update_self, Function.update_idem, hr] using ih (some true)
      {d with wires := Function.update d.wires j (true :: d.wires j)}

lemma copy_address_run (kind : Bool) (i : Fin 128) (j : Fin 3) (v : Option Bool)
    (d : Data) (w : ℕ) (hw : d.wires j = List.replicate w true) (htmp : d.tmp = []) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[2 * w + 2]
      (some (cfg (.copy kind i j false) v d)) =
      some (cfg (.emit kind (nextEmit i)) none {d with body := (encNat w).reverse ++ d.body}) := by
  have hd : {d with wires := Function.update d.wires j (List.replicate w true)} = d := by
    rw [← hw, Function.update_eq_self]
  have hs := copy_scan_run kind i j v d w
  rw [hd] at hs
  rw [show 2 * w + 2 = (w + 1) + (w + 1) by omega, Function.iterate_add_apply, hs]
  simp only [htmp, List.append_nil]
  have hr := copy_restore_run kind i j none
    {d with wires := Function.update d.wires j [], body := false :: (List.replicate w true ++ d.body)} w
  have hu : Function.update d.wires j (List.replicate w true) = d.wires := by
    rw [← hw, Function.update_eq_self]
  simpa only [Function.update_self, Function.update_idem, List.nil_append, List.append_nil, hu,
    encNat, List.reverse_append, List.reverse_singleton, List.reverse_replicate,
    List.singleton_append, List.cons_append, htmp] using hr

def nextHeader (j : Fin 3) : Label :=
  if j.val < 2 then .header (Fin.ofNat 3 (j.val + 1)) else .discardCount

def nextClear (j : Fin 3) : Label :=
  if j.val < 2 then .clear (Fin.ofNat 3 (j.val + 1)) else .gate

lemma header_true_step (j : Fin 3) (v : Option Bool) (d : Data) (s : Str) :
    machine.step (cfg (.header j) v {d with input := true :: s}) =
      some (cfg (.header j) (some true) {d with input := s, header := true :: d.header}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma header_false_step (j : Fin 3) (v : Option Bool) (d : Data) (s : Str) :
    machine.step (cfg (.header j) v {d with input := false :: s}) =
      some (cfg (nextHeader j) (some false) {d with input := s, header := false :: d.header}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, nextHeader]
  funext k
  fin_cases k <;> simp

lemma header_run (j : Fin 3) (v : Option Bool) (d : Data) (w : ℕ) (tail : Str) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (some (cfg (.header j) v {d with input := encNat w ++ tail})) =
      some (cfg (nextHeader j) (some false) {d with input := tail, header := (encNat w).reverse ++ d.header}) := by
  induction w generalizing v d with
  | zero => simpa [encNat] using header_false_step j v d tail
  | succ w ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (machine.step (cfg (.header j) v {d with input := true :: (encNat w ++ tail)})) = _
    rw [header_true_step]
    have hr : (encNat w).reverse ++ true :: d.header = (encNat (w + 1)).reverse ++ d.header := by
      have hrep : List.replicate w true ++ true :: d.header = List.replicate (w + 1) true ++ d.header := by
        rw [List.replicate_add]; simp
      simpa only [encNat, List.reverse_append, List.reverse_singleton, List.reverse_replicate,
        List.singleton_append, List.cons_append, List.nil_append] using congrArg (List.cons false) hrep
    simpa only [hr] using ih (some true) {d with header := true :: d.header}

lemma discard_true_step (v : Option Bool) (d : Data) (s : Str) :
    machine.step (cfg .discardCount v {d with input := true :: s}) =
      some (cfg .discardCount (some true) {d with input := s}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma discard_false_step (v : Option Bool) (d : Data) (s : Str) :
    machine.step (cfg .discardCount v {d with input := false :: s}) =
      some (cfg .gate (some false) {d with input := s}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma discard_run (v : Option Bool) (d : Data) (w : ℕ) (tail : Str) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (some (cfg .discardCount v {d with input := encNat w ++ tail})) =
      some (cfg .gate (some false) {d with input := tail}) := by
  induction w generalizing v d with
  | zero => simpa [encNat] using discard_false_step v d tail
  | succ w ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (machine.step (cfg .discardCount v {d with input := true :: (encNat w ++ tail)})) = _
    rw [discard_true_step]
    exact ih (some true) d

lemma gate_H_step (v : Option Bool) (d : Data) (s : Str) :
    machine.step (cfg .gate v {d with input := false :: s}) =
      some (cfg (.read false 0) (some false) {d with input := s}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma gate_Toffoli_step (v : Option Bool) (d : Data) (s : Str) :
    machine.step (cfg .gate v {d with input := true :: false :: s}) =
      some (cfg (.read true 0) (some true) {d with input := s}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma gate_nil_step (v : Option Bool) (d : Data) :
    machine.step (cfg .gate v {d with input := []}) = some (cfg (.finish 0) none {d with input := []}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]

lemma clear_true_step (j : Fin 3) (v : Option Bool) (d : Data) (s : Str) :
    machine.step (cfg (.clear j) v {d with wires := Function.update d.wires j (true :: s)}) =
      some (cfg (.clear j) (some true) {d with wires := Function.update d.wires j s}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, addrKey]
  all_goals
    funext k
    fin_cases k <;> simp

lemma clear_nil_step (j : Fin 3) (v : Option Bool) (d : Data) :
    machine.step (cfg (.clear j) v {d with wires := Function.update d.wires j []}) =
      some (cfg (nextClear j) none {d with wires := Function.update d.wires j []}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, addrKey, nextClear]

lemma clear_run (j : Fin 3) (v : Option Bool) (d : Data) (w : ℕ) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (some (cfg (.clear j) v {d with wires := Function.update d.wires j (List.replicate w true)})) =
      some (cfg (nextClear j) none {d with wires := Function.update d.wires j []}) := by
  induction w generalizing v d with
  | zero => simpa using clear_nil_step j v d
  | succ w ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (machine.step (cfg (.clear j) v {d with wires := Function.update d.wires j (true :: List.replicate w true)})) = _
    rw [clear_true_step]
    exact ih (some true) d

def tokenBits (a : Fin 3 → ℕ) : Token → Str
  | .bit b => [b]
  | .addr j => encNat (a j)
  | .count => []

def tokenCount : Token → ℕ
  | .count => 1
  | _ => 0

def tokenCost (a : Fin 3 → ℕ) : Token → ℕ
  | .addr j => 2 * a j + 3
  | _ => 1

def execToken (a : Fin 3 → ℕ) (t : Token) (d : Data) : Data :=
  {d with body := (tokenBits a t).reverse ++ d.body, count := List.replicate (tokenCount t) true ++ d.count}

def execTokens (a : Fin 3 → ℕ) : List Token → Data → Data
  | [], d => d
  | t :: ts, d => execTokens a ts (execToken a t d)

lemma emit_bit_step (kind : Bool) (i : Fin 128) (b : Bool) (h : (plan kind)[i.val]? = some (.bit b))
    (v : Option Bool) (d : Data) :
    machine.step (cfg (.emit kind i) v d) =
      some (cfg (.emit kind (nextEmit i)) none {d with body := b :: d.body}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, h]
  funext k
  fin_cases k <;> simp

lemma emit_count_step (kind : Bool) (i : Fin 128) (h : (plan kind)[i.val]? = some .count)
    (v : Option Bool) (d : Data) :
    machine.step (cfg (.emit kind i) v d) =
      some (cfg (.emit kind (nextEmit i)) none {d with count := true :: d.count}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, h]
  funext k
  fin_cases k <;> simp

lemma emit_addr_step (kind : Bool) (i : Fin 128) (j : Fin 3) (h : (plan kind)[i.val]? = some (.addr j))
    (v : Option Bool) (d : Data) :
    machine.step (cfg (.emit kind i) v d) = some (cfg (.copy kind i j false) none d) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, h]

lemma emit_none_step (kind : Bool) (i : Fin 128) (h : (plan kind)[i.val]? = none)
    (v : Option Bool) (d : Data) :
    machine.step (cfg (.emit kind i) v d) = some (cfg (.clear 0) none d) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, h]

lemma emit_token_run (kind : Bool) (i : Fin 128) (t : Token) (h : (plan kind)[i.val]? = some t)
    (v : Option Bool) (d : Data) (a : Fin 3 → ℕ)
    (hw : ∀ j, d.wires j = List.replicate (a j) true) (htmp : d.tmp = []) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[tokenCost a t]
      (some (cfg (.emit kind i) v d)) =
      some (cfg (.emit kind (nextEmit i)) none (execToken a t d)) := by
  cases t with
  | bit b =>
    change machine.step (cfg (.emit kind i) v d) = _
    simpa only [execToken, tokenBits, tokenCount, List.reverse_singleton, List.singleton_append,
      List.replicate_zero, List.nil_append] using emit_bit_step kind i b h v d
  | count =>
    change machine.step (cfg (.emit kind i) v d) = _
    simpa only [execToken, tokenBits, tokenCount, List.reverse_nil, List.nil_append,
      List.replicate_one, List.singleton_append] using emit_count_step kind i h v d
  | addr j =>
    change (fun o : Option machine.Cfg => o.bind machine.step)^[2 * a j + 3] _ = _
    rw [show 2 * a j + 3 = (2 * a j + 2) + 1 by omega, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[2 * a j + 2]
      (machine.step (cfg (.emit kind i) v d)) = _
    rw [emit_addr_step kind i j h, copy_address_run kind i j none d (a j) (hw j) htmp]
    rfl

lemma emit_suffix_run (kind : Bool) (ts : List Token) :
    ∀ (pre : List Token) (hp : plan kind = pre ++ ts) (i : Fin 128) (hi : i.val = pre.length)
      (v : Option Bool) (d : Data) (a : Fin 3 → ℕ)
      (hw : ∀ j, d.wires j = List.replicate (a j) true) (htmp : d.tmp = []),
    (fun o : Option machine.Cfg => o.bind machine.step)^[(ts.map (tokenCost a)).sum + 1]
      (some (cfg (.emit kind i) v d)) =
      some (cfg (.clear 0) none (execTokens a ts d)) := by
  induction ts with
  | nil =>
    intro pre hp i hi v d a hw htmp
    change machine.step (cfg (.emit kind i) v d) = _
    apply emit_none_step
    rw [hi, show plan kind = pre by simpa using hp]
    simp
  | cons t ts ih =>
    intro pre hp i hi v d a hw htmp
    have hget : (plan kind)[i.val]? = some t := by
      rw [hi, hp, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hn : (nextEmit i).val = (pre ++ [t]).length := by
      have hb := plan_bound kind
      rw [hp, List.length_append, List.length_cons] at hb
      simp only [nextEmit, Fin.val_ofNat, List.length_append, List.length_singleton]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [List.map_cons, List.sum_cons]
    rw [show tokenCost a t + (ts.map (tokenCost a)).sum + 1 =
        ((ts.map (tokenCost a)).sum + 1) + tokenCost a t by omega,
      Function.iterate_add_apply, emit_token_run kind i t hget v d a hw htmp]
    exact ih (pre ++ [t]) (by simpa only [List.append_assoc, List.singleton_append] using hp)
      (nextEmit i) hn none (execToken a t d) a hw htmp

lemma emit_plan_run (kind : Bool) (v : Option Bool) (d : Data) (a : Fin 3 → ℕ)
    (hw : ∀ j, d.wires j = List.replicate (a j) true) (htmp : d.tmp = []) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[((plan kind).map (tokenCost a)).sum + 1]
      (some (cfg (.emit kind 0) v d)) =
      some (cfg (.clear 0) none (execTokens a (plan kind) d)) :=
  emit_suffix_run kind (plan kind) [] rfl 0 rfl v d a hw htmp

lemma execTokens_effect (a : Fin 3 → ℕ) (ts : List Token) (d : Data) :
    execTokens a ts d =
      {d with body := (ts.flatMap (tokenBits a)).reverse ++ d.body, count := List.replicate ((ts.map tokenCount).sum) true ++ d.count} := by
  induction ts generalizing d with
  | nil => simp [execTokens]
  | cons t ts ih =>
    rw [execTokens, ih]
    simp only [execToken, List.flatMap_cons, List.reverse_append, List.append_assoc,
      List.map_cons, List.sum_cons]
    have hc : List.replicate ((ts.map tokenCount).sum) true ++
        (List.replicate (tokenCount t) true ++ d.count) =
        List.replicate (tokenCount t + (ts.map tokenCount).sum) true ++ d.count := by
      rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm]
    rw [hc]

lemma clear_actual_run (j : Fin 3) (v : Option Bool) (d : Data) (w : ℕ)
    (hw : d.wires j = List.replicate w true) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (some (cfg (.clear j) v d)) =
      some (cfg (nextClear j) none {d with wires := Function.update d.wires j []}) := by
  have hd : {d with wires := Function.update d.wires j (List.replicate w true)} = d := by
    rw [← hw, Function.update_eq_self]
  have h := clear_run j v d w
  rwa [hd] at h

lemma clear_all_run (a : Fin 3 → ℕ) (v : Option Bool) (d : Data)
    (hw : ∀ j, d.wires j = List.replicate (a j) true) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[a 0 + a 1 + a 2 + 3]
      (some (cfg (.clear 0) v d)) =
      some (cfg .gate none {d with wires := fun _ => []}) := by
  rw [show a 0 + a 1 + a 2 + 3 = (a 2 + 1) + ((a 1 + 1) + (a 0 + 1)) by omega,
    Function.iterate_add_apply _ (a 2 + 1) ((a 1 + 1) + (a 0 + 1)),
    Function.iterate_add_apply _ (a 1 + 1) (a 0 + 1), clear_actual_run 0 v d (a 0) (hw 0)]
  change (fun o : Option machine.Cfg => o.bind machine.step)^[a 2 + 1]
    ((fun o : Option machine.Cfg => o.bind machine.step)^[a 1 + 1]
      (some (cfg (.clear 1) none {d with wires := Function.update d.wires 0 []}))) = _
  rw [clear_actual_run 1 none _ (a 1) (by simpa using hw 1)]
  change (fun o : Option machine.Cfg => o.bind machine.step)^[a 2 + 1]
    (some (cfg (.clear 2) none {d with wires := Function.update (Function.update d.wires 0 []) 1 []})) = _
  rw [clear_actual_run 2 none _ (a 2) (by simpa using hw 2)]
  congr 1

lemma finish_body_cons (v : Option Bool) (d : Data) (b : Bool) (s : Str) :
    machine.step (cfg (.finish 0) v {d with body := b :: s}) =
      some (cfg (.finish 0) (some b) {d with body := s, output := b :: d.output}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma finish_body_nil (v : Option Bool) (d : Data) :
    machine.step (cfg (.finish 0) v {d with body := []}) =
      some (cfg (.finish 1) none {d with body := [], output := false :: d.output}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma finish_count_cons (v : Option Bool) (d : Data) (b : Bool) (s : Str) :
    machine.step (cfg (.finish 1) v {d with count := b :: s}) =
      some (cfg (.finish 1) (some b) {d with count := s, output := b :: d.output}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma finish_count_nil (v : Option Bool) (d : Data) :
    machine.step (cfg (.finish 1) v {d with count := []}) =
      some (cfg (.finish 2) none {d with count := []}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]

lemma finish_header_cons (v : Option Bool) (d : Data) (b : Bool) (s : Str) :
    machine.step (cfg (.finish 2) v {d with header := b :: s}) =
      some (cfg (.finish 2) (some b) {d with header := s, output := b :: d.output}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma finish_header_nil (v : Option Bool) (d : Data) :
    machine.step (cfg (.finish 2) v {d with header := []}) =
      some (⟨none, none, ({d with header := []} : Data).stacks⟩ : machine.Cfg) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]

lemma finish_body_run (v : Option Bool) (d : Data) (s : Str) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[s.length + 1]
      (some (cfg (.finish 0) v {d with body := s})) =
      some (cfg (.finish 1) none {d with body := [], output := false :: (s.reverse ++ d.output)}) := by
  induction s generalizing v d with
  | nil => simpa using finish_body_nil v d
  | cons b s ih =>
    rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[s.length + 1]
      (machine.step (cfg (.finish 0) v {d with body := b :: s})) = _
    rw [finish_body_cons]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih (some b) {d with output := b :: d.output}

lemma finish_count_run (v : Option Bool) (d : Data) (s : Str) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[s.length + 1]
      (some (cfg (.finish 1) v {d with count := s})) =
      some (cfg (.finish 2) none {d with count := [], output := s.reverse ++ d.output}) := by
  induction s generalizing v d with
  | nil => simpa using finish_count_nil v d
  | cons b s ih =>
    rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[s.length + 1]
      (machine.step (cfg (.finish 1) v {d with count := b :: s})) = _
    rw [finish_count_cons]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih (some b) {d with output := b :: d.output}

lemma finish_header_run (v : Option Bool) (d : Data) (s : Str) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[s.length + 1]
      (some (cfg (.finish 2) v {d with header := s})) =
      some (⟨none, none, ({d with header := [], output := s.reverse ++ d.output} : Data).stacks⟩ : machine.Cfg) := by
  induction s generalizing v d with
  | nil => simpa using finish_header_nil v d
  | cons b s ih =>
    rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[s.length + 1]
      (machine.step (cfg (.finish 2) v {d with header := b :: s})) = _
    rw [finish_header_cons]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih (some b) {d with output := b :: d.output}

def rawInstr (kind : Bool) (a : Fin 3 → ℕ) : RawEncoding.Instruction :=
  if kind then ⟨1, [a 0, a 1, a 2]⟩ else ⟨0, [a 0]⟩

def bodyCode (kind : Bool) (a : Fin 3 → ℕ) : Str :=
  (reverseCompileRawInstr (rawInstr kind a)).flatMap RawEncoding.Instruction.encode

lemma plan_bits (kind : Bool) (a : Fin 3 → ℕ) :
    (plan kind).flatMap (tokenBits a) = bodyCode kind a := by
  cases kind <;> simp [plan, tokenBits, bodyCode, rawInstr, reverseCompileRawInstr, RawEncoding.placeTags,
    reverseToffoliTags, RawEncoding.Instruction.encode, List.append_assoc, encNat]

lemma plan_count (kind : Bool) : ((plan kind).map tokenCount).sum = if kind then 17 else 1 := by
  cases kind <;> decide

lemma plan_cost_bound (kind : Bool) (a : Fin 3 → ℕ) :
    ((plan kind).map (tokenCost a)).sum ≤ 200 * (a 0 + a 1 + a 2 + 1) := by
  cases kind <;> simp [plan, tokenCost, reverseToffoliTags, encNat] <;> omega

lemma exec_plan_effect (kind : Bool) (a : Fin 3 → ℕ) (d : Data) :
    execTokens a (plan kind) d =
      {d with body := (bodyCode kind a).reverse ++ d.body, count := List.replicate (if kind then 17 else 1) true ++ d.count} := by
  rw [execTokens_effect, plan_bits, plan_count]

lemma rawInstr_H_encode (w : ℕ) (tail : Str) :
    (rawInstr false ![w, 0, 0]).encode ++ tail = false :: (encNat w ++ tail) := by
  simp [rawInstr, RawEncoding.Instruction.encode, encNat, List.append_assoc]

lemma rawInstr_Toffoli_encode (a : Fin 3 → ℕ) (tail : Str) :
    (rawInstr true a).encode ++ tail =
      true :: false :: (encNat (a 0) ++ (encNat (a 1) ++ (encNat (a 2) ++ tail))) := by
  simp [rawInstr, RawEncoding.Instruction.encode, encNat, List.append_assoc]

lemma parse_H_run (v : Option Bool) (d : Data) (w : ℕ) (tail : Str)
    (hc : d.wires = fun _ => []) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[w + 2]
      (some (cfg .gate v {d with input := (rawInstr false ![w, 0, 0]).encode ++ tail})) =
      some (cfg (.emit false 0) (some false)
        {d with input := tail, wires := fun j => List.replicate (![w, 0, 0] j) true}) := by
  rw [rawInstr_H_encode, show w + 2 = (w + 1) + 1 by omega, Function.iterate_succ_apply]
  change (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
    (machine.step (cfg .gate v {d with input := false :: (encNat w ++ tail)})) = _
  rw [gate_H_step, read_run false 0 (some false) d w tail]
  congr 1; congr 2; funext j; fin_cases j <;> simp [hc]

lemma parse_Toffoli_run (v : Option Bool) (d : Data) (a : Fin 3 → ℕ) (tail : Str)
    (hc : d.wires = fun _ => []) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[a 0 + a 1 + a 2 + 4]
      (some (cfg .gate v {d with input := (rawInstr true a).encode ++ tail})) =
      some (cfg (.emit true 0) (some false)
        {d with input := tail, wires := fun j => List.replicate (a j) true}) := by
  rw [rawInstr_Toffoli_encode, show a 0 + a 1 + a 2 + 4 = (a 2 + 1) + ((a 1 + 1) + ((a 0 + 1) + 1)) by omega,
    Function.iterate_add_apply _ (a 2 + 1) ((a 1 + 1) + ((a 0 + 1) + 1)),
    Function.iterate_add_apply _ (a 1 + 1) ((a 0 + 1) + 1),
    Function.iterate_add_apply _ (a 0 + 1) 1]
  change (fun o : Option machine.Cfg => o.bind machine.step)^[a 2 + 1]
    ((fun o : Option machine.Cfg => o.bind machine.step)^[a 1 + 1]
      ((fun o : Option machine.Cfg => o.bind machine.step)^[a 0 + 1]
        (machine.step (cfg .gate v {d with input := true :: false :: (encNat (a 0) ++
          (encNat (a 1) ++ (encNat (a 2) ++ tail)))})))) = _
  rw [gate_Toffoli_step, read_run true 0 (some true) d (a 0) _]
  change (fun o : Option machine.Cfg => o.bind machine.step)^[a 2 + 1]
    ((fun o : Option machine.Cfg => o.bind machine.step)^[a 1 + 1]
      (some (cfg (.read true 1) (some false)
        {d with input := encNat (a 1) ++ (encNat (a 2) ++ tail), wires := Function.update d.wires 0 (List.replicate (a 0) true ++ d.wires 0)}))) = _
  rw [read_run true 1 (some false)
    {d with wires := Function.update d.wires 0 (List.replicate (a 0) true ++ d.wires 0)} (a 1) _]
  change (fun o : Option machine.Cfg => o.bind machine.step)^[a 2 + 1]
    (some (cfg (.read true 2) (some false)
      {d with input := encNat (a 2) ++ tail, wires := Function.update (Function.update d.wires 0 (List.replicate (a 0) true ++ d.wires 0)) 1 (List.replicate (a 1) true ++ (Function.update d.wires 0 (List.replicate (a 0) true ++ d.wires 0)) 1)})) = _
  rw [read_run true 2 (some false)
    {d with wires := Function.update (Function.update d.wires 0 (List.replicate (a 0) true ++ d.wires 0)) 1 (List.replicate (a 1) true ++ (Function.update d.wires 0 (List.replicate (a 0) true ++ d.wires 0)) 1)} (a 2) tail]
  congr 1; congr 2; funext j; fin_cases j <;> simp [hc]

def parseTime (kind : Bool) (a : Fin 3 → ℕ) : ℕ :=
  if kind then a 0 + a 1 + a 2 + 4 else a 0 + 2

def gateTime (kind : Bool) (a : Fin 3 → ℕ) : ℕ :=
  parseTime kind a + (((plan kind).map (tokenCost a)).sum + 1) + (a 0 + a 1 + a 2 + 3)

lemma parse_gate_run (kind : Bool) (v : Option Bool) (d : Data) (a : Fin 3 → ℕ) (tail : Str)
    (hc : d.wires = fun _ => []) (hz : kind = false → a 1 = 0 ∧ a 2 = 0) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[parseTime kind a]
      (some (cfg .gate v {d with input := (rawInstr kind a).encode ++ tail})) =
      some (cfg (.emit kind 0) (some false)
        {d with input := tail, wires := fun j => List.replicate (a j) true}) := by
  cases kind with
  | false =>
    obtain ⟨h1, h2⟩ := hz rfl
    have ha : a = ![a 0, 0, 0] := by funext j; fin_cases j <;> simp [h1, h2]
    rw [ha]; exact parse_H_run v d (a 0) tail hc
  | true => exact parse_Toffoli_run v d a tail hc

lemma gate_run (kind : Bool) (v : Option Bool) (d : Data) (a : Fin 3 → ℕ) (tail : Str)
    (hc : d.wires = fun _ => []) (htmp : d.tmp = [])
    (hz : kind = false → a 1 = 0 ∧ a 2 = 0) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[gateTime kind a]
      (some (cfg .gate v {d with input := (rawInstr kind a).encode ++ tail})) =
      some (cfg .gate none {d with input := tail, wires := fun _ => [], body := (bodyCode kind a).reverse ++ d.body, count := List.replicate (if kind then 17 else 1) true ++ d.count}) := by
  rw [gateTime, show parseTime kind a + (((plan kind).map (tokenCost a)).sum + 1) + (a 0 + a 1 + a 2 + 3) =
      (a 0 + a 1 + a 2 + 3) + ((((plan kind).map (tokenCost a)).sum + 1) + parseTime kind a) by omega,
    Function.iterate_add_apply _ (a 0 + a 1 + a 2 + 3) _,
    Function.iterate_add_apply _ (((plan kind).map (tokenCost a)).sum + 1) _,
    parse_gate_run kind v d a tail hc hz]
  rw [emit_plan_run kind (some false) {d with input := tail, wires := fun j => List.replicate (a j) true}
    a (fun _ => rfl) htmp, exec_plan_effect]
  exact clear_all_run a none _ (fun _ => rfl)

abbrev Recipe := Bool × (Fin 3 → ℕ)
def Recipe.Valid (r : Recipe) : Prop := r.1 = false → r.2 1 = 0 ∧ r.2 2 = 0

def sourceBody (rs : List Recipe) : Str := rs.flatMap (fun r => (rawInstr r.1 r.2).encode)
def targetBody (rs : List Recipe) : Str := rs.flatMap (fun r => bodyCode r.1 r.2)
def targetCount (rs : List Recipe) : ℕ := (rs.map (fun r => if r.1 then 17 else 1)).sum
def bodyTime (rs : List Recipe) : ℕ := (rs.map (fun r => gateTime r.1 r.2)).sum

lemma body_run (rs : List Recipe) : ∀ (v : Option Bool) (d : Data) (tail : Str)
    (hc : d.wires = fun _ => []) (htmp : d.tmp = []) (hv : ∀ r ∈ rs, r.Valid),
    (fun o : Option machine.Cfg => o.bind machine.step)^[bodyTime rs]
      (some (cfg .gate v {d with input := sourceBody rs ++ tail})) =
      some (cfg .gate (if rs = [] then v else none)
        {d with input := tail, wires := fun _ => [], body := (targetBody rs).reverse ++ d.body, count := List.replicate (targetCount rs) true ++ d.count}) := by
  induction rs with
  | nil =>
    intro v d tail hc htmp hv
    simp only [bodyTime, List.map_nil, List.sum_nil, Function.iterate_zero_apply, sourceBody,
      List.flatMap_nil, List.nil_append, targetBody, List.reverse_nil, targetCount, List.replicate_zero,
      if_pos rfl]
    rw [hc]; rfl
  | cons r rs ih =>
    intro v d tail hc htmp hv
    simp only [bodyTime, List.map_cons, List.sum_cons, sourceBody, List.flatMap_cons, List.append_assoc]
    rw [Nat.add_comm (gateTime r.1 r.2), Function.iterate_add_apply]
    have hg := gate_run r.1 v d r.2 (sourceBody rs ++ tail) hc htmp (hv r (by simp))
    simp only [sourceBody] at hg
    rw [hg]
    have htail := ih none
      {d with wires := fun _ => [], body := (bodyCode r.1 r.2).reverse ++ d.body, count := List.replicate (if r.1 then 17 else 1) true ++ d.count}
      tail rfl htmp (fun q hq => hv q (by simp [hq]))
    simp only [bodyTime, sourceBody] at htail
    rw [htail]
    simp only [targetBody, List.flatMap_cons, List.reverse_append, List.append_assoc,
      targetCount, List.map_cons, List.sum_cons, List.cons_ne_nil, if_false, ite_self]
    have hcnt : List.replicate ((rs.map (fun q => if q.1 then 17 else 1)).sum) true ++
        (List.replicate (if r.1 then 17 else 1) true ++ d.count) =
        List.replicate ((if r.1 then 17 else 1) + (rs.map (fun q => if q.1 then 17 else 1)).sum) true ++ d.count := by
      rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm]
    rw [hcnt]

lemma rawInstr_length (kind : Bool) (a : Fin 3 → ℕ) :
    (rawInstr kind a).encode.length = if kind then a 0 + a 1 + a 2 + 5 else a 0 + 2 := by
  cases kind <;> simp [rawInstr, RawEncoding.Instruction.encode, RawEncoding.encNat_length] <;> omega

lemma gateTime_bound (kind : Bool) (a : Fin 3 → ℕ) (hz : kind = false → a 1 = 0 ∧ a 2 = 0) :
    gateTime kind a ≤ 1000 * ((rawInstr kind a).encode.length + 1) := by
  have hp := plan_cost_bound kind a
  rw [rawInstr_length]
  unfold gateTime parseTime
  cases kind with
  | false => obtain ⟨h1, h2⟩ := hz rfl; simp only [Bool.false_eq_true, if_false, h1, h2] at hp ⊢; omega
  | true => simp only [if_true] at hp ⊢; omega

lemma tokenBits_length_le (a : Fin 3 → ℕ) (t : Token) :
    (tokenBits a t).length ≤ tokenCost a t := by
  cases t <;> simp [tokenBits, tokenCost, RawEncoding.encNat_length] <;> omega

lemma bodyCode_length_bound (kind : Bool) (a : Fin 3 → ℕ)
    (hz : kind = false → a 1 = 0 ∧ a 2 = 0) :
    (bodyCode kind a).length ≤ 200 * ((rawInstr kind a).encode.length + 1) := by
  have hp := plan_cost_bound kind a
  rw [← plan_bits, List.length_flatMap]
  have hb : ((plan kind).map (fun t => (tokenBits a t).length)).sum ≤
      ((plan kind).map (tokenCost a)).sum := List.sum_le_sum (fun t _ => tokenBits_length_le a t)
  rw [rawInstr_length]
  cases kind with
  | false => obtain ⟨h1, h2⟩ := hz rfl; simp only [Bool.false_eq_true, if_false, h1, h2] at hp ⊢; omega
  | true => simp only [if_true] at hp ⊢; omega

lemma bodyTime_bound (rs : List Recipe) (hv : ∀ r ∈ rs, r.Valid) :
    bodyTime rs ≤ 1000 * ((sourceBody rs).length + rs.length) := by
  induction rs with
  | nil => simp [bodyTime, sourceBody]
  | cons r rs ih =>
    have hg := gateTime_bound r.1 r.2 (hv r (by simp))
    have hi := ih (fun q hq => hv q (by simp [hq]))
    simp only [bodyTime, List.map_cons, List.sum_cons, sourceBody, List.flatMap_cons, List.length_append,
      List.length_cons] at *
    omega

lemma targetBody_length_bound (rs : List Recipe) (hv : ∀ r ∈ rs, r.Valid) :
    (targetBody rs).length ≤ 200 * ((sourceBody rs).length + rs.length) := by
  induction rs with
  | nil => simp [targetBody, sourceBody]
  | cons r rs ih =>
    have hg := bodyCode_length_bound r.1 r.2 (hv r (by simp))
    have hi := ih (fun q hq => hv q (by simp [hq]))
    simp only [targetBody, sourceBody, List.flatMap_cons, List.length_append, List.length_cons] at *
    omega

lemma targetCount_bound (rs : List Recipe) : targetCount rs ≤ 17 * rs.length := by
  induction rs with
  | nil => simp [targetCount]
  | cons r rs ih =>
    simp only [targetCount, List.map_cons, List.sum_cons, List.length_cons] at *
    split_ifs <;> omega

def headerCode (m a o : ℕ) : Str := encNat m ++ encNat a ++ encNat o
def sourceCode (m a o : ℕ) (rs : List Recipe) : Str := headerCode m a o ++ encNat rs.length ++ sourceBody rs
def targetCode (m a o : ℕ) (rs : List Recipe) : Str :=
  headerCode m a o ++ encNat (targetCount rs) ++ targetBody rs

def fullTime (m a o : ℕ) (rs : List Recipe) : ℕ :=
  2 * (headerCode m a o).length + rs.length + bodyTime rs + (targetBody rs).length + targetCount rs + 5

lemma header_all_run (m a o : ℕ) (v : Option Bool) (d : Data) (tail : Str) :
    (fun q : Option machine.Cfg => q.bind machine.step)^[(headerCode m a o).length]
      (some (cfg (.header 0) v {d with input := headerCode m a o ++ tail})) =
      some (cfg .discardCount (some false) {d with input := tail, header := (headerCode m a o).reverse ++ d.header}) := by
  have hl : (headerCode m a o).length = (o + 1) + ((a + 1) + (m + 1)) := by
    simp [headerCode, RawEncoding.encNat_length]; omega
  rw [hl, Function.iterate_add_apply _ (o + 1) ((a + 1) + (m + 1)),
    Function.iterate_add_apply _ (a + 1) (m + 1)]
  simp only [headerCode, List.append_assoc]
  rw [header_run 0 v d m (encNat a ++ (encNat o ++ tail))]
  change (fun q : Option machine.Cfg => q.bind machine.step)^[o + 1]
    ((fun q : Option machine.Cfg => q.bind machine.step)^[a + 1]
      (some (cfg (.header 1) (some false) {d with input := encNat a ++ (encNat o ++ tail), header := (encNat m).reverse ++ d.header}))) = _
  rw [header_run 1 (some false) {d with header := (encNat m).reverse ++ d.header} a (encNat o ++ tail)]
  change (fun q : Option machine.Cfg => q.bind machine.step)^[o + 1]
    (some (cfg (.header 2) (some false)
      {d with input := encNat o ++ tail, header := (encNat a).reverse ++ ((encNat m).reverse ++ d.header)})) = _
  rw [header_run 2 (some false) {d with header := (encNat a).reverse ++ ((encNat m).reverse ++ d.header)} o tail]
  simp only [nextHeader, List.reverse_append, List.append_assoc]
  rfl

lemma finish_all_run (H B : Str) (N : ℕ) (v : Option Bool) :
    (fun q : Option machine.Cfg => q.bind machine.step)^[B.length + N + H.length + 3]
      (some (cfg (.finish 0) v {header := H.reverse, count := List.replicate N true, body := B.reverse})) =
      some (haltList machine (H ++ encNat N ++ B)) := by
  rw [show B.length + N + H.length + 3 = (H.reverse.length + 1) +
      (((List.replicate N true).length + 1) + (B.reverse.length + 1)) by simp; omega,
    Function.iterate_add_apply _ (H.reverse.length + 1) _,
    Function.iterate_add_apply _ ((List.replicate N true).length + 1) _]
  rw [finish_body_run v {header := H.reverse, count := List.replicate N true} B.reverse]
  simp only [List.reverse_reverse, List.append_nil]
  rw [finish_count_run none {header := H.reverse, output := false :: B} (List.replicate N true)]
  simp only [List.reverse_replicate]
  rw [finish_header_run none {output := List.replicate N true ++ false :: B} H.reverse]
  simp only [List.reverse_reverse, encNat, List.append_assoc, List.singleton_append]
  simp only [haltList, machine]
  congr 2; funext k; fin_cases k <;> rfl

abbrev transition : Option machine.Cfg → Option machine.Cfg := fun q => q.bind machine.step

lemma run_trans {n m : ℕ} {a b c : Option machine.Cfg}
    (hn : transition^[n] a = b) (hm : transition^[m] b = c) : transition^[n + m] a = c := by
  rw [Nat.add_comm n m, Function.iterate_add_apply, hn, hm]

lemma full_run (m a o : ℕ) (rs : List Recipe) (hv : ∀ r ∈ rs, r.Valid) :
    transition^[fullTime m a o rs] (some (initList machine (sourceCode m a o rs))) =
      some (haltList machine (targetCode m a o rs)) := by
  have hi : initList machine (sourceCode m a o rs) = cfg (.header 0) none {input := sourceCode m a o rs} := by
    simp only [initList, cfg, machine, Data.stacks]
    congr 1; funext k; fin_cases k <;> rfl
  have hh := header_all_run m a o none {} (encNat rs.length ++ sourceBody rs)
  have hd := discard_run (some false) {header := (headerCode m a o).reverse} rs.length (sourceBody rs)
  have hb := body_run rs (some false) {header := (headerCode m a o).reverse} [] rfl rfl hv
  simp only [List.append_nil, List.nil_append] at hh hd hb
  have he := gate_nil_step (if rs = [] then some false else none)
    {header := (headerCode m a o).reverse, count := List.replicate (targetCount rs) true, body := (targetBody rs).reverse}
  change transition^[1] (some (cfg .gate (if rs = [] then some false else none)
    {header := (headerCode m a o).reverse, count := List.replicate (targetCount rs) true, body := (targetBody rs).reverse})) = _ at he
  have hf := finish_all_run (headerCode m a o) (targetBody rs) (targetCount rs) none
  have h := run_trans (run_trans (run_trans (run_trans hh hd) hb) he) hf
  rw [hi]
  change transition^[fullTime m a o rs] (some (cfg (.header 0) none {input := sourceCode m a o rs})) = _
  convert h using 1 <;> simp only [fullTime, sourceCode, targetCode, List.append_assoc] <;> congr 1 <;> omega

lemma fullTime_bound (m a o : ℕ) (rs : List Recipe) (hv : ∀ r ∈ rs, r.Valid) :
    fullTime m a o rs ≤ 10000 * ((sourceCode m a o rs).length + 1) := by
  have ht := bodyTime_bound rs hv
  have hb := targetBody_length_bound rs hv
  have hn := targetCount_bound rs
  simp only [sourceCode, List.length_append, RawEncoding.encNat_length]
  unfold fullTime
  omega

noncomputable def instrRecipe {n : ℕ} (i : Instr gatesHT n) : Recipe :=
  (decide (i.gate.val = 1), fun j => ((RawEncoding.eraseInstr i).wires[j.val]?).getD 0)

lemma instrRecipe_valid {n : ℕ} (i : Instr gatesHT n) : (instrRecipe i).Valid := by
  rcases i with ⟨g, t⟩
  fin_cases g <;> simp [instrRecipe, Recipe.Valid, RawEncoding.eraseInstr, List.ofFn_succ]

lemma rawInstr_instrRecipe {n : ℕ} (i : Instr gatesHT n) :
    rawInstr (instrRecipe i).1 (instrRecipe i).2 = RawEncoding.eraseInstr i := by
  rcases i with ⟨g, t⟩
  fin_cases g <;> rfl

lemma compileRawInstr_length (kind : Bool) (a : Fin 3 → ℕ) :
    (reverseCompileRawInstr (rawInstr kind a)).length = if kind then 17 else 1 := by
  cases kind <;> rfl

lemma instrRecipe_count {n : ℕ} (i : Instr gatesHT n) :
    (if (instrRecipe i).1 then 17 else 1) = (reverseCompileInstr i).length := by
  rw [← compileRawInstr_length (instrRecipe i).1 (instrRecipe i).2, rawInstr_instrRecipe]
  have h := congrArg List.length (reverseCompileInstr_erase i)
  simpa only [List.length_map] using h.symm

lemma instrRecipe_bodyCode {n : ℕ} (i : Instr gatesHT n) :
    bodyCode (instrRecipe i).1 (instrRecipe i).2 = (reverseCompileInstr i).flatMap Instr.encode := by
  rw [bodyCode, rawInstr_instrRecipe, ← reverseCompileInstr_erase]
  simp only [List.flatMap_map, Function.comp_def, RawEncoding.eraseInstr_encode]

lemma sourceCode_verifier (V : Verifier gatesHT) :
    sourceCode V.proofQubits V.ancillaQubits V.output.val (V.gates.map instrRecipe) = V.encode := by
  simp only [sourceCode, headerCode, sourceBody, List.flatMap_map, Function.comp_def,
    rawInstr_instrRecipe, RawEncoding.eraseInstr_encode, List.length_map]
  simp only [Verifier.encode, encodeGates, List.append_assoc]

lemma targetCode_verifier (V : Verifier gatesHT) :
    targetCode V.proofQubits V.ancillaQubits V.output.val (V.gates.map instrRecipe) =
      (reverseCompileVerifier V).encode := by
  simp only [targetCode, targetCount, targetBody, List.map_map, List.flatMap_map, Function.comp_def,
    instrRecipe_count, instrRecipe_bodyCode, headerCode, reverseCompileVerifier, reverseCompileGates,
    Verifier.encode, encodeGates, List.length_flatMap, List.flatMap_assoc, List.append_assoc]

noncomputable def timePolynomial : Polynomial ℕ := 10000 * (Polynomial.X + 1)

noncomputable def outputs_verifier (V : Verifier gatesHT) :
    TM2OutputsInTime machine V.encode (some (reverseCompileCode V.encode)) (timePolynomial.eval V.encode.length) where
  steps := fullTime V.proofQubits V.ancillaQubits V.output.val (V.gates.map instrRecipe)
  evals_in_steps := by
    rw [reverseCompileCode_encode, ← targetCode_verifier V, ← sourceCode_verifier V]
    exact full_run _ _ _ _ (by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact instrRecipe_valid i)
  steps_le_m := by
    have h := fullTime_bound V.proofQubits V.ancillaQubits V.output.val (V.gates.map instrRecipe)
      (by intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; exact instrRecipe_valid i)
    simpa only [sourceCode_verifier, timePolynomial, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using h

end ReverseTM

/-- `ReverseCompiler` is uniform in polynomial time on all `Verifier gatesHT` codes. -/
theorem reverseCompileCode_uniform : UniformOnVerifierCodes gatesHT reverseCompileCode :=
  uniformOnVerifierCodes_of_bool_tm ReverseTM.machine (Equiv.refl Bool) (Equiv.refl Bool)
    ReverseTM.timePolynomial (fun V => by simpa [List.map_id] using ReverseTM.outputs_verifier V)

/-- Exact class transport: `QMAClass gatesHT c s ⊆ QMAClass gatesHP c s`. -/
theorem qmaClass_ht_subset_hp (c s : ℝ) : QMAClass gatesHT c s ⊆ QMAClass gatesHP c s :=
  qmaClass_transport reverseCompileVerifier reverseCompileCode reverseCompileCode_uniform
    reverseCompileCode_encode
    (fun V h => (reverseCompileVerifier_acceptsSomeProof V c).mpr h)
    (fun V h => (reverseCompileVerifier_acceptsAllAtMost V s).mpr h)

/-! ### 4.3: Uniformity of `DyadicCompiler` (`gatesHP → gatesG2`) -/

namespace DyadicTM

inductive Token where
  | bit : Bool → Token
  | addr : Fin 3 → Token
  | count : Token
  deriving DecidableEq, Fintype

def onePlan : List Token :=
  [.count, .bit true, .bit true, .bit true, .bit false, .bit true, .addr 0, .bit true, .addr 2]
def phasePlan : List Token :=
  [.count, .bit true, .bit true, .bit true, .bit false, .bit false, .bit true, .addr 2]
def toffoliPlan : List Token :=
  [.count, .bit true, .bit true, .bit false, .bit true, .addr 0, .bit true, .addr 1, .bit false]
def plan (kind : Bool) : List Token :=
  if kind then phasePlan ++ toffoliPlan ++ phasePlan ++ toffoliPlan else onePlan
lemma plan_bound (kind : Bool) : (plan kind).length < 128 := by cases kind <;> decide

inductive Label where
  | headerStart : Fin 3 → Label
  | header : Fin 3 → Label
  | discardCount : Label
  | gate : Label
  | read : Bool → Fin 3 → Label
  | emit : Bool → Fin 128 → Label
  | copy : Bool → Fin 128 → Fin 3 → Bool → Label
  | clear : Fin 3 → Label
  | finish : Fin 3 → Label
  deriving DecidableEq, Fintype

def addrKey (j : Fin 3) : Fin 9 := ⟨j.val + 2, by have := j.isLt; omega⟩
def nextRead (kind : Bool) (j : Fin 3) : Label :=
  if kind && decide (j.val < 1) then .read kind (Fin.ofNat 3 (j.val + 1)) else .emit kind 0

def nextEmit (i : Fin 128) : Fin 128 := Fin.ofNat 128 (i.val + 1)

abbrev machine : FinTM2 where
  K := Fin 9
  k₀ := 0
  k₁ := 8
  Γ _ := Bool
  Λ := Label
  main := .headerStart 0
  σ := Option Bool
  initialState := none
  m l := match l with
    | .headerStart j => .push 1 (fun _ => true) (.goto (fun _ => .header j))
    | .header j => .peek 0 (fun _ a => a)
      (.pop 0 (fun v _ => v) (.push 1 (fun v => v.getD false)
        (.branch (fun v => v.getD false)
          (if j.val < 2 then .push (addrKey 2) (fun _ => true) (.goto (fun _ => .header j))
            else .goto (fun _ => .header j))
          (.goto (fun _ => if j.val < 2 then .headerStart (Fin.ofNat 3 (j.val + 1)) else .discardCount)))))
    | .discardCount => .peek 0 (fun _ a => a)
      (.pop 0 (fun v _ => v) (.branch (fun v => v.getD false)
        (.goto (fun _ => .discardCount)) (.goto (fun _ => .gate))))
    | .gate => .peek 0 (fun _ a => a)
      (.branch Option.isSome
        (.branch (fun v => v.getD false)
          (.pop 0 (fun v _ => v) (.pop 0 (fun v _ => v) (.goto (fun _ => .read true 0))))
          (.pop 0 (fun v _ => v) (.goto (fun _ => .read false 0))))
        (.goto (fun _ => .clear 2)))
    | .read kind j => .peek 0 (fun _ a => a)
      (.pop 0 (fun v _ => v) (.branch (fun v => v.getD false)
        (.push (addrKey j) (fun _ => true) (.goto (fun _ => .read kind j)))
        (.goto (fun _ => nextRead kind j))))
    | .emit kind i => match (plan kind)[i.val]? with
      | none => .load (fun _ => none) (.goto (fun _ => .clear 0))
      | some (.bit b) => .load (fun _ => none) (.push 7 (fun _ => b) (.goto (fun _ => .emit kind (nextEmit i))))
      | some .count => .load (fun _ => none) (.push 6 (fun _ => true) (.goto (fun _ => .emit kind (nextEmit i))))
      | some (.addr j) => .load (fun _ => none) (.goto (fun _ => .copy kind i j false))
    | .copy kind i j false => .peek (addrKey j) (fun _ a => a)
      (.branch Option.isSome
        (.pop (addrKey j) (fun v _ => v) (.push 5 (fun _ => true)
          (.push 7 (fun _ => true) (.goto (fun _ => .copy kind i j false)))))
        (.push 7 (fun _ => false) (.goto (fun _ => .copy kind i j true))))
    | .copy kind i j true => .peek 5 (fun _ a => a)
      (.branch Option.isSome
        (.pop 5 (fun v _ => v) (.push (addrKey j) (fun _ => true)
          (.goto (fun _ => .copy kind i j true))))
        (.goto (fun _ => .emit kind (nextEmit i))))
    | .clear j => .peek (addrKey j) (fun _ a => a)
      (.branch Option.isSome
        (.pop (addrKey j) (fun v _ => v) (.goto (fun _ => .clear j)))
        (.goto (fun _ => if j.val = 0 then .clear 1 else if j.val = 1 then .gate else .finish 0)))
    | .finish j =>
      let key := if j.val = 0 then (7 : Fin 9) else if j.val = 1 then 6 else 1
      .peek key (fun _ a => a)
        (.branch Option.isSome
          (.pop key (fun v _ => v) (.push 8 (fun v => v.getD false) (.goto (fun _ => .finish j))))
          (if j.val = 0 then .push 8 (fun _ => false) (.goto (fun _ => .finish 1))
            else if j.val = 1 then .goto (fun _ => .finish 2)
            else .load (fun _ => none) .halt))

structure Data where
  input : Str := []
  header : Str := []
  wires : Fin 3 → Str := fun _ => []
  tmp : Str := []
  count : Str := []
  body : Str := []
  output : Str := []

def Data.stacks (d : Data) : Fin 9 → Str :=
  ![d.input, d.header, d.wires 0, d.wires 1, d.wires 2, d.tmp, d.count, d.body, d.output]

def cfg (l : Label) (v : Option Bool) (d : Data) : machine.Cfg := ⟨some l, v, d.stacks⟩

lemma read_true_step (kind : Bool) (j : Fin 3) (v : Option Bool) (d : Data) (s : Str) :
    machine.step (cfg (.read kind j) v {d with input := true :: s}) =
      some (cfg (.read kind j) (some true)
        {d with input := s, wires := Function.update d.wires j (true :: d.wires j)}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, addrKey, TM2.stepAux]
  all_goals
    funext k
    fin_cases k <;> simp

lemma read_false_step (kind : Bool) (j : Fin 3) (v : Option Bool) (d : Data) (s : Str) :
    machine.step (cfg (.read kind j) v {d with input := false :: s}) =
      some (cfg (nextRead kind j) (some false) {d with input := s}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, addrKey, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma read_run (kind : Bool) (j : Fin 3) (v : Option Bool) (d : Data) (w : ℕ) (tail : Str) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (some (cfg (.read kind j) v {d with input := encNat w ++ tail})) =
      some (cfg (nextRead kind j) (some false)
        {d with input := tail, wires := Function.update d.wires j (List.replicate w true ++ d.wires j)}) := by
  induction w generalizing v d with
  | zero => simpa [encNat] using read_false_step kind j v d tail
  | succ w ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (machine.step (cfg (.read kind j) v {d with input := true :: (encNat w ++ tail)})) = _
    rw [read_true_step]
    have hrep : List.replicate w true ++ true :: d.wires j =
        List.replicate (w + 1) true ++ d.wires j := by
      rw [List.replicate_add]; simp
    simpa only [Function.update_self, Function.update_idem, hrep] using
      ih (some true) {d with wires := Function.update d.wires j (true :: d.wires j)}

lemma copy_scan_true_step (kind : Bool) (i : Fin 128) (j : Fin 3) (v : Option Bool)
    (d : Data) (s : Str) :
    machine.step (cfg (.copy kind i j false) v
      {d with wires := Function.update d.wires j (true :: s)}) =
      some (cfg (.copy kind i j false) (some true)
        {d with wires := Function.update d.wires j s, tmp := true :: d.tmp, body := true :: d.body}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, addrKey, TM2.stepAux]
  all_goals
    funext k
    fin_cases k <;> simp

lemma copy_scan_nil_step (kind : Bool) (i : Fin 128) (j : Fin 3) (v : Option Bool) (d : Data) :
    machine.step (cfg (.copy kind i j false) v {d with wires := Function.update d.wires j []}) =
      some (cfg (.copy kind i j true) none
        {d with wires := Function.update d.wires j [], body := false :: d.body}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, addrKey, TM2.stepAux]
  all_goals
    funext k
    fin_cases k <;> simp

lemma copy_restore_true_step (kind : Bool) (i : Fin 128) (j : Fin 3) (v : Option Bool)
    (d : Data) (s : Str) :
    machine.step (cfg (.copy kind i j true) v {d with tmp := true :: s}) =
      some (cfg (.copy kind i j true) (some true)
        {d with tmp := s, wires := Function.update d.wires j (true :: d.wires j)}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, addrKey, TM2.stepAux]
  all_goals
    funext k
    fin_cases k <;> simp

lemma copy_restore_nil_step (kind : Bool) (i : Fin 128) (j : Fin 3) (v : Option Bool) (d : Data) :
    machine.step (cfg (.copy kind i j true) v {d with tmp := []}) =
      some (cfg (.emit kind (nextEmit i)) none {d with tmp := []}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, addrKey, TM2.stepAux]

lemma copy_scan_run (kind : Bool) (i : Fin 128) (j : Fin 3) (v : Option Bool)
    (d : Data) (w : ℕ) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (some (cfg (.copy kind i j false) v {d with wires := Function.update d.wires j (List.replicate w true)})) =
      some (cfg (.copy kind i j true) none
        {d with wires := Function.update d.wires j [], tmp := List.replicate w true ++ d.tmp, body := false :: (List.replicate w true ++ d.body)}) := by
  induction w generalizing v d with
  | zero => simpa using copy_scan_nil_step kind i j v d
  | succ w ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (machine.step (cfg (.copy kind i j false) v
        {d with wires := Function.update d.wires j (true :: List.replicate w true)})) = _
    rw [copy_scan_true_step]
    have ht : List.replicate w true ++ true :: d.tmp = List.replicate (w + 1) true ++ d.tmp := by
      rw [List.replicate_add]; simp
    have hb : List.replicate w true ++ true :: d.body = List.replicate (w + 1) true ++ d.body := by
      rw [List.replicate_add]; simp
    simpa only [Function.update_idem, ht, hb] using ih (some true)
      {d with tmp := true :: d.tmp, body := true :: d.body}

lemma copy_restore_run (kind : Bool) (i : Fin 128) (j : Fin 3) (v : Option Bool)
    (d : Data) (w : ℕ) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (some (cfg (.copy kind i j true) v {d with tmp := List.replicate w true})) =
      some (cfg (.emit kind (nextEmit i)) none
        {d with tmp := [], wires := Function.update d.wires j (List.replicate w true ++ d.wires j)}) := by
  induction w generalizing v d with
  | zero => simpa using copy_restore_nil_step kind i j v d
  | succ w ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (machine.step (cfg (.copy kind i j true) v {d with tmp := true :: List.replicate w true})) = _
    rw [copy_restore_true_step]
    have hr : List.replicate w true ++ true :: d.wires j = List.replicate (w + 1) true ++ d.wires j := by
      rw [List.replicate_add]; simp
    simpa only [Function.update_self, Function.update_idem, hr] using ih (some true)
      {d with wires := Function.update d.wires j (true :: d.wires j)}

lemma copy_address_run (kind : Bool) (i : Fin 128) (j : Fin 3) (v : Option Bool)
    (d : Data) (w : ℕ) (hw : d.wires j = List.replicate w true) (htmp : d.tmp = []) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[2 * w + 2]
      (some (cfg (.copy kind i j false) v d)) =
      some (cfg (.emit kind (nextEmit i)) none {d with body := (encNat w).reverse ++ d.body}) := by
  have hd : {d with wires := Function.update d.wires j (List.replicate w true)} = d := by
    rw [← hw, Function.update_eq_self]
  have hs := copy_scan_run kind i j v d w
  rw [hd] at hs
  rw [show 2 * w + 2 = (w + 1) + (w + 1) by omega, Function.iterate_add_apply, hs]
  simp only [htmp, List.append_nil]
  have hr := copy_restore_run kind i j none
    {d with wires := Function.update d.wires j [], body := false :: (List.replicate w true ++ d.body)} w
  have hu : Function.update d.wires j (List.replicate w true) = d.wires := by
    rw [← hw, Function.update_eq_self]
  simpa only [Function.update_self, Function.update_idem, List.nil_append, List.append_nil, hu,
    encNat, List.reverse_append, List.reverse_singleton, List.reverse_replicate,
    List.singleton_append, List.cons_append, htmp] using hr

def nextClear (j : Fin 3) : Label :=
  if j.val = 0 then .clear 1 else if j.val = 1 then .gate else .finish 0

lemma discard_true_step (v : Option Bool) (d : Data) (s : Str) :
    machine.step (cfg .discardCount v {d with input := true :: s}) =
      some (cfg .discardCount (some true) {d with input := s}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma discard_false_step (v : Option Bool) (d : Data) (s : Str) :
    machine.step (cfg .discardCount v {d with input := false :: s}) =
      some (cfg .gate (some false) {d with input := s}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma discard_run (v : Option Bool) (d : Data) (w : ℕ) (tail : Str) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (some (cfg .discardCount v {d with input := encNat w ++ tail})) =
      some (cfg .gate (some false) {d with input := tail}) := by
  induction w generalizing v d with
  | zero => simpa [encNat] using discard_false_step v d tail
  | succ w ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (machine.step (cfg .discardCount v {d with input := true :: (encNat w ++ tail)})) = _
    rw [discard_true_step]
    exact ih (some true) d

lemma gate_H_step (v : Option Bool) (d : Data) (s : Str) :
    machine.step (cfg .gate v {d with input := false :: s}) =
      some (cfg (.read false 0) (some false) {d with input := s}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma gate_CP_step (v : Option Bool) (d : Data) (s : Str) :
    machine.step (cfg .gate v {d with input := true :: false :: s}) =
      some (cfg (.read true 0) (some true) {d with input := s}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma gate_nil_step (v : Option Bool) (d : Data) :
    machine.step (cfg .gate v {d with input := []}) = some (cfg (.clear 2) none {d with input := []}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]

lemma clear_true_step (j : Fin 3) (v : Option Bool) (d : Data) (s : Str) :
    machine.step (cfg (.clear j) v {d with wires := Function.update d.wires j (true :: s)}) =
      some (cfg (.clear j) (some true) {d with wires := Function.update d.wires j s}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, addrKey]
  all_goals
    funext k
    fin_cases k <;> simp

lemma clear_nil_step (j : Fin 3) (v : Option Bool) (d : Data) :
    machine.step (cfg (.clear j) v {d with wires := Function.update d.wires j []}) =
      some (cfg (nextClear j) none {d with wires := Function.update d.wires j []}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, addrKey, nextClear]

lemma clear_run (j : Fin 3) (v : Option Bool) (d : Data) (w : ℕ) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (some (cfg (.clear j) v {d with wires := Function.update d.wires j (List.replicate w true)})) =
      some (cfg (nextClear j) none {d with wires := Function.update d.wires j []}) := by
  induction w generalizing v d with
  | zero => simpa using clear_nil_step j v d
  | succ w ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (machine.step (cfg (.clear j) v {d with wires := Function.update d.wires j (true :: List.replicate w true)})) = _
    rw [clear_true_step]
    exact ih (some true) d

def tokenBits (a : Fin 3 → ℕ) : Token → Str
  | .bit b => [b]
  | .addr j => encNat (a j)
  | .count => []

def tokenCount : Token → ℕ
  | .count => 1
  | _ => 0

def tokenCost (a : Fin 3 → ℕ) : Token → ℕ
  | .addr j => 2 * a j + 3
  | _ => 1

def execToken (a : Fin 3 → ℕ) (t : Token) (d : Data) : Data :=
  {d with body := (tokenBits a t).reverse ++ d.body, count := List.replicate (tokenCount t) true ++ d.count}

def execTokens (a : Fin 3 → ℕ) : List Token → Data → Data
  | [], d => d
  | t :: ts, d => execTokens a ts (execToken a t d)

lemma emit_bit_step (kind : Bool) (i : Fin 128) (b : Bool) (h : (plan kind)[i.val]? = some (.bit b))
    (v : Option Bool) (d : Data) :
    machine.step (cfg (.emit kind i) v d) =
      some (cfg (.emit kind (nextEmit i)) none {d with body := b :: d.body}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, h]
  funext k
  fin_cases k <;> simp

lemma emit_count_step (kind : Bool) (i : Fin 128) (h : (plan kind)[i.val]? = some .count)
    (v : Option Bool) (d : Data) :
    machine.step (cfg (.emit kind i) v d) =
      some (cfg (.emit kind (nextEmit i)) none {d with count := true :: d.count}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, h]
  funext k
  fin_cases k <;> simp

lemma emit_addr_step (kind : Bool) (i : Fin 128) (j : Fin 3) (h : (plan kind)[i.val]? = some (.addr j))
    (v : Option Bool) (d : Data) :
    machine.step (cfg (.emit kind i) v d) = some (cfg (.copy kind i j false) none d) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, h]

lemma emit_none_step (kind : Bool) (i : Fin 128) (h : (plan kind)[i.val]? = none)
    (v : Option Bool) (d : Data) :
    machine.step (cfg (.emit kind i) v d) = some (cfg (.clear 0) none d) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, h]

lemma emit_token_run (kind : Bool) (i : Fin 128) (t : Token) (h : (plan kind)[i.val]? = some t)
    (v : Option Bool) (d : Data) (a : Fin 3 → ℕ)
    (hw : ∀ j, d.wires j = List.replicate (a j) true) (htmp : d.tmp = []) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[tokenCost a t]
      (some (cfg (.emit kind i) v d)) =
      some (cfg (.emit kind (nextEmit i)) none (execToken a t d)) := by
  cases t with
  | bit b =>
    change machine.step (cfg (.emit kind i) v d) = _
    simpa only [execToken, tokenBits, tokenCount, List.reverse_singleton, List.singleton_append,
      List.replicate_zero, List.nil_append] using emit_bit_step kind i b h v d
  | count =>
    change machine.step (cfg (.emit kind i) v d) = _
    simpa only [execToken, tokenBits, tokenCount, List.reverse_nil, List.nil_append,
      List.replicate_one, List.singleton_append] using emit_count_step kind i h v d
  | addr j =>
    change (fun o : Option machine.Cfg => o.bind machine.step)^[2 * a j + 3] _ = _
    rw [show 2 * a j + 3 = (2 * a j + 2) + 1 by omega, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[2 * a j + 2]
      (machine.step (cfg (.emit kind i) v d)) = _
    rw [emit_addr_step kind i j h, copy_address_run kind i j none d (a j) (hw j) htmp]
    rfl

lemma emit_suffix_run (kind : Bool) (ts : List Token) :
    ∀ (pre : List Token) (hp : plan kind = pre ++ ts) (i : Fin 128) (hi : i.val = pre.length)
      (v : Option Bool) (d : Data) (a : Fin 3 → ℕ)
      (hw : ∀ j, d.wires j = List.replicate (a j) true) (htmp : d.tmp = []),
    (fun o : Option machine.Cfg => o.bind machine.step)^[(ts.map (tokenCost a)).sum + 1]
      (some (cfg (.emit kind i) v d)) =
      some (cfg (.clear 0) none (execTokens a ts d)) := by
  induction ts with
  | nil =>
    intro pre hp i hi v d a hw htmp
    change machine.step (cfg (.emit kind i) v d) = _
    apply emit_none_step
    rw [hi, show plan kind = pre by simpa using hp]
    simp
  | cons t ts ih =>
    intro pre hp i hi v d a hw htmp
    have hget : (plan kind)[i.val]? = some t := by
      rw [hi, hp, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hn : (nextEmit i).val = (pre ++ [t]).length := by
      have hb := plan_bound kind
      rw [hp, List.length_append, List.length_cons] at hb
      simp only [nextEmit, Fin.val_ofNat, List.length_append, List.length_singleton]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [List.map_cons, List.sum_cons]
    rw [show tokenCost a t + (ts.map (tokenCost a)).sum + 1 =
        ((ts.map (tokenCost a)).sum + 1) + tokenCost a t by omega,
      Function.iterate_add_apply, emit_token_run kind i t hget v d a hw htmp]
    exact ih (pre ++ [t]) (by simpa only [List.append_assoc, List.singleton_append] using hp)
      (nextEmit i) hn none (execToken a t d) a hw htmp

lemma emit_plan_run (kind : Bool) (v : Option Bool) (d : Data) (a : Fin 3 → ℕ)
    (hw : ∀ j, d.wires j = List.replicate (a j) true) (htmp : d.tmp = []) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[((plan kind).map (tokenCost a)).sum + 1]
      (some (cfg (.emit kind 0) v d)) =
      some (cfg (.clear 0) none (execTokens a (plan kind) d)) :=
  emit_suffix_run kind (plan kind) [] rfl 0 rfl v d a hw htmp

lemma execTokens_effect (a : Fin 3 → ℕ) (ts : List Token) (d : Data) :
    execTokens a ts d =
      {d with body := (ts.flatMap (tokenBits a)).reverse ++ d.body, count := List.replicate ((ts.map tokenCount).sum) true ++ d.count} := by
  induction ts generalizing d with
  | nil => simp [execTokens]
  | cons t ts ih =>
    rw [execTokens, ih]
    simp only [execToken, List.flatMap_cons, List.reverse_append, List.append_assoc,
      List.map_cons, List.sum_cons]
    have hc : List.replicate ((ts.map tokenCount).sum) true ++
        (List.replicate (tokenCount t) true ++ d.count) =
        List.replicate (tokenCount t + (ts.map tokenCount).sum) true ++ d.count := by
      rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm]
    rw [hc]

lemma clear_actual_run (j : Fin 3) (v : Option Bool) (d : Data) (w : ℕ)
    (hw : d.wires j = List.replicate w true) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[w + 1]
      (some (cfg (.clear j) v d)) =
      some (cfg (nextClear j) none {d with wires := Function.update d.wires j []}) := by
  have hd : {d with wires := Function.update d.wires j (List.replicate w true)} = d := by
    rw [← hw, Function.update_eq_self]
  have h := clear_run j v d w
  rwa [hd] at h

lemma finish_body_cons (v : Option Bool) (d : Data) (b : Bool) (s : Str) :
    machine.step (cfg (.finish 0) v {d with body := b :: s}) =
      some (cfg (.finish 0) (some b) {d with body := s, output := b :: d.output}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma finish_body_nil (v : Option Bool) (d : Data) :
    machine.step (cfg (.finish 0) v {d with body := []}) =
      some (cfg (.finish 1) none {d with body := [], output := false :: d.output}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma finish_count_cons (v : Option Bool) (d : Data) (b : Bool) (s : Str) :
    machine.step (cfg (.finish 1) v {d with count := b :: s}) =
      some (cfg (.finish 1) (some b) {d with count := s, output := b :: d.output}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma finish_count_nil (v : Option Bool) (d : Data) :
    machine.step (cfg (.finish 1) v {d with count := []}) =
      some (cfg (.finish 2) none {d with count := []}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]

lemma finish_header_cons (v : Option Bool) (d : Data) (b : Bool) (s : Str) :
    machine.step (cfg (.finish 2) v {d with header := b :: s}) =
      some (cfg (.finish 2) (some b) {d with header := s, output := b :: d.output}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma finish_header_nil (v : Option Bool) (d : Data) :
    machine.step (cfg (.finish 2) v {d with header := []}) =
      some (⟨none, none, ({d with header := []} : Data).stacks⟩ : machine.Cfg) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]

lemma finish_body_run (v : Option Bool) (d : Data) (s : Str) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[s.length + 1]
      (some (cfg (.finish 0) v {d with body := s})) =
      some (cfg (.finish 1) none {d with body := [], output := false :: (s.reverse ++ d.output)}) := by
  induction s generalizing v d with
  | nil => simpa using finish_body_nil v d
  | cons b s ih =>
    rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[s.length + 1]
      (machine.step (cfg (.finish 0) v {d with body := b :: s})) = _
    rw [finish_body_cons]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih (some b) {d with output := b :: d.output}

lemma finish_count_run (v : Option Bool) (d : Data) (s : Str) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[s.length + 1]
      (some (cfg (.finish 1) v {d with count := s})) =
      some (cfg (.finish 2) none {d with count := [], output := s.reverse ++ d.output}) := by
  induction s generalizing v d with
  | nil => simpa using finish_count_nil v d
  | cons b s ih =>
    rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[s.length + 1]
      (machine.step (cfg (.finish 1) v {d with count := b :: s})) = _
    rw [finish_count_cons]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih (some b) {d with output := b :: d.output}

lemma finish_header_run (v : Option Bool) (d : Data) (s : Str) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[s.length + 1]
      (some (cfg (.finish 2) v {d with header := s})) =
      some (⟨none, none, ({d with header := [], output := s.reverse ++ d.output} : Data).stacks⟩ : machine.Cfg) := by
  induction s generalizing v d with
  | nil => simpa using finish_header_nil v d
  | cons b s ih =>
    rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option machine.Cfg => o.bind machine.step)^[s.length + 1]
      (machine.step (cfg (.finish 2) v {d with header := b :: s})) = _
    rw [finish_header_cons]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih (some b) {d with output := b :: d.output}

def nextHeader (j : Fin 3) : Label :=
  if j.val < 2 then .headerStart (Fin.ofNat 3 (j.val + 1)) else .discardCount

def capture (j : Fin 3) (w : ℕ) (u : Fin 3 → Str) : Fin 3 → Str :=
  if j.val < 2 then Function.update u 2 (List.replicate w true ++ u 2) else u

@[simp] lemma capture_zero (j : Fin 3) (u : Fin 3 → Str) : capture j 0 u = u := by
  simp [capture]

lemma replicate_cons (w : ℕ) (s : Str) :
    List.replicate w true ++ true :: s = List.replicate (w + 1) true ++ s := by
  rw [List.replicate_add]; simp

lemma capture_succ (j : Fin 3) (w : ℕ) (u : Fin 3 → Str) :
    capture j w (capture j 1 u) = capture j (w + 1) u := by
  by_cases hj : j.val < 2
  · simp [capture, hj, Function.update_idem, replicate_cons]
  · simp [capture, hj]

lemma header_start_step (j : Fin 3) (v : Option Bool) (d : Data) :
    machine.step (cfg (.headerStart j) v d) =
      some (cfg (.header j) v {d with header := true :: d.header}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma header_true_step (j : Fin 3) (v : Option Bool) (d : Data) (s : Str) :
    machine.step (cfg (.header j) v {d with input := true :: s}) =
      some (cfg (.header j) (some true)
        {d with input := s, header := true :: d.header, wires := capture j 1 d.wires}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, capture, addrKey]
  all_goals
    funext k
    fin_cases k <;> simp

lemma header_false_step (j : Fin 3) (v : Option Bool) (d : Data) (s : Str) :
    machine.step (cfg (.header j) v {d with input := false :: s}) =
      some (cfg (nextHeader j) (some false) {d with input := s, header := false :: d.header}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, nextHeader]
  funext k
  fin_cases k <;> simp

lemma header_run (j : Fin 3) (v : Option Bool) (d : Data) (w : ℕ) (tail : Str) :
    (fun q : Option machine.Cfg => q.bind machine.step)^[w + 1]
      (some (cfg (.header j) v {d with input := encNat w ++ tail})) =
      some (cfg (nextHeader j) (some false)
        {d with input := tail, header := (encNat w).reverse ++ d.header, wires := capture j w d.wires}) := by
  induction w generalizing v d with
  | zero =>
    change machine.step (cfg (.header j) v {d with input := encNat 0 ++ tail}) = _
    simpa only [encNat, List.replicate_zero, List.nil_append, List.reverse_singleton,
      List.singleton_append, capture_zero] using header_false_step j v d tail
  | succ w ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun q : Option machine.Cfg => q.bind machine.step)^[w + 1]
      (machine.step (cfg (.header j) v {d with input := true :: (encNat w ++ tail)})) = _
    rw [header_true_step]
    have hr : (encNat w).reverse ++ true :: d.header = (encNat (w + 1)).reverse ++ d.header := by
      simpa only [encNat, List.reverse_append, List.reverse_singleton, List.reverse_replicate,
        List.singleton_append, List.cons_append, List.nil_append] using congrArg (List.cons false) (replicate_cons w d.header)
    simpa only [hr, capture_succ] using ih (some true)
      {d with header := true :: d.header, wires := capture j 1 d.wires}

lemma header_offset_run (j : Fin 3) (v : Option Bool) (d : Data) (w : ℕ) (tail : Str) :
    (fun q : Option machine.Cfg => q.bind machine.step)^[w + 2]
      (some (cfg (.headerStart j) v {d with input := encNat w ++ tail})) =
      some (cfg (nextHeader j) (some false)
        {d with input := tail, header := (encNat (w + 1)).reverse ++ d.header, wires := capture j w d.wires}) := by
  rw [show w + 2 = (w + 1) + 1 by omega, Function.iterate_succ_apply]
  change (fun q : Option machine.Cfg => q.bind machine.step)^[w + 1]
    (machine.step (cfg (.headerStart j) v {d with input := encNat w ++ tail})) = _
  rw [header_start_step]
  have h := header_run j v {d with header := true :: d.header} w tail
  simpa only [encNat, List.reverse_append, List.reverse_singleton, List.reverse_replicate,
    List.singleton_append, List.cons_append, List.nil_append, replicate_cons] using h

def baseWires (N : ℕ) : Fin 3 → Str := fun j => if j = 2 then List.replicate N true else []

def rawInstr (kind : Bool) (a : Fin 3 → ℕ) : RawEncoding.Instruction :=
  if kind then ⟨1, [a 0, a 1]⟩ else ⟨0, [a 0]⟩

def bodyCode (kind : Bool) (a : Fin 3 → ℕ) : Str :=
  (dyadicCompileRawInstr (a 2) (rawInstr kind a)).flatMap RawEncoding.Instruction.encode

lemma plan_bits (kind : Bool) (a : Fin 3 → ℕ) :
    (plan kind).flatMap (tokenBits a) = bodyCode kind a := by
  cases kind <;> simp [plan, onePlan, phasePlan, toffoliPlan, tokenBits, bodyCode, rawInstr,
    dyadicCompileRawInstr, RawEncoding.Instruction.encode, List.append_assoc, encNat, List.replicate_succ]

lemma plan_count (kind : Bool) : ((plan kind).map tokenCount).sum = if kind then 4 else 1 := by
  cases kind <;> decide

lemma plan_cost_bound (kind : Bool) (a : Fin 3 → ℕ) :
    ((plan kind).map (tokenCost a)).sum ≤ 100 * (a 0 + a 1 + a 2 + 1) := by
  cases kind <;> simp [plan, onePlan, phasePlan, toffoliPlan, tokenCost] <;> omega

lemma exec_plan_effect (kind : Bool) (a : Fin 3 → ℕ) (d : Data) :
    execTokens a (plan kind) d =
      {d with body := (bodyCode kind a).reverse ++ d.body, count := List.replicate (if kind then 4 else 1) true ++ d.count} := by
  rw [execTokens_effect, plan_bits, plan_count]

lemma clear_sources_run (a : Fin 3 → ℕ) (v : Option Bool) (d : Data)
    (hw : ∀ j, d.wires j = List.replicate (a j) true) :
    (fun q : Option machine.Cfg => q.bind machine.step)^[a 0 + a 1 + 2]
      (some (cfg (.clear 0) v d)) =
      some (cfg .gate none {d with wires := baseWires (a 2)}) := by
  rw [show a 0 + a 1 + 2 = (a 1 + 1) + (a 0 + 1) by omega, Function.iterate_add_apply,
    clear_actual_run 0 v d (a 0) (hw 0)]
  change (fun q : Option machine.Cfg => q.bind machine.step)^[a 1 + 1]
    (some (cfg (.clear 1) none {d with wires := Function.update d.wires 0 []})) = _
  rw [clear_actual_run 1 none _ (a 1) (by simpa using hw 1)]
  congr 1; congr 2; funext j; fin_cases j <;> simp [baseWires, hw]

lemma rawInstr_H_encode (w N : ℕ) (tail : Str) :
    (rawInstr false ![w, 0, N]).encode ++ tail = false :: (encNat w ++ tail) := by
  simp [rawInstr, RawEncoding.Instruction.encode, encNat, List.append_assoc]

lemma rawInstr_CP_encode (a : Fin 3 → ℕ) (tail : Str) :
    (rawInstr true a).encode ++ tail = true :: false :: (encNat (a 0) ++ (encNat (a 1) ++ tail)) := by
  simp [rawInstr, RawEncoding.Instruction.encode, encNat, List.append_assoc]

lemma parse_H_run (v : Option Bool) (d : Data) (w N : ℕ) (tail : Str)
    (hc : d.wires = baseWires N) :
    (fun q : Option machine.Cfg => q.bind machine.step)^[w + 2]
      (some (cfg .gate v {d with input := (rawInstr false ![w, 0, N]).encode ++ tail})) =
      some (cfg (.emit false 0) (some false)
        {d with input := tail, wires := fun j => List.replicate (![w, 0, N] j) true}) := by
  rw [rawInstr_H_encode, show w + 2 = (w + 1) + 1 by omega, Function.iterate_succ_apply]
  change (fun q : Option machine.Cfg => q.bind machine.step)^[w + 1]
    (machine.step (cfg .gate v {d with input := false :: (encNat w ++ tail)})) = _
  rw [gate_H_step, read_run false 0 (some false) d w tail]
  congr 1; congr 2; funext j; fin_cases j <;> simp [hc, baseWires]

lemma parse_CP_run (v : Option Bool) (d : Data) (a : Fin 3 → ℕ) (tail : Str)
    (hc : d.wires = baseWires (a 2)) :
    (fun q : Option machine.Cfg => q.bind machine.step)^[a 0 + a 1 + 3]
      (some (cfg .gate v {d with input := (rawInstr true a).encode ++ tail})) =
      some (cfg (.emit true 0) (some false)
        {d with input := tail, wires := fun j => List.replicate (a j) true}) := by
  rw [rawInstr_CP_encode, show a 0 + a 1 + 3 = (a 1 + 1) + ((a 0 + 1) + 1) by omega,
    Function.iterate_add_apply _ (a 1 + 1) ((a 0 + 1) + 1), Function.iterate_add_apply _ (a 0 + 1) 1]
  change (fun q : Option machine.Cfg => q.bind machine.step)^[a 1 + 1]
    ((fun q : Option machine.Cfg => q.bind machine.step)^[a 0 + 1]
      (machine.step (cfg .gate v {d with input := true :: false :: (encNat (a 0) ++ (encNat (a 1) ++ tail))}))) = _
  rw [gate_CP_step, read_run true 0 (some true) d (a 0) _]
  change (fun q : Option machine.Cfg => q.bind machine.step)^[a 1 + 1]
    (some (cfg (.read true 1) (some false)
      {d with input := encNat (a 1) ++ tail, wires := Function.update d.wires 0 (List.replicate (a 0) true ++ d.wires 0)})) = _
  rw [read_run true 1 (some false) {d with wires := Function.update d.wires 0 (List.replicate (a 0) true ++ d.wires 0)} (a 1) tail]
  congr 1; congr 2; funext j; fin_cases j <;> simp [hc, baseWires]

def parseTime (kind : Bool) (a : Fin 3 → ℕ) : ℕ :=
  if kind then a 0 + a 1 + 3 else a 0 + 2

def gateTime (kind : Bool) (a : Fin 3 → ℕ) : ℕ :=
  parseTime kind a + (((plan kind).map (tokenCost a)).sum + 1) + (a 0 + a 1 + 2)

lemma parse_gate_run (kind : Bool) (v : Option Bool) (d : Data) (a : Fin 3 → ℕ) (tail : Str)
    (hc : d.wires = baseWires (a 2)) (hz : kind = false → a 1 = 0) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[parseTime kind a]
      (some (cfg .gate v {d with input := (rawInstr kind a).encode ++ tail})) =
      some (cfg (.emit kind 0) (some false)
        {d with input := tail, wires := fun j => List.replicate (a j) true}) := by
  cases kind with
  | false =>
    have h1 := hz rfl
    have ha : a = ![a 0, 0, a 2] := by funext j; fin_cases j <;> simp [h1]
    rw [ha]; exact parse_H_run v d (a 0) (a 2) tail hc
  | true => exact parse_CP_run v d a tail hc

lemma gate_run (kind : Bool) (v : Option Bool) (d : Data) (a : Fin 3 → ℕ) (tail : Str)
    (hc : d.wires = baseWires (a 2)) (htmp : d.tmp = [])
    (hz : kind = false → a 1 = 0) :
    (fun o : Option machine.Cfg => o.bind machine.step)^[gateTime kind a]
      (some (cfg .gate v {d with input := (rawInstr kind a).encode ++ tail})) =
      some (cfg .gate none {d with input := tail, body := (bodyCode kind a).reverse ++ d.body, count := List.replicate (if kind then 4 else 1) true ++ d.count}) := by
  rw [gateTime, show parseTime kind a + (((plan kind).map (tokenCost a)).sum + 1) + (a 0 + a 1 + 2) =
      (a 0 + a 1 + 2) + ((((plan kind).map (tokenCost a)).sum + 1) + parseTime kind a) by omega,
    Function.iterate_add_apply _ (a 0 + a 1 + 2) _,
    Function.iterate_add_apply _ (((plan kind).map (tokenCost a)).sum + 1) _,
    parse_gate_run kind v d a tail hc hz]
  rw [emit_plan_run kind (some false) {d with input := tail, wires := fun j => List.replicate (a j) true}
    a (fun _ => rfl) htmp, exec_plan_effect]
  simpa only [hc] using clear_sources_run a none
    {d with input := tail, wires := fun j => List.replicate (a j) true, body := (bodyCode kind a).reverse ++ d.body, count := List.replicate (if kind then 4 else 1) true ++ d.count}
    (fun _ => rfl)

abbrev Recipe := Bool × (Fin 3 → ℕ)
def Recipe.Valid (r : Recipe) : Prop := r.1 = false → r.2 1 = 0

def sourceBody (rs : List Recipe) : Str := rs.flatMap (fun r => (rawInstr r.1 r.2).encode)
def targetBody (rs : List Recipe) : Str := rs.flatMap (fun r => bodyCode r.1 r.2)
def targetCount (rs : List Recipe) : ℕ := (rs.map (fun r => if r.1 then 4 else 1)).sum
def bodyTime (rs : List Recipe) : ℕ := (rs.map (fun r => gateTime r.1 r.2)).sum

lemma body_run (N : ℕ) (rs : List Recipe) : ∀ (v : Option Bool) (d : Data) (tail : Str)
    (hc : d.wires = baseWires N) (htmp : d.tmp = []) (hv : ∀ r ∈ rs, r.Valid ∧ r.2 2 = N),
    (fun q : Option machine.Cfg => q.bind machine.step)^[bodyTime rs]
      (some (cfg .gate v {d with input := sourceBody rs ++ tail})) =
      some (cfg .gate (if rs = [] then v else none)
        {d with input := tail, body := (targetBody rs).reverse ++ d.body, count := List.replicate (targetCount rs) true ++ d.count}) := by
  induction rs with
  | nil => intro v d tail hc htmp hv; simp [bodyTime, sourceBody, targetBody, targetCount]
  | cons r rs ih =>
    intro v d tail hc htmp hv
    simp only [bodyTime, List.map_cons, List.sum_cons, sourceBody, List.flatMap_cons, List.append_assoc]
    rw [Nat.add_comm (gateTime r.1 r.2), Function.iterate_add_apply]
    have hg := gate_run r.1 v d r.2 (sourceBody rs ++ tail)
      (by rw [(hv r (by simp)).2]; exact hc) htmp (hv r (by simp)).1
    simp only [sourceBody] at hg
    rw [hg]
    have htail := ih none
      {d with body := (bodyCode r.1 r.2).reverse ++ d.body, count := List.replicate (if r.1 then 4 else 1) true ++ d.count}
      tail hc htmp (fun q hq => hv q (by simp [hq]))
    simp only [bodyTime, sourceBody] at htail
    rw [htail]
    simp only [targetBody, List.flatMap_cons, List.reverse_append, List.append_assoc,
      targetCount, List.map_cons, List.sum_cons, List.cons_ne_nil, if_false, ite_self]
    have hcnt : List.replicate ((rs.map (fun q => if q.1 then 4 else 1)).sum) true ++
        (List.replicate (if r.1 then 4 else 1) true ++ d.count) =
        List.replicate ((if r.1 then 4 else 1) + (rs.map (fun q => if q.1 then 4 else 1)).sum) true ++ d.count := by
      rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm]
    rw [hcnt]

lemma rawInstr_length (kind : Bool) (a : Fin 3 → ℕ) :
    (rawInstr kind a).encode.length = if kind then a 0 + a 1 + 4 else a 0 + 2 := by
  cases kind <;> simp [rawInstr, RawEncoding.Instruction.encode, RawEncoding.encNat_length] <;> omega

lemma gateTime_bound (kind : Bool) (a : Fin 3 → ℕ) (hz : kind = false → a 1 = 0) :
    gateTime kind a ≤ 1000 * ((rawInstr kind a).encode.length + a 2 + 1) := by
  have hp := plan_cost_bound kind a
  rw [rawInstr_length]
  unfold gateTime parseTime
  cases kind with
  | false => have h1 := hz rfl; simp only [Bool.false_eq_true, if_false, h1] at hp ⊢; omega
  | true => simp only [if_true] at hp ⊢; omega

lemma tokenBits_length_le (a : Fin 3 → ℕ) (t : Token) :
    (tokenBits a t).length ≤ tokenCost a t := by
  cases t <;> simp [tokenBits, tokenCost, RawEncoding.encNat_length] <;> omega

lemma bodyCode_length_bound (kind : Bool) (a : Fin 3 → ℕ) (hz : kind = false → a 1 = 0) :
    (bodyCode kind a).length ≤ 200 * ((rawInstr kind a).encode.length + a 2 + 1) := by
  have hp := plan_cost_bound kind a
  rw [← plan_bits, List.length_flatMap]
  have hb : ((plan kind).map (fun t => (tokenBits a t).length)).sum ≤
      ((plan kind).map (tokenCost a)).sum := List.sum_le_sum (fun t _ => tokenBits_length_le a t)
  rw [rawInstr_length]
  cases kind with
  | false => have h1 := hz rfl; simp only [Bool.false_eq_true, if_false, h1] at hp ⊢; omega
  | true => simp only [if_true] at hp ⊢; omega

lemma bodyTime_bound (N : ℕ) (rs : List Recipe) (hv : ∀ r ∈ rs, r.Valid ∧ r.2 2 = N) :
    bodyTime rs ≤ 1000 * ((sourceBody rs).length + rs.length * (N + 1)) := by
  induction rs with
  | nil => simp [bodyTime, sourceBody]
  | cons r rs ih =>
    have hg := gateTime_bound r.1 r.2 (hv r (by simp)).1
    rw [(hv r (by simp)).2] at hg
    have hi := ih (fun q hq => hv q (by simp [hq]))
    simp only [bodyTime, List.map_cons, List.sum_cons, sourceBody, List.flatMap_cons, List.length_append,
      List.length_cons] at *
    have hm : (rs.length + 1) * (N + 1) = rs.length * (N + 1) + (N + 1) := by ring
    rw [hm]; omega

lemma targetBody_length_bound (N : ℕ) (rs : List Recipe) (hv : ∀ r ∈ rs, r.Valid ∧ r.2 2 = N) :
    (targetBody rs).length ≤ 200 * ((sourceBody rs).length + rs.length * (N + 1)) := by
  induction rs with
  | nil => simp [targetBody, sourceBody]
  | cons r rs ih =>
    have hg := bodyCode_length_bound r.1 r.2 (hv r (by simp)).1
    rw [(hv r (by simp)).2] at hg
    have hi := ih (fun q hq => hv q (by simp [hq]))
    simp only [targetBody, sourceBody, List.flatMap_cons, List.length_append, List.length_cons] at *
    have hm : (rs.length + 1) * (N + 1) = rs.length * (N + 1) + (N + 1) := by ring
    rw [hm]; omega

lemma targetCount_bound (rs : List Recipe) : targetCount rs ≤ 4 * rs.length := by
  induction rs with
  | nil => simp [targetCount]
  | cons r rs ih =>
    simp only [targetCount, List.map_cons, List.sum_cons, List.length_cons] at *
    split_ifs <;> omega

def sourceHeader (m a o : ℕ) : Str := encNat m ++ encNat a ++ encNat o
def targetHeader (m a o : ℕ) : Str := sourceHeader (m + 1) (a + 1) (o + 1)
def sourceCode (m a o : ℕ) (rs : List Recipe) : Str := sourceHeader m a o ++ encNat rs.length ++ sourceBody rs
def targetCode (m a o : ℕ) (rs : List Recipe) : Str :=
  targetHeader m a o ++ encNat (targetCount rs) ++ targetBody rs

def fullTime (m a o : ℕ) (rs : List Recipe) : ℕ :=
  2 * (sourceHeader m a o).length + rs.length + bodyTime rs + (targetBody rs).length + targetCount rs + (m + a) + 12

lemma sourceHeader_length (m a o : ℕ) : (sourceHeader m a o).length = m + a + o + 3 := by
  simp [sourceHeader, RawEncoding.encNat_length]; omega

lemma targetHeader_length (m a o : ℕ) : (targetHeader m a o).length = (sourceHeader m a o).length + 3 := by
  simp only [targetHeader, sourceHeader_length]; omega

lemma capture_first (m : ℕ) : capture 0 m (fun _ => []) = baseWires m := by
  funext j; fin_cases j <;> simp [capture, baseWires]

lemma capture_second (m a : ℕ) : capture 1 a (baseWires m) = baseWires (m + a) := by
  funext j
  fin_cases j <;> simp [capture, baseWires]
  all_goals simpa only [Nat.add_comm] using (List.replicate_add (a := true) a m).symm

lemma capture_third (N o : ℕ) : capture 2 o (baseWires N) = baseWires N := by simp [capture]

lemma header_all_run (m a o : ℕ) (tail : Str) :
    (fun q : Option machine.Cfg => q.bind machine.step)^[(sourceHeader m a o).length + 3]
      (some (cfg (.headerStart 0) none {input := sourceHeader m a o ++ tail})) =
      some (cfg .discardCount (some false)
        {input := tail, header := (targetHeader m a o).reverse, wires := baseWires (m + a)}) := by
  rw [show (sourceHeader m a o).length + 3 = (o + 2) + ((a + 2) + (m + 2)) by rw [sourceHeader_length]; omega,
    Function.iterate_add_apply _ (o + 2) ((a + 2) + (m + 2)), Function.iterate_add_apply _ (a + 2) (m + 2)]
  simp only [sourceHeader, List.append_assoc]
  rw [header_offset_run 0 none {} m (encNat a ++ (encNat o ++ tail))]
  simp only [capture_first, List.append_nil]
  change (fun q : Option machine.Cfg => q.bind machine.step)^[o + 2]
    ((fun q : Option machine.Cfg => q.bind machine.step)^[a + 2]
      (some (cfg (.headerStart 1) (some false)
        {input := encNat a ++ (encNat o ++ tail), header := (encNat (m + 1)).reverse, wires := baseWires m}))) = _
  rw [header_offset_run 1 (some false) {header := (encNat (m + 1)).reverse, wires := baseWires m} a (encNat o ++ tail)]
  simp only [capture_second]
  change (fun q : Option machine.Cfg => q.bind machine.step)^[o + 2]
    (some (cfg (.headerStart 2) (some false)
      {input := encNat o ++ tail, header := (encNat (a + 1)).reverse ++ (encNat (m + 1)).reverse, wires := baseWires (m + a)})) = _
  rw [header_offset_run 2 (some false)
    {header := (encNat (a + 1)).reverse ++ (encNat (m + 1)).reverse, wires := baseWires (m + a)} o tail]
  simp only [capture_third, targetHeader, sourceHeader, List.reverse_append, List.append_assoc]
  rfl

lemma finish_all_run (H B : Str) (N : ℕ) (v : Option Bool) :
    (fun q : Option machine.Cfg => q.bind machine.step)^[B.length + N + H.length + 3]
      (some (cfg (.finish 0) v {header := H.reverse, count := List.replicate N true, body := B.reverse})) =
      some (haltList machine (H ++ encNat N ++ B)) := by
  rw [show B.length + N + H.length + 3 = (H.reverse.length + 1) +
      (((List.replicate N true).length + 1) + (B.reverse.length + 1)) by simp; omega,
    Function.iterate_add_apply _ (H.reverse.length + 1) _,
    Function.iterate_add_apply _ ((List.replicate N true).length + 1) _]
  rw [finish_body_run v {header := H.reverse, count := List.replicate N true} B.reverse]
  simp only [List.reverse_reverse, List.append_nil]
  rw [finish_count_run none {header := H.reverse, output := false :: B} (List.replicate N true)]
  simp only [List.reverse_replicate]
  rw [finish_header_run none {output := List.replicate N true ++ false :: B} H.reverse]
  simp only [List.reverse_reverse, encNat, List.append_assoc, List.singleton_append]
  simp only [haltList, machine]
  congr 2; funext k; fin_cases k <;> rfl

abbrev transition : Option machine.Cfg → Option machine.Cfg := fun q => q.bind machine.step

lemma run_trans {n m : ℕ} {a b c : Option machine.Cfg}
    (hn : transition^[n] a = b) (hm : transition^[m] b = c) : transition^[n + m] a = c := by
  rw [Nat.add_comm n m, Function.iterate_add_apply, hn, hm]

lemma full_run (m a o : ℕ) (rs : List Recipe)
    (hv : ∀ r ∈ rs, r.Valid ∧ r.2 2 = m + a) :
    transition^[fullTime m a o rs] (some (initList machine (sourceCode m a o rs))) =
      some (haltList machine (targetCode m a o rs)) := by
  have hi : initList machine (sourceCode m a o rs) = cfg (.headerStart 0) none {input := sourceCode m a o rs} := by
    simp only [initList, cfg, machine, Data.stacks]
    congr 1; funext k; fin_cases k <;> rfl
  have hh := header_all_run m a o (encNat rs.length ++ sourceBody rs)
  have hd := discard_run (some false) {header := (targetHeader m a o).reverse, wires := baseWires (m + a)} rs.length (sourceBody rs)
  have hb := body_run (m + a) rs (some false) {header := (targetHeader m a o).reverse, wires := baseWires (m + a)} [] rfl rfl hv
  simp only [List.append_nil, List.nil_append] at hh hd hb
  have he := gate_nil_step (if rs = [] then some false else none)
    {header := (targetHeader m a o).reverse, wires := baseWires (m + a), count := List.replicate (targetCount rs) true, body := (targetBody rs).reverse}
  change transition^[1] (some (cfg .gate (if rs = [] then some false else none)
    {header := (targetHeader m a o).reverse, wires := baseWires (m + a), count := List.replicate (targetCount rs) true, body := (targetBody rs).reverse})) = _ at he
  have hc := clear_actual_run 2 none
    {header := (targetHeader m a o).reverse, wires := baseWires (m + a), count := List.replicate (targetCount rs) true, body := (targetBody rs).reverse}
    (m + a) (by simp [baseWires])
  have hz : Function.update (baseWires (m + a)) 2 [] = fun _ => [] := by
    funext j; fin_cases j <;> simp [baseWires]
  simp only [hz, nextClear, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ite_false] at hc
  have hf := finish_all_run (targetHeader m a o) (targetBody rs) (targetCount rs) none
  have h := run_trans (run_trans (run_trans (run_trans (run_trans hh hd) hb) he) hc) hf
  rw [hi]
  convert h using 1 <;> simp only [fullTime, sourceCode, targetCode, List.append_assoc, targetHeader_length] <;> congr 1 <;> omega

lemma fullTime_bound (m a o : ℕ) (rs : List Recipe)
    (hv : ∀ r ∈ rs, r.Valid ∧ r.2 2 = m + a) :
    fullTime m a o rs ≤ 10000 * ((sourceCode m a o rs).length + 1) ^ 2 := by
  let L := (sourceCode m a o rs).length
  have hL : L = (sourceHeader m a o).length + (rs.length + 1) + (sourceBody rs).length := by
    simp [L, sourceCode, RawEncoding.encNat_length]; omega
  have hH : (sourceHeader m a o).length ≤ L := by omega
  have hN : m + a ≤ L := by rw [sourceHeader_length] at hH; omega
  have hn : rs.length ≤ L := by omega
  have hB : (sourceBody rs).length ≤ L := by omega
  have hp := Nat.mul_le_mul hn (Nat.add_le_add_right hN 1)
  have ht := bodyTime_bound (m + a) rs hv
  have hb := targetBody_length_bound (m + a) rs hv
  have hc := targetCount_bound rs
  change fullTime m a o rs ≤ 10000 * (L + 1) ^ 2
  unfold fullTime
  nlinarith

noncomputable def instrRecipe {n : ℕ} (N : ℕ) (i : Instr gatesHP n) : Recipe :=
  (decide (i.gate.val = 1), fun j => if j = 2 then N else ((RawEncoding.eraseInstr i).wires[j.val]?).getD 0)

lemma instrRecipe_valid {n : ℕ} (N : ℕ) (i : Instr gatesHP n) :
    (instrRecipe N i).Valid ∧ (instrRecipe N i).2 2 = N := by
  rcases i with ⟨g, t⟩
  fin_cases g <;> simp [instrRecipe, Recipe.Valid, RawEncoding.eraseInstr, List.ofFn_succ]

lemma rawInstr_instrRecipe {n : ℕ} (N : ℕ) (i : Instr gatesHP n) :
    rawInstr (instrRecipe N i).1 (instrRecipe N i).2 = RawEncoding.eraseInstr i := by
  rcases i with ⟨g, t⟩
  fin_cases g <;> rfl

lemma compileRawInstr_length (kind : Bool) (a : Fin 3 → ℕ) :
    (dyadicCompileRawInstr (a 2) (rawInstr kind a)).length = if kind then 4 else 1 := by
  cases kind <;> rfl

lemma instrRecipe_count {n : ℕ} (N : ℕ) (i : Instr gatesHP n) :
    (if (instrRecipe N i).1 then 4 else 1) = (dyadicCompileRawInstr N (RawEncoding.eraseInstr i)).length := by
  rw [← compileRawInstr_length (instrRecipe N i).1 (instrRecipe N i).2,
    (instrRecipe_valid N i).2, rawInstr_instrRecipe]

lemma instrRecipe_bodyCode {n : ℕ} (N : ℕ) (i : Instr gatesHP n) :
    bodyCode (instrRecipe N i).1 (instrRecipe N i).2 =
      (dyadicCompileRawInstr N (RawEncoding.eraseInstr i)).flatMap RawEncoding.Instruction.encode := by
  rw [bodyCode, (instrRecipe_valid N i).2, rawInstr_instrRecipe]

lemma sourceCode_verifier (V : Verifier gatesHP) :
    sourceCode V.proofQubits V.ancillaQubits V.output.val
      (V.gates.map (instrRecipe (V.proofQubits + V.ancillaQubits))) = V.encode := by
  simp only [sourceCode, sourceHeader, sourceBody, List.flatMap_map, Function.comp_def,
    rawInstr_instrRecipe, RawEncoding.eraseInstr_encode, List.length_map]
  simp only [Verifier.encode, encodeGates, List.append_assoc]

lemma targetCode_verifier (V : Verifier gatesHP) :
    targetCode V.proofQubits V.ancillaQubits V.output.val
      (V.gates.map (instrRecipe (V.proofQubits + V.ancillaQubits))) = (dyadicCompileVerifier V).encode := by
  calc
    _ = (dyadicCompileRaw (RawEncoding.eraseVerifier V)).encode := by
      simp only [targetCode, targetHeader, sourceHeader, targetCount, targetBody, List.map_map,
        List.flatMap_map, Function.comp_def, instrRecipe_count, instrRecipe_bodyCode,
        dyadicCompileRaw, RawEncoding.eraseVerifier, RawEncoding.Circuit.encode, List.length_flatMap,
        List.flatMap_assoc, List.append_assoc]
    _ = _ := by rw [dyadicCompileRaw_erase, RawEncoding.eraseVerifier_encode]

noncomputable def timePolynomial : Polynomial ℕ := 10000 * (Polynomial.X + 1) ^ 2

noncomputable def outputs_verifier (V : Verifier gatesHP) :
    TM2OutputsInTime machine V.encode (some (dyadicCompileCode V.encode)) (timePolynomial.eval V.encode.length) where
  steps := fullTime V.proofQubits V.ancillaQubits V.output.val
    (V.gates.map (instrRecipe (V.proofQubits + V.ancillaQubits)))
  evals_in_steps := by
    rw [dyadicCompileCode_encode, ← targetCode_verifier V, ← sourceCode_verifier V]
    exact full_run _ _ _ _ (by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact instrRecipe_valid _ i)
  steps_le_m := by
    have h := fullTime_bound V.proofQubits V.ancillaQubits V.output.val
      (V.gates.map (instrRecipe (V.proofQubits + V.ancillaQubits)))
      (by intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; exact instrRecipe_valid _ i)
    simpa only [sourceCode_verifier, timePolynomial, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using h

end DyadicTM

/-- `DyadicCompiler` is uniform in polynomial time on all `Verifier gatesHP` codes. -/
theorem dyadicCompileCode_uniform : UniformOnVerifierCodes gatesHP dyadicCompileCode :=
  uniformOnVerifierCodes_of_bool_tm DyadicTM.machine (Equiv.refl Bool) (Equiv.refl Bool)
    DyadicTM.timePolynomial (fun V => by simpa [List.map_id] using DyadicTM.outputs_verifier V)

/-- Exact class transport: `QMAClass gatesHP c s ⊆ QMAClass gatesG2 c s`. -/
theorem qmaClass_hp_subset_g2 (c s : ℝ) : QMAClass gatesHP c s ⊆ QMAClass gatesG2 c s :=
  qmaClass_transport dyadicCompileVerifier dyadicCompileCode dyadicCompileCode_uniform
    dyadicCompileCode_encode
    (fun V h => (dyadicCompileVerifier_acceptsSomeProof V c).mpr h)
    (fun V h => (dyadicCompileVerifier_acceptsAllAtMost V s).mpr h)

/-! ### 4.4: Generic Finite-Plan TM2 & Uniformity of `HTCompiler` (`gatesG2 → gatesHT`) -/

namespace FinitePlanTM

inductive Token where
  | bit : Bool → Token
  | addr : Fin 4 → Token
  | count : Token
  deriving DecidableEq, Fintype

structure Config where
  plan : Fin 4 → List Token
  headerOffset : Fin 3 → ℕ
  plan_bound : ∀ kind, (plan kind).length < 2048

open Fin.NatCast in
@[simp high] lemma fin4_natCast_one : (Nat.cast 1 : Fin 4) = 1 := by decide
@[simp high] lemma fin4_ofNat_one : Fin.ofNat 4 1 = 1 := by decide
@[simp high] lemma fin4_ofNat_two : Fin.ofNat 4 2 = 2 := by decide

inductive Label where
  | headerStart : Fin 3 → Label
  | header : Fin 3 → Label
  | discardCount : Label
  | gate : Label
  | tag : Fin 4 → Label
  | read : Fin 4 → Fin 4 → Label
  | emit : Fin 4 → Fin 2048 → Label
  | copy : Fin 4 → Fin 2048 → Fin 4 → Bool → Label
  | clear : Fin 4 → Label
  | finish : Fin 3 → Label
  deriving DecidableEq, Fintype

def addrKey (j : Fin 4) : Fin 10 := ⟨j.val + 2, by have := j.isLt; omega⟩
def arity (kind : Fin 4) : ℕ := if kind = 0 then 1 else if kind = 2 then 3 else 2

def nextRead (kind : Fin 4) (j : Fin 4) : Label :=
  if j.val + 1 < arity kind then .read kind (Fin.ofNat 4 (j.val + 1)) else .emit kind 0

def nextEmit (i : Fin 2048) : Fin 2048 := Fin.ofNat 2048 (i.val + 1)

abbrev machine (C : Config) : FinTM2 where
  K := Fin 10
  k₀ := 0
  k₁ := 9
  Γ _ := Bool
  Λ := Label
  main := .headerStart 0
  σ := Option Bool
  initialState := none
  m l := match l with
    | .headerStart j => pushManyStmt 1 (List.replicate (C.headerOffset j) true) (.goto (fun _ => .header j))
    | .header j => .peek 0 (fun _ a => a)
      (.pop 0 (fun v _ => v) (.push 1 (fun v => v.getD false)
        (.branch (fun v => v.getD false)
          (if j.val < 2 then .push (addrKey 3) (fun _ => true) (.goto (fun _ => .header j))
            else .goto (fun _ => .header j))
          (.goto (fun _ => if j.val < 2 then .headerStart (Fin.ofNat 3 (j.val + 1)) else .discardCount)))))
    | .discardCount => .peek 0 (fun _ a => a)
      (.pop 0 (fun v _ => v) (.branch (fun v => v.getD false)
        (.goto (fun _ => .discardCount)) (.goto (fun _ => .gate))))
    | .gate => .peek 0 (fun _ a => a)
      (.branch Option.isSome (.goto (fun _ => .tag 0)) (.goto (fun _ => .clear 3)))
    | .tag kind => .peek 0 (fun _ a => a)
      (.pop 0 (fun v _ => v) (.branch (fun v => v.getD false)
        (.goto (fun _ => .tag (Fin.ofNat 4 (kind.val + 1))))
        (.goto (fun _ => .read kind 0))))
    | .read kind j => .peek 0 (fun _ a => a)
      (.pop 0 (fun v _ => v) (.branch (fun v => v.getD false)
        (.push (addrKey j) (fun _ => true) (.goto (fun _ => .read kind j)))
        (.goto (fun _ => nextRead kind j))))
    | .emit kind i => match (C.plan kind)[i.val]? with
      | none => .load (fun _ => none) (.goto (fun _ => .clear 0))
      | some (.bit b) => .load (fun _ => none) (.push 8 (fun _ => b) (.goto (fun _ => .emit kind (nextEmit i))))
      | some .count => .load (fun _ => none) (.push 7 (fun _ => true) (.goto (fun _ => .emit kind (nextEmit i))))
      | some (.addr j) => .load (fun _ => none) (.goto (fun _ => .copy kind i j false))
    | .copy kind i j false => .peek (addrKey j) (fun _ a => a)
      (.branch Option.isSome
        (.pop (addrKey j) (fun v _ => v) (.push 6 (fun _ => true)
          (.push 8 (fun _ => true) (.goto (fun _ => .copy kind i j false)))))
        (.push 8 (fun _ => false) (.goto (fun _ => .copy kind i j true))))
    | .copy kind i j true => .peek 6 (fun _ a => a)
      (.branch Option.isSome
        (.pop 6 (fun v _ => v) (.push (addrKey j) (fun _ => true)
          (.goto (fun _ => .copy kind i j true))))
        (.goto (fun _ => .emit kind (nextEmit i))))
    | .clear j => .peek (addrKey j) (fun _ a => a)
      (.branch Option.isSome
        (.pop (addrKey j) (fun v _ => v) (.goto (fun _ => .clear j)))
        (.goto (fun _ => if j.val < 2 then .clear (Fin.ofNat 4 (j.val + 1)) else if j.val = 2 then .gate else .finish 0)))
    | .finish j =>
      let key := if j.val = 0 then (8 : Fin 10) else if j.val = 1 then 7 else 1
      .peek key (fun _ a => a)
        (.branch Option.isSome
          (.pop key (fun v _ => v) (.push 9 (fun v => v.getD false) (.goto (fun _ => .finish j))))
          (if j.val = 0 then .push 9 (fun _ => false) (.goto (fun _ => .finish 1))
            else if j.val = 1 then .goto (fun _ => .finish 2)
            else .load (fun _ => none) .halt))

structure Data where
  input : Str := []
  header : Str := []
  wires : Fin 4 → Str := fun _ => []
  tmp : Str := []
  count : Str := []
  body : Str := []
  output : Str := []

def Data.stacks (d : Data) : Fin 10 → Str :=
  ![d.input, d.header, d.wires 0, d.wires 1, d.wires 2, d.wires 3, d.tmp, d.count, d.body, d.output]

variable (C : Config)

def cfg (C : Config) (l : Label) (v : Option Bool) (d : Data) : (machine C).Cfg := ⟨some l, v, d.stacks⟩

lemma read_true_step (kind : Fin 4) (j : Fin 4) (v : Option Bool) (d : Data) (s : Str) :
    (machine C).step (cfg C (.read kind j) v {d with input := true :: s}) =
      some (cfg C (.read kind j) (some true)
        {d with input := s, wires := Function.update d.wires j (true :: d.wires j)}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, addrKey, TM2.stepAux]
  all_goals
    funext k
    fin_cases k <;> simp

lemma read_false_step (kind : Fin 4) (j : Fin 4) (v : Option Bool) (d : Data) (s : Str) :
    (machine C).step (cfg C (.read kind j) v {d with input := false :: s}) =
      some (cfg C (nextRead kind j) (some false) {d with input := s}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, addrKey, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma read_run (kind : Fin 4) (j : Fin 4) (v : Option Bool) (d : Data) (w : ℕ) (tail : Str) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w + 1]
      (some (cfg C (.read kind j) v {d with input := encNat w ++ tail})) =
      some (cfg C (nextRead kind j) (some false)
        {d with input := tail, wires := Function.update d.wires j (List.replicate w true ++ d.wires j)}) := by
  induction w generalizing v d with
  | zero => simpa [encNat] using read_false_step C kind j v d tail
  | succ w ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w + 1]
      ((machine C).step (cfg C (.read kind j) v {d with input := true :: (encNat w ++ tail)})) = _
    rw [read_true_step C]
    have hrep : List.replicate w true ++ true :: d.wires j =
        List.replicate (w + 1) true ++ d.wires j := by
      rw [List.replicate_add]; simp
    simpa only [Function.update_self, Function.update_idem, hrep] using
      ih (some true) {d with wires := Function.update d.wires j (true :: d.wires j)}

lemma copy_scan_true_step (kind : Fin 4) (i : Fin 2048) (j : Fin 4) (v : Option Bool)
    (d : Data) (s : Str) :
    (machine C).step (cfg C (.copy kind i j false) v
      {d with wires := Function.update d.wires j (true :: s)}) =
      some (cfg C (.copy kind i j false) (some true)
        {d with wires := Function.update d.wires j s, tmp := true :: d.tmp, body := true :: d.body}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, addrKey, TM2.stepAux]
  all_goals
    funext k
    fin_cases k <;> simp

lemma copy_scan_nil_step (kind : Fin 4) (i : Fin 2048) (j : Fin 4) (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.copy kind i j false) v {d with wires := Function.update d.wires j []}) =
      some (cfg C (.copy kind i j true) none
        {d with wires := Function.update d.wires j [], body := false :: d.body}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, addrKey, TM2.stepAux]
  all_goals
    funext k
    fin_cases k <;> simp

lemma copy_restore_true_step (kind : Fin 4) (i : Fin 2048) (j : Fin 4) (v : Option Bool)
    (d : Data) (s : Str) :
    (machine C).step (cfg C (.copy kind i j true) v {d with tmp := true :: s}) =
      some (cfg C (.copy kind i j true) (some true)
        {d with tmp := s, wires := Function.update d.wires j (true :: d.wires j)}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, addrKey, TM2.stepAux]
  all_goals
    funext k
    fin_cases k <;> simp

lemma copy_restore_nil_step (kind : Fin 4) (i : Fin 2048) (j : Fin 4) (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.copy kind i j true) v {d with tmp := []}) =
      some (cfg C (.emit kind (nextEmit i)) none {d with tmp := []}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, addrKey, TM2.stepAux]

lemma copy_scan_run (kind : Fin 4) (i : Fin 2048) (j : Fin 4) (v : Option Bool)
    (d : Data) (w : ℕ) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w + 1]
      (some (cfg C (.copy kind i j false) v {d with wires := Function.update d.wires j (List.replicate w true)})) =
      some (cfg C (.copy kind i j true) none
        {d with wires := Function.update d.wires j [], tmp := List.replicate w true ++ d.tmp, body := false :: (List.replicate w true ++ d.body)}) := by
  induction w generalizing v d with
  | zero => simpa using copy_scan_nil_step C kind i j v d
  | succ w ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w + 1]
      ((machine C).step (cfg C (.copy kind i j false) v
        {d with wires := Function.update d.wires j (true :: List.replicate w true)})) = _
    rw [copy_scan_true_step C]
    have ht : List.replicate w true ++ true :: d.tmp = List.replicate (w + 1) true ++ d.tmp := by
      rw [List.replicate_add]; simp
    have hb : List.replicate w true ++ true :: d.body = List.replicate (w + 1) true ++ d.body := by
      rw [List.replicate_add]; simp
    simpa only [Function.update_idem, ht, hb] using ih (some true)
      {d with tmp := true :: d.tmp, body := true :: d.body}

lemma copy_restore_run (kind : Fin 4) (i : Fin 2048) (j : Fin 4) (v : Option Bool)
    (d : Data) (w : ℕ) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w + 1]
      (some (cfg C (.copy kind i j true) v {d with tmp := List.replicate w true})) =
      some (cfg C (.emit kind (nextEmit i)) none
        {d with tmp := [], wires := Function.update d.wires j (List.replicate w true ++ d.wires j)}) := by
  induction w generalizing v d with
  | zero => simpa using copy_restore_nil_step C kind i j v d
  | succ w ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w + 1]
      ((machine C).step (cfg C (.copy kind i j true) v {d with tmp := true :: List.replicate w true})) = _
    rw [copy_restore_true_step C]
    have hr : List.replicate w true ++ true :: d.wires j = List.replicate (w + 1) true ++ d.wires j := by
      rw [List.replicate_add]; simp
    simpa only [Function.update_self, Function.update_idem, hr] using ih (some true)
      {d with wires := Function.update d.wires j (true :: d.wires j)}

lemma copy_address_run (kind : Fin 4) (i : Fin 2048) (j : Fin 4) (v : Option Bool)
    (d : Data) (w : ℕ) (hw : d.wires j = List.replicate w true) (htmp : d.tmp = []) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[2 * w + 2]
      (some (cfg C (.copy kind i j false) v d)) =
      some (cfg C (.emit kind (nextEmit i)) none {d with body := (encNat w).reverse ++ d.body}) := by
  have hd : {d with wires := Function.update d.wires j (List.replicate w true)} = d := by
    rw [← hw, Function.update_eq_self]
  have hs := copy_scan_run C kind i j v d w
  rw [hd] at hs
  rw [show 2 * w + 2 = (w + 1) + (w + 1) by omega, Function.iterate_add_apply, hs]
  simp only [htmp, List.append_nil]
  have hr := copy_restore_run C kind i j none
    {d with wires := Function.update d.wires j [], body := false :: (List.replicate w true ++ d.body)} w
  have hu : Function.update d.wires j (List.replicate w true) = d.wires := by
    rw [← hw, Function.update_eq_self]
  simpa only [Function.update_self, Function.update_idem, List.nil_append, List.append_nil, hu,
    encNat, List.reverse_append, List.reverse_singleton, List.reverse_replicate,
    List.singleton_append, List.cons_append, htmp] using hr

def nextClear (j : Fin 4) : Label :=
  if j.val < 2 then .clear (Fin.ofNat 4 (j.val + 1)) else if j.val = 2 then .gate else .finish 0

lemma discard_true_step (v : Option Bool) (d : Data) (s : Str) :
    (machine C).step (cfg C .discardCount v {d with input := true :: s}) =
      some (cfg C .discardCount (some true) {d with input := s}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma discard_false_step (v : Option Bool) (d : Data) (s : Str) :
    (machine C).step (cfg C .discardCount v {d with input := false :: s}) =
      some (cfg C .gate (some false) {d with input := s}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma discard_run (v : Option Bool) (d : Data) (w : ℕ) (tail : Str) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w + 1]
      (some (cfg C .discardCount v {d with input := encNat w ++ tail})) =
      some (cfg C .gate (some false) {d with input := tail}) := by
  induction w generalizing v d with
  | zero => simpa [encNat] using discard_false_step C v d tail
  | succ w ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w + 1]
      ((machine C).step (cfg C .discardCount v {d with input := true :: (encNat w ++ tail)})) = _
    rw [discard_true_step C]
    exact ih (some true) d

lemma clear_true_step (j : Fin 4) (v : Option Bool) (d : Data) (s : Str) :
    (machine C).step (cfg C (.clear j) v {d with wires := Function.update d.wires j (true :: s)}) =
      some (cfg C (.clear j) (some true) {d with wires := Function.update d.wires j s}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, addrKey]
  all_goals
    funext k
    fin_cases k <;> simp

lemma clear_nil_step (j : Fin 4) (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.clear j) v {d with wires := Function.update d.wires j []}) =
      some (cfg C (nextClear j) none {d with wires := Function.update d.wires j []}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, addrKey, nextClear]

lemma clear_run (j : Fin 4) (v : Option Bool) (d : Data) (w : ℕ) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w + 1]
      (some (cfg C (.clear j) v {d with wires := Function.update d.wires j (List.replicate w true)})) =
      some (cfg C (nextClear j) none {d with wires := Function.update d.wires j []}) := by
  induction w generalizing v d with
  | zero => simpa using clear_nil_step C j v d
  | succ w ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w + 1]
      ((machine C).step (cfg C (.clear j) v {d with wires := Function.update d.wires j (true :: List.replicate w true)})) = _
    rw [clear_true_step C]
    exact ih (some true) d

def tokenBits (a : Fin 4 → ℕ) : Token → Str
  | .bit b => [b]
  | .addr j => encNat (a j)
  | .count => []

def tokenCount : Token → ℕ
  | .count => 1
  | _ => 0

def tokenCost (a : Fin 4 → ℕ) : Token → ℕ
  | .addr j => 2 * a j + 3
  | _ => 1

def execToken (a : Fin 4 → ℕ) (t : Token) (d : Data) : Data :=
  {d with body := (tokenBits a t).reverse ++ d.body, count := List.replicate (tokenCount t) true ++ d.count}

def execTokens (a : Fin 4 → ℕ) : List Token → Data → Data
  | [], d => d
  | t :: ts, d => execTokens a ts (execToken a t d)

lemma emit_bit_step (kind : Fin 4) (i : Fin 2048) (b : Bool) (h : (C.plan kind)[i.val]? = some (.bit b))
    (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.emit kind i) v d) =
      some (cfg C (.emit kind (nextEmit i)) none {d with body := b :: d.body}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, h]
  funext k
  fin_cases k <;> simp

lemma emit_count_step (kind : Fin 4) (i : Fin 2048) (h : (C.plan kind)[i.val]? = some .count)
    (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.emit kind i) v d) =
      some (cfg C (.emit kind (nextEmit i)) none {d with count := true :: d.count}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, h]
  funext k
  fin_cases k <;> simp

lemma emit_addr_step (kind : Fin 4) (i : Fin 2048) (j : Fin 4) (h : (C.plan kind)[i.val]? = some (.addr j))
    (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.emit kind i) v d) = some (cfg C (.copy kind i j false) none d) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, h]

lemma emit_none_step (kind : Fin 4) (i : Fin 2048) (h : (C.plan kind)[i.val]? = none)
    (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.emit kind i) v d) = some (cfg C (.clear 0) none d) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, h]

lemma emit_token_run (kind : Fin 4) (i : Fin 2048) (t : Token) (h : (C.plan kind)[i.val]? = some t)
    (v : Option Bool) (d : Data) (a : Fin 4 → ℕ)
    (hw : ∀ j, d.wires j = List.replicate (a j) true) (htmp : d.tmp = []) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[tokenCost a t]
      (some (cfg C (.emit kind i) v d)) =
      some (cfg C (.emit kind (nextEmit i)) none (execToken a t d)) := by
  cases t with
  | bit b =>
    change (machine C).step (cfg C (.emit kind i) v d) = _
    simpa only [execToken, tokenBits, tokenCount, List.reverse_singleton, List.singleton_append,
      List.replicate_zero, List.nil_append] using emit_bit_step C kind i b h v d
  | count =>
    change (machine C).step (cfg C (.emit kind i) v d) = _
    simpa only [execToken, tokenBits, tokenCount, List.reverse_nil, List.nil_append,
      List.replicate_one, List.singleton_append] using emit_count_step C kind i h v d
  | addr j =>
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[2 * a j + 3] _ = _
    rw [show 2 * a j + 3 = (2 * a j + 2) + 1 by omega, Function.iterate_succ_apply]
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[2 * a j + 2]
      ((machine C).step (cfg C (.emit kind i) v d)) = _
    rw [emit_addr_step C kind i j h, copy_address_run C kind i j none d (a j) (hw j) htmp]
    rfl

lemma emit_suffix_run (kind : Fin 4) (ts : List Token) :
    ∀ (pre : List Token) (hp : C.plan kind = pre ++ ts) (i : Fin 2048) (hi : i.val = pre.length)
      (v : Option Bool) (d : Data) (a : Fin 4 → ℕ)
      (hw : ∀ j, d.wires j = List.replicate (a j) true) (htmp : d.tmp = []),
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[(ts.map (tokenCost a)).sum + 1]
      (some (cfg C (.emit kind i) v d)) =
      some (cfg C (.clear 0) none (execTokens a ts d)) := by
  induction ts with
  | nil =>
    intro pre hp i hi v d a hw htmp
    change (machine C).step (cfg C (.emit kind i) v d) = _
    apply emit_none_step C
    rw [hi, show C.plan kind = pre by simpa using hp]
    simp
  | cons t ts ih =>
    intro pre hp i hi v d a hw htmp
    have hget : (C.plan kind)[i.val]? = some t := by
      rw [hi, hp, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hn : (nextEmit i).val = (pre ++ [t]).length := by
      have hb := C.plan_bound kind
      rw [hp, List.length_append, List.length_cons] at hb
      simp only [nextEmit, Fin.val_ofNat, List.length_append, List.length_singleton]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp only [List.map_cons, List.sum_cons]
    rw [show tokenCost a t + (ts.map (tokenCost a)).sum + 1 =
        ((ts.map (tokenCost a)).sum + 1) + tokenCost a t by omega,
      Function.iterate_add_apply, emit_token_run C kind i t hget v d a hw htmp]
    exact ih (pre ++ [t]) (by simpa only [List.append_assoc, List.singleton_append] using hp)
      (nextEmit i) hn none (execToken a t d) a hw htmp

lemma emit_plan_run (kind : Fin 4) (v : Option Bool) (d : Data) (a : Fin 4 → ℕ)
    (hw : ∀ j, d.wires j = List.replicate (a j) true) (htmp : d.tmp = []) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[((C.plan kind).map (tokenCost a)).sum + 1]
      (some (cfg C (.emit kind 0) v d)) =
      some (cfg C (.clear 0) none (execTokens a (C.plan kind) d)) :=
  emit_suffix_run C kind (C.plan kind) [] rfl 0 rfl v d a hw htmp

lemma execTokens_effect (a : Fin 4 → ℕ) (ts : List Token) (d : Data) :
    execTokens a ts d =
      {d with body := (ts.flatMap (tokenBits a)).reverse ++ d.body, count := List.replicate ((ts.map tokenCount).sum) true ++ d.count} := by
  induction ts generalizing d with
  | nil => simp [execTokens]
  | cons t ts ih =>
    rw [execTokens, ih]
    simp only [execToken, List.flatMap_cons, List.reverse_append, List.append_assoc,
      List.map_cons, List.sum_cons]
    have hc : List.replicate ((ts.map tokenCount).sum) true ++
        (List.replicate (tokenCount t) true ++ d.count) =
        List.replicate (tokenCount t + (ts.map tokenCount).sum) true ++ d.count := by
      rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm]
    rw [hc]

lemma clear_actual_run (j : Fin 4) (v : Option Bool) (d : Data) (w : ℕ)
    (hw : d.wires j = List.replicate w true) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[w + 1]
      (some (cfg C (.clear j) v d)) =
      some (cfg C (nextClear j) none {d with wires := Function.update d.wires j []}) := by
  have hd : {d with wires := Function.update d.wires j (List.replicate w true)} = d := by
    rw [← hw, Function.update_eq_self]
  have h := clear_run C j v d w
  rwa [hd] at h

lemma finish_body_cons (v : Option Bool) (d : Data) (b : Bool) (s : Str) :
    (machine C).step (cfg C (.finish 0) v {d with body := b :: s}) =
      some (cfg C (.finish 0) (some b) {d with body := s, output := b :: d.output}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma finish_body_nil (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.finish 0) v {d with body := []}) =
      some (cfg C (.finish 1) none {d with body := [], output := false :: d.output}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma finish_count_cons (v : Option Bool) (d : Data) (b : Bool) (s : Str) :
    (machine C).step (cfg C (.finish 1) v {d with count := b :: s}) =
      some (cfg C (.finish 1) (some b) {d with count := s, output := b :: d.output}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma finish_count_nil (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.finish 1) v {d with count := []}) =
      some (cfg C (.finish 2) none {d with count := []}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]

lemma finish_header_cons (v : Option Bool) (d : Data) (b : Bool) (s : Str) :
    (machine C).step (cfg C (.finish 2) v {d with header := b :: s}) =
      some (cfg C (.finish 2) (some b) {d with header := s, output := b :: d.output}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma finish_header_nil (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.finish 2) v {d with header := []}) =
      some (⟨none, none, ({d with header := []} : Data).stacks⟩ : (machine C).Cfg) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]

lemma finish_body_run (v : Option Bool) (d : Data) (s : Str) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[s.length + 1]
      (some (cfg C (.finish 0) v {d with body := s})) =
      some (cfg C (.finish 1) none {d with body := [], output := false :: (s.reverse ++ d.output)}) := by
  induction s generalizing v d with
  | nil => simpa using finish_body_nil C v d
  | cons b s ih =>
    rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[s.length + 1]
      ((machine C).step (cfg C (.finish 0) v {d with body := b :: s})) = _
    rw [finish_body_cons C]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih (some b) {d with output := b :: d.output}

lemma finish_count_run (v : Option Bool) (d : Data) (s : Str) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[s.length + 1]
      (some (cfg C (.finish 1) v {d with count := s})) =
      some (cfg C (.finish 2) none {d with count := [], output := s.reverse ++ d.output}) := by
  induction s generalizing v d with
  | nil => simpa using finish_count_nil C v d
  | cons b s ih =>
    rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[s.length + 1]
      ((machine C).step (cfg C (.finish 1) v {d with count := b :: s})) = _
    rw [finish_count_cons C]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih (some b) {d with output := b :: d.output}

lemma finish_header_run (v : Option Bool) (d : Data) (s : Str) :
    (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[s.length + 1]
      (some (cfg C (.finish 2) v {d with header := s})) =
      some (⟨none, none, ({d with header := [], output := s.reverse ++ d.output} : Data).stacks⟩ : (machine C).Cfg) := by
  induction s generalizing v d with
  | nil => simpa using finish_header_nil C v d
  | cons b s ih =>
    rw [List.length_cons, Nat.succ_add, Function.iterate_succ_apply]
    change (fun o : Option (machine C).Cfg => o.bind (machine C).step)^[s.length + 1]
      ((machine C).step (cfg C (.finish 2) v {d with header := b :: s})) = _
    rw [finish_header_cons C]
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih (some b) {d with output := b :: d.output}

def nextHeader (j : Fin 3) : Label :=
  if j.val < 2 then .headerStart (Fin.ofNat 3 (j.val + 1)) else .discardCount

def capture (j : Fin 3) (w : ℕ) (u : Fin 4 → Str) : Fin 4 → Str :=
  if j.val < 2 then Function.update u 3 (List.replicate w true ++ u 3) else u

@[simp] lemma capture_zero (j : Fin 3) (u : Fin 4 → Str) : capture j 0 u = u := by
  simp [capture]

lemma replicate_cons (w : ℕ) (s : Str) :
    List.replicate w true ++ true :: s = List.replicate (w + 1) true ++ s := by
  rw [List.replicate_add]; simp

lemma capture_succ (j : Fin 3) (w : ℕ) (u : Fin 4 → Str) :
    capture j w (capture j 1 u) = capture j (w + 1) u := by
  by_cases hj : j.val < 2
  · simp [capture, hj, Function.update_idem, replicate_cons]
  · simp [capture, hj]

lemma header_start_step (j : Fin 3) (v : Option Bool) (d : Data) :
    (machine C).step (cfg C (.headerStart j) v d) =
      some (cfg C (.header j) v {d with header := List.replicate (C.headerOffset j) true ++ d.header}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, stepAux_pushManyStmt]
  funext k
  fin_cases k <;> simp

lemma header_true_step (j : Fin 3) (v : Option Bool) (d : Data) (s : Str) :
    (machine C).step (cfg C (.header j) v {d with input := true :: s}) =
      some (cfg C (.header j) (some true)
        {d with input := s, header := true :: d.header, wires := capture j 1 d.wires}) := by
  fin_cases j <;> simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, capture, addrKey]
  all_goals
    funext k
    fin_cases k <;> simp

lemma header_false_step (j : Fin 3) (v : Option Bool) (d : Data) (s : Str) :
    (machine C).step (cfg C (.header j) v {d with input := false :: s}) =
      some (cfg C (nextHeader j) (some false) {d with input := s, header := false :: d.header}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux, nextHeader]
  funext k
  fin_cases k <;> simp

lemma header_run (j : Fin 3) (v : Option Bool) (d : Data) (w : ℕ) (tail : Str) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[w + 1]
      (some (cfg C (.header j) v {d with input := encNat w ++ tail})) =
      some (cfg C (nextHeader j) (some false)
        {d with input := tail, header := (encNat w).reverse ++ d.header, wires := capture j w d.wires}) := by
  induction w generalizing v d with
  | zero =>
    change (machine C).step (cfg C (.header j) v {d with input := encNat 0 ++ tail}) = _
    simpa only [encNat, List.replicate_zero, List.nil_append, List.reverse_singleton,
      List.singleton_append, capture_zero] using header_false_step C j v d tail
  | succ w ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[w + 1]
      ((machine C).step (cfg C (.header j) v {d with input := true :: (encNat w ++ tail)})) = _
    rw [header_true_step C]
    have hr : (encNat w).reverse ++ true :: d.header = (encNat (w + 1)).reverse ++ d.header := by
      simpa only [encNat, List.reverse_append, List.reverse_singleton, List.reverse_replicate,
        List.singleton_append, List.cons_append, List.nil_append] using congrArg (List.cons false) (replicate_cons w d.header)
    simpa only [hr, capture_succ] using ih (some true)
      {d with header := true :: d.header, wires := capture j 1 d.wires}

lemma header_offset_run (j : Fin 3) (v : Option Bool) (d : Data) (w : ℕ) (tail : Str) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[w + 2]
      (some (cfg C (.headerStart j) v {d with input := encNat w ++ tail})) =
      some (cfg C (nextHeader j) (some false)
        {d with input := tail, header := (encNat (w + C.headerOffset j)).reverse ++ d.header, wires := capture j w d.wires}) := by
  rw [show w + 2 = (w + 1) + 1 by omega, Function.iterate_succ_apply]
  change (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[w + 1]
    ((machine C).step (cfg C (.headerStart j) v {d with input := encNat w ++ tail})) = _
  rw [header_start_step C]
  have h := header_run C j v {d with header := List.replicate (C.headerOffset j) true ++ d.header} w tail
  simpa only [encNat, List.reverse_append, List.reverse_singleton, List.reverse_replicate,
    List.singleton_append, List.cons_append, List.nil_append, ← List.append_assoc, ← List.replicate_add] using h

lemma gate_nil_step (v : Option Bool) (d : Data) :
    (machine C).step (cfg C .gate v {d with input := []}) =
      some (cfg C (.clear 3) none {d with input := []}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]

lemma gate_start_step (v : Option Bool) (d : Data) (xs : Str) (hxs : xs ≠ []) :
    (machine C).step (cfg C .gate v {d with input := xs}) =
      some (cfg C (.tag 0) xs.head? {d with input := xs}) := by
  cases xs with
  | nil => exact (hxs rfl).elim
  | cons b xs => simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]

lemma tag_true_step (kind : Fin 4) (v : Option Bool) (d : Data) (tail : Str) :
    (machine C).step (cfg C (.tag kind) v {d with input := true :: tail}) =
      some (cfg C (.tag (Fin.ofNat 4 (kind.val + 1))) (some true) {d with input := tail}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma tag_false_step (kind : Fin 4) (v : Option Bool) (d : Data) (tail : Str) :
    (machine C).step (cfg C (.tag kind) v {d with input := false :: tail}) =
      some (cfg C (.read kind 0) (some false) {d with input := tail}) := by
  simp [FinTM2.step, TM2.step, machine, cfg, Data.stacks, TM2.stepAux]
  funext k
  fin_cases k <;> simp

lemma tag_unary_run (w : ℕ) : ∀ (kind : Fin 4) (hk : kind.val + w < 4)
    (v : Option Bool) (d : Data) (tail : Str),
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[w + 1]
      (some (cfg C (.tag kind) v {d with input := encNat w ++ tail})) =
      some (cfg C (.read ⟨kind.val + w, hk⟩ 0) (some false) {d with input := tail}) := by
  induction w with
  | zero =>
    intro kind hk v d tail
    change (machine C).step (cfg C (.tag kind) v {d with input := false :: tail}) = _
    simpa only [Nat.add_zero] using tag_false_step C kind v d tail
  | succ w ih =>
    intro kind hk v d tail
    rw [Nat.succ_add, Function.iterate_succ_apply]
    change (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[w + 1]
      ((machine C).step (cfg C (.tag kind) v {d with input := true :: (encNat w ++ tail)})) = _
    rw [tag_true_step C]
    have hn : (Fin.ofNat 4 (kind.val + 1)).val = kind.val + 1 := by
      rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h := ih (Fin.ofNat 4 (kind.val + 1)) (by rw [hn]; omega) (some true) d tail
    have heq : (⟨kind.val + (w + 1), hk⟩ : Fin 4) =
        ⟨(Fin.ofNat 4 (kind.val + 1)).val + w, by rw [hn]; omega⟩ := by
      apply Fin.ext; simp only [hn]; omega
    simpa only [heq] using h

lemma tag_dispatch_run (kind : Fin 4) (v : Option Bool) (d : Data) (tail : Str) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[kind.val + 2]
      (some (cfg C .gate v {d with input := encNat kind.val ++ tail})) =
      some (cfg C (.read kind 0) (some false) {d with input := tail}) := by
  rw [show kind.val + 2 = (kind.val + 1) + 1 by omega, Function.iterate_succ_apply]
  change (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[kind.val + 1]
    ((machine C).step (cfg C .gate v {d with input := encNat kind.val ++ tail})) = _
  rw [gate_start_step C v d _ (by
    intro h
    have := congrArg List.length h
    simp [encNat] at this)]
  simpa only [Fin.val_zero, Nat.zero_add] using tag_unary_run C kind.val 0 (by simpa using kind.isLt)
    (encNat kind.val ++ tail).head? d tail

def baseWires (N : ℕ) : Fin 4 → Str := fun j => if j = 3 then List.replicate N true else []

def rawInstr (kind : Fin 4) (a : Fin 4 → ℕ) : RawEncoding.Instruction :=
  ⟨kind.val, if kind = 0 then [a 0] else if kind = 2 then [a 0, a 1, a 2] else [a 0, a 1]⟩

def sourceWires (kind : Fin 4) (a : Fin 4 → ℕ) : Str :=
  (rawInstr kind a).wires.flatMap encNat

def Valid (kind : Fin 4) (a : Fin 4 → ℕ) : Prop :=
  if kind = 0 then a 1 = 0 ∧ a 2 = 0 else if kind = 2 then True else a 2 = 0

def readTime (kind : Fin 4) (a : Fin 4 → ℕ) : ℕ :=
  if kind = 0 then a 0 + 1 else if kind = 2 then a 0 + a 1 + a 2 + 3 else a 0 + a 1 + 2

def parseTime (kind : Fin 4) (a : Fin 4 → ℕ) : ℕ := readTime kind a + (kind.val + 2)

lemma read_one_run (kind : Fin 4) (hk : arity kind = 1) (v : Option Bool)
    (d : Data) (a : Fin 4 → ℕ) (tail : Str) (hc : d.wires = baseWires (a 3))
    (h1 : a 1 = 0) (h2 : a 2 = 0) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[a 0 + 1]
      (some (cfg C (.read kind 0) v {d with input := encNat (a 0) ++ tail})) =
      some (cfg C (.emit kind 0) (some false)
        {d with input := tail, wires := fun j => List.replicate (a j) true}) := by
  rw [read_run C kind 0 v d (a 0) tail]
  simp only [nextRead, hk, Fin.val_zero, Nat.zero_add, lt_self_iff_false, ite_false]
  congr 1; congr 2; funext j; fin_cases j <;> simp [hc, baseWires, h1, h2]

lemma read_two_run (kind : Fin 4) (hk : arity kind = 2) (v : Option Bool)
    (d : Data) (a : Fin 4 → ℕ) (tail : Str) (hc : d.wires = baseWires (a 3))
    (h2 : a 2 = 0) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[a 0 + a 1 + 2]
      (some (cfg C (.read kind 0) v {d with input := encNat (a 0) ++ (encNat (a 1) ++ tail)})) =
      some (cfg C (.emit kind 0) (some false)
        {d with input := tail, wires := fun j => List.replicate (a j) true}) := by
  rw [show a 0 + a 1 + 2 = (a 1 + 1) + (a 0 + 1) by omega, Function.iterate_add_apply,
    read_run C kind 0 v d (a 0) (encNat (a 1) ++ tail)]
  have hn : nextRead kind 0 = .read kind 1 := by simp [nextRead, hk]
  rw [hn, read_run C kind 1 (some false)
    {d with wires := Function.update d.wires 0 (List.replicate (a 0) true ++ d.wires 0)} (a 1) tail]
  simp only [nextRead, hk, Fin.val_one, lt_self_iff_false, ite_false]
  congr 1; congr 2; funext j; fin_cases j <;> simp [hc, baseWires, h2]

lemma read_three_run (kind : Fin 4) (hk : arity kind = 3) (v : Option Bool)
    (d : Data) (a : Fin 4 → ℕ) (tail : Str) (hc : d.wires = baseWires (a 3)) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[a 0 + a 1 + a 2 + 3]
      (some (cfg C (.read kind 0) v {d with input := encNat (a 0) ++ (encNat (a 1) ++ (encNat (a 2) ++ tail))})) =
      some (cfg C (.emit kind 0) (some false)
        {d with input := tail, wires := fun j => List.replicate (a j) true}) := by
  rw [show a 0 + a 1 + a 2 + 3 = (a 2 + 1) + ((a 1 + 1) + (a 0 + 1)) by omega,
    Function.iterate_add_apply _ (a 2 + 1) ((a 1 + 1) + (a 0 + 1)), Function.iterate_add_apply _ (a 1 + 1) (a 0 + 1),
    read_run C kind 0 v d (a 0) _]
  have hn0 : nextRead kind 0 = .read kind 1 := by simp [nextRead, hk]
  have hn1 : nextRead kind 1 = .read kind 2 := by simp [nextRead, hk]
  rw [hn0, read_run C kind 1 (some false)
    {d with wires := Function.update d.wires 0 (List.replicate (a 0) true ++ d.wires 0)} (a 1) _]
  rw [hn1, read_run C kind 2 (some false)
    {d with wires := Function.update (Function.update d.wires 0 (List.replicate (a 0) true ++ d.wires 0)) 1 (List.replicate (a 1) true ++ (Function.update d.wires 0 (List.replicate (a 0) true ++ d.wires 0)) 1)} (a 2) tail]
  have hn2 : nextRead kind 2 = .emit kind 0 := by simp [nextRead, hk]
  rw [hn2]
  congr 1; congr 2; funext j; fin_cases j <;> simp [hc, baseWires]

lemma parse_gate_run (kind : Fin 4) (v : Option Bool) (d : Data) (a : Fin 4 → ℕ) (tail : Str)
    (hc : d.wires = baseWires (a 3)) (hz : Valid kind a) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[parseTime kind a]
      (some (cfg C .gate v {d with input := (rawInstr kind a).encode ++ tail})) =
      some (cfg C (.emit kind 0) (some false)
        {d with input := tail, wires := fun j => List.replicate (a j) true}) := by
  rw [parseTime, Function.iterate_add_apply]
  have he : (rawInstr kind a).encode ++ tail = encNat kind.val ++ (sourceWires kind a ++ tail) := by
    simp [RawEncoding.Instruction.encode, sourceWires, rawInstr, List.append_assoc]
  rw [he, tag_dispatch_run C kind v d (sourceWires kind a ++ tail)]
  fin_cases kind
  · simpa [sourceWires, rawInstr, readTime, List.append_assoc] using read_one_run C 0 rfl (some false) d a tail hc hz.1 hz.2
  · simpa [sourceWires, rawInstr, readTime, List.append_assoc] using read_two_run C 1 rfl (some false) d a tail hc hz
  · simpa [sourceWires, rawInstr, readTime, List.append_assoc] using read_three_run C 2 rfl (some false) d a tail hc
  · simpa [sourceWires, rawInstr, readTime, List.append_assoc] using read_two_run C 3 rfl (some false) d a tail hc hz

def bodyCode (kind : Fin 4) (a : Fin 4 → ℕ) : Str := (C.plan kind).flatMap (tokenBits a)
def gateCount (kind : Fin 4) : ℕ := ((C.plan kind).map tokenCount).sum
def gateTime (kind : Fin 4) (a : Fin 4 → ℕ) : ℕ :=
  parseTime kind a + (((C.plan kind).map (tokenCost a)).sum + 1) + (a 0 + a 1 + a 2 + 3)

lemma exec_plan_effect (kind : Fin 4) (a : Fin 4 → ℕ) (d : Data) :
    execTokens a (C.plan kind) d =
      {d with body := (bodyCode C kind a).reverse ++ d.body, count := List.replicate (gateCount C kind) true ++ d.count} := by
  rw [execTokens_effect]; rfl

lemma clear_sources_run (a : Fin 4 → ℕ) (v : Option Bool) (d : Data)
    (hw : ∀ j, d.wires j = List.replicate (a j) true) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[a 0 + a 1 + a 2 + 3]
      (some (cfg C (.clear 0) v d)) =
      some (cfg C .gate none {d with wires := baseWires (a 3)}) := by
  rw [show a 0 + a 1 + a 2 + 3 = (a 2 + 1) + ((a 1 + 1) + (a 0 + 1)) by omega,
    Function.iterate_add_apply _ (a 2 + 1) ((a 1 + 1) + (a 0 + 1)),
    Function.iterate_add_apply _ (a 1 + 1) (a 0 + 1), clear_actual_run C 0 v d (a 0) (hw 0)]
  change (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[a 2 + 1]
    ((fun q : Option (machine C).Cfg => q.bind (machine C).step)^[a 1 + 1]
      (some (cfg C (.clear 1) none {d with wires := Function.update d.wires 0 []}))) = _
  rw [clear_actual_run C 1 none _ (a 1) (by simpa using hw 1)]
  change (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[a 2 + 1]
    (some (cfg C (.clear 2) none {d with wires := Function.update (Function.update d.wires 0 []) 1 []})) = _
  rw [clear_actual_run C 2 none _ (a 2) (by simpa using hw 2)]
  congr 1; congr 2; funext j; fin_cases j <;> simp [baseWires, hw]

lemma gate_run (kind : Fin 4) (v : Option Bool) (d : Data) (a : Fin 4 → ℕ) (tail : Str)
    (hc : d.wires = baseWires (a 3)) (htmp : d.tmp = []) (hz : Valid kind a) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[gateTime C kind a]
      (some (cfg C .gate v {d with input := (rawInstr kind a).encode ++ tail})) =
      some (cfg C .gate none {d with input := tail, body := (bodyCode C kind a).reverse ++ d.body, count := List.replicate (gateCount C kind) true ++ d.count}) := by
  rw [gateTime, show parseTime kind a + (((C.plan kind).map (tokenCost a)).sum + 1) + (a 0 + a 1 + a 2 + 3) =
      (a 0 + a 1 + a 2 + 3) + ((((C.plan kind).map (tokenCost a)).sum + 1) + parseTime kind a) by omega,
    Function.iterate_add_apply _ (a 0 + a 1 + a 2 + 3) _,
    Function.iterate_add_apply _ (((C.plan kind).map (tokenCost a)).sum + 1) _,
    parse_gate_run C kind v d a tail hc hz]
  rw [emit_plan_run C kind (some false) {d with input := tail, wires := fun j => List.replicate (a j) true}
    a (fun _ => rfl) htmp, exec_plan_effect C]
  simpa only [hc] using clear_sources_run C a none
    {d with input := tail, wires := fun j => List.replicate (a j) true, body := (bodyCode C kind a).reverse ++ d.body, count := List.replicate (gateCount C kind) true ++ d.count}
    (fun _ => rfl)

abbrev Recipe := Fin 4 × (Fin 4 → ℕ)
def Recipe.Valid (r : Recipe) : Prop := FinitePlanTM.Valid r.1 r.2

def sourceBody (rs : List Recipe) : Str := rs.flatMap (fun r => (rawInstr r.1 r.2).encode)
def targetBody (rs : List Recipe) : Str := rs.flatMap (fun r => bodyCode C r.1 r.2)
def targetCount (rs : List Recipe) : ℕ := (rs.map (fun r => gateCount C r.1)).sum
def bodyTime (rs : List Recipe) : ℕ := (rs.map (fun r => gateTime C r.1 r.2)).sum

lemma body_run (N : ℕ) (rs : List Recipe) : ∀ (v : Option Bool) (d : Data) (tail : Str)
    (hc : d.wires = baseWires N) (htmp : d.tmp = []) (hv : ∀ r ∈ rs, r.Valid ∧ r.2 3 = N),
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[bodyTime C rs]
      (some (cfg C .gate v {d with input := sourceBody rs ++ tail})) =
      some (cfg C .gate (if rs = [] then v else none)
        {d with input := tail, body := (targetBody C rs).reverse ++ d.body, count := List.replicate (targetCount C rs) true ++ d.count}) := by
  induction rs with
  | nil => intro v d tail hc htmp hv; simp [bodyTime, sourceBody, targetBody, targetCount]
  | cons r rs ih =>
    intro v d tail hc htmp hv
    simp only [bodyTime, List.map_cons, List.sum_cons, sourceBody, List.flatMap_cons, List.append_assoc]
    rw [Nat.add_comm (gateTime C r.1 r.2), Function.iterate_add_apply]
    have hg := gate_run C r.1 v d r.2 (sourceBody rs ++ tail)
      (by rw [(hv r (by simp)).2]; exact hc) htmp (hv r (by simp)).1
    simp only [sourceBody] at hg
    rw [hg]
    have htail := ih none
      {d with body := (bodyCode C r.1 r.2).reverse ++ d.body, count := List.replicate (gateCount C r.1) true ++ d.count}
      tail hc htmp (fun q hq => hv q (by simp [hq]))
    simp only [bodyTime, sourceBody] at htail
    rw [htail]
    simp only [targetBody, List.flatMap_cons, List.reverse_append, List.append_assoc,
      targetCount, List.map_cons, List.sum_cons, List.cons_ne_nil, if_false, ite_self]
    have hcnt : List.replicate ((rs.map (fun q => gateCount C q.1)).sum) true ++
        (List.replicate (gateCount C r.1) true ++ d.count) =
        List.replicate (gateCount C r.1 + (rs.map (fun q => gateCount C q.1)).sum) true ++ d.count := by
      rw [← List.append_assoc, ← List.replicate_add, Nat.add_comm]
    rw [hcnt]

lemma rawInstr_args_le (kind : Fin 4) (a : Fin 4 → ℕ) (hz : Valid kind a) :
    a 0 + a 1 + a 2 ≤ (rawInstr kind a).encode.length := by
  fin_cases kind <;> simp [Valid] at hz <;>
    simp [rawInstr, RawEncoding.Instruction.encode, RawEncoding.encNat_length] <;> omega

lemma parseTime_length (kind : Fin 4) (a : Fin 4 → ℕ) :
    parseTime kind a = (rawInstr kind a).encode.length + 1 := by
  fin_cases kind <;> simp [parseTime, readTime, rawInstr, RawEncoding.Instruction.encode, RawEncoding.encNat_length] <;> omega

lemma arg_le (a : Fin 4 → ℕ) (j : Fin 4) : a j ≤ a 0 + a 1 + a 2 + a 3 := by
  fin_cases j
  · change a 0 ≤ a 0 + a 1 + a 2 + a 3; omega
  · change a 1 ≤ a 0 + a 1 + a 2 + a 3; omega
  · change a 2 ≤ a 0 + a 1 + a 2 + a 3; omega
  · change a 3 ≤ a 0 + a 1 + a 2 + a 3; omega

lemma tokenCost_bound (a : Fin 4 → ℕ) (t : Token) :
    tokenCost a t ≤ 2 * (a 0 + a 1 + a 2 + a 3) + 3 := by
  cases t with
  | addr j => have h := arg_le a j; simp only [tokenCost]; omega
  | bit b => simp only [tokenCost]; omega
  | count => simp only [tokenCost]; omega

lemma sum_map_le (ts : List Token) (f : Token → ℕ) (B : ℕ) (hf : ∀ t ∈ ts, f t ≤ B) :
    (ts.map f).sum ≤ ts.length * B := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have ht := hf t (by simp)
    have hi := ih (fun q hq => hf q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

lemma plan_cost_bound (kind : Fin 4) (a : Fin 4 → ℕ) :
    ((C.plan kind).map (tokenCost a)).sum ≤ 2048 * (2 * (a 0 + a 1 + a 2 + a 3) + 3) :=
  (sum_map_le (C.plan kind) _ _ (fun t _ => tokenCost_bound a t)).trans
    (Nat.mul_le_mul_right _ (Nat.le_of_lt (C.plan_bound kind)))

lemma gateTime_bound (kind : Fin 4) (a : Fin 4 → ℕ) (hz : Valid kind a) :
    gateTime C kind a ≤ 10000 * ((rawInstr kind a).encode.length + a 3 + 1) := by
  have hp := plan_cost_bound C kind a
  have ha := rawInstr_args_le kind a hz
  rw [gateTime, parseTime_length]
  omega

lemma tokenBits_length_le (a : Fin 4 → ℕ) (t : Token) :
    (tokenBits a t).length ≤ tokenCost a t := by
  cases t <;> simp [tokenBits, tokenCost, RawEncoding.encNat_length] <;> omega

lemma bodyCode_length_bound (kind : Fin 4) (a : Fin 4 → ℕ) (hz : Valid kind a) :
    (bodyCode C kind a).length ≤ 10000 * ((rawInstr kind a).encode.length + a 3 + 1) := by
  have hp := plan_cost_bound C kind a
  have ha := rawInstr_args_le kind a hz
  rw [bodyCode, List.length_flatMap]
  have hb : ((C.plan kind).map (fun t => (tokenBits a t).length)).sum ≤
      ((C.plan kind).map (tokenCost a)).sum := List.sum_le_sum (fun t _ => tokenBits_length_le a t)
  omega

lemma gateCount_bound (kind : Fin 4) : gateCount C kind ≤ 2048 := by
  have h := sum_map_le (C.plan kind) tokenCount 1 (fun t _ => by cases t <;> simp [tokenCount])
  simp only [Nat.mul_one] at h
  exact h.trans (Nat.le_of_lt (C.plan_bound kind))

lemma bodyTime_bound (N : ℕ) (rs : List Recipe) (hv : ∀ r ∈ rs, r.Valid ∧ r.2 3 = N) :
    bodyTime C rs ≤ 10000 * ((sourceBody rs).length + rs.length * (N + 1)) := by
  induction rs with
  | nil => simp [bodyTime, sourceBody]
  | cons r rs ih =>
    have hg := gateTime_bound C r.1 r.2 (hv r (by simp)).1
    rw [(hv r (by simp)).2] at hg
    have hi := ih (fun q hq => hv q (by simp [hq]))
    simp only [bodyTime, List.map_cons, List.sum_cons, sourceBody, List.flatMap_cons, List.length_append, List.length_cons] at *
    have hm : (rs.length + 1) * (N + 1) = rs.length * (N + 1) + (N + 1) := by ring
    rw [hm]; omega

lemma targetBody_length_bound (N : ℕ) (rs : List Recipe) (hv : ∀ r ∈ rs, r.Valid ∧ r.2 3 = N) :
    (targetBody C rs).length ≤ 10000 * ((sourceBody rs).length + rs.length * (N + 1)) := by
  induction rs with
  | nil => simp [targetBody, sourceBody]
  | cons r rs ih =>
    have hg := bodyCode_length_bound C r.1 r.2 (hv r (by simp)).1
    rw [(hv r (by simp)).2] at hg
    have hi := ih (fun q hq => hv q (by simp [hq]))
    simp only [targetBody, sourceBody, List.flatMap_cons, List.length_append, List.length_cons] at *
    have hm : (rs.length + 1) * (N + 1) = rs.length * (N + 1) + (N + 1) := by ring
    rw [hm]; omega

lemma targetCount_bound (rs : List Recipe) : targetCount C rs ≤ 2048 * rs.length := by
  induction rs with
  | nil => simp [targetCount]
  | cons r rs ih =>
    have h := gateCount_bound C r.1
    simp only [targetCount, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

def sourceHeader (m a o : ℕ) : Str := encNat m ++ encNat a ++ encNat o
def headerDelta : ℕ := C.headerOffset 0 + C.headerOffset 1 + C.headerOffset 2
def targetHeader (m a o : ℕ) : Str :=
  sourceHeader (m + C.headerOffset 0) (a + C.headerOffset 1) (o + C.headerOffset 2)
def sourceCode (m a o : ℕ) (rs : List Recipe) : Str := sourceHeader m a o ++ encNat rs.length ++ sourceBody rs
def targetCode (m a o : ℕ) (rs : List Recipe) : Str :=
  targetHeader C m a o ++ encNat (targetCount C rs) ++ targetBody C rs

def fullTime (m a o : ℕ) (rs : List Recipe) : ℕ :=
  2 * (sourceHeader m a o).length + rs.length + bodyTime C rs + (targetBody C rs).length +
    targetCount C rs + (m + a) + headerDelta C + 9

lemma sourceHeader_length (m a o : ℕ) : (sourceHeader m a o).length = m + a + o + 3 := by
  simp [sourceHeader, RawEncoding.encNat_length]; omega

lemma targetHeader_length (m a o : ℕ) : (targetHeader C m a o).length = (sourceHeader m a o).length + headerDelta C := by
  simp only [targetHeader, sourceHeader_length, headerDelta]; omega

lemma capture_first (m : ℕ) : capture 0 m (fun _ => []) = baseWires m := by
  funext j; fin_cases j <;> simp [capture, baseWires]

lemma capture_second (m a : ℕ) : capture 1 a (baseWires m) = baseWires (m + a) := by
  funext j
  fin_cases j <;> simp [capture, baseWires]
  all_goals simpa only [Nat.add_comm] using (List.replicate_add (a := true) a m).symm

lemma capture_third (N o : ℕ) : capture 2 o (baseWires N) = baseWires N := by simp [capture]

lemma header_all_run (m a o : ℕ) (tail : Str) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[(sourceHeader m a o).length + 3]
      (some (cfg C (.headerStart 0) none {input := sourceHeader m a o ++ tail})) =
      some (cfg C .discardCount (some false)
        {input := tail, header := (targetHeader C m a o).reverse, wires := baseWires (m + a)}) := by
  rw [show (sourceHeader m a o).length + 3 = (o + 2) + ((a + 2) + (m + 2)) by rw [sourceHeader_length]; omega,
    Function.iterate_add_apply _ (o + 2) ((a + 2) + (m + 2)), Function.iterate_add_apply _ (a + 2) (m + 2)]
  simp only [sourceHeader, List.append_assoc]
  rw [header_offset_run C 0 none {} m (encNat a ++ (encNat o ++ tail))]
  simp only [capture_first, List.append_nil]
  change (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[o + 2]
    ((fun q : Option (machine C).Cfg => q.bind (machine C).step)^[a + 2]
      (some (cfg C (.headerStart 1) (some false)
        {input := encNat a ++ (encNat o ++ tail), header := (encNat (m + C.headerOffset 0)).reverse, wires := baseWires m}))) = _
  rw [header_offset_run C 1 (some false) {header := (encNat (m + C.headerOffset 0)).reverse, wires := baseWires m} a (encNat o ++ tail)]
  simp only [capture_second]
  change (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[o + 2]
    (some (cfg C (.headerStart 2) (some false)
      {input := encNat o ++ tail,
        header := (encNat (a + C.headerOffset 1)).reverse ++ (encNat (m + C.headerOffset 0)).reverse,
        wires := baseWires (m + a)})) = _
  rw [header_offset_run C 2 (some false)
    {header := (encNat (a + C.headerOffset 1)).reverse ++ (encNat (m + C.headerOffset 0)).reverse, wires := baseWires (m + a)} o tail]
  simp only [capture_third, targetHeader, sourceHeader, List.reverse_append, List.append_assoc]
  rfl

lemma finish_all_run (H B : Str) (N : ℕ) (v : Option Bool) :
    (fun q : Option (machine C).Cfg => q.bind (machine C).step)^[B.length + N + H.length + 3]
      (some (cfg C (.finish 0) v {header := H.reverse, count := List.replicate N true, body := B.reverse})) =
      some (haltList (machine C) (H ++ encNat N ++ B)) := by
  rw [show B.length + N + H.length + 3 = (H.reverse.length + 1) +
      (((List.replicate N true).length + 1) + (B.reverse.length + 1)) by simp; omega,
    Function.iterate_add_apply _ (H.reverse.length + 1) _,
    Function.iterate_add_apply _ ((List.replicate N true).length + 1) _]
  rw [finish_body_run C v {header := H.reverse, count := List.replicate N true} B.reverse]
  simp only [List.reverse_reverse, List.append_nil]
  rw [finish_count_run C none {header := H.reverse, output := false :: B} (List.replicate N true)]
  simp only [List.reverse_replicate]
  rw [finish_header_run C none {output := List.replicate N true ++ false :: B} H.reverse]
  simp only [List.reverse_reverse, encNat, List.append_assoc, List.singleton_append]
  simp only [haltList, machine]
  congr 2; funext k; fin_cases k <;> rfl

abbrev transition : Option (machine C).Cfg → Option (machine C).Cfg := fun q => q.bind (machine C).step

lemma run_trans {n m : ℕ} {a b c : Option (machine C).Cfg}
    (hn : (transition C)^[n] a = b) (hm : (transition C)^[m] b = c) : (transition C)^[n + m] a = c := by
  rw [Nat.add_comm n m, Function.iterate_add_apply, hn, hm]

lemma full_run (m a o : ℕ) (rs : List Recipe)
    (hv : ∀ r ∈ rs, r.Valid ∧ r.2 3 = m + a) :
    (transition C)^[fullTime C m a o rs] (some (initList (machine C) (sourceCode m a o rs))) =
      some (haltList (machine C) (targetCode C m a o rs)) := by
  have hi : initList (machine C) (sourceCode m a o rs) = cfg C (.headerStart 0) none {input := sourceCode m a o rs} := by
    simp only [initList, cfg, machine, Data.stacks]
    congr 1; funext k; fin_cases k <;> rfl
  have hh := header_all_run C m a o (encNat rs.length ++ sourceBody rs)
  have hd := discard_run C (some false) {header := (targetHeader C m a o).reverse, wires := baseWires (m + a)} rs.length (sourceBody rs)
  have hb := body_run C (m + a) rs (some false) {header := (targetHeader C m a o).reverse, wires := baseWires (m + a)} [] rfl rfl hv
  simp only [List.append_nil, List.nil_append] at hh hd hb
  have he := gate_nil_step C (if rs = [] then some false else none)
    {header := (targetHeader C m a o).reverse, wires := baseWires (m + a),
      count := List.replicate (targetCount C rs) true, body := (targetBody C rs).reverse}
  change (transition C)^[1] (some (cfg C .gate (if rs = [] then some false else none)
    {header := (targetHeader C m a o).reverse, wires := baseWires (m + a),
      count := List.replicate (targetCount C rs) true, body := (targetBody C rs).reverse})) = _ at he
  have hc := clear_actual_run C 3 none
    {header := (targetHeader C m a o).reverse, wires := baseWires (m + a),
      count := List.replicate (targetCount C rs) true, body := (targetBody C rs).reverse}
    (m + a) (by simp [baseWires])
  have hz : Function.update (baseWires (m + a)) 3 [] = fun _ => [] := by
    funext j; fin_cases j <;> simp [baseWires]
  simp only [hz, nextClear, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq, ite_false] at hc
  have hf := finish_all_run C (targetHeader C m a o) (targetBody C rs) (targetCount C rs) none
  have h := run_trans C (run_trans C (run_trans C (run_trans C (run_trans C hh hd) hb) he) hc) hf
  rw [hi]
  convert h using 1 <;> simp only [fullTime, sourceCode, targetCode, List.append_assoc, targetHeader_length C] <;> congr 1 <;> omega

lemma fullTime_bound (m a o : ℕ) (rs : List Recipe)
    (hv : ∀ r ∈ rs, r.Valid ∧ r.2 3 = m + a) :
    fullTime C m a o rs ≤ 100000 * ((sourceCode m a o rs).length + headerDelta C + 1) ^ 2 := by
  let L := (sourceCode m a o rs).length
  have hL : L = (sourceHeader m a o).length + (rs.length + 1) + (sourceBody rs).length := by
    simp [L, sourceCode, RawEncoding.encNat_length]; omega
  have hH : (sourceHeader m a o).length ≤ L := by omega
  have hN : m + a ≤ L := by rw [sourceHeader_length] at hH; omega
  have hn : rs.length ≤ L := by omega
  have hB : (sourceBody rs).length ≤ L := by omega
  have hp := Nat.mul_le_mul hn (Nat.add_le_add_right hN 1)
  have ht := bodyTime_bound C (m + a) rs hv
  have hb := targetBody_length_bound C (m + a) rs hv
  have hc := targetCount_bound C rs
  change fullTime C m a o rs ≤ 100000 * (L + headerDelta C + 1) ^ 2
  unfold fullTime
  nlinarith

end FinitePlanTM

namespace HTTM

section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

abbrev Token := FinitePlanTM.Token

def emitRef (j : Fin 4) (offset : ℕ) : List Token :=
  List.replicate offset (.bit true) ++ [.addr j]

def tagsPlan (address : ℕ → List Token) (gs : List RawEncoding.Instruction) : List Token :=
  gs.flatMap (fun i => [.count] ++ (encNat i.gate).map FinitePlanTM.Token.bit ++ i.wires.flatMap address)

def xAddress (j : ℕ) : List Token :=
  if j = 0 then emitRef 3 1 else if j = 1 then emitRef 0 0 else if j = 2 then emitRef 3 0 else emitRef 3 2

def cnotAddress (j : ℕ) : List Token :=
  if j = 0 then emitRef 3 0 else if j = 1 then emitRef 0 0 else if j = 2 then emitRef 1 0 else emitRef 3 1

def plan (kind : Fin 4) : List Token :=
  if kind = 0 then tagsPlan xAddress htXTags else if kind = 1 then tagsPlan cnotAddress htCnotTags else
    if kind = 2 then [.count, .bit true, .bit false, .addr 0, .addr 1, .addr 2] else
      [.count, .bit false, .addr 0, .count, .bit false, .addr 1]

def config : FinitePlanTM.Config where
  plan := plan
  headerOffset := ![0, 3, 0]
  plan_bound kind := by fin_cases kind <;> decide

lemma config_delta : FinitePlanTM.headerDelta config = 3 := rfl

lemma plan_bits (kind : Fin 4) (a : Fin 4 → ℕ) :
    FinitePlanTM.bodyCode config kind a =
      (htCompileRawInstr (a 3) (FinitePlanTM.rawInstr kind a)).flatMap RawEncoding.Instruction.encode := by
  fin_cases kind <;> simp [FinitePlanTM.bodyCode, config, plan, tagsPlan, xAddress, cnotAddress, emitRef,
    FinitePlanTM.tokenBits, htCompileRawInstr, FinitePlanTM.rawInstr, RawEncoding.placeTags,
    htXTags, htCnotTags, htCzTags, htQuarterTags, RawEncoding.Instruction.encode, encNat,
    List.append_assoc, List.replicate_succ]

lemma plan_count (kind : Fin 4) (a : Fin 4 → ℕ) :
    FinitePlanTM.gateCount config kind = (htCompileRawInstr (a 3) (FinitePlanTM.rawInstr kind a)).length := by
  fin_cases kind <;> simp [FinitePlanTM.gateCount, config, plan, tagsPlan, xAddress, cnotAddress, emitRef,
    FinitePlanTM.tokenCount, htCompileRawInstr, FinitePlanTM.rawInstr, RawEncoding.placeTags,
    htXTags, htCnotTags, htCzTags, htQuarterTags, encNat]

noncomputable def instrRecipe {n : ℕ} (N : ℕ) (i : Instr gatesG2 n) : FinitePlanTM.Recipe :=
  (⟨i.gate.val, by have h := i.gate.isLt; change i.gate.val < 4 at h; exact h⟩,
    fun j => if j = 3 then N else ((RawEncoding.eraseInstr i).wires[j.val]?).getD 0)

lemma instrRecipe_valid {n : ℕ} (N : ℕ) (i : Instr gatesG2 n) :
    (instrRecipe N i).Valid ∧ (instrRecipe N i).2 3 = N := by
  rcases i with ⟨g, t⟩
  fin_cases g <;> simp [instrRecipe, FinitePlanTM.Recipe.Valid, FinitePlanTM.Valid, RawEncoding.eraseInstr, List.ofFn_succ]

lemma rawInstr_instrRecipe {n : ℕ} (N : ℕ) (i : Instr gatesG2 n) :
    FinitePlanTM.rawInstr (instrRecipe N i).1 (instrRecipe N i).2 = RawEncoding.eraseInstr i := by
  rcases i with ⟨g, t⟩
  fin_cases g <;> rfl

lemma instrRecipe_count {n : ℕ} (N : ℕ) (i : Instr gatesG2 n) :
    FinitePlanTM.gateCount config (instrRecipe N i).1 = (htCompileRawInstr N (RawEncoding.eraseInstr i)).length := by
  rw [plan_count (instrRecipe N i).1 (instrRecipe N i).2, (instrRecipe_valid N i).2, rawInstr_instrRecipe]

lemma instrRecipe_bodyCode {n : ℕ} (N : ℕ) (i : Instr gatesG2 n) :
    FinitePlanTM.bodyCode config (instrRecipe N i).1 (instrRecipe N i).2 =
      (htCompileRawInstr N (RawEncoding.eraseInstr i)).flatMap RawEncoding.Instruction.encode := by
  rw [plan_bits, (instrRecipe_valid N i).2, rawInstr_instrRecipe]

lemma sourceCode_verifier (V : Verifier gatesG2) :
    FinitePlanTM.sourceCode V.proofQubits V.ancillaQubits V.output.val
      (V.gates.map (instrRecipe (V.proofQubits + V.ancillaQubits))) = V.encode := by
  simp only [FinitePlanTM.sourceCode, FinitePlanTM.sourceHeader, FinitePlanTM.sourceBody,
    List.flatMap_map, Function.comp_def, rawInstr_instrRecipe, RawEncoding.eraseInstr_encode, List.length_map]
  simp only [Verifier.encode, encodeGates, List.append_assoc]

lemma targetCode_verifier (V : Verifier gatesG2) :
    FinitePlanTM.targetCode config V.proofQubits V.ancillaQubits V.output.val
      (V.gates.map (instrRecipe (V.proofQubits + V.ancillaQubits))) = (htCompileVerifier V).encode := by
  calc
    _ = (htCompileRaw (RawEncoding.eraseVerifier V)).encode := by
      simp only [FinitePlanTM.targetCode, FinitePlanTM.targetHeader, FinitePlanTM.sourceHeader,
        FinitePlanTM.targetCount, FinitePlanTM.targetBody, List.map_map, List.flatMap_map,
        Function.comp_def, instrRecipe_count, instrRecipe_bodyCode, htCompileRaw,
        RawEncoding.eraseVerifier, RawEncoding.Circuit.encode, List.length_flatMap,
        List.flatMap_assoc, List.append_assoc]
      rfl
    _ = _ := by rw [htCompileRaw_erase, RawEncoding.eraseVerifier_encode]

noncomputable def timePolynomial : Polynomial ℕ := 100000 * (Polynomial.X + 4) ^ 2

noncomputable def outputs_verifier (V : Verifier gatesG2) :
    TM2OutputsInTime (FinitePlanTM.machine config) V.encode (some (htCompileCode V.encode))
      (timePolynomial.eval V.encode.length) where
  steps := FinitePlanTM.fullTime config V.proofQubits V.ancillaQubits V.output.val
    (V.gates.map (instrRecipe (V.proofQubits + V.ancillaQubits)))
  evals_in_steps := by
    rw [htCompileCode_encode, ← targetCode_verifier V, ← sourceCode_verifier V]
    exact FinitePlanTM.full_run config _ _ _ _ (by
      intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact instrRecipe_valid _ i)
  steps_le_m := by
    have h := FinitePlanTM.fullTime_bound config V.proofQubits V.ancillaQubits V.output.val
      (V.gates.map (instrRecipe (V.proofQubits + V.ancillaQubits)))
      (by intro r hr; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; exact instrRecipe_valid _ i)
    simpa only [sourceCode_verifier, config_delta, timePolynomial, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Nat.add_assoc, show (3 + 1 : ℕ) = 4 from rfl] using h

end

end HTTM

/-- `HTCompiler` is uniform in polynomial time on all `Verifier gatesG2` codes. -/
theorem htCompileCode_uniform : UniformOnVerifierCodes gatesG2 htCompileCode :=
  uniformOnVerifierCodes_of_bool_tm (FinitePlanTM.machine HTTM.config) (Equiv.refl Bool) (Equiv.refl Bool)
    HTTM.timePolynomial (fun V => by simpa [List.map_id] using HTTM.outputs_verifier V)

/-- Exact class transport: `QMAClass gatesG2 c s ⊆ QMAClass gatesHT c s`. -/
theorem qmaClass_g2_subset_ht (c s : ℝ) : QMAClass gatesG2 c s ⊆ QMAClass gatesHT c s :=
  qmaClass_transport htCompileVerifier htCompileCode htCompileCode_uniform
    htCompileCode_encode
    (fun V h => (htCompileVerifier_acceptsSomeProof V c).mpr h)
    (fun V h => (htCompileVerifier_acceptsAllAtMost V s).mpr h)

/-! ### 4.5: Full Gate-Set Independence (`gatesHP = gatesG2 = gatesHT`) -/

theorem qmaClass_hp_eq_g2 (c s : ℝ) : QMAClass gatesHP c s = QMAClass gatesG2 c s :=
  Set.Subset.antisymm (qmaClass_hp_subset_g2 c s)
    ((qmaClass_g2_subset_ht c s).trans (qmaClass_ht_subset_hp c s))

theorem qmaClass_g2_eq_ht (c s : ℝ) : QMAClass gatesG2 c s = QMAClass gatesHT c s :=
  Set.Subset.antisymm (qmaClass_g2_subset_ht c s)
    ((qmaClass_ht_subset_hp c s).trans (qmaClass_hp_subset_g2 c s))

theorem qmaClass_hp_eq_ht (c s : ℝ) : QMAClass gatesHP c s = QMAClass gatesHT c s :=
  (qmaClass_hp_eq_g2 c s).trans (qmaClass_g2_eq_ht c s)

end TM2Uniformity

end QMC.QMA.GateCompilers
