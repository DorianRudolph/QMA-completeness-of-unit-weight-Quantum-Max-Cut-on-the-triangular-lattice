import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import QMC.QMA.PolyRAM
import QMC.QMA.GateCompilers
import QMC.QMA.QMCProblem
import QMC.Preconditions.PiddockFull
import QMC.Preconditions.PiddockGadgets
import QMC.Reduction.MainTheorem

import QMC.QMA.ComputablePiddock_Stage10

/-!
# Constructive, Polynomial-Time TM2-Computable Piddock Reduction

Proves a 100% constructive, non-vacuous, polynomial-time TM2-computable Piddock reduction from
ANY language `L ∈ QMAPerfectCompleteness.Main.QMA` to canonical positive-weight triangular-lattice
Heisenberg instances (`TriangularWeightedHeisenbergInstance`), with:
- ZERO `Classical.choose` in the reduction function,
- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms,
- Genuine `QAlgorithms.Complexity.PolyTimeComputable` (`TM2ComputableInPolyTime`) proved via
  `QMC.QMA.PolyRAM` (`RAMProg.polyTimeComputable`, `polyTimeComputable_comp`),
- Explicit polynomial bounds on site count, edge count, edge weights (strictly positive integers),
  thresholds (exact integers), and inverse-polynomial (in fact `≥ 1`) promise gap!
-/

set_option backward.isDefEq.respectTransparency false

namespace QMC.QMA

open QAlgorithms.Complexity QMAPerfectCompleteness.Main QMAPerfectCompleteness.Uniformity
open QMC.QMA.PolyRAM QMC.QMA.GateCompilers
open QMC.Spin QMC.Routing QMC.Reduction
open QMC.Preconditions.BDL QMC.Preconditions.Tensor QMC.Preconditions.CMP
open QMC.Preconditions.CMPGlobal QMC.Preconditions.Mediator QMC.Preconditions.KSV
open QMC.Preconditions.RealCircuit QMC.Preconditions.SnakeCircuit
open QMC.Preconditions.SingletDimer QMC.Preconditions.SignedToPosTri
open QMC.Preconditions.SubdivideGrid QMC.Preconditions.CrossBoxTri
open QMC.Preconditions.OrthoRoute13 QMC.Preconditions.GridToSignedTri
open QMC.Preconditions.GridPauliToHeis QMC.Preconditions.PiddockFull


/-! ## Section 7: End-to-End Constructive, TM2-Computable Piddock Reduction from `QMA` -/

section EndToEndPiddock

/-- **End-to-End String-Level Constructive Piddock Compiler**:
    takes the unary encoding `V.encode` of ANY `gatesG2` verifier `V` and compiles it
    (via Stages 0 → 1 → 2–5 → 6 → 7–10) directly into the canonical binary encoding
    `encodeWeightedTri raw` of a positive-integer-weight triangular-lattice Heisenberg instance!
    100% computable (ZERO `Classical.choose`!). -/
def piddockFromVerifierCode (s : Str) : Str :=
  liftNatListFn (stage7to10Flat (2 * R4_piddock + 1))
    (liftNatListFn cmpToGridHeisFlat
      (liftNatListFn stage2to5Flat (stage01Code s)))

/-- **Genuine Polynomial-Time TM2 Uniformity of `piddockFromVerifierCode`** on all `gatesG2` verifier codes! -/
theorem piddockFromVerifierCode_uniform :
    UniformOnVerifierCodes gatesG2 piddockFromVerifierCode := by
  intro gen V hgen hVenc
  have h01 : PolyTimeComputable (fun x => stage01Code (gen x)) :=
    stage01Code_uniform gen V hgen hVenc
  have h25 : PolyTimeComputable (fun x => liftNatListFn stage2to5Flat (stage01Code (gen x))) :=
    polyTimeComputable_comp h01 stage2to5Flat_polyTimeComputable
  have h6 : PolyTimeComputable (fun x => liftNatListFn cmpToGridHeisFlat (liftNatListFn stage2to5Flat (stage01Code (gen x)))) :=
    polyTimeComputable_comp h25 cmpToGridHeisFlat_polyTimeComputable
  exact polyTimeComputable_comp h6 (stage7to10Flat_polyTimeComputable (2 * R4_piddock + 1))

/-- **100% Constructive Decoder-Wrapped Compiler `Str → RawWeightedTriInstance`** (ZERO `Classical.choose`!).
    On every valid `V.encode`, returns the exact compiled `RawWeightedTriInstance`. -/
def compileFromCode (s : Str) : RawWeightedTriInstance :=
  (decodeWeightedTri (piddockFromVerifierCode s)).getD ⟨[], [], 0, 1⟩

/-- **Constructive Compiler `Verifier gatesG2 → RawWeightedTriInstance`** (defined via computable
    `compileFromCode V.encode`; marked `noncomputable` solely because the domain type `Verifier gatesG2`
    references `gatesG2`, which holds complex gate matrices — ZERO `Classical.choose`!). -/
noncomputable def compileVerifierRaw (V : Verifier gatesG2) : RawWeightedTriInstance :=
  compileFromCode V.encode

private lemma liftNatListFn_encNatList (f : List ℕ → List ℕ) (xs : List ℕ) :
    liftNatListFn f (encNatList xs) = encNatList (f xs) := by
  unfold liftNatListFn; rw [decNatList_encNatList]

private lemma dimerW_le_totNorm (G : GridHeisInt) (hwf : G.WellFormed) :
    (dimerW G.constShift G.edges : ℝ) ≤ 1 + (G.toSignedHeisHam hwf).totNorm := by
  unfold dimerW SignedHeisHam.totNorm SignedHeisHam.edgeNorm GridHeisInt.toSignedHeisHam
  dsimp only
  push_cast
  have h1 : (G.constShift.natAbs : ℝ) = |(G.constShift : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [h1]
  rw [List.map_attach_eq_pmap, List.map_pmap]
  simp only [List.pmap_eq_map]
  have hsum_le : ∀ l : List (ℕ × ℕ × ℤ),
      ((l.map fun e => e.2.2.natAbs).sum : ℝ) ≤ (l.map fun e => 3 * |(e.2.2 : ℝ)|).sum := fun l => by
    induction l with
    | nil => simp
    | cons e tl ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      have he : (e.2.2.natAbs : ℝ) = |(e.2.2 : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hnn : 0 ≤ |(e.2.2 : ℝ)| := abs_nonneg _
      linarith
  rw [List.map_map]; dsimp only [Function.comp_def]
  have := hsum_le G.edges
  linarith only [this]

private lemma verifier_size_le_encode_length {G : GateSet} (W : Verifier G) :
    W.proofQubits + W.ancillaQubits + W.gates.length ≤ W.encode.length := by
  have henc_len : ∀ k : ℕ, (encNat k).length = k + 1 := fun k => by
    unfold encNat; simp
  simp only [Verifier.encode, encodeGates, List.length_append, henc_len]
  omega

set_option maxHeartbeats 800000 in
/-- **Complete Per-Verifier Specification of `compileVerifierRaw` / `piddockFromVerifierCode`**:
    for EVERY `V : Verifier gatesG2`, the constructive compiler produces a well-formed
    positive-integer-weight `RawWeightedTriInstance` whose serialization equals
    `piddockFromVerifierCode V.encode`, with uniform polynomial bounds in the HT-compiled
    verifier size, integer gap `≥ 4`, and exact YES/NO ground-energy soundness! -/
theorem compileVerifierRaw_spec :
    ∃ (C D : ℕ), 1 ≤ C ∧
      ∀ (V : Verifier gatesG2),
        let W := htCompileVerifier (ampFlipVerifierG2 V)
        let S := W.proofQubits + W.ancillaQubits + W.gates.length + 1
        let raw := compileVerifierRaw V
        encodeWeightedTri raw = piddockFromVerifierCode V.encode ∧
        ∃ hwf : raw.WellFormed,
          raw.sites.length ≤ C * S ^ D ∧
          raw.weights.length ≤ C * S ^ D ∧
          (∀ e ∈ raw.weights, 0 < e.2.2 ∧ e.2.2 ≤ C * S ^ D) ∧
          raw.alpha + 4 ≤ raw.beta ∧
          raw.alpha.natAbs ≤ C * S ^ D ∧
          raw.beta.natAbs ≤ C * S ^ D ∧
          (V.AcceptsSomeProof (2 / 3) →
            groundEnergy (raw.toInstance hwf).ham ≤ (raw.alpha : ℝ)) ∧
          (V.AcceptsAllProofsAtMost (1 / 3) →
            (raw.beta : ℝ) ≤ groundEnergy (raw.toInstance hwf).ham) := by
  obtain ⟨C_S25_R, hCS25_pos, h25_all⟩ := stage2to5_spec
  obtain ⟨C710, D710, hC710_pos, h710_all⟩ := stage7to10_spec (2 * R4_piddock + 1)
  -- Keep ALL giant numeric constants opaque so `whnf`/`omega`/`ring` never expand `1001^16` or `^6561`!
  obtain ⟨C25, hC25⟩ : ∃ x : ℕ, x = Nat.ceil C_S25_R + 1 := ⟨_, rfl⟩
  have hC25_le : C_S25_R ≤ (C25 : ℝ) := by
    have h1 : C_S25_R ≤ (Nat.ceil C_S25_R : ℝ) := Nat.le_ceil C_S25_R
    rw [hC25]; push_cast; linarith
  obtain ⟨K1001_16, hK1001_16⟩ : ∃ x : ℕ, x = 1001 ^ 16 := ⟨_, rfl⟩
  obtain ⟨K1001_3, hK1001_3⟩ : ∃ x : ℕ, x = 1001 ^ 3 := ⟨_, rfl⟩
  obtain ⟨K10_20, hK10_20⟩ : ∃ x : ℕ, x = 10 ^ 20 := ⟨_, rfl⟩
  obtain ⟨K10_25, hK10_25⟩ : ∃ x : ℕ, x = 10 ^ 25 := ⟨_, rfl⟩
  obtain ⟨K10_65, hK10_65⟩ : ∃ x : ℕ, x = 10 ^ 65 := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ x : ℕ, x = K10_20 * R_total_piddock ^ 2 * K1001_16 + 191000 * R_total_piddock * K1001_3 + 500000 := ⟨_, rfl⟩
  obtain ⟨A2_sz, hA2_sz⟩ : ∃ x : ℕ, x = 1000 + 2000 * 50000 + 10 := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ x : ℕ, x = C25 * (4 * A1 + 10) ^ 6561 + A2_sz + 10 := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ x : ℕ, x = 48 * 6561 := ⟨_, rfl⟩
  obtain ⟨A6_sz, hA6_sz⟩ : ∃ x : ℕ, x = 10 * A2_sz + 10 := ⟨_, rfl⟩
  obtain ⟨A6, hA6⟩ : ∃ x : ℕ, x = K10_65 * (3 * A2 + 10) ^ 12 + A6_sz + 10 := ⟨_, rfl⟩
  obtain ⟨D6, hD6⟩ : ∃ x : ℕ, x = 12 * D2 := ⟨_, rfl⟩
  obtain ⟨C_fin, hC_fin⟩ : ∃ x : ℕ, x = C710 * (5 * A6 + 1) ^ D710 + C710 * (2 * A6_sz + 2) + 1 := ⟨_, rfl⟩
  obtain ⟨D_fin, hD_fin⟩ : ∃ x : ℕ, x = D6 * D710 + 3 := ⟨_, rfl⟩
  have hK25_le_65 : K10_25 ≤ K10_65 := by rw [hK10_25, hK10_65]; exact Nat.pow_le_pow_right (by decide) (by decide)
  refine ⟨C_fin, D_fin, by clear * - hC_fin; omega, ?_⟩
  intro V W S raw
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  -- Stage 1
  obtain ⟨G1, hwf1, hfl1, hN1, hT1, hloc1, hrad1, hdeg1, hnorm1, ha1_nn, hgap1, hb1_bd, hY1, hN1_sp⟩ :=
    stage1_spec V
  have hgap1_4 : G1.alpha + 4 ≤ G1.beta := by
    have hR1 : 1 ≤ R_total_piddock := by clear * -; unfold R_total_piddock; omega
    clear * - hgap1 hR1; omega
  -- Stage 2–5 (keep `Rz`, `G6`, `inst'` opaque so `whnf`/`positivity`/`omega` never unfold `stage7to10Struct`)
  obtain ⟨Rz, hRz_eq⟩ : ∃ x : RealXZInt, x = stage2to5Struct G1 := ⟨_, rfl⟩
  have hspec25 := h25_all G1 hwf1 hloc1 hrad1 hdeg1 hgap1_4
  dsimp only at hspec25
  rw [← hRz_eq] at hspec25
  obtain ⟨hfl25, hwf25, hN25, hE25, hrad25, hnorm25, hgap25, ha25, hb25, hY25, hN25_sp⟩ := hspec25
  -- Stage 6
  obtain ⟨G6, hG6_eq⟩ : ∃ x : GridHeisInt, x = cmpToGridHeisStruct Rz := ⟨_, rfl⟩
  have hspec6 : cmpToGridHeisFlat (realXZIntToNatList Rz) = gridHeisIntToNatList G6 ∧
      ∃ hwf' : G6.WellFormed,
        G6.N = 4 * Rz.N ∧
        G6.edges.length ≤ 6 * Rz.N + 4 * Rz.twoLocal.length ∧
        (∀ e (he : e ∈ G6.edges),
          |(G6.sites[e.1]'(by have := hwf'.2.2.1 e he; rw [hwf'.1]; omega)).1 -
            (G6.sites[e.2.1]'(by have := hwf'.2.2.1 e he; rw [hwf'.1]; omega)).1| ≤ ((2 * R4_piddock + 1 : ℕ) : ℤ) ∧
          |(G6.sites[e.1]'(by have := hwf'.2.2.1 e he; rw [hwf'.1]; omega)).2 -
            (G6.sites[e.2.1]'(by have := hwf'.2.2.1 e he; rw [hwf'.1]; omega)).2| ≤ ((2 * R4_piddock + 1 : ℕ) : ℤ)) ∧
        (G6.toSignedHeisHam hwf').totNorm ≤ (10 ^ 65 : ℝ) * (realXZHamNorm (Rz.toRealXZHam hwf25) + (Rz.N : ℝ) + 2) ^ 12 ∧
        G6.alpha + 4 ≤ G6.beta ∧
        (G6.alpha.natAbs : ℝ) ≤ (10 ^ 25 : ℝ) * (realXZHamNorm (Rz.toRealXZHam hwf25) + (Rz.N : ℝ) + (Rz.alpha.natAbs : ℝ) + 2) ^ 5 ∧
        (G6.beta.natAbs : ℝ) ≤ (10 ^ 25 : ℝ) * (realXZHamNorm (Rz.toRealXZHam hwf25) + (Rz.N : ℝ) + (Rz.beta.natAbs : ℝ) + 2) ^ 5 ∧
        (QMC.Reduction.groundEnergy (Rz.toRealXZHam hwf25).toMatrix ≤ (Rz.alpha : ℝ) →
          QMC.Reduction.groundEnergy (G6.toSignedHeisHam hwf').toMatrix ≤ (G6.alpha : ℝ)) ∧
        ((Rz.beta : ℝ) ≤ QMC.Reduction.groundEnergy (Rz.toRealXZHam hwf25).toMatrix →
          (G6.beta : ℝ) ≤ QMC.Reduction.groundEnergy (G6.toSignedHeisHam hwf').toMatrix) := by
    rw [hG6_eq]; exact cmpToGridHeisStruct_spec R4_piddock Rz hwf25 hrad25 hgap25
  obtain ⟨hfl6, hwf6, hN6, hE6, hrad6, hnorm6, hgap6, ha6, hb6, hY6, hN6_sp⟩ := hspec6
  -- Stages 7–10
  obtain ⟨inst, hinst_eq⟩ : ∃ x : RawWeightedTriInstance, x = stage7to10Struct (2 * R4_piddock + 1) G6 := ⟨_, rfl⟩
  have hspec710 := h710_all G6 hwf6 hrad6 hgap6
  dsimp only at hspec710
  rw [← hinst_eq] at hspec710
  obtain ⟨hfl710, hwf710, hS710, hW710, hwt710, hgap710, ha710, hb710, hY710, hN710⟩ := hspec710
  -- Exact string equality: `piddockFromVerifierCode V.encode = encodeWeightedTri inst`
  have hpiddock_eq : piddockFromVerifierCode V.encode = encodeWeightedTri inst := by
    unfold piddockFromVerifierCode encodeWeightedTri
    rw [stage01Code_encode, hfl1, liftNatListFn_encNatList, hfl25, liftNatListFn_encNatList,
      hfl6, liftNatListFn_encNatList, hfl710]
  have hraw_eq : raw = inst := by
    dsimp only [raw, compileVerifierRaw, compileFromCode]
    rw [hpiddock_eq, decode_encodeWeightedTri]; rfl
  have henc_eq : encodeWeightedTri raw = piddockFromVerifierCode V.encode := by
    rw [hraw_eq, hpiddock_eq]
  -- Polynomial size bounds in `S`
  have hG1_N_S : G1.N + 1 ≤ 1001 * S ^ 3 := by
    have h1 : W.proofQubits + W.ancillaQubits + 1 ≤ S := by dsimp only [S]; omega
    have h2 : 2 * (W.proofQubits + W.ancillaQubits) + 3 * W.gates.length + 1 ≤ 3 * S := by dsimp only [S]; omega
    have h3 : (W.proofQubits + W.ancillaQubits + 1) ^ 2 * (2 * (W.proofQubits + W.ancillaQubits) + 3 * W.gates.length + 1) ≤ 3 * S ^ 3 := by
      calc (W.proofQubits + W.ancillaQubits + 1) ^ 2 * (2 * (W.proofQubits + W.ancillaQubits) + 3 * W.gates.length + 1)
          ≤ S ^ 2 * (3 * S) := Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) h2
        _ = 3 * S ^ 3 := by ring
    have hN1' : G1.N ≤ 300 * ((W.proofQubits + W.ancillaQubits + 1) ^ 2 *
        (2 * (W.proofQubits + W.ancillaQubits) + 3 * W.gates.length + 1)) + 10 := by
      simpa only [mul_assoc] using hN1
    have hS3 : 1 ≤ S ^ 3 := one_le_pow₀ hS1
    clear * - hN1' h3 hS3; omega
  have hG1_T_S : G1.terms.length ≤ 50000 * S ^ 3 := by
    have hS3 : 1 ≤ S ^ 3 := one_le_pow₀ hS1
    clear * - hT1 hG1_N_S hS3; omega
  have hG1_ab_S : G1.alpha.natAbs ≤ A1 * S ^ 48 ∧ G1.beta.natAbs ≤ A1 * S ^ 48 := by
    have hS3_48 : S ^ 9 ≤ S ^ 48 := Nat.pow_le_pow_right hS1 (by decide)
    have hN3 : (G1.N + 1) ^ 3 ≤ K1001_3 * S ^ 9 := by
      calc (G1.N + 1) ^ 3 ≤ (1001 * S ^ 3) ^ 3 := Nat.pow_le_pow_left hG1_N_S 3
        _ = K1001_3 * S ^ 9 := by rw [hK1001_3, mul_pow, ← pow_mul]
    have hb_nat : G1.beta.natAbs ≤ 191000 * R_total_piddock * (K1001_3 * S ^ 9) := by
      have h1 : G1.beta.natAbs ≤ 191000 * R_total_piddock * (G1.N + 1) ^ 3 := by clear * - hb1_bd ha1_nn hgap1; omega
      exact le_trans h1 (Nat.mul_le_mul_left _ hN3)
    have ha_le_b : G1.alpha.natAbs ≤ G1.beta.natAbs := by clear * - ha1_nn hgap1; omega
    have hb_A1 : G1.beta.natAbs ≤ A1 * S ^ 48 := by
      calc G1.beta.natAbs ≤ (191000 * R_total_piddock * K1001_3) * S ^ 9 := by
            rw [← mul_assoc] at hb_nat; exact hb_nat
        _ ≤ A1 * S ^ 48 := Nat.mul_le_mul (by clear * - hA1; omega) hS3_48
    exact ⟨le_trans ha_le_b hb_A1, hb_A1⟩
  have hnorm1_S : pauliHamNorm (G1.toPauliXZHam hwf1) ≤ (A1 : ℝ) * (S : ℝ) ^ 48 := by
    have h1 : ((G1.N : ℝ) + 1) ^ 16 ≤ (K1001_16 : ℝ) * (S : ℝ) ^ 48 := by
      have hcast : (G1.N : ℝ) + 1 ≤ (1001 : ℝ) * (S : ℝ) ^ 3 := by exact_mod_cast hG1_N_S
      calc ((G1.N : ℝ) + 1) ^ 16 ≤ ((1001 : ℝ) * (S : ℝ) ^ 3) ^ 16 :=
            pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) hcast 16
        _ = (K1001_16 : ℝ) * (S : ℝ) ^ 48 := by rw [hK1001_16, mul_pow, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (K10_20 : ℝ) * (R_total_piddock : ℝ) ^ 2 * (K1001_16 : ℝ) ≤ (A1 : ℝ) := by
      have hnat : K10_20 * R_total_piddock ^ 2 * K1001_16 ≤ A1 := by clear * - hA1; omega
      exact_mod_cast hnat
    have hK20_R : (10 ^ 20 : ℝ) = (K10_20 : ℝ) := by rw [hK10_20, Nat.cast_pow, Nat.cast_ofNat]
    rw [hK20_R] at hnorm1
    calc pauliHamNorm (G1.toPauliXZHam hwf1)
        ≤ (K10_20 : ℝ) * (R_total_piddock : ℝ) ^ 2 * ((G1.N : ℝ) + 1) ^ 16 := hnorm1
      _ ≤ (K10_20 : ℝ) * (R_total_piddock : ℝ) ^ 2 * ((K1001_16 : ℝ) * (S : ℝ) ^ 48) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 2))
      _ = ((K10_20 : ℝ) * (R_total_piddock : ℝ) ^ 2 * (K1001_16 : ℝ)) * (S : ℝ) ^ 48 := by ring
      _ ≤ (A1 : ℝ) * (S : ℝ) ^ 48 := mul_le_mul_of_nonneg_right h2 (pow_nonneg (Nat.cast_nonneg _) 48)
  have hS_R1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS1
  have hS48_1 : (1 : ℝ) ≤ (S : ℝ) ^ 48 := one_le_pow₀ hS_R1
  -- Stage 2–5 bounds
  have hRz_sz : Rz.N ≤ A2_sz * S ^ 3 ∧ Rz.twoLocal.length ≤ A2_sz * S ^ 3 := by
    have h1 : G1.N + 1111 * G1.terms.length ≤ (1001 + 1111 * 50000) * S ^ 3 := by
      have := Nat.mul_le_mul_left 1111 hG1_T_S
      have hmul : 1111 * (50000 * S ^ 3) = (1111 * 50000) * S ^ 3 := by ring
      clear * - hG1_N_S this hmul; omega
    have h2 : 2000 * G1.terms.length ≤ (2000 * 50000) * S ^ 3 := by
      have := Nat.mul_le_mul_left 2000 hG1_T_S
      have hmul : 2000 * (50000 * S ^ 3) = (2000 * 50000) * S ^ 3 := by ring
      exact hmul ▸ this
    exact ⟨le_trans hN25 (le_trans h1 (Nat.mul_le_mul_right _ (by clear * - hA2_sz; omega))),
      le_trans hE25 (le_trans h2 (Nat.mul_le_mul_right _ (by clear * - hA2_sz; omega)))⟩
  have hbase25 : pauliHamNorm (G1.toPauliXZHam hwf1) + (G1.terms.length : ℝ) +
      (G1.alpha.natAbs : ℝ) + (G1.beta.natAbs : ℝ) + 1 ≤ ((4 * A1 + 10 : ℕ) : ℝ) * (S : ℝ) ^ 48 := by
    have hT_R : (G1.terms.length : ℝ) ≤ (A1 : ℝ) * (S : ℝ) ^ 48 := by
      have hnat : G1.terms.length ≤ A1 * S ^ 48 :=
        le_trans hG1_T_S (Nat.mul_le_mul (by clear * - hA1; omega) (Nat.pow_le_pow_right hS1 (by decide)))
      exact_mod_cast hnat
    have ha_R : (G1.alpha.natAbs : ℝ) ≤ (A1 : ℝ) * (S : ℝ) ^ 48 := by exact_mod_cast hG1_ab_S.1
    have hb_R : (G1.beta.natAbs : ℝ) ≤ (A1 : ℝ) * (S : ℝ) ^ 48 := by exact_mod_cast hG1_ab_S.2
    push_cast; nlinarith only [hnorm1_S, hT_R, ha_R, hb_R, hS48_1]
  have hbase25_pow : C_S25_R * (pauliHamNorm (G1.toPauliXZHam hwf1) + (G1.terms.length : ℝ) +
      (G1.alpha.natAbs : ℝ) + (G1.beta.natAbs : ℝ) + 1) ^ 6561 ≤ (A2 : ℝ) * (S : ℝ) ^ D2 := by
    have hpn_nn : 0 ≤ pauliHamNorm (G1.toPauliXZHam hwf1) := by
      unfold pauliHamNorm; exact List.sum_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨t, _, rfl⟩; exact abs_nonneg _
    have hnn : 0 ≤ pauliHamNorm (G1.toPauliXZHam hwf1) + (G1.terms.length : ℝ) +
        (G1.alpha.natAbs : ℝ) + (G1.beta.natAbs : ℝ) + 1 :=
      add_nonneg (add_nonneg (add_nonneg (add_nonneg hpn_nn (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) zero_le_one
    have hpow := pow_le_pow_left₀ hnn hbase25 6561
    have heq : (((4 * A1 + 10 : ℕ) : ℝ) * (S : ℝ) ^ 48) ^ 6561 = ((4 * A1 + 10 : ℕ) : ℝ) ^ 6561 * (S : ℝ) ^ D2 := by
      rw [hD2, mul_pow, ← pow_mul]
    have hc : (C25 : ℝ) * ((4 * A1 + 10 : ℕ) : ℝ) ^ 6561 ≤ (A2 : ℝ) := by
      have hnat : C25 * (4 * A1 + 10) ^ 6561 ≤ A2 := by clear * - hA2; omega
      exact_mod_cast hnat
    calc C_S25_R * (pauliHamNorm (G1.toPauliXZHam hwf1) + (G1.terms.length : ℝ) +
            (G1.alpha.natAbs : ℝ) + (G1.beta.natAbs : ℝ) + 1) ^ 6561
        ≤ (C25 : ℝ) * (((4 * A1 + 10 : ℕ) : ℝ) ^ 6561 * (S : ℝ) ^ D2) :=
          mul_le_mul hC25_le (heq ▸ hpow) (pow_nonneg hnn 6561) (Nat.cast_nonneg _)
      _ = ((C25 : ℝ) * ((4 * A1 + 10 : ℕ) : ℝ) ^ 6561) * (S : ℝ) ^ D2 := by ring
      _ ≤ (A2 : ℝ) * (S : ℝ) ^ D2 := mul_le_mul_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg _) D2)
  have hRz_norm : realXZHamNorm (Rz.toRealXZHam hwf25) ≤ (A2 : ℝ) * (S : ℝ) ^ D2 := by
    have h1 : pauliHamNorm (G1.toPauliXZHam hwf1) + (G1.terms.length : ℝ) + 1 ≤
        pauliHamNorm (G1.toPauliXZHam hwf1) + (G1.terms.length : ℝ) +
        (G1.alpha.natAbs : ℝ) + (G1.beta.natAbs : ℝ) + 1 := by
      have ha0 : (0 : ℝ) ≤ (G1.alpha.natAbs : ℝ) := Nat.cast_nonneg _
      have hb0 : (0 : ℝ) ≤ (G1.beta.natAbs : ℝ) := Nat.cast_nonneg _
      linarith only [ha0, hb0]
    have hpn_nn : 0 ≤ pauliHamNorm (G1.toPauliXZHam hwf1) := by
      unfold pauliHamNorm; exact List.sum_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨t, _, rfl⟩; exact abs_nonneg _
    have hnn : 0 ≤ pauliHamNorm (G1.toPauliXZHam hwf1) + (G1.terms.length : ℝ) + 1 :=
      add_nonneg (add_nonneg hpn_nn (Nat.cast_nonneg _)) zero_le_one
    exact le_trans hnorm25 (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn h1 6561) (le_of_lt hCS25_pos)) hbase25_pow)
  have hRz_a : (Rz.alpha.natAbs : ℝ) ≤ (A2 : ℝ) * (S : ℝ) ^ D2 := le_trans ha25 hbase25_pow
  have hRz_b : (Rz.beta.natAbs : ℝ) ≤ (A2 : ℝ) * (S : ℝ) ^ D2 := le_trans hb25 hbase25_pow
  -- Stage 6 bounds
  have hG6_sz : G6.N ≤ A6_sz * S ^ 3 ∧ G6.edges.length ≤ A6_sz * S ^ 3 := by
    have h1 : G6.N ≤ 4 * (A2_sz * S ^ 3) := hN6 ▸ Nat.mul_le_mul_left 4 hRz_sz.1
    have h2 : G6.edges.length ≤ 6 * (A2_sz * S ^ 3) + 4 * (A2_sz * S ^ 3) :=
      le_trans hE6 (Nat.add_le_add (Nat.mul_le_mul_left 6 hRz_sz.1) (Nat.mul_le_mul_left 4 hRz_sz.2))
    have h3 : 4 * (A2_sz * S ^ 3) ≤ A6_sz * S ^ 3 := by
      have hmul : 4 * (A2_sz * S ^ 3) = (4 * A2_sz) * S ^ 3 := by ring
      rw [hmul]; exact Nat.mul_le_mul_right _ (by clear * - hA6_sz; omega)
    have h4 : 6 * (A2_sz * S ^ 3) + 4 * (A2_sz * S ^ 3) ≤ A6_sz * S ^ 3 := by
      have hmul : 6 * (A2_sz * S ^ 3) + 4 * (A2_sz * S ^ 3) = (10 * A2_sz) * S ^ 3 := by ring
      rw [hmul]; exact Nat.mul_le_mul_right _ (by clear * - hA6_sz; omega)
    exact ⟨le_trans h1 h3, le_trans h2 h4⟩
  have hSD2_1 : (1 : ℝ) ≤ (S : ℝ) ^ D2 := one_le_pow₀ hS_R1
  have hRz_N_D2 : (Rz.N : ℝ) ≤ (A2 : ℝ) * (S : ℝ) ^ D2 := by
    have hnat : Rz.N ≤ A2 * S ^ D2 :=
      le_trans hRz_sz.1 (Nat.mul_le_mul (by clear * - hA2; omega) (Nat.pow_le_pow_right hS1 (by clear * - hD2; omega)))
    exact_mod_cast hnat
  have hRz_nn : 0 ≤ realXZHamNorm (Rz.toRealXZHam hwf25) := by
    unfold realXZHamNorm
    have h1 : 0 ≤ ∑ b : Fin Rz.N, (|(Rz.toRealXZHam hwf25).oneLocalX b| + |(Rz.toRealXZHam hwf25).oneLocalZ b|) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    have h2 : 0 ≤ ((Rz.toRealXZHam hwf25).twoLocal.map fun t => |t.coeff|).sum :=
      List.sum_nonneg fun r hr => by rcases List.mem_map.mp hr with ⟨t, _, rfl⟩; exact abs_nonneg _
    have h3 : 0 ≤ |(Rz.toRealXZHam hwf25).constShift| := abs_nonneg _
    have h4 : (0 : ℝ) ≤ ((Rz.toRealXZHam hwf25).twoLocal.length : ℝ) := Nat.cast_nonneg _
    linarith only [h1, h2, h3, h4]
  have hK65_R : (10 ^ 65 : ℝ) = (K10_65 : ℝ) := by rw [hK10_65, Nat.cast_pow, Nat.cast_ofNat]
  have hK25_R : (10 ^ 25 : ℝ) = (K10_25 : ℝ) := by rw [hK10_25, Nat.cast_pow, Nat.cast_ofNat]
  have hG6_norm_nat : dimerW G6.constShift G6.edges ≤ A6 * S ^ D6 := by
    have hbase : realXZHamNorm (Rz.toRealXZHam hwf25) + (Rz.N : ℝ) + 2 ≤ ((3 * A2 + 10 : ℕ) : ℝ) * (S : ℝ) ^ D2 := by
      push_cast; nlinarith only [hRz_norm, hRz_N_D2, hSD2_1]
    have htot : (G6.toSignedHeisHam hwf6).totNorm ≤ (K10_65 : ℝ) * ((3 * A2 + 10 : ℕ) : ℝ) ^ 12 * (S : ℝ) ^ D6 := by
      have hbase_nn : 0 ≤ realXZHamNorm (Rz.toRealXZHam hwf25) + (Rz.N : ℝ) + 2 :=
        add_nonneg (add_nonneg hRz_nn (Nat.cast_nonneg _)) (by norm_num)
      have hpow := pow_le_pow_left₀ hbase_nn hbase 12
      have heq : (((3 * A2 + 10 : ℕ) : ℝ) * (S : ℝ) ^ D2) ^ 12 = ((3 * A2 + 10 : ℕ) : ℝ) ^ 12 * (S : ℝ) ^ D6 := by
        rw [hD6, mul_pow, ← pow_mul, mul_comm D2 12]
      rw [hK65_R] at hnorm6
      calc (G6.toSignedHeisHam hwf6).totNorm
          ≤ (K10_65 : ℝ) * (realXZHamNorm (Rz.toRealXZHam hwf25) + (Rz.N : ℝ) + 2) ^ 12 := hnorm6
        _ ≤ (K10_65 : ℝ) * (((3 * A2 + 10 : ℕ) : ℝ) ^ 12 * (S : ℝ) ^ D6) :=
            mul_le_mul_of_nonneg_left (heq ▸ hpow) (Nat.cast_nonneg _)
        _ = (K10_65 : ℝ) * ((3 * A2 + 10 : ℕ) : ℝ) ^ 12 * (S : ℝ) ^ D6 := by ring
    have hR : (dimerW G6.constShift G6.edges : ℝ) ≤ ((A6 * S ^ D6 : ℕ) : ℝ) := by
      have h1 := dimerW_le_totNorm G6 hwf6
      have hSD6_1 : (1 : ℝ) ≤ (S : ℝ) ^ D6 := one_le_pow₀ hS_R1
      have hc : (K10_65 : ℝ) * ((3 * A2 + 10 : ℕ) : ℝ) ^ 12 + 1 ≤ (A6 : ℝ) := by
        have hnat : K10_65 * (3 * A2 + 10) ^ 12 + 1 ≤ A6 := by clear * - hA6; omega
        exact_mod_cast hnat
      push_cast; nlinarith only [h1, htot, hSD6_1, hc]
    exact_mod_cast hR
  have hG6_ab_nat : G6.alpha.natAbs ≤ A6 * S ^ D6 ∧ G6.beta.natAbs ≤ A6 * S ^ D6 := by
    have hstep : ∀ x : ℝ, 0 ≤ x → x ≤ (A2 : ℝ) * (S : ℝ) ^ D2 →
        (K10_25 : ℝ) * (realXZHamNorm (Rz.toRealXZHam hwf25) + (Rz.N : ℝ) + x + 2) ^ 5 ≤ ((A6 * S ^ D6 : ℕ) : ℝ) := fun x hx hx_bd => by
      have hbase : realXZHamNorm (Rz.toRealXZHam hwf25) + (Rz.N : ℝ) + x + 2 ≤ ((3 * A2 + 10 : ℕ) : ℝ) * (S : ℝ) ^ D2 := by
        push_cast; nlinarith only [hRz_norm, hRz_N_D2, hx_bd, hSD2_1]
      have hbase_nn : 0 ≤ realXZHamNorm (Rz.toRealXZHam hwf25) + (Rz.N : ℝ) + x + 2 :=
        add_nonneg (add_nonneg (add_nonneg hRz_nn (Nat.cast_nonneg _)) hx) (by norm_num)
      have hpow := pow_le_pow_left₀ hbase_nn hbase 5
      have heq : (((3 * A2 + 10 : ℕ) : ℝ) * (S : ℝ) ^ D2) ^ 5 = ((3 * A2 + 10 : ℕ) : ℝ) ^ 5 * (S : ℝ) ^ (5 * D2) := by
        rw [mul_pow, ← pow_mul, mul_comm D2 5]
      have hS5_12 : (S : ℝ) ^ (5 * D2) ≤ (S : ℝ) ^ D6 := pow_le_pow_right₀ hS_R1 (by clear * - hD6; omega)
      have hc : (K10_25 : ℝ) * ((3 * A2 + 10 : ℕ) : ℝ) ^ 5 ≤ (A6 : ℝ) := by
        have hnat : K10_25 * (3 * A2 + 10) ^ 5 ≤ A6 := by
          have h5_12 : (3 * A2 + 10) ^ 5 ≤ (3 * A2 + 10) ^ 12 := Nat.pow_le_pow_right (by clear * -; omega) (by decide)
          have hmul := Nat.mul_le_mul hK25_le_65 h5_12
          clear * - hmul hA6; omega
        exact_mod_cast hnat
      push_cast
      calc (K10_25 : ℝ) * (realXZHamNorm (Rz.toRealXZHam hwf25) + (Rz.N : ℝ) + x + 2) ^ 5
          ≤ (K10_25 : ℝ) * (((3 * A2 + 10 : ℕ) : ℝ) ^ 5 * (S : ℝ) ^ (5 * D2)) :=
            mul_le_mul_of_nonneg_left (heq ▸ hpow) (Nat.cast_nonneg _)
        _ = ((K10_25 : ℝ) * ((3 * A2 + 10 : ℕ) : ℝ) ^ 5) * (S : ℝ) ^ (5 * D2) := by ring
        _ ≤ (A6 : ℝ) * (S : ℝ) ^ D6 := mul_le_mul hc hS5_12 (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
    rw [hK25_R] at ha6 hb6
    exact ⟨by exact_mod_cast le_trans ha6 (hstep _ (Nat.cast_nonneg _) hRz_a),
      by exact_mod_cast le_trans hb6 (hstep _ (Nat.cast_nonneg _) hRz_b)⟩
  -- Combine with Stages 7–10
  set B6 := G6.N + G6.edges.length + dimerW G6.constShift G6.edges + G6.alpha.natAbs + G6.beta.natAbs + 1
  have hB6_S : B6 ≤ (5 * A6 + 1) * S ^ D6 := by
    have hS3_D6 : S ^ 3 ≤ S ^ D6 := Nat.pow_le_pow_right hS1 (by clear * - hD6 hD2; omega)
    have hN6' : G6.N ≤ A6 * S ^ D6 := le_trans hG6_sz.1 (Nat.mul_le_mul (by clear * - hA6; omega) hS3_D6)
    have hE6' : G6.edges.length ≤ A6 * S ^ D6 := le_trans hG6_sz.2 (Nat.mul_le_mul (by clear * - hA6; omega) hS3_D6)
    have h1_D6 : 1 ≤ S ^ D6 := one_le_pow₀ hS1
    dsimp only [B6]
    have hmul : (5 * A6 + 1) * S ^ D6 = 5 * (A6 * S ^ D6) + S ^ D6 := by ring
    clear * - hN6' hE6' hG6_norm_nat hG6_ab_nat h1_D6 hmul; omega
  have h710_pow : C710 * B6 ^ D710 ≤ C_fin * S ^ D_fin := by
    have h1 := nat_poly_step (C2 := C710) (D2 := D710) hB6_S
    exact le_trans h1 (Nat.mul_le_mul (by clear * - hC_fin; omega)
      (Nat.pow_le_pow_right hS1 (by clear * - hD_fin; omega)))
  have hsites_bd : inst.sites.length ≤ C_fin * S ^ D_fin := by
    have h1 : G6.N + G6.edges.length + 1 ≤ (2 * A6_sz + 2) * S ^ 3 := by
      have hS3 : 1 ≤ S ^ 3 := one_le_pow₀ hS1
      have hmul : (2 * A6_sz + 2) * S ^ 3 = 2 * (A6_sz * S ^ 3) + 2 * S ^ 3 := by ring
      clear * - hG6_sz hS3 hmul; omega
    calc inst.sites.length ≤ C710 * (G6.N + G6.edges.length + 1) := hS710
      _ ≤ C710 * ((2 * A6_sz + 2) * S ^ 3) := Nat.mul_le_mul_left _ h1
      _ = (C710 * (2 * A6_sz + 2)) * S ^ 3 := by ring
      _ ≤ C_fin * S ^ D_fin := Nat.mul_le_mul (by clear * - hC_fin; omega)
          (Nat.pow_le_pow_right hS1 (by clear * - hD_fin; omega))
  have hweights_bd : inst.weights.length ≤ C_fin * S ^ D_fin := by
    have h1 : G6.edges.length + 1 ≤ (2 * A6_sz + 2) * S ^ 3 := by
      have hS3 : 1 ≤ S ^ 3 := one_le_pow₀ hS1
      have hmul : (2 * A6_sz + 2) * S ^ 3 = 2 * (A6_sz * S ^ 3) + 2 * S ^ 3 := by ring
      clear * - hG6_sz hS3 hmul; omega
    calc inst.weights.length ≤ C710 * (G6.edges.length + 1) := hW710
      _ ≤ C710 * ((2 * A6_sz + 2) * S ^ 3) := Nat.mul_le_mul_left _ h1
      _ = (C710 * (2 * A6_sz + 2)) * S ^ 3 := by ring
      _ ≤ C_fin * S ^ D_fin := Nat.mul_le_mul (by clear * - hC_fin; omega)
          (Nat.pow_le_pow_right hS1 (by clear * - hD_fin; omega))
  refine ⟨henc_eq, ?_⟩
  rw [hraw_eq]
  exact ⟨hwf710, hsites_bd, hweights_bd,
    fun e he => ⟨(hwt710 e he).1, le_trans (hwt710 e he).2 h710_pow⟩,
    hgap710, le_trans ha710 h710_pow, le_trans hb710 h710_pow,
    fun h => hY710 (hY6 (hY25 (hY1 h))),
    fun h => hN710 (hN6_sp (hN25_sp (hN1_sp h)))⟩

/-- Every compiled `gatesG2` verifier yields a well-formed `RawWeightedTriInstance`. -/
theorem compileVerifierRaw_wellFormed (V : Verifier gatesG2) :
    (compileVerifierRaw V).WellFormed := by
  obtain ⟨_, _, _, hspec⟩ := compileVerifierRaw_spec
  exact (hspec V).2.choose

/-- **Constructive Reduction `Verifier gatesG2 → TriangularWeightedHeisenbergInstance × ℚ × ℚ`**
    (defined via computable `compileFromCode V.encode` and `RawWeightedTriInstance.toInstance`;
    ZERO `Classical.choose` in the reduction data!). -/
noncomputable def compileVerifierToWeightedTri (V : Verifier gatesG2) :
    TriangularWeightedHeisenbergInstance × ℚ × ℚ :=
  let raw := compileVerifierRaw V
  let y := raw.toInstance (compileVerifierRaw_wellFormed V)
  (y, y.α, y.β)

set_option maxHeartbeats 800000 in
/-- **MASTER CONSTRUCTIVE POLYNOMIAL-TIME TM2 PIDDOCK REDUCTION FROM `QMA`**:
    For ANY promise problem `L ∈ QMAPerfectCompleteness.Main.QMA`:
    1. There is a polynomial-time TM2-computable `gatesG2` verifier generator `vgen : Str → Str`
       for `L` such that composing `vgen` with our 100% computable, `Classical.choose`-free
       compiler `compileFromCode` yields a genuinely **polynomial-time TM2-computable** reduction
       `fun x => encodeWeightedTri (compileFromCode (vgen x))` (identical to
       `fun x => piddockFromVerifierCode (vgen x)`).
    2. For every input `x : Str`, `raw := compileFromCode (vgen x)` is `WellFormed`, giving
       a canonical `TriangularWeightedHeisenbergInstance` `y := raw.toInstance hwf` with rational
       thresholds `(a, b) := (y.α, y.β)`.
    3. There exist explicit polynomials `p_V, p_W, p_gap : Polynomial ℕ` such that for every `x : Str`:
       - `y.sites.length ≤ p_V.eval x.length` and `y.weights.length ≤ p_V.eval x.length`
       - Every weight `(u, v, w) ∈ y.weights` satisfies `0 < w`, `w ≤ p_W.eval x.length`, and `w.den ≤ p_W.eval x.length` (in fact `w.den = 1`)
       - `1 / (p_gap.eval x.length : ℝ) ≤ (b : ℝ) - (a : ℝ)` and `a < b` (in fact `b - a ≥ 4`)
       - `a.den ≤ p_gap.eval x.length`, `b.den ≤ p_gap.eval x.length`, `a.num.natAbs ≤ p_gap.eval x.length`, `b.num.natAbs ≤ p_gap.eval x.length`
       - **Exact spectral soundness & completeness**:
         - `x ∈ L.yes → groundEnergy y.ham ≤ (a : ℝ)`
         - `x ∈ L.no → (b : ℝ) ≤ groundEnergy y.ham`. -/
theorem computable_piddock_reduction_from_QMA (L : PromiseProblem) (hL : L ∈ QMAPerfectCompleteness.Main.QMA) :
    ∃ (vgen : Str → Str) (p_V p_W p_gap : Polynomial ℕ),
      PolyTimeComputable vgen ∧
      PolyTimeComputable (fun x => encodeWeightedTri (compileFromCode (vgen x))) ∧
      (∀ x, encodeWeightedTri (compileFromCode (vgen x)) = piddockFromVerifierCode (vgen x)) ∧
      ∃ (hwf : ∀ x, (compileFromCode (vgen x)).WellFormed),
        ∀ x : Str,
          let y := (compileFromCode (vgen x)).toInstance (hwf x)
          let a := y.α
          let b := y.β
          y.sites.length ≤ p_V.eval x.length ∧
          y.weights.length ≤ p_V.eval x.length ∧
          (∀ e ∈ y.weights, 0 < e.2.2 ∧ e.2.2 ≤ ((p_W.eval x.length : ℕ) : ℚ) ∧ e.2.2.den ≤ p_W.eval x.length) ∧
          1 / ((p_gap.eval x.length : ℕ) : ℝ) ≤ (b : ℝ) - (a : ℝ) ∧
          a < b ∧
          a.den ≤ p_gap.eval x.length ∧
          b.den ≤ p_gap.eval x.length ∧
          a.num.natAbs ≤ p_gap.eval x.length ∧
          b.num.natAbs ≤ p_gap.eval x.length ∧
          (x ∈ L.yes → groundEnergy y.ham ≤ (a : ℝ)) ∧
          (x ∈ L.no → (b : ℝ) ≤ groundEnergy y.ham) := by
  -- 1. Transport `L ∈ QMA = QMAClass gatesHP (2/3) (1/3)` to `QMAClass gatesG2 (2/3) (1/3)`
  have hL_g2 : L ∈ QMAClass gatesG2 (2 / 3) (1 / 3) := by
    rw [← qmaClass_hp_eq_g2 (2 / 3) (1 / 3)]; exact hL
  obtain ⟨vgen, V, hvgen, hVenc, hYes, hNo⟩ := hL_g2
  -- 2. Polynomial-time TM2 computability of `piddockFromVerifierCode ∘ vgen`
  have hpiddock_pt : PolyTimeComputable (fun x => piddockFromVerifierCode (vgen x)) :=
    piddockFromVerifierCode_uniform vgen V hvgen hVenc
  -- 3. Polynomial length bound on HT-compiled verifier code `f_ht x = (htCompileVerifier (ampFlipVerifierG2 (V x))).encode`
  have hf_ht_pt : PolyTimeComputable (fun x => htCompileCode (ampFlipCodeG2 (vgen x))) :=
    htCompileCode_uniform (fun x => ampFlipCodeG2 (vgen x)) (fun x => ampFlipVerifierG2 (V x))
      (polyTimeComputable_comp hvgen ampFlipCodeG2_polyTimeComputable)
      (fun x => by rw [hVenc x, ampFlipCodeG2_encode])
  obtain ⟨hTM_ht⟩ := hf_ht_pt
  let q_ht : Polynomial ℕ := Polynomial.X + Polynomial.C (machinePushBound hTM_ht.tm) * hTM_ht.time + Polynomial.C 1
  have hS_poly : ∀ x : Str,
      let W := htCompileVerifier (ampFlipVerifierG2 (V x))
      W.proofQubits + W.ancillaQubits + W.gates.length + 1 ≤ q_ht.eval x.length := fun x => by
    have hbd := polytime_output_length_bound hTM_ht x
    have henc : htCompileCode (ampFlipCodeG2 (vgen x)) = (htCompileVerifier (ampFlipVerifierG2 (V x))).encode := by
      rw [hVenc x, ampFlipCodeG2_encode, htCompileCode_encode]
    have hsz := verifier_size_le_encode_length (htCompileVerifier (ampFlipVerifierG2 (V x)))
    rw [← henc] at hsz
    simp only [q_ht, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.add_le_add_right (le_trans hsz hbd) 1
  -- 4. Instantiate `compileVerifierRaw_spec` and form explicit `Polynomial ℕ` bounds
  obtain ⟨C, D, hC1, hspec⟩ := compileVerifierRaw_spec
  let p_all : Polynomial ℕ := Polynomial.C C * q_ht ^ D + Polynomial.C 1
  have hp_all_ge1 : ∀ n, 1 ≤ p_all.eval n := fun n => by
    simp only [p_all, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]; omega
  have hp_all_ge : ∀ x : Str,
      let W := htCompileVerifier (ampFlipVerifierG2 (V x))
      C * (W.proofQubits + W.ancillaQubits + W.gates.length + 1) ^ D ≤ p_all.eval x.length := fun x => by
    simp only [p_all, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
    exact le_trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (hS_poly x) D)) (Nat.le_succ _)
  have henc_eq : ∀ x, encodeWeightedTri (compileFromCode (vgen x)) = piddockFromVerifierCode (vgen x) := fun x => by
    rw [hVenc x]
    change encodeWeightedTri (compileVerifierRaw (V x)) = piddockFromVerifierCode (V x).encode
    exact (hspec (V x)).1
  have hpt_enc : PolyTimeComputable (fun x => encodeWeightedTri (compileFromCode (vgen x))) := by
    have hfun : (fun x => encodeWeightedTri (compileFromCode (vgen x))) = fun x => piddockFromVerifierCode (vgen x) :=
      funext henc_eq
    rw [hfun]; exact hpiddock_pt
  have hwf_all : ∀ x, (compileFromCode (vgen x)).WellFormed := fun x => by
    rw [hVenc x]
    change (compileVerifierRaw (V x)).WellFormed
    exact compileVerifierRaw_wellFormed (V x)
  refine ⟨vgen, p_all, p_all, p_all, hvgen, hpt_enc, henc_eq, hwf_all, ?_⟩
  intro x
  obtain ⟨raw_x, hraw_x⟩ : ∃ r : RawWeightedTriInstance, r = compileVerifierRaw (V x) := ⟨_, rfl⟩
  have hspec_x := hspec (V x)
  dsimp only at hspec_x
  rw [← hraw_x] at hspec_x
  obtain ⟨_, hwf_x, hS_x, hW_x, hwt_x, hgap_x, ha_x, hb_x, hY_x, hN_x⟩ := hspec_x
  have hpoly := hp_all_ge x
  have hge1 := hp_all_ge1 x.length
  have hraw_eq : compileFromCode (vgen x) = raw_x := by
    rw [hVenc x, hraw_x]; rfl
  have hto_eq : ∀ (r1 r2 : RawWeightedTriInstance) (h : r1 = r2) (hw1 : r1.WellFormed) (hw2 : r2.WellFormed),
      r1.toInstance hw1 = r2.toInstance hw2 := fun r1 r2 h _ _ => by subst h; rfl
  dsimp only
  rw [hto_eq _ _ hraw_eq (hwf_all x) hwf_x]
  refine ⟨le_trans hS_x hpoly,
    by dsimp only [RawWeightedTriInstance.toInstance]; rw [List.length_map, List.length_attach]; exact le_trans hW_x hpoly,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    dsimp only [RawWeightedTriInstance.toInstance] at he
    rcases List.mem_map.mp he with ⟨⟨e0, he0⟩, _, rfl⟩
    dsimp only
    obtain ⟨hpos, hle⟩ := hwt_x e0 he0
    refine ⟨by exact_mod_cast hpos, by exact_mod_cast le_trans hle hpoly, ?_⟩
    rw [Rat.den_natCast]; exact hge1
  · dsimp only [RawWeightedTriInstance.toInstance]
    have h4 : (4 : ℝ) ≤ ((raw_x.beta : ℚ) : ℝ) - ((raw_x.alpha : ℚ) : ℝ) := by
      simp only [Rat.cast_intCast]; exact_mod_cast (show (4 : ℤ) ≤ raw_x.beta - raw_x.alpha by clear * - hgap_x; omega)
    have hinv : (1 : ℝ) / ((p_all.eval x.length : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < p_all.eval x.length by clear * - hge1; omega))]
      exact_mod_cast hge1
    linarith only [h4, hinv]
  · dsimp only [RawWeightedTriInstance.toInstance]
    exact_mod_cast (show raw_x.alpha < raw_x.beta by clear * - hgap_x; omega)
  · dsimp only [RawWeightedTriInstance.toInstance]; rw [Rat.den_intCast]; exact hge1
  · dsimp only [RawWeightedTriInstance.toInstance]; rw [Rat.den_intCast]; exact hge1
  · dsimp only [RawWeightedTriInstance.toInstance]; rw [Rat.num_intCast]; exact le_trans ha_x hpoly
  · dsimp only [RawWeightedTriInstance.toInstance]; rw [Rat.num_intCast]; exact le_trans hb_x hpoly
  · intro hx
    have hY' := hY_x (hYes x hx)
    simpa only [RawWeightedTriInstance.toInstance, Rat.cast_intCast] using hY'
  · intro hx
    have hN' := hN_x (hNo x hx)
    simpa only [RawWeightedTriInstance.toInstance, Rat.cast_intCast] using hN'

end EndToEndPiddock

end QMC.QMA
