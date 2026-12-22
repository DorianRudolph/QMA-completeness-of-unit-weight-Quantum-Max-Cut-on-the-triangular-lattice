import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import QMC.Spin.Operators
import QMC.Routing.InducedLattice
import QMC.Preconditions.KSVAmplification

/-!
# Induced Triangular-Lattice Graphs, QMC–Heisenberg Equivalence, and Verifier Utilities

Provides the shared operator, spectral, and promise-problem infrastructure for unit-weight
Quantum Max Cut and antiferromagnetic Heisenberg models on vertex-induced subgraphs of the
triangular lattice:

- `InducedTriangularGraph`, `heisenbergHam`, `qmcOp`, `MaxDegLeThree`, `MaxDegLeFour`
- `four_mul_qmcOp_eq`, `rayleigh_qmcOp_eq`, `maxEigenvalue_qmcOp_eq`, `qmc_heisenberg_promise_equiv`
- `singletEdgeVerifierAccProb`, `verifier_max_accept_prob`, `verifier_promise_gap`
- `decision_threshold_soundness`, `TriangularWeightedHeisenbergInstance`,
  `UnitInducedHeisenbergInstance`, `UnitInducedQMCInstance`, and their exact reductions.
-/

namespace QMC.Reduction

open Matrix BigOperators QMC.Spin QMC.Routing

noncomputable section

/-! ### 1. Vertex-Induced Triangular-Lattice Graphs and Physical Hamiltonians -/

/-- A finite vertex-induced subgraph `G = 𝕋[V]` of the triangular lattice `𝕋 = (ℤ², D)`:
    specified by a duplicate-free list `sites : List Point`. Every pair of occupied sites
    whose difference is in `D` is automatically an edge. -/
structure InducedTriangularGraph where
  sites : List Point
  nodup : sites.Nodup

namespace InducedTriangularGraph

/-- Number of qubits (occupied lattice sites) `|V|`. -/
def numQubits (G : InducedTriangularGraph) : ℕ := G.sites.length

/-- The canonical list of unordered induced edges `(i, j)` with `i < j` and `triAdj sites[i] sites[j]`. -/
def edges (G : InducedTriangularGraph) : Finset (Fin G.numQubits × Fin G.numQubits) :=
  Finset.univ.filter fun p => p.1.val < p.2.val ∧ triAdj G.sites[p.1.val] G.sites[p.2.val]

/-- Number of edges `|E(G)|`. -/
def numEdges (G : InducedTriangularGraph) : ℕ := G.edges.card

/-- Degree of vertex `i` in the vertex-induced graph `𝕋[V]`. -/
def deg (G : InducedTriangularGraph) (i : Fin G.numQubits) : ℕ :=
  (Finset.univ.filter fun j : Fin G.numQubits => triAdj G.sites[i.val] G.sites[j.val]).card

/-- Maximum degree at most `4`. -/
def MaxDegLeFour (G : InducedTriangularGraph) : Prop :=
  ∀ i : Fin G.numQubits, G.deg i ≤ 4

/-- Maximum degree at most `3`. -/
def MaxDegLeThree (G : InducedTriangularGraph) : Prop :=
  ∀ i : Fin G.numQubits, G.deg i ≤ 3

lemma MaxDegLeThree.to_leFour {G : InducedTriangularGraph} (h : G.MaxDegLeThree) :
    G.MaxDegLeFour :=
  fun i => le_trans (h i) (by decide)

/-- Physical unit-weight antiferromagnetic Heisenberg Hamiltonian on `(ℂ²)^{⊗ |V|}`:
    `H(G) = ∑_{uv ∈ E(G)} h_{uv}`. -/
def heisenbergHam (G : InducedTriangularGraph) :
    Matrix (Fin (2 ^ G.numQubits)) (Fin (2 ^ G.numQubits)) ℂ :=
  ∑ e ∈ G.edges, heisenberg G.numQubits e.1 e.2

/-- Physical unit-weight Quantum Max Cut operator on `(ℂ²)^{⊗ |V|}`:
    `Q(G) = ∑_{uv ∈ E(G)} P_{uv} = ∑_{uv ∈ E(G)} (I - h_{uv}) / 4`. -/
def qmcOp (G : InducedTriangularGraph) :
    Matrix (Fin (2 ^ G.numQubits)) (Fin (2 ^ G.numQubits)) ℂ :=
  ∑ e ∈ G.edges, singletProj G.numQubits e.1 e.2

lemma heisenbergHam_isHermitian (G : InducedTriangularGraph) :
    G.heisenbergHam.IsHermitian := by
  unfold heisenbergHam
  rw [IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun e _ => (heisenberg_isHermitian G.numQubits e.1 e.2).eq

lemma singletProj_eq_quarter_one_sub_heisenberg (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    singletProj n i j = ((4 : ℂ)⁻¹) • ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) - heisenberg n i j) := by
  rw [heisenberg_eq_two_swap_sub_one n hij]
  unfold singletProj
  ext r c
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Exact QMC–Heisenberg operator identity (Section 1)**:
    `4 • Q(G) = |E(G)| • I - H(G)` on the full qubit space `(ℂ²)^{⊗ |V|}`! -/
theorem four_mul_qmcOp_eq (G : InducedTriangularGraph) :
    (4 : ℂ) • G.qmcOp =
      ((G.numEdges : ℂ) • (1 : Matrix (Fin (2 ^ G.numQubits)) (Fin (2 ^ G.numQubits)) ℂ)) -
      G.heisenbergHam := by
  unfold qmcOp heisenbergHam numEdges
  rw [Finset.smul_sum]
  have hterm : ∀ e ∈ G.edges,
      (4 : ℂ) • singletProj G.numQubits e.1 e.2 =
        (1 : Matrix (Fin (2 ^ G.numQubits)) (Fin (2 ^ G.numQubits)) ℂ) -
        heisenberg G.numQubits e.1 e.2 := by
    intro e he
    have hlt : e.1.val < e.2.val := (Finset.mem_filter.mp he).2.1
    have hne : e.1 ≠ e.2 := fun h => by rw [h] at hlt; omega
    rw [singletProj_eq_quarter_one_sub_heisenberg G.numQubits hne, smul_smul]
    norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]

lemma qmcOp_isHermitian (G : InducedTriangularGraph) : G.qmcOp.IsHermitian := by
  have h4 := G.four_mul_qmcOp_eq
  have hQ : G.qmcOp = ((4 : ℂ)⁻¹) • (((G.numEdges : ℂ) •
      (1 : Matrix (Fin (2 ^ G.numQubits)) (Fin (2 ^ G.numQubits)) ℂ)) - G.heisenbergHam) := by
    rw [← h4, smul_smul]; norm_num
  rw [hQ, IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_smul,
      conjTranspose_one, G.heisenbergHam_isHermitian.eq]
  have h4s : star ((4 : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by rw [RCLike.star_def, map_inv₀, map_ofNat]
  have hEs : star (G.numEdges : ℂ) = (G.numEdges : ℂ) := by rw [RCLike.star_def, map_natCast]
  rw [h4s, hEs]

/-- Degree-sum upper bound on the number of edges: if `MaxDegLeFour G`, then `|E(G)| ≤ 4 |V(G)|`
    (in fact `2 |E(G)| = ∑_i deg(i) ≤ 4 |V(G)|`, so `|E(G)| ≤ 2 |V(G)|`). -/
theorem numEdges_le_two_mul_numQubits (G : InducedTriangularGraph) (hdeg : G.MaxDegLeFour) :
    G.numEdges ≤ 2 * G.numQubits := by
  have h2E : 2 * G.numEdges ≤ ∑ i : Fin G.numQubits, G.deg i := by
    -- Inject `G.edges` and its swap disjointly into `{(i, j) | triAdj sites[i] sites[j]}`!
    let dirEdges : Finset (Fin G.numQubits × Fin G.numQubits) :=
      Finset.univ.filter fun p => triAdj G.sites[p.1.val] G.sites[p.2.val]
    have hdir_eq : dirEdges.card = ∑ i : Fin G.numQubits, G.deg i := by
      simp only [dirEdges, deg, Finset.card_filter]
      rw [Fintype.sum_prod_type]
    have hrev_sub : G.edges.image Prod.swap ⊆ dirEdges := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨⟨a, b⟩, hab, rfl⟩
      simp only [edges, dirEdges, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at hab ⊢
      exact triAdj_symm hab.2
    have hfwd_sub : G.edges ⊆ dirEdges := by
      intro p hp
      simp only [edges, dirEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.2
    have hdisj : Disjoint G.edges (G.edges.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      rcases Finset.mem_image.mp h2 with ⟨⟨c, d⟩, hcd, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hlt1 : d.val < c.val := (Finset.mem_filter.mp h1).2.1
      have hlt2 : c.val < d.val := (Finset.mem_filter.mp hcd).2.1
      omega
    have hcard_img : (G.edges.image Prod.swap).card = G.edges.card :=
      Finset.card_image_of_injective G.edges (fun ⟨_, _⟩ ⟨_, _⟩ h => by
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
    have hle := Finset.card_le_card (Finset.union_subset hfwd_sub hrev_sub)
    rw [Finset.card_union_of_disjoint hdisj, hcard_img, hdir_eq] at hle
    unfold numEdges
    omega
  have hsum_le : ∑ i : Fin G.numQubits, G.deg i ≤ ∑ _i : Fin G.numQubits, 4 :=
    Finset.sum_le_sum fun i _ => hdeg i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_le
  omega

end InducedTriangularGraph

/-! ### 2. Rayleigh Quotients, Ground Energy `E_0`, and QMC–Heisenberg Spectral Equivalence -/

/-- Squared Euclidean norm `‖v‖² = ∑_x |v_x|²` on `Fin d → ℂ`. -/
def normSq {d : ℕ} (v : Fin d → ℂ) : ℝ :=
  ∑ x : Fin d, Complex.normSq (v x)

/-- Real Rayleigh quotient `⟨v, A v⟩.re` of a Hermitian operator `A` at vector `v`. -/
def rayleigh {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) : ℝ :=
  (star v ⬝ᵥ (A *ᵥ v)).re

/-- Ground-state energy `E_0(A) = inf_{‖v‖² = 1} ⟨v, A v⟩.re`. -/
def groundEnergy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sInf { r : ℝ | ∃ v : Fin d → ℂ, normSq v = 1 ∧ rayleigh A v = r }

/-- Maximum eigenvalue `λ_max(A) = sup_{‖v‖² = 1} ⟨v, A v⟩.re`. -/
def maxEigenvalue {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ v : Fin d → ℂ, normSq v = 1 ∧ rayleigh A v = r }

lemma normSq_eq_dotProduct_re {d : ℕ} (v : Fin d → ℂ) :
    (star v ⬝ᵥ v).re = normSq v := by
  simp only [dotProduct, normSq, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

lemma rayleigh_one {d : ℕ} {v : Fin d → ℂ} (hv : normSq v = 1) :
    rayleigh (1 : Matrix (Fin d) (Fin d) ℂ) v = 1 := by
  unfold rayleigh
  rw [one_mulVec, normSq_eq_dotProduct_re, hv]

lemma rayleigh_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    rayleigh (A + B) v = rayleigh A v + rayleigh B v := by
  unfold rayleigh
  rw [add_mulVec, dotProduct_add, Complex.add_re]

lemma rayleigh_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    rayleigh (A - B) v = rayleigh A v - rayleigh B v := by
  unfold rayleigh
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re]

lemma rayleigh_real_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    rayleigh ((c : ℂ) • A) v = c * rayleigh A v := by
  unfold rayleigh
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]

lemma rayleigh_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    rayleigh (∑ i ∈ s, f i) v = ∑ i ∈ s, rayleigh (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rayleigh]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, rayleigh_add, ih]

/-- Standard unit basis vector `e_0` for `d > 0` has `normSq = 1`. -/
lemma exists_unit_vec {d : ℕ} (hd : 0 < d) : ∃ v : Fin d → ℂ, normSq v = 1 := by
  refine ⟨fun i => if i = ⟨0, hd⟩ then 1 else 0, ?_⟩
  unfold normSq
  rw [Finset.sum_eq_single ⟨0, hd⟩]
  · simp
  · intro x _ hx; simp [hx]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Exact Rayleigh identity relating `Q(G)` and `H(G)` on EVERY unit vector `v`. -/
theorem rayleigh_qmcOp_eq (G : InducedTriangularGraph)
    {v : Fin (2 ^ G.numQubits) → ℂ} (hv : normSq v = 1) :
    rayleigh G.qmcOp v = ((G.numEdges : ℝ) - rayleigh G.heisenbergHam v) / 4 := by
  have h4 := G.four_mul_qmcOp_eq
  have hray : rayleigh ((4 : ℂ) • G.qmcOp) v =
      rayleigh (((G.numEdges : ℂ) • (1 : Matrix (Fin (2 ^ G.numQubits)) (Fin (2 ^ G.numQubits)) ℂ)) -
        G.heisenbergHam) v := by rw [h4]
  have hL : rayleigh ((4 : ℂ) • G.qmcOp) v = 4 * rayleigh G.qmcOp v := by
    simpa using rayleigh_real_smul 4 G.qmcOp v
  have hR : rayleigh (((G.numEdges : ℂ) • (1 : Matrix (Fin (2 ^ G.numQubits)) (Fin (2 ^ G.numQubits)) ℂ)) -
      G.heisenbergHam) v = (G.numEdges : ℝ) - rayleigh G.heisenbergHam v := by
    rw [rayleigh_sub]
    have hE : rayleigh ((G.numEdges : ℂ) • (1 : Matrix (Fin (2 ^ G.numQubits)) (Fin (2 ^ G.numQubits)) ℂ)) v =
        (G.numEdges : ℝ) := by
      have := rayleigh_real_smul (G.numEdges : ℝ) (1 : Matrix (Fin (2 ^ G.numQubits)) (Fin (2 ^ G.numQubits)) ℂ) v
      simpa [rayleigh_one hv] using this
    rw [hE]
  linarith

/-- Singlet projector `P_{ij}` satisfies `0 ≤ ⟨v, P_{ij} v⟩ ≤ 1` for every unit vector `v`! -/
theorem rayleigh_singletProj_bounds (n : ℕ) (i j : Fin n) {v : Fin (2 ^ n) → ℂ} (hv : normSq v = 1) :
    0 ≤ rayleigh (singletProj n i j) v ∧ rayleigh (singletProj n i j) v ≤ 1 := by
  have hP_herm : (singletProj n i j).IsHermitian := by
    unfold singletProj
    rw [IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
        (swapOp_isHermitian n i j).eq]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by rw [RCLike.star_def, map_inv₀, map_ofNat]
    rw [h2]
  have hS2 : swapOp n i j * swapOp n i j = 1 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (bitSwap n i j r)]
    · simp only [swapOp, of_apply, bitSwap_bitSwap, ite_eq_left (fun _ => rfl), one_mul]
      have hiff : (bitSwap n i j r = bitSwap n i j c) ↔ (r = c) := by
        constructor
        · intro h; have := congrArg (bitSwap n i j) h; simpa [bitSwap_bitSwap] using this
        · intro h; rw [h]
      simp [hiff]
    · intro k _ hk
      have hne : r ≠ bitSwap n i j k := fun h => hk ((bitSwap_eq_iff n i j r k).mp h)
      simp [swapOp, hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hP2 : singletProj n i j * singletProj n i j = singletProj n i j := by
    unfold singletProj
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, mul_sub, hS2]
    simp only [one_mul, mul_one]
    ext r c; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hQ_herm : (tripletProj n i j).IsHermitian := by
    unfold tripletProj
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
        (swapOp_isHermitian n i j).eq]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by rw [RCLike.star_def, map_inv₀, map_ofNat]
    rw [h2]
  have hQ2 : tripletProj n i j * tripletProj n i j = tripletProj n i j := by
    unfold tripletProj
    rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add, hS2]
    simp only [one_mul, mul_one]
    ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hPQ : singletProj n i j + tripletProj n i j = 1 := by
    unfold singletProj tripletProj
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hnonneg : ∀ (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), A.IsHermitian → A * A = A →
      0 ≤ rayleigh A v := by
    intro A hAh hA2
    have h1 : star v ⬝ᵥ (A *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
      calc star v ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ ((A * A) *ᵥ v) := by rw [hA2]
        _ = star v ⬝ᵥ (A *ᵥ (A *ᵥ v)) := by rw [mulVec_mulVec]
        _ = (star v ᵥ* A) ⬝ᵥ (A *ᵥ v) := dotProduct_mulVec _ _ _
        _ = star (Aᴴ *ᵥ v) ⬝ᵥ (A *ᵥ v) := by rw [star_mulVec, conjTranspose_conjTranspose]
        _ = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by rw [hAh.eq]
    unfold rayleigh
    rw [h1, normSq_eq_dotProduct_re]
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hP0 := hnonneg (singletProj n i j) hP_herm hP2
  have hQ0 := hnonneg (tripletProj n i j) hQ_herm hQ2
  have hsum : rayleigh (singletProj n i j) v + rayleigh (tripletProj n i j) v = 1 := by
    rw [← rayleigh_add, hPQ, rayleigh_one hv]
  exact ⟨hP0, by linarith⟩

/-- Rayleigh quotient of `Q(G)` lies in `[0, |E(G)|]` for every unit vector `v`. -/
theorem rayleigh_qmcOp_bounds (G : InducedTriangularGraph)
    {v : Fin (2 ^ G.numQubits) → ℂ} (hv : normSq v = 1) :
    0 ≤ rayleigh G.qmcOp v ∧ rayleigh G.qmcOp v ≤ (G.numEdges : ℝ) := by
  unfold InducedTriangularGraph.qmcOp InducedTriangularGraph.numEdges
  rw [rayleigh_sum]
  constructor
  · exact Finset.sum_nonneg fun e _ => (rayleigh_singletProj_bounds _ e.1 e.2 hv).1
  · calc ∑ e ∈ G.edges, rayleigh (singletProj G.numQubits e.1 e.2) v
        ≤ ∑ _e ∈ G.edges, (1 : ℝ) :=
          Finset.sum_le_sum fun e _ => (rayleigh_singletProj_bounds _ e.1 e.2 hv).2
      _ = (G.edges.card : ℝ) := by simp

/-- **Exact QMC–Heisenberg eigenvalue identity (Theorem `thm:main` equivalence)**:
    `λ_max(Q(G)) = (|E(G)| - E_0(H(G))) / 4` unconditionally on EVERY induced graph `G`! -/
theorem maxEigenvalue_qmcOp_eq (G : InducedTriangularGraph) :
    maxEigenvalue G.qmcOp = ((G.numEdges : ℝ) - groundEnergy G.heisenbergHam) / 4 := by
  have hd : 0 < 2 ^ G.numQubits := Nat.two_pow_pos _
  obtain ⟨v₀, hv₀⟩ := exists_unit_vec hd
  let SQ : Set ℝ := { r | ∃ v : Fin (2 ^ G.numQubits) → ℂ, normSq v = 1 ∧ rayleigh G.qmcOp v = r }
  let SH : Set ℝ := { r | ∃ v : Fin (2 ^ G.numQubits) → ℂ, normSq v = 1 ∧ rayleigh G.heisenbergHam v = r }
  have hSQ_ne : SQ.Nonempty := ⟨rayleigh G.qmcOp v₀, v₀, hv₀, rfl⟩
  have hSH_ne : SH.Nonempty := ⟨rayleigh G.heisenbergHam v₀, v₀, hv₀, rfl⟩
  have hSQ_bdd : BddAbove SQ := ⟨G.numEdges, by rintro r ⟨v, hv, rfl⟩; exact (rayleigh_qmcOp_bounds G hv).2⟩
  have hSH_bdd : BddBelow SH := ⟨-3 * (G.numEdges : ℝ), by
    rintro r ⟨v, hv, rfl⟩
    have hq := rayleigh_qmcOp_eq G hv
    have hb := (rayleigh_qmcOp_bounds G hv).2
    linarith⟩
  unfold maxEigenvalue groundEnergy
  change sSup SQ = ((G.numEdges : ℝ) - sInf SH) / 4
  apply le_antisymm
  · refine csSup_le hSQ_ne ?_
    rintro r ⟨v, hv, rfl⟩
    rw [rayleigh_qmcOp_eq G hv]
    have hle : sInf SH ≤ rayleigh G.heisenbergHam v := csInf_le hSH_bdd ⟨v, hv, rfl⟩
    linarith
  · -- Show `(E - sInf SH) / 4 ≤ sSup SQ`, i.e., `E - 4 * sSup SQ ≤ sInf SH`.
    have hlb : (G.numEdges : ℝ) - 4 * sSup SQ ≤ sInf SH := by
      refine le_csInf hSH_ne ?_
      rintro r ⟨v, hv, rfl⟩
      have hle : rayleigh G.qmcOp v ≤ sSup SQ := le_csSup hSQ_bdd ⟨v, hv, rfl⟩
      rw [rayleigh_qmcOp_eq G hv] at hle
      linarith
    linarith

/-- **Exact YES/NO equivalence between Heisenberg and Quantum Max Cut (`thm:main`)**:
    `E_0(H(G)) ≤ α ↔ λ_max(Q(G)) ≥ (|E(G)| - α) / 4` and
    `E_0(H(G)) ≥ β ↔ λ_max(Q(G)) ≤ (|E(G)| - β) / 4`. -/
theorem qmc_heisenberg_promise_equiv (G : InducedTriangularGraph) (α β : ℝ) :
    (groundEnergy G.heisenbergHam ≤ α ↔ ((G.numEdges : ℝ) - α) / 4 ≤ maxEigenvalue G.qmcOp) ∧
    (β ≤ groundEnergy G.heisenbergHam ↔ maxEigenvalue G.qmcOp ≤ ((G.numEdges : ℝ) - β) / 4) := by
  rw [maxEigenvalue_qmcOp_eq G]
  constructor <;> constructor <;> intro h <;> linarith

/-- **Trivial / empty-edge instance handling**:
    When `|E(G)| = 0`, `H(G) = 0`, `Q(G) = 0`, `E_0(H(G)) = 0`, `λ_max(Q(G)) = 0`. -/
theorem empty_graph_groundEnergy (G : InducedTriangularGraph) (hE : G.numEdges = 0) :
    groundEnergy G.heisenbergHam = 0 ∧ maxEigenvalue G.qmcOp = 0 := by
  have hemp : G.edges = ∅ := Finset.card_eq_zero.mp hE
  have hH0 : G.heisenbergHam = 0 := by simp [InducedTriangularGraph.heisenbergHam, hemp]
  have hd : 0 < 2 ^ G.numQubits := Nat.two_pow_pos _
  obtain ⟨v₀, hv₀⟩ := exists_unit_vec hd
  have hE0 : groundEnergy G.heisenbergHam = 0 := by
    unfold groundEnergy
    have hset : { r : ℝ | ∃ v : Fin (2 ^ G.numQubits) → ℂ, normSq v = 1 ∧ rayleigh G.heisenbergHam v = r } = {0} := by
      ext r; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hH0, rayleigh, zero_mulVec,
        dotProduct_zero, Complex.zero_re]
      exact ⟨fun ⟨_, _, h⟩ => h.symm, fun hr => ⟨v₀, hv₀, hr.symm⟩⟩
    rw [hset, csInf_singleton]
  have hQ0 : maxEigenvalue G.qmcOp = 0 := by
    rw [maxEigenvalue_qmcOp_eq G, hE, hE0]; norm_num
  exact ⟨hE0, hQ0⟩

/-! ### 3. Random-Edge Singlet-Projector QMA Verifier -/

/-- Acceptance probability of the uniform-random-edge singlet-projector verifier on witness
    state `v` (`‖v‖² = 1`) for an induced graph `G` with `|E(G)| > 0`:
    select an edge `e ∈ E(G)` uniformly at random and measure `P_e`. -/
def singletEdgeVerifierAccProb (G : InducedTriangularGraph)
    (v : Fin (2 ^ G.numQubits) → ℂ) : ℝ :=
  rayleigh G.qmcOp v / (G.numEdges : ℝ)

/-- Maximum acceptance probability of the random-edge singlet-projector verifier over all
    unit witness states `v ∈ (ℂ²)^{⊗ |V|}`. -/
def singletEdgeVerifierMaxAcc (G : InducedTriangularGraph) : ℝ :=
  sSup { p : ℝ | ∃ v : Fin (2 ^ G.numQubits) → ℂ, normSq v = 1 ∧ singletEdgeVerifierAccProb G v = p }

/-- Every unit witness state gives a valid probability in `[0, 1]`. -/
theorem singletEdgeVerifierAccProb_bounds (G : InducedTriangularGraph) (hE : 0 < G.numEdges)
    {v : Fin (2 ^ G.numQubits) → ℂ} (hv : normSq v = 1) :
    0 ≤ singletEdgeVerifierAccProb G v ∧ singletEdgeVerifierAccProb G v ≤ 1 := by
  have hE_pos : (0 : ℝ) < (G.numEdges : ℝ) := by exact_mod_cast hE
  obtain ⟨h0, h1⟩ := rayleigh_qmcOp_bounds G hv
  unfold singletEdgeVerifierAccProb
  exact ⟨div_nonneg h0 hE_pos.le, (div_le_one hE_pos).mpr h1⟩

/-- **Exact verifier acceptance probability**:
    Selecting a uniformly random edge of `G` (`|E(G)| > 0`) and measuring its singlet
    projector has maximum acceptance probability `(|E(G)| - E_0(H(G))) / (4 |E(G)|)`! -/
theorem verifier_max_accept_prob (G : InducedTriangularGraph) (hE : 0 < G.numEdges) :
    singletEdgeVerifierMaxAcc G = ((G.numEdges : ℝ) - groundEnergy G.heisenbergHam) / (4 * (G.numEdges : ℝ)) := by
  have hE_pos : (0 : ℝ) < (G.numEdges : ℝ) := by exact_mod_cast hE
  have hd : 0 < 2 ^ G.numQubits := Nat.two_pow_pos _
  obtain ⟨v₀, hv₀⟩ := exists_unit_vec hd
  let SV : Set ℝ := { p | ∃ v : Fin (2 ^ G.numQubits) → ℂ, normSq v = 1 ∧ singletEdgeVerifierAccProb G v = p }
  let SQ : Set ℝ := { r | ∃ v : Fin (2 ^ G.numQubits) → ℂ, normSq v = 1 ∧ rayleigh G.qmcOp v = r }
  have hSV_ne : SV.Nonempty := ⟨singletEdgeVerifierAccProb G v₀, v₀, hv₀, rfl⟩
  have hSQ_ne : SQ.Nonempty := ⟨rayleigh G.qmcOp v₀, v₀, hv₀, rfl⟩
  have hSV_bdd : BddAbove SV := ⟨1, by rintro p ⟨v, hv, rfl⟩; exact (singletEdgeVerifierAccProb_bounds G hE hv).2⟩
  have hSQ_bdd : BddAbove SQ := ⟨G.numEdges, by rintro r ⟨v, hv, rfl⟩; exact (rayleigh_qmcOp_bounds G hv).2⟩
  have hrel : sSup SV = sSup SQ / (G.numEdges : ℝ) := by
    apply le_antisymm
    · refine csSup_le hSV_ne ?_
      rintro p ⟨v, hv, rfl⟩
      unfold singletEdgeVerifierAccProb
      exact div_le_div_of_nonneg_right (le_csSup hSQ_bdd ⟨v, hv, rfl⟩) hE_pos.le
    · rw [div_le_iff₀ hE_pos]
      refine csSup_le hSQ_ne ?_
      rintro r ⟨v, hv, rfl⟩
      have hle : singletEdgeVerifierAccProb G v ≤ sSup SV := le_csSup hSV_bdd ⟨v, hv, rfl⟩
      unfold singletEdgeVerifierAccProb at hle
      rwa [div_le_iff₀ hE_pos] at hle
  change sSup SV = _
  rw [hrel]
  change maxEigenvalue G.qmcOp / (G.numEdges : ℝ) = _
  rw [maxEigenvalue_qmcOp_eq G]
  field_simp [hE_pos.ne']

/-- **Verifier completeness–soundness gap**:
    For a max-degree-4 graph `G` (`|E(G)| > 0`) with thresholds `α < β` and gap `β - α ≥ δ > 0`,
    the random-edge singlet verifier achieves completeness `c = (|E| - α) / (4 |E|)`,
    soundness `s = (|E| - β) / (4 |E|)`, and inverse-polynomial gap `c - s ≥ δ / (8 |V|)`! -/
theorem verifier_promise_gap (G : InducedTriangularGraph)
    (hE : 0 < G.numEdges) (hdeg : G.MaxDegLeFour) {α β δ : ℝ} (hδ : 0 < δ) (hgap : δ ≤ β - α) :
    let c := ((G.numEdges : ℝ) - α) / (4 * (G.numEdges : ℝ))
    let s := ((G.numEdges : ℝ) - β) / (4 * (G.numEdges : ℝ))
    (groundEnergy G.heisenbergHam ≤ α → c ≤ singletEdgeVerifierMaxAcc G) ∧
    (β ≤ groundEnergy G.heisenbergHam → singletEdgeVerifierMaxAcc G ≤ s) ∧
    δ / (8 * (G.numQubits : ℝ)) ≤ c - s := by
  have hE_pos : (0 : ℝ) < (G.numEdges : ℝ) := by exact_mod_cast hE
  have hE_le : (G.numEdges : ℝ) ≤ 2 * (G.numQubits : ℝ) := by
    exact_mod_cast G.numEdges_le_two_mul_numQubits hdeg
  have hV_pos : (0 : ℝ) < (G.numQubits : ℝ) := by linarith
  dsimp only
  rw [verifier_max_accept_prob G hE]
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · intro hge
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have hdiff :
        ((G.numEdges : ℝ) - α) / (4 * (G.numEdges : ℝ)) -
        ((G.numEdges : ℝ) - β) / (4 * (G.numEdges : ℝ)) =
        (β - α) / (4 * (G.numEdges : ℝ)) := by
      field_simp [hE_pos.ne']; ring
    rw [hdiff]
    calc δ / (8 * (G.numQubits : ℝ))
        ≤ δ / (4 * (G.numEdges : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      _ ≤ (β - α) / (4 * (G.numEdges : ℝ)) :=
          div_le_div_of_nonneg_right hgap (by positivity)

/-- **Amplified Random-Edge Singlet Verifier (`(2/3, 1/3)` via `KSV`)**:
    Combines `verifier_promise_gap` with our unconditionally proved
    `QMC.Preconditions.KSV.ksv_majority_amplification`!
    For any max-degree-4 induced graph `G` (`|E| > 0`) with valid energy thresholds
    `-3|E| ≤ α < β ≤ |E|` (`β - α ≥ δ > 0`), taking `T ≥ 3 * (8 |V| / δ)²` independent
    parallel copies of the random-edge singlet verifier with threshold `θ = T * (c + s) / 2`
    yields **explicit completeness `≥ 2/3` and soundness `≤ 1/3`**! -/
theorem unitInducedHeisenberg_amplified_verifier (G : InducedTriangularGraph)
    (hE : 0 < G.numEdges) (hdeg : G.MaxDegLeFour)
    {α β δ : ℝ} (hδ : 0 < δ) (hgap : δ ≤ β - α)
    (hα_lo : -3 * (G.numEdges : ℝ) ≤ α) (hβ_hi : β ≤ (G.numEdges : ℝ))
    {T : ℕ} (hT : 3 * (8 * (G.numQubits : ℝ) / δ) ^ 2 ≤ (T : ℝ)) :
    let c := ((G.numEdges : ℝ) - α) / (4 * (G.numEdges : ℝ))
    let s := ((G.numEdges : ℝ) - β) / (4 * (G.numEdges : ℝ))
    let θ := (T : ℝ) * (c + s) / 2
    (groundEnergy G.heisenbergHam ≤ α →
      (2 / 3 : ℝ) ≤ QMC.Preconditions.KSV.binomTailGe T (singletEdgeVerifierMaxAcc G) θ) ∧
    (β ≤ groundEnergy G.heisenbergHam →
      QMC.Preconditions.KSV.binomTailGe T (singletEdgeVerifierMaxAcc G) θ ≤ (1 / 3 : ℝ)) := by
  have hE_pos : (0 : ℝ) < (G.numEdges : ℝ) := by exact_mod_cast hE
  have hE_le : (G.numEdges : ℝ) ≤ 2 * (G.numQubits : ℝ) := by
    exact_mod_cast G.numEdges_le_two_mul_numQubits hdeg
  have hV_pos : (0 : ℝ) < (G.numQubits : ℝ) := by linarith
  have hvg := verifier_promise_gap G hE hdeg hδ hgap
  set c := ((G.numEdges : ℝ) - α) / (4 * (G.numEdges : ℝ))
  set s := ((G.numEdges : ℝ) - β) / (4 * (G.numEdges : ℝ))
  have hs0 : 0 ≤ s := div_nonneg (by linarith) (by positivity)
  have hc1 : c ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hγ_lo : δ / (8 * (G.numQubits : ℝ)) ≤ c - s := hvg.2.2
  have hγ_pos : 0 < c - s := lt_of_lt_of_le (by positivity) hγ_lo
  have hsc : s < c := by linarith
  have hT_ksv : 1 / ((1 / 3 : ℝ) * (c - s) ^ 2) ≤ (T : ℝ) := by
    have hsq_le : (δ / (8 * (G.numQubits : ℝ))) ^ 2 ≤ (c - s) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hγ_lo 2
    have h1 : 1 / ((1 / 3 : ℝ) * (c - s) ^ 2) ≤ 1 / ((1 / 3 : ℝ) * (δ / (8 * (G.numQubits : ℝ))) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq_le (by norm_num))
    have h2 : 1 / ((1 / 3 : ℝ) * (δ / (8 * (G.numQubits : ℝ))) ^ 2) =
        3 * (8 * (G.numQubits : ℝ) / δ) ^ 2 := by
      field_simp [hδ.ne', hV_pos.ne']
    linarith
  have hksv := QMC.Preconditions.KSV.ksv_majority_amplification hs0 hsc hc1 (by norm_num : (0 : ℝ) < 1 / 3) hT_ksv
  have hacc_bounds : 0 ≤ singletEdgeVerifierMaxAcc G ∧ singletEdgeVerifierMaxAcc G ≤ 1 := by
    have hd : 0 < 2 ^ G.numQubits := Nat.two_pow_pos _
    obtain ⟨v₀, hv₀⟩ := exists_unit_vec hd
    let SV : Set ℝ := { p | ∃ v : Fin (2 ^ G.numQubits) → ℂ, normSq v = 1 ∧ singletEdgeVerifierAccProb G v = p }
    have hSV_ne : SV.Nonempty := ⟨singletEdgeVerifierAccProb G v₀, v₀, hv₀, rfl⟩
    have hSV_bdd : BddAbove SV := ⟨1, by rintro p ⟨v, hv, rfl⟩; exact (singletEdgeVerifierAccProb_bounds G hE hv).2⟩
    constructor
    · exact le_trans (singletEdgeVerifierAccProb_bounds G hE hv₀).1
        (le_csSup hSV_bdd ⟨v₀, hv₀, rfl⟩)
    · exact csSup_le hSV_ne (by rintro p ⟨v, hv, rfl⟩; exact (singletEdgeVerifierAccProb_bounds G hE hv).2)
  dsimp only
  refine ⟨fun hY => ?_, fun hN => ?_⟩
  · have h := hksv.1 (singletEdgeVerifierMaxAcc G) (hvg.1 hY) hacc_bounds.2
    linarith
  · exact hksv.2 (singletEdgeVerifierMaxAcc G) hacc_bounds.1 (hvg.2.1 hN)

/-! ### 4. Decision Threshold Soundness -/

/-- **Decision Thresholds (unconditional YES/NO & gap soundness)**:
    Suppose `S > 0`, `α < β`, `δ = β - α > 0`, and the physical ground energy satisfies
    `|E_0(H_phys) - C_abs - S * E_0(K)| ≤ S * δ / 4`.
    If rational thresholds `α_phys, β_phys : ℚ` approximate `C_abs + S * (α + δ/3)` and
    `C_abs + S * (β - δ/3)` to error at most `S * δ / 32`, then:
    1. **Promise gap**: `(β_phys : ℝ) - (α_phys : ℝ) ≥ S * δ / 4 > 0` (in fact `≥ (13/48) S δ`),
    2. **YES → YES**: `E_0(K) ≤ α → E_0(H_phys) ≤ α_phys`,
    3. **NO → NO**: `E_0(K) ≥ β → E_0(H_phys) ≥ β_phys`. -/
theorem decision_threshold_soundness
    {E_phys E_K C_abs S α β : ℝ} {α_phys β_phys : ℚ}
    (hS : 0 < S) (hαβ : α < β)
    (hsim : |E_phys - C_abs - S * E_K| ≤ S * (β - α) / 4)
    (hα_approx : |(α_phys : ℝ) - (C_abs + S * (α + (β - α) / 3))| ≤ S * (β - α) / 32)
    (hβ_approx : |(β_phys : ℝ) - (C_abs + S * (β - (β - α) / 3))| ≤ S * (β - α) / 32) :
    S * (β - α) / 4 ≤ (β_phys : ℝ) - (α_phys : ℝ) ∧
    (E_K ≤ α → E_phys ≤ (α_phys : ℝ)) ∧
    (β ≤ E_K → (β_phys : ℝ) ≤ E_phys) := by
  have hδ : 0 < β - α := sub_pos.mpr hαβ
  have hSδ : 0 < S * (β - α) := mul_pos hS hδ
  have hsim' := abs_le.mp hsim
  have hα' := abs_le.mp hα_approx
  have hβ' := abs_le.mp hβ_approx
  refine ⟨?_, ?_, ?_⟩
  · -- Gap: `(β_phys - α_phys) ≥ S*(β - α)/3 - 2*S*(β - α)/32 = (13/48)*S*(β - α) ≥ (1/4)*S*(β - α)`
    nlinarith
  · -- YES: `E_K ≤ α → E_phys ≤ C_abs + S*α + Sδ/4 < C_abs + S*α + Sδ/3 - Sδ/32 ≤ α_phys`
    intro hYES
    have hSE : S * E_K ≤ S * α := mul_le_mul_of_nonneg_left hYES hS.le
    nlinarith
  · -- NO: `β ≤ E_K → E_phys ≥ C_abs + S*β - Sδ/4 > C_abs + S*β - Sδ/3 + Sδ/32 ≥ β_phys`
    intro hNO
    have hSE : S * β ≤ S * E_K := mul_le_mul_of_nonneg_left hNO hS.le
    nlinarith

/-! ### 5. Promise Problems, Poly-Time Many-One Reductions, and QMA-Completeness -/

/-- A promise problem over an instance type `Inst`. -/
structure PromiseProblem (Inst : Type*) where
  size : Inst → ℕ
  yes : Inst → Prop
  no : Inst → Prop
  disjoint : ∀ x, ¬(yes x ∧ no x)

/-- Polynomial-time many-one reduction from promise problem `P` to promise problem `Q`
    (with explicit polynomial size blowup bound; Turing-machine/circuit runtime is
    abstracted as a predicate `IsPolyTimeMap` supplied by the complexity model). -/
structure PolyTimeManyOneRed {I₁ I₂ : Type*}
    (P : PromiseProblem I₁) (Q : PromiseProblem I₂)
    (IsPolyTime : (I₁ → I₂) → Prop) where
  map : I₁ → I₂
  polyTime : IsPolyTime map
  polySize : ∃ C k : ℕ, ∀ x : I₁, Q.size (map x) ≤ C * (P.size x + 1) ^ k
  yes_to_yes : ∀ x, P.yes x → Q.yes (map x)
  no_to_no : ∀ x, P.no x → Q.no (map x)

/-- Concrete instance of Piddock's positive-weight field-free triangular-lattice Heisenberg
    problem (Theorem 4.16 of Piddock [2019]). -/
structure TriangularWeightedHeisenbergInstance where
  sites : List Point
  nodup : sites.Nodup
  weights : List (Fin sites.length × Fin sites.length × ℚ)
  weights_pos : ∀ e ∈ weights, 0 < e.2.2
  weights_adj : ∀ e ∈ weights, triAdj sites[e.1.val] sites[e.2.1.val]
  α : ℚ
  β : ℚ
  gap_pos : α < β

/-- Concrete physical weighted Heisenberg Hamiltonian of a Piddock source instance. -/
def TriangularWeightedHeisenbergInstance.ham (x : TriangularWeightedHeisenbergInstance) :
    Matrix (Fin (2 ^ x.sites.length)) (Fin (2 ^ x.sites.length)) ℂ :=
  (x.weights.map fun e => ((e.2.2 : ℝ) : ℂ) • heisenberg x.sites.length e.1 e.2.1).sum

/-- Piddock's source promise problem (`TriangularWeightedHeisenbergProblem`). -/
def TriangularWeightedHeisenbergProblem : PromiseProblem TriangularWeightedHeisenbergInstance where
  size x := x.sites.length + x.weights.length + 1
  yes x := groundEnergy x.ham ≤ (x.α : ℝ)
  no x := (x.β : ℝ) ≤ groundEnergy x.ham
  disjoint x h := by
    have hlt : (x.α : ℝ) < (x.β : ℝ) := by exact_mod_cast x.gap_pos
    linarith [h.1, h.2]

/-- Concrete instance of the unit-weight induced triangular-lattice Heisenberg problem
    on graphs `G = 𝕋[V]` of maximum degree `≤ 4` (`thm:main`). -/
structure UnitInducedHeisenbergInstance where
  graph : InducedTriangularGraph
  maxDeg : graph.MaxDegLeFour
  α : ℚ
  β : ℚ
  gap_pos : α < β

/-- Unit-weight induced triangular-lattice Heisenberg promise problem (`thm:main`, part 1). -/
def UnitInducedHeisenbergProblem : PromiseProblem UnitInducedHeisenbergInstance where
  size x := x.graph.numQubits + 1
  yes x := groundEnergy x.graph.heisenbergHam ≤ (x.α : ℝ)
  no x := (x.β : ℝ) ≤ groundEnergy x.graph.heisenbergHam
  disjoint x h := by
    have hlt : (x.α : ℝ) < (x.β : ℝ) := by exact_mod_cast x.gap_pos
    linarith [h.1, h.2]

/-- Concrete instance of unit-weight Quantum Max Cut on vertex-induced subgraphs `G = 𝕋[V]`
    of maximum degree `≤ 4` (`thm:main`, part 2). -/
structure UnitInducedQMCInstance where
  graph : InducedTriangularGraph
  maxDeg : graph.MaxDegLeFour
  aQ : ℚ
  bQ : ℚ
  gap_pos : bQ < aQ

/-- Unit-weight induced triangular-lattice Quantum Max Cut promise problem (`thm:main`, part 2):
    YES iff `λ_max(Q(G)) ≥ aQ`, NO iff `λ_max(Q(G)) ≤ bQ`. -/
def UnitInducedQMCProblem : PromiseProblem UnitInducedQMCInstance where
  size x := x.graph.numQubits + 1
  yes x := (x.aQ : ℝ) ≤ maxEigenvalue x.graph.qmcOp
  no x := maxEigenvalue x.graph.qmcOp ≤ (x.bQ : ℝ)
  disjoint x h := by
    have hlt : (x.bQ : ℝ) < (x.aQ : ℝ) := by exact_mod_cast x.gap_pos
    linarith [h.1, h.2]

/-- Exact rational translation `Heisenberg → QMC`: `(G, α, β) ↦ (G, (|E| - α)/4, (|E| - β)/4)`. -/
def heisenbergToQMCMap (x : UnitInducedHeisenbergInstance) : UnitInducedQMCInstance where
  graph := x.graph
  maxDeg := x.maxDeg
  aQ := ((x.graph.numEdges : ℚ) - x.α) / 4
  bQ := ((x.graph.numEdges : ℚ) - x.β) / 4
  gap_pos := by linarith [x.gap_pos]

/-- Exact rational translation `QMC → Heisenberg`: `(G, aQ, bQ) ↦ (G, |E| - 4 aQ, |E| - 4 bQ)`. -/
def qmcToHeisenbergMap (y : UnitInducedQMCInstance) : UnitInducedHeisenbergInstance where
  graph := y.graph
  maxDeg := y.maxDeg
  α := (y.graph.numEdges : ℚ) - 4 * y.aQ
  β := (y.graph.numEdges : ℚ) - 4 * y.bQ
  gap_pos := by linarith [y.gap_pos]

/-- **Unconditional exact reduction `UnitInducedHeisenbergProblem ≤_m UnitInducedQMCProblem`**:
    Proved directly from `qmc_heisenberg_promise_equiv` (`4 Q(G) = |E| I - H(G)`). -/
def heisenberg_to_qmc_reduction
    {IsPolyTime : (UnitInducedHeisenbergInstance → UnitInducedQMCInstance) → Prop}
    (hpt : IsPolyTime heisenbergToQMCMap) :
    PolyTimeManyOneRed UnitInducedHeisenbergProblem UnitInducedQMCProblem IsPolyTime where
  map := heisenbergToQMCMap
  polyTime := hpt
  polySize := ⟨1, 1, fun x => by simp [UnitInducedHeisenbergProblem, UnitInducedQMCProblem, heisenbergToQMCMap]⟩
  yes_to_yes x hYES := by
    have heq := (qmc_heisenberg_promise_equiv x.graph (x.α : ℝ) (x.β : ℝ)).1.mp hYES
    simpa [UnitInducedQMCProblem, heisenbergToQMCMap] using heq
  no_to_no x hNO := by
    have heq := (qmc_heisenberg_promise_equiv x.graph (x.α : ℝ) (x.β : ℝ)).2.mp hNO
    simpa [UnitInducedQMCProblem, heisenbergToQMCMap] using heq

/-- **Unconditional exact reduction `UnitInducedQMCProblem ≤_m UnitInducedHeisenbergProblem`**. -/
def qmc_to_heisenberg_reduction
    {IsPolyTime : (UnitInducedQMCInstance → UnitInducedHeisenbergInstance) → Prop}
    (hpt : IsPolyTime qmcToHeisenbergMap) :
    PolyTimeManyOneRed UnitInducedQMCProblem UnitInducedHeisenbergProblem IsPolyTime where
  map := qmcToHeisenbergMap
  polyTime := hpt
  polySize := ⟨1, 1, fun y => by simp [UnitInducedHeisenbergProblem, UnitInducedQMCProblem, qmcToHeisenbergMap]⟩
  yes_to_yes y hYES := by
    have h1 := (qmc_heisenberg_promise_equiv y.graph
      ((y.graph.numEdges : ℝ) - 4 * (y.aQ : ℝ)) ((y.graph.numEdges : ℝ) - 4 * (y.bQ : ℝ))).1
    have hsimp : ((y.graph.numEdges : ℝ) - ((y.graph.numEdges : ℝ) - 4 * (y.aQ : ℝ))) / 4 = (y.aQ : ℝ) := by ring
    rw [hsimp] at h1
    simpa [UnitInducedHeisenbergProblem, qmcToHeisenbergMap] using h1.mpr hYES
  no_to_no y hNO := by
    have h2 := (qmc_heisenberg_promise_equiv y.graph
      ((y.graph.numEdges : ℝ) - 4 * (y.aQ : ℝ)) ((y.graph.numEdges : ℝ) - 4 * (y.bQ : ℝ))).2
    have hsimp : ((y.graph.numEdges : ℝ) - ((y.graph.numEdges : ℝ) - 4 * (y.bQ : ℝ))) / 4 = (y.bQ : ℝ) := by ring
    rw [hsimp] at h2
    simpa [UnitInducedHeisenbergProblem, qmcToHeisenbergMap] using h2.mpr hNO

end

end QMC.Reduction
