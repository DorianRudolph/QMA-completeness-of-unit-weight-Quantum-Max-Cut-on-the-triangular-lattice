import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import QMC.QMA.PolyRAM
import QMC.QMA.GateCompilers
import QMC.QMA.QMCProblem
import QMC.Preconditions.PiddockFull
import QMC.Preconditions.PiddockGadgets
import QMC.Reduction.MainTheorem

import QMC.QMA.ComputablePiddock_Stage2to5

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


/-! ## Section 5: Stage 6 — Exact Integer Zero-`√3` `CMPGlobal` Compiler (`RealXZInt → GridHeisInt`) -/

section Stage6

open Matrix BigOperators Finset

/-! ### 5A. Generalized `CMPGlobal` Simulation & `GridHeisInt` / `RealXZInt` Encodings -/

/-- Generalized `CMPGlobal` 2nd-order BDL theorem accepting any integer/real `s ≥ s_bdl(H, ε)`,
    with `Δ = s^2` and `√Δ = s`! -/
theorem cmp_global_heisenberg_simulation_of_le {N : ℕ} (H : RealXZHam N) {ε s : ℝ}
    (hε : 0 < ε)
    (hs : (75 * (cmpPertNorm H) ^ 2 + 624 * (cmpPertNorm H) ^ 3) / ε + 16 * cmpPertNorm H + 2 * ε + 2 ≤ s) :
    let H_sim := ((s ^ 2 : ℝ) : ℂ) • cmpGlobalH0 N + (s : ℂ) • cmpGlobalVm H + cmpGlobalVe H
    |QMC.Reduction.groundEnergy H_sim - QMC.Reduction.groundEnergy H.toMatrix| ≤ ε := by
  intro H_sim
  set Λ : ℝ := cmpPertNorm H
  have hΛ : 0 < Λ := cmpPertNorm_pos H
  have hs_ge2 : 2 ≤ s := by
    have h1 : 0 ≤ (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε := by positivity
    linarith
  have hsqrtΔ : Real.sqrt (s ^ 2) = s := Real.sqrt_sq (by linarith)
  have hΔ1 : 1 ≤ s ^ 2 := by nlinarith
  have hgap : 16 * Λ < Real.sqrt (s ^ 2) := by
    rw [hsqrtΔ]
    have h1 : 0 ≤ (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε := by positivity
    linarith
  have hδ_le : (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt (s ^ 2) ≤ ε := by
    rw [hsqrtΔ, div_le_iff₀ (by linarith)]
    have h1 : (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε ≤ s := by linarith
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
  have hexc_le : QMC.Reduction.groundEnergy H.toMatrix + (75 * Λ ^ 2 + 624 * Λ ^ 3) / Real.sqrt (s ^ 2) ≤ s ^ 2 / 2 := by
    have hΔ_ge : 2 * (Λ + ε) ≤ s ^ 2 := by
      have h1 : 0 ≤ (75 * Λ ^ 2 + 624 * Λ ^ 3) / ε := by positivity
      have : 2 * (Λ + ε) ≤ s := by linarith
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
  rw [cmpGlobal_effective_eq H, hsqrtΔ] at hmain
  rw [hsqrtΔ] at hδ_le
  exact le_trans hmain hδ_le

/-- Computable integer signed Heisenberg Hamiltonian embedded on `ℤ²`, with exact integer
    weights, constant shift, and promise thresholds `alpha, beta : ℤ`! -/
structure GridHeisInt where
  N : ℕ
  sites : List Point
  edges : List (ℕ × ℕ × ℤ)
  constShift : ℤ
  alpha : ℤ
  beta : ℤ
  deriving DecidableEq

/-- Flat `List ℕ` serialization of `GridHeisInt`:
    `[N, E, encZ constShift, encZ alpha, encZ beta] ++ sites (2N) ++ edges (3E)`. -/
def gridHeisIntToNatList (G : GridHeisInt) : List ℕ :=
  [G.N, G.edges.length, encZ G.constShift, encZ G.alpha, encZ G.beta] ++
  (G.sites.flatMap fun p => [encZ p.1, encZ p.2]) ++
  (G.edges.flatMap fun e => [e.1, e.2.1, encZ e.2.2])

/-- Well-formedness of a `GridHeisInt`: exact site count, injective positions (`sites.Nodup`),
    canonical nonzero edges `u < v < N`, and simple graph (`(u, v)` pairs nodup). -/
def GridHeisInt.WellFormed (G : GridHeisInt) : Prop :=
  G.sites.length = G.N ∧
  G.sites.Nodup ∧
  (∀ e ∈ G.edges, e.1 < e.2.1 ∧ e.2.1 < G.N ∧ e.2.2 ≠ 0) ∧
  (G.edges.map fun e => (e.1, e.2.1)).Nodup

def GridHeisInt.posFn (G : GridHeisInt) (hwf : G.WellFormed) : Fin G.N → Point :=
  fun i => G.sites[i.val]'(by rw [hwf.1]; exact i.isLt)

lemma GridHeisInt.posFn_inj (G : GridHeisInt) (hwf : G.WellFormed) :
    Function.Injective (G.posFn hwf) := by
  intro i j h
  unfold GridHeisInt.posFn at h
  exact Fin.ext ((List.Nodup.getElem_inj_iff hwf.2.1).mp h)

def GridHeisInt.toSignedHeisHam (G : GridHeisInt) (hwf : G.WellFormed) : SignedHeisHam G.N where
  const := (G.constShift : ℝ)
  edges := G.edges.attach.map fun ⟨e, he⟩ =>
    let he' := hwf.2.2.1 e he
    ⟨⟨e.1, by omega⟩, ⟨e.2.1, he'.2.1⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega, (e.2.2 : ℝ)⟩

def GridHeisInt.toGridSignedHeis (R : ℕ) (G : GridHeisInt) (hwf : G.WellFormed)
    (hrad : ∀ e (he : e ∈ G.edges),
      |(G.sites[e.1]'(by have := hwf.2.2.1 e he; rw [hwf.1]; omega)).1 -
        (G.sites[e.2.1]'(by have := hwf.2.2.1 e he; rw [hwf.1]; omega)).1| ≤ (R : ℤ) ∧
      |(G.sites[e.1]'(by have := hwf.2.2.1 e he; rw [hwf.1]; omega)).2 -
        (G.sites[e.2.1]'(by have := hwf.2.2.1 e he; rw [hwf.1]; omega)).2| ≤ (R : ℤ)) :
    GridSignedHeis R where
  N := G.N
  pos := G.posFn hwf
  pos_inj := G.posFn_inj hwf
  ham := G.toSignedHeisHam hwf
  edges_nodup := by
    have hmap : (((G.toSignedHeisHam hwf).edges.map fun e => (e.u, e.v)).map fun p => (p.1.val, p.2.val)) =
        G.edges.map fun e => (e.1, e.2.1) := by
      unfold GridHeisInt.toSignedHeisHam
      rw [List.map_map, List.map_map]
      simp only [Function.comp_def, List.map_attach_eq_pmap, List.pmap_eq_map]
    exact List.Nodup.of_map (fun p : Fin G.N × Fin G.N => (p.1.val, p.2.val)) (by rw [hmap]; exact hwf.2.2.2)
  edges_lt := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨e0, he0⟩, _, rfl⟩
    exact (hwf.2.2.1 e0 he0).1
  edges_nonzero := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨e0, he0⟩, _, rfl⟩
    exact Int.cast_ne_zero.mpr (hwf.2.2.1 e0 he0).2.2
  edges_rad := by
    intro e he
    rcases List.mem_map.mp he with ⟨⟨e0, he0⟩, _, rfl⟩
    dsimp only [GridHeisInt.posFn]
    exact hrad e0 he0

/-- Flat `List ℕ` decoder for `GridHeisInt`. -/
def natListToGridHeisInt? (xs : List ℕ) : Option GridHeisInt :=
  if _h5 : 5 ≤ xs.length then
    let N := xs[0]?.getD 0
    let E := xs[1]?.getD 0
    if _hlen : xs.length = 5 + 2 * N + 3 * E then
      let sites := (List.range N).map fun q =>
        (decZ (xs[5 + 2 * q]?.getD 0), decZ (xs[5 + 2 * q + 1]?.getD 0))
      let edges := (List.range E).map fun j =>
        let base := 5 + 2 * N + 3 * j
        (xs[base]?.getD 0, xs[base + 1]?.getD 0, decZ (xs[base + 2]?.getD 0))
      if edges.all fun e => decide (e.1 < e.2.1 ∧ e.2.1 < N) then
        some
          { N := N
            sites := sites
            edges := edges
            constShift := decZ (xs[2]?.getD 0)
            alpha := decZ (xs[3]?.getD 0)
            beta := decZ (xs[4]?.getD 0) }
      else none
    else none
  else none

lemma natListToGridHeisInt?_enc (G : GridHeisInt) (hwf : G.WellFormed) :
    natListToGridHeisInt? (gridHeisIntToNatList G) = some G := by
  let hdr := [G.N, G.edges.length, encZ G.constShift, encZ G.alpha, encZ G.beta]
  let sFlat := G.sites.flatMap fun p => [encZ p.1, encZ p.2]
  let eFlat := G.edges.flatMap fun e => [e.1, e.2.1, encZ e.2.2]
  have hs_len : sFlat.length = 2 * G.N := by
    have hgen : ∀ l : List Point, (l.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * l.length := by
      intro l; induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    dsimp only [sFlat]; rw [hgen, hwf.1]
  have he_len : eFlat.length = 3 * G.edges.length := by
    have hgen : ∀ l : List (ℕ × ℕ × ℤ), (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2]).length = 3 * l.length := by
      intro l; induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    exact hgen G.edges
  have hxs_eq : gridHeisIntToNatList G = hdr ++ sFlat ++ eFlat := rfl
  have hxs_len : (gridHeisIntToNatList G).length = 5 + 2 * G.N + 3 * G.edges.length := by
    rw [hxs_eq, List.length_append, List.length_append, hs_len, he_len]; rfl
  have hxs_assoc : gridHeisIntToNatList G = hdr ++ (sFlat ++ eFlat) := by rw [hxs_eq, List.append_assoc]
  have hget_hdr : ∀ k (hk : k < 5), (gridHeisIntToNatList G)[k]?.getD 0 = hdr[k]'hk := fun k hk => by
    have hlt : k < (gridHeisIntToNatList G).length := by omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_of_eq hxs_assoc hlt,
        List.getElem_append_left (by simp [hdr]; exact hk)]
  have hget_site : ∀ (q : ℕ) (hq : q < G.N),
      (gridHeisIntToNatList G)[5 + 2 * q]?.getD 0 = encZ (G.sites[q]'(by rw [hwf.1]; exact hq)).1 ∧
      (gridHeisIntToNatList G)[5 + 2 * q + 1]?.getD 0 = encZ (G.sites[q]'(by rw [hwf.1]; exact hq)).2 := by
    have hgen : ∀ (l : List Point) (q : ℕ) (hq : q < l.length),
        (l.flatMap fun p => [encZ p.1, encZ p.2])[2 * q]? = some (encZ (l[q]'hq).1) ∧
        (l.flatMap fun p => [encZ p.1, encZ p.2])[2 * q + 1]? = some (encZ (l[q]'hq).2) := by
      intro l; induction l with
      | nil => intro q hq; simp at hq
      | cons a tl ih =>
        intro q hq; cases q with
        | zero => simp [List.flatMap_cons]
        | succ q' =>
          have h1 : 2 * (q' + 1) = (2 * q') + 2 := by omega
          have h2 : 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 := by omega
          rw [h2, h1]
          simpa only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem_cons_succ] using
            ih q' (by simpa using hq)
    intro q hq
    have hq' : q < G.sites.length := by rw [hwf.1]; exact hq
    have ⟨h0, h1⟩ := hgen G.sites q hq'
    have hlt0 : 5 + 2 * q < (gridHeisIntToNatList G).length := by omega
    have hlt1 : 5 + 2 * q + 1 < (gridHeisIntToNatList G).length := by omega
    have hhdr_len : hdr.length = 5 := rfl
    constructor
    · rw [List.getElem?_eq_getElem hlt0, Option.getD_some,
          List.getElem_of_eq hxs_assoc hlt0,
          List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      have hidx : 5 + 2 * q - hdr.length = 2 * q := by omega
      have : sFlat[2 * q]? = some (sFlat[2 * q]'(by omega)) := List.getElem?_eq_getElem (by omega)
      simpa only [hidx] using Option.some.inj (this.symm.trans h0)
    · rw [List.getElem?_eq_getElem hlt1, Option.getD_some,
          List.getElem_of_eq hxs_assoc hlt1,
          List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      have hidx : 5 + 2 * q + 1 - hdr.length = 2 * q + 1 := by omega
      have : sFlat[2 * q + 1]? = some (sFlat[2 * q + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
      simpa only [hidx] using Option.some.inj (this.symm.trans h1)
  have hget_edge : ∀ (j : ℕ) (hj : j < G.edges.length),
      (gridHeisIntToNatList G)[5 + 2 * G.N + 3 * j]?.getD 0 = (G.edges[j]'hj).1 ∧
      (gridHeisIntToNatList G)[5 + 2 * G.N + 3 * j + 1]?.getD 0 = (G.edges[j]'hj).2.1 ∧
      (gridHeisIntToNatList G)[5 + 2 * G.N + 3 * j + 2]?.getD 0 = encZ (G.edges[j]'hj).2.2 := by
    have hgen : ∀ (l : List (ℕ × ℕ × ℤ)) (j : ℕ) (hj : j < l.length),
        (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2])[3 * j]? = some (l[j]'hj).1 ∧
        (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2])[3 * j + 1]? = some (l[j]'hj).2.1 ∧
        (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2])[3 * j + 2]? = some (encZ (l[j]'hj).2.2) := by
      intro l; induction l with
      | nil => intro j hj; simp at hj
      | cons a tl ih =>
        intro j hj; cases j with
        | zero => simp [List.flatMap_cons]
        | succ j' =>
          have h1 : 3 * (j' + 1) = (3 * j') + 3 := by omega
          have h2 : 3 * (j' + 1) + 1 = (3 * j' + 1) + 3 := by omega
          have h3 : 3 * (j' + 1) + 2 = (3 * j' + 2) + 3 := by omega
          rw [h3, h2, h1]
          simpa only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem_cons_succ] using
            ih j' (by simpa using hj)
    intro j hj
    have ⟨h0, h1, h2⟩ := hgen G.edges j hj
    have hpre : (hdr ++ sFlat).length = 5 + 2 * G.N := by rw [List.length_append, hs_len]; rfl
    refine ⟨?_, ?_, ?_⟩
    · have hlt : 5 + 2 * G.N + 3 * j < (gridHeisIntToNatList G).length := by omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_of_eq hxs_eq hlt, List.getElem_append_right (by omega)]
      have hidx : 5 + 2 * G.N + 3 * j - (hdr ++ sFlat).length = 3 * j := by omega
      have hlt_e : 3 * j < eFlat.length := by omega
      simpa only [hidx] using Option.some.inj ((List.getElem?_eq_getElem hlt_e).symm.trans h0)
    · have hlt : 5 + 2 * G.N + 3 * j + 1 < (gridHeisIntToNatList G).length := by omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_of_eq hxs_eq hlt, List.getElem_append_right (by omega)]
      have hidx : 5 + 2 * G.N + 3 * j + 1 - (hdr ++ sFlat).length = 3 * j + 1 := by omega
      have hlt_e : 3 * j + 1 < eFlat.length := by omega
      simpa only [hidx] using Option.some.inj ((List.getElem?_eq_getElem hlt_e).symm.trans h1)
    · have hlt : 5 + 2 * G.N + 3 * j + 2 < (gridHeisIntToNatList G).length := by omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_of_eq hxs_eq hlt, List.getElem_append_right (by omega)]
      have hidx : 5 + 2 * G.N + 3 * j + 2 - (hdr ++ sFlat).length = 3 * j + 2 := by omega
      have hlt_e : 3 * j + 2 < eFlat.length := by omega
      simpa only [hidx] using Option.some.inj ((List.getElem?_eq_getElem hlt_e).symm.trans h2)
  unfold natListToGridHeisInt?
  rw [dif_pos (by omega)]
  have h0 := hget_hdr 0 (by decide)
  have h1 := hget_hdr 1 (by decide)
  have h2 := hget_hdr 2 (by decide)
  have h3 := hget_hdr 3 (by decide)
  have h4 := hget_hdr 4 (by decide)
  simp only [hdr, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4
  simp only [h0, h1, h2, h3, h4, decZ_encZ, hxs_len, ↓reduceDIte]
  have hsites_eq : ((List.range G.N).map fun q =>
      (decZ ((gridHeisIntToNatList G)[5 + 2 * q]?.getD 0),
       decZ ((gridHeisIntToNatList G)[5 + 2 * q + 1]?.getD 0))) = G.sites := by
    apply List.ext_getElem (by simp [hwf.1]); intro q hq _
    have hqN : q < G.N := by simpa using hq
    simp only [List.getElem_map, List.getElem_range]
    have ⟨ha, hb⟩ := hget_site q hqN
    rw [ha, hb, decZ_encZ, decZ_encZ]
  have hedges_eq : ((List.range G.edges.length).map fun j =>
      ((gridHeisIntToNatList G)[5 + 2 * G.N + 3 * j]?.getD 0,
       (gridHeisIntToNatList G)[5 + 2 * G.N + 3 * j + 1]?.getD 0,
       decZ ((gridHeisIntToNatList G)[5 + 2 * G.N + 3 * j + 2]?.getD 0))) = G.edges := by
    apply List.ext_getElem (by simp); intro j hj _
    have hjE : j < G.edges.length := by simpa using hj
    simp only [List.getElem_map, List.getElem_range]
    have ⟨ha, hb, hc⟩ := hget_edge j hjE
    rw [ha, hb, hc, decZ_encZ]
  rw [hsites_eq, hedges_eq]
  have hall : (G.edges.all fun e => decide (e.1 < e.2.1 ∧ e.2.1 < G.N)) = true := by
    rw [List.all_eq_true]; intro e he; exact decide_eq_true ⟨(hwf.2.2.1 e he).1, (hwf.2.2.1 e he).2.1⟩
  rw [hall]; simp

/-- Flat `List ℕ` decoder for `RealXZInt` (`realXZIntToNatList`). -/
def natListToRealXZInt? (xs : List ℕ) : Option RealXZInt :=
  if _h5 : 5 ≤ xs.length then
    let N := xs[0]?.getD 0
    let E := xs[1]?.getD 0
    if _hlen : xs.length = 5 + 4 * N + 5 * E then
      let sites := (List.range N).map fun q =>
        (decZ (xs[5 + 2 * q]?.getD 0), decZ (xs[5 + 2 * q + 1]?.getD 0))
      let oneX := (List.range N).map fun q => decZ (xs[5 + 2 * N + q]?.getD 0)
      let oneZ := (List.range N).map fun q => decZ (xs[5 + 3 * N + q]?.getD 0)
      let twoL := (List.range E).map fun j =>
        let base := 5 + 4 * N + 5 * j
        (xs[base]?.getD 0, xs[base + 1]?.getD 0,
         xs[base + 2]?.getD 0 != 0, xs[base + 3]?.getD 0 != 0,
         decZ (xs[base + 4]?.getD 0))
      if twoL.all fun e => decide (e.1 < e.2.1 ∧ e.2.1 < N) then
        some
          { N := N
            sites := sites
            constShift := decZ (xs[2]?.getD 0)
            oneLocalX := oneX
            oneLocalZ := oneZ
            twoLocal := twoL
            alpha := decZ (xs[3]?.getD 0)
            beta := decZ (xs[4]?.getD 0) }
      else none
    else none
  else none

lemma natListToRealXZInt?_enc (Rz : RealXZInt) (hwf : Rz.WellFormed) :
    natListToRealXZInt? (realXZIntToNatList Rz) = some Rz := by
  let hdr := [Rz.N, Rz.twoLocal.length, encZ Rz.constShift, encZ Rz.alpha, encZ Rz.beta]
  let sFlat := Rz.sites.flatMap fun p => [encZ p.1, encZ p.2]
  let xFlat := Rz.oneLocalX.map encZ
  let zFlat := Rz.oneLocalZ.map encZ
  let tFlat := Rz.twoLocal.flatMap fun e =>
    [e.1, e.2.1, if e.2.2.1 then 1 else 0, if e.2.2.2.1 then 1 else 0, encZ e.2.2.2.2]
  have hs_len : sFlat.length = 2 * Rz.N := by
    have hgen : ∀ l : List Point, (l.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * l.length := by
      intro l; induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    dsimp only [sFlat]; rw [hgen, hwf.1]
  have hx_len : xFlat.length = Rz.N := by simp [xFlat, hwf.2.2.1]
  have hz_len : zFlat.length = Rz.N := by simp [zFlat, hwf.2.2.2.1]
  have ht_len : tFlat.length = 5 * Rz.twoLocal.length := by
    have hgen : ∀ l : List (ℕ × ℕ × Bool × Bool × ℤ),
        (l.flatMap fun e => [e.1, e.2.1, if e.2.2.1 then 1 else 0, if e.2.2.2.1 then 1 else 0, encZ e.2.2.2.2]).length = 5 * l.length := by
      intro l; induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
    exact hgen Rz.twoLocal
  have hxs_eq : realXZIntToNatList Rz = hdr ++ sFlat ++ xFlat ++ zFlat ++ tFlat := rfl
  have hxs_len : (realXZIntToNatList Rz).length = 5 + 4 * Rz.N + 5 * Rz.twoLocal.length := by
    rw [hxs_eq]; simp [hdr, hs_len, hx_len, hz_len, ht_len]; omega
  have hxs_s : realXZIntToNatList Rz = hdr ++ (sFlat ++ (xFlat ++ (zFlat ++ tFlat))) := by
    rw [hxs_eq, List.append_assoc, List.append_assoc, List.append_assoc]
  have hhdr_len : hdr.length = 5 := rfl
  have hget_hdr : ∀ k (hk : k < 5), (realXZIntToNatList Rz)[k]?.getD 0 = hdr[k]'hk := fun k hk => by
    have hlt : k < (realXZIntToNatList Rz).length := by omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_of_eq hxs_s hlt,
        List.getElem_append_left (by omega)]
  have hget_site : ∀ (q : ℕ) (hq : q < Rz.N),
      (realXZIntToNatList Rz)[5 + 2 * q]?.getD 0 = encZ (Rz.sites[q]'(by rw [hwf.1]; exact hq)).1 ∧
      (realXZIntToNatList Rz)[5 + 2 * q + 1]?.getD 0 = encZ (Rz.sites[q]'(by rw [hwf.1]; exact hq)).2 := by
    have hgen : ∀ (l : List Point) (q : ℕ) (hq : q < l.length),
        (l.flatMap fun p => [encZ p.1, encZ p.2])[2 * q]? = some (encZ (l[q]'hq).1) ∧
        (l.flatMap fun p => [encZ p.1, encZ p.2])[2 * q + 1]? = some (encZ (l[q]'hq).2) := by
      intro l; induction l with
      | nil => intro q hq; simp at hq
      | cons a tl ih =>
        intro q hq; cases q with
        | zero => simp [List.flatMap_cons]
        | succ q' =>
          have h1 : 2 * (q' + 1) = (2 * q') + 2 := by omega
          have h2 : 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 := by omega
          rw [h2, h1]
          simpa only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem_cons_succ] using
            ih q' (by simpa using hq)
    intro q hq
    have ⟨h0, h1⟩ := hgen Rz.sites q (by rw [hwf.1]; exact hq)
    constructor
    · have hlt : 5 + 2 * q < (realXZIntToNatList Rz).length := by omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_of_eq hxs_s hlt,
          List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      have hidx : 5 + 2 * q - hdr.length = 2 * q := by omega
      have hlt_s : 2 * q < sFlat.length := by omega
      simpa only [hidx] using Option.some.inj ((List.getElem?_eq_getElem hlt_s).symm.trans h0)
    · have hlt : 5 + 2 * q + 1 < (realXZIntToNatList Rz).length := by omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_of_eq hxs_s hlt,
          List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      have hidx : 5 + 2 * q + 1 - hdr.length = 2 * q + 1 := by omega
      have hlt_s : 2 * q + 1 < sFlat.length := by omega
      simpa only [hidx] using Option.some.inj ((List.getElem?_eq_getElem hlt_s).symm.trans h1)
  have hget_x : ∀ (q : ℕ) (hq : q < Rz.N),
      (realXZIntToNatList Rz)[5 + 2 * Rz.N + q]?.getD 0 = encZ (Rz.oneLocalX[q]'(by rw [hwf.2.2.1]; exact hq)) := fun q hq => by
    have hlt : 5 + 2 * Rz.N + q < (realXZIntToNatList Rz).length := by omega
    have hxs_x : realXZIntToNatList Rz = (hdr ++ sFlat) ++ (xFlat ++ (zFlat ++ tFlat)) := by
      rw [hxs_eq, List.append_assoc, List.append_assoc]
    have hpre_x : (hdr ++ sFlat).length = 5 + 2 * Rz.N := by rw [List.length_append, hhdr_len, hs_len]
    rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_of_eq hxs_x hlt,
        List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    have hidx : 5 + 2 * Rz.N + q - (hdr ++ sFlat).length = q := by omega
    simp only [hidx, xFlat, List.getElem_map]
  have hget_z : ∀ (q : ℕ) (hq : q < Rz.N),
      (realXZIntToNatList Rz)[5 + 3 * Rz.N + q]?.getD 0 = encZ (Rz.oneLocalZ[q]'(by rw [hwf.2.2.2.1]; exact hq)) := fun q hq => by
    have hlt : 5 + 3 * Rz.N + q < (realXZIntToNatList Rz).length := by omega
    have hxs_z : realXZIntToNatList Rz = (hdr ++ sFlat ++ xFlat) ++ (zFlat ++ tFlat) := by
      rw [hxs_eq, List.append_assoc]
    have hpre_z : (hdr ++ sFlat ++ xFlat).length = 5 + 3 * Rz.N := by
      rw [List.length_append, List.length_append, hhdr_len, hs_len, hx_len]; omega
    rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_of_eq hxs_z hlt,
        List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    have hidx : 5 + 3 * Rz.N + q - (hdr ++ sFlat ++ xFlat).length = q := by omega
    simp only [hidx, zFlat, List.getElem_map]
  have hget_t : ∀ (j : ℕ) (hj : j < Rz.twoLocal.length),
      (realXZIntToNatList Rz)[5 + 4 * Rz.N + 5 * j]?.getD 0 = (Rz.twoLocal[j]'hj).1 ∧
      (realXZIntToNatList Rz)[5 + 4 * Rz.N + 5 * j + 1]?.getD 0 = (Rz.twoLocal[j]'hj).2.1 ∧
      (realXZIntToNatList Rz)[5 + 4 * Rz.N + 5 * j + 2]?.getD 0 = (if (Rz.twoLocal[j]'hj).2.2.1 then 1 else 0) ∧
      (realXZIntToNatList Rz)[5 + 4 * Rz.N + 5 * j + 3]?.getD 0 = (if (Rz.twoLocal[j]'hj).2.2.2.1 then 1 else 0) ∧
      (realXZIntToNatList Rz)[5 + 4 * Rz.N + 5 * j + 4]?.getD 0 = encZ (Rz.twoLocal[j]'hj).2.2.2.2 := by
    have hgen : ∀ (l : List (ℕ × ℕ × Bool × Bool × ℤ)) (j : ℕ) (hj : j < l.length),
        let f := l.flatMap fun e => [e.1, e.2.1, if e.2.2.1 then 1 else 0, if e.2.2.2.1 then 1 else 0, encZ e.2.2.2.2]
        f[5 * j]? = some (l[j]'hj).1 ∧
        f[5 * j + 1]? = some (l[j]'hj).2.1 ∧
        f[5 * j + 2]? = some (if (l[j]'hj).2.2.1 then 1 else 0) ∧
        f[5 * j + 3]? = some (if (l[j]'hj).2.2.2.1 then 1 else 0) ∧
        f[5 * j + 4]? = some (encZ (l[j]'hj).2.2.2.2) := by
      intro l; induction l with
      | nil => intro j hj; simp at hj
      | cons a tl ih =>
        intro j hj; cases j with
        | zero => simp [List.flatMap_cons]
        | succ j' =>
          have h1 : 5 * (j' + 1) = (5 * j') + 5 := by omega
          have h2 : 5 * (j' + 1) + 1 = (5 * j' + 1) + 5 := by omega
          have h3 : 5 * (j' + 1) + 2 = (5 * j' + 2) + 5 := by omega
          have h4 : 5 * (j' + 1) + 3 = (5 * j' + 3) + 5 := by omega
          have h5 : 5 * (j' + 1) + 4 = (5 * j' + 4) + 5 := by omega
          dsimp only
          rw [h5, h4, h3, h2, h1]
          simpa only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem_cons_succ] using
            ih j' (by simpa using hj)
    intro j hj
    have ⟨h0, h1, h2, h3, h4⟩ := hgen Rz.twoLocal j hj
    have hpre : (hdr ++ sFlat ++ xFlat ++ zFlat).length = 5 + 4 * Rz.N := by
      rw [List.length_append, List.length_append, List.length_append, hhdr_len, hs_len, hx_len, hz_len]; omega
    have hstep : ∀ k (hk : k < 5), (realXZIntToNatList Rz)[5 + 4 * Rz.N + 5 * j + k]?.getD 0 = tFlat[5 * j + k]'(by rw [ht_len]; omega) := fun k hk => by
      have hlt : 5 + 4 * Rz.N + 5 * j + k < (realXZIntToNatList Rz).length := by omega
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_of_eq hxs_eq hlt, List.getElem_append_right (by omega)]
      congr 1; rw [hpre]; omega
    have ht0 : 5 * j < tFlat.length := by omega
    have ht1 : 5 * j + 1 < tFlat.length := by omega
    have ht2 : 5 * j + 2 < tFlat.length := by omega
    have ht3 : 5 * j + 3 < tFlat.length := by omega
    have ht4 : 5 * j + 4 < tFlat.length := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using (hstep 0 (by decide)).trans (Option.some.inj ((List.getElem?_eq_getElem ht0).symm.trans h0))
    · exact (hstep 1 (by decide)).trans (Option.some.inj ((List.getElem?_eq_getElem ht1).symm.trans h1))
    · exact (hstep 2 (by decide)).trans (Option.some.inj ((List.getElem?_eq_getElem ht2).symm.trans h2))
    · exact (hstep 3 (by decide)).trans (Option.some.inj ((List.getElem?_eq_getElem ht3).symm.trans h3))
    · exact (hstep 4 (by decide)).trans (Option.some.inj ((List.getElem?_eq_getElem ht4).symm.trans h4))
  unfold natListToRealXZInt?
  rw [dif_pos (by omega)]
  have h0 := hget_hdr 0 (by decide)
  have h1 := hget_hdr 1 (by decide)
  have h2 := hget_hdr 2 (by decide)
  have h3 := hget_hdr 3 (by decide)
  have h4 := hget_hdr 4 (by decide)
  simp only [hdr, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4
  simp only [h0, h1, h2, h3, h4, decZ_encZ, hxs_len, ↓reduceDIte]
  have hsites_eq : ((List.range Rz.N).map fun q =>
      (decZ ((realXZIntToNatList Rz)[5 + 2 * q]?.getD 0),
       decZ ((realXZIntToNatList Rz)[5 + 2 * q + 1]?.getD 0))) = Rz.sites := by
    apply List.ext_getElem (by simp [hwf.1]); intro q hq _
    have hqN : q < Rz.N := by simpa using hq
    simp only [List.getElem_map, List.getElem_range]
    have ⟨ha, hb⟩ := hget_site q hqN
    rw [ha, hb, decZ_encZ, decZ_encZ]
  have hx_eq : ((List.range Rz.N).map fun q => decZ ((realXZIntToNatList Rz)[5 + 2 * Rz.N + q]?.getD 0)) = Rz.oneLocalX := by
    apply List.ext_getElem (by simp [hwf.2.2.1]); intro q hq _
    have hqN : q < Rz.N := by simpa using hq
    simp only [List.getElem_map, List.getElem_range, hget_x q hqN, decZ_encZ]
  have hz_eq : ((List.range Rz.N).map fun q => decZ ((realXZIntToNatList Rz)[5 + 3 * Rz.N + q]?.getD 0)) = Rz.oneLocalZ := by
    apply List.ext_getElem (by simp [hwf.2.2.2.1]); intro q hq _
    have hqN : q < Rz.N := by simpa using hq
    simp only [List.getElem_map, List.getElem_range, hget_z q hqN, decZ_encZ]
  have ht_eq : ((List.range Rz.twoLocal.length).map fun j =>
      ((realXZIntToNatList Rz)[5 + 4 * Rz.N + 5 * j]?.getD 0,
       (realXZIntToNatList Rz)[5 + 4 * Rz.N + 5 * j + 1]?.getD 0,
       (realXZIntToNatList Rz)[5 + 4 * Rz.N + 5 * j + 2]?.getD 0 != 0,
       (realXZIntToNatList Rz)[5 + 4 * Rz.N + 5 * j + 3]?.getD 0 != 0,
       decZ ((realXZIntToNatList Rz)[5 + 4 * Rz.N + 5 * j + 4]?.getD 0))) = Rz.twoLocal := by
    apply List.ext_getElem (by simp); intro j hj _
    have hjE : j < Rz.twoLocal.length := by simpa using hj
    simp only [List.getElem_map, List.getElem_range]
    have ⟨ha, hb, hc, hd, he⟩ := hget_t j hjE
    rw [ha, hb, hc, hd, he, decZ_encZ]
    rcases Rz.twoLocal[j]'hjE with ⟨u, v, b1, b2, c⟩
    cases b1 <;> cases b2 <;> rfl
  rw [hsites_eq, hx_eq, hz_eq, ht_eq]
  have hall : (Rz.twoLocal.all fun e => decide (e.1 < e.2.1 ∧ e.2.1 < Rz.N)) = true := by
    rw [List.all_eq_true]; intro e he; exact decide_eq_true (hwf.2.2.2.2.1 e he)
  rw [hall]; simp

/-! ### 5B. Exact Zero-`√3` Integer `CMPGlobal` Compiler (`cmpToGridHeisStruct`, `cmpToGridHeisFlat`) -/

/-- Exact nonzero inter-block coupling triples `(i, j, α)` for `cmp2LocalAlpha` (`p1/p2`: `true = X`, `false = Z`;
    `sgn`: `true = +`, `false = -`). Every `α` is nonzero and `i, j < 4`! -/
def cmpAlphaEntries (p1 p2 sgn : Bool) : List (ℕ × ℕ × ℤ) :=
  match p1, p2, sgn with
  | false, false, true  => [(0, 0, 1), (2, 2, -1)]
  | false, false, false => [(0, 0, 1), (2, 2, 1)]
  | false, true,  true  => [(0, 0, 1), (2, 3, 1), (2, 1, -1)]
  | false, true,  false => [(0, 0, 1), (2, 3, -1), (2, 1, 1)]
  | true,  false, true  => [(0, 0, 1), (3, 2, 1), (1, 2, -1)]
  | true,  false, false => [(0, 0, 1), (3, 2, -1), (1, 2, 1)]
  | true,  true,  true  => [(0, 0, 1), (1, 1, -2), (2, 2, 1)]
  | true,  true,  false => [(0, 0, 35), (1, 1, 5), (2, 2, -3), (3, 3, 5)]

/-- Exact integer amplitude `a_t ≈ P * termAmp t` computed purely with `Nat.sqrt`! -/
def cmpAmpNat (P2 r3_2 : ℕ) (p1 p2 sgn : Bool) (cAbs : ℕ) : ℕ :=
  match p1, p2, sgn with
  | false, false, _     => Nat.sqrt (3 * cAbs * P2)
  | false, true,  _     => Nat.sqrt (cAbs * r3_2)
  | true,  false, _     => Nat.sqrt (cAbs * r3_2)
  | true,  true,  true  => Nat.sqrt (cAbs * P2)
  | true,  true,  false => Nat.sqrt ((cAbs * P2) / 80)

/-- Exact integer 2-local side-effect deltas on `(2*netX_u, aZ_u, bZ_u, 2*netX_v, aZ_v, bZ_v, C_rat, C_irrat)`
    (ALREADY negated so we ADD them to the initial 1-local/const accumulators!). -/
def cmpSideDelta (p1 p2 : Bool) (c : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let cAbsZ : ℤ := (c.natAbs : ℤ)
  let sgn : Bool := decide (0 ≤ c)
  match p1, p2, sgn with
  | false, false, true  => (0, -cAbsZ, 0, 0, -cAbsZ, 0, 320 * cAbsZ, 0)
  | false, false, false => (0, cAbsZ, 0, 0, cAbsZ, 0, 400 * cAbsZ, 0)
  | false, true,  _     => (0, 0, 0, -c, 0, cAbsZ, 0, 11 * cAbsZ)
  | true,  false, _     => (-c, 0, cAbsZ, 0, 0, 0, 0, 11 * cAbsZ)
  | true,  true,  true  => (0, cAbsZ, 0, 0, cAbsZ, 0, 320 * cAbsZ, 0)
  | true,  true,  false => (0, -cAbsZ, 0, 0, -cAbsZ, 0, 1003 * cAbsZ, 0)

/-- Exact integer Stage 6 (`CMPGlobal`) compiler: `RealXZInt → GridHeisInt`!
    Scales `H_sim_rounded` by `K_sc = 480 * P` so ALL weights, constant shift, and thresholds are
    EXACT integers with ZERO `mergeSimpleEdges` and ZERO division! -/
def cmpToGridHeisStruct (Rz : RealXZInt) : GridHeisInt :=
  let N := Rz.N
  let E := Rz.twoLocal.length
  let sum1 := (Rz.oneLocalX.map Int.natAbs).sum + (Rz.oneLocalZ.map Int.natAbs).sum
  let sum2 := (Rz.twoLocal.map fun e => e.2.2.2.2.natAbs).sum
  let B := Rz.constShift.natAbs + sum1 + sum2 + E + N + 2
  let s := 3000000000000000000 * B ^ 3
  let P := 2000 * s * B
  let P2 := P * P
  let r3 := Nat.sqrt (3 * P2)
  let r3_2 := Nat.sqrt (3 * P2 * P2)
  let twoNetX (b : ℕ) : ℤ :=
    2 * Rz.oneLocalX[b]?.getD 0 +
      (Rz.twoLocal.map fun t =>
        let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
        (if t.1 = b then d.1 else 0) + (if t.2.1 = b then d.2.2.2.1 else 0)).sum
  let aZ (b : ℕ) : ℤ :=
    2 * Rz.oneLocalZ[b]?.getD 0 +
      (Rz.twoLocal.map fun t =>
        let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
        (if t.1 = b then d.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.1 else 0)).sum
  let bZ (b : ℕ) : ℤ :=
    (Rz.twoLocal.map fun t =>
      let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
      (if t.1 = b then d.2.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.2.1 else 0)).sum
  let cRat2 := (Rz.twoLocal.map fun t => (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.1).sum
  let cIrrat2 := (Rz.twoLocal.map fun t => (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.2).sum
  let cRatTot : ℤ := 160 * Rz.constShift + cRat2 - 40 * ((List.range N).map aZ).sum
  let cIrratTot : ℤ := cIrrat2 + 2 * ((List.range N).map fun b => twoNetX b - bZ b).sum
  let wBase : ℤ := (480 * P * s * s : ℕ)
  let sites : List Point := (List.range N).flatMap fun b =>
    let p := Rz.sites[b]?.getD (0, 0)
    [(2 * p.1, 2 * p.2), (2 * p.1 + 1, 2 * p.2), (2 * p.1, 2 * p.2 + 1), (2 * p.1 + 1, 2 * p.2 + 1)]
  let intraEdges : List (ℕ × ℕ × ℤ) := (List.range N).flatMap fun b =>
    let w02 : ℤ := wBase - 120 * (P : ℤ) * aZ b + 40 * (r3 : ℤ) * (twoNetX b - 3 * bZ b)
    let w03 : ℤ := wBase + 80 * (r3 : ℤ) * twoNetX b
    [ (4 * b,     4 * b + 1, wBase),
      (4 * b,     4 * b + 2, w02),
      (4 * b,     4 * b + 3, w03),
      (4 * b + 1, 4 * b + 2, wBase),
      (4 * b + 1, 4 * b + 3, wBase),
      (4 * b + 2, 4 * b + 3, wBase) ]
  let interEdges : List (ℕ × ℕ × ℤ) := Rz.twoLocal.flatMap fun t =>
    let a := cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs
    if a = 0 then []
    else (cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e =>
      (4 * t.1 + e.1, 4 * t.2.1 + e.2.1, ((480 * s * a : ℕ) : ℤ) * e.2.2)
  let constShift : ℤ := ((2880 * P * N * s * s : ℕ) : ℤ) + 3 * (P : ℤ) * cRatTot + 60 * (r3 : ℤ) * cIrratTot
  { N := 4 * N
    sites := sites
    edges := intraEdges ++ interEdges
    constShift := constShift
    alpha := ((480 * P : ℕ) : ℤ) * Rz.alpha + ((240 * P : ℕ) : ℤ)
    beta := ((480 * P : ℕ) : ℤ) * Rz.beta - ((240 * P : ℕ) : ℤ) }

/-- Flat `List ℕ → List ℕ` Stage 6 compiler. -/
def cmpToGridHeisFlat (xs : List ℕ) : List ℕ :=
  match natListToRealXZInt? xs with
  | some Rz => gridHeisIntToNatList (cmpToGridHeisStruct Rz)
  | none => []

/-! ### 5C. Geometry, Spectral Soundness & Polynomial Bounds for Stage 6 (`cmpToGridHeisStruct_spec`) -/

lemma nat_sqrt_err_div {x P : ℕ} (hP : 0 < P) :
    0 ≤ Real.sqrt (x : ℝ) / (P : ℝ) - ((Nat.sqrt x : ℕ) : ℝ) / (P : ℝ) ∧
    Real.sqrt (x : ℝ) / (P : ℝ) - ((Nat.sqrt x : ℕ) : ℝ) / (P : ℝ) ≤ 1 / (P : ℝ) := by
  have hP' : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hle : ((Nat.sqrt x : ℕ) : ℝ) ≤ Real.sqrt (x : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have h := Nat.sqrt_le x; exact_mod_cast (by simpa [sq] using h)
  have hlt : Real.sqrt (x : ℝ) < ((Nat.sqrt x + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_lt' (by positivity)]
    have h := Nat.lt_succ_sqrt x; exact_mod_cast (by simpa [sq] using h)
  push_cast at hlt
  constructor
  · rw [← sub_div]; exact div_nonneg (by linarith) hP'.le
  · rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hP'.le

lemma sqrt_sub_le_sqrt_abs {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y ≤ x) :
    Real.sqrt x - Real.sqrt y ≤ Real.sqrt (x - y) := by
  have hnn : 0 ≤ Real.sqrt x - Real.sqrt y := sub_nonneg.mpr (Real.sqrt_le_sqrt hxy)
  have hsq : (Real.sqrt x - Real.sqrt y) ^ 2 ≤ (Real.sqrt (x - y)) ^ 2 := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hxy), sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    have hmul : Real.sqrt y * Real.sqrt y ≤ Real.sqrt x * Real.sqrt y :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hxy) (Real.sqrt_nonneg y)
    rw [Real.mul_self_sqrt hy] at hmul
    linarith
  nlinarith [Real.sqrt_nonneg (x - y)]

lemma cmpAmpNat_approx {P : ℕ} (hP : 0 < P) (p1 p2 sgn : Bool) (cAbs : ℕ) :
    let P2 := P * P
    let r3_2 := Nat.sqrt (3 * P2 * P2)
    let target : ℝ := Real.sqrt ((cAbs : ℝ) / cmp2LocalScale (if p1 then .X else .Z) (if p2 then .X else .Z) sgn)
    |((cmpAmpNat P2 r3_2 p1 p2 sgn cAbs : ℕ) : ℝ) / (P : ℝ) - target| ≤ ((cAbs : ℝ) + 2) / (P : ℝ) := by
  intro P2 r3_2 target
  have hP' : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hP2_pos : (0 : ℝ) < (P2 : ℝ) := by dsimp only [P2]; positivity
  have hr_le : (r3_2 : ℝ) ≤ Real.sqrt 3 * (P : ℝ) ^ 2 := by
    have hsq : (r3_2 : ℝ) ^ 2 ≤ (Real.sqrt 3 * (P : ℝ) ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have h := Nat.sqrt_le (3 * P2 * P2)
      have hR : ((r3_2 * r3_2 : ℕ) : ℝ) ≤ ((3 * P2 * P2 : ℕ) : ℝ) := by exact_mod_cast h
      dsimp only [P2] at hR; push_cast at hR; linarith
    have hnn : 0 ≤ Real.sqrt 3 * (P : ℝ) ^ 2 := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) r3_2, hnn, hsq]
  have hr_gt : Real.sqrt 3 * (P : ℝ) ^ 2 - 1 < (r3_2 : ℝ) := by
    have h := Nat.lt_succ_sqrt (3 * P2 * P2)
    have hR : ((3 * P2 * P2 : ℕ) : ℝ) < (((r3_2 + 1) * (r3_2 + 1) : ℕ) : ℝ) := by exact_mod_cast h
    dsimp only [P2] at hR; push_cast at hR
    have hsq : (Real.sqrt 3 * (P : ℝ) ^ 2) ^ 2 = 3 * ((P : ℝ) * (P : ℝ)) * ((P : ℝ) * (P : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    have hnn : 0 ≤ Real.sqrt 3 * (P : ℝ) ^ 2 := by positivity
    have hsq2 : (Real.sqrt 3 * (P : ℝ) ^ 2) ^ 2 < ((r3_2 : ℝ) + 1) ^ 2 := by rw [hsq, sq]; linarith [hR]
    nlinarith [Nat.cast_nonneg (α := ℝ) r3_2, hnn, hsq2]
  have h_zz : Real.sqrt ((cAbs : ℝ) / (1 / 3 : ℝ)) = Real.sqrt ((3 * cAbs * P2 : ℕ) : ℝ) / (P : ℝ) := by
    dsimp only [P2]; push_cast
    rw [div_div_eq_mul_div, div_one,
        show 3 * (cAbs : ℝ) * ((P : ℝ) * (P : ℝ)) = ((cAbs : ℝ) * 3) * (P : ℝ) ^ 2 by ring]
    conv_rhs => rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hP'.le, mul_div_cancel_right₀ _ hP'.ne']
  have h_zx : Real.sqrt ((cAbs : ℝ) / (1 / Real.sqrt 3)) = Real.sqrt ((cAbs : ℝ) * (Real.sqrt 3 * (P : ℝ) ^ 2)) / (P : ℝ) := by
    rw [div_div_eq_mul_div, div_one,
        show (cAbs : ℝ) * (Real.sqrt 3 * (P : ℝ) ^ 2) = ((cAbs : ℝ) * Real.sqrt 3) * (P : ℝ) ^ 2 by ring]
    conv_rhs => rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hP'.le, mul_div_cancel_right₀ _ hP'.ne']
  have h_zx_bound : |((Nat.sqrt (cAbs * r3_2) : ℕ) : ℝ) / (P : ℝ) - Real.sqrt ((cAbs : ℝ) / (1 / Real.sqrt 3))| ≤ ((cAbs : ℝ) + 2) / (P : ℝ) := by
    have ⟨hlo, hhi⟩ := nat_sqrt_err_div (x := cAbs * r3_2) hP
    have hdiff : Real.sqrt ((cAbs : ℝ) * (Real.sqrt 3 * (P : ℝ) ^ 2)) - Real.sqrt ((cAbs * r3_2 : ℕ) : ℝ) ≤ (cAbs : ℝ) + 1 := by
      push_cast
      have hle : (cAbs : ℝ) * (r3_2 : ℝ) ≤ (cAbs : ℝ) * (Real.sqrt 3 * (P : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hr_le (Nat.cast_nonneg _)
      have h1 := sqrt_sub_le_sqrt_abs (by positivity) (by positivity) hle
      have h2 : (cAbs : ℝ) * (Real.sqrt 3 * (P : ℝ) ^ 2) - (cAbs : ℝ) * (r3_2 : ℝ) ≤ (cAbs : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) cAbs]
      have h3 : Real.sqrt ((cAbs : ℝ) * (Real.sqrt 3 * (P : ℝ) ^ 2) - (cAbs : ℝ) * (r3_2 : ℝ)) ≤ (cAbs : ℝ) + 1 := by
        have hsq : Real.sqrt ((cAbs : ℝ) * (Real.sqrt 3 * (P : ℝ) ^ 2) - (cAbs : ℝ) * (r3_2 : ℝ)) ^ 2 ≤ ((cAbs : ℝ) + 1) ^ 2 := by
          rw [Real.sq_sqrt (sub_nonneg.mpr hle)]; nlinarith [Nat.cast_nonneg (α := ℝ) cAbs]
        nlinarith [Real.sqrt_nonneg ((cAbs : ℝ) * (Real.sqrt 3 * (P : ℝ) ^ 2) - (cAbs : ℝ) * (r3_2 : ℝ)), Nat.cast_nonneg (α := ℝ) cAbs]
      linarith
    have hle_t : Real.sqrt ((cAbs * r3_2 : ℕ) : ℝ) / (P : ℝ) ≤ Real.sqrt ((cAbs : ℝ) / (1 / Real.sqrt 3)) := by
      rw [h_zx]; apply div_le_div_of_nonneg_right _ hP'.le
      apply Real.sqrt_le_sqrt; push_cast; exact mul_le_mul_of_nonneg_left hr_le (Nat.cast_nonneg _)
    have hsub_t : Real.sqrt ((cAbs : ℝ) / (1 / Real.sqrt 3)) - Real.sqrt ((cAbs * r3_2 : ℕ) : ℝ) / (P : ℝ) ≤ ((cAbs : ℝ) + 1) / (P : ℝ) := by
      rw [h_zx, ← sub_div]; exact div_le_div_of_nonneg_right hdiff hP'.le
    rw [abs_le]
    have hsum_div : ((cAbs : ℝ) + 1) / (P : ℝ) + 1 / (P : ℝ) = ((cAbs : ℝ) + 2) / (P : ℝ) := by ring
    constructor <;> linarith [div_nonneg (by positivity : (0 : ℝ) ≤ (cAbs : ℝ) + 2) hP'.le]
  cases p1 <;> cases p2 <;> cases sgn
  · -- ZZ, -
    have ht : target = Real.sqrt ((3 * cAbs * P2 : ℕ) : ℝ) / (P : ℝ) := by
      dsimp only [target]; simp only [Bool.false_eq_true, ↓reduceIte, cmp2LocalScale]; exact h_zz
    have ⟨hlo, hhi⟩ := nat_sqrt_err_div (x := 3 * cAbs * P2) hP
    rw [abs_le]; dsimp only [cmpAmpNat]; rw [ht]
    have h1 : 1 / (P : ℝ) ≤ ((cAbs : ℝ) + 2) / (P : ℝ) := div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) cAbs]) hP'.le
    constructor <;> linarith
  · -- ZZ, +
    have ht : target = Real.sqrt ((3 * cAbs * P2 : ℕ) : ℝ) / (P : ℝ) := by
      dsimp only [target]; simp only [Bool.false_eq_true, ↓reduceIte, cmp2LocalScale]; exact h_zz
    have ⟨hlo, hhi⟩ := nat_sqrt_err_div (x := 3 * cAbs * P2) hP
    rw [abs_le]; dsimp only [cmpAmpNat]; rw [ht]
    have h1 : 1 / (P : ℝ) ≤ ((cAbs : ℝ) + 2) / (P : ℝ) := div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) cAbs]) hP'.le
    constructor <;> linarith
  · -- ZX, -
    dsimp only [cmpAmpNat, target]; simp only [Bool.false_eq_true, ↓reduceIte, cmp2LocalScale]; exact h_zx_bound
  · -- ZX, +
    dsimp only [cmpAmpNat, target]; simp only [Bool.false_eq_true, ↓reduceIte, cmp2LocalScale]; exact h_zx_bound
  · -- XZ, -
    dsimp only [cmpAmpNat, target]; simp only [Bool.false_eq_true, ↓reduceIte, cmp2LocalScale]; exact h_zx_bound
  · -- XZ, +
    dsimp only [cmpAmpNat, target]; simp only [Bool.false_eq_true, ↓reduceIte, cmp2LocalScale]; exact h_zx_bound
  · -- XX, -
    have hq_le : (((cAbs * P2) / 80 : ℕ) : ℝ) ≤ (cAbs : ℝ) * (P : ℝ) ^ 2 / 80 := by
      have h := Nat.div_mul_le_self (cAbs * P2) 80
      have hR : ((((cAbs * P2) / 80 * 80 : ℕ) : ℝ)) ≤ ((cAbs * P2 : ℕ) : ℝ) := by exact_mod_cast h
      dsimp only [P2] at hR; push_cast at hR; linarith
    have hq_gt : (cAbs : ℝ) * (P : ℝ) ^ 2 / 80 - 1 < (((cAbs * P2) / 80 : ℕ) : ℝ) := by
      have h1 : cAbs * P2 < ((cAbs * P2) / 80 + 1) * 80 := by omega
      have hR : ((cAbs * P2 : ℕ) : ℝ) < ((((cAbs * P2) / 80 + 1) * 80 : ℕ) : ℝ) := by exact_mod_cast h1
      dsimp only [P2] at hR; push_cast at hR; linarith
    have ht : target = Real.sqrt ((cAbs : ℝ) * (P : ℝ) ^ 2 / 80) / (P : ℝ) := by
      dsimp only [target]; simp only [↓reduceIte, cmp2LocalScale]
      rw [show (cAbs : ℝ) * (P : ℝ) ^ 2 / 80 = ((cAbs : ℝ) / 80) * (P : ℝ) ^ 2 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hP'.le, mul_div_cancel_right₀ _ hP'.ne']
    have ⟨hlo, hhi⟩ := nat_sqrt_err_div (x := (cAbs * P2) / 80) hP
    have hdiff : Real.sqrt ((cAbs : ℝ) * (P : ℝ) ^ 2 / 80) - Real.sqrt (((cAbs * P2) / 80 : ℕ) : ℝ) ≤ 1 := by
      have h1 := sqrt_sub_le_sqrt_abs (by positivity) (by positivity) hq_le
      have h2 : Real.sqrt ((cAbs : ℝ) * (P : ℝ) ^ 2 / 80 - (((cAbs * P2) / 80 : ℕ) : ℝ)) ≤ Real.sqrt 1 :=
        Real.sqrt_le_sqrt (by linarith)
      simp only [Real.sqrt_one] at h2; linarith
    have hle_t : Real.sqrt (((cAbs * P2) / 80 : ℕ) : ℝ) / (P : ℝ) ≤ target := by
      rw [ht]; exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hq_le) hP'.le
    have hsub_t : target - Real.sqrt (((cAbs * P2) / 80 : ℕ) : ℝ) / (P : ℝ) ≤ 1 / (P : ℝ) := by
      rw [ht, ← sub_div]; exact div_le_div_of_nonneg_right hdiff hP'.le
    dsimp only [cmpAmpNat]; rw [abs_le]
    have h2 : 2 / (P : ℝ) ≤ ((cAbs : ℝ) + 2) / (P : ℝ) := div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) cAbs]) hP'.le
    have hsum2 : 1 / (P : ℝ) + 1 / (P : ℝ) = 2 / (P : ℝ) := by ring
    constructor <;> linarith [div_nonneg (by positivity : (0 : ℝ) ≤ (cAbs : ℝ) + 2) hP'.le]
  · -- XX, +
    have ht : target = Real.sqrt ((cAbs * P2 : ℕ) : ℝ) / (P : ℝ) := by
      dsimp only [target, P2]; simp only [↓reduceIte, cmp2LocalScale]; push_cast
      rw [div_one, show (cAbs : ℝ) * ((P : ℝ) * (P : ℝ)) = (cAbs : ℝ) * (P : ℝ) ^ 2 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hP'.le, mul_div_cancel_right₀ _ hP'.ne']
    have ⟨hlo, hhi⟩ := nat_sqrt_err_div (x := cAbs * P2) hP
    rw [abs_le]; dsimp only [cmpAmpNat]; rw [ht]
    have h1 : 1 / (P : ℝ) ≤ ((cAbs : ℝ) + 2) / (P : ℝ) := div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) cAbs]) hP'.le
    constructor <;> linarith

lemma cmpSideDelta_spec (p1 p2 : Bool) (c : ℤ) :
    let P1 : PauliXZ := if p1 then .X else .Z;
    let P2 : PauliXZ := if p2 then .X else .Z;
    let sgn : Bool := decide (0 ≤ c);
    let amp2 : ℝ := |(c : ℝ)| / cmp2LocalScale P1 P2 sgn;
    let se := cmp2LocalSideEffect P1 P2 sgn;
    let d := cmpSideDelta p1 p2 c;
    (-(amp2 * se.1) = (d.1 : ℝ) / 2 ∧
     -(amp2 * se.2.1) = (d.2.1 : ℝ) / 2 + (d.2.2.1 : ℝ) * Real.sqrt 3 / 2 ∧
     -(amp2 * se.2.2.1) = (d.2.2.2.1 : ℝ) / 2 ∧
     -(amp2 * se.2.2.2.1) = (d.2.2.2.2.1 : ℝ) / 2 + (d.2.2.2.2.2.1 : ℝ) * Real.sqrt 3 / 2 ∧
     -(amp2 * se.2.2.2.2) = (d.2.2.2.2.2.2.1 : ℝ) / 160 + (d.2.2.2.2.2.2.2 : ℝ) * Real.sqrt 3 / 8) := by
  have habs : |(c : ℝ)| = ((c.natAbs : ℕ) : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hsq3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hc_sgn : (if decide (0 ≤ c) then ((c.natAbs : ℕ) : ℝ) else -((c.natAbs : ℕ) : ℝ)) = (c : ℝ) := by
    by_cases hc : 0 ≤ c
    · simp only [decide_eq_true hc, ↓reduceIte]
      have h : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc
      rw [← Int.cast_natCast, h]
    · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      have h : (c.natAbs : ℤ) = -c := by omega
      rw [← Int.cast_natCast, h, Int.cast_neg, neg_neg]
  cases p1 <;> cases p2 <;> by_cases hc : 0 ≤ c
  all_goals
    have hc_eq : (if decide (0 ≤ c) then ((c.natAbs : ℕ) : ℝ) else -((c.natAbs : ℕ) : ℝ)) = (c : ℝ) := hc_sgn
    simp only [decide_eq_true, decide_eq_false, hc, not_false_eq_true, not_true_eq_false, ↓reduceIte, Bool.false_eq_true] at hc_eq
    dsimp only
    simp only [cmpSideDelta, decide_eq_true, decide_eq_false, hc, not_false_eq_true, not_true_eq_false, ↓reduceIte,
      Bool.false_eq_true, cmp2LocalScale, cmp2LocalSideEffect, habs]
    push_cast
    simp only [habs]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (field_simp [hsq3]; ring_nf; (try simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3), Int.cast_natCast]); try linarith [hc_eq])

lemma cmpAlphaEntries_sum_eq {N : ℕ} (u v : Fin N) (huv : u < v) (p1 p2 sgn : Bool) (w : ℝ) :
    ((cmpAlphaEntries p1 p2 sgn).attach.map fun ⟨e, he⟩ =>
      ((w * (e.2.2 : ℝ) : ℝ) : ℂ) •
        heisenberg (4 * N) ⟨4 * u.val + e.1, by
            cases p1 <;> cases p2 <;> cases sgn <;>
              simp only [cmpAlphaEntries, List.mem_cons, List.not_mem_nil, or_false] at he <;>
              rcases he with rfl | rfl | rfl | rfl <;> (dsimp only; omega)⟩
          ⟨4 * v.val + e.2.1, by
            cases p1 <;> cases p2 <;> cases sgn <;>
              simp only [cmpAlphaEntries, List.mem_cons, List.not_mem_nil, or_false] at he <;>
              rcases he with rfl | rfl | rfl | rfl <;> (dsimp only; omega)⟩).sum =
    (w : ℂ) • ∑ i : Fin 4, ∑ j : Fin 4,
      (cmp2LocalAlpha (if p1 then .X else .Z) (if p2 then .X else .Z) sgn i j : ℂ) •
        heisenberg (4 * N) (blockEmb 4 N u i) (blockEmb 4 N v j) := by
  set H : Fin 4 → Fin 4 → Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ :=
    fun i j => heisenberg (4 * N) (blockEmb 4 N u i) (blockEmb 4 N v j) with hH_def
  have hbe0 : ∀ (b : Fin N) (h : 4 * b.val < 4 * N), (⟨4 * b.val, h⟩ : Fin (4 * N)) = blockEmb 4 N b 0 := fun _ _ => Fin.ext (by simp [blockEmb])
  have hbe1 : ∀ (b : Fin N) (h : 4 * b.val + 1 < 4 * N), (⟨4 * b.val + 1, h⟩ : Fin (4 * N)) = blockEmb 4 N b 1 := fun _ _ => Fin.ext rfl
  have hbe2 : ∀ (b : Fin N) (h : 4 * b.val + 2 < 4 * N), (⟨4 * b.val + 2, h⟩ : Fin (4 * N)) = blockEmb 4 N b 2 := fun _ _ => Fin.ext rfl
  have hbe3 : ∀ (b : Fin N) (h : 4 * b.val + 3 < 4 * N), (⟨4 * b.val + 3, h⟩ : Fin (4 * N)) = blockEmb 4 N b 3 := fun _ _ => Fin.ext rfl
  have hH_rw : ∀ i j, heisenberg (4 * N) (blockEmb 4 N u i) (blockEmb 4 N v j) = H i j := fun _ _ => rfl
  clear_value H
  cases p1 <;> cases p2 <;> cases sgn
  all_goals
    simp only [cmpAlphaEntries, List.attach_cons, List.attach_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Fin.sum_univ_four, Bool.false_eq_true, ↓reduceIte,
      cmp2LocalAlpha, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      Complex.ofReal_zero, zero_smul, zero_add, add_zero, smul_add,
      hbe0, hbe1, hbe2, hbe3, hH_rw, Complex.ofReal_mul, smul_smul,
      Int.cast_one, Int.cast_neg, Int.cast_ofNat, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_ofNat,
      mul_one, mul_neg, neg_mul, one_mul]
    try abel

set_option maxHeartbeats 400000 in
/-- Structural & geometric soundness of Stage 6 (`cmpToGridHeisStruct`). -/
theorem cmpToGridHeisStruct_geom (R : ℕ) (Rz : RealXZInt) (hwf : Rz.WellFormed)
    (hrad : ∀ e ∈ (Rz.toRealXZHam hwf).twoLocal,
      |(Rz.posFn hwf e.u).1 - (Rz.posFn hwf e.v).1| ≤ (R : ℤ) ∧
      |(Rz.posFn hwf e.u).2 - (Rz.posFn hwf e.v).2| ≤ (R : ℤ)) :
    let G := cmpToGridHeisStruct Rz
    ∃ hwf' : G.WellFormed,
      G.N = 4 * Rz.N ∧
      G.edges.length ≤ 6 * Rz.N + 4 * Rz.twoLocal.length ∧
      (∀ e (he : e ∈ G.edges),
        |(G.sites[e.1]'(by have := hwf'.2.2.1 e he; rw [hwf'.1]; omega)).1 -
          (G.sites[e.2.1]'(by have := hwf'.2.2.1 e he; rw [hwf'.1]; omega)).1| ≤ ((2 * R + 1 : ℕ) : ℤ) ∧
        |(G.sites[e.1]'(by have := hwf'.2.2.1 e he; rw [hwf'.1]; omega)).2 -
          (G.sites[e.2.1]'(by have := hwf'.2.2.1 e he; rw [hwf'.1]; omega)).2| ≤ ((2 * R + 1 : ℕ) : ℤ)) := by
  intro G
  set N := Rz.N
  set E := Rz.twoLocal.length
  set sum1 := (Rz.oneLocalX.map Int.natAbs).sum + (Rz.oneLocalZ.map Int.natAbs).sum
  set sum2 := (Rz.twoLocal.map fun e => e.2.2.2.2.natAbs).sum
  set B := Rz.constShift.natAbs + sum1 + sum2 + E + N + 2
  set s := 3000000000000000000 * B ^ 3
  set P := 2000 * s * B
  set P2 := P * P
  set r3 := Nat.sqrt (3 * P2)
  set r3_2 := Nat.sqrt (3 * P2 * P2)
  have hB_ge2 : 2 ≤ B := by dsimp only [B]; omega
  have hs_ge : 3000000000000000000 * B ≤ s := by
    dsimp only [s]
    have h1 : B ≤ B ^ 3 := by
      calc B = B * 1 * 1 := by ring
        _ ≤ B * B * B := Nat.mul_le_mul (Nat.mul_le_mul_left B (by omega)) (by omega)
        _ = B ^ 3 := by ring
    exact Nat.mul_le_mul_left _ h1
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  -- 1. `G.sites.length = 4 * N` and `G.sites[4*b + i] = (2*p.1 + i%2, 2*p.2 + i/2)`:
  have hsites_len : G.sites.length = 4 * N := by
    have hgen : ∀ (n : ℕ) (f : ℕ → List Point), (∀ b, (f b).length = 4) → ((List.range n).flatMap f).length = 4 * n := by
      intro n f hf; induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih, hf n]; omega
    exact hgen N _ (fun _ => rfl)
  have hsites_get : ∀ (b i : ℕ) (hb : b < N) (hi : i < 4),
      G.sites[4 * b + i]'(by rw [hsites_len]; omega) =
        let p := Rz.sites[b]'(by rw [hwf.1]; exact hb)
        (2 * p.1 + (i % 2 : ℕ), 2 * p.2 + (i / 2 : ℕ)) := by
    have hlen_f : ∀ (f : ℕ → List Point) (_hf : ∀ b, (f b).length = 4) (n : ℕ),
        ((List.range n).flatMap f).length = 4 * n := fun f hf n => by
      induction n with
      | zero => simp
      | succ m ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih, hf m]; omega
    have hgen : ∀ (f : ℕ → List Point) (hf : ∀ b, (f b).length = 4) (n b i : ℕ) (hb : b < n) (hi : i < 4),
        ((List.range n).flatMap f)[4 * b + i]'(by rw [hlen_f f hf n]; omega) = (f b)[i]'(by rw [hf b]; exact hi) := by
      intro f hf n; induction n with
      | zero => intro _ _ hb; omega
      | succ m ih =>
        intro b i hb hi
        have hl := hlen_f f hf m
        have heq : (List.range (m + 1)).flatMap f = (List.range m).flatMap f ++ f m := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hlt_cat : 4 * b + i < ((List.range m).flatMap f ++ f m).length := by
          rw [List.length_append, hl, hf m]; omega
        rw [List.getElem_of_eq heq (by rw [heq]; exact hlt_cat)]
        by_cases hbm : b < m
        · rw [List.getElem_append_left (by rw [hl]; omega)]; exact ih b i hbm hi
        · have hbe : b = m := by omega
          subst hbe; rw [List.getElem_append_right (by rw [hl]; omega)]
          congr 1; rw [hl]; omega
    intro b i hb hi
    let fSite : ℕ → List Point := fun b =>
      let p := Rz.sites[b]?.getD (0, 0)
      [(2 * p.1, 2 * p.2), (2 * p.1 + 1, 2 * p.2), (2 * p.1, 2 * p.2 + 1), (2 * p.1 + 1, 2 * p.2 + 1)]
    have h1 := hgen fSite (fun _ => rfl) N b i hb hi
    have hget_r : Rz.sites[b]?.getD (0, 0) = Rz.sites[b]'(by rw [hwf.1]; exact hb) := by
      rw [List.getElem?_eq_getElem (by rw [hwf.1]; exact hb)]; rfl
    have hfl : ((List.range N).flatMap fSite).length = 4 * N := hsites_len
    change ((List.range N).flatMap fSite)[4 * b + i]'(by rw [hfl]; omega) = _
    rw [h1]
    dsimp only [fSite]
    rw [hget_r]
    interval_cases i <;> simp
  have hsites_nd : G.sites.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro x y hxy
    dsimp only at hxy
    have hx : x.val < 4 * N := by rw [← hsites_len]; exact x.isLt
    have hy : y.val < 4 * N := by rw [← hsites_len]; exact y.isLt
    have hx_eq : x.val = 4 * (x.val / 4) + x.val % 4 := (Nat.div_add_mod x.val 4).symm
    have hy_eq : y.val = 4 * (y.val / 4) + y.val % 4 := (Nat.div_add_mod y.val 4).symm
    have hpx := hsites_get (x.val / 4) (x.val % 4) (by omega) (Nat.mod_lt _ (by decide))
    have hpy := hsites_get (y.val / 4) (y.val % 4) (by omega) (Nat.mod_lt _ (by decide))
    have hlt_x : 4 * (x.val / 4) + x.val % 4 < G.sites.length := by omega
    have hlt_y : 4 * (y.val / 4) + y.val % 4 < G.sites.length := by omega
    have hget_x : G.sites[x.val]'x.isLt = G.sites[4 * (x.val / 4) + x.val % 4]'hlt_x := by congr 1
    have hget_y : G.sites[y.val]'y.isLt = G.sites[4 * (y.val / 4) + y.val % 4]'hlt_y := by congr 1
    rw [hget_x, hget_y, hpx, hpy] at hxy
    simp only [Prod.mk.injEq] at hxy
    have hmx : x.val % 4 % 2 = y.val % 4 % 2 ∧ x.val % 4 / 2 = y.val % 4 / 2 := by
      have : x.val % 4 < 4 := Nat.mod_lt _ (by decide)
      have : y.val % 4 < 4 := Nat.mod_lt _ (by decide)
      constructor <;> omega
    have hmod_eq : x.val % 4 = y.val % 4 := by omega
    have hp_eq : Rz.sites[x.val / 4]'(by rw [hwf.1]; omega) = Rz.sites[y.val / 4]'(by rw [hwf.1]; omega) := by
      ext <;> omega
    have hdiv_eq : x.val / 4 = y.val / 4 := (List.Nodup.getElem_inj_iff hwf.2.1).mp hp_eq
    exact Fin.ext (by omega)
  -- 2. Bound intra-block edge weights strictly positive (`≠ 0`):
  have h1_le_sum1 : ∀ b < N, (Rz.oneLocalX[b]?.getD 0).natAbs ≤ sum1 ∧ (Rz.oneLocalZ[b]?.getD 0).natAbs ≤ sum1 := fun b hb => by
    have hgetX : Rz.oneLocalX[b]?.getD 0 = Rz.oneLocalX[b]'(by rw [hwf.2.2.1]; exact hb) := by
      rw [List.getElem?_eq_getElem (by rw [hwf.2.2.1]; exact hb)]; rfl
    have hgetZ : Rz.oneLocalZ[b]?.getD 0 = Rz.oneLocalZ[b]'(by rw [hwf.2.2.2.1]; exact hb) := by
      rw [List.getElem?_eq_getElem (by rw [hwf.2.2.2.1]; exact hb)]; rfl
    have hleX : (Rz.oneLocalX[b]'(by rw [hwf.2.2.1]; exact hb)).natAbs ≤ (Rz.oneLocalX.map Int.natAbs).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
    have hleZ : (Rz.oneLocalZ[b]'(by rw [hwf.2.2.2.1]; exact hb)).natAbs ≤ (Rz.oneLocalZ.map Int.natAbs).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)
    rw [hgetX, hgetZ]; dsimp only [sum1]; omega
  have hside_le : ∀ (f : (ℕ × ℕ × Bool × Bool × ℤ) → ℤ),
      (∀ t, (f t).natAbs ≤ 2 * t.2.2.2.2.natAbs) →
      ((Rz.twoLocal.map f).sum).natAbs ≤ 2 * sum2 := fun f hf => by
    have hgen : ∀ l : List (ℕ × ℕ × Bool × Bool × ℤ), ((l.map f).sum).natAbs ≤ 2 * (l.map fun t => t.2.2.2.2.natAbs).sum := by
      intro l; induction l with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := Int.natAbs_add_le (f hd) (tl.map f).sum
        have h2 := hf hd; omega
    exact hgen Rz.twoLocal
  have hr3_le : r3 ≤ 2 * P := by
    have hsq : r3 * r3 ≤ (2 * P) * (2 * P) := le_trans (Nat.sqrt_le _) (by dsimp only [P2]; nlinarith)
    nlinarith
  have hside_comp_le : ∀ (p1 p2 : Bool) (c : ℤ),
      let d := cmpSideDelta p1 p2 c
      d.1.natAbs ≤ c.natAbs ∧ d.2.1.natAbs ≤ c.natAbs ∧ d.2.2.1.natAbs ≤ c.natAbs ∧
      d.2.2.2.1.natAbs ≤ c.natAbs ∧ d.2.2.2.2.1.natAbs ≤ c.natAbs ∧ d.2.2.2.2.2.1.natAbs ≤ c.natAbs := by
    intro p1 p2 c
    cases p1 <;> cases p2 <;> cases h : decide (0 ≤ c) <;>
      simp [cmpSideDelta, h, Int.natAbs_neg, Int.natAbs_abs]
  have htwoNetX_le : ∀ b < N,
      (2 * Rz.oneLocalX[b]?.getD 0 +
        (Rz.twoLocal.map fun t =>
          let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
          (if t.1 = b then d.1 else 0) + (if t.2.1 = b then d.2.2.2.1 else 0)).sum).natAbs ≤ 2 * B := fun b hb => by
    have h1 := (h1_le_sum1 b hb).1
    have h2 := hside_le (fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
      (if t.1 = b then d.1 else 0) + (if t.2.1 = b then d.2.2.2.1 else 0)) (fun t => by
        dsimp only
        have hc := hside_comp_le t.2.2.1 t.2.2.2.1 t.2.2.2.2
        have ha := Int.natAbs_add_le
          (if t.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).1 else 0)
          (if t.2.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.1 else 0)
        have hL : (if t.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).1 else 0).natAbs ≤ t.2.2.2.2.natAbs := by
          split_ifs; exact hc.1; simp
        have hR : (if t.2.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.1 else 0).natAbs ≤ t.2.2.2.2.natAbs := by
          split_ifs; exact hc.2.2.2.1; simp
        omega)
    have h3 := Int.natAbs_add_le (2 * Rz.oneLocalX[b]?.getD 0)
      (Rz.twoLocal.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
        (if t.1 = b then d.1 else 0) + (if t.2.1 = b then d.2.2.2.1 else 0)).sum
    rw [Int.natAbs_mul] at h3; change _ ≤ 2 * _ + _ at h3; dsimp only at h2 h3 ⊢; dsimp only [B]; omega
  have haZ_le : ∀ b < N,
      (2 * Rz.oneLocalZ[b]?.getD 0 +
        (Rz.twoLocal.map fun t =>
          let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
          (if t.1 = b then d.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.1 else 0)).sum).natAbs ≤ 2 * B := fun b hb => by
    have h1 := (h1_le_sum1 b hb).2
    have h2 := hside_le (fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
      (if t.1 = b then d.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.1 else 0)) (fun t => by
        dsimp only
        have hc := hside_comp_le t.2.2.1 t.2.2.2.1 t.2.2.2.2
        have ha := Int.natAbs_add_le
          (if t.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.1 else 0)
          (if t.2.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.1 else 0)
        have hL : (if t.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.1 else 0).natAbs ≤ t.2.2.2.2.natAbs := by
          split_ifs; exact hc.2.1; simp
        have hR : (if t.2.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.1 else 0).natAbs ≤ t.2.2.2.2.natAbs := by
          split_ifs; exact hc.2.2.2.2.1; simp
        omega)
    have h3 := Int.natAbs_add_le (2 * Rz.oneLocalZ[b]?.getD 0)
      (Rz.twoLocal.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
        (if t.1 = b then d.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.1 else 0)).sum
    rw [Int.natAbs_mul] at h3; change _ ≤ 2 * _ + _ at h3; dsimp only at h2 h3 ⊢; dsimp only [B]; omega
  have hbZ_le : ∀ b < N,
      ((Rz.twoLocal.map fun t =>
        let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
        (if t.1 = b then d.2.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.2.1 else 0)).sum).natAbs ≤ 2 * B := fun b _ => by
    have h2 := hside_le (fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
      (if t.1 = b then d.2.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.2.1 else 0)) (fun t => by
        dsimp only
        have hc := hside_comp_le t.2.2.1 t.2.2.2.1 t.2.2.2.2
        have ha := Int.natAbs_add_le
          (if t.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.1 else 0)
          (if t.2.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.1 else 0)
        have hL : (if t.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.1 else 0).natAbs ≤ t.2.2.2.2.natAbs := by
          split_ifs; exact hc.2.2.1; simp
        have hR : (if t.2.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.1 else 0).natAbs ≤ t.2.2.2.2.natAbs := by
          split_ifs; exact hc.2.2.2.2.2; simp
        omega)
    exact le_trans h2 (by dsimp only [B]; omega)
  -- 3. Edge canonicality, nonzeroness, nodup, count, and radius!
  have hedges_eq : G.edges =
      ((List.range N).flatMap fun b =>
        let tx : ℤ := 2 * Rz.oneLocalX[b]?.getD 0 + (Rz.twoLocal.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2; (if t.1 = b then d.1 else 0) + (if t.2.1 = b then d.2.2.2.1 else 0)).sum
        let az : ℤ := 2 * Rz.oneLocalZ[b]?.getD 0 + (Rz.twoLocal.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2; (if t.1 = b then d.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.1 else 0)).sum
        let bz : ℤ := (Rz.twoLocal.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2; (if t.1 = b then d.2.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.2.1 else 0)).sum
        let wBase : ℤ := (480 * P * s * s : ℕ)
        let w02 : ℤ := wBase - 120 * (P : ℤ) * az + 40 * (r3 : ℤ) * (tx - 3 * bz)
        let w03 : ℤ := wBase + 80 * (r3 : ℤ) * tx
        [(4 * b, 4 * b + 1, wBase), (4 * b, 4 * b + 2, w02), (4 * b, 4 * b + 3, w03),
         (4 * b + 1, 4 * b + 2, wBase), (4 * b + 1, 4 * b + 3, wBase), (4 * b + 2, 4 * b + 3, wBase)]) ++
      (Rz.twoLocal.flatMap fun t =>
        let a := cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs
        if a = 0 then []
        else (cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun ep =>
          (4 * t.1 + ep.1, 4 * t.2.1 + ep.2.1, ((480 * s * a : ℕ) : ℤ) * ep.2.2)) := rfl
  have hedges_prop : ∀ e ∈ G.edges, e.1 < e.2.1 ∧ e.2.1 < 4 * N ∧ e.2.2 ≠ 0 := by
    intro e he
    rw [hedges_eq] at he
    rcases List.mem_append.mp he with hintra | hinter
    · rcases List.mem_flatMap.mp hintra with ⟨b, hb, heb⟩
      rw [List.mem_range] at hb
      have hwBase_pos : (0 : ℤ) < ((480 * P * s * s : ℕ) : ℤ) := by exact_mod_cast (by positivity : 0 < 480 * P * s * s)
      have hs2_big : 100 * B < s * s := by nlinarith only [hs_ge, hB_ge2]
      have hP_s2_big : 2000 * P * B < 480 * P * s * s := by nlinarith only [hs2_big, hP_pos]
      have hmul_c : ∀ (c1 c2 p b' : ℕ), c1 * p * (c2 * b') = (c1 * c2) * p * b' := fun _ _ _ _ => by ring
      have hnz_w02 : ∀ (p s' r3' b' : ℕ) (tx az bz : ℤ),
          2000 * p * b' < 480 * p * s' * s' → r3' ≤ 2 * p →
          tx.natAbs ≤ 2 * b' → az.natAbs ≤ 2 * b' → bz.natAbs ≤ 2 * b' →
          ((480 * p * s' * s' : ℕ) : ℤ) - 120 * (p : ℤ) * az + 40 * (r3' : ℤ) * (tx - 3 * bz) ≠ 0 := by
        intro p s' r3' b' tx az bz hbig hr3 htx haz hbz
        have h1 : (120 * (p : ℤ) * az).natAbs ≤ 240 * p * b' := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
          change 120 * p * az.natAbs ≤ 240 * p * b'
          calc 120 * p * az.natAbs ≤ 120 * p * (2 * b') := Nat.mul_le_mul_left _ haz
            _ = 240 * p * b' := by ring
        have h2 : (40 * (r3' : ℤ) * (tx - 3 * bz)).natAbs ≤ 640 * p * b' := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
          change 40 * r3' * (tx - 3 * bz).natAbs ≤ 640 * p * b'
          have hsub := Int.natAbs_sub_le tx (3 * bz)
          rw [Int.natAbs_mul] at hsub
          change (tx - 3 * bz).natAbs ≤ tx.natAbs + 3 * bz.natAbs at hsub
          calc 40 * r3' * (tx - 3 * bz).natAbs ≤ (80 * p) * (8 * b') := Nat.mul_le_mul (by omega) (by omega)
            _ = 640 * p * b' := by ring
        have hle : 240 * p * b' + 640 * p * b' ≤ 2000 * p * b' := by
          rw [mul_assoc 240, mul_assoc 640, mul_assoc 2000]; omega
        omega
      have hnz_w03 : ∀ (p s' r3' b' : ℕ) (tx : ℤ),
          2000 * p * b' < 480 * p * s' * s' → r3' ≤ 2 * p → tx.natAbs ≤ 2 * b' →
          ((480 * p * s' * s' : ℕ) : ℤ) + 80 * (r3' : ℤ) * tx ≠ 0 := by
        intro p s' r3' b' tx hbig hr3 htx
        have h1 : (80 * (r3' : ℤ) * tx).natAbs ≤ 320 * p * b' := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
          change 80 * r3' * tx.natAbs ≤ 320 * p * b'
          calc 80 * r3' * tx.natAbs ≤ (160 * p) * (2 * b') := Nat.mul_le_mul (by omega) htx
            _ = 320 * p * b' := by ring
        have hle : 320 * p * b' ≤ 2000 * p * b' := by rw [mul_assoc 320, mul_assoc 2000]; omega
        omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heb
      rcases heb with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by dsimp only; omega, by dsimp only; omega, ne_of_gt hwBase_pos⟩
      · exact ⟨by dsimp only; omega, by dsimp only; omega, hnz_w02 P s r3 B _ _ _ hP_s2_big hr3_le (htwoNetX_le b hb) (haZ_le b hb) (hbZ_le b hb)⟩
      · exact ⟨by dsimp only; omega, by dsimp only; omega, hnz_w03 P s r3 B _ hP_s2_big hr3_le (htwoNetX_le b hb)⟩
      · exact ⟨by dsimp only; omega, by dsimp only; omega, ne_of_gt hwBase_pos⟩
      · exact ⟨by dsimp only; omega, by dsimp only; omega, ne_of_gt hwBase_pos⟩
      · exact ⟨by dsimp only; omega, by dsimp only; omega, ne_of_gt hwBase_pos⟩
    · rcases List.mem_flatMap.mp hinter with ⟨t, ht, het⟩
      have ht_bd := hwf.2.2.2.2.1 t ht
      dsimp only at het
      split_ifs at het with ha0
      · simp at het
      · rcases List.mem_map.mp het with ⟨ep, hep, rfl⟩
        have hep_prop : ep.1 < 4 ∧ ep.2.1 < 4 ∧ ep.2.2 ≠ 0 := by
          cases h1 : t.2.2.1 <;> cases h2 : t.2.2.2.1 <;> cases h3 : decide (0 ≤ t.2.2.2.2) <;>
            (rw [h1, h2, h3] at hep;
             simp only [cmpAlphaEntries, List.mem_cons, List.not_mem_nil, or_false] at hep;
             rcases hep with rfl | rfl | rfl | rfl <;> decide)
        refine ⟨by dsimp only; omega, by dsimp only; omega, mul_ne_zero ?_ hep_prop.2.2⟩
        exact Int.natCast_ne_zero.mpr (by positivity)
  have hedges_nd : (G.edges.map fun e => (e.1, e.2.1)).Nodup := by
    rw [hedges_eq]
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · -- Intra-block pairs nodup: `(4b+i, 4b+j)` has `u/4 = b = v/4` and distinct `(i, j)`!
      rw [List.map_flatMap]
      have hgen : ∀ l : List ℕ, l.Nodup →
          (l.flatMap fun b => [(4 * b, 4 * b + 1), (4 * b, 4 * b + 2), (4 * b, 4 * b + 3),
            (4 * b + 1, 4 * b + 2), (4 * b + 1, 4 * b + 3), (4 * b + 2, 4 * b + 3)]).Nodup := by
        intro l hl; induction l with
        | nil => simp
        | cons b tl ih =>
          rcases List.nodup_cons.mp hl with ⟨hb_not, htl⟩
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true, true_and]; refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩, ih htl, ?_⟩
          intro p hp q hq heq; subst heq
          rcases List.mem_flatMap.mp hq with ⟨b', hb', hp'⟩
          have hb_p : p.1 / 4 = b := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
          have hb'_p : p.1 / 4 = b' := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'; rcases hp' with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
          exact hb_not (by rw [← hb_p, hb'_p]; exact hb')
      simpa only [List.map_cons, List.map_nil] using hgen (List.range N) List.nodup_range
    · -- Inter-block pairs nodup (from `hwf.2.2.2.2.2 : (Rz.twoLocal.map (u, v)).Nodup`):
      rw [List.map_flatMap]
      have hgen : ∀ l : List (ℕ × ℕ × Bool × Bool × ℤ), (l.map fun t => (t.1, t.2.1)).Nodup →
          (l.flatMap fun t =>
            (if cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs = 0 then []
             else (cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e =>
               (4 * t.1 + e.1, 4 * t.2.1 + e.2.1, ((480 * s * cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs : ℕ) : ℤ) * e.2.2)).map
              fun e => (e.1, e.2.1)).Nodup := by
        intro l hl; induction l with
        | nil => simp
        | cons t tl ih =>
          rcases List.nodup_cons.mp hl with ⟨ht_not, htl⟩
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨?_, ih htl, ?_⟩
          · split_ifs
            · simp
            · rw [List.map_map]
              have hnd_e : ((cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e => (e.1, e.2.1)).Nodup := by
                cases t.2.2.1 <;> cases t.2.2.2.1 <;> cases decide (0 ≤ t.2.2.2.2) <;> decide
              have hbound_e : ∀ e ∈ cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)), e.1 < 4 ∧ e.2.1 < 4 := by
                intro e he; cases h1 : t.2.2.1 <;> cases h2 : t.2.2.2.1 <;> cases h3 : decide (0 ≤ t.2.2.2.2) <;>
                  (rw [h1, h2, h3] at he;
                   simp only [cmpAlphaEntries, List.mem_cons, List.not_mem_nil, or_false] at he;
                   rcases he with rfl|rfl|rfl|rfl <;> decide)
              have hinj : ∀ a ∈ cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)),
                  ∀ b ∈ cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)),
                    (4 * t.1 + a.1, 4 * t.2.1 + a.2.1) = (4 * t.1 + b.1, 4 * t.2.1 + b.2.1) → (a.1, a.2.1) = (b.1, b.2.1) := by
                intro a ha b hb h; simp only [Prod.mk.injEq] at h ⊢; omega
              rw [List.nodup_iff_injective_getElem] at hnd_e ⊢
              intro i j hij
              simp only [List.getElem_map, Function.comp_def] at hij
              have hi : i.val < (cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).length := by simpa using i.isLt
              have hj : j.val < (cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).length := by simpa using j.isLt
              have hpair := hinj _ (List.getElem_mem hi) _ (List.getElem_mem hj) hij
              have hfi := hnd_e (a₁ := ⟨i.val, by simpa using hi⟩) (a₂ := ⟨j.val, by simpa using hj⟩) (by simpa using hpair)
              exact Fin.ext (by simpa using congrArg Fin.val hfi)
          · intro p hp q hq heq; subst heq
            have hp_div : p.1 / 4 = t.1 ∧ p.2 / 4 = t.2.1 := by
              split_ifs at hp
              · simp at hp
              · rw [List.map_map] at hp; rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
                have hb : e.1 < 4 ∧ e.2.1 < 4 := by
                  cases h1 : t.2.2.1 <;> cases h2 : t.2.2.2.1 <;> cases h3 : decide (0 ≤ t.2.2.2.2) <;>
                    (rw [h1, h2, h3] at he;
                     simp only [cmpAlphaEntries, List.mem_cons, List.not_mem_nil, or_false] at he;
                     rcases he with rfl|rfl|rfl|rfl <;> decide)
                exact ⟨by dsimp only [Function.comp_def]; omega, by dsimp only [Function.comp_def]; omega⟩
            rcases List.mem_flatMap.mp hq with ⟨t', ht', hp'⟩
            have hp'_div : p.1 / 4 = t'.1 ∧ p.2 / 4 = t'.2.1 := by
              split_ifs at hp'
              · simp at hp'
              · rw [List.map_map] at hp'; rcases List.mem_map.mp hp' with ⟨e, he, rfl⟩
                have hb : e.1 < 4 ∧ e.2.1 < 4 := by
                  cases h1 : t'.2.2.1 <;> cases h2 : t'.2.2.2.1 <;> cases h3 : decide (0 ≤ t'.2.2.2.2) <;>
                    (rw [h1, h2, h3] at he;
                     simp only [cmpAlphaEntries, List.mem_cons, List.not_mem_nil, or_false] at he;
                     rcases he with rfl|rfl|rfl|rfl <;> decide)
                exact ⟨by dsimp only [Function.comp_def]; omega, by dsimp only [Function.comp_def]; omega⟩
            exact ht_not (List.mem_map.mpr ⟨t', ht', Prod.ext (hp'_div.1.symm.trans hp_div.1) (hp'_div.2.symm.trans hp_div.2)⟩)
      exact hgen Rz.twoLocal hwf.2.2.2.2.2
    · -- Intra-block (`u/4 = v/4`) disjoint from inter-block (`u/4 < v/4`):
      intro p hp q hq heq
      rcases List.mem_map.mp hp with ⟨e1, he1, hp1⟩
      rcases List.mem_map.mp hq with ⟨e2, he2, hq2⟩
      have hpq : (e1.1, e1.2.1) = (e2.1, e2.2.1) := hp1.trans (heq.trans hq2.symm)
      rcases List.mem_flatMap.mp he1 with ⟨b, _, hb1⟩
      have h1 : e1.1 / 4 = e1.2.1 / 4 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb1
        rcases hb1 with rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; omega)
      rcases List.mem_flatMap.mp he2 with ⟨t, ht, ht2⟩
      have ht_lt := (hwf.2.2.2.2.1 t ht).1
      dsimp only at ht2
      split_ifs at ht2
      · simp at ht2
      · rcases List.mem_map.mp ht2 with ⟨ep, hep, he2eq⟩
        have hb : ep.1 < 4 ∧ ep.2.1 < 4 := by
          cases h1 : t.2.2.1 <;> cases h2 : t.2.2.2.1 <;> cases h3 : decide (0 ≤ t.2.2.2.2) <;>
            (rw [h1, h2, h3] at hep;
             simp only [cmpAlphaEntries, List.mem_cons, List.not_mem_nil, or_false] at hep;
             rcases hep with rfl|rfl|rfl|rfl <;> decide)
        have h2 : e2.1 / 4 < e2.2.1 / 4 := by rw [← he2eq]; dsimp only; omega
        have ⟨heq1, heq2⟩ := Prod.mk.inj hpq
        rw [heq1, heq2] at h1; omega
  have hwf' : G.WellFormed := ⟨hsites_len, hsites_nd, hedges_prop, hedges_nd⟩
  have hlen_e : G.edges.length ≤ 6 * N + 4 * E := by
    dsimp only [G, cmpToGridHeisStruct]; rw [List.length_append]
    have h1 : ∀ (n : ℕ) (f : ℕ → List (ℕ × ℕ × ℤ)), (∀ b, (f b).length = 6) → ((List.range n).flatMap f).length = 6 * n := by
      intro n f hf; induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih, hf n]; omega
    have h2 : ∀ (l : List (ℕ × ℕ × Bool × Bool × ℤ)),
        (l.flatMap fun t =>
          if cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs = 0 then []
          else (cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e =>
            (4 * t.1 + e.1, 4 * t.2.1 + e.2.1, ((480 * s * cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs : ℕ) : ℤ) * e.2.2)).length ≤
        4 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons t tl ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have hle4 : (cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).length ≤ 4 := by
          cases t.2.2.1 <;> cases t.2.2.2.1 <;> cases decide (0 ≤ t.2.2.2.2) <;> decide
        split_ifs <;> simp only [List.length_nil, List.length_map] <;> omega
    have h1_applied : ((List.range N).flatMap fun b =>
        let wBase : ℤ := (480 * P * s * s : ℕ)
        let twoNetX_b : ℤ := 2 * Rz.oneLocalX[b]?.getD 0 + (Rz.twoLocal.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2; (if t.1 = b then d.1 else 0) + (if t.2.1 = b then d.2.2.2.1 else 0)).sum
        let aZ_b : ℤ := 2 * Rz.oneLocalZ[b]?.getD 0 + (Rz.twoLocal.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2; (if t.1 = b then d.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.1 else 0)).sum
        let bZ_b : ℤ := (Rz.twoLocal.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2; (if t.1 = b then d.2.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.2.1 else 0)).sum
        let w02 : ℤ := wBase - 120 * (P : ℤ) * aZ_b + 40 * (r3 : ℤ) * (twoNetX_b - 3 * bZ_b)
        let w03 : ℤ := wBase + 80 * (r3 : ℤ) * twoNetX_b
        [(4 * b, 4 * b + 1, wBase), (4 * b, 4 * b + 2, w02), (4 * b, 4 * b + 3, w03),
         (4 * b + 1, 4 * b + 2, wBase), (4 * b + 1, 4 * b + 3, wBase), (4 * b + 2, 4 * b + 3, wBase)]).length = 6 * N :=
      h1 N _ (fun _ => rfl)
    have h2_applied := h2 Rz.twoLocal
    exact Nat.add_le_add (le_of_eq h1_applied) h2_applied
  have hrad' : ∀ e (he : e ∈ G.edges),
      |(G.sites[e.1]'(by have := hwf'.2.2.1 e he; rw [hwf'.1]; omega)).1 -
        (G.sites[e.2.1]'(by have := hwf'.2.2.1 e he; rw [hwf'.1]; omega)).1| ≤ ((2 * R + 1 : ℕ) : ℤ) ∧
      |(G.sites[e.1]'(by have := hwf'.2.2.1 e he; rw [hwf'.1]; omega)).2 -
        (G.sites[e.2.1]'(by have := hwf'.2.2.1 e he; rw [hwf'.1]; omega)).2| ≤ ((2 * R + 1 : ℕ) : ℤ) := by
    intro e he
    have he' : e.1 < e.2.1 ∧ e.2.1 < 4 * N ∧ e.2.2 ≠ 0 := hwf'.2.2.1 e he
    have hx_get : G.sites[e.1]'(by rw [hsites_len]; omega) =
        G.sites[4 * (e.1 / 4) + e.1 % 4]'(by rw [hsites_len]; omega) := by congr 1; exact (Nat.div_add_mod e.1 4).symm
    have hy_get : G.sites[e.2.1]'(by rw [hsites_len]; omega) =
        G.sites[4 * (e.2.1 / 4) + e.2.1 % 4]'(by rw [hsites_len]; omega) := by congr 1; exact (Nat.div_add_mod e.2.1 4).symm
    rw [hx_get, hy_get, hsites_get (e.1 / 4) (e.1 % 4) (by omega) (Nat.mod_lt _ (by decide)),
        hsites_get (e.2.1 / 4) (e.2.1 % 4) (by omega) (Nat.mod_lt _ (by decide))]
    dsimp only
    have hme1 : e.1 % 4 % 2 < 2 := Nat.mod_lt _ (by decide)
    have hde1 : e.1 % 4 / 2 < 2 := by have := Nat.mod_lt e.1 (by decide : 0 < 4); omega
    have hme2 : e.2.1 % 4 % 2 < 2 := Nat.mod_lt _ (by decide)
    have hde2 : e.2.1 % 4 / 2 < 2 := by have := Nat.mod_lt e.2.1 (by decide : 0 < 4); omega
    dsimp only [G, cmpToGridHeisStruct] at he
    rcases List.mem_append.mp he with hintra | hinter
    · rcases List.mem_flatMap.mp hintra with ⟨b, hb, heb⟩
      have hdiv_eq : e.1 / 4 = e.2.1 / 4 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at heb
        rcases heb with rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; omega)
      simp only [hdiv_eq]
      clear_value s P P2 r3 r3_2
      have hm1_z : (0 : ℤ) ≤ ((e.1 % 4 % 2 : ℕ) : ℤ) ∧ ((e.1 % 4 % 2 : ℕ) : ℤ) ≤ 1 :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast (show e.1 % 4 % 2 ≤ 1 by omega)⟩
      have hm2_z : (0 : ℤ) ≤ ((e.2.1 % 4 % 2 : ℕ) : ℤ) ∧ ((e.2.1 % 4 % 2 : ℕ) : ℤ) ≤ 1 :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast (show e.2.1 % 4 % 2 ≤ 1 by omega)⟩
      have hd1_z : (0 : ℤ) ≤ ((e.1 % 4 / 2 : ℕ) : ℤ) ∧ ((e.1 % 4 / 2 : ℕ) : ℤ) ≤ 1 :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast (show e.1 % 4 / 2 ≤ 1 by omega)⟩
      have hd2_z : (0 : ℤ) ≤ ((e.2.1 % 4 / 2 : ℕ) : ℤ) ∧ ((e.2.1 % 4 / 2 : ℕ) : ℤ) ≤ 1 :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast (show e.2.1 % 4 / 2 ≤ 1 by omega)⟩
      constructor <;> (rw [abs_le]; push_cast; omega)
    · rcases List.mem_flatMap.mp hinter with ⟨t, ht, het⟩
      split_ifs at het
      · simp at het
      · rcases List.mem_map.mp het with ⟨ep, hep, heq⟩
        have hb_ep : ep.1 < 4 ∧ ep.2.1 < 4 := by
          cases h1 : t.2.2.1 <;> cases h2 : t.2.2.2.1 <;> cases h3 : decide (0 ≤ t.2.2.2.2) <;>
            (rw [h1, h2, h3] at hep;
             simp only [cmpAlphaEntries, List.mem_cons, List.not_mem_nil, or_false] at hep;
             rcases hep with rfl|rfl|rfl|rfl <;> decide)
        have hdu : e.1 / 4 = t.1 := by rw [← heq]; dsimp only; omega
        have hdv : e.2.1 / 4 = t.2.1 := by rw [← heq]; dsimp only; omega
        have ht_mem : ({ u := ⟨t.1, by have := hwf.2.2.2.2.1 t ht; omega⟩,
                         v := ⟨t.2.1, (hwf.2.2.2.2.1 t ht).2⟩,
                         huv := (hwf.2.2.2.2.1 t ht).1,
                         p₁ := if t.2.2.1 then .X else .Z,
                         p₂ := if t.2.2.2.1 then .X else .Z,
                         coeff := (t.2.2.2.2 : ℝ) } : TwoLocalXZTerm Rz.N) ∈ (Rz.toRealXZHam hwf).twoLocal := by
          unfold RealXZInt.toRealXZHam
          exact List.mem_map.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, rfl⟩
        have ⟨hrx, hry⟩ := hrad _ ht_mem
        unfold RealXZInt.posFn at hrx hry
        dsimp only at hrx hry
        have hgu : Rz.sites[e.1 / 4]'(by rw [hwf.1]; omega) = Rz.sites[t.1]'(by rw [hwf.1]; have := hwf.2.2.2.2.1 t ht; omega) := by congr 1
        have hgv : Rz.sites[e.2.1 / 4]'(by rw [hwf.1]; omega) = Rz.sites[t.2.1]'(by rw [hwf.1]; exact (hwf.2.2.2.2.1 t ht).2) := by congr 1
        rw [hgu, hgv]
        have hm1_z : (0 : ℤ) ≤ ((e.1 % 4 % 2 : ℕ) : ℤ) ∧ ((e.1 % 4 % 2 : ℕ) : ℤ) ≤ 1 :=
          ⟨Nat.cast_nonneg _, by exact_mod_cast (show e.1 % 4 % 2 ≤ 1 by omega)⟩
        have hm2_z : (0 : ℤ) ≤ ((e.2.1 % 4 % 2 : ℕ) : ℤ) ∧ ((e.2.1 % 4 % 2 : ℕ) : ℤ) ≤ 1 :=
          ⟨Nat.cast_nonneg _, by exact_mod_cast (show e.2.1 % 4 % 2 ≤ 1 by omega)⟩
        have hd1_z : (0 : ℤ) ≤ ((e.1 % 4 / 2 : ℕ) : ℤ) ∧ ((e.1 % 4 / 2 : ℕ) : ℤ) ≤ 1 :=
          ⟨Nat.cast_nonneg _, by exact_mod_cast (show e.1 % 4 / 2 ≤ 1 by omega)⟩
        have hd2_z : (0 : ℤ) ≤ ((e.2.1 % 4 / 2 : ℕ) : ℤ) ∧ ((e.2.1 % 4 / 2 : ℕ) : ℤ) ≤ 1 :=
          ⟨Nat.cast_nonneg _, by exact_mod_cast (show e.2.1 % 4 / 2 ≤ 1 by omega)⟩
        rw [abs_le] at hrx hry
        constructor <;> (rw [abs_le]; push_cast; omega)
  exact ⟨hwf', rfl, hlen_e, hrad'⟩

lemma cmpToGridHeisStruct_edgeNorm_aux (Rz : RealXZInt)
    (P s r3 P2 r3_2 B : ℕ) (twoNetX aZ bZ : ℕ → ℤ)
    (hs1_n : 1 ≤ s) (hP2 : P2 = P * P) (hr3_le : (r3 : ℝ) ≤ 2 * (P : ℝ)) (hr32_le : r3_2 ≤ 2 * P2)
    (hNB_n : Rz.N ≤ B) (hSE_n : (Rz.twoLocal.map fun t => t.2.2.2.2.natAbs).sum + Rz.twoLocal.length ≤ B)
    (hxB : ((List.range Rz.N).map fun b => (twoNetX b).natAbs).sum ≤ 2 * B)
    (haB : ((List.range Rz.N).map fun b => (aZ b).natAbs).sum ≤ 2 * B)
    (hbB : ((List.range Rz.N).map fun b => (bZ b).natAbs).sum ≤ B) :
    ((((List.range Rz.N).flatMap fun b =>
        let wBase : ℤ := (480 * P * s * s : ℕ)
        let w02 : ℤ := wBase - 120 * (P : ℤ) * aZ b + 40 * (r3 : ℤ) * (twoNetX b - 3 * bZ b)
        let w03 : ℤ := wBase + 80 * (r3 : ℤ) * twoNetX b
        [(4 * b, 4 * b + 1, wBase), (4 * b, 4 * b + 2, w02), (4 * b, 4 * b + 3, w03),
         (4 * b + 1, 4 * b + 2, wBase), (4 * b + 1, 4 * b + 3, wBase), (4 * b + 2, 4 * b + 3, wBase)]) ++
      (Rz.twoLocal.flatMap fun (t : ℕ × ℕ × Bool × Bool × ℤ) =>
        let a := cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs
        if a = 0 then []
        else (cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e =>
          (4 * t.1 + e.1, 4 * t.2.1 + e.2.1, ((480 * s * a : ℕ) : ℤ) * e.2.2))).map fun e => 3 * |(e.2.2 : ℝ)|).sum ≤
      1000000 * (P : ℝ) * (B : ℝ) * (s : ℝ) ^ 2 := by
  rw [List.map_append, List.sum_append]
  have hintra_n : (((List.range Rz.N).flatMap fun b =>
      let wBase : ℤ := (480 * P * s * s : ℕ)
      let w02 : ℤ := wBase - 120 * (P : ℤ) * aZ b + 40 * (r3 : ℤ) * (twoNetX b - 3 * bZ b)
      let w03 : ℤ := wBase + 80 * (r3 : ℤ) * twoNetX b
      [(4 * b, 4 * b + 1, wBase), (4 * b, 4 * b + 2, w02), (4 * b, 4 * b + 3, w03),
       (4 * b + 1, 4 * b + 2, wBase), (4 * b + 1, 4 * b + 3, wBase), (4 * b + 2, 4 * b + 3, wBase)]).map fun e => 3 * |(e.2.2 : ℝ)|).sum ≤
      20000 * (P : ℝ) * (B : ℝ) * (s : ℝ) ^ 2 := by
    have hflat : ∀ (l : List ℕ) (f : ℕ → List (ℕ × ℕ × ℤ)), ((l.flatMap f).map fun e => 3 * |(e.2.2 : ℝ)|).sum = (l.map fun b => ((f b).map fun e => 3 * |(e.2.2 : ℝ)|).sum).sum := by
      intro l f; induction l with | nil => simp | cons a tl ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    rw [hflat]
    have hsum_R : ∀ f : ℕ → ℤ, (((List.range Rz.N).map fun b => |(f b : ℝ)|).sum) = (((List.range Rz.N).map fun b => (f b).natAbs).sum : ℝ) := fun f => by
      rw [Nat.cast_list_sum, List.map_map]; congr 1
      apply List.ext_getElem (by simp); intro i hi _
      simp only [List.getElem_map, List.getElem_range, Function.comp_def]
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hpt : ∀ l : List ℕ,
        (l.map fun b =>
          let wBase : ℤ := (480 * P * s * s : ℕ)
          let w02 : ℤ := wBase - 120 * (P : ℤ) * aZ b + 40 * (r3 : ℤ) * (twoNetX b - 3 * bZ b)
          let w03 : ℤ := wBase + 80 * (r3 : ℤ) * twoNetX b
          ([(4 * b, 4 * b + 1, wBase), (4 * b, 4 * b + 2, w02), (4 * b, 4 * b + 3, w03),
            (4 * b + 1, 4 * b + 2, wBase), (4 * b + 1, 4 * b + 3, wBase), (4 * b + 2, 4 * b + 3, wBase)].map fun e => 3 * |(e.2.2 : ℝ)|).sum).sum ≤
        (l.length : ℝ) * (8640 * (P : ℝ) * (s : ℝ) ^ 2) +
        (l.map fun b => 360 * (P : ℝ) * |(aZ b : ℝ)| + 720 * (P : ℝ) * |(twoNetX b : ℝ)| + 720 * (P : ℝ) * |(bZ b : ℝ)|).sum := by
      intro l; induction l with
      | nil => simp
      | cons b tl ih =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        have hwb : |(((480 * P * s * s : ℕ) : ℤ) : ℝ)| = 480 * (P : ℝ) * (s : ℝ) ^ 2 := by
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
        have hw03 : |((((480 * P * s * s : ℕ) : ℤ) + 80 * (r3 : ℤ) * twoNetX b : ℤ) : ℝ)| ≤ 480 * (P : ℝ) * (s : ℝ) ^ 2 + 160 * (P : ℝ) * |(twoNetX b : ℝ)| := by
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
          have h1 := abs_add_le (((480 * P * s * s : ℕ) : ℝ)) (80 * (r3 : ℝ) * (twoNetX b : ℝ))
          rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (480 * P * s * s)), abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 80 * (r3 : ℝ))] at h1
          have hcast : ((480 * P * s * s : ℕ) : ℝ) = 480 * (P : ℝ) * (s : ℝ) ^ 2 := by simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
          have hmul : 80 * (r3 : ℝ) * |(twoNetX b : ℝ)| ≤ 160 * (P : ℝ) * |(twoNetX b : ℝ)| := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr3_le (by norm_num : (0 : ℝ) ≤ 80)) (abs_nonneg (twoNetX b : ℝ))
            linarith only [this]
          linarith only [h1, hcast, hmul]
        have hw02 : |((((480 * P * s * s : ℕ) : ℤ) - 120 * (P : ℤ) * aZ b + 40 * (r3 : ℤ) * (twoNetX b - 3 * bZ b) : ℤ) : ℝ)| ≤
            480 * (P : ℝ) * (s : ℝ) ^ 2 + 120 * (P : ℝ) * |(aZ b : ℝ)| + 80 * (P : ℝ) * |(twoNetX b : ℝ)| + 240 * (P : ℝ) * |(bZ b : ℝ)| := by
          simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
          have h1 := abs_add_le (((480 * P * s * s : ℕ) : ℝ) - 120 * (P : ℝ) * (aZ b : ℝ)) (40 * (r3 : ℝ) * ((twoNetX b : ℝ) - 3 * (bZ b : ℝ)))
          have h2 := abs_sub (((480 * P * s * s : ℕ) : ℝ)) (120 * (P : ℝ) * (aZ b : ℝ))
          have h3 := abs_sub (twoNetX b : ℝ) (3 * (bZ b : ℝ))
          rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (480 * P * s * s)), abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 120 * (P : ℝ))] at h2
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 40 * (r3 : ℝ))] at h1
          rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num] at h3
          have hcast : ((480 * P * s * s : ℕ) : ℝ) = 480 * (P : ℝ) * (s : ℝ) ^ 2 := by simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
          have hmul : 40 * (r3 : ℝ) * |(twoNetX b : ℝ) - 3 * (bZ b : ℝ)| ≤ 80 * (P : ℝ) * (|(twoNetX b : ℝ)| + 3 * |(bZ b : ℝ)|) := by
            have h40 := mul_le_mul_of_nonneg_left hr3_le (by norm_num : (0 : ℝ) ≤ 40)
            have := mul_le_mul h40 h3 (abs_nonneg _) (by positivity)
            linarith only [this]
          linarith only [h1, h2, hcast, hmul]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at ih
        linarith only [ih, hwb, hw02, hw03]
    have hlin : ((List.range Rz.N).map fun b => 360 * (P : ℝ) * |(aZ b : ℝ)| + 720 * (P : ℝ) * |(twoNetX b : ℝ)| + 720 * (P : ℝ) * |(bZ b : ℝ)|).sum =
        360 * (P : ℝ) * ((List.range Rz.N).map fun b => |(aZ b : ℝ)|).sum +
        720 * (P : ℝ) * ((List.range Rz.N).map fun b => |(twoNetX b : ℝ)|).sum +
        720 * (P : ℝ) * ((List.range Rz.N).map fun b => |(bZ b : ℝ)|).sum := by
      have hgen : ∀ l : List ℕ,
          (l.map fun b => 360 * (P : ℝ) * |(aZ b : ℝ)| + 720 * (P : ℝ) * |(twoNetX b : ℝ)| + 720 * (P : ℝ) * |(bZ b : ℝ)|).sum =
          360 * (P : ℝ) * (l.map fun b => |(aZ b : ℝ)|).sum +
          720 * (P : ℝ) * (l.map fun b => |(twoNetX b : ℝ)|).sum +
          720 * (P : ℝ) * (l.map fun b => |(bZ b : ℝ)|).sum := by
        intro l; induction l with | nil => simp | cons b tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      exact hgen (List.range Rz.N)
    have h1 := hpt (List.range Rz.N)
    rw [List.length_range, hlin, hsum_R aZ, hsum_R twoNetX, hsum_R bZ] at h1
    have hNB : (Rz.N : ℝ) ≤ (B : ℝ) := by exact_mod_cast hNB_n
    have haR : (((List.range Rz.N).map fun b => (aZ b).natAbs).sum : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast haB
    have hxR : (((List.range Rz.N).map fun b => (twoNetX b).natAbs).sum : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hxB
    have hbR : (((List.range Rz.N).map fun b => (bZ b).natAbs).sum : ℝ) ≤ (B : ℝ) := by exact_mod_cast hbB
    have hs1 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hs1_n)
    have hA : (Rz.N : ℝ) * (8640 * (P : ℝ) * (s : ℝ) ^ 2) ≤ 8640 * (P : ℝ) * (B : ℝ) * (s : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hNB (by positivity : (0 : ℝ) ≤ 8640 * (P : ℝ) * (s : ℝ) ^ 2); linarith only [this]
    have hB1 : 360 * (P : ℝ) * (((List.range Rz.N).map fun b => (aZ b).natAbs).sum : ℝ) ≤ 720 * (P : ℝ) * (B : ℝ) * (s : ℝ) ^ 2 := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left haR (by positivity : (0 : ℝ) ≤ 360 * (P : ℝ))) hs1 (by norm_num) (by positivity)
      linarith only [this]
    have hB2 : 720 * (P : ℝ) * (((List.range Rz.N).map fun b => (twoNetX b).natAbs).sum : ℝ) ≤ 1440 * (P : ℝ) * (B : ℝ) * (s : ℝ) ^ 2 := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hxR (by positivity : (0 : ℝ) ≤ 720 * (P : ℝ))) hs1 (by norm_num) (by positivity)
      linarith only [this]
    have hB3 : 720 * (P : ℝ) * (((List.range Rz.N).map fun b => (bZ b).natAbs).sum : ℝ) ≤ 720 * (P : ℝ) * (B : ℝ) * (s : ℝ) ^ 2 := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hbR (by positivity : (0 : ℝ) ≤ 720 * (P : ℝ))) hs1 (by norm_num) (by positivity)
      linarith only [this]
    have hnn : 0 ≤ (P : ℝ) * (B : ℝ) * (s : ℝ) ^ 2 := by positivity
    linarith only [h1, hA, hB1, hB2, hB3, hnn]
  have hinter_n : ((Rz.twoLocal.flatMap fun t =>
      let a := cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs
      if a = 0 then []
      else (cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e =>
        (4 * t.1 + e.1, 4 * t.2.1 + e.2.1, ((480 * s * a : ℕ) : ℤ) * e.2.2)).map fun e => 3 * |(e.2.2 : ℝ)|).sum ≤
      500000 * (P : ℝ) * (B : ℝ) * (s : ℝ) ^ 2 := by
    have hnat_sq : ∀ x y : ℕ, x * x ≤ y * y → x ≤ y := fun x y h => by
      by_contra hgt
      exact Nat.not_lt.mpr h (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_of_not_ge hgt) (Nat.lt_of_not_ge hgt))
    have hgen : ∀ ts : List (ℕ × ℕ × Bool × Bool × ℤ),
        ((ts.flatMap fun t =>
          let a := cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs
          if a = 0 then []
          else (cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e =>
            (4 * t.1 + e.1, 4 * t.2.1 + e.2.1, ((480 * s * a : ℕ) : ℤ) * e.2.2)).map fun e => 3 * |(e.2.2 : ℝ)|).sum ≤
        144 * 480 * (s : ℝ) * (2 * (P : ℝ)) * ((((ts.map fun t => t.2.2.2.2.natAbs).sum : ℕ) : ℝ) + (ts.length : ℝ)) := by
      intro ts; induction ts with
      | nil => simp
      | cons t rest ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append]
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        set a := cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs
        have ha_le : a ≤ 2 * P * (t.2.2.2.2.natAbs + 1) := by
          refine hnat_sq a (2 * P * (t.2.2.2.2.natAbs + 1)) ?_
          have hrad : (match t.2.2.1, t.2.2.2.1, decide (0 ≤ t.2.2.2.2) with
            | false, false, _ => 3 * t.2.2.2.2.natAbs * P2
            | false, true, _ => t.2.2.2.2.natAbs * r3_2
            | true, false, _ => t.2.2.2.2.natAbs * r3_2
            | true, true, true => t.2.2.2.2.natAbs * P2
            | true, true, false => (t.2.2.2.2.natAbs * P2) / 80) ≤ 4 * P2 * (t.2.2.2.2.natAbs + 1) ^ 2 := by
            have hc : t.2.2.2.2.natAbs ≤ (t.2.2.2.2.natAbs + 1) ^ 2 := by nlinarith only
            have h1 : t.2.2.2.2.natAbs * P2 ≤ P2 * (t.2.2.2.2.natAbs + 1) ^ 2 := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left P2 hc
            have h2 : 3 * t.2.2.2.2.natAbs * P2 ≤ 4 * P2 * (t.2.2.2.2.natAbs + 1) ^ 2 := by
              calc 3 * t.2.2.2.2.natAbs * P2 = 3 * (t.2.2.2.2.natAbs * P2) := by ring
                _ ≤ 4 * (P2 * (t.2.2.2.2.natAbs + 1) ^ 2) := Nat.mul_le_mul (by decide) h1
                _ = 4 * P2 * (t.2.2.2.2.natAbs + 1) ^ 2 := by ring
            have h3 : t.2.2.2.2.natAbs * r3_2 ≤ 4 * P2 * (t.2.2.2.2.natAbs + 1) ^ 2 := by
              calc t.2.2.2.2.natAbs * r3_2 ≤ t.2.2.2.2.natAbs * (2 * P2) := Nat.mul_le_mul_left _ hr32_le
                _ = 2 * (t.2.2.2.2.natAbs * P2) := by ring
                _ ≤ 4 * (P2 * (t.2.2.2.2.natAbs + 1) ^ 2) := Nat.mul_le_mul (by decide) h1
                _ = 4 * P2 * (t.2.2.2.2.natAbs + 1) ^ 2 := by ring
            have h4 : t.2.2.2.2.natAbs * P2 ≤ 4 * P2 * (t.2.2.2.2.natAbs + 1) ^ 2 := by
              calc t.2.2.2.2.natAbs * P2 ≤ 1 * (P2 * (t.2.2.2.2.natAbs + 1) ^ 2) := by simpa using h1
                _ ≤ 4 * (P2 * (t.2.2.2.2.natAbs + 1) ^ 2) := Nat.mul_le_mul_right _ (by decide)
                _ = 4 * P2 * (t.2.2.2.2.natAbs + 1) ^ 2 := by ring
            cases t.2.2.1 <;> cases t.2.2.2.1 <;> cases decide (0 ≤ t.2.2.2.2)
            · exact h2
            · exact h2
            · exact h3
            · exact h3
            · exact h3
            · exact h3
            · exact le_trans (Nat.div_le_self _ _) h4
            · exact h4
          have ha2 : a * a ≤ (match t.2.2.1, t.2.2.2.1, decide (0 ≤ t.2.2.2.2) with
            | false, false, _ => 3 * t.2.2.2.2.natAbs * P2
            | false, true, _ => t.2.2.2.2.natAbs * r3_2
            | true, false, _ => t.2.2.2.2.natAbs * r3_2
            | true, true, true => t.2.2.2.2.natAbs * P2
            | true, true, false => (t.2.2.2.2.natAbs * P2) / 80) := by
            dsimp only [a, cmpAmpNat]
            cases t.2.2.1 <;> cases t.2.2.2.1 <;> cases decide (0 ≤ t.2.2.2.2) <;> exact Nat.sqrt_le _
          have heq : 4 * P2 * (t.2.2.2.2.natAbs + 1) ^ 2 = (2 * P * (t.2.2.2.2.natAbs + 1)) * (2 * P * (t.2.2.2.2.natAbs + 1)) := by
            rw [hP2]; ring
          exact le_trans ha2 (le_trans hrad (le_of_eq heq))
        have hhd : ((if a = 0 then [] else (cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e =>
            (4 * t.1 + e.1, 4 * t.2.1 + e.2.1, ((480 * s * a : ℕ) : ℤ) * e.2.2)).map fun e => 3 * |(e.2.2 : ℝ)|).sum ≤
            144 * 480 * (s : ℝ) * (2 * (P : ℝ)) * (((t.2.2.2.2.natAbs : ℕ) : ℝ) + 1) := by
          split_ifs
          · simp; positivity
          · rw [List.map_map]
            have hsum48 : ((cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e => 3 * |((((480 * s * a : ℕ) : ℤ) * e.2.2 : ℤ) : ℝ)|).sum ≤
                144 * ((480 * s * a : ℕ) : ℝ) := by
              have h48 : ((cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e => |(e.2.2 : ℝ)|).sum ≤ 48 := by
                cases t.2.2.1 <;> cases t.2.2.2.1 <;> cases decide (0 ≤ t.2.2.2.2) <;>
                  (simp only [cmpAlphaEntries, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; norm_num)
              have hfac : ((cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e => 3 * |((((480 * s * a : ℕ) : ℤ) * e.2.2 : ℤ) : ℝ)|).sum =
                  3 * ((480 * s * a : ℕ) : ℝ) * ((cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e => |(e.2.2 : ℝ)|).sum := by
                have hg : ∀ l : List (ℕ × ℕ × ℤ), (l.map fun e => 3 * |((((480 * s * a : ℕ) : ℤ) * e.2.2 : ℤ) : ℝ)|).sum =
                    3 * ((480 * s * a : ℕ) : ℝ) * (l.map fun e => |(e.2.2 : ℝ)|).sum := by
                  intro l; induction l with
                  | nil => simp
                  | cons e tl ihl =>
                    simp only [List.map_cons, List.sum_cons]
                    rw [ihl]
                    simp only [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (480 * s * a))]
                    ring
                exact hg _
              rw [hfac]
              have hle := mul_le_mul_of_nonneg_left h48 (by positivity : 0 ≤ 3 * ((480 * s * a : ℕ) : ℝ))
              linarith only [hle]
            have haR : (a : ℝ) ≤ 2 * (P : ℝ) * (((t.2.2.2.2.natAbs : ℕ) : ℝ) + 1) := by exact_mod_cast ha_le
            have h2 : 144 * ((480 * s * a : ℕ) : ℝ) ≤ 144 * 480 * (s : ℝ) * (2 * (P : ℝ)) * (((t.2.2.2.2.natAbs : ℕ) : ℝ) + 1) := by
              simp only [Nat.cast_mul, Nat.cast_ofNat]
              have hle := mul_le_mul_of_nonneg_left haR (by positivity : 0 ≤ 144 * 480 * (s : ℝ))
              linarith only [hle]
            exact le_trans (by simpa [Function.comp_def] using hsum48) h2
        linarith only [hhd, ih]
    have h1 := hgen Rz.twoLocal
    have hSE : (((Rz.twoLocal.map fun t => t.2.2.2.2.natAbs).sum : ℕ) : ℝ) + (Rz.twoLocal.length : ℝ) ≤ (B : ℝ) := by exact_mod_cast hSE_n
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1_n
    have hstep1 := mul_le_mul_of_nonneg_left hSE (by positivity : 0 ≤ 144 * 480 * (s : ℝ) * (2 * (P : ℝ)))
    have hstep2 := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ 144 * 480 * (s : ℝ) * (2 * (P : ℝ)) * (B : ℝ))
    have hnn : 0 ≤ (P : ℝ) * (B : ℝ) * (s : ℝ) ^ 2 := by positivity
    linarith only [h1, hstep1, hstep2, hnn]
  have hnn : 0 ≤ (P : ℝ) * (B : ℝ) * (s : ℝ) ^ 2 := by positivity
  linarith only [hintra_n, hinter_n, hnn]

set_option maxHeartbeats 800000 in
/-- Spectral soundness & polynomial `totNorm` bound for Stage 6 (`cmpToGridHeisStruct`). -/
theorem cmpToGridHeisStruct_spectral (Rz : RealXZInt) (hwf : Rz.WellFormed)
    (hwf' : (cmpToGridHeisStruct Rz).WellFormed) (hgap : Rz.alpha + 4 ≤ Rz.beta) :
    let G := cmpToGridHeisStruct Rz
    (G.toSignedHeisHam hwf').totNorm ≤ (10 ^ 65 : ℝ) * (realXZHamNorm (Rz.toRealXZHam hwf) + (Rz.N : ℝ) + 2) ^ 12 ∧
    G.alpha + 4 ≤ G.beta ∧
    (G.alpha.natAbs : ℝ) ≤ (10 ^ 25 : ℝ) * (realXZHamNorm (Rz.toRealXZHam hwf) + (Rz.N : ℝ) + (Rz.alpha.natAbs : ℝ) + 2) ^ 5 ∧
    (G.beta.natAbs : ℝ) ≤ (10 ^ 25 : ℝ) * (realXZHamNorm (Rz.toRealXZHam hwf) + (Rz.N : ℝ) + (Rz.beta.natAbs : ℝ) + 2) ^ 5 ∧
    (QMC.Reduction.groundEnergy (Rz.toRealXZHam hwf).toMatrix ≤ (Rz.alpha : ℝ) →
      QMC.Reduction.groundEnergy (G.toSignedHeisHam hwf').toMatrix ≤ (G.alpha : ℝ)) ∧
    ((Rz.beta : ℝ) ≤ QMC.Reduction.groundEnergy (Rz.toRealXZHam hwf).toMatrix →
      (G.beta : ℝ) ≤ QMC.Reduction.groundEnergy (G.toSignedHeisHam hwf').toMatrix) := by
  intro G
  set N := Rz.N
  let H : RealXZHam N := Rz.toRealXZHam hwf
  set E := Rz.twoLocal.length
  set sum1 := (Rz.oneLocalX.map Int.natAbs).sum + (Rz.oneLocalZ.map Int.natAbs).sum
  set sum2 := (Rz.twoLocal.map fun e => e.2.2.2.2.natAbs).sum
  set B := Rz.constShift.natAbs + sum1 + sum2 + E + N + 2
  set s := 3000000000000000000 * B ^ 3
  set P := 2000 * s * B
  set P2 := P * P
  set r3 := Nat.sqrt (3 * P2)
  set r3_2 := Nat.sqrt (3 * P2 * P2)
  set K_sc : ℕ := 480 * P
  have hB_ge2 : 2 ≤ B := by dsimp only [B]; omega
  have hBR_ge2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge2
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hsR_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hP_pos : 0 < P := by dsimp only [P]; positivity
  have hPR_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pos
  have hKsc_pos : 0 < K_sc := by dsimp only [K_sc]; positivity
  have hKscR_pos : (0 : ℝ) < (K_sc : ℝ) := by exact_mod_cast hKsc_pos
  -- 1. Relate `B` to `realXZHamNorm H + N + 2`:
  have hB_eq_norm : (B : ℝ) = realXZHamNorm H + (N : ℝ) + 2 := by
    dsimp only [H, B]; unfold realXZHamNorm RealXZInt.toRealXZHam
    dsimp only [B, sum1, sum2, E, N]
    have hcs : ((Rz.constShift.natAbs : ℕ) : ℝ) = |(Rz.constShift : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hsum1 : ((Rz.oneLocalX.map Int.natAbs).sum : ℝ) + ((Rz.oneLocalZ.map Int.natAbs).sum : ℝ) =
        ∑ b : Fin Rz.N, (|(Rz.oneLocalX[b.val]'(by rw [hwf.2.2.1]; exact b.isLt) : ℝ)| +
                         |(Rz.oneLocalZ[b.val]'(by rw [hwf.2.2.2.1]; exact b.isLt) : ℝ)|) := by
      have hlist : ∀ (l : List ℤ) (hl : l.length = Rz.N),
          ((l.map Int.natAbs).sum : ℝ) = ∑ b : Fin Rz.N, |(l[b.val]'(by rw [hl]; exact b.isLt) : ℝ)| := fun l hl => by
        rw [← List.sum_ofFn, Nat.cast_list_sum, List.map_map]
        congr 1; apply List.ext_getElem (by simp [hl]); intro i hi _
        simp only [List.getElem_map, List.getElem_ofFn, Function.comp_def]
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [Finset.sum_add_distrib, ← hlist Rz.oneLocalX hwf.2.2.1, ← hlist Rz.oneLocalZ hwf.2.2.2.1]
    have hsum2 : (((Rz.twoLocal.map fun e => e.2.2.2.2.natAbs).sum : ℕ) : ℝ) =
        ((Rz.twoLocal.attach.map fun x =>
          ({ u := ⟨x.1.1, by have := hwf.2.2.2.2.1 x.1 x.2; omega⟩
             v := ⟨x.1.2.1, (hwf.2.2.2.2.1 x.1 x.2).2⟩
             huv := (hwf.2.2.2.2.1 x.1 x.2).1
             p₁ := if x.1.2.2.1 then .X else .Z
             p₂ := if x.1.2.2.2.1 then .X else .Z
             coeff := (x.1.2.2.2.2 : ℝ) } : TwoLocalXZTerm Rz.N)).map fun t => |t.coeff|).sum := by
      rw [List.map_map]; simp only [Function.comp_def, List.map_attach_eq_pmap, List.pmap_eq_map]
      rw [Nat.cast_list_sum, List.map_map]; congr 1
      apply List.ext_getElem (by simp); intro i hi _
      simp only [List.getElem_map, Function.comp_def]; rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    simp only [Nat.cast_add, Nat.cast_ofNat]; rw [hcs, hsum1, hsum2]; simp only [List.length_map, List.length_attach]
  -- 2. Apply `cmp_global_heisenberg_simulation_of_le H` with `ε = 1/4` and `s`:
  have hbdl : |QMC.Reduction.groundEnergy (((s ^ 2 : ℝ) : ℂ) • cmpGlobalH0 N + (s : ℂ) • cmpGlobalVm H + cmpGlobalVe H) -
      QMC.Reduction.groundEnergy H.toMatrix| ≤ 1 / 4 := by
    have hΛ_le : cmpPertNorm H ≤ (10 ^ 5 : ℝ) * (B : ℝ) := by
      have h1 := cmpPertNorm_le_linear_realXZHamNorm H
      have h2 : realXZHamNorm H + 1 ≤ (B : ℝ) := by linarith only [hB_eq_norm, Nat.cast_nonneg (α := ℝ) N]
      linarith only [h1, h2]
    have hΛ_nn : 0 ≤ cmpPertNorm H := (cmpPertNorm_pos H).le
    have hΛ2 : (cmpPertNorm H) ^ 2 ≤ (10 ^ 10 : ℝ) * (B : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ hΛ_nn hΛ_le 2
      have h2 : ((10 ^ 5 : ℝ) * (B : ℝ)) ^ 2 = (10 ^ 10 : ℝ) * (B : ℝ) ^ 2 := by ring
      linarith only [h1, h2]
    have hΛ3 : (cmpPertNorm H) ^ 3 ≤ (10 ^ 15 : ℝ) * (B : ℝ) ^ 3 := by
      have h1 := pow_le_pow_left₀ hΛ_nn hΛ_le 3
      have h2 : ((10 ^ 5 : ℝ) * (B : ℝ)) ^ 3 = (10 ^ 15 : ℝ) * (B : ℝ) ^ 3 := by ring
      linarith only [h1, h2]
    have hB1 : (1 : ℝ) ≤ (B : ℝ) := by linarith only [hBR_ge2]
    have hB_le_B3 : (B : ℝ) ≤ (B : ℝ) ^ 3 := by simpa using pow_le_pow_right₀ hB1 (by decide : 1 ≤ 3)
    have hB2_le_B3 : (B : ℝ) ^ 2 ≤ (B : ℝ) ^ 3 := pow_le_pow_right₀ hB1 (by decide : 2 ≤ 3)
    have h1_le_B3 : (1 : ℝ) ≤ (B : ℝ) ^ 3 := one_le_pow₀ hB1
    have hs_ge : (75 * (cmpPertNorm H) ^ 2 + 624 * (cmpPertNorm H) ^ 3) / (1 / 4) + 16 * cmpPertNorm H + 2 * (1 / 4) + 2 ≤ (s : ℝ) := by
      have hs_eq : (s : ℝ) = (3000000000000000000 : ℝ) * (B : ℝ) ^ 3 := by dsimp only [s]; push_cast; ring
      linarith only [hΛ_le, hΛ2, hΛ3, hB_le_B3, hB2_le_B3, h1_le_B3, hs_eq]
    exact cmp_global_heisenberg_simulation_of_le H (by norm_num) hs_ge
  -- 3. Express `netOneLocalX`, `netOneLocalZ`, `netConstShift` via integer accumulators:
  let twoNetX (b : ℕ) : ℤ :=
    2 * Rz.oneLocalX[b]?.getD 0 +
      (Rz.twoLocal.map fun t =>
        let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
        (if t.1 = b then d.1 else 0) + (if t.2.1 = b then d.2.2.2.1 else 0)).sum
  let aZ (b : ℕ) : ℤ :=
    2 * Rz.oneLocalZ[b]?.getD 0 +
      (Rz.twoLocal.map fun t =>
        let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
        (if t.1 = b then d.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.1 else 0)).sum
  let bZ (b : ℕ) : ℤ :=
    (Rz.twoLocal.map fun t =>
      let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
      (if t.1 = b then d.2.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.2.1 else 0)).sum
  let cRat2 := (Rz.twoLocal.map fun t => (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.1).sum
  let cIrrat2 := (Rz.twoLocal.map fun t => (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.2).sum
  let cRatTot : ℤ := 160 * Rz.constShift + cRat2 - 40 * ((List.range N).map aZ).sum
  let cIrratTot : ℤ := cIrrat2 + 2 * ((List.range N).map fun b => twoNetX b - bZ b).sum
  have htermAmp_sq : ∀ (t : TwoLocalXZTerm N),
      (termAmp t) ^ 2 = |t.coeff| / cmp2LocalScale t.p₁ t.p₂ (decide (0 ≤ t.coeff)) := fun t =>
    Real.sq_sqrt (div_nonneg (abs_nonneg _) (cmp2LocalScale_pos _ _ _).le)
  have hnetX_eq : ∀ b : Fin N, netOneLocalX H b = (twoNetX b.val : ℝ) / 2 := fun b => by
    dsimp only [H]; unfold netOneLocalX RealXZInt.toRealXZHam
    dsimp only [twoNetX]
    rw [List.getElem?_eq_getElem (by rw [hwf.2.2.1]; exact b.isLt), Option.getD_some]
    have hgen : ∀ (l : List (ℕ × ℕ × Bool × Bool × ℤ)) (hl : ∀ t ∈ l, t ∈ Rz.twoLocal),
        -((l.attach.map fun x =>
          let t : TwoLocalXZTerm N :=
            { u := ⟨x.1.1, by have := hwf.2.2.2.2.1 x.1 (hl x.1 x.2); omega⟩
              v := ⟨x.1.2.1, (hwf.2.2.2.2.1 x.1 (hl x.1 x.2)).2⟩
              huv := (hwf.2.2.2.2.1 x.1 (hl x.1 x.2)).1
              p₁ := if x.1.2.2.1 then .X else .Z
              p₂ := if x.1.2.2.2.1 then .X else .Z
              coeff := (x.1.2.2.2.2 : ℝ) }
          (termAmp t) ^ 2 *
            ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).1 else 0) +
             (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.1 else 0))).sum) =
        (((l.map fun t =>
          let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
          (if t.1 = b.val then d.1 else 0) + (if t.2.1 = b.val then d.2.2.2.1 else 0)).sum : ℤ) : ℝ) / 2 := by
      intro l; induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hl
        simp only [List.attach_cons, List.map_cons, List.sum_cons, neg_add, Int.cast_add, add_div]
        have htl := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        rw [List.map_map]; dsimp only [Function.comp_def]; rw [htl]
        congr 1
        have hsp := cmpSideDelta_spec hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2
        have hdec : decide (0 ≤ (hd.2.2.2.2 : ℝ)) = decide (0 ≤ hd.2.2.2.2) := by
          by_cases h : 0 ≤ hd.2.2.2.2 <;> simp [h]
        have hfin_u : (⟨hd.1, by have := hwf.2.2.2.2.1 hd (hl hd (List.mem_cons_self ..)); omega⟩ = b) ↔ hd.1 = b.val := by
          constructor <;> intro h; exact congrArg Fin.val h; exact Fin.ext h
        have hfin_v : (⟨hd.2.1, (hwf.2.2.2.2.1 hd (hl hd (List.mem_cons_self ..))).2⟩ = b) ↔ hd.2.1 = b.val := by
          constructor <;> intro h; exact congrArg Fin.val h; exact Fin.ext h
        rw [htermAmp_sq]; dsimp only; rw [hdec]
        simp only [hfin_u, hfin_v]
        by_cases hu : hd.1 = b.val <;> by_cases hv : hd.2.1 = b.val <;>
          simp only [hu, hv, ↓reduceIte, zero_add, add_zero, mul_zero, neg_zero, Int.cast_zero, zero_div, mul_add, neg_add, Int.cast_add, add_div]
        · rw [hsp.1, hsp.2.2.1]
        · exact hsp.1
        · exact hsp.2.2.1
    rw [List.map_map, sub_eq_add_neg]
    have hsum_eq := hgen Rz.twoLocal (fun _ h => h)
    dsimp only [Function.comp_def]
    rw [hsum_eq]; push_cast; ring
  have hnetZ_eq : ∀ b : Fin N, netOneLocalZ H b = (aZ b.val : ℝ) / 2 + (bZ b.val : ℝ) * Real.sqrt 3 / 2 := fun b => by
    dsimp only [H]; unfold netOneLocalZ RealXZInt.toRealXZHam
    dsimp only [aZ, bZ]
    rw [List.getElem?_eq_getElem (by rw [hwf.2.2.2.1]; exact b.isLt), Option.getD_some]
    have hgen : ∀ (l : List (ℕ × ℕ × Bool × Bool × ℤ)) (hl : ∀ t ∈ l, t ∈ Rz.twoLocal),
        -((l.attach.map fun x =>
          let t : TwoLocalXZTerm N :=
            { u := ⟨x.1.1, by have := hwf.2.2.2.2.1 x.1 (hl x.1 x.2); omega⟩
              v := ⟨x.1.2.1, (hwf.2.2.2.2.1 x.1 (hl x.1 x.2)).2⟩
              huv := (hwf.2.2.2.2.1 x.1 (hl x.1 x.2)).1
              p₁ := if x.1.2.2.1 then .X else .Z
              p₂ := if x.1.2.2.2.1 then .X else .Z
              coeff := (x.1.2.2.2.2 : ℝ) }
          (termAmp t) ^ 2 *
            ((if t.u = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.1 else 0) +
             (if t.v = b then (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.1 else 0))).sum) =
        (((l.map fun t =>
          let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
          (if t.1 = b.val then d.2.1 else 0) + (if t.2.1 = b.val then d.2.2.2.2.1 else 0)).sum : ℤ) : ℝ) / 2 +
        (((l.map fun t =>
          let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
          (if t.1 = b.val then d.2.2.1 else 0) + (if t.2.1 = b.val then d.2.2.2.2.2.1 else 0)).sum : ℤ) : ℝ) * Real.sqrt 3 / 2 := by
      intro l; induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hl
        simp only [List.attach_cons, List.map_cons, List.sum_cons, neg_add, Int.cast_add]
        have htl := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        rw [List.map_map]; dsimp only [Function.comp_def]; rw [htl]
        have hsp := cmpSideDelta_spec hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2
        have hdec : decide (0 ≤ (hd.2.2.2.2 : ℝ)) = decide (0 ≤ hd.2.2.2.2) := by
          by_cases h : 0 ≤ hd.2.2.2.2 <;> simp [h]
        have hfin_u : (⟨hd.1, by have := hwf.2.2.2.2.1 hd (hl hd (List.mem_cons_self ..)); omega⟩ = b) ↔ hd.1 = b.val := by
          constructor <;> intro h; exact congrArg Fin.val h; exact Fin.ext h
        have hfin_v : (⟨hd.2.1, (hwf.2.2.2.2.1 hd (hl hd (List.mem_cons_self ..))).2⟩ = b) ↔ hd.2.1 = b.val := by
          constructor <;> intro h; exact congrArg Fin.val h; exact Fin.ext h
        rw [htermAmp_sq]; dsimp only; rw [hdec]
        simp only [hfin_u, hfin_v]
        by_cases hu : hd.1 = b.val <;> by_cases hv : hd.2.1 = b.val <;>
          simp only [hu, hv, ↓reduceIte, zero_add, add_zero, mul_zero, neg_zero, Int.cast_zero, zero_mul, zero_div, mul_add, neg_add, Int.cast_add]
        · linarith only [hsp.2.1, hsp.2.2.2.1]
        · linarith only [hsp.2.1]
        · linarith only [hsp.2.2.2.1]
    rw [List.map_map, sub_eq_add_neg]
    have hsum_eq := hgen Rz.twoLocal (fun _ h => h)
    dsimp only [Function.comp_def]
    rw [hsum_eq]; push_cast; ring
  have hnetConst_eq : netConstShift H = (cRatTot : ℝ) / 160 + (cIrratTot : ℝ) * Real.sqrt 3 / 8 := by
    unfold netConstShift
    have h2 : -((H.twoLocal.map fun t => (termAmp t) ^ 2 * (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.2).sum) =
        (cRat2 : ℝ) / 160 + (cIrrat2 : ℝ) * Real.sqrt 3 / 8 := by
      dsimp only [H]; unfold RealXZInt.toRealXZHam
      dsimp only [cRat2, cIrrat2]
      have hgen : ∀ (l : List (ℕ × ℕ × Bool × Bool × ℤ)) (hl : ∀ t ∈ l, t ∈ Rz.twoLocal),
          -((l.attach.map fun x =>
            let t : TwoLocalXZTerm N :=
              { u := ⟨x.1.1, by have := hwf.2.2.2.2.1 x.1 (hl x.1 x.2); omega⟩
                v := ⟨x.1.2.1, (hwf.2.2.2.2.1 x.1 (hl x.1 x.2)).2⟩
                huv := (hwf.2.2.2.2.1 x.1 (hl x.1 x.2)).1
                p₁ := if x.1.2.2.1 then .X else .Z
                p₂ := if x.1.2.2.2.1 then .X else .Z
                coeff := (x.1.2.2.2.2 : ℝ) }
            (termAmp t) ^ 2 * (cmp2LocalSideEffect t.p₁ t.p₂ (decide (0 ≤ t.coeff))).2.2.2.2).sum) =
          (((l.map fun t => (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.1).sum : ℤ) : ℝ) / 160 +
          (((l.map fun t => (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.2).sum : ℤ) : ℝ) * Real.sqrt 3 / 8 := by
        intro l; induction l with
        | nil => intro _; simp
        | cons hd tl ih =>
          intro hl
          simp only [List.attach_cons, List.map_cons, List.sum_cons, neg_add, Int.cast_add]
          have htl := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
          rw [List.map_map]; dsimp only [Function.comp_def]; rw [htl]
          have hsp := cmpSideDelta_spec hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2
          have hdec : decide (0 ≤ (hd.2.2.2.2 : ℝ)) = decide (0 ≤ hd.2.2.2.2) := by
            by_cases h : 0 ≤ hd.2.2.2.2 <;> simp [h]
          rw [htermAmp_sq]; dsimp only; rw [hdec]
          linarith only [hsp.2.2.2.2]
      rw [List.map_map]; exact hgen Rz.twoLocal (fun _ h => h)
    have hfin_range : ∀ f : ℕ → ℤ, (∑ b : Fin N, (f b.val : ℝ)) = ((((List.range N).map f).sum : ℤ) : ℝ) := fun f => by
      rw [← List.sum_ofFn, Int.cast_list_sum, List.map_map]; congr 1
      apply List.ext_getElem (by simp); intro i hi _; simp [List.getElem_ofFn]
    have hsum_b : ∑ b : Fin N, (netOneLocalZ H b - Real.sqrt 3 * netOneLocalX H b) / 2 =
        ((((List.range N).map aZ).sum : ℤ) : ℝ) / 4 -
        ((((List.range N).map fun b => twoNetX b - bZ b).sum : ℤ) : ℝ) * Real.sqrt 3 / 4 := by
      have hterm : ∀ b : Fin N, (netOneLocalZ H b - Real.sqrt 3 * netOneLocalX H b) / 2 =
          (aZ b.val : ℝ) / 4 - ((twoNetX b.val - bZ b.val : ℤ) : ℝ) * Real.sqrt 3 / 4 := fun b => by
        rw [hnetZ_eq b, hnetX_eq b, Int.cast_sub]; ring
      have hfr2 : (∑ b : Fin N, ((twoNetX b.val - bZ b.val : ℤ) : ℝ)) =
          ((((List.range N).map fun b => twoNetX b - bZ b).sum : ℤ) : ℝ) := hfin_range (fun b => twoNetX b - bZ b)
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
      rw [hfin_range aZ, hfr2]
    have hcs_H : H.constShift = (Rz.constShift : ℝ) := rfl
    dsimp only [cRatTot, cIrratTot]
    rw [hcs_H, hsum_b]
    push_cast; linarith only [h2]
  -- 4. Direct Weyl bound `opNormBound (H_sim_rounded - H_sim_exact) (1 / 4)`:
  let H_sim_exact : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ :=
    ((s ^ 2 : ℝ) : ℂ) • cmpGlobalH0 N + (s : ℂ) • cmpGlobalVm H + cmpGlobalVe H
  let H_sim_rounded : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ :=
    (((K_sc : ℝ)⁻¹ : ℝ) : ℂ) • (G.toSignedHeisHam hwf').toMatrix
  have hKsc_mat : (G.toSignedHeisHam hwf').toMatrix = ((K_sc : ℝ) : ℂ) • H_sim_rounded := by
    dsimp only [H_sim_rounded]; rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hKscR_pos.ne', Complex.ofReal_one, one_smul]
  have hdiff_eq : H_sim_rounded - H_sim_exact =
      ((((cIrratTot : ℝ) / 8) * ((r3 : ℝ) / (P : ℝ) - Real.sqrt 3) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ) +
      (∑ b : Fin N,
        (((((twoNetX b.val : ℝ) / 6) * ((r3 : ℝ) / (P : ℝ) - Real.sqrt 3) : ℝ) : ℂ) •
            heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 3) +
         ((((((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ) / 12) * ((r3 : ℝ) / (P : ℝ) - Real.sqrt 3) : ℝ) : ℂ) •
            heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 2)))) +
      (Rz.twoLocal.attach.map fun x =>
        let t : TwoLocalXZTerm N :=
          { u := ⟨x.1.1, by have := hwf.2.2.2.2.1 x.1 x.2; omega⟩
            v := ⟨x.1.2.1, (hwf.2.2.2.2.1 x.1 x.2).2⟩
            huv := (hwf.2.2.2.2.1 x.1 x.2).1
            p₁ := if x.1.2.2.1 then .X else .Z
            p₂ := if x.1.2.2.2.1 then .X else .Z
            coeff := (x.1.2.2.2.2 : ℝ) }
        let a := cmpAmpNat P2 r3_2 x.1.2.2.1 x.1.2.2.2.1 (decide (0 ≤ x.1.2.2.2.2)) x.1.2.2.2.2.natAbs
        (((s : ℝ) * ((a : ℝ) / (P : ℝ) - termAmp t) : ℝ) : ℂ) •
          ∑ i : Fin 4, ∑ j : Fin 4,
            (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
              heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j)).sum := by
    -- Expand `H_sim_rounded = ((K_sc)⁻¹) • (G.constShift • 1 + edgeListMat intra + edgeListMat inter)`!
    have hKinv : (K_sc : ℝ) ≠ 0 := hKscR_pos.ne'
    have hsq3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hmat_G : (G.toSignedHeisHam hwf').toMatrix =
        ((G.constShift : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ) +
        (G.edges.map fun e =>
          if h : e.1 < 4 * N ∧ e.2.1 < 4 * N then
            ((e.2.2 : ℝ) : ℂ) • heisenberg (4 * N) ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩
          else 0).sum := by
      unfold GridHeisInt.toSignedHeisHam SignedHeisHam.toMatrix
      congr 1; rw [List.map_map]
      have hgen : ∀ (l : List (ℕ × ℕ × ℤ)) (hl : ∀ e ∈ l, e ∈ G.edges),
          (l.attach.map fun x =>
            ((x.1.2.2 : ℝ) : ℂ) • heisenberg (4 * N) ⟨x.1.1, by have := hwf'.2.2.1 x.1 (hl x.1 x.2); change x.1.1 < x.1.2.1 ∧ x.1.2.1 < 4 * N ∧ _ at this; omega⟩
              ⟨x.1.2.1, (hwf'.2.2.1 x.1 (hl x.1 x.2)).2.1⟩).sum =
          (l.map fun e => if h : e.1 < 4 * N ∧ e.2.1 < 4 * N then ((e.2.2 : ℝ) : ℂ) • heisenberg (4 * N) ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ else 0).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons hd tl ih =>
          intro hl
          have hhd := hwf'.2.2.1 hd (hl hd (List.mem_cons_self ..))
          have hbd : hd.1 < 4 * N ∧ hd.2.1 < 4 * N := ⟨by change hd.1 < hd.2.1 ∧ hd.2.1 < 4 * N ∧ _ at hhd; omega, hhd.2.1⟩
          simp only [List.attach_cons, List.map_cons, List.sum_cons, hbd, ↓reduceDIte]
          congr 1
          rw [List.map_map]; exact ih (fun e he => hl e (List.mem_cons_of_mem _ he))
      exact hgen G.edges (fun _ h => h)
    let edgeOp : (ℕ × ℕ × ℤ) → Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ := fun e =>
      if h : e.1 < 4 * N ∧ e.2.1 < 4 * N then ((e.2.2 : ℝ) : ℂ) • heisenberg (4 * N) ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩ else 0
    have hmap_flat : ∀ {α : Type} (l : List α) (f : α → List (ℕ × ℕ × ℤ)),
        ((l.flatMap f).map edgeOp).sum = (l.map fun a => ((f a).map edgeOp).sum).sum := by
      intro α l f; induction l with | nil => simp | cons a tl ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    have hbe : ∀ (b : Fin N) (k : ℕ) (hk : k < 4), (⟨4 * b.val + k, by omega⟩ : Fin (4 * N)) = blockEmb 4 N b ⟨k, hk⟩ := fun b k hk => by
      apply Fin.ext; simp [blockEmb]
    have hfin_sum : ∀ (f : ℕ → Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ),
        ((List.range N).map f).sum = ∑ b : Fin N, f b.val := fun f => by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp); intro i hi _; simp [List.getElem_ofFn]
    have hG_split : (G.toSignedHeisHam hwf').toMatrix =
        ((K_sc : ℝ) : ℂ) • (((((cRatTot : ℝ) / 160 + (cIrratTot : ℝ) * ((r3 : ℝ) / (P : ℝ)) / 8 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ)) +
          ((s ^ 2 : ℝ) : ℂ) • cmpGlobalH0 N +
          ∑ b : Fin N,
            ((((twoNetX b.val : ℝ) * ((r3 : ℝ) / (P : ℝ)) / 6 : ℝ) : ℂ) • heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 3) +
             ((-(aZ b.val : ℝ) / 4 + ((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ) * ((r3 : ℝ) / (P : ℝ)) / 12 : ℝ) : ℂ) • heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 2)) +
          (Rz.twoLocal.attach.map fun x =>
            let t : TwoLocalXZTerm N :=
              { u := ⟨x.1.1, by have := hwf.2.2.2.2.1 x.1 x.2; omega⟩
                v := ⟨x.1.2.1, (hwf.2.2.2.2.1 x.1 x.2).2⟩
                huv := (hwf.2.2.2.2.1 x.1 x.2).1
                p₁ := if x.1.2.2.1 then .X else .Z
                p₂ := if x.1.2.2.2.1 then .X else .Z
                coeff := (x.1.2.2.2.2 : ℝ) }
            let a := cmpAmpNat P2 r3_2 x.1.2.2.1 x.1.2.2.2.1 (decide (0 ≤ x.1.2.2.2.2)) x.1.2.2.2.2.natAbs
            (((s : ℝ) * ((a : ℝ) / (P : ℝ)) : ℝ) : ℂ) •
              ∑ i : Fin 4, ∑ j : Fin 4,
                (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
                  heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j)).sum) := by
      rw [hmat_G]
      change ((G.constShift : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ) + ((G.edges).map edgeOp).sum = _
      have hedges_app : G.edges =
          ((List.range N).flatMap fun b =>
            let wBase : ℤ := (480 * P * s * s : ℕ)
            let w02 : ℤ := wBase - 120 * (P : ℤ) * aZ b + 40 * (r3 : ℤ) * (twoNetX b - 3 * bZ b)
            let w03 : ℤ := wBase + 80 * (r3 : ℤ) * twoNetX b
            [(4 * b, 4 * b + 1, wBase), (4 * b, 4 * b + 2, w02), (4 * b, 4 * b + 3, w03),
             (4 * b + 1, 4 * b + 2, wBase), (4 * b + 1, 4 * b + 3, wBase), (4 * b + 2, 4 * b + 3, wBase)]) ++
          (Rz.twoLocal.flatMap fun t =>
            let a := cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs
            if a = 0 then []
            else (cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e =>
              (4 * t.1 + e.1, 4 * t.2.1 + e.2.1, ((480 * s * a : ℕ) : ℤ) * e.2.2)) := rfl
      rw [hedges_app, List.map_append, List.sum_append]
      -- Simplify intra-block sum + `2880 * P * N * s^2` into `K_sc • (s^2 • cmpGlobalH0 N + ∑ b, ...)`
      have hintra_eq : (((List.range N).flatMap fun b =>
          let wBase : ℤ := (480 * P * s * s : ℕ)
          let w02 : ℤ := wBase - 120 * (P : ℤ) * aZ b + 40 * (r3 : ℤ) * (twoNetX b - 3 * bZ b)
          let w03 : ℤ := wBase + 80 * (r3 : ℤ) * twoNetX b
          [(4 * b, 4 * b + 1, wBase), (4 * b, 4 * b + 2, w02), (4 * b, 4 * b + 3, w03),
           (4 * b + 1, 4 * b + 2, wBase), (4 * b + 1, 4 * b + 3, wBase), (4 * b + 2, 4 * b + 3, wBase)]).map edgeOp).sum +
          (((2880 * P * N * s * s : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ) =
          ((K_sc : ℝ) : ℂ) • (((s ^ 2 : ℝ) : ℂ) • cmpGlobalH0 N +
            ∑ b : Fin N,
              ((((twoNetX b.val : ℝ) * ((r3 : ℝ) / (P : ℝ)) / 6 : ℝ) : ℂ) • heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 3) +
               ((-(aZ b.val : ℝ) / 4 + ((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ) * ((r3 : ℝ) / (P : ℝ)) / 12 : ℝ) : ℂ) • heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 2))) := by
        rw [hmap_flat, hfin_sum]
        have h1N : (((2880 * P * N * s * s : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ) =
            ∑ _b : Fin N, (((2880 * P * s * s : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
          congr 1; push_cast; ring
        rw [h1N, ← Finset.sum_add_distrib, smul_add, smul_smul, Finset.smul_sum]
        unfold cmpGlobalH0; rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hcmpH0 : (cmpH0 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℂ) =
            heisenberg 4 0 1 + heisenberg 4 0 2 + heisenberg 4 0 3 +
            heisenberg 4 1 2 + heisenberg 4 1 3 + heisenberg 4 2 3 +
            (6 : ℂ) • (1 : Matrix (Fin (2 ^ 4)) (Fin (2 ^ 4)) ℂ) := rfl
        rw [hcmpH0]
        have h4b0 : 4 * b.val < 4 * N := by omega
        have h4b : ∀ k < 4, 4 * b.val + k < 4 * N := fun k hk => by omega
        have hbe0 : (⟨4 * b.val, h4b0⟩ : Fin (4 * N)) = blockEmb 4 N b 0 := by apply Fin.ext; simp [blockEmb]
        simp only [edgeOp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          h4b0, h4b 1 (by decide), h4b 2 (by decide), h4b 3 (by decide),
          and_self, ↓reduceDIte, hbe0, hbe b 1 (by decide), hbe b 2 (by decide), hbe b 3 (by decide),
          embedOp_add, embedOp_smul, embedOp_one, embedOp_heisenberg,
          smul_add, smul_smul]
        have hc_base : (((480 * P * s * s : ℕ) : ℝ) : ℂ) = ((K_sc : ℝ) : ℂ) * ((s ^ 2 : ℝ) : ℂ) :=
          (show ∀ (p s' : ℕ), (((480 * p * s' * s' : ℕ) : ℝ) : ℂ) = ((480 * p : ℕ) : ℝ) * ((s' ^ 2 : ℝ) : ℂ) from
            fun p s' => by push_cast; ring) P s
        have hc_1 : (((2880 * P * s * s : ℕ) : ℝ) : ℂ) = ((K_sc : ℝ) : ℂ) * ((s ^ 2 : ℝ) : ℂ) * 6 :=
          (show ∀ (p s' : ℕ), (((2880 * p * s' * s' : ℕ) : ℝ) : ℂ) = ((480 * p : ℕ) : ℝ) * ((s' ^ 2 : ℝ) : ℂ) * 6 from
            fun p s' => by push_cast; ring) P s
        have hc_03 : (((((480 * P * s * s : ℕ) : ℤ) + 80 * (r3 : ℤ) * twoNetX b.val : ℤ) : ℝ) : ℂ) =
            ((K_sc : ℝ) : ℂ) * ((s ^ 2 : ℝ) : ℂ) + ((K_sc : ℝ) : ℂ) * (((twoNetX b.val : ℝ) * ((r3 : ℝ) / (P : ℝ)) / 6 : ℝ) : ℂ) :=
          (show ∀ (p s' r3' : ℕ) (_hp : (p : ℝ) ≠ 0) (tx : ℤ),
              (((((480 * p * s' * s' : ℕ) : ℤ) + 80 * (r3' : ℤ) * tx : ℤ) : ℝ) : ℂ) =
                (((480 * p : ℕ) : ℝ) : ℂ) * ((s' ^ 2 : ℝ) : ℂ) + (((480 * p : ℕ) : ℝ) : ℂ) * (((tx : ℝ) * ((r3' : ℝ) / (p : ℝ)) / 6 : ℝ) : ℂ) from
            fun p s' r3' hp tx => by
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
              congr 1; push_cast; field_simp [hp]; ring) P s r3 hPR_pos.ne' (twoNetX b.val)
        have hc_02 : (((((480 * P * s * s : ℕ) : ℤ) - 120 * (P : ℤ) * aZ b.val + 40 * (r3 : ℤ) * (twoNetX b.val - 3 * bZ b.val) : ℤ) : ℝ) : ℂ) =
            ((K_sc : ℝ) : ℂ) * ((s ^ 2 : ℝ) : ℂ) +
              ((K_sc : ℝ) : ℂ) * (((-(aZ b.val : ℝ) / 4 + ((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ) * ((r3 : ℝ) / (P : ℝ)) / 12 : ℝ) : ℂ)) :=
          (show ∀ (p s' r3' : ℕ) (_hp : (p : ℝ) ≠ 0) (tx az bz : ℤ),
              (((((480 * p * s' * s' : ℕ) : ℤ) - 120 * (p : ℤ) * az + 40 * (r3' : ℤ) * (tx - 3 * bz) : ℤ) : ℝ) : ℂ) =
                (((480 * p : ℕ) : ℝ) : ℂ) * ((s' ^ 2 : ℝ) : ℂ) +
                  (((480 * p : ℕ) : ℝ) : ℂ) * (((-(az : ℝ) / 4 + ((tx - 3 * bz : ℤ) : ℝ) * ((r3' : ℝ) / (p : ℝ)) / 12 : ℝ) : ℂ)) from
            fun p s' r3' hp tx az bz => by
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
              congr 1; push_cast; field_simp [hp]; ring) P s r3 hPR_pos.ne' (twoNetX b.val) (aZ b.val) (bZ b.val)
        have hf1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
        have hf2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
        have hf3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
        simp only [Int.cast_natCast, hf1, hf2, hf3]
        set H01 := heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 1)
        set H02 := heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 2)
        set H03 := heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 3)
        set H12 := heisenberg (4 * N) (blockEmb 4 N b 1) (blockEmb 4 N b 2)
        set H13 := heisenberg (4 * N) (blockEmb 4 N b 1) (blockEmb 4 N b 3)
        set H23 := heisenberg (4 * N) (blockEmb 4 N b 2) (blockEmb 4 N b 3)
        set I1 : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ := 1
        clear_value H01 H02 H03 H12 H13 H23 I1
        rw [hc_base, hc_1, hc_02, hc_03, add_smul, add_smul]
        abel
      -- Simplify inter-block sum:
      have hinter_eq : ((Rz.twoLocal.flatMap fun t =>
          let a := cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs
          if a = 0 then []
          else (cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e =>
            (4 * t.1 + e.1, 4 * t.2.1 + e.2.1, ((480 * s * a : ℕ) : ℤ) * e.2.2)).map edgeOp).sum =
          ((K_sc : ℝ) : ℂ) • (Rz.twoLocal.attach.map fun x =>
            let t : TwoLocalXZTerm N :=
              { u := ⟨x.1.1, by have := hwf.2.2.2.2.1 x.1 x.2; omega⟩
                v := ⟨x.1.2.1, (hwf.2.2.2.2.1 x.1 x.2).2⟩
                huv := (hwf.2.2.2.2.1 x.1 x.2).1
                p₁ := if x.1.2.2.1 then .X else .Z
                p₂ := if x.1.2.2.2.1 then .X else .Z
                coeff := (x.1.2.2.2.2 : ℝ) }
            let a := cmpAmpNat P2 r3_2 x.1.2.2.1 x.1.2.2.2.1 (decide (0 ≤ x.1.2.2.2.2)) x.1.2.2.2.2.natAbs
            (((s : ℝ) * ((a : ℝ) / (P : ℝ)) : ℝ) : ℂ) •
              ∑ i : Fin 4, ∑ j : Fin 4,
                (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
                  heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j)).sum := by
        rw [hmap_flat]
        have hgen : ∀ (l : List (ℕ × ℕ × Bool × Bool × ℤ)) (hl : ∀ t ∈ l, t ∈ Rz.twoLocal),
            (l.map fun t =>
              ((if cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs = 0 then []
                else (cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e =>
                  (4 * t.1 + e.1, 4 * t.2.1 + e.2.1, ((480 * s * cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs : ℕ) : ℤ) * e.2.2)).map edgeOp).sum).sum =
            ((K_sc : ℝ) : ℂ) • (l.attach.map fun x =>
              let t : TwoLocalXZTerm N :=
                { u := ⟨x.1.1, by have := hwf.2.2.2.2.1 x.1 (hl x.1 x.2); omega⟩
                  v := ⟨x.1.2.1, (hwf.2.2.2.2.1 x.1 (hl x.1 x.2)).2⟩
                  huv := (hwf.2.2.2.2.1 x.1 (hl x.1 x.2)).1
                  p₁ := if x.1.2.2.1 then .X else .Z
                  p₂ := if x.1.2.2.2.1 then .X else .Z
                  coeff := (x.1.2.2.2.2 : ℝ) }
              let a := cmpAmpNat P2 r3_2 x.1.2.2.1 x.1.2.2.2.1 (decide (0 ≤ x.1.2.2.2.2)) x.1.2.2.2.2.natAbs
              (((s : ℝ) * ((a : ℝ) / (P : ℝ)) : ℝ) : ℂ) •
                ∑ i : Fin 4, ∑ j : Fin 4,
                  (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
                    heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j)).sum := by
          intro l; induction l with
          | nil => intro _; simp
          | cons hd tl ih =>
            intro hl
            simp only [List.attach_cons, List.map_cons, List.sum_cons, smul_add]
            have htl := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
            rw [List.map_map]; dsimp only [Function.comp_def]; rw [htl]
            refine congrArg (· + _) ?_
            set a := cmpAmpNat P2 r3_2 hd.2.2.1 hd.2.2.2.1 (decide (0 ≤ hd.2.2.2.2)) hd.2.2.2.2.natAbs
            have hdec : decide (0 ≤ (hd.2.2.2.2 : ℝ)) = decide (0 ≤ hd.2.2.2.2) := by
              by_cases h : 0 ≤ hd.2.2.2.2 <;> simp [h]
            rw [hdec]
            by_cases ha0 : a = 0
            · simp [ha0]
            · simp only [ha0, ↓reduceIte, List.map_map]
              have hhd_bd := hwf.2.2.2.2.1 hd (hl hd (List.mem_cons_self ..))
              let uF : Fin N := ⟨hd.1, by omega⟩
              let vF : Fin N := ⟨hd.2.1, hhd_bd.2⟩
              have hsum_a := cmpAlphaEntries_sum_eq uF vF hhd_bd.1 hd.2.2.1 hd.2.2.2.1 (decide (0 ≤ hd.2.2.2.2)) ((480 * s * a : ℕ) : ℝ)
              rw [smul_smul]
              have hcoef : ((K_sc : ℝ) : ℂ) * (((s : ℝ) * ((a : ℝ) / (P : ℝ)) : ℝ) : ℂ) = (((480 * s * a : ℕ) : ℝ) : ℂ) := by
                dsimp only [K_sc]; rw [← Complex.ofReal_mul]; congr 1; push_cast; field_simp [hPR_pos.ne']
              rw [hcoef, ← hsum_a]
              have hattach_eq : ((cmpAlphaEntries hd.2.2.1 hd.2.2.2.1 (decide (0 ≤ hd.2.2.2.2))).map
                  (edgeOp ∘ fun e => (4 * hd.1 + e.1, 4 * hd.2.1 + e.2.1, ((480 * s * a : ℕ) : ℤ) * e.2.2))) =
                  (cmpAlphaEntries hd.2.2.1 hd.2.2.2.1 (decide (0 ≤ hd.2.2.2.2))).attach.map (fun ⟨e, _⟩ =>
                    edgeOp (4 * hd.1 + e.1, 4 * hd.2.1 + e.2.1, ((480 * s * a : ℕ) : ℤ) * e.2.2)) := by
                rw [List.map_attach_eq_pmap, List.pmap_eq_map]; rfl
              rw [hattach_eq]
              refine congrArg List.sum (List.map_congr_left fun ⟨e, he⟩ _ => ?_)
              have heb : e.1 < 4 ∧ e.2.1 < 4 := by
                cases h1 : hd.2.2.1 <;> cases h2 : hd.2.2.2.1 <;> cases h3 : decide (0 ≤ hd.2.2.2.2) <;>
                  (rw [h1, h2, h3] at he;
                   simp only [cmpAlphaEntries, List.mem_cons, List.not_mem_nil, or_false] at he;
                   rcases he with rfl|rfl|rfl|rfl <;> decide)
              have hlt4 : 4 * hd.1 + e.1 < 4 * N ∧ 4 * hd.2.1 + e.2.1 < 4 * N := ⟨by omega, by omega⟩
              simp only [edgeOp, hlt4, and_self, ↓reduceDIte]
              congr 1; push_cast; ring
        exact hgen Rz.twoLocal (fun _ h => h)
      have hconst_split : ((G.constShift : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ) =
          (((2880 * P * N * s * s : ℕ) : ℝ) : ℂ) • 1 +
          ((K_sc : ℝ) : ℂ) • ((((cRatTot : ℝ) / 160 + (cIrratTot : ℝ) * ((r3 : ℝ) / (P : ℝ)) / 8 : ℝ) : ℂ) • 1) := by
        rw [smul_smul, ← add_smul]; congr 1
        exact (show ∀ (p s' r3' n' : ℕ) (_hp : (p : ℝ) ≠ 0) (cr ci : ℤ),
            (((((2880 * p * n' * s' * s' : ℕ) : ℤ) + 3 * (p : ℤ) * cr + 60 * (r3' : ℤ) * ci : ℤ) : ℝ) : ℂ) =
              (((2880 * p * n' * s' * s' : ℕ) : ℝ) : ℂ) +
                (((480 * p : ℕ) : ℝ) : ℂ) * (((cr : ℝ) / 160 + (ci : ℝ) * ((r3' : ℝ) / (p : ℝ)) / 8 : ℝ) : ℂ) from
          fun p s' r3' n' hp cr ci => by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_add]; congr 1
            push_cast; field_simp [hp]; ring) P s r3 N hPR_pos.ne' cRatTot cIrratTot
      rw [hconst_split, hinter_eq, smul_add, smul_add, smul_add]
      rw [show ∀ (A B C D : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ),
          (A + B) + (C + D) = B + (C + A) + D by intros; abel, hintra_eq, smul_add]
      abel
    have hrounded_eq : H_sim_rounded =
        ((((cRatTot : ℝ) / 160 + (cIrratTot : ℝ) * ((r3 : ℝ) / (P : ℝ)) / 8 : ℝ) : ℂ) • 1) +
          ((s ^ 2 : ℝ) : ℂ) • cmpGlobalH0 N +
          ∑ b : Fin N,
            ((((twoNetX b.val : ℝ) * ((r3 : ℝ) / (P : ℝ)) / 6 : ℝ) : ℂ) • heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 3) +
             (((-(aZ b.val : ℝ) / 4 + ((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ) * ((r3 : ℝ) / (P : ℝ)) / 12 : ℝ) : ℂ) • heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 2))) +
          (Rz.twoLocal.attach.map fun x =>
            let t : TwoLocalXZTerm N :=
              { u := ⟨x.1.1, by have := hwf.2.2.2.2.1 x.1 x.2; omega⟩
                v := ⟨x.1.2.1, (hwf.2.2.2.2.1 x.1 x.2).2⟩
                huv := (hwf.2.2.2.2.1 x.1 x.2).1
                p₁ := if x.1.2.2.1 then .X else .Z
                p₂ := if x.1.2.2.2.1 then .X else .Z
                coeff := (x.1.2.2.2.2 : ℝ) }
            let a := cmpAmpNat P2 r3_2 x.1.2.2.1 x.1.2.2.2.1 (decide (0 ≤ x.1.2.2.2.2)) x.1.2.2.2.2.natAbs
            (((s : ℝ) * ((a : ℝ) / (P : ℝ)) : ℝ) : ℂ) •
              ∑ i : Fin 4, ∑ j : Fin 4,
                (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
                  heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j)).sum := by
      dsimp only [H_sim_rounded]; rw [hG_split, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hKinv, Complex.ofReal_one, one_smul]
    rw [hrounded_eq]
    dsimp only [H_sim_exact, cmpGlobalVe, cmpGlobalVm]
    have hconst_sub : ((((cRatTot : ℝ) / 160 + (cIrratTot : ℝ) * ((r3 : ℝ) / (P : ℝ)) / 8 : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ)) -
        ((netConstShift H : ℝ) : ℂ) • 1 =
        ((((cIrratTot : ℝ) / 8) * ((r3 : ℝ) / (P : ℝ) - Real.sqrt 3) : ℝ) : ℂ) • 1 := by
      rw [← sub_smul, ← Complex.ofReal_sub, hnetConst_eq]; congr 2; ring
    have hve_sub : (∑ b : Fin N,
          ((((twoNetX b.val : ℝ) * ((r3 : ℝ) / (P : ℝ)) / 6 : ℝ) : ℂ) • heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 3) +
           (((-(aZ b.val : ℝ) / 4 + ((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ) * ((r3 : ℝ) / (P : ℝ)) / 12 : ℝ) : ℂ) • heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 2)))) -
        (∑ b : Fin N,
          (((netOneLocalX H b / Real.sqrt 3 : ℝ) : ℂ) • heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 3) +
           (((netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2 : ℝ) : ℂ) • heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 2))) =
        ∑ b : Fin N,
          (((((twoNetX b.val : ℝ) / 6) * ((r3 : ℝ) / (P : ℝ) - Real.sqrt 3) : ℝ) : ℂ) • heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 3) +
           ((((((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ) / 12) * ((r3 : ℝ) / (P : ℝ) - Real.sqrt 3) : ℝ) : ℂ) • heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 2))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1 : (twoNetX b.val : ℝ) * ((r3 : ℝ) / (P : ℝ)) / 6 - netOneLocalX H b / Real.sqrt 3 =
          ((twoNetX b.val : ℝ) / 6) * ((r3 : ℝ) / (P : ℝ) - Real.sqrt 3) := by
        rw [hnetX_eq b]; field_simp [hsq3]; ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
      have h2 : (-(aZ b.val : ℝ) / 4 + ((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ) * ((r3 : ℝ) / (P : ℝ)) / 12) -
          (netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2 =
          (((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ) / 12) * ((r3 : ℝ) / (P : ℝ) - Real.sqrt 3) := by
        rw [hnetX_eq b, hnetZ_eq b]; push_cast; field_simp [hsq3]; ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
      have hc1 : ((((twoNetX b.val : ℝ) * ((r3 : ℝ) / (P : ℝ)) / 6 : ℝ) : ℂ) - ((netOneLocalX H b / Real.sqrt 3 : ℝ) : ℂ)) =
          ((((twoNetX b.val : ℝ) / 6) * ((r3 : ℝ) / (P : ℝ) - Real.sqrt 3) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sub, h1]
      have hc2 : (((-(aZ b.val : ℝ) / 4 + ((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ) * ((r3 : ℝ) / (P : ℝ)) / 12 : ℝ) : ℂ) -
          (((netOneLocalX H b / Real.sqrt 3 - netOneLocalZ H b) / 2 : ℝ) : ℂ)) =
          ((((((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ) / 12) * ((r3 : ℝ) / (P : ℝ) - Real.sqrt 3) : ℝ) : ℂ)) := by
        rw [← Complex.ofReal_sub, h2]
      rw [← hc1, ← hc2, sub_smul, sub_smul]; abel
    have hvm_sub : (Rz.twoLocal.attach.map fun x =>
          let t : TwoLocalXZTerm N :=
            { u := ⟨x.1.1, by have := hwf.2.2.2.2.1 x.1 x.2; omega⟩
              v := ⟨x.1.2.1, (hwf.2.2.2.2.1 x.1 x.2).2⟩
              huv := (hwf.2.2.2.2.1 x.1 x.2).1
              p₁ := if x.1.2.2.1 then .X else .Z
              p₂ := if x.1.2.2.2.1 then .X else .Z
              coeff := (x.1.2.2.2.2 : ℝ) }
          let a := cmpAmpNat P2 r3_2 x.1.2.2.1 x.1.2.2.2.1 (decide (0 ≤ x.1.2.2.2.2)) x.1.2.2.2.2.natAbs
          (((s : ℝ) * ((a : ℝ) / (P : ℝ)) : ℝ) : ℂ) •
            ∑ i : Fin 4, ∑ j : Fin 4,
              (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
                heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j)).sum -
        (s : ℂ) • (H.twoLocal.map termVm).sum =
        (Rz.twoLocal.attach.map fun x =>
          let t : TwoLocalXZTerm N :=
            { u := ⟨x.1.1, by have := hwf.2.2.2.2.1 x.1 x.2; omega⟩
              v := ⟨x.1.2.1, (hwf.2.2.2.2.1 x.1 x.2).2⟩
              huv := (hwf.2.2.2.2.1 x.1 x.2).1
              p₁ := if x.1.2.2.1 then .X else .Z
              p₂ := if x.1.2.2.2.1 then .X else .Z
              coeff := (x.1.2.2.2.2 : ℝ) }
          let a := cmpAmpNat P2 r3_2 x.1.2.2.1 x.1.2.2.2.1 (decide (0 ≤ x.1.2.2.2.2)) x.1.2.2.2.2.natAbs
          (((s : ℝ) * ((a : ℝ) / (P : ℝ) - termAmp t) : ℝ) : ℂ) •
            ∑ i : Fin 4, ∑ j : Fin 4,
              (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
                heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j)).sum := by
      unfold H RealXZInt.toRealXZHam
      rw [List.map_map]
      have hgen : ∀ (l : List { t // t ∈ Rz.twoLocal }),
          (l.map fun x =>
            let t : TwoLocalXZTerm N :=
              { u := ⟨x.1.1, by have := hwf.2.2.2.2.1 x.1 x.2; omega⟩
                v := ⟨x.1.2.1, (hwf.2.2.2.2.1 x.1 x.2).2⟩
                huv := (hwf.2.2.2.2.1 x.1 x.2).1
                p₁ := if x.1.2.2.1 then .X else .Z
                p₂ := if x.1.2.2.2.1 then .X else .Z
                coeff := (x.1.2.2.2.2 : ℝ) }
            let a := cmpAmpNat P2 r3_2 x.1.2.2.1 x.1.2.2.2.1 (decide (0 ≤ x.1.2.2.2.2)) x.1.2.2.2.2.natAbs
            (((s : ℝ) * ((a : ℝ) / (P : ℝ)) : ℝ) : ℂ) •
              ∑ i : Fin 4, ∑ j : Fin 4,
                (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
                  heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j)).sum -
          (s : ℂ) • (l.map (termVm ∘ fun x =>
            ({ u := ⟨x.1.1, by have := hwf.2.2.2.2.1 x.1 x.2; omega⟩
               v := ⟨x.1.2.1, (hwf.2.2.2.2.1 x.1 x.2).2⟩
               huv := (hwf.2.2.2.2.1 x.1 x.2).1
               p₁ := if x.1.2.2.1 then .X else .Z
               p₂ := if x.1.2.2.2.1 then .X else .Z
               coeff := (x.1.2.2.2.2 : ℝ) } : TwoLocalXZTerm N))).sum =
          (l.map fun x =>
            let t : TwoLocalXZTerm N :=
              { u := ⟨x.1.1, by have := hwf.2.2.2.2.1 x.1 x.2; omega⟩
                v := ⟨x.1.2.1, (hwf.2.2.2.2.1 x.1 x.2).2⟩
                huv := (hwf.2.2.2.2.1 x.1 x.2).1
                p₁ := if x.1.2.2.1 then .X else .Z
                p₂ := if x.1.2.2.2.1 then .X else .Z
                coeff := (x.1.2.2.2.2 : ℝ) }
            let a := cmpAmpNat P2 r3_2 x.1.2.2.1 x.1.2.2.2.1 (decide (0 ≤ x.1.2.2.2.2)) x.1.2.2.2.2.natAbs
            (((s : ℝ) * ((a : ℝ) / (P : ℝ) - termAmp t) : ℝ) : ℂ) •
              ∑ i : Fin 4, ∑ j : Fin 4,
                (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
                  heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j)).sum := by
        intro l; induction l with
        | nil => simp
        | cons x tl ih =>
          simp only [List.map_cons, List.sum_cons, smul_add, Function.comp_apply, termVm]
          rw [show ∀ A B C D : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ, (A + B) - (C + D) = (A - C) + (B - D) by intros; abel, ih]
          refine congrArg (· + _) ?_
          rw [smul_smul, ← sub_smul]
          refine congrArg (· • _) ?_
          push_cast; ring
      exact hgen Rz.twoLocal.attach
    rw [show ∀ A B C D E F G0 : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ,
        (A + B + C + D) - (B + E + (F + G0)) = (A - F) + (C - G0) + (D - E) by intros; abel,
        hconst_sub, hve_sub, hvm_sub]
  -- Bound `∑_b |twoNetX b|`, `∑_b |aZ b|`, `∑_b |bZ b|`, `|cIrratTot|`, `|cRatTot|`!
  have hsum_twoNetX : ((List.range N).map fun b => (twoNetX b).natAbs).sum ≤ 2 * sum1 + sum2 := by
    have h1 : ∀ l : List ℕ, (l.map fun b => (twoNetX b).natAbs).sum ≤
        (l.map fun b => 2 * (Rz.oneLocalX[b]?.getD 0).natAbs).sum +
        (l.map fun b => (Rz.twoLocal.map fun t =>
          let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
          (if t.1 = b then d.1.natAbs else 0) + (if t.2.1 = b then d.2.2.2.1.natAbs else 0)).sum).sum := by
      intro l; induction l with
      | nil => simp
      | cons b tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hab := Int.natAbs_add_le (2 * Rz.oneLocalX[b]?.getD 0)
          (Rz.twoLocal.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
            (if t.1 = b then d.1 else 0) + (if t.2.1 = b then d.2.2.2.1 else 0)).sum
        rw [Int.natAbs_mul] at hab
        have hlist : ∀ ts : List (ℕ × ℕ × Bool × Bool × ℤ),
            ((ts.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
              (if t.1 = b then d.1 else 0) + (if t.2.1 = b then d.2.2.2.1 else 0)).sum).natAbs ≤
            (ts.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
              (if t.1 = b then d.1.natAbs else 0) + (if t.2.1 = b then d.2.2.2.1.natAbs else 0)).sum := by
          intro ts; induction ts with
          | nil => simp
          | cons t rest ihr =>
            simp only [List.map_cons, List.sum_cons]
            refine le_trans (Int.natAbs_add_le _ _) ?_
            have h2 := Int.natAbs_add_le (if t.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).1 else 0) (if t.2.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.1 else 0)
            have h3 : (if t.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).1 else 0).natAbs = if t.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).1.natAbs else 0 := by split_ifs <;> simp
            have h4 : (if t.2.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.1 else 0).natAbs = if t.2.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.1.natAbs else 0 := by split_ifs <;> simp
            dsimp only at *; omega
        have := hlist Rz.twoLocal; change (2 * Rz.oneLocalX[b]?.getD 0 + _).natAbs + _ ≤ _
        dsimp only at hab this ih ⊢; change _ ≤ 2 * _ + _ at hab; omega
    have h2 : ((List.range N).map fun b => 2 * (Rz.oneLocalX[b]?.getD 0).natAbs).sum ≤ 2 * sum1 := by
      have hmap : ((List.range N).map fun b => 2 * (Rz.oneLocalX[b]?.getD 0).natAbs) = (Rz.oneLocalX.map Int.natAbs).map (2 * ·) := by
        apply List.ext_getElem (by simp [N, hwf.2.2.1]); intro i hi _
        have hiN : i < N := by simpa using hi
        simp [List.getElem?_eq_getElem (by rw [hwf.2.2.1]; exact hiN)]
      rw [hmap, List.sum_map_mul_left, List.map_id']; dsimp only [sum1]; omega
    have hswap : ∀ (ts : List (ℕ × ℕ × Bool × Bool × ℤ)) (f : (ℕ × ℕ × Bool × Bool × ℤ) → ℕ → ℕ),
        ((List.range N).map fun b => (ts.map fun t => f t b).sum).sum =
        (ts.map fun t => ((List.range N).map fun b => f t b).sum).sum := by
      intro ts f; induction ts with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hadd : ∀ (l : List ℕ) (g1 g2 : ℕ → ℕ), (l.map fun b => g1 b + g2 b).sum = (l.map g1).sum + (l.map g2).sum := by
          intro l g1 g2; induction l with | nil => simp | cons x xs ihl => simp [ihl]; omega
        rw [hadd, ih]
    have hind_le : ∀ (q v : ℕ), ((List.range N).map fun b => if q = b then v else 0).sum ≤ v := fun q v => by
      have hgen : ∀ n, ((List.range n).map fun b => if q = b then v else 0).sum = if q < n then v else 0 := by
        intro n; induction n with
        | zero => simp
        | succ n ihn =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ihn]
          by_cases hqn : q = n
          · subst hqn; simp
          · by_cases hlt : q < n
            · have hlt' : q < n + 1 := by omega
              simp [hqn, hlt, hlt']
            · have hlt' : ¬(q < n + 1) := by omega
              simp [hqn, hlt, hlt']
      rw [hgen N]; split_ifs <;> omega
    have h3 : ((List.range N).map fun b => (Rz.twoLocal.map fun t =>
        let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
        (if t.1 = b then d.1.natAbs else 0) + (if t.2.1 = b then d.2.2.2.1.natAbs else 0)).sum).sum ≤ sum2 := by
      rw [hswap]
      have hgen : ∀ ts : List (ℕ × ℕ × Bool × Bool × ℤ),
          (ts.map fun t => ((List.range N).map fun b =>
            let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
            (if t.1 = b then d.1.natAbs else 0) + (if t.2.1 = b then d.2.2.2.1.natAbs else 0)).sum).sum ≤
          (ts.map fun t => t.2.2.2.2.natAbs).sum := by
        intro ts; induction ts with
        | nil => simp
        | cons t rest iht =>
          simp only [List.map_cons, List.sum_cons]
          have hadd : ∀ (l : List ℕ) (g1 g2 : ℕ → ℕ), (l.map fun b => g1 b + g2 b).sum = (l.map g1).sum + (l.map g2).sum := by
            intro l g1 g2; induction l with | nil => simp | cons x xs ihl => simp [ihl]; omega
          rw [hadd]
          have ha := hind_le t.1 (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).1.natAbs
          have hb := hind_le t.2.1 (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.1.natAbs
          have hsum_d : (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).1.natAbs + (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.1.natAbs ≤ t.2.2.2.2.natAbs := by
            cases t.2.2.1 <;> cases t.2.2.2.1 <;> by_cases hc : 0 ≤ t.2.2.2.2 <;>
              simp [cmpSideDelta, hc, Int.natAbs_neg, Int.natAbs_natCast]
          dsimp only at *; omega
      exact hgen Rz.twoLocal
    exact le_trans (h1 (List.range N)) (by omega)
  have hsum_aZ : ((List.range N).map fun b => (aZ b).natAbs).sum ≤ 2 * sum1 + 2 * sum2 := by
    have h1 : ∀ l : List ℕ, (l.map fun b => (aZ b).natAbs).sum ≤
        (l.map fun b => 2 * (Rz.oneLocalZ[b]?.getD 0).natAbs).sum +
        (l.map fun b => (Rz.twoLocal.map fun t =>
          let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
          (if t.1 = b then d.2.1.natAbs else 0) + (if t.2.1 = b then d.2.2.2.2.1.natAbs else 0)).sum).sum := by
      intro l; induction l with
      | nil => simp
      | cons b tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hab := Int.natAbs_add_le (2 * Rz.oneLocalZ[b]?.getD 0)
          (Rz.twoLocal.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
            (if t.1 = b then d.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.1 else 0)).sum
        rw [Int.natAbs_mul] at hab
        have hlist : ∀ ts : List (ℕ × ℕ × Bool × Bool × ℤ),
            ((ts.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
              (if t.1 = b then d.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.1 else 0)).sum).natAbs ≤
            (ts.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
              (if t.1 = b then d.2.1.natAbs else 0) + (if t.2.1 = b then d.2.2.2.2.1.natAbs else 0)).sum := by
          intro ts; induction ts with
          | nil => simp
          | cons t rest ihr =>
            simp only [List.map_cons, List.sum_cons]
            refine le_trans (Int.natAbs_add_le _ _) ?_
            have h2 := Int.natAbs_add_le (if t.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.1 else 0) (if t.2.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.1 else 0)
            have h3 : (if t.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.1 else 0).natAbs = if t.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.1.natAbs else 0 := by split_ifs <;> simp
            have h4 : (if t.2.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.1 else 0).natAbs = if t.2.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.1.natAbs else 0 := by split_ifs <;> simp
            dsimp only at *; omega
        have := hlist Rz.twoLocal; change (2 * Rz.oneLocalZ[b]?.getD 0 + _).natAbs + _ ≤ _
        dsimp only at hab this ih ⊢; change _ ≤ 2 * _ + _ at hab; omega
    have h2 : ((List.range N).map fun b => 2 * (Rz.oneLocalZ[b]?.getD 0).natAbs).sum ≤ 2 * sum1 := by
      have hmap : ((List.range N).map fun b => 2 * (Rz.oneLocalZ[b]?.getD 0).natAbs) = (Rz.oneLocalZ.map Int.natAbs).map (2 * ·) := by
        apply List.ext_getElem (by simp [N, hwf.2.2.2.1]); intro i hi _
        have hiN : i < N := by simpa using hi
        simp [List.getElem?_eq_getElem (by rw [hwf.2.2.2.1]; exact hiN)]
      rw [hmap, List.sum_map_mul_left, List.map_id']; dsimp only [sum1]; omega
    have hswap : ∀ (ts : List (ℕ × ℕ × Bool × Bool × ℤ)) (f : (ℕ × ℕ × Bool × Bool × ℤ) → ℕ → ℕ),
        ((List.range N).map fun b => (ts.map fun t => f t b).sum).sum =
        (ts.map fun t => ((List.range N).map fun b => f t b).sum).sum := by
      intro ts f; induction ts with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hadd : ∀ (l : List ℕ) (g1 g2 : ℕ → ℕ), (l.map fun b => g1 b + g2 b).sum = (l.map g1).sum + (l.map g2).sum := by
          intro l g1 g2; induction l with | nil => simp | cons x xs ihl => simp [ihl]; omega
        rw [hadd, ih]
    have hind_le : ∀ (q v : ℕ), ((List.range N).map fun b => if q = b then v else 0).sum ≤ v := fun q v => by
      have hgen : ∀ n, ((List.range n).map fun b => if q = b then v else 0).sum = if q < n then v else 0 := by
        intro n; induction n with
        | zero => simp
        | succ n ihn =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ihn]
          by_cases hqn : q = n
          · subst hqn; simp
          · by_cases hlt : q < n
            · have hlt' : q < n + 1 := by omega
              simp [hqn, hlt, hlt']
            · have hlt' : ¬(q < n + 1) := by omega
              simp [hqn, hlt, hlt']
      rw [hgen N]; split_ifs <;> omega
    have h3 : ((List.range N).map fun b => (Rz.twoLocal.map fun t =>
        let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
        (if t.1 = b then d.2.1.natAbs else 0) + (if t.2.1 = b then d.2.2.2.2.1.natAbs else 0)).sum).sum ≤ 2 * sum2 := by
      rw [hswap]
      have hgen : ∀ ts : List (ℕ × ℕ × Bool × Bool × ℤ),
          (ts.map fun t => ((List.range N).map fun b =>
            let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
            (if t.1 = b then d.2.1.natAbs else 0) + (if t.2.1 = b then d.2.2.2.2.1.natAbs else 0)).sum).sum ≤
          2 * (ts.map fun t => t.2.2.2.2.natAbs).sum := by
        intro ts; induction ts with
        | nil => simp
        | cons t rest iht =>
          simp only [List.map_cons, List.sum_cons]
          have hadd : ∀ (l : List ℕ) (g1 g2 : ℕ → ℕ), (l.map fun b => g1 b + g2 b).sum = (l.map g1).sum + (l.map g2).sum := by
            intro l g1 g2; induction l with | nil => simp | cons x xs ihl => simp [ihl]; omega
          rw [hadd]
          have ha := hind_le t.1 (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.1.natAbs
          have hb := hind_le t.2.1 (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.1.natAbs
          have hsum_d : (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.1.natAbs + (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.1.natAbs ≤ 2 * t.2.2.2.2.natAbs := by
            cases t.2.2.1 <;> cases t.2.2.2.1 <;> cases h : decide (0 ≤ t.2.2.2.2) <;>
              simp [cmpSideDelta, h, Int.natAbs_neg, Int.natAbs_abs] <;> omega
          dsimp only at *; omega
      exact hgen Rz.twoLocal
    exact le_trans (h1 (List.range N)) (by omega)
  have hsum_bZ : ((List.range N).map fun b => (bZ b).natAbs).sum ≤ sum2 := by
    have h1 : ∀ l : List ℕ, (l.map fun b => (bZ b).natAbs).sum ≤
        (l.map fun b => (Rz.twoLocal.map fun t =>
          let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
          (if t.1 = b then d.2.2.1.natAbs else 0) + (if t.2.1 = b then d.2.2.2.2.2.1.natAbs else 0)).sum).sum := by
      intro l; induction l with
      | nil => simp
      | cons b tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hlist : ∀ ts : List (ℕ × ℕ × Bool × Bool × ℤ),
            ((ts.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
              (if t.1 = b then d.2.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.2.1 else 0)).sum).natAbs ≤
            (ts.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
              (if t.1 = b then d.2.2.1.natAbs else 0) + (if t.2.1 = b then d.2.2.2.2.2.1.natAbs else 0)).sum := by
          intro ts; induction ts with
          | nil => simp
          | cons t rest ihr =>
            simp only [List.map_cons, List.sum_cons]
            refine le_trans (Int.natAbs_add_le _ _) ?_
            have h2 := Int.natAbs_add_le (if t.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.1 else 0) (if t.2.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.1 else 0)
            have h3 : (if t.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.1 else 0).natAbs = if t.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.1.natAbs else 0 := by split_ifs <;> simp
            have h4 : (if t.2.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.1 else 0).natAbs = if t.2.1 = b then (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.1.natAbs else 0 := by split_ifs <;> simp
            dsimp only at *; omega
        have := hlist Rz.twoLocal; exact Nat.add_le_add this ih
    have hswap : ∀ (ts : List (ℕ × ℕ × Bool × Bool × ℤ)) (f : (ℕ × ℕ × Bool × Bool × ℤ) → ℕ → ℕ),
        ((List.range N).map fun b => (ts.map fun t => f t b).sum).sum =
        (ts.map fun t => ((List.range N).map fun b => f t b).sum).sum := by
      intro ts f; induction ts with
      | nil => simp
      | cons t rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hadd : ∀ (l : List ℕ) (g1 g2 : ℕ → ℕ), (l.map fun b => g1 b + g2 b).sum = (l.map g1).sum + (l.map g2).sum := by
          intro l g1 g2; induction l with | nil => simp | cons x xs ihl => simp [ihl]; omega
        rw [hadd, ih]
    have hind_le : ∀ (q v : ℕ), ((List.range N).map fun b => if q = b then v else 0).sum ≤ v := fun q v => by
      have hgen : ∀ n, ((List.range n).map fun b => if q = b then v else 0).sum = if q < n then v else 0 := by
        intro n; induction n with
        | zero => simp
        | succ n ihn =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ihn]
          by_cases hqn : q = n
          · subst hqn; simp
          · by_cases hlt : q < n
            · have hlt' : q < n + 1 := by omega
              simp [hqn, hlt, hlt']
            · have hlt' : ¬(q < n + 1) := by omega
              simp [hqn, hlt, hlt']
      rw [hgen N]; split_ifs <;> omega
    have h3 : ((List.range N).map fun b => (Rz.twoLocal.map fun t =>
        let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
        (if t.1 = b then d.2.2.1.natAbs else 0) + (if t.2.1 = b then d.2.2.2.2.2.1.natAbs else 0)).sum).sum ≤ sum2 := by
      rw [hswap]
      have hgen : ∀ ts : List (ℕ × ℕ × Bool × Bool × ℤ),
          (ts.map fun t => ((List.range N).map fun b =>
            let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
            (if t.1 = b then d.2.2.1.natAbs else 0) + (if t.2.1 = b then d.2.2.2.2.2.1.natAbs else 0)).sum).sum ≤
          (ts.map fun t => t.2.2.2.2.natAbs).sum := by
        intro ts; induction ts with
        | nil => simp
        | cons t rest iht =>
          simp only [List.map_cons, List.sum_cons]
          have hadd : ∀ (l : List ℕ) (g1 g2 : ℕ → ℕ), (l.map fun b => g1 b + g2 b).sum = (l.map g1).sum + (l.map g2).sum := by
            intro l g1 g2; induction l with | nil => simp | cons x xs ihl => simp [ihl]; omega
          rw [hadd]
          have ha := hind_le t.1 (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.1.natAbs
          have hb := hind_le t.2.1 (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.1.natAbs
          have hsum_d : (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.1.natAbs + (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.1.natAbs ≤ t.2.2.2.2.natAbs := by
            cases t.2.2.1 <;> cases t.2.2.2.1 <;> cases h : decide (0 ≤ t.2.2.2.2) <;>
              simp [cmpSideDelta, h, Int.natAbs_neg, Int.natAbs_abs]
          dsimp only at *; omega
      exact hgen Rz.twoLocal
    exact le_trans (h1 (List.range N)) h3
  have hcIrrat_bd : cIrratTot.natAbs ≤ 20 * B := by
    have h2 : cIrrat2.natAbs ≤ 11 * sum2 := by
      have hgen : ∀ ts : List (ℕ × ℕ × Bool × Bool × ℤ),
          ((ts.map fun t => (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.2).sum).natAbs ≤
          11 * (ts.map fun t => t.2.2.2.2.natAbs).sum := by
        intro ts; induction ts with
        | nil => simp
        | cons t rest ih =>
          simp only [List.map_cons, List.sum_cons]
          refine le_trans (Int.natAbs_add_le _ _) ?_
          have hd : (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.2.natAbs ≤ 11 * t.2.2.2.2.natAbs := by
            cases t.2.2.1 <;> cases t.2.2.2.1 <;> by_cases hc : 0 ≤ t.2.2.2.2 <;>
              simp [cmpSideDelta, hc, Int.natAbs_mul, Int.natAbs_abs]
          omega
      exact hgen Rz.twoLocal
    have hsum_sub : (((List.range N).map fun b => twoNetX b - bZ b).sum).natAbs ≤
        ((List.range N).map fun b => (twoNetX b).natAbs).sum + ((List.range N).map fun b => (bZ b).natAbs).sum := by
      have hgen : ∀ l : List ℕ, ((l.map fun b => twoNetX b - bZ b).sum).natAbs ≤
          (l.map fun b => (twoNetX b).natAbs).sum + (l.map fun b => (bZ b).natAbs).sum := by
        intro l; induction l with
        | nil => simp
        | cons b tl ih =>
          simp only [List.map_cons, List.sum_cons]
          refine le_trans (Int.natAbs_add_le _ _) ?_
          have h2 := Int.natAbs_sub_le (twoNetX b) (bZ b)
          omega
      exact hgen (List.range N)
    have htot := Int.natAbs_add_le cIrrat2 (2 * ((List.range N).map fun b => twoNetX b - bZ b).sum)
    rw [Int.natAbs_mul] at htot; change _ ≤ _ + 2 * _ at htot; dsimp only [cIrratTot, B]; omega
  have hcRat_bd : cRatTot.natAbs ≤ 1500 * B := by
    have h2 : cRat2.natAbs ≤ 1003 * sum2 := by
      have hgen : ∀ ts : List (ℕ × ℕ × Bool × Bool × ℤ),
          ((ts.map fun t => (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.1).sum).natAbs ≤
          1003 * (ts.map fun t => t.2.2.2.2.natAbs).sum := by
        intro ts; induction ts with
        | nil => simp
        | cons t rest ih =>
          simp only [List.map_cons, List.sum_cons]
          refine le_trans (Int.natAbs_add_le _ _) ?_
          have hd : (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.1.natAbs ≤ 1003 * t.2.2.2.2.natAbs := by
            cases t.2.2.1 <;> cases t.2.2.2.1 <;> by_cases hc : 0 ≤ t.2.2.2.2 <;>
              simp [cmpSideDelta, hc, Int.natAbs_mul, Int.natAbs_abs] <;> omega
          omega
      exact hgen Rz.twoLocal
    have hsum_az : (((List.range N).map aZ).sum).natAbs ≤ ((List.range N).map fun b => (aZ b).natAbs).sum := by
      have hgen : ∀ l : List ℕ, ((l.map aZ).sum).natAbs ≤ (l.map fun b => (aZ b).natAbs).sum := by
        intro l; induction l with
        | nil => simp
        | cons b tl ih => simp only [List.map_cons, List.sum_cons]; refine le_trans (Int.natAbs_add_le _ _) ?_; omega
      exact hgen (List.range N)
    have h1 := Int.natAbs_sub_le (160 * Rz.constShift + cRat2) (40 * ((List.range N).map aZ).sum)
    have h3 := Int.natAbs_add_le (160 * Rz.constShift) cRat2
    rw [Int.natAbs_mul] at h1; change _ ≤ _ + 40 * _ at h1
    rw [Int.natAbs_mul] at h3; change _ ≤ 160 * _ + _ at h3
    dsimp only [cRatTot, B]; omega
  -- Operator norm bound on `H_sim_rounded - H_sim_exact`:
  have hr3_err : |(r3 : ℝ) / (P : ℝ) - Real.sqrt 3| ≤ 1 / (P : ℝ) := by
    have ⟨hlo, hhi⟩ := nat_sqrt_err_div (x := 3 * P2) hP_pos
    have hsq : Real.sqrt ((3 * P2 : ℕ) : ℝ) / (P : ℝ) = Real.sqrt 3 := by
      dsimp only [P2]; push_cast
      rw [show (3 : ℝ) * ((P : ℝ) * (P : ℝ)) = 3 * (P : ℝ) ^ 2 by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hPR_pos.le, mul_div_cancel_right₀ _ hPR_pos.ne']
    rw [hsq] at hlo hhi; rw [abs_le]; constructor <;> linarith only [hlo, hhi]
  have hop_diff : opNormBound (H_sim_rounded - H_sim_exact) (1 / 4) := by
    rw [hdiff_eq]
    have hop_c : opNormBound (((((cIrratTot : ℝ) / 8) * ((r3 : ℝ) / (P : ℝ) - Real.sqrt 3) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ (4 * N))) (Fin (2 ^ (4 * N))) ℂ))
        (|(cIrratTot : ℝ)| / (8 * (P : ℝ))) := by
      have h1 := opNormBound_csmul_real (((cIrratTot : ℝ) / 8) * ((r3 : ℝ) / (P : ℝ) - Real.sqrt 3)) (opNormBound_one (d := 2 ^ (4 * N)))
      refine QMC.Preconditions.BDL.opNormBound_mono h1 ?_
      rw [mul_one, abs_mul, abs_div, show |(8 : ℝ)| = 8 by norm_num]
      calc |(cIrratTot : ℝ)| / 8 * |(r3 : ℝ) / (P : ℝ) - Real.sqrt 3|
          ≤ |(cIrratTot : ℝ)| / 8 * (1 / (P : ℝ)) := mul_le_mul_of_nonneg_left hr3_err (by positivity)
        _ = |(cIrratTot : ℝ)| / (8 * (P : ℝ)) := by ring
    have hop_ve : opNormBound (∑ b : Fin N,
          (((((twoNetX b.val : ℝ) / 6) * ((r3 : ℝ) / (P : ℝ) - Real.sqrt 3) : ℝ) : ℂ) • heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 3) +
           ((((((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ) / 12) * ((r3 : ℝ) / (P : ℝ) - Real.sqrt 3) : ℝ) : ℂ) • heisenberg (4 * N) (blockEmb 4 N b 0) (blockEmb 4 N b 2))))
        (∑ b : Fin N, (|(twoNetX b.val : ℝ)| + |(bZ b.val : ℝ)|) / (P : ℝ)) := by
      refine QMC.Preconditions.Mediator.opNormBound_finset_sum Finset.univ _ _ fun b _ => ?_
      have hne03 : blockEmb 4 N b 0 ≠ blockEmb 4 N b 3 := fun h => by have := (blockEmb 4 N b).injective h; simp at this
      have hne02 : blockEmb 4 N b 0 ≠ blockEmb 4 N b 2 := fun h => by have := (blockEmb 4 N b).injective h; simp at this
      have h1 := opNormBound_csmul_real (((twoNetX b.val : ℝ) / 6) * ((r3 : ℝ) / (P : ℝ) - Real.sqrt 3)) (QMC.Preconditions.SingletDimer.heisenberg_opNormBound hne03)
      have h2 := opNormBound_csmul_real ((((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ) / 12) * ((r3 : ℝ) / (P : ℝ) - Real.sqrt 3)) (QMC.Preconditions.SingletDimer.heisenberg_opNormBound hne02)
      refine QMC.Preconditions.BDL.opNormBound_mono (QMC.Preconditions.BDL.opNormBound_add h1 h2) ?_
      rw [abs_mul, abs_mul, abs_div, abs_div, show |(6 : ℝ)| = 6 by norm_num, show |(12 : ℝ)| = 12 by norm_num]
      have ha1 : |(twoNetX b.val : ℝ)| / 6 * |(r3 : ℝ) / (P : ℝ) - Real.sqrt 3| * 3 ≤ (|(twoNetX b.val : ℝ)| / 2) / (P : ℝ) := by
        have := mul_le_mul_of_nonneg_left hr3_err (by positivity : 0 ≤ |(twoNetX b.val : ℝ)| / 6 * 3)
        linarith only [this,
          show |(twoNetX b.val : ℝ)| / 6 * |(r3 : ℝ) / (P : ℝ) - Real.sqrt 3| * 3 = |(twoNetX b.val : ℝ)| / 6 * 3 * |(r3 : ℝ) / (P : ℝ) - Real.sqrt 3| by ring,
          show |(twoNetX b.val : ℝ)| / 6 * 3 * (1 / (P : ℝ)) = (|(twoNetX b.val : ℝ)| / 2) / (P : ℝ) by ring]
      have ha2 : |((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ)| / 12 * |(r3 : ℝ) / (P : ℝ) - Real.sqrt 3| * 3 ≤
          (|(twoNetX b.val : ℝ)| / 4 + 3 * |(bZ b.val : ℝ)| / 4) / (P : ℝ) := by
        have htri : |((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ)| ≤ |(twoNetX b.val : ℝ)| + 3 * |(bZ b.val : ℝ)| := by
          push_cast; have := abs_sub (twoNetX b.val : ℝ) (3 * (bZ b.val : ℝ))
          rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num] at this; exact this
        have hmul := mul_le_mul_of_nonneg_left hr3_err (by positivity : 0 ≤ |((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ)| / 12 * 3)
        have hmul2 : |((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ)| / 4 / (P : ℝ) ≤ (|(twoNetX b.val : ℝ)| / 4 + 3 * |(bZ b.val : ℝ)| / 4) / (P : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [htri]) hPR_pos.le
        linarith only [hmul, hmul2,
          show |((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ)| / 12 * |(r3 : ℝ) / (P : ℝ) - Real.sqrt 3| * 3 =
            |((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ)| / 12 * 3 * |(r3 : ℝ) / (P : ℝ) - Real.sqrt 3| by ring,
          show |((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ)| / 12 * 3 * (1 / (P : ℝ)) = |((twoNetX b.val - 3 * bZ b.val : ℤ) : ℝ)| / 4 / (P : ℝ) by ring]
      have hnn : 0 ≤ (|(twoNetX b.val : ℝ)| / 4 + |(bZ b.val : ℝ)| / 4) / (P : ℝ) := by positivity
      linarith only [ha1, ha2, hnn,
        show (|(twoNetX b.val : ℝ)| / 2) / (P : ℝ) + (|(twoNetX b.val : ℝ)| / 4 + 3 * |(bZ b.val : ℝ)| / 4) / (P : ℝ) +
          (|(twoNetX b.val : ℝ)| / 4 + |(bZ b.val : ℝ)| / 4) / (P : ℝ) = (|(twoNetX b.val : ℝ)| + |(bZ b.val : ℝ)|) / (P : ℝ) by ring]
    have hop_vm : opNormBound (Rz.twoLocal.attach.map fun x =>
          let t : TwoLocalXZTerm N :=
            { u := ⟨x.1.1, by have := hwf.2.2.2.2.1 x.1 x.2; omega⟩
              v := ⟨x.1.2.1, (hwf.2.2.2.2.1 x.1 x.2).2⟩
              huv := (hwf.2.2.2.2.1 x.1 x.2).1
              p₁ := if x.1.2.2.1 then .X else .Z
              p₂ := if x.1.2.2.2.1 then .X else .Z
              coeff := (x.1.2.2.2.2 : ℝ) }
          let a := cmpAmpNat P2 r3_2 x.1.2.2.1 x.1.2.2.2.1 (decide (0 ≤ x.1.2.2.2.2)) x.1.2.2.2.2.natAbs
          (((s : ℝ) * ((a : ℝ) / (P : ℝ) - termAmp t) : ℝ) : ℂ) •
            ∑ i : Fin 4, ∑ j : Fin 4,
              (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
                heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j)).sum
        ((Rz.twoLocal.map fun x => 144 * (s : ℝ) * (((x.2.2.2.2.natAbs : ℕ) : ℝ) + 2) / (P : ℝ)).sum) := by
      have hgen : ∀ (l : List { t // t ∈ Rz.twoLocal }),
          opNormBound (l.map fun x =>
            let t : TwoLocalXZTerm N :=
              { u := ⟨x.1.1, by have := hwf.2.2.2.2.1 x.1 x.2; omega⟩
                v := ⟨x.1.2.1, (hwf.2.2.2.2.1 x.1 x.2).2⟩
                huv := (hwf.2.2.2.2.1 x.1 x.2).1
                p₁ := if x.1.2.2.1 then .X else .Z
                p₂ := if x.1.2.2.2.1 then .X else .Z
                coeff := (x.1.2.2.2.2 : ℝ) }
            let a := cmpAmpNat P2 r3_2 x.1.2.2.1 x.1.2.2.2.1 (decide (0 ≤ x.1.2.2.2.2)) x.1.2.2.2.2.natAbs
            (((s : ℝ) * ((a : ℝ) / (P : ℝ) - termAmp t) : ℝ) : ℂ) •
              ∑ i : Fin 4, ∑ j : Fin 4,
                (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
                  heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j)).sum
            ((l.map fun x => 144 * (s : ℝ) * (((x.1.2.2.2.2.natAbs : ℕ) : ℝ) + 2) / (P : ℝ)).sum) := by
        intro l; induction l with
        | nil => simp only [List.map_nil, List.sum_nil]; exact ⟨le_refl 0, fun v => by simp [vNormSq]⟩
        | cons x tl ih =>
          simp only [List.map_cons, List.sum_cons]
          refine QMC.Preconditions.BDL.opNormBound_add ?_ ih
          let t : TwoLocalXZTerm N :=
            { u := ⟨x.1.1, by have := hwf.2.2.2.2.1 x.1 x.2; omega⟩
              v := ⟨x.1.2.1, (hwf.2.2.2.2.1 x.1 x.2).2⟩
              huv := (hwf.2.2.2.2.1 x.1 x.2).1
              p₁ := if x.1.2.2.1 then .X else .Z
              p₂ := if x.1.2.2.2.1 then .X else .Z
              coeff := (x.1.2.2.2.2 : ℝ) }
          have halpha_sum : ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j| ≤ 48 := by
            cases t.p₁ <;> cases t.p₂ <;> cases decide (0 ≤ t.coeff) <;>
              (simp only [Fin.sum_univ_four, cmp2LocalAlpha, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]; norm_num)
          have hinner : opNormBound (∑ i : Fin 4, ∑ j : Fin 4,
              (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j : ℂ) •
                heisenberg (4 * N) (blockEmb 4 N t.u i) (blockEmb 4 N t.v j)) 144 := by
            refine QMC.Preconditions.BDL.opNormBound_mono
              (QMC.Preconditions.Mediator.opNormBound_finset_sum Finset.univ _ _ fun i _ =>
                QMC.Preconditions.Mediator.opNormBound_finset_sum Finset.univ _ _ fun j _ =>
                  opNormBound_csmul_real (cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j)
                    (QMC.Preconditions.SingletDimer.heisenberg_opNormBound (blockEmb_disjoint 4 N (ne_of_lt t.huv) i j))) ?_
            have h3 : (∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j| * 3) =
                3 * ∑ i : Fin 4, ∑ j : Fin 4, |cmp2LocalAlpha t.p₁ t.p₂ (decide (0 ≤ t.coeff)) i j| := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
            linarith only [h3, halpha_sum]
          have hsc := opNormBound_csmul_real ((s : ℝ) * ((cmpAmpNat P2 r3_2 x.1.2.2.1 x.1.2.2.2.1 (decide (0 ≤ x.1.2.2.2.2)) x.1.2.2.2.2.natAbs : ℝ) / (P : ℝ) - termAmp t)) hinner
          refine QMC.Preconditions.BDL.opNormBound_mono hsc ?_
          have hdec : decide (0 ≤ t.coeff) = decide (0 ≤ x.1.2.2.2.2) := by
            dsimp only [t]; by_cases h : 0 ≤ x.1.2.2.2.2 <;> simp [h]
          have hamp_eq : termAmp t = Real.sqrt (((x.1.2.2.2.2.natAbs : ℕ) : ℝ) / cmp2LocalScale t.p₁ t.p₂ (decide (0 ≤ x.1.2.2.2.2))) := by
            unfold termAmp; rw [hdec]; dsimp only [t]
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          have herr := cmpAmpNat_approx hP_pos x.1.2.2.1 x.1.2.2.2.1 (decide (0 ≤ x.1.2.2.2.2)) x.1.2.2.2.2.natAbs
          rw [abs_mul, abs_of_pos hsR_pos, hamp_eq]
          have hmul := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ (s : ℝ) * 144)
          linarith only [hmul,
            show (s : ℝ) * |(cmpAmpNat P2 r3_2 x.1.2.2.1 x.1.2.2.2.1 (decide (0 ≤ x.1.2.2.2.2)) x.1.2.2.2.2.natAbs : ℝ) / (P : ℝ) -
                      Real.sqrt (((x.1.2.2.2.2.natAbs : ℕ) : ℝ) / cmp2LocalScale t.p₁ t.p₂ (decide (0 ≤ x.1.2.2.2.2)))| * 144 =
                    (s : ℝ) * 144 * |(cmpAmpNat P2 r3_2 x.1.2.2.1 x.1.2.2.2.1 (decide (0 ≤ x.1.2.2.2.2)) x.1.2.2.2.2.natAbs : ℝ) / (P : ℝ) -
                      Real.sqrt (((x.1.2.2.2.2.natAbs : ℕ) : ℝ) / cmp2LocalScale t.p₁ t.p₂ (decide (0 ≤ x.1.2.2.2.2)))| by ring,
            show (s : ℝ) * 144 * (((x.1.2.2.2.2.natAbs : ℕ) : ℝ) + 2) / (P : ℝ) =
                    144 * (s : ℝ) * (((x.1.2.2.2.2.natAbs : ℕ) : ℝ) + 2) / (P : ℝ) by ring,
            show (s : ℝ) * 144 * ((((x.1.2.2.2.2.natAbs : ℕ) : ℝ) + 2) / (P : ℝ)) =
                    (s : ℝ) * 144 * (((x.1.2.2.2.2.natAbs : ℕ) : ℝ) + 2) / (P : ℝ) by ring]
      have h1 := hgen Rz.twoLocal.attach
      have heq : (Rz.twoLocal.attach.map fun x => 144 * (s : ℝ) * (((x.1.2.2.2.2.natAbs : ℕ) : ℝ) + 2) / (P : ℝ)) =
          Rz.twoLocal.map fun x => 144 * (s : ℝ) * (((x.2.2.2.2.natAbs : ℕ) : ℝ) + 2) / (P : ℝ) := by
        rw [List.map_attach_eq_pmap]; dsimp only; rw [List.pmap_eq_map]
      rwa [heq] at h1
    refine QMC.Preconditions.BDL.opNormBound_mono (QMC.Preconditions.BDL.opNormBound_add (QMC.Preconditions.BDL.opNormBound_add hop_c hop_ve) hop_vm) ?_
    have hc_le : |(cIrratTot : ℝ)| / (8 * (P : ℝ)) ≤ 3 * (B : ℝ) / (P : ℝ) := by
      have h1 : |(cIrratTot : ℝ)| ≤ 20 * (B : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hcIrrat_bd
      rw [show |(cIrratTot : ℝ)| / (8 * (P : ℝ)) = (|(cIrratTot : ℝ)| / 8) / (P : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith only [h1, hBR_ge2]) hPR_pos.le
    have hve_le : (∑ b : Fin N, (|(twoNetX b.val : ℝ)| + |(bZ b.val : ℝ)|) / (P : ℝ)) ≤ 3 * (B : ℝ) / (P : ℝ) := by
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ hPR_pos.le
      have hsum_R : ∀ f : ℕ → ℤ, ∑ b : Fin N, |(f b.val : ℝ)| = (((List.range N).map fun b => (f b).natAbs).sum : ℝ) := fun f => by
        rw [← List.sum_ofFn, Nat.cast_list_sum, List.map_map]; congr 1
        apply List.ext_getElem (by simp); intro i hi _
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, Function.comp_def]
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [Finset.sum_add_distrib, hsum_R twoNetX, hsum_R bZ]
      have hnat : ((List.range N).map fun b => (twoNetX b).natAbs).sum + ((List.range N).map fun b => (bZ b).natAbs).sum ≤ 3 * B := by
        dsimp only [B]; omega
      exact_mod_cast hnat
    have hvm_le : (Rz.twoLocal.map fun x => 144 * (s : ℝ) * (((x.2.2.2.2.natAbs : ℕ) : ℝ) + 2) / (P : ℝ)).sum ≤
        288 * (s : ℝ) * (B : ℝ) / (P : ℝ) := by
      have hlist : ∀ ts : List (ℕ × ℕ × Bool × Bool × ℤ),
          (ts.map fun x => 144 * (s : ℝ) * (((x.2.2.2.2.natAbs : ℕ) : ℝ) + 2) / (P : ℝ)).sum =
          144 * (s : ℝ) * ((((ts.map fun x => x.2.2.2.2.natAbs).sum : ℕ) : ℝ) + 2 * (ts.length : ℝ)) / (P : ℝ) := by
        intro ts; induction ts with
        | nil => simp
        | cons t rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring
      rw [hlist Rz.twoLocal]
      refine div_le_div_of_nonneg_right ?_ hPR_pos.le
      have hnat : sum2 + 2 * E ≤ 2 * B := by dsimp only [B]; omega
      have hR : ((sum2 : ℕ) : ℝ) + 2 * (E : ℝ) ≤ 2 * (B : ℝ) := by exact_mod_cast hnat
      have hmul := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 144 * (s : ℝ))
      dsimp only [sum2, E] at hmul
      linarith only [hmul]
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
    have hP_eq : (P : ℝ) = 2000 * (s : ℝ) * (B : ℝ) := by dsimp only [P]; push_cast; ring
    have hnum : 3 * (B : ℝ) / (P : ℝ) + 3 * (B : ℝ) / (P : ℝ) + 288 * (s : ℝ) * (B : ℝ) / (P : ℝ) ≤ 1 / 4 := by
      rw [← add_div, ← add_div, div_le_div_iff₀ hPR_pos (by norm_num : (0 : ℝ) < 4), hP_eq]
      nlinarith only [hs1, hBR_ge2]
    linarith only [hc_le, hve_le, hvm_le, hnum]
  have hweyl : |QMC.Reduction.groundEnergy H_sim_rounded - QMC.Reduction.groundEnergy H_sim_exact| ≤ 1 / 4 :=
    QMC.Preconditions.SingletDimer.weyl_groundEnergy_le (Nat.two_pow_pos (4 * N)) hop_diff
  have hE_sim : |QMC.Reduction.groundEnergy H_sim_rounded - QMC.Reduction.groundEnergy H.toMatrix| ≤ 1 / 2 := by
    have htri := abs_sub_le (QMC.Reduction.groundEnergy H_sim_rounded) (QMC.Reduction.groundEnergy H_sim_exact) (QMC.Reduction.groundEnergy H.toMatrix)
    linarith only [htri, hweyl, hbdl]
  have hE_scaled : QMC.Reduction.groundEnergy (G.toSignedHeisHam hwf').toMatrix = (K_sc : ℝ) * QMC.Reduction.groundEnergy H_sim_rounded := by
    rw [hKsc_mat]; exact groundEnergy_smul_pos (Nat.two_pow_pos (4 * N)) H_sim_rounded hKscR_pos
  -- 5. Polynomial `totNorm` upper bound:
  have htotNorm : (G.toSignedHeisHam hwf').totNorm ≤ (10 ^ 65 : ℝ) * (realXZHamNorm H + (N : ℝ) + 2) ^ 12 := by
    rw [← hB_eq_norm]
    have hr3_le : (r3 : ℝ) ≤ 2 * (P : ℝ) := by
      have h34 : 3 * P2 ≤ (2 * P) * (2 * P) := by
        have h4 : ∀ n : ℕ, 3 * (n * n) ≤ (2 * n) * (2 * n) := fun n => by
          have : (2 * n) * (2 * n) = 4 * (n * n) := by ring
          rw [this]; exact Nat.mul_le_mul_right (n * n) (by decide)
        exact h4 P
      have hsq : r3 * r3 ≤ (2 * P) * (2 * P) := le_trans (Nat.sqrt_le _) h34
      have hnat : r3 ≤ 2 * P := by
        by_contra hgt
        exact Nat.not_lt.mpr hsq (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_of_not_ge hgt) (Nat.lt_of_not_ge hgt))
      exact_mod_cast hnat
    have hconst_bd : |(G.toSignedHeisHam hwf').const| ≤ 5000 * (P : ℝ) * (B : ℝ) * (s : ℝ) ^ 2 := by
      have hcg : (G.toSignedHeisHam hwf').const = ((((2880 * P * N * s * s : ℕ) : ℤ) + 3 * (P : ℤ) * cRatTot + 60 * (r3 : ℤ) * cIrratTot : ℤ) : ℝ) := rfl
      rw [hcg]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
      have h1 : |(((2880 * P * N * s * s : ℕ) : ℝ) + 3 * (P : ℝ) * (cRatTot : ℝ) + 60 * (r3 : ℝ) * (cIrratTot : ℝ))| ≤
          ((2880 * P * N * s * s : ℕ) : ℝ) + 3 * (P : ℝ) * |(cRatTot : ℝ)| + 60 * (r3 : ℝ) * |(cIrratTot : ℝ)| := by
        have ha := abs_add_le (((2880 * P * N * s * s : ℕ) : ℝ) + 3 * (P : ℝ) * (cRatTot : ℝ)) (60 * (r3 : ℝ) * (cIrratTot : ℝ))
        have hb := abs_add_le ((2880 * P * N * s * s : ℕ) : ℝ) (3 * (P : ℝ) * (cRatTot : ℝ))
        rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2880 * P * N * s * s)), abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * (P : ℝ))] at hb
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 60 * (r3 : ℝ))] at ha
        linarith only [ha, hb]
      have hcr : |(cRatTot : ℝ)| ≤ 1500 * (B : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hcRat_bd
      have hci : |(cIrratTot : ℝ)| ≤ 20 * (B : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast hcIrrat_bd
      have hNB : (N : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show N ≤ B by dsimp only [B]; omega)
      have h2880 : ((2880 * P * N * s * s : ℕ) : ℝ) ≤ 2880 * (P : ℝ) * (B : ℝ) * (s : ℝ) ^ 2 := by
        have hcast : ((2880 * P * N * s * s : ℕ) : ℝ) = (2880 * (P : ℝ) * (s : ℝ) ^ 2) * (N : ℝ) := by
          simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
        rw [hcast]
        have hle := mul_le_mul_of_nonneg_left hNB (by positivity : (0 : ℝ) ≤ 2880 * (P : ℝ) * (s : ℝ) ^ 2)
        linarith only [hle]
      have h3P : 3 * (P : ℝ) * |(cRatTot : ℝ)| ≤ 4500 * (P : ℝ) * (B : ℝ) := by
        have hle := mul_le_mul_of_nonneg_left hcr (by positivity : (0 : ℝ) ≤ 3 * (P : ℝ))
        linarith only [hle]
      have h60r : 60 * (r3 : ℝ) * |(cIrratTot : ℝ)| ≤ 2400 * (P : ℝ) * (B : ℝ) := by
        have hle := mul_le_mul (mul_le_mul_of_nonneg_left hr3_le (by norm_num : (0 : ℝ) ≤ 60)) hci (abs_nonneg _) (by positivity)
        linarith only [hle]
      have hs_big : (10 : ℝ) ≤ (s : ℝ) ^ 2 := by
        have hs10 : (10 : ℝ) ≤ (s : ℝ) := by
          have hsN : 10 ≤ s := by
            have h1 : 1 ≤ B ^ 3 := Nat.one_le_pow 3 B (by omega)
            exact le_trans (by norm_num : 10 ≤ 3000000000000000000 * 1) (Nat.mul_le_mul_left _ h1)
          exact_mod_cast hsN
        nlinarith only [hs10]
      have hPB_nn : 0 ≤ (P : ℝ) * (B : ℝ) := by positivity
      have hPB_s2 : 6900 * ((P : ℝ) * (B : ℝ)) ≤ 2120 * ((P : ℝ) * (B : ℝ)) * (s : ℝ) ^ 2 := by
        have hle := mul_le_mul_of_nonneg_left hs_big hPB_nn
        linarith only [hle, hPB_nn]
      linarith only [h1, h2880, h3P, h60r, hPB_s2]
    have hedge_bd : (G.toSignedHeisHam hwf').edgeNorm ≤ 1000000 * (P : ℝ) * (B : ℝ) * (s : ℝ) ^ 2 := by
      unfold SignedHeisHam.edgeNorm GridHeisInt.toSignedHeisHam
      dsimp only
      rw [List.map_map]
      simp only [Function.comp_def, List.map_attach_eq_pmap, List.pmap_eq_map]
      have hr32_le : r3_2 ≤ 2 * P2 := by
        have hsq : r3_2 * r3_2 ≤ (2 * P2) * (2 * P2) :=
          le_trans (Nat.sqrt_le (3 * P2 * P2))
            ((show ∀ n : ℕ, 3 * n * n ≤ (2 * n) * (2 * n) from fun n => by
              rw [show (2 * n) * (2 * n) = 4 * n * n by ring]
              exact Nat.mul_le_mul_right n (Nat.mul_le_mul_right n (by decide))) P2)
        by_contra hgt
        exact Nat.not_lt.mpr hsq (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_of_not_ge hgt) (Nat.lt_of_not_ge hgt))
      exact cmpToGridHeisStruct_edgeNorm_aux Rz P s r3 P2 r3_2 B twoNetX aZ bZ
        hs_pos rfl hr3_le hr32_le (by dsimp only [B, N]; omega) (by dsimp only [B, sum2, E]; omega)
        (by dsimp only [B, N] at hsum_twoNetX ⊢; omega)
        (by dsimp only [B, N] at hsum_aZ ⊢; omega)
        (by dsimp only [B, N] at hsum_bZ ⊢; omega)
    unfold SignedHeisHam.totNorm
    have h1 : |(G.toSignedHeisHam hwf').const| + (G.toSignedHeisHam hwf').edgeNorm ≤ 1005000 * (P : ℝ) * (B : ℝ) * (s : ℝ) ^ 2 := by
      linarith only [hconst_bd, hedge_bd]
    have hP_eq : (P : ℝ) = 2000 * (s : ℝ) * (B : ℝ) := by dsimp only [P]; push_cast; ring
    have hs_eq : (s : ℝ) = (3000000000000000000 : ℝ) * (B : ℝ) ^ 3 := by dsimp only [s]; push_cast; ring
    have hB_11_12 : (B : ℝ) ^ 11 ≤ (B : ℝ) ^ 12 := pow_le_pow_right₀ (by linarith only [hBR_ge2]) (by decide)
    have h2 : 1005000 * (P : ℝ) * (B : ℝ) * (s : ℝ) ^ 2 = (1005000 * 2000 * (3000000000000000000 : ℝ) ^ 3) * (B : ℝ) ^ 11 := by
      rw [hP_eq, hs_eq]; ring
    have hcoef : (1005000 * 2000 * (3000000000000000000 : ℝ) ^ 3) ≤ (10 ^ 65 : ℝ) := by norm_num
    calc _ ≤ (1005000 * 2000 * (3000000000000000000 : ℝ) ^ 3) * (B : ℝ) ^ 11 := by linarith only [h1, h2]
      _ ≤ (10 ^ 65 : ℝ) * (B : ℝ) ^ 12 := mul_le_mul hcoef hB_11_12 (by positivity) (by positivity)
  -- 6. Threshold & YES/NO soundness:
  have hga_eq : G.alpha = ((480 * P : ℕ) : ℤ) * Rz.alpha + ((240 * P : ℕ) : ℤ) := rfl
  have hgb_eq : G.beta = ((480 * P : ℕ) : ℤ) * Rz.beta - ((240 * P : ℕ) : ℤ) := rfl
  have hab_diff : G.beta - G.alpha = (K_sc : ℤ) * (Rz.beta - Rz.alpha - 1) := by
    rw [hgb_eq, hga_eq]; dsimp only [K_sc]; push_cast; ring
  have ha_abs : G.alpha.natAbs ≤ ((K_sc : ℤ)).natAbs * (Rz.alpha.natAbs + 1) := by
    have h1 := Int.natAbs_add_le (((480 * P : ℕ) : ℤ) * Rz.alpha) ((240 * P : ℕ) : ℤ)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
    rw [hga_eq, Int.natAbs_natCast]; dsimp only [K_sc]; rw [Nat.mul_add, mul_one]; omega
  have hb_abs : G.beta.natAbs ≤ ((K_sc : ℤ)).natAbs * (Rz.beta.natAbs + 1) := by
    have h1 := Int.natAbs_sub_le (((480 * P : ℕ) : ℤ) * Rz.beta) ((240 * P : ℕ) : ℤ)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
    rw [hgb_eq, Int.natAbs_natCast]; dsimp only [K_sc]; rw [Nat.mul_add, mul_one]; omega
  have hK_ge4 : (4 : ℤ) ≤ (K_sc : ℤ) := by
    have hK4 : 4 ≤ K_sc := by dsimp only [K_sc]; omega
    exact_mod_cast hK4
  have hgap' : G.alpha + 4 ≤ G.beta :=
    (show ∀ (k a b a' b' : ℤ), 4 ≤ k → a + 4 ≤ b → b' - a' = k * (b - a - 1) → a' + 4 ≤ b' from
      fun k a b a' b' hk hab hdiff => by nlinarith only [hk, hab, hdiff]) (K_sc : ℤ) Rz.alpha Rz.beta G.alpha G.beta hK_ge4 hgap hab_diff
  have hK_le : (((K_sc : ℤ).natAbs : ℕ) : ℝ) ≤ (10 ^ 25 : ℝ) * (B : ℝ) ^ 4 := by
    rw [Int.natAbs_natCast]
    have hK_eq : (K_sc : ℝ) = 480 * (P : ℝ) := by dsimp only [K_sc]; push_cast; ring
    have hP_eq : (P : ℝ) = 2000 * (s : ℝ) * (B : ℝ) := by dsimp only [P]; push_cast; ring
    have hs_eq : (s : ℝ) = (3000000000000000000 : ℝ) * (B : ℝ) ^ 3 := by dsimp only [s]; push_cast; ring
    rw [hK_eq, hP_eq, hs_eq]
    have hnn : (0 : ℝ) ≤ (B : ℝ) ^ 4 := by positivity
    have hc : (480 : ℝ) * (2000 * 3000000000000000000) ≤ (10 ^ 25 : ℝ) := by norm_num
    calc (480 : ℝ) * (2000 * (3000000000000000000 * (B : ℝ) ^ 3) * (B : ℝ))
        = ((480 : ℝ) * (2000 * 3000000000000000000)) * (B : ℝ) ^ 4 := by ring
      _ ≤ (10 ^ 25 : ℝ) * (B : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hc hnn
  have hthr : ∀ (x y : ℕ), y ≤ (K_sc : ℤ).natAbs * (x + 1) →
      (y : ℝ) ≤ (10 ^ 25 : ℝ) * ((B : ℝ) + (x : ℝ)) ^ 5 :=
    (show ∀ (b k : ℕ), (2 : ℝ) ≤ (b : ℝ) → (k : ℝ) ≤ (10 ^ 25 : ℝ) * (b : ℝ) ^ 4 →
        ∀ (x y : ℕ), y ≤ k * (x + 1) → (y : ℝ) ≤ (10 ^ 25 : ℝ) * ((b : ℝ) + (x : ℝ)) ^ 5 from
      fun b k hb hk x y hy => by
        have hR : (y : ℝ) ≤ (k : ℝ) * ((x : ℝ) + 1) := by exact_mod_cast hy
        have h1 : (b : ℝ) ^ 4 ≤ ((b : ℝ) + (x : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg b) (le_add_of_nonneg_right (Nat.cast_nonneg x)) 4
        have h2 : (x : ℝ) + 1 ≤ (b : ℝ) + (x : ℝ) := by linarith only [hb]
        have h10 : (0 : ℝ) ≤ (10 ^ 25 : ℝ) := pow_nonneg (by norm_num) 25
        have hbx : (0 : ℝ) ≤ (b : ℝ) + (x : ℝ) := add_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg x)
        have hx1 : (0 : ℝ) ≤ (x : ℝ) + 1 := add_nonneg (Nat.cast_nonneg x) zero_le_one
        have hb4 : (0 : ℝ) ≤ (10 ^ 25 : ℝ) * (b : ℝ) ^ 4 := mul_nonneg h10 (pow_nonneg (Nat.cast_nonneg b) 4)
        calc (y : ℝ) ≤ ((10 ^ 25 : ℝ) * (b : ℝ) ^ 4) * ((b : ℝ) + (x : ℝ)) := le_trans hR (mul_le_mul hk h2 hx1 hb4)
          _ ≤ ((10 ^ 25 : ℝ) * ((b : ℝ) + (x : ℝ)) ^ 4) * ((b : ℝ) + (x : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h10) hbx
          _ = (10 ^ 25 : ℝ) * ((b : ℝ) + (x : ℝ)) ^ 5 := by ring) B (K_sc : ℤ).natAbs hBR_ge2 hK_le
  refine ⟨htotNorm, hgap', ?_, ?_, ?_, ?_⟩
  · have h := hthr Rz.alpha.natAbs G.alpha.natAbs ha_abs
    rw [hB_eq_norm] at h; simpa only [add_assoc, add_comm (2 : ℝ) (Rz.alpha.natAbs : ℝ)] using h
  · have h := hthr Rz.beta.natAbs G.beta.natAbs hb_abs
    rw [hB_eq_norm] at h; simpa only [add_assoc, add_comm (2 : ℝ) (Rz.beta.natAbs : ℝ)] using h
  · intro hY; rw [hE_scaled]
    have h1 : QMC.Reduction.groundEnergy H_sim_rounded ≤ (Rz.alpha : ℝ) + 1 / 2 := by
      linarith only [hY, (abs_le.mp hE_sim).2]
    have h2 : (K_sc : ℝ) * QMC.Reduction.groundEnergy H_sim_rounded ≤ (K_sc : ℝ) * ((Rz.alpha : ℝ) + 1 / 2) :=
      mul_le_mul_of_nonneg_left h1 hKscR_pos.le
    have ha' : (G.alpha : ℝ) = (K_sc : ℝ) * ((Rz.alpha : ℝ) + 1 / 2) := by
      rw [hga_eq]; dsimp only [K_sc]; push_cast; ring
    linarith only [h2, ha']
  · intro hN; rw [hE_scaled]
    have h1 : (Rz.beta : ℝ) - 1 / 2 ≤ QMC.Reduction.groundEnergy H_sim_rounded := by
      linarith only [hN, (abs_le.mp hE_sim).1]
    have h2 : (K_sc : ℝ) * ((Rz.beta : ℝ) - 1 / 2) ≤ (K_sc : ℝ) * QMC.Reduction.groundEnergy H_sim_rounded :=
      mul_le_mul_of_nonneg_left h1 hKscR_pos.le
    have hb' : (G.beta : ℝ) = (K_sc : ℝ) * ((Rz.beta : ℝ) - 1 / 2) := by
      rw [hgb_eq]; dsimp only [K_sc]; push_cast; ring
    linarith only [h2, hb']

/-- **Master Specification for Stage 6 (`cmpToGridHeisStruct` / `cmpToGridHeisFlat`)**! -/
theorem cmpToGridHeisStruct_spec (R : ℕ) (Rz : RealXZInt) (hwf : Rz.WellFormed)
    (hrad : ∀ e ∈ (Rz.toRealXZHam hwf).twoLocal,
      |(Rz.posFn hwf e.u).1 - (Rz.posFn hwf e.v).1| ≤ (R : ℤ) ∧
      |(Rz.posFn hwf e.u).2 - (Rz.posFn hwf e.v).2| ≤ (R : ℤ))
    (hgap : Rz.alpha + 4 ≤ Rz.beta) :
    let G := cmpToGridHeisStruct Rz
    cmpToGridHeisFlat (realXZIntToNatList Rz) = gridHeisIntToNatList G ∧
    ∃ hwf' : G.WellFormed,
      G.N = 4 * Rz.N ∧
      G.edges.length ≤ 6 * Rz.N + 4 * Rz.twoLocal.length ∧
      (∀ e (he : e ∈ G.edges),
        |(G.sites[e.1]'(by have := hwf'.2.2.1 e he; rw [hwf'.1]; omega)).1 -
          (G.sites[e.2.1]'(by have := hwf'.2.2.1 e he; rw [hwf'.1]; omega)).1| ≤ ((2 * R + 1 : ℕ) : ℤ) ∧
        |(G.sites[e.1]'(by have := hwf'.2.2.1 e he; rw [hwf'.1]; omega)).2 -
          (G.sites[e.2.1]'(by have := hwf'.2.2.1 e he; rw [hwf'.1]; omega)).2| ≤ ((2 * R + 1 : ℕ) : ℤ)) ∧
      (G.toSignedHeisHam hwf').totNorm ≤ (10 ^ 65 : ℝ) * (realXZHamNorm (Rz.toRealXZHam hwf) + (Rz.N : ℝ) + 2) ^ 12 ∧
      G.alpha + 4 ≤ G.beta ∧
      (G.alpha.natAbs : ℝ) ≤ (10 ^ 25 : ℝ) * (realXZHamNorm (Rz.toRealXZHam hwf) + (Rz.N : ℝ) + (Rz.alpha.natAbs : ℝ) + 2) ^ 5 ∧
      (G.beta.natAbs : ℝ) ≤ (10 ^ 25 : ℝ) * (realXZHamNorm (Rz.toRealXZHam hwf) + (Rz.N : ℝ) + (Rz.beta.natAbs : ℝ) + 2) ^ 5 ∧
      (QMC.Reduction.groundEnergy (Rz.toRealXZHam hwf).toMatrix ≤ (Rz.alpha : ℝ) →
        QMC.Reduction.groundEnergy (G.toSignedHeisHam hwf').toMatrix ≤ (G.alpha : ℝ)) ∧
      ((Rz.beta : ℝ) ≤ QMC.Reduction.groundEnergy (Rz.toRealXZHam hwf).toMatrix →
        (G.beta : ℝ) ≤ QMC.Reduction.groundEnergy (G.toSignedHeisHam hwf').toMatrix) := by
  intro G
  have hflat : cmpToGridHeisFlat (realXZIntToNatList Rz) = gridHeisIntToNatList G := by
    unfold cmpToGridHeisFlat; rw [natListToRealXZInt?_enc Rz hwf]
  obtain ⟨hwf', hN, hE, hrad'⟩ := cmpToGridHeisStruct_geom R Rz hwf hrad
  obtain ⟨hnorm, hgap', ha_bd, hb_bd, hY, hN_sp⟩ := cmpToGridHeisStruct_spectral Rz hwf hwf' hgap
  exact ⟨hflat, hwf', hN, hE, hrad', hnorm, hgap', ha_bd, hb_bd, hY, hN_sp⟩

/-! ### 5D. `BImp` Implementation & `PolyTimeComputable` Proof for Stage 6 (`cmpToGridHeisFlat_polyTimeComputable`) -/

lemma natListToRealXZInt?_eq_some {xs : List ℕ} {Rz : RealXZInt}
    (h : natListToRealXZInt? xs = some Rz) :
    5 ≤ xs.length ∧
    xs.length = 5 + 4 * Rz.N + 5 * Rz.twoLocal.length ∧
    Rz.N = xs[0]?.getD 0 ∧
    Rz.twoLocal.length = xs[1]?.getD 0 ∧
    Rz.constShift = decZ (xs[2]?.getD 0) ∧
    Rz.alpha = decZ (xs[3]?.getD 0) ∧
    Rz.beta = decZ (xs[4]?.getD 0) ∧
    Rz.sites = ((List.range Rz.N).map fun q =>
      (decZ (xs[5 + 2 * q]?.getD 0), decZ (xs[5 + 2 * q + 1]?.getD 0))) ∧
    Rz.oneLocalX = ((List.range Rz.N).map fun q => decZ (xs[5 + 2 * Rz.N + q]?.getD 0)) ∧
    Rz.oneLocalZ = ((List.range Rz.N).map fun q => decZ (xs[5 + 3 * Rz.N + q]?.getD 0)) ∧
    Rz.twoLocal = ((List.range Rz.twoLocal.length).map fun j =>
      (xs[5 + 4 * Rz.N + 5 * j]?.getD 0, xs[5 + 4 * Rz.N + 5 * j + 1]?.getD 0,
       xs[5 + 4 * Rz.N + 5 * j + 2]?.getD 0 != 0, xs[5 + 4 * Rz.N + 5 * j + 3]?.getD 0 != 0,
       decZ (xs[5 + 4 * Rz.N + 5 * j + 4]?.getD 0))) ∧
    (∀ e ∈ Rz.twoLocal, e.1 < e.2.1 ∧ e.2.1 < Rz.N) := by
  unfold natListToRealXZInt? at h
  split_ifs at h with h5
  dsimp only at h
  split_ifs at h with hlen hall
  injection h with hRz
  subst hRz
  refine ⟨h5, by simpa only [List.length_map, List.length_range] using hlen, rfl,
    by simp only [List.length_map, List.length_range], rfl, rfl, rfl, rfl, rfl, rfl,
    by simp only [List.length_map, List.length_range], ?_⟩
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp hall e he)

/-- Add `encZ`-encoded value in `valReg` into `mem[addrReg]` using scratch register `tmpReg`. -/
def addMemEncZBImp (addrReg valReg tmpReg : Fin 16) : BImp :=
  bSeq [
    .assign tmpReg (.load (.reg addrReg)),
    encZAddBImp tmpReg valReg tmpReg,
    .store (.reg addrReg) (.reg tmpReg)
  ]

lemma addMemEncZBImp_ok (addrReg valReg tmpReg : Fin 16) :
    (addMemEncZBImp addrReg valReg tmpReg).ok = true := by
  simp [addMemEncZBImp, bSeq, BImp.ok, RExpr.depth, encZAddBImp_ok]

lemma addMemEncZBImp_writesReg (addrReg valReg tmpReg r : Fin 16) :
    (addMemEncZBImp addrReg valReg tmpReg).writesReg r = (tmpReg == r) := by
  simp [addMemEncZBImp, bSeq, BImp.writesReg, encZAddBImp_writesReg]

lemma addMemEncZBImp_run {addrReg valReg tmpReg : Fin 16} (hne_av : addrReg ≠ tmpReg) (hne_vt : valReg ≠ tmpReg)
    {s : ImpState} {addr cur val V M : ℕ}
    (ha : s.regs addrReg = addr) (hv : s.regs valReg = val) (hcur : memRead s.mem addr = cur)
    (hV : max (addr + 1) (cur + val + 4) ≤ V) (hM : addr + 1 ≤ M) :
    (addMemEncZBImp addrReg valReg tmpReg).Run s
      ({ s.setReg tmpReg (encZAddNat cur val) with mem := memWrite s.mem addr (encZAddNat cur val) })
      60 V M := by
  let s1 := s.setReg tmpReg cur
  have h1 := BImp.Run.assign (dst := tmpReg) (e := .load (.reg addrReg)) (s := s) (v := cur) (V := V) (M := M)
    (by simp [RExpr.eval, ha, hcur]) (by simp only [RExpr.maxVal, RExpr.eval, ha, hcur]; (repeat' apply max_le); all_goals omega)
  let s2 := s1.setReg tmpReg (encZAddNat cur val)
  have h2 := encZAddBImp_run (aReg := tmpReg) (bReg := valReg) (dst := tmpReg) (s := s1)
    (a := cur) (b := val) (V := V) (M := M)
    (by simp [s1, ImpState.setReg]) (by simp [s1, ImpState.setReg, Function.update_of_ne hne_vt, hv]) (by omega)
  have hadd_le : encZAddNat cur val ≤ cur + val + 2 := by
    unfold encZAddNat; dsimp only; split_ifs <;> omega
  have h3 := BImp.Run.store (a := .reg addrReg) (v := .reg tmpReg) (s := s2)
    (idx := addr) (val := encZAddNat cur val) (V := V) (M := M)
    (by simp [RExpr.eval, s2, s1, ImpState.setReg, Function.update_of_ne hne_av, ha])
    (by simp [RExpr.eval, s2, ImpState.setReg])
    (by simp [RExpr.maxVal, s2, s1, ImpState.setReg, Function.update_of_ne hne_av, ha]; omega)
    (by simp [RExpr.maxVal, s2, ImpState.setReg]; omega) hM
  have hs_eq : ({ s2 with mem := memWrite s2.mem addr (encZAddNat cur val) } : ImpState) =
      { s.setReg tmpReg (encZAddNat cur val) with mem := memWrite s.mem addr (encZAddNat cur val) } := by
    cases s; simp [s2, s1, ImpState.setReg, Function.update_idem]
  rw [hs_eq] at h3
  exact (h1.seq (h2.seq (h3.seq (BImp.Run.skip _ V M)))).mono (by simp [RExpr.steps]) le_rfl le_rfl

/-- Pass 1 of Stage 6: validate `natListToRealXZInt? xs` and accumulate `B = constShift.natAbs + sum1 + sum2 + E + N + 2` in `r4`.
    Outputs `r1 = 1` iff valid (else `r1 = 0, r13 = 0, r14 = 0`), `r2 = N`, `r3 = E`, `r4 = B`. Memory untouched! -/
def realXZValidateBImp : BImp :=
  bSeq [
    .assign 1 (.const 0),
    .assign 13 (.const 0),
    .assign 14 (.const 0),
    .ifNz (.lt (.const 4) (.reg 0))
      (bSeq [
        .assign 2 (.load (.const 0)),
        .assign 3 (.load (.const 1)),
        .ifNz (.eq (.reg 0) (.add (.const 5) (.add (.mul (.const 4) (.reg 2)) (.mul (.const 5) (.reg 3)))))
          (bSeq [
            .assign 1 (.const 1),
            .assign 4 (.div (.load (.const 2)) (.const 2)),
            .assign 4 (.add (.add (.reg 4) (.reg 3)) (.add (.reg 2) (.const 2))),
            .forLoop 5 6 (.reg 2) (bSeq [
              .assign 7 (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.reg 5))),
              .assign 4 (.add (.reg 4) (.div (.load (.reg 7)) (.const 2))),
              .assign 7 (.add (.reg 7) (.reg 2)),
              .assign 4 (.add (.reg 4) (.div (.load (.reg 7)) (.const 2)))
            ]),
            .forLoop 5 6 (.reg 3) (bSeq [
              .assign 7 (.add (.const 5) (.add (.mul (.const 4) (.reg 2)) (.mul (.const 5) (.reg 5)))),
              .assign 8 (.load (.reg 7)),
              .assign 9 (.load (.add (.reg 7) (.const 1))),
              .ifNz (.lt (.reg 8) (.reg 9))
                (.ifNz (.lt (.reg 9) (.reg 2)) .skip (.assign 1 (.const 0)))
                (.assign 1 (.const 0)),
              .assign 4 (.add (.reg 4) (.div (.load (.add (.reg 7) (.const 4))) (.const 2)))
            ])
          ])
          .skip
      ])
      .skip
  ]

lemma realXZValidateBImp_ok : realXZValidateBImp.ok = true := by decide

lemma realXZValidateBImp_run {L : ℕ} {xs : List ℕ} {st : ImpState} {V M : ℕ}
    (hlen : xs.length ≤ L) (hlt : ∀ x ∈ xs, x < 2 ^ L)
    (hr0 : st.regs 0 = xs.length) (hmem : ∀ j (hj : j < xs.length), memRead st.mem j = xs[j])
    (hV : (3 * L + 15) * 2 ^ L + 10 * L + 20 ≤ V) :
    ∃ st' : ImpState,
      realXZValidateBImp.Run st st' (60 * L + 120) V M ∧
      st'.out = st.out ∧
      st'.mem = st.mem ∧
      st'.regs 0 = xs.length ∧
      match natListToRealXZInt? xs with
      | none => st'.regs 1 = 0 ∧ st'.regs 13 = 0 ∧ st'.regs 14 = 0
      | some Rz =>
          st'.regs 1 = 1 ∧ st'.regs 2 = Rz.N ∧ st'.regs 3 = Rz.twoLocal.length ∧
          st'.regs 4 = Rz.constShift.natAbs +
            ((Rz.oneLocalX.map Int.natAbs).sum + (Rz.oneLocalZ.map Int.natAbs).sum) +
            (Rz.twoLocal.map fun e => e.2.2.2.2.natAbs).sum + Rz.twoLocal.length + Rz.N + 2 := by
  have h1pow : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h15_V : 15 * 2 ^ L + 10 * L + 20 ≤ V := by
    have : 15 * 2 ^ L ≤ (3 * L + 15) * 2 ^ L := Nat.mul_le_mul_right _ (by omega)
    omega
  have h3L_V : 3 * (L * 2 ^ L) + 15 * 2 ^ L + 10 * L + 20 ≤ V := by
    rw [show (3 * L + 15) * 2 ^ L = 3 * (L * 2 ^ L) + 15 * 2 ^ L by ring] at hV; exact hV
  let s1 := st.setReg 1 0
  let s2 := s1.setReg 13 0
  let s3 := s2.setReg 14 0
  have hp1 := BImp.Run.assign (dst := 1) (e := .const 0) (s := st) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
  have hp2 := BImp.Run.assign (dst := 13) (e := .const 0) (s := s1) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
  have hp3 := BImp.Run.assign (dst := 14) (e := .const 0) (s := s2) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
  have hs3_r0 : s3.regs 0 = xs.length := by
    simp only [s3, s2, s1, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hr0]
  have hs3_r1 : s3.regs 1 = 0 := by
    simp only [s3, s2, s1, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_self]
  have hs3_r13 : s3.regs 13 = 0 := by
    simp only [s3, s2, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 14), Function.update_self]
  have hs3_r14 : s3.regs 14 = 0 := by simp only [s3, ImpState.setReg, Function.update_self]
  have hmem_getD : ∀ j, j < xs.length → memRead st.mem j = xs[j]?.getD 0 := fun j hj => by
    rw [hmem j hj, List.getElem?_eq_getElem hj]; rfl
  have hlt_j : ∀ j (hj : j < xs.length), xs[j]?.getD 0 < 2 ^ L := fun j hj => by
    rw [List.getElem?_eq_getElem hj, Option.getD_some]; exact hlt _ (List.getElem_mem hj)
  by_cases h5 : 5 ≤ xs.length
  · set N := xs[0]?.getD 0
    set E := xs[1]?.getD 0
    have hN_lt : N < 2 ^ L := hlt_j 0 (by omega)
    have hE_lt : E < 2 ^ L := hlt_j 1 (by omega)
    let t1 := s3.setReg 2 N
    let t2 := t1.setReg 3 E
    have ha1 := BImp.Run.assign (dst := 2) (e := .load (.const 0)) (s := s3) (v := N) (V := V) (M := M)
      (by simp only [RExpr.eval, s3, s2, s1, ImpState.setReg, hmem_getD 0 (by omega)]; rfl)
      (by simp only [RExpr.maxVal, RExpr.eval, s3, s2, s1, ImpState.setReg, hmem_getD 0 (by omega)]; (repeat' apply max_le); all_goals omega)
    have ha2 := BImp.Run.assign (dst := 3) (e := .load (.const 1)) (s := t1) (v := E) (V := V) (M := M)
      (by simp only [RExpr.eval, t1, s3, s2, s1, ImpState.setReg, hmem_getD 1 (by omega)]; rfl)
      (by simp only [RExpr.maxVal, RExpr.eval, t1, s3, s2, s1, ImpState.setReg, hmem_getD 1 (by omega)]; (repeat' apply max_le); all_goals omega)
    have ht2_r0 : t2.regs 0 = xs.length := by
      simp only [t2, t1, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hs3_r0]
    have ht2_r2 : t2.regs 2 = N := by
      simp only [t2, t1, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 3), Function.update_self]
    have ht2_r3 : t2.regs 3 = E := by simp only [t2, ImpState.setReg, Function.update_self]
    have hEqV : (RExpr.eq (.reg 0) (.add (.const 5) (.add (.mul (.const 4) (.reg 2)) (.mul (.const 5) (.reg 3))))).maxVal t2.regs t2.mem ≤ V := by
      simp only [RExpr.maxVal, RExpr.eval, ht2_r0, ht2_r2, ht2_r3]; repeat' apply max_le
      all_goals omega
    by_cases hlenEq : xs.length = 5 + 4 * N + 5 * E
    · have hN_le : N ≤ L := by omega
      have hE_le : E ≤ L := by omega
      let t3 := t2.setReg 1 1
      let t4 := t3.setReg 4 ((xs[2]?.getD 0) / 2)
      let t5 := t4.setReg 4 ((xs[2]?.getD 0) / 2 + E + (N + 2))
      have hc2_lt : xs[2]?.getD 0 < 2 ^ L := hlt_j 2 (by omega)
      have hb1 := BImp.Run.assign (dst := 1) (e := .const 1) (s := t2) (v := 1) (V := V) (M := M) rfl (by simp [RExpr.maxVal]; omega)
      have hb2 := BImp.Run.assign (dst := 4) (e := .div (.load (.const 2)) (.const 2)) (s := t3) (v := (xs[2]?.getD 0) / 2) (V := V) (M := M)
        (by simp only [RExpr.eval, t3, t2, t1, s3, s2, s1, ImpState.setReg, hmem_getD 2 (by omega)])
        (by simp only [RExpr.maxVal, RExpr.eval, t3, t2, t1, s3, s2, s1, ImpState.setReg, hmem_getD 2 (by omega)]; (repeat' apply max_le); all_goals omega)
      have ht4_r2 : t4.regs 2 = N := by
        simp only [t4, t3, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, ht2_r2]
      have ht4_r3 : t4.regs 3 = E := by
        simp only [t4, t3, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, ht2_r3]
      have ht4_r4 : t4.regs 4 = (xs[2]?.getD 0) / 2 := by simp only [t4, ImpState.setReg, Function.update_self]
      have hb3 := BImp.Run.assign (dst := 4) (e := .add (.add (.reg 4) (.reg 3)) (.add (.reg 2) (.const 2))) (s := t4)
        (v := (xs[2]?.getD 0) / 2 + E + (N + 2)) (V := V) (M := M)
        (by simp [RExpr.eval, ht4_r4, ht4_r3, ht4_r2])
        (by simp only [RExpr.maxVal, RExpr.eval, ht4_r4, ht4_r3, ht4_r2]; (repeat' apply max_le); all_goals omega)
      -- Loop 1: sum `oneX` and `oneZ` `natAbs` over `q < N`
      let f1 (q : ℕ) : ℕ := (xs[5 + 2 * N + q]?.getD 0) / 2 + (xs[5 + 3 * N + q]?.getD 0) / 2
      let Inv1 (k : ℕ) (s : ImpState) : Prop :=
        s.out = st.out ∧ s.mem = st.mem ∧ s.regs 0 = xs.length ∧ s.regs 1 = 1 ∧
        s.regs 2 = N ∧ s.regs 3 = E ∧ s.regs 5 = k ∧ s.regs 13 = 0 ∧ s.regs 14 = 0 ∧
        s.regs 4 = (xs[2]?.getD 0) / 2 + E + (N + 2) + ((List.range k).map f1).sum
      have hf1_le : ∀ k, k ≤ N → ((List.range k).map f1).sum ≤ k * 2 ^ L := fun k hk => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
          have hx := hlt_j (5 + 2 * N + k) (by omega)
          have hz := hlt_j (5 + 3 * N + k) (by omega)
          have hfk : f1 k ≤ 2 ^ L := by dsimp only [f1]; omega
          have hih := ih (by omega)
          rw [Nat.succ_mul]; omega
      obtain ⟨u1, hu1_inv, hu1_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 2)
        (body := bSeq [
          .assign 7 (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.reg 5))),
          .assign 4 (.add (.reg 4) (.div (.load (.reg 7)) (.const 2))),
          .assign 7 (.add (.reg 7) (.reg 2)),
          .assign 4 (.add (.reg 4) (.div (.load (.reg 7)) (.const 2)))])
        (s := t5) (N := N) (K := 36) (V := V) (M := M) Inv1
        (by simp [RExpr.eval, t5, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 4), ht4_r2])
        (by simp [RExpr.maxVal, t5, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 4), ht4_r2]; omega)
        (by omega)
        (by refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, by simp [ImpState.setReg], ?_, ?_, ?_⟩
            · simp only [t5, t4, t3, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, ht2_r0]
            · simp only [t5, t4, t3, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_self]
            · simp only [t5, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, ht4_r2]
            · simp only [t5, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, ht4_r3]
            · simp only [t5, t4, t3, t2, t1, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hs3_r13]
            · simp only [t5, t4, t3, t2, t1, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hs3_r14]
            · simp only [t5, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_self, List.range_zero, List.map_nil, List.sum_nil, add_zero])
        (fun j hj s hinv => by
          rcases hinv with ⟨ho, hm, hr0s, hr1s, hr2s, hr3s, hr5s, hr13s, hr14s, hr4s⟩
          have hsum_le : ((List.range j).map f1).sum ≤ L * 2 ^ L := le_trans (hf1_le j (by omega)) (Nat.mul_le_mul_right _ (by omega))
          have hx_lt := hlt_j (5 + 2 * N + j) (by omega)
          have hz_lt := hlt_j (5 + 3 * N + j) (by omega)
          have hc2d : (xs[2]?.getD 0) / 2 ≤ 2 ^ L := Nat.le_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hc2_lt)
          have hxd : (xs[5 + 2 * N + j]?.getD 0) / 2 ≤ 2 ^ L := Nat.le_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hx_lt)
          have hzd : (xs[5 + 3 * N + j]?.getD 0) / 2 ≤ 2 ^ L := Nat.le_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hz_lt)
          have hr4_v : s.regs 4 + (xs[5 + 2 * N + j]?.getD 0) / 2 + (xs[5 + 3 * N + j]?.getD 0) / 2 ≤ V := by
            have h1 : s.regs 4 ≤ 2 ^ L + L + (L + 2) + L * 2 ^ L := by
              rw [hr4s]; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc2d hE_le) (Nat.add_le_add_right hN_le 2)) hsum_le
            have h2 := Nat.add_le_add (Nat.add_le_add h1 hxd) hzd
            exact le_trans h2 (by
              have : 3 * 2 ^ L ≤ 15 * 2 ^ L := by omega
              have : L * 2 ^ L ≤ 3 * (L * 2 ^ L) := by omega
              omega)
          have hsr4_leV : s.regs 4 ≤ V := le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hr4_v)
          have hsr4x_leV : s.regs 4 + (xs[5 + 2 * N + j]?.getD 0) / 2 ≤ V := le_trans (Nat.le_add_right _ _) hr4_v
          have hidx1_leV : 5 + 2 * N + j ≤ V := by omega
          have hidx2_leV : 5 + 3 * N + j ≤ V := by omega
          have hx_leV : xs[5 + 2 * N + j]?.getD 0 ≤ V := le_trans (Nat.le_of_lt hx_lt) (by omega)
          have hz_leV : xs[5 + 3 * N + j]?.getD 0 ≤ V := le_trans (Nat.le_of_lt hz_lt) (by omega)
          have hxd_leV : (xs[5 + 2 * N + j]?.getD 0) / 2 ≤ V := le_trans hxd (by omega)
          have hzd_leV : (xs[5 + 3 * N + j]?.getD 0) / 2 ≤ V := le_trans hzd (by omega)
          have h2_leV : 2 ≤ V := by omega
          let q1 := s.setReg 7 (5 + 2 * N + j)
          let q2 := q1.setReg 4 (s.regs 4 + (xs[5 + 2 * N + j]?.getD 0) / 2)
          let q3 := q2.setReg 7 (5 + 3 * N + j)
          let q4 := q3.setReg 4 (s.regs 4 + (xs[5 + 2 * N + j]?.getD 0) / 2 + (xs[5 + 3 * N + j]?.getD 0) / 2)
          have hq1_r4 : q1.regs 4 = s.regs 4 := by
            simp only [q1, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 7)]
          have hq1_r7 : q1.regs 7 = 5 + 2 * N + j := by simp only [q1, ImpState.setReg, Function.update_self]
          have hq2_r2 : q2.regs 2 = N := by
            simp only [q2, q1, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 4),
              Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 7), hr2s]
          have hq2_r7 : q2.regs 7 = 5 + 2 * N + j := by
            simp only [q2, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (7 : Fin 16) ≠ 4), hq1_r7]
          have hq3_r4 : q3.regs 4 = s.regs 4 + (xs[5 + 2 * N + j]?.getD 0) / 2 := by
            simp only [q3, q2, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 7), Function.update_self]
          have hq3_r7 : q3.regs 7 = 5 + 3 * N + j := by simp only [q3, ImpState.setReg, Function.update_self]
          have hl1 := BImp.Run.assign (dst := 7) (e := .add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.reg 5)))
            (s := s) (v := 5 + 2 * N + j) (V := V) (M := M)
            (by simp only [RExpr.eval, hr2s, hr5s]; omega)
            (by simp only [RExpr.maxVal, RExpr.eval, hr2s, hr5s]; (repeat' apply max_le); all_goals omega)
          have hl2 := BImp.Run.assign (dst := 4) (e := .add (.reg 4) (.div (.load (.reg 7)) (.const 2)))
            (s := q1) (v := s.regs 4 + (xs[5 + 2 * N + j]?.getD 0) / 2) (V := V) (M := M)
            (by simp only [RExpr.eval, hq1_r4, hq1_r7, show q1.mem = st.mem from hm, hmem_getD (5 + 2 * N + j) (by omega)])
            (by simp only [RExpr.maxVal, RExpr.eval, hq1_r4, hq1_r7, show q1.mem = st.mem from hm, hmem_getD (5 + 2 * N + j) (by omega)]
                repeat' apply max_le
                all_goals first | exact hsr4_leV | exact hidx1_leV | exact hx_leV | exact h2_leV | exact hxd_leV | exact hsr4x_leV)
          have hl3 := BImp.Run.assign (dst := 7) (e := .add (.reg 7) (.reg 2))
            (s := q2) (v := 5 + 3 * N + j) (V := V) (M := M)
            (by simp only [RExpr.eval, hq2_r7, hq2_r2]; omega)
            (by simp only [RExpr.maxVal, RExpr.eval, hq2_r7, hq2_r2]; (repeat' apply max_le); all_goals omega)
          have hl4 := BImp.Run.assign (dst := 4) (e := .add (.reg 4) (.div (.load (.reg 7)) (.const 2)))
            (s := q3) (v := s.regs 4 + (xs[5 + 2 * N + j]?.getD 0) / 2 + (xs[5 + 3 * N + j]?.getD 0) / 2) (V := V) (M := M)
            (by simp only [RExpr.eval, hq3_r4, hq3_r7, show q3.mem = st.mem from hm, hmem_getD (5 + 3 * N + j) (by omega)])
            (by simp only [RExpr.maxVal, RExpr.eval, hq3_r4, hq3_r7, show q3.mem = st.mem from hm, hmem_getD (5 + 3 * N + j) (by omega)]
                repeat' apply max_le
                all_goals first | exact hsr4x_leV | exact hidx2_leV | exact hz_leV | exact h2_leV | exact hzd_leV | exact hr4_v)
          refine ⟨q4, (hl1.seq (hl2.seq (hl3.seq (hl4.seq (BImp.Run.skip _ V M))))).mono (by simp [RExpr.steps]) le_rfl le_rfl, ?_⟩
          refine ⟨ho, hm, ?_, ?_, ?_, ?_, by simp [ImpState.setReg], ?_, ?_, ?_⟩
          · simp [q4, q3, q2, q1, ImpState.setReg, hr0s]
          · simp [q4, q3, q2, q1, ImpState.setReg, hr1s]
          · simp [q4, q3, q2, q1, ImpState.setReg, hr2s]
          · simp [q4, q3, q2, q1, ImpState.setReg, hr3s]
          · simp [q4, q3, q2, q1, ImpState.setReg, hr13s]
          · simp [q4, q3, q2, q1, ImpState.setReg, hr14s]
          · simp only [q4, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 5), Function.update_self,
              hr4s, List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, f1]; omega)
      -- Loop 2: check `u < v ∧ v < N` and sum `twoLocal` `natAbs` over `j < E`
      let f2 (j : ℕ) : ℕ := (xs[5 + 4 * N + 5 * j + 4]?.getD 0) / 2
      let ok2 (k : ℕ) : Bool := (List.range k).all fun j =>
        decide (xs[5 + 4 * N + 5 * j]?.getD 0 < xs[5 + 4 * N + 5 * j + 1]?.getD 0 ∧ xs[5 + 4 * N + 5 * j + 1]?.getD 0 < N)
      let baseSum1 : ℕ := (xs[2]?.getD 0) / 2 + E + (N + 2) + ((List.range N).map f1).sum
      have hf2_le : ∀ k, k ≤ E → ((List.range k).map f2).sum ≤ k * 2 ^ L := fun k hk => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
          have hc := hlt_j (5 + 4 * N + 5 * k + 4) (by omega)
          have hfk : f2 k ≤ 2 ^ L := by dsimp only [f2]; omega
          have hih := ih (by omega)
          rw [Nat.succ_mul]; omega
      let Inv2 (k : ℕ) (s : ImpState) : Prop :=
        s.out = st.out ∧ s.mem = st.mem ∧ s.regs 0 = xs.length ∧
        s.regs 1 = (if ok2 k then 1 else 0) ∧
        s.regs 2 = N ∧ s.regs 3 = E ∧ s.regs 5 = k ∧ s.regs 13 = 0 ∧ s.regs 14 = 0 ∧
        s.regs 4 = baseSum1 + ((List.range k).map f2).sum
      rcases hu1_inv with ⟨ho1, hm1, hr0_1, hr1_1, hr2_1, hr3_1, _, hr13_1, hr14_1, hr4_1⟩
      obtain ⟨u2, hu2_inv, hu2_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 3)
        (body := bSeq [
          .assign 7 (.add (.const 5) (.add (.mul (.const 4) (.reg 2)) (.mul (.const 5) (.reg 5)))),
          .assign 8 (.load (.reg 7)),
          .assign 9 (.load (.add (.reg 7) (.const 1))),
          .ifNz (.lt (.reg 8) (.reg 9))
            (.ifNz (.lt (.reg 9) (.reg 2)) .skip (.assign 1 (.const 0)))
            (.assign 1 (.const 0)),
          .assign 4 (.add (.reg 4) (.div (.load (.add (.reg 7) (.const 4))) (.const 2)))])
        (s := u1) (N := E) (K := 46) (V := V) (M := M) Inv2
        (by simp [RExpr.eval, hr3_1]) (by simp [RExpr.maxVal, hr3_1]; omega) (by omega)
        (by refine ⟨ho1, hm1, ?_, ?_, ?_, ?_, by simp [ImpState.setReg], ?_, ?_, ?_⟩
            · simp [ImpState.setReg, hr0_1]
            · simp [ImpState.setReg, hr1_1, ok2]
            · simp [ImpState.setReg, hr2_1]
            · simp [ImpState.setReg, hr3_1]
            · simp [ImpState.setReg, hr13_1]
            · simp [ImpState.setReg, hr14_1]
            · simp [ImpState.setReg, hr4_1, baseSum1])
        (fun j hj s hinv => by
          rcases hinv with ⟨ho, hm, hr0s, hr1s, hr2s, hr3s, hr5s, hr13s, hr14s, hr4s⟩
          have hsum1_le : ((List.range N).map f1).sum ≤ L * 2 ^ L := le_trans (hf1_le N le_rfl) (Nat.mul_le_mul_right _ hN_le)
          have hsum2_le : ((List.range j).map f2).sum ≤ L * 2 ^ L := le_trans (hf2_le j (by omega)) (Nat.mul_le_mul_right _ (by omega))
          have hu_lt := hlt_j (5 + 4 * N + 5 * j) (by omega)
          have hv_lt := hlt_j (5 + 4 * N + 5 * j + 1) (by omega)
          have hc_lt := hlt_j (5 + 4 * N + 5 * j + 4) (by omega)
          have hV_sum : s.regs 4 + (xs[5 + 4 * N + 5 * j + 4]?.getD 0) / 2 + 10 ≤ V := by
            have hc2d : (xs[2]?.getD 0) / 2 ≤ 2 ^ L := Nat.le_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hc2_lt)
            have hcd : (xs[5 + 4 * N + 5 * j + 4]?.getD 0) / 2 ≤ 2 ^ L := Nat.le_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hc_lt)
            have h1 : s.regs 4 ≤ 2 ^ L + L + (L + 2) + L * 2 ^ L + L * 2 ^ L := by
              rw [hr4s]; dsimp only [baseSum1]
              exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc2d hE_le) (Nat.add_le_add_right hN_le 2)) hsum1_le) hsum2_le
            have h2 := Nat.add_le_add_right (Nat.add_le_add h1 hcd) 10
            exact le_trans h2 (by
              have : 2 * 2 ^ L ≤ 15 * 2 ^ L := by omega
              have : 2 * (L * 2 ^ L) ≤ 3 * (L * 2 ^ L) := by omega
              omega)
          set u := xs[5 + 4 * N + 5 * j]?.getD 0
          set v := xs[5 + 4 * N + 5 * j + 1]?.getD 0
          let q1 := s.setReg 7 (5 + 4 * N + 5 * j)
          let q2 := q1.setReg 8 u
          let q3 := q2.setReg 9 v
          have hl1 := BImp.Run.assign (dst := 7) (e := .add (.const 5) (.add (.mul (.const 4) (.reg 2)) (.mul (.const 5) (.reg 5))))
            (s := s) (v := 5 + 4 * N + 5 * j) (V := V) (M := M)
            (by simp only [RExpr.eval, hr2s, hr5s]; omega)
            (by simp only [RExpr.maxVal, RExpr.eval, hr2s, hr5s]; (repeat' apply max_le); all_goals omega)
          have hl2 := BImp.Run.assign (dst := 8) (e := .load (.reg 7)) (s := q1) (v := u) (V := V) (M := M)
            (by simp only [RExpr.eval, q1, ImpState.setReg, Function.update_self, hm, hmem_getD (5 + 4 * N + 5 * j) (by omega)]; rfl)
            (by simp only [RExpr.maxVal, RExpr.eval, q1, ImpState.setReg, Function.update_self, hm, hmem_getD (5 + 4 * N + 5 * j) (by omega)]; (repeat' apply max_le); all_goals omega)
          have hl3 := BImp.Run.assign (dst := 9) (e := .load (.add (.reg 7) (.const 1))) (s := q2) (v := v) (V := V) (M := M)
            (by simp only [RExpr.eval, q2, q1, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (7 : Fin 16) ≠ 8), Function.update_self, hm, hmem_getD (5 + 4 * N + 5 * j + 1) (by omega)]; rfl)
            (by simp only [RExpr.maxVal, RExpr.eval, q2, q1, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (7 : Fin 16) ≠ 8), Function.update_self, hm, hmem_getD (5 + 4 * N + 5 * j + 1) (by omega)]; (repeat' apply max_le); all_goals omega)
          have hok_succ : ok2 (j + 1) = (ok2 j && decide (u < v ∧ v < N)) := by
            dsimp only [ok2]; rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
          have hq3_r1 : q3.regs 1 = (if ok2 j then 1 else 0) := by simp [q3, q2, q1, ImpState.setReg, hr1s]
          have hq3_r2 : q3.regs 2 = N := by simp [q3, q2, q1, ImpState.setReg, hr2s]
          have hq3_r8 : q3.regs 8 = u := by simp [q3, q2, ImpState.setReg]
          have hq3_r9 : q3.regs 9 = v := by simp [q3, ImpState.setReg]
          have hbr : ∃ q4 : ImpState,
              (BImp.ifNz (.lt (.reg 8) (.reg 9)) (.ifNz (.lt (.reg 9) (.reg 2)) .skip (.assign 1 (.const 0))) (.assign 1 (.const 0))).Run q3 q4 12 V M ∧
              q4.out = q3.out ∧ q4.mem = q3.mem ∧ q4.regs 1 = (if ok2 (j + 1) then 1 else 0) ∧
              ∀ r, r ≠ 1 → q4.regs r = q3.regs r := by
            have hc1V : (RExpr.lt (.reg 8) (.reg 9)).maxVal q3.regs q3.mem ≤ V := by
              simp [RExpr.maxVal, RExpr.eval, hq3_r8, hq3_r9]; omega
            by_cases huv : u < v
            · have hc2V : (RExpr.lt (.reg 9) (.reg 2)).maxVal q3.regs q3.mem ≤ V := by
                simp [RExpr.maxVal, RExpr.eval, hq3_r9, hq3_r2]; omega
              by_cases hvN : v < N
              · refine ⟨q3, (BImp.Run.ifNz_true (by simp [RExpr.eval, hq3_r8, hq3_r9, huv]) hc1V
                  (BImp.Run.ifNz_true (by simp [RExpr.eval, hq3_r9, hq3_r2, hvN]) hc2V (BImp.Run.skip q3 V M))).mono (by simp [RExpr.steps]) le_rfl le_rfl,
                  rfl, rfl, ?_, fun _ _ => rfl⟩
                rw [hq3_r1, hok_succ, decide_eq_true ⟨huv, hvN⟩, Bool.and_true]
              · refine ⟨q3.setReg 1 0, (BImp.Run.ifNz_true (by simp [RExpr.eval, hq3_r8, hq3_r9, huv]) hc1V
                  (BImp.Run.ifNz_false (by simp [RExpr.eval, hq3_r9, hq3_r2, hvN]) hc2V
                    (BImp.Run.assign rfl (by simp [RExpr.maxVal])))).mono (by simp [RExpr.steps]) le_rfl le_rfl,
                  rfl, rfl, ?_, fun r hr => by simp [ImpState.setReg, Function.update_of_ne hr]⟩
                have hf : decide (u < v ∧ v < N) = false := decide_eq_false (fun h => hvN h.2)
                simp [ImpState.setReg, hok_succ, hf]
            · refine ⟨q3.setReg 1 0, (BImp.Run.ifNz_false (by simp [RExpr.eval, hq3_r8, hq3_r9, huv]) hc1V
                (BImp.Run.assign rfl (by simp [RExpr.maxVal]))).mono (by simp [RExpr.steps]) le_rfl le_rfl,
                rfl, rfl, ?_, fun r hr => by simp [ImpState.setReg, Function.update_of_ne hr]⟩
              have hf : decide (u < v ∧ v < N) = false := decide_eq_false (fun h => huv h.1)
              simp [ImpState.setReg, hok_succ, hf]
          obtain ⟨q4, hq4_run, hq4_o, hq4_m, hq4_r1, hq4_rg⟩ := hbr
          have hq4_r7 : q4.regs 7 = 5 + 4 * N + 5 * j := by rw [hq4_rg 7 (ne_of_beq_false rfl)]; simp [q3, q2, q1, ImpState.setReg]
          have hq4_r4 : q4.regs 4 = s.regs 4 := by rw [hq4_rg 4 (ne_of_beq_false rfl)]; simp [q3, q2, q1, ImpState.setReg]
          have hq4_mem : q4.mem = st.mem := hq4_m.trans hm
          let q5 := q4.setReg 4 (s.regs 4 + (xs[5 + 4 * N + 5 * j + 4]?.getD 0) / 2)
          have hl5 := BImp.Run.assign (dst := 4) (e := .add (.reg 4) (.div (.load (.add (.reg 7) (.const 4))) (.const 2)))
            (s := q4) (v := s.regs 4 + (xs[5 + 4 * N + 5 * j + 4]?.getD 0) / 2) (V := V) (M := M)
            (by simp only [RExpr.eval, hq4_r4, hq4_r7, hq4_mem, hmem_getD (5 + 4 * N + 5 * j + 4) (by omega)])
            (by simp only [RExpr.maxVal, RExpr.eval, hq4_r4, hq4_r7, hq4_mem, hmem_getD (5 + 4 * N + 5 * j + 4) (by omega)]
                have hsr4V : s.regs 4 ≤ V := le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hV_sum)
                have hsumV : s.regs 4 + (xs[5 + 4 * N + 5 * j + 4]?.getD 0) / 2 ≤ V := le_trans (Nat.le_add_right _ _) hV_sum
                have hcV : xs[5 + 4 * N + 5 * j + 4]?.getD 0 ≤ V := le_trans (Nat.le_of_lt hc_lt) (by omega)
                have hcdV : (xs[5 + 4 * N + 5 * j + 4]?.getD 0) / 2 ≤ V := le_trans (Nat.div_le_self _ _) hcV
                repeat' apply max_le
                all_goals first | exact hsr4V | exact hsumV | exact hcV | exact hcdV | omega)
          refine ⟨q5, (hl1.seq (hl2.seq (hl3.seq (hq4_run.seq (hl5.seq (BImp.Run.skip _ V M)))))).mono (by simp [RExpr.steps]) le_rfl le_rfl, ?_⟩
          refine ⟨hq4_o.trans ho, hq4_mem, ?_, ?_, ?_, ?_, by simp [ImpState.setReg], ?_, ?_, ?_⟩
          · simp [q5, ImpState.setReg, hq4_rg 0 (ne_of_beq_false rfl), q3, q2, q1, hr0s]
          · simp [q5, ImpState.setReg, hq4_r1]
          · simp [q5, ImpState.setReg, hq4_rg 2 (ne_of_beq_false rfl), hq3_r2]
          · simp [q5, ImpState.setReg, hq4_rg 3 (ne_of_beq_false rfl), q3, q2, q1, hr3s]
          · simp [q5, ImpState.setReg, hq4_rg 13 (ne_of_beq_false rfl), q3, q2, q1, hr13s]
          · simp [q5, ImpState.setReg, hq4_rg 14 (ne_of_beq_false rfl), q3, q2, q1, hr14s]
          · simp only [q5, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (4 : Fin 16) ≠ 5), Function.update_self,
              hr4s, List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, f2]; omega)
      -- Assemble full valid-length run
      have hinner := hb1.seq (hb2.seq (hb3.seq (hu1_run.seq (hu2_run.seq (BImp.Run.skip _ V M)))))
      have hif2 := BImp.Run.ifNz_true (c := .eq (.reg 0) (.add (.const 5) (.add (.mul (.const 4) (.reg 2)) (.mul (.const 5) (.reg 3)))))
        (e := .skip) (by simp only [RExpr.eval, ht2_r0, ht2_r2, ht2_r3]; rw [if_pos (by omega)]; exact Nat.one_ne_zero) hEqV hinner
      have houter := ha1.seq (ha2.seq (hif2.seq (BImp.Run.skip _ V M)))
      have hif1 := BImp.Run.ifNz_true (c := .lt (.const 4) (.reg 0)) (e := .skip)
        (by simp [RExpr.eval, hs3_r0, show 4 < xs.length by omega])
        (by simp [RExpr.maxVal, RExpr.eval, hs3_r0]; omega) houter
      have hfull : realXZValidateBImp.Run st u2 (60 * L + 120) V M :=
        (hp1.seq (hp2.seq (hp3.seq (hif1.seq (BImp.Run.skip _ V M))))).mono
          (by have h45 : 4 * N + 5 * E ≤ L := (by omega)
              clear * - h45; simp only [RExpr.steps]; omega) le_rfl le_rfl
      rcases hu2_inv with ⟨ho2, hm2, hr0_2, hr1_2, hr2_2, hr3_2, _, hr13_2, hr14_2, hr4_2⟩
      refine ⟨u2, hfull, ho2, hm2, hr0_2, ?_⟩
      unfold natListToRealXZInt?
      rw [dif_pos h5]
      dsimp only
      change match (if _hlen : xs.length = 5 + 4 * N + 5 * E then _ else (none : Option RealXZInt)) with | none => _ | some Rz => _
      rw [dif_pos hlenEq]
      have hall_eq : (((List.range E).map fun j =>
          let base := 5 + 4 * N + 5 * j
          (xs[base]?.getD 0, xs[base + 1]?.getD 0, xs[base + 2]?.getD 0 != 0, xs[base + 3]?.getD 0 != 0, decZ (xs[base + 4]?.getD 0))).all
          fun e => decide (e.1 < e.2.1 ∧ e.2.1 < N)) = ok2 E := by
        rw [List.all_map]; rfl
      rw [hall_eq]
      cases hok : ok2 E
      · rw [hok] at hr1_2; simp only [Bool.false_eq_true, ↓reduceIte] at hr1_2 ⊢
        exact ⟨hr1_2, hr13_2, hr14_2⟩
      · rw [hok] at hr1_2; simp only [↓reduceIte] at hr1_2 ⊢
        refine ⟨hr1_2, hr2_2, by simp [hr3_2, E], ?_⟩
        rw [hr4_2]; dsimp only [baseSum1]
        have hc_abs : (decZ (xs[2]?.getD 0)).natAbs = (xs[2]?.getD 0) / 2 := decZ_natAbs _
        have hsum1_eq : ((List.range N).map f1).sum =
            (((List.range N).map fun q => decZ (xs[5 + 2 * N + q]?.getD 0)).map Int.natAbs).sum +
            (((List.range N).map fun q => decZ (xs[5 + 3 * N + q]?.getD 0)).map Int.natAbs).sum := by
          simp only [List.map_map, Function.comp_def, decZ_natAbs]
          have hgen : ∀ (l : List ℕ) (g1 g2 : ℕ → ℕ), (l.map fun q => g1 q + g2 q).sum = (l.map g1).sum + (l.map g2).sum := fun l g1 g2 => by
            induction l with | nil => simp | cons a tl ih => simp [ih]; omega
          exact hgen (List.range N) (fun q => (xs[5 + 2 * N + q]?.getD 0) / 2) (fun q => (xs[5 + 3 * N + q]?.getD 0) / 2)
        have hsum2_eq : ((List.range E).map f2).sum =
            (((List.range E).map fun j =>
              (xs[5 + 4 * N + 5 * j]?.getD 0, xs[5 + 4 * N + 5 * j + 1]?.getD 0,
               xs[5 + 4 * N + 5 * j + 2]?.getD 0 != 0, xs[5 + 4 * N + 5 * j + 3]?.getD 0 != 0,
               decZ (xs[5 + 4 * N + 5 * j + 4]?.getD 0))).map fun e => e.2.2.2.2.natAbs).sum := by
          simp only [List.map_map, Function.comp_def, decZ_natAbs]; rfl
        simp only [List.length_map, List.length_range]
        rw [hc_abs, ← hsum1_eq, ← hsum2_eq]; omega
    · -- `xs.length ≠ 5 + 4 * N + 5 * E`
      have hfull : realXZValidateBImp.Run st t2 (60 * L + 120) V M :=
        (hp1.seq (hp2.seq (hp3.seq ((BImp.Run.ifNz_true (c := .lt (.const 4) (.reg 0)) (e := .skip)
          (by simp [RExpr.eval, hs3_r0, show 4 < xs.length by omega])
          (by simp [RExpr.maxVal, hs3_r0]; omega)
          (ha1.seq (ha2.seq ((BImp.Run.ifNz_false (c := .eq (.reg 0) (.add (.const 5) (.add (.mul (.const 4) (.reg 2)) (.mul (.const 5) (.reg 3)))))
            (by simp only [RExpr.eval, ht2_r0, ht2_r2, ht2_r3]; rw [if_neg (by omega)]) hEqV (BImp.Run.skip t2 V M)).seq (BImp.Run.skip _ V M))))).seq (BImp.Run.skip _ V M))))).mono
          (by clear * -; simp [RExpr.steps]) le_rfl le_rfl
      refine ⟨t2, hfull, rfl, rfl, ht2_r0, ?_⟩
      unfold natListToRealXZInt?
      rw [dif_pos h5]; dsimp only
      change match (if _hlen : xs.length = 5 + 4 * N + 5 * E then _ else (none : Option RealXZInt)) with | none => _ | some _ => _
      rw [dif_neg hlenEq]
      exact ⟨by simp [t2, t1, ImpState.setReg, hs3_r1], by simp [t2, t1, ImpState.setReg, hs3_r13], by simp [t2, t1, ImpState.setReg, hs3_r14]⟩
  · -- `¬ (5 ≤ xs.length)`
    have hfull : realXZValidateBImp.Run st s3 (60 * L + 120) V M :=
      (hp1.seq (hp2.seq (hp3.seq ((BImp.Run.ifNz_false (c := .lt (.const 4) (.reg 0))
        (by simp [RExpr.eval, hs3_r0, show ¬(4 < xs.length) by omega])
        (by simp [RExpr.maxVal, hs3_r0]; omega) (BImp.Run.skip s3 V M)).seq (BImp.Run.skip _ V M))))).mono
        (by clear * -; simp [RExpr.steps]) le_rfl le_rfl
    refine ⟨s3, hfull, rfl, rfl, hs3_r0, ?_⟩
    unfold natListToRealXZInt?; rw [dif_neg h5]
    exact ⟨hs3_r1, hs3_r13, hs3_r14⟩

/-- Pass 2 of Stage 6: compute and store `B, s, P, P2, r3, r3_2, 0, 0` at `mem[r0 .. r0 + 7]`,
    and set `r13 := r0 + 8 + 3 * r2` (`outBase`), `r14 := 0`. -/
def cmpSetupScalarsBImp : BImp :=
  bSeq [
    .store (.reg 0) (.reg 4),
    .assign 5 (.mul (.reg 4) (.reg 4)),
    .assign 5 (.mul (.const 3000000000000000000) (.mul (.reg 5) (.reg 4))),
    .store (.add (.reg 0) (.const 1)) (.reg 5),
    .assign 6 (.mul (.const 2000) (.mul (.reg 5) (.reg 4))),
    .store (.add (.reg 0) (.const 2)) (.reg 6),
    .assign 7 (.mul (.reg 6) (.reg 6)),
    .store (.add (.reg 0) (.const 3)) (.reg 7),
    .assign 8 (.mul (.const 3) (.reg 7)),
    .sqrt 8 9 10 11,
    .store (.add (.reg 0) (.const 4)) (.reg 9),
    .assign 8 (.mul (.const 3) (.mul (.reg 7) (.reg 7))),
    .sqrt 8 9 10 11,
    .store (.add (.reg 0) (.const 5)) (.reg 9),
    .store (.add (.reg 0) (.const 6)) (.const 0),
    .store (.add (.reg 0) (.const 7)) (.const 0),
    .assign 13 (.add (.add (.reg 0) (.const 8)) (.mul (.const 3) (.reg 2))),
    .assign 14 (.const 0)
  ]

lemma cmpSetupScalarsBImp_ok : cmpSetupScalarsBImp.ok = true := by decide

lemma imp_assign_step {dst : Fin 16} {e : RExpr} {s s' : ImpState} {v V M : ℕ}
    (hs' : s' = s.setReg dst v)
    (he : e.eval s.regs s.mem = v) (hv : e.maxVal s.regs s.mem ≤ V) :
    (BImp.assign dst e).Run s s' (e.steps + 1) V M := hs' ▸ BImp.Run.assign he hv

lemma imp_store_step {a v : RExpr} {s s' : ImpState} {idx val V M : ℕ}
    (hs' : s' = { s with mem := memWrite s.mem idx val })
    (ha : a.eval s.regs s.mem = idx) (hv : v.eval s.regs s.mem = val)
    (haV : a.maxVal s.regs s.mem ≤ V) (hvV : v.maxVal s.regs s.mem ≤ V) (hM : idx < M) :
    (BImp.store a v).Run s s' (a.steps + v.steps + 1) V M := hs' ▸ BImp.Run.store ha hv haV hvV hM

lemma exists_setReg (s : ImpState) (r : Fin 16) (v : ℕ) :
    ∃ s' : ImpState, s' = s.setReg r v ∧ s'.out = s.out ∧ s'.mem = s.mem ∧ s'.regs r = v ∧
      ∀ a, a ≠ r → s'.regs a = s.regs a :=
  ⟨s.setReg r v, rfl, rfl, rfl,
    by simp only [ImpState.setReg, Function.update_self],
    fun a h => by simp only [ImpState.setReg, Function.update_of_ne h]⟩

lemma exists_setMem (s : ImpState) (idx val : ℕ) :
    ∃ s' : ImpState, s' = { s with mem := memWrite s.mem idx val } ∧ s'.out = s.out ∧ s'.regs = s.regs ∧
      s'.mem = memWrite s.mem idx val :=
  ⟨{ s with mem := memWrite s.mem idx val }, rfl, rfl, rfl, rfl⟩

lemma exists_setRegMem (s : ImpState) (r : Fin 16) (v idx val : ℕ) :
    ∃ s' : ImpState, s' = { s.setReg r v with mem := memWrite s.mem idx val } ∧
      s'.out = s.out ∧ s'.mem = memWrite s.mem idx val ∧ s'.regs r = v ∧
      ∀ a, a ≠ r → s'.regs a = s.regs a :=
  ⟨{ s.setReg r v with mem := memWrite s.mem idx val }, rfl, rfl, rfl,
    by simp only [ImpState.setReg, Function.update_self],
    fun a h => by simp only [ImpState.setReg, Function.update_of_ne h]⟩

lemma exists_sqrt3 (s : ImpState) (v : ℕ) :
    ∃ s' : ImpState, s' = ((s.setReg 9 v).setReg 10 0).setReg 11 0 ∧ s'.out = s.out ∧ s'.mem = s.mem ∧
      s'.regs 9 = v ∧ ∀ a, a ≠ 9 → a ≠ 10 → a ≠ 11 → s'.regs a = s.regs a :=
  ⟨((s.setReg 9 v).setReg 10 0).setReg 11 0, rfl, rfl, rfl,
    by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (9 : Fin 16) ≠ 11),
      Function.update_of_ne (ne_of_beq_false rfl : (9 : Fin 16) ≠ 10), Function.update_self],
    fun a h9 h10 h11 => by simp only [ImpState.setReg, Function.update_of_ne h11, Function.update_of_ne h10, Function.update_of_ne h9]⟩

lemma cmpSetupScalarsBImp_run {st : ImpState} {len N E B V M : ℕ}
    (hr0 : st.regs 0 = len) (hr2 : st.regs 2 = N) (hr3 : st.regs 3 = E) (hr4 : st.regs 4 = B)
    (hV_sc : let s := 3000000000000000000 * B ^ 3; let P := 2000 * s * B; let P2 := P * P
      (3 * P2 * P2 + 1) ^ 2 + 2 ≤ V ∧ len + 8 + 3 * N ≤ V ∧ 3000000000000000000 ≤ V ∧ B ≤ V)
    (hM : len + 8 ≤ M) :
    let s := 3000000000000000000 * B ^ 3
    let P := 2000 * s * B
    let P2 := P * P
    let r3 := Nat.sqrt (3 * P2)
    let r3_2 := Nat.sqrt (3 * P2 * P2)
    ∃ st' : ImpState,
      cmpSetupScalarsBImp.Run st st' (80 * (Nat.log 2 (3 * P2 * P2 + 1) + 2) + 120) V M ∧
      st'.out = st.out ∧
      st'.regs 0 = len ∧ st'.regs 2 = N ∧ st'.regs 3 = E ∧
      st'.regs 13 = len + 8 + 3 * N ∧ st'.regs 14 = 0 ∧
      (∀ j, j < len → memRead st'.mem j = memRead st.mem j) ∧
      memRead st'.mem len = B ∧ memRead st'.mem (len + 1) = s ∧ memRead st'.mem (len + 2) = P ∧
      memRead st'.mem (len + 3) = P2 ∧ memRead st'.mem (len + 4) = r3 ∧ memRead st'.mem (len + 5) = r3_2 ∧
      memRead st'.mem (len + 6) = 0 ∧ memRead st'.mem (len + 7) = 0 := by
  intro s P P2 r3 r3_2
  obtain ⟨s', hs'_eq⟩ : ∃ x, x = s := ⟨s, rfl⟩
  obtain ⟨P', hP'_eq⟩ : ∃ x, x = P := ⟨P, rfl⟩
  obtain ⟨P2', hP2'_eq⟩ : ∃ x, x = P2 := ⟨P2, rfl⟩
  obtain ⟨r3', hr3'_eq⟩ : ∃ x, x = r3 := ⟨r3, rfl⟩
  obtain ⟨r32', hr32'_eq⟩ : ∃ x, x = r3_2 := ⟨r3_2, rfl⟩
  rw [← hs'_eq, ← hP'_eq, ← hP2'_eq, ← hr3'_eq, ← hr32'_eq]
  have hV_sc' : (3 * P2' * P2' + 1) ^ 2 + 2 ≤ V ∧ len + 8 + 3 * N ≤ V ∧ 3000000000000000000 ≤ V ∧ B ≤ V := by
    rw [hP2'_eq]; exact hV_sc
  rcases hV_sc' with ⟨hV_sq, hV_out, hV_3e18, hV_B⟩
  have hs_eq : 3000000000000000000 * (B * B * B) = s' := by rw [hs'_eq]; dsimp only [s]; ring
  have hP_eq : 2000 * (s' * B) = P' := by rw [hP'_eq, hs'_eq]; dsimp only [P]; ring
  have hP2_eq : P' * P' = P2' := by rw [hP2'_eq, hP'_eq]
  have hr3_eq : Nat.sqrt (3 * P2') = r3' := by rw [hr3'_eq, hP2'_eq]
  have hr32_eq : Nat.sqrt (3 * P2' * P2') = r32' := by rw [hr32'_eq, hP2'_eq]
  clear hV_sc hs'_eq hP'_eq hP2'_eq hr3'_eq hr32'_eq s P P2 r3 r3_2
  have h3P2_eq : 3 * (P2' * P2') = 3 * P2' * P2' := by ring
  have hsq_le : ∀ x, x ≤ (x + 1) ^ 2 + 2 := fun x => by
    have : x ≤ (x + 1) * (x + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    rw [sq]; omega
  have hP2_le_3P22 : P2' ≤ 3 * P2' * P2' := by
    rcases Nat.eq_zero_or_pos P2' with h0 | hp
    · simp [h0]
    · exact le_trans (Nat.le_mul_of_pos_left P2' (by decide : 0 < 3)) (Nat.le_mul_of_pos_right _ hp)
  have h3P2_le : 3 * P2' ≤ 3 * P2' * P2' := by
    rcases Nat.eq_zero_or_pos P2' with h0 | hp
    · simp [h0]
    · exact Nat.le_mul_of_pos_right (3 * P2') hp
  have hB2_le_s : B * B ≤ s' := by
    rcases Nat.eq_zero_or_pos B with h0 | hp
    · simp [h0]
    · have : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hp
      have : B * B * B ≤ s' := by rw [← hs_eq]; exact Nat.le_mul_of_pos_left _ (by norm_num)
      omega
  have hs_le_P : s' ≤ P' := by
    rcases Nat.eq_zero_or_pos B with h0 | hp
    · simp [h0] at hs_eq; rw [← hs_eq]; exact Nat.zero_le _
    · rw [← hP_eq]; have : s' ≤ s' * B := Nat.le_mul_of_pos_right _ hp; omega
  have hP_le_P2 : P' ≤ P2' := by
    rcases Nat.eq_zero_or_pos P' with h0 | hp
    · simp [h0]
    · rw [← hP2_eq]; exact Nat.le_mul_of_pos_right _ hp
  have hV_3P22 : 3 * P2' * P2' ≤ V := le_trans (hsq_le _) hV_sq
  have hV_P22 : P2' * P2' ≤ V := by omega
  have hV_3P2 : 3 * P2' ≤ V := le_trans h3P2_le hV_3P22
  have hV_P2 : P2' ≤ V := le_trans hP2_le_3P22 hV_3P22
  have hV_P : P' ≤ V := le_trans hP_le_P2 hV_P2
  have hV_s : s' ≤ V := le_trans hs_le_P hV_P
  have hV_B2 : B * B ≤ V := le_trans hB2_le_s hV_s
  have hV_B3 : B * B * B ≤ V := by
    have : B * B * B ≤ s' := by rw [← hs_eq]; exact Nat.le_mul_of_pos_left _ (by norm_num)
    exact le_trans this hV_s
  have hV_sB : s' * B ≤ V := by
    have : s' * B ≤ P' := by rw [← hP_eq]; exact Nat.le_mul_of_pos_left _ (by norm_num)
    exact le_trans this hV_P
  have hV_r3 : r3' ≤ V := le_trans (by rw [← hr3_eq]; exact Nat.sqrt_le_self _) hV_3P2
  have hV_r32 : r32' ≤ V := le_trans (by rw [← hr32_eq]; exact Nat.sqrt_le_self _) hV_3P22
  have hV_sq1 : (3 * P2' + 1) ^ 2 + 2 ≤ V :=
    le_trans (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right h3P2_le 1) 2) 2) hV_sq
  have hlog_le : Nat.log 2 (3 * P2' + 1) ≤ Nat.log 2 (3 * P2' * P2' + 1) := Nat.log_mono_right (by omega)
  obtain ⟨s1, hs1_eq, hs1_o, hs1_rg, hs1_m⟩ := exists_setMem st len B
  obtain ⟨s2, hs2_eq, hs2_o, hs2_m, hs2_r5, hs2_rk⟩ := exists_setReg s1 5 (B * B)
  obtain ⟨s3, hs3_eq, hs3_o, hs3_m, hs3_r5, hs3_rk⟩ := exists_setReg s2 5 s'
  obtain ⟨s4, hs4_eq, hs4_o, hs4_rg, hs4_m⟩ := exists_setMem s3 (len + 1) s'
  obtain ⟨s5, hs5_eq, hs5_o, hs5_m, hs5_r6, hs5_rk⟩ := exists_setReg s4 6 P'
  obtain ⟨s6, hs6_eq, hs6_o, hs6_rg, hs6_m⟩ := exists_setMem s5 (len + 2) P'
  obtain ⟨s7, hs7_eq, hs7_o, hs7_m, hs7_r7, hs7_rk⟩ := exists_setReg s6 7 P2'
  obtain ⟨s8, hs8_eq, hs8_o, hs8_rg, hs8_m⟩ := exists_setMem s7 (len + 3) P2'
  obtain ⟨s9, hs9_eq, hs9_o, hs9_m, hs9_r8, hs9_rk⟩ := exists_setReg s8 8 (3 * P2')
  obtain ⟨s10, hs10_eq0, hs10_o, hs10_m, hs10_r9, hs10_rk⟩ := exists_sqrt3 s9 r3'
  obtain ⟨s11, hs11_eq, hs11_o, hs11_rg, hs11_m⟩ := exists_setMem s10 (len + 4) r3'
  obtain ⟨s12, hs12_eq, hs12_o, hs12_m, hs12_r8, hs12_rk⟩ := exists_setReg s11 8 (3 * P2' * P2')
  obtain ⟨s13, hs13_eq0, hs13_o, hs13_m, hs13_r9, hs13_rk⟩ := exists_sqrt3 s12 r32'
  obtain ⟨s14, hs14_eq, hs14_o, hs14_rg, hs14_m⟩ := exists_setMem s13 (len + 5) r32'
  obtain ⟨s15, hs15_eq, hs15_o, hs15_rg, hs15_m⟩ := exists_setMem s14 (len + 6) 0
  obtain ⟨s16, hs16_eq, hs16_o, hs16_rg, hs16_m⟩ := exists_setMem s15 (len + 7) 0
  obtain ⟨s17, hs17_eq, hs17_o, hs17_m, hs17_r13, hs17_rk⟩ := exists_setReg s16 13 (len + 8 + 3 * N)
  obtain ⟨s18, hs18_eq, hs18_o, hs18_m, hs18_r14, hs18_rk⟩ := exists_setReg s17 14 0
  have hreg_keep : ∀ r : Fin 16, r ≠ 5 → r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 →
      s1.regs r = st.regs r ∧ s2.regs r = st.regs r ∧ s3.regs r = st.regs r ∧ s4.regs r = st.regs r ∧
      s5.regs r = st.regs r ∧ s6.regs r = st.regs r ∧ s7.regs r = st.regs r ∧ s8.regs r = st.regs r ∧
      s9.regs r = st.regs r ∧ s10.regs r = st.regs r ∧ s11.regs r = st.regs r ∧ s12.regs r = st.regs r ∧
      s13.regs r = st.regs r ∧ s14.regs r = st.regs r ∧ s15.regs r = st.regs r ∧ s16.regs r = st.regs r := by
    intro r h5 h6 h7 h8 h9 h10 h11
    have e1 : s1.regs r = st.regs r := congrFun hs1_rg r
    have e2 : s2.regs r = st.regs r := (hs2_rk r h5).trans e1
    have e3 : s3.regs r = st.regs r := (hs3_rk r h5).trans e2
    have e4 : s4.regs r = st.regs r := (congrFun hs4_rg r).trans e3
    have e5 : s5.regs r = st.regs r := (hs5_rk r h6).trans e4
    have e6 : s6.regs r = st.regs r := (congrFun hs6_rg r).trans e5
    have e7 : s7.regs r = st.regs r := (hs7_rk r h7).trans e6
    have e8 : s8.regs r = st.regs r := (congrFun hs8_rg r).trans e7
    have e9 : s9.regs r = st.regs r := (hs9_rk r h8).trans e8
    have e10 : s10.regs r = st.regs r := (hs10_rk r h9 h10 h11).trans e9
    have e11 : s11.regs r = st.regs r := (congrFun hs11_rg r).trans e10
    have e12 : s12.regs r = st.regs r := (hs12_rk r h8).trans e11
    have e13 : s13.regs r = st.regs r := (hs13_rk r h9 h10 h11).trans e12
    have e14 : s14.regs r = st.regs r := (congrFun hs14_rg r).trans e13
    have e15 : s15.regs r = st.regs r := (congrFun hs15_rg r).trans e14
    have e16 : s16.regs r = st.regs r := (congrFun hs16_rg r).trans e15
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16⟩
  have h0k := hreg_keep 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
  have h2k := hreg_keep 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
  have h3k := hreg_keep 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
  have h4k := hreg_keep 4 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
  have hs4_r5 : s4.regs 5 = s' := (congrFun hs4_rg 5).trans hs3_r5
  have hs6_r6 : s6.regs 6 = P' := (congrFun hs6_rg 6).trans hs5_r6
  have hs8_r7 : s8.regs 7 = P2' := (congrFun hs8_rg 7).trans hs7_r7
  have hs11_r7 : s11.regs 7 = P2' :=
    (congrFun hs11_rg 7).trans ((hs10_rk 7 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans
      ((hs9_rk 7 (ne_of_beq_false rfl)).trans hs8_r7))
  have hs18_out : s18.out = st.out := by
    rw [hs18_o, hs17_o, hs16_o, hs15_o, hs14_o, hs13_o, hs12_o, hs11_o, hs10_o, hs9_o, hs8_o, hs7_o, hs6_o, hs5_o, hs4_o, hs3_o, hs2_o, hs1_o]
  have hs18_r0 : s18.regs 0 = len := (hs18_rk 0 (ne_of_beq_false rfl)).trans ((hs17_rk 0 (ne_of_beq_false rfl)).trans (h0k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr0))
  have hs18_r2 : s18.regs 2 = N := (hs18_rk 2 (ne_of_beq_false rfl)).trans ((hs17_rk 2 (ne_of_beq_false rfl)).trans (h2k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr2))
  have hs18_r3 : s18.regs 3 = E := (hs18_rk 3 (ne_of_beq_false rfl)).trans ((hs17_rk 3 (ne_of_beq_false rfl)).trans (h3k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hr3))
  have hs18_r13 : s18.regs 13 = len + 8 + 3 * N := (hs18_rk 13 (ne_of_beq_false rfl)).trans hs17_r13
  have hmem_s18 : s18.mem = memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite (memWrite st.mem len B) (len + 1) s') (len + 2) P') (len + 3) P2') (len + 4) r3') (len + 5) r32') (len + 6) 0) (len + 7) 0 := by
    rw [hs18_m, hs17_m, hs16_m, hs15_m, hs14_m, hs13_m, hs12_m, hs11_m, hs10_m, hs9_m, hs8_m, hs7_m, hs6_m, hs5_m, hs4_m, hs3_m, hs2_m, hs1_m]
  have hs10_eq : s10 = ((s9.setReg 9 (Nat.sqrt (3 * P2'))).setReg 10 0).setReg 11 0 := by rw [hs10_eq0, hr3_eq]
  have hs13_eq : s13 = ((s12.setReg 9 (Nat.sqrt (3 * P2' * P2'))).setReg 10 0).setReg 11 0 := by rw [hs13_eq0, hr32_eq]
  have h1 := imp_store_step (a := .reg 0) (v := .reg 4) (s := st) (s' := s1) (idx := len) (val := B) (V := V) (M := M) hs1_eq
    (by simp only [RExpr.eval, hr0]) (by simp only [RExpr.eval, hr4])
    (by simp only [RExpr.maxVal, hr0]; exact le_trans (by clear * -; omega) hV_out) (by simp only [RExpr.maxVal, hr4]; exact hV_B) (by clear * - hM; omega)
  have h2 := imp_assign_step (dst := 5) (e := .mul (.reg 4) (.reg 4)) (s := s1) (s' := s2) (v := B * B) (V := V) (M := M) hs2_eq
    (by simp only [RExpr.eval, h4k.1, hr4])
    (by simp only [RExpr.maxVal, RExpr.eval, h4k.1, hr4]; (repeat' apply max_le); all_goals (first | exact hV_B | exact hV_B2))
  have h3 := imp_assign_step (dst := 5) (e := .mul (.const 3000000000000000000) (.mul (.reg 5) (.reg 4))) (s := s2) (s' := s3) (v := s') (V := V) (M := M) hs3_eq
    (by simp only [RExpr.eval, h4k.2.1, hr4, hs2_r5]; exact hs_eq)
    (by simp only [RExpr.maxVal, RExpr.eval, h4k.2.1, hr4, hs2_r5, hs_eq]
        (repeat' apply max_le); all_goals (first | exact hV_3e18 | exact hV_B2 | exact hV_B | exact hV_B3 | exact hV_s))
  have h4 := imp_store_step (a := .add (.reg 0) (.const 1)) (v := .reg 5) (s := s3) (s' := s4) (idx := len + 1) (val := s') (V := V) (M := M) hs4_eq
    (by simp only [RExpr.eval, h0k.2.2.1, hr0]) (by simp only [RExpr.eval, hs3_r5])
    (by simp only [RExpr.maxVal, RExpr.eval, h0k.2.2.1, hr0]; (repeat' apply max_le); all_goals (clear * - hV_out; omega))
    (by simp only [RExpr.maxVal, hs3_r5]; exact hV_s) (by clear * - hM; omega)
  have h5 := imp_assign_step (dst := 6) (e := .mul (.const 2000) (.mul (.reg 5) (.reg 4))) (s := s4) (s' := s5) (v := P') (V := V) (M := M) hs5_eq
    (by simp only [RExpr.eval, h4k.2.2.2.1, hr4, hs4_r5]; exact hP_eq)
    (by simp only [RExpr.maxVal, RExpr.eval, h4k.2.2.2.1, hr4, hs4_r5, hP_eq]
        have h2kV : 2000 ≤ V := le_trans (by norm_num) hV_3e18
        (repeat' apply max_le); all_goals (first | exact h2kV | exact hV_s | exact hV_B | exact hV_sB | exact hV_P))
  have h6 := imp_store_step (a := .add (.reg 0) (.const 2)) (v := .reg 6) (s := s5) (s' := s6) (idx := len + 2) (val := P') (V := V) (M := M) hs6_eq
    (by simp only [RExpr.eval, h0k.2.2.2.2.1, hr0]) (by simp only [RExpr.eval, hs5_r6])
    (by simp only [RExpr.maxVal, RExpr.eval, h0k.2.2.2.2.1, hr0]; (repeat' apply max_le); all_goals (clear * - hV_out; omega))
    (by simp only [RExpr.maxVal, hs5_r6]; exact hV_P) (by clear * - hM; omega)
  have h7 := imp_assign_step (dst := 7) (e := .mul (.reg 6) (.reg 6)) (s := s6) (s' := s7) (v := P2') (V := V) (M := M) hs7_eq
    (by simp only [RExpr.eval, hs6_r6]; exact hP2_eq)
    (by simp only [RExpr.maxVal, RExpr.eval, hs6_r6, hP2_eq]; (repeat' apply max_le); all_goals (first | exact hV_P | exact hV_P2))
  have h8 := imp_store_step (a := .add (.reg 0) (.const 3)) (v := .reg 7) (s := s7) (s' := s8) (idx := len + 3) (val := P2') (V := V) (M := M) hs8_eq
    (by simp only [RExpr.eval, h0k.2.2.2.2.2.2.1, hr0]) (by simp only [RExpr.eval, hs7_r7])
    (by simp only [RExpr.maxVal, RExpr.eval, h0k.2.2.2.2.2.2.1, hr0]; (repeat' apply max_le); all_goals (clear * - hV_out; omega))
    (by simp only [RExpr.maxVal, hs7_r7]; exact hV_P2) (by clear * - hM; omega)
  have h9 := imp_assign_step (dst := 8) (e := .mul (.const 3) (.reg 7)) (s := s8) (s' := s9) (v := 3 * P2') (V := V) (M := M) hs9_eq
    (by simp only [RExpr.eval, hs8_r7])
    (by simp only [RExpr.maxVal, RExpr.eval, hs8_r7]
        have h3V : 3 ≤ V := le_trans (by norm_num) hV_3e18
        (repeat' apply max_le); all_goals (first | exact h3V | exact hV_P2 | exact hV_3P2))
  have h10 : (BImp.sqrt 8 9 10 11).Run s9 s10 (40 * (Nat.log 2 (3 * P2' + 1) + 2) + 5) V M := by
    rw [hs10_eq]; exact BImp.Run.sqrt (x := 8) (lo := 9) (hi := 10) (mid := 11) (s := s9) (v := 3 * P2') (V := V) (M := M) hs9_r8 hV_sq1
  have h11 := imp_store_step (a := .add (.reg 0) (.const 4)) (v := .reg 9) (s := s10) (s' := s11) (idx := len + 4) (val := r3') (V := V) (M := M) hs11_eq
    (by simp only [RExpr.eval, h0k.2.2.2.2.2.2.2.2.2.1, hr0]) (by simp only [RExpr.eval, hs10_r9])
    (by simp only [RExpr.maxVal, RExpr.eval, h0k.2.2.2.2.2.2.2.2.2.1, hr0]; (repeat' apply max_le); all_goals (clear * - hV_out; omega))
    (by simp only [RExpr.maxVal, hs10_r9]; exact hV_r3) (by clear * - hM; omega)
  have h12 := imp_assign_step (dst := 8) (e := .mul (.const 3) (.mul (.reg 7) (.reg 7))) (s := s11) (s' := s12) (v := 3 * P2' * P2') (V := V) (M := M) hs12_eq
    (by simp only [RExpr.eval, hs11_r7, h3P2_eq])
    (by simp only [RExpr.maxVal, RExpr.eval, hs11_r7, h3P2_eq]
        have h3V : 3 ≤ V := le_trans (by norm_num) hV_3e18
        (repeat' apply max_le); all_goals (first | exact h3V | exact hV_P2 | exact hV_P22 | exact hV_3P22))
  have h13 : (BImp.sqrt 8 9 10 11).Run s12 s13 (40 * (Nat.log 2 (3 * P2' * P2' + 1) + 2) + 5) V M := by
    rw [hs13_eq]; exact BImp.Run.sqrt (x := 8) (lo := 9) (hi := 10) (mid := 11) (s := s12) (v := 3 * P2' * P2') (V := V) (M := M) hs12_r8 hV_sq
  have h14 := imp_store_step (a := .add (.reg 0) (.const 5)) (v := .reg 9) (s := s13) (s' := s14) (idx := len + 5) (val := r32') (V := V) (M := M) hs14_eq
    (by simp only [RExpr.eval, h0k.2.2.2.2.2.2.2.2.2.2.2.2.1, hr0]) (by simp only [RExpr.eval, hs13_r9])
    (by simp only [RExpr.maxVal, RExpr.eval, h0k.2.2.2.2.2.2.2.2.2.2.2.2.1, hr0]; (repeat' apply max_le); all_goals (clear * - hV_out; omega))
    (by simp only [RExpr.maxVal, hs13_r9]; exact hV_r32) (by clear * - hM; omega)
  have h15 := imp_store_step (a := .add (.reg 0) (.const 6)) (v := .const 0) (s := s14) (s' := s15) (idx := len + 6) (val := 0) (V := V) (M := M) hs15_eq
    (by simp only [RExpr.eval, h0k.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr0])
    rfl (by simp only [RExpr.maxVal, RExpr.eval, h0k.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr0]; (repeat' apply max_le); all_goals (clear * - hV_out; omega))
    (by simp only [RExpr.maxVal, Nat.zero_le]) (by clear * - hM; omega)
  have h16 := imp_store_step (a := .add (.reg 0) (.const 7)) (v := .const 0) (s := s15) (s' := s16) (idx := len + 7) (val := 0) (V := V) (M := M) hs16_eq
    (by simp only [RExpr.eval, h0k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr0])
    rfl (by simp only [RExpr.maxVal, RExpr.eval, h0k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hr0]; (repeat' apply max_le); all_goals (clear * - hV_out; omega))
    (by simp only [RExpr.maxVal, Nat.zero_le]) (by clear * - hM; omega)
  have h17 := imp_assign_step (dst := 13) (e := .add (.add (.reg 0) (.const 8)) (.mul (.const 3) (.reg 2))) (s := s16) (s' := s17)
    (v := len + 8 + 3 * N) (V := V) (M := M) hs17_eq
    (by simp only [RExpr.eval, h0k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, h2k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hr0, hr2])
    (by simp only [RExpr.maxVal, RExpr.eval, h0k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, h2k.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hr0, hr2]; (repeat' apply max_le); all_goals (clear * - hV_out; omega))
  have h18 := imp_assign_step (dst := 14) (e := .const 0) (s := s17) (s' := s18) (v := 0) (V := V) (M := M) hs18_eq rfl (by simp only [RExpr.maxVal, Nat.zero_le])
  have hseq := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq (h9.seq
    (h10.seq (h11.seq (h12.seq (h13.seq (h14.seq (h15.seq (h16.seq (h17.seq (h18.seq (BImp.Run.skip _ V M))))))))))))))))))
  refine ⟨s18, hseq.mono (by clear * - hlog_le; simp only [RExpr.steps]; omega) le_rfl le_rfl, hs18_out,
    hs18_r0, hs18_r2, hs18_r3, hs18_r13, hs18_r14,
    fun j hj => by
      rw [hmem_s18, memRead_memWrite_ne _ (by clear * - hj; omega), memRead_memWrite_ne _ (by clear * - hj; omega),
        memRead_memWrite_ne _ (by clear * - hj; omega), memRead_memWrite_ne _ (by clear * - hj; omega),
        memRead_memWrite_ne _ (by clear * - hj; omega), memRead_memWrite_ne _ (by clear * - hj; omega),
        memRead_memWrite_ne _ (by clear * - hj; omega), memRead_memWrite_ne _ (by clear * - hj; omega)],
    by rw [hmem_s18, memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * -; omega),
        memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * -; omega),
        memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * -; omega),
        memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_self],
    by rw [hmem_s18, memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * -; omega),
        memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * -; omega),
        memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_self],
    by rw [hmem_s18, memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * -; omega),
        memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * -; omega),
        memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_self],
    by rw [hmem_s18, memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * -; omega),
        memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_self],
    by rw [hmem_s18, memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * -; omega),
        memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_self],
    by rw [hmem_s18, memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_self],
    by rw [hmem_s18, memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_self],
    by rw [hmem_s18, memRead_memWrite_self]⟩

/-- Pass 3 of Stage 6: initialize `twoNetX[b] = 2 * oneX[b]`, `aZ[b] = 2 * oneZ[b]`, `bZ[b] = 0`
    at `mem[len + 8 .. len + 8 + 3*N - 1]`. -/
def cmpInitAccumBImp : BImp :=
  .forLoop 5 6 (.reg 2) (bSeq [
    .assign 7 (.load (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.reg 5)))),
    encZScaleConstBImp 2 7 7,
    .store (.add (.add (.reg 0) (.const 8)) (.reg 5)) (.reg 7),
    .assign 7 (.load (.add (.const 5) (.add (.mul (.const 3) (.reg 2)) (.reg 5)))),
    encZScaleConstBImp 2 7 7,
    .store (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 5))) (.reg 7),
    .store (.add (.add (.reg 0) (.const 8)) (.add (.mul (.const 2) (.reg 2)) (.reg 5))) (.const 0)
  ])

lemma cmpInitAccumBImp_ok : cmpInitAccumBImp.ok = true := by decide

lemma cmpInitAccumBImp_run {st : ImpState} {xs : List ℕ} {N E V M : ℕ}
    (hlen : xs.length = 5 + 4 * N + 5 * E)
    (hr0 : st.regs 0 = xs.length) (hr2 : st.regs 2 = N) (hr3 : st.regs 3 = E)
    (hr13 : st.regs 13 = xs.length + 8 + 3 * N) (hr14 : st.regs 14 = 0)
    (hmem_in : ∀ j (hj : j < xs.length), memRead st.mem j = xs[j])
    (hV_in : ∀ q, q < N → 2 * (xs[5 + 2 * N + q]?.getD 0) + 4 ≤ V ∧ 2 * (xs[5 + 3 * N + q]?.getD 0) + 4 ≤ V)
    (hV_addr : xs.length + 8 + 3 * N ≤ V) (hM : xs.length + 8 + 3 * N ≤ M) :
    ∃ st' : ImpState,
      cmpInitAccumBImp.Run st st' (120 * N + 20) V M ∧
      st'.out = st.out ∧
      st'.regs 0 = xs.length ∧ st'.regs 2 = N ∧ st'.regs 3 = E ∧
      st'.regs 13 = xs.length + 8 + 3 * N ∧ st'.regs 14 = 0 ∧
      (∀ j, j < xs.length + 8 → memRead st'.mem j = memRead st.mem j) ∧
      (∀ b, b < N →
        memRead st'.mem (xs.length + 8 + b) = encZ (2 * decZ (xs[5 + 2 * N + b]?.getD 0)) ∧
        memRead st'.mem (xs.length + 8 + N + b) = encZ (2 * decZ (xs[5 + 3 * N + b]?.getD 0)) ∧
        memRead st'.mem (xs.length + 8 + 2 * N + b) = encZ 0) := by
  let Inv (k : ℕ) (s : ImpState) : Prop :=
    s.out = st.out ∧ s.regs 0 = xs.length ∧ s.regs 2 = N ∧ s.regs 3 = E ∧
    s.regs 5 = k ∧ s.regs 13 = xs.length + 8 + 3 * N ∧ s.regs 14 = 0 ∧
    (∀ j, j < xs.length + 8 → memRead s.mem j = memRead st.mem j) ∧
    (∀ b, b < k →
      memRead s.mem (xs.length + 8 + b) = encZ (2 * decZ (xs[5 + 2 * N + b]?.getD 0)) ∧
      memRead s.mem (xs.length + 8 + N + b) = encZ (2 * decZ (xs[5 + 3 * N + b]?.getD 0)) ∧
      memRead s.mem (xs.length + 8 + 2 * N + b) = encZ 0)
  obtain ⟨sf, hinv, hrun⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 2)
    (body := bSeq [
      .assign 7 (.load (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.reg 5)))),
      encZScaleConstBImp 2 7 7,
      .store (.add (.add (.reg 0) (.const 8)) (.reg 5)) (.reg 7),
      .assign 7 (.load (.add (.const 5) (.add (.mul (.const 3) (.reg 2)) (.reg 5)))),
      encZScaleConstBImp 2 7 7,
      .store (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 5))) (.reg 7),
      .store (.add (.add (.reg 0) (.const 8)) (.add (.mul (.const 2) (.reg 2)) (.reg 5))) (.const 0)])
    (s := st) (N := N) (K := 112) (V := V) (M := M) Inv
    (by simp [RExpr.eval, hr2]) (by simp [RExpr.maxVal, hr2]; omega) (by omega)
    (by refine ⟨rfl, ?_, ?_, ?_, by simp [ImpState.setReg], ?_, ?_, fun _ _ => rfl, fun _ h => by omega⟩
        · simp [ImpState.setReg, hr0]
        · simp [ImpState.setReg, hr2]
        · simp [ImpState.setReg, hr3]
        · simp [ImpState.setReg, hr13]
        · simp [ImpState.setReg, hr14])
    (fun j hj s hinv => by
      rcases hinv with ⟨ho, hr0s, hr2s, hr3s, hr5s, hr13s, hr14s, hlo, hacc⟩
      have hxj : memRead s.mem (5 + 2 * N + j) = xs[5 + 2 * N + j]?.getD 0 := by
        rw [hlo _ (by omega), hmem_in _ (by omega), List.getElem?_eq_getElem (by omega)]; rfl
      have hzj : memRead s.mem (5 + 3 * N + j) = xs[5 + 3 * N + j]?.getD 0 := by
        rw [hlo _ (by omega), hmem_in _ (by omega), List.getElem?_eq_getElem (by omega)]; rfl
      set ex := xs[5 + 2 * N + j]?.getD 0
      set ez := xs[5 + 3 * N + j]?.getD 0
      have ⟨hVx, hVz⟩ := hV_in j hj
      have hsc_x_le : encZScaleNat 2 ex ≤ 2 * ex + 1 := by unfold encZScaleNat; split_ifs <;> omega
      have hsc_z_le : encZScaleNat 2 ez ≤ 2 * ez + 1 := by unfold encZScaleNat; split_ifs <;> omega
      let q1 := s.setReg 7 ex
      let q2 := q1.setReg 7 (encZScaleNat 2 ex)
      let q3 : ImpState := { q2 with mem := memWrite q2.mem (xs.length + 8 + j) (encZScaleNat 2 ex) }
      let q4 := q3.setReg 7 ez
      let q5 := q4.setReg 7 (encZScaleNat 2 ez)
      let q6 : ImpState := { q5 with mem := memWrite q5.mem (xs.length + 8 + N + j) (encZScaleNat 2 ez) }
      let q7 : ImpState := { q6 with mem := memWrite q6.mem (xs.length + 8 + 2 * N + j) 0 }
      have h1 := BImp.Run.assign (dst := 7) (e := .load (.add (.const 5) (.add (.mul (.const 2) (.reg 2)) (.reg 5))))
        (s := s) (v := ex) (V := V) (M := M)
        (by simp [RExpr.eval, hr2s, hr5s, show 5 + (2 * N + j) = 5 + 2 * N + j by omega, hxj])
        (by simp only [RExpr.maxVal, RExpr.eval, hr2s, hr5s, show 5 + (2 * N + j) = 5 + 2 * N + j by omega, hxj]; (repeat' apply max_le); all_goals omega)
      have h2 := encZScaleConstBImp_run (k := 2) (src := 7) (dst := 7) (s := q1) (e := ex) (V := V) (M := M)
        (by simp [q1, ImpState.setReg]) (by omega)
      have h3 := BImp.Run.store (a := .add (.add (.reg 0) (.const 8)) (.reg 5)) (v := .reg 7)
        (s := q2) (idx := xs.length + 8 + j) (val := encZScaleNat 2 ex) (V := V) (M := M)
        (by simp [RExpr.eval, q2, q1, ImpState.setReg, hr0s, hr5s])
        (by simp [RExpr.eval, q2, ImpState.setReg])
        (by simp [RExpr.maxVal, RExpr.eval, q2, q1, ImpState.setReg, hr0s, hr5s]; omega)
        (by simp [RExpr.maxVal, q2, ImpState.setReg]; omega) (by omega)
      have h4 := BImp.Run.assign (dst := 7) (e := .load (.add (.const 5) (.add (.mul (.const 3) (.reg 2)) (.reg 5))))
        (s := q3) (v := ez) (V := V) (M := M)
        (by simp only [RExpr.eval, q3, q2, q1, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hr2s, hr5s]
            rw [show 5 + (3 * N + j) = 5 + 3 * N + j by omega, memRead_memWrite_ne _ (by omega), hzj])
        (by simp only [RExpr.maxVal, RExpr.eval, q3, q2, q1, ImpState.setReg, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true, hr2s, hr5s]
            rw [show 5 + (3 * N + j) = 5 + 3 * N + j by omega, memRead_memWrite_ne _ (by omega), hzj]
            (repeat' apply max_le); all_goals omega)
      have h5 := encZScaleConstBImp_run (k := 2) (src := 7) (dst := 7) (s := q4) (e := ez) (V := V) (M := M)
        (by simp [q4, ImpState.setReg]) (by omega)
      have h6 := BImp.Run.store (a := .add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 5))) (v := .reg 7)
        (s := q5) (idx := xs.length + 8 + N + j) (val := encZScaleNat 2 ez) (V := V) (M := M)
        (by simp [RExpr.eval, q5, q4, q3, q2, q1, ImpState.setReg, hr0s, hr2s, hr5s]; omega)
        (by simp [RExpr.eval, q5, ImpState.setReg])
        (by simp [RExpr.maxVal, RExpr.eval, q5, q4, q3, q2, q1, ImpState.setReg, hr0s, hr2s, hr5s]; omega)
        (by simp [RExpr.maxVal, q5, ImpState.setReg]; omega) (by omega)
      have h7 := BImp.Run.store (a := .add (.add (.reg 0) (.const 8)) (.add (.mul (.const 2) (.reg 2)) (.reg 5))) (v := .const 0)
        (s := q6) (idx := xs.length + 8 + 2 * N + j) (val := 0) (V := V) (M := M)
        (by simp [RExpr.eval, q6, q5, q4, q3, q2, q1, ImpState.setReg, hr0s, hr2s, hr5s]; omega)
        rfl (by simp [RExpr.maxVal, RExpr.eval, q6, q5, q4, q3, q2, q1, ImpState.setReg, hr0s, hr2s, hr5s]; omega)
        (by simp [RExpr.maxVal]) (by omega)
      refine ⟨q7, (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (BImp.Run.skip _ V M)))))))).mono (by simp [RExpr.steps]) le_rfl le_rfl, ?_⟩
      refine ⟨ho, ?_, ?_, ?_, by simp [ImpState.setReg], ?_, ?_, ?_, ?_⟩
      · simp [q7, q6, q5, q4, q3, q2, q1, ImpState.setReg, hr0s]
      · simp [q7, q6, q5, q4, q3, q2, q1, ImpState.setReg, hr2s]
      · simp [q7, q6, q5, q4, q3, q2, q1, ImpState.setReg, hr3s]
      · simp [q7, q6, q5, q4, q3, q2, q1, ImpState.setReg, hr13s]
      · simp [q7, q6, q5, q4, q3, q2, q1, ImpState.setReg, hr14s]
      · intro idx hidx
        simp only [q7, q6, q5, q4, q3, q2, q1, ImpState.setReg]
        rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]
        exact hlo idx hidx
      · intro b hb
        by_cases hbj : b = j
        · subst hbj
          refine ⟨?_, ?_, ?_⟩
          · simp only [q7, q6, q5, q4, q3, q2, q1, ImpState.setReg]
            rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega), memRead_memWrite_self]
            exact encZScaleNat_eq_encZ 2 ex
          · simp only [q7, q6, q5, q4, q3, q2, q1, ImpState.setReg]
            rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_self]
            exact encZScaleNat_eq_encZ 2 ez
          · simp only [q7, q6, q5, q4, q3, q2, q1, ImpState.setReg, memRead_memWrite_self]; rfl
        · have hbl : b < j := by omega
          have ⟨hbx, hbz, hbb⟩ := hacc b hbl
          refine ⟨?_, ?_, ?_⟩
          · simp only [q7, q6, q5, q4, q3, q2, q1, ImpState.setReg]
            rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]; exact hbx
          · simp only [q7, q6, q5, q4, q3, q2, q1, ImpState.setReg]
            rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]; exact hbz
          · simp only [q7, q6, q5, q4, q3, q2, q1, ImpState.setReg]
            rw [memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega), memRead_memWrite_ne _ (by omega)]; exact hbb)
  rcases hinv with ⟨ho, hr0', hr2', hr3', _, hr13', hr14', hlo, hacc⟩
  exact ⟨sf, hrun.mono (by simp [RExpr.steps]; omega) le_rfl le_rfl, ho, hr0', hr2', hr3', hr13', hr14', hlo, hacc⟩

/-- Pass 4 of Stage 6: accumulate all `cmpSideDelta` updates over `j < E` into
    `twoNetX`, `aZ`, `bZ`, `cRat2`, `cIrrat2`. -/
def cmpEdgeAccumBImp : BImp :=
  let addAZ_UV_cRat (negFlag : Bool) (cRatK : ℕ) : BImp :=
    bSeq [
      .assign 15 (.mul (.const 2) (.div (.reg 12) (.const 2))),
      if negFlag then encZNegBImp 15 15 else .skip,
      .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 8))),
      addMemEncZBImp 1 15 7,
      .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 9))),
      addMemEncZBImp 1 15 7,
      .assign 15 (.mul (.const (2 * cRatK)) (.div (.reg 12) (.const 2))),
      .assign 1 (.add (.reg 0) (.const 6)),
      addMemEncZBImp 1 15 7
    ]
  let addXB_cIrrat (targetReg : Fin 16) : BImp :=
    bSeq [
      encZNegBImp 12 15,
      .assign 1 (.add (.add (.reg 0) (.const 8)) (.reg targetReg)),
      addMemEncZBImp 1 15 7,
      .assign 15 (.mul (.const 2) (.div (.reg 12) (.const 2))),
      .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.mul (.const 2) (.reg 2)) (.reg targetReg))),
      addMemEncZBImp 1 15 7,
      .assign 15 (.mul (.const 22) (.div (.reg 12) (.const 2))),
      .assign 1 (.add (.reg 0) (.const 7)),
      addMemEncZBImp 1 15 7
    ]
  .forLoop 5 6 (.reg 3) (bSeq [
    .assign 7 (.add (.const 5) (.add (.mul (.const 4) (.reg 2)) (.mul (.const 5) (.reg 5)))),
    .assign 8 (.load (.reg 7)),
    .assign 9 (.load (.add (.reg 7) (.const 1))),
    .assign 10 (.load (.add (.reg 7) (.const 2))),
    .assign 11 (.load (.add (.reg 7) (.const 3))),
    .assign 12 (.load (.add (.reg 7) (.const 4))),
    .ifNz (.reg 10)
      (.ifNz (.reg 11)
        (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
          (addAZ_UV_cRat true 1003)
          (addAZ_UV_cRat false 320))
        (addXB_cIrrat 8))
      (.ifNz (.reg 11)
        (addXB_cIrrat 9)
        (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
          (addAZ_UV_cRat false 400)
          (addAZ_UV_cRat true 320)))
  ])

lemma cmpEdgeAccumBImp_ok : cmpEdgeAccumBImp.ok = true := by decide

lemma cmpSideDelta_natAbs_le (p1 p2 : Bool) (c : ℤ) :
    let d := cmpSideDelta p1 p2 c
    d.1.natAbs ≤ c.natAbs ∧ d.2.1.natAbs ≤ c.natAbs ∧ d.2.2.1.natAbs ≤ c.natAbs ∧
    d.2.2.2.1.natAbs ≤ c.natAbs ∧ d.2.2.2.2.1.natAbs ≤ c.natAbs ∧ d.2.2.2.2.2.1.natAbs ≤ c.natAbs ∧
    d.2.2.2.2.2.2.1.natAbs ≤ 1003 * c.natAbs ∧ d.2.2.2.2.2.2.2.natAbs ≤ 11 * c.natAbs := by
  dsimp only [cmpSideDelta]
  cases p1 <;> cases p2 <;> cases decide (0 ≤ c) <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [Int.natAbs_zero, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
     try change 320 * _ ≤ _
     try change 400 * _ ≤ _
     try change 1003 * _ ≤ _
     try change 11 * _ ≤ _
     omega)

set_option maxHeartbeats 1600000 in
lemma cmpEdgeAccumBImp_run {st : ImpState} {xs : List ℕ} {Rz : RealXZInt} {B V M : ℕ}
    (hdec : natListToRealXZInt? xs = some Rz)
    (hB : B = Rz.constShift.natAbs + ((Rz.oneLocalX.map Int.natAbs).sum + (Rz.oneLocalZ.map Int.natAbs).sum) +
        (Rz.twoLocal.map fun e => e.2.2.2.2.natAbs).sum + Rz.twoLocal.length + Rz.N + 2)
    (hr0 : st.regs 0 = xs.length) (hr2 : st.regs 2 = Rz.N) (hr3 : st.regs 3 = Rz.twoLocal.length)
    (hr13 : st.regs 13 = xs.length + 8 + 3 * Rz.N) (hr14 : st.regs 14 = 0)
    (hmem_in : ∀ j (hj : j < xs.length), memRead st.mem j = xs[j])
    (hcr0 : memRead st.mem (xs.length + 6) = encZ 0) (hci0 : memRead st.mem (xs.length + 7) = encZ 0)
    (hacc0 : ∀ b, b < Rz.N →
      memRead st.mem (xs.length + 8 + b) = encZ (2 * Rz.oneLocalX[b]?.getD 0) ∧
      memRead st.mem (xs.length + 8 + Rz.N + b) = encZ (2 * Rz.oneLocalZ[b]?.getD 0) ∧
      memRead st.mem (xs.length + 8 + 2 * Rz.N + b) = encZ 0)
    (hV_in : ∀ x ∈ xs, x + 4 ≤ V) (hV_B : 5000 * B + xs.length + 8 + 3 * Rz.N + 20 ≤ V)
    (hM : xs.length + 8 + 3 * Rz.N ≤ M) :
    let N := Rz.N
    let twoNetX (b : ℕ) : ℤ :=
      2 * Rz.oneLocalX[b]?.getD 0 +
        (Rz.twoLocal.map fun t =>
          let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
          (if t.1 = b then d.1 else 0) + (if t.2.1 = b then d.2.2.2.1 else 0)).sum
    let aZ (b : ℕ) : ℤ :=
      2 * Rz.oneLocalZ[b]?.getD 0 +
        (Rz.twoLocal.map fun t =>
          let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
          (if t.1 = b then d.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.1 else 0)).sum
    let bZ (b : ℕ) : ℤ :=
      (Rz.twoLocal.map fun t =>
        let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
        (if t.1 = b then d.2.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.2.1 else 0)).sum
    let cRat2 : ℤ := (Rz.twoLocal.map fun t => (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.1).sum
    let cIrrat2 : ℤ := (Rz.twoLocal.map fun t => (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.2).sum
    ∃ st' : ImpState,
      cmpEdgeAccumBImp.Run st st' (360 * Rz.twoLocal.length + 20) V M ∧
      st'.out = st.out ∧
      st'.regs 0 = xs.length ∧ st'.regs 2 = N ∧ st'.regs 3 = Rz.twoLocal.length ∧
      st'.regs 13 = xs.length + 8 + 3 * N ∧ st'.regs 14 = 0 ∧
      (∀ j, j < xs.length + 6 → memRead st'.mem j = memRead st.mem j) ∧
      memRead st'.mem (xs.length + 6) = encZ cRat2 ∧
      memRead st'.mem (xs.length + 7) = encZ cIrrat2 ∧
      (∀ b, b < N →
        memRead st'.mem (xs.length + 8 + b) = encZ (twoNetX b) ∧
        memRead st'.mem (xs.length + 8 + N + b) = encZ (aZ b) ∧
        memRead st'.mem (xs.length + 8 + 2 * N + b) = encZ (bZ b)) := by
  intro N twoNetX aZ bZ cRat2 cIrrat2
  -- Extract structural facts from `natListToRealXZInt? xs = some Rz`
  obtain ⟨h5, hlen_eq, hN_eq, hE_eq, _, _, _, _, _, _, htwo_eq, hall⟩ := natListToRealXZInt?_eq_some hdec
  set E := Rz.twoLocal.length
  have hmem_getD : ∀ j, j < xs.length → memRead st.mem j = xs[j]?.getD 0 := fun j hj => by
    rw [hmem_in j hj, List.getElem?_eq_getElem hj]; rfl
  have hV_j : ∀ j, j < xs.length → xs[j]?.getD 0 + 4 ≤ V := fun j hj => by
    rw [List.getElem?_eq_getElem hj, Option.getD_some]; exact hV_in _ (List.getElem_mem hj)
  -- Prefix accumulators for `k ≤ E`
  let twoNetX_p (k b : ℕ) : ℤ :=
    2 * Rz.oneLocalX[b]?.getD 0 +
      ((Rz.twoLocal.take k).map fun t =>
        let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
        (if t.1 = b then d.1 else 0) + (if t.2.1 = b then d.2.2.2.1 else 0)).sum
  let aZ_p (k b : ℕ) : ℤ :=
    2 * Rz.oneLocalZ[b]?.getD 0 +
      ((Rz.twoLocal.take k).map fun t =>
        let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
        (if t.1 = b then d.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.1 else 0)).sum
  let bZ_p (k b : ℕ) : ℤ :=
    ((Rz.twoLocal.take k).map fun t =>
      let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
      (if t.1 = b then d.2.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.2.1 else 0)).sum
  let cRat2_p (k : ℕ) : ℤ :=
    ((Rz.twoLocal.take k).map fun t => (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.1).sum
  let cIrrat2_p (k : ℕ) : ℤ :=
    ((Rz.twoLocal.take k).map fun t => (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.2).sum
  -- Uniform `natAbs` bounds on prefix accumulators
  have hsum_take_le : ∀ (l : List (ℕ × ℕ × Bool × Bool × ℤ)) (k : ℕ),
      ((l.take k).map fun t => t.2.2.2.2.natAbs).sum ≤ (l.map fun t => t.2.2.2.2.natAbs).sum := fun l k => by
    induction l generalizing k with
    | nil => simp
    | cons a tl ih =>
      cases k with
      | zero => simp
      | succ k => simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; have := ih k; omega
  have hsum_abs_le : ∀ (l : List (ℕ × ℕ × Bool × Bool × ℤ)) (f : (ℕ × ℕ × Bool × Bool × ℤ) → ℤ) (C : ℕ),
      (∀ t ∈ l, (f t).natAbs ≤ C * t.2.2.2.2.natAbs) →
      (l.map f).sum.natAbs ≤ C * (l.map fun t => t.2.2.2.2.natAbs).sum := fun l f C hf => by
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := Int.natAbs_add_le (f a) (tl.map f).sum
      have ha := hf a (List.mem_cons_self ..)
      have htl := ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))
      rw [Nat.mul_add]; omega
  have h1X_le : ∀ b, (Rz.oneLocalX[b]?.getD (0 : ℤ)).natAbs ≤ (Rz.oneLocalX.map Int.natAbs).sum := fun b => by
    have hgen : ∀ (l : List ℤ) (i : ℕ), (l[i]?.getD (0 : ℤ)).natAbs ≤ (l.map Int.natAbs).sum := fun l i => by
      induction l generalizing i with
      | nil => simp
      | cons a tl ih => cases i with | zero => simp | succ i => simp only [List.getElem?_cons_succ, List.map_cons, List.sum_cons]; have := ih i; omega
    exact hgen Rz.oneLocalX b
  have h1Z_le : ∀ b, (Rz.oneLocalZ[b]?.getD (0 : ℤ)).natAbs ≤ (Rz.oneLocalZ.map Int.natAbs).sum := fun b => by
    have hgen : ∀ (l : List ℤ) (i : ℕ), (l[i]?.getD (0 : ℤ)).natAbs ≤ (l.map Int.natAbs).sum := fun l i => by
      induction l generalizing i with
      | nil => simp
      | cons a tl ih => cases i with | zero => simp | succ i => simp only [List.getElem?_cons_succ, List.map_cons, List.sum_cons]; have := ih i; omega
    exact hgen Rz.oneLocalZ b
  have hbd_p : ∀ k b,
      (twoNetX_p k b).natAbs ≤ 2 * B ∧ (aZ_p k b).natAbs ≤ 2 * B ∧ (bZ_p k b).natAbs ≤ 2 * B ∧
      (cRat2_p k).natAbs ≤ 1003 * B ∧ (cIrrat2_p k).natAbs ≤ 11 * B := fun k b => by
    have ht_le := hsum_take_le Rz.twoLocal k
    have h2 : (twoNetX_p k b).natAbs ≤ 2 * (Rz.oneLocalX[b]?.getD (0 : ℤ)).natAbs + 2 * (Rz.twoLocal.map fun t => t.2.2.2.2.natAbs).sum := by
      dsimp only [twoNetX_p]
      have h1 := Int.natAbs_add_le (2 * Rz.oneLocalX[b]?.getD (0 : ℤ))
        ((Rz.twoLocal.take k).map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2; (if t.1 = b then d.1 else 0) + (if t.2.1 = b then d.2.2.2.1 else 0)).sum
      have hs := hsum_abs_le (Rz.twoLocal.take k) (fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2; (if t.1 = b then d.1 else 0) + (if t.2.1 = b then d.2.2.2.1 else 0)) 2
        (fun t _ => by
          rcases cmpSideDelta_natAbs_le t.2.2.1 t.2.2.2.1 t.2.2.2.2 with ⟨hd1, _, _, hd4, _, _, _, _⟩
          refine le_trans (Int.natAbs_add_le _ _) ?_
          split_ifs <;> (try simp only [Int.natAbs_zero]) <;> omega)
      have h2t := Nat.mul_le_mul_left 2 ht_le
      rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl] at h1
      exact le_trans h1 (Nat.add_le_add_left (le_trans hs h2t) _)
    have ha : (aZ_p k b).natAbs ≤ 2 * (Rz.oneLocalZ[b]?.getD (0 : ℤ)).natAbs + 2 * (Rz.twoLocal.map fun t => t.2.2.2.2.natAbs).sum := by
      dsimp only [aZ_p]
      have h1 := Int.natAbs_add_le (2 * Rz.oneLocalZ[b]?.getD (0 : ℤ))
        ((Rz.twoLocal.take k).map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2; (if t.1 = b then d.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.1 else 0)).sum
      have hs := hsum_abs_le (Rz.twoLocal.take k) (fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2; (if t.1 = b then d.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.1 else 0)) 2
        (fun t _ => by
          rcases cmpSideDelta_natAbs_le t.2.2.1 t.2.2.2.1 t.2.2.2.2 with ⟨_, hd2, _, _, hd5, _, _, _⟩
          refine le_trans (Int.natAbs_add_le _ _) ?_
          split_ifs <;> (try simp only [Int.natAbs_zero]) <;> omega)
      have h2t := Nat.mul_le_mul_left 2 ht_le
      rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl] at h1
      exact le_trans h1 (Nat.add_le_add_left (le_trans hs h2t) _)
    have hb : (bZ_p k b).natAbs ≤ 2 * (Rz.twoLocal.map fun t => t.2.2.2.2.natAbs).sum := by
      have hs := hsum_abs_le (Rz.twoLocal.take k) (fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2; (if t.1 = b then d.2.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.2.1 else 0)) 2
        (fun t _ => by
          rcases cmpSideDelta_natAbs_le t.2.2.1 t.2.2.2.1 t.2.2.2.2 with ⟨_, _, hd3, _, _, hd6, _, _⟩
          refine le_trans (Int.natAbs_add_le _ _) ?_
          split_ifs <;> (try simp only [Int.natAbs_zero]) <;> omega)
      have := Nat.mul_le_mul_left 2 ht_le
      exact le_trans hs this
    have hcr : (cRat2_p k).natAbs ≤ 1003 * (Rz.twoLocal.map fun t => t.2.2.2.2.natAbs).sum := by
      have hs := hsum_abs_le (Rz.twoLocal.take k) (fun t => (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.1) 1003
        (fun t _ => (cmpSideDelta_natAbs_le t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.1)
      have := Nat.mul_le_mul_left 1003 ht_le
      dsimp only [cRat2_p]; exact le_trans hs this
    have hci : (cIrrat2_p k).natAbs ≤ 11 * (Rz.twoLocal.map fun t => t.2.2.2.2.natAbs).sum := by
      have hs := hsum_abs_le (Rz.twoLocal.take k) (fun t => (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.2) 11
        (fun t _ => (cmpSideDelta_natAbs_le t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.2)
      have := Nat.mul_le_mul_left 11 ht_le
      dsimp only [cIrrat2_p]; exact le_trans hs this
    have h1x := h1X_le b; have h1z := h1Z_le b
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  have henc_le : ∀ z : ℤ, encZ z ≤ 2 * z.natAbs + 1 := fun z => by unfold encZ; split_ifs <;> omega
  let Inv (k : ℕ) (s : ImpState) : Prop :=
    s.out = st.out ∧ s.regs 0 = xs.length ∧ s.regs 2 = N ∧ s.regs 3 = E ∧
    s.regs 5 = k ∧ s.regs 13 = xs.length + 8 + 3 * N ∧ s.regs 14 = 0 ∧
    (∀ j, j < xs.length + 6 → memRead s.mem j = memRead st.mem j) ∧
    memRead s.mem (xs.length + 6) = encZ (cRat2_p k) ∧
    memRead s.mem (xs.length + 7) = encZ (cIrrat2_p k) ∧
    (∀ b, b < N →
      memRead s.mem (xs.length + 8 + b) = encZ (twoNetX_p k b) ∧
      memRead s.mem (xs.length + 8 + N + b) = encZ (aZ_p k b) ∧
      memRead s.mem (xs.length + 8 + 2 * N + b) = encZ (bZ_p k b))
  have htake_succ : ∀ (j : ℕ) (hj : j < E),
      Rz.twoLocal.take (j + 1) = Rz.twoLocal.take j ++ [Rz.twoLocal[j]'(by omega)] := fun j hj => by
    rw [List.take_succ, List.getElem?_eq_getElem (by omega), Option.toList_some]
  have hget_t : ∀ (j : ℕ) (hj : j < E),
      Rz.twoLocal[j]'(by omega) =
        (xs[5 + 4 * N + 5 * j]?.getD 0, xs[5 + 4 * N + 5 * j + 1]?.getD 0,
         xs[5 + 4 * N + 5 * j + 2]?.getD 0 != 0, xs[5 + 4 * N + 5 * j + 3]?.getD 0 != 0,
         decZ (xs[5 + 4 * N + 5 * j + 4]?.getD 0)) := fun j hj => by
    have h := congrArg (fun l => l[j]?) htwo_eq
    simp only [List.getElem?_eq_getElem hj, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at h
    exact h
  have huv_lt : ∀ (j : ℕ) (hj : j < E),
      xs[5 + 4 * N + 5 * j]?.getD 0 < xs[5 + 4 * N + 5 * j + 1]?.getD 0 ∧
      xs[5 + 4 * N + 5 * j + 1]?.getD 0 < N := fun j hj => by
    have hmem_t : Rz.twoLocal[j]'hj ∈ Rz.twoLocal := List.getElem_mem hj
    have h := hall _ hmem_t
    rw [hget_t j hj] at h; exact h
  -- Reusable helper for `addAZ_UV_cRat` branch
  have hrun_az : ∀ (s : ImpState) (j : ℕ) (hj : j < E) (negFlag : Bool) (cRatK : ℕ)
      (hcK : cRatK ≤ 1003) (u v cEnc : ℕ) (hu : u < v) (hv : v < N) (hos : s.out = st.out)
      (hcr_s : memRead s.mem (xs.length + 6) = encZ (cRat2_p j))
      (hci_s : memRead s.mem (xs.length + 7) = encZ (cIrrat2_p j))
      (hlo : ∀ idx, idx < xs.length + 6 → memRead s.mem idx = memRead st.mem idx)
      (hacc : ∀ b, b < N →
        memRead s.mem (xs.length + 8 + b) = encZ (twoNetX_p j b) ∧
        memRead s.mem (xs.length + 8 + N + b) = encZ (aZ_p j b) ∧
        memRead s.mem (xs.length + 8 + 2 * N + b) = encZ (bZ_p j b))
      (hr0s : s.regs 0 = xs.length) (hr2s : s.regs 2 = N) (hr3s : s.regs 3 = E)
      (hr5s : s.regs 5 = j) (hr8s : s.regs 8 = u) (hr9s : s.regs 9 = v) (hr12s : s.regs 12 = cEnc)
      (hr13s : s.regs 13 = xs.length + 8 + 3 * N) (hr14s : s.regs 14 = 0)
      (hcEnc_le : cEnc / 2 ≤ B) (hcEnc_V : cEnc + 4 ≤ V)
      (hd_eq : let t := Rz.twoLocal[j]'(by omega); let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
        t.1 = u ∧ t.2.1 = v ∧
        d = (0, if negFlag then -((cEnc / 2 : ℕ) : ℤ) else ((cEnc / 2 : ℕ) : ℤ), 0,
             0, if negFlag then -((cEnc / 2 : ℕ) : ℤ) else ((cEnc / 2 : ℕ) : ℤ), 0,
             (cRatK : ℤ) * ((cEnc / 2 : ℕ) : ℤ), 0)),
      ∃ sf : ImpState,
        (bSeq [
          .assign 15 (.mul (.const 2) (.div (.reg 12) (.const 2))),
          if negFlag then encZNegBImp 15 15 else .skip,
          .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 8))),
          addMemEncZBImp 1 15 7,
          .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 9))),
          addMemEncZBImp 1 15 7,
          .assign 15 (.mul (.const (2 * cRatK)) (.div (.reg 12) (.const 2))),
          .assign 1 (.add (.reg 0) (.const 6)),
          addMemEncZBImp 1 15 7]).Run s sf 270 V M ∧
        Inv (j + 1) (sf.setReg 5 (j + 1)) := by
    intro s j hj negFlag cRatK hcK u v cEnc hu hv hos hcr_s hci_s hlo hacc hr0s hr2s hr3s hr5s hr8s hr9s hr12s hr13s hr14s hcEnc_le hcEnc_V hd_eq
    rcases hd_eq with ⟨htu, htv, hd_val⟩
    set cAbs := cEnc / 2
    set δZ : ℤ := if negFlag then -(cAbs : ℤ) else (cAbs : ℤ)
    set δNat : ℕ := if negFlag then encZNegNat (2 * cAbs) else 2 * cAbs
    have hδ_eq : δNat = encZ δZ := by
      cases negFlag
      · simp [δNat, δZ, encZ_ofNat]
      · simp only [δNat, δZ, ↓reduceIte, encZNegNat_eq_encZ, show 2 * cAbs = encZ (cAbs : ℤ) from (encZ_ofNat cAbs).symm, decZ_encZ]
    have hδ_le : δNat ≤ 2 * B + 1 := by
      rw [hδ_eq]; have h1 := henc_le δZ; have h2 : δZ.natAbs = cAbs := by cases negFlag <;> simp [δZ]
      clear * - h1 h2 hcEnc_le; omega
    have hB_pos : 2 ≤ B := by clear * - hB; omega
    obtain ⟨q1, hq1_eq, hq1_o, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s 15 (2 * cAbs)
    have hp1 := imp_assign_step (dst := 15) (e := .mul (.const 2) (.div (.reg 12) (.const 2))) (V := V) (M := M) hq1_eq
      (by simp only [RExpr.eval, hr12s, cAbs])
      (by simp only [RExpr.maxVal, RExpr.eval, hr12s]; (repeat' apply max_le); all_goals (clear * - hcEnc_V hV_B hB_pos; omega))
    obtain ⟨q2, hq2_eq, hq2_o, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 15 δNat
    have hp2 : (if negFlag then encZNegBImp 15 15 else .skip).Run q1 q2 20 V M := by
      cases negFlag
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hq21 : q2 = q1 := by
          rw [hq2_eq]; dsimp only [δNat]; simp only [Bool.false_eq_true, ↓reduceIte]
          cases q1 with | mk regs mem inp out =>
            simp only [ImpState.setReg, ImpState.mk.injEq, and_true, true_and]
            funext r; by_cases hr : r = 15
            · subst hr; simp only [Function.update_self]; exact hq1_s.symm
            · exact Function.update_of_ne hr _ _
        rw [hq21]; exact (BImp.Run.skip q1 V M).mono (by decide) le_rfl le_rfl
      · simp only [↓reduceIte]; rw [hq2_eq]; dsimp only [δNat]; simp only [↓reduceIte]
        exact encZNegBImp_run (src := 15) (dst := 15) (s := q1) (e := 2 * cAbs) (V := V) (M := M) hq1_s (by clear * - hcEnc_V; omega)
    have hN_def : N = Rz.N := rfl
    have hq2_r0 : q2.regs 0 = xs.length := (hq2_u 0 (ne_of_beq_false rfl)).trans ((hq1_u 0 (ne_of_beq_false rfl)).trans hr0s)
    have hq2_r2 : q2.regs 2 = N := (hq2_u 2 (ne_of_beq_false rfl)).trans ((hq1_u 2 (ne_of_beq_false rfl)).trans hr2s)
    have hq2_r3 : q2.regs 3 = E := (hq2_u 3 (ne_of_beq_false rfl)).trans ((hq1_u 3 (ne_of_beq_false rfl)).trans hr3s)
    have hq2_r8 : q2.regs 8 = u := (hq2_u 8 (ne_of_beq_false rfl)).trans ((hq1_u 8 (ne_of_beq_false rfl)).trans hr8s)
    have hq2_r9 : q2.regs 9 = v := (hq2_u 9 (ne_of_beq_false rfl)).trans ((hq1_u 9 (ne_of_beq_false rfl)).trans hr9s)
    have hq2_r12 : q2.regs 12 = cEnc := (hq2_u 12 (ne_of_beq_false rfl)).trans ((hq1_u 12 (ne_of_beq_false rfl)).trans hr12s)
    have hq2_r13 : q2.regs 13 = xs.length + 8 + 3 * N := (hq2_u 13 (ne_of_beq_false rfl)).trans ((hq1_u 13 (ne_of_beq_false rfl)).trans hr13s)
    have hq2_r14 : q2.regs 14 = 0 := (hq2_u 14 (ne_of_beq_false rfl)).trans ((hq1_u 14 (ne_of_beq_false rfl)).trans hr14s)
    have hq2_m' : q2.mem = s.mem := hq2_m.trans hq1_m
    obtain ⟨q3, hq3_eq, hq3_o, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 1 (xs.length + 8 + N + u)
    have hp3 := imp_assign_step (dst := 1) (e := .add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 8))) (V := V) (M := M) hq3_eq
      (by simp only [RExpr.eval, hq2_r0, hq2_r2, hq2_r8]; clear * -; omega)
      (by simp only [RExpr.maxVal, RExpr.eval, hq2_r0, hq2_r2, hq2_r8]; (repeat' apply max_le); all_goals (clear * - hV_B hu hv hN_def; omega))
    have haZu_le : encZ (aZ_p j u) ≤ 4 * B + 1 := by have h1 := (hbd_p j u).2.1; have h2 := henc_le (aZ_p j u); clear * - h1 h2; omega
    have haZv_le : encZ (aZ_p j v) ≤ 4 * B + 1 := by have h1 := (hbd_p j v).2.1; have h2 := henc_le (aZ_p j v); clear * - h1 h2; omega
    have hcr_le : encZ (cRat2_p j) ≤ 2006 * B + 1 := by have h1 := (hbd_p j 0).2.2.2.1; have h2 := henc_le (cRat2_p j); clear * - h1 h2; omega
    obtain ⟨q4, hq4_eq, hq4_o, hq4_m, hq4_s, hq4_u⟩ := exists_setRegMem q3 7 (encZAddNat (encZ (aZ_p j u)) δNat) (xs.length + 8 + N + u) (encZAddNat (encZ (aZ_p j u)) δNat)
    have hp4 : (addMemEncZBImp 1 15 7).Run q3 q4 60 V M := by
      rw [hq4_eq]
      exact addMemEncZBImp_run (addrReg := 1) (valReg := 15) (tmpReg := 7) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
        (s := q3) (addr := xs.length + 8 + N + u) (cur := encZ (aZ_p j u)) (val := δNat) (V := V) (M := M)
        hq3_s ((hq3_u 15 (ne_of_beq_false rfl)).trans hq2_s)
        (by rw [hq3_m, hq2_m']; exact (hacc u (by clear * - hu hv; omega)).2.1)
        (by clear * - hV_B haZu_le hδ_le hu hv hN_def; omega) (by clear * - hM hu hv hN_def; omega)
    have hq4_r0 : q4.regs 0 = xs.length := (hq4_u 0 (ne_of_beq_false rfl)).trans ((hq3_u 0 (ne_of_beq_false rfl)).trans hq2_r0)
    have hq4_r2 : q4.regs 2 = N := (hq4_u 2 (ne_of_beq_false rfl)).trans ((hq3_u 2 (ne_of_beq_false rfl)).trans hq2_r2)
    have hq4_r3 : q4.regs 3 = E := (hq4_u 3 (ne_of_beq_false rfl)).trans ((hq3_u 3 (ne_of_beq_false rfl)).trans hq2_r3)
    have hq4_r9 : q4.regs 9 = v := (hq4_u 9 (ne_of_beq_false rfl)).trans ((hq3_u 9 (ne_of_beq_false rfl)).trans hq2_r9)
    have hq4_r12 : q4.regs 12 = cEnc := (hq4_u 12 (ne_of_beq_false rfl)).trans ((hq3_u 12 (ne_of_beq_false rfl)).trans hq2_r12)
    have hq4_r13 : q4.regs 13 = xs.length + 8 + 3 * N := (hq4_u 13 (ne_of_beq_false rfl)).trans ((hq3_u 13 (ne_of_beq_false rfl)).trans hq2_r13)
    have hq4_r14 : q4.regs 14 = 0 := (hq4_u 14 (ne_of_beq_false rfl)).trans ((hq3_u 14 (ne_of_beq_false rfl)).trans hq2_r14)
    have hq4_r15 : q4.regs 15 = δNat := (hq4_u 15 (ne_of_beq_false rfl)).trans ((hq3_u 15 (ne_of_beq_false rfl)).trans hq2_s)
    obtain ⟨q5, hq5_eq, hq5_o, hq5_m, hq5_s, hq5_u⟩ := exists_setReg q4 1 (xs.length + 8 + N + v)
    have hp5 := imp_assign_step (dst := 1) (e := .add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 9))) (V := V) (M := M) hq5_eq
      (by simp only [RExpr.eval, hq4_r0, hq4_r2, hq4_r9]; clear * -; omega)
      (by simp only [RExpr.maxVal, RExpr.eval, hq4_r0, hq4_r2, hq4_r9]; (repeat' apply max_le); all_goals (clear * - hV_B hv hN_def; omega))
    obtain ⟨q6, hq6_eq, hq6_o, hq6_m, hq6_s, hq6_u⟩ := exists_setRegMem q5 7 (encZAddNat (encZ (aZ_p j v)) δNat) (xs.length + 8 + N + v) (encZAddNat (encZ (aZ_p j v)) δNat)
    have hp6 : (addMemEncZBImp 1 15 7).Run q5 q6 60 V M := by
      rw [hq6_eq]
      exact addMemEncZBImp_run (addrReg := 1) (valReg := 15) (tmpReg := 7) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
        (s := q5) (addr := xs.length + 8 + N + v) (cur := encZ (aZ_p j v)) (val := δNat) (V := V) (M := M)
        hq5_s ((hq5_u 15 (ne_of_beq_false rfl)).trans hq4_r15)
        (by rw [hq5_m, hq4_m, hq3_m, hq2_m', memRead_memWrite_ne _ (by clear * - hu; omega)]; exact (hacc v hv).2.1)
        (by clear * - hV_B haZv_le hδ_le hv hN_def; omega) (by clear * - hM hv hN_def; omega)
    have hq6_r0 : q6.regs 0 = xs.length := (hq6_u 0 (ne_of_beq_false rfl)).trans ((hq5_u 0 (ne_of_beq_false rfl)).trans hq4_r0)
    have hq6_r2 : q6.regs 2 = N := (hq6_u 2 (ne_of_beq_false rfl)).trans ((hq5_u 2 (ne_of_beq_false rfl)).trans hq4_r2)
    have hq6_r3 : q6.regs 3 = E := (hq6_u 3 (ne_of_beq_false rfl)).trans ((hq5_u 3 (ne_of_beq_false rfl)).trans hq4_r3)
    have hq6_r12 : q6.regs 12 = cEnc := (hq6_u 12 (ne_of_beq_false rfl)).trans ((hq5_u 12 (ne_of_beq_false rfl)).trans hq4_r12)
    have hq6_r13 : q6.regs 13 = xs.length + 8 + 3 * N := (hq6_u 13 (ne_of_beq_false rfl)).trans ((hq5_u 13 (ne_of_beq_false rfl)).trans hq4_r13)
    have hq6_r14 : q6.regs 14 = 0 := (hq6_u 14 (ne_of_beq_false rfl)).trans ((hq5_u 14 (ne_of_beq_false rfl)).trans hq4_r14)
    obtain ⟨q7, hq7_eq, hq7_o, hq7_m, hq7_s, hq7_u⟩ := exists_setReg q6 15 (2 * cRatK * cAbs)
    have h2K_le : 2 * cRatK * cAbs ≤ 2006 * B := by
      calc 2 * cRatK * cAbs ≤ 2 * 1003 * B := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcK) hcEnc_le
        _ = 2006 * B := by ring
    have hp7 := imp_assign_step (dst := 15) (e := .mul (.const (2 * cRatK)) (.div (.reg 12) (.const 2))) (V := V) (M := M) hq7_eq
      (by simp only [RExpr.eval, hq6_r12, cAbs])
      (by simp only [RExpr.maxVal, RExpr.eval, hq6_r12, max_le_iff]; change ((2 * cRatK ≤ V ∧ ((cEnc ≤ V ∧ 2 ≤ V) ∧ cAbs ≤ V)) ∧ 2 * cRatK * cAbs ≤ V); clear * - hV_B hB_pos hcK hcEnc_V h2K_le; omega)
    have hq7_r0 : q7.regs 0 = xs.length := (hq7_u 0 (ne_of_beq_false rfl)).trans hq6_r0
    obtain ⟨q8, hq8_eq, hq8_o, hq8_m, hq8_s, hq8_u⟩ := exists_setReg q7 1 (xs.length + 6)
    have hp8 := imp_assign_step (dst := 1) (e := .add (.reg 0) (.const 6)) (V := V) (M := M) hq8_eq
      (by simp only [RExpr.eval, hq7_r0])
      (by simp only [RExpr.maxVal, RExpr.eval, hq7_r0]; (repeat' apply max_le); all_goals (clear * - hV_B; omega))
    obtain ⟨q9, hq9_eq, hq9_o, hq9_m, hq9_s, hq9_u⟩ := exists_setRegMem q8 7 (encZAddNat (encZ (cRat2_p j)) (2 * cRatK * cAbs)) (xs.length + 6) (encZAddNat (encZ (cRat2_p j)) (2 * cRatK * cAbs))
    have hp9 : (addMemEncZBImp 1 15 7).Run q8 q9 60 V M := by
      rw [hq9_eq]
      exact addMemEncZBImp_run (addrReg := 1) (valReg := 15) (tmpReg := 7) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
        (s := q8) (addr := xs.length + 6) (cur := encZ (cRat2_p j)) (val := 2 * cRatK * cAbs) (V := V) (M := M)
        hq8_s ((hq8_u 15 (ne_of_beq_false rfl)).trans hq7_s)
        (by rw [hq8_m, hq7_m, hq6_m, hq5_m, hq4_m, hq3_m, hq2_m', memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * -; omega)]; exact hcr_s)
        (by clear * - hV_B hcr_le h2K_le; omega) (by clear * - hM; omega)
    have hrun : (bSeq [
          .assign 15 (.mul (.const 2) (.div (.reg 12) (.const 2))),
          if negFlag then encZNegBImp 15 15 else .skip,
          .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 8))),
          addMemEncZBImp 1 15 7,
          .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 9))),
          addMemEncZBImp 1 15 7,
          .assign 15 (.mul (.const (2 * cRatK)) (.div (.reg 12) (.const 2))),
          .assign 1 (.add (.reg 0) (.const 6)),
          addMemEncZBImp 1 15 7]).Run s q9 270 V M :=
      (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq (hp7.seq (hp8.seq (hp9.seq (BImp.Run.skip _ V M)))))))))).mono
        (by clear * -; simp [RExpr.steps]) le_rfl le_rfl
    have hcr_next : encZAddNat (encZ (cRat2_p j)) (2 * cRatK * cAbs) = encZ (cRat2_p (j + 1)) := by
      rw [encZAddNat_eq_encZ, decZ_encZ, show 2 * cRatK * cAbs = encZ ((cRatK * cAbs : ℕ) : ℤ) from by rw [encZ_ofNat]; ring, decZ_encZ]
      dsimp only [cRat2_p]; rw [htake_succ j hj, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hd_val]
      push_cast; rfl
    have hci_next : cIrrat2_p (j + 1) = cIrrat2_p j := by
      dsimp only [cIrrat2_p]; rw [htake_succ j hj, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hd_val]; simp
    have h2x_next : ∀ b, twoNetX_p (j + 1) b = twoNetX_p j b := fun b => by
      dsimp only [twoNetX_p]; rw [htake_succ j hj, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hd_val]; simp
    have hbZ_next : ∀ b, bZ_p (j + 1) b = bZ_p j b := fun b => by
      dsimp only [bZ_p]; rw [htake_succ j hj, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, hd_val]; simp
    have haZ_next : ∀ b, aZ_p (j + 1) b = aZ_p j b + (if u = b then δZ else 0) + (if v = b then δZ else 0) := fun b => by
      dsimp only [aZ_p]; rw [htake_succ j hj, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, htu, htv, hd_val]; dsimp only; ring
    have hq9_mem_eq : q9.mem = memWrite (memWrite (memWrite s.mem (xs.length + 8 + N + u) (encZAddNat (encZ (aZ_p j u)) δNat))
        (xs.length + 8 + N + v) (encZAddNat (encZ (aZ_p j v)) δNat)) (xs.length + 6) (encZAddNat (encZ (cRat2_p j)) (2 * cRatK * cAbs)) := by
      rw [hq9_m, hq8_m, hq7_m, hq6_m, hq5_m, hq4_m, hq3_m, hq2_m']
    have hq9_out : q9.out = st.out :=
      hq9_o.trans (hq8_o.trans (hq7_o.trans (hq6_o.trans (hq5_o.trans (hq4_o.trans (hq3_o.trans (hq2_o.trans (hq1_o.trans hos))))))))
    refine ⟨q9, hrun, hq9_out, ?_, ?_, ?_, by simp [ImpState.setReg], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 5)]
      exact (hq9_u 0 (ne_of_beq_false rfl)).trans ((hq8_u 0 (ne_of_beq_false rfl)).trans hq7_r0)
    · simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 5)]
      exact (hq9_u 2 (ne_of_beq_false rfl)).trans ((hq8_u 2 (ne_of_beq_false rfl)).trans ((hq7_u 2 (ne_of_beq_false rfl)).trans hq6_r2))
    · simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 5)]
      exact (hq9_u 3 (ne_of_beq_false rfl)).trans ((hq8_u 3 (ne_of_beq_false rfl)).trans ((hq7_u 3 (ne_of_beq_false rfl)).trans hq6_r3))
    · simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 5)]
      exact (hq9_u 13 (ne_of_beq_false rfl)).trans ((hq8_u 13 (ne_of_beq_false rfl)).trans ((hq7_u 13 (ne_of_beq_false rfl)).trans hq6_r13))
    · simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 5)]
      exact (hq9_u 14 (ne_of_beq_false rfl)).trans ((hq8_u 14 (ne_of_beq_false rfl)).trans ((hq7_u 14 (ne_of_beq_false rfl)).trans hq6_r14))
    · intro idx hidx
      simp only [ImpState.setReg]; rw [hq9_mem_eq, memRead_memWrite_ne _ (by clear * - hidx; omega), memRead_memWrite_ne _ (by clear * - hidx; omega), memRead_memWrite_ne _ (by clear * - hidx; omega)]
      exact hlo idx hidx
    · simp only [ImpState.setReg]; rw [hq9_mem_eq, memRead_memWrite_self, hcr_next]
    · simp only [ImpState.setReg]; rw [hq9_mem_eq, memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * -; omega), hci_next]; exact hci_s
    · intro b hb
      refine ⟨?_, ?_, ?_⟩
      · simp only [ImpState.setReg]; rw [hq9_mem_eq, memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * - hb; omega), memRead_memWrite_ne _ (by clear * - hb; omega), h2x_next]
        exact (hacc b hb).1
      · simp only [ImpState.setReg]; rw [hq9_mem_eq, memRead_memWrite_ne _ (by clear * -; omega)]
        by_cases hbv : b = v
        · rw [hbv, memRead_memWrite_self, encZAddNat_eq_encZ, decZ_encZ, hδ_eq, decZ_encZ, haZ_next v, if_neg (by clear * - hu; omega), if_pos rfl, add_zero]
        · rw [memRead_memWrite_ne _ (by clear * - hbv; omega)]
          by_cases hbu : b = u
          · rw [hbu, memRead_memWrite_self, encZAddNat_eq_encZ, decZ_encZ, hδ_eq, decZ_encZ, haZ_next u, if_pos rfl, if_neg (by clear * - hu; omega), add_zero]
          · rw [memRead_memWrite_ne _ (by clear * - hbu; omega), haZ_next b, if_neg (by clear * - hbu; omega), if_neg (by clear * - hbv; omega), add_zero, add_zero]
            exact (hacc b hb).2.1
      · simp only [ImpState.setReg]; rw [hq9_mem_eq, memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * - hv; omega), memRead_memWrite_ne _ (by clear * - hu hv; omega), hbZ_next]
        exact (hacc b hb).2.2
  -- Reusable helper for `addXB_cIrrat` branch (`targetReg = 8` for XZ or `9` for ZX)
  have hrun_xb : ∀ (s : ImpState) (j : ℕ) (hj : j < E) (targetReg : Fin 16)
      (ht_ne1 : targetReg ≠ 1) (ht_ne7 : targetReg ≠ 7) (ht_ne15 : targetReg ≠ 15)
      (w cEnc : ℕ) (hw : w < N) (hos : s.out = st.out)
      (hcr_s : memRead s.mem (xs.length + 6) = encZ (cRat2_p j))
      (hci_s : memRead s.mem (xs.length + 7) = encZ (cIrrat2_p j))
      (hlo : ∀ idx, idx < xs.length + 6 → memRead s.mem idx = memRead st.mem idx)
      (hacc : ∀ b, b < N →
        memRead s.mem (xs.length + 8 + b) = encZ (twoNetX_p j b) ∧
        memRead s.mem (xs.length + 8 + N + b) = encZ (aZ_p j b) ∧
        memRead s.mem (xs.length + 8 + 2 * N + b) = encZ (bZ_p j b))
      (hr0s : s.regs 0 = xs.length) (hr2s : s.regs 2 = N) (hr3s : s.regs 3 = E)
      (hr5s : s.regs 5 = j) (hrw : s.regs targetReg = w) (hr12s : s.regs 12 = cEnc)
      (hr13s : s.regs 13 = xs.length + 8 + 3 * N) (hr14s : s.regs 14 = 0)
      (hcEnc_le : cEnc / 2 ≤ B) (hcEnc_V : cEnc + 4 ≤ V)
      (hd_eq : ∀ b,
        twoNetX_p (j + 1) b = twoNetX_p j b + (if w = b then -(decZ cEnc) else 0) ∧
        aZ_p (j + 1) b = aZ_p j b ∧
        bZ_p (j + 1) b = bZ_p j b + (if w = b then ((cEnc / 2 : ℕ) : ℤ) else 0) ∧
        cRat2_p (j + 1) = cRat2_p j ∧
        cIrrat2_p (j + 1) = cIrrat2_p j + 11 * ((cEnc / 2 : ℕ) : ℤ)),
      ∃ sf : ImpState,
        (bSeq [
          encZNegBImp 12 15,
          .assign 1 (.add (.add (.reg 0) (.const 8)) (.reg targetReg)),
          addMemEncZBImp 1 15 7,
          .assign 15 (.mul (.const 2) (.div (.reg 12) (.const 2))),
          .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.mul (.const 2) (.reg 2)) (.reg targetReg))),
          addMemEncZBImp 1 15 7,
          .assign 15 (.mul (.const 22) (.div (.reg 12) (.const 2))),
          .assign 1 (.add (.reg 0) (.const 7)),
          addMemEncZBImp 1 15 7]).Run s sf 270 V M ∧
        Inv (j + 1) (sf.setReg 5 (j + 1)) := by
    intro s j hj targetReg ht_ne1 ht_ne7 ht_ne15 w cEnc hw hos hcr_s hci_s hlo hacc hr0s hr2s hr3s hr5s hrw hr12s hr13s hr14s hcEnc_le hcEnc_V hd_eq
    set cAbs := cEnc / 2
    have hN_def : N = Rz.N := rfl
    have hneg_le : encZNegNat cEnc ≤ 2 * B + 1 := by
      rw [encZNegNat_eq_encZ]; have h1 := henc_le (-(decZ cEnc)); rw [Int.natAbs_neg, decZ_natAbs] at h1; clear * - h1 hcEnc_le; omega
    have h2x_le : encZ (twoNetX_p j w) ≤ 4 * B + 1 := by have h1 := (hbd_p j w).1; have h2 := henc_le (twoNetX_p j w); clear * - h1 h2; omega
    have hbZ_le : encZ (bZ_p j w) ≤ 4 * B + 1 := by have h1 := (hbd_p j w).2.2.1; have h2 := henc_le (bZ_p j w); clear * - h1 h2; omega
    have hci_le : encZ (cIrrat2_p j) ≤ 22 * B + 1 := by have h1 := (hbd_p j 0).2.2.2.2; have h2 := henc_le (cIrrat2_p j); clear * - h1 h2; omega
    obtain ⟨q1, hq1_eq, hq1_o, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s 15 (encZNegNat cEnc)
    have hp1 : (encZNegBImp 12 15).Run s q1 20 V M := by
      rw [hq1_eq]; exact encZNegBImp_run (src := 12) (dst := 15) (s := s) (e := cEnc) (V := V) (M := M) hr12s (by clear * - hcEnc_V; omega)
    have hq1_r0 : q1.regs 0 = xs.length := (hq1_u 0 (ne_of_beq_false rfl)).trans hr0s
    have hq1_r2 : q1.regs 2 = N := (hq1_u 2 (ne_of_beq_false rfl)).trans hr2s
    have hq1_r3 : q1.regs 3 = E := (hq1_u 3 (ne_of_beq_false rfl)).trans hr3s
    have hq1_rw : q1.regs targetReg = w := (hq1_u targetReg ht_ne15).trans hrw
    have hq1_r12 : q1.regs 12 = cEnc := (hq1_u 12 (ne_of_beq_false rfl)).trans hr12s
    have hq1_r13 : q1.regs 13 = xs.length + 8 + 3 * N := (hq1_u 13 (ne_of_beq_false rfl)).trans hr13s
    have hq1_r14 : q1.regs 14 = 0 := (hq1_u 14 (ne_of_beq_false rfl)).trans hr14s
    obtain ⟨q2, hq2_eq, hq2_o, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 1 (xs.length + 8 + w)
    have hp2 := imp_assign_step (dst := 1) (e := .add (.add (.reg 0) (.const 8)) (.reg targetReg)) (V := V) (M := M) hq2_eq
      (by simp only [RExpr.eval, hq1_r0, hq1_rw])
      (by simp only [RExpr.maxVal, RExpr.eval, hq1_r0, hq1_rw]; (repeat' apply max_le); all_goals (clear * - hV_B hw hN_def; omega))
    obtain ⟨q3, hq3_eq, hq3_o, hq3_m, hq3_s, hq3_u⟩ := exists_setRegMem q2 7 (encZAddNat (encZ (twoNetX_p j w)) (encZNegNat cEnc)) (xs.length + 8 + w) (encZAddNat (encZ (twoNetX_p j w)) (encZNegNat cEnc))
    have hp3 : (addMemEncZBImp 1 15 7).Run q2 q3 60 V M := by
      rw [hq3_eq]
      exact addMemEncZBImp_run (addrReg := 1) (valReg := 15) (tmpReg := 7) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
        (s := q2) (addr := xs.length + 8 + w) (cur := encZ (twoNetX_p j w)) (val := encZNegNat cEnc) (V := V) (M := M)
        hq2_s ((hq2_u 15 (ne_of_beq_false rfl)).trans hq1_s)
        (by rw [hq2_m, hq1_m]; exact (hacc w hw).1)
        (by clear * - hV_B h2x_le hneg_le hw hN_def; omega) (by clear * - hM hw hN_def; omega)
    have hq3_r0 : q3.regs 0 = xs.length := (hq3_u 0 (ne_of_beq_false rfl)).trans ((hq2_u 0 (ne_of_beq_false rfl)).trans hq1_r0)
    have hq3_r2 : q3.regs 2 = N := (hq3_u 2 (ne_of_beq_false rfl)).trans ((hq2_u 2 (ne_of_beq_false rfl)).trans hq1_r2)
    have hq3_r3 : q3.regs 3 = E := (hq3_u 3 (ne_of_beq_false rfl)).trans ((hq2_u 3 (ne_of_beq_false rfl)).trans hq1_r3)
    have hq3_rw : q3.regs targetReg = w := (hq3_u targetReg ht_ne7).trans ((hq2_u targetReg ht_ne1).trans hq1_rw)
    have hq3_r12 : q3.regs 12 = cEnc := (hq3_u 12 (ne_of_beq_false rfl)).trans ((hq2_u 12 (ne_of_beq_false rfl)).trans hq1_r12)
    have hq3_r13 : q3.regs 13 = xs.length + 8 + 3 * N := (hq3_u 13 (ne_of_beq_false rfl)).trans ((hq2_u 13 (ne_of_beq_false rfl)).trans hq1_r13)
    have hq3_r14 : q3.regs 14 = 0 := (hq3_u 14 (ne_of_beq_false rfl)).trans ((hq2_u 14 (ne_of_beq_false rfl)).trans hq1_r14)
    obtain ⟨q4, hq4_eq, hq4_o, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 15 (2 * cAbs)
    have hp4 := imp_assign_step (dst := 15) (e := .mul (.const 2) (.div (.reg 12) (.const 2))) (V := V) (M := M) hq4_eq
      (by simp only [RExpr.eval, hq3_r12, cAbs])
      (by simp only [RExpr.maxVal, RExpr.eval, hq3_r12]; (repeat' apply max_le); all_goals (clear * - hcEnc_V hV_B; omega))
    have hq4_r0 : q4.regs 0 = xs.length := (hq4_u 0 (ne_of_beq_false rfl)).trans hq3_r0
    have hq4_r2 : q4.regs 2 = N := (hq4_u 2 (ne_of_beq_false rfl)).trans hq3_r2
    have hq4_rw : q4.regs targetReg = w := (hq4_u targetReg ht_ne15).trans hq3_rw
    obtain ⟨q5, hq5_eq, hq5_o, hq5_m, hq5_s, hq5_u⟩ := exists_setReg q4 1 (xs.length + 8 + 2 * N + w)
    have hp5 := imp_assign_step (dst := 1) (e := .add (.add (.reg 0) (.const 8)) (.add (.mul (.const 2) (.reg 2)) (.reg targetReg))) (V := V) (M := M) hq5_eq
      (by simp only [RExpr.eval, hq4_r0, hq4_r2, hq4_rw]; clear * -; omega)
      (by simp only [RExpr.maxVal, RExpr.eval, hq4_r0, hq4_r2, hq4_rw]; (repeat' apply max_le); all_goals (clear * - hV_B hw hN_def; omega))
    obtain ⟨q6, hq6_eq, hq6_o, hq6_m, hq6_s, hq6_u⟩ := exists_setRegMem q5 7 (encZAddNat (encZ (bZ_p j w)) (2 * cAbs)) (xs.length + 8 + 2 * N + w) (encZAddNat (encZ (bZ_p j w)) (2 * cAbs))
    have hp6 : (addMemEncZBImp 1 15 7).Run q5 q6 60 V M := by
      rw [hq6_eq]
      exact addMemEncZBImp_run (addrReg := 1) (valReg := 15) (tmpReg := 7) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
        (s := q5) (addr := xs.length + 8 + 2 * N + w) (cur := encZ (bZ_p j w)) (val := 2 * cAbs) (V := V) (M := M)
        hq5_s ((hq5_u 15 (ne_of_beq_false rfl)).trans hq4_s)
        (by rw [hq5_m, hq4_m, hq3_m, hq2_m, hq1_m, memRead_memWrite_ne _ (by clear * - hw; omega)]; exact (hacc w hw).2.2)
        (by clear * - hV_B hbZ_le hcEnc_le hw hN_def; omega) (by clear * - hM hw hN_def; omega)
    have hq6_r0 : q6.regs 0 = xs.length := (hq6_u 0 (ne_of_beq_false rfl)).trans ((hq5_u 0 (ne_of_beq_false rfl)).trans hq4_r0)
    have hq6_r2 : q6.regs 2 = N := (hq6_u 2 (ne_of_beq_false rfl)).trans ((hq5_u 2 (ne_of_beq_false rfl)).trans hq4_r2)
    have hq6_r3 : q6.regs 3 = E := (hq6_u 3 (ne_of_beq_false rfl)).trans ((hq5_u 3 (ne_of_beq_false rfl)).trans ((hq4_u 3 (ne_of_beq_false rfl)).trans hq3_r3))
    have hq6_r12 : q6.regs 12 = cEnc := (hq6_u 12 (ne_of_beq_false rfl)).trans ((hq5_u 12 (ne_of_beq_false rfl)).trans ((hq4_u 12 (ne_of_beq_false rfl)).trans hq3_r12))
    have hq6_r13 : q6.regs 13 = xs.length + 8 + 3 * N := (hq6_u 13 (ne_of_beq_false rfl)).trans ((hq5_u 13 (ne_of_beq_false rfl)).trans ((hq4_u 13 (ne_of_beq_false rfl)).trans hq3_r13))
    have hq6_r14 : q6.regs 14 = 0 := (hq6_u 14 (ne_of_beq_false rfl)).trans ((hq5_u 14 (ne_of_beq_false rfl)).trans ((hq4_u 14 (ne_of_beq_false rfl)).trans hq3_r14))
    obtain ⟨q7, hq7_eq, hq7_o, hq7_m, hq7_s, hq7_u⟩ := exists_setReg q6 15 (22 * cAbs)
    have hp7 := imp_assign_step (dst := 15) (e := .mul (.const 22) (.div (.reg 12) (.const 2))) (V := V) (M := M) hq7_eq
      (by simp only [RExpr.eval, hq6_r12, cAbs])
      (by simp only [RExpr.maxVal, RExpr.eval, hq6_r12]; (repeat' apply max_le); all_goals (clear * - hV_B hcEnc_le hcEnc_V; omega))
    have hq7_r0 : q7.regs 0 = xs.length := (hq7_u 0 (ne_of_beq_false rfl)).trans hq6_r0
    obtain ⟨q8, hq8_eq, hq8_o, hq8_m, hq8_s, hq8_u⟩ := exists_setReg q7 1 (xs.length + 7)
    have hp8 := imp_assign_step (dst := 1) (e := .add (.reg 0) (.const 7)) (V := V) (M := M) hq8_eq
      (by simp only [RExpr.eval, hq7_r0])
      (by simp only [RExpr.maxVal, RExpr.eval, hq7_r0]; (repeat' apply max_le); all_goals (clear * - hV_B; omega))
    obtain ⟨q9, hq9_eq, hq9_o, hq9_m, hq9_s, hq9_u⟩ := exists_setRegMem q8 7 (encZAddNat (encZ (cIrrat2_p j)) (22 * cAbs)) (xs.length + 7) (encZAddNat (encZ (cIrrat2_p j)) (22 * cAbs))
    have hp9 : (addMemEncZBImp 1 15 7).Run q8 q9 60 V M := by
      rw [hq9_eq]
      exact addMemEncZBImp_run (addrReg := 1) (valReg := 15) (tmpReg := 7) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
        (s := q8) (addr := xs.length + 7) (cur := encZ (cIrrat2_p j)) (val := 22 * cAbs) (V := V) (M := M)
        hq8_s ((hq8_u 15 (ne_of_beq_false rfl)).trans hq7_s)
        (by rw [hq8_m, hq7_m, hq6_m, hq5_m, hq4_m, hq3_m, hq2_m, hq1_m, memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * -; omega)]; exact hci_s)
        (by clear * - hV_B hci_le hcEnc_le; omega) (by clear * - hM; omega)
    have hrun : (bSeq [
          encZNegBImp 12 15,
          .assign 1 (.add (.add (.reg 0) (.const 8)) (.reg targetReg)),
          addMemEncZBImp 1 15 7,
          .assign 15 (.mul (.const 2) (.div (.reg 12) (.const 2))),
          .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.mul (.const 2) (.reg 2)) (.reg targetReg))),
          addMemEncZBImp 1 15 7,
          .assign 15 (.mul (.const 22) (.div (.reg 12) (.const 2))),
          .assign 1 (.add (.reg 0) (.const 7)),
          addMemEncZBImp 1 15 7]).Run s q9 270 V M :=
      (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq (hp7.seq (hp8.seq (hp9.seq (BImp.Run.skip _ V M)))))))))).mono
        (by clear * -; simp [RExpr.steps]) le_rfl le_rfl
    have hci_next : encZAddNat (encZ (cIrrat2_p j)) (22 * cAbs) = encZ (cIrrat2_p (j + 1)) := by
      rw [encZAddNat_eq_encZ, decZ_encZ, show 22 * cAbs = encZ ((11 * cAbs : ℕ) : ℤ) from by rw [encZ_ofNat]; ring, decZ_encZ, (hd_eq 0).2.2.2.2]
      push_cast; rfl
    have hq9_mem_eq : q9.mem = memWrite (memWrite (memWrite s.mem (xs.length + 8 + w) (encZAddNat (encZ (twoNetX_p j w)) (encZNegNat cEnc)))
        (xs.length + 8 + 2 * N + w) (encZAddNat (encZ (bZ_p j w)) (2 * cAbs))) (xs.length + 7) (encZAddNat (encZ (cIrrat2_p j)) (22 * cAbs)) := by
      rw [hq9_m, hq8_m, hq7_m, hq6_m, hq5_m, hq4_m, hq3_m, hq2_m, hq1_m]
    have hq9_out : q9.out = st.out :=
      hq9_o.trans (hq8_o.trans (hq7_o.trans (hq6_o.trans (hq5_o.trans (hq4_o.trans (hq3_o.trans (hq2_o.trans (hq1_o.trans hos))))))))
    refine ⟨q9, hrun, hq9_out, ?_, ?_, ?_, by simp [ImpState.setReg], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 5)]
      exact (hq9_u 0 (ne_of_beq_false rfl)).trans ((hq8_u 0 (ne_of_beq_false rfl)).trans hq7_r0)
    · simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 5)]
      exact (hq9_u 2 (ne_of_beq_false rfl)).trans ((hq8_u 2 (ne_of_beq_false rfl)).trans ((hq7_u 2 (ne_of_beq_false rfl)).trans hq6_r2))
    · simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 5)]
      exact (hq9_u 3 (ne_of_beq_false rfl)).trans ((hq8_u 3 (ne_of_beq_false rfl)).trans ((hq7_u 3 (ne_of_beq_false rfl)).trans hq6_r3))
    · simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 5)]
      exact (hq9_u 13 (ne_of_beq_false rfl)).trans ((hq8_u 13 (ne_of_beq_false rfl)).trans ((hq7_u 13 (ne_of_beq_false rfl)).trans hq6_r13))
    · simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 5)]
      exact (hq9_u 14 (ne_of_beq_false rfl)).trans ((hq8_u 14 (ne_of_beq_false rfl)).trans ((hq7_u 14 (ne_of_beq_false rfl)).trans hq6_r14))
    · intro idx hidx
      simp only [ImpState.setReg]; rw [hq9_mem_eq, memRead_memWrite_ne _ (by clear * - hidx; omega), memRead_memWrite_ne _ (by clear * - hidx; omega), memRead_memWrite_ne _ (by clear * - hidx; omega)]
      exact hlo idx hidx
    · simp only [ImpState.setReg]; rw [hq9_mem_eq, memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * -; omega), (hd_eq 0).2.2.2.1]; exact hcr_s
    · simp only [ImpState.setReg]; rw [hq9_mem_eq, memRead_memWrite_self, hci_next]
    · intro b hb
      refine ⟨?_, ?_, ?_⟩
      · simp only [ImpState.setReg]; rw [hq9_mem_eq, memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * - hb; omega)]
        by_cases hbw : b = w
        · rw [hbw, memRead_memWrite_self, encZAddNat_eq_encZ, decZ_encZ, encZNegNat_eq_encZ, decZ_encZ, (hd_eq w).1, if_pos rfl]
        · rw [memRead_memWrite_ne _ (by clear * - hbw; omega), (hd_eq b).1, if_neg (by clear * - hbw; omega), add_zero]; exact (hacc b hb).1
      · simp only [ImpState.setReg]; rw [hq9_mem_eq, memRead_memWrite_ne _ (by clear * -; omega), memRead_memWrite_ne _ (by clear * - hb; omega), memRead_memWrite_ne _ (by clear * - hw; omega), (hd_eq b).2.1]
        exact (hacc b hb).2.1
      · simp only [ImpState.setReg]; rw [hq9_mem_eq, memRead_memWrite_ne _ (by clear * -; omega)]
        by_cases hbw : b = w
        · rw [hbw, memRead_memWrite_self, encZAddNat_eq_encZ, decZ_encZ, show 2 * cAbs = encZ (cAbs : ℤ) from (encZ_ofNat cAbs).symm, decZ_encZ, (hd_eq w).2.2.1, if_pos rfl]
        · rw [memRead_memWrite_ne _ (by clear * - hbw; omega), memRead_memWrite_ne _ (by clear * - hw; omega), (hd_eq b).2.2.1, if_neg (by clear * - hbw; omega), add_zero]; exact (hacc b hb).2.2
  -- Main loop over `j < E`
  obtain ⟨sf, hinv, hrun⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 3)
    (body := bSeq [
      .assign 7 (.add (.const 5) (.add (.mul (.const 4) (.reg 2)) (.mul (.const 5) (.reg 5)))),
      .assign 8 (.load (.reg 7)),
      .assign 9 (.load (.add (.reg 7) (.const 1))),
      .assign 10 (.load (.add (.reg 7) (.const 2))),
      .assign 11 (.load (.add (.reg 7) (.const 3))),
      .assign 12 (.load (.add (.reg 7) (.const 4))),
      .ifNz (.reg 10)
        (.ifNz (.reg 11)
          (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
            (bSeq [
              .assign 15 (.mul (.const 2) (.div (.reg 12) (.const 2))),
              encZNegBImp 15 15,
              .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 8))),
              addMemEncZBImp 1 15 7,
              .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 9))),
              addMemEncZBImp 1 15 7,
              .assign 15 (.mul (.const 2006) (.div (.reg 12) (.const 2))),
              .assign 1 (.add (.reg 0) (.const 6)),
              addMemEncZBImp 1 15 7])
            (bSeq [
              .assign 15 (.mul (.const 2) (.div (.reg 12) (.const 2))),
              .skip,
              .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 8))),
              addMemEncZBImp 1 15 7,
              .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 9))),
              addMemEncZBImp 1 15 7,
              .assign 15 (.mul (.const 640) (.div (.reg 12) (.const 2))),
              .assign 1 (.add (.reg 0) (.const 6)),
              addMemEncZBImp 1 15 7]))
          (bSeq [
            encZNegBImp 12 15,
            .assign 1 (.add (.add (.reg 0) (.const 8)) (.reg 8)),
            addMemEncZBImp 1 15 7,
            .assign 15 (.mul (.const 2) (.div (.reg 12) (.const 2))),
            .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.mul (.const 2) (.reg 2)) (.reg 8))),
            addMemEncZBImp 1 15 7,
            .assign 15 (.mul (.const 22) (.div (.reg 12) (.const 2))),
            .assign 1 (.add (.reg 0) (.const 7)),
            addMemEncZBImp 1 15 7]))
        (.ifNz (.reg 11)
          (bSeq [
            encZNegBImp 12 15,
            .assign 1 (.add (.add (.reg 0) (.const 8)) (.reg 9)),
            addMemEncZBImp 1 15 7,
            .assign 15 (.mul (.const 2) (.div (.reg 12) (.const 2))),
            .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.mul (.const 2) (.reg 2)) (.reg 9))),
            addMemEncZBImp 1 15 7,
            .assign 15 (.mul (.const 22) (.div (.reg 12) (.const 2))),
            .assign 1 (.add (.reg 0) (.const 7)),
            addMemEncZBImp 1 15 7])
          (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
            (bSeq [
              .assign 15 (.mul (.const 2) (.div (.reg 12) (.const 2))),
              .skip,
              .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 8))),
              addMemEncZBImp 1 15 7,
              .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 9))),
              addMemEncZBImp 1 15 7,
              .assign 15 (.mul (.const 800) (.div (.reg 12) (.const 2))),
              .assign 1 (.add (.reg 0) (.const 6)),
              addMemEncZBImp 1 15 7])
            (bSeq [
              .assign 15 (.mul (.const 2) (.div (.reg 12) (.const 2))),
              encZNegBImp 15 15,
              .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 8))),
              addMemEncZBImp 1 15 7,
              .assign 1 (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 9))),
              addMemEncZBImp 1 15 7,
              .assign 15 (.mul (.const 640) (.div (.reg 12) (.const 2))),
              .assign 1 (.add (.reg 0) (.const 6)),
              addMemEncZBImp 1 15 7])))])
    (s := st) (N := E) (K := 345) (V := V) (M := M) Inv
    (by simp [RExpr.eval, hr3, E]) (by simp [RExpr.maxVal, hr3, E]; clear * - hB hV_B; omega) (by clear * - hB hV_B; omega)
    (by refine ⟨rfl, by simp [ImpState.setReg, hr0], by simp [ImpState.setReg, hr2, N], by simp [ImpState.setReg, hr3, E],
          by simp [ImpState.setReg], by simp [ImpState.setReg, hr13, N], by simp [ImpState.setReg, hr14],
          fun _ _ => rfl, by simp only [ImpState.setReg, cRat2_p, List.take_zero, List.map_nil, List.sum_nil]; exact hcr0,
          by simp only [ImpState.setReg, cIrrat2_p, List.take_zero, List.map_nil, List.sum_nil]; exact hci0,
          fun b hb => by simp only [ImpState.setReg, twoNetX_p, aZ_p, bZ_p, List.take_zero, List.map_nil, List.sum_nil, add_zero]; exact hacc0 b hb⟩)
    (fun j hj s hinv => by
      rcases hinv with ⟨ho, hr0s, hr2s, hr3s, hr5s, hr13s, hr14s, hlo, hcr_s, hci_s, hacc⟩
      set base := 5 + 4 * N + 5 * j
      set u := xs[base]?.getD 0
      set v := xs[base + 1]?.getD 0
      set p1n := xs[base + 2]?.getD 0
      set p2n := xs[base + 3]?.getD 0
      set cEnc := xs[base + 4]?.getD 0
      have hN_def : N = Rz.N := rfl
      have hbase_lt : base + 4 < xs.length := by clear * - hlen_eq hj hN_def; dsimp only [base, E] at *; omega
      have ⟨huv, hvN⟩ : u < v ∧ v < N := huv_lt j hj
      have hcEnc_le : cEnc / 2 ≤ B := by
        have hmem_t : Rz.twoLocal[j]'hj ∈ Rz.twoLocal := List.getElem_mem _
        have hle_sum : (Rz.twoLocal[j]'hj).2.2.2.2.natAbs ≤ (Rz.twoLocal.map fun e => e.2.2.2.2.natAbs).sum :=
          List.le_sum_of_mem (List.mem_map.mpr ⟨_, hmem_t, rfl⟩)
        rw [hget_t j hj] at hle_sum; dsimp only at hle_sum; rw [decZ_natAbs] at hle_sum; dsimp only [cEnc, base]
        clear * - hle_sum hB; omega
      have hVu : u + 4 ≤ V := hV_j base (by clear * - hbase_lt; omega)
      have hVv : v + 4 ≤ V := hV_j (base + 1) (by clear * - hbase_lt; omega)
      have hVp1 : p1n + 4 ≤ V := hV_j (base + 2) (by clear * - hbase_lt; omega)
      have hVp2 : p2n + 4 ≤ V := hV_j (base + 3) (by clear * - hbase_lt; omega)
      have hVc : cEnc + 4 ≤ V := hV_j (base + 4) hbase_lt
      have hbase_V : base + 4 ≤ V := by clear * - hbase_lt hV_B; omega
      obtain ⟨p0, hp0_eq, hp0_o, hp0_m, hp0_s, hp0_u⟩ := exists_setReg s 7 base
      obtain ⟨p1, hp1_eq, hp1_o, hp1_m, hp1_s, hp1_u⟩ := exists_setReg p0 8 u
      obtain ⟨p2, hp2_eq, hp2_o, hp2_m, hp2_s, hp2_u⟩ := exists_setReg p1 9 v
      obtain ⟨p3, hp3_eq, hp3_o, hp3_m, hp3_s, hp3_u⟩ := exists_setReg p2 10 p1n
      obtain ⟨p4, hp4_eq, hp4_o, hp4_m, hp4_s, hp4_u⟩ := exists_setReg p3 11 p2n
      obtain ⟨p5, hp5_eq, hp5_o, hp5_m, hp5_s, hp5_u⟩ := exists_setReg p4 12 cEnc
      have hl0 := imp_assign_step (dst := 7) (e := .add (.const 5) (.add (.mul (.const 4) (.reg 2)) (.mul (.const 5) (.reg 5)))) (V := V) (M := M) hp0_eq
        (by simp only [RExpr.eval, hr2s, hr5s, base]; clear * -; omega)
        (by simp only [RExpr.maxVal, RExpr.eval, hr2s, hr5s]; (repeat' apply max_le); all_goals (clear * - hbase_V hV_B; dsimp only [base] at hbase_V; omega))
      have hl1 := imp_assign_step (dst := 8) (e := .load (.reg 7)) (V := V) (M := M) hp1_eq
        (by simp only [RExpr.eval, hp0_s, hp0_m, hlo base (by clear * - hbase_lt; omega), hmem_getD base (by clear * - hbase_lt; omega), u])
        (by simp only [RExpr.maxVal, RExpr.eval, hp0_s, hp0_m, hlo base (by clear * - hbase_lt; omega), hmem_getD base (by clear * - hbase_lt; omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase_V hVu; omega))
      have hp1_r7 : p1.regs 7 = base := (hp1_u 7 (ne_of_beq_false rfl)).trans hp0_s
      have hp1_mem : p1.mem = s.mem := hp1_m.trans hp0_m
      have hl2 := imp_assign_step (dst := 9) (e := .load (.add (.reg 7) (.const 1))) (V := V) (M := M) hp2_eq
        (by simp only [RExpr.eval, hp1_r7, hp1_mem, hlo (base + 1) (by clear * - hbase_lt; omega), hmem_getD (base + 1) (by clear * - hbase_lt; omega), v])
        (by simp only [RExpr.maxVal, RExpr.eval, hp1_r7, hp1_mem, hlo (base + 1) (by clear * - hbase_lt; omega), hmem_getD (base + 1) (by clear * - hbase_lt; omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase_V hVv; omega))
      have hp2_r7 : p2.regs 7 = base := (hp2_u 7 (ne_of_beq_false rfl)).trans hp1_r7
      have hp2_mem : p2.mem = s.mem := hp2_m.trans hp1_mem
      have hl3 := imp_assign_step (dst := 10) (e := .load (.add (.reg 7) (.const 2))) (V := V) (M := M) hp3_eq
        (by simp only [RExpr.eval, hp2_r7, hp2_mem, hlo (base + 2) (by clear * - hbase_lt; omega), hmem_getD (base + 2) (by clear * - hbase_lt; omega), p1n])
        (by simp only [RExpr.maxVal, RExpr.eval, hp2_r7, hp2_mem, hlo (base + 2) (by clear * - hbase_lt; omega), hmem_getD (base + 2) (by clear * - hbase_lt; omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase_V hVp1; omega))
      have hp3_r7 : p3.regs 7 = base := (hp3_u 7 (ne_of_beq_false rfl)).trans hp2_r7
      have hp3_mem : p3.mem = s.mem := hp3_m.trans hp2_mem
      have hl4 := imp_assign_step (dst := 11) (e := .load (.add (.reg 7) (.const 3))) (V := V) (M := M) hp4_eq
        (by simp only [RExpr.eval, hp3_r7, hp3_mem, hlo (base + 3) (by clear * - hbase_lt; omega), hmem_getD (base + 3) (by clear * - hbase_lt; omega), p2n])
        (by simp only [RExpr.maxVal, RExpr.eval, hp3_r7, hp3_mem, hlo (base + 3) (by clear * - hbase_lt; omega), hmem_getD (base + 3) (by clear * - hbase_lt; omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase_V hVp2; omega))
      have hp4_r7 : p4.regs 7 = base := (hp4_u 7 (ne_of_beq_false rfl)).trans hp3_r7
      have hp4_mem : p4.mem = s.mem := hp4_m.trans hp3_mem
      have hl5 := imp_assign_step (dst := 12) (e := .load (.add (.reg 7) (.const 4))) (V := V) (M := M) hp5_eq
        (by simp only [RExpr.eval, hp4_r7, hp4_mem, hlo (base + 4) (by clear * - hbase_lt; omega), hmem_getD (base + 4) hbase_lt, cEnc])
        (by simp only [RExpr.maxVal, RExpr.eval, hp4_r7, hp4_mem, hlo (base + 4) (by clear * - hbase_lt; omega), hmem_getD (base + 4) hbase_lt]; (repeat' apply max_le); all_goals (change _ ≤ V; clear * - hbase_V hVc; omega))
      have hp5_unt : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → p5.regs r = s.regs r := fun r h7 h8 h9 h10 h11 h12 =>
        (hp5_u r h12).trans ((hp4_u r h11).trans ((hp3_u r h10).trans ((hp2_u r h9).trans ((hp1_u r h8).trans (hp0_u r h7)))))
      have hp5_r0 : p5.regs 0 = xs.length := (hp5_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr0s
      have hp5_r2 : p5.regs 2 = N := (hp5_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr2s
      have hp5_r3 : p5.regs 3 = E := (hp5_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr3s
      have hp5_r5 : p5.regs 5 = j := (hp5_unt 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr5s
      have hp5_r8 : p5.regs 8 = u := (hp5_u 8 (ne_of_beq_false rfl)).trans ((hp4_u 8 (ne_of_beq_false rfl)).trans ((hp3_u 8 (ne_of_beq_false rfl)).trans ((hp2_u 8 (ne_of_beq_false rfl)).trans hp1_s)))
      have hp5_r9 : p5.regs 9 = v := (hp5_u 9 (ne_of_beq_false rfl)).trans ((hp4_u 9 (ne_of_beq_false rfl)).trans ((hp3_u 9 (ne_of_beq_false rfl)).trans hp2_s))
      have hp5_r10 : p5.regs 10 = p1n := (hp5_u 10 (ne_of_beq_false rfl)).trans ((hp4_u 10 (ne_of_beq_false rfl)).trans hp3_s)
      have hp5_r11 : p5.regs 11 = p2n := (hp5_u 11 (ne_of_beq_false rfl)).trans hp4_s
      have hp5_r12 : p5.regs 12 = cEnc := hp5_s
      have hp5_r13 : p5.regs 13 = xs.length + 8 + 3 * N := (hp5_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr13s
      have hp5_r14 : p5.regs 14 = 0 := (hp5_unt 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr14s
      have hp5_mem : p5.mem = s.mem := hp5_m.trans hp4_mem
      have hp5_out : p5.out = st.out := hp5_o.trans (hp4_o.trans (hp3_o.trans (hp2_o.trans (hp1_o.trans (hp0_o.trans ho)))))
      have hcr_p5 : memRead p5.mem (xs.length + 6) = encZ (cRat2_p j) := hp5_mem ▸ hcr_s
      have hci_p5 : memRead p5.mem (xs.length + 7) = encZ (cIrrat2_p j) := hp5_mem ▸ hci_s
      have hlo_p5 : ∀ idx, idx < xs.length + 6 → memRead p5.mem idx = memRead st.mem idx := hp5_mem ▸ hlo
      have hacc_p5 : ∀ b, b < N →
          memRead p5.mem (xs.length + 8 + b) = encZ (twoNetX_p j b) ∧
          memRead p5.mem (xs.length + 8 + N + b) = encZ (aZ_p j b) ∧
          memRead p5.mem (xs.length + 8 + 2 * N + b) = encZ (bZ_p j b) := hp5_mem ▸ hacc
      have hcneg_V : (RExpr.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2))).maxVal p5.regs p5.mem ≤ V := by
        simp only [RExpr.maxVal, RExpr.eval, hp5_r12]
        have hmul_le : cEnc % 2 * (cEnc / 2) ≤ cEnc := by
          have hlt2 : cEnc % 2 ≤ 1 := by clear * -; omega
          calc cEnc % 2 * (cEnc / 2) ≤ 1 * (cEnc / 2) := Nat.mul_le_mul_right _ hlt2
            _ ≤ cEnc := by clear * -; omega
        (repeat' apply max_le); all_goals (clear * - hVc hmul_le; omega)
      have ht_eq : Rz.twoLocal[j]'hj = (u, v, p1n != 0, p2n != 0, decZ cEnc) := hget_t j hj
      by_cases hp1_nz : p1n ≠ 0
      · have hb1 : (p1n != 0) = true := bne_iff_ne.mpr hp1_nz
        by_cases hp2_nz : p2n ≠ 0
        · have hb2 : (p2n != 0) = true := bne_iff_ne.mpr hp2_nz
          by_cases hneg : cEnc % 2 * (cEnc / 2) ≠ 0
          · have hlt0 : decZ cEnc < 0 := (decZ_lt_zero_iff cEnc).mpr hneg
            obtain ⟨sf, hsf, hinv'⟩ := hrun_az p5 j hj true 1003 (by decide) u v cEnc huv hvN hp5_out hcr_p5 hci_p5 hlo_p5 hacc_p5
              hp5_r0 hp5_r2 hp5_r3 hp5_r5 hp5_r8 hp5_r9 hp5_r12 hp5_r13 hp5_r14 hcEnc_le hVc
              (by rw [ht_eq]; dsimp only [cmpSideDelta]; rw [hb1, hb2, decide_eq_false (by clear * - hlt0; omega), decZ_natAbs]; simp)
            refine ⟨sf, (hl0.seq (hl1.seq (hl2.seq (hl3.seq (hl4.seq (hl5.seq
              ((BImp.Run.ifNz_true (by simp [RExpr.eval, hp5_r10, hp1_nz]) (by simp [RExpr.maxVal, hp5_r10]; clear * - hVp1; omega)
                (BImp.Run.ifNz_true (by simp [RExpr.eval, hp5_r11, hp2_nz]) (by simp [RExpr.maxVal, hp5_r11]; clear * - hVp2; omega)
                  (BImp.Run.ifNz_true (by simp [RExpr.eval, hp5_r12, hneg]) hcneg_V hsf))).seq (BImp.Run.skip _ V M)))))))).mono
              (by clear * -; simp [RExpr.steps]) le_rfl le_rfl, hinv'⟩
          · push_neg at hneg
            have hge0 : 0 ≤ decZ cEnc := by by_contra hlt0; push_neg at hlt0; exact ((decZ_lt_zero_iff cEnc).mp hlt0) hneg
            obtain ⟨sf, hsf, hinv'⟩ := hrun_az p5 j hj false 320 (by decide) u v cEnc huv hvN hp5_out hcr_p5 hci_p5 hlo_p5 hacc_p5
              hp5_r0 hp5_r2 hp5_r3 hp5_r5 hp5_r8 hp5_r9 hp5_r12 hp5_r13 hp5_r14 hcEnc_le hVc
              (by rw [ht_eq]; dsimp only [cmpSideDelta]; rw [hb1, hb2, decide_eq_true hge0, decZ_natAbs]; simp)
            refine ⟨sf, (hl0.seq (hl1.seq (hl2.seq (hl3.seq (hl4.seq (hl5.seq
              ((BImp.Run.ifNz_true (by simp [RExpr.eval, hp5_r10, hp1_nz]) (by simp [RExpr.maxVal, hp5_r10]; clear * - hVp1; omega)
                (BImp.Run.ifNz_true (by simp [RExpr.eval, hp5_r11, hp2_nz]) (by simp [RExpr.maxVal, hp5_r11]; clear * - hVp2; omega)
                  (BImp.Run.ifNz_false (by simp [RExpr.eval, hp5_r12, hneg]) hcneg_V hsf))).seq (BImp.Run.skip _ V M)))))))).mono
              (by clear * -; simp [RExpr.steps]) le_rfl le_rfl, hinv'⟩
        · push_neg at hp2_nz
          have hb2 : (p2n != 0) = false := by simp [hp2_nz]
          obtain ⟨sf, hsf, hinv'⟩ := hrun_xb p5 j hj 8 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
            u cEnc (lt_trans huv hvN) hp5_out hcr_p5 hci_p5 hlo_p5 hacc_p5 hp5_r0 hp5_r2 hp5_r3 hp5_r5 hp5_r8 hp5_r12 hp5_r13 hp5_r14 hcEnc_le hVc
            (fun b => by
              dsimp only [twoNetX_p, aZ_p, bZ_p, cRat2_p, cIrrat2_p]
              rw [htake_succ j hj]; simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ht_eq]
              dsimp only [cmpSideDelta]; rw [hb1, hb2, decZ_natAbs]; cases decide (0 ≤ decZ cEnc) <;> simp [add_assoc])
          refine ⟨sf, (hl0.seq (hl1.seq (hl2.seq (hl3.seq (hl4.seq (hl5.seq
            ((BImp.Run.ifNz_true (by simp [RExpr.eval, hp5_r10, hp1_nz]) (by simp [RExpr.maxVal, hp5_r10]; clear * - hVp1; omega)
              (BImp.Run.ifNz_false (by simp [RExpr.eval, hp5_r11, hp2_nz]) (by simp [RExpr.maxVal, hp5_r11]; clear * - hVp2; omega) hsf)).seq (BImp.Run.skip _ V M)))))))).mono
            (by clear * -; simp [RExpr.steps]) le_rfl le_rfl, hinv'⟩
      · push_neg at hp1_nz
        have hb1 : (p1n != 0) = false := by simp [hp1_nz]
        by_cases hp2_nz : p2n ≠ 0
        · have hb2 : (p2n != 0) = true := bne_iff_ne.mpr hp2_nz
          obtain ⟨sf, hsf, hinv'⟩ := hrun_xb p5 j hj 9 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
            v cEnc hvN hp5_out hcr_p5 hci_p5 hlo_p5 hacc_p5 hp5_r0 hp5_r2 hp5_r3 hp5_r5 hp5_r9 hp5_r12 hp5_r13 hp5_r14 hcEnc_le hVc
            (fun b => by
              dsimp only [twoNetX_p, aZ_p, bZ_p, cRat2_p, cIrrat2_p]
              rw [htake_succ j hj]; simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ht_eq]
              dsimp only [cmpSideDelta]; rw [hb1, hb2, decZ_natAbs]; cases decide (0 ≤ decZ cEnc) <;> simp [add_assoc])
          refine ⟨sf, (hl0.seq (hl1.seq (hl2.seq (hl3.seq (hl4.seq (hl5.seq
            ((BImp.Run.ifNz_false (by simp [RExpr.eval, hp5_r10, hp1_nz]) (by simp [RExpr.maxVal, hp5_r10]; clear * - hVp1; omega)
              (BImp.Run.ifNz_true (by simp [RExpr.eval, hp5_r11, hp2_nz]) (by simp [RExpr.maxVal, hp5_r11]; clear * - hVp2; omega) hsf)).seq (BImp.Run.skip _ V M)))))))).mono
            (by clear * -; simp [RExpr.steps]) le_rfl le_rfl, hinv'⟩
        · push_neg at hp2_nz
          have hb2 : (p2n != 0) = false := by simp [hp2_nz]
          by_cases hneg : cEnc % 2 * (cEnc / 2) ≠ 0
          · have hlt0 : decZ cEnc < 0 := (decZ_lt_zero_iff cEnc).mpr hneg
            obtain ⟨sf, hsf, hinv'⟩ := hrun_az p5 j hj false 400 (by decide) u v cEnc huv hvN hp5_out hcr_p5 hci_p5 hlo_p5 hacc_p5
              hp5_r0 hp5_r2 hp5_r3 hp5_r5 hp5_r8 hp5_r9 hp5_r12 hp5_r13 hp5_r14 hcEnc_le hVc
              (by rw [ht_eq]; dsimp only [cmpSideDelta]; rw [hb1, hb2, decide_eq_false (by clear * - hlt0; omega), decZ_natAbs]; simp)
            refine ⟨sf, (hl0.seq (hl1.seq (hl2.seq (hl3.seq (hl4.seq (hl5.seq
              ((BImp.Run.ifNz_false (by simp [RExpr.eval, hp5_r10, hp1_nz]) (by simp [RExpr.maxVal, hp5_r10]; clear * - hVp1; omega)
                (BImp.Run.ifNz_false (by simp [RExpr.eval, hp5_r11, hp2_nz]) (by simp [RExpr.maxVal, hp5_r11]; clear * - hVp2; omega)
                  (BImp.Run.ifNz_true (by simp [RExpr.eval, hp5_r12, hneg]) hcneg_V hsf))).seq (BImp.Run.skip _ V M)))))))).mono
              (by clear * -; simp [RExpr.steps]) le_rfl le_rfl, hinv'⟩
          · push_neg at hneg
            have hge0 : 0 ≤ decZ cEnc := by by_contra hlt0; push_neg at hlt0; exact ((decZ_lt_zero_iff cEnc).mp hlt0) hneg
            obtain ⟨sf, hsf, hinv'⟩ := hrun_az p5 j hj true 320 (by decide) u v cEnc huv hvN hp5_out hcr_p5 hci_p5 hlo_p5 hacc_p5
              hp5_r0 hp5_r2 hp5_r3 hp5_r5 hp5_r8 hp5_r9 hp5_r12 hp5_r13 hp5_r14 hcEnc_le hVc
              (by rw [ht_eq]; dsimp only [cmpSideDelta]; rw [hb1, hb2, decide_eq_true hge0, decZ_natAbs]; simp)
            refine ⟨sf, (hl0.seq (hl1.seq (hl2.seq (hl3.seq (hl4.seq (hl5.seq
              ((BImp.Run.ifNz_false (by simp [RExpr.eval, hp5_r10, hp1_nz]) (by simp [RExpr.maxVal, hp5_r10]; clear * - hVp1; omega)
                (BImp.Run.ifNz_false (by simp [RExpr.eval, hp5_r11, hp2_nz]) (by simp [RExpr.maxVal, hp5_r11]; clear * - hVp2; omega)
                  (BImp.Run.ifNz_false (by simp [RExpr.eval, hp5_r12, hneg]) hcneg_V hsf))).seq (BImp.Run.skip _ V M)))))))).mono
              (by clear * -; simp [RExpr.steps]) le_rfl le_rfl, hinv'⟩)
  rcases hinv with ⟨ho, hr0', hr2', hr3', _, hr13', hr14', hlo, hcr', hci', hacc'⟩
  have htake_E : Rz.twoLocal.take E = Rz.twoLocal := List.take_of_length_le le_rfl
  simp only [cRat2_p, cIrrat2_p, twoNetX_p, aZ_p, bZ_p, htake_E] at hcr' hci' hacc'
  exact ⟨sf, hrun.mono (by clear * -; simp [RExpr.steps]; omega) le_rfl le_rfl,
    ho, hr0', hr2', hr3', hr13', hr14', hlo, hcr', hci', hacc'⟩

/-- Pass 5 of Stage 6: compute `cRatTot, cIrratTot, constShift, alpha', beta'`, emit the 5-word header
    (with `edges.length` placeholder `0`, patched at the end) and all `8 * N` expanded site coordinates! -/
def cmpHeaderAndSitesBImp : BImp :=
  bSeq [
    .assign 7 (.const 0),
    .assign 8 (.const 0),
    .forLoop 5 6 (.reg 2) (bSeq [
      .assign 9 (.load (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 5)))),
      encZAddBImp 7 9 7,
      .assign 9 (.load (.add (.add (.reg 0) (.const 8)) (.reg 5))),
      .assign 10 (.load (.add (.add (.reg 0) (.const 8)) (.add (.mul (.const 2) (.reg 2)) (.reg 5)))),
      encZNegBImp 10 10,
      encZAddBImp 9 10 9,
      encZAddBImp 8 9 8
    ]),
    encZScaleConstBImp 40 7 7,
    encZNegBImp 7 7,
    .assign 12 (.load (.const 2)),
    encZScaleConstBImp 160 12 12,
    encZAddBImp 7 12 7,
    .assign 12 (.load (.add (.reg 0) (.const 6))),
    encZAddBImp 7 12 7,
    encZScaleConstBImp 2 8 8,
    .assign 12 (.load (.add (.reg 0) (.const 7))),
    encZAddBImp 8 12 8,
    .assign 1 (.load (.add (.reg 0) (.const 2))),
    .assign 12 (.load (.add (.reg 0) (.const 1))),
    .assign 9 (.mul (.const 2880) (.reg 1)),
    .assign 9 (.mul (.reg 9) (.reg 2)),
    .assign 9 (.mul (.reg 9) (.reg 12)),
    .assign 9 (.mul (.reg 9) (.reg 12)),
    .assign 9 (.mul (.const 2) (.reg 9)),
    .assign 15 (.mul (.const 3) (.reg 1)),
    encZScaleBImp 15 7 7,
    encZAddBImp 9 7 9,
    .assign 15 (.mul (.const 60) (.load (.add (.reg 0) (.const 4)))),
    encZScaleBImp 15 8 8,
    encZAddBImp 9 8 9,
    .assign 15 (.mul (.const 480) (.reg 1)),
    .assign 10 (.load (.const 3)),
    encZScaleBImp 15 10 10,
    .assign 12 (.mul (.const 480) (.reg 1)),
    encZAddBImp 10 12 10,
    .assign 11 (.load (.const 4)),
    encZScaleBImp 15 11 11,
    encZNegBImp 12 12,
    encZAddBImp 11 12 11,
    pushOutList [.mul (.const 4) (.reg 2), .const 0, .reg 9, .reg 10, .reg 11],
    .forLoop 5 6 (.reg 2) (bSeq [
      .assign 7 (.load (.add (.const 5) (.mul (.const 2) (.reg 5)))),
      .assign 8 (.load (.add (.const 6) (.mul (.const 2) (.reg 5)))),
      encZScaleConstBImp 2 7 7,
      encZScaleConstBImp 2 8 8,
      .assign 12 (.const 2),
      encZAddBImp 7 12 9,
      encZAddBImp 8 12 10,
      pushOutList [.reg 7, .reg 8, .reg 9, .reg 8, .reg 7, .reg 10, .reg 9, .reg 10]
    ])
  ]

lemma cmpHeaderAndSitesBImp_ok : cmpHeaderAndSitesBImp.ok = true := by decide

set_option maxHeartbeats 1600000 in
lemma cmpHeaderAndSitesBImp_run {st : ImpState} {xs : List ℕ} {Rz : RealXZInt}
    {B s P r3 : ℕ} {twoNetX aZ bZ : ℕ → ℤ} {cRat2 cIrrat2 : ℤ} {V M : ℕ}
    (hdec : natListToRealXZInt? xs = some Rz)
    (hr0 : st.regs 0 = xs.length) (hr2 : st.regs 2 = Rz.N) (hr3 : st.regs 3 = Rz.twoLocal.length)
    (hr13 : st.regs 13 = xs.length + 8 + 3 * Rz.N) (hr14 : st.regs 14 = 0)
    (hmem_in : ∀ j (hj : j < xs.length), memRead st.mem j = xs[j])
    (hm_s : memRead st.mem (xs.length + 1) = s) (hm_P : memRead st.mem (xs.length + 2) = P)
    (hm_r3 : memRead st.mem (xs.length + 4) = r3)
    (hm_cr : memRead st.mem (xs.length + 6) = encZ cRat2) (hm_ci : memRead st.mem (xs.length + 7) = encZ cIrrat2)
    (hacc : ∀ b, b < Rz.N →
      memRead st.mem (xs.length + 8 + b) = encZ (twoNetX b) ∧
      memRead st.mem (xs.length + 8 + Rz.N + b) = encZ (aZ b) ∧
      memRead st.mem (xs.length + 8 + 2 * Rz.N + b) = encZ (bZ b))
    (hbd_acc : (∀ b, b < Rz.N → (twoNetX b).natAbs ≤ 2 * B ∧ (aZ b).natAbs ≤ 2 * B ∧ (bZ b).natAbs ≤ 2 * B) ∧
      cRat2.natAbs ≤ 1003 * B ∧ cIrrat2.natAbs ≤ 11 * B ∧ Rz.constShift.natAbs ≤ B ∧ Rz.N ≤ B)
    (hV_big : 10000 * (P + 1) * (B + 1) * (s + 1) * (s + 1) + 10000 * (P + r3 + 1) * (B + 1) * (B + 1) +
        1000 * (P + 1) * (Rz.alpha.natAbs + Rz.beta.natAbs + 1) + xs.length + 11 * Rz.N + 100 ≤ V ∧
        ∀ x ∈ xs, 4 * x + 20 ≤ V)
    (hM : xs.length + 13 + 11 * Rz.N ≤ M) :
    let N := Rz.N
    let outBase := xs.length + 8 + 3 * N
    let cRatTot : ℤ := 160 * Rz.constShift + cRat2 - 40 * ((List.range N).map aZ).sum
    let cIrratTot : ℤ := cIrrat2 + 2 * ((List.range N).map fun b => twoNetX b - bZ b).sum
    let constShift : ℤ := ((2880 * P * N * s * s : ℕ) : ℤ) + 3 * (P : ℤ) * cRatTot + 60 * (r3 : ℤ) * cIrratTot
    let alpha' : ℤ := ((480 * P : ℕ) : ℤ) * Rz.alpha + ((240 * P : ℕ) : ℤ)
    let beta' : ℤ := ((480 * P : ℕ) : ℤ) * Rz.beta - ((240 * P : ℕ) : ℤ)
    let hdr0 : List ℕ := [4 * N, 0, encZ constShift, encZ alpha', encZ beta']
    let sitesFlat : List ℕ := ((List.range N).flatMap fun b =>
      let p := Rz.sites[b]?.getD (0, 0)
      [(2 * p.1, 2 * p.2), (2 * p.1 + 1, 2 * p.2), (2 * p.1, 2 * p.2 + 1), (2 * p.1 + 1, 2 * p.2 + 1)]).flatMap
        fun p => [encZ p.1, encZ p.2]
    ∃ st' : ImpState,
      cmpHeaderAndSitesBImp.Run st st' (540 * N + 900) V M ∧
      st'.out = st.out ∧
      st'.regs 0 = xs.length ∧ st'.regs 2 = N ∧ st'.regs 3 = Rz.twoLocal.length ∧
      st'.regs 13 = outBase ∧ st'.regs 14 = 5 + 8 * N ∧
      (∀ j, j < outBase → memRead st'.mem j = memRead st.mem j) ∧
      (∀ j (hj : j < (hdr0 ++ sitesFlat).length), memRead st'.mem (outBase + j) = (hdr0 ++ sitesFlat)[j]) := by
  intro N outBase cRatTot cIrratTot constShift alpha' beta' hdr0 sitesFlat
  obtain ⟨h5, hlen, hN_eq, _, hcs_eq, ha_eq, hb_eq, hsites_eq, _, _, _, _⟩ := natListToRealXZInt?_eq_some hdec
  have hlen_ge : 5 + 4 * N ≤ xs.length := by rw [hlen]; omega
  have hmem_getD : ∀ j, j < xs.length → memRead st.mem j = xs[j]?.getD 0 := fun j hj => by
    rw [hmem_in j hj, List.getElem?_eq_getElem hj]; rfl
  rcases hbd_acc with ⟨hbd_b, hcr_bd, hci_bd, hcs_bd, hNB⟩
  rcases hV_big with ⟨hV1, hVx⟩
  have henc_le : ∀ z : ℤ, encZ z ≤ 2 * z.natAbs + 1 := fun z => by unfold encZ; split_ifs <;> omega
  have hsum_aZ_le : ∀ k, k ≤ N → (((List.range k).map aZ).sum).natAbs ≤ 2 * k * B := fun k hk => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have h1 := Int.natAbs_add_le ((List.range k).map aZ).sum (aZ k)
      have h2 := (hbd_b k (by omega)).2.1
      have h3 := ih (by omega)
      have h4 : 2 * (k + 1) * B = 2 * k * B + 2 * B := by ring
      omega
  have hsum_xb_le : ∀ k, k ≤ N → (((List.range k).map fun b => twoNetX b - bZ b).sum).natAbs ≤ 4 * k * B := fun k hk => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have h1 := Int.natAbs_add_le ((List.range k).map fun b => twoNetX b - bZ b).sum (twoNetX k - bZ k)
      have h2 := Int.natAbs_sub_le (twoNetX k) (bZ k)
      have ⟨hx, _, hb⟩ := hbd_b k (by omega)
      have h3 := ih (by omega)
      have h4 : 4 * (k + 1) * B = 4 * k * B + 4 * B := by ring
      omega
  -- Step 1: init `r7 = 0, r8 = 0` and sum `aZ[b]`, `twoNetX[b] - bZ[b]`
  let s1 := st.setReg 7 0
  let s2 := s1.setReg 8 0
  have hp1 := BImp.Run.assign (dst := 7) (e := .const 0) (s := st) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
  have hp2 := BImp.Run.assign (dst := 8) (e := .const 0) (s := s1) (v := 0) (V := V) (M := M) rfl (by simp [RExpr.maxVal])
  let Inv1 (k : ℕ) (s' : ImpState) : Prop :=
    s'.out = st.out ∧ s'.mem = st.mem ∧ s'.regs 0 = xs.length ∧ s'.regs 2 = N ∧ s'.regs 3 = Rz.twoLocal.length ∧
    s'.regs 5 = k ∧ s'.regs 13 = outBase ∧ s'.regs 14 = 0 ∧
    s'.regs 7 = encZ ((List.range k).map aZ).sum ∧
    s'.regs 8 = encZ ((List.range k).map fun b => twoNetX b - bZ b).sum
  have hB2_V : 100 * (B * B) + 100 * B + 40 ≤ V := by
    have h1 : (B + 1) * (B + 1) ≤ (P + r3 + 1) * (B + 1) * (B + 1) := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
    have h2 : B * B + 2 * B + 1 = (B + 1) * (B + 1) := by ring
    have h3 : 100 * (B * B) + 100 * B + 40 ≤ 100 * ((B + 1) * (B + 1)) + 40 := by
      rw [← h2, show 100 * (B * B + 2 * B + 1) = 100 * (B * B) + 200 * B + 100 by ring]; omega
    have h4 : 100 * ((B + 1) * (B + 1)) ≤ 10000 * ((P + r3 + 1) * (B + 1) * (B + 1)) :=
      Nat.mul_le_mul (by decide) h1
    have h5 : 10000 * ((P + r3 + 1) * (B + 1) * (B + 1)) = 10000 * (P + r3 + 1) * (B + 1) * (B + 1) := by ring
    omega
  have h4BB : 4 * B * B = 4 * (B * B) := by ring
  have h8BB : 8 * B * B = 8 * (B * B) := by ring
  have h16BB : 16 * B * B = 16 * (B * B) := by ring
  obtain ⟨u1, hu1_inv, hu1_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 2)
    (body := bSeq [
      .assign 9 (.load (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 5)))),
      encZAddBImp 7 9 7,
      .assign 9 (.load (.add (.add (.reg 0) (.const 8)) (.reg 5))),
      .assign 10 (.load (.add (.add (.reg 0) (.const 8)) (.add (.mul (.const 2) (.reg 2)) (.reg 5)))),
      encZNegBImp 10 10,
      encZAddBImp 9 10 9,
      encZAddBImp 8 9 8])
    (s := s2) (N := N) (K := 215) (V := V) (M := M) Inv1
    (by simp [RExpr.eval, s2, s1, ImpState.setReg, hr2, N])
    (by simp [RExpr.maxVal, s2, s1, ImpState.setReg, hr2]; omega) (by omega)
    (by refine ⟨rfl, rfl, by simp [s2, s1, ImpState.setReg, hr0], by simp [s2, s1, ImpState.setReg, hr2, N],
          by simp [s2, s1, ImpState.setReg, hr3], by simp [ImpState.setReg], by simp [s2, s1, ImpState.setReg, hr13, outBase, N],
          by simp [s2, s1, ImpState.setReg, hr14], by simp [s2, s1, ImpState.setReg]; rfl, by simp [s2, s1, ImpState.setReg]; rfl⟩)
    (fun j hj s' hinv => by
      rcases hinv with ⟨ho, hm, hr0s, hr2s, hr3s, hr5s, hr13s, hr14s, hr7s, hr8s⟩
      have ⟨h2x_b, haZ_b, hbZ_b⟩ := hbd_b j hj
      have hjB_le : j * B ≤ B * B := Nat.mul_le_mul_right B (by omega)
      have h7_le : encZ ((List.range j).map aZ).sum ≤ 4 * B * B + 1 := by
        have := henc_le ((List.range j).map aZ).sum; have := hsum_aZ_le j (by omega)
        have : 2 * (2 * j * B) = 4 * (j * B) := by ring
        have : 4 * (B * B) = 4 * B * B := by ring
        omega
      have h8_le : encZ ((List.range j).map fun b => twoNetX b - bZ b).sum ≤ 8 * B * B + 1 := by
        have := henc_le ((List.range j).map fun b => twoNetX b - bZ b).sum; have := hsum_xb_le j (by omega)
        have : 2 * (4 * j * B) = 8 * (j * B) := by ring
        have : 8 * (B * B) = 8 * B * B := by ring
        omega
      have hax_le : encZ (aZ j) ≤ 4 * B + 1 := by have := henc_le (aZ j); omega
      have h2xj_le : encZ (twoNetX j) ≤ 4 * B + 1 := by have := henc_le (twoNetX j); omega
      have hbZj_le : encZ (bZ j) ≤ 4 * B + 1 := by have := henc_le (bZ j); omega
      have hnegb_le : encZNegNat (encZ (bZ j)) ≤ 4 * B + 1 := by
        rw [encZNegNat_eq_encZ, decZ_encZ]; have := henc_le (-(bZ j)); rw [Int.natAbs_neg] at this; omega
      obtain ⟨q1, hq1_eq, hq1_o, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s' 9 (encZ (aZ j))
      obtain ⟨q2, hq2_eq, hq2_o, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 7 (encZAddNat (encZ ((List.range j).map aZ).sum) (encZ (aZ j)))
      obtain ⟨q3, hq3_eq, hq3_o, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 9 (encZ (twoNetX j))
      obtain ⟨q4, hq4_eq, hq4_o, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 10 (encZ (bZ j))
      obtain ⟨q5, hq5_eq, hq5_o, hq5_m, hq5_s, hq5_u⟩ := exists_setReg q4 10 (encZNegNat (encZ (bZ j)))
      obtain ⟨q6, hq6_eq, hq6_o, hq6_m, hq6_s, hq6_u⟩ := exists_setReg q5 9 (encZAddNat (encZ (twoNetX j)) (encZNegNat (encZ (bZ j))))
      obtain ⟨q7, hq7_eq, hq7_o, hq7_m, hq7_s, hq7_u⟩ := exists_setReg q6 8 (encZAddNat (encZ ((List.range j).map fun b => twoNetX b - bZ b).sum) (encZAddNat (encZ (twoNetX j)) (encZNegNat (encZ (bZ j)))))
      have hN_def : N = Rz.N := rfl
      have hq2_r0 : q2.regs 0 = xs.length := (hq2_u 0 (ne_of_beq_false rfl)).trans ((hq1_u 0 (ne_of_beq_false rfl)).trans hr0s)
      have hq2_r2 : q2.regs 2 = N := (hq2_u 2 (ne_of_beq_false rfl)).trans ((hq1_u 2 (ne_of_beq_false rfl)).trans hr2s)
      have hq2_r5 : q2.regs 5 = j := (hq2_u 5 (ne_of_beq_false rfl)).trans ((hq1_u 5 (ne_of_beq_false rfl)).trans hr5s)
      have hq2_m' : q2.mem = st.mem := hq2_m.trans (hq1_m.trans hm)
      have hq3_r0 : q3.regs 0 = xs.length := (hq3_u 0 (ne_of_beq_false rfl)).trans hq2_r0
      have hq3_r2 : q3.regs 2 = N := (hq3_u 2 (ne_of_beq_false rfl)).trans hq2_r2
      have hq3_r5 : q3.regs 5 = j := (hq3_u 5 (ne_of_beq_false rfl)).trans hq2_r5
      have hq3_m' : q3.mem = st.mem := hq3_m.trans hq2_m'
      have h1 := imp_assign_step (dst := 9) (e := .load (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 5)))) (V := V) (M := M) hq1_eq
        (by simp only [RExpr.eval, hr0s, hr2s, hr5s, hm]; rw [show xs.length + 8 + (N + j) = xs.length + 8 + Rz.N + j by clear * - hN_def; omega, (hacc j hj).2.1])
        (by simp only [RExpr.maxVal, RExpr.eval, hr0s, hr2s, hr5s, hm]; rw [show xs.length + 8 + (N + j) = xs.length + 8 + Rz.N + j by clear * - hN_def; omega, (hacc j hj).2.1]; (repeat' apply max_le); all_goals (clear * - hV1 hB2_V hax_le hj hN_def; omega))
      have h2 : (encZAddBImp 7 9 7).Run q1 q2 50 V M := by
        rw [hq2_eq]; exact encZAddBImp_run (aReg := 7) (bReg := 9) (dst := 7) (s := q1) (a := encZ ((List.range j).map aZ).sum) (b := encZ (aZ j)) (V := V) (M := M)
          ((hq1_u 7 (ne_of_beq_false rfl)).trans hr7s) hq1_s (by clear * - hB2_V h4BB h7_le hax_le; omega)
      have h3 := imp_assign_step (dst := 9) (e := .load (.add (.add (.reg 0) (.const 8)) (.reg 5))) (V := V) (M := M) hq3_eq
        (by simp only [RExpr.eval, hq2_r0, hq2_r5, hq2_m']; exact (hacc j hj).1)
        (by simp only [RExpr.maxVal, RExpr.eval, hq2_r0, hq2_r5, hq2_m', (hacc j hj).1]; (repeat' apply max_le); all_goals (clear * - hV1 hB2_V h2xj_le hj hN_def; omega))
      have h4 := imp_assign_step (dst := 10) (e := .load (.add (.add (.reg 0) (.const 8)) (.add (.mul (.const 2) (.reg 2)) (.reg 5)))) (V := V) (M := M) hq4_eq
        (by simp only [RExpr.eval, hq3_r0, hq3_r2, hq3_r5, hq3_m']; rw [show xs.length + 8 + (2 * N + j) = xs.length + 8 + 2 * Rz.N + j by clear * - hN_def; omega, (hacc j hj).2.2])
        (by simp only [RExpr.maxVal, RExpr.eval, hq3_r0, hq3_r2, hq3_r5, hq3_m']; rw [show xs.length + 8 + (2 * N + j) = xs.length + 8 + 2 * Rz.N + j by clear * - hN_def; omega, (hacc j hj).2.2]; (repeat' apply max_le); all_goals (clear * - hV1 hB2_V hbZj_le hj hN_def; omega))
      have h5 : (encZNegBImp 10 10).Run q4 q5 20 V M := by
        rw [hq5_eq]; exact encZNegBImp_run (src := 10) (dst := 10) (s := q4) (e := encZ (bZ j)) (V := V) (M := M) hq4_s (by clear * - hB2_V hbZj_le; omega)
      have h6 : (encZAddBImp 9 10 9).Run q5 q6 50 V M := by
        rw [hq6_eq]; exact encZAddBImp_run (aReg := 9) (bReg := 10) (dst := 9) (s := q5) (a := encZ (twoNetX j)) (b := encZNegNat (encZ (bZ j))) (V := V) (M := M)
          ((hq5_u 9 (ne_of_beq_false rfl)).trans ((hq4_u 9 (ne_of_beq_false rfl)).trans hq3_s)) hq5_s (by clear * - hB2_V h2xj_le hnegb_le; omega)
      have hsub_eq : encZAddNat (encZ (twoNetX j)) (encZNegNat (encZ (bZ j))) = encZ (twoNetX j - bZ j) := by
        rw [encZAddNat_eq_encZ, encZNegNat_eq_encZ, decZ_encZ, decZ_encZ, decZ_encZ, sub_eq_add_neg]
      have hsub_le : encZ (twoNetX j - bZ j) ≤ 8 * B + 1 := by
        have h1 := henc_le (twoNetX j - bZ j); have h2 := Int.natAbs_sub_le (twoNetX j) (bZ j); clear * - h1 h2 h2x_b hbZ_b; omega
      have hq6_r8 : q6.regs 8 = encZ ((List.range j).map fun b => twoNetX b - bZ b).sum :=
        (hq6_u 8 (ne_of_beq_false rfl)).trans ((hq5_u 8 (ne_of_beq_false rfl)).trans ((hq4_u 8 (ne_of_beq_false rfl)).trans
        ((hq3_u 8 (ne_of_beq_false rfl)).trans ((hq2_u 8 (ne_of_beq_false rfl)).trans ((hq1_u 8 (ne_of_beq_false rfl)).trans hr8s)))))
      have h7 : (encZAddBImp 8 9 8).Run q6 q7 50 V M := by
        rw [hq7_eq]; exact encZAddBImp_run (aReg := 8) (bReg := 9) (dst := 8) (s := q6)
          (a := encZ ((List.range j).map fun b => twoNetX b - bZ b).sum) (b := encZAddNat (encZ (twoNetX j)) (encZNegNat (encZ (bZ j)))) (V := V) (M := M)
          hq6_r8 hq6_s (by rw [hsub_eq]; clear * - hB2_V h8BB h8_le hsub_le; omega)
      have hq7_unt : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → q7.regs r = s'.regs r := fun r h7' h8' h9' h10' =>
        (hq7_u r h8').trans ((hq6_u r h9').trans ((hq5_u r h10').trans ((hq4_u r h10').trans ((hq3_u r h9').trans ((hq2_u r h7').trans (hq1_u r h9'))))))
      have hq7_out : q7.out = st.out := hq7_o.trans (hq6_o.trans (hq5_o.trans (hq4_o.trans (hq3_o.trans (hq2_o.trans (hq1_o.trans ho))))))
      have hq7_mem : q7.mem = st.mem := hq7_m.trans (hq6_m.trans (hq5_m.trans (hq4_m.trans hq3_m')))
      refine ⟨q7, (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (BImp.Run.skip _ V M)))))))).mono (by clear * -; simp [RExpr.steps]) le_rfl le_rfl, ?_⟩
      refine ⟨hq7_out, hq7_mem,
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 5)]; exact (hq7_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr0s,
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 5)]; exact (hq7_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr2s,
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 5)]; exact (hq7_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr3s,
        by simp [ImpState.setReg],
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 5)]; exact (hq7_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr13s,
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (14 : Fin 16) ≠ 5)]; exact (hq7_unt 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr14s, ?_, ?_⟩
      · simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (7 : Fin 16) ≠ 5)]
        rw [(hq7_u 7 (ne_of_beq_false rfl)).trans ((hq6_u 7 (ne_of_beq_false rfl)).trans ((hq5_u 7 (ne_of_beq_false rfl)).trans ((hq4_u 7 (ne_of_beq_false rfl)).trans ((hq3_u 7 (ne_of_beq_false rfl)).trans hq2_s))))]
        rw [encZAddNat_eq_encZ, decZ_encZ, decZ_encZ, List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      · simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (8 : Fin 16) ≠ 5), hq7_s]
        rw [hsub_eq, encZAddNat_eq_encZ, decZ_encZ, decZ_encZ, List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton])
  -- Step 2: compute `cRatTot, cIrratTot, constShift, alpha', beta'`
  rcases hu1_inv with ⟨ho1, hm1, hr0_1, hr2_1, hr3_1, _, hr13_1, hr14_1, hr7_1, hr8_1⟩
  set sumAZ : ℤ := ((List.range N).map aZ).sum
  set sumXB : ℤ := ((List.range N).map fun b => twoNetX b - bZ b).sum
  have hNB_le : N * B ≤ B * B := Nat.mul_le_mul_right B hNB
  have hsumAZ_bd : sumAZ.natAbs ≤ 2 * B * B := by
    have := hsum_aZ_le N le_rfl
    have : 2 * N * B = 2 * (N * B) := by ring
    have : 2 * B * B = 2 * (B * B) := by ring
    omega
  have hsumXB_bd : sumXB.natAbs ≤ 4 * B * B := by
    have := hsum_xb_le N le_rfl
    have : 4 * N * B = 4 * (N * B) := by ring
    have : 4 * B * B = 4 * (B * B) := by ring
    omega
  have hcRat_bd : cRatTot.natAbs ≤ 160 * B + 1003 * B + 80 * B * B := by
    dsimp only [cRatTot]
    have h1 := Int.natAbs_sub_le (160 * Rz.constShift + cRat2) (40 * sumAZ)
    have h2 := Int.natAbs_add_le (160 * Rz.constShift) cRat2
    rw [Int.natAbs_mul, show (40 : ℤ).natAbs = 40 from rfl] at h1
    rw [Int.natAbs_mul, show (160 : ℤ).natAbs = 160 from rfl] at h2
    have : 40 * (2 * B * B) = 80 * B * B := by ring
    omega
  have hcIrrat_bd : cIrratTot.natAbs ≤ 11 * B + 8 * B * B := by
    dsimp only [cIrratTot]
    have h1 := Int.natAbs_add_le cIrrat2 (2 * sumXB)
    rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl] at h1
    have : 2 * (4 * B * B) = 8 * B * B := by ring
    omega
  have hB1_le : (B + 1) * (B + 1) ≤ (P + r3 + 1) * (B + 1) * (B + 1) := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hP_s2 : 5760 * P * N * s * s ≤ 10000 * (P + 1) * (B + 1) * (s + 1) * (s + 1) := by
    have h1 : P * N * s * s ≤ (P + 1) * (B + 1) * (s + 1) * (s + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
    rw [show 5760 * P * N * s * s = 5760 * (P * N * s * s) by ring,
        show 10000 * (P + 1) * (B + 1) * (s + 1) * (s + 1) = 10000 * ((P + 1) * (B + 1) * (s + 1) * (s + 1)) by ring]
    exact Nat.mul_le_mul (by decide) h1
  have hBB_le : B * B ≤ (B + 1) * (B + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hB_le_sq : B ≤ (B + 1) * (B + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have h3P_cr : 6 * P * cRatTot.natAbs ≤ 8000 * (P + r3 + 1) * (B + 1) * (B + 1) := by
    have hcr' : cRatTot.natAbs ≤ 1243 * ((B + 1) * (B + 1)) := by
      have : 160 * B + 1003 * B + 80 * B * B ≤ 1163 * ((B + 1) * (B + 1)) + 80 * ((B + 1) * (B + 1)) := by
        rw [show 80 * B * B = 80 * (B * B) by ring]; omega
      omega
    have h1 : 6 * P * cRatTot.natAbs ≤ 6 * P * (1243 * ((B + 1) * (B + 1))) := Nat.mul_le_mul_left _ hcr'
    have h2 : 6 * P * (1243 * ((B + 1) * (B + 1))) = 7458 * (P * ((B + 1) * (B + 1))) := by ring
    have h3 : P * ((B + 1) * (B + 1)) ≤ (P + r3 + 1) * ((B + 1) * (B + 1)) := Nat.mul_le_mul_right _ (by omega)
    have h4 : 8000 * (P + r3 + 1) * (B + 1) * (B + 1) = 8000 * ((P + r3 + 1) * ((B + 1) * (B + 1))) := by ring
    omega
  have h60r_ci : 120 * r3 * cIrratTot.natAbs ≤ 2400 * (P + r3 + 1) * (B + 1) * (B + 1) := by
    have hci' : cIrratTot.natAbs ≤ 19 * ((B + 1) * (B + 1)) := by
      rw [show 8 * B * B = 8 * (B * B) by ring] at hcIrrat_bd; omega
    have h1 : 120 * r3 * cIrratTot.natAbs ≤ 120 * r3 * (19 * ((B + 1) * (B + 1))) := Nat.mul_le_mul_left _ hci'
    have h2 : 120 * r3 * (19 * ((B + 1) * (B + 1))) = 2280 * (r3 * ((B + 1) * (B + 1))) := by ring
    have h3 : r3 * ((B + 1) * (B + 1)) ≤ (P + r3 + 1) * ((B + 1) * (B + 1)) := Nat.mul_le_mul_right _ (by omega)
    have h4 : 2400 * (P + r3 + 1) * (B + 1) * (B + 1) = 2400 * ((P + r3 + 1) * ((B + 1) * (B + 1))) := by ring
    omega
  have hP_cr_ci_sum : 5760 * P * N * s * s + 6 * P * cRatTot.natAbs + 120 * r3 * cIrratTot.natAbs + 20 ≤ V := by
    have h1 : 6 * P * cRatTot.natAbs ≤ 7500 * (P + r3 + 1) * (B + 1) * (B + 1) := by
      have hcr' : cRatTot.natAbs ≤ 1243 * ((B + 1) * (B + 1)) := by
        rw [show 80 * B * B = 80 * (B * B) by ring] at hcRat_bd; omega
      have h1a := Nat.mul_le_mul_left (6 * P) hcr'
      have h1b : 6 * P * (1243 * ((B + 1) * (B + 1))) = 7458 * (P * ((B + 1) * (B + 1))) := by ring
      have h1c : P * ((B + 1) * (B + 1)) ≤ (P + r3 + 1) * ((B + 1) * (B + 1)) := Nat.mul_le_mul_right _ (by omega)
      have h1d : 7500 * (P + r3 + 1) * (B + 1) * (B + 1) = 7500 * ((P + r3 + 1) * ((B + 1) * (B + 1))) := by ring
      exact le_trans h1a (by rw [h1b, h1d]; exact Nat.mul_le_mul (by decide) h1c)
    have h2 : 120 * r3 * cIrratTot.natAbs ≤ 2500 * (P + r3 + 1) * (B + 1) * (B + 1) := by
      have hci' : cIrratTot.natAbs ≤ 19 * ((B + 1) * (B + 1)) := by
        rw [show 8 * B * B = 8 * (B * B) by ring] at hcIrrat_bd; omega
      have h2a := Nat.mul_le_mul_left (120 * r3) hci'
      have h2b : 120 * r3 * (19 * ((B + 1) * (B + 1))) = 2280 * (r3 * ((B + 1) * (B + 1))) := by ring
      have h2c : r3 * ((B + 1) * (B + 1)) ≤ (P + r3 + 1) * ((B + 1) * (B + 1)) := Nat.mul_le_mul_right _ (by omega)
      have h2d : 2500 * (P + r3 + 1) * (B + 1) * (B + 1) = 2500 * ((P + r3 + 1) * ((B + 1) * (B + 1))) := by ring
      exact le_trans h2a (by rw [h2b, h2d]; exact Nat.mul_le_mul (by decide) h2c)
    have h75_25 : 7500 * (P + r3 + 1) * (B + 1) * (B + 1) + 2500 * (P + r3 + 1) * (B + 1) * (B + 1) = 10000 * (P + r3 + 1) * (B + 1) * (B + 1) := by ring
    omega
  have hsumAZ_V : encZ sumAZ ≤ 4 * B * B + 1 := by
    have := henc_le sumAZ
    have : 2 * (2 * B * B) = 4 * B * B := by ring
    omega
  have hsumXB_V : encZ sumXB ≤ 8 * B * B + 1 := by
    have := henc_le sumXB
    have : 2 * (4 * B * B) = 8 * B * B := by ring
    omega
  have h40AZ_V : 2 * (40 * (encZ sumAZ / 2)) + 4 ≤ V := by
    have hdiv : encZ sumAZ / 2 = sumAZ.natAbs := by rw [← decZ_natAbs, decZ_encZ]
    have h1 : 160 * B * B + 4 ≤ 160 * ((B + 1) * (B + 1)) + 4 := by
      rw [show 160 * B * B = 160 * (B * B) by ring]; omega
    have h2 : 160 * ((B + 1) * (B + 1)) ≤ 10000 * (P + r3 + 1) * (B + 1) * (B + 1) := by
      rw [show 10000 * (P + r3 + 1) * (B + 1) * (B + 1) = 10000 * ((P + r3 + 1) * (B + 1) * (B + 1)) by ring]
      exact Nat.mul_le_mul (by decide) hB1_le
    rw [hdiv]
    have : 2 * (40 * (2 * B * B)) = 160 * B * B := by ring
    omega
  have hcs_in_V : xs[2]?.getD 0 + 4 ≤ V := by
    have := hVx _ (List.getElem_mem (show 2 < xs.length by omega))
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; omega
  have ha_in_V : xs[3]?.getD 0 + 4 ≤ V := by
    have := hVx _ (List.getElem_mem (show 3 < xs.length by omega))
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; omega
  have hb_in_V : xs[4]?.getD 0 + 4 ≤ V := by
    have := hVx _ (List.getElem_mem (show 4 < xs.length by omega))
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; omega
  -- Evaluate the scalar header block cleanly step by step
  let v1 := encZ (40 * sumAZ)
  let v2 := encZ (-(40 * sumAZ))
  let v3 := encZ (160 * Rz.constShift)
  let v4 := encZ (160 * Rz.constShift - 40 * sumAZ)
  let v5 := encZ cRatTot
  let v6 := encZ (2 * sumXB)
  let v7 := encZ cIrratTot
  let v8 := encZ (((2880 * P * N * s * s : ℕ) : ℤ))
  let v9 := encZ (3 * (P : ℤ) * cRatTot)
  let v10 := encZ (((2880 * P * N * s * s : ℕ) : ℤ) + 3 * (P : ℤ) * cRatTot)
  let v11 := encZ (60 * (r3 : ℤ) * cIrratTot)
  let v12 := encZ constShift
  let v13 := encZ (((480 * P : ℕ) : ℤ) * Rz.alpha)
  let v14 := encZ alpha'
  let v15 := encZ (((480 * P : ℕ) : ℤ) * Rz.beta)
  let v16 := encZ beta'
  have hv1_eq : encZScaleNat 40 (encZ sumAZ) = v1 := by rw [encZScaleNat_eq_encZ, decZ_encZ]; rfl
  have hv2_eq : encZNegNat v1 = v2 := by rw [encZNegNat_eq_encZ]; dsimp only [v1, v2]; rw [decZ_encZ]
  have hv3_eq : encZScaleNat 160 (xs[2]?.getD 0) = v3 := by rw [encZScaleNat_eq_encZ, ← hcs_eq]; rfl
  have hv4_eq : encZAddNat v2 v3 = v4 := by rw [encZAddNat_eq_encZ]; dsimp only [v2, v3, v4]; rw [decZ_encZ, decZ_encZ]; congr 1; ring
  have hv5_eq : encZAddNat v4 (encZ cRat2) = v5 := by rw [encZAddNat_eq_encZ]; dsimp only [v4, v5, cRatTot]; rw [decZ_encZ, decZ_encZ]; congr 1; ring
  have hv6_eq : encZScaleNat 2 (encZ sumXB) = v6 := by rw [encZScaleNat_eq_encZ, decZ_encZ]; rfl
  have hv7_eq : encZAddNat v6 (encZ cIrrat2) = v7 := by rw [encZAddNat_eq_encZ]; dsimp only [v6, v7, cIrratTot]; rw [decZ_encZ, decZ_encZ]; congr 1; ring
  have hv8_eq : 2 * (2880 * P * N * s * s) = v8 := (encZ_ofNat _).symm
  have hv9_eq : encZScaleNat (3 * P) v5 = v9 := by rw [encZScaleNat_eq_encZ]; dsimp only [v5, v9]; rw [decZ_encZ]; push_cast; rfl
  have hv10_eq : encZAddNat v8 v9 = v10 := by rw [encZAddNat_eq_encZ]; dsimp only [v8, v9, v10]; rw [decZ_encZ, decZ_encZ]
  have hv11_eq : encZScaleNat (60 * r3) v7 = v11 := by rw [encZScaleNat_eq_encZ]; dsimp only [v7, v11]; rw [decZ_encZ]; push_cast; rfl
  have hv12_eq : encZAddNat v10 v11 = v12 := by rw [encZAddNat_eq_encZ]; dsimp only [v10, v11, v12, constShift]; rw [decZ_encZ, decZ_encZ]
  have hv13_eq : encZScaleNat (480 * P) (xs[3]?.getD 0) = v13 := by rw [encZScaleNat_eq_encZ, ← ha_eq]
  have hv14_eq : encZAddNat v13 (480 * P) = v14 := by
    rw [encZAddNat_eq_encZ, show 480 * P = encZ ((240 * P : ℕ) : ℤ) from by rw [encZ_ofNat]; ring]
    dsimp only [v13, v14, alpha']; rw [decZ_encZ, decZ_encZ]
  have hv15_eq : encZScaleNat (480 * P) (xs[4]?.getD 0) = v15 := by rw [encZScaleNat_eq_encZ, ← hb_eq]
  have hv16_eq : encZAddNat v15 (encZNegNat (480 * P)) = v16 := by
    rw [encZAddNat_eq_encZ, encZNegNat_eq_encZ, show 480 * P = encZ ((240 * P : ℕ) : ℤ) from by rw [encZ_ofNat]; ring]
    dsimp only [v15, v16, beta']; rw [decZ_encZ, decZ_encZ, decZ_encZ, sub_eq_add_neg]
  -- Bounds for each intermediate value `v1..v16`
  have h160cs_bd : (160 * Rz.constShift).natAbs ≤ 160 * B := by
    rw [Int.natAbs_mul, show (160 : ℤ).natAbs = 160 from rfl]; omega
  have hv2_bd : v2 ≤ 160 * B * B + 1 := by
    have := henc_le (-(40 * sumAZ)); rw [Int.natAbs_neg, Int.natAbs_mul, show (40 : ℤ).natAbs = 40 from rfl] at this
    have : 2 * (40 * (2 * B * B)) = 160 * B * B := by ring
    omega
  have hv3_bd : v3 ≤ 320 * B + 1 := by have := henc_le (160 * Rz.constShift); omega
  have hv4_bd : v4 ≤ 320 * B + 160 * B * B + 1 := by
    have := henc_le (160 * Rz.constShift - 40 * sumAZ)
    have hsub := Int.natAbs_sub_le (160 * Rz.constShift) (40 * sumAZ)
    rw [Int.natAbs_mul, Int.natAbs_mul, show (160 : ℤ).natAbs = 160 from rfl, show (40 : ℤ).natAbs = 40 from rfl] at hsub
    have : 2 * (40 * (2 * B * B)) = 160 * B * B := by ring
    omega
  have hv5_bd : v5 ≤ 2 * cRatTot.natAbs + 1 := henc_le cRatTot
  have hv6_bd : v6 ≤ 16 * B * B + 1 := by
    have := henc_le (2 * sumXB); rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl] at this
    have : 2 * (2 * (4 * B * B)) = 16 * B * B := by ring
    omega
  have hv7_bd : v7 ≤ 2 * cIrratTot.natAbs + 1 := henc_le cIrratTot
  have hv9_bd : v9 ≤ 6 * P * cRatTot.natAbs + 1 := by
    have := henc_le (3 * (P : ℤ) * cRatTot)
    rw [Int.natAbs_mul, Int.natAbs_mul, show (3 : ℤ).natAbs = 3 from rfl, Int.natAbs_natCast] at this
    have : 2 * (3 * P * cRatTot.natAbs) = 6 * P * cRatTot.natAbs := by ring
    omega
  have hv10_bd : v10 ≤ 5760 * P * N * s * s + 6 * P * cRatTot.natAbs + 1 := by
    have := henc_le (((2880 * P * N * s * s : ℕ) : ℤ) + 3 * (P : ℤ) * cRatTot)
    have hadd := Int.natAbs_add_le (((2880 * P * N * s * s : ℕ) : ℤ)) (3 * (P : ℤ) * cRatTot)
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul, show (3 : ℤ).natAbs = 3 from rfl, Int.natAbs_natCast] at hadd
    have : 2 * (2880 * P * N * s * s) = 5760 * P * N * s * s := by ring
    have : 2 * (3 * P * cRatTot.natAbs) = 6 * P * cRatTot.natAbs := by ring
    omega
  have hv11_bd : v11 ≤ 120 * r3 * cIrratTot.natAbs + 1 := by
    have := henc_le (60 * (r3 : ℤ) * cIrratTot)
    rw [Int.natAbs_mul, Int.natAbs_mul, show (60 : ℤ).natAbs = 60 from rfl, Int.natAbs_natCast] at this
    have : 2 * (60 * r3 * cIrratTot.natAbs) = 120 * r3 * cIrratTot.natAbs := by ring
    omega
  have hv12_bd : v12 ≤ 5760 * P * N * s * s + 6 * P * cRatTot.natAbs + 120 * r3 * cIrratTot.natAbs + 1 := by
    dsimp only [v12, constShift]
    have := henc_le (((2880 * P * N * s * s : ℕ) : ℤ) + 3 * (P : ℤ) * cRatTot + 60 * (r3 : ℤ) * cIrratTot)
    have h1 := Int.natAbs_add_le (((2880 * P * N * s * s : ℕ) : ℤ) + 3 * (P : ℤ) * cRatTot) (60 * (r3 : ℤ) * cIrratTot)
    have h2 := Int.natAbs_add_le (((2880 * P * N * s * s : ℕ) : ℤ)) (3 * (P : ℤ) * cRatTot)
    rw [Int.natAbs_mul, Int.natAbs_mul, show (60 : ℤ).natAbs = 60 from rfl, Int.natAbs_natCast] at h1
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_mul, show (3 : ℤ).natAbs = 3 from rfl, Int.natAbs_natCast] at h2
    have : 2 * (2880 * P * N * s * s) = 5760 * P * N * s * s := by ring
    have : 2 * (3 * P * cRatTot.natAbs) = 6 * P * cRatTot.natAbs := by ring
    have : 2 * (60 * r3 * cIrratTot.natAbs) = 120 * r3 * cIrratTot.natAbs := by ring
    omega
  have hv13_bd : v13 ≤ 960 * P * Rz.alpha.natAbs + 1 := by
    have := henc_le (((480 * P : ℕ) : ℤ) * Rz.alpha); rw [Int.natAbs_mul, Int.natAbs_natCast] at this
    have : 2 * (480 * P * Rz.alpha.natAbs) = 960 * P * Rz.alpha.natAbs := by ring
    omega
  have hv14_bd : v14 ≤ 960 * P * Rz.alpha.natAbs + 480 * P + 1 := by
    dsimp only [v14, alpha']
    have := henc_le (((480 * P : ℕ) : ℤ) * Rz.alpha + ((240 * P : ℕ) : ℤ))
    have h1 := Int.natAbs_add_le (((480 * P : ℕ) : ℤ) * Rz.alpha) ((240 * P : ℕ) : ℤ)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
    have : 2 * (480 * P * Rz.alpha.natAbs) = 960 * P * Rz.alpha.natAbs := by ring
    have : 2 * (240 * P) = 480 * P := by ring
    omega
  have hv15_bd : v15 ≤ 960 * P * Rz.beta.natAbs + 1 := by
    have := henc_le (((480 * P : ℕ) : ℤ) * Rz.beta); rw [Int.natAbs_mul, Int.natAbs_natCast] at this
    have : 2 * (480 * P * Rz.beta.natAbs) = 960 * P * Rz.beta.natAbs := by ring
    omega
  have hv16_bd : v16 ≤ 960 * P * Rz.beta.natAbs + 480 * P + 1 := by
    dsimp only [v16, beta']
    have := henc_le (((480 * P : ℕ) : ℤ) * Rz.beta - ((240 * P : ℕ) : ℤ))
    have h1 := Int.natAbs_sub_le (((480 * P : ℕ) : ℤ) * Rz.beta) ((240 * P : ℕ) : ℤ)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
    have : 2 * (480 * P * Rz.beta.natAbs) = 960 * P * Rz.beta.natAbs := by ring
    have : 2 * (240 * P) = 480 * P := by ring
    omega
  have hP_alpha_V : 960 * P * Rz.alpha.natAbs + 960 * P + 10 ≤ V := by
    have h1 : P * Rz.alpha.natAbs + P ≤ (P + 1) * (Rz.alpha.natAbs + Rz.beta.natAbs + 1) := by
      calc P * Rz.alpha.natAbs + P = P * (Rz.alpha.natAbs + 1) := by ring
        _ ≤ (P + 1) * (Rz.alpha.natAbs + Rz.beta.natAbs + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 960 * (P * Rz.alpha.natAbs + P) ≤ 1000 * ((P + 1) * (Rz.alpha.natAbs + Rz.beta.natAbs + 1)) :=
      Nat.mul_le_mul (by decide) h1
    have h3 : 960 * (P * Rz.alpha.natAbs + P) = 960 * P * Rz.alpha.natAbs + 960 * P := by ring
    have h4 : 1000 * ((P + 1) * (Rz.alpha.natAbs + Rz.beta.natAbs + 1)) = 1000 * (P + 1) * (Rz.alpha.natAbs + Rz.beta.natAbs + 1) := by ring
    omega
  have hP_beta_V : 960 * P * Rz.beta.natAbs + 960 * P + 10 ≤ V := by
    have h1 : P * Rz.beta.natAbs + P ≤ (P + 1) * (Rz.alpha.natAbs + Rz.beta.natAbs + 1) := by
      calc P * Rz.beta.natAbs + P = P * (Rz.beta.natAbs + 1) := by ring
        _ ≤ (P + 1) * (Rz.alpha.natAbs + Rz.beta.natAbs + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 960 * (P * Rz.beta.natAbs + P) ≤ 1000 * ((P + 1) * (Rz.alpha.natAbs + Rz.beta.natAbs + 1)) :=
      Nat.mul_le_mul (by decide) h1
    have h3 : 960 * (P * Rz.beta.natAbs + P) = 960 * P * Rz.beta.natAbs + 960 * P := by ring
    have h4 : 1000 * ((P + 1) * (Rz.alpha.natAbs + Rz.beta.natAbs + 1)) = 1000 * (P + 1) * (Rz.alpha.natAbs + Rz.beta.natAbs + 1) := by ring
    omega
  have hP_s_V : P ≤ V ∧ s ≤ V ∧ 2880 * P ≤ V ∧ 2880 * P * N ≤ V ∧ 2880 * P * N * s ≤ V ∧
      2880 * P * N * s * s ≤ V ∧ 480 * P + 4 ≤ V ∧ 60 * r3 ≤ V := by
    have hM1 : (P + 1) * (B + 1) * (s + 1) * (s + 1) ≥ P := by
      calc P ≤ (P + 1) * 1 * 1 * 1 := by omega
        _ ≤ (P + 1) * (B + 1) * (s + 1) * (s + 1) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)) (by omega)
    have hM2 : (P + 1) * (B + 1) * (s + 1) * (s + 1) ≥ s := by
      calc s ≤ 1 * 1 * (s + 1) * 1 := by omega
        _ ≤ (P + 1) * (B + 1) * (s + 1) * (s + 1) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl) (by omega)
    have hM3 : (P + 1) * (B + 1) * (s + 1) * (s + 1) ≥ P * N := by
      calc P * N ≤ (P + 1) * (B + 1) * 1 * 1 := by rw [mul_one, mul_one]; exact Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (P + 1) * (B + 1) * (s + 1) * (s + 1) := Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)
    have hM4 : (P + 1) * (B + 1) * (s + 1) * (s + 1) ≥ P * N * s := by
      calc P * N * s ≤ (P + 1) * (B + 1) * (s + 1) * 1 := by rw [mul_one]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        _ ≤ (P + 1) * (B + 1) * (s + 1) * (s + 1) := Nat.mul_le_mul le_rfl (by omega)
    have hM5 : (P + 1) * (B + 1) * (s + 1) * (s + 1) ≥ P * N * s * s :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
    have hM6 : (P + r3 + 1) * (B + 1) * (B + 1) ≥ r3 := by
      calc r3 ≤ (P + r3 + 1) * 1 * 1 := by omega
        _ ≤ (P + r3 + 1) * (B + 1) * (B + 1) := Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)
    have hV1a : 10000 * ((P + 1) * (B + 1) * (s + 1) * (s + 1)) + 10000 * ((P + r3 + 1) * (B + 1) * (B + 1)) + 100 ≤ V := by
      have : 10000 * ((P + 1) * (B + 1) * (s + 1) * (s + 1)) = 10000 * (P + 1) * (B + 1) * (s + 1) * (s + 1) := by ring
      have : 10000 * ((P + r3 + 1) * (B + 1) * (B + 1)) = 10000 * (P + r3 + 1) * (B + 1) * (B + 1) := by ring
      omega
    have h2880PN : 2880 * P * N = 2880 * (P * N) := by ring
    have h2880PNs : 2880 * P * N * s = 2880 * (P * N * s) := by ring
    have h2880PNss : 2880 * P * N * s * s = 2880 * (P * N * s * s) := by ring
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  -- Execute the scalar sequence on `u1` via opaque states (`exists_setReg`, O(1) kernel size!)
  obtain ⟨c1, hc1_eq, hc1_o, hc1_m, hc1_s, hc1_u⟩ := exists_setReg u1 7 v1
  obtain ⟨c2, hc2_eq, hc2_o, hc2_m, hc2_s, hc2_u⟩ := exists_setReg c1 7 v2
  obtain ⟨c3, hc3_eq, hc3_o, hc3_m, hc3_s, hc3_u⟩ := exists_setReg c2 12 (xs[2]?.getD 0)
  obtain ⟨c4, hc4_eq, hc4_o, hc4_m, hc4_s, hc4_u⟩ := exists_setReg c3 12 v3
  obtain ⟨c5, hc5_eq, hc5_o, hc5_m, hc5_s, hc5_u⟩ := exists_setReg c4 7 v4
  obtain ⟨c6, hc6_eq, hc6_o, hc6_m, hc6_s, hc6_u⟩ := exists_setReg c5 12 (encZ cRat2)
  obtain ⟨c7, hc7_eq, hc7_o, hc7_m, hc7_s, hc7_u⟩ := exists_setReg c6 7 v5
  obtain ⟨c8, hc8_eq, hc8_o, hc8_m, hc8_s, hc8_u⟩ := exists_setReg c7 8 v6
  obtain ⟨c9, hc9_eq, hc9_o, hc9_m, hc9_s, hc9_u⟩ := exists_setReg c8 12 (encZ cIrrat2)
  obtain ⟨c10, hc10_eq, hc10_o, hc10_m, hc10_s, hc10_u⟩ := exists_setReg c9 8 v7
  obtain ⟨c11, hc11_eq, hc11_o, hc11_m, hc11_s, hc11_u⟩ := exists_setReg c10 1 P
  obtain ⟨c12, hc12_eq, hc12_o, hc12_m, hc12_s, hc12_u⟩ := exists_setReg c11 12 s
  obtain ⟨c13, hc13_eq, hc13_o, hc13_m, hc13_s, hc13_u⟩ := exists_setReg c12 9 (2880 * P)
  obtain ⟨c14, hc14_eq, hc14_o, hc14_m, hc14_s, hc14_u⟩ := exists_setReg c13 9 (2880 * P * N)
  obtain ⟨c15, hc15_eq, hc15_o, hc15_m, hc15_s, hc15_u⟩ := exists_setReg c14 9 (2880 * P * N * s)
  obtain ⟨c16, hc16_eq, hc16_o, hc16_m, hc16_s, hc16_u⟩ := exists_setReg c15 9 (2880 * P * N * s * s)
  obtain ⟨c17, hc17_eq, hc17_o, hc17_m, hc17_s, hc17_u⟩ := exists_setReg c16 9 v8
  obtain ⟨c18, hc18_eq, hc18_o, hc18_m, hc18_s, hc18_u⟩ := exists_setReg c17 15 (3 * P)
  obtain ⟨c19, hc19_eq, hc19_o, hc19_m, hc19_s, hc19_u⟩ := exists_setReg c18 7 v9
  obtain ⟨c20, hc20_eq, hc20_o, hc20_m, hc20_s, hc20_u⟩ := exists_setReg c19 9 v10
  obtain ⟨c21, hc21_eq, hc21_o, hc21_m, hc21_s, hc21_u⟩ := exists_setReg c20 15 (60 * r3)
  obtain ⟨c22, hc22_eq, hc22_o, hc22_m, hc22_s, hc22_u⟩ := exists_setReg c21 8 v11
  obtain ⟨c23, hc23_eq, hc23_o, hc23_m, hc23_s, hc23_u⟩ := exists_setReg c22 9 v12
  obtain ⟨c24, hc24_eq, hc24_o, hc24_m, hc24_s, hc24_u⟩ := exists_setReg c23 15 (480 * P)
  obtain ⟨c25, hc25_eq, hc25_o, hc25_m, hc25_s, hc25_u⟩ := exists_setReg c24 10 (xs[3]?.getD 0)
  obtain ⟨c26, hc26_eq, hc26_o, hc26_m, hc26_s, hc26_u⟩ := exists_setReg c25 10 v13
  obtain ⟨c27, hc27_eq, hc27_o, hc27_m, hc27_s, hc27_u⟩ := exists_setReg c26 12 (480 * P)
  obtain ⟨c28, hc28_eq, hc28_o, hc28_m, hc28_s, hc28_u⟩ := exists_setReg c27 10 v14
  obtain ⟨c29, hc29_eq, hc29_o, hc29_m, hc29_s, hc29_u⟩ := exists_setReg c28 11 (xs[4]?.getD 0)
  obtain ⟨c30, hc30_eq, hc30_o, hc30_m, hc30_s, hc30_u⟩ := exists_setReg c29 11 v15
  obtain ⟨c31, hc31_eq, hc31_o, hc31_m, hc31_s, hc31_u⟩ := exists_setReg c30 12 (encZNegNat (480 * P))
  obtain ⟨c32, hc32_eq, hc32_o, hc32_m, hc32_s, hc32_u⟩ := exists_setReg c31 11 v16
  have hcmem : c2.mem = st.mem ∧ c5.mem = st.mem ∧ c8.mem = st.mem ∧ c10.mem = st.mem ∧ c11.mem = st.mem ∧
      c20.mem = st.mem ∧ c24.mem = st.mem ∧ c28.mem = st.mem ∧ c32.mem = st.mem := by
    have m2 : c2.mem = st.mem := hc2_m.trans (hc1_m.trans hm1)
    have m5 : c5.mem = st.mem := hc5_m.trans (hc4_m.trans (hc3_m.trans m2))
    have m8 : c8.mem = st.mem := hc8_m.trans (hc7_m.trans (hc6_m.trans m5))
    have m10 : c10.mem = st.mem := hc10_m.trans (hc9_m.trans m8)
    have m11 : c11.mem = st.mem := hc11_m.trans m10
    have m20 : c20.mem = st.mem := hc20_m.trans (hc19_m.trans (hc18_m.trans (hc17_m.trans (hc16_m.trans (hc15_m.trans (hc14_m.trans (hc13_m.trans (hc12_m.trans m11))))))))
    have m24 : c24.mem = st.mem := hc24_m.trans (hc23_m.trans (hc22_m.trans (hc21_m.trans m20)))
    have m28 : c28.mem = st.mem := hc28_m.trans (hc27_m.trans (hc26_m.trans (hc25_m.trans m24)))
    have m32 : c32.mem = st.mem := hc32_m.trans (hc31_m.trans (hc30_m.trans (hc29_m.trans m28)))
    exact ⟨m2, m5, m8, m10, m11, m20, m24, m28, m32⟩
  have hc32_out : c32.out = st.out :=
    hc32_o.trans (hc31_o.trans (hc30_o.trans (hc29_o.trans (hc28_o.trans (hc27_o.trans (hc26_o.trans (hc25_o.trans
    (hc24_o.trans (hc23_o.trans (hc22_o.trans (hc21_o.trans (hc20_o.trans (hc19_o.trans (hc18_o.trans (hc17_o.trans
    (hc16_o.trans (hc15_o.trans (hc14_o.trans (hc13_o.trans (hc12_o.trans (hc11_o.trans (hc10_o.trans (hc9_o.trans
    (hc8_o.trans (hc7_o.trans (hc6_o.trans (hc5_o.trans (hc4_o.trans (hc3_o.trans (hc2_o.trans (hc1_o.trans ho1)))))))))))))))))))))))))))))))
  have hck_unt : ∀ r : Fin 16, r ≠ 1 → r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 15 →
      c5.regs r = u1.regs r ∧ c8.regs r = u1.regs r ∧ c10.regs r = u1.regs r ∧ c11.regs r = u1.regs r ∧
      c13.regs r = u1.regs r ∧ c20.regs r = u1.regs r ∧ c32.regs r = u1.regs r := by
    intro r h1 h7 h8 h9 h10 h11 h12 h15
    have s1 : c1.regs r = u1.regs r := hc1_u r h7
    have s2 : c2.regs r = u1.regs r := (hc2_u r h7).trans s1
    have s3 : c3.regs r = u1.regs r := (hc3_u r h12).trans s2
    have s4 : c4.regs r = u1.regs r := (hc4_u r h12).trans s3
    have s5 : c5.regs r = u1.regs r := (hc5_u r h7).trans s4
    have s6 : c6.regs r = u1.regs r := (hc6_u r h12).trans s5
    have s7 : c7.regs r = u1.regs r := (hc7_u r h7).trans s6
    have s8 : c8.regs r = u1.regs r := (hc8_u r h8).trans s7
    have s9 : c9.regs r = u1.regs r := (hc9_u r h12).trans s8
    have s10 : c10.regs r = u1.regs r := (hc10_u r h8).trans s9
    have s11 : c11.regs r = u1.regs r := (hc11_u r h1).trans s10
    have s12 : c12.regs r = u1.regs r := (hc12_u r h12).trans s11
    have s13 : c13.regs r = u1.regs r := (hc13_u r h9).trans s12
    have s14 : c14.regs r = u1.regs r := (hc14_u r h9).trans s13
    have s15 : c15.regs r = u1.regs r := (hc15_u r h9).trans s14
    have s16 : c16.regs r = u1.regs r := (hc16_u r h9).trans s15
    have s17 : c17.regs r = u1.regs r := (hc17_u r h9).trans s16
    have s18 : c18.regs r = u1.regs r := (hc18_u r h15).trans s17
    have s19 : c19.regs r = u1.regs r := (hc19_u r h7).trans s18
    have s20 : c20.regs r = u1.regs r := (hc20_u r h9).trans s19
    have s21 : c21.regs r = u1.regs r := (hc21_u r h15).trans s20
    have s22 : c22.regs r = u1.regs r := (hc22_u r h8).trans s21
    have s23 : c23.regs r = u1.regs r := (hc23_u r h9).trans s22
    have s24 : c24.regs r = u1.regs r := (hc24_u r h15).trans s23
    have s25 : c25.regs r = u1.regs r := (hc25_u r h10).trans s24
    have s26 : c26.regs r = u1.regs r := (hc26_u r h10).trans s25
    have s27 : c27.regs r = u1.regs r := (hc27_u r h12).trans s26
    have s28 : c28.regs r = u1.regs r := (hc28_u r h10).trans s27
    have s29 : c29.regs r = u1.regs r := (hc29_u r h11).trans s28
    have s30 : c30.regs r = u1.regs r := (hc30_u r h11).trans s29
    have s31 : c31.regs r = u1.regs r := (hc31_u r h12).trans s30
    have s32 : c32.regs r = u1.regs r := (hc32_u r h11).trans s31
    exact ⟨s5, s8, s10, s11, s13, s20, s32⟩
  have h0u := hck_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
  have h2u := hck_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
  have h3u := hck_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
  have h13u := hck_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
  have h14u := hck_unt 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
  have hc12_r1 : c12.regs 1 = P := (hc12_u 1 (ne_of_beq_false rfl)).trans hc11_s
  have hc17_r1 : c17.regs 1 = P :=
    (hc17_u 1 (ne_of_beq_false rfl)).trans ((hc16_u 1 (ne_of_beq_false rfl)).trans ((hc15_u 1 (ne_of_beq_false rfl)).trans
    ((hc14_u 1 (ne_of_beq_false rfl)).trans ((hc13_u 1 (ne_of_beq_false rfl)).trans hc12_r1))))
  have hc23_r1 : c23.regs 1 = P :=
    (hc23_u 1 (ne_of_beq_false rfl)).trans ((hc22_u 1 (ne_of_beq_false rfl)).trans ((hc21_u 1 (ne_of_beq_false rfl)).trans
    ((hc20_u 1 (ne_of_beq_false rfl)).trans ((hc19_u 1 (ne_of_beq_false rfl)).trans ((hc18_u 1 (ne_of_beq_false rfl)).trans hc17_r1)))))
  have hc26_r1 : c26.regs 1 = P :=
    (hc26_u 1 (ne_of_beq_false rfl)).trans ((hc25_u 1 (ne_of_beq_false rfl)).trans ((hc24_u 1 (ne_of_beq_false rfl)).trans hc23_r1))
  have hc18_r7 : c18.regs 7 = v5 :=
    (hc18_u 7 (ne_of_beq_false rfl)).trans ((hc17_u 7 (ne_of_beq_false rfl)).trans ((hc16_u 7 (ne_of_beq_false rfl)).trans
    ((hc15_u 7 (ne_of_beq_false rfl)).trans ((hc14_u 7 (ne_of_beq_false rfl)).trans ((hc13_u 7 (ne_of_beq_false rfl)).trans
    ((hc12_u 7 (ne_of_beq_false rfl)).trans ((hc11_u 7 (ne_of_beq_false rfl)).trans ((hc10_u 7 (ne_of_beq_false rfl)).trans
    ((hc9_u 7 (ne_of_beq_false rfl)).trans ((hc8_u 7 (ne_of_beq_false rfl)).trans hc7_s))))))))))
  have hc21_r8 : c21.regs 8 = v7 :=
    (hc21_u 8 (ne_of_beq_false rfl)).trans ((hc20_u 8 (ne_of_beq_false rfl)).trans ((hc19_u 8 (ne_of_beq_false rfl)).trans
    ((hc18_u 8 (ne_of_beq_false rfl)).trans ((hc17_u 8 (ne_of_beq_false rfl)).trans ((hc16_u 8 (ne_of_beq_false rfl)).trans
    ((hc15_u 8 (ne_of_beq_false rfl)).trans ((hc14_u 8 (ne_of_beq_false rfl)).trans ((hc13_u 8 (ne_of_beq_false rfl)).trans
    ((hc12_u 8 (ne_of_beq_false rfl)).trans ((hc11_u 8 (ne_of_beq_false rfl)).trans hc10_s))))))))))
  have hc7_r8 : c7.regs 8 = encZ sumXB :=
    (hc7_u 8 (ne_of_beq_false rfl)).trans ((hc6_u 8 (ne_of_beq_false rfl)).trans ((hc5_u 8 (ne_of_beq_false rfl)).trans
    ((hc4_u 8 (ne_of_beq_false rfl)).trans ((hc3_u 8 (ne_of_beq_false rfl)).trans ((hc2_u 8 (ne_of_beq_false rfl)).trans
    ((hc1_u 8 (ne_of_beq_false rfl)).trans hr8_1))))))
  have hc29_r15 : c29.regs 15 = 480 * P :=
    (hc29_u 15 (ne_of_beq_false rfl)).trans ((hc28_u 15 (ne_of_beq_false rfl)).trans ((hc27_u 15 (ne_of_beq_false rfl)).trans
    ((hc26_u 15 (ne_of_beq_false rfl)).trans ((hc25_u 15 (ne_of_beq_false rfl)).trans hc24_s))))
  have hc30_r12 : c30.regs 12 = 480 * P :=
    (hc30_u 12 (ne_of_beq_false rfl)).trans ((hc29_u 12 (ne_of_beq_false rfl)).trans ((hc28_u 12 (ne_of_beq_false rfl)).trans hc27_s))
  have hN_def : N = Rz.N := rfl
  have hB1_V : 2500 * ((B + 1) * (B + 1)) + 100 ≤ V := by
    have h2 : 2500 * ((B + 1) * (B + 1)) ≤ 10000 * (P + r3 + 1) * (B + 1) * (B + 1) := by
      rw [show 10000 * (P + r3 + 1) * (B + 1) * (B + 1) = 10000 * ((P + r3 + 1) * (B + 1) * (B + 1)) by ring]
      exact Nat.mul_le_mul (by decide) hB1_le
    clear * - h2 hV1; omega
  have hBB_V : 160 * B * B + 2340 * B + 2500 ≤ V := by
    have h160 : 160 * B * B = 160 * (B * B) := by ring
    have h1 : 1 ≤ (B + 1) * (B + 1) := Nat.mul_pos (Nat.succ_pos B) (Nat.succ_pos B)
    have h2 : 160 * (B * B) + 2340 * B + 2500 ≤ 5000 * ((B + 1) * (B + 1)) := by
      have hsq : (B + 1) * (B + 1) = B * B + 2 * B + 1 := by ring
      clear * - hsq; omega
    have h3 : 5000 * ((B + 1) * (B + 1)) ≤ 10000 * (P + r3 + 1) * (B + 1) * (B + 1) := by
      rw [show 10000 * (P + r3 + 1) * (B + 1) * (B + 1) = 10000 * ((P + r3 + 1) * (B + 1) * (B + 1)) by ring]
      exact Nat.mul_le_mul (by decide) hB1_le
    clear * - h160 h2 h3 hV1; omega
  have hcr2_le : encZ cRat2 ≤ 2006 * B + 1 := by have h := henc_le cRat2; clear * - h hcr_bd; omega
  have hci2_le : encZ cIrrat2 ≤ 22 * B + 1 := by have h := henc_le cIrrat2; clear * - h hci_bd; omega
  have h16BB_eq : 16 * B * B = 16 * (B * B) := by ring
  have hc1 : (encZScaleConstBImp 40 7 7).Run u1 c1 30 V M := by
    rw [hc1_eq, ← hv1_eq]
    exact encZScaleConstBImp_run hr7_1 (by clear * - h40AZ_V hB2_V h4BB hsumAZ_V; omega)
  have hc2 : (encZNegBImp 7 7).Run c1 c2 20 V M := by
    rw [hc2_eq, ← hv2_eq]
    have hv1_bd : v1 ≤ 160 * B * B + 1 := by
      have h := henc_le (40 * sumAZ); rw [Int.natAbs_mul, show (40 : ℤ).natAbs = 40 from rfl] at h
      have hm : 2 * (40 * (2 * B * B)) = 160 * B * B := by ring
      clear * - h hm hsumAZ_bd; omega
    exact encZNegBImp_run hc1_s (by clear * - hv1_bd hBB_V; omega)
  have hc3 := imp_assign_step (dst := 12) (e := .load (.const 2)) (V := V) (M := M) hc3_eq
    (by simp only [RExpr.eval, hcmem.1, hmem_getD 2 (by clear * - hlen_ge; omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hcmem.1, hmem_getD 2 (by clear * - hlen_ge; omega)]; (repeat' apply max_le); all_goals (clear * - hcs_in_V hV1; omega))
  have hc4 : (encZScaleConstBImp 160 12 12).Run c3 c4 30 V M := by
    rw [hc4_eq, ← hv3_eq]
    have hdiv : (xs[2]?.getD 0) / 2 = Rz.constShift.natAbs := by rw [← decZ_natAbs, ← hcs_eq]
    have hx2_le : xs[2]?.getD 0 ≤ 2 * B + 1 := by clear * - hdiv hcs_bd; omega
    exact encZScaleConstBImp_run hc3_s (by rw [hdiv]; clear * - hcs_bd hx2_le hBB_V; omega)
  have hc5 : (encZAddBImp 7 12 7).Run c4 c5 50 V M := by
    rw [hc5_eq, ← hv4_eq]
    exact encZAddBImp_run ((hc4_u 7 (ne_of_beq_false rfl)).trans ((hc3_u 7 (ne_of_beq_false rfl)).trans hc2_s))
      hc4_s (by clear * - hv2_bd hv3_bd hBB_V; omega)
  have hc6 := imp_assign_step (dst := 12) (e := .load (.add (.reg 0) (.const 6))) (V := V) (M := M) hc6_eq
    (by simp only [RExpr.eval, h0u.1, hr0_1, hcmem.2.1, hm_cr])
    (by simp only [RExpr.maxVal, RExpr.eval, h0u.1, hr0_1, hcmem.2.1, hm_cr]; (repeat' apply max_le); all_goals (clear * - hcr2_le hBB_V hV1; omega))
  have hc7 : (encZAddBImp 7 12 7).Run c6 c7 50 V M := by
    rw [hc7_eq, ← hv5_eq]
    exact encZAddBImp_run ((hc6_u 7 (ne_of_beq_false rfl)).trans hc5_s) hc6_s (by clear * - hv4_bd hcr2_le hBB_V; omega)
  have hc8 : (encZScaleConstBImp 2 8 8).Run c7 c8 30 V M := by
    rw [hc8_eq, ← hv6_eq]
    have hdiv : encZ sumXB / 2 = sumXB.natAbs := by rw [← decZ_natAbs, decZ_encZ]
    have h16 : 2 * (2 * (4 * B * B)) = 16 * B * B := by ring
    exact encZScaleConstBImp_run hc7_r8 (by rw [hdiv]; clear * - hsumXB_bd hsumXB_V h16 h16BB_eq hB2_V h8BB; omega)
  have hc9 := imp_assign_step (dst := 12) (e := .load (.add (.reg 0) (.const 7))) (V := V) (M := M) hc9_eq
    (by simp only [RExpr.eval, h0u.2.1, hr0_1, hcmem.2.2.1, hm_ci])
    (by simp only [RExpr.maxVal, RExpr.eval, h0u.2.1, hr0_1, hcmem.2.2.1, hm_ci]; (repeat' apply max_le); all_goals (clear * - hci2_le hB2_V hV1; omega))
  have hc10 : (encZAddBImp 8 12 8).Run c9 c10 50 V M := by
    rw [hc10_eq, ← hv7_eq]
    exact encZAddBImp_run ((hc9_u 8 (ne_of_beq_false rfl)).trans hc8_s) hc9_s (by clear * - hv6_bd hci2_le h16BB_eq hB2_V; omega)
  have hc11 := imp_assign_step (dst := 1) (e := .load (.add (.reg 0) (.const 2))) (V := V) (M := M) hc11_eq
    (by simp only [RExpr.eval, h0u.2.2.1, hr0_1, hcmem.2.2.2.1, hm_P])
    (by simp only [RExpr.maxVal, RExpr.eval, h0u.2.2.1, hr0_1, hcmem.2.2.2.1, hm_P]; (repeat' apply max_le); all_goals (clear * - hP_s_V hV1; omega))
  have hc12 := imp_assign_step (dst := 12) (e := .load (.add (.reg 0) (.const 1))) (V := V) (M := M) hc12_eq
    (by simp only [RExpr.eval, h0u.2.2.2.1, hr0_1, hcmem.2.2.2.2.1, hm_s])
    (by simp only [RExpr.maxVal, RExpr.eval, h0u.2.2.2.1, hr0_1, hcmem.2.2.2.2.1, hm_s]; (repeat' apply max_le); all_goals (clear * - hP_s_V hV1; omega))
  have h2880P_V : 2880 * P + 2880 ≤ V := by
    have h1' : 1 ≤ (B + 1) * (B + 1) := Nat.mul_pos (Nat.succ_pos B) (Nat.succ_pos B)
    have h2' : P + 1 ≤ (P + r3 + 1) * ((B + 1) * (B + 1)) := le_trans (by clear * -; omega) (Nat.le_mul_of_pos_right _ h1')
    have h3' : 2880 * (P + 1) ≤ 10000 * ((P + r3 + 1) * ((B + 1) * (B + 1))) := Nat.mul_le_mul (by decide) h2'
    rw [show 10000 * ((P + r3 + 1) * ((B + 1) * (B + 1))) = 10000 * (P + r3 + 1) * (B + 1) * (B + 1) by ring] at h3'
    clear * - h3' hV1; omega
  have hc13 := imp_assign_step (dst := 9) (e := .mul (.const 2880) (.reg 1)) (V := V) (M := M) hc13_eq
    (by simp only [RExpr.eval, hc12_r1])
    (by simp only [RExpr.maxVal, RExpr.eval, hc12_r1]; (repeat' apply max_le); all_goals (clear * - h2880P_V; omega))
  have hc14 := imp_assign_step (dst := 9) (e := .mul (.reg 9) (.reg 2)) (V := V) (M := M) hc14_eq
    (by simp only [RExpr.eval, h2u.2.2.2.2.1, hr2_1, hc13_s])
    (by simp only [RExpr.maxVal, RExpr.eval, h2u.2.2.2.2.1, hr2_1, hc13_s]; (repeat' apply max_le); all_goals (clear * - hP_s_V hV1 hN_def; omega))
  have hc14_r12 : c14.regs 12 = s := (hc14_u 12 (ne_of_beq_false rfl)).trans ((hc13_u 12 (ne_of_beq_false rfl)).trans hc12_s)
  have hc15 := imp_assign_step (dst := 9) (e := .mul (.reg 9) (.reg 12)) (V := V) (M := M) hc15_eq
    (by simp only [RExpr.eval, hc14_r12, hc14_s])
    (by simp only [RExpr.maxVal, RExpr.eval, hc14_r12, hc14_s]; (repeat' apply max_le); all_goals (clear * - hP_s_V; omega))
  have hc15_r12 : c15.regs 12 = s := (hc15_u 12 (ne_of_beq_false rfl)).trans hc14_r12
  have hc16 := imp_assign_step (dst := 9) (e := .mul (.reg 9) (.reg 12)) (V := V) (M := M) hc16_eq
    (by simp only [RExpr.eval, hc15_r12, hc15_s])
    (by simp only [RExpr.maxVal, RExpr.eval, hc15_r12, hc15_s]; (repeat' apply max_le); all_goals (clear * - hP_s_V; omega))
  have hc17 := imp_assign_step (dst := 9) (e := .mul (.const 2) (.reg 9)) (V := V) (M := M) hc17_eq
    (by simp only [RExpr.eval, hc16_s, hv8_eq])
    (by simp only [RExpr.maxVal, RExpr.eval, hc16_s, show 2 * (2880 * P * N * s * s) = 5760 * P * N * s * s by ring]; (repeat' apply max_le); all_goals (clear * - hP_s_V hP_cr_ci_sum; omega))
  have hc18 := imp_assign_step (dst := 15) (e := .mul (.const 3) (.reg 1)) (V := V) (M := M) hc18_eq
    (by simp only [RExpr.eval, hc17_r1]) (by simp only [RExpr.maxVal, RExpr.eval, hc17_r1]; (repeat' apply max_le); all_goals (clear * - h2880P_V; omega))
  have hc19 : (encZScaleBImp 15 7 7).Run c18 c19 30 V M := by
    rw [hc19_eq, ← hv9_eq]
    have hdiv : v5 / 2 = cRatTot.natAbs := by dsimp only [v5]; rw [← decZ_natAbs, decZ_encZ]
    have h1 : 2 * (3 * P * cRatTot.natAbs) = 6 * P * cRatTot.natAbs := by ring
    have hv5_le : v5 ≤ 2 * cRatTot.natAbs + 1 := henc_le cRatTot
    have hcr_le : cRatTot.natAbs ≤ 1243 * ((B + 1) * (B + 1)) := by
      rw [show 80 * B * B = 80 * (B * B) by ring] at hcRat_bd
      clear * - hcRat_bd hB_le_sq hBB_le; omega
    exact encZScaleBImp_run hc18_s hc18_r7 (by rw [hdiv, h1]; clear * - hv5_le hcr_le hB1_V h2880P_V hP_cr_ci_sum; omega)
  have hc20 : (encZAddBImp 9 7 9).Run c19 c20 50 V M := by
    rw [hc20_eq, ← hv10_eq]
    have hv8_val : v8 = 5760 * P * N * s * s := by rw [← hv8_eq]; ring
    exact encZAddBImp_run ((hc19_u 9 (ne_of_beq_false rfl)).trans ((hc18_u 9 (ne_of_beq_false rfl)).trans hc17_s))
      hc19_s (by rw [hv8_val]; clear * - hv9_bd hP_cr_ci_sum; omega)
  have hc21 := imp_assign_step (dst := 15) (e := .mul (.const 60) (.load (.add (.reg 0) (.const 4)))) (V := V) (M := M) hc21_eq
    (by simp only [RExpr.eval, h0u.2.2.2.2.2.1, hr0_1, hcmem.2.2.2.2.2.1, hm_r3])
    (by simp only [RExpr.maxVal, RExpr.eval, h0u.2.2.2.2.2.1, hr0_1, hcmem.2.2.2.2.2.1, hm_r3]; (repeat' apply max_le); all_goals (clear * - hP_s_V hV1; omega))
  have hc22 : (encZScaleBImp 15 8 8).Run c21 c22 30 V M := by
    rw [hc22_eq, ← hv11_eq]
    have hdiv : v7 / 2 = cIrratTot.natAbs := by dsimp only [v7]; rw [← decZ_natAbs, decZ_encZ]
    have h1 : 2 * (60 * r3 * cIrratTot.natAbs) = 120 * r3 * cIrratTot.natAbs := by ring
    have hci_le : cIrratTot.natAbs ≤ 19 * ((B + 1) * (B + 1)) := by
      rw [show 8 * B * B = 8 * (B * B) by ring] at hcIrrat_bd
      clear * - hcIrrat_bd hB_le_sq hBB_le; omega
    exact encZScaleBImp_run hc21_s hc21_r8 (by rw [hdiv, h1]; clear * - hv7_bd hci_le hB1_V hP_s_V hP_cr_ci_sum; omega)
  have hc23 : (encZAddBImp 9 8 9).Run c22 c23 50 V M := by
    rw [hc23_eq, ← hv12_eq]
    exact encZAddBImp_run ((hc22_u 9 (ne_of_beq_false rfl)).trans ((hc21_u 9 (ne_of_beq_false rfl)).trans hc20_s))
      hc22_s (by clear * - hv10_bd hv11_bd hP_cr_ci_sum; omega)
  have hc24 := imp_assign_step (dst := 15) (e := .mul (.const 480) (.reg 1)) (V := V) (M := M) hc24_eq
    (by simp only [RExpr.eval, hc23_r1]) (by simp only [RExpr.maxVal, RExpr.eval, hc23_r1]; (repeat' apply max_le); all_goals (clear * - h2880P_V; omega))
  have hc25 := imp_assign_step (dst := 10) (e := .load (.const 3)) (V := V) (M := M) hc25_eq
    (by simp only [RExpr.eval, hcmem.2.2.2.2.2.2.1, hmem_getD 3 (by clear * - hlen_ge; omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hcmem.2.2.2.2.2.2.1, hmem_getD 3 (by clear * - hlen_ge; omega)]; (repeat' apply max_le); all_goals (clear * - ha_in_V hV1; omega))
  have hc26 : (encZScaleBImp 15 10 10).Run c25 c26 30 V M := by
    rw [hc26_eq, ← hv13_eq]
    have hdiv : (xs[3]?.getD 0) / 2 = Rz.alpha.natAbs := by rw [← decZ_natAbs, ← ha_eq]
    have h960 : 2 * (480 * P * Rz.alpha.natAbs) = 960 * P * Rz.alpha.natAbs := by ring
    exact encZScaleBImp_run ((hc25_u 15 (ne_of_beq_false rfl)).trans hc24_s)
      hc25_s (by rw [hdiv, h960]; clear * - ha_in_V hP_s_V hP_alpha_V; omega)
  have hc27 := imp_assign_step (dst := 12) (e := .mul (.const 480) (.reg 1)) (V := V) (M := M) hc27_eq
    (by simp only [RExpr.eval, hc26_r1]) (by simp only [RExpr.maxVal, RExpr.eval, hc26_r1]; (repeat' apply max_le); all_goals (clear * - h2880P_V; omega))
  have hc28 : (encZAddBImp 10 12 10).Run c27 c28 50 V M := by
    rw [hc28_eq, ← hv14_eq]
    exact encZAddBImp_run ((hc27_u 10 (ne_of_beq_false rfl)).trans hc26_s)
      hc27_s (by clear * - hv13_bd hP_alpha_V; omega)
  have hc29 := imp_assign_step (dst := 11) (e := .load (.const 4)) (V := V) (M := M) hc29_eq
    (by simp only [RExpr.eval, hcmem.2.2.2.2.2.2.2.1, hmem_getD 4 (by clear * - hlen_ge; omega)])
    (by simp only [RExpr.maxVal, RExpr.eval, hcmem.2.2.2.2.2.2.2.1, hmem_getD 4 (by clear * - hlen_ge; omega)]; (repeat' apply max_le); all_goals (clear * - hb_in_V hV1; omega))
  have hc30 : (encZScaleBImp 15 11 11).Run c29 c30 30 V M := by
    rw [hc30_eq, ← hv15_eq]
    have hdiv : (xs[4]?.getD 0) / 2 = Rz.beta.natAbs := by rw [← decZ_natAbs, ← hb_eq]
    have h960 : 2 * (480 * P * Rz.beta.natAbs) = 960 * P * Rz.beta.natAbs := by ring
    exact encZScaleBImp_run hc29_r15 hc29_s (by rw [hdiv, h960]; clear * - hb_in_V hP_s_V hP_beta_V; omega)
  have hc31 : (encZNegBImp 12 12).Run c30 c31 20 V M := by
    rw [hc31_eq]
    exact encZNegBImp_run (src := 12) (dst := 12) (s := c30) (e := 480 * P) (V := V) (M := M) hc30_r12 (by clear * - hP_s_V; omega)
  have hneg480_le : encZNegNat (480 * P) ≤ 480 * P + 1 := by unfold encZNegNat; split_ifs <;> (clear * -; omega)
  have hc32 : (encZAddBImp 11 12 11).Run c31 c32 50 V M := by
    rw [hc32_eq, ← hv16_eq]
    exact encZAddBImp_run ((hc31_u 11 (ne_of_beq_false rfl)).trans hc30_s)
      hc31_s (by clear * - hv15_bd hneg480_le hP_beta_V; omega)
  -- Step 3: emit 5-word header
  have hc32_r0 : c32.regs 0 = xs.length := h0u.2.2.2.2.2.2.trans hr0_1
  have hc32_r2 : c32.regs 2 = N := h2u.2.2.2.2.2.2.trans hr2_1
  have hc32_r3 : c32.regs 3 = Rz.twoLocal.length := h3u.2.2.2.2.2.2.trans hr3_1
  have hc32_r9 : c32.regs 9 = v12 :=
    (hc32_u 9 (ne_of_beq_false rfl)).trans ((hc31_u 9 (ne_of_beq_false rfl)).trans ((hc30_u 9 (ne_of_beq_false rfl)).trans
    ((hc29_u 9 (ne_of_beq_false rfl)).trans ((hc28_u 9 (ne_of_beq_false rfl)).trans ((hc27_u 9 (ne_of_beq_false rfl)).trans
    ((hc26_u 9 (ne_of_beq_false rfl)).trans ((hc25_u 9 (ne_of_beq_false rfl)).trans ((hc24_u 9 (ne_of_beq_false rfl)).trans hc23_s))))))))
  have hc32_r10 : c32.regs 10 = v14 :=
    (hc32_u 10 (ne_of_beq_false rfl)).trans ((hc31_u 10 (ne_of_beq_false rfl)).trans ((hc30_u 10 (ne_of_beq_false rfl)).trans
    ((hc29_u 10 (ne_of_beq_false rfl)).trans hc28_s)))
  have hc32_r11 : c32.regs 11 = v16 := hc32_s
  have hc32_r13 : c32.regs 13 = outBase := h13u.2.2.2.2.2.2.trans hr13_1
  have hc32_r14 : c32.regs 14 = 0 := h14u.2.2.2.2.2.2.trans hr14_1
  have hc32_mem : c32.mem = st.mem := hcmem.2.2.2.2.2.2.2.2
  obtain ⟨u2, hu2_run, hu2_o, hu2_r14, hu2_rg, hu2_lo, hu2_hi⟩ := pushOutList_run_append
    [.mul (.const 4) (.reg 2), .const 0, .reg 9, .reg 10, .reg 11]
    c32 outBase [] hdr0 V M hc32_r13 hc32_r14
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl)
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl)
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl
        · simp only [RExpr.maxVal, RExpr.eval, hc32_r2]; (repeat' apply max_le); all_goals (clear * - hV1 hN_def; omega)
        · simp only [RExpr.maxVal, Nat.zero_le]
        · simp only [RExpr.maxVal, hc32_r9]; clear * - hv12_bd hP_cr_ci_sum; omega
        · simp only [RExpr.maxVal, hc32_r10]; clear * - hv14_bd hP_alpha_V; omega
        · simp only [RExpr.maxVal, hc32_r11]; clear * - hv16_bd hP_beta_V; omega)
    (by simp only [List.map_cons, List.map_nil, RExpr.eval, hc32_r2, hc32_r9, hc32_r10, hc32_r11]; rfl)
    (by simp only [List.length_nil, hdr0, List.length_cons, outBase]; clear * - hV1 hN_def; omega)
    (by simp only [List.length_nil, hdr0, List.length_cons, outBase]; clear * - hM hN_def; omega) (fun _ h => nomatch h)
  simp only [List.nil_append] at hu2_r14 hu2_hi
  -- Step 4: emit `8 * N` expanded site coordinates
  let siteBlock (b : ℕ) : List ℕ :=
    let p := Rz.sites[b]?.getD (0, 0)
    [encZ (2 * p.1), encZ (2 * p.2), encZ (2 * p.1 + 1), encZ (2 * p.2),
     encZ (2 * p.1), encZ (2 * p.2 + 1), encZ (2 * p.1 + 1), encZ (2 * p.2 + 1)]
  have hsites_flat_eq : sitesFlat = (List.range N).flatMap siteBlock := by
    dsimp only [sitesFlat, siteBlock]
    rw [List.flatMap_assoc]; rfl
  let Inv2 (k : ℕ) (s' : ImpState) : Prop :=
    s'.out = st.out ∧ s'.regs 0 = xs.length ∧ s'.regs 2 = N ∧ s'.regs 3 = Rz.twoLocal.length ∧
    s'.regs 5 = k ∧ s'.regs 13 = outBase ∧ s'.regs 14 = (hdr0 ++ (List.range k).flatMap siteBlock).length ∧
    (∀ j, j < outBase → memRead s'.mem j = memRead st.mem j) ∧
    (∀ j (hj : j < (hdr0 ++ (List.range k).flatMap siteBlock).length),
      memRead s'.mem (outBase + j) = (hdr0 ++ (List.range k).flatMap siteBlock)[j])
  have hsb_len : ∀ k, ((List.range k).flatMap siteBlock).length = 8 * k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih]; dsimp only [siteBlock]; simp; omega
  obtain ⟨u3, hu3_inv, hu3_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 2)
    (body := bSeq [
      .assign 7 (.load (.add (.const 5) (.mul (.const 2) (.reg 5)))),
      .assign 8 (.load (.add (.const 6) (.mul (.const 2) (.reg 5)))),
      encZScaleConstBImp 2 7 7,
      encZScaleConstBImp 2 8 8,
      .assign 12 (.const 2),
      encZAddBImp 7 12 9,
      encZAddBImp 8 12 10,
      pushOutList [.reg 7, .reg 8, .reg 9, .reg 8, .reg 7, .reg 10, .reg 9, .reg 10]])
    (s := u2) (N := N) (K := 280) (V := V) (M := M) Inv2
    (by simp [RExpr.eval, hu2_rg 2 (ne_of_beq_false rfl), hc32_r2])
    (by simp [RExpr.maxVal, hu2_rg 2 (ne_of_beq_false rfl), hc32_r2]; clear * - hV1 hN_def; omega) (by clear * - hV1 hN_def; omega)
    (by refine ⟨hu2_o.trans hc32_out, by simp [ImpState.setReg, hu2_rg 0 (ne_of_beq_false rfl), hc32_r0],
          by simp [ImpState.setReg, hu2_rg 2 (ne_of_beq_false rfl), hc32_r2],
          by simp [ImpState.setReg, hu2_rg 3 (ne_of_beq_false rfl), hc32_r3],
          by simp [ImpState.setReg], by simp [ImpState.setReg, hu2_rg 13 (ne_of_beq_false rfl), hc32_r13],
          by simp [ImpState.setReg, hu2_r14],
          fun j hj => by simpa [ImpState.setReg, hc32_mem] using hu2_lo j hj,
          fun j hj => by simpa [ImpState.setReg] using hu2_hi j (by simpa using hj)⟩)
    (fun j hj s' hinv => by
      rcases hinv with ⟨ho, hr0s, hr2s, hr3s, hr5s, hr13s, hr14s, hlo, hhi⟩
      set pxE := xs[5 + 2 * j]?.getD 0
      set pyE := xs[5 + 2 * j + 1]?.getD 0
      have hj5_lt : 5 + 2 * j < xs.length := by clear * - hlen_ge hj hN_def; omega
      have hj6_lt : 5 + 2 * j + 1 < xs.length := by clear * - hlen_ge hj hN_def; omega
      have hpx_V : 4 * pxE + 20 ≤ V := by
        have h := hVx _ (List.getElem_mem hj5_lt)
        dsimp only [pxE]; rw [List.getElem?_eq_getElem hj5_lt, Option.getD_some]; exact h
      have hpy_V : 4 * pyE + 20 ≤ V := by
        have h := hVx _ (List.getElem_mem hj6_lt)
        dsimp only [pyE]; rw [List.getElem?_eq_getElem hj6_lt, Option.getD_some]; exact h
      have hpx_eq : memRead s'.mem (5 + 2 * j) = pxE := by rw [hlo _ (by clear * - hj5_lt; dsimp only [outBase]; omega), hmem_getD _ hj5_lt]
      have hpy_eq : memRead s'.mem (6 + 2 * j) = pyE := by
        rw [show 6 + 2 * j = 5 + 2 * j + 1 by clear * -; omega, hlo _ (by clear * - hj6_lt; dsimp only [outBase]; omega), hmem_getD _ hj6_lt]
      have hp_get : Rz.sites[j]?.getD (0, 0) = (decZ pxE, decZ pyE) := by
        rw [hsites_eq, List.getElem?_eq_getElem (by simp; exact hj), Option.getD_some, List.getElem_map, List.getElem_range]
      have h2x_eq : encZScaleNat 2 pxE = encZ (2 * decZ pxE) := encZScaleNat_eq_encZ 2 pxE
      have h2y_eq : encZScaleNat 2 pyE = encZ (2 * decZ pyE) := encZScaleNat_eq_encZ 2 pyE
      have h2x1_eq : encZAddNat (encZ (2 * decZ pxE)) 2 = encZ (2 * decZ pxE + 1) := by
        rw [encZAddNat_eq_encZ, decZ_encZ, show (2 : ℕ) = encZ (1 : ℤ) from rfl, decZ_encZ]
      have h2y1_eq : encZAddNat (encZ (2 * decZ pyE)) 2 = encZ (2 * decZ pyE + 1) := by
        rw [encZAddNat_eq_encZ, decZ_encZ, show (2 : ℕ) = encZ (1 : ℤ) from rfl, decZ_encZ]
      have h2x_le : encZ (2 * decZ pxE) ≤ 2 * pxE + 1 := by rw [← h2x_eq]; unfold encZScaleNat; split_ifs <;> (clear * -; omega)
      have h2y_le : encZ (2 * decZ pyE) ≤ 2 * pyE + 1 := by rw [← h2y_eq]; unfold encZScaleNat; split_ifs <;> (clear * -; omega)
      have h2x1_le : encZ (2 * decZ pxE + 1) ≤ 2 * pxE + 5 := by rw [← h2x1_eq]; unfold encZAddNat; dsimp only; split_ifs <;> (clear * - h2x_le; omega)
      have h2y1_le : encZ (2 * decZ pyE + 1) ≤ 2 * pyE + 5 := by rw [← h2y1_eq]; unfold encZAddNat; dsimp only; split_ifs <;> (clear * - h2y_le; omega)
      obtain ⟨q1, hq1_eq, hq1_o, hq1_m, hq1_s, hq1_u⟩ := exists_setReg s' 7 pxE
      obtain ⟨q2, hq2_eq, hq2_o, hq2_m, hq2_s, hq2_u⟩ := exists_setReg q1 8 pyE
      obtain ⟨q3, hq3_eq, hq3_o, hq3_m, hq3_s, hq3_u⟩ := exists_setReg q2 7 (encZ (2 * decZ pxE))
      obtain ⟨q4, hq4_eq, hq4_o, hq4_m, hq4_s, hq4_u⟩ := exists_setReg q3 8 (encZ (2 * decZ pyE))
      obtain ⟨q5, hq5_eq, hq5_o, hq5_m, hq5_s, hq5_u⟩ := exists_setReg q4 12 2
      obtain ⟨q6, hq6_eq, hq6_o, hq6_m, hq6_s, hq6_u⟩ := exists_setReg q5 9 (encZ (2 * decZ pxE + 1))
      obtain ⟨q7, hq7_eq, hq7_o, hq7_m, hq7_s, hq7_u⟩ := exists_setReg q6 10 (encZ (2 * decZ pyE + 1))
      have ha1 := imp_assign_step (dst := 7) (e := .load (.add (.const 5) (.mul (.const 2) (.reg 5)))) (V := V) (M := M) hq1_eq
        (by simp [RExpr.eval, hr5s, hpx_eq]) (by simp only [RExpr.maxVal, RExpr.eval, hr5s, hpx_eq]; (repeat' apply max_le); all_goals (clear * - hj5_lt hpx_V hV1; omega))
      have ha2 := imp_assign_step (dst := 8) (e := .load (.add (.const 6) (.mul (.const 2) (.reg 5)))) (V := V) (M := M) hq2_eq
        (by simp only [RExpr.eval, hq1_u 5 (ne_of_beq_false rfl), hq1_m, hr5s, hpy_eq])
        (by simp only [RExpr.maxVal, RExpr.eval, hq1_u 5 (ne_of_beq_false rfl), hq1_m, hr5s, hpy_eq]; (repeat' apply max_le); all_goals (clear * - hj6_lt hpy_V hV1; omega))
      have ha3 : (encZScaleConstBImp 2 7 7).Run q2 q3 30 V M := by
        rw [hq3_eq, ← h2x_eq]
        exact encZScaleConstBImp_run ((hq2_u 7 (ne_of_beq_false rfl)).trans hq1_s) (by clear * - hpx_V; omega)
      have ha4 : (encZScaleConstBImp 2 8 8).Run q3 q4 30 V M := by
        rw [hq4_eq, ← h2y_eq]
        exact encZScaleConstBImp_run ((hq3_u 8 (ne_of_beq_false rfl)).trans hq2_s) (by clear * - hpy_V; omega)
      have ha5 := imp_assign_step (dst := 12) (e := .const 2) (V := V) (M := M) hq5_eq rfl (by simp [RExpr.maxVal]; clear * - hV1; omega)
      have ha6 : (encZAddBImp 7 12 9).Run q5 q6 50 V M := by
        rw [hq6_eq, ← h2x1_eq]
        exact encZAddBImp_run ((hq5_u 7 (ne_of_beq_false rfl)).trans ((hq4_u 7 (ne_of_beq_false rfl)).trans hq3_s)) hq5_s (by clear * - h2x_le hpx_V; omega)
      have ha7 : (encZAddBImp 8 12 10).Run q6 q7 50 V M := by
        rw [hq7_eq, ← h2y1_eq]
        exact encZAddBImp_run ((hq6_u 8 (ne_of_beq_false rfl)).trans ((hq5_u 8 (ne_of_beq_false rfl)).trans hq4_s))
          ((hq6_u 12 (ne_of_beq_false rfl)).trans hq5_s) (by clear * - h2y_le hpy_V; omega)
      have hq7_unt : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 12 → q7.regs r = s'.regs r := fun r h7 h8 h9 h10 h12 =>
        (hq7_u r h10).trans ((hq6_u r h9).trans ((hq5_u r h12).trans ((hq4_u r h8).trans ((hq3_u r h7).trans ((hq2_u r h8).trans (hq1_u r h7))))))
      have hq7_r7 : q7.regs 7 = encZ (2 * decZ pxE) :=
        (hq7_u 7 (ne_of_beq_false rfl)).trans ((hq6_u 7 (ne_of_beq_false rfl)).trans ((hq5_u 7 (ne_of_beq_false rfl)).trans ((hq4_u 7 (ne_of_beq_false rfl)).trans hq3_s)))
      have hq7_r8 : q7.regs 8 = encZ (2 * decZ pyE) :=
        (hq7_u 8 (ne_of_beq_false rfl)).trans ((hq6_u 8 (ne_of_beq_false rfl)).trans ((hq5_u 8 (ne_of_beq_false rfl)).trans hq4_s))
      have hq7_r9 : q7.regs 9 = encZ (2 * decZ pxE + 1) := (hq7_u 9 (ne_of_beq_false rfl)).trans hq6_s
      have hq7_r10 : q7.regs 10 = encZ (2 * decZ pyE + 1) := hq7_s
      have hq7_r13 : q7.regs 13 = outBase := (hq7_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr13s
      have hq7_r14 : q7.regs 14 = (hdr0 ++ (List.range j).flatMap siteBlock).length :=
        (hq7_unt 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr14s
      have hq7_mem : q7.mem = s'.mem := hq7_m.trans (hq6_m.trans (hq5_m.trans (hq4_m.trans (hq3_m.trans (hq2_m.trans hq1_m)))))
      have hq7_out : q7.out = st.out := hq7_o.trans (hq6_o.trans (hq5_o.trans (hq4_o.trans (hq3_o.trans (hq2_o.trans (hq1_o.trans ho))))))
      obtain ⟨q8, hq8_run, hq8_o, hq8_r14, hq8_rg, hq8_lo, hq8_hi⟩ := pushOutList_run_append
        [.reg 7, .reg 8, .reg 9, .reg 8, .reg 7, .reg 10, .reg 9, .reg 10]
        q7 outBase (hdr0 ++ (List.range j).flatMap siteBlock) (siteBlock j) V M hq7_r13 hq7_r14
        (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
        (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
        (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · simp only [RExpr.maxVal, hq7_r7]; clear * - h2x_le hpx_V; omega
            · simp only [RExpr.maxVal, hq7_r8]; clear * - h2y_le hpy_V; omega
            · simp only [RExpr.maxVal, hq7_r9]; clear * - h2x1_le hpx_V; omega
            · simp only [RExpr.maxVal, hq7_r8]; clear * - h2y_le hpy_V; omega
            · simp only [RExpr.maxVal, hq7_r7]; clear * - h2x_le hpx_V; omega
            · simp only [RExpr.maxVal, hq7_r10]; clear * - h2y1_le hpy_V; omega
            · simp only [RExpr.maxVal, hq7_r9]; clear * - h2x1_le hpx_V; omega
            · simp only [RExpr.maxVal, hq7_r10]; clear * - h2y1_le hpy_V; omega)
        (by simp only [List.map_cons, List.map_nil, RExpr.eval, hq7_r7, hq7_r8, hq7_r9, hq7_r10, siteBlock, hp_get])
        (by simp only [List.length_append, hsb_len, hdr0, siteBlock, List.length_cons, List.length_nil, outBase]; clear * - hj hV1 hN_def; omega)
        (by simp only [List.length_append, hsb_len, hdr0, siteBlock, List.length_cons, List.length_nil, outBase]; clear * - hj hM hN_def; omega)
        (by intro idx hidx; rw [hq7_mem]; exact hhi idx hidx)
      have happ : hdr0 ++ (List.range j).flatMap siteBlock ++ siteBlock j = hdr0 ++ (List.range (j + 1)).flatMap siteBlock := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      refine ⟨q8, (ha1.seq (ha2.seq (ha3.seq (ha4.seq (ha5.seq (ha6.seq (ha7.seq (hq8_run.seq (BImp.Run.skip _ V M))))))))).mono
        (by clear * -; simp [RExpr.steps]) le_rfl le_rfl, ?_⟩
      refine ⟨hq8_o.trans hq7_out,
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (0 : Fin 16) ≠ 5)]
           exact (hq8_rg 0 (ne_of_beq_false rfl)).trans ((hq7_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr0s),
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (2 : Fin 16) ≠ 5)]
           exact (hq8_rg 2 (ne_of_beq_false rfl)).trans ((hq7_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr2s),
        by simp only [ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (3 : Fin 16) ≠ 5)]
           exact (hq8_rg 3 (ne_of_beq_false rfl)).trans ((hq7_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)).trans hr3s),
        by simp [ImpState.setReg],
        by simp [ImpState.setReg, hq8_rg 13 (ne_of_beq_false rfl), hq7_r13],
        by simp [ImpState.setReg, hq8_r14, happ],
        fun idx hidx => by simp only [ImpState.setReg]; rw [hq8_lo idx (by clear * - hidx; omega), hq7_mem]; exact hlo idx hidx,
        fun idx hidx => by
          simp only [ImpState.setReg]
          have hidx' : idx < (hdr0 ++ (List.range j).flatMap siteBlock ++ siteBlock j).length := by rwa [happ]
          exact (hq8_hi idx hidx').trans (by congr 1)⟩)
  -- Stitch all steps of Pass 5
  have hsc_run := hc1.seq (hc2.seq (hc3.seq (hc4.seq (hc5.seq (hc6.seq (hc7.seq (hc8.seq (hc9.seq (hc10.seq
    (hc11.seq (hc12.seq (hc13.seq (hc14.seq (hc15.seq (hc16.seq (hc17.seq (hc18.seq (hc19.seq (hc20.seq
    (hc21.seq (hc22.seq (hc23.seq (hc24.seq (hc25.seq (hc26.seq (hc27.seq (hc28.seq (hc29.seq (hc30.seq
    (hc31.seq (hc32.seq (hu2_run.seq (hu3_run.seq (BImp.Run.skip _ V M))))))))))))))))))))))))))))))))))
  have hfull : cmpHeaderAndSitesBImp.Run st u3 (540 * N + 900) V M :=
    (hp1.seq (hp2.seq (hu1_run.seq hsc_run))).mono
      (by clear * -; simp only [RExpr.steps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) le_rfl le_rfl
  rcases hu3_inv with ⟨ho3, hr0_3, hr2_3, hr3_3, _, hr13_3, hr14_3, hlo3, hhi3⟩
  rw [← hsites_flat_eq] at hr14_3 hhi3
  have hlen_hs : (hdr0 ++ sitesFlat).length = 5 + 8 * N := by
    rw [List.length_append, hsites_flat_eq, hsb_len]; simp [hdr0]
  exact ⟨u3, hfull, ho3, hr0_3, hr2_3, hr3_3, hr13_3, by rw [hr14_3, hlen_hs], hlo3, hhi3⟩

/-- Pass 6 of Stage 6: emit all `6 * N` intra-block edges (18 words per block `b < N`). -/
def cmpEmitIntraPassBImp : BImp :=
  bSeq [
    .assign 1 (.load (.add (.reg 0) (.const 2))),
    .assign 15 (.load (.add (.reg 0) (.const 1))),
    .assign 1 (.mul (.const 480) (.reg 1)),
    .assign 1 (.mul (.reg 1) (.reg 15)),
    .assign 1 (.mul (.reg 1) (.reg 15)),
    .assign 1 (.mul (.const 2) (.reg 1)),
    .forLoop 5 6 (.reg 2) (bSeq [
      .assign 7 (.load (.add (.add (.reg 0) (.const 8)) (.reg 5))),
      .assign 8 (.load (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 5)))),
      .assign 9 (.load (.add (.add (.reg 0) (.const 8)) (.add (.mul (.const 2) (.reg 2)) (.reg 5)))),
      .assign 15 (.mul (.const 120) (.load (.add (.reg 0) (.const 2)))),
      encZScaleBImp 15 8 8,
      encZNegBImp 8 8,
      encZAddBImp 1 8 10,
      encZScaleConstBImp 3 9 9,
      encZNegBImp 9 9,
      encZAddBImp 7 9 9,
      .assign 15 (.mul (.const 40) (.load (.add (.reg 0) (.const 4)))),
      encZScaleBImp 15 9 9,
      encZAddBImp 10 9 10,
      .assign 15 (.mul (.const 80) (.load (.add (.reg 0) (.const 4)))),
      encZScaleBImp 15 7 7,
      encZAddBImp 1 7 11,
      .assign 12 (.mul (.const 4) (.reg 5)),
      pushOutList [
        .reg 12, .add (.reg 12) (.const 1), .reg 1,
        .reg 12, .add (.reg 12) (.const 2), .reg 10,
        .reg 12, .add (.reg 12) (.const 3), .reg 11,
        .add (.reg 12) (.const 1), .add (.reg 12) (.const 2), .reg 1,
        .add (.reg 12) (.const 1), .add (.reg 12) (.const 3), .reg 1,
        .add (.reg 12) (.const 2), .add (.reg 12) (.const 3), .reg 1
      ]
    ])
  ]

lemma cmpEmitIntraPassBImp_ok : cmpEmitIntraPassBImp.ok = true := by decide

lemma cmpEmitIntraPassBImp_run {st : ImpState} {len N E B s P r3 : ℕ}
    {twoNetX aZ bZ : ℕ → ℤ} {acc : List ℕ} {V M : ℕ}
    (hr0 : st.regs 0 = len) (hr2 : st.regs 2 = N) (hr3 : st.regs 3 = E)
    (hr13 : st.regs 13 = len + 8 + 3 * N) (hr14 : st.regs 14 = acc.length)
    (hm_s : memRead st.mem (len + 1) = s) (hm_P : memRead st.mem (len + 2) = P) (hm_r3 : memRead st.mem (len + 4) = r3)
    (hacc_mem : ∀ b, b < N →
      memRead st.mem (len + 8 + b) = encZ (twoNetX b) ∧
      memRead st.mem (len + 8 + N + b) = encZ (aZ b) ∧
      memRead st.mem (len + 8 + 2 * N + b) = encZ (bZ b))
    (hout_acc : ∀ j (hj : j < acc.length), memRead st.mem (len + 8 + 3 * N + j) = acc[j])
    (hbd_b : ∀ b, b < N → (twoNetX b).natAbs ≤ 2 * B ∧ (aZ b).natAbs ≤ 2 * B ∧ (bZ b).natAbs ≤ 2 * B)
    (hV_big : 2000 * (P + 1) * (s + 1) * (s + 1) + 2000 * (P + r3 + 1) * (B + 1) + len + 8 + 3 * N + acc.length + 18 * N + 40 ≤ V)
    (hM : len + 8 + 3 * N + acc.length + 18 * N ≤ M) :
    let outBase := len + 8 + 3 * N
    let wBase : ℤ := ((480 * P * s * s : ℕ) : ℤ)
    let intraFlat : List ℕ := ((List.range N).flatMap fun b =>
      let w02 : ℤ := wBase - 120 * (P : ℤ) * aZ b + 40 * (r3 : ℤ) * (twoNetX b - 3 * bZ b)
      let w03 : ℤ := wBase + 80 * (r3 : ℤ) * twoNetX b
      [ (4 * b, 4 * b + 1, wBase), (4 * b, 4 * b + 2, w02), (4 * b, 4 * b + 3, w03),
        (4 * b + 1, 4 * b + 2, wBase), (4 * b + 1, 4 * b + 3, wBase), (4 * b + 2, 4 * b + 3, wBase) ]).flatMap
        fun e => [e.1, e.2.1, encZ e.2.2]
    ∃ st' : ImpState,
      cmpEmitIntraPassBImp.Run st st' (640 * N + 100) V M ∧
      st'.out = st.out ∧
      st'.regs 0 = len ∧ st'.regs 2 = N ∧ st'.regs 3 = E ∧
      st'.regs 13 = outBase ∧ st'.regs 14 = (acc ++ intraFlat).length ∧
      (∀ j, j < outBase → memRead st'.mem j = memRead st.mem j) ∧
      (∀ j (hj : j < (acc ++ intraFlat).length), memRead st'.mem (outBase + j) = (acc ++ intraFlat)[j]) := by
  intro outBase wBase intraFlat
  have henc_le : ∀ z : ℤ, encZ z ≤ 2 * z.natAbs + 1 := fun z => by unfold encZ; split_ifs <;> omega
  have ⟨hPV, hsV, h480PV, h480PsV, h480PssV, h960PssV, h120PV, h80r3V, h2000V⟩ :
      P ≤ V ∧ s ≤ V ∧ 480 * P ≤ V ∧ 480 * P * s ≤ V ∧ 480 * P * s * s ≤ V ∧ 960 * P * s * s ≤ V ∧ 120 * P ≤ V ∧ 80 * r3 ≤ V ∧ 2000 ≤ V := by
    have hPs : P * s ≤ (P + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
    have hPs2 : P * s * s ≤ (P + 1) * (s + 1) * (s + 1) := Nat.mul_le_mul hPs (by omega)
    have hP1 : P ≤ (P + 1) * (s + 1) * (s + 1) := by
      have : P ≤ (P + 1) * 1 * 1 := by omega
      exact le_trans this (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
    have hs1 : s ≤ (P + 1) * (s + 1) * (s + 1) := by
      have : s ≤ 1 * (s + 1) * 1 := by omega
      exact le_trans this (Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) (by omega))
    have hPs1 : P * s ≤ (P + 1) * (s + 1) * (s + 1) :=
      le_trans hPs (by simpa using Nat.mul_le_mul_left ((P + 1) * (s + 1)) (show 1 ≤ s + 1 by omega))
    have hr3_1 : r3 ≤ (P + r3 + 1) * (B + 1) := by
      have : r3 ≤ (P + r3 + 1) * 1 := by omega
      exact le_trans this (Nat.mul_le_mul_left _ (by omega))
    have h1_le_Pss : 1 ≤ (P + 1) * (s + 1) * (s + 1) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hV_mul1 : 2000 * ((P + 1) * (s + 1) * (s + 1)) + 2000 * ((P + r3 + 1) * (B + 1)) + (outBase + acc.length + 18 * N + 40) ≤ V := by
      dsimp only [outBase]
      have h1 : 2000 * ((P + 1) * (s + 1) * (s + 1)) = 2000 * (P + 1) * (s + 1) * (s + 1) := by ring
      have h2 : 2000 * ((P + r3 + 1) * (B + 1)) = 2000 * (P + r3 + 1) * (B + 1) := by ring
      omega
    have h2000_Pss : 2000 * (P * s * s) ≤ 2000 * ((P + 1) * (s + 1) * (s + 1)) := Nat.mul_le_mul_left 2000 hPs2
    have h480_P : 480 * P ≤ 2000 * ((P + 1) * (s + 1) * (s + 1)) := by omega
    have h480_Ps : 480 * P * s ≤ 2000 * ((P + 1) * (s + 1) * (s + 1)) := by
      rw [show 480 * P * s = 480 * (P * s) by ring]; omega
    have h960_Pss : 960 * P * s * s ≤ 2000 * ((P + 1) * (s + 1) * (s + 1)) := by
      rw [show 960 * P * s * s = 960 * (P * s * s) by ring]; omega
    have h480_Pss : 480 * P * s * s ≤ 960 * P * s * s := by
      rw [show 480 * P * s * s = 480 * (P * s * s) by ring, show 960 * P * s * s = 960 * (P * s * s) by ring]; omega
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  let q1 := st.setReg 1 P
  let q2 := q1.setReg 15 s
  let q3 := q2.setReg 1 (480 * P)
  let q4 := q3.setReg 1 (480 * P * s)
  let q5 := q4.setReg 1 (480 * P * s * s)
  let q6 := q5.setReg 1 (encZ wBase)
  have hwBase_enc : 2 * (480 * P * s * s) = encZ wBase := (encZ_ofNat _).symm
  have hp1 := BImp.Run.assign (dst := 1) (e := .load (.add (.reg 0) (.const 2))) (s := st) (v := P) (V := V) (M := M)
    (by simp [RExpr.eval, hr0, hm_P]) (by simp [RExpr.maxVal, RExpr.eval, hr0, hm_P]; omega)
  have hp2 := BImp.Run.assign (dst := 15) (e := .load (.add (.reg 0) (.const 1))) (s := q1) (v := s) (V := V) (M := M)
    (by simp [RExpr.eval, q1, ImpState.setReg, hr0, hm_s]) (by simp [RExpr.maxVal, RExpr.eval, q1, ImpState.setReg, hr0, hm_s]; omega)
  have hp3 := BImp.Run.assign (dst := 1) (e := .mul (.const 480) (.reg 1)) (s := q2) (v := 480 * P) (V := V) (M := M)
    (by simp [RExpr.eval, q2, q1, ImpState.setReg]) (by simp [RExpr.maxVal, RExpr.eval, q2, q1, ImpState.setReg]; omega)
  have hp4 := BImp.Run.assign (dst := 1) (e := .mul (.reg 1) (.reg 15)) (s := q3) (v := 480 * P * s) (V := V) (M := M)
    (by simp [RExpr.eval, q3, q2, ImpState.setReg]) (by simp [RExpr.maxVal, RExpr.eval, q3, q2, ImpState.setReg]; omega)
  have hp5 := BImp.Run.assign (dst := 1) (e := .mul (.reg 1) (.reg 15)) (s := q4) (v := 480 * P * s * s) (V := V) (M := M)
    (by simp [RExpr.eval, q4, q3, q2, ImpState.setReg]) (by simp [RExpr.maxVal, RExpr.eval, q4, q3, q2, ImpState.setReg]; omega)
  have hp6 := BImp.Run.assign (dst := 1) (e := .mul (.const 2) (.reg 1)) (s := q5) (v := encZ wBase) (V := V) (M := M)
    (by simp [RExpr.eval, q5, ImpState.setReg, hwBase_enc]) (by simp [RExpr.maxVal, RExpr.eval, q5, ImpState.setReg]; rw [show 2 * (480 * P * s * s) = 960 * P * s * s by ring]; omega)
  let intraBlock (b : ℕ) : List ℕ :=
    let w02 : ℤ := wBase - 120 * (P : ℤ) * aZ b + 40 * (r3 : ℤ) * (twoNetX b - 3 * bZ b)
    let w03 : ℤ := wBase + 80 * (r3 : ℤ) * twoNetX b
    [ 4 * b, 4 * b + 1, encZ wBase,
      4 * b, 4 * b + 2, encZ w02,
      4 * b, 4 * b + 3, encZ w03,
      4 * b + 1, 4 * b + 2, encZ wBase,
      4 * b + 1, 4 * b + 3, encZ wBase,
      4 * b + 2, 4 * b + 3, encZ wBase ]
  have hintra_eq : intraFlat = (List.range N).flatMap intraBlock := by
    dsimp only [intraFlat, intraBlock]; rw [List.flatMap_assoc]; exact congrArg (List.flatMap · (List.range N)) (funext fun b => by simp)
  have hib_len : ∀ k, ((List.range k).flatMap intraBlock).length = 18 * k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih]; dsimp only [intraBlock]; simp; omega
  let Inv (k : ℕ) (s' : ImpState) : Prop :=
    s'.out = st.out ∧ s'.regs 0 = len ∧ s'.regs 1 = encZ wBase ∧ s'.regs 2 = N ∧ s'.regs 3 = E ∧
    s'.regs 5 = k ∧ s'.regs 13 = outBase ∧ s'.regs 14 = (acc ++ (List.range k).flatMap intraBlock).length ∧
    (∀ j, j < outBase → memRead s'.mem j = memRead st.mem j) ∧
    (∀ j (hj : j < (acc ++ (List.range k).flatMap intraBlock).length),
      memRead s'.mem (outBase + j) = (acc ++ (List.range k).flatMap intraBlock)[j])
  obtain ⟨uf, huf_inv, huf_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 2)
    (body := bSeq [
      .assign 7 (.load (.add (.add (.reg 0) (.const 8)) (.reg 5))),
      .assign 8 (.load (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 5)))),
      .assign 9 (.load (.add (.add (.reg 0) (.const 8)) (.add (.mul (.const 2) (.reg 2)) (.reg 5)))),
      .assign 15 (.mul (.const 120) (.load (.add (.reg 0) (.const 2)))),
      encZScaleBImp 15 8 8,
      encZNegBImp 8 8,
      encZAddBImp 1 8 10,
      encZScaleConstBImp 3 9 9,
      encZNegBImp 9 9,
      encZAddBImp 7 9 9,
      .assign 15 (.mul (.const 40) (.load (.add (.reg 0) (.const 4)))),
      encZScaleBImp 15 9 9,
      encZAddBImp 10 9 10,
      .assign 15 (.mul (.const 80) (.load (.add (.reg 0) (.const 4)))),
      encZScaleBImp 15 7 7,
      encZAddBImp 1 7 11,
      .assign 12 (.mul (.const 4) (.reg 5)),
      pushOutList [
        .reg 12, .add (.reg 12) (.const 1), .reg 1,
        .reg 12, .add (.reg 12) (.const 2), .reg 10,
        .reg 12, .add (.reg 12) (.const 3), .reg 11,
        .add (.reg 12) (.const 1), .add (.reg 12) (.const 2), .reg 1,
        .add (.reg 12) (.const 1), .add (.reg 12) (.const 3), .reg 1,
        .add (.reg 12) (.const 2), .add (.reg 12) (.const 3), .reg 1]])
    (s := q6) (N := N) (K := 595) (V := V) (M := M) Inv
    (by simp [RExpr.eval, q6, q5, q4, q3, q2, q1, ImpState.setReg, hr2])
    (by simp [RExpr.maxVal, q6, q5, q4, q3, q2, q1, ImpState.setReg, hr2]; omega) (by omega)
    (by refine ⟨rfl, by simp [q6, q5, q4, q3, q2, q1, ImpState.setReg, hr0], by simp [q6, ImpState.setReg],
          by simp [q6, q5, q4, q3, q2, q1, ImpState.setReg, hr2], by simp [q6, q5, q4, q3, q2, q1, ImpState.setReg, hr3],
          by simp [ImpState.setReg], by simp [q6, q5, q4, q3, q2, q1, ImpState.setReg, hr13, outBase],
          by simp [q6, q5, q4, q3, q2, q1, ImpState.setReg, hr14],
          fun _ _ => rfl, fun j hj => by simp only [List.range_zero, List.flatMap_nil, List.append_nil] at hj ⊢; exact hout_acc j hj⟩)
    (fun j hj s' hinv => by
      rcases hinv with ⟨ho, hr0s, hr1s, hr2s, hr3s, hr5s, hr13s, hr14s, hlo, hhi⟩
      have ⟨h2x_b, haZ_b, hbZ_b⟩ := hbd_b j hj
      set w02a : ℤ := wBase - 120 * (P : ℤ) * aZ j
      set w02 : ℤ := w02a + 40 * (r3 : ℤ) * (twoNetX j - 3 * bZ j)
      set w03 : ℤ := wBase + 80 * (r3 : ℤ) * twoNetX j
      have hwb_le : encZ wBase = 960 * P * s * s := by rw [← hwBase_enc]; ring
      have h120P_bd : (120 * (P : ℤ) * aZ j).natAbs ≤ 240 * P * B := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
        calc 120 * P * (aZ j).natAbs ≤ 120 * P * (2 * B) := Nat.mul_le_mul_left _ haZ_b
          _ = 240 * P * B := by ring
      have hxb3_bd : (twoNetX j - 3 * bZ j).natAbs ≤ 8 * B := by
        have h1 := Int.natAbs_sub_le (twoNetX j) (3 * bZ j); rw [Int.natAbs_mul] at h1; omega
      have h40r_bd : (40 * (r3 : ℤ) * (twoNetX j - 3 * bZ j)).natAbs ≤ 320 * r3 * B := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
        calc 40 * r3 * (twoNetX j - 3 * bZ j).natAbs ≤ 40 * r3 * (8 * B) := Nat.mul_le_mul_left _ hxb3_bd
          _ = 320 * r3 * B := by ring
      have h80r_bd : (80 * (r3 : ℤ) * twoNetX j).natAbs ≤ 160 * r3 * B := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
        calc 80 * r3 * (twoNetX j).natAbs ≤ 80 * r3 * (2 * B) := Nat.mul_le_mul_left _ h2x_b
          _ = 160 * r3 * B := by ring
      have h2_480 : 2 * (480 * P * s * s) = 960 * P * s * s := by ring
      have h2_240 : 2 * (240 * P * B) = 480 * P * B := by ring
      have h2_320 : 2 * (320 * r3 * B) = 640 * r3 * B := by ring
      have h2_160 : 2 * (160 * r3 * B) = 320 * r3 * B := by ring
      have hw02a_le : encZ w02a ≤ 960 * P * s * s + 480 * P * B + 1 := by
        have := henc_le w02a; have h1 := Int.natAbs_sub_le wBase (120 * (P : ℤ) * aZ j)
        rw [show wBase.natAbs = 480 * P * s * s from Int.natAbs_natCast _] at h1; omega
      have hw02_le : encZ w02 ≤ 960 * P * s * s + 480 * P * B + 640 * r3 * B + 1 := by
        have := henc_le w02; have h1 := Int.natAbs_add_le w02a (40 * (r3 : ℤ) * (twoNetX j - 3 * bZ j))
        have h2 := Int.natAbs_sub_le wBase (120 * (P : ℤ) * aZ j)
        rw [show wBase.natAbs = 480 * P * s * s from Int.natAbs_natCast _] at h2; omega
      have hw03_le : encZ w03 ≤ 960 * P * s * s + 320 * r3 * B + 1 := by
        have := henc_le w03; have h1 := Int.natAbs_add_le wBase (80 * (r3 : ℤ) * twoNetX j)
        rw [show wBase.natAbs = 480 * P * s * s from Int.natAbs_natCast _] at h1; omega
      have h2x_enc_le : encZ (twoNetX j) ≤ 4 * B + 1 := by have := henc_le (twoNetX j); omega
      have haZ_enc_le : encZ (aZ j) ≤ 4 * B + 1 := by have := henc_le (aZ j); omega
      have hbZ_enc_le : encZ (bZ j) ≤ 4 * B + 1 := by have := henc_le (bZ j); omega
      have h3bZ_le : encZ (3 * bZ j) ≤ 12 * B + 1 := by
        have := henc_le (3 * bZ j); rw [Int.natAbs_mul, show (3 : ℤ).natAbs = 3 from rfl] at this; omega
      have hneg3b_le : encZ (-(3 * bZ j)) ≤ 12 * B + 1 := by
        have := henc_le (-(3 * bZ j)); rw [Int.natAbs_neg, Int.natAbs_mul, show (3 : ℤ).natAbs = 3 from rfl] at this; omega
      have h120a_le : encZ (120 * (P : ℤ) * aZ j) ≤ 480 * P * B + 1 := by have := henc_le (120 * (P : ℤ) * aZ j); omega
      have hneg120a_le : encZ (-(120 * (P : ℤ) * aZ j)) ≤ 480 * P * B + 1 := by
        have := henc_le (-(120 * (P : ℤ) * aZ j)); rw [Int.natAbs_neg] at this; omega
      have h40r_enc_le : encZ (40 * (r3 : ℤ) * (twoNetX j - 3 * bZ j)) ≤ 640 * r3 * B + 1 := by
        have := henc_le (40 * (r3 : ℤ) * (twoNetX j - 3 * bZ j)); omega
      have h80r_enc_le : encZ (80 * (r3 : ℤ) * twoNetX j) ≤ 320 * r3 * B + 1 := by
        have := henc_le (80 * (r3 : ℤ) * twoNetX j); omega
      have hV_sum : 960 * P * s * s + 480 * P * B + 640 * r3 * B + 40 ≤ V := by
        have hPs2 : P * s * s ≤ (P + 1) * (s + 1) * (s + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        have hPB : P * B + r3 * B ≤ (P + r3 + 1) * (B + 1) := by
          calc P * B + r3 * B = (P + r3) * B := (Nat.add_mul ..).symm
            _ ≤ (P + r3 + 1) * (B + 1) := Nat.mul_le_mul (by omega) (by omega)
        have h1 : 960 * P * s * s ≤ 2000 * (P + 1) * (s + 1) * (s + 1) := by
          rw [show 960 * P * s * s = 960 * (P * s * s) by ring,
              show 2000 * (P + 1) * (s + 1) * (s + 1) = 2000 * ((P + 1) * (s + 1) * (s + 1)) by ring]
          exact Nat.mul_le_mul (by decide) hPs2
        have h2 : 480 * P * B + 640 * r3 * B ≤ 2000 * (P + r3 + 1) * (B + 1) := by
          rw [show 480 * P * B = 480 * (P * B) by ring, show 640 * r3 * B = 640 * (r3 * B) by ring,
              show 2000 * (P + r3 + 1) * (B + 1) = 2000 * ((P + r3 + 1) * (B + 1)) by ring]
          have := Nat.mul_le_mul_left 2000 hPB
          omega
        omega
      -- Execute body via opaque states (`exists_setReg`, O(1) kernel size!)
      obtain ⟨d1, hd1_eq, hd1_o, hd1_m, hd1_s, hd1_u⟩ := exists_setReg s' 7 (encZ (twoNetX j))
      obtain ⟨d2, hd2_eq, hd2_o, hd2_m, hd2_s, hd2_u⟩ := exists_setReg d1 8 (encZ (aZ j))
      obtain ⟨d3, hd3_eq, hd3_o, hd3_m, hd3_s, hd3_u⟩ := exists_setReg d2 9 (encZ (bZ j))
      obtain ⟨d4, hd4_eq, hd4_o, hd4_m, hd4_s, hd4_u⟩ := exists_setReg d3 15 (120 * P)
      obtain ⟨d5, hd5_eq, hd5_o, hd5_m, hd5_s, hd5_u⟩ := exists_setReg d4 8 (encZ (120 * (P : ℤ) * aZ j))
      obtain ⟨d6, hd6_eq, hd6_o, hd6_m, hd6_s, hd6_u⟩ := exists_setReg d5 8 (encZ (-(120 * (P : ℤ) * aZ j)))
      obtain ⟨d7, hd7_eq, hd7_o, hd7_m, hd7_s, hd7_u⟩ := exists_setReg d6 10 (encZ w02a)
      obtain ⟨d8, hd8_eq, hd8_o, hd8_m, hd8_s, hd8_u⟩ := exists_setReg d7 9 (encZ (3 * bZ j))
      obtain ⟨d9, hd9_eq, hd9_o, hd9_m, hd9_s, hd9_u⟩ := exists_setReg d8 9 (encZ (-(3 * bZ j)))
      obtain ⟨d10, hd10_eq, hd10_o, hd10_m, hd10_s, hd10_u⟩ := exists_setReg d9 9 (encZ (twoNetX j - 3 * bZ j))
      obtain ⟨d11, hd11_eq, hd11_o, hd11_m, hd11_s, hd11_u⟩ := exists_setReg d10 15 (40 * r3)
      obtain ⟨d12, hd12_eq, hd12_o, hd12_m, hd12_s, hd12_u⟩ := exists_setReg d11 9 (encZ (40 * (r3 : ℤ) * (twoNetX j - 3 * bZ j)))
      obtain ⟨d13, hd13_eq, hd13_o, hd13_m, hd13_s, hd13_u⟩ := exists_setReg d12 10 (encZ w02)
      obtain ⟨d14, hd14_eq, hd14_o, hd14_m, hd14_s, hd14_u⟩ := exists_setReg d13 15 (80 * r3)
      obtain ⟨d15, hd15_eq, hd15_o, hd15_m, hd15_s, hd15_u⟩ := exists_setReg d14 7 (encZ (80 * (r3 : ℤ) * twoNetX j))
      obtain ⟨d16, hd16_eq, hd16_o, hd16_m, hd16_s, hd16_u⟩ := exists_setReg d15 11 (encZ w03)
      obtain ⟨d17, hd17_eq, hd17_o, hd17_m, hd17_s, hd17_u⟩ := exists_setReg d16 12 (4 * j)
      have hd_mem : d1.mem = s'.mem ∧ d2.mem = s'.mem ∧ d3.mem = s'.mem ∧ d10.mem = s'.mem ∧ d13.mem = s'.mem ∧ d17.mem = s'.mem := by
        have m2 : d2.mem = s'.mem := hd2_m.trans hd1_m
        have m3 : d3.mem = s'.mem := hd3_m.trans m2
        have m10 : d10.mem = s'.mem := hd10_m.trans (hd9_m.trans (hd8_m.trans (hd7_m.trans (hd6_m.trans (hd5_m.trans (hd4_m.trans m3))))))
        have m13 : d13.mem = s'.mem := hd13_m.trans (hd12_m.trans (hd11_m.trans m10))
        have m17 : d17.mem = s'.mem := hd17_m.trans (hd16_m.trans (hd15_m.trans (hd14_m.trans m13)))
        exact ⟨hd1_m, m2, m3, m10, m13, m17⟩
      have hd17_out : d17.out = st.out :=
        hd17_o.trans (hd16_o.trans (hd15_o.trans (hd14_o.trans (hd13_o.trans (hd12_o.trans (hd11_o.trans (hd10_o.trans
        (hd9_o.trans (hd8_o.trans (hd7_o.trans (hd6_o.trans (hd5_o.trans (hd4_o.trans (hd3_o.trans (hd2_o.trans (hd1_o.trans ho))))))))))))))))
      have hd_unt : ∀ r : Fin 16, r ≠ 7 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 15 →
          d1.regs r = s'.regs r ∧ d2.regs r = s'.regs r ∧ d3.regs r = s'.regs r ∧ d6.regs r = s'.regs r ∧
          d10.regs r = s'.regs r ∧ d13.regs r = s'.regs r ∧ d15.regs r = s'.regs r ∧ d16.regs r = s'.regs r ∧ d17.regs r = s'.regs r := by
        intro r h7 h8 h9 h10 h11 h12 h15
        have e1 : d1.regs r = s'.regs r := hd1_u r h7
        have e2 : d2.regs r = s'.regs r := (hd2_u r h8).trans e1
        have e3 : d3.regs r = s'.regs r := (hd3_u r h9).trans e2
        have e4 : d4.regs r = s'.regs r := (hd4_u r h15).trans e3
        have e5 : d5.regs r = s'.regs r := (hd5_u r h8).trans e4
        have e6 : d6.regs r = s'.regs r := (hd6_u r h8).trans e5
        have e7 : d7.regs r = s'.regs r := (hd7_u r h10).trans e6
        have e8 : d8.regs r = s'.regs r := (hd8_u r h9).trans e7
        have e9 : d9.regs r = s'.regs r := (hd9_u r h9).trans e8
        have e10 : d10.regs r = s'.regs r := (hd10_u r h9).trans e9
        have e11 : d11.regs r = s'.regs r := (hd11_u r h15).trans e10
        have e12 : d12.regs r = s'.regs r := (hd12_u r h9).trans e11
        have e13 : d13.regs r = s'.regs r := (hd13_u r h10).trans e12
        have e14 : d14.regs r = s'.regs r := (hd14_u r h15).trans e13
        have e15 : d15.regs r = s'.regs r := (hd15_u r h7).trans e14
        have e16 : d16.regs r = s'.regs r := (hd16_u r h11).trans e15
        have e17 : d17.regs r = s'.regs r := (hd17_u r h12).trans e16
        exact ⟨e1, e2, e3, e6, e10, e13, e15, e16, e17⟩
      have h0d := hd_unt 0 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
      have h1d := hd_unt 1 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
      have h2d := hd_unt 2 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
      have h3d := hd_unt 3 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
      have h5d := hd_unt 5 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
      have h13d := hd_unt 13 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
      have h14d := hd_unt 14 (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl) (ne_of_beq_false rfl)
      have hd9_r7 : d9.regs 7 = encZ (twoNetX j) :=
        (hd9_u 7 (ne_of_beq_false rfl)).trans ((hd8_u 7 (ne_of_beq_false rfl)).trans ((hd7_u 7 (ne_of_beq_false rfl)).trans
        ((hd6_u 7 (ne_of_beq_false rfl)).trans ((hd5_u 7 (ne_of_beq_false rfl)).trans ((hd4_u 7 (ne_of_beq_false rfl)).trans
        ((hd3_u 7 (ne_of_beq_false rfl)).trans ((hd2_u 7 (ne_of_beq_false rfl)).trans hd1_s)))))))
      have hd14_r7 : d14.regs 7 = encZ (twoNetX j) :=
        (hd14_u 7 (ne_of_beq_false rfl)).trans ((hd13_u 7 (ne_of_beq_false rfl)).trans ((hd12_u 7 (ne_of_beq_false rfl)).trans
        ((hd11_u 7 (ne_of_beq_false rfl)).trans ((hd10_u 7 (ne_of_beq_false rfl)).trans hd9_r7))))
      have hd7_r9 : d7.regs 9 = encZ (bZ j) :=
        (hd7_u 9 (ne_of_beq_false rfl)).trans ((hd6_u 9 (ne_of_beq_false rfl)).trans ((hd5_u 9 (ne_of_beq_false rfl)).trans
        ((hd4_u 9 (ne_of_beq_false rfl)).trans hd3_s)))
      have hd12_r10 : d12.regs 10 = encZ w02a :=
        (hd12_u 10 (ne_of_beq_false rfl)).trans ((hd11_u 10 (ne_of_beq_false rfl)).trans ((hd10_u 10 (ne_of_beq_false rfl)).trans
        ((hd9_u 10 (ne_of_beq_false rfl)).trans ((hd8_u 10 (ne_of_beq_false rfl)).trans hd7_s))))
      have hB_V : 20 * B + 20 ≤ V := by
        have h1 : B + 1 ≤ (P + r3 + 1) * (B + 1) := Nat.le_mul_of_pos_left _ (by clear * -; omega)
        have h2 : 2000 * (P + r3 + 1) * (B + 1) = 2000 * ((P + r3 + 1) * (B + 1)) := by ring
        clear * - h1 h2 hV_big; omega
      have h320_640 : 320 * r3 * B ≤ 640 * r3 * B := by
        rw [show 320 * r3 * B = 320 * (r3 * B) by ring, show 640 * r3 * B = 640 * (r3 * B) by ring]
        clear * -; omega
      have hlenN_V : len + 8 + 3 * N + 20 ≤ V := by clear * - hV_big; omega
      have h2x_V : encZ (twoNetX j) ≤ V := by clear * - h2x_enc_le hB_V; omega
      have haZ_V : encZ (aZ j) ≤ V := by clear * - haZ_enc_le hB_V; omega
      have hbZ_V : encZ (bZ j) ≤ V := by clear * - hbZ_enc_le hB_V; omega
      have hout_def : outBase = len + 8 + 3 * N := rfl
      have hd1 := imp_assign_step (dst := 7) (e := .load (.add (.add (.reg 0) (.const 8)) (.reg 5))) (V := V) (M := M) hd1_eq
        (by simp only [RExpr.eval, hr0s, hr5s]; rw [hlo _ (by clear * - hj hout_def; omega), (hacc_mem j hj).1])
        (by simp only [RExpr.maxVal, RExpr.eval, hr0s, hr5s, max_le_iff]; rw [hlo _ (by clear * - hj hout_def; omega), (hacc_mem j hj).1]; clear * - hj hlenN_V h2x_V; omega)
      have hd2 := imp_assign_step (dst := 8) (e := .load (.add (.add (.reg 0) (.const 8)) (.add (.reg 2) (.reg 5)))) (V := V) (M := M) hd2_eq
        (by simp only [RExpr.eval, h0d.1, h2d.1, h5d.1, hr0s, hr2s, hr5s, hd_mem.1]; rw [show len + 8 + (N + j) = len + 8 + N + j by clear * -; omega, hlo _ (by clear * - hj hout_def; omega), (hacc_mem j hj).2.1])
        (by simp only [RExpr.maxVal, RExpr.eval, h0d.1, h2d.1, h5d.1, hr0s, hr2s, hr5s, hd_mem.1, max_le_iff]; rw [show len + 8 + (N + j) = len + 8 + N + j by clear * -; omega, hlo _ (by clear * - hj hout_def; omega), (hacc_mem j hj).2.1]; clear * - hj hlenN_V haZ_V; omega)
      have hd3 := imp_assign_step (dst := 9) (e := .load (.add (.add (.reg 0) (.const 8)) (.add (.mul (.const 2) (.reg 2)) (.reg 5)))) (V := V) (M := M) hd3_eq
        (by simp only [RExpr.eval, h0d.2.1, h2d.2.1, h5d.2.1, hr0s, hr2s, hr5s, hd_mem.2.1]; rw [show len + 8 + (2 * N + j) = len + 8 + 2 * N + j by clear * -; omega, hlo _ (by clear * - hj hout_def; omega), (hacc_mem j hj).2.2])
        (by simp only [RExpr.maxVal, RExpr.eval, h0d.2.1, h2d.2.1, h5d.2.1, hr0s, hr2s, hr5s, hd_mem.2.1, max_le_iff]; rw [show len + 8 + (2 * N + j) = len + 8 + 2 * N + j by clear * -; omega, hlo _ (by clear * - hj hout_def; omega), (hacc_mem j hj).2.2]; clear * - hj hlenN_V hbZ_V; omega)
      have hd4 := imp_assign_step (dst := 15) (e := .mul (.const 120) (.load (.add (.reg 0) (.const 2)))) (V := V) (M := M) hd4_eq
        (by simp only [RExpr.eval, h0d.2.2.1, hr0s, hd_mem.2.2.1]; rw [hlo _ (by clear * - hout_def; omega), hm_P])
        (by simp only [RExpr.maxVal, RExpr.eval, h0d.2.2.1, hr0s, hd_mem.2.2.1, max_le_iff]; rw [hlo _ (by clear * - hout_def; omega), hm_P]; clear * - hlenN_V hPV h120PV h2000V; omega)
      have hd5 : (encZScaleBImp 15 8 8).Run d4 d5 30 V M := by
        have heq : encZScaleNat (120 * P) (encZ (aZ j)) = encZ (120 * (P : ℤ) * aZ j) := by
          rw [encZScaleNat_eq_encZ, decZ_encZ]; push_cast; rfl
        rw [hd5_eq, ← heq]
        have hdiv : encZ (aZ j) / 2 = (aZ j).natAbs := by rw [← decZ_natAbs, decZ_encZ]
        exact encZScaleBImp_run hd4_s ((hd4_u 8 (ne_of_beq_false rfl)).trans ((hd3_u 8 (ne_of_beq_false rfl)).trans hd2_s)) (by
          rw [hdiv]
          have h1 : 120 * P * (aZ j).natAbs ≤ 240 * P * B := by
            calc 120 * P * (aZ j).natAbs ≤ 120 * P * (2 * B) := Nat.mul_le_mul_left _ haZ_b
              _ = 240 * P * B := by ring
          clear * - h1 h2_240 haZ_enc_le hB_V h120PV hV_sum; omega)
      have hd6 : (encZNegBImp 8 8).Run d5 d6 20 V M := by
        have heq : encZNegNat (encZ (120 * (P : ℤ) * aZ j)) = encZ (-(120 * (P : ℤ) * aZ j)) := by rw [encZNegNat_eq_encZ, decZ_encZ]
        rw [hd6_eq, ← heq]
        exact encZNegBImp_run hd5_s (by clear * - h120a_le hV_sum; omega)
      have hd7 : (encZAddBImp 1 8 10).Run d6 d7 50 V M := by
        have heq : encZAddNat (encZ wBase) (encZ (-(120 * (P : ℤ) * aZ j))) = encZ w02a := by
          rw [encZAddNat_eq_encZ, decZ_encZ, decZ_encZ, ← sub_eq_add_neg]
        rw [hd7_eq, ← heq]
        exact encZAddBImp_run (h1d.2.2.2.1.trans hr1s) hd6_s (by clear * - hwBase_enc h2_480 hneg120a_le hV_sum; omega)
      have hd8 : (encZScaleConstBImp 3 9 9).Run d7 d8 30 V M := by
        have heq : encZScaleNat 3 (encZ (bZ j)) = encZ (3 * bZ j) := by rw [encZScaleNat_eq_encZ, decZ_encZ]; rfl
        rw [hd8_eq, ← heq]
        have hdiv : encZ (bZ j) / 2 = (bZ j).natAbs := by rw [← decZ_natAbs, decZ_encZ]
        exact encZScaleConstBImp_run hd7_r9 (by rw [hdiv]; clear * - hbZ_b hbZ_enc_le hB_V; omega)
      have hd9 : (encZNegBImp 9 9).Run d8 d9 20 V M := by
        have heq : encZNegNat (encZ (3 * bZ j)) = encZ (-(3 * bZ j)) := by rw [encZNegNat_eq_encZ, decZ_encZ]
        rw [hd9_eq, ← heq]
        exact encZNegBImp_run hd8_s (by clear * - h3bZ_le hB_V; omega)
      have hd10 : (encZAddBImp 7 9 9).Run d9 d10 50 V M := by
        have heq : encZAddNat (encZ (twoNetX j)) (encZ (-(3 * bZ j))) = encZ (twoNetX j - 3 * bZ j) := by
          rw [encZAddNat_eq_encZ, decZ_encZ, decZ_encZ, ← sub_eq_add_neg]
        rw [hd10_eq, ← heq]
        exact encZAddBImp_run hd9_r7 hd9_s (by clear * - h2x_enc_le hneg3b_le hB_V; omega)
      have hd11 := imp_assign_step (dst := 15) (e := .mul (.const 40) (.load (.add (.reg 0) (.const 4)))) (V := V) (M := M) hd11_eq
        (by simp only [RExpr.eval, h0d.2.2.2.2.1, hr0s, hd_mem.2.2.2.1]; rw [hlo _ (by clear * - hout_def; omega), hm_r3])
        (by simp only [RExpr.maxVal, RExpr.eval, h0d.2.2.2.2.1, hr0s, hd_mem.2.2.2.1, max_le_iff]; rw [hlo _ (by clear * - hout_def; omega), hm_r3]; clear * - hlenN_V h80r3V h2000V; omega)
      have hd12 : (encZScaleBImp 15 9 9).Run d11 d12 30 V M := by
        have heq : encZScaleNat (40 * r3) (encZ (twoNetX j - 3 * bZ j)) = encZ (40 * (r3 : ℤ) * (twoNetX j - 3 * bZ j)) := by
          rw [encZScaleNat_eq_encZ, decZ_encZ]; push_cast; rfl
        rw [hd12_eq, ← heq]
        have hdiv : encZ (twoNetX j - 3 * bZ j) / 2 = (twoNetX j - 3 * bZ j).natAbs := by rw [← decZ_natAbs, decZ_encZ]
        have hxb_enc : encZ (twoNetX j - 3 * bZ j) ≤ 16 * B + 1 := by have := henc_le (twoNetX j - 3 * bZ j); clear * - this hxb3_bd; omega
        exact encZScaleBImp_run hd11_s ((hd11_u 9 (ne_of_beq_false rfl)).trans hd10_s) (by
          rw [hdiv]
          have h1 : 40 * r3 * (twoNetX j - 3 * bZ j).natAbs ≤ 320 * r3 * B := by
            calc 40 * r3 * (twoNetX j - 3 * bZ j).natAbs ≤ 40 * r3 * (8 * B) := Nat.mul_le_mul_left _ hxb3_bd
              _ = 320 * r3 * B := by ring
          clear * - h1 h2_320 hxb_enc hB_V h80r3V hV_sum; omega)
      have hd13 : (encZAddBImp 10 9 10).Run d12 d13 50 V M := by
        have heq : encZAddNat (encZ w02a) (encZ (40 * (r3 : ℤ) * (twoNetX j - 3 * bZ j))) = encZ w02 := by
          rw [encZAddNat_eq_encZ, decZ_encZ, decZ_encZ]
        rw [hd13_eq, ← heq]
        exact encZAddBImp_run hd12_r10 hd12_s (by clear * - hw02a_le h40r_enc_le hV_sum; omega)
      have hd14 := imp_assign_step (dst := 15) (e := .mul (.const 80) (.load (.add (.reg 0) (.const 4)))) (V := V) (M := M) hd14_eq
        (by simp only [RExpr.eval, h0d.2.2.2.2.2.1, hr0s, hd_mem.2.2.2.2.1]; rw [hlo _ (by clear * - hout_def; omega), hm_r3])
        (by simp only [RExpr.maxVal, RExpr.eval, h0d.2.2.2.2.2.1, hr0s, hd_mem.2.2.2.2.1, max_le_iff]; rw [hlo _ (by clear * - hout_def; omega), hm_r3]; clear * - hlenN_V h80r3V h2000V; omega)
      have hd15 : (encZScaleBImp 15 7 7).Run d14 d15 30 V M := by
        have heq : encZScaleNat (80 * r3) (encZ (twoNetX j)) = encZ (80 * (r3 : ℤ) * twoNetX j) := by
          rw [encZScaleNat_eq_encZ, decZ_encZ]; push_cast; rfl
        rw [hd15_eq, ← heq]
        have hdiv : encZ (twoNetX j) / 2 = (twoNetX j).natAbs := by rw [← decZ_natAbs, decZ_encZ]
        exact encZScaleBImp_run hd14_s hd14_r7 (by
          rw [hdiv]
          have h1 : 80 * r3 * (twoNetX j).natAbs ≤ 160 * r3 * B := by
            calc 80 * r3 * (twoNetX j).natAbs ≤ 80 * r3 * (2 * B) := Nat.mul_le_mul_left _ h2x_b
              _ = 160 * r3 * B := by ring
          clear * - h1 h2_160 h320_640 h2x_enc_le hB_V h80r3V hV_sum; omega)
      have hd16 : (encZAddBImp 1 7 11).Run d15 d16 50 V M := by
        have heq : encZAddNat (encZ wBase) (encZ (80 * (r3 : ℤ) * twoNetX j)) = encZ w03 := by
          rw [encZAddNat_eq_encZ, decZ_encZ, decZ_encZ]
        rw [hd16_eq, ← heq]
        exact encZAddBImp_run (h1d.2.2.2.2.2.2.1.trans hr1s) hd15_s (by clear * - hwBase_enc h2_480 h80r_enc_le h320_640 hV_sum; omega)
      have hd17 := imp_assign_step (dst := 12) (e := .mul (.const 4) (.reg 5)) (V := V) (M := M) hd17_eq
        (by simp only [RExpr.eval, h5d.2.2.2.2.2.2.2.1, hr5s])
        (by simp only [RExpr.maxVal, RExpr.eval, h5d.2.2.2.2.2.2.2.1, hr5s, max_le_iff]; clear * - hj hV_big; omega)
      have hd17_r0 : d17.regs 0 = len := h0d.2.2.2.2.2.2.2.2.trans hr0s
      have hd17_r1 : d17.regs 1 = encZ wBase := h1d.2.2.2.2.2.2.2.2.trans hr1s
      have hd17_r2 : d17.regs 2 = N := h2d.2.2.2.2.2.2.2.2.trans hr2s
      have hd17_r3 : d17.regs 3 = E := h3d.2.2.2.2.2.2.2.2.trans hr3s
      have hd17_r10 : d17.regs 10 = encZ w02 :=
        (hd17_u 10 (ne_of_beq_false rfl)).trans ((hd16_u 10 (ne_of_beq_false rfl)).trans ((hd15_u 10 (ne_of_beq_false rfl)).trans
        ((hd14_u 10 (ne_of_beq_false rfl)).trans hd13_s)))
      have hd17_r11 : d17.regs 11 = encZ w03 := (hd17_u 11 (ne_of_beq_false rfl)).trans hd16_s
      have hd17_r12 : d17.regs 12 = 4 * j := hd17_s
      have hd17_r13 : d17.regs 13 = outBase := h13d.2.2.2.2.2.2.2.2.trans hr13s
      have hd17_r14 : d17.regs 14 = (acc ++ (List.range j).flatMap intraBlock).length := h14d.2.2.2.2.2.2.2.2.trans hr14s
      have hd17_mem : d17.mem = s'.mem := hd_mem.2.2.2.2.2
      have h4j3_V : 4 * j + 3 ≤ V := by clear * - hj hV_big; omega
      have hwB_V : encZ wBase ≤ V := by clear * - hwBase_enc h2_480 hV_sum; omega
      have hw02_V : encZ w02 ≤ V := by clear * - hw02_le hV_sum; omega
      have hw03_V : encZ w03 ≤ V := by clear * - hw03_le h320_640 hV_sum; omega
      obtain ⟨d18, hd18_run, hd18_o, hd18_r14, hd18_rg, hd18_lo, hd18_hi⟩ := pushOutList_run_append
        [ .reg 12, .add (.reg 12) (.const 1), .reg 1,
          .reg 12, .add (.reg 12) (.const 2), .reg 10,
          .reg 12, .add (.reg 12) (.const 3), .reg 11,
          .add (.reg 12) (.const 1), .add (.reg 12) (.const 2), .reg 1,
          .add (.reg 12) (.const 1), .add (.reg 12) (.const 3), .reg 1,
          .add (.reg 12) (.const 2), .add (.reg 12) (.const 3), .reg 1 ]
        d17 outBase (acc ++ (List.range j).flatMap intraBlock) (intraBlock j) V M hd17_r13 hd17_r14
        (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
        (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
        (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
              (simp only [RExpr.maxVal, RExpr.eval, hd17_r1, hd17_r10, hd17_r11, hd17_r12]; (repeat' apply max_le); all_goals (clear * - h4j3_V hwB_V hw02_V hw03_V; omega)))
        (by simp only [List.map_cons, List.map_nil, RExpr.eval, hd17_r1, hd17_r10, hd17_r11, hd17_r12]; dsimp only [intraBlock, w02, w02a, w03])
        (by simp only [List.length_append, hib_len, intraBlock, List.length_cons, List.length_nil, outBase]; clear * - hj hV_big; omega)
        (by simp only [List.length_append, hib_len, intraBlock, List.length_cons, List.length_nil, outBase]; clear * - hj hM; omega)
        (by intro idx hidx; rw [hd17_mem]; exact hhi idx hidx)
      have happ : acc ++ (List.range j).flatMap intraBlock ++ intraBlock j = acc ++ (List.range (j + 1)).flatMap intraBlock := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      have hbody := hd1.seq (hd2.seq (hd3.seq (hd4.seq (hd5.seq (hd6.seq (hd7.seq (hd8.seq (hd9.seq
        (hd10.seq (hd11.seq (hd12.seq (hd13.seq (hd14.seq (hd15.seq (hd16.seq (hd17.seq (hd18_run.seq (BImp.Run.skip _ V M))))))))))))))))))
      refine ⟨d18, hbody.mono (by simp [RExpr.steps]) le_rfl le_rfl, ?_⟩
      refine ⟨hd18_o.trans hd17_out,
        by simp [ImpState.setReg, hd18_rg 0 (ne_of_beq_false rfl), hd17_r0],
        by simp [ImpState.setReg, hd18_rg 1 (ne_of_beq_false rfl), hd17_r1],
        by simp [ImpState.setReg, hd18_rg 2 (ne_of_beq_false rfl), hd17_r2],
        by simp [ImpState.setReg, hd18_rg 3 (ne_of_beq_false rfl), hd17_r3],
        by simp [ImpState.setReg],
        by simp [ImpState.setReg, hd18_rg 13 (ne_of_beq_false rfl), hd17_r13],
        by simp [ImpState.setReg, hd18_r14, happ],
        fun idx hidx => by simp only [ImpState.setReg]; rw [hd18_lo idx (by omega), hd17_mem]; exact hlo idx hidx,
        fun idx hidx => by
          simp only [ImpState.setReg]
          have hidx' : idx < (acc ++ (List.range j).flatMap intraBlock ++ intraBlock j).length := by rwa [happ]
          exact (hd18_hi idx hidx').trans (by congr 1)⟩)
  have hfull : cmpEmitIntraPassBImp.Run st uf (640 * N + 100) V M :=
    (hp1.seq (hp2.seq (hp3.seq (hp4.seq (hp5.seq (hp6.seq (huf_run.seq (BImp.Run.skip _ V M)))))))).mono
      (by clear * -; simp only [RExpr.steps]; omega) le_rfl le_rfl
  rcases huf_inv with ⟨ho, hr0', _, hr2', hr3', _, hr13', hr14', hlo, hhi⟩
  rw [← hintra_eq] at hr14' hhi
  exact ⟨uf, hfull, ho, hr0', hr2', hr3', hr13', hr14', hlo, hhi⟩

/-- Pass 7 of Stage 6: emit all inter-block edges over `j < E`, then patch `mem[r13 + 1] := (r14 - 5 - 8 * r2) / 3`! -/
def cmpEmitInterPassBImp : BImp :=
  bSeq [
    .forLoop 5 6 (.reg 3) (bSeq [
      .assign 7 (.add (.const 5) (.add (.mul (.const 4) (.reg 2)) (.mul (.const 5) (.reg 5)))),
      .assign 8 (.mul (.const 4) (.load (.reg 7))),
      .assign 9 (.mul (.const 4) (.load (.add (.reg 7) (.const 1)))),
      .assign 10 (.load (.add (.reg 7) (.const 2))),
      .assign 11 (.load (.add (.reg 7) (.const 3))),
      .assign 12 (.load (.add (.reg 7) (.const 4))),
      .assign 15 (.div (.reg 12) (.const 2)),
      .ifNz (.reg 10)
        (.ifNz (.reg 11)
          (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.reg 15))
            (.assign 1 (.div (.mul (.reg 15) (.load (.add (.reg 0) (.const 3)))) (.const 80)))
            (.assign 1 (.mul (.reg 15) (.load (.add (.reg 0) (.const 3))))))
          (.assign 1 (.mul (.reg 15) (.load (.add (.reg 0) (.const 5))))))
        (.ifNz (.reg 11)
          (.assign 1 (.mul (.reg 15) (.load (.add (.reg 0) (.const 5)))))
          (.assign 1 (.mul (.mul (.const 3) (.reg 15)) (.load (.add (.reg 0) (.const 3)))))),
      .sqrt 1 7 4 15,
      .ifNz (.reg 7)
        (bSeq [
          .assign 4 (.load (.add (.reg 0) (.const 1))),
          .assign 15 (.mul (.const 480) (.reg 4)),
          .assign 15 (.mul (.reg 15) (.reg 7)),
          .ifNz (.reg 10)
            (.ifNz (.reg 11)
              (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
                (pushOutList [
                  .reg 8, .reg 9, .mul (.const 70) (.reg 15),
                  .add (.reg 8) (.const 1), .add (.reg 9) (.const 1), .mul (.const 10) (.reg 15),
                  .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .add (.mul (.const 6) (.reg 15)) (.const 1),
                  .add (.reg 8) (.const 3), .add (.reg 9) (.const 3), .mul (.const 10) (.reg 15)])
                (pushOutList [
                  .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                  .add (.reg 8) (.const 1), .add (.reg 9) (.const 1), .add (.mul (.const 4) (.reg 15)) (.const 1),
                  .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15)]))
              (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
                (pushOutList [
                  .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                  .add (.reg 8) (.const 3), .add (.reg 9) (.const 2), .add (.mul (.const 2) (.reg 15)) (.const 1),
                  .add (.reg 8) (.const 1), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15)])
                (pushOutList [
                  .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                  .add (.reg 8) (.const 3), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15),
                  .add (.reg 8) (.const 1), .add (.reg 9) (.const 2), .add (.mul (.const 2) (.reg 15)) (.const 1)])))
            (.ifNz (.reg 11)
              (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
                (pushOutList [
                  .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                  .add (.reg 8) (.const 2), .add (.reg 9) (.const 3), .add (.mul (.const 2) (.reg 15)) (.const 1),
                  .add (.reg 8) (.const 2), .add (.reg 9) (.const 1), .mul (.const 2) (.reg 15)])
                (pushOutList [
                  .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                  .add (.reg 8) (.const 2), .add (.reg 9) (.const 3), .mul (.const 2) (.reg 15),
                  .add (.reg 8) (.const 2), .add (.reg 9) (.const 1), .add (.mul (.const 2) (.reg 15)) (.const 1)]))
              (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
                (pushOutList [
                  .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                  .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15)])
                (pushOutList [
                  .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                  .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .add (.mul (.const 2) (.reg 15)) (.const 1)])))
        ])
        .skip
    ]),
    .assign 1 (.sub (.sub (.reg 14) (.const 5)) (.mul (.const 8) (.reg 2))),
    .store (.add (.reg 13) (.const 1)) (.div (.reg 1) (.const 3))
  ]

lemma cmpEmitInterPassBImp_ok : cmpEmitInterPassBImp.ok = true := by decide

def cmpRad (P2 r3_2 : ℕ) (p1b p2b sgn : Bool) (cAbs : ℕ) : ℕ :=
  match p1b, p2b, sgn with
  | false, false, _     => 3 * cAbs * P2
  | false, true,  _     => cAbs * r3_2
  | true,  false, _     => cAbs * r3_2
  | true,  true,  true  => cAbs * P2
  | true,  true,  false => (cAbs * P2) / 80

set_option maxHeartbeats 1600000 in
lemma cmpEmitInterPassBImp_run {st : ImpState} {xs : List ℕ} {Rz : RealXZInt}
    {s P2 r3_2 maxRad : ℕ} {acc : List ℕ} {V M : ℕ}
    (hdec : natListToRealXZInt? xs = some Rz) (hs_pos : 0 < s)
    (hr0 : st.regs 0 = xs.length) (hr2 : st.regs 2 = Rz.N) (hr3 : st.regs 3 = Rz.twoLocal.length)
    (hr13 : st.regs 13 = xs.length + 8 + 3 * Rz.N) (hr14 : st.regs 14 = acc.length)
    (hacc_ge : 5 + 8 * Rz.N ≤ acc.length)
    (hmem_in : ∀ j (hj : j < xs.length), memRead st.mem j = xs[j])
    (hm_s : memRead st.mem (xs.length + 1) = s) (hm_P2 : memRead st.mem (xs.length + 3) = P2)
    (hm_r32 : memRead st.mem (xs.length + 5) = r3_2)
    (hout_acc : ∀ j (hj : j < acc.length), memRead st.mem (xs.length + 8 + 3 * Rz.N + j) = acc[j])
    (hV_rad : ∀ j (hj : j < Rz.twoLocal.length),
      let cAbs := (Rz.twoLocal[j]'hj).2.2.2.2.natAbs
      3 * cAbs * P2 ≤ maxRad ∧ cAbs * r3_2 ≤ maxRad)
    (hV_big : (maxRad + 1) ^ 2 + 2 ≤ V ∧ 40000 * s * (Nat.sqrt maxRad + 1) + 4 * Rz.N + 20 ≤ V ∧
      xs.length + 8 + 3 * Rz.N + acc.length + 12 * Rz.twoLocal.length + 20 ≤ V ∧
      P2 ≤ V ∧ r3_2 ≤ V ∧ ∀ x ∈ xs, 4 * x + 20 ≤ V)
    (hM : xs.length + 8 + 3 * Rz.N + acc.length + 12 * Rz.twoLocal.length ≤ M) :
    let N := Rz.N
    let E := Rz.twoLocal.length
    let outBase := xs.length + 8 + 3 * N
    let interFlat : List ℕ := (Rz.twoLocal.flatMap fun t =>
      let a := cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs
      if a = 0 then []
      else (cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e =>
        (4 * t.1 + e.1, 4 * t.2.1 + e.2.1, ((480 * s * a : ℕ) : ℤ) * e.2.2)).flatMap
        fun e => [e.1, e.2.1, encZ e.2.2]
    ∃ st' : ImpState,
      cmpEmitInterPassBImp.Run st st' (E * (40 * (Nat.log 2 (maxRad + 1) + 2) + 320) + 40) V M ∧
      st'.out = st.out ∧
      st'.regs 13 = outBase ∧ st'.regs 14 = (acc ++ interFlat).length ∧
      (∀ j (hj : j < (acc ++ interFlat).length),
        memRead st'.mem (outBase + j) = if j = 1 then ((acc ++ interFlat).length - 5 - 8 * N) / 3 else (acc ++ interFlat)[j]) := by
  intro N E outBase interFlat
  obtain ⟨h5, hlen_eq, hN_eq, hE_eq, _, _, _, _, _, _, htwo_eq, hall⟩ := natListToRealXZInt?_eq_some hdec
  have hmem_getD : ∀ j, j < xs.length → memRead st.mem j = xs[j]?.getD 0 := fun j hj => by
    rw [hmem_in j hj, List.getElem?_eq_getElem hj]; rfl
  rcases hV_big with ⟨hV_sq, hV_w, hV_out, hV_P2, hV_r32, hVx⟩
  have hV_j : ∀ j, j < xs.length → 4 * (xs[j]?.getD 0) + 20 ≤ V := fun j hj => by
    rw [List.getElem?_eq_getElem hj, Option.getD_some]; exact hVx _ (List.getElem_mem hj)
  let termFlat (t : ℕ × ℕ × Bool × Bool × ℤ) : List ℕ :=
    let a := cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs
    if a = 0 then []
    else ((cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e =>
      (4 * t.1 + e.1, 4 * t.2.1 + e.2.1, ((480 * s * a : ℕ) : ℤ) * e.2.2)).flatMap fun e => [e.1, e.2.1, encZ e.2.2]
  have hinter_eq : interFlat = Rz.twoLocal.flatMap termFlat := by
    dsimp only [interFlat, termFlat]; rw [List.flatMap_assoc]; congr 1; funext t; split_ifs <;> rfl
  have htf_len : ∀ t, (termFlat t).length ≤ 12 := fun t => by
    dsimp only [termFlat]; split_ifs
    · simp
    · rcases t with ⟨u, v, p1, p2, c⟩; cases p1 <;> cases p2 <;> cases decide (0 ≤ c) <;> simp [cmpAlphaEntries]
  have htake_len : ∀ k, ((Rz.twoLocal.take k).flatMap termFlat).length ≤ 12 * k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hk : k < Rz.twoLocal.length
      · rw [List.take_succ, List.getElem?_eq_getElem hk, Option.toList_some, List.flatMap_append, List.flatMap_singleton, List.length_append]
        have := htf_len (Rz.twoLocal[k]'hk); omega
      · rw [List.take_of_length_le (by omega)] at ih
        rw [List.take_of_length_le (by omega)]; omega
  have henc_pos : ∀ (w k : ℕ), 0 < w → 0 < k → encZ ((w : ℤ) * (k : ℤ)) = 2 * k * w := fun w k _ _ => by
    have : ((w : ℤ) * (k : ℤ)) = ((k * w : ℕ) : ℤ) := by push_cast; ring
    rw [this, encZ_ofNat]; ring
  have henc_neg : ∀ (w k : ℕ), 0 < w → 0 < k → encZ ((w : ℤ) * (-(k : ℤ))) = 2 * k * w + 1 := fun w k hw hk => by
    have hlt0 : (w : ℤ) * (-(k : ℤ)) < 0 := mul_neg_of_pos_of_neg (Int.natCast_pos.mpr hw) (neg_lt_zero.mpr (Int.natCast_pos.mpr hk))
    unfold encZ; rw [if_pos hlt0, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_natCast]; ring
  let Inv (k : ℕ) (s' : ImpState) : Prop :=
    s'.out = st.out ∧ s'.regs 0 = xs.length ∧ s'.regs 2 = N ∧ s'.regs 3 = E ∧
    s'.regs 5 = k ∧ s'.regs 13 = outBase ∧ s'.regs 14 = (acc ++ (Rz.twoLocal.take k).flatMap termFlat).length ∧
    (∀ j, j < outBase → memRead s'.mem j = memRead st.mem j) ∧
    (∀ j (hj : j < (acc ++ (Rz.twoLocal.take k).flatMap termFlat).length),
      memRead s'.mem (outBase + j) = (acc ++ (Rz.twoLocal.take k).flatMap termFlat)[j])
  set K_step := 40 * (Nat.log 2 (maxRad + 1) + 2) + 310
  obtain ⟨u1, hu1_inv, hu1_run⟩ := BImp.Run.forLoop (i := 5) (limReg := 6) (lim := .reg 3)
    (body := bSeq [
      .assign 7 (.add (.const 5) (.add (.mul (.const 4) (.reg 2)) (.mul (.const 5) (.reg 5)))),
      .assign 8 (.mul (.const 4) (.load (.reg 7))),
      .assign 9 (.mul (.const 4) (.load (.add (.reg 7) (.const 1)))),
      .assign 10 (.load (.add (.reg 7) (.const 2))),
      .assign 11 (.load (.add (.reg 7) (.const 3))),
      .assign 12 (.load (.add (.reg 7) (.const 4))),
      .assign 15 (.div (.reg 12) (.const 2)),
      .ifNz (.reg 10)
        (.ifNz (.reg 11)
          (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.reg 15))
            (.assign 1 (.div (.mul (.reg 15) (.load (.add (.reg 0) (.const 3)))) (.const 80)))
            (.assign 1 (.mul (.reg 15) (.load (.add (.reg 0) (.const 3))))))
          (.assign 1 (.mul (.reg 15) (.load (.add (.reg 0) (.const 5))))))
        (.ifNz (.reg 11)
          (.assign 1 (.mul (.reg 15) (.load (.add (.reg 0) (.const 5)))))
          (.assign 1 (.mul (.mul (.const 3) (.reg 15)) (.load (.add (.reg 0) (.const 3)))))),
      .sqrt 1 7 4 15,
      .ifNz (.reg 7)
        (bSeq [
          .assign 4 (.load (.add (.reg 0) (.const 1))),
          .assign 15 (.mul (.const 480) (.reg 4)),
          .assign 15 (.mul (.reg 15) (.reg 7)),
          .ifNz (.reg 10)
            (.ifNz (.reg 11)
              (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
                (pushOutList [
                  .reg 8, .reg 9, .mul (.const 70) (.reg 15),
                  .add (.reg 8) (.const 1), .add (.reg 9) (.const 1), .mul (.const 10) (.reg 15),
                  .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .add (.mul (.const 6) (.reg 15)) (.const 1),
                  .add (.reg 8) (.const 3), .add (.reg 9) (.const 3), .mul (.const 10) (.reg 15)])
                (pushOutList [
                  .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                  .add (.reg 8) (.const 1), .add (.reg 9) (.const 1), .add (.mul (.const 4) (.reg 15)) (.const 1),
                  .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15)]))
              (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
                (pushOutList [
                  .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                  .add (.reg 8) (.const 3), .add (.reg 9) (.const 2), .add (.mul (.const 2) (.reg 15)) (.const 1),
                  .add (.reg 8) (.const 1), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15)])
                (pushOutList [
                  .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                  .add (.reg 8) (.const 3), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15),
                  .add (.reg 8) (.const 1), .add (.reg 9) (.const 2), .add (.mul (.const 2) (.reg 15)) (.const 1)])))
            (.ifNz (.reg 11)
              (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
                (pushOutList [
                  .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                  .add (.reg 8) (.const 2), .add (.reg 9) (.const 3), .add (.mul (.const 2) (.reg 15)) (.const 1),
                  .add (.reg 8) (.const 2), .add (.reg 9) (.const 1), .mul (.const 2) (.reg 15)])
                (pushOutList [
                  .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                  .add (.reg 8) (.const 2), .add (.reg 9) (.const 3), .mul (.const 2) (.reg 15),
                  .add (.reg 8) (.const 2), .add (.reg 9) (.const 1), .add (.mul (.const 2) (.reg 15)) (.const 1)]))
              (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
                (pushOutList [
                  .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                  .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15)])
                (pushOutList [
                  .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                  .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .add (.mul (.const 2) (.reg 15)) (.const 1)])))])
        .skip])
    (s := st) (N := E) (K := K_step) (V := V) (M := M) Inv
    (by simp [RExpr.eval, hr3, E]) (by simp [RExpr.maxVal, hr3]; omega) (by omega)
    (by refine ⟨rfl, by simp [ImpState.setReg, hr0], by simp [ImpState.setReg, hr2, N], by simp [ImpState.setReg, hr3, E],
          by simp [ImpState.setReg], by simp [ImpState.setReg, hr13, outBase, N], by simp [ImpState.setReg, hr14],
          fun _ _ => rfl, fun j hj => by simp only [List.take_zero, List.flatMap_nil, List.append_nil] at hj ⊢; exact hout_acc j hj⟩)
    (fun j hj s' hinv => by
      rcases hinv with ⟨ho, hr0s, hr2s, hr3s, hr5s, hr13s, hr14s, hlo, hhi⟩
      set base := 5 + 4 * N + 5 * j
      set u := xs[base]?.getD 0
      set v := xs[base + 1]?.getD 0
      set p1n := xs[base + 2]?.getD 0
      set p2n := xs[base + 3]?.getD 0
      set cEnc := xs[base + 4]?.getD 0
      set cAbs := cEnc / 2
      let p1b : Bool := p1n != 0
      let p2b : Bool := p2n != 0
      let sgn : Bool := decide (0 ≤ decZ cEnc)
      have htj : Rz.twoLocal[j]'hj = (u, v, p1b, p2b, decZ cEnc) := by
        have h := congrArg (fun l => l[j]?) htwo_eq
        simp only [List.getElem?_eq_getElem hj, List.getElem?_map, List.getElem?_range (show j < Rz.twoLocal.length from hj),
          Option.map_some, Option.some.injEq] at h
        exact h
      have hcAbs_eq : (Rz.twoLocal[j]'hj).2.2.2.2.natAbs = cAbs := by rw [htj]; exact decZ_natAbs cEnc
      have ⟨hrad1, hrad2⟩ := hV_rad j hj
      rw [hcAbs_eq] at hrad1 hrad2
      have hmaxRad_V : maxRad ≤ V := le_trans (by
        have : maxRad ≤ (maxRad + 1) * (maxRad + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
        rw [sq]; omega) hV_sq
      have hVu : 4 * u + 20 ≤ V := hV_j base (by omega)
      have hVv : 4 * v + 20 ≤ V := hV_j (base + 1) (by omega)
      have hVp1 : 4 * p1n + 20 ≤ V := hV_j (base + 2) (by omega)
      have hVp2 : 4 * p2n + 20 ≤ V := hV_j (base + 3) (by omega)
      have hVc : 4 * cEnc + 20 ≤ V := hV_j (base + 4) (by omega)
      -- Load `base, 4*u, 4*v, p1n, p2n, cEnc, cAbs`
      let q0 := s'.setReg 7 base
      let q1 := q0.setReg 8 (4 * u)
      let q2 := q1.setReg 9 (4 * v)
      let q3 := q2.setReg 10 p1n
      let q4 := q3.setReg 11 p2n
      let q5 := q4.setReg 12 cEnc
      let q6 := q5.setReg 15 cAbs
      have hl0 := BImp.Run.assign (dst := 7) (e := .add (.const 5) (.add (.mul (.const 4) (.reg 2)) (.mul (.const 5) (.reg 5)))) (s := s') (v := base) (V := V) (M := M)
        (by simp [RExpr.eval, hr2s, hr5s, base]; omega) (by simp only [RExpr.maxVal, RExpr.eval, hr2s, hr5s]; (repeat' apply max_le); all_goals omega)
      have hq0_r7 : q0.regs 7 = base := by simp only [q0, ImpState.setReg, Function.update_self]
      have hq0_mem : q0.mem = s'.mem := rfl
      have hl1 := BImp.Run.assign (dst := 8) (e := .mul (.const 4) (.load (.reg 7))) (s := q0) (v := 4 * u) (V := V) (M := M)
        (by simp only [RExpr.eval, hq0_r7, hq0_mem, hlo base (by omega), hmem_getD base (by omega), u])
        (by simp only [RExpr.maxVal, RExpr.eval, hq0_r7, hq0_mem, hlo base (by omega), hmem_getD base (by omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; omega))
      have hq1_r7 : q1.regs 7 = base := by simp only [q1, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (7 : Fin 16) ≠ 8), hq0_r7]
      have hq1_mem : q1.mem = s'.mem := rfl
      have hl2 := BImp.Run.assign (dst := 9) (e := .mul (.const 4) (.load (.add (.reg 7) (.const 1)))) (s := q1) (v := 4 * v) (V := V) (M := M)
        (by simp only [RExpr.eval, hq1_r7, hq1_mem, hlo (base + 1) (by omega), hmem_getD (base + 1) (by omega), v])
        (by simp only [RExpr.maxVal, RExpr.eval, hq1_r7, hq1_mem, hlo (base + 1) (by omega), hmem_getD (base + 1) (by omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; omega))
      have hq2_r7 : q2.regs 7 = base := by simp only [q2, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (7 : Fin 16) ≠ 9), hq1_r7]
      have hq2_mem : q2.mem = s'.mem := rfl
      have hl3 := BImp.Run.assign (dst := 10) (e := .load (.add (.reg 7) (.const 2))) (s := q2) (v := p1n) (V := V) (M := M)
        (by simp only [RExpr.eval, hq2_r7, hq2_mem, hlo (base + 2) (by omega), hmem_getD (base + 2) (by omega), p1n])
        (by simp only [RExpr.maxVal, RExpr.eval, hq2_r7, hq2_mem, hlo (base + 2) (by omega), hmem_getD (base + 2) (by omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; omega))
      have hq3_r7 : q3.regs 7 = base := by simp only [q3, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (7 : Fin 16) ≠ 10), hq2_r7]
      have hq3_mem : q3.mem = s'.mem := rfl
      have hl4 := BImp.Run.assign (dst := 11) (e := .load (.add (.reg 7) (.const 3))) (s := q3) (v := p2n) (V := V) (M := M)
        (by simp only [RExpr.eval, hq3_r7, hq3_mem, hlo (base + 3) (by omega), hmem_getD (base + 3) (by omega), p2n])
        (by simp only [RExpr.maxVal, RExpr.eval, hq3_r7, hq3_mem, hlo (base + 3) (by omega), hmem_getD (base + 3) (by omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; omega))
      have hq4_r7 : q4.regs 7 = base := by simp only [q4, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (7 : Fin 16) ≠ 11), hq3_r7]
      have hq4_mem : q4.mem = s'.mem := rfl
      have hl5 := BImp.Run.assign (dst := 12) (e := .load (.add (.reg 7) (.const 4))) (s := q4) (v := cEnc) (V := V) (M := M)
        (by simp only [RExpr.eval, hq4_r7, hq4_mem, hlo (base + 4) (by omega), hmem_getD (base + 4) (by omega), cEnc])
        (by simp only [RExpr.maxVal, RExpr.eval, hq4_r7, hq4_mem, hlo (base + 4) (by omega), hmem_getD (base + 4) (by omega)]; (repeat' apply max_le); all_goals (change _ ≤ V; omega))
      have hq5_r12 : q5.regs 12 = cEnc := by simp only [q5, ImpState.setReg, Function.update_self]
      have hl6 := BImp.Run.assign (dst := 15) (e := .div (.reg 12) (.const 2)) (s := q5) (v := cAbs) (V := V) (M := M)
        (by simp only [RExpr.eval, hq5_r12, cAbs]) (by simp only [RExpr.maxVal, RExpr.eval, hq5_r12]; (repeat' apply max_le); all_goals omega)
      have hq6_r0 : q6.regs 0 = xs.length := by simp [q6, q5, q4, q3, q2, q1, q0, ImpState.setReg, hr0s]
      have hq6_r8 : q6.regs 8 = 4 * u := by simp [q6, q5, q4, q3, q2, q1, ImpState.setReg]
      have hq6_r9 : q6.regs 9 = 4 * v := by simp [q6, q5, q4, q3, q2, ImpState.setReg]
      have hq6_r10 : q6.regs 10 = p1n := by simp [q6, q5, q4, q3, ImpState.setReg]
      have hq6_r11 : q6.regs 11 = p2n := by simp [q6, q5, q4, ImpState.setReg]
      have hq6_r12 : q6.regs 12 = cEnc := by simp [q6, q5, ImpState.setReg]
      have hq6_r15 : q6.regs 15 = cAbs := by simp [q6, ImpState.setReg]
      have hq6_mem : q6.mem = s'.mem := rfl
      -- Compute radicand `rad` matching `cmpAmpNat`
      let rad : ℕ := cmpRad P2 r3_2 p1b p2b sgn cAbs
      have hrad_le : rad ≤ maxRad := by
        have hcP2 : cAbs * P2 ≤ 3 * cAbs * P2 := by rw [show 3 * cAbs * P2 = 3 * (cAbs * P2) by ring]; omega
        dsimp only [rad, cmpRad]; cases p1b <;> cases p2b <;> cases sgn
        · exact hrad1
        · exact hrad1
        · exact hrad2
        · exact hrad2
        · exact hrad2
        · exact hrad2
        · exact le_trans (Nat.div_le_self _ _) (le_trans hcP2 hrad1)
        · exact le_trans hcP2 hrad1
      have ha_eq : Nat.sqrt rad = cmpAmpNat P2 r3_2 p1b p2b sgn cAbs := by
        dsimp only [rad, cmpRad, cmpAmpNat]; cases p1b <;> cases p2b <;> cases sgn <;> rfl
      have hsgn_iff : cEnc % 2 * cAbs ≠ 0 ↔ sgn = false := by
        dsimp only [sgn, cAbs]
        rw [← decZ_lt_zero_iff cEnc, decide_eq_false_iff_not]; omega
      have hneg_V : (RExpr.mul (.mod (.reg 12) (.const 2)) (.reg 15)).maxVal q6.regs q6.mem ≤ V := by
        simp only [RExpr.maxVal, RExpr.eval, hq6_r12, hq6_r15]
        have : cEnc % 2 * cAbs ≤ cEnc := by
          have hlt2 : cEnc % 2 ≤ 1 := by omega
          calc cEnc % 2 * cAbs ≤ 1 * cAbs := Nat.mul_le_mul_right _ hlt2
            _ ≤ cEnc := by dsimp only [cAbs]; omega
        (repeat' apply max_le); all_goals omega
      let q7 := q6.setReg 1 rad
      have hrad_run : (BImp.ifNz (.reg 10)
          (.ifNz (.reg 11)
            (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.reg 15))
              (.assign 1 (.div (.mul (.reg 15) (.load (.add (.reg 0) (.const 3)))) (.const 80)))
              (.assign 1 (.mul (.reg 15) (.load (.add (.reg 0) (.const 3))))))
            (.assign 1 (.mul (.reg 15) (.load (.add (.reg 0) (.const 5))))))
          (.ifNz (.reg 11)
            (.assign 1 (.mul (.reg 15) (.load (.add (.reg 0) (.const 5)))))
            (.assign 1 (.mul (.mul (.const 3) (.reg 15)) (.load (.add (.reg 0) (.const 3))))))).Run q6 q7 30 V M := by
        by_cases hp1 : p1n ≠ 0
        · have hb1 : p1b = true := bne_iff_ne.mpr hp1
          by_cases hp2 : p2n ≠ 0
          · have hb2 : p2b = true := bne_iff_ne.mpr hp2
            by_cases hng : cEnc % 2 * cAbs ≠ 0
            · have hsgn : sgn = false := hsgn_iff.mp hng
              have hrv : rad = (cAbs * P2) / 80 := by dsimp only [rad, cmpRad]; rw [hb1, hb2, hsgn]
              have hass := BImp.Run.assign (dst := 1) (e := .div (.mul (.reg 15) (.load (.add (.reg 0) (.const 3)))) (.const 80))
                (s := q6) (v := rad) (V := V) (M := M)
                (by simp only [RExpr.eval, hq6_r0, hq6_r15, hq6_mem, hlo (xs.length + 3) (by omega), hm_P2, hrv])
                (by simp only [RExpr.maxVal, RExpr.eval, hq6_r0, hq6_r15, hq6_mem, hlo (xs.length + 3) (by omega), hm_P2]
                    have h1 : cAbs * P2 ≤ 3 * cAbs * P2 := by rw [show 3 * cAbs * P2 = 3 * (cAbs * P2) by ring]; omega
                    have h2 : (cAbs * P2) / 80 ≤ cAbs * P2 := Nat.div_le_self _ _
                    have h80 : 80 ≤ V := by
                      have h40k : 40000 * 1 * 1 ≤ 40000 * s * (Nat.sqrt maxRad + 1) :=
                        Nat.mul_le_mul (Nat.mul_le_mul_left 40000 hs_pos) (Nat.succ_pos _)
                      omega
                    (repeat' apply max_le); all_goals omega)
              exact (BImp.Run.ifNz_true (by simp [RExpr.eval, hq6_r10, hp1]) (by simp [RExpr.maxVal, hq6_r10]; omega)
                (BImp.Run.ifNz_true (by simp [RExpr.eval, hq6_r11, hp2]) (by simp [RExpr.maxVal, hq6_r11]; omega)
                  (BImp.Run.ifNz_true (by simp [RExpr.eval, hq6_r12, hq6_r15, hng]) hneg_V hass))).mono (by simp [RExpr.steps]) le_rfl le_rfl
            · push_neg at hng
              have hsgn : sgn = true := by cases h : sgn with | false => exact absurd h (mt hsgn_iff.mpr (not_not.mpr hng)) | true => rfl
              have hrv : rad = cAbs * P2 := by dsimp only [rad, cmpRad]; rw [hb1, hb2, hsgn]
              have hass := BImp.Run.assign (dst := 1) (e := .mul (.reg 15) (.load (.add (.reg 0) (.const 3))))
                (s := q6) (v := rad) (V := V) (M := M)
                (by simp only [RExpr.eval, hq6_r0, hq6_r15, hq6_mem, hlo (xs.length + 3) (by omega), hm_P2, hrv])
                (by simp only [RExpr.maxVal, RExpr.eval, hq6_r0, hq6_r15, hq6_mem, hlo (xs.length + 3) (by omega), hm_P2]
                    have : cAbs * P2 ≤ 3 * cAbs * P2 := by rw [show 3 * cAbs * P2 = 3 * (cAbs * P2) by ring]; omega
                    (repeat' apply max_le); all_goals omega)
              exact (BImp.Run.ifNz_true (by simp [RExpr.eval, hq6_r10, hp1]) (by simp [RExpr.maxVal, hq6_r10]; omega)
                (BImp.Run.ifNz_true (by simp [RExpr.eval, hq6_r11, hp2]) (by simp [RExpr.maxVal, hq6_r11]; omega)
                  (BImp.Run.ifNz_false (by simp [RExpr.eval, hq6_r12, hq6_r15, hng]) hneg_V hass))).mono (by simp [RExpr.steps]) le_rfl le_rfl
          · push_neg at hp2
            have hb2 : p2b = false := by simp [p2b, hp2]
            have hrv : rad = cAbs * r3_2 := by dsimp only [rad, cmpRad]; rw [hb1, hb2]
            have hass := BImp.Run.assign (dst := 1) (e := .mul (.reg 15) (.load (.add (.reg 0) (.const 5))))
              (s := q6) (v := rad) (V := V) (M := M)
              (by simp only [RExpr.eval, hq6_r0, hq6_r15, hq6_mem, hlo (xs.length + 5) (by omega), hm_r32, hrv])
              (by simp only [RExpr.maxVal, RExpr.eval, hq6_r0, hq6_r15, hq6_mem, hlo (xs.length + 5) (by omega), hm_r32]; (repeat' apply max_le); all_goals omega)
            exact (BImp.Run.ifNz_true (by simp [RExpr.eval, hq6_r10, hp1]) (by simp [RExpr.maxVal, hq6_r10]; omega)
              (BImp.Run.ifNz_false (by simp [RExpr.eval, hq6_r11, hp2]) (by simp [RExpr.maxVal, hq6_r11]; omega) hass)).mono (by simp [RExpr.steps]) le_rfl le_rfl
        · push_neg at hp1
          have hb1 : p1b = false := by simp [p1b, hp1]
          by_cases hp2 : p2n ≠ 0
          · have hb2 : p2b = true := bne_iff_ne.mpr hp2
            have hrv : rad = cAbs * r3_2 := by dsimp only [rad, cmpRad]; rw [hb1, hb2]
            have hass := BImp.Run.assign (dst := 1) (e := .mul (.reg 15) (.load (.add (.reg 0) (.const 5))))
              (s := q6) (v := rad) (V := V) (M := M)
              (by simp only [RExpr.eval, hq6_r0, hq6_r15, hq6_mem, hlo (xs.length + 5) (by omega), hm_r32, hrv])
              (by simp only [RExpr.maxVal, RExpr.eval, hq6_r0, hq6_r15, hq6_mem, hlo (xs.length + 5) (by omega), hm_r32]; (repeat' apply max_le); all_goals omega)
            exact (BImp.Run.ifNz_false (by simp [RExpr.eval, hq6_r10, hp1]) (by simp [RExpr.maxVal, hq6_r10]; omega)
              (BImp.Run.ifNz_true (by simp [RExpr.eval, hq6_r11, hp2]) (by simp [RExpr.maxVal, hq6_r11]; omega) hass)).mono (by simp [RExpr.steps]) le_rfl le_rfl
          · push_neg at hp2
            have hb2 : p2b = false := by simp [p2b, hp2]
            have hrv : rad = 3 * cAbs * P2 := by dsimp only [rad, cmpRad]; rw [hb1, hb2]
            have hass := BImp.Run.assign (dst := 1) (e := .mul (.mul (.const 3) (.reg 15)) (.load (.add (.reg 0) (.const 3))))
              (s := q6) (v := rad) (V := V) (M := M)
              (by simp only [RExpr.eval, hq6_r0, hq6_r15, hq6_mem, hlo (xs.length + 3) (by omega), hm_P2, hrv])
              (by simp only [RExpr.maxVal, RExpr.eval, hq6_r0, hq6_r15, hq6_mem, hlo (xs.length + 3) (by omega), hm_P2]; (repeat' apply max_le); all_goals omega)
            exact (BImp.Run.ifNz_false (by simp [RExpr.eval, hq6_r10, hp1]) (by simp [RExpr.maxVal, hq6_r10]; omega)
              (BImp.Run.ifNz_false (by simp [RExpr.eval, hq6_r11, hp2]) (by simp [RExpr.maxVal, hq6_r11]; omega) hass)).mono (by simp [RExpr.steps]) le_rfl le_rfl
      -- Compute `a := Nat.sqrt rad` via `.sqrt 1 7 4 15`
      set a := Nat.sqrt rad
      let q8 := ((q7.setReg 7 a).setReg 4 0).setReg 15 0
      have hsq_run := BImp.Run.sqrt (x := 1) (lo := 7) (hi := 4) (mid := 15) (s := q7) (v := rad) (V := V) (M := M)
        (by simp [q7, ImpState.setReg])
        (le_trans (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right hrad_le 1) 2) 2) hV_sq)
      have ha_le : a ≤ Nat.sqrt maxRad := Nat.sqrt_le_sqrt hrad_le
      have hlog_le : Nat.log 2 (rad + 1) ≤ Nat.log 2 (maxRad + 1) := Nat.log_mono_right (by omega)
      have htake_j : Rz.twoLocal.take (j + 1) = Rz.twoLocal.take j ++ [Rz.twoLocal[j]'hj] := by
        rw [List.take_succ, List.getElem?_eq_getElem hj, Option.toList_some]
      have hq8_r0 : q8.regs 0 = xs.length := by simp [q8, q7, ImpState.setReg, hq6_r0]
      have hq8_r2 : q8.regs 2 = N := by simp [q8, q7, q6, q5, q4, q3, q2, q1, q0, ImpState.setReg, hr2s]
      have hq8_r3 : q8.regs 3 = E := by simp [q8, q7, q6, q5, q4, q3, q2, q1, q0, ImpState.setReg, hr3s]
      have hq8_r7 : q8.regs 7 = a := by simp [q8, ImpState.setReg]
      have hq8_r8 : q8.regs 8 = 4 * u := by simp [q8, q7, ImpState.setReg, hq6_r8]
      have hq8_r9 : q8.regs 9 = 4 * v := by simp [q8, q7, ImpState.setReg, hq6_r9]
      have hq8_r10 : q8.regs 10 = p1n := by simp [q8, q7, ImpState.setReg, hq6_r10]
      have hq8_r11 : q8.regs 11 = p2n := by simp [q8, q7, ImpState.setReg, hq6_r11]
      have hq8_r12 : q8.regs 12 = cEnc := by simp [q8, q7, ImpState.setReg, hq6_r12]
      have hq8_r13 : q8.regs 13 = outBase := by simp [q8, q7, q6, q5, q4, q3, q2, q1, q0, ImpState.setReg, hr13s]
      have hq8_r14 : q8.regs 14 = (acc ++ (Rz.twoLocal.take j).flatMap termFlat).length := by
        simp [q8, q7, q6, q5, q4, q3, q2, q1, q0, ImpState.setReg, hr14s]
      have hq8_mem : q8.mem = s'.mem := rfl
      have hq8_out : q8.out = st.out := ho
      have ha_V : a ≤ V := le_trans (Nat.sqrt_le_self _) (le_trans hrad_le hmaxRad_V)
      by_cases ha0 : a = 0
      · have htf0 : termFlat (Rz.twoLocal[j]'hj) = [] := by
          dsimp only [termFlat]; rw [htj]; dsimp only; rw [decZ_natAbs, ← ha_eq, if_pos ha0]
        have happ : acc ++ (Rz.twoLocal.take (j + 1)).flatMap termFlat = acc ++ (Rz.twoLocal.take j).flatMap termFlat := by
          rw [htake_j, List.flatMap_append, List.flatMap_singleton, htf0, List.append_nil]
        have hif_a := BImp.Run.ifNz_false (c := .reg 7)
          (t := bSeq [
            .assign 4 (.load (.add (.reg 0) (.const 1))),
            .assign 15 (.mul (.const 480) (.reg 4)),
            .assign 15 (.mul (.reg 15) (.reg 7)),
            .ifNz (.reg 10)
              (.ifNz (.reg 11)
                (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
                  (pushOutList [
                    .reg 8, .reg 9, .mul (.const 70) (.reg 15),
                    .add (.reg 8) (.const 1), .add (.reg 9) (.const 1), .mul (.const 10) (.reg 15),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .add (.mul (.const 6) (.reg 15)) (.const 1),
                    .add (.reg 8) (.const 3), .add (.reg 9) (.const 3), .mul (.const 10) (.reg 15)])
                  (pushOutList [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 1), .add (.reg 9) (.const 1), .add (.mul (.const 4) (.reg 15)) (.const 1),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15)]))
                (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
                  (pushOutList [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 3), .add (.reg 9) (.const 2), .add (.mul (.const 2) (.reg 15)) (.const 1),
                    .add (.reg 8) (.const 1), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15)])
                  (pushOutList [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 3), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 1), .add (.reg 9) (.const 2), .add (.mul (.const 2) (.reg 15)) (.const 1)])))
              (.ifNz (.reg 11)
                (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
                  (pushOutList [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 3), .add (.mul (.const 2) (.reg 15)) (.const 1),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 1), .mul (.const 2) (.reg 15)])
                  (pushOutList [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 3), .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 1), .add (.mul (.const 2) (.reg 15)) (.const 1)]))
                (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
                  (pushOutList [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15)])
                  (pushOutList [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .add (.mul (.const 2) (.reg 15)) (.const 1)])))])
          (by simp [RExpr.eval, hq8_r7, ha0])
          (by simp [RExpr.maxVal, hq8_r7]; exact ha_V) (BImp.Run.skip q8 V M)
        have hbody := hl0.seq (hl1.seq (hl2.seq (hl3.seq (hl4.seq (hl5.seq (hl6.seq (hrad_run.seq (hsq_run.seq (hif_a.seq (BImp.Run.skip _ V M))))))))))
        refine ⟨q8, hbody.mono (by simp [RExpr.steps]; omega) le_rfl le_rfl, ?_⟩
        refine ⟨hq8_out, by simp [ImpState.setReg, hq8_r0], by simp [ImpState.setReg, hq8_r2], by simp [ImpState.setReg, hq8_r3],
          by simp [ImpState.setReg], by simp [ImpState.setReg, hq8_r13], by simp [ImpState.setReg, hq8_r14, happ],
          fun idx hidx => hlo idx hidx, fun idx hidx => by
            simp only [ImpState.setReg]
            have hidx' : idx < (acc ++ (Rz.twoLocal.take j).flatMap termFlat).length := by rwa [happ] at hidx
            exact (hhi idx hidx').trans (by congr 1; exact happ.symm)⟩
      · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
        set baseW := 480 * s * a
        have hbaseW_pos : 0 < baseW := Nat.mul_pos (Nat.mul_pos (by decide) hs_pos) ha_pos
        have h70bw_V : 70 * baseW + 20 ≤ V := by
          have h1 : 70 * (480 * s * a) = 33600 * (s * a) := by ring
          have h2 : s * a ≤ s * (Nat.sqrt maxRad + 1) := Nat.mul_le_mul_left s (by omega)
          have h3 : 33600 * (s * a) ≤ 40000 * (s * (Nat.sqrt maxRad + 1)) := Nat.mul_le_mul (by decide) h2
          have h4 : 40000 * (s * (Nat.sqrt maxRad + 1)) = 40000 * s * (Nat.sqrt maxRad + 1) := by ring
          dsimp only [baseW]; omega
        have hs_V : 480 * s ≤ V := by
          have h1 : 480 * s ≤ 480 * s * a := Nat.le_mul_of_pos_right _ ha_pos
          have h2 : 480 * s * a = baseW := rfl
          omega
        let w1 := q8.setReg 4 s
        let w2 := w1.setReg 15 (480 * s)
        let w3 := w2.setReg 15 baseW
        have hw1 := BImp.Run.assign (dst := 4) (e := .load (.add (.reg 0) (.const 1))) (s := q8) (v := s) (V := V) (M := M)
          (by simp only [RExpr.eval, hq8_r0, hq8_mem, hlo (xs.length + 1) (by omega), hm_s])
          (by simp only [RExpr.maxVal, RExpr.eval, hq8_r0, hq8_mem, hlo (xs.length + 1) (by omega), hm_s]; (repeat' apply max_le); all_goals omega)
        have hw1_r4 : w1.regs 4 = s := by simp only [w1, ImpState.setReg, Function.update_self]
        have hw2 := BImp.Run.assign (dst := 15) (e := .mul (.const 480) (.reg 4)) (s := w1) (v := 480 * s) (V := V) (M := M)
          (by simp only [RExpr.eval, hw1_r4]) (by simp only [RExpr.maxVal, RExpr.eval, hw1_r4]; (repeat' apply max_le); all_goals omega)
        have hw2_r15 : w2.regs 15 = 480 * s := by simp only [w2, ImpState.setReg, Function.update_self]
        have hw2_r7 : w2.regs 7 = a := by simp only [w2, w1, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (7 : Fin 16) ≠ 15), Function.update_of_ne (ne_of_beq_false rfl : (7 : Fin 16) ≠ 4), hq8_r7]
        have hw3 := BImp.Run.assign (dst := 15) (e := .mul (.reg 15) (.reg 7)) (s := w2) (v := baseW) (V := V) (M := M)
          (by simp only [RExpr.eval, hw2_r15, hw2_r7, baseW])
          (by simp only [RExpr.maxVal, RExpr.eval, hw2_r15, hw2_r7]; (repeat' apply max_le); all_goals omega)
        have hw3_r0 : w3.regs 0 = xs.length := by simp [w3, w2, w1, ImpState.setReg, hq8_r0]
        have hw3_r2 : w3.regs 2 = N := by simp [w3, w2, w1, ImpState.setReg, hq8_r2]
        have hw3_r3 : w3.regs 3 = E := by simp [w3, w2, w1, ImpState.setReg, hq8_r3]
        have hw3_r8 : w3.regs 8 = 4 * u := by simp [w3, w2, w1, ImpState.setReg, hq8_r8]
        have hw3_r9 : w3.regs 9 = 4 * v := by simp [w3, w2, w1, ImpState.setReg, hq8_r9]
        have hw3_r10 : w3.regs 10 = p1n := by simp [w3, w2, w1, ImpState.setReg, hq8_r10]
        have hw3_r11 : w3.regs 11 = p2n := by simp [w3, w2, w1, ImpState.setReg, hq8_r11]
        have hw3_r12 : w3.regs 12 = cEnc := by simp [w3, w2, w1, ImpState.setReg, hq8_r12]
        have hw3_r13 : w3.regs 13 = outBase := by simp [w3, w2, w1, ImpState.setReg, hq8_r13]
        have hw3_r14 : w3.regs 14 = (acc ++ (Rz.twoLocal.take j).flatMap termFlat).length := by simp [w3, w2, w1, ImpState.setReg, hq8_r14]
        have hw3_r15 : w3.regs 15 = baseW := by simp [w3, ImpState.setReg]
        have hw3_mem : w3.mem = s'.mem := rfl
        have hw3_out : w3.out = st.out := ho
        have hneg_V3 : (RExpr.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2))).maxVal w3.regs w3.mem ≤ V := by
          simp only [RExpr.maxVal, RExpr.eval, hw3_r12]
          have : cEnc % 2 * (cEnc / 2) ≤ cEnc := by
            have hlt2 : cEnc % 2 ≤ 1 := by omega
            calc cEnc % 2 * (cEnc / 2) ≤ 1 * (cEnc / 2) := Nat.mul_le_mul_right _ hlt2
              _ ≤ cEnc := by omega
          (repeat' apply max_le); all_goals omega
        have hbl_V : outBase + (acc ++ (Rz.twoLocal.take j).flatMap termFlat).length + 12 ≤ V := by
          have := htake_len j; simp only [List.length_append, outBase]; omega
        have hbl_M : outBase + (acc ++ (Rz.twoLocal.take j).flatMap termFlat).length + 12 ≤ M := by
          have := htake_len j; simp only [List.length_append, outBase]; omega
        -- Emit helper for any of the 8 `pushOutList` cases
        have hemit_case : ∀ (es : List RExpr),
            es.length ≤ 12 → (es.map fun e => e.steps + 8).sum ≤ 150 →
            (∀ e ∈ es, e.noReg 14 = true) → (∀ e ∈ es, e.noLoad = true) →
            (∀ e ∈ es, e.maxVal w3.regs w3.mem ≤ V) →
            es.map (fun e => e.eval w3.regs w3.mem) = termFlat (Rz.twoLocal[j]'hj) →
            ∃ wf : ImpState, (pushOutList es).Run w3 wf 160 V M ∧
              Inv (j + 1) (wf.setReg 5 (j + 1)) := fun es hlen_e hst_e h14_e hnl_e hV_e heval_e => by
          obtain ⟨wf, hwf_run, hwf_o, hwf_r14, hwf_rg, hwf_lo, hwf_hi⟩ := pushOutList_run_append
            es w3 outBase (acc ++ (Rz.twoLocal.take j).flatMap termFlat) (termFlat (Rz.twoLocal[j]'hj)) V M
            hw3_r13 hw3_r14 h14_e hnl_e hV_e heval_e (by omega) (by omega) (by intro idx hidx; exact hhi idx hidx)
          have happ : acc ++ (Rz.twoLocal.take j).flatMap termFlat ++ termFlat (Rz.twoLocal[j]'hj) =
              acc ++ (Rz.twoLocal.take (j + 1)).flatMap termFlat := by
            rw [htake_j, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
          refine ⟨wf, hwf_run.mono (by omega) le_rfl le_rfl, hwf_o.trans hw3_out,
            by simp [ImpState.setReg, hwf_rg 0 (ne_of_beq_false rfl), hw3_r0],
            by simp [ImpState.setReg, hwf_rg 2 (ne_of_beq_false rfl), hw3_r2],
            by simp [ImpState.setReg, hwf_rg 3 (ne_of_beq_false rfl), hw3_r3],
            by simp [ImpState.setReg], by simp [ImpState.setReg, hwf_rg 13 (ne_of_beq_false rfl), hw3_r13],
            by simp [ImpState.setReg, hwf_r14, happ],
            fun idx hidx => by simp only [ImpState.setReg]; rw [hwf_lo idx (by omega)]; exact hlo idx hidx,
            fun idx hidx => by
              simp only [ImpState.setReg]
              have hidx' : idx < (acc ++ (Rz.twoLocal.take j).flatMap termFlat ++ termFlat (Rz.twoLocal[j]'hj)).length := by rwa [happ]
              exact (hwf_hi idx hidx').trans (by congr 1)⟩
        have htf_base : termFlat (Rz.twoLocal[j]'hj) =
            ((cmpAlphaEntries p1b p2b sgn).map fun e => (4 * u + e.1, 4 * v + e.2.1, (baseW : ℤ) * e.2.2)).flatMap
              fun e => [e.1, e.2.1, encZ e.2.2] := by
          dsimp only [termFlat]; rw [htj]; dsimp only [p1b, p2b, sgn, cAbs]
          rw [decZ_natAbs, ← ha_eq, if_neg ha0]
        have hdis_run : ∃ wf : ImpState,
            (BImp.ifNz (.reg 10)
              (.ifNz (.reg 11)
                (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
                  (pushOutList [
                    .reg 8, .reg 9, .mul (.const 70) (.reg 15),
                    .add (.reg 8) (.const 1), .add (.reg 9) (.const 1), .mul (.const 10) (.reg 15),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .add (.mul (.const 6) (.reg 15)) (.const 1),
                    .add (.reg 8) (.const 3), .add (.reg 9) (.const 3), .mul (.const 10) (.reg 15)])
                  (pushOutList [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 1), .add (.reg 9) (.const 1), .add (.mul (.const 4) (.reg 15)) (.const 1),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15)]))
                (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
                  (pushOutList [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 3), .add (.reg 9) (.const 2), .add (.mul (.const 2) (.reg 15)) (.const 1),
                    .add (.reg 8) (.const 1), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15)])
                  (pushOutList [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 3), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 1), .add (.reg 9) (.const 2), .add (.mul (.const 2) (.reg 15)) (.const 1)])))
              (.ifNz (.reg 11)
                (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
                  (pushOutList [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 3), .add (.mul (.const 2) (.reg 15)) (.const 1),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 1), .mul (.const 2) (.reg 15)])
                  (pushOutList [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 3), .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 1), .add (.mul (.const 2) (.reg 15)) (.const 1)]))
                (.ifNz (.mul (.mod (.reg 12) (.const 2)) (.div (.reg 12) (.const 2)))
                  (pushOutList [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15)])
                  (pushOutList [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .add (.mul (.const 2) (.reg 15)) (.const 1)])))).Run w3 wf 190 V M ∧
            Inv (j + 1) (wf.setReg 5 (j + 1)) := by
          have he1 := henc_pos baseW 1 hbaseW_pos (by decide)
          have he1n := henc_neg baseW 1 hbaseW_pos (by decide)
          have he2n := henc_neg baseW 2 hbaseW_pos (by decide)
          have he35 := henc_pos baseW 35 hbaseW_pos (by decide)
          have he5 := henc_pos baseW 5 hbaseW_pos (by decide)
          have he3n := henc_neg baseW 3 hbaseW_pos (by decide)
          simp only [Nat.cast_one, Nat.cast_ofNat] at he1 he1n he2n he35 he5 he3n
          by_cases hp1 : p1n ≠ 0
          · have hb1 : p1b = true := bne_iff_ne.mpr hp1
            by_cases hp2 : p2n ≠ 0
            · have hb2 : p2b = true := bne_iff_ne.mpr hp2
              by_cases hng : cEnc % 2 * (cEnc / 2) ≠ 0
              · have hsgn : sgn = false := hsgn_iff.mp hng
                obtain ⟨wf, hwf, hinv'⟩ := hemit_case [
                    .reg 8, .reg 9, .mul (.const 70) (.reg 15),
                    .add (.reg 8) (.const 1), .add (.reg 9) (.const 1), .mul (.const 10) (.reg 15),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .add (.mul (.const 6) (.reg 15)) (.const 1),
                    .add (.reg 8) (.const 3), .add (.reg 9) (.const 3), .mul (.const 10) (.reg 15)]
                  (by decide) (by decide) (by decide) (by decide)
                  (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                        (simp only [RExpr.maxVal, RExpr.eval, hw3_r8, hw3_r9, hw3_r15]; (repeat' apply max_le); all_goals omega))
                  (by rw [htf_base, hb1, hb2, hsgn]; simp only [cmpAlphaEntries, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, RExpr.eval, hw3_r8, hw3_r9, hw3_r15, add_zero, he35, he5, he3n])
                exact ⟨wf, (BImp.Run.ifNz_true (by simp [RExpr.eval, hw3_r10, hp1]) (by simp [RExpr.maxVal, hw3_r10]; omega)
                  (BImp.Run.ifNz_true (by simp [RExpr.eval, hw3_r11, hp2]) (by simp [RExpr.maxVal, hw3_r11]; omega)
                    (BImp.Run.ifNz_true (by simp [RExpr.eval, hw3_r12, hng]) hneg_V3 hwf))).mono (by simp [RExpr.steps]) le_rfl le_rfl, hinv'⟩
              · push_neg at hng
                have hsgn : sgn = true := by cases h : sgn with | false => exact absurd h (mt hsgn_iff.mpr (not_not.mpr hng)) | true => rfl
                obtain ⟨wf, hwf, hinv'⟩ := hemit_case [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 1), .add (.reg 9) (.const 1), .add (.mul (.const 4) (.reg 15)) (.const 1),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15)]
                  (by decide) (by decide) (by decide) (by decide)
                  (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                        (simp only [RExpr.maxVal, RExpr.eval, hw3_r8, hw3_r9, hw3_r15]; (repeat' apply max_le); all_goals omega))
                  (by rw [htf_base, hb1, hb2, hsgn]; simp only [cmpAlphaEntries, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, RExpr.eval, hw3_r8, hw3_r9, hw3_r15, add_zero, he1, he2n])
                exact ⟨wf, (BImp.Run.ifNz_true (by simp [RExpr.eval, hw3_r10, hp1]) (by simp [RExpr.maxVal, hw3_r10]; omega)
                  (BImp.Run.ifNz_true (by simp [RExpr.eval, hw3_r11, hp2]) (by simp [RExpr.maxVal, hw3_r11]; omega)
                    (BImp.Run.ifNz_false (by simp [RExpr.eval, hw3_r12, hng]) hneg_V3 hwf))).mono (by simp [RExpr.steps]) le_rfl le_rfl, hinv'⟩
            · push_neg at hp2
              have hb2 : p2b = false := by simp [p2b, hp2]
              by_cases hng : cEnc % 2 * (cEnc / 2) ≠ 0
              · have hsgn : sgn = false := hsgn_iff.mp hng
                obtain ⟨wf, hwf, hinv'⟩ := hemit_case [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 3), .add (.reg 9) (.const 2), .add (.mul (.const 2) (.reg 15)) (.const 1),
                    .add (.reg 8) (.const 1), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15)]
                  (by decide) (by decide) (by decide) (by decide)
                  (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                        (simp only [RExpr.maxVal, RExpr.eval, hw3_r8, hw3_r9, hw3_r15]; (repeat' apply max_le); all_goals omega))
                  (by rw [htf_base, hb1, hb2, hsgn]; simp only [cmpAlphaEntries, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, RExpr.eval, hw3_r8, hw3_r9, hw3_r15, add_zero, he1, he1n])
                exact ⟨wf, (BImp.Run.ifNz_true (by simp [RExpr.eval, hw3_r10, hp1]) (by simp [RExpr.maxVal, hw3_r10]; omega)
                  (BImp.Run.ifNz_false (by simp [RExpr.eval, hw3_r11, hp2]) (by simp [RExpr.maxVal, hw3_r11]; omega)
                    (BImp.Run.ifNz_true (by simp [RExpr.eval, hw3_r12, hng]) hneg_V3 hwf))).mono (by simp [RExpr.steps]) le_rfl le_rfl, hinv'⟩
              · push_neg at hng
                have hsgn : sgn = true := by cases h : sgn with | false => exact absurd h (mt hsgn_iff.mpr (not_not.mpr hng)) | true => rfl
                obtain ⟨wf, hwf, hinv'⟩ := hemit_case [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 3), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 1), .add (.reg 9) (.const 2), .add (.mul (.const 2) (.reg 15)) (.const 1)]
                  (by decide) (by decide) (by decide) (by decide)
                  (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                        (simp only [RExpr.maxVal, RExpr.eval, hw3_r8, hw3_r9, hw3_r15]; (repeat' apply max_le); all_goals omega))
                  (by rw [htf_base, hb1, hb2, hsgn]; simp only [cmpAlphaEntries, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, RExpr.eval, hw3_r8, hw3_r9, hw3_r15, add_zero, he1, he1n])
                exact ⟨wf, (BImp.Run.ifNz_true (by simp [RExpr.eval, hw3_r10, hp1]) (by simp [RExpr.maxVal, hw3_r10]; omega)
                  (BImp.Run.ifNz_false (by simp [RExpr.eval, hw3_r11, hp2]) (by simp [RExpr.maxVal, hw3_r11]; omega)
                    (BImp.Run.ifNz_false (by simp [RExpr.eval, hw3_r12, hng]) hneg_V3 hwf))).mono (by simp [RExpr.steps]) le_rfl le_rfl, hinv'⟩
          · push_neg at hp1
            have hb1 : p1b = false := by simp [p1b, hp1]
            by_cases hp2 : p2n ≠ 0
            · have hb2 : p2b = true := bne_iff_ne.mpr hp2
              by_cases hng : cEnc % 2 * (cEnc / 2) ≠ 0
              · have hsgn : sgn = false := hsgn_iff.mp hng
                obtain ⟨wf, hwf, hinv'⟩ := hemit_case [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 3), .add (.mul (.const 2) (.reg 15)) (.const 1),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 1), .mul (.const 2) (.reg 15)]
                  (by decide) (by decide) (by decide) (by decide)
                  (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                        (simp only [RExpr.maxVal, RExpr.eval, hw3_r8, hw3_r9, hw3_r15]; (repeat' apply max_le); all_goals omega))
                  (by rw [htf_base, hb1, hb2, hsgn]; simp only [cmpAlphaEntries, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, RExpr.eval, hw3_r8, hw3_r9, hw3_r15, add_zero, he1, he1n])
                exact ⟨wf, (BImp.Run.ifNz_false (by simp [RExpr.eval, hw3_r10, hp1]) (by simp [RExpr.maxVal, hw3_r10]; omega)
                  (BImp.Run.ifNz_true (by simp [RExpr.eval, hw3_r11, hp2]) (by simp [RExpr.maxVal, hw3_r11]; omega)
                    (BImp.Run.ifNz_true (by simp [RExpr.eval, hw3_r12, hng]) hneg_V3 hwf))).mono (by simp [RExpr.steps]) le_rfl le_rfl, hinv'⟩
              · push_neg at hng
                have hsgn : sgn = true := by cases h : sgn with | false => exact absurd h (mt hsgn_iff.mpr (not_not.mpr hng)) | true => rfl
                obtain ⟨wf, hwf, hinv'⟩ := hemit_case [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 3), .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 1), .add (.mul (.const 2) (.reg 15)) (.const 1)]
                  (by decide) (by decide) (by decide) (by decide)
                  (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                        (simp only [RExpr.maxVal, RExpr.eval, hw3_r8, hw3_r9, hw3_r15]; (repeat' apply max_le); all_goals omega))
                  (by rw [htf_base, hb1, hb2, hsgn]; simp only [cmpAlphaEntries, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, RExpr.eval, hw3_r8, hw3_r9, hw3_r15, add_zero, he1, he1n])
                exact ⟨wf, (BImp.Run.ifNz_false (by simp [RExpr.eval, hw3_r10, hp1]) (by simp [RExpr.maxVal, hw3_r10]; omega)
                  (BImp.Run.ifNz_true (by simp [RExpr.eval, hw3_r11, hp2]) (by simp [RExpr.maxVal, hw3_r11]; omega)
                    (BImp.Run.ifNz_false (by simp [RExpr.eval, hw3_r12, hng]) hneg_V3 hwf))).mono (by simp [RExpr.steps]) le_rfl le_rfl, hinv'⟩
            · push_neg at hp2
              have hb2 : p2b = false := by simp [p2b, hp2]
              by_cases hng : cEnc % 2 * (cEnc / 2) ≠ 0
              · have hsgn : sgn = false := hsgn_iff.mp hng
                obtain ⟨wf, hwf, hinv'⟩ := hemit_case [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .mul (.const 2) (.reg 15)]
                  (by decide) (by decide) (by decide) (by decide)
                  (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                      rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
                        (simp only [RExpr.maxVal, RExpr.eval, hw3_r8, hw3_r9, hw3_r15]; (repeat' apply max_le); all_goals omega))
                  (by rw [htf_base, hb1, hb2, hsgn]; simp only [cmpAlphaEntries, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, RExpr.eval, hw3_r8, hw3_r9, hw3_r15, add_zero, he1])
                exact ⟨wf, (BImp.Run.ifNz_false (by simp [RExpr.eval, hw3_r10, hp1]) (by simp [RExpr.maxVal, hw3_r10]; omega)
                  (BImp.Run.ifNz_false (by simp [RExpr.eval, hw3_r11, hp2]) (by simp [RExpr.maxVal, hw3_r11]; omega)
                    (BImp.Run.ifNz_true (by simp [RExpr.eval, hw3_r12, hng]) hneg_V3 hwf))).mono (by simp [RExpr.steps]) le_rfl le_rfl, hinv'⟩
              · push_neg at hng
                have hsgn : sgn = true := by cases h : sgn with | false => exact absurd h (mt hsgn_iff.mpr (not_not.mpr hng)) | true => rfl
                obtain ⟨wf, hwf, hinv'⟩ := hemit_case [
                    .reg 8, .reg 9, .mul (.const 2) (.reg 15),
                    .add (.reg 8) (.const 2), .add (.reg 9) (.const 2), .add (.mul (.const 2) (.reg 15)) (.const 1)]
                  (by decide) (by decide) (by decide) (by decide)
                  (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                      rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
                        (simp only [RExpr.maxVal, RExpr.eval, hw3_r8, hw3_r9, hw3_r15]; (repeat' apply max_le); all_goals omega))
                  (by rw [htf_base, hb1, hb2, hsgn]; simp only [cmpAlphaEntries, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, RExpr.eval, hw3_r8, hw3_r9, hw3_r15, add_zero, he1, he1n])
                exact ⟨wf, (BImp.Run.ifNz_false (by simp [RExpr.eval, hw3_r10, hp1]) (by simp [RExpr.maxVal, hw3_r10]; omega)
                  (BImp.Run.ifNz_false (by simp [RExpr.eval, hw3_r11, hp2]) (by simp [RExpr.maxVal, hw3_r11]; omega)
                    (BImp.Run.ifNz_false (by simp [RExpr.eval, hw3_r12, hng]) hneg_V3 hwf))).mono (by simp [RExpr.steps]) le_rfl le_rfl, hinv'⟩
        obtain ⟨wf, hdis, hinv'⟩ := hdis_run
        have hif_a := BImp.Run.ifNz_true (c := .reg 7) (e := .skip) (by simp [RExpr.eval, hq8_r7, ha0])
          (by simp [RExpr.maxVal, hq8_r7]; exact ha_V) (hw1.seq (hw2.seq (hw3.seq (hdis.seq (BImp.Run.skip _ V M)))))
        have hbody := hl0.seq (hl1.seq (hl2.seq (hl3.seq (hl4.seq (hl5.seq (hl6.seq (hrad_run.seq (hsq_run.seq (hif_a.seq (BImp.Run.skip _ V M))))))))))
        exact ⟨wf, hbody.mono (by simp [RExpr.steps]; dsimp only [K_step]; omega) le_rfl le_rfl, hinv'⟩)
  -- Patch `mem[r13 + 1]` with `edges.length = (r14 - 5 - 8 * N) / 3`
  rcases hu1_inv with ⟨ho1, _, hr2_1, _, _, hr13_1, hr14_1, _, hhi1⟩
  have htake_E : Rz.twoLocal.take E = Rz.twoLocal := List.take_of_length_le le_rfl
  rw [htake_E, ← hinter_eq] at hr14_1 hhi1
  have htot_le : (acc ++ interFlat).length ≤ acc.length + 12 * E := by
    rw [List.length_append, hinter_eq]; have := htake_len E; rw [htake_E] at this; omega
  let p1 := u1.setReg 1 ((acc ++ interFlat).length - 5 - 8 * N)
  let p2 : ImpState := { p1 with mem := memWrite p1.mem (outBase + 1) (((acc ++ interFlat).length - 5 - 8 * N) / 3) }
  have hp1 := BImp.Run.assign (dst := 1) (e := .sub (.sub (.reg 14) (.const 5)) (.mul (.const 8) (.reg 2)))
    (s := u1) (v := (acc ++ interFlat).length - 5 - 8 * N) (V := V) (M := M)
    (by simp [RExpr.eval, hr14_1, hr2_1])
    (by simp only [RExpr.maxVal, RExpr.eval, hr14_1, hr2_1]; (repeat' apply max_le); all_goals omega)
  have hp1_r13 : p1.regs 13 = outBase := by simp only [p1, ImpState.setReg, Function.update_of_ne (ne_of_beq_false rfl : (13 : Fin 16) ≠ 1), hr13_1]
  have hp1_r1 : p1.regs 1 = (acc ++ interFlat).length - 5 - 8 * N := by simp only [p1, ImpState.setReg, Function.update_self]
  have hp2 := BImp.Run.store (a := .add (.reg 13) (.const 1)) (v := .div (.reg 1) (.const 3))
    (s := p1) (idx := outBase + 1) (val := ((acc ++ interFlat).length - 5 - 8 * N) / 3) (V := V) (M := M)
    (by simp only [RExpr.eval, hp1_r13]) (by simp only [RExpr.eval, hp1_r1])
    (by simp only [RExpr.maxVal, RExpr.eval, hp1_r13, max_le_iff]; dsimp only [outBase]; clear * - hV_sq hV_out htot_le; omega)
    (by simp only [RExpr.maxVal, RExpr.eval, hp1_r1, max_le_iff]; clear * - hV_sq hV_out htot_le; omega) (by dsimp only [outBase]; omega)
  have hfull : cmpEmitInterPassBImp.Run st p2 (E * (40 * (Nat.log 2 (maxRad + 1) + 2) + 320) + 40) V M :=
    (hu1_run.seq (hp1.seq (hp2.seq (BImp.Run.skip _ V M)))).mono
      (by simp only [RExpr.steps, K_step]
          have hstep : E * (40 * (Nat.log 2 (maxRad + 1) + 2) + 310 + 8) ≤ E * (40 * (Nat.log 2 (maxRad + 1) + 2) + 320) :=
            Nat.mul_le_mul_left E (by clear * -; omega)
          dsimp only [E] at hstep ⊢
          clear * - hstep; omega) le_rfl le_rfl
  refine ⟨p2, hfull, ho1, by simp [p2, p1, ImpState.setReg, hr13_1], by simp [p2, p1, ImpState.setReg, hr14_1], fun j hj => ?_⟩
  simp only [p2, p1, ImpState.setReg]
  by_cases hj1 : j = 1
  · subst hj1; simp only [↓reduceIte, memRead_memWrite_self]
  · simp only [hj1, ↓reduceIte]; rw [memRead_memWrite_ne _ (by omega)]; exact hhi1 j hj

/-- Complete `BImp` program implementing `cmpToGridHeisFlat : List ℕ → List ℕ`! -/
def cmpToGridHeisBImp : BImp :=
  bSeq [
    realXZValidateBImp,
    .ifNz (.reg 1)
      (bSeq [
        cmpSetupScalarsBImp,
        cmpInitAccumBImp,
        cmpEdgeAccumBImp,
        cmpHeaderAndSitesBImp,
        cmpEmitIntraPassBImp,
        cmpEmitInterPassBImp
      ])
      .skip
  ]

lemma cmpToGridHeisBImp_ok : cmpToGridHeisBImp.ok = true := by
  simp [cmpToGridHeisBImp, bSeq, BImp.ok, RExpr.depth,
    realXZValidateBImp_ok, cmpSetupScalarsBImp_ok, cmpInitAccumBImp_ok,
    cmpEdgeAccumBImp_ok, cmpHeaderAndSitesBImp_ok, cmpEmitIntraPassBImp_ok, cmpEmitInterPassBImp_ok]

set_option maxHeartbeats 1600000 in
/-- **Polynomial-Time TM2 Computability of Stage 6 (`cmpToGridHeisFlat`)**! -/
theorem cmpToGridHeisFlat_polyTimeComputable :
    PolyTimeComputable (liftNatListFn cmpToGridHeisFlat) := by
  let pSteps : Polynomial ℕ :=
    Polynomial.C 10000 * Polynomial.X ^ 2 + Polynomial.C 100000 * Polynomial.X + Polynomial.C 100000
  let pBits : Polynomial ℕ := Polynomial.C 81 * Polynomial.X + Polynomial.C 1000
  let pMem : Polynomial ℕ := Polynomial.C 45 * Polynomial.X + Polynomial.C 40
  let valBound : ℕ → ℕ := fun L => 2 ^ (80 * (L + 1) + 900) + 100
  refine bimpNatListStage_run_polyTimeComputable cmpToGridHeisFlat cmpToGridHeisBImp
    cmpToGridHeisBImp_ok pSteps pBits pMem valBound
    (fun L => by
      dsimp only [valBound]
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show L + 1 ≤ 80 * (L + 1) + 900 by omega)
      omega)
    (fun L => by simp [pMem]; omega)
    (fun L v hv => by
      dsimp only [valBound] at hv
      have hpow : 2 ^ (80 * (L + 1) + 900) + 100 < 2 ^ (80 * (L + 1) + 901) := by
        have h1 : 100 < 2 ^ (80 * (L + 1) + 900) := lt_of_lt_of_le (by norm_num : 100 < 2 ^ 7)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        have h2 : 2 ^ (80 * (L + 1) + 901) = 2 ^ (80 * (L + 1) + 900) * 2 := by
          rw [show 80 * (L + 1) + 901 = (80 * (L + 1) + 900) + 1 by omega, Nat.pow_succ]
        omega
      have hlt : v < 2 ^ (80 * (L + 1) + 901) := lt_of_le_of_lt hv hpow
      have hlog : Nat.log 2 v ≤ 80 * (L + 1) + 901 := by
        rcases Nat.eq_zero_or_pos v with rfl | hv0
        · simp
        · exact Nat.le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) hv0.ne').mpr hlt)
      have hb := bitsOfNat_length_le_log v
      simp only [pBits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)
    (fun L xs st hlen hlt hr0 hr1 hout hmem _hbd => ?_)
  set V := valBound L
  set M := pMem.eval L
  set W := 2 ^ (80 * (L + 1) + 900)
  have hV_eq : V = W + 100 := rfl
  have hM_eq : M = 45 * L + 40 := by simp [M, pMem]
  have h2pow_W : ∀ k, k ≤ 80 * (L + 1) + 900 → 2 ^ k ≤ W := fun k hk => Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hL_le_2L : L + 1 ≤ 2 ^ L := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
  have h2L_le_W : 2 ^ L ≤ W := h2pow_W L (by omega)
  have hL_le_W : L ≤ W := by omega
  clear_value V W M
  have hV_val : (3 * L + 15) * 2 ^ L + 10 * L + 20 ≤ V := by
    have h1 : 3 * L + 15 ≤ 16 * 2 ^ L := by omega
    have h2 : (3 * L + 15) * 2 ^ L ≤ 2 ^ (2 * L + 4) := by
      calc (3 * L + 15) * 2 ^ L ≤ (16 * 2 ^ L) * 2 ^ L := Nat.mul_le_mul_right _ h1
        _ = 2 ^ 4 * (2 ^ L * 2 ^ L) := by ring
        _ = 2 ^ (2 * L + 4) := by rw [← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have h4 : 10 * L ≤ 10 * 2 ^ L := by omega
    have h5 : 10 * 2 ^ L ≤ 2 ^ (L + 4) := by
      have h24 : (2 : ℕ) ^ 4 = 16 := by norm_num
      rw [Nat.pow_add, h24]; omega
    have ha : 2 ^ (2 * L + 4) ≤ 2 ^ (2 * L + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    have hb : 2 ^ (L + 4) ≤ 2 ^ (2 * L + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    have hc : 2 ^ (2 * L + 5) + 2 ^ (2 * L + 5) = 2 ^ (2 * L + 6) := by
      rw [show 2 * L + 6 = (2 * L + 5) + 1 by omega, Nat.pow_succ]; ring
    have hd : 2 ^ (2 * L + 6) ≤ W := h2pow_W _ (by omega)
    omega
  obtain ⟨s1, hs1_run, hs1_out, hs1_mem, hs1_r0, hs1_spec⟩ :=
    realXZValidateBImp_run (V := V) (M := M) hlen hlt hr0 hmem hV_val
  cases hdec : natListToRealXZInt? xs with
  | none =>
    rw [hdec] at hs1_spec
    rcases hs1_spec with ⟨hs1_r1, hs1_r13, hs1_r14⟩
    have hif := BImp.Run.ifNz_false (c := .reg 1)
      (t := bSeq [cmpSetupScalarsBImp, cmpInitAccumBImp, cmpEdgeAccumBImp, cmpHeaderAndSitesBImp, cmpEmitIntraPassBImp, cmpEmitInterPassBImp])
      (by simp [RExpr.eval, hs1_r1])
      (by simp [RExpr.maxVal, hs1_r1]) (BImp.Run.skip s1 V M)
    have hfull : cmpToGridHeisBImp.Run st s1 (pSteps.eval L) V M :=
      (hs1_run.seq (hif.seq (BImp.Run.skip s1 V M))).mono
        (by simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, RExpr.steps]
            omega) le_rfl le_rfl
    have hfl : cmpToGridHeisFlat xs = [] := by unfold cmpToGridHeisFlat; rw [hdec]
    refine ⟨s1, hfull, hs1_out.trans hout, by rw [hfl, hs1_r14]; rfl,
      by rw [hfl, hs1_r13]; simp, by rw [hfl, hs1_r13]; simp, by rw [hfl]; simp,
      fun _ h => by rw [hfl] at h; nomatch h⟩
  | some Rz =>
    rw [hdec] at hs1_spec
    rcases hs1_spec with ⟨hs1_r1, hs1_r2, hs1_r3, hs1_r4⟩
    obtain ⟨h5, hlen_NE, hN_eq, hE_eq, hcs_Rz, ha_Rz, hb_Rz, hsites_Rz, h1x_Rz, h1z_Rz, h2_Rz, hall⟩ := natListToRealXZInt?_eq_some hdec
    set N := Rz.N
    set E := Rz.twoLocal.length
    set B := Rz.constShift.natAbs + ((Rz.oneLocalX.map Int.natAbs).sum + (Rz.oneLocalZ.map Int.natAbs).sum) +
      (Rz.twoLocal.map fun e => e.2.2.2.2.natAbs).sum + E + N + 2
    set s := 3000000000000000000 * B ^ 3
    set P := 2000 * s * B
    set P2 := P * P
    set r3 := Nat.sqrt (3 * P2)
    set r3_2 := Nat.sqrt (3 * P2 * P2)
    have hN_le_L : N ≤ L := by omega
    have hE_le_L : E ≤ L := by omega
    have hlt_j : ∀ j, j < xs.length → xs[j]?.getD 0 < 2 ^ L := fun j hj => by
      rw [List.getElem?_eq_getElem hj, Option.getD_some]; exact hlt _ (List.getElem_mem hj)
    -- Clean power-of-2 bounds on `B, s, P, P2, r3, r3_2`
    have hB_pow : B ≤ 2 ^ (2 * L + 5) := by
      have hcs : Rz.constShift.natAbs < 2 ^ L := by
        rw [hcs_Rz, decZ_natAbs]; have := hlt_j 2 (by omega); omega
      have hsum_gen : ∀ (k : ℕ) (f : ℕ → ℕ), (∀ i < k, f i < 2 ^ L) → ((List.range k).map f).sum ≤ k * 2 ^ L := fun k f hf => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
          have := hf k (by omega); have := ih (fun i hi => hf i (by omega)); rw [Nat.succ_mul]; omega
      have h1x : (Rz.oneLocalX.map Int.natAbs).sum ≤ N * 2 ^ L := by
        rw [h1x_Rz, List.map_map]
        exact hsum_gen N _ (fun q hq => by dsimp only [Function.comp_def]; rw [decZ_natAbs]; have := hlt_j (5 + 2 * N + q) (by omega); omega)
      have h1z : (Rz.oneLocalZ.map Int.natAbs).sum ≤ N * 2 ^ L := by
        rw [h1z_Rz, List.map_map]
        exact hsum_gen N _ (fun q hq => by dsimp only [Function.comp_def]; rw [decZ_natAbs]; have := hlt_j (5 + 3 * N + q) (by omega); omega)
      have h2s : (Rz.twoLocal.map fun e => e.2.2.2.2.natAbs).sum ≤ E * 2 ^ L := by
        rw [h2_Rz, List.map_map]
        exact hsum_gen E _ (fun j hj => by dsimp only [Function.comp_def]; rw [decZ_natAbs]; have := hlt_j (5 + 4 * N + 5 * j + 4) (by omega); omega)
      have hNE : (2 * N + E + 1) * 2 ^ L + E + N + 2 ≤ (3 * L + 3) * 2 ^ L + 2 * L + 2 := by
        have h1 : (2 * N + E + 1) * 2 ^ L ≤ (3 * L + 3) * 2 ^ L := Nat.mul_le_mul_right _ (by omega)
        omega
      have hB_le : B ≤ (3 * L + 3) * 2 ^ L + 2 * L + 2 := by
        have hsum : B ≤ 2 ^ L + (N * 2 ^ L + N * 2 ^ L) + E * 2 ^ L + E + N + 2 := by dsimp only [B]; omega
        have hfac : 2 ^ L + (N * 2 ^ L + N * 2 ^ L) + E * 2 ^ L + E + N + 2 = (2 * N + E + 1) * 2 ^ L + E + N + 2 := by ring
        omega
      have h3L : 3 * L + 3 + 2 ≤ 8 * 2 ^ L := by omega
      have h2L : 2 * L + 2 ≤ 2 * 2 ^ L := by omega
      have hB_le2 : B ≤ (3 * L + 5) * 2 ^ L := by
        have hfac : (3 * L + 3) * 2 ^ L + 2 * 2 ^ L = (3 * L + 5) * 2 ^ L := by ring
        omega
      calc B ≤ (3 * L + 5) * 2 ^ L := hB_le2
        _ ≤ (8 * 2 ^ L) * 2 ^ L := Nat.mul_le_mul_right _ h3L
        _ = 2 ^ (2 * L + 3) := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        _ ≤ 2 ^ (2 * L + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    have hs_pow : s ≤ 2 ^ (6 * L + 77) := by
      have h3e18 : (3000000000000000000 : ℕ) ≤ 2 ^ 62 := by norm_num
      have hB3 : B ^ 3 ≤ 2 ^ (6 * L + 15) := by
        calc B ^ 3 ≤ (2 ^ (2 * L + 5)) ^ 3 := Nat.pow_le_pow_left hB_pow 3
          _ = 2 ^ ((2 * L + 5) * 3) := (Nat.pow_mul 2 _ 3).symm
          _ = 2 ^ (6 * L + 15) := congrArg (2 ^ ·) (by omega)
      calc s = 3000000000000000000 * B ^ 3 := rfl
        _ ≤ 2 ^ 62 * 2 ^ (6 * L + 15) := Nat.mul_le_mul h3e18 hB3
        _ = 2 ^ (6 * L + 77) := by rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have hP_pow : P ≤ 2 ^ (8 * L + 93) := by
      have h2k : (2000 : ℕ) ≤ 2 ^ 11 := by norm_num
      calc P = 2000 * s * B := rfl
        _ ≤ 2 ^ 11 * 2 ^ (6 * L + 77) * 2 ^ (2 * L + 5) := Nat.mul_le_mul (Nat.mul_le_mul h2k hs_pow) hB_pow
        _ = 2 ^ (8 * L + 93) := by rw [← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have hP2_pow : P2 ≤ 2 ^ (16 * L + 186) := by
      calc P2 = P * P := rfl
        _ ≤ 2 ^ (8 * L + 93) * 2 ^ (8 * L + 93) := Nat.mul_le_mul hP_pow hP_pow
        _ = 2 ^ (16 * L + 186) := by rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have h4eq : (4 : ℕ) = 2 ^ 2 := rfl
    have hr3_pow : r3 ≤ 2 ^ (16 * L + 188) := by
      have h1 : r3 ≤ 3 * P2 := Nat.sqrt_le_self _
      calc r3 ≤ 3 * P2 := h1
        _ ≤ 4 * 2 ^ (16 * L + 186) := Nat.mul_le_mul (by decide) hP2_pow
        _ = 2 ^ (16 * L + 188) := by rw [h4eq, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have hP2sq_pow : P2 * P2 ≤ 2 ^ (32 * L + 372) := by
      calc P2 * P2 ≤ 2 ^ (16 * L + 186) * 2 ^ (16 * L + 186) := Nat.mul_le_mul hP2_pow hP2_pow
        _ = 2 ^ (32 * L + 372) := by rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have h3P22_pow : 3 * P2 * P2 ≤ 2 ^ (32 * L + 374) := by
      calc 3 * P2 * P2 = 3 * (P2 * P2) := Nat.mul_assoc 3 P2 P2
        _ ≤ 4 * 2 ^ (32 * L + 372) := Nat.mul_le_mul (by decide) hP2sq_pow
        _ = 2 ^ (32 * L + 374) := by rw [h4eq, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have hr32_pow : r3_2 ≤ 2 ^ (32 * L + 374) := le_trans (Nat.sqrt_le_self _) h3P22_pow
    have hsq_3P22 : (3 * P2 * P2 + 1) ^ 2 + 2 ≤ V := by
      have h1 : 3 * P2 * P2 + 1 ≤ 2 ^ (32 * L + 375) := by
        have : 1 ≤ 2 ^ (32 * L + 374) := Nat.one_le_two_pow
        rw [Nat.pow_succ]; omega
      have h2 : (3 * P2 * P2 + 1) ^ 2 ≤ 2 ^ (64 * L + 750) := by
        calc (3 * P2 * P2 + 1) ^ 2 ≤ (2 ^ (32 * L + 375)) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 2 ^ ((32 * L + 375) * 2) := (Nat.pow_mul 2 _ 2).symm
          _ = 2 ^ (64 * L + 750) := congrArg (2 ^ ·) (by omega)
      have h3 : 2 ^ (64 * L + 750) ≤ W := h2pow_W _ (by omega)
      omega
    -- Pass 2: setup scalars
    obtain ⟨s2, hs2_run, hs2_out, hs2_r0, hs2_r2, hs2_r3, hs2_r13, hs2_r14, hs2_in,
        hs2_B, hs2_s, hs2_P, hs2_P2, hs2_r3m, hs2_r32m, hs2_cr, hs2_ci⟩ :=
      cmpSetupScalarsBImp_run (V := V) (M := M) hs1_r0 hs1_r2 hs1_r3 hs1_r4
        ⟨hsq_3P22, by have := h2pow_W (L + 5) (by omega); omega,
          by have h3e : (3000000000000000000 : ℕ) ≤ 2 ^ 62 := by norm_num
             have := h2pow_W 62 (by omega); omega,
          le_trans hB_pow (le_trans (h2pow_W _ (by omega)) (by omega))⟩ (by omega)
    have hs2_mem_in : ∀ j (hj : j < xs.length), memRead s2.mem j = xs[j] := fun j hj => by
      rw [hs2_in j hj, hs1_mem]; exact hmem j hj
    -- Pass 3: init accumulators
    obtain ⟨s3, hs3_run, hs3_out, hs3_r0, hs3_r2, hs3_r3, hs3_r13, hs3_r14, hs3_lo, hs3_acc⟩ :=
      cmpInitAccumBImp_run (V := V) (M := M) hlen_NE hs2_r0 hs2_r2 hs2_r3 hs2_r13 hs2_r14 hs2_mem_in
        (fun q hq => by
          have hx := hlt_j (5 + 2 * N + q) (by omega)
          have hz := hlt_j (5 + 3 * N + q) (by omega)
          have := h2pow_W (L + 2) (by omega)
          rw [Nat.pow_add] at this; norm_num at this; omega)
        (by have := h2pow_W (L + 5) (by omega); omega) (by omega)
    -- Pass 4: accumulate 2-local side effects
    have hs3_acc_Rz : ∀ b, b < N →
        memRead s3.mem (xs.length + 8 + b) = encZ (2 * Rz.oneLocalX[b]?.getD 0) ∧
        memRead s3.mem (xs.length + 8 + N + b) = encZ (2 * Rz.oneLocalZ[b]?.getD 0) ∧
        memRead s3.mem (xs.length + 8 + 2 * N + b) = encZ 0 := fun b hb => by
      have ⟨h1, h2, h3⟩ := hs3_acc b hb
      have hx : Rz.oneLocalX[b]?.getD 0 = decZ (xs[5 + 2 * N + b]?.getD 0) := by
        rw [h1x_Rz, List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map, List.getElem_range]
      have hz : Rz.oneLocalZ[b]?.getD 0 = decZ (xs[5 + 3 * N + b]?.getD 0) := by
        rw [h1z_Rz, List.getElem?_eq_getElem (by simp; omega), Option.getD_some, List.getElem_map, List.getElem_range]
      rw [hx, hz]; exact ⟨h1, h2, h3⟩
    obtain ⟨s4, hs4_run, hs4_out, hs4_r0, hs4_r2, hs4_r3, hs4_r13, hs4_r14, hs4_lo, hs4_cr, hs4_ci, hs4_acc⟩ :=
      cmpEdgeAccumBImp_run (B := B) (V := V) (M := M) hdec rfl hs3_r0 hs3_r2 hs3_r3 hs3_r13 hs3_r14
        (fun j hj => by rw [hs3_lo j (by omega)]; exact hs2_mem_in j hj)
        (by rw [hs3_lo _ (by omega), hs2_cr]; rfl) (by rw [hs3_lo _ (by omega), hs2_ci]; rfl) hs3_acc_Rz
        (fun x hx => by have := hlt x hx; omega)
        (by have h5k : 5000 * B ≤ 2 ^ (2 * L + 18) := by
              calc 5000 * B ≤ 2 ^ 13 * 2 ^ (2 * L + 5) := Nat.mul_le_mul (by norm_num) hB_pow
                _ = 2 ^ (2 * L + 18) := by rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
            have h1 := h2pow_W (2 * L + 19) (by omega)
            rw [Nat.pow_succ] at h1; omega)
        (by omega)
    -- Uniform accumulator `natAbs` bounds for Pass 5 and Pass 6
    set twoNetX : ℕ → ℤ := fun b =>
      2 * Rz.oneLocalX[b]?.getD 0 +
        (Rz.twoLocal.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
          (if t.1 = b then d.1 else 0) + (if t.2.1 = b then d.2.2.2.1 else 0)).sum
    set aZ : ℕ → ℤ := fun b =>
      2 * Rz.oneLocalZ[b]?.getD 0 +
        (Rz.twoLocal.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
          (if t.1 = b then d.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.1 else 0)).sum
    set bZ : ℕ → ℤ := fun b =>
      (Rz.twoLocal.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2
        (if t.1 = b then d.2.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.2.1 else 0)).sum
    set cRat2 : ℤ := (Rz.twoLocal.map fun t => (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.1).sum
    set cIrrat2 : ℤ := (Rz.twoLocal.map fun t => (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.2).sum
    have hsum_abs_le : ∀ (l : List (ℕ × ℕ × Bool × Bool × ℤ)) (f : (ℕ × ℕ × Bool × Bool × ℤ) → ℤ) (C : ℕ),
        (∀ t ∈ l, (f t).natAbs ≤ C * t.2.2.2.2.natAbs) →
        (l.map f).sum.natAbs ≤ C * (l.map fun t => t.2.2.2.2.natAbs).sum := fun l f C hf => by
      induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := Int.natAbs_add_le (f a) (tl.map f).sum
        have ha := hf a (List.mem_cons_self ..)
        have htl := ih (fun t ht => hf t (List.mem_cons_of_mem _ ht))
        rw [Nat.mul_add]; omega
    have h1_le : ∀ (l : List ℤ) (i : ℕ), (l[i]?.getD 0).natAbs ≤ (l.map Int.natAbs).sum := fun l i => by
      induction l generalizing i with
      | nil => simp
      | cons a tl ih => cases i with | zero => simp | succ i => simp only [List.getElem?_cons_succ, List.map_cons, List.sum_cons]; have := ih i; omega
    have hbd_b : ∀ b, b < N → (twoNetX b).natAbs ≤ 2 * B ∧ (aZ b).natAbs ≤ 2 * B ∧ (bZ b).natAbs ≤ 2 * B := fun b _ => by
      have h2 := Int.natAbs_add_le (2 * Rz.oneLocalX[b]?.getD (0 : ℤ))
        (Rz.twoLocal.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2; (if t.1 = b then d.1 else 0) + (if t.2.1 = b then d.2.2.2.1 else 0)).sum
      rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl] at h2
      have h2s := hsum_abs_le Rz.twoLocal (fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2; (if t.1 = b then d.1 else 0) + (if t.2.1 = b then d.2.2.2.1 else 0)) 2
        (fun t _ => by
          rcases cmpSideDelta_natAbs_le t.2.2.1 t.2.2.2.1 t.2.2.2.2 with ⟨hd1, _, _, hd4, _, _, _, _⟩
          refine le_trans (Int.natAbs_add_le _ _) ?_
          split_ifs <;> (try simp only [Int.natAbs_zero]) <;> omega)
      have ha := Int.natAbs_add_le (2 * Rz.oneLocalZ[b]?.getD (0 : ℤ))
        (Rz.twoLocal.map fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2; (if t.1 = b then d.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.1 else 0)).sum
      rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl] at ha
      have has := hsum_abs_le Rz.twoLocal (fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2; (if t.1 = b then d.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.1 else 0)) 2
        (fun t _ => by
          rcases cmpSideDelta_natAbs_le t.2.2.1 t.2.2.2.1 t.2.2.2.2 with ⟨_, hd2, _, _, hd5, _, _, _⟩
          refine le_trans (Int.natAbs_add_le _ _) ?_
          split_ifs <;> (try simp only [Int.natAbs_zero]) <;> omega)
      have hbs := hsum_abs_le Rz.twoLocal (fun t => let d := cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2; (if t.1 = b then d.2.2.1 else 0) + (if t.2.1 = b then d.2.2.2.2.2.1 else 0)) 2
        (fun t _ => by
          rcases cmpSideDelta_natAbs_le t.2.2.1 t.2.2.2.1 t.2.2.2.2 with ⟨_, _, hd3, _, _, hd6, _, _⟩
          refine le_trans (Int.natAbs_add_le _ _) ?_
          split_ifs <;> (try simp only [Int.natAbs_zero]) <;> omega)
      have h1x := h1_le Rz.oneLocalX b; have h1z := h1_le Rz.oneLocalZ b
      refine ⟨le_trans h2 (le_trans (Nat.add_le_add_left h2s _) (by dsimp only [B]; clear * - h1x; omega)),
              le_trans ha (le_trans (Nat.add_le_add_left has _) (by dsimp only [B]; clear * - h1z; omega)),
              le_trans hbs (by dsimp only [B]; clear * -; omega)⟩
    have hcRat2_bd : cRat2.natAbs ≤ 1003 * B := by
      have hs := hsum_abs_le Rz.twoLocal (fun t => (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.1) 1003
        (fun t _ => (cmpSideDelta_natAbs_le t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.1)
      dsimp only [cRat2, B]; exact le_trans hs (Nat.mul_le_mul_left 1003 (by omega))
    have hcIrrat2_bd : cIrrat2.natAbs ≤ 11 * B := by
      have hs := hsum_abs_le Rz.twoLocal (fun t => (cmpSideDelta t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.2) 11
        (fun t _ => (cmpSideDelta_natAbs_le t.2.2.1 t.2.2.2.1 t.2.2.2.2).2.2.2.2.2.2.2)
      dsimp only [cIrrat2, B]; exact le_trans hs (Nat.mul_le_mul_left 11 (by omega))
    have hV_p56 : 10000 * (P + 1) * (B + 1) * (s + 1) * (s + 1) + 10000 * (P + r3 + 1) * (B + 1) * (B + 1) +
        1000 * (P + 1) * (Rz.alpha.natAbs + Rz.beta.natAbs + 1) + xs.length + 50 * L + 200 ≤ V := by
      have hP1 : P + 1 ≤ 2 ^ (8 * L + 94) := by have : 1 ≤ 2 ^ (8 * L + 93) := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
      have hB1 : B + 1 ≤ 2 ^ (2 * L + 6) := by have : 1 ≤ 2 ^ (2 * L + 5) := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
      have hs1 : s + 1 ≤ 2 ^ (6 * L + 78) := by have : 1 ≤ 2 ^ (6 * L + 77) := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega
      have hr3P : P + r3 + 1 ≤ 2 ^ (16 * L + 190) := by
        have hP_le : P ≤ 2 ^ (16 * L + 188) := le_trans hP_pow (Nat.pow_le_pow_right (by decide) (by omega))
        have h1 : 1 ≤ 2 ^ (16 * L + 188) := Nat.one_le_two_pow
        rw [show 16 * L + 190 = (16 * L + 188) + 2 by omega, Nat.pow_add, show (2 : ℕ) ^ 2 = 4 from rfl]; omega
      have hab : Rz.alpha.natAbs + Rz.beta.natAbs + 1 ≤ 2 ^ (L + 2) := by
        have ha : Rz.alpha.natAbs < 2 ^ L := by rw [ha_Rz, decZ_natAbs]; have := hlt_j 3 (by omega); omega
        have hb : Rz.beta.natAbs < 2 ^ L := by rw [hb_Rz, decZ_natAbs]; have := hlt_j 4 (by omega); omega
        have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
        rw [Nat.pow_add, show (2 : ℕ) ^ 2 = 4 from rfl]; omega
      have ht1 : 10000 * (P + 1) * (B + 1) * (s + 1) * (s + 1) ≤ 2 ^ (22 * L + 270) := by
        calc _ ≤ 2 ^ 14 * 2 ^ (8 * L + 94) * 2 ^ (2 * L + 6) * 2 ^ (6 * L + 78) * 2 ^ (6 * L + 78) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hP1) hB1) hs1) hs1
          _ = 2 ^ (22 * L + 270) := by rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
      have ht2 : 10000 * (P + r3 + 1) * (B + 1) * (B + 1) ≤ 2 ^ (20 * L + 216) := by
        calc _ ≤ 2 ^ 14 * 2 ^ (16 * L + 190) * 2 ^ (2 * L + 6) * 2 ^ (2 * L + 6) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hr3P) hB1) hB1
          _ = 2 ^ (20 * L + 216) := by rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
      have ht3 : 1000 * (P + 1) * (Rz.alpha.natAbs + Rz.beta.natAbs + 1) ≤ 2 ^ (9 * L + 106) := by
        calc _ ≤ 2 ^ 10 * 2 ^ (8 * L + 94) * 2 ^ (L + 2) := Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hP1) hab
          _ = 2 ^ (9 * L + 106) := by rw [← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
      have h1 := h2pow_W (22 * L + 274) (by clear * -; omega)
      have ha : 2 ^ (22 * L + 270) ≤ 2 ^ (22 * L + 271) := Nat.pow_le_pow_right (by decide) (by clear * -; omega)
      have hb : 2 ^ (20 * L + 216) ≤ 2 ^ (22 * L + 271) := Nat.pow_le_pow_right (by decide) (by clear * -; omega)
      have hc : 2 ^ (9 * L + 106) ≤ 2 ^ (22 * L + 271) := Nat.pow_le_pow_right (by decide) (by clear * -; omega)
      have hd : xs.length + 50 * L + 200 ≤ 2 ^ (22 * L + 271) := by
        have h2L : 51 * L + 200 ≤ 256 * 2 ^ L := by clear * - hL_le_2L; omega
        calc xs.length + 50 * L + 200 ≤ 2 ^ 8 * 2 ^ L := by clear * - hlen h2L; omega
          _ = 2 ^ (L + 8) := by rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by clear * -; omega)
          _ ≤ 2 ^ (22 * L + 271) := Nat.pow_le_pow_right (by decide) (by clear * -; omega)
      have h4 : 4 * 2 ^ (22 * L + 271) ≤ 2 ^ (22 * L + 274) := by
        rw [show 22 * L + 274 = (22 * L + 271) + 3 by clear * -; omega, Nat.pow_add 2 (22 * L + 271) 3, show (2 : ℕ) ^ 3 = 8 from rfl]
        clear * -; omega
      clear * - ht1 ht2 ht3 ha hb hc hd h4 h1 hV_eq; omega
    -- Pass 5: header + sites
    obtain ⟨s5, hs5_run, hs5_out, hs5_r0, hs5_r2, hs5_r3, hs5_r13, hs5_r14, hs5_lo, hs5_hi⟩ :=
      cmpHeaderAndSitesBImp_run (B := B) (s := s) (P := P) (r3 := r3) (twoNetX := twoNetX) (aZ := aZ) (bZ := bZ)
        (cRat2 := cRat2) (cIrrat2 := cIrrat2) (V := V) (M := M) hdec hs4_r0 hs4_r2 hs4_r3 hs4_r13 hs4_r14
        (fun j hj => by rw [hs4_lo j (by clear * - hj; omega), hs3_lo j (by clear * - hj; omega)]; exact hs2_mem_in j hj)
        (by rw [hs4_lo _ (by clear * -; omega), hs3_lo _ (by clear * -; omega)]; exact hs2_s)
        (by rw [hs4_lo _ (by clear * -; omega), hs3_lo _ (by clear * -; omega)]; exact hs2_P)
        (by rw [hs4_lo _ (by clear * -; omega), hs3_lo _ (by clear * -; omega)]; exact hs2_r3m)
        hs4_cr hs4_ci hs4_acc
        ⟨hbd_b, hcRat2_bd, hcIrrat2_bd, by dsimp only [B]; omega, by dsimp only [B]; omega⟩
        ⟨le_trans (by
            have htail : 11 * Rz.N + 100 ≤ 50 * L + 200 := by clear * - hN_le_L; omega
            simp only [Nat.add_assoc]
            exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left htail _) _) _) _)
            (by simpa only [Nat.add_assoc] using hV_p56), fun x hx => by
          have hxlt := hlt x hx
          have h2L3 := h2pow_W (L + 3) (by clear * -; omega)
          rw [Nat.pow_add 2 L 3, show (2 : ℕ) ^ 3 = 8 from rfl] at h2L3
          clear * - hxlt h2L3 hV_eq; omega⟩
        (by clear * - hM_eq hlen hN_le_L; omega)
    -- Pass 6: intra-block edges
    set cRatTot : ℤ := 160 * Rz.constShift + cRat2 - 40 * ((List.range N).map aZ).sum
    set cIrratTot : ℤ := cIrrat2 + 2 * ((List.range N).map fun b => twoNetX b - bZ b).sum
    set constShift : ℤ := ((2880 * P * N * s * s : ℕ) : ℤ) + 3 * (P : ℤ) * cRatTot + 60 * (r3 : ℤ) * cIrratTot
    set alpha' : ℤ := ((480 * P : ℕ) : ℤ) * Rz.alpha + ((240 * P : ℕ) : ℤ)
    set beta' : ℤ := ((480 * P : ℕ) : ℤ) * Rz.beta - ((240 * P : ℕ) : ℤ)
    set hdr0 : List ℕ := [4 * N, 0, encZ constShift, encZ alpha', encZ beta']
    set sitesFlat : List ℕ := ((List.range N).flatMap fun b =>
      let p := Rz.sites[b]?.getD (0, 0)
      [(2 * p.1, 2 * p.2), (2 * p.1 + 1, 2 * p.2), (2 * p.1, 2 * p.2 + 1), (2 * p.1 + 1, 2 * p.2 + 1)]).flatMap
        fun p => [encZ p.1, encZ p.2]
    have hsf_len : sitesFlat.length = 8 * N := by
      have hgen : ∀ n (f : ℕ → List Point), (∀ b, (f b).length = 4) → (((List.range n).flatMap f).flatMap fun p => [encZ p.1, encZ p.2]).length = 8 * n := fun n f hf => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_append, List.length_append, ih]
          have h2 : ∀ l : List Point, (l.flatMap fun p => [encZ p.1, encZ p.2]).length = 2 * l.length := fun l => by
            induction l with | nil => simp | cons _ tl ih' => simp [List.flatMap_cons, ih']; omega
          rw [h2, hf n]; omega
      exact hgen N _ (fun _ => rfl)
    have hhs_len : (hdr0 ++ sitesFlat).length = 5 + 8 * N := by rw [List.length_append, hsf_len]; simp [hdr0]
    obtain ⟨s6, hs6_run, hs6_out, hs6_r0, hs6_r2, hs6_r3, hs6_r13, hs6_r14, hs6_lo, hs6_hi⟩ :=
      cmpEmitIntraPassBImp_run (len := xs.length) (N := N) (E := E) (B := B) (s := s) (P := P) (r3 := r3)
        (twoNetX := twoNetX) (aZ := aZ) (bZ := bZ) (acc := hdr0 ++ sitesFlat) (V := V) (M := M)
        hs5_r0 hs5_r2 hs5_r3 hs5_r13 (by rw [hs5_r14, hhs_len])
        (by rw [hs5_lo _ (by clear * -; omega), hs4_lo _ (by clear * -; omega), hs3_lo _ (by clear * -; omega)]; exact hs2_s)
        (by rw [hs5_lo _ (by clear * -; omega), hs4_lo _ (by clear * -; omega), hs3_lo _ (by clear * -; omega)]; exact hs2_P)
        (by rw [hs5_lo _ (by clear * -; omega), hs4_lo _ (by clear * -; omega), hs3_lo _ (by clear * -; omega)]; exact hs2_r3m)
        (fun b hb => ⟨by rw [hs5_lo _ (by clear * - hb; omega)]; exact (hs4_acc b hb).1,
          by rw [hs5_lo _ (by clear * - hb; omega)]; exact (hs4_acc b hb).2.1,
          by rw [hs5_lo _ (by clear * - hb; omega)]; exact (hs4_acc b hb).2.2⟩)
        hs5_hi hbd_b
        (by have hmul_id : ∀ a b c : ℕ, 2000 * a * c * c ≤ 10000 * a * (b + 1) * c * c := fun a b c => by
              rw [show 2000 * a * c * c = (2000 * a * 1) * (c * c) by ring,
                  show 10000 * a * (b + 1) * c * c = (10000 * a * (b + 1)) * (c * c) by ring]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (Nat.succ_pos b))
            have h1 := hmul_id (P + 1) B (s + 1)
            have h2 : 2000 * (P + r3 + 1) * (B + 1) ≤ 10000 * (P + r3 + 1) * (B + 1) * (B + 1) := by
              have ha : 2000 * (P + r3 + 1) * (B + 1) ≤ 10000 * (P + r3 + 1) * (B + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
              exact le_trans ha (Nat.le_mul_of_pos_right _ (Nat.succ_pos B))
            have h3 : xs.length + 8 + 3 * N + (hdr0 ++ sitesFlat).length + 18 * N + 40 ≤
                1000 * (P + 1) * (Rz.alpha.natAbs + Rz.beta.natAbs + 1) + xs.length + 50 * L + 200 := by
              rw [hhs_len]
              have htail : xs.length + 8 + 3 * N + (5 + 8 * N) + 18 * N + 40 ≤ xs.length + 50 * L + 200 := by
                clear * - hN_le_L; omega
              exact le_trans htail (by clear * -; omega)
            have hsum_le : ∀ a1 a2 b1 b2 c1 c2 : ℕ, a1 ≤ a2 → b1 ≤ b2 → c1 ≤ c2 →
                a1 + b1 + c1 ≤ a2 + b2 + c2 := fun _ _ _ _ _ _ ha hb hc => by omega
            have hcomb := hsum_le _ _ _ _ _ _ h1 h2 h3
            have hassoc : 10000 * (P + 1) * (B + 1) * (s + 1) * (s + 1) + 10000 * (P + r3 + 1) * (B + 1) * (B + 1) +
                (1000 * (P + 1) * (Rz.alpha.natAbs + Rz.beta.natAbs + 1) + xs.length + 50 * L + 200) =
                10000 * (P + 1) * (B + 1) * (s + 1) * (s + 1) + 10000 * (P + r3 + 1) * (B + 1) * (B + 1) +
                1000 * (P + 1) * (Rz.alpha.natAbs + Rz.beta.natAbs + 1) + xs.length + 50 * L + 200 := by
              simp only [Nat.add_assoc]
            have hleft : 2000 * (P + 1) * (s + 1) * (s + 1) + 2000 * (P + r3 + 1) * (B + 1) +
                (xs.length + 8 + 3 * N + (hdr0 ++ sitesFlat).length + 18 * N + 40) =
                2000 * (P + 1) * (s + 1) * (s + 1) + 2000 * (P + r3 + 1) * (B + 1) +
                xs.length + 8 + 3 * N + (hdr0 ++ sitesFlat).length + 18 * N + 40 := by
              simp only [Nat.add_assoc]
            rw [← hleft]; exact le_trans hcomb (by rw [hassoc]; exact hV_p56))
        (by rw [hhs_len]; clear * - hM_eq hlen hN_le_L; omega)
    -- Pass 7: inter-block edges + patch `edges.length`
    set wBase : ℤ := ((480 * P * s * s : ℕ) : ℤ)
    set intraFlat : List ℕ := ((List.range N).flatMap fun b =>
      let w02 : ℤ := wBase - 120 * (P : ℤ) * aZ b + 40 * (r3 : ℤ) * (twoNetX b - 3 * bZ b)
      let w03 : ℤ := wBase + 80 * (r3 : ℤ) * twoNetX b
      [ (4 * b, 4 * b + 1, wBase), (4 * b, 4 * b + 2, w02), (4 * b, 4 * b + 3, w03),
        (4 * b + 1, 4 * b + 2, wBase), (4 * b + 1, 4 * b + 3, wBase), (4 * b + 2, 4 * b + 3, wBase) ]).flatMap
        fun e => [e.1, e.2.1, encZ e.2.2]
    have hif_len : intraFlat.length = 18 * N := by
      have hgen : ∀ n (f : ℕ → List (ℕ × ℕ × ℤ)), (∀ b, (f b).length = 6) → (((List.range n).flatMap f).flatMap fun e => [e.1, e.2.1, encZ e.2.2]).length = 18 * n := fun n f hf => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_append, List.length_append, ih]
          have h3 : ∀ l : List (ℕ × ℕ × ℤ), (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2]).length = 3 * l.length := fun l => by
            induction l with | nil => simp | cons _ tl ih' => simp [List.flatMap_cons, ih']; omega
          rw [h3, hf n]; omega
      exact hgen N _ (fun _ => rfl)
    set maxRad := 2 ^ (33 * L + 376)
    have hrad_bd : ∀ j (hj : j < E), let cAbs := (Rz.twoLocal[j]'hj).2.2.2.2.natAbs
        3 * cAbs * P2 ≤ maxRad ∧ cAbs * r3_2 ≤ maxRad := fun j hj => by
      have hc : (Rz.twoLocal[j]'hj).2.2.2.2.natAbs < 2 ^ L := by
        have hget : Rz.twoLocal[j]'hj = (xs[5 + 4 * N + 5 * j]?.getD 0, xs[5 + 4 * N + 5 * j + 1]?.getD 0,
            xs[5 + 4 * N + 5 * j + 2]?.getD 0 != 0, xs[5 + 4 * N + 5 * j + 3]?.getD 0 != 0,
            decZ (xs[5 + 4 * N + 5 * j + 4]?.getD 0)) := by
          simp only [h2_Rz, List.getElem_map, List.getElem_range]
        rw [hget]; dsimp only; rw [decZ_natAbs]; have := hlt_j (5 + 4 * N + 5 * j + 4) (by omega); omega
      constructor
      · calc 3 * (Rz.twoLocal[j]'hj).2.2.2.2.natAbs * P2 ≤ 4 * 2 ^ L * 2 ^ (16 * L + 186) :=
              Nat.mul_le_mul (Nat.mul_le_mul (by decide) hc.le) hP2_pow
          _ = 2 ^ (17 * L + 188) := by rw [h4eq, ← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by clear * -; omega)
          _ ≤ maxRad := Nat.pow_le_pow_right (by decide) (by clear * -; omega)
      · calc (Rz.twoLocal[j]'hj).2.2.2.2.natAbs * r3_2 ≤ 2 ^ L * 2 ^ (32 * L + 374) := Nat.mul_le_mul hc.le hr32_pow
          _ = 2 ^ (33 * L + 374) := by rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by clear * -; omega)
          _ ≤ maxRad := Nat.pow_le_pow_right (by decide) (by clear * -; omega)
    have hsq_mrad : (maxRad + 1) ^ 2 + 2 ≤ V := by
      have h1 : maxRad + 1 ≤ 2 ^ (33 * L + 377) := by
        have hpos : 1 ≤ maxRad := Nat.one_le_two_pow
        have heq : 2 ^ (33 * L + 377) = maxRad * 2 := Nat.pow_succ 2 (33 * L + 376)
        clear * - hpos heq; omega
      have h2 : (maxRad + 1) ^ 2 ≤ 2 ^ (66 * L + 754) := by
        calc (maxRad + 1) ^ 2 ≤ (2 ^ (33 * L + 377)) ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 2 ^ ((33 * L + 377) * 2) := (Nat.pow_mul 2 _ 2).symm
          _ = 2 ^ (66 * L + 754) := congrArg (2 ^ ·) (by clear * -; omega)
      have h3 := h2pow_W (66 * L + 754) (by clear * -; omega)
      clear * - h2 h3 hV_eq; omega
    have hsqrt_mrad : Nat.sqrt maxRad ≤ 2 ^ (17 * L + 188) := by
      have hsq : maxRad ≤ (2 ^ (17 * L + 188)) * (2 ^ (17 * L + 188)) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by clear * -; omega)
      exact le_trans (Nat.sqrt_le_sqrt hsq) (Nat.sqrt_eq _).le
    have h40k_s : 40000 * s * (Nat.sqrt maxRad + 1) + 4 * N + 20 ≤ V := by
      have hsr : Nat.sqrt maxRad + 1 ≤ 2 ^ (17 * L + 189) := by
        have hpos : 1 ≤ 2 ^ (17 * L + 188) := Nat.one_le_two_pow
        rw [Nat.pow_succ]; clear * - hsqrt_mrad hpos; omega
      have h1 : 40000 * s * (Nat.sqrt maxRad + 1) ≤ 2 ^ (23 * L + 282) := by
        calc _ ≤ 2 ^ 16 * 2 ^ (6 * L + 77) * 2 ^ (17 * L + 189) := Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hs_pow) hsr
          _ = 2 ^ (23 * L + 282) := by rw [← Nat.pow_add, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by clear * -; omega)
      have h2 := h2pow_W (23 * L + 283) (by clear * -; omega)
      have hN_pow : 4 * N + 20 ≤ 2 ^ (23 * L + 282) := by
        have h1L : 4 * N + 20 ≤ 24 * 2 ^ L := by clear * - hN_le_L hL_le_2L; omega
        have h24 : 24 * 2 ^ L ≤ 2 ^ 5 * 2 ^ L := Nat.mul_le_mul_right _ (by decide)
        calc 4 * N + 20 ≤ 2 ^ 5 * 2 ^ L := le_trans h1L h24
          _ = 2 ^ (5 + L) := (Nat.pow_add 2 5 L).symm
          _ ≤ 2 ^ (23 * L + 282) := Nat.pow_le_pow_right (by decide) (by clear * -; omega)
      rw [Nat.pow_succ] at h2; clear * - h1 h2 hN_pow hV_eq; omega
    have hs_pos : 0 < s := by dsimp only [s, B]; positivity
    have hmem_s6 : ∀ j, j < xs.length + 6 → memRead s6.mem j = memRead s2.mem j := fun j hj => by
      rw [hs6_lo j (by clear * - hj; omega), hs5_lo j (by clear * - hj; omega), hs4_lo j (by clear * - hj; omega), hs3_lo j (by clear * - hj; omega)]
    obtain ⟨s7, hs7_run, hs7_out, hs7_r13, hs7_r14, hs7_hi⟩ :=
      cmpEmitInterPassBImp_run (s := s) (P2 := P2) (r3_2 := r3_2) (maxRad := maxRad)
        (acc := hdr0 ++ sitesFlat ++ intraFlat) (V := V) (M := M) hdec hs_pos hs6_r0 hs6_r2 hs6_r3 hs6_r13 hs6_r14
        (by rw [List.length_append, hhs_len]; clear * -; omega)
        (fun j hj => by rw [hmem_s6 j (by clear * - hj; omega)]; exact hs2_mem_in j hj)
        (by rw [hmem_s6 _ (by clear * -; omega)]; exact hs2_s) (by rw [hmem_s6 _ (by clear * -; omega)]; exact hs2_P2)
        (by rw [hmem_s6 _ (by clear * -; omega)]; exact hs2_r32m) hs6_hi hrad_bd
        ⟨hsq_mrad, h40k_s, by
            rw [List.length_append, hhs_len, hif_len]
            have h2L7 := h2pow_W (L + 7) (by clear * -; omega)
            rw [Nat.pow_add 2 L 7, show (2 : ℕ) ^ 7 = 128 from rfl] at h2L7
            clear * - hlen hN_le_L hE_le_L hL_le_2L h2L7 hV_eq; omega,
          le_trans hP2_pow (le_trans (h2pow_W (16 * L + 186) (by clear * -; omega)) (by clear * - hV_eq; omega)),
          le_trans hr32_pow (le_trans (h2pow_W (32 * L + 374) (by clear * -; omega)) (by clear * - hV_eq; omega)),
          fun x hx => by
            have hxlt := hlt x hx
            have h2L3 := h2pow_W (L + 3) (by clear * -; omega)
            rw [Nat.pow_add 2 L 3, show (2 : ℕ) ^ 3 = 8 from rfl] at h2L3
            clear * - hxlt h2L3 hV_eq; omega⟩
        (by rw [List.length_append, hhs_len, hif_len]; clear * - hM_eq hlen hN_le_L hE_le_L; omega)
    -- Match output list to `cmpToGridHeisFlat xs = gridHeisIntToNatList (cmpToGridHeisStruct Rz)`!
    set G := cmpToGridHeisStruct Rz
    set interFlat : List ℕ := (Rz.twoLocal.flatMap fun t =>
      let a := cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs
      if a = 0 then []
      else (cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e =>
        (4 * t.1 + e.1, 4 * t.2.1 + e.2.1, ((480 * s * a : ℕ) : ℤ) * e.2.2)).flatMap
        fun e => [e.1, e.2.1, encZ e.2.2]
    have hflat_eq : cmpToGridHeisFlat xs = gridHeisIntToNatList G := by unfold cmpToGridHeisFlat; rw [hdec]
    have hG_list : gridHeisIntToNatList G =
        [4 * N, G.edges.length, encZ constShift, encZ alpha', encZ beta'] ++ sitesFlat ++ intraFlat ++ interFlat := by
      unfold gridHeisIntToNatList
      have hG_sites : G.sites.flatMap (fun p => [encZ p.1, encZ p.2]) = sitesFlat := rfl
      have hG_edges : G.edges.flatMap (fun e => [e.1, e.2.1, encZ e.2.2]) = intraFlat ++ interFlat := by
        dsimp only [G, cmpToGridHeisStruct]; rw [List.flatMap_append]
      rw [hG_sites, hG_edges, ← List.append_assoc]; rfl
    have hlen_edges_flat : (intraFlat ++ interFlat).length = 3 * G.edges.length := by
      have hgen : ∀ l : List (ℕ × ℕ × ℤ), (l.flatMap fun e => [e.1, e.2.1, encZ e.2.2]).length = 3 * l.length := fun l => by
        induction l with | nil => simp | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
      have hG_edges : G.edges.flatMap (fun e => [e.1, e.2.1, encZ e.2.2]) = intraFlat ++ interFlat := by
        dsimp only [G, cmpToGridHeisStruct]; rw [List.flatMap_append]
      rw [← hG_edges, hgen]
    have hlen_eq_out : (hdr0 ++ sitesFlat ++ intraFlat ++ interFlat).length = (cmpToGridHeisFlat xs).length := by
      rw [hflat_eq, hG_list]; simp [hdr0]
    have hdiv3_eq : ((hdr0 ++ sitesFlat ++ intraFlat ++ interFlat).length - 5 - 8 * N) / 3 = G.edges.length := by
      have h1 : (hdr0 ++ sitesFlat ++ intraFlat ++ interFlat).length = 5 + 8 * N + (intraFlat ++ interFlat).length := by
        simp only [List.length_append, hsf_len, hdr0, List.length_cons, List.length_nil]; clear * -; omega
      rw [h1, hlen_edges_flat]; clear * -; omega
    have hG_edges_le : G.edges.length ≤ 6 * N + 4 * E := by
      have h2 : interFlat.length ≤ 12 * E := by
        have hgen : ∀ l : List (ℕ × ℕ × Bool × Bool × ℤ),
            ((l.flatMap fun t =>
              let a := cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs
              if a = 0 then []
              else (cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e =>
                (4 * t.1 + e.1, 4 * t.2.1 + e.2.1, ((480 * s * a : ℕ) : ℤ) * e.2.2)).flatMap
              fun e => [e.1, e.2.1, encZ e.2.2]).length ≤ 12 * l.length := fun l => by
          induction l with
          | nil => simp
          | cons t tl ih =>
            simp only [List.flatMap_cons, List.flatMap_append, List.length_append, List.length_cons]
            have hlen1 : ((let a := cmpAmpNat P2 r3_2 t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2)) t.2.2.2.2.natAbs
                if a = 0 then []
                else (cmpAlphaEntries t.2.2.1 t.2.2.2.1 (decide (0 ≤ t.2.2.2.2))).map fun e =>
                  (4 * t.1 + e.1, 4 * t.2.1 + e.2.1, ((480 * s * a : ℕ) : ℤ) * e.2.2)).flatMap
                fun e => [e.1, e.2.1, encZ e.2.2]).length ≤ 12 := by
              dsimp only
              split_ifs
              · simp
              · rcases t with ⟨u, v, p1, p2, c⟩; cases p1 <;> cases p2 <;> cases decide (0 ≤ c) <;> simp [cmpAlphaEntries]
            dsimp only at hlen1 ih ⊢; clear * - hlen1 ih; omega
        exact hgen Rz.twoLocal
      have h1 : (intraFlat ++ interFlat).length ≤ 18 * N + 12 * E := by
        rw [List.length_append, hif_len]; clear * - h2; omega
      clear * - h1 hlen_edges_flat; omega
    have hout_len_le : (cmpToGridHeisFlat xs).length ≤ 5 + 26 * N + 12 * E := by
      have h1 : (hdr0 ++ sitesFlat ++ intraFlat ++ interFlat).length = 5 + 8 * N + (intraFlat ++ interFlat).length := by
        simp only [List.length_append, hsf_len, hdr0, List.length_cons, List.length_nil]; clear * -; omega
      rw [← hlen_eq_out, h1, hlen_edges_flat]; clear * - hG_edges_le; omega
    -- Step bound for the whole 7-pass pipeline
    have hlog1 : Nat.log 2 (3 * P2 * P2 + 1) ≤ 32 * L + 375 := by
      have h1 : 3 * P2 * P2 + 1 < 2 ^ (32 * L + 376) := by
        have hgt : 1 < 2 ^ (32 * L + 374) := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by clear * -; omega))
        rw [show 32 * L + 376 = (32 * L + 374) + 2 by clear * -; omega, Nat.pow_add 2 (32 * L + 374) 2, show (2 : ℕ) ^ 2 = 4 from rfl]
        clear * - h3P22_pow hgt; omega
      exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (Nat.succ_ne_zero _)).mpr h1)
    have hlog2 : Nat.log 2 (maxRad + 1) ≤ 33 * L + 377 := by
      have h1 : maxRad + 1 < 2 ^ (33 * L + 378) := by
        have hgt : 1 < 2 ^ (33 * L + 376) := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by clear * -; omega))
        have hm_eq : maxRad = 2 ^ (33 * L + 376) := rfl
        rw [hm_eq, show 33 * L + 378 = (33 * L + 376) + 2 by clear * -; omega, Nat.pow_add 2 (33 * L + 376) 2, show (2 : ℕ) ^ 2 = 4 from rfl]
        clear * - hgt; omega
      exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) (Nat.succ_ne_zero _)).mpr h1)
    have hbranch := hs2_run.seq (hs3_run.seq (hs4_run.seq (hs5_run.seq (hs6_run.seq (hs7_run.seq (BImp.Run.skip _ V M))))))
    have hif := BImp.Run.ifNz_true (c := .reg 1) (e := .skip) (by simp [RExpr.eval, hs1_r1])
      (by simp [RExpr.maxVal, hs1_r1]; have h1W : 1 ≤ W := h2pow_W 0 (by clear * -; omega); clear * - hV_eq h1W; omega) hbranch
    have hfull : cmpToGridHeisBImp.Run st s7 (pSteps.eval L) V M :=
      (hs1_run.seq (hif.seq (BImp.Run.skip _ V M))).mono
        (by simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, RExpr.steps]
            have hE_log : E * (40 * (Nat.log 2 (maxRad + 1) + 2) + 320) ≤ L * (40 * (33 * L + 379) + 320) :=
              Nat.mul_le_mul hE_le_L (by clear * - hlog2; omega)
            have hquad : L * (40 * (33 * L + 379) + 320) = 1320 * L ^ 2 + 15480 * L := by ring
            dsimp only [E, P2, P, s] at hlog1 hE_log
            clear * - hN_le_L hE_le_L hlog1 hE_log hquad; omega) le_rfl le_rfl
    refine ⟨s7, hfull, hs7_out.trans (hs6_out.trans (hs5_out.trans (hs4_out.trans (hs3_out.trans (hs2_out.trans (hs1_out.trans hout)))))),
      by rw [hs7_r14, hlen_eq_out],
      by rw [hs7_r13]; have h2L7 := h2pow_W (L + 7) (by clear * -; omega); rw [Nat.pow_add 2 L 7, show (2 : ℕ) ^ 7 = 128 from rfl] at h2L7; clear * - hlen hN_le_L hE_le_L hout_len_le hL_le_2L h2L7 hV_eq; omega,
      by rw [hs7_r13]; clear * - hM_eq hlen hN_le_L hE_le_L hout_len_le; omega,
      by simp only [pSteps, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; clear * - hout_len_le hN_le_L hE_le_L; omega,
      fun j hj => ?_⟩
    rw [hs7_r13]
    have hj' : j < (hdr0 ++ sitesFlat ++ intraFlat ++ interFlat).length := by rwa [hlen_eq_out]
    have hread := hs7_hi j hj'
    rw [hdiv3_eq] at hread
    rw [hread]
    have hget_G : (cmpToGridHeisFlat xs)[j]'hj =
        ([4 * N, G.edges.length, encZ constShift, encZ alpha', encZ beta'] ++ sitesFlat ++ intraFlat ++ interFlat)[j]'(by rw [← hG_list, ← hflat_eq]; exact hj) := by
      congr 1; exact hflat_eq.trans hG_list
    rw [hget_G]
    by_cases hj1 : j = 1
    · subst hj1; simp [hdr0]
    · simp only [hj1, ↓reduceIte]
      have hget_hdr_eq : ∀ (h1 h2 rest : List ℕ) (k : ℕ) (hl1 : h1.length = 5) (hl2 : h2.length = 5)
          (hk1 : k < (h1 ++ rest).length) (hk2 : k < (h2 ++ rest).length),
          (∀ hk : k < 5, h1[k]'(by omega) = h2[k]'(by omega)) →
          (h1 ++ rest)[k]'hk1 = (h2 ++ rest)[k]'hk2 := by
        intro h1 h2 rest k hl1 hl2 hk1 hk2 heq
        by_cases hk5 : k < 5
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          exact heq hk5
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          congr 1; omega
      have h1a : hdr0 ++ sitesFlat ++ intraFlat ++ interFlat = hdr0 ++ (sitesFlat ++ intraFlat ++ interFlat) := by
        simp only [List.append_assoc]
      have h2a : [4 * N, G.edges.length, encZ constShift, encZ alpha', encZ beta'] ++ sitesFlat ++ intraFlat ++ interFlat =
          [4 * N, G.edges.length, encZ constShift, encZ alpha', encZ beta'] ++ (sitesFlat ++ intraFlat ++ interFlat) := by
        simp only [List.append_assoc]
      rw [List.getElem_of_eq h1a hj', List.getElem_of_eq h2a _]
      apply hget_hdr_eq hdr0 [4 * N, G.edges.length, encZ constShift, encZ alpha', encZ beta'] (sitesFlat ++ intraFlat ++ interFlat) j
        (by simp [hdr0]) (by simp)
      intro hj5
      have hj_cases : j = 0 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by clear * - hj1 hj5; omega
      rcases hj_cases with rfl | rfl | rfl | rfl <;> rfl

end Stage6


end QMC.QMA
