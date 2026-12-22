import QMC.DiamondWires.Section6Mobius
import QMC.DiamondWires.DWPipeline

/-!
# Bridge from Signed Single-Wire Pair Couplings to `DWPipeline.DWAnalyticalBridge` (`DWBridgeOfPair.lean`)

Connects `Section6Mobius.section6_master_groundEnergy_approx` and
`Section6Core.isolated_pair_K_readout_and_spec` directly to `DWPipeline.DWAnalyticalBridge`:

1. `SignedPairCouplingHyp`: minimal extension of `Section6Core.PairCouplingHyp` recording the
   exact parity sign `(-1)^m` of the isolated-pair coupling `J = E_t - E_s` (`E_s < E_t` for even
   `m`, `E_t < E_s` for odd `m`).
2. Exact coarse-graph endpoint degree identities (`coarseEdgesFlat_link_deg`,
   `coarseEdgesFlat_contact_deg`), `Fintype.card (Inc src dst v) = centerDeg edges v.val`, and
   exact matrix identity `coarseEffectiveHam = H_heis_full`.
3. Exact embedded-network active-sector ground-energy bridge
   `dwNetworkOfEmbedded_groundEnergy_eq_active` via `WireTrotter.dwNetwork_active_groundEnergy_eq`.
4. `dwAnalyticalBridge_of_signedPair`: constructs a complete `DWPipeline.DWAnalyticalBridge`
   discharging all 5 analytical clauses (pair signs, `CompSpectralSpec` for 11 pair types + `N`
   isolated stars + all connected Möbius subsets, `PathEncoding` scale separation `F_min ≫ J ≫ W`,
   network additivity + Möbius shift error `≤ Λ / 16`, and bit-precision/rounding error `≤ Λ / 4`).

- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace QMC.DiamondWires.DWBridgeOfPair

open Matrix BigOperators Finset
open QMC.Spin QMC.Reduction QMC.QMA QMC.QMA.RoutingRAM QMC.QMA.SpectralApprox
open QMC.DiamondWires QMC.DiamondWires.OpenChainGap QMC.DiamondWires.TransferBuffer QMC.DiamondWires.NetworkContraction
open QMC.DiamondWires.LatticeEmbedding QMC.DiamondWires.PathEncoding
open QMC.DiamondWires.WireTrotter QMC.DiamondWires.DWCompEval QMC.DiamondWires.DWEvalPure
open QMC.DiamondWires.DWEvalSpec QMC.DiamondWires.DWEvalJobFmt QMC.DiamondWires.DWEmbedRAM
open QMC.DiamondWires.DWPipeline
open QMC.DiamondWires.Section6Core QMC.DiamondWires.Section6MultiWire QMC.DiamondWires.Section6Mobius

noncomputable section

/-! ## Section 1: `SignedPairCouplingHyp` & Elementary Quantitative Helpers -/

/-- Minimal extension of `Section6Core.PairCouplingHyp` recording the parity sign of `J = E_t - E_s`
    for isolated diamond-wire pairs (`E_s < E_t` antiferromagnetic for even `m`, `E_t < E_s`
    ferromagnetic for odd `m`). -/
structure SignedPairCouplingHyp (h : BaseTraceHyp) (P : Sec6Params h)
    extends PairCouplingHyp h P where
  hsign : ∀ (L m d1 d2 halfLen : ℕ) (_hL : L_sw0 ≤ L)
    (_hm_lo : L ≤ m) (_hm_hi : m ≤ 2 * L) (_hd1_lo : 1 ≤ d1) (_hd1_hi : d1 ≤ 3)
    (_hd2_lo : 1 ≤ d2) (_hd2_hi : d2 ≤ 3)
    (_hh_lo : L ≤ 2 * halfLen) (_hh_hi : 2 * halfLen ≤ 2 * L),
    (m % 2 = 0 → E_s m d1 d2 halfLen < E_t m d1 d2 halfLen) ∧
    (m % 2 = 1 → E_t m d1 d2 halfLen < E_s m d1 d2 halfLen)

/-- Elementary AM–GM bound: `b * √x ≤ a * x + b² / (4 a)` for `a > 0`, `x ≥ 0`. -/
private lemma mul_sqrt_le_linear {a b x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    b * Real.sqrt x ≤ a * x + b ^ 2 / (4 * a) := by
  have hsq : 0 ≤ (Real.sqrt a * Real.sqrt x - b / (2 * Real.sqrt a)) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hexp : (Real.sqrt a * Real.sqrt x - b / (2 * Real.sqrt a)) ^ 2 =
      Real.sqrt a ^ 2 * Real.sqrt x ^ 2 - b * Real.sqrt x + b ^ 2 / (4 * Real.sqrt a ^ 2) := by
    field_simp [hne]; ring
  rw [hexp, h1, h2] at hsq
  linarith only [hsq]

private lemma nat_log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

private lemma nat_lt_two_pow_log2_succ (n : ℕ) : n < 2 ^ (Nat.log2 n + 1) := by
  rw [Nat.log2_eq_log_two]
  exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) n

private lemma real_log_two_le_one : Real.log 2 ≤ 1 := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith only [this]
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr h2e

private lemma real_log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog : Real.log (Real.exp 1) < Real.log ((2 : ℝ) ^ (2 : ℕ)) :=
    Real.log_lt_log (Real.exp_pos 1) (by norm_num; exact he4)
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith only [hlog]

private lemma real_log_le_nat_log2_succ (n : ℕ) :
    Real.log ((n : ℝ) + 2) ≤ ((Nat.log2 (n + 2) + 1 : ℕ) : ℝ) := by
  have hlt : ((n : ℝ) + 2) ≤ (2 : ℝ) ^ (Nat.log2 (n + 2) + 1) := by
    exact_mod_cast (nat_lt_two_pow_log2_succ (n + 2)).le
  have hlog : Real.log ((n : ℝ) + 2) ≤ Real.log ((2 : ℝ) ^ (Nat.log2 (n + 2) + 1)) :=
    Real.log_le_log (by positivity) hlt
  rw [Real.log_pow] at hlog
  have hnn : (0 : ℝ) ≤ ((Nat.log2 (n + 2) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith only [hlog, real_log_two_le_one, hnn]

private lemma two_inv_pow_le_exp_neg {c : ℝ} (_hc : 0 < c) (L : ℕ) :
    (2 : ℝ)⁻¹ ^ ((Nat.ceil (2 * c) + 1) * L) ≤ Real.exp (-c * (L : ℝ)) := by
  set K : ℕ := Nat.ceil (2 * c) + 1
  have hK_ge : 2 * c ≤ (K : ℝ) := by
    dsimp only [K]; push_cast; linarith [Nat.le_ceil (2 * c)]
  have hKL : c * (L : ℝ) ≤ ((K * L : ℕ) : ℝ) * Real.log 2 := by
    have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
    have h1 : c ≤ (K : ℝ) * Real.log 2 := by nlinarith only [hK_ge, real_log_two_ge_half, hK_nn]
    push_cast
    nlinarith only [h1, hL_nn]
  have hrew : (2 : ℝ)⁻¹ ^ (K * L) = Real.exp (-(((K * L : ℕ) : ℝ) * Real.log 2)) := by
    rw [inv_pow, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hrew]
  exact Real.exp_le_exp.mpr (by linarith only [hKL])

private lemma abs_int_le_zEnc (z : ℤ) : |(z : ℝ)| ≤ (zEnc z : ℝ) := by
  have hnat : z.natAbs ≤ zEnc z := by unfold zEnc; split_ifs <;> omega
  have hcast : |(z : ℝ)| = (z.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hcast]
  exact_mod_cast hnat

private lemma abs_int_add_one_le_zEnc (z : ℤ) : |(z : ℝ) + 1| ≤ (zEnc z : ℝ) + 1 := by
  have h1 := abs_add_le (z : ℝ) 1
  have h2 := abs_int_le_zEnc z
  norm_num at h1; linarith only [h1, h2]

private lemma abs_int_sub_one_le_zEnc (z : ℤ) : |(z : ℝ) - 1| ≤ (zEnc z : ℝ) + 1 := by
  have h1 := abs_sub (z : ℝ) 1
  have h2 := abs_int_le_zEnc z
  norm_num at h1; linarith only [h1, h2]

private lemma nat_log2_four_mul_eq {n : ℕ} (hn : 1 ≤ n) :
    Nat.log2 (4 * n) = Nat.log2 n + 2 := by
  have h4 : 4 * n = 2 * (2 * n) := by omega
  rw [h4, Nat.log2_two_mul (by omega), Nat.log2_two_mul (by omega)]

/-! ## Section 2: Coarse-Graph Degrees & Exact `coarseEffectiveHam = H_heis_full` Identity -/

/-- Exact agreement between `centerDeg (coarseEdgesFlat G q) v` and the cardinality of the
    incident-edge filter on `Fin (coarseEdges G q).length`, plus `centerDeg ≤ 3`. -/
lemma centerDeg_coarseEdgesFlat_le_three (G : SourceGraph) {q : ℕ}
    (hq : 12 + G.maxWeight ≤ q) (v : ℕ) :
    centerDeg (coarseEdgesFlat G q) v ≤ 3 := by
  have hce : centerDeg (coarseEdgesFlat G q) v =
      (Finset.univ.filter fun i : Fin (coarseEdges G q).length =>
        (coarseEdges G q)[i.val].u = v ∨ (coarseEdges G q)[i.val].v = v).card := by
    unfold centerDeg coarseEdgesFlat
    rw [List.filter_map, List.length_map]
    have hmap_idx : coarseEdges G q = (List.finRange (coarseEdges G q).length).map fun i => (coarseEdges G q)[i.val] :=
      (List.map_getElem_finRange _).symm
    conv_lhs => rw [hmap_idx, List.filter_map, List.length_map]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext i; simp [Function.comp_def]
  rw [hce]
  exact coarse_degree_le_three G hq v

/-- Exact identity `Fintype.card (Inc src dst v) = centerDeg edges v.val` for any loop-free edge
    list `edges` on `Fin N` (and preserved under `attachWireLens L h`). -/
lemma card_Inc_eq_centerDeg {N : ℕ} (edges : List (ℕ × ℕ × ℕ))
    (hvalid : ∀ e ∈ edges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1)
    (v : Fin N) :
    let src : Fin edges.length → Fin N := fun e =>
      ⟨(edges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩
    let dst : Fin edges.length → Fin N := fun e =>
      ⟨(edges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩
    Fintype.card (Inc src dst v) = centerDeg edges v.val := by
  intro src dst
  let S : Finset (Fin edges.length) := Finset.univ.filter fun e => src e = v ∨ dst e = v
  let toS : Inc src dst v → S := fun ⟨⟨e, b⟩, hb⟩ =>
    ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      cases b with
      | false => exact Or.inl hb
      | true => exact Or.inr hb⟩⟩
  let fromS : S → Inc src dst v := fun ⟨e, he⟩ =>
    if h1 : src e = v then ⟨(e, false), h1⟩
    else ⟨(e, true), ((Finset.mem_filter.mp he).2).resolve_left h1⟩
  have hleft : Function.LeftInverse fromS toS := by
    rintro ⟨⟨e, b⟩, hb⟩
    have hne : src e ≠ dst e := fun heq =>
      (hvalid _ (List.getElem_mem e.isLt)).2.2 (congrArg Fin.val heq)
    cases b with
    | false =>
      have h1 : src e = v := hb
      apply Subtype.ext; simp [fromS, toS, h1]
    | true =>
      have h2 : dst e = v := hb
      have h1 : src e ≠ v := fun hs => hne (hs.trans h2.symm)
      apply Subtype.ext; simp [fromS, toS, h1]
  have hright : Function.RightInverse fromS toS := by
    rintro ⟨e, he⟩
    apply Subtype.ext
    by_cases h1 : src e = v <;> simp [fromS, toS, h1]
  have hcard1 : Fintype.card (Inc src dst v) = S.card := by
    rw [Fintype.card_congr ⟨toS, fromS, hleft, hright⟩, Fintype.card_coe]
  have hcard2 : centerDeg edges v.val = S.card := by
    unfold centerDeg
    have hmap_idx : edges = (List.finRange edges.length).map fun i => edges[i.val] :=
      (List.map_getElem_finRange _).symm
    conv_lhs => rw [hmap_idx, List.filter_map, List.length_map]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext e
    simp [S, src, dst, Function.comp_def, Fin.ext_iff]
  exact hcard1.trans hcard2.symm

lemma centerDeg_attachWireLens (L h : ℕ) (edges : List (ℕ × ℕ × ℕ)) (v : ℕ) :
    centerDeg (attachWireLens L h edges) v = centerDeg edges v := by
  unfold centerDeg attachWireLens
  rw [List.filter_map, List.length_map]
  rfl

/-- Linear upper bounds `(coarseEdgesFlat G q).length ≤ 3 * N` and `G.totalWeight ≤ 3 * N`. -/
lemma coarseEdgesFlat_length_and_weight_le (G : SourceGraph) {q : ℕ}
    (hq : 12 + G.maxWeight ≤ q) :
    let N := G.sites.length * tileSize q
    (coarseEdgesFlat G q).length ≤ 3 * N ∧ G.totalWeight ≤ 3 * N := by
  intro N
  have hvalid : ∀ e ∈ coarseEdgesFlat G q, e.1 < N := fun e he => by
    rcases List.mem_map.mp he with ⟨ce, hce, rfl⟩
    have hv := coarseEdges_valid G hq ce hce
    have hcl : (coarseCenters G q).length = N := by rw [coarseCenters_length]; rfl
    exact hcl ▸ hv.1
  have hsum : (coarseEdgesFlat G q).length ≤ ∑ v ∈ Finset.range N, centerDeg (coarseEdgesFlat G q) v := by
    have hle_per : ∀ (l : List (ℕ × ℕ × ℕ)), (∀ e ∈ l, e.1 < N) →
        l.length ≤ ∑ v ∈ Finset.range N, (l.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hl
        have ha : a.1 < N := hl a List.mem_cons_self
        have htl := ih (fun e he => hl e (List.mem_cons_of_mem _ he))
        have hstep : ∑ v ∈ Finset.range N, ((a :: tl).filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length =
            (∑ v ∈ Finset.range N, if a.1 = v ∨ a.2.1 = v then 1 else 0) +
            ∑ v ∈ Finset.range N, (tl.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [List.filter_cons]
          by_cases h : a.1 = v ∨ a.2.1 = v <;> simp [h, Nat.add_comm]
        have h1 : 1 ≤ ∑ v ∈ Finset.range N, if a.1 = v ∨ a.2.1 = v then 1 else 0 := by
          simpa only [true_or, ↓reduceIte] using
            Finset.single_le_sum (f := fun v => if a.1 = v ∨ a.2.1 = v then 1 else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ha)
        simp only [List.length_cons]
        rw [hstep]
        omega
    exact hle_per (coarseEdgesFlat G q) hvalid
  have hE_le : (coarseEdgesFlat G q).length ≤ 3 * N := by
    calc (coarseEdgesFlat G q).length
        ≤ ∑ v ∈ Finset.range N, centerDeg (coarseEdgesFlat G q) v := hsum
      _ ≤ ∑ _v ∈ Finset.range N, 3 := Finset.sum_le_sum fun v _ => centerDeg_coarseEdgesFlat_le_three G hq v
      _ = 3 * N := by simp [mul_comm]
  have hK_le : G.totalWeight ≤ 3 * N := by
    have hlen : (coarseEdgesFlat G q).length = G.sites.length * (12 * q - 12) + G.totalWeight := by
      unfold coarseEdgesFlat; rw [List.length_map, coarseEdges_length G (by omega)]
    omega
  exact ⟨hE_le, hK_le⟩

private lemma list_filter_flatMap_eq_nil {α β : Type*} (l : List α) (f : α → List β) (p : β → Bool)
    (h : ∀ a ∈ l, ∀ b ∈ f a, p b = false) :
    (l.flatMap f).filter p = [] := by
  rw [List.filter_eq_nil_iff]
  intro b hb
  rcases List.mem_flatMap.mp hb with ⟨a, ha, hba⟩
  simp [h a ha b hba]

private lemma list_filter_map_range_singleton {α : Type*} (n : ℕ) (f : ℕ → α) (p : α → Bool)
    (k : ℕ) (hk : k < n) (hiff : ∀ i < n, p (f i) = true ↔ i = k) :
    ((List.range n).map f).filter p = [f k] := by
  rw [List.filter_map]
  have hrf : (List.range n).filter (p ∘ f) = [k] := by
    have haux' : ∀ m : ℕ, m ≤ n → (List.range m).filter (p ∘ f) = if k < m then [k] else [] := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.filter_append, ih (by omega), List.filter_cons, List.filter_nil]
        have hm_lt : m < n := by omega
        by_cases hkm : k < m
        · have hne : m ≠ k := by omega
          have hpf : p (f m) = false := by
            cases hc : p (f m)
            · rfl
            · exact absurd ((hiff m hm_lt).mp hc) hne
          simp [hkm, show k < m + 1 by omega, hpf]
        · by_cases hkeq : k = m
          · subst hkeq
            have hpt : p (f k) = true := (hiff k hk).mpr rfl
            simp [hpt]
          · have hkn : ¬ k < m + 1 := by omega
            have hpf : p (f m) = false := by
              cases hc : p (f m)
              · rfl
              · exact absurd ((hiff m hm_lt).mp hc) (Ne.symm hkeq)
            simp [hkm, hkn, hpf]
    simpa [hk] using haux' n le_rfl
  rw [hrf]; rfl

private lemma list_filter_flatMap_range_singleton {α : Type*} (n : ℕ) (f : ℕ → List α) (p : α → Bool)
    (k : ℕ) (hk : k < n) (hother : ∀ i < n, i ≠ k → ∀ x ∈ f i, p x = false) :
    ((List.range n).flatMap f).filter p = (f k).filter p := by
  have haux : ∀ m : ℕ, m ≤ n →
      ((List.range m).flatMap f).filter p = if k < m then (f k).filter p else [] := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.filter_append, ih (by omega),
        List.flatMap_singleton]
      have hm_lt : m < n := by omega
      by_cases hkm : k < m
      · have hnil : (f m).filter p = [] := by
          rw [List.filter_eq_nil_iff]; intro x hx; simp [hother m hm_lt (by omega) x hx]
        simp [hkm, show k < m + 1 by omega, hnil]
      · by_cases hkeq : k = m
        · subst hkeq; simp
        · have hkn : ¬ k < m + 1 := by omega
          have hnil : (f m).filter p = [] := by
            rw [List.filter_eq_nil_iff]; intro x hx; simp [hother m hm_lt (Ne.symm hkeq) x hx]
          simp [hkm, hkn, hnil]
  simpa [hk] using haux n le_rfl

/-- Every `.link` edge in `coarseEdgesFlat G q` connects two endpoints of exact degree `2`. -/
lemma coarseEdgesFlat_link_deg (G : SourceGraph) {q : ℕ} (hq : 12 + G.maxWeight ≤ q)
    {e : ℕ × ℕ × ℕ} (he : e ∈ coarseEdgesFlat G q) (hkind : e.2.2 = 1) :
    centerDeg (coarseEdgesFlat G q) e.1 = 2 ∧ centerDeg (coarseEdgesFlat G q) e.2.1 = 2 := by
  rcases List.mem_map.mp he with ⟨ce, hce, rfl⟩
  have hce_kind : ce.kind = .link := by
    cases hk : ce.kind <;> simp [hk, wireKindCode] at hkind ⊢
  have hts : tileSize q = outerLen q + innerLen q := by unfold tileSize outerLen innerLen; omega
  have hol_ge : 67 ≤ outerLen q := by unfold outerLen; omega
  have hil_ge : 66 ≤ innerLen q := by unfold innerLen; omega
  have hts_pos : 0 < tileSize q := by unfold tileSize; omega
  -- Locate `ce` in `coarseEdges G q`: it MUST be the unique link of some tile `vIdx < G.sites.length`!
  unfold coarseEdges at hce
  rcases List.mem_append.mp hce with h_int | h_cont
  · rcases List.mem_flatMap.mp h_int with ⟨vIdx, hvIdx_r, hce_v⟩
    have hvIdx : vIdx < G.sites.length := List.mem_range.mp hvIdx_r
    unfold tileInternalEdges at hce_v
    rcases List.mem_append.mp hce_v with h_paths | h_link
    · rcases List.mem_append.mp h_paths with h_out | h_in
      · rcases List.mem_map.mp h_out with ⟨_, _, hEq⟩; rw [← hEq] at hce_kind; cases hce_kind
      · rcases List.mem_map.mp h_in with ⟨_, _, hEq⟩; rw [← hEq] at hce_kind; cases hce_kind
    · rcases List.mem_singleton.mp h_link with rfl
      -- Now `ce = ⟨innerIdx q vIdx 0, outerIdx q vIdx 0, .link⟩`!
      have hdeg_eq : ∀ c : ℕ, centerDeg (coarseEdgesFlat G q) c =
          ((coarseEdges G q).filter fun x => decide (x.u = c ∨ x.v = c)).length := fun c => by
        unfold centerDeg coarseEdgesFlat; rw [List.filter_map, List.length_map]; rfl
      -- Helper: no contact edge touches `innerIdx q vIdx 0` or `outerIdx q vIdx 0`!
      have hcont_avoid : ∀ c : ℕ, (c % tileSize q = 0 ∨ c % tileSize q = outerLen q) →
          ∀ se ∈ G.edges, ∀ x ∈ sourceEdgeContacts G q se, decide (x.u = c ∨ x.v = c) = false := by
        intro c hc se hse x hx
        unfold sourceEdgeContacts at hx
        rcases List.mem_map.mp hx with ⟨idx, hidx_r, rfl⟩
        have hidx : idx < se.2.2 := List.mem_range.mp hidx_r
        have hkm : se.2.2 ≤ G.maxWeight := G.le_maxWeight hse
        set d := triDirOf (G.sites.getD se.1 (0, 0)) (G.sites.getD se.2.1 (0, 0))
        set dOpp := oppDir d
        have hd_lt : d.val < 6 := d.isLt
        have hdO_lt : dOpp.val < 6 := dOpp.isLt
        have hdq : d.val * q ≤ 5 * q := Nat.mul_le_mul_right q (by omega)
        have hdOq : dOpp.val * q ≤ 5 * q := Nat.mul_le_mul_right q (by omega)
        set iU := d.val * q + (6 + idx) - 5
        set iV := dOpp.val * q + (q - (6 + idx)) - 5
        have hiU_lo : 1 ≤ iU := by dsimp [iU]; omega
        have hiU_hi : iU < outerLen q := by dsimp [iU]; unfold outerLen; omega
        have hiV_lo : 1 ≤ iV := by dsimp [iV]; omega
        have hiV_hi : iV < outerLen q := by dsimp [iV]; unfold outerLen; omega
        have hmodU : outerIdx q se.1 iU % tileSize q = iU := by
          unfold outerIdx; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hmodV : outerIdx q se.2.1 iV % tileSize q = iV := by
          unfold outerIdx; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [decide_eq_false_iff_not]; rintro (h1 | h2)
        · have := congrArg (· % tileSize q) h1; rw [hmodU] at this; rcases hc with hc | hc <;> omega
        · have := congrArg (· % tileSize q) h2; rw [hmodV] at this; rcases hc with hc | hc <;> omega
      -- Helper: edges in other tiles `w ≠ vIdx` never touch any vertex `c` in tile `vIdx`!
      have htile_other : ∀ c : ℕ, vIdx * tileSize q ≤ c → c < (vIdx + 1) * tileSize q →
          ∀ w < G.sites.length, w ≠ vIdx →
          ∀ x ∈ tileInternalEdges q w, decide (x.u = c ∨ x.v = c) = false := by
        intro c hc1 hc2 w _ hne x hx
        have hrange_w : w * tileSize q ≤ x.u ∧ x.u < (w + 1) * tileSize q ∧
            w * tileSize q ≤ x.v ∧ x.v < (w + 1) * tileSize q := by
          unfold tileInternalEdges at hx
          rcases List.mem_append.mp hx with h_paths | h_link
          · rcases List.mem_append.mp h_paths with h_out | h_in
            · rcases List.mem_map.mp h_out with ⟨i, hi_r, rfl⟩
              have hi : i < outerLen q - 1 := List.mem_range.mp hi_r
              dsimp only; unfold outerIdx; rw [Nat.succ_mul]; omega
            · rcases List.mem_map.mp h_in with ⟨j, hj_r, rfl⟩
              have hj : j < innerLen q - 1 := List.mem_range.mp hj_r
              dsimp only; unfold innerIdx; rw [Nat.succ_mul]; omega
          · rcases List.mem_singleton.mp h_link with rfl
            dsimp only; unfold innerIdx outerIdx; rw [Nat.succ_mul]; omega
        rw [decide_eq_false_iff_not]; rintro (h1 | h2)
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (w + 1) * tileSize q ≤ vIdx * tileSize q := Nat.mul_le_mul_right _ (by omega)
            omega
          · have : (vIdx + 1) * tileSize q ≤ w * tileSize q := Nat.mul_le_mul_right _ (by omega)
            omega
        · rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (w + 1) * tileSize q ≤ vIdx * tileSize q := Nat.mul_le_mul_right _ (by omega)
            omega
          · have : (vIdx + 1) * tileSize q ≤ w * tileSize q := Nat.mul_le_mul_right _ (by omega)
            omega
      dsimp only
      constructor
      · -- `innerIdx q vIdx 0` has degree 2!
        rw [hdeg_eq]; unfold coarseEdges
        rw [List.filter_append]
        have hmod : innerIdx q vIdx 0 % tileSize q = outerLen q := by
          unfold innerIdx; rw [Nat.add_zero, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [list_filter_flatMap_eq_nil G.edges (sourceEdgeContacts G q) _ (hcont_avoid _ (Or.inr hmod)),
          List.append_nil]
        rw [list_filter_flatMap_range_singleton G.sites.length (tileInternalEdges q) _ vIdx hvIdx
          (htile_other _ (by unfold innerIdx; omega) (by unfold innerIdx; rw [Nat.succ_mul]; omega))]
        unfold tileInternalEdges
        rw [List.filter_append, List.filter_append]
        have hout_nil : (((List.range (outerLen q - 1)).map fun i =>
            ({ u := outerIdx q vIdx i, v := outerIdx q vIdx (i + 1), kind := .path } : CoarseEdge)).filter
            fun x => decide (x.u = innerIdx q vIdx 0 ∨ x.v = innerIdx q vIdx 0)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx; rcases List.mem_map.mp hx with ⟨i, hi_r, rfl⟩
          have hi : i < outerLen q - 1 := List.mem_range.mp hi_r
          simp only [decide_eq_true_eq]; unfold outerIdx innerIdx; omega
        have hin_one : (((List.range (innerLen q - 1)).map fun j =>
            ({ u := innerIdx q vIdx j, v := innerIdx q vIdx (j + 1), kind := .path } : CoarseEdge)).filter
            fun x => decide (x.u = innerIdx q vIdx 0 ∨ x.v = innerIdx q vIdx 0)) =
            [{ u := innerIdx q vIdx 0, v := innerIdx q vIdx 1, kind := .path }] :=
          list_filter_map_range_singleton (innerLen q - 1) _ _ 0 (by omega) (fun j _ => by
            simp only [decide_eq_true_eq]; unfold innerIdx; omega)
        rw [hout_nil, hin_one]; simp
      · -- `outerIdx q vIdx 0` has degree 2!
        rw [hdeg_eq]; unfold coarseEdges
        rw [List.filter_append]
        have hmod : outerIdx q vIdx 0 % tileSize q = 0 := by
          unfold outerIdx; simp
        rw [list_filter_flatMap_eq_nil G.edges (sourceEdgeContacts G q) _ (hcont_avoid _ (Or.inl hmod)),
          List.append_nil]
        rw [list_filter_flatMap_range_singleton G.sites.length (tileInternalEdges q) _ vIdx hvIdx
          (htile_other _ (by unfold outerIdx; omega) (by unfold outerIdx; rw [Nat.succ_mul]; omega))]
        unfold tileInternalEdges
        rw [List.filter_append, List.filter_append]
        have hout_one : (((List.range (outerLen q - 1)).map fun i =>
            ({ u := outerIdx q vIdx i, v := outerIdx q vIdx (i + 1), kind := .path } : CoarseEdge)).filter
            fun x => decide (x.u = outerIdx q vIdx 0 ∨ x.v = outerIdx q vIdx 0)) =
            [{ u := outerIdx q vIdx 0, v := outerIdx q vIdx 1, kind := .path }] :=
          list_filter_map_range_singleton (outerLen q - 1) _ _ 0 (by omega) (fun i _ => by
            simp only [decide_eq_true_eq]; unfold outerIdx; omega)
        have hin_nil : (((List.range (innerLen q - 1)).map fun j =>
            ({ u := innerIdx q vIdx j, v := innerIdx q vIdx (j + 1), kind := .path } : CoarseEdge)).filter
            fun x => decide (x.u = outerIdx q vIdx 0 ∨ x.v = outerIdx q vIdx 0)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx; rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
          simp only [decide_eq_true_eq]; unfold outerIdx innerIdx; omega
        rw [hout_one, hin_nil]; simp
  · -- Contact edge cannot have `.link` kind
    rcases List.mem_flatMap.mp h_cont with ⟨se, _, hce_s⟩
    rcases List.mem_map.mp hce_s with ⟨_, _, hEq⟩
    rw [← hEq] at hce_kind; cases hce_kind

/-- Every `.contact` edge in `coarseEdgesFlat G q` connects two endpoints of exact degree `3`. -/
lemma coarseEdgesFlat_contact_deg (G : SourceGraph) {q : ℕ} (hq : 12 + G.maxWeight ≤ q)
    {e : ℕ × ℕ × ℕ} (he : e ∈ coarseEdgesFlat G q) (hkind : e.2.2 = 2) :
    centerDeg (coarseEdgesFlat G q) e.1 = 3 ∧ centerDeg (coarseEdgesFlat G q) e.2.1 = 3 := by
  rcases List.mem_map.mp he with ⟨ce, hce, rfl⟩
  have hce_kind : ce.kind = .contact := by
    cases hk : ce.kind <;> simp [hk, wireKindCode] at hkind ⊢
  have hce_orig : ce ∈ coarseEdges G q := hce
  unfold coarseEdges at hce
  rcases List.mem_append.mp hce with h_int | h_cont
  · rcases List.mem_flatMap.mp h_int with ⟨_, _, hce_v⟩
    unfold tileInternalEdges at hce_v
    rcases List.mem_append.mp hce_v with h_paths | h_link
    · rcases List.mem_append.mp h_paths with h_out | h_in
      · rcases List.mem_map.mp h_out with ⟨_, _, hEq⟩; rw [← hEq] at hce_kind; cases hce_kind
      · rcases List.mem_map.mp h_in with ⟨_, _, hEq⟩; rw [← hEq] at hce_kind; cases hce_kind
    · rcases List.mem_singleton.mp h_link with hEq; rw [hEq] at hce_kind; cases hce_kind
  · rcases List.mem_flatMap.mp h_cont with ⟨se, hse, hce_s⟩
    have hse_val := G.edges_valid se hse
    have hkm : se.2.2 ≤ G.maxWeight := G.le_maxWeight hse
    unfold sourceEdgeContacts at hce_s
    rcases List.mem_map.mp hce_s with ⟨idx, hidx_r, hce_eq⟩
    have hidx : idx < se.2.2 := List.mem_range.mp hidx_r
    set d := triDirOf (G.sites.getD se.1 (0, 0)) (G.sites.getD se.2.1 (0, 0))
    set dOpp := oppDir d
    have hd_lt : d.val < 6 := d.isLt
    have hdO_lt : dOpp.val < 6 := dOpp.isLt
    have hdq : d.val * q ≤ 5 * q := Nat.mul_le_mul_right q (by omega)
    have hdOq : dOpp.val * q ≤ 5 * q := Nat.mul_le_mul_right q (by omega)
    set iU := d.val * q + (6 + idx) - 5
    set iV := dOpp.val * q + (q - (6 + idx)) - 5
    have hiU_lo : 1 ≤ iU := by dsimp [iU]; omega
    have hiU_hi : iU < outerLen q - 1 := by dsimp [iU]; unfold outerLen; omega
    have hiV_lo : 1 ≤ iV := by dsimp [iV]; omega
    have hiV_hi : iV < outerLen q - 1 := by dsimp [iV]; unfold outerLen; omega
    -- Helper: any interior outer-path site `(vIdx, i)` (`1 ≤ i < outerLen q - 1`) incident to `ce`
    -- has degree ≥ 3 (its two adjacent outer-path edges + `ce`), hence exact degree `3`!
    have hdeg3_of_interior : ∀ (vIdx i : ℕ), vIdx < G.sites.length → 1 ≤ i → i < outerLen q - 1 →
        (ce.u = outerIdx q vIdx i ∨ ce.v = outerIdx q vIdx i) →
        centerDeg (coarseEdgesFlat G q) (outerIdx q vIdx i) = 3 := fun vIdx i hvIdx hi1 hi2 hinc => by
      have hle3 : centerDeg (coarseEdgesFlat G q) (outerIdx q vIdx i) ≤ 3 :=
        centerDeg_coarseEdgesFlat_le_three G hq _
      let e₁ : CoarseEdge := ⟨outerIdx q vIdx (i - 1), outerIdx q vIdx i, .path⟩
      let e₂ : CoarseEdge := ⟨outerIdx q vIdx i, outerIdx q vIdx (i + 1), .path⟩
      let flt := (coarseEdges G q).filter fun x => decide (x.u = outerIdx q vIdx i ∨ x.v = outerIdx q vIdx i)
      have he₁_in : e₁ ∈ flt := by
        refine List.mem_filter.mpr ⟨?_, by simp [e₁]⟩
        unfold coarseEdges; apply List.mem_append_left
        refine List.mem_flatMap.mpr ⟨vIdx, List.mem_range.mpr hvIdx, ?_⟩
        unfold tileInternalEdges; apply List.mem_append_left; apply List.mem_append_left
        refine List.mem_map.mpr ⟨i - 1, List.mem_range.mpr (by omega), ?_⟩
        dsimp only [e₁]; simp only [Nat.sub_add_cancel hi1]
      have he₂_in : e₂ ∈ flt := by
        refine List.mem_filter.mpr ⟨?_, by simp [e₂]⟩
        unfold coarseEdges; apply List.mem_append_left
        refine List.mem_flatMap.mpr ⟨vIdx, List.mem_range.mpr hvIdx, ?_⟩
        unfold tileInternalEdges; apply List.mem_append_left; apply List.mem_append_left
        exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi2, rfl⟩
      have hce_in : ce ∈ flt := List.mem_filter.mpr ⟨hce_orig, by simpa using hinc⟩
      have h12 : e₁ ≠ e₂ := fun h => by
        have := congrArg CoarseEdge.u h; dsimp only [e₁, e₂] at this; unfold outerIdx at this; omega
      have h13 : e₁ ≠ ce := fun h => by have := congrArg CoarseEdge.kind h; rw [hce_kind] at this; cases this
      have h23 : e₂ ≠ ce := fun h => by have := congrArg CoarseEdge.kind h; rw [hce_kind] at this; cases this
      have hsub : ({e₁, e₂, ce} : Finset CoarseEdge) ⊆ flt.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [List.mem_toFinset]
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : 3 ≤ flt.length := by
        calc 3 = ({e₁, e₂, ce} : Finset CoarseEdge).card := by
              rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
                Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
          _ ≤ flt.toFinset.card := Finset.card_le_card hsub
          _ ≤ flt.length := List.toFinset_card_le flt
      have hdeg_flt : centerDeg (coarseEdgesFlat G q) (outerIdx q vIdx i) = flt.length := by
        unfold centerDeg coarseEdgesFlat; rw [List.filter_map, List.length_map]; rfl
      omega
    have hu_eq : ce.u = outerIdx q se.1 iU := by rw [← hce_eq]
    have hv_eq : ce.v = outerIdx q se.2.1 iV := by rw [← hce_eq]
    dsimp only
    rw [hu_eq, hv_eq]
    exact ⟨hdeg3_of_interior se.1 iU (by omega) hiU_lo hiU_hi (Or.inl hu_eq),
           hdeg3_of_interior se.2.1 iV (by omega) hiV_lo hiV_hi (Or.inr hv_eq)⟩

/-- Exact matrix identity between `coarseEffectiveHam` (with physical shifted pair energies)
    and the Finset Heisenberg sum `H_heis_full` from `section6_master_groundEnergy_approx`! -/
lemma coarseEffectiveHam_eq_finset_sum {h : BaseTraceHyp} (P : Sec6Params h)
    (H_pair : PairCouplingHyp h P) (G : SourceGraph) {q L h_par : ℕ}
    (hq : 12 + G.maxWeight ≤ q) :
    let N := G.sites.length * tileSize q
    let edges := coarseEdgesFlat G q
    let lenEdges := attachWireLens L h_par edges
    have hvalid_e : ∀ e ∈ edges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3 := by
      intro e he
      rcases List.mem_map.mp he with ⟨ce, hce, rfl⟩
      have hv := coarseEdges_valid G hq ce hce
      have hcl : (coarseCenters G q).length = N := by rw [coarseCenters_length]; rfl
      exact ⟨hcl ▸ hv.1, hcl ▸ hv.2.1, hv.2.2.1, by cases ce.kind <;> simp [wireKindCode]⟩
    have hvalid_len : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 := by
      intro e he
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      exact ⟨(hvalid_e e0 he0).1, (hvalid_e e0 he0).2.1, (hvalid_e e0 he0).2.2.1⟩
    let src : Fin lenEdges.length → Fin N := fun e =>
      ⟨(lenEdges[e.val]'e.isLt).1, (hvalid_len _ (List.getElem_mem e.isLt)).1⟩
    let dst : Fin lenEdges.length → Fin N := fun e =>
      ⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid_len _ (List.getElem_mem e.isLt)).2.1⟩
    let pathEs : ℕ → ℕ → ℝ := fun d1 d2 =>
      H_pair.E_s (L + 1) d1 d2 (L / 2) + (segsTotalDiamonds (pairSegs (L + 1) d1 d2 (L / 2)) : ℝ) / 4
    let pathEt : ℕ → ℕ → ℝ := fun d1 d2 =>
      H_pair.E_t (L + 1) d1 d2 (L / 2) + (segsTotalDiamonds (pairSegs (L + 1) d1 d2 (L / 2)) : ℝ) / 4
    let linkEs : ℝ :=
      H_pair.E_s (L + 2 * h_par) 2 2 (L / 2) + (segsTotalDiamonds (pairSegs (L + 2 * h_par) 2 2 (L / 2)) : ℝ) / 4
    let linkEt : ℝ :=
      H_pair.E_t (L + 2 * h_par) 2 2 (L / 2) + (segsTotalDiamonds (pairSegs (L + 2 * h_par) 2 2 (L / 2)) : ℝ) / 4
    let contEs : ℝ :=
      H_pair.E_s (L + 3 * h_par) 3 3 (L / 2) + (segsTotalDiamonds (pairSegs (L + 3 * h_par) 3 3 (L / 2)) : ℝ) / 4
    let contEt : ℝ :=
      H_pair.E_t (L + 3 * h_par) 3 3 (L / 2) + (segsTotalDiamonds (pairSegs (L + 3 * h_par) 3 3 (L / 2)) : ℝ) / 4
    let J_edge : Fin lenEdges.length → ℝ := fun e =>
      H_pair.E_t (lenEdges[e.val]'e.isLt).2.2
        (Fintype.card (Inc src dst (src e))) (Fintype.card (Inc src dst (dst e))) (L / 2) -
      H_pair.E_s (lenEdges[e.val]'e.isLt).2.2
        (Fintype.card (Inc src dst (src e))) (Fintype.card (Inc src dst (dst e))) (L / 2)
    coarseEffectiveHam G q pathEs pathEt linkEs linkEt contEs contEt =
      ∑ e : Fin lenEdges.length, ((J_edge e : ℝ) : ℂ) • spinDot N (src e) (dst e) := by
  intro N edges lenEdges hvalid_e hvalid_len src dst pathEs pathEt linkEs linkEt contEs contEt J_edge
  have hlen_eq : lenEdges.length = edges.length := List.length_map _
  -- Rewrite list sum in `coarseEffectiveHam` as `∑ e : Fin edges.length`
  have hlist_to_fin : ∀ {α : Type} [AddCommMonoid α] (l : List α),
      l.sum = ∑ i : Fin l.length, l[i.val] := by
    intro α _ l
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ, ih]
  unfold coarseEffectiveHam
  dsimp only
  rw [hlist_to_fin]
  refine (Fintype.sum_equiv (finCongr (by rw [List.length_map, ← hlen_eq])) _ _ fun i => ?_)
  have hi_e : i.val < edges.length := by simpa [List.length_map] using i.isLt
  have hi_l : i.val < lenEdges.length := hlen_eq ▸ hi_e
  let eFin : Fin lenEdges.length := ⟨i.val, hi_l⟩
  have hget_m : (edges.map fun e =>
      let J_e : ℝ :=
        if e.2.2 = 0 then pathEt (centerDeg edges e.1) (centerDeg edges e.2.1) -
            pathEs (centerDeg edges e.1) (centerDeg edges e.2.1)
        else if e.2.2 = 1 then linkEt - linkEs
        else contEt - contEs
      if h : e.1 < N ∧ e.2.1 < N then ((J_e : ℝ) : ℂ) • spinDot N ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩
      else 0)[i.val] =
      let e := edges[i.val]'hi_e
      let J_e : ℝ :=
        if e.2.2 = 0 then pathEt (centerDeg edges e.1) (centerDeg edges e.2.1) -
            pathEs (centerDeg edges e.1) (centerDeg edges e.2.1)
        else if e.2.2 = 1 then linkEt - linkEs
        else contEt - contEs
      if h : e.1 < N ∧ e.2.1 < N then ((J_e : ℝ) : ℂ) • spinDot N ⟨e.1, h.1⟩ ⟨e.2.1, h.2⟩
      else 0 := List.getElem_map _
  change _ = ((J_edge eFin : ℝ) : ℂ) • spinDot N (src eFin) (dst eFin)
  rw [hget_m]
  have he_mem : edges[i.val]'hi_e ∈ edges := List.getElem_mem hi_e
  have hv_i := hvalid_e _ he_mem
  have hlen_get : lenEdges[eFin.val]'eFin.isLt =
      ((edges[i.val]'hi_e).1, (edges[i.val]'hi_e).2.1, wireLenOfKind L h_par (edges[i.val]'hi_e).2.2) := by
    simp only [lenEdges, attachWireLens, eFin, List.getElem_map]
  have hsrc_eq : src eFin = ⟨(edges[i.val]'hi_e).1, hv_i.1⟩ := by
    apply Fin.ext; dsimp only [src]; rw [hlen_get]
  have hdst_eq : dst eFin = ⟨(edges[i.val]'hi_e).2.1, hv_i.2.1⟩ := by
    apply Fin.ext; dsimp only [dst]; rw [hlen_get]
  have hdeg_src : Fintype.card (Inc src dst (src eFin)) = centerDeg edges (edges[i.val]'hi_e).1 := by
    have h1 := card_Inc_eq_centerDeg lenEdges hvalid_len (src eFin)
    rw [h1, centerDeg_attachWireLens, hsrc_eq]
  have hdeg_dst : Fintype.card (Inc src dst (dst eFin)) = centerDeg edges (edges[i.val]'hi_e).2.1 := by
    have h1 := card_Inc_eq_centerDeg lenEdges hvalid_len (dst eFin)
    rw [h1, centerDeg_attachWireLens, hdst_eq]
  simp only [hv_i.1, hv_i.2.1, and_self, ↓reduceDIte]
  rw [hsrc_eq, hdst_eq]
  congr 2
  dsimp only [J_edge]
  rw [hlen_get, hdeg_src, hdeg_dst]
  have hkind_lt : (edges[i.val]'hi_e).2.2 < 3 := hv_i.2.2.2
  rcases (show (edges[i.val]'hi_e).2.2 = 0 ∨ (edges[i.val]'hi_e).2.2 = 1 ∨ (edges[i.val]'hi_e).2.2 = 2 by omega) with hk | hk | hk
  · simp only [hk, ↓reduceIte, wireLenOfKind]
    dsimp only [pathEt, pathEs]; ring
  · obtain ⟨hd1, hd2⟩ := coarseEdgesFlat_link_deg G hq he_mem hk
    simp only [edges] at hk hd1 hd2 ⊢
    simp only [hk, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, wireLenOfKind, hd1, hd2]
    dsimp only [linkEt, linkEs]; ring
  · obtain ⟨hd1, hd2⟩ := coarseEdgesFlat_contact_deg G hq he_mem hk
    simp only [edges] at hk hd1 hd2 ⊢
    simp only [hk, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, wireLenOfKind, hd1, hd2]
    dsimp only [contEt, contEs]; ring

/-! ## Section 3: Exact Embedded-Network Active-Sector Ground-Energy Identity -/

open Classical in
/-- Exact active-sector ground-energy identity for `dwNetworkOfEmbedded G hq ht hh`:
    `QMC.Reduction.groundEnergy (dwNetworkOfEmbedded G hq ht hh).ham = (M_full : ℝ) / 4 + hermGroundEnergy hH_full`. -/
theorem dwNetworkOfEmbedded_groundEnergy_eq_active (G : SourceGraph) {q t h_par : ℕ}
    (hq : 12 + G.maxWeight ≤ q) (ht : 12 ≤ t) (hh : 3 * h_par ≤ t - 2) :
    let N := G.sites.length * tileSize q
    let L := 8 * t + 2
    let lenEdges := attachWireLens L h_par (coarseEdgesFlat G q)
    let segs_full := subsetSegs lenEdges (List.range N) (List.range lenEdges.length)
    have hvalid_len : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2 := by
      intro e he
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      rcases List.mem_map.mp he0 with ⟨ce, hce, rfl⟩
      have hv := coarseEdges_valid G hq ce hce
      have hcl : (coarseCenters G q).length = N := by rw [coarseCenters_length]; rfl
      exact ⟨hcl ▸ hv.1, hcl ▸ hv.2.1, hv.2.2.1,
        (wireLenOfKind_bounds L h_par (wireKindCode ce.kind) (by dsimp [L]; omega)).1⟩
    have hval_full : ValidSegs N segs_full := by
      simpa [List.length_range] using subsetSegs_valid (edges := lenEdges)
        (verts := List.range N) (intact := List.range lenEdges.length)
        (fun e he => ⟨(hvalid_len e he).2.2.1, (hvalid_len e he).2.2.2⟩)
    QMC.Reduction.groundEnergy (dwNetworkOfEmbedded G hq ht hh).ham =
      ((segsTotalDiamonds segs_full : ℝ) / 4) +
      hermGroundEnergy (segsActHam_isHermitian N segs_full hval_full) := by
  intro N L lenEdges segs_full hvalid_len hval_full
  let net := embedNetwork G q t h_par
  let dwNet := dwNetworkOfEmbedded G hq ht hh
  have hN_eq : net.centers.length = N := by
    dsimp only [net, embedNetwork]; rw [List.length_map, coarseCenters_length]; rfl
  have hmap_w : net.wires = (coarseEdges G q).map (embedCoarseEdge (coarseCenters G q) q t h_par) := rfl
  have hw_len : dwNet.numWires = lenEdges.length := by
    change net.wires.length = (attachWireLens L h_par (coarseEdgesFlat G q)).length
    unfold attachWireLens coarseEdgesFlat
    rw [hmap_w, List.length_map, List.length_map, List.length_map]
  have hwire_lens_list : net.wires.map (fun wr => wr.diamonds.length) = lenEdges.map (fun e => e.2.2) := by
    dsimp only [lenEdges]; unfold attachWireLens coarseEdgesFlat
    rw [hmap_w, List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun ce _ => ?_
    simp only [Function.comp_def, embedCoarseEdge, List.length_map]
    rw [wireBlocks_length ht (wireExtraBlocks_le ht hh ce.kind)]
    cases ce.kind <;> simp [wireExtraBlocks, wireKindCode, wireLenOfKind, L]
  have hwire_len : ∀ w : Fin dwNet.numWires, dwNet.len w = (lenEdges[w.val]'(hw_len ▸ w.isLt)).2.2 := fun w => by
    have hget := congrArg (fun l : List ℕ => l[w.val]?) hwire_lens_list
    rw [List.getElem?_map, List.getElem?_map,
      List.getElem?_eq_getElem w.isLt, List.getElem?_eq_getElem (hw_len ▸ w.isLt)] at hget
    exact Option.some.inj hget
  have hoff_eq : ∀ k : ℕ, wireDiamondOffset net k = edgeDiamOffset lenEdges k := fun k => by
    unfold wireDiamondOffset edgeDiamOffset
    rw [List.map_take, List.map_take, hwire_lens_list]
  have hM_eq : net.totalDiamonds = segsTotalDiamonds segs_full := by
    have h1 := (subsetSegs_range_edge_decomp lenEdges hvalid_len (List.range lenEdges.length)).2.1
    unfold EmbeddedNetwork.totalDiamonds
    rw [hwire_lens_list, ← h1]
  have hsites_eq : net.allSites.length = N + 4 * segsTotalDiamonds segs_full := by
    rw [net.allSites_length_eq, hN_eq, hM_eq]
  -- Explicit site equivalence `eSite : Fin N ⊕ (Fin M × Fin 4) ≃ Fin net.allSites.length`
  let M := segsTotalDiamonds segs_full
  let toSite : Fin N ⊕ (Fin M × Fin 4) → Fin net.allSites.length
    | .inl c => ⟨c.val, by rw [hsites_eq]; omega⟩
    | .inr (d, s) => ⟨N + 4 * d.val + s.val, by rw [hsites_eq]; have := d.isLt; have := s.isLt; omega⟩
  let fromSite : Fin net.allSites.length → Fin N ⊕ (Fin M × Fin 4) := fun x =>
    if hx : x.val < N then .inl ⟨x.val, hx⟩
    else .inr (⟨(x.val - N) / 4, by have hlt : x.val < N + 4 * segsTotalDiamonds segs_full := hsites_eq ▸ x.isLt; dsimp only [M]; omega⟩,
               ⟨(x.val - N) % 4, Nat.mod_lt _ (by omega)⟩)
  have heSite_left : Function.LeftInverse fromSite toSite := by
    rintro (c | ⟨d, s⟩)
    · simp [toSite, fromSite, c.isLt]
    · have hnot : ¬ N + 4 * d.val + s.val < N := by omega
      have hs4 : s.val < 4 := s.isLt
      simp only [toSite, fromSite, hnot, ↓reduceDIte]
      apply congrArg Sum.inr; apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
  have heSite_right : Function.RightInverse fromSite toSite := by
    intro x
    dsimp only [fromSite]
    split_ifs with hx
    · rfl
    · apply Fin.ext; dsimp only [toSite]; omega
  let eSite : Fin N ⊕ (Fin M × Fin 4) ≃ Fin net.allSites.length :=
    ⟨toSite, fromSite, heSite_left, heSite_right⟩
  have hM_ge : ∀ (w : Fin dwNet.numWires) (d : Fin (dwNet.len w)),
      edgeDiamOffset lenEdges w.val + d.val < M := fun w d => by
    dsimp only [M]; rw [← hoff_eq w.val, ← hM_eq]
    exact wireDiamondOffset_add_lt net w.isLt d.isLt
  have hleft : ∀ w : Fin dwNet.numWires,
      dwNet.leftEnd w = eSite (.inl ⟨(lenEdges[w.val]'(hw_len ▸ w.isLt)).1,
        (hvalid_len _ (List.getElem_mem _)).1⟩) := fun w => by
    apply Fin.ext
    change net.wires[w.val].u = (lenEdges[w.val]'(hw_len ▸ w.isLt)).1
    unfold lenEdges attachWireLens coarseEdgesFlat
    simp only [hmap_w, List.getElem_map]; rfl
  have hright : ∀ w : Fin dwNet.numWires,
      dwNet.rightEnd w = eSite (.inl ⟨(lenEdges[w.val]'(hw_len ▸ w.isLt)).2.1,
        (hvalid_len _ (List.getElem_mem _)).2.1⟩) := fun w => by
    apply Fin.ext
    change net.wires[w.val].v = (lenEdges[w.val]'(hw_len ▸ w.isLt)).2.1
    unfold lenEdges attachWireLens coarseEdgesFlat
    simp only [hmap_w, List.getElem_map]; rfl
  have hslot_eq : ∀ (w : Fin dwNet.numWires) (d : Fin (dwNet.len w)) (sl : Fin 4),
      wireSlotIdx net w.val d.val sl = (eSite (.inr (⟨edgeDiamOffset lenEdges w.val + d.val, hM_ge w d⟩, sl))).val := fun w d sl => by
    dsimp only [wireSlotIdx, eSite, toSite, Equiv.coe_fn_mk]
    rw [hN_eq, hoff_eq w.val]
  exact WireTrotter.dwNetwork_active_groundEnergy_eq dwNet lenEdges hvalid_len rfl hw_len hwire_len
    eSite hleft hright hM_ge
    (fun w d => Fin.ext (hslot_eq w d ⟨1, by omega⟩))
    (fun w d => Fin.ext (hslot_eq w d ⟨2, by omega⟩))
    (fun w d => Fin.ext (hslot_eq w d ⟨0, by omega⟩))
    (fun w d => Fin.ext (hslot_eq w d ⟨3, by omega⟩))

/-! ## Section 4: Master Bridge Proof & Constructor `dwAnalyticalBridge_of_signedPair` -/

/-- Helper validity lemmas matching `DWAnalyticalBridge.network_sound` (avoids tactics in theorem types). -/
private lemma coarseEdgesFlat_valid_e (G : SourceGraph) {q : ℕ} (hq : 12 + G.maxWeight ≤ q) :
    ∀ e ∈ coarseEdgesFlat G q,
      e.1 < G.sites.length * tileSize q ∧ e.2.1 < G.sites.length * tileSize q ∧
      e.1 ≠ e.2.1 ∧ e.2.2 < 3 := by
  intro e he
  rcases List.mem_map.mp he with ⟨ce, hce, rfl⟩
  have hv := coarseEdges_valid G hq ce hce
  have hcl : (coarseCenters G q).length = G.sites.length * tileSize q := by
    rw [coarseCenters_length]; rfl
  exact ⟨hcl ▸ hv.1, hcl ▸ hv.2.1, hv.2.2.1, by cases ce.kind <;> simp [wireKindCode]⟩

private lemma attachWireLens_valid_len (G : SourceGraph) {q L h : ℕ}
    (hq : 12 + G.maxWeight ≤ q) (hL2 : 2 ≤ L) :
    ∀ e ∈ attachWireLens L h (coarseEdgesFlat G q), e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2 := by
  intro e he
  rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
  exact ⟨(coarseEdgesFlat_valid_e G hq e0 he0).2.2.1, (wireLenOfKind_bounds L h e0.2.2 hL2).1⟩

private lemma pairSegs_valid_dw_path {t d1 d2 : ℕ} :
    ValidSegs 2 (pairSegs (8 * t + 3) d1 d2 ((8 * t + 2) / 2)) :=
  pairSegs_valid (by omega) (by omega)

private lemma pairSegs_valid_dw_shift {t k d1 d2 : ℕ} :
    ValidSegs 2 (pairSegs (8 * t + 2 + k) d1 d2 ((8 * t + 2) / 2)) :=
  pairSegs_valid (by omega) (by omega)

/-- Packaged numerical parameters for `dwAnalyticalBridge_of_signedPair`. -/
private structure DWBridgeCfg where
  α_hi : ℝ
  α_lo : ℝ
  c_h_den : ℕ
  γ_h : ℝ
  c_t : ℕ
  c_t0 : ℕ
  K_exp : ℕ
  L_const : ℕ
  M_pre : ℕ
  c_den : ℕ
  c_den0 : ℕ
  c_B : ℕ
  c_B0 : ℕ
  params : DWCompileParams

private noncomputable def mkDWBridgeCfg
    (h_base : OpenChainGap.BaseTraceHyp)
    (P : Section6Core.Sec6Params h_base)
    (H_pair : SignedPairCouplingHyp h_base P)
    (L_pair0 : ℕ) (c_fin C_L_fin : ℝ) : DWBridgeCfg :=
  let α_hi : ℝ := -Real.log P.r_minus
  let α_lo : ℝ := -Real.log P.r_plus
  let c_h_den : ℕ := Nat.ceil (12 * α_hi / c_fin) + 30
  let γ_h : ℝ := α_lo / (2 * (c_h_den : ℝ))
  let c_t : ℕ := max (Nat.ceil (C_L_fin / 8) + 1) (Nat.ceil (12 / γ_h) + 1)
  let c_t0 : ℕ := max
    (max c_t (L_pair0 + 4 * c_h_den + H_pair.L_sw0 + 2))
    (max (Nat.ceil ((Real.log 144 + H_pair.C_sw ^ 2 / c_fin) / (4 * c_fin)) + 2)
         (Nat.ceil ((Real.log 12000 + α_lo + 8 * H_pair.C_sw ^ 2 / γ_h) / (4 * γ_h)) + 2))
  let K_exp : ℕ := Nat.ceil (2 * (2 * α_hi + H_pair.C_sw)) + 1
  let L_const : ℕ := 16 * c_t + 8 * max 12 c_t0 + 2
  let M_pre : ℕ := 9 + 3 * (6 * P.k_cut) ^ P.k_cut * 2 ^ P.k_cut
  let c_den : ℕ := 8 * K_exp * c_t
  let c_den0 : ℕ := 7 + K_exp * L_const
  let c_B : ℕ := 1 + 8 * K_exp * c_t
  let c_B0 : ℕ := (Nat.log2 M_pre + 1) + 7 + K_exp * L_const
  let params : DWCompileParams :=
    { c_t := c_t
      c_t0 := c_t0
      c_h_num := 1
      c_h_den := c_h_den
      h_den_pos := by dsimp [c_h_den]; omega
      h_ratio := by dsimp [c_h_den]; omega
      k_cut := P.k_cut
      c_B := c_B
      c_B0 := c_B0
      g_inv := P.g_inv
      h_ginv_pos := P.hg_inv }
  { α_hi := α_hi, α_lo := α_lo, c_h_den := c_h_den, γ_h := γ_h,
    c_t := c_t, c_t0 := c_t0, K_exp := K_exp, L_const := L_const,
    M_pre := M_pre, c_den := c_den, c_den0 := c_den0,
    c_B := c_B, c_B0 := c_B0, params := params }

/-- Clause (3) pure real-algebra helper: `F_min ≫ J_val ≫ W_val` yields `2 v₁ < g₁`, `2 v₂ < g₂`,
    and `v₁² / (g₁ - 2 v₁) + v₂² / (g₂ - 2 v₂) ≤ Λ / 16`. -/
private lemma dw_clause3_hierarchy
    {N s nS K h L c_h_den c_t c_t0 : ℕ}
    {α_lo γ_h C_sw ρ F_min J_val W_val : ℝ}
    (hN_ge1 : 1 ≤ N) (hnS_le_N : nS ≤ N) (hK_le_3N : K ≤ 3 * N)
    (hs_ge67 : 67 ≤ s) (hs_le_N : s ≤ N) (hh_ge1 : 1 ≤ h) (hL_pos : (0 : ℝ) < (L : ℝ))
    (hα_lo : 0 < α_lo) (hγ_h : 0 < γ_h) (hC_sw : 0 ≤ C_sw)
    (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1)
    (hρ_pow_hi : ∀ k : ℕ, ρ ^ k ≤ Real.exp (-α_lo * (k : ℝ)))
    (hγ_eq : γ_h = α_lo / (2 * (c_h_den : ℝ)))
    (hh_ge_half_div : (L : ℝ) / (2 * (c_h_den : ℝ)) ≤ (h : ℝ))
    (hL_ge_lin : 8 * (c_t : ℝ) * Real.log ((N : ℝ) + 2) + 8 * (c_t0 : ℝ) ≤ (L : ℝ))
    (hct_γ : 12 ≤ γ_h * (c_t : ℝ))
    (hct0_γ : Real.log 12000 + α_lo + 8 * C_sw ^ 2 / γ_h ≤ 4 * γ_h * (c_t0 : ℝ))
    (hF_lo : ρ ^ (L + 1) * Real.exp (-C_sw * Real.sqrt (L : ℝ)) ≤ F_min)
    (hJ_lo : ρ ^ (L + 2 * h) * Real.exp (-C_sw * Real.sqrt (L : ℝ)) ≤ J_val)
    (hJ_hi : J_val ≤ ρ ^ (L + 2 * h) * Real.exp (C_sw * Real.sqrt (L : ℝ)))
    (hW_lo : ρ ^ (L + 3 * h) * Real.exp (-C_sw * Real.sqrt (L : ℝ)) ≤ W_val)
    (hW_hi : W_val ≤ ρ ^ (L + 3 * h) * Real.exp (C_sw * Real.sqrt (L : ℝ))) :
    let Λ := lambdaScale s W_val
    let g₁ := F_min / (4 * (s : ℝ) ^ 4)
    let v₁ := (3 / 4 : ℝ) * ((nS : ℝ) * J_val + (K : ℝ) * W_val)
    let g₂ := 3 * J_val / (2 * (s : ℝ) * ((s : ℝ) - 1))
    let v₂ := (3 / 4 : ℝ) * ((K : ℝ) * W_val)
    2 * v₁ < g₁ ∧ 2 * v₂ < g₂ ∧
    v₁ ^ 2 / (g₁ - 2 * v₁) + v₂ ^ 2 / (g₂ - 2 * v₂) ≤ Λ / 16 := by
  intro Λ g₁ v₁ g₂ v₂
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hs_ge1 : 1 ≤ s := by omega
  have hF_pos : 0 < F_min := lt_of_lt_of_le (by positivity) hF_lo
  have hJ_pos : 0 < J_val := lt_of_lt_of_le (by positivity) hJ_lo
  have hW_pos : 0 < W_val := lt_of_lt_of_le (by positivity) hW_lo
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 2 ≤ s)
    linarith only [this]
  have hg₁_pos : 0 < g₁ := by dsimp only [g₁]; positivity
  have hg₂_pos : 0 < g₂ := by dsimp only [g₂]; positivity
  have hmaster : 12000 * (N : ℝ) ^ 6 * ρ ^ (h - 1) * Real.exp (4 * C_sw * Real.sqrt (L : ℝ)) ≤ 1 := by
    have hlog_bd : Real.log 12000 + α_lo + 6 * Real.log (N : ℝ) + 4 * C_sw * Real.sqrt (L : ℝ) ≤ γ_h * (L : ℝ) := by
      have hsqrt := mul_sqrt_le_linear (a := γ_h / 2) (b := 4 * C_sw) (x := (L : ℝ)) (by positivity) hL_pos.le
      have hsq_eq : (4 * C_sw) ^ 2 / (4 * (γ_h / 2)) = 8 * C_sw ^ 2 / γ_h := by
        field_simp [hγ_h.ne']; ring
      rw [hsq_eq] at hsqrt
      have hlogN_le_2 : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 2) :=
        Real.log_le_log hN_pos (by linarith only)
      have hlogN_nn : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith only [hN_ge1r])
      have hhalf_L : (γ_h / 2) * (L : ℝ) ≥ 4 * γ_h * (c_t : ℝ) * Real.log ((N : ℝ) + 2) + 4 * γ_h * (c_t0 : ℝ) := by
        nlinarith only [hL_ge_lin, hγ_h]
      nlinarith only [hsqrt, hct_γ, hct0_γ, hlogN_le_2, hlogN_nn, hhalf_L]
    have hαh : γ_h * (L : ℝ) ≤ α_lo * (h : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hh_ge_half_div hα_lo.le
      have h2 : α_lo * ((L : ℝ) / (2 * (c_h_den : ℝ))) = γ_h * (L : ℝ) := by rw [hγ_eq]; ring
      linarith only [h1, h2]
    have hρ_h1 : ρ ^ (h - 1) ≤ Real.exp (α_lo - γ_h * (L : ℝ)) := by
      calc ρ ^ (h - 1) ≤ Real.exp (-α_lo * ((h - 1 : ℕ) : ℝ)) := hρ_pow_hi (h - 1)
        _ ≤ Real.exp (α_lo - γ_h * (L : ℝ)) := by
          apply Real.exp_le_exp.mpr
          rw [Nat.cast_sub hh_ge1, Nat.cast_one]
          linarith only [hαh]
    have h12k_N6 : 12000 * (N : ℝ) ^ 6 = Real.exp (Real.log 12000 + 6 * Real.log (N : ℝ)) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 12000),
        show (6 : ℝ) * Real.log (N : ℝ) = ((6 : ℕ) : ℝ) * Real.log (N : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hN_pos]
    calc 12000 * (N : ℝ) ^ 6 * ρ ^ (h - 1) * Real.exp (4 * C_sw * Real.sqrt (L : ℝ))
        ≤ Real.exp (Real.log 12000 + 6 * Real.log (N : ℝ)) * Real.exp (α_lo - γ_h * (L : ℝ)) *
            Real.exp (4 * C_sw * Real.sqrt (L : ℝ)) := by
          rw [h12k_N6]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hρ_h1 (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (Real.log 12000 + α_lo + 6 * Real.log (N : ℝ) +
            4 * C_sw * Real.sqrt (L : ℝ) - γ_h * (L : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [hlog_bd])
      _ = 1 := Real.exp_zero
  let E_small := ρ ^ (h - 1) * Real.exp (4 * C_sw * Real.sqrt (L : ℝ))
  have hE_small_pos : 0 < E_small := by positivity
  have hE_small_le : 12000 * (N : ℝ) ^ 6 * E_small ≤ 1 := by
    dsimp only [E_small]; linarith only [hmaster]
  have hE_le_1 : E_small ≤ 1 := by
    have hN6 : (1 : ℝ) ≤ (N : ℝ) ^ 6 := one_le_pow₀ hN_ge1r
    nlinarith only [hE_small_le, hN6, hE_small_pos]
  have hWJ : W_val / J_val ≤ E_small := by
    rw [div_le_iff₀ hJ_pos]
    have h1 : ρ ^ (L + 3 * h) = ρ ^ (L + 2 * h) * ρ ^ h := by rw [← pow_add]; congr 1; omega
    have h2 : ρ ^ h ≤ ρ ^ (h - 1) := by
      have hh1 : h = (h - 1) + 1 := by omega
      conv_lhs => rw [hh1, pow_succ]
      nlinarith only [pow_pos hρ_pos (h - 1), hρ_lt1]
    have h3 : Real.exp (C_sw * Real.sqrt (L : ℝ)) ≤
        Real.exp (-C_sw * Real.sqrt (L : ℝ)) * Real.exp (4 * C_sw * Real.sqrt (L : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by have hsq := Real.sqrt_nonneg (L : ℝ); nlinarith only [hC_sw, hsq])
    calc W_val ≤ ρ ^ (L + 3 * h) * Real.exp (C_sw * Real.sqrt (L : ℝ)) := hW_hi
      _ = ρ ^ (L + 2 * h) * ρ ^ h * Real.exp (C_sw * Real.sqrt (L : ℝ)) := by rw [h1]
      _ ≤ ρ ^ (L + 2 * h) * ρ ^ (h - 1) *
          (Real.exp (-C_sw * Real.sqrt (L : ℝ)) * Real.exp (4 * C_sw * Real.sqrt (L : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3 (Real.exp_pos _).le (by positivity)
      _ = E_small * (ρ ^ (L + 2 * h) * Real.exp (-C_sw * Real.sqrt (L : ℝ))) := by dsimp only [E_small]; ring
      _ ≤ E_small * J_val := mul_le_mul_of_nonneg_left hJ_lo hE_small_pos.le
  have hW_le_J : W_val ≤ J_val := by
    have h1 := (div_le_iff₀ hJ_pos).mp (le_trans hWJ hE_le_1)
    linarith only [h1]
  have hJF : J_val / F_min ≤ E_small := by
    rw [div_le_iff₀ hF_pos]
    have h1 : ρ ^ (L + 2 * h) = ρ ^ (L + 1) * ρ ^ (2 * h - 1) := by rw [← pow_add]; congr 1; omega
    have h2 : ρ ^ (2 * h - 1) ≤ ρ ^ (h - 1) :=
      pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le (by omega)
    have h3 : Real.exp (C_sw * Real.sqrt (L : ℝ)) ≤
        Real.exp (-C_sw * Real.sqrt (L : ℝ)) * Real.exp (4 * C_sw * Real.sqrt (L : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by have hsq := Real.sqrt_nonneg (L : ℝ); nlinarith only [hC_sw, hsq])
    calc J_val ≤ ρ ^ (L + 2 * h) * Real.exp (C_sw * Real.sqrt (L : ℝ)) := hJ_hi
      _ = ρ ^ (L + 1) * ρ ^ (2 * h - 1) * Real.exp (C_sw * Real.sqrt (L : ℝ)) := by rw [h1]
      _ ≤ ρ ^ (L + 1) * ρ ^ (h - 1) *
          (Real.exp (-C_sw * Real.sqrt (L : ℝ)) * Real.exp (4 * C_sw * Real.sqrt (L : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3 (Real.exp_pos _).le (by positivity)
      _ = E_small * (ρ ^ (L + 1) * Real.exp (-C_sw * Real.sqrt (L : ℝ))) := by dsimp only [E_small]; ring
      _ ≤ E_small * F_min := mul_le_mul_of_nonneg_left hF_lo hE_small_pos.le
  have hJ2_FW : J_val ^ 2 / (F_min * W_val) ≤ E_small := by
    rw [div_le_iff₀ (mul_pos hF_pos hW_pos)]
    have hpow : (ρ ^ (L + 2 * h)) ^ 2 = ρ ^ (h - 1) * (ρ ^ (L + 1) * ρ ^ (L + 3 * h)) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    have hexp_eq : (Real.exp (C_sw * Real.sqrt (L : ℝ))) ^ 2 =
        Real.exp (4 * C_sw * Real.sqrt (L : ℝ)) *
        (Real.exp (-C_sw * Real.sqrt (L : ℝ)) * Real.exp (-C_sw * Real.sqrt (L : ℝ))) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc J_val ^ 2
        ≤ (ρ ^ (L + 2 * h) * Real.exp (C_sw * Real.sqrt (L : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hJ_pos.le hJ_hi 2
      _ = (ρ ^ (L + 2 * h)) ^ 2 * (Real.exp (C_sw * Real.sqrt (L : ℝ))) ^ 2 := mul_pow _ _ 2
      _ = E_small * ((ρ ^ (L + 1) * Real.exp (-C_sw * Real.sqrt (L : ℝ))) *
          (ρ ^ (L + 3 * h) * Real.exp (-C_sw * Real.sqrt (L : ℝ)))) := by
          rw [hpow, hexp_eq]; dsimp only [E_small]; ring
      _ ≤ E_small * (F_min * W_val) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hF_lo hW_lo (by positivity) hF_pos.le) hE_small_pos.le
  have hnS_r : (nS : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnS_le_N
  have hK_r : (K : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hK_le_3N
  have hs_r : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hs_le_N
  have hv₁_le : v₁ ≤ 3 * (N : ℝ) * J_val := by
    dsimp only [v₁]
    have h1 : (nS : ℝ) * J_val ≤ (N : ℝ) * J_val := mul_le_mul_of_nonneg_right hnS_r hJ_pos.le
    have h2 : (K : ℝ) * W_val ≤ 3 * (N : ℝ) * J_val :=
      mul_le_mul hK_r hW_le_J hW_pos.le (by positivity)
    linarith only [h1, h2]
  have hv₂_le : v₂ ≤ (9 / 4 : ℝ) * (N : ℝ) * W_val := by
    dsimp only [v₂]
    have h1 : (K : ℝ) * W_val ≤ 3 * (N : ℝ) * W_val := mul_le_mul_of_nonneg_right hK_r hW_pos.le
    linarith only [h1]
  have hg₁_ge : F_min / (4 * (N : ℝ) ^ 4) ≤ g₁ := by
    dsimp only [g₁]
    exact div_le_div_of_nonneg_left hF_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_pos.le hs_r 4) (by norm_num))
  have hg₂_ge : 3 * J_val / (2 * (N : ℝ) ^ 2) ≤ g₂ := by
    dsimp only [g₂]
    have hss : (s : ℝ) * ((s : ℝ) - 1) ≤ (N : ℝ) ^ 2 := by nlinarith only [hs_pos, hs1_pos, hs_r]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hss])
  have h4v1 : 4 * v₁ ≤ g₁ := by
    have h1 : 4 * v₁ ≤ 12 * (N : ℝ) * J_val := by linarith only [hv₁_le]
    have h2 : 12 * (N : ℝ) * J_val ≤ 12 * (N : ℝ) * (E_small * F_min) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hF_pos).mp hJF) (by positivity)
    have h3 : 48 * (N : ℝ) ^ 5 * E_small ≤ 1 := by
      have hN5 : (N : ℝ) ^ 5 ≤ (N : ℝ) ^ 6 := by nlinarith only [hN_ge1r, pow_pos hN_pos 5]
      nlinarith only [hE_small_le, hN5, hE_small_pos]
    have h4 : 12 * (N : ℝ) * (E_small * F_min) ≤ F_min / (4 * (N : ℝ) ^ 4) := by
      rw [le_div_iff₀ (by positivity)]
      have hrew : 12 * (N : ℝ) * (E_small * F_min) * (4 * (N : ℝ) ^ 4) =
          (48 * (N : ℝ) ^ 5 * E_small) * F_min := by ring
      rw [hrew]; nlinarith only [h3, hF_pos]
    linarith only [h1, h2, h4, hg₁_ge]
  have h4v2 : 4 * v₂ ≤ g₂ := by
    have h1 : 4 * v₂ ≤ 9 * (N : ℝ) * W_val := by linarith only [hv₂_le]
    have h2 : 9 * (N : ℝ) * W_val ≤ 9 * (N : ℝ) * (E_small * J_val) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hJ_pos).mp hWJ) (by positivity)
    have h3 : 6 * (N : ℝ) ^ 3 * E_small ≤ 1 := by
      have hN3 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 6 := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN_ge1r
        nlinarith only [h1, pow_pos hN_pos 3]
      nlinarith only [hE_small_le, hN3, hE_small_pos]
    have h4 : 9 * (N : ℝ) * (E_small * J_val) ≤ 3 * J_val / (2 * (N : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hrew : 9 * (N : ℝ) * (E_small * J_val) * (2 * (N : ℝ) ^ 2) =
          3 * (6 * (N : ℝ) ^ 3 * E_small) * J_val := by ring
      rw [hrew]; nlinarith only [h3, hJ_pos]
    linarith only [h1, h2, h4, hg₂_ge]
  have hv1_nn : 0 ≤ v₁ := by dsimp only [v₁]; positivity
  have hv2_nn : 0 ≤ v₂ := by dsimp only [v₂]; positivity
  have h2v1_lt : 2 * v₁ < g₁ := by linarith only [h4v1, hv1_nn, hg₁_pos]
  have h2v2_lt : 2 * v₂ < g₂ := by linarith only [h4v2, hv2_nn, hg₂_pos]
  have hterm1 : v₁ ^ 2 / (g₁ - 2 * v₁) ≤ 72 * (N : ℝ) ^ 6 * E_small * W_val := by
    have hden : g₁ / 2 ≤ g₁ - 2 * v₁ := by linarith only [h4v1]
    have h1 : v₁ ^ 2 / (g₁ - 2 * v₁) ≤ 2 * v₁ ^ 2 / g₁ := by
      rw [div_le_div_iff₀ (by linarith only [h2v1_lt]) hg₁_pos]
      nlinarith only [hden, sq_nonneg v₁]
    have h2 : 2 * v₁ ^ 2 / g₁ ≤ 2 * (3 * (N : ℝ) * J_val) ^ 2 / (F_min / (4 * (N : ℝ) ^ 4)) :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv1_nn hv₁_le 2) (by norm_num))
        (by positivity) hg₁_ge
    have h3 : 2 * (3 * (N : ℝ) * J_val) ^ 2 / (F_min / (4 * (N : ℝ) ^ 4)) =
        72 * (N : ℝ) ^ 6 * (J_val ^ 2 / (F_min * W_val)) * W_val := by
      field_simp [hF_pos.ne', hW_pos.ne', hN_pos.ne']; ring
    rw [h3] at h2
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hJ2_FW (by positivity)) hW_pos.le))
  have hterm2 : v₂ ^ 2 / (g₂ - 2 * v₂) ≤ 7 * (N : ℝ) ^ 6 * E_small * W_val := by
    have hden : g₂ / 2 ≤ g₂ - 2 * v₂ := by linarith only [h4v2]
    have h1 : v₂ ^ 2 / (g₂ - 2 * v₂) ≤ 2 * v₂ ^ 2 / g₂ := by
      rw [div_le_div_iff₀ (by linarith only [h2v2_lt]) hg₂_pos]
      nlinarith only [hden, sq_nonneg v₂]
    have h2 : 2 * v₂ ^ 2 / g₂ ≤ 2 * ((9 / 4 : ℝ) * (N : ℝ) * W_val) ^ 2 / (3 * J_val / (2 * (N : ℝ) ^ 2)) :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv2_nn hv₂_le 2) (by norm_num))
        (by positivity) hg₂_ge
    have h3 : 2 * ((9 / 4 : ℝ) * (N : ℝ) * W_val) ^ 2 / (3 * J_val / (2 * (N : ℝ) ^ 2)) =
        (27 / 4 : ℝ) * (N : ℝ) ^ 4 * (W_val / J_val) * W_val := by
      field_simp [hJ_pos.ne', hN_pos.ne']; ring
    rw [h3] at h2
    have hN4_le : (27 / 4 : ℝ) * (N : ℝ) ^ 4 ≤ 7 * (N : ℝ) ^ 6 := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN_ge1r
      nlinarith only [h1, pow_pos hN_pos 4]
    calc v₂ ^ 2 / (g₂ - 2 * v₂)
        ≤ (27 / 4 : ℝ) * (N : ℝ) ^ 4 * (W_val / J_val) * W_val := le_trans h1 h2
      _ ≤ (27 / 4 : ℝ) * (N : ℝ) ^ 4 * E_small * W_val :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWJ (by positivity)) hW_pos.le
      _ ≤ 7 * (N : ℝ) ^ 6 * E_small * W_val :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN4_le hE_small_pos.le) hW_pos.le
  have hΛ_ge : W_val / 9 ≤ Λ := lambdaScale_ge_div_nine hs_ge1 hW_pos.le
  refine ⟨h2v1_lt, h2v2_lt, ?_⟩
  have hsum : v₁ ^ 2 / (g₁ - 2 * v₁) + v₂ ^ 2 / (g₂ - 2 * v₂) ≤
      (79 * (N : ℝ) ^ 6 * E_small) * W_val := by linarith only [hterm1, hterm2]
  have h79 : 79 * (N : ℝ) ^ 6 * E_small ≤ 1 / 144 := by linarith only [hE_small_le]
  have h144 : (79 * (N : ℝ) ^ 6 * E_small) * W_val ≤ W_val / 144 := by nlinarith only [h79, hW_pos]
  linarith only [hsum, h144, hΛ_ge]

/-- Clause (4) pure real-algebra helper: `ρ^L e^{-c_fin L} ≤ Λ / 16`. -/
private lemma dw_clause4_additivity_bound
    {s h L c_h_den c_t0 : ℕ} {α_hi c_fin C_sw ρ W_val : ℝ}
    (hs_ge1 : 1 ≤ s) (hL_pos : (0 : ℝ) < (L : ℝ)) (hα_hi : 0 < α_hi) (hc_fin : 0 < c_fin)
    (hρ_pos : 0 < ρ)
    (hρ_pow_lo : ∀ k : ℕ, Real.exp (-α_hi * (k : ℝ)) ≤ ρ ^ k)
    (hh_le_div : (h : ℝ) ≤ (L : ℝ) / (c_h_den : ℝ))
    (h3α_le_cfin : 3 * α_hi / (c_h_den : ℝ) ≤ c_fin / 4)
    (hL_ge_8ct0 : 8 * (c_t0 : ℝ) ≤ (L : ℝ))
    (hct0_c : Real.log 144 + C_sw ^ 2 / c_fin ≤ 4 * c_fin * (c_t0 : ℝ))
    (hW_lo : ρ ^ (L + 3 * h) * Real.exp (-C_sw * Real.sqrt (L : ℝ)) ≤ W_val) :
    ρ ^ L * Real.exp (-c_fin * (L : ℝ)) ≤ lambdaScale s W_val / 16 := by
  have hΛ_ge : W_val / 9 ≤ lambdaScale s W_val :=
    lambdaScale_ge_div_nine hs_ge1 (le_trans (by positivity) hW_lo)
  have h3αh : 3 * α_hi * (h : ℝ) ≤ (c_fin / 4) * (L : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hh_le_div (by positivity : (0 : ℝ) ≤ 3 * α_hi)
    have h2 : 3 * α_hi * ((L : ℝ) / (c_h_den : ℝ)) = (3 * α_hi / (c_h_den : ℝ)) * (L : ℝ) := by ring
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right h3α_le_cfin hL_pos.le)
  have hρ3h : Real.exp (-(c_fin / 4) * (L : ℝ)) ≤ ρ ^ (3 * h) := by
    calc Real.exp (-(c_fin / 4) * (L : ℝ))
        ≤ Real.exp (-α_hi * ((3 * h : ℕ) : ℝ)) := by
          apply Real.exp_le_exp.mpr; push_cast; linarith only [h3αh]
      _ ≤ ρ ^ (3 * h) := hρ_pow_lo (3 * h)
  have hlog144 : Real.log 144 + C_sw * Real.sqrt (L : ℝ) ≤ (3 * c_fin / 4) * (L : ℝ) := by
    have hsqrt := mul_sqrt_le_linear (a := c_fin / 4) (b := C_sw) (x := (L : ℝ)) (by positivity) hL_pos.le
    have hsq_eq : C_sw ^ 2 / (4 * (c_fin / 4)) = C_sw ^ 2 / c_fin := by
      field_simp [hc_fin.ne']
    rw [hsq_eq] at hsqrt
    nlinarith only [hsqrt, hct0_c, hL_ge_8ct0, hc_fin]
  have hexp_144 : 144 * Real.exp (-c_fin * (L : ℝ)) ≤
      Real.exp (-(c_fin / 4) * (L : ℝ)) * Real.exp (-C_sw * Real.sqrt (L : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_log (by norm_num : (0 : ℝ) < 144), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hlog144])
  have h1 : 144 * (ρ ^ L * Real.exp (-c_fin * (L : ℝ))) ≤ W_val := by
    calc 144 * (ρ ^ L * Real.exp (-c_fin * (L : ℝ)))
        = ρ ^ L * (144 * Real.exp (-c_fin * (L : ℝ))) := by ring
      _ ≤ ρ ^ L * (Real.exp (-(c_fin / 4) * (L : ℝ)) * Real.exp (-C_sw * Real.sqrt (L : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_144 (by positivity)
      _ ≤ ρ ^ L * (ρ ^ (3 * h) * Real.exp (-C_sw * Real.sqrt (L : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ3h (Real.exp_pos _).le) (by positivity)
      _ = ρ ^ (L + 3 * h) * Real.exp (-C_sw * Real.sqrt (L : ℝ)) := by
          rw [pow_add]; ring
      _ ≤ W_val := hW_lo
  linarith only [h1, hΛ_ge]

/-- Clause (5) pure precision-algebra helper: rounding + evaluation precision error `≤ Λ / 4`. -/
private lemma dw_clause5_precision_bound
    {α β : ℤ} {N s nS h L k_cut c_t K_exp L_const M_pre c_den c_den0 c_B c_B0 nCS nFlt : ℕ}
    {α_hi C_sw ρ W_val : ℝ}
    (hN_ge1 : 1 ≤ N) (hnS_le_N : nS ≤ N) (hs_ge1 : 1 ≤ s) (hL_ge1 : 1 ≤ L)
    (hL3h_le : L + 3 * h ≤ 2 * L) (hα_hi : 0 < α_hi) (hC_sw : 0 ≤ C_sw) (hρ_pos : 0 < ρ)
    (hρ_pow_lo : ∀ k : ℕ, Real.exp (-α_hi * (k : ℝ)) ≤ ρ ^ k)
    (hW_lo : ρ ^ (L + 3 * h) * Real.exp (-C_sw * Real.sqrt (L : ℝ)) ≤ W_val)
    (hK_exp : K_exp = Nat.ceil (2 * (2 * α_hi + C_sw)) + 1)
    (hL_ub : L ≤ 8 * c_t * (Nat.log2 (N + 2) + 1) + L_const)
    (hcd : c_den = 8 * K_exp * c_t) (hcd0 : c_den0 = 7 + K_exp * L_const)
    (hcB : c_B = 1 + 8 * K_exp * c_t) (hcB0 : c_B0 = (Nat.log2 M_pre + 1) + 7 + K_exp * L_const)
    (hM_pre : M_pre = 9 + 3 * (6 * k_cut) ^ k_cut * 2 ^ k_cut)
    (hcnt_cs : nCS ≤ N * (3 * (6 * k_cut) ^ k_cut))
    (hflt_le : nFlt ≤ 3 * N) :
    let B_acc := dwParamBAcc c_B c_B0 N (zEnc α) (zEnc β)
    let B_denom := dwParamBDenom c_den c_den0 N
    ((N : ℝ) + (nCS : ℝ) * (2 : ℝ) ^ k_cut + 2 * (nFlt : ℝ) +
      2 * (nS : ℝ) + max |(α : ℝ) + 1| |(β : ℝ) - 1|) * (2 : ℝ)⁻¹ ^ B_acc +
      1 / (2 : ℝ) ^ B_denom ≤ lambdaScale s W_val / 4 := by
  intro B_acc B_denom
  have hN_ge1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hΛ_ge : W_val / 9 ≤ lambdaScale s W_val :=
    lambdaScale_ge_div_nine hs_ge1 (le_trans (by positivity) hW_lo)
  have hsqrt_le : Real.sqrt (L : ℝ) ≤ (L : ℝ) := by
    have h1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
    exact le_trans (Real.sqrt_le_sqrt (by nlinarith only [h1] : (L : ℝ) ≤ (L : ℝ) ^ 2))
      (by rw [Real.sqrt_sq hL_pos.le])
  have hW_exp_lo : Real.exp (-(2 * α_hi + C_sw) * (L : ℝ)) ≤ W_val := by
    have h1 : Real.exp (-(2 * α_hi) * (L : ℝ)) ≤ ρ ^ (L + 3 * h) := by
      calc Real.exp (-(2 * α_hi) * (L : ℝ))
          ≤ Real.exp (-α_hi * ((L + 3 * h : ℕ) : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hle_r : ((L + 3 * h : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hL3h_le
            nlinarith only [hα_hi, hle_r]
        _ ≤ ρ ^ (L + 3 * h) := hρ_pow_lo (L + 3 * h)
    have h2 : Real.exp (-C_sw * (L : ℝ)) ≤ Real.exp (-C_sw * Real.sqrt (L : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hC_sw, hsqrt_le])
    calc Real.exp (-(2 * α_hi + C_sw) * (L : ℝ))
        = Real.exp (-(2 * α_hi) * (L : ℝ)) * Real.exp (-C_sw * (L : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ ρ ^ (L + 3 * h) * Real.exp (-C_sw * Real.sqrt (L : ℝ)) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ ≤ W_val := hW_lo
  have hΛ8_ge : (2 : ℝ)⁻¹ ^ (7 + K_exp * L) ≤ lambdaScale s W_val / 8 := by
    have hpow_exp : (2 : ℝ)⁻¹ ^ (K_exp * L) ≤ Real.exp (-(2 * α_hi + C_sw) * (L : ℝ)) := by
      rw [hK_exp]; exact two_inv_pow_le_exp_neg (by positivity) L
    rw [pow_add]
    have h27 : (2 : ℝ)⁻¹ ^ 7 ≤ 1 / 72 := by norm_num
    calc (2 : ℝ)⁻¹ ^ 7 * (2 : ℝ)⁻¹ ^ (K_exp * L)
        ≤ (1 / 72 : ℝ) * Real.exp (-(2 * α_hi + C_sw) * (L : ℝ)) :=
          mul_le_mul h27 hpow_exp (by positivity) (by norm_num)
      _ ≤ (1 / 72 : ℝ) * W_val := mul_le_mul_of_nonneg_left hW_exp_lo (by norm_num)
      _ ≤ lambdaScale s W_val / 8 := by linarith only [hΛ_ge]
  have hden_ge : 7 + K_exp * L ≤ B_denom := by
    have hBd : B_denom = c_den * (Nat.log2 (N + 2) + 1) + c_den0 := rfl
    have h1 := Nat.mul_le_mul_left K_exp hL_ub
    rw [Nat.mul_add] at h1
    have h2 : K_exp * (8 * c_t * (Nat.log2 (N + 2) + 1)) = 8 * K_exp * c_t * (Nat.log2 (N + 2) + 1) := by ring
    rw [hBd, hcd, hcd0]; omega
  have hpart_den : 1 / (2 : ℝ) ^ B_denom ≤ lambdaScale s W_val / 8 := by
    rw [one_div, ← inv_pow]
    exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hden_ge) hΛ8_ge
  have hflt_r : (nFlt : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hflt_le
  have hcnt_r : (nCS : ℝ) ≤ (N : ℝ) * (3 * (6 * (k_cut : ℝ)) ^ k_cut) := by exact_mod_cast hcnt_cs
  have hmax_ab : max |(α : ℝ) + 1| |(β : ℝ) - 1| ≤ (zEnc α : ℝ) + (zEnc β : ℝ) + 1 := by
    have h1 := abs_int_add_one_le_zEnc α
    have h2 := abs_int_sub_one_le_zEnc β
    have hza : (0 : ℝ) ≤ (zEnc α : ℝ) := Nat.cast_nonneg _
    have hzb : (0 : ℝ) ≤ (zEnc β : ℝ) := Nat.cast_nonneg _
    exact max_le (by linarith only [h1, hzb]) (by linarith only [h2, hza])
  have hpre_le : ((N : ℝ) + (nCS : ℝ) * (2 : ℝ) ^ k_cut + 2 * (nFlt : ℝ) +
      2 * (nS : ℝ) + max |(α : ℝ) + 1| |(β : ℝ) - 1|) ≤
      (M_pre : ℝ) * ((N + zEnc α + zEnc β + 2 : ℕ) : ℝ) := by
    have hnS_r : (nS : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnS_le_N
    have hcs_term : (nCS : ℝ) * (2 : ℝ) ^ k_cut ≤
        (3 * (6 * (k_cut : ℝ)) ^ k_cut * (2 : ℝ) ^ k_cut) * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_right hcnt_r (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k_cut)
      linarith only [this]
    have hM_eq : (M_pre : ℝ) = 9 + 3 * (6 * (k_cut : ℝ)) ^ k_cut * (2 : ℝ) ^ k_cut := by
      rw [hM_pre]; push_cast; rfl
    have hza_nn : (0 : ℝ) ≤ (zEnc α : ℝ) := Nat.cast_nonneg _
    have hzb_nn : (0 : ℝ) ≤ (zEnc β : ℝ) := Nat.cast_nonneg _
    have hbig_nn : (0 : ℝ) ≤ 3 * (6 * (k_cut : ℝ)) ^ k_cut * (2 : ℝ) ^ k_cut := by positivity
    rw [hM_eq]; push_cast
    nlinarith only [hcs_term, hflt_r, hnS_r, hmax_ab, hza_nn, hzb_nn, hbig_nn, hN_ge1r]
  have hpre_pow : (M_pre : ℝ) * ((N + zEnc α + zEnc β + 2 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((Nat.log2 M_pre + 1) + (Nat.log2 (N + zEnc α + zEnc β + 2) + 1)) := by
    have h1 : (M_pre : ℝ) ≤ (2 : ℝ) ^ (Nat.log2 M_pre + 1) := by
      exact_mod_cast (nat_lt_two_pow_log2_succ M_pre).le
    have h2 : ((N + zEnc α + zEnc β + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.log2 (N + zEnc α + zEnc β + 2) + 1) := by
      exact_mod_cast (nat_lt_two_pow_log2_succ (N + zEnc α + zEnc β + 2)).le
    rw [pow_add]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  let E_pre := (Nat.log2 M_pre + 1) + (Nat.log2 (N + zEnc α + zEnc β + 2) + 1)
  have hBacc_ge : E_pre + (7 + K_exp * L) ≤ B_acc := by
    have hlog_mono : Nat.log2 (N + 2) ≤ Nat.log2 (N + zEnc α + zEnc β + 2) := nat_log2_mono (by omega)
    have h1 : 7 + K_exp * L ≤ 8 * K_exp * c_t * (Nat.log2 (N + zEnc α + zEnc β + 2) + 1) + (7 + K_exp * L_const) := by
      have hmul := Nat.mul_le_mul_left (8 * K_exp * c_t) (show Nat.log2 (N + 2) + 1 ≤ Nat.log2 (N + zEnc α + zEnc β + 2) + 1 by omega)
      have hKL : K_exp * L ≤ 8 * K_exp * c_t * (Nat.log2 (N + 2) + 1) + K_exp * L_const := by
        have ha := Nat.mul_le_mul_left K_exp hL_ub
        rw [Nat.mul_add] at ha
        have h2 : K_exp * (8 * c_t * (Nat.log2 (N + 2) + 1)) = 8 * K_exp * c_t * (Nat.log2 (N + 2) + 1) := by ring
        omega
      omega
    have hBa : B_acc = c_B * (Nat.log2 (N + zEnc α + zEnc β + 2) + 1) + c_B0 := rfl
    rw [hBa, hcB, hcB0, Nat.add_mul, Nat.one_mul]
    dsimp only [E_pre]
    omega
  have hpart_acc :
      ((N : ℝ) + (nCS : ℝ) * (2 : ℝ) ^ k_cut + 2 * (nFlt : ℝ) +
        2 * (nS : ℝ) + max |(α : ℝ) + 1| |(β : ℝ) - 1|) * (2 : ℝ)⁻¹ ^ B_acc ≤
      lambdaScale s W_val / 8 := by
    have h1 : (2 : ℝ) ^ E_pre * (2 : ℝ)⁻¹ ^ B_acc ≤ (2 : ℝ)⁻¹ ^ (7 + K_exp * L) := by
      have hpow_le : (2 : ℝ)⁻¹ ^ B_acc ≤ (2 : ℝ)⁻¹ ^ (E_pre + (7 + K_exp * L)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hBacc_ge
      calc (2 : ℝ) ^ E_pre * (2 : ℝ)⁻¹ ^ B_acc
          ≤ (2 : ℝ) ^ E_pre * (2 : ℝ)⁻¹ ^ (E_pre + (7 + K_exp * L)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = ((2 : ℝ) ^ E_pre * (2 : ℝ)⁻¹ ^ E_pre) * (2 : ℝ)⁻¹ ^ (7 + K_exp * L) := by rw [pow_add]; ring
        _ = (2 : ℝ)⁻¹ ^ (7 + K_exp * L) := by rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
    calc _ ≤ (2 : ℝ) ^ E_pre * (2 : ℝ)⁻¹ ^ B_acc :=
            mul_le_mul_of_nonneg_right (le_trans hpre_le hpre_pow) (by positivity)
      _ ≤ (2 : ℝ)⁻¹ ^ (7 + K_exp * L) := h1
      _ ≤ lambdaScale s W_val / 8 := hΛ8_ge
  linarith only [hpart_acc, hpart_den]

set_option maxHeartbeats 800000 in
/-- Core proof of `DWAnalyticalBridge.network_sound` parameterized by explicit constants
    `(L_pair0, c_fin, C_L_fin)` extracted from `isolated_pair_K_readout_and_spec` and
    `section6_master_groundEnergy_approx` (avoids `Classical.choose` unfolding in the kernel). -/
private theorem network_sound_of_signedPair
    (h_base : OpenChainGap.BaseTraceHyp)
    (P : Section6Core.Sec6Params h_base)
    (H_pair : SignedPairCouplingHyp h_base P)
    (L_pair0 : ℕ) (hL_pair0_sw : H_pair.L_sw0 ≤ L_pair0)
    (hpair_spec : ∀ (L m d1 d2 halfLen : ℕ) (_hL : L_pair0 ≤ L)
      (_hm_lo : L ≤ m) (_hm_hi : m ≤ 2 * L)
      (_hd1_lo : 1 ≤ d1) (_hd1_hi : d1 ≤ 3) (_hd2_lo : 1 ≤ d2) (_hd2_hi : d2 ≤ 3)
      (_hh_lo : L ≤ 2 * halfLen) (_hh_hi : 2 * halfLen ≤ 2 * L)
      (hval_p : ValidSegs 2 (pairSegs m d1 d2 halfLen)),
      let Es := H_pair.E_s m d1 d2 halfLen
      let Et := H_pair.E_t m d1 d2 halfLen
      let shift_p := (segsTotalDiamonds (pairSegs m d1 d2 halfLen) : ℝ) / 4
      CompSpectralSpec 2 (pairSegs m d1 d2 halfLen) hval_p P.g_inv
        (min Es Et + shift_p) ((Es + 3 * Et) / 4 + shift_p))
    (c_fin C_L_fin : ℝ) (hc_fin : 0 < c_fin)
    (hsec6_spec : ∀ {N : ℕ} (_hN : 1 ≤ N) (lenEdges : List (ℕ × ℕ × ℕ)) (L halfLen : ℕ)
      (hL2 : 2 ≤ L)
      (_hL_C : C_L_fin * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ))
      (hvalid : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ L ≤ e.2.2 ∧ e.2.2 ≤ 2 * L)
      (hv2 : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2)
      (_hdeg : ∀ v : Fin N, Fintype.card (Inc
        (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩ : Fin N))
        (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩ : Fin N)) v) ≤ 3)
      (_hh_lo : L ≤ 2 * halfLen) (_hh_hi : 2 * halfLen ≤ 2 * L)
      (hval_full : ValidSegs N (subsetSegs lenEdges (List.range N) (List.range lenEdges.length)))
      (hH_heis_full : (∑ e : Fin lenEdges.length,
        (((H_pair.E_t (lenEdges[e.val]'e.isLt).2.2
            (Fintype.card (Inc
              (fun e' : Fin lenEdges.length => (⟨(lenEdges[e'.val]'e'.isLt).1, (hvalid _ (List.getElem_mem e'.isLt)).1⟩ : Fin N))
              (fun e' : Fin lenEdges.length => (⟨(lenEdges[e'.val]'e'.isLt).2.1, (hvalid _ (List.getElem_mem e'.isLt)).2.1⟩ : Fin N))
              ⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩))
            (Fintype.card (Inc
              (fun e' : Fin lenEdges.length => (⟨(lenEdges[e'.val]'e'.isLt).1, (hvalid _ (List.getElem_mem e'.isLt)).1⟩ : Fin N))
              (fun e' : Fin lenEdges.length => (⟨(lenEdges[e'.val]'e'.isLt).2.1, (hvalid _ (List.getElem_mem e'.isLt)).2.1⟩ : Fin N))
              ⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩))
            halfLen -
          H_pair.E_s (lenEdges[e.val]'e.isLt).2.2
            (Fintype.card (Inc
              (fun e' : Fin lenEdges.length => (⟨(lenEdges[e'.val]'e'.isLt).1, (hvalid _ (List.getElem_mem e'.isLt)).1⟩ : Fin N))
              (fun e' : Fin lenEdges.length => (⟨(lenEdges[e'.val]'e'.isLt).2.1, (hvalid _ (List.getElem_mem e'.isLt)).2.1⟩ : Fin N))
              ⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩))
            (Fintype.card (Inc
              (fun e' : Fin lenEdges.length => (⟨(lenEdges[e'.val]'e'.isLt).1, (hvalid _ (List.getElem_mem e'.isLt)).1⟩ : Fin N))
              (fun e' : Fin lenEdges.length => (⟨(lenEdges[e'.val]'e'.isLt).2.1, (hvalid _ (List.getElem_mem e'.isLt)).2.1⟩ : Fin N))
              ⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩))
            halfLen : ℝ) : ℂ) •
        spinDot N
          ⟨(lenEdges[e.val]'e.isLt).1, (hvalid _ (List.getElem_mem e.isLt)).1⟩
          ⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid _ (List.getElem_mem e.isLt)).2.1⟩)).IsHermitian),
      ∃ (z_star E0_star : ℕ → ℝ) (z_sub E0_sub : List ℕ → ℕ → ℝ),
        (∀ v < N,
          CompSpectralSpec 1 (subsetSegs lenEdges [v] []) (subsetSegs_valid hv2)
            P.g_inv (E0_star v) (z_star v)) ∧
        (∀ S ∈ enumConnectedSubsets lenEdges P.k_cut, ∀ mask < 2 ^ S.length,
          let verts := subsetVerts lenEdges S
          CompSpectralSpec verts.length (subsetSegs lenEdges verts (subseqByMask S mask))
            (subsetSegs_valid hv2) P.g_inv (E0_sub S mask) (z_sub S mask)) ∧
        (enumConnectedSubsets lenEdges P.k_cut).length ≤ N * (3 * (6 * P.k_cut) ^ P.k_cut) ∧
        (let connSubsets := enumConnectedSubsets lenEdges P.k_cut
         let z0_mobius : ℝ :=
           ((List.range N).map z_star).sum +
           (connSubsets.map fun S =>
             ((List.range (2 ^ S.length)).map fun mask =>
               (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
                 z_sub S mask).sum).sum
         |(((segsTotalDiamonds (subsetSegs lenEdges (List.range N) (List.range lenEdges.length)) : ℝ) / 4) +
            hermGroundEnergy (segsActHam_isHermitian N (subsetSegs lenEdges (List.range N) (List.range lenEdges.length)) hval_full)) -
           z0_mobius - hermGroundEnergy hH_heis_full| ≤
           P.rhoB L hL2 ^ L * Real.exp (-c_fin * (L : ℝ))))
    (G : SourceGraph) (hnS : 1 ≤ G.sites.length) (α β : ℤ) (_hgap4 : α + 4 ≤ β) :
    let cfg := mkDWBridgeCfg h_base P H_pair L_pair0 c_fin C_L_fin
    let q := 12 + G.maxWeight
    let N := G.sites.length * tileSize q
    let s := 6 * q - 5
    let t := dwParamT cfg.params N G.totalWeight
    let h := dwParamH cfg.params t
    let L := 8 * t + 2
    let edges := coarseEdgesFlat G q
    let lenEdges := attachWireLens L h edges
    let B_acc := dwParamBAcc cfg.c_B cfg.c_B0 N (zEnc α) (zEnc β)
    let B_denom := dwParamBDenom cfg.c_den cfg.c_den0 N
    ∃ (pathEs pathEt : ℕ → ℕ → ℝ) (linkEs linkEt contEs contEt : ℝ)
      (z_star E0_star : ℕ → ℝ) (z_sub E0_sub : List ℕ → ℕ → ℝ),
      (∀ d1 d2, 1 ≤ d1 → d1 ≤ 3 → 1 ≤ d2 → d2 ≤ 3 → pathEt d1 d2 < pathEs d1 d2) ∧
      linkEs < linkEt ∧
      contEs < contEt ∧
      (∀ d1 d2, 1 ≤ d1 → d1 ≤ 3 → 1 ≤ d2 → d2 ≤ 3 →
        CompSpectralSpec 2 (pairSegs (8 * t + 3) d1 d2 ((8 * t + 2) / 2))
          pairSegs_valid_dw_path
          P.g_inv (min (pathEs d1 d2) (pathEt d1 d2)) ((pathEs d1 d2 + 3 * pathEt d1 d2) / 4)) ∧
      CompSpectralSpec 2 (pairSegs (8 * t + 2 + 2 * h) 2 2 ((8 * t + 2) / 2))
        pairSegs_valid_dw_shift
        P.g_inv (min linkEs linkEt) ((linkEs + 3 * linkEt) / 4) ∧
      CompSpectralSpec 2 (pairSegs (8 * t + 2 + 3 * h) 3 3 ((8 * t + 2) / 2))
        pairSegs_valid_dw_shift
        P.g_inv (min contEs contEt) ((contEs + 3 * contEt) / 4) ∧
      (∀ v < N,
        CompSpectralSpec 1 (subsetSegs lenEdges [v] [])
          (subsetSegs_valid (attachWireLens_valid_len G le_rfl (Nat.le_add_left 2 (8 * t))))
          P.g_inv (E0_star v) (z_star v)) ∧
      (∀ S ∈ enumConnectedSubsets lenEdges P.k_cut, ∀ mask < 2 ^ S.length,
        let verts := subsetVerts lenEdges S
        CompSpectralSpec verts.length (subsetSegs lenEdges verts (subseqByMask S mask))
          (subsetSegs_valid (attachWireLens_valid_len G le_rfl (Nat.le_add_left 2 (8 * t))))
          P.g_inv (E0_sub S mask) (z_sub S mask)) ∧
      (let F_min := Finset.univ.inf' Finset.univ_nonempty fun p : Fin 3 × Fin 3 =>
          pathEs (p.1.val + 1) (p.2.val + 1) - pathEt (p.1.val + 1) (p.2.val + 1)
       let J_val := linkEt - linkEs
       let W_val := contEt - contEs
       let Λ := lambdaScale s W_val
       let g₁ := F_min / (4 * (s : ℝ) ^ 4)
       let v₁ := (3 / 4 : ℝ) * ((G.sites.length : ℝ) * J_val + (G.totalWeight : ℝ) * W_val)
       let g₂ := 3 * J_val / (2 * (s : ℝ) * ((s : ℝ) - 1))
       let v₂ := (3 / 4 : ℝ) * ((G.totalWeight : ℝ) * W_val)
       2 * v₁ < g₁ ∧ 2 * v₂ < g₂ ∧
       v₁ ^ 2 / (g₁ - 2 * v₁) + v₂ ^ 2 / (g₂ - 2 * v₂) ≤ Λ / 16) ∧
      (let connSubsets := enumConnectedSubsets lenEdges P.k_cut
       let z0_mobius : ℝ :=
         ((List.range N).map z_star).sum +
         (connSubsets.map fun S =>
           ((List.range (2 ^ S.length)).map fun mask =>
             (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
               z_sub S mask).sum).sum
       let W_val := contEt - contEs
       let Λ := lambdaScale s W_val
       |QMC.Reduction.groundEnergy
          (dwNetworkOfEmbedded G le_rfl (dwParamT_ge_twelve cfg.params N G.totalWeight)
            (three_mul_dwParamH_le cfg.params (dwParamT_ge_twelve cfg.params N G.totalWeight))).ham -
          z0_mobius -
          QMC.Reduction.groundEnergy (coarseEffectiveHam G q pathEs pathEt linkEs linkEt contEs contEt)| ≤ Λ / 16) ∧
      (let connSubsets := enumConnectedSubsets lenEdges P.k_cut
       let W_val := contEt - contEs
       let Λ := lambdaScale s W_val
       ((N : ℝ) + (connSubsets.length : ℝ) * (2 : ℝ) ^ P.k_cut +
         2 * ((edges.filter fun e => e.2.2 == 0).length : ℝ) +
         2 * (G.sites.length : ℝ) + max |(α : ℝ) + 1| |(β : ℝ) - 1|) * (2 : ℝ)⁻¹ ^ B_acc +
         1 / (2 : ℝ) ^ B_denom ≤ Λ / 4) := by
  intro cfg q N s t h L edges lenEdges B_acc B_denom
  have hq : 12 + G.maxWeight ≤ q := le_rfl
  have ht : 12 ≤ t := dwParamT_ge_twelve cfg.params N G.totalWeight
  have hh : 3 * h ≤ t - 2 := three_mul_dwParamH_le cfg.params ht
  have hvalid_len : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 ∧ 2 ≤ e.2.2 :=
    attachWireLens_valid_len G hq (Nat.le_add_left 2 (8 * t))
  let α_hi : ℝ := cfg.α_hi
  let α_lo : ℝ := cfg.α_lo
  let c_h_den : ℕ := cfg.c_h_den
  let γ_h : ℝ := cfg.γ_h
  let c_t : ℕ := cfg.c_t
  let c_t0 : ℕ := cfg.c_t0
  let K_exp : ℕ := cfg.K_exp
  let L_const : ℕ := cfg.L_const
  let M_pre : ℕ := cfg.M_pre
  let c_den : ℕ := cfg.c_den
  let c_den0 : ℕ := cfg.c_den0
  let c_B : ℕ := cfg.c_B
  let c_B0 : ℕ := cfg.c_B0
  let params : DWCompileParams := cfg.params
  have hvalid_e : ∀ e ∈ edges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3 :=
    coarseEdgesFlat_valid_e G hq
  have hrp_pos : 0 < P.r_plus := lt_trans P.hr_minus P.hr_lt
  have hrm_lt1 : P.r_minus < 1 := lt_trans P.hr_lt P.hr_plus
  have hα_hi : 0 < α_hi := neg_pos.mpr (Real.log_neg P.hr_minus hrm_lt1)
  have hα_lo : 0 < α_lo := neg_pos.mpr (Real.log_neg hrp_pos P.hr_plus)
  have hc_h_den_ge30 : 30 ≤ c_h_den := by dsimp [c_h_den, cfg, mkDWBridgeCfg]; omega
  have hc_h_den_pos : 0 < c_h_den := by omega
  have hc_h_den_rpos : (0 : ℝ) < (c_h_den : ℝ) := by exact_mod_cast hc_h_den_pos
  have h3α_le_cfin : 3 * α_hi / (c_h_den : ℝ) ≤ c_fin / 4 := by
    have h1 : 12 * α_hi / c_fin ≤ (c_h_den : ℝ) := by
      dsimp only [c_h_den, α_hi, cfg, mkDWBridgeCfg]; push_cast; linarith [Nat.le_ceil (12 * (-Real.log P.r_minus) / c_fin)]
    have h2 : 12 * α_hi ≤ (c_h_den : ℝ) * c_fin := (div_le_iff₀ hc_fin).mp h1
    rw [div_le_iff₀ hc_h_den_rpos]; linarith only [h2]
  have hγ_h : 0 < γ_h := by
    have hγ_eq : γ_h = α_lo / (2 * (c_h_den : ℝ)) := rfl
    rw [hγ_eq]; positivity
  -- Basic size bounds on `q, N, s, t, h, L, G.totalWeight`
  have hq12 : 12 ≤ q := by dsimp [q]; omega
  have hts_ge : 133 ≤ tileSize q := by unfold tileSize; omega
  have hN_ge1 : 1 ≤ N := by
    dsimp only [N]; exact le_trans (by omega : 1 ≤ 1 * 133) (Nat.mul_le_mul hnS hts_ge)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  have hnS_le_N : G.sites.length ≤ N := by
    dsimp only [N]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hs_ge67 : 67 ≤ s := by dsimp [s]; omega
  have hs_ge1 : 1 ≤ s := by omega
  have hs_le_N : s ≤ N := by
    have h1 : s ≤ tileSize q := by dsimp [s]; unfold tileSize; omega
    have h2 : tileSize q ≤ N := by dsimp only [N]; exact Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans h1 h2
  obtain ⟨hE_le_3N, hK_le_3N⟩ := coarseEdgesFlat_length_and_weight_le G hq
  -- Lower bound `L ≥ 8 * c_t * log(N + 2) + 8 * c_t0` and upper bound `L ≤ 8 * c_t * (log2(N+2)+1) + L_const`
  have ht_ge : c_t * (Nat.log2 (N + G.totalWeight + 2) + 1) + c_t0 ≤ t := le_max_right 12 _
  have hlog2_N_le : Nat.log2 (N + 2) ≤ Nat.log2 (N + G.totalWeight + 2) :=
    nat_log2_mono (by omega)
  have hlogN_le : Real.log ((N : ℝ) + 2) ≤ ((Nat.log2 (N + G.totalWeight + 2) + 1 : ℕ) : ℝ) :=
    le_trans (real_log_le_nat_log2_succ N) (by exact_mod_cast (by omega : Nat.log2 (N + 2) + 1 ≤ Nat.log2 (N + G.totalWeight + 2) + 1))
  have hL_ge_lin : 8 * (c_t : ℝ) * Real.log ((N : ℝ) + 2) + 8 * (c_t0 : ℝ) ≤ (L : ℝ) := by
    have h1 : 8 * (c_t * (Nat.log2 (N + G.totalWeight + 2) + 1) + c_t0) ≤ L := by dsimp [L]; omega
    have h1r : 8 * ((c_t : ℝ) * ((Nat.log2 (N + G.totalWeight + 2) + 1 : ℕ) : ℝ) + (c_t0 : ℝ)) ≤ (L : ℝ) := by
      exact_mod_cast h1
    have hct_nn : (0 : ℝ) ≤ (c_t : ℝ) := Nat.cast_nonneg _
    nlinarith only [h1r, hlogN_le, hct_nn]
  have hL_ge_8ct0 : 8 * (c_t0 : ℝ) ≤ (L : ℝ) := by
    have h1 : 8 * c_t0 ≤ L := by dsimp [L]; omega
    exact_mod_cast h1
  have hL_ge_ct0 : c_t0 ≤ L := by dsimp [L]; omega
  have hL_pair0 : L_pair0 ≤ L := le_trans (by dsimp [c_t0, cfg, mkDWBridgeCfg]; omega) hL_ge_ct0
  have hL_sw0 : H_pair.L_sw0 ≤ L := le_trans hL_pair0_sw hL_pair0
  have hL_4chd : 4 * c_h_den ≤ L := le_trans (by dsimp [c_t0, c_h_den, cfg, mkDWBridgeCfg]; omega) hL_ge_ct0
  have hL_oddB : P.L_odd_B ≤ L := le_trans (le_trans (le_max_left _ _) H_pair.hL_sw0) hL_sw0
  have hL2 : 2 ≤ L := by dsimp [L]; omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_ge_Cfin : C_L_fin * (Real.log ((N : ℝ) + 2) + 1) ≤ (L : ℝ) := by
    have hct_ge : C_L_fin ≤ 8 * (c_t : ℝ) := by
      have h1 : Nat.ceil (C_L_fin / 8) ≤ c_t := le_trans (by omega) (le_max_left _ _)
      have h2 : C_L_fin / 8 ≤ (c_t : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      linarith only [h2]
    have hct0_ge : C_L_fin ≤ 8 * (c_t0 : ℝ) := by
      have h1 : c_t ≤ c_t0 := le_trans (le_max_left _ _) (le_max_left _ _)
      have h2 : (c_t : ℝ) ≤ (c_t0 : ℝ) := by exact_mod_cast h1
      linarith only [hct_ge, h2]
    have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith only [hN_ge1r])
    nlinarith only [hL_ge_lin, hct_ge, hct0_ge, hlog_nn]
  -- Exact upper & lower bounds on `h = dwParamH params t`
  have hh_even : h % 2 = 0 := dwParamH_even params t
  have hh_le_div : (h : ℝ) ≤ (L : ℝ) / (c_h_den : ℝ) := by
    have hmul : h * c_h_den ≤ L := by
      dsimp only [h, dwParamH, params, c_h_den, cfg, mkDWBridgeCfg, L]
      have hdiv := Nat.div_mul_le_self (1 * (8 * t + 2)) (2 * (Nat.ceil (12 * (-Real.log P.r_minus) / c_fin) + 30))
      linarith only [hdiv]
    rw [le_div_iff₀ hc_h_den_rpos]; exact_mod_cast hmul
  have hh_ge_half_div : (L : ℝ) / (2 * (c_h_den : ℝ)) ≤ (h : ℝ) := by
    have h1 : L < (h + 2) * c_h_den := by
      dsimp only [h, dwParamH, params, c_h_den, cfg, mkDWBridgeCfg, L]
      have hdm := Nat.div_add_mod (1 * (8 * t + 2)) (2 * (Nat.ceil (12 * (-Real.log P.r_minus) / c_fin) + 30))
      have hml := Nat.mod_lt (1 * (8 * t + 2)) (by omega : 0 < 2 * (Nat.ceil (12 * (-Real.log P.r_minus) / c_fin) + 30))
      linarith only [hdm, hml]
    have h2 : L ≤ 2 * c_h_den * h := by
      have hmul2 : 2 * L < 2 * ((h + 2) * c_h_den) := by omega
      have hring : 2 * ((h + 2) * c_h_den) = 2 * c_h_den * h + 4 * c_h_den := by ring
      omega
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast (by linarith only [h2] : L ≤ h * (2 * c_h_den))
  have hh_ge1 : 1 ≤ h := by
    have h1 : (2 : ℝ) ≤ (h : ℝ) := by
      have h2 : (2 : ℝ) ≤ (L : ℝ) / (2 * (c_h_den : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast (by omega : 2 * (2 * c_h_den) ≤ L)
      linarith only [h2, hh_ge_half_div]
    exact_mod_cast (by linarith only [h1] : (1 : ℝ) ≤ (h : ℝ))
  -- Bounds on `ρ := P.rhoB L hL2`
  let ρ := P.rhoB L hL2
  have hρ_lo : P.r_minus ≤ ρ := (P.hodd_B L hL_oddB).1
  have hρ_hi : ρ ≤ P.r_plus := (P.hodd_B L hL_oddB).2.1
  have hρ_pos : 0 < ρ := lt_of_lt_of_le P.hr_minus hρ_lo
  have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρ_hi P.hr_plus
  have hρ_pow_lo : ∀ k : ℕ, Real.exp (-α_hi * (k : ℝ)) ≤ ρ ^ k := fun k => by
    have h1 : Real.exp (-α_hi * (k : ℝ)) = P.r_minus ^ k := by
      dsimp only [α_hi, cfg, mkDWBridgeCfg]; rw [neg_neg, ← Real.rpow_def_of_pos P.hr_minus, Real.rpow_natCast]
    rw [h1]; exact pow_le_pow_left₀ P.hr_minus.le hρ_lo k
  have hρ_pow_hi : ∀ k : ℕ, ρ ^ k ≤ Real.exp (-α_lo * (k : ℝ)) := fun k => by
    have h1 : Real.exp (-α_lo * (k : ℝ)) = P.r_plus ^ k := by
      dsimp only [α_lo, cfg, mkDWBridgeCfg]; rw [neg_neg, ← Real.rpow_def_of_pos hrp_pos, Real.rpow_natCast]
    rw [h1]; exact pow_le_pow_left₀ hρ_pos.le hρ_hi k
  -- Validate `lenEdges` hypotheses for `section6_master_groundEnergy_approx`
  have hvalid_s6 : ∀ e ∈ lenEdges, e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ L ≤ e.2.2 ∧ e.2.2 ≤ 2 * L := by
    intro e he
    rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
    have hv := hvalid_e e0 he0
    refine ⟨hv.1, hv.2.1, hv.2.2.1, ?_, ?_⟩
    · dsimp only; unfold wireLenOfKind; split_ifs <;> omega
    · dsimp only [L]; unfold wireLenOfKind; split_ifs <;> omega
  have hdeg_s6 : ∀ v : Fin N, Fintype.card (Inc
      (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).1, (hvalid_s6 _ (List.getElem_mem e.isLt)).1⟩ : Fin N))
      (fun e : Fin lenEdges.length => (⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid_s6 _ (List.getElem_mem e.isLt)).2.1⟩ : Fin N)) v) ≤ 3 := fun v => by
    rw [card_Inc_eq_centerDeg lenEdges (fun e he => ⟨(hvalid_s6 e he).1, (hvalid_s6 e he).2.1, (hvalid_s6 e he).2.2.1⟩) v,
      centerDeg_attachWireLens]
    exact centerDeg_coarseEdgesFlat_le_three G hq v.val
  have hhalf_lo : L ≤ 2 * (L / 2) := by dsimp [L]; omega
  have hhalf_hi : 2 * (L / 2) ≤ 2 * L := by dsimp [L]; omega
  have hval_full_s6 : ValidSegs N (subsetSegs lenEdges (List.range N) (List.range lenEdges.length)) := by
    simpa [List.length_range] using subsetSegs_valid (edges := lenEdges)
      (verts := List.range N) (intact := List.range lenEdges.length) hvalid_len
  have hH_heis_s6 : (∑ e : Fin lenEdges.length,
      (((H_pair.E_t (lenEdges[e.val]'e.isLt).2.2
          (Fintype.card (Inc
            (fun e' : Fin lenEdges.length => (⟨(lenEdges[e'.val]'e'.isLt).1, (hvalid_s6 _ (List.getElem_mem e'.isLt)).1⟩ : Fin N))
            (fun e' : Fin lenEdges.length => (⟨(lenEdges[e'.val]'e'.isLt).2.1, (hvalid_s6 _ (List.getElem_mem e'.isLt)).2.1⟩ : Fin N))
            ⟨(lenEdges[e.val]'e.isLt).1, (hvalid_s6 _ (List.getElem_mem e.isLt)).1⟩))
          (Fintype.card (Inc
            (fun e' : Fin lenEdges.length => (⟨(lenEdges[e'.val]'e'.isLt).1, (hvalid_s6 _ (List.getElem_mem e'.isLt)).1⟩ : Fin N))
            (fun e' : Fin lenEdges.length => (⟨(lenEdges[e'.val]'e'.isLt).2.1, (hvalid_s6 _ (List.getElem_mem e'.isLt)).2.1⟩ : Fin N))
            ⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid_s6 _ (List.getElem_mem e.isLt)).2.1⟩))
          (L / 2) -
        H_pair.E_s (lenEdges[e.val]'e.isLt).2.2
          (Fintype.card (Inc
            (fun e' : Fin lenEdges.length => (⟨(lenEdges[e'.val]'e'.isLt).1, (hvalid_s6 _ (List.getElem_mem e'.isLt)).1⟩ : Fin N))
            (fun e' : Fin lenEdges.length => (⟨(lenEdges[e'.val]'e'.isLt).2.1, (hvalid_s6 _ (List.getElem_mem e'.isLt)).2.1⟩ : Fin N))
            ⟨(lenEdges[e.val]'e.isLt).1, (hvalid_s6 _ (List.getElem_mem e.isLt)).1⟩))
          (Fintype.card (Inc
            (fun e' : Fin lenEdges.length => (⟨(lenEdges[e'.val]'e'.isLt).1, (hvalid_s6 _ (List.getElem_mem e'.isLt)).1⟩ : Fin N))
            (fun e' : Fin lenEdges.length => (⟨(lenEdges[e'.val]'e'.isLt).2.1, (hvalid_s6 _ (List.getElem_mem e'.isLt)).2.1⟩ : Fin N))
            ⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid_s6 _ (List.getElem_mem e.isLt)).2.1⟩))
          (L / 2) : ℝ) : ℂ) •
      spinDot N
        ⟨(lenEdges[e.val]'e.isLt).1, (hvalid_s6 _ (List.getElem_mem e.isLt)).1⟩
        ⟨(lenEdges[e.val]'e.isLt).2.1, (hvalid_s6 _ (List.getElem_mem e.isLt)).2.1⟩)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [conjTranspose_smul, (spinDot_isHermitian N _ _).eq, RCLike.star_def, Complex.conj_ofReal]
  -- Invoke `section6_master_groundEnergy_approx` at `(N, lenEdges, L, L / 2)`!
  obtain ⟨z_star, E0_star, z_sub, E0_sub, hspec_star, hspec_sub, hcnt_cs, hadd_err⟩ :=
    hsec6_spec hN_ge1 lenEdges L (L / 2) hL2 hL_ge_Cfin hvalid_s6 hvalid_len hdeg_s6 hhalf_lo hhalf_hi
      hval_full_s6 hH_heis_s6
  -- Define physical shifted pair energies `(pathEs, pathEt, linkEs, linkEt, contEs, contEt)`!
  let pathEs : ℕ → ℕ → ℝ := fun d1 d2 =>
    H_pair.E_s (L + 1) d1 d2 (L / 2) + (segsTotalDiamonds (pairSegs (L + 1) d1 d2 (L / 2)) : ℝ) / 4
  let pathEt : ℕ → ℕ → ℝ := fun d1 d2 =>
    H_pair.E_t (L + 1) d1 d2 (L / 2) + (segsTotalDiamonds (pairSegs (L + 1) d1 d2 (L / 2)) : ℝ) / 4
  let linkEs : ℝ :=
    H_pair.E_s (L + 2 * h) 2 2 (L / 2) + (segsTotalDiamonds (pairSegs (L + 2 * h) 2 2 (L / 2)) : ℝ) / 4
  let linkEt : ℝ :=
    H_pair.E_t (L + 2 * h) 2 2 (L / 2) + (segsTotalDiamonds (pairSegs (L + 2 * h) 2 2 (L / 2)) : ℝ) / 4
  let contEs : ℝ :=
    H_pair.E_s (L + 3 * h) 3 3 (L / 2) + (segsTotalDiamonds (pairSegs (L + 3 * h) 3 3 (L / 2)) : ℝ) / 4
  let contEt : ℝ :=
    H_pair.E_t (L + 3 * h) 3 3 (L / 2) + (segsTotalDiamonds (pairSegs (L + 3 * h) 3 3 (L / 2)) : ℝ) / 4
  refine ⟨pathEs, pathEt, linkEs, linkEt, contEs, contEt, z_star, E0_star, z_sub, E0_sub,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Clause (1a): `pathEt d1 d2 < pathEs d1 d2` (`L + 1` is odd)
    intro d1 d2 hd1_lo hd1_hi hd2_lo hd2_hi
    have hlt := (H_pair.hsign L (L + 1) d1 d2 (L / 2) hL_sw0 (by omega) (by dsimp [L]; omega)
      hd1_lo hd1_hi hd2_lo hd2_hi hhalf_lo hhalf_hi).2 (by dsimp [L]; omega)
    dsimp only [pathEs, pathEt]; linarith only [hlt]
  · -- Clause (1b): `linkEs < linkEt` (`L + 2 * h` is even)
    have hlt := (H_pair.hsign L (L + 2 * h) 2 2 (L / 2) hL_sw0 (by omega) (by dsimp [L]; omega)
      (by omega) (by omega) (by omega) (by omega) hhalf_lo hhalf_hi).1 (by dsimp [L]; omega)
    dsimp only [linkEs, linkEt]; linarith only [hlt]
  · -- Clause (1c): `contEs < contEt` (`L + 3 * h` is even since `h` is even)
    have hlt := (H_pair.hsign L (L + 3 * h) 3 3 (L / 2) hL_sw0 (by omega) (by dsimp [L]; omega)
      (by omega) (by omega) (by omega) (by omega) hhalf_lo hhalf_hi).1 (by dsimp [L]; omega)
    dsimp only [contEs, contEt]; linarith only [hlt]
  · -- Clause (2a): `CompSpectralSpec` for all 9 path pairs
    intro d1 d2 hd1_lo hd1_hi hd2_lo hd2_hi
    have hsp := hpair_spec L (L + 1) d1 d2 (L / 2) hL_pair0 (by omega) (by dsimp [L]; omega)
      hd1_lo hd1_hi hd2_lo hd2_hi hhalf_lo hhalf_hi (pairSegs_valid (by omega) (by omega))
    have hmin : min (pathEs d1 d2) (pathEt d1 d2) =
        min (H_pair.E_s (L + 1) d1 d2 (L / 2)) (H_pair.E_t (L + 1) d1 d2 (L / 2)) +
        (segsTotalDiamonds (pairSegs (L + 1) d1 d2 (L / 2)) : ℝ) / 4 := by
      dsimp only [pathEs, pathEt]; exact min_add_add_right _ _ _
    have hmean : (pathEs d1 d2 + 3 * pathEt d1 d2) / 4 =
        (H_pair.E_s (L + 1) d1 d2 (L / 2) + 3 * H_pair.E_t (L + 1) d1 d2 (L / 2)) / 4 +
        (segsTotalDiamonds (pairSegs (L + 1) d1 d2 (L / 2)) : ℝ) / 4 := by
      dsimp only [pathEs, pathEt]; ring
    rw [hmin, hmean]
    exact hsp
  · -- Clause (2b): `CompSpectralSpec` for link pair `(2, 2)`
    have hsp := hpair_spec L (L + 2 * h) 2 2 (L / 2) hL_pair0 (by omega) (by dsimp [L]; omega)
      (by omega) (by omega) (by omega) (by omega) hhalf_lo hhalf_hi (pairSegs_valid (by omega) (by omega))
    have hmin : min linkEs linkEt =
        min (H_pair.E_s (L + 2 * h) 2 2 (L / 2)) (H_pair.E_t (L + 2 * h) 2 2 (L / 2)) +
        (segsTotalDiamonds (pairSegs (L + 2 * h) 2 2 (L / 2)) : ℝ) / 4 := by
      dsimp only [linkEs, linkEt]; exact min_add_add_right _ _ _
    have hmean : (linkEs + 3 * linkEt) / 4 =
        (H_pair.E_s (L + 2 * h) 2 2 (L / 2) + 3 * H_pair.E_t (L + 2 * h) 2 2 (L / 2)) / 4 +
        (segsTotalDiamonds (pairSegs (L + 2 * h) 2 2 (L / 2)) : ℝ) / 4 := by
      dsimp only [linkEs, linkEt]; ring
    rw [hmin, hmean]
    exact hsp
  · -- Clause (2c): `CompSpectralSpec` for contact pair `(3, 3)`
    have hsp := hpair_spec L (L + 3 * h) 3 3 (L / 2) hL_pair0 (by omega) (by dsimp [L]; omega)
      (by omega) (by omega) (by omega) (by omega) hhalf_lo hhalf_hi (pairSegs_valid (by omega) (by omega))
    have hmin : min contEs contEt =
        min (H_pair.E_s (L + 3 * h) 3 3 (L / 2)) (H_pair.E_t (L + 3 * h) 3 3 (L / 2)) +
        (segsTotalDiamonds (pairSegs (L + 3 * h) 3 3 (L / 2)) : ℝ) / 4 := by
      dsimp only [contEs, contEt]; exact min_add_add_right _ _ _
    have hmean : (contEs + 3 * contEt) / 4 =
        (H_pair.E_s (L + 3 * h) 3 3 (L / 2) + 3 * H_pair.E_t (L + 3 * h) 3 3 (L / 2)) / 4 +
        (segsTotalDiamonds (pairSegs (L + 3 * h) 3 3 (L / 2)) : ℝ) / 4 := by
      dsimp only [contEs, contEt]; ring
    rw [hmin, hmean]
    exact hsp
  · -- Clause (2d): `CompSpectralSpec` for all `N` isolated stars
    exact hspec_star
  · -- Clause (2e): `CompSpectralSpec` for all connected Möbius subsets
    exact hspec_sub
  · -- Clause (3): PathEncoding scale separation (`F_min ≫ J ≫ W`)
    intro F_min J_val W_val Λ g₁ v₁ g₂ v₂
    have hF_lo : ρ ^ (L + 1) * Real.exp (-H_pair.C_sw * Real.sqrt (L : ℝ)) ≤ F_min := by
      refine Finset.le_inf' Finset.univ_nonempty _ fun p _ => ?_
      have hd1_lo : 1 ≤ p.1.val + 1 := by omega
      have hd1_hi : p.1.val + 1 ≤ 3 := by have := p.1.isLt; omega
      have hd2_lo : 1 ≤ p.2.val + 1 := by omega
      have hd2_hi : p.2.val + 1 ≤ 3 := by have := p.2.isLt; omega
      have hp := H_pair.hpair L (L + 1) (p.1.val + 1) (p.2.val + 1) (L / 2) hL_sw0
        (by omega) (by dsimp [L]; omega) hd1_lo hd1_hi hd2_lo hd2_hi hhalf_lo hhalf_hi
      have hsg := (H_pair.hsign L (L + 1) (p.1.val + 1) (p.2.val + 1) (L / 2) hL_sw0
        (by omega) (by dsimp [L]; omega) hd1_lo hd1_hi hd2_lo hd2_hi hhalf_lo hhalf_hi).2 (by dsimp [L]; omega)
      have habs : |H_pair.E_t (L + 1) (p.1.val + 1) (p.2.val + 1) (L / 2) -
          H_pair.E_s (L + 1) (p.1.val + 1) (p.2.val + 1) (L / 2)| =
          pathEs (p.1.val + 1) (p.2.val + 1) - pathEt (p.1.val + 1) (p.2.val + 1) := by
        rw [abs_of_neg (by linarith only [hsg])]; dsimp only [pathEs, pathEt]; ring
      rw [← habs]; exact hp.1
    have hJ_pair := H_pair.hpair L (L + 2 * h) 2 2 (L / 2) hL_sw0 (by omega) (by dsimp [L]; omega)
      (by omega) (by omega) (by omega) (by omega) hhalf_lo hhalf_hi
    have hJ_pos_raw := (H_pair.hsign L (L + 2 * h) 2 2 (L / 2) hL_sw0 (by omega) (by dsimp [L]; omega)
      (by omega) (by omega) (by omega) (by omega) hhalf_lo hhalf_hi).1 (by dsimp [L]; omega)
    have hJ_abs : |H_pair.E_t (L + 2 * h) 2 2 (L / 2) - H_pair.E_s (L + 2 * h) 2 2 (L / 2)| = J_val := by
      rw [abs_of_pos (by linarith only [hJ_pos_raw])]; dsimp only [J_val, linkEs, linkEt]; ring
    have hW_pair := H_pair.hpair L (L + 3 * h) 3 3 (L / 2) hL_sw0 (by omega) (by dsimp [L]; omega)
      (by omega) (by omega) (by omega) (by omega) hhalf_lo hhalf_hi
    have hW_pos_raw := (H_pair.hsign L (L + 3 * h) 3 3 (L / 2) hL_sw0 (by omega) (by dsimp [L]; omega)
      (by omega) (by omega) (by omega) (by omega) hhalf_lo hhalf_hi).1 (by dsimp [L]; omega)
    have hW_abs : |H_pair.E_t (L + 3 * h) 3 3 (L / 2) - H_pair.E_s (L + 3 * h) 3 3 (L / 2)| = W_val := by
      rw [abs_of_pos (by linarith only [hW_pos_raw])]; dsimp only [W_val, contEs, contEt]; ring
    have hct_γ : 12 ≤ γ_h * (c_t : ℝ) := by
      have h1 : Nat.ceil (12 / γ_h) ≤ c_t := by
        dsimp only [c_t, γ_h, cfg, mkDWBridgeCfg]; exact le_trans (by omega) (le_max_right _ _)
      have h2 : 12 / γ_h ≤ (c_t : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      have h3 := (div_le_iff₀ hγ_h).mp h2
      linarith only [h3]
    have hct0_γ : Real.log 12000 + α_lo + 8 * H_pair.C_sw ^ 2 / γ_h ≤ 4 * γ_h * (c_t0 : ℝ) := by
      have h1 : Nat.ceil ((Real.log 12000 + α_lo + 8 * H_pair.C_sw ^ 2 / γ_h) / (4 * γ_h)) ≤ c_t0 := by
        dsimp only [c_t0, α_lo, γ_h, cfg, mkDWBridgeCfg]
        exact le_trans (by omega) (le_trans (le_max_right _ _) (le_max_right _ _))
      have h2 : (Real.log 12000 + α_lo + 8 * H_pair.C_sw ^ 2 / γ_h) / (4 * γ_h) ≤ (c_t0 : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * γ_h)).mp h2
      linarith only [h3]
    exact dw_clause3_hierarchy hN_ge1 hnS_le_N hK_le_3N hs_ge67 hs_le_N hh_ge1 hL_pos
      hα_lo hγ_h H_pair.hC_sw.le hρ_pos hρ_lt1 hρ_pow_hi rfl hh_ge_half_div hL_ge_lin
      hct_γ hct0_γ hF_lo (hJ_abs ▸ hJ_pair.1) (hJ_abs ▸ hJ_pair.2.1)
      (hW_abs ▸ hW_pair.1) (hW_abs ▸ hW_pair.2.1)
  · -- Clause (4): Network additivity error `≤ Λ / 16`!
    dsimp only
    have hdw_eq := dwNetworkOfEmbedded_groundEnergy_eq_active G hq ht hh
    have hce_eq := coarseEffectiveHam_eq_finset_sum P H_pair.toPairCouplingHyp G (L := L) (h_par := h) hq
    have hheis_herm : (coarseEffectiveHam G q pathEs pathEt linkEs linkEt contEs contEt).IsHermitian := by
      rw [hce_eq, Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [conjTranspose_smul, (spinDot_isHermitian N _ _).eq, RCLike.star_def, Complex.conj_ofReal]
    have hge_heis : QMC.Reduction.groundEnergy (coarseEffectiveHam G q pathEs pathEt linkEs linkEt contEs contEt) =
        hermGroundEnergy hheis_herm :=
      WireTrotter.groundEnergy_eq_hermGroundEnergy (Nat.pow_pos (by omega : 0 < 2)) hheis_herm
    have hadd_phys :
        |QMC.Reduction.groundEnergy (dwNetworkOfEmbedded G hq ht hh).ham -
          (((List.range N).map z_star).sum +
            ((enumConnectedSubsets lenEdges P.k_cut).map fun S =>
              ((List.range (2 ^ S.length)).map fun mask =>
                (if (S.length - (subseqByMask S mask).length) % 2 = 0 then (1 : ℝ) else -1) *
                  z_sub S mask).sum).sum) -
          QMC.Reduction.groundEnergy (coarseEffectiveHam G q pathEs pathEt linkEs linkEt contEs contEt)| ≤
        ρ ^ L * Real.exp (-c_fin * (L : ℝ)) := by
      rw [hdw_eq, hge_heis]
      have hgen_heis : ∀ (A B : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ) (hAB : A = B)
          (hA : A.IsHermitian) (hB : B.IsHermitian), hermGroundEnergy hA = hermGroundEnergy hB := by
        rintro _ _ rfl _ _; rfl
      have hheis_same : hermGroundEnergy hheis_herm = hermGroundEnergy hH_heis_s6 :=
        hgen_heis _ _ hce_eq _ _
      rw [hheis_same]
      exact hadd_err
    have hW_pair := H_pair.hpair L (L + 3 * h) 3 3 (L / 2) hL_sw0 (by omega) (by dsimp [L]; omega)
      (by omega) (by omega) (by omega) (by omega) hhalf_lo hhalf_hi
    have hW_pos_raw := (H_pair.hsign L (L + 3 * h) 3 3 (L / 2) hL_sw0 (by omega) (by dsimp [L]; omega)
      (by omega) (by omega) (by omega) (by omega) hhalf_lo hhalf_hi).1 (by dsimp [L]; omega)
    have hW_lo : ρ ^ (L + 3 * h) * Real.exp (-H_pair.C_sw * Real.sqrt (L : ℝ)) ≤ contEt - contEs := by
      have habs : |H_pair.E_t (L + 3 * h) 3 3 (L / 2) - H_pair.E_s (L + 3 * h) 3 3 (L / 2)| = contEt - contEs := by
        rw [abs_of_pos (by linarith only [hW_pos_raw])]; dsimp only [contEs, contEt]; ring
      exact habs ▸ hW_pair.1
    have hct0_c : Real.log 144 + H_pair.C_sw ^ 2 / c_fin ≤ 4 * c_fin * (c_t0 : ℝ) := by
      have h1 : Nat.ceil ((Real.log 144 + H_pair.C_sw ^ 2 / c_fin) / (4 * c_fin)) ≤ c_t0 := by
        dsimp only [c_t0, cfg, mkDWBridgeCfg]
        exact le_trans (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))
      have h2 : (Real.log 144 + H_pair.C_sw ^ 2 / c_fin) / (4 * c_fin) ≤ (c_t0 : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * c_fin)).mp h2
      linarith only [h3]
    exact le_trans hadd_phys (dw_clause4_additivity_bound hs_ge1 hL_pos hα_hi hc_fin hρ_pos
      hρ_pow_lo hh_le_div h3α_le_cfin hL_ge_8ct0 hct0_c hW_lo)
  · -- Clause (5): Bit-precision & rounding error `≤ Λ / 4`!
    dsimp only
    have hW_pair := H_pair.hpair L (L + 3 * h) 3 3 (L / 2) hL_sw0 (by omega) (by dsimp [L]; omega)
      (by omega) (by omega) (by omega) (by omega) hhalf_lo hhalf_hi
    have hW_pos_raw := (H_pair.hsign L (L + 3 * h) 3 3 (L / 2) hL_sw0 (by omega) (by dsimp [L]; omega)
      (by omega) (by omega) (by omega) (by omega) hhalf_lo hhalf_hi).1 (by dsimp [L]; omega)
    have hW_lo : ρ ^ (L + 3 * h) * Real.exp (-H_pair.C_sw * Real.sqrt (L : ℝ)) ≤ contEt - contEs := by
      have habs : |H_pair.E_t (L + 3 * h) 3 3 (L / 2) - H_pair.E_s (L + 3 * h) 3 3 (L / 2)| = contEt - contEs := by
        rw [abs_of_pos (by linarith only [hW_pos_raw])]; dsimp only [contEs, contEt]; ring
      exact habs ▸ hW_pair.1
    have hL_ub : L ≤ 8 * c_t * (Nat.log2 (N + 2) + 1) + L_const := by
      have hlog_ub : Nat.log2 (N + G.totalWeight + 2) ≤ Nat.log2 (N + 2) + 2 := by
        calc Nat.log2 (N + G.totalWeight + 2)
            ≤ Nat.log2 (4 * (N + 2)) := nat_log2_mono (by omega)
          _ = Nat.log2 (N + 2) + 2 := nat_log2_four_mul_eq (by omega)
      have ht_ub : t ≤ c_t * (Nat.log2 (N + 2) + 3) + max 12 c_t0 := by
        have ht_def : t = max 12 (c_t * (Nat.log2 (N + G.totalWeight + 2) + 1) + c_t0) := rfl
        rw [ht_def]
        have h1 : c_t * (Nat.log2 (N + G.totalWeight + 2) + 1) + c_t0 ≤
            c_t * (Nat.log2 (N + 2) + 3) + max 12 c_t0 := by
          have := Nat.mul_le_mul_left c_t (show Nat.log2 (N + G.totalWeight + 2) + 1 ≤ Nat.log2 (N + 2) + 3 by omega)
          omega
        exact max_le (by omega) h1
      have hLc : L_const = 16 * c_t + 8 * max 12 c_t0 + 2 := rfl
      have hmul : 8 * t ≤ 8 * (c_t * (Nat.log2 (N + 2) + 3) + max 12 c_t0) := Nat.mul_le_mul_left 8 ht_ub
      have hmul_eq : 8 * (c_t * (Nat.log2 (N + 2) + 3) + max 12 c_t0) =
          8 * c_t * (Nat.log2 (N + 2) + 1) + (16 * c_t + 8 * max 12 c_t0) := by ring
      dsimp only [L]
      omega
    exact dw_clause5_precision_bound hN_ge1 hnS_le_N hs_ge1 (by omega)
      (by dsimp [L]; omega) hα_hi H_pair.hC_sw.le hρ_pos hρ_pow_lo hW_lo rfl hL_ub rfl rfl rfl rfl rfl
      hcnt_cs (le_trans (List.length_filter_le _ _) hE_le_3N)

/-- **Master Analytical Bridge Constructor (`dwAnalyticalBridge_of_signedPair`)**:
    Given `h_base : OpenChainGap.BaseTraceHyp`, `P : Sec6Params h_base`, and
    `H_pair : SignedPairCouplingHyp h_base P`, constructs a complete
    `DWPipeline.DWAnalyticalBridge` discharging all 5 clauses unconditionally! -/
noncomputable def dwAnalyticalBridge_of_signedPair
    (h_base : OpenChainGap.BaseTraceHyp)
    (P : Section6Core.Sec6Params h_base)
    (H_pair : SignedPairCouplingHyp h_base P) :
    DWPipeline.DWAnalyticalBridge :=
  have hpair_ex := isolated_pair_K_readout_and_spec P H_pair.toPairCouplingHyp
  have hpair_ex1 := Classical.choose_spec hpair_ex
  let L_pair0 : ℕ := Classical.choose hpair_ex1
  have hpair_ex2 := Classical.choose_spec hpair_ex1
  have hpair_ex3 := Classical.choose_spec hpair_ex2
  have hsec6_ex := section6_master_groundEnergy_approx P H_pair.toPairCouplingHyp
  let c_fin : ℝ := Classical.choose hsec6_ex
  have hsec6_ex1 := Classical.choose_spec hsec6_ex
  let C_L_fin : ℝ := Classical.choose hsec6_ex1
  have hsec6_ex2 := Classical.choose_spec hsec6_ex1
  have hsec6_ex3 := Classical.choose_spec hsec6_ex2
  let cfg := mkDWBridgeCfg h_base P H_pair L_pair0 c_fin C_L_fin
  { params := cfg.params
    c_t_g := cfg.params.c_t + 1
    c_t0_g := max 12 (cfg.params.c_t * 2 + cfg.params.c_t0)
    k_cut := P.k_cut
    c_B := cfg.c_B
    c_B0 := cfg.c_B0
    c_den := cfg.c_den
    c_den0 := cfg.c_den0
    g_inv := P.g_inv
    hg := P.hg_inv
    hctg := le_rfl
    hct0g := le_rfl
    network_sound := fun G hnS α β hgap4 =>
      network_sound_of_signedPair h_base P H_pair L_pair0
        (Classical.choose hpair_ex3)
        (fun L m d1 d2 halfLen hL hm_lo hm_hi hd1_lo hd1_hi hd2_lo hd2_hi hh_lo hh_hi _hval_p =>
          (Classical.choose_spec (Classical.choose_spec hpair_ex3)
            L m d1 d2 halfLen hL hm_lo hm_hi hd1_lo hd1_hi hd2_lo hd2_hi hh_lo hh_hi).1)
        c_fin C_L_fin (Classical.choose hsec6_ex2)
        (fun {N} hN lenEdges L halfLen _hL2 hL_C hvalid _hv2 hdeg hh_lo hh_hi _hval_full _hH_heis_full =>
          Classical.choose_spec hsec6_ex3 (N := N) hN lenEdges L halfLen hL_C hvalid hdeg hh_lo hh_hi)
        G hnS α β hgap4 }

end
end QMC.DiamondWires.DWBridgeOfPair
