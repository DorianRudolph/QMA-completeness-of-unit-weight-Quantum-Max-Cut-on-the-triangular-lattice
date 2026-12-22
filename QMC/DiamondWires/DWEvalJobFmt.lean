import Mathlib.Tactic
import QMC.DiamondWires.DWEvalSpec
import QMC.QMA.RoutingCompile

set_option backward.isDefEq.respectTransparency false

/-!
# Shared Stage 2A / Stage 2B Job Format & Pure Equivalence (`DWEvalJobFmt.lean`)

Defines the self-describing flat job format bridging Stage 2A (`DWEvalJobsRAM.lean`) and
Stage 2B (`DWEvalRunRAM.lean`), together with their pure specifications `dwJobsStageRaw` and
`dwRunStageRaw`, and proves:
1. Exact round-trip decoding of `encodeJobs` (`decodeJobs_encodeJobs`).
2. Unconditional job validity (`dwAllJobs_valid`) and polynomial size bounds (`dwAllJobs_length_le`,
   `encodeJobs_dwAllJobs_length_le`) for every job produced by `dwAllJobs`.
3. Exact algebraic agreement (`evalJobsFold_dwAllJobs`) between folding `stepJobAcc` over
   `dwAllJobs` and the pure evaluator `DWEvalSpec.dwEvalNet`.
4. End-to-end pure pipeline agreement (`dwRunStageFn_comp_dwJobsStageFn`) with
   `RoutingCompile.packStage3Payload` and `DWEvalSpec.dwEvalNet`.

- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms.
-/

namespace QMC.DiamondWires.DWEvalJobFmt

open QMC.QMA QMC.QMA.RoutingRAM QMC.QMA.RoutingCompile
open QMC.DiamondWires.LatticeEmbedding QMC.DiamondWires.DWCompEval
open QMC.DiamondWires.DWEvalPure QMC.DiamondWires.DWEvalSpec

/-! ## Section 1: Parameter Schedule Helpers & Job Encoding -/

/-- Upper budget guard on `t` ensuring `2^(dwMaxQubits)` is polynomial in `bIn`. -/
def dwGuardT (c_t_g c_t0_g bIn : ℕ) : ℕ :=
  c_t_g * (Nat.log2 (bIn + 2) + 1) + c_t0_g

/-- Accuracy bit-precision parameter `B_acc` from `(c_B, c_B0, N, aZ, bZ)`. -/
def dwParamBAcc (c_B c_B0 N aZ bZ : ℕ) : ℕ :=
  c_B * (Nat.log2 (N + aZ + bZ + 2) + 1) + c_B0

/-- Output denominator exponent `B_denom` from `(c_den, c_den0, N)`. -/
def dwParamBDenom (c_den c_den0 N : ℕ) : ℕ :=
  c_den * (Nat.log2 (N + 2) + 1) + c_den0

/-- A single component-evaluation job passed from Stage 2A to Stage 2B.
    `tag`:
    - `0`: path-wire pair (`aux = multiplicity cnt(d1, d2)`)
    - `1`: link-wire pair (`aux = 0`)
    - `2`: contact-wire pair (`aux = 0`)
    - `3`: isolated center star (`aux = 0`)
    - `4`: connected Möbius subset with sign `+1` (`aux = k_cut + 1 - p`)
    - `5`: connected Möbius subset with sign `-1` (`aux = k_cut + 1 - p`) -/
structure DWJob where
  tag : ℕ
  aux : ℕ
  p : ℕ
  segs : List WireSeg
deriving DecidableEq, Repr

/-- Encode one `WireSeg` into 4 `ℕ` words `[kind, u, v, len]` matching `SegsAt`. -/
def encodeWireSeg : WireSeg → List ℕ
  | .full u v len => [0, u, v, len]
  | .half u len => [1, u, 0, len]

lemma encodeWireSeg_length (seg : WireSeg) : (encodeWireSeg seg).length = 4 := by
  cases seg <;> rfl

/-- Encode one `DWJob` as `[tag, aux, p, segs.length] ++ flat(segs)`. -/
def encodeJob (j : DWJob) : List ℕ :=
  [j.tag, j.aux, j.p, j.segs.length] ++ j.segs.flatMap encodeWireSeg

lemma flatMap_encodeWireSeg_length (segs : List WireSeg) :
    (segs.flatMap encodeWireSeg).length = 4 * segs.length := by
  induction segs with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.flatMap_cons, List.length_append, encodeWireSeg_length, ih, List.length_cons]
    omega

lemma encodeJob_length (j : DWJob) : (encodeJob j).length = 4 + 4 * j.segs.length := by
  unfold encodeJob
  rw [List.length_append, flatMap_encodeWireSeg_length]
  simp

/-- Encode a list of jobs by concatenation. -/
def encodeJobs (jobs : List DWJob) : List ℕ :=
  jobs.flatMap encodeJob

/-- Pure decoder for `k` wire segments starting at `pos` inside flat array `arr`. -/
def decodeSegsAux (arr : List ℕ) : ℕ → ℕ → Option (List WireSeg × ℕ)
  | 0, pos => some ([], pos)
  | k + 1, pos =>
    if pos + 4 ≤ arr.length then
      let kind := arr.getD pos 0
      let u := arr.getD (pos + 1) 0
      let v := arr.getD (pos + 2) 0
      let len := arr.getD (pos + 3) 0
      if kind = 0 then
        match decodeSegsAux arr k (pos + 4) with
        | none => none
        | some (rest, pos') => some (.full u v len :: rest, pos')
      else if kind = 1 ∧ v = 0 then
        match decodeSegsAux arr k (pos + 4) with
        | none => none
        | some (rest, pos') => some (.half u len :: rest, pos')
      else none
    else none

/-- Pure decoder for `n` jobs starting at `pos` inside flat array `arr`. -/
def decodeJobsAux (arr : List ℕ) : ℕ → ℕ → Option (List DWJob × ℕ)
  | 0, pos => some ([], pos)
  | n + 1, pos =>
    if pos + 4 ≤ arr.length then
      let tag := arr.getD pos 0
      let aux := arr.getD (pos + 1) 0
      let p := arr.getD (pos + 2) 0
      let numSegs := arr.getD (pos + 3) 0
      match decodeSegsAux arr numSegs (pos + 4) with
      | none => none
      | some (segs, pos1) =>
        match decodeJobsAux arr n pos1 with
        | none => none
        | some (rest, pos2) => some ({ tag, aux, p, segs } :: rest, pos2)
    else none

private lemma getD_append_mid (a b c : List ℕ) (k : ℕ) (hk : k < b.length) :
    (a ++ b ++ c).getD (a.length + k) 0 = b.getD k 0 := by
  have hlen : a.length + k < (a ++ b ++ c).length := by simp; omega
  rw [List.getD_eq_getElem _ _ hlen, List.getD_eq_getElem _ _ hk]
  have h1 : (a ++ b ++ c)[a.length + k]'hlen = (a ++ b)[a.length + k]'(by simp; omega) :=
    List.getElem_append_left (by simp; omega)
  rw [h1, List.getElem_append_right (by omega)]
  simp

private lemma length_flatMap_le {α β : Type*} (xs : List α) (f : α → List β) (M : ℕ)
    (hf : ∀ x ∈ xs, (f x).length ≤ M) : (xs.flatMap f).length ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hf x List.mem_cons_self
    have h2 := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    have h3 : (rest.length + 1) * M = rest.length * M + M := by ring
    omega

private lemma zDec_zEnc' (z : ℤ) : zDec (zEnc z) = z := by
  unfold zDec zEnc; split_ifs <;> omega

private lemma zEnc_le_of_abs_le {z : ℤ} {b : ℕ} (h : |z| ≤ (b : ℤ)) :
    zEnc z ≤ 2 * b + 1 := by
  have := abs_le.mp h; unfold zEnc; split_ifs <;> omega

lemma decodeSegsAux_exact (segs : List WireSeg) (pre suf : List ℕ) :
    decodeSegsAux (pre ++ segs.flatMap encodeWireSeg ++ suf) segs.length pre.length =
      some (segs, pre.length + 4 * segs.length) := by
  induction segs generalizing pre with
  | nil => simp [decodeSegsAux]
  | cons seg rest ih =>
    have hflat : pre ++ (seg :: rest).flatMap encodeWireSeg ++ suf =
        (pre ++ encodeWireSeg seg) ++ (rest.flatMap encodeWireSeg ++ suf) := by
      simp [List.flatMap_cons, List.append_assoc]
    have hlen_le : pre.length + 4 ≤ (pre ++ (seg :: rest).flatMap encodeWireSeg ++ suf).length := by
      rw [hflat]; simp [encodeWireSeg_length]
    have hget : ∀ (off : ℕ) (hoff : off < 4),
        (pre ++ (seg :: rest).flatMap encodeWireSeg ++ suf).getD (pre.length + off) 0 =
          (encodeWireSeg seg).getD off 0 := fun off hoff => by
      rw [hflat]
      exact getD_append_mid pre (encodeWireSeg seg) (rest.flatMap encodeWireSeg ++ suf) off
        (by rw [encodeWireSeg_length]; exact hoff)
    have h0 := hget 0 (by omega); simp only [add_zero] at h0
    have h1 := hget 1 (by omega)
    have h2 := hget 2 (by omega)
    have h3 := hget 3 (by omega)
    have hih := ih (pre ++ encodeWireSeg seg)
    rw [List.append_assoc, ← hflat, List.length_append, encodeWireSeg_length] at hih
    cases seg with
    | full u v len =>
      simp only [List.length_cons, decodeSegsAux, hlen_le, ↓reduceIte, h0, h1, h2, h3, encodeWireSeg,
        List.getD_cons_zero, List.getD_cons_succ, hih]
      exact congrArg some (Prod.ext rfl (by omega))
    | half u len =>
      simp only [List.length_cons, decodeSegsAux, hlen_le, ↓reduceIte, h0, h1, h2, h3, encodeWireSeg,
        List.getD_cons_zero, List.getD_cons_succ, Nat.one_ne_zero, and_self, hih]
      exact congrArg some (Prod.ext rfl (by omega))

lemma decodeJobsAux_exact (jobs : List DWJob) (pre suf : List ℕ) :
    decodeJobsAux (pre ++ encodeJobs jobs ++ suf) jobs.length pre.length =
      some (jobs, pre.length + (encodeJobs jobs).length) := by
  induction jobs generalizing pre with
  | nil => simp [decodeJobsAux, encodeJobs]
  | cons j rest ih =>
    have hflat : pre ++ encodeJobs (j :: rest) ++ suf =
        (pre ++ [j.tag, j.aux, j.p, j.segs.length]) ++ j.segs.flatMap encodeWireSeg ++ (encodeJobs rest ++ suf) := by
      simp [encodeJobs, encodeJob, List.flatMap_cons, List.append_assoc]
    have hflat2 : pre ++ encodeJobs (j :: rest) ++ suf =
        (pre ++ encodeJob j) ++ encodeJobs rest ++ suf := by
      simp [encodeJobs, List.flatMap_cons, List.append_assoc]
    have hlen_le : pre.length + 4 ≤ (pre ++ encodeJobs (j :: rest) ++ suf).length := by
      rw [hflat2]; simp [encodeJob_length]; omega
    have hget : ∀ (off : ℕ) (hoff : off < 4),
        (pre ++ encodeJobs (j :: rest) ++ suf).getD (pre.length + off) 0 =
          ([j.tag, j.aux, j.p, j.segs.length] : List ℕ).getD off 0 := fun off hoff => by
      have hflat3 : pre ++ encodeJobs (j :: rest) ++ suf =
          (pre ++ [j.tag, j.aux, j.p, j.segs.length]) ++ (j.segs.flatMap encodeWireSeg ++ (encodeJobs rest ++ suf)) := by
        rw [hflat, List.append_assoc]
      rw [hflat3]
      exact getD_append_mid pre [j.tag, j.aux, j.p, j.segs.length] _ off (by simp; exact hoff)
    have h0 := hget 0 (by omega); simp only [add_zero] at h0
    have h1 := hget 1 (by omega)
    have h2 := hget 2 (by omega)
    have h3 := hget 3 (by omega)
    have hsegs := decodeSegsAux_exact j.segs (pre ++ [j.tag, j.aux, j.p, j.segs.length]) (encodeJobs rest ++ suf)
    rw [← hflat, List.length_append] at hsegs
    simp only [List.length_cons, List.length_nil, zero_add] at hsegs
    have hih := ih (pre ++ encodeJob j)
    rw [← hflat2, List.length_append, encodeJob_length] at hih
    simp only [List.length_cons, decodeJobsAux, hlen_le, ↓reduceIte, h0, h1, h2, h3,
      List.getD_cons_zero, List.getD_cons_succ, hsegs]
    have hpos_eq : pre.length + 4 + 4 * j.segs.length = pre.length + (4 + 4 * j.segs.length) := by omega
    rw [hpos_eq, hih]
    refine congrArg some (Prod.ext rfl ?_)
    simp only [encodeJobs, List.flatMap_cons, List.length_append, encodeJob_length]
    omega

/-- Top-level exact decoder for `numJobs` jobs filling `arr` completely. -/
def decodeJobsExact (arr : List ℕ) (numJobs : ℕ) : Option (List DWJob) :=
  match decodeJobsAux arr numJobs 0 with
  | none => none
  | some (jobs, pos) => if pos = arr.length then some jobs else none

lemma decodeJobsExact_encodeJobs (jobs : List DWJob) :
    decodeJobsExact (encodeJobs jobs) jobs.length = some jobs := by
  unfold decodeJobsExact
  have h := decodeJobsAux_exact jobs [] []
  simp only [List.nil_append, List.append_nil, List.length_nil, zero_add] at h
  simp [h]

/-! ## Section 2: Job Validation & Pure Job List Builders -/

/-- Decidable validity predicate for one `DWJob` matching `progEvalSegs_execIn` preconditions. -/
def validSegsBool (p : ℕ) (segs : List WireSeg) : Bool :=
  segs.all fun seg =>
    match seg with
    | .full u v l => decide (u < p ∧ v < p ∧ u ≠ v ∧ 1 ≤ l)
    | .half u l => decide (u < p ∧ 1 ≤ l)

lemma validSegsBool_iff (p : ℕ) (segs : List WireSeg) :
    validSegsBool p segs = true ↔ ValidSegs p segs := by
  unfold validSegsBool ValidSegs
  rw [List.all_eq_true]
  constructor
  · intro h seg hmem
    have hs := h seg hmem
    cases seg <;> simpa using hs
  · intro h seg hmem
    have hs := h seg hmem
    cases seg <;> simpa using hs

/-- Computable syntactic validity predicate for one `DWJob`. -/
def isValidJobBool (L h k_cut bJobs : ℕ) (j : DWJob) : Bool :=
  decide (j.tag ≤ 5 ∧ j.aux ≤ bJobs ∧
    (j.tag = 4 ∨ j.tag = 5 → j.aux ≤ k_cut) ∧
    1 ≤ j.p ∧ j.p ≤ max 2 (k_cut + 1)) &&
  validSegsBool j.p j.segs &&
  decide (segsNumQubits j.p j.segs ≤ dwMaxQubits L h k_cut ∧
    bondsAbsWeight (segsCompBonds j.p j.segs) ≤ dwMaxBondsWt L h k_cut)

/-- Propositional counterpart of `isValidJobBool`. -/
def ValidJob (L h k_cut bJobs : ℕ) (j : DWJob) : Prop :=
  j.tag ≤ 5 ∧ j.aux ≤ bJobs ∧ (j.tag = 4 ∨ j.tag = 5 → j.aux ≤ k_cut) ∧
  1 ≤ j.p ∧ j.p ≤ max 2 (k_cut + 1) ∧
  ValidSegs j.p j.segs ∧
  segsNumQubits j.p j.segs ≤ dwMaxQubits L h k_cut ∧
  bondsAbsWeight (segsCompBonds j.p j.segs) ≤ dwMaxBondsWt L h k_cut

lemma isValidJobBool_iff (L h k_cut bJobs : ℕ) (j : DWJob) :
    isValidJobBool L h k_cut bJobs j = true ↔ ValidJob L h k_cut bJobs j := by
  unfold isValidJobBool ValidJob
  simp only [Bool.and_eq_true, decide_eq_true_eq, validSegsBool_iff]
  tauto

/-- Count path edges (`kind = 0`) whose endpoint degrees are `(d1, d2)`. -/
def pathDegCount (edges : List (ℕ × ℕ × ℕ)) (d1 d2 : ℕ) : ℕ :=
  (edges.filter fun e => decide (e.2.2 = 0 ∧ centerDeg edges e.1 = d1 ∧ centerDeg edges e.2.1 = d2)).length

/-- All 9 path-pair jobs `(d1, d2) ∈ {1, 2, 3} × {1, 2, 3}`, plus link-pair and contact-pair jobs. -/
def dwPairJobs (L h : ℕ) (edges : List (ℕ × ℕ × ℕ)) : List DWJob :=
  let halfLen := L / 2
  let pathJobs := ([1, 2, 3] : List ℕ).flatMap fun d1 =>
    ([1, 2, 3] : List ℕ).map fun d2 =>
      { tag := 0, aux := pathDegCount edges d1 d2, p := 2,
        segs := pairSegs (L + 1) d1 d2 halfLen }
  pathJobs ++ [
    { tag := 1, aux := 0, p := 2, segs := pairSegs (L + 2 * h) 2 2 halfLen },
    { tag := 2, aux := 0, p := 2, segs := pairSegs (L + 3 * h) 3 3 halfLen }
  ]

/-- All `N` isolated center star jobs (`v = 0 .. N - 1`). -/
def dwStarJobs (N : ℕ) (lenEdges : List (ℕ × ℕ × ℕ)) : List DWJob :=
  (List.range N).map fun v =>
    { tag := 3, aux := 0, p := 1, segs := subsetSegs lenEdges [v] [] }

/-- All connected Möbius subset jobs (`S ∈ enumConnectedSubsets lenEdges k_cut`, `mask < 2^S.length`). -/
def dwMobiusJobs (k_cut : ℕ) (lenEdges : List (ℕ × ℕ × ℕ)) : List DWJob :=
  (enumConnectedSubsets lenEdges k_cut).flatMap fun S =>
    let verts := subsetVerts lenEdges S
    let p := verts.length
    (List.range (2 ^ S.length)).map fun mask =>
      let T := subseqByMask S mask
      let tag := if (S.length - T.length) % 2 = 0 then 4 else 5
      { tag, aux := k_cut + 1 - p, p, segs := subsetSegs lenEdges verts T }

/-- Complete flat list of evaluation jobs for a network. -/
def dwAllJobs (N L h k_cut : ℕ) (edges : List (ℕ × ℕ × ℕ)) : List DWJob :=
  let lenEdges := attachWireLens L h edges
  dwPairJobs L h edges ++ dwStarJobs N lenEdges ++ dwMobiusJobs k_cut lenEdges

/-! ## Section 3: Stage 2A & Stage 2B Pure Specifications and Fold Equivalence -/

/-- Pure payload emitted by Stage 2A (`DWEvalJobsRAM`) and consumed by Stage 2B (`DWEvalRunRAM`). -/
def packDWJobsPayload (bIn nS q t h aZ bZ N numPts : ℕ)
    (jobs : List DWJob) (ptsFlat : List ℕ) : List ℕ :=
  let jobsFlat := encodeJobs jobs
  [bIn, nS, q, t, h, aZ, bZ, N, numPts, jobs.length, jobsFlat.length] ++ jobsFlat ++ ptsFlat

/-- Stage 2A pure specification `(bIn, xs) ↦ Option (bJobs, payloadJobs)`. -/
def dwJobsStageRaw (c_t_g c_t0_g k_cut : ℕ) (bIn : ℕ) (xs : List ℕ) : Option (ℕ × List ℕ) :=
  if 9 ≤ xs.length then
    let nS := xs.getD 0 0
    let q := xs.getD 1 0
    let t := xs.getD 2 0
    let h := xs.getD 3 0
    let aZ := xs.getD 4 0
    let bZ := xs.getD 5 0
    let N := xs.getD 6 0
    let numEdges := xs.getD 7 0
    let numPts := xs.getD 8 0
    if xs.length = 9 + 3 * numEdges + 2 * numPts ∧
        1 ≤ nS ∧ 1 ≤ q ∧ 12 ≤ t ∧ 3 * h ≤ t ∧
        N = nS * tileSize q ∧
        N ≤ bIn ∧ numEdges ≤ 3 * N ∧ numPts ≤ bIn ∧ aZ ≤ bIn ∧ bZ ≤ bIn ∧
        t ≤ dwGuardT c_t_g c_t0_g bIn then
      let edges : List (ℕ × ℕ × ℕ) := (List.range numEdges).map fun i =>
        (xs.getD (9 + 3 * i) 0, xs.getD (9 + 3 * i + 1) 0, xs.getD (9 + 3 * i + 2) 0)
      let okEdges := edges.all fun e => decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)
      let okDegs := (List.range N).all fun v => decide (centerDeg edges v ≤ 3)
      let okPts := (List.range (2 * numPts)).all fun j =>
        decide (xs.getD (9 + 3 * numEdges + j) 0 ≤ 2 * bIn + 1)
      if okEdges && okDegs && okPts then
        let L := 8 * t + 2
        let jobs := dwAllJobs N L h k_cut edges
        let ptsFlat := xs.drop (9 + 3 * numEdges)
        let payload := packDWJobsPayload bIn nS q t h aZ bZ N numPts jobs ptsFlat
        let bOut := max bIn (max (3 * bIn + k_cut) (payload.length + 1))
        some (bOut, payload)
      else none
    else none
  else none

/-- Accumulator `(Fsum_num, linkDiff, contactDiff, Z0_num)` updated by one job `j`. -/
def stepJobAcc (sc : DWSpectralSchedule) (k_cut : ℕ)
    (acc : ℤ × ℤ × ℤ × ℤ) (j : DWJob) : ℤ × ℤ × ℤ × ℤ :=
  let r := evalSegsWith sc j.p j.segs
  if j.tag = 0 then
    let diff := r.2 - 4 * (2 : ℤ) ^ sc.L_prec * r.1
    (acc.1 + (j.aux : ℤ) * diff, acc.2.1, acc.2.2.1, acc.2.2.2)
  else if j.tag = 1 then
    let diff := r.2 - 4 * (2 : ℤ) ^ sc.L_prec * r.1
    (acc.1, diff, acc.2.2.1, acc.2.2.2)
  else if j.tag = 2 then
    let diff := r.2 - 4 * (2 : ℤ) ^ sc.L_prec * r.1
    (acc.1, acc.2.1, diff, acc.2.2.2)
  else if j.tag = 3 then
    let M_v := segsTotalDiamonds j.segs
    let contrib := r.2 * (2 : ℤ) ^ k_cut + 100 * (M_v : ℤ) * (2 : ℤ) ^ (2 * sc.L_prec + k_cut + 1)
    (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + contrib)
  else if j.tag = 4 then
    (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + r.2 * (2 : ℤ) ^ j.aux)
  else
    (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 - r.2 * (2 : ℤ) ^ j.aux)

/-- Fold `stepJobAcc` over a list of jobs starting from `(0, 0, 0, 0)`. -/
def evalJobsFold (sc : DWSpectralSchedule) (k_cut : ℕ) (jobs : List DWJob) : ℤ × ℤ × ℤ × ℤ :=
  jobs.foldl (stepJobAcc sc k_cut) (0, 0, 0, 0)

/-- Stage 2B pure specification `(bJobs, xs) ↦ Option (bFinal, payloadStage3)`. -/
def dwRunStageRaw (c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv : ℕ)
    (bJobs : ℕ) (xs : List ℕ) : Option (ℕ × List ℕ) :=
  if 11 ≤ xs.length then
    let bIn := xs.getD 0 0
    let nS := xs.getD 1 0
    let q := xs.getD 2 0
    let t := xs.getD 3 0
    let h := xs.getD 4 0
    let aZ := xs.getD 5 0
    let bZ := xs.getD 6 0
    let N := xs.getD 7 0
    let numPts := xs.getD 8 0
    let numJobs := xs.getD 9 0
    let jobsWordsLen := xs.getD 10 0
    if xs.length = 11 + jobsWordsLen + 2 * numPts ∧
        1 ≤ g_inv ∧ bIn ≤ bJobs ∧
        1 ≤ nS ∧ 1 ≤ q ∧ 12 ≤ t ∧ 3 * h ≤ t ∧
        N = nS * tileSize q ∧
        N ≤ bIn ∧ numPts ≤ bIn ∧ aZ ≤ bIn ∧ bZ ≤ bIn ∧
        t ≤ dwGuardT c_t_g c_t0_g bIn then
      let okPts := (List.range (2 * numPts)).all fun j =>
        decide (xs.getD (11 + jobsWordsLen + j) 0 ≤ 2 * bIn + 1)
      let jobsArr := (xs.drop 11).take jobsWordsLen
      let L := 8 * t + 2
      match decodeJobsExact jobsArr numJobs with
      | none => none
      | some jobs =>
        if okPts && jobs.all (isValidJobBool L h k_cut bJobs) then
          let B_acc := dwParamBAcc c_B c_B0 N aZ bZ
          let B_denom := dwParamBDenom c_den c_den0 N
          let sc := dwSchedule L h k_cut B_acc g_inv
          let acc := evalJobsFold sc k_cut jobs
          let Fsum_num := acc.1
          let linkDiff := acc.2.1
          let contactDiff := acc.2.2.1
          let Z0_num := acc.2.2.2
          let s := 6 * q - 5
          let α := zDec aZ
          let β := zDec bZ
          let D_tot : ℕ := 108 * s * s * 2 ^ (2 * sc.L_prec + k_cut + 2)
          let N_z0 : ℤ := 216 * (s : ℤ) * (s : ℤ) * Z0_num
          let N_F : ℤ := 27 * (s : ℤ) * (s : ℤ) * (2 : ℤ) ^ (k_cut + 2) * Fsum_num
          let N_J : ℤ := 9 * (s : ℤ) * ((s : ℤ) + 2) * (nS : ℤ) * (2 : ℤ) ^ (k_cut + 2) * linkDiff
          let N_Lam : ℤ := ((s : ℤ) + 2) * ((s : ℤ) + 2) * (2 : ℤ) ^ (k_cut + 2) * contactDiff
          let N_z' : ℤ := N_z0 - N_F - N_J
          let N_a : ℤ := N_z' + N_Lam * (α + 1)
          let N_b : ℤ := N_z' + N_Lam * (β - 1)
          let denom : ℕ := 2 ^ B_denom
          let q_a : ℤ := Int.tdiv (N_a * (denom : ℤ)) (D_tot : ℤ)
          let q_b : ℤ := Int.tdiv (N_b * (denom : ℤ)) (D_tot : ℤ)
          let aSM := intToSignMag q_a
          let bSM := intToSignMag q_b
          let bFinal := max bIn (max denom (max aSM.2 (max bSM.2 (numPts + 1))))
          let ptsFlat := xs.drop (11 + jobsWordsLen)
          let outPayload :=
            [if aSM.1 then 1 else 0, aSM.2, if bSM.1 then 1 else 0, bSM.2, denom, numPts] ++ ptsFlat
          some (bFinal, outPayload)
        else none
    else none
  else none

/-! ## Section 4: Job Validity, Fold Equivalence & Size Bounds -/

private lemma centerDeg_pos_of_mem {edges : List (ℕ × ℕ × ℕ)} {e : ℕ × ℕ × ℕ}
    (he : e ∈ edges) : 1 ≤ centerDeg edges e.1 ∧ 1 ≤ centerDeg edges e.2.1 := by
  have hmem : ∀ v, (e.1 = v ∨ e.2.1 = v) → 1 ≤ centerDeg edges v := fun v hv => by
    unfold centerDeg
    have h1 : e ∈ edges.filter (fun x => decide (x.1 = v ∨ x.2.1 = v)) :=
      List.mem_filter.mpr ⟨he, decide_eq_true hv⟩
    exact List.length_pos_of_mem h1
  exact ⟨hmem e.1 (Or.inl rfl), hmem e.2.1 (Or.inr rfl)⟩

/-- Exact degree-bucket summation identity for path wires (`1 ≤ d1, d2 ≤ 3`). -/
lemma pathDiff_sum_eq_degBuckets (edges : List (ℕ × ℕ × ℕ)) (f : ℕ → ℕ → ℤ)
    (hdeg : ∀ e ∈ edges, centerDeg edges e.1 ≤ 3 ∧ centerDeg edges e.2.1 ≤ 3) :
    ((edges.filter fun e => e.2.2 == 0).map fun e =>
      f (centerDeg edges e.1) (centerDeg edges e.2.1)).sum =
    (([1, 2, 3] : List ℕ).flatMap fun d1 =>
      ([1, 2, 3] : List ℕ).map fun d2 =>
        (pathDegCount edges d1 d2 : ℤ) * f d1 d2).sum := by
  have hgen : ∀ (l : List (ℕ × ℕ × ℕ)),
      (∀ e ∈ l, 1 ≤ centerDeg edges e.1 ∧ centerDeg edges e.1 ≤ 3 ∧
        1 ≤ centerDeg edges e.2.1 ∧ centerDeg edges e.2.1 ≤ 3) →
      ((l.filter fun e => e.2.2 == 0).map fun e =>
        f (centerDeg edges e.1) (centerDeg edges e.2.1)).sum =
      (([1, 2, 3] : List ℕ).flatMap fun d1 =>
        ([1, 2, 3] : List ℕ).map fun d2 =>
          ((l.filter fun e => decide (e.2.2 = 0 ∧ centerDeg edges e.1 = d1 ∧
            centerDeg edges e.2.1 = d2)).length : ℤ) * f d1 d2).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons e rest ih =>
      intro hl
      have he := hl e List.mem_cons_self
      have hrest := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      simp only [List.filter_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at hrest ⊢
      by_cases hk : e.2.2 = 0
      · have hbeq : (e.2.2 == 0) = true := beq_iff_eq.mpr hk
        simp only [hbeq, ↓reduceIte, List.map_cons, List.sum_cons, hrest]
        rcases (show centerDeg edges e.1 = 1 ∨ centerDeg edges e.1 = 2 ∨ centerDeg edges e.1 = 3 by omega) with h1 | h1 | h1 <;>
        rcases (show centerDeg edges e.2.1 = 1 ∨ centerDeg edges e.2.1 = 2 ∨ centerDeg edges e.2.1 = 3 by omega) with h2 | h2 | h2 <;>
        (simp only [hk, h1, h2, and_self, decide_true, decide_false,
          show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide, show (2 : ℕ) ≠ 1 by decide,
          show (2 : ℕ) ≠ 3 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
          and_false, false_and, ↓reduceIte, Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one]; ring)
      · have hbeq : (e.2.2 == 0) = false := beq_false_of_ne hk
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hrest, hk, false_and, decide_false]
  exact hgen edges fun e he => by
    have h1 := centerDeg_pos_of_mem he
    have h2 := hdeg e he
    omega

/-- Exact agreement of `evalJobsFold sc k_cut (dwAllJobs N L h k_cut edges)` with `dwEvalNet`! -/
theorem evalJobsFold_dwAllJobs (nS q t h k_cut B_acc g_inv B_denom : ℕ) (α β : ℤ)
    (edges : List (ℕ × ℕ × ℕ))
    (hdeg : ∀ e ∈ edges, centerDeg edges e.1 ≤ 3 ∧ centerDeg edges e.2.1 ≤ 3) :
    let N := nS * tileSize q
    let L := 8 * t + 2
    let sc := dwSchedule L h k_cut B_acc g_inv
    let out := dwEvalNet nS q t h α β edges k_cut B_acc g_inv B_denom
    evalJobsFold sc k_cut (dwAllJobs N L h k_cut edges) =
      (out.Fsum_num, out.linkDiff, out.contactDiff, out.Z0_num) := by
  intro N L sc out
  set lenEdges := attachWireLens L h edges
  unfold evalJobsFold dwAllJobs
  rw [List.foldl_append, List.foldl_append]
  -- Part 1: Pair jobs (`9` path pairs + link pair + contact pair)
  have hpair : (dwPairJobs L h edges).foldl (stepJobAcc sc k_cut) (0, 0, 0, 0) =
      (out.Fsum_num, out.linkDiff, out.contactDiff, 0) := by
    unfold dwPairJobs
    rw [List.foldl_append]
    have hfold_tag0 : ∀ (js : List DWJob) (acc : ℤ × ℤ × ℤ × ℤ),
        (∀ j ∈ js, j.tag = 0) →
        js.foldl (stepJobAcc sc k_cut) acc =
          (acc.1 + (js.map fun j => (j.aux : ℤ) *
            ((evalSegsWith sc j.p j.segs).2 - 4 * (2 : ℤ) ^ sc.L_prec * (evalSegsWith sc j.p j.segs).1)).sum,
           acc.2.1, acc.2.2.1, acc.2.2.2) := by
      intro js
      induction js with
      | nil => intro acc _; simp
      | cons j rest ih =>
        intro acc hjs
        have hj0 := hjs j List.mem_cons_self
        simp only [List.foldl_cons, stepJobAcc, hj0, ↓reduceIte]
        rw [ih _ (fun x hx => hjs x (List.mem_cons_of_mem _ hx))]
        simp only [List.map_cons, List.sum_cons]
        refine Prod.ext (by simp; ring) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
    have hpath_tag0 : ∀ j ∈ (([1, 2, 3] : List ℕ).flatMap fun d1 =>
        ([1, 2, 3] : List ℕ).map fun d2 =>
          ({ tag := 0, aux := pathDegCount edges d1 d2, p := 2,
             segs := pairSegs (L + 1) d1 d2 (L / 2) } : DWJob)), j.tag = 0 := by
      intro j hj
      rw [List.mem_flatMap] at hj; rcases hj with ⟨d1, _, hj⟩
      rw [List.mem_map] at hj; rcases hj with ⟨d2, _, rfl⟩; rfl
    rw [hfold_tag0 _ (0, 0, 0, 0) hpath_tag0]
    simp only [zero_add, List.map_flatMap, List.map_map, Function.comp_def]
    have hF_eq : (([1, 2, 3] : List ℕ).flatMap fun d1 =>
        ([1, 2, 3] : List ℕ).map fun d2 =>
          (pathDegCount edges d1 d2 : ℤ) *
            ((evalSegsWith sc 2 (pairSegs (L + 1) d1 d2 (L / 2))).2 -
              4 * (2 : ℤ) ^ sc.L_prec * (evalSegsWith sc 2 (pairSegs (L + 1) d1 d2 (L / 2))).1)).sum =
        out.Fsum_num := by
      dsimp only [out, dwEvalNet, pairRawDiff]
      exact (pathDiff_sum_eq_degBuckets edges
        (fun d1 d2 => (evalSegsWith sc 2 (pairSegs (L + 1) d1 d2 (L / 2))).2 -
          4 * (2 : ℤ) ^ sc.L_prec * (evalSegsWith sc 2 (pairSegs (L + 1) d1 d2 (L / 2))).1) hdeg).symm
    rw [hF_eq]
    simp only [List.foldl_cons, List.foldl_nil, stepJobAcc]
    rfl
  rw [hpair]
  -- Part 2: Star jobs
  have hstar : ∀ (vs : List ℕ) (acc : ℤ × ℤ × ℤ × ℤ),
      (vs.map fun v => ({ tag := 3, aux := 0, p := 1, segs := subsetSegs lenEdges [v] [] } : DWJob)).foldl
        (stepJobAcc sc k_cut) acc =
      (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + (vs.map (starScaled sc k_cut lenEdges)).sum) := by
    intro vs
    induction vs with
    | nil => intro acc; simp
    | cons v rest ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, stepJobAcc,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
      rw [ih]
      simp only [List.sum_cons, starScaled]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
      ring
  unfold dwStarJobs
  rw [hstar (List.range N) (out.Fsum_num, out.linkDiff, out.contactDiff, 0)]
  simp only [zero_add]
  -- Part 3: Mobius jobs
  have hmob_one : ∀ (S : List ℕ) (ms : List ℕ) (acc : ℤ × ℤ × ℤ × ℤ),
      let verts := subsetVerts lenEdges S
      let p := verts.length
      (ms.map fun mask =>
        let T := subseqByMask S mask
        let tag := if (S.length - T.length) % 2 = 0 then 4 else 5
        ({ tag, aux := k_cut + 1 - p, p, segs := subsetSegs lenEdges verts T } : DWJob)).foldl
        (stepJobAcc sc k_cut) acc =
      (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + (ms.map fun mask =>
        let T := subseqByMask S mask
        let sign : ℤ := if (S.length - T.length) % 2 = 0 then 1 else -1
        let r := evalSegsWith sc p (subsetSegs lenEdges verts T)
        sign * r.2 * (2 : ℤ) ^ (k_cut + 1 - p)).sum) := by
    intro S ms
    induction ms with
    | nil => intro acc; simp
    | cons mask rest ih =>
      intro acc
      dsimp only
      simp only [List.map_cons, List.foldl_cons, List.sum_cons]
      rw [ih]
      by_cases hpar : (S.length - (subseqByMask S mask).length) % 2 = 0 <;>
        (simp only [hpar, ↓reduceIte, stepJobAcc]; refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp; ring))))
  have hmob_all : ∀ (Ss : List (List ℕ)) (acc : ℤ × ℤ × ℤ × ℤ),
      (Ss.flatMap fun S =>
        let verts := subsetVerts lenEdges S
        let p := verts.length
        (List.range (2 ^ S.length)).map fun mask =>
          let T := subseqByMask S mask
          let tag := if (S.length - T.length) % 2 = 0 then 4 else 5
          ({ tag, aux := k_cut + 1 - p, p, segs := subsetSegs lenEdges verts T } : DWJob)).foldl
        (stepJobAcc sc k_cut) acc =
      (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2 + (Ss.map (mobiusSubsetScaled sc k_cut lenEdges)).sum) := by
    intro Ss
    induction Ss with
    | nil => intro acc; simp
    | cons S rest ih =>
      intro acc
      simp only [List.flatMap_cons, List.foldl_append, List.map_cons, List.sum_cons]
      rw [hmob_one S (List.range (2 ^ S.length)) acc, ih]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
      dsimp only [mobiusSubsetScaled]; ring
  unfold dwMobiusJobs
  rw [hmob_all (enumConnectedSubsets lenEdges k_cut)]
  rfl

/-- Unconditional job validity for every job produced by `dwAllJobs`. -/
theorem dwAllJobs_valid {N L h k_cut bJobs : ℕ} {edges : List (ℕ × ℕ × ℕ)}
    (hL : 4 ≤ L) (hb : edges.length ≤ bJobs) (hkb : k_cut ≤ bJobs)
    (he_ne : ∀ e ∈ edges, e.1 ≠ e.2.1)
    (hdeg : ∀ v : ℕ, centerDeg edges v ≤ 3) :
    ∀ j ∈ dwAllJobs N L h k_cut edges, ValidJob L h k_cut bJobs j := by
  set lenEdges := attachWireLens L h edges
  have hlen_ne : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 := by
    intro e he
    dsimp only [lenEdges] at he; unfold attachWireLens at he; rw [List.mem_map] at he
    rcases he with ⟨e0, he0, rfl⟩
    exact he_ne e0 he0
  have hlen_bounds : ∀ e ∈ lenEdges, 2 ≤ e.2.2 ∧ e.2.2 ≤ L + 3 * h + 1 := by
    intro e he
    dsimp only [lenEdges] at he; unfold attachWireLens at he; rw [List.mem_map] at he
    rcases he with ⟨e0, _, rfl⟩
    exact wireLenOfKind_bounds L h e0.2.2 (by omega)
  have hlen_deg : ∀ v : ℕ, (lenEdges.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length ≤ 3 := by
    intro v
    have heq : (lenEdges.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length = centerDeg edges v := by
      dsimp only [lenEdges]; unfold centerDeg attachWireLens
      rw [List.filter_map, List.length_map]; rfl
    rw [heq]; exact hdeg v
  have hpair_ok : ∀ (tag aux m d1 d2 : ℕ), tag ≤ 2 → aux ≤ bJobs →
      2 ≤ m → m ≤ L + 3 * h + 1 → 1 ≤ d1 → d1 ≤ 3 → 1 ≤ d2 → d2 ≤ 3 →
      ValidJob L h k_cut bJobs { tag, aux, p := 2, segs := pairSegs m d1 d2 (L / 2) } := by
    intro tag aux m d1 d2 htag haux hm1 hm2 _ hd1b _ hd2b
    have hvs : ValidSegs 2 (pairSegs m d1 d2 (L / 2)) :=
      pairSegs_valid (by omega) (by omega)
    have hcnt := pairSegs_counts (L := L) (h := h) (k_cut := k_cut) hm2 hd1b hd2b rfl
    exact ⟨by dsimp only; omega, haux, fun h => by dsimp only at h; omega, by dsimp only; omega,
      le_max_left _ _, hvs, hcnt.2.2.1, hcnt.2.2.2⟩
  intro j hj
  unfold dwAllJobs at hj
  simp only [List.mem_append] at hj
  rcases hj with (hj | hj) | hj
  · -- Pair job
    unfold dwPairJobs at hj
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with hj | rfl | rfl
    · rw [List.mem_flatMap] at hj; rcases hj with ⟨d1, hd1, hj⟩
      rw [List.mem_map] at hj; rcases hj with ⟨d2, hd2, rfl⟩
      have hd1b : 1 ≤ d1 ∧ d1 ≤ 3 := by simp at hd1; omega
      have hd2b : 1 ≤ d2 ∧ d2 ≤ 3 := by simp at hd2; omega
      have hcnt_le : pathDegCount edges d1 d2 ≤ bJobs :=
        le_trans (List.length_filter_le _ _) hb
      exact hpair_ok 0 _ (L + 1) d1 d2 (by omega) hcnt_le (by omega) (by omega) hd1b.1 hd1b.2 hd2b.1 hd2b.2
    · exact hpair_ok 1 0 (L + 2 * h) 2 2 (by omega) (Nat.zero_le _) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    · exact hpair_ok 2 0 (L + 3 * h) 3 3 (by omega) (Nat.zero_le _) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
  · -- Star job
    unfold dwStarJobs at hj
    rw [List.mem_map] at hj; rcases hj with ⟨v, _, rfl⟩
    have hvs : ValidSegs 1 (subsetSegs lenEdges [v] []) :=
      subsetSegs_valid fun e he => ⟨hlen_ne e he, (hlen_bounds e he).1⟩
    have hcnt := subsetSegs_counts (L := L) (h := h) (k_cut := k_cut) (verts := [v]) (T := [])
      (by simp) (by simp) hlen_deg hlen_ne (fun e he => (hlen_bounds e he).2)
    exact ⟨by dsimp only; omega, Nat.zero_le _, fun h => by dsimp only at h; omega, le_rfl,
      le_trans (by decide : 1 ≤ 2) (le_max_left _ _), hvs, hcnt.2.2.1, hcnt.2.2.2⟩
  · -- Mobius job
    unfold dwMobiusJobs at hj
    rw [List.mem_flatMap] at hj; rcases hj with ⟨S, hS, hj⟩
    rw [List.mem_map] at hj; rcases hj with ⟨mask, _, rfl⟩
    set verts := subsetVerts lenEdges S
    set T := subseqByMask S mask
    obtain ⟨hneS, _, hverts_nd, hp_le, _⟩ := enumConnectedSubsets_verts_spec hS
    have hp_pos : 1 ≤ verts.length := by
      obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil S hneS
      have hv_mem : (lenEdges.getD e0 (0, 0, 0)).1 ∈ verts := by
        dsimp only [verts, subsetVerts]
        rw [List.mem_dedup, List.mem_flatMap]
        exact ⟨e0, he0, by simp⟩
      exact List.length_pos_of_mem hv_mem
    have hvs : ValidSegs verts.length (subsetSegs lenEdges verts T) :=
      subsetSegs_valid fun e he => ⟨hlen_ne e he, (hlen_bounds e he).1⟩
    have hcnt := subsetSegs_counts (verts := verts) (T := T) (L := L) (h := h) (k_cut := k_cut)
      hverts_nd hp_le hlen_deg hlen_ne (fun e he => (hlen_bounds e he).2)
    have htag_le : (if (S.length - T.length) % 2 = 0 then 4 else 5) ≤ 5 := by split_ifs <;> omega
    have haux_le : k_cut + 1 - verts.length ≤ k_cut := by omega
    exact ⟨htag_le, le_trans haux_le hkb, fun _ => haux_le, hp_pos,
      le_trans hp_le (le_max_right _ _), hvs, hcnt.2.2.1, hcnt.2.2.2⟩

/-- Explicit polynomial upper bound on `(dwAllJobs ...).length` and `(encodeJobs (dwAllJobs ...)).length`. -/
theorem dwAllJobs_size_bounds (N L h k_cut : ℕ) (edges : List (ℕ × ℕ × ℕ))
    (hL : 4 ≤ L)
    (he_ne : ∀ e ∈ edges, e.1 ≠ e.2.1)
    (hdeg : ∀ v : ℕ, centerDeg edges v ≤ 3) :
    let lenEdges := attachWireLens L h edges
    let jobs := dwAllJobs N L h k_cut edges
    let C_sub := k_cut * (6 * (k_cut + 1)) ^ k_cut
    (enumConnectedSubsets lenEdges k_cut).length ≤ edges.length * C_sub ∧
    jobs.length ≤ 11 + N + edges.length * C_sub * 2 ^ k_cut ∧
    (encodeJobs jobs).length ≤
      (4 + 4 * max 5 (3 * (k_cut + 1))) * (11 + N + edges.length * C_sub * 2 ^ k_cut) := by
  intro lenEdges jobs C_sub
  have hlen_ne : ∀ e ∈ lenEdges, e.1 ≠ e.2.1 := by
    intro e he; dsimp only [lenEdges] at he; unfold attachWireLens at he; rw [List.mem_map] at he
    rcases he with ⟨e0, he0, rfl⟩; exact he_ne e0 he0
  have hlen_hi : ∀ e ∈ lenEdges, e.2.2 ≤ L + 3 * h + 1 := by
    intro e he; dsimp only [lenEdges] at he; unfold attachWireLens at he; rw [List.mem_map] at he
    rcases he with ⟨e0, _, rfl⟩; exact (wireLenOfKind_bounds L h e0.2.2 (by omega)).2
  have hlen_deg : ∀ v : ℕ, (lenEdges.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length ≤ 3 := by
    intro v
    have heq : (lenEdges.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length = centerDeg edges v := by
      dsimp only [lenEdges]; unfold centerDeg attachWireLens
      rw [List.filter_map, List.length_map]; rfl
    rw [heq]; exact hdeg v
  have hlen_deg_range : ∀ v : ℕ, ((List.range lenEdges.length).filter fun eIdx =>
      let e := lenEdges.getD eIdx (0, 0, 0); decide (e.1 = v ∨ e.2.1 = v)).length ≤ 3 := by
    intro v
    have h1 : ((List.range lenEdges.length).filter fun eIdx =>
        let e := lenEdges.getD eIdx (0, 0, 0); decide (e.1 = v ∨ e.2.1 = v)).length =
        (lenEdges.filter fun e => decide (e.1 = v ∨ e.2.1 = v)).length := by
      have hmap : lenEdges = (List.range lenEdges.length).map (fun i => lenEdges.getD i (0, 0, 0)) := by
        apply List.ext_getElem (by simp)
        intro i hi1 _
        simp only [List.getElem_map, List.getElem_range]
        exact (List.getD_eq_getElem lenEdges (0, 0, 0) hi1).symm
      conv_rhs => rw [hmap]; rw [List.filter_map, List.length_map]
      rfl
    rw [h1]; exact hlen_deg v
  have henum_root : ∀ root, (enumConnectedAtRoot lenEdges k_cut root).length ≤ C_sub := fun root => by
    unfold enumConnectedAtRoot
    have h1 := length_flatMap_le (List.range k_cut) (connLayerAtRoot lenEdges root) ((6 * (k_cut + 1)) ^ k_cut)
      fun r hr => by
        have hrk : r < k_cut := List.mem_range.mp hr
        calc (connLayerAtRoot lenEdges root r).length
            ≤ (6 * (r + 1)) ^ r := connLayerAtRoot_length_le lenEdges root hlen_deg_range r
          _ ≤ (6 * (k_cut + 1)) ^ r := Nat.pow_le_pow_left (by omega) r
          _ ≤ (6 * (k_cut + 1)) ^ k_cut := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [List.length_range, C_sub] using h1
  have henum_le : (enumConnectedSubsets lenEdges k_cut).length ≤ edges.length * C_sub := by
    unfold enumConnectedSubsets
    have h1 := length_flatMap_le (List.range lenEdges.length) (enumConnectedAtRoot lenEdges k_cut) C_sub
      (fun r _ => henum_root r)
    simpa [List.length_range, lenEdges, attachWireLens_length] using h1
  have hmob_len : (dwMobiusJobs k_cut lenEdges).length ≤ edges.length * C_sub * 2 ^ k_cut := by
    unfold dwMobiusJobs
    have h1 := length_flatMap_le (enumConnectedSubsets lenEdges k_cut)
      (fun S =>
        let verts := subsetVerts lenEdges S
        let p := verts.length
        (List.range (2 ^ S.length)).map fun mask =>
          let T := subseqByMask S mask
          let tag := if (S.length - T.length) % 2 = 0 then 4 else 5
          ({ tag, aux := k_cut + 1 - p, p, segs := subsetSegs lenEdges verts T } : DWJob))
      (2 ^ k_cut) fun S hS => by
      have hSlen : S.length ≤ k_cut := (enumConnectedSubsets_verts_spec hS).2.1
      change ((List.range (2 ^ S.length)).map _).length ≤ _
      rw [List.length_map, List.length_range]
      exact Nat.pow_le_pow_right (by omega) hSlen
    exact le_trans h1 (Nat.mul_le_mul_right _ henum_le)
  have hpair_len : (dwPairJobs L h edges).length = 11 := by
    simp [dwPairJobs]
  have hstar_len : (dwStarJobs N lenEdges).length = N := by
    simp [dwStarJobs]
  have hjobs_len : jobs.length ≤ 11 + N + edges.length * C_sub * 2 ^ k_cut := by
    change (dwPairJobs L h edges ++ dwStarJobs N lenEdges ++ dwMobiusJobs k_cut lenEdges).length ≤ _
    rw [List.length_append, List.length_append, hpair_len, hstar_len]
    omega
  have hseg_bound : ∀ j ∈ jobs, j.segs.length ≤ max 5 (3 * (k_cut + 1)) := by
    intro j hj
    dsimp only [jobs, dwAllJobs] at hj
    simp only [List.mem_append] at hj
    rcases hj with (hj | hj) | hj
    · unfold dwPairJobs at hj
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with hj | rfl | rfl
      · rw [List.mem_flatMap] at hj; rcases hj with ⟨d1, hd1, hj⟩
        rw [List.mem_map] at hj; rcases hj with ⟨d2, hd2, rfl⟩
        have hd1b : d1 ≤ 3 := by simp at hd1; omega
        have hd2b : d2 ≤ 3 := by simp at hd2; omega
        have hc := (pairSegs_counts (m := L + 1) (d1 := d1) (d2 := d2) (halfLen := L / 2)
          (L := L) (h := h) (k_cut := k_cut) (by omega) hd1b hd2b rfl).1
        exact le_trans hc (le_max_left _ _)
      · have hc := (pairSegs_counts (m := L + 2 * h) (d1 := 2) (d2 := 2) (halfLen := L / 2)
          (L := L) (h := h) (k_cut := k_cut) (by omega) (by omega) (by omega) rfl).1
        exact le_trans hc (le_max_left _ _)
      · have hc := (pairSegs_counts (m := L + 3 * h) (d1 := 3) (d2 := 3) (halfLen := L / 2)
          (L := L) (h := h) (k_cut := k_cut) (by omega) (by omega) (by omega) rfl).1
        exact le_trans hc (le_max_left _ _)
    · unfold dwStarJobs at hj
      rw [List.mem_map] at hj; rcases hj with ⟨v, _, rfl⟩
      have hc := (subsetSegs_counts (L := L) (h := h) (k_cut := k_cut) (verts := [v]) (T := [])
        (by simp) (by simp) hlen_deg hlen_ne hlen_hi).1
      simp only [List.length_singleton] at hc
      exact le_trans (by omega : (subsetSegs lenEdges [v] []).length ≤ 5) (le_max_left _ _)
    · unfold dwMobiusJobs at hj
      rw [List.mem_flatMap] at hj; rcases hj with ⟨S, hS, hj⟩
      rw [List.mem_map] at hj; rcases hj with ⟨mask, _, rfl⟩
      obtain ⟨_, _, hnd_v, hp_le, _⟩ := enumConnectedSubsets_verts_spec hS
      have hc := (subsetSegs_counts (T := subseqByMask S mask) (L := L) (h := h) (k_cut := k_cut)
        hnd_v hp_le hlen_deg hlen_ne hlen_hi).1
      exact le_trans (le_trans hc (Nat.mul_le_mul_left 3 hp_le)) (le_max_right _ _)
  have henc_len : (encodeJobs jobs).length ≤
      (4 + 4 * max 5 (3 * (k_cut + 1))) * (11 + N + edges.length * C_sub * 2 ^ k_cut) := by
    unfold encodeJobs
    have h1 := length_flatMap_le jobs encodeJob (4 + 4 * max 5 (3 * (k_cut + 1))) fun j hj => by
      rw [encodeJob_length]; have hs := hseg_bound j hj; omega
    calc (jobs.flatMap encodeJob).length
        ≤ jobs.length * (4 + 4 * max 5 (3 * (k_cut + 1))) := h1
      _ = (4 + 4 * max 5 (3 * (k_cut + 1))) * jobs.length := Nat.mul_comm _ _
      _ ≤ (4 + 4 * max 5 (3 * (k_cut + 1))) * (11 + N + edges.length * C_sub * 2 ^ k_cut) :=
          Nat.mul_le_mul_left _ hjobs_len
  exact ⟨henum_le, hjobs_len, henc_len⟩

/-! ## Section 5: End-to-End Composition of Stage 2A + Stage 2B with `dwEvalNet` -/

private lemma flatMap_edge_getD (es : List (ℕ × ℕ × ℕ)) (i : ℕ) (hi : i < es.length) :
    (es.flatMap fun e => [e.1, e.2.1, e.2.2]).getD (3 * i) 0 = (es[i]'hi).1 ∧
    (es.flatMap fun e => [e.1, e.2.1, e.2.2]).getD (3 * i + 1) 0 = (es[i]'hi).2.1 ∧
    (es.flatMap fun e => [e.1, e.2.1, e.2.2]).getD (3 * i + 2) 0 = (es[i]'hi).2.2 := by
  induction es generalizing i with
  | nil => simp at hi
  | cons e rest ih =>
    cases i with
    | zero => simp
    | succ i' =>
      have hi' : i' < rest.length := by simp at hi; omega
      have hih := ih i' hi'
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
      rw [show 3 * (i' + 1) = (3 * i') + 1 + 1 + 1 by omega]
      exact ⟨by simpa only [List.getD_cons_succ] using hih.1,
             by simpa only [List.getD_cons_succ] using hih.2.1,
             by simpa only [List.getD_cons_succ] using hih.2.2⟩

private lemma flatMap_edge_length (es : List (ℕ × ℕ × ℕ)) :
    (es.flatMap fun e => [e.1, e.2.1, e.2.2]).length = 3 * es.length := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [ih]; omega

private lemma flatMap_pts_length (pts : List QMC.Routing.Point) :
    (pts.flatMap fun p => [zEnc p.1, zEnc p.2]).length = 2 * pts.length := by
  induction pts with
  | nil => rfl
  | cons p rest ih => simp [ih]; omega

/-- End-to-end exact agreement: composing `dwRunStageRaw` after `dwJobsStageRaw` on the
    Stage 1 payload `[nS, q, t, h, zEnc α, zEnc β, N, es.length, pts.length] ++ flat(es) ++ flat(pts)`
    emits the exact `packStage3Payload` of `DWEvalSpec.dwEvalNet`! -/
theorem dwRunStageRaw_comp_dwJobsStageRaw
    {c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv bIn nS q t h : ℕ}
    {α β : ℤ} {edges : List (ℕ × ℕ × ℕ)} {pts : List QMC.Routing.Point}
    (hg : 1 ≤ g_inv) (hnS : 1 ≤ nS) (hq : 1 ≤ q) (ht : 12 ≤ t) (hh : 3 * h ≤ t)
    (ht_guard : t ≤ dwGuardT c_t_g c_t0_g bIn)
    (hN_le : nS * tileSize q ≤ bIn) (hE_le : edges.length ≤ 3 * (nS * tileSize q))
    (hP_le : pts.length ≤ bIn) (hα_le : zEnc α ≤ bIn) (hβ_le : zEnc β ≤ bIn)
    (he_valid : ∀ e ∈ edges, e.1 < nS * tileSize q ∧ e.2.1 < nS * tileSize q ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)
    (hdeg : ∀ v < nS * tileSize q, centerDeg edges v ≤ 3)
    (hpts_le : ∀ p ∈ pts, |p.1| ≤ (bIn : ℤ) ∧ |p.2| ≤ (bIn : ℤ)) :
    let N := nS * tileSize q
    let payloadIn := [nS, q, t, h, zEnc α, zEnc β, N, edges.length, pts.length] ++
      (edges.flatMap fun e => [e.1, e.2.1, e.2.2]) ++
      (pts.flatMap fun p => [zEnc p.1, zEnc p.2])
    let B_acc := dwParamBAcc c_B c_B0 N (zEnc α) (zEnc β)
    let B_denom := dwParamBDenom c_den c_den0 N
    let out := dwEvalNet nS q t h α β edges k_cut B_acc g_inv B_denom
    let bFinal := max bIn (max out.denom (max out.aNum (max out.bNum (pts.length + 1))))
    ∃ bJobs payloadJobs,
      dwJobsStageRaw c_t_g c_t0_g k_cut bIn payloadIn = some (bJobs, payloadJobs) ∧
      dwRunStageRaw c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv bJobs payloadJobs =
        some (bFinal, packStage3Payload out.aSign out.aNum out.bSign out.bNum out.denom pts) ∧
      out.aNum ≤ bFinal ∧ out.bNum ≤ bFinal ∧ out.denom ≤ bFinal ∧ pts.length ≤ bFinal ∧
      (∀ p ∈ pts, |p.1| ≤ (bFinal : ℤ) ∧ |p.2| ≤ (bFinal : ℤ)) := by
  intro N payloadIn B_acc B_denom out bFinal
  have hlen_in : payloadIn.length = 9 + 3 * edges.length + 2 * pts.length := by
    dsimp only [payloadIn]
    rw [List.length_append, List.length_append, flatMap_edge_length, flatMap_pts_length]
    simp
  have hE_flat := flatMap_edge_length edges
  have hP_flat := flatMap_pts_length pts
  have hedges_dec : (List.range edges.length).map (fun i =>
      (payloadIn.getD (9 + 3 * i) 0, payloadIn.getD (9 + 3 * i + 1) 0, payloadIn.getD (9 + 3 * i + 2) 0)) =
      edges := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    have hget : ∀ off < 3, payloadIn.getD (9 + 3 * i + off) 0 =
        (edges.flatMap fun e => [e.1, e.2.1, e.2.2]).getD (3 * i + off) 0 := fun off hoff => by
      dsimp only [payloadIn]
      rw [show 9 + 3 * i + off = ([nS, q, t, h, zEnc α, zEnc β, N, edges.length, pts.length] : List ℕ).length +
          (3 * i + off) by simp; omega]
      exact getD_append_mid _ _ _ (3 * i + off) (by rw [hE_flat]; omega)
    have h0 := hget 0 (by omega); simp only [add_zero] at h0
    have h1 := hget 1 (by omega)
    have h2 := hget 2 (by omega)
    have hfg := flatMap_edge_getD edges i hi2
    rw [h0, h1, h2, hfg.1, hfg.2.1, hfg.2.2]
  have hpts_drop : payloadIn.drop (9 + 3 * edges.length) = pts.flatMap fun p => [zEnc p.1, zEnc p.2] := by
    dsimp only [payloadIn]
    have hlen9E : ([nS, q, t, h, zEnc α, zEnc β, N, edges.length, pts.length] ++
        edges.flatMap fun e => [e.1, e.2.1, e.2.2]).length = 9 + 3 * edges.length := by
      rw [List.length_append, hE_flat]; simp
    rw [← hlen9E, List.drop_left]
  have hok_pts : (List.range (2 * pts.length)).all (fun j =>
      decide (payloadIn.getD (9 + 3 * edges.length + j) 0 ≤ 2 * bIn + 1)) = true := by
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    simp only [decide_eq_true_eq]
    have h1 : payloadIn.getD (9 + 3 * edges.length + j) 0 =
        (pts.flatMap fun p => [zEnc p.1, zEnc p.2]).getD j 0 := by
      rw [← hpts_drop, List.getD_eq_getElem _ _ (by rw [hlen_in]; omega),
          List.getD_eq_getElem _ _ (by rw [hpts_drop, hP_flat]; omega), List.getElem_drop]
    rw [h1]
    have hmem : (pts.flatMap fun p => [zEnc p.1, zEnc p.2]).getD j 0 ∈
        (pts.flatMap fun p => [zEnc p.1, zEnc p.2]) := by
      rw [List.getD_eq_getElem _ _ (by rw [hP_flat]; omega)]
      exact List.getElem_mem _
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨p, hp, hzp⟩
    have hpbd := hpts_le p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzp
    rcases hzp with hzp | hzp
    · rw [hzp]; exact zEnc_le_of_abs_le hpbd.1
    · rw [hzp]; exact zEnc_le_of_abs_le hpbd.2
  have hdeg_all : ∀ v : ℕ, centerDeg edges v ≤ 3 := fun v => by
    by_cases hv : v < N
    · exact hdeg v hv
    · have h0 : centerDeg edges v = 0 := by
        unfold centerDeg
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he; simp only [decide_eq_true_eq]
        have h1 := he_valid e he; omega
      omega
  have hok_edges : edges.all (fun e => decide (e.1 < N ∧ e.2.1 < N ∧ e.1 ≠ e.2.1 ∧ e.2.2 < 3)) = true := by
    rw [List.all_eq_true]; intro e he; simpa using he_valid e he
  have hok_degs : (List.range N).all (fun v => decide (centerDeg edges v ≤ 3)) = true := by
    rw [List.all_eq_true]; intro v hv; simpa using hdeg v (List.mem_range.mp hv)
  -- Step 1: Evaluate `dwJobsStageRaw`
  set L := 8 * t + 2
  set jobs := dwAllJobs N L h k_cut edges
  set ptsFlat := pts.flatMap fun p => [zEnc p.1, zEnc p.2]
  set payloadJobs := packDWJobsPayload bIn nS q t h (zEnc α) (zEnc β) N pts.length jobs ptsFlat
  set bJobs := max bIn (max (3 * bIn + k_cut) (payloadJobs.length + 1))
  have hstageA : dwJobsStageRaw c_t_g c_t0_g k_cut bIn payloadIn = some (bJobs, payloadJobs) := by
    unfold dwJobsStageRaw
    have h9 : 9 ≤ payloadIn.length := by omega
    have hhd : payloadIn.getD 0 0 = nS ∧ payloadIn.getD 1 0 = q ∧ payloadIn.getD 2 0 = t ∧
        payloadIn.getD 3 0 = h ∧ payloadIn.getD 4 0 = zEnc α ∧ payloadIn.getD 5 0 = zEnc β ∧
        payloadIn.getD 6 0 = N ∧ payloadIn.getD 7 0 = edges.length ∧ payloadIn.getD 8 0 = pts.length := by
      simp [payloadIn]
    rw [ite_eq_left_iff.mpr (fun h => absurd h9 h)]
    dsimp only
    rw [hhd.1, hhd.2.1, hhd.2.2.1, hhd.2.2.2.1, hhd.2.2.2.2.1, hhd.2.2.2.2.2.1,
        hhd.2.2.2.2.2.2.1, hhd.2.2.2.2.2.2.2.1, hhd.2.2.2.2.2.2.2.2]
    have hcondA : payloadIn.length = 9 + 3 * edges.length + 2 * pts.length ∧
        1 ≤ nS ∧ 1 ≤ q ∧ 12 ≤ t ∧ 3 * h ≤ t ∧ N = nS * tileSize q ∧
        N ≤ bIn ∧ edges.length ≤ 3 * N ∧ pts.length ≤ bIn ∧ zEnc α ≤ bIn ∧ zEnc β ≤ bIn ∧
        t ≤ dwGuardT c_t_g c_t0_g bIn :=
      ⟨hlen_in, hnS, hq, ht, hh, rfl, hN_le, hE_le, hP_le, hα_le, hβ_le, ht_guard⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hcondA h)]
    rw [hedges_dec, hok_edges, hok_degs, hok_pts, hpts_drop]
    simp only [Bool.and_self, ↓reduceIte]
    rfl
  -- Step 2: Evaluate `dwRunStageRaw`
  have hlen_jobs : payloadJobs.length = 11 + (encodeJobs jobs).length + 2 * pts.length := by
    dsimp only [payloadJobs, packDWJobsPayload]
    rw [List.length_append, List.length_append, hP_flat]; simp
  have htake_jobs : (payloadJobs.drop 11).take (encodeJobs jobs).length = encodeJobs jobs := by
    dsimp only [payloadJobs, packDWJobsPayload]
    rw [List.append_assoc, List.drop_append_of_le_length (by simp)]
    simp
  have hdrop_pts : payloadJobs.drop (11 + (encodeJobs jobs).length) = ptsFlat := by
    dsimp only [payloadJobs, packDWJobsPayload]
    have h11 : ([bIn, nS, q, t, h, zEnc α, zEnc β, N, pts.length, jobs.length,
        (encodeJobs jobs).length] ++ encodeJobs jobs).length = 11 + (encodeJobs jobs).length := by
      rw [List.length_append]; simp
    rw [← h11, List.drop_left]
  have hok_pts2 : (List.range (2 * pts.length)).all (fun j =>
      decide (payloadJobs.getD (11 + (encodeJobs jobs).length + j) 0 ≤ 2 * bIn + 1)) = true := by
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    simp only [decide_eq_true_eq]
    have h1 : payloadJobs.getD (11 + (encodeJobs jobs).length + j) 0 = ptsFlat.getD j 0 := by
      rw [← hdrop_pts, List.getD_eq_getElem _ _ (by rw [hlen_jobs]; omega),
          List.getD_eq_getElem _ _ (by rw [hdrop_pts, hP_flat]; omega), List.getElem_drop]
    rw [h1]
    have hmem : ptsFlat.getD j 0 ∈ ptsFlat := by
      rw [List.getD_eq_getElem _ _ (by rw [hP_flat]; omega)]; exact List.getElem_mem _
    rw [List.mem_flatMap] at hmem; rcases hmem with ⟨p, hp, hzp⟩
    have hpbd := hpts_le p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzp
    rcases hzp with hzp | hzp
    · rw [hzp]; exact zEnc_le_of_abs_le hpbd.1
    · rw [hzp]; exact zEnc_le_of_abs_le hpbd.2
  have hok_jobs : jobs.all (isValidJobBool L h k_cut bJobs) = true := by
    rw [List.all_eq_true]
    intro j hj
    rw [isValidJobBool_iff]
    exact dwAllJobs_valid (by omega) (by omega) (by omega)
      (fun e he => (he_valid e he).2.2.1) hdeg_all j hj
  have hfold := evalJobsFold_dwAllJobs nS q t h k_cut B_acc g_inv B_denom α β edges
    (fun e _ => ⟨hdeg_all e.1, hdeg_all e.2.1⟩)
  have hzα : zDec (zEnc α) = α := zDec_zEnc' α
  have hzβ : zDec (zEnc β) = β := zDec_zEnc' β
  have hstageB : dwRunStageRaw c_t_g c_t0_g k_cut c_B c_B0 c_den c_den0 g_inv bJobs payloadJobs =
      some (bFinal, packStage3Payload out.aSign out.aNum out.bSign out.bNum out.denom pts) := by
    unfold dwRunStageRaw
    have h11 : 11 ≤ payloadJobs.length := by omega
    have hhd : payloadJobs.getD 0 0 = bIn ∧ payloadJobs.getD 1 0 = nS ∧ payloadJobs.getD 2 0 = q ∧
        payloadJobs.getD 3 0 = t ∧ payloadJobs.getD 4 0 = h ∧ payloadJobs.getD 5 0 = zEnc α ∧
        payloadJobs.getD 6 0 = zEnc β ∧ payloadJobs.getD 7 0 = N ∧ payloadJobs.getD 8 0 = pts.length ∧
        payloadJobs.getD 9 0 = jobs.length ∧ payloadJobs.getD 10 0 = (encodeJobs jobs).length := by
      simp [payloadJobs, packDWJobsPayload]
    rw [ite_eq_left_iff.mpr (fun h => absurd h11 h)]
    dsimp only
    rw [hhd.1, hhd.2.1, hhd.2.2.1, hhd.2.2.2.1, hhd.2.2.2.2.1, hhd.2.2.2.2.2.1,
        hhd.2.2.2.2.2.2.1, hhd.2.2.2.2.2.2.2.1, hhd.2.2.2.2.2.2.2.2.1,
        hhd.2.2.2.2.2.2.2.2.2.1, hhd.2.2.2.2.2.2.2.2.2.2]
    have hcondB : payloadJobs.length = 11 + (encodeJobs jobs).length + 2 * pts.length ∧
        1 ≤ g_inv ∧ bIn ≤ bJobs ∧ 1 ≤ nS ∧ 1 ≤ q ∧ 12 ≤ t ∧ 3 * h ≤ t ∧
        N = nS * tileSize q ∧ N ≤ bIn ∧ pts.length ≤ bIn ∧ zEnc α ≤ bIn ∧ zEnc β ≤ bIn ∧
        t ≤ dwGuardT c_t_g c_t0_g bIn :=
      ⟨hlen_jobs, hg, le_max_left bIn _, hnS, hq, ht, hh, rfl, hN_le, hP_le, hα_le, hβ_le, ht_guard⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hcondB h)]
    rw [htake_jobs, decodeJobsExact_encodeJobs]
    dsimp only
    rw [hok_pts2, hok_jobs, Bool.and_self]
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    rw [hfold, hzα, hzβ, hdrop_pts]
    rfl
  refine ⟨bJobs, payloadJobs, hstageA, hstageB,
    by dsimp only [bFinal]; omega, by dsimp only [bFinal]; omega,
    by dsimp only [bFinal]; omega, by dsimp only [bFinal]; omega, fun p hp => ?_⟩
  have h1 := hpts_le p hp
  have hb_le : (bIn : ℤ) ≤ (bFinal : ℤ) := by exact_mod_cast le_max_left bIn _
  exact ⟨le_trans h1.1 hb_le, le_trans h1.2 hb_le⟩

end QMC.DiamondWires.DWEvalJobFmt
