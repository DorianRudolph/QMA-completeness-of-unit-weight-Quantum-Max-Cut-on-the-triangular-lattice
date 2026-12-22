import Mathlib.Tactic
import QMC.QMA.PolyRAM
import QMC.QMA.QMCProblem
import QMC.Routing.ConstructiveRealization

/-!
# RAM Memory Helpers, Constant-Array Preloader, and Zigzag Integer Encoding (`RoutingRAM.lean`)
-/

namespace QMC.QMA.RoutingRAM

open QAlgorithms.Complexity QMC.QMA QMC.QMA.PolyRAM QMC.Routing QMC.Reduction

/-! ### Part 2: Verified `RAMProg` Compile-Time Table Preloader (`initConstArray`) & Pass D Emitter -/

lemma memRead_memWrite_self (mem : List ℕ) (i v : ℕ) :
    memRead (memWrite mem i v) i = v := by
  unfold memRead memWrite
  split_ifs with h
  · simp [h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right]
    · have hlen : (mem ++ List.replicate (i - mem.length) 0).length = i := by simp; omega
      rw [hlen, Nat.sub_self]; rfl
    · simp; omega

lemma memRead_memWrite_ne (mem : List ℕ) (i j v : ℕ) (hne : j ≠ i) :
    memRead (memWrite mem i v) j = memRead mem j := by
  unfold memRead memWrite
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]
  · simp only [List.getD_eq_getElem?_getD]
    by_cases hj1 : j < mem.length
    · rw [List.append_assoc, List.getElem?_append_left hj1]
    · by_cases hj2 : j < i
      · have hlen : (mem ++ List.replicate (i - mem.length) 0).length = i := by simp; omega
        rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega)]
        rw [List.getElem?_replicate, ite_eq_left (by omega), List.getElem?_eq_none (by omega)]
        rfl
      · have hgt : i < j := by omega
        have hlen : (mem ++ List.replicate (i - mem.length) 0 ++ [v]).length = i + 1 := by simp; omega
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

lemma memWrite_mem_or (mem : List ℕ) (i v u : ℕ) (hu : u ∈ memWrite mem i v) :
    u ∈ mem ∨ u = v ∨ u = 0 := by
  unfold memWrite at hu
  split_ifs at hu with h
  · rcases List.mem_or_eq_of_mem_set hu with hm | rfl
    · exact Or.inl hm
    · exact Or.inr (Or.inl rfl)
  · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hu
    rcases hu with (hm | ⟨_, rfl⟩) | rfl
    · exact Or.inl hm
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

/-- Initialize RAM memory cells `mem[base .. base + vals.length - 1] := vals` for ANY
    compile-time constant `vals : List ℕ` using scratch registers `rAddr, rVal`. -/
def initConstArray {R : ℕ} (rAddr rVal : Fin R) (base : ℕ) : List ℕ → RAMProg R
  | [] => .skip
  | v :: vs =>
      .seq (.setConst rAddr base)
        (.seq (.setConst rVal v)
          (.seq (.storeArr rAddr rVal) (initConstArray rAddr rVal (base + 1) vs)))

lemma initConstArray_exec {R : ℕ} (rAddr rVal : Fin R) (hne : rAddr ≠ rVal)
    (base : ℕ) (vals : List ℕ) (s : RAMState R) (B M : ℕ)
    (hs : s.Bounded B M)
    (hM : base + vals.length ≤ M)
    (hB_addr : ∀ k < base + vals.length, (bitsOfNat k).length ≤ B)
    (hB_val : ∀ v ∈ vals, (bitsOfNat v).length ≤ B) :
    ∃ s' : RAMState R,
      (initConstArray rAddr rVal base vals).ExecExact s s' (3 * vals.length + 1) B M ∧
      s'.inp = s.inp ∧ s'.out = s.out ∧
      (∀ i, i ≠ rAddr → i ≠ rVal → s'.regs i = s.regs i) ∧
      (∀ idx < vals.length, memRead s'.mem (base + idx) = vals[idx]!) ∧
      (∀ addr, addr < base ∨ base + vals.length ≤ addr → memRead s'.mem addr = memRead s.mem addr) := by
  induction vals generalizing base s with
  | nil =>
    refine ⟨s, .skip hs, rfl, rfl, fun _ _ _ => rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
  | cons v vs ih =>
    have hba : (bitsOfNat base).length ≤ B := hB_addr base (by simp)
    have hbv : (bitsOfNat v).length ≤ B := hB_val v List.mem_cons_self
    let s1 := s.setReg rAddr base
    have hs1 : s1.Bounded B M := hs.setReg hba
    let s2 := s1.setReg rVal v
    have hs2 : s2.Bounded B M := hs1.setReg hbv
    have hrA : s2.regs rAddr = base := by simp [s2, s1, RAMState.setReg, Function.update_of_ne hne]
    have hrV : s2.regs rVal = v := by simp [s2, RAMState.setReg]
    let s3 : RAMState R := { s2 with mem := memWrite s2.mem (s2.regs rAddr) (s2.regs rVal) }
    have hs3 : s3.Bounded B M := by
      refine ⟨hs2.1, ?_, fun u hu => ?_⟩
      · simp only [s3, memWrite_length, hrA]; exact max_le hs2.2.1 (by simp at hM; omega)
      · rcases memWrite_mem_or s2.mem (s2.regs rAddr) (s2.regs rVal) u hu with h | h | rfl
        · exact hs2.2.2 u h
        · rw [h, hrV]; exact hbv
        · simp [bitsOfNat]
    have hx1 : (RAMProg.setConst rAddr base).ExecExact s s1 1 B M := .setConst hs hs1
    have hx2 : (RAMProg.setConst rVal v).ExecExact s1 s2 1 B M := .setConst hs1 hs2
    have hx3 : (RAMProg.storeArr rAddr rVal).ExecExact s2 s3 1 B M := .storeArr hs2 hs3
    obtain ⟨s', hxs, hinp, hout, hregs, hread, hpres⟩ :=
      ih (base + 1) s3 hs3 (by simp at hM ⊢; omega) (fun k hk => hB_addr k (by simp at hk ⊢; omega))
        (fun u hu => hB_val u (List.mem_cons_of_mem v hu))
    have hsteps : 1 + (1 + (1 + (3 * vs.length + 1))) = 3 * (v :: vs).length + 1 := by simp; omega
    refine ⟨s', hsteps ▸ .seq hx1 (.seq hx2 (.seq hx3 hxs)), hinp, hout, ?_, ?_, ?_⟩
    · intro i hi1 hi2
      rw [hregs i hi1 hi2]
      simp [s3, s2, s1, RAMState.setReg, Function.update_of_ne hi1, Function.update_of_ne hi2]
    · intro idx hidx
      cases idx with
      | zero =>
        simp only [Nat.add_zero]
        rw [hpres base (Or.inl (by omega))]
        simp [s3, hrA, hrV, memRead_memWrite_self]
      | succ j =>
        have hj : j < vs.length := by simp at hidx; omega
        have haddr : base + (j + 1) = (base + 1) + j := by omega
        rw [haddr, hread j hj]
        simp [hj]
    · intro addr haddr
      have hne_base : addr ≠ base := by simp at haddr; omega
      have hout' : addr < base + 1 ∨ (base + 1) + vs.length ≤ addr := by simp at haddr; omega
      rw [hpres addr hout']
      show memRead (memWrite s2.mem (s2.regs rAddr) (s2.regs rVal)) addr = memRead s.mem addr
      rw [hrA, memRead_memWrite_ne _ _ _ _ hne_base]; rfl

/-! ### Part 3: Algebraic Concatenation Normal Forms & Flat Geometry Tables -/

/-- Sign-magnitude encoding of `ℤ` into `ℕ` (identical to `ComputablePiddock.encZ`). -/
def zEnc (z : ℤ) : ℕ := if z < 0 then 2 * z.natAbs + 1 else 2 * z.natAbs

/-- Inverse of `zEnc`. -/
def zDec (n : ℕ) : ℤ := if n % 2 = 1 then -((n / 2 : ℕ) : ℤ) else ((n / 2 : ℕ) : ℤ)

@[simp] lemma zDec_zEnc (z : ℤ) : zDec (zEnc z) = z := by
  unfold zEnc zDec; split_ifs <;> omega

end QMC.QMA.RoutingRAM
