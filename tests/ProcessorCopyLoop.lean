-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopyLoopMachine
open Isa Isa.Core Isa.X86
open ProcessorCopyLoopMachine
namespace ProcessorCopyLoop
set_option maxHeartbeats 100000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write
-- Source bytes must survive all preceding iterations. Intervals are modular.
def Separate (s : State) (n : Nat) : Prop :=
  ∀ j < 64*n, 64*n ≤ (s.reg 0+s.reg 3+BitVec.ofNat 64 j-(s.reg 0+s.reg 1)).toNat

private theorem shifted_span (n d : Nat) (distance : d < 2^64) (small : 64*(n+1) < 2^64) :
    (2^64-64+d)%2^64 < 64*n ↔ 64 ≤ d ∧ d < 64*(n+1) := by
  by_cases low : d < 64
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have eq : 2^64-64+d = 2^64+(d-64) := by omega
    rw [eq,Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
    omega

private theorem cancel_shift (x y k : W) : (x+k)-(y+k) = x-y := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  rw [← BitVec.add_assoc,BitVec.sub_add_cancel]
private theorem shifted_difference (i dst src j : W) :
    i+64+src+j-(i+64+dst) = i+src+j-(i+dst) := by
  have left : i+64+src+j = (i+src+j)+64 := by ac_rfl
  have right : i+64+dst = (i+dst)+64 := by ac_rfl
  rw [left,right,cancel_shift]
private theorem shifted_destination (i dst : W) : i+64+dst = (i+dst)+64 := by ac_rfl
private theorem shifted_source (i src dst a : W) :
    i+64+src+(a-((i+dst)+64)) = i+src+(a-(i+dst)) := by
  rw [← BitVec.sub_sub]
  calc
    _ = (i+src)+((a-(i+dst)-64)+64) := by ac_rfl
    _ = _ := by rw [BitVec.sub_add_cancel]
private theorem shifted_offset (a dst : W) : a-(dst+64) = (a-dst)-64 :=
  (BitVec.sub_sub a dst 64).symm

theorem iterate_memory (base : W) (s : State) (n : Nat)
    (small : 64*n < 2^64) (apart : Separate s n) (a : W) :
    (iterate base n s).mem a =
      if (a-(s.reg 0+s.reg 1)).toNat < 64*n then
        s.mem (s.reg 0+s.reg 3+(a-(s.reg 0+s.reg 1))) else s.mem a := by
  induction n generalizing s with
  | zero => simp [iterate]
  | succ n ih =>
    have grows : 64*n ≤ 64*(n+1) := Nat.mul_le_mul_left 64 (Nat.le_succ n)
    have firstBlock : 64 ≤ 64*(n+1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 64 (Nat.succ_le_succ (Nat.zero_le n))
    have restSeparate : Separate (pair base s) n := by
      intro j hj
      rw [pair_index,pair_register base s 3 (by decide),pair_register base s 1 (by decide)]
      have eq : s.reg 0+64+s.reg 3+BitVec.ofNat 64 j-(s.reg 0+64+s.reg 1) =
          s.reg 0+s.reg 3+BitVec.ofNat 64 j-(s.reg 0+s.reg 1) := shifted_difference _ _ _ _
      rw [eq]
      exact Nat.le_trans grows (apart j (Nat.lt_of_lt_of_le hj grows))
    have after (x : W) : (pair base s).mem x =
        if (x-(s.reg 0+s.reg 1)).toNat < 64 then
          s.mem (s.reg 0+s.reg 3+(x-(s.reg 0+s.reg 1))) else s.mem x := by
      rw [pair_memory,ProcessorCopyLarge.write64_spec]
    rw [iterate,ih (pair base s) (Nat.lt_of_le_of_lt grows small) restSeparate]
    rw [pair_index,pair_register base s 3 (by decide),pair_register base s 1 (by decide)]
    have dest : s.reg 0+64+s.reg 1 = (s.reg 0+s.reg 1)+64 := shifted_destination _ _
    have source : s.reg 0+64+s.reg 3+(a-((s.reg 0+s.reg 1)+64)) =
        s.reg 0+s.reg 3+(a-(s.reg 0+s.reg 1)) := shifted_source _ _ _ _
    rw [dest,source]
    have offset : a-((s.reg 0+s.reg 1)+64) = (a-(s.reg 0+s.reg 1))-64 := shifted_offset _ _
    have offsetNat : (a-((s.reg 0+s.reg 1)+64)).toNat =
        (2^64-64+(a-(s.reg 0+s.reg 1)).toNat)%2^64 := by
      rw [offset,BitVec.toNat_sub]
      rfl
    have distance := (a-(s.reg 0+s.reg 1)).isLt
    have span : (a-((s.reg 0+s.reg 1)+64)).toNat < 64*n ↔
        64 ≤ (a-(s.reg 0+s.reg 1)).toNat ∧ (a-(s.reg 0+s.reg 1)).toNat < 64*(n+1) := by
      rw [offsetNat]
      exact shifted_span n _ distance small
    by_cases later : (a-((s.reg 0+s.reg 1)+64)).toNat < 64*n
    · have covered : (a-(s.reg 0+s.reg 1)).toNat < 64*(n+1) := (span.mp later).2
      have sep := apart (a-(s.reg 0+s.reg 1)).toNat covered
      simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at sep
      have no : ¬ (s.reg 0+s.reg 3+(a-(s.reg 0+s.reg 1))-(s.reg 0+s.reg 1)).toNat < 64 := Nat.not_lt.mpr (Nat.le_trans firstBlock sep)
      simp only [later,covered,↓reduceIte,after,no]
    · simp only [later,↓reduceIte,after]
      by_cases first : (a-(s.reg 0+s.reg 1)).toNat < 64
      · have covered : (a-(s.reg 0+s.reg 1)).toNat < 64*(n+1) := Nat.lt_of_lt_of_le first firstBlock
        simp only [first,covered,↓reduceIte]
      · have uncovered : ¬ (a-(s.reg 0+s.reg 1)).toNat < 64*(n+1) := fun h => later (span.mpr ⟨Nat.le_of_not_gt first,h⟩)
        simp only [first,uncovered,↓reduceIte]

-- Every store lies within the complete modular destination interval.
def CodeSeparate (base : W) (s : State) (n : Nat) : Prop :=
  ∀ i < ProcessorCopy.bs.length, 64*n ≤ (base+BitVec.ofNat 64 i-(s.reg 0+s.reg 1)).toNat

private theorem outside (x dst addr : W) (n width : Nat)
    (span : (addr-dst).toNat+width ≤ n) (apart : n ≤ (x-dst).toNat) :
    width ≤ (x-addr).toNat := by
  have delta : x-addr = (x-dst)-(addr-dst) := by
    conv => lhs; rw [← BitVec.sub_add_cancel addr dst,BitVec.add_comm (addr-dst) dst]
    rw [BitVec.sub_sub]
  rw [delta,BitVec.toNat_sub]
  have := (addr-dst).isLt
  have := (x-dst).isLt
  omega

def Outcome (base : W) (s : State) (n : Nat) (out : State) : Prop :=
  out = iterate base n s ∧ out.rip = base+439 ∧
  out.reg 0 = s.reg 0+BitVec.ofNat 64 (64*n) ∧
  (∀ l, l ∉ [0,16,17,18,19] ++ (List.range 8).map (Loc.v 0) ++ (List.range 8).map (Loc.v 1) → out.reg l = s.reg l) ∧
  ∀ a, out.mem a = if (a-(s.reg 0+s.reg 1)).toNat < 64*n then
    s.mem (s.reg 0+s.reg 3+(a-(s.reg 0+s.reg 1))) else s.mem a

theorem result (base : W) (s : State) (n : Nat) (u : Nat → Loc → W)
    (image : (ProcessorRun.image ProcessorCopy.bs).In base s.mem) (pc : s.rip = base+408)
    (positive : 0 < n) (bound : (s.reg 0).toNat+64*n < 2^64)
    (before : (s.reg 0).toNat+64*(n-1) < (s.reg 2).toNat)
    (stop : (s.reg 2).toNat ≤ (s.reg 0).toNat+64*n)
    (apart : Separate s n) (code : CodeSeparate base s n) :
    ∃ k out es, runM X86.fetch Observer.standard k u s = some (out,es) ∧
      Outcome base s n out ∧ ∀ e ∈ es, Footprint s n e ∧ (ProcessorRun.image ProcessorCopy.bs).Runs base e := by
  obtain ⟨k,es,ran,safe⟩ := iterate_run base s n pc positive bound before stop u
  have inside := ProcessorRun.run_inside ProcessorCopy.bs base Observer.standard k u s _ es ran
  have miss e (he : e ∈ es) : Isa.Link.Misses (ProcessorRun.image ProcessorCopy.bs) base e := by
    intro store i hi
    rcases safe e he with ⟨_,no⟩ | ⟨size,span⟩
    · simp [store] at no
    · simp only [store,↓reduceIte] at span
      rw [size]
      exact Nat.not_lt.mpr (outside _ _ _ (64*n) 32 span (code i hi))
  have fetched := ProcessorRun.run_loaded ProcessorCopy.bs base Observer.standard k u s _ es image ran miss
  exact ⟨k,iterate base n s,es,fetched,
    ⟨rfl,iterate_next base s n positive bound stop,iterate_index base s n,
      iterate_register base s n,iterate_memory base s n (by omega) apart⟩,
    fun e he => ⟨safe e he,inside e he⟩⟩

#print axioms iterate_memory
#print axioms result
end ProcessorCopyLoop
