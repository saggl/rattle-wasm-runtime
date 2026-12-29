-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopyLoop
open Isa Isa.Core
namespace ProcessorCopyWideSpec
set_option maxHeartbeats 100000
attribute [local irreducible] Mem.word Mem.write

theorem shifted_address (off src dst a : W) : off+src+(a-(off+dst)) = src+(a-dst) := by
  have sub : a-(off+dst) = (a-dst)-off := by rw [BitVec.add_comm off dst,← BitVec.sub_sub]
  rw [sub]
  calc
    _ = src+((a-dst-off)+off) := by ac_rfl
    _ = _ := by rw [BitVec.sub_add_cancel]

theorem shifted_span (off size d : Nat) (distance : d < 2^64) (small : off+size < 2^64) :
    (2^64-off+d)%2^64 < size ↔ off ≤ d ∧ d < off+size := by
  by_cases low : d < off
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have eq : 2^64-off+d = 2^64+(d-off) := by omega
    rw [eq,Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
    omega

theorem address_span (off size : Nat) (dst a : W) (small : off+size < 2^64) :
    (a-(BitVec.ofNat 64 off+dst)).toNat < size ↔
      off ≤ (a-dst).toNat ∧ (a-dst).toNat < off+size := by
  rw [BitVec.add_comm (BitVec.ofNat 64 off),← BitVec.sub_sub,BitVec.toNat_sub,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : off < 2^64)]
  exact shifted_span off size _ (a-dst).isLt small

def middle (m : Mem) (dst src : W) (off width : Nat) : Mem :=
  fun a => if (a-(BitVec.ofNat 64 off+dst)).toNat < width then m (src+(a-dst)) else m a

theorem memory (m : Mem) (dst src a : W) (len off width : Nat)
    (large : 128 < len) (fits : len < 2^64) (start : off ≤ 64)
    (reaches : len-64 ≤ off+width) (endBound : off+width ≤ len) :
    ProcessorCopyLarge.write64
      (ProcessorCopyLarge.write64 (middle m dst src off width) m dst src) m
      (BitVec.ofNat 64 (len-64)+dst) (BitVec.ofNat 64 (len-64)+src) a =
        if (a-dst).toNat < len then m (src+(a-dst)) else m a := by
  rw [ProcessorCopyLarge.write64_spec,ProcessorCopyLarge.write64_spec,shifted_address]
  have tail : BitVec.toNat (a-(BitVec.ofNat 64 (len-64)+dst)) < 64 ↔
      len-64 ≤ (a-dst).toNat ∧ (a-dst).toNat < len := by
    have bound : len-64+64 < 2^64 := by omega
    simpa only [Nat.sub_add_cancel (by omega : 64 ≤ len)] using address_span (len-64) 64 dst a bound
  have span := address_span off width dst a (by omega)
  unfold middle
  by_cases inside : (a-dst).toNat < len
  · by_cases last : len-64 ≤ (a-dst).toNat
    · simp only [tail,inside,last,and_self,↓reduceIte]
    · have no : ¬ (a-(BitVec.ofNat 64 (len-64)+dst)).toNat < 64 := by rw [tail]; omega
      simp only [no,inside,↓reduceIte]
      by_cases first : (a-dst).toNat < 64
      · simp only [first,↓reduceIte]
      · have mid : (a-(BitVec.ofNat 64 off+dst)).toNat < width := by rw [span]; omega
        simp only [first,mid,↓reduceIte]
  · have noLast : ¬ (a-(BitVec.ofNat 64 (len-64)+dst)).toNat < 64 := by rw [tail]; omega
    have noFirst : ¬ (a-dst).toNat < 64 := by omega
    have noMiddle : ¬ (a-(BitVec.ofNat 64 off+dst)).toNat < width := by rw [span]; omega
    simp only [inside,noLast,noFirst,noMiddle,↓reduceIte]

#print axioms memory
end ProcessorCopyWideSpec
