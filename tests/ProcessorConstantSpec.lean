-- SPDX-License-Identifier: Apache-2.0
import ProcessorRun
import RuntimeConstant
open Isa Isa.Core
namespace StackMemory

-- A finite stack interval is described independently of the values written.
def Frame (lo hi : Nat) (m out : Mem) :=
  ∀ a : W, a.toNat < lo ∨ hi ≤ a.toNat → out a = m a

theorem frame_trans (lo hi : Nat) (a b c : Mem) (ab : Frame lo hi a b) (bc : Frame lo hi b c) :
    Frame lo hi a c := fun p hp => (bc p hp).trans (ab p hp)

theorem frame_word (lo hi : Nat) (m out : Mem) (a : W) (h : Frame lo hi m out)
    (outside : ∀ j < 8, (a+BitVec.ofNat 64 j).toNat < lo ∨ hi ≤ (a+BitVec.ofNat 64 j).toNat) :
    out.word a 8 0 = m.word a 8 0 := by
  apply Isa.Abi.word_congr
  intro j hj _
  simpa only [Nat.mul_zero,Nat.zero_add] using h (a+BitVec.ofNat 64 j) (outside j hj)
end StackMemory
namespace StackMemory

theorem frame_write (lo hi : Nat) (m : Mem) (p v : W)
    (lower : lo ≤ p.toNat) (upper : p.toNat+8 ≤ hi) (fits : hi ≤ 2^64) :
    Frame lo hi m (m.write p 8 [v]) := by
  intro a outside
  have ap := a.isLt
  have pp := p.isLt
  have disjoint : ¬ (a-p).toNat < 8 := by
    rw [BitVec.toNat_sub]
    omega
  exact ite_eq_right disjoint

theorem frame_widen (lo hi lo' hi' : Nat) (m out : Mem)
    (lower : lo ≤ lo') (upper : hi' ≤ hi) (same : Frame lo' hi' m out) :
    Frame lo hi m out := by
  intro a outside
  exact same a (by omega)
end StackMemory

open Isa Isa.Core
namespace ProcessorConstant

-- Each recursive CALL consumes another 32 bytes; even the empty case has a frame.
def frames : List Byte → Nat
  | [] => 1
  | b::xs => if b.toNat < 128 then 1 else frames xs + 1

theorem frames_pos (xs : List Byte) : 0 < frames xs := by
  cases xs <;> simp only [frames]
  · decide
  · split <;> omega

-- Input addresses use the processor's modular 64-bit arithmetic.
def Bytes (m : Mem) (p : W) : List Byte → Prop
  | [] => True
  | b::xs => m p = b ∧ Bytes m (p+1) xs

-- The caller's original return word is above the writable frame.
def Frame (s out : State) (xs : List Byte) : Prop :=
  StackMemory.Frame ((s.reg 4).toNat+8-32*frames xs) (s.reg 4).toNat s.mem out.mem

def Result (s out : State) (xs : List Byte) : Prop :=
  (out.reg 0).toNat = RuntimeConstant.constant_bits (xs.map BitVec.toNat) ∧
  out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4+8 ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧
  (∀ l, l ∉ [0,1,2,4,6,7,10,16,17,18,19] → out.reg l = s.reg l) ∧ Frame s out xs

end ProcessorConstant
