-- SPDX-License-Identifier: Apache-2.0
import ProcessorDecoder
import RuntimeConstant
open Isa Isa.Core
open ProcessorDecoder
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
def Frame (s out : State) (xs : List Byte) : Prop :=
  StackMemory.Frame ((s.reg 4).toNat+8-32*frames xs) (s.reg 4).toNat s.mem out.mem

def Result (s out : State) (xs : List Byte) : Prop :=
  (out.reg 0).toNat = RuntimeConstant.constant_bits (xs.map BitVec.toNat) ∧
  out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4+8 ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧
  (∀ l, l ∉ [0,1,2,4,6,7,10,16,17,18,19] → out.reg l = s.reg l) ∧ Frame s out xs

end ProcessorConstant
