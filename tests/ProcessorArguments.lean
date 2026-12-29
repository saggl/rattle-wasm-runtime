-- SPDX-License-Identifier: Apache-2.0
-- Execution of the 93-byte accepts leaf under the independent fetched-byte processor.
import Processor
import ProcessorRun
open Isa Isa.Core Isa.X86
namespace RuntimeArguments
open List (length)
def eqb (x y : Nat) := x == y
def ltb (x y : Nat) := decide (x < y)
-- ARGUMENT SPECIFICATION
end RuntimeArguments

namespace ProcessorArguments
open ProcessorRun (move compareState)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

-- The actual code is decoded at its loaded address, with the standard observer.
def bs : List Byte := arguments.map (BitVec.ofNat 8)
def env (base : W) : Env := (ProcessorRun.codeEnv bs base).seenBy Observer.standard

private theorem decoded_at (base : W) (offset len : Nat) (i : Instr)
    (small : offset < 2^64) (dec : decode (bs.drop offset) = some (i, len)) :
    (env base).code (base + BitVec.ofNat 64 offset) =
      some (i.seenBy Observer.standard, base + BitVec.ofNat 64 (offset + len)) :=
  ProcessorRun.code_at bs base Observer.standard offset len i small dec

private theorem mov9 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 3) :
    step (env base) u s = some (move s (base + 6) 9 (s.reg 8), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 3 3 {mn := .s .mov, ops := [.r 9 64, .r 8 64]} (by decide) (by decide +kernel)
  change (env base).code (base + 3) = some ({mn := .s .mov, ops := [.r 9 64, .r 8 64]}, base + 6) at h
  rw [step, pc, h]
  rw [← pc]
  rfl

private theorem xor8 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base) :
    step (env base) u s = some (⟨setAll s.reg [(8,0),(16,0),(19,0),(17,1),(18,0)], s.mem, base+3⟩,
      ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 0 3 {mn := .s .xor, ops := [.r 8 32, .r 8 32]} (by decide) (by decide +kernel)
  change (env base).code (base + 0) = some ({mn := .s .xor, ops := [.r 8 32, .r 8 32]}, base + 3) at h
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h
  rw [step, pc, h]
  rw [← pc]
  let v := W.ext (s.reg 8) 0 32 ^^^ W.ext (s.reg 8) 0 32
  change (some (⟨setAll s.reg [(8, W.ext v 0 32), (16, 0), (19, 0),
    (17, W.ofBool (W.ext v 0 32 = 0)), (18, W.ext v 31 1)], s.mem, _⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp [v, W.ext, W.ofBool]

private theorem cmp9 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 6) :
    step (env base) u s = some (compareState s (base + 9) 64 (s.reg 9) (s.reg 6),
      ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 6 3 {mn := .s .cmp, ops := [.r 9 64, .r 6 64]} (by decide) (by decide +kernel)
  change (env base).code (base + 6) = some ({mn := .s .cmp, ops := [.r 9 64, .r 6 64]}, base + 9) at h
  rw [step, pc, h]
  rw [← pc]
  have trunc (x : W) : W.ext x 0 64 = x := by
    simp only [W.ext, Nat.shiftRight_zero, Nat.mod_eq_of_lt x.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (some (⟨setAll s.reg [(16, Op.eval (.borrow 64) (s.reg 9) (s.reg 6) 0),
    (19, Op.eval (.ovfSub 64) (s.reg 9) (s.reg 6) 0),
    (17, W.ofBool (s.reg 9 - s.reg 6 = 0)), (18, W.ext (s.reg 9 - s.reg 6) 63 1)], s.mem, _⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp only [compareState, trunc]

private theorem jae (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 9) :
    step (env base) u s = some ({s with rip := if s.reg 16 = 0 then base + 78 else base + 11},
      ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 9 2 {mn := .s (.jcc .ae), ops := [.rel 67]} (by decide) (by decide +kernel)
  change (env base).code (base + 9) = some ({mn := .s (.jcc .ae), ops := [.rel 67]}, base + 11) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨s.reg, s.mem, if W.ofBool (s.reg 16 = 0) = 0 then base + 11 else base + 11 + 67⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  by_cases z : s.reg 16 = 0 <;> simp [W.ofBool, z, BitVec.add_assoc]

private theorem lea8 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 11) :
    step (env base) u s = some (move s (base + 15) 8 (s.reg 9 + 1), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 11 4 {mn := .s .lea, ops := [.r 8 64, .mem {base := some 9, disp := 1}]} (by decide) (by decide +kernel)
  change (env base).code (base + 11) = some ({mn := .s .lea, ops := [.r 8 64, .mem {base := some 9, disp := 1}]}, base + 15) at h
  rw [step, pc, h]
  rw [← pc]
  rfl

private theorem mov10 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 15) :
    step (env base) u s = some (move s (base + 18) 10 (s.reg 2), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 15 3 {mn := .s .mov, ops := [.r 10 64, .r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base + 15) = some ({mn := .s .mov, ops := [.r 10 64, .r 2 64]}, base + 18) at h
  rw [step, pc, h]
  rw [← pc]
  rfl

def testState (s : State) (nx : W) : State :=
  { s with
    reg := setAll s.reg [(16,0),(19,0),(17,W.ofBool (s.reg 1 = 0)),(18,W.ext (s.reg 1) 63 1)]
    rip := nx }

private theorem test1 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 18) :
    step (env base) u s = some (testState s (base + 21), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 18 3 {mn := .s .test, ops := [.r 1 64, .r 1 64]} (by decide) (by decide +kernel)
  change (env base).code (base + 18) = some ({mn := .s .test, ops := [.r 1 64, .r 1 64]}, base + 21) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16,0),(19,0),(17,W.ofBool (s.reg 1 &&& s.reg 1 = 0)),
    (18,W.ext (s.reg 1 &&& s.reg 1) 63 1)], s.mem, _⟩, ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp only [testState, BitVec.and_self]

private theorem je21 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 21) :
    step (env base) u s = some ({s with rip := if s.reg 17 = 0 then base + 23 else base + 33},
      ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 21 2 {mn := .s (.jcc .e), ops := [.rel 10]} (by decide) (by decide +kernel)
  change (env base).code (base + 21) = some ({mn := .s (.jcc .e), ops := [.rel 10]}, base + 23) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨s.reg, s.mem, if s.reg 17 = 0 then base + 23 else base + 23 + 10⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  by_cases z : s.reg 17 = 0 <;> simp [z, BitVec.add_assoc]

private theorem lea2 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 23) :
    step (env base) u s = some (move s (base + 27) 2 (s.reg 10 + 8), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 23 4 {mn := .s .lea, ops := [.r 2 64, .mem {base := some 10, disp := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 23) = some ({mn := .s .lea, ops := [.r 2 64, .mem {base := some 10, disp := 8}]}, base + 27) at h
  rw [step, pc, h]
  rw [← pc]
  rfl

private theorem lea1 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 27) :
    step (env base) u s = some (move s (base + 31) 1 (s.reg 1 + (-1)), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 27 4 {mn := .s .lea, ops := [.r 1 64, .mem {base := some 1, disp := (-1)}]} (by decide) (by decide +kernel)
  change (env base).code (base + 27) = some ({mn := .s .lea, ops := [.r 1 64, .mem {base := some 1, disp := (-1)}]}, base + 31) at h
  rw [step, pc, h]
  rw [← pc]
  rfl

private theorem jmp31 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 31) :
    step (env base) u s = some ({s with rip := base + 36}, ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 31 2 {mn := .s .jmp, ops := [.rel 3]} (by decide) (by decide +kernel)
  change (env base).code (base + 31) = some ({mn := .s .jmp, ops := [.rel 3]}, base + 33) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨s.reg, s.mem, base + 33 + 3⟩, ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp only [BitVec.add_assoc]
  rfl

private theorem tag36 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 36) :
    step (env base) u s = some
      (move s (base + 41) 9 (BitVec.ofNat 64 (s.mem (s.reg 7 + s.reg 9)).toNat),
        ⟨s.rip, s.reg 7 + s.reg 9, 1, false, []⟩) := by
  have h := decoded_at base 36 5 {mn := .s .movzx, ops := [.r 9 32, .mem {base := some 7, index := some (9,1), size := 1}]} (by decide) (by decide +kernel)
  change (env base).code (base + 36) = some ({mn := .s .movzx, ops := [.r 9 32, .mem {base := some 7, index := some (9,1), size := 1}]}, base + 41) at h
  rw [step, pc, h]
  rw [← pc]
  let addr := s.reg 9 + (s.reg 7 + 0)
  change (if (addr.toNat % 1 == 0) && true then
    some (move s (base + 41) 9 (W.ext (s.mem.word addr 1 0) 0 32), ⟨s.rip, addr, 1, false, []⟩)
    else none : Option (State × Event)) = _
  have byteBound := (s.mem (s.reg 7 + s.reg 9)).isLt
  have small : (s.mem (s.reg 7 + s.reg 9)).toNat < 2^32 := by omega
  have wordBound : (s.mem (s.reg 7 + s.reg 9)).toNat < 2^64 := by omega
  simp [addr, Nat.mod_one, BitVec.ofNat_eq_ofNat, BitVec.add_comm (s.reg 9),
    W.ext, Mem.word, Mem.readNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt wordBound]

private theorem cmp41 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 41) :
    step (env base) u s = some (compareState s (base + 45) 32 (W.ext (s.reg 9) 0 32) 127, ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 41 4 {mn := .s .cmp, ops := [.r 9 32, .imm 127]} (by decide) (by decide +kernel)
  change (env base).code (base + 41) = some ({mn := .s .cmp, ops := [.r 9 32, .imm 127]}, base + 45) at h
  rw [step, pc, h]
  rw [← pc]
  rfl

private theorem cmp47 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 47) :
    step (env base) u s = some (compareState s (base + 51) 32 (W.ext (s.reg 9) 0 32) 125, ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 47 4 {mn := .s .cmp, ops := [.r 9 32, .imm 125]} (by decide) (by decide +kernel)
  change (env base).code (base + 47) = some ({mn := .s .cmp, ops := [.r 9 32, .imm 125]}, base + 51) at h
  rw [step, pc, h]
  rw [← pc]
  rfl

private theorem je45 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 45) :
    step (env base) u s = some ({s with rip := if s.reg 17 = 0 then base + 47 else base + 53}, ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 45 2 {mn := .s (.jcc .e), ops := [.rel 6]} (by decide) (by decide +kernel)
  change (env base).code (base + 45) = some ({mn := .s (.jcc .e), ops := [.rel 6]}, base + 47) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨s.reg, s.mem, if s.reg 17 = 0 then base + 47 else base + 47 + 6⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  by_cases z : s.reg 17 = 0 <;> simp [z, BitVec.add_assoc]

private theorem jne51 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 51) :
    step (env base) u s = some ({s with rip := if s.reg 17 ≠ 0 then base + 53 else base + 70}, ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 51 2 {mn := .s (.jcc .ne), ops := [.rel 17]} (by decide) (by decide +kernel)
  change (env base).code (base + 51) = some ({mn := .s (.jcc .ne), ops := [.rel 17]}, base + 53) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨s.reg, s.mem, if W.ofBool (s.reg 17 = 0) = 0 then base + 53 else base + 53 + 17⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  by_cases z : s.reg 17 = 0 <;> simp [W.ofBool, z, BitVec.add_assoc]

private theorem jbe65 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 65) :
    step (env base) u s = some ({s with rip := if s.reg 16 ||| s.reg 17 = 0 then base + 67 else base + 70}, ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 65 2 {mn := .s (.jcc .be), ops := [.rel 3]} (by decide) (by decide +kernel)
  change (env base).code (base + 65) = some ({mn := .s (.jcc .be), ops := [.rel 3]}, base + 67) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨s.reg, s.mem, if s.reg 16 ||| s.reg 17 = 0 then base + 67 else base + 67 + 3⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  by_cases z : s.reg 16 ||| s.reg 17 = 0 <;> simp [z, BitVec.add_assoc]

private theorem jb76 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 76) :
    step (env base) u s = some ({s with rip := if s.reg 16 = 0 then base + 78 else base + 11}, ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 76 2 {mn := .s (.jcc .b), ops := [.rel (-67)]} (by decide) (by decide +kernel)
  change (env base).code (base + 76) = some ({mn := .s (.jcc .b), ops := [.rel (-67)]}, base + 78) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨s.reg, s.mem, if s.reg 16 = 0 then base + 78 else base + 78 + (-67)⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  by_cases z : s.reg 16 = 0 <;> simp [z, BitVec.add_assoc]

private theorem load53 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 53) :
    step (env base) u s = some (move s (base + 56) 10 (s.mem.word (s.reg 10) 8 0), ⟨s.rip, s.reg 10, 8, false, [s.mem.word (s.reg 10) 8 0]⟩) := by
  have h := decoded_at base 53 3 {mn := .s .mov, ops := [.r 10 64, .mem {base := some 10, size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base + 53) = some ({mn := .s .mov, ops := [.r 10 64, .mem {base := some 10, size := 8}]}, base + 56) at h
  rw [step, pc, h]
  rw [← pc]
  change (if ((s.reg 10 + 0).toNat % 1 == 0) && true then
    some (move s (base + 56) 10 (s.mem.word (s.reg 10 + 0) 8 0),
      ⟨s.rip, s.reg 10 + 0, 8, false, [s.mem.word (s.reg 10 + 0) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem imm56 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 56) :
    step (env base) u s = some (move s (base + 62) 11 0xffffffff, ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 56 6 {mn := .s .mov, ops := [.r 11 32, .imm 0xffffffff]} (by decide) (by decide +kernel)
  change (env base).code (base + 56) = some ({mn := .s .mov, ops := [.r 11 32, .imm 0xffffffff]}, base + 62) at h
  rw [step, pc, h]
  rw [← pc]
  rfl

private theorem cmp62 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 62) :
    step (env base) u s = some (compareState s (base + 65) 64 (s.reg 10) (s.reg 11),
      ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 62 3 {mn := .s .cmp, ops := [.r 10 64, .r 11 64]} (by decide) (by decide +kernel)
  change (env base).code (base + 62) = some ({mn := .s .cmp, ops := [.r 10 64, .r 11 64]}, base + 65) at h
  rw [step, pc, h]
  rw [← pc]
  have trunc (x : W) : W.ext x 0 64 = x := by
    simp only [W.ext, Nat.shiftRight_zero, Nat.mod_eq_of_lt x.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (some (⟨setAll s.reg [(16, Op.eval (.borrow 64) (s.reg 10) (s.reg 11) 0),
    (19, Op.eval (.ovfSub 64) (s.reg 10) (s.reg 11) 0),
    (17, W.ofBool (s.reg 10 - s.reg 11 = 0)), (18, W.ext (s.reg 10 - s.reg 11) 63 1)], s.mem, _⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp only [compareState, trunc]

private theorem cmp73 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 73) :
    step (env base) u s = some (compareState s (base + 76) 64 (s.reg 9) (s.reg 6),
      ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 73 3 {mn := .s .cmp, ops := [.r 9 64, .r 6 64]} (by decide) (by decide +kernel)
  change (env base).code (base + 73) = some ({mn := .s .cmp, ops := [.r 9 64, .r 6 64]}, base + 76) at h
  rw [step, pc, h]
  rw [← pc]
  have trunc (x : W) : W.ext x 0 64 = x := by
    simp only [W.ext, Nat.shiftRight_zero, Nat.mod_eq_of_lt x.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change (some (⟨setAll s.reg [(16, Op.eval (.borrow 64) (s.reg 9) (s.reg 6) 0),
    (19, Op.eval (.ovfSub 64) (s.reg 9) (s.reg 6) 0),
    (17, W.ofBool (s.reg 9 - s.reg 6 = 0)), (18, W.ext (s.reg 9 - s.reg 6) 63 1)], s.mem, _⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp only [compareState, trunc]

private theorem mov70 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 70) :
    step (env base) u s = some (move s (base + 73) 9 (s.reg 8), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 70 3 {mn := .s .mov, ops := [.r 9 64, .r 8 64]} (by decide) (by decide +kernel)
  change (env base).code (base + 70) = some ({mn := .s .mov, ops := [.r 9 64, .r 8 64]}, base + 73) at h
  rw [step, pc, h]
  rw [← pc]
  rfl

private theorem test78 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 78) :
    step (env base) u s = some (testState s (base + 81), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 78 3 {mn := .s .test, ops := [.r 1 64, .r 1 64]} (by decide) (by decide +kernel)
  change (env base).code (base + 78) = some ({mn := .s .test, ops := [.r 1 64, .r 1 64]}, base + 81) at h
  rw [step, pc, h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16,0),(19,0),(17,W.ofBool (s.reg 1 &&& s.reg 1 = 0)),
    (18,W.ext (s.reg 1 &&& s.reg 1) 63 1)], s.mem, _⟩, ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp only [testState, BitVec.and_self]

private theorem imm81 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 81) :
    step (env base) u s = some (move s (base + 86) 1 0, ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 81 5 {mn := .s .mov, ops := [.r 1 32, .imm 0]} (by decide) (by decide +kernel)
  change (env base).code (base + 81) = some ({mn := .s .mov, ops := [.r 1 32, .imm 0]}, base + 86) at h
  rw [step, pc, h]
  rw [← pc]
  rfl

private theorem set86 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 86) :
    step (env base) u s = some (move s (base + 89) 1 (((s.reg 1 >>> 8) <<< 8) ||| W.ext (s.reg 17) 0 8), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 86 3 {mn := .s (.set .e), ops := [.r 1 8]} (by decide) (by decide +kernel)
  change (env base).code (base + 86) = some ({mn := .s (.set .e), ops := [.r 1 8]}, base + 89) at h
  rw [step, pc, h]
  rw [← pc]
  rfl

private theorem mov89 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 89) :
    step (env base) u s = some (move s (base + 92) 0 (s.reg 1), ⟨s.rip, 0, 0, false, []⟩) := by
  have h := decoded_at base 89 3 {mn := .s .mov, ops := [.r 0 64, .r 1 64]} (by decide) (by decide +kernel)
  change (env base).code (base + 89) = some ({mn := .s .mov, ops := [.r 0 64, .r 1 64]}, base + 92) at h
  rw [step, pc, h]
  rw [← pc]
  rfl

open ProcessorRun (RunWith)

-- A read permission can be instantiated with concrete Sail page permissions.
def ReadEvent (r : W → Nat → Prop) (e : Event) : Prop :=
  e.isStore = false ∧ (e.size = 0 ∨ r e.addr e.size)
abbrev ReadRun (r : W → Nat → Prop) := RunWith (ReadEvent r)

theorem ReadRun.one {r : W → Nat → Prop} {env : Env} {s out : State} {e : Event}
    (h : ∀ u, step env u s = some (out,e)) (ok : ReadEvent r e) : ReadRun r env s out :=
  RunWith.one h ok

def Readable (r : W → Nat → Prop) (width : Nat) (ptr : W) : Nat → Prop
  | 0 => True
  | n+1 => r ptr width ∧ Readable r width (ptr + BitVec.ofNat 64 width) n

open ProcessorRun (zeroState retState)

def Frame (s out : State) : Prop :=
  out.mem = s.mem ∧ ∀ l, l ∈ [3,4,5,6,7,12,13,14,15] → out.reg l = s.reg l

def Returned (s : State) (value : W) (out : State) : Prop :=
  out.reg 0 = value ∧ out.mem = s.mem ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧
  out.reg 4 = s.reg 4 + 8 ∧ ∀ l, l ∈ [3,5,6,7,12,13,14,15] → out.reg l = s.reg l

private theorem ret35 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 35) :
    step (env base) u s = some (retState s, ⟨s.rip, s.reg 4, 8, false, []⟩) := by
  have h := decoded_at base 35 1 {mn := .s .ret} (by decide) (by decide +kernel)
  change (env base).code (base + 35) = some ({mn := .s .ret}, base + 36) at h
  exact ProcessorRun.ret (env base) s u (base + 36) (pc ▸ h)

private theorem ret69 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 69) :
    step (env base) u s = some (retState s, ⟨s.rip, s.reg 4, 8, false, []⟩) := by
  have h := decoded_at base 69 1 {mn := .s .ret} (by decide) (by decide +kernel)
  change (env base).code (base + 69) = some ({mn := .s .ret}, base + 70) at h
  exact ProcessorRun.ret (env base) s u (base + 70) (pc ▸ h)

private theorem ret92 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base + 92) :
    step (env base) u s = some (retState s, ⟨s.rip, s.reg 4, 8, false, []⟩) := by
  have h := decoded_at base 92 1 {mn := .s .ret} (by decide) (by decide +kernel)
  change (env base).code (base + 92) = some ({mn := .s .ret}, base + 93) at h
  exact ProcessorRun.ret (env base) s u (base + 93) (pc ▸ h)

private theorem reject33 (r : W → Nat → Prop) (base : W) (s : State) (pc : s.rip = base + 33)
    (stack : r (s.reg 4) 8) :
    ∃ out, ReadRun r (env base) s out ∧ Returned s 0 out := by
  have h := decoded_at base 33 2 {mn := .s .xor, ops := [.r 0 32, .r 0 32]} (by decide) (by decide +kernel)
  change (env base).code (base + 33) = some ({mn := .s .xor, ops := [.r 0 32, .r 0 32]}, base + 35) at h
  have a := ReadRun.one (r := r) (fun u => ProcessorRun.xor0 (env base) s u (base + 35) (pc ▸ h)) ⟨rfl,Or.inl rfl⟩
  have b := ReadRun.one (r := r) (fun u => ret35 base (zeroState s (base + 35)) u rfl) ⟨rfl,Or.inr (by simpa [zeroState] using stack)⟩
  exact ⟨_, a.trans b, by simp [Returned, retState, zeroState]⟩

private theorem reject67 (r : W → Nat → Prop) (base : W) (s : State) (pc : s.rip = base + 67)
    (stack : r (s.reg 4) 8) :
    ∃ out, ReadRun r (env base) s out ∧ Returned s 0 out := by
  have h := decoded_at base 67 2 {mn := .s .xor, ops := [.r 0 32, .r 0 32]} (by decide) (by decide +kernel)
  change (env base).code (base + 67) = some ({mn := .s .xor, ops := [.r 0 32, .r 0 32]}, base + 69) at h
  have a := ReadRun.one (r := r) (fun u => ProcessorRun.xor0 (env base) s u (base + 69) (pc ▸ h)) ⟨rfl,Or.inl rfl⟩
  have b := ReadRun.one (r := r) (fun u => ret69 base (zeroState s (base + 69)) u rfl) ⟨rfl,Or.inr (by simpa [zeroState] using stack)⟩
  exact ⟨_, a.trans b, by simp [Returned, retState, zeroState]⟩

private theorem finish (r : W → Nat → Prop) (base : W) (s : State) (pc : s.rip = base + 78)
    (stack : r (s.reg 4) 8) :
    ∃ out, ReadRun r (env base) s out ∧ Returned s (W.ofBool (s.reg 1 = 0)) out := by
  let s1 := testState s (base + 81)
  let s2 := move s1 (base + 86) 1 0
  let s3 := move s2 (base + 89) 1 (((s2.reg 1 >>> 8) <<< 8) ||| W.ext (s2.reg 17) 0 8)
  let s4 := move s3 (base + 92) 0 (s3.reg 1)
  have a : ReadRun r (env base) s s1 := .one (fun u => test78 base s u pc) ⟨rfl,Or.inl rfl⟩
  have b : ReadRun r (env base) s1 s2 := .one (fun u => imm81 base s1 u rfl) ⟨rfl,Or.inl rfl⟩
  have c : ReadRun r (env base) s2 s3 := .one (fun u => set86 base s2 u rfl) ⟨rfl,Or.inl rfl⟩
  have d : ReadRun r (env base) s3 s4 := .one (fun u => mov89 base s3 u rfl) ⟨rfl,Or.inl rfl⟩
  have e := ReadRun.one (r := r) (fun u => ret92 base s4 u rfl) ⟨rfl,Or.inr (by simpa [s4,s3,s2,s1,move,testState,setAll] using stack)⟩
  refine ⟨_, a.trans (b.trans (c.trans (d.trans e))), ?_⟩
  by_cases z : s.reg 1 = 0#64 <;>
    simp [Returned, s4, s3, s2, s1, move, testState, retState, setAll, W.ofBool, W.ext, z]

private theorem Frame.trans {s mid out : State} (a : Frame s mid) (b : Frame mid out) : Frame s out :=
  ⟨b.1.trans a.1, fun l h => (b.2 l h).trans (a.2 l h)⟩

private theorem Returned.before {s mid out : State} {value : W}
    (f : Frame s mid) (r : Returned mid value out) : Returned s value out := by
  obtain ⟨v,m,pc,sp,rs⟩ := r
  have stack := f.2 4 (by simp)
  exact ⟨v, m.trans f.1, by simpa [f.1, stack] using pc, by simpa [stack] using sp,
    fun l h => (rs l h).trans (f.2 l (by
      rcases List.mem_cons.mp h with h3 | rest
      · exact List.mem_cons.mpr (Or.inl h3)
      · exact List.mem_cons_of_mem 3 (List.mem_cons_of_mem 4 rest)))⟩

private theorem start (r : W → Nat → Prop) (base : W) (s : State) (pc : s.rip = base) :
    ∃ out, ReadRun r (env base) s out ∧ Frame s out ∧ out.reg 9 = 0 ∧ out.reg 1 = s.reg 1 ∧ out.reg 2 = s.reg 2 ∧
      out.rip = (if s.reg 6 = 0 then base + 78 else base + 11) := by
  let s1 : State := ⟨setAll s.reg [(8,0),(16,0),(19,0),(17,1),(18,0)], s.mem, base+3⟩
  let s2 := move s1 (base+6) 9 (s1.reg 8)
  let s3 := compareState s2 (base+9) 64 (s2.reg 9) (s2.reg 6)
  let out : State := {s3 with rip := if s3.reg 16 = 0 then base+78 else base+11}
  have a : ReadRun r (env base) s s1 := .one (fun u => xor8 base s u pc) ⟨rfl,Or.inl rfl⟩
  have b : ReadRun r (env base) s1 s2 := .one (fun u => mov9 base s1 u rfl) ⟨rfl,Or.inl rfl⟩
  have c : ReadRun r (env base) s2 s3 := .one (fun u => cmp9 base s2 u rfl) ⟨rfl,Or.inl rfl⟩
  have d : ReadRun r (env base) s3 out := .one (fun u => jae base s3 u rfl) ⟨rfl,Or.inl rfl⟩
  refine ⟨out, a.trans (b.trans (c.trans d)), ?_, ?_, ?_, ?_, ?_⟩
  · simp [Frame, out, s3, s2, s1, move, compareState, setAll]
  · simp [out, s3, s2, s1, move, compareState, setAll]
  · simp [out, s3, s2, s1, move, compareState, setAll]
  · simp [out, s3, s2, s1, move, compareState, setAll]
  · have bound := (s.reg 6).isLt
    by_cases z : s.reg 6 = 0#64
    · simp [out, s3, s2, s1, move, compareState, setAll, Op.eval, W.ofBool, z]
    · have nz : (s.reg 6).toNat ≠ 0 := by
        intro h
        apply z
        exact BitVec.eq_of_toNat_eq h
      have pos : 0 < (s.reg 6).toNat := by omega
      simp [out, s3, s2, s1, move, compareState, setAll, Op.eval, W.ofBool,
        Nat.mod_eq_of_lt bound, pos, z]

private theorem next (r : W → Nat → Prop) (base : W) (s : State) (pc : s.rip = base + 11) :
    ∃ out, ReadRun r (env base) s out ∧ Frame s out ∧ out.reg 8 = s.reg 9 + 1 ∧
      out.reg 9 = s.reg 9 ∧ out.reg 10 = s.reg 2 ∧ out.reg 2 = s.reg 2 ∧
      out.reg 1 = s.reg 1 ∧ out.rip = (if s.reg 1 = 0 then base + 33 else base + 23) := by
  let s1 := move s (base + 15) 8 (s.reg 9 + 1)
  let s2 := move s1 (base + 18) 10 (s1.reg 2)
  let s3 := testState s2 (base + 21)
  let out : State := {s3 with rip := if s3.reg 17 = 0 then base + 23 else base + 33}
  have a : ReadRun r (env base) s s1 := .one (fun u => lea8 base s u pc) ⟨rfl,Or.inl rfl⟩
  have b : ReadRun r (env base) s1 s2 := .one (fun u => mov10 base s1 u rfl) ⟨rfl,Or.inl rfl⟩
  have c : ReadRun r (env base) s2 s3 := .one (fun u => test1 base s2 u rfl) ⟨rfl,Or.inl rfl⟩
  have d : ReadRun r (env base) s3 out := .one (fun u => je21 base s3 u rfl) ⟨rfl,Or.inl rfl⟩
  refine ⟨out, a.trans (b.trans (c.trans d)), ?_⟩
  by_cases z : s.reg 1 = 0#64 <;>
    simp [Frame, out, s3, s2, s1, move, testState, setAll, W.ofBool, z]

private theorem advance (r : W → Nat → Prop) (base : W) (s : State) (pc : s.rip = base + 23) :
    ∃ out, ReadRun r (env base) s out ∧ Frame s out ∧ out.rip = base + 36 ∧
      out.reg 8 = s.reg 8 ∧ out.reg 9 = s.reg 9 ∧ out.reg 10 = s.reg 10 ∧
      out.reg 2 = s.reg 10 + 8 ∧ out.reg 1 = s.reg 1 + (-1) := by
  let s1 := move s (base + 27) 2 (s.reg 10 + 8)
  let s2 := move s1 (base + 31) 1 (s1.reg 1 + (-1))
  let out : State := {s2 with rip := base + 36}
  have a : ReadRun r (env base) s s1 := .one (fun u => lea2 base s u pc) ⟨rfl,Or.inl rfl⟩
  have b : ReadRun r (env base) s1 s2 := .one (fun u => lea1 base s1 u rfl) ⟨rfl,Or.inl rfl⟩
  have c : ReadRun r (env base) s2 out := .one (fun u => jmp31 base s2 u rfl) ⟨rfl,Or.inl rfl⟩
  exact ⟨out, a.trans (b.trans c), by simp [Frame, out, s2, s1, move]⟩

private theorem byte_compare (t : Byte) (k : W) (small : k.toNat < 256) :
    W.ext (W.ext (BitVec.ofNat 64 t.toNat) 0 32 - k) 0 32 = 0#64 ↔ t.toNat = k.toNat := by
  have bound := t.isLt
  simp only [← BitVec.toNat_inj, W.ext, BitVec.toNat_ofNat, BitVec.toNat_sub,
    Nat.shiftRight_zero]
  omega

def Stable (s out : State) : Prop :=
  Frame s out ∧ out.reg 1 = s.reg 1 ∧ out.reg 2 = s.reg 2 ∧ out.reg 8 = s.reg 8

private theorem Stable.trans {s mid out : State} (a : Stable s mid) (b : Stable mid out) : Stable s out :=
  ⟨a.1.trans b.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩

private theorem tag (r : W → Nat → Prop) (base : W) (s : State) (pc : s.rip = base + 36)
    (tagPermit : r (s.reg 7 + s.reg 9) 1) :
    ∃ out, ReadRun r (env base) s out ∧ Stable s out ∧ out.reg 10 = s.reg 10 ∧
      out.rip = (if (s.mem (s.reg 7 + s.reg 9)).toNat = 127 ∨
        (s.mem (s.reg 7 + s.reg 9)).toNat = 125 then base + 53 else base + 70) := by
  let t := s.mem (s.reg 7 + s.reg 9)
  let s1 := move s (base + 41) 9 (BitVec.ofNat 64 t.toNat)
  let s2 := compareState s1 (base + 45) 32 (W.ext (s1.reg 9) 0 32) 127
  let s3 : State := {s2 with rip := if s2.reg 17 = 0 then base + 47 else base + 53}
  have a : ReadRun r (env base) s s1 := .one (fun u => tag36 base s u pc) ⟨rfl,Or.inr (by simpa using tagPermit)⟩
  have b : ReadRun r (env base) s1 s2 := .one (fun u => cmp41 base s1 u rfl) ⟨rfl,Or.inl rfl⟩
  have c : ReadRun r (env base) s2 s3 := .one (fun u => je45 base s2 u rfl) ⟨rfl,Or.inl rfl⟩
  have first := a.trans (b.trans c)
  have st : Stable s s3 := by simp [Stable, Frame, s3, s2, s1, move, compareState, setAll]
  have flag : s2.reg 17 = W.ofBool (t.toNat = 127) := by
    change W.ofBool (W.ext (W.ext (BitVec.ofNat 64 t.toNat) 0 32 - 127#64) 0 32 = 0#64) = _
    simp only [byte_compare t 127#64 (by decide)]
    rfl
  by_cases same : t.toNat = 127
  · refine ⟨s3, first, st, by simp [s3, s2, s1, compareState, move, setAll], ?_⟩
    simp [s3, flag, W.ofBool, same, t]
  · have pc3 : s3.rip = base + 47 := by simp [s3, flag, W.ofBool, same]
    let s4 := compareState s3 (base + 51) 32 (W.ext (s3.reg 9) 0 32) 125
    let s5 : State := {s4 with rip := if s4.reg 17 ≠ 0 then base + 53 else base + 70}
    have d : ReadRun r (env base) s3 s4 := .one (fun u => cmp47 base s3 u pc3) ⟨rfl,Or.inl rfl⟩
    have e : ReadRun r (env base) s4 s5 := .one (fun u => jne51 base s4 u rfl) ⟨rfl,Or.inl rfl⟩
    refine ⟨s5, first.trans (d.trans e), ?_, ?_, ?_⟩
    · simp [Stable, Frame, s5, s4, s3, s2, s1, move, compareState, setAll]
    · simp [s5, s4, s3, s2, s1, move, compareState, setAll]
    · have flag2 : s4.reg 17 = W.ofBool (t.toNat = 125) := by
        change W.ofBool (W.ext (W.ext (BitVec.ofNat 64 t.toNat) 0 32 - 125#64) 0 32 = 0#64) = _
        simp only [byte_compare t 125#64 (by decide)]
        rfl
      by_cases last : t.toNat = 125 <;> simp [s5, flag2, W.ofBool, same, last, t]

private theorem word_ext (x : W) : W.ext x 0 64 = x := by
  simp only [W.ext, Nat.shiftRight_zero, Nat.mod_eq_of_lt x.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem word_compare (x y : W) : W.ext (x-y) 0 64 = 0#64 ↔ x.toNat = y.toNat := by
  rw [word_ext, BitVec.sub_eq_iff_eq_add, BitVec.zero_add, BitVec.toNat_inj]

private theorem narrow (r : W → Nat → Prop) (base : W) (s : State) (pc : s.rip = base + 53)
    (argPermit : r (s.reg 10) 8) :
    ∃ out, ReadRun r (env base) s out ∧ Stable s out ∧
      out.rip = (if (s.mem.word (s.reg 10) 8 0).toNat < 2^32 then base + 70 else base + 67) := by
  let x := s.mem.word (s.reg 10) 8 0
  let s1 := move s (base + 56) 10 x
  let s2 := move s1 (base + 62) 11 0xffffffff
  let s3 := compareState s2 (base + 65) 64 (s2.reg 10) (s2.reg 11)
  let out : State := {s3 with rip := if s3.reg 16 ||| s3.reg 17 = 0 then base + 67 else base + 70}
  have a : ReadRun r (env base) s s1 := .one (fun u => load53 base s u pc) ⟨rfl,Or.inr (by simpa using argPermit)⟩
  have b : ReadRun r (env base) s1 s2 := .one (fun u => imm56 base s1 u rfl) ⟨rfl,Or.inl rfl⟩
  have c : ReadRun r (env base) s2 s3 := .one (fun u => cmp62 base s2 u rfl) ⟨rfl,Or.inl rfl⟩
  have d : ReadRun r (env base) s3 out := .one (fun u => jbe65 base s3 u rfl) ⟨rfl,Or.inl rfl⟩
  refine ⟨out, a.trans (b.trans (c.trans d)), ?_, ?_⟩
  · simp [Stable, Frame, out, s3, s2, s1, move, compareState, setAll]
  · have carry : s3.reg 16 = W.ofBool (x.toNat < 4294967295) := by
      simp [s3, s2, s1, compareState, move, setAll, Op.eval, Nat.mod_eq_of_lt x.isLt]
    have zero : s3.reg 17 = W.ofBool (x.toNat = 4294967295) := by
      simp [s3, s2, s1, compareState, move, setAll, word_compare]
    change (if s3.reg 16 ||| s3.reg 17 = 0 then base + 67 else base + 70) =
      (if x.toNat < 2^32 then base + 70 else base + 67)
    rw [carry, zero]
    by_cases lt : x.toNat < 4294967295
    · have good : x.toNat < 2^32 := by omega
      have ne : x.toNat ≠ 4294967295 := by omega
      simp [W.ofBool, lt, good, ne]
    · by_cases eq : x.toNat = 4294967295
      · simp [W.ofBool, eq]
      · have bad : ¬ x.toNat < 2^32 := by omega
        simp [W.ofBool, lt, eq, bad]

private theorem again (r : W → Nat → Prop) (base : W) (s : State) (pc : s.rip = base + 70) :
    ∃ out, ReadRun r (env base) s out ∧ Stable s out ∧ out.reg 9 = s.reg 8 ∧
      out.rip = (if (s.reg 8).toNat < (s.reg 6).toNat then base + 11 else base + 78) := by
  let s1 := move s (base + 73) 9 (s.reg 8)
  let s2 := compareState s1 (base + 76) 64 (s1.reg 9) (s1.reg 6)
  let out : State := {s2 with rip := if s2.reg 16 = 0 then base + 78 else base + 11}
  have a : ReadRun r (env base) s s1 := .one (fun u => mov70 base s u pc) ⟨rfl,Or.inl rfl⟩
  have b : ReadRun r (env base) s1 s2 := .one (fun u => cmp73 base s1 u rfl) ⟨rfl,Or.inl rfl⟩
  have c : ReadRun r (env base) s2 out := .one (fun u => jb76 base s2 u rfl) ⟨rfl,Or.inl rfl⟩
  refine ⟨out, a.trans (b.trans c), ?_, ?_, ?_⟩
  · simp [Stable, Frame, out, s2, s1, move, compareState, setAll]
  · simp [out, s2, s1, move, compareState, setAll]
  · have carry : s2.reg 16 = W.ofBool ((s.reg 8).toNat < (s.reg 6).toNat) := by
      simp [s2, s1, compareState, move, setAll, Op.eval,
        Nat.mod_eq_of_lt (s.reg 8).isLt, Nat.mod_eq_of_lt (s.reg 6).isLt]
    by_cases lt : (s.reg 8).toNat < (s.reg 6).toNat <;> simp [out, carry, W.ofBool, lt]

def fits (t : Byte) (x : W) : Bool :=
  if t.toNat = 127 ∨ t.toNat = 125 then decide (x.toNat < 2^32) else true

private theorem probe (r : W → Nat → Prop) (base : W) (s : State) (pc : s.rip = base + 36)
    (tagPermit : r (s.reg 7 + s.reg 9) 1) (argPermit : r (s.reg 10) 8) :
    ∃ out, ReadRun r (env base) s out ∧ Stable s out ∧
      out.rip = (if fits (s.mem (s.reg 7 + s.reg 9)) (s.mem.word (s.reg 10) 8 0)
        then base + 70 else base + 67) := by
  obtain ⟨s1, run, stable, arg, pc1⟩ := tag r base s pc tagPermit
  by_cases narrowTag : (s.mem (s.reg 7 + s.reg 9)).toNat = 127 ∨
      (s.mem (s.reg 7 + s.reg 9)).toNat = 125
  · have entry : s1.rip = base + 53 := by simpa [narrowTag] using pc1
    obtain ⟨s2, step, rest, pc2⟩ := narrow r base s1 entry (by simpa [arg] using argPermit)
    exact ⟨s2, run.trans step, stable.trans rest,
      by simpa [fits, narrowTag, stable.1.1, arg] using pc2⟩
  · exact ⟨s1, run, stable, by simpa [fits, narrowTag] using pc1⟩

def bytesAt (m : Mem) (ptr : W) : List Byte → Prop
  | [] => True
  | t :: ts => m ptr = t ∧ bytesAt m (ptr + 1) ts

def wordsAt (m : Mem) (ptr : W) : List W → Prop
  | [] => True
  | x :: xs => m.word ptr 8 0 = x ∧ wordsAt m (ptr + 8) xs

def accepts : List Byte → List W → Bool
  | [], xs => xs.isEmpty
  | _ :: _, [] => false
  | t :: ts, x :: xs => fits t x && accepts ts xs

private theorem accepts_eq (ts : List Byte) (xs : List W) :
    accepts ts xs = RuntimeArguments.accepts (ts.map BitVec.toNat) (xs.map BitVec.toNat) := by
  induction ts generalizing xs with
  | nil => cases xs <;> simp [accepts, RuntimeArguments.accepts, RuntimeArguments.eqb]
  | cons t ts ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp [accepts, RuntimeArguments.accepts, RuntimeArguments.eqb, RuntimeArguments.ltb,
        fits, ih, cond_eq_ite]

private theorem word_zero (n : Nat) (small : n < 2^64) :
    BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
  simp [← BitVec.toNat_inj, Nat.mod_eq_of_lt small]

private theorem word_succ (n : Nat) : BitVec.ofNat 64 (n+1) = BitVec.ofNat 64 n + 1 := by
  rw [BitVec.ofNat_add]
  rfl

private theorem word_pred (n : Nat) : BitVec.ofNat 64 (n+1) + (-1) = BitVec.ofNat 64 n := by
  rw [word_succ, BitVec.add_assoc]
  simp

private theorem scan (r : W → Nat → Prop) (base ptr : W) (count i : Nat) (s : State)
    (ts : List Byte) (xs : List W) (arg : W)
    (lengths : i + ts.length = count) (bound : count < 2^64) (argBound : xs.length < 2^64)
    (entry : s.rip = if i < count then base + 11 else base + 78)
    (index : s.reg 9 = BitVec.ofNat 64 i) (limit : s.reg 6 = BitVec.ofNat 64 count)
    (paramsPtr : s.reg 7 = ptr) (argsPtr : s.reg 2 = arg)
    (argsLen : s.reg 1 = BitVec.ofNat 64 xs.length)
    (params : bytesAt s.mem (ptr + BitVec.ofNat 64 i) ts) (args : wordsAt s.mem arg xs)
    (stack : r (s.reg 4) 8)
    (paramReads : Readable r 1 (ptr + BitVec.ofNat 64 i) ts.length)
    (argReads : Readable r 8 arg xs.length) :
    ∃ out, ReadRun r (env base) s out ∧ Returned s (BitVec.ofNat 64 (accepts ts xs).toNat) out := by
  induction ts generalizing i s xs arg with
  | nil =>
    have done : i = count := by simpa using lengths
    have endPc : s.rip = base + 78 := by simpa [done] using entry
    obtain ⟨out, run, ret⟩ := finish r base s endPc stack
    refine ⟨out, run, ?_⟩
    have value : W.ofBool (s.reg 1 = 0) = BitVec.ofNat 64 (accepts [] xs).toNat := by
      have zero : s.reg 1 = 0#64 ↔ xs.length = 0 := by rw [argsLen]; exact word_zero _ argBound
      cases xs <;> simp [accepts, W.ofBool, zero]
    exact value ▸ ret
  | cons t ts ih =>
    have inside : i < count := by simp only [List.length_cons] at lengths; omega
    have pc : s.rip = base + 11 := by simpa [inside] using entry
    obtain ⟨s1, run1, frame1, r8, r9, r10, r2, r1, pc1⟩ := next r base s pc
    cases xs with
    | nil =>
      have rejectPc : s1.rip = base + 33 := by simpa [argsLen] using pc1
      obtain ⟨out, run, ret⟩ := reject33 r base s1 rejectPc (by simpa [frame1.2 4 (by simp)] using stack)
      exact ⟨out, run1.trans run, by simpa [accepts] using Returned.before frame1 ret⟩
    | cons x xs =>
      have nonzero : s.reg 1 ≠ 0#64 := by
        intro z
        rw [argsLen] at z
        have impossible := (word_zero _ argBound).mp z
        simp at impossible
      have advancePc : s1.rip = base + 23 := by simpa [nonzero] using pc1
      obtain ⟨s2, run2, frame2, pc2, r8', r9', r10', r2', r1'⟩ := advance r base s1 advancePc
      obtain ⟨s3, run3, stable3, pc3⟩ := probe r base s2 pc2 (by
        simpa [frame2.2 7 (by simp),frame1.2 7 (by simp),r9',r9,index,paramsPtr] using paramReads.1)
        (by simpa [r10',r10,argsPtr] using argReads.1)
      have tagRead : s2.mem (s2.reg 7 + s2.reg 9) = t := by
        simpa [frame2.1, frame1.1, frame2.2 7 (by simp), frame1.2 7 (by simp),
          r9', r9, index, paramsPtr] using params.1
      have wordRead : s2.mem.word (s2.reg 10) 8 0 = x := by
        simpa [frame2.1, frame1.1, r10', r10, argsPtr] using args.1
      rw [tagRead, wordRead] at pc3
      have first := run1.trans (run2.trans run3)
      have frames := frame1.trans (frame2.trans stable3.1)
      cases good : fits t x with
      | false =>
        have rejectPc : s3.rip = base + 67 := by simpa [good] using pc3
        obtain ⟨out, run, ret⟩ := reject67 r base s3 rejectPc (by simpa [frames.2 4 (by simp)] using stack)
        exact ⟨out, first.trans run, by simpa [accepts, good] using Returned.before frames ret⟩
      | true =>
        have againPc : s3.rip = base + 70 := by simpa [good] using pc3
        obtain ⟨s4, run4, stable4, idx4, pc4⟩ := again r base s3 againPc
        have frame := frames.trans stable4.1
        have newIndex : s3.reg 8 = BitVec.ofNat 64 (i+1) := by
          rw [stable3.2.2.2, r8', r8, index, word_succ]
        have countReg : s3.reg 6 = BitVec.ofNat 64 count := (frames.2 6 (by simp)).trans limit
        have indexBound : i+1 < 2^64 := by simp only [List.length_cons] at lengths; omega
        have nextPc : s4.rip = if i+1 < count then base + 11 else base + 78 := by
          simpa [newIndex, countReg, Nat.mod_eq_of_lt indexBound, Nat.mod_eq_of_lt bound] using pc4
        have nextIndex : s4.reg 9 = BitVec.ofNat 64 (i+1) := idx4.trans newIndex
        have nextLimit : s4.reg 6 = BitVec.ofNat 64 count := (frame.2 6 (by simp)).trans limit
        have nextParams : s4.reg 7 = ptr := (frame.2 7 (by simp)).trans paramsPtr
        have nextArgs : s4.reg 2 = arg + 8 := by
          rw [stable4.2.2.1, stable3.2.2.1, r2', r10, argsPtr]
        have nextLen : s4.reg 1 = BitVec.ofNat 64 xs.length := by
          rw [stable4.2.1, stable3.2.1, r1', r1, argsLen, List.length_cons, word_pred]
        have nextBytes : bytesAt s4.mem (ptr + BitVec.ofNat 64 (i+1)) ts := by
          rw [frame.1, word_succ, ← BitVec.add_assoc]
          exact params.2
        have nextWords : wordsAt s4.mem (arg+8) xs := by rw [frame.1]; exact args.2
        obtain ⟨out, run, ret⟩ := ih (i+1) s4 xs (arg+8) (by simp only [List.length_cons] at lengths; omega)
          (by simp only [List.length_cons] at argBound; omega) nextPc nextIndex nextLimit nextParams
          nextArgs nextLen nextBytes nextWords (by simpa [frame.2 4 (by simp)] using stack)
          (by rw [word_succ,← BitVec.add_assoc]; exact paramReads.2) argReads.2
        exact ⟨out, first.trans (run4.trans run), by simpa [accepts, good] using Returned.before frame ret⟩

-- Every input list represented by the machine state terminates with the
-- specification's Boolean, without stores, and returns through the caller's stack.
private theorem native (r : W → Nat → Prop) (base : W) (s : State) (ts : List Byte) (xs : List W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base)
    (params : bytesAt s.mem (s.reg 7) ts) (args : wordsAt s.mem (s.reg 2) xs)
    (paramsLen : s.reg 6 = BitVec.ofNat 64 ts.length) (argsLen : s.reg 1 = BitVec.ofNat 64 xs.length)
    (paramBound : ts.length < 2^64) (argBound : xs.length < 2^64)
    (stack : r (s.reg 4) 8)
    (paramReads : Readable r 1 (s.reg 7) ts.length)
    (argReads : Readable r 8 (s.reg 2) xs.length) (u : Nat → Loc → W) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out, es) ∧
      Returned s (BitVec.ofNat 64 (accepts ts xs).toNat) out ∧ ∀ e ∈ es, ReadEvent r e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨mid, first, frame, idx, r1, r2, entry⟩ := start r base s pc
  have zero : s.reg 6 = 0#64 ↔ ts.length = 0 := by rw [paramsLen]; exact word_zero _ paramBound
  have nextPc : mid.rip = if 0 < ts.length then base + 11 else base + 78 := by
    by_cases z : ts.length = 0 <;> simpa [zero, z, Nat.pos_iff_ne_zero] using entry
  obtain ⟨out, rest, ret⟩ := scan r base (s.reg 7) ts.length 0 mid ts xs (s.reg 2)
    (by simp) paramBound argBound nextPc idx ((frame.2 6 (by simp)).trans paramsLen)
    (frame.2 7 (by simp)) r2 (r1.trans argsLen)
    (by simpa [frame.1] using params) (by simpa [frame.1] using args)
    (by simpa [frame.2 4 (by simp)] using stack) (by simpa using paramReads) argReads
  obtain ⟨n, es, execution, readonly⟩ := (first.trans rest) u
  exact ⟨n, out, es, ProcessorRun.run_loaded bs base Observer.standard n u s out es loaded execution
    (fun e he => by simp [Isa.Link.Misses, ((readonly e he).1)]), Returned.before frame ret,
    fun e he => ⟨readonly e he,ProcessorRun.run_inside bs base Observer.standard n u s out es execution e he⟩⟩

-- Read rights for an indexed array, with processor-word address arithmetic.
private theorem readable_of_index (r : W → Nat → Prop) (width : Nat) (ptr : W) (n : Nat)
    (rights : ∀ j < n, r (ptr + BitVec.ofNat 64 (width*j)) width) :
    Readable r width ptr n := by
  induction n generalizing ptr with
  | zero => trivial
  | succ n ih =>
    refine ⟨by simpa using rights 0 (by omega), ?_⟩
    apply ih
    intro j hj
    have h := rights (j+1) (by omega)
    have address : ptr + BitVec.ofNat 64 (width*(j+1)) =
        (ptr+BitVec.ofNat 64 width)+BitVec.ofNat 64 (width*j) := by
      rw [show width*(j+1) = width+width*j by simp [Nat.mul_add,Nat.add_comm], BitVec.ofNat_add,BitVec.add_assoc]
    simpa only [address] using h

-- Exactly the caller's return word, parameter bytes and argument words.
def Reads (s : State) (params args : Nat) (a : W) (size : Nat) : Prop :=
  (a = s.reg 4 ∧ size = 8) ∨
  (∃ j < params, a = s.reg 7 + BitVec.ofNat 64 j ∧ size = 1) ∨
  (∃ j < args, a = s.reg 2 + BitVec.ofNat 64 (8*j) ∧ size = 8)

theorem traced (base : W) (s : State) (ts : List Byte) (xs : List W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base)
    (params : bytesAt s.mem (s.reg 7) ts) (args : wordsAt s.mem (s.reg 2) xs)
    (paramsLen : s.reg 6 = BitVec.ofNat 64 ts.length) (argsLen : s.reg 1 = BitVec.ofNat 64 xs.length)
    (paramBound : ts.length < 2^64) (argBound : xs.length < 2^64) (u : Nat → Loc → W) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out, es) ∧
      Returned s (BitVec.ofNat 64 (RuntimeArguments.accepts (ts.map BitVec.toNat)
        (xs.map BitVec.toNat)).toNat) out ∧ ∀ e ∈ es, ReadEvent (Reads s ts.length xs.length) e ∧ (ProcessorRun.image bs).Runs base e := by
  have stack : Reads s ts.length xs.length (s.reg 4) 8 := Or.inl ⟨rfl,rfl⟩
  have parameters : Readable (Reads s ts.length xs.length) 1 (s.reg 7) ts.length := by
    apply readable_of_index
    intro j hj
    exact Or.inr (Or.inl ⟨j,hj,by simp,rfl⟩)
  have arguments : Readable (Reads s ts.length xs.length) 8 (s.reg 2) xs.length := by
    apply readable_of_index
    intro j hj
    exact Or.inr (Or.inr ⟨j,hj,rfl,rfl⟩)
  simpa only [accepts_eq] using native (Reads s ts.length xs.length) base s ts xs loaded pc params args
    paramsLen argsLen paramBound argBound stack parameters arguments u

theorem result (base : W) (s : State) (ts : List Byte) (xs : List W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base)
    (params : bytesAt s.mem (s.reg 7) ts) (args : wordsAt s.mem (s.reg 2) xs)
    (paramsLen : s.reg 6 = BitVec.ofNat 64 ts.length) (argsLen : s.reg 1 = BitVec.ofNat 64 xs.length)
    (paramBound : ts.length < 2^64) (argBound : xs.length < 2^64) (u : Nat → Loc → W) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out, es) ∧
      Returned s (BitVec.ofNat 64 (RuntimeArguments.accepts (ts.map BitVec.toNat)
        (xs.map BitVec.toNat)).toNat) out ∧ ∀ e ∈ es, e.isStore = false := by
  obtain ⟨n,out,es,ran,ret,safe⟩ := traced base s ts xs loaded pc params args
    paramsLen argsLen paramBound argBound u
  exact ⟨n,out,es,ran,ret,fun e he => (safe e he).1.1⟩

#print axioms traced
#print axioms result
end ProcessorArguments
