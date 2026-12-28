-- SPDX-License-Identifier: Apache-2.0
-- Compare the two byte lists checked against the ELF by tests/decoder.py.
import Isa.X86.Decode
import Isa.Sem

open Isa.Core Isa.X86 Isa.X86.Dec

-- The workflow inserts the byte literals from Arguments.lean and Relocate.lean here.
-- INPUTS

-- Check instruction boundaries as well as register widths, addressing and branches.
private def matchesCode : Bytes → List (Nat × Instr) → Bool
  | bs, [] => bs.isEmpty
  | bs, (n, expected) :: rest =>
    -- Each exact slice can use Isa.X86.decode_append at any following address.
    match decode (bs.take n) with
    | none => false
    | some (inst, len) =>
      len == n && inst == expected && (sem inst).isSome &&
        matchesCode (bs.drop n) rest

private def ins (n : Nat) (op : SMn) (args : List Operand) : Nat × Instr :=
  (n, { mn := .s op, ops := args })

private def r (i : Nat) : Operand := .r i 64
private def d (i : Nat) : Operand := .r i 32

private def argumentSteps := [
  ins 3 .xor [d 8, d 8],
  ins 3 .mov [r 9, r 8],
  ins 3 .cmp [r 9, r 6],
  ins 2 (.jcc .ae) [.rel 67],
  ins 4 .lea [r 8, .mem {base := some 9, disp := 1}],
  ins 3 .mov [r 10, r 2],
  ins 3 .test [r 1, r 1],
  ins 2 (.jcc .e) [.rel 10],
  ins 4 .lea [r 2, .mem {base := some 10, disp := 8}],
  ins 4 .lea [r 1, .mem {base := some 1, disp := -1}],
  ins 2 .jmp [.rel 3],
  ins 2 .xor [d 0, d 0],
  ins 1 .ret [],
  ins 5 .movzx [d 9, .mem {base := some 7, index := some (9,1), size := 1}],
  ins 4 .cmp [d 9, .imm 127],
  ins 2 (.jcc .e) [.rel 6],
  ins 4 .cmp [d 9, .imm 125],
  ins 2 (.jcc .ne) [.rel 17],
  ins 3 .mov [r 10, .mem {base := some 10, size := 8}],
  ins 6 .mov [d 11, .imm 0xffffffff],
  ins 3 .cmp [r 10, r 11],
  ins 2 (.jcc .be) [.rel 3],
  ins 2 .xor [d 0, d 0],
  ins 1 .ret [],
  ins 3 .mov [r 9, r 8],
  ins 3 .cmp [r 9, r 6],
  ins 2 (.jcc .b) [.rel (-67)],
  ins 3 .test [r 1, r 1],
  ins 5 .mov [d 1, .imm 0],
  ins 3 (.set .e) [.r 1 8],
  ins 3 .mov [r 0, r 1],
  ins 1 .ret []]

private def relocationSteps := [
  ins 7 .lea [r 3, .mem {rel := true, disp := 0 - 0x4477f}],
  ins 7 .lea [r 6, .mem {rel := true, disp := 0x1000 - 0x44786}],
  ins 7 .lea [r 7, .mem {rel := true, disp := 0x2590 - 0x4478d}],
  ins 3 .cmp [r 6, r 7],
  ins 6 (.jcc .e) [.rel 25],
  ins 3 .mov [r 0, .mem {base := some 6, size := 8}],
  ins 4 .mov [r 1, .mem {base := some 6, disp := 16, size := 8}],
  ins 3 .add [r 0, r 3],
  ins 3 .add [r 1, r 3],
  ins 3 .mov [.mem {base := some 0, size := 8}, r 1],
  ins 4 .add [r 6, .imm 24],
  ins 5 .jmp [.rel (-34)]]

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem relocationDecoded :
    matchesCode (relocation.map (BitVec.ofNat 8)) relocationSteps = true := by decide +kernel
theorem argumentsDecoded :
    matchesCode (arguments.map (BitVec.ofNat 8)) argumentSteps = true := by decide +kernel

#print axioms relocationDecoded
#print axioms argumentsDecoded
