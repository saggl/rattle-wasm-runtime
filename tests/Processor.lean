-- SPDX-License-Identifier: Apache-2.0
-- Compare the two byte lists checked against the ELF by tests/decoder.py.
import Isa.X86.Decode

open Isa.X86 Isa.X86.Dec

private def checkBytes (label : String) (code : List Nat)
    (expected : List (Nat × SMn)) : IO Unit := do
  let mut bs := code.map (BitVec.ofNat 8)
  for (size, op) in expected do
    let atByte := code.length - bs.length
    let some (inst, len) := decode bs
      | throw (IO.userError s!"{label} + {atByte}: undecodable")
    unless len == size && inst.mn == .s op do
      throw (IO.userError s!"{label} + {atByte}: unexpected {repr inst.mn}, length {len}")
    bs := bs.drop len
  unless bs.isEmpty do throw (IO.userError s!"{label}: trailing bytes")
  IO.println s!"{label}: matched {expected.length} instructions in {code.length} bytes"

-- The workflow inserts the byte literals from Arguments.lean and Relocate.lean here.
-- INPUTS

def main : IO Unit := do
  checkBytes "wasm::execute::accepts" arguments [
    (3,.xor), (3,.mov), (3,.cmp), (2,.jcc .ae),
    (4,.lea), (3,.mov), (3,.test), (2,.jcc .e),
    (4,.lea), (4,.lea), (2,.jmp), (2,.xor), (1,.ret),
    (5,.movzx), (4,.cmp), (2,.jcc .e), (4,.cmp), (2,.jcc .ne),
    (3,.mov), (6,.mov), (3,.cmp), (2,.jcc .be), (2,.xor), (1,.ret),
    (3,.mov), (3,.cmp), (2,.jcc .b), (3,.test), (5,.mov), (3,.set .e), (3,.mov), (1,.ret)]
  checkBytes "_start relocation loop" relocation [
    (7,.lea), (7,.lea), (7,.lea), (3,.cmp), (6,.jcc .e),
    (3,.mov), (4,.mov), (3,.add), (3,.add), (3,.mov), (4,.add), (5,.jmp)]
