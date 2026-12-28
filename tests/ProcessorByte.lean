-- SPDX-License-Identifier: Apache-2.0
import Isa.X86.Decode
import Isa.Sem
open Isa Isa.Core Isa.X86 Isa.X86.Dec
namespace ProcessorByte
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

-- Include runtime encodings, high-byte aliases, REX register extension, and
-- unsigned immediate boundaries. The Sail family proofs quantify over all rows.
def examples : List (Bytes × Instr) := [
  ([0x40,0x80,0xff,0x45], sI .cmp [.r 7 8, .imm 0x45]),
  ([0x40,0x80,0xff,0x6a], sI .cmp [.r 7 8, .imm 0x6a]),
  ([0x80,0xfa,0x02], sI .cmp [.r 2 8, .imm 2]),
  ([0x80,0xfc,0x80], sI .cmp [.r 16 8, .imm 0x80]),
  ([0x40,0x80,0xfc,0x80], sI .cmp [.r 4 8, .imm 0x80]),
  ([0x41,0x80,0xff,0xff], sI .cmp [.r 15 8, .imm 0xff]),
  ([0x4f,0x80,0xf8,0x00], sI .cmp [.r 8 8, .imm 0]),
  ([0x84,0xc9], sI .test [.r 1 8, .r 1 8]),
  ([0x84,0xd2], sI .test [.r 2 8, .r 2 8]),
  ([0x45,0x84,0xd2], sI .test [.r 10 8, .r 10 8]),
  ([0x45,0x84,0xc0], sI .test [.r 8 8, .r 8 8]),
  ([0x40,0x84,0xf6], sI .test [.r 6 8, .r 6 8]),
  ([0x84,0xe7], sI .test [.r 19 8, .r 16 8]),
  ([0x40,0x84,0xe7], sI .test [.r 7 8, .r 4 8]),
  ([0x4f,0x84,0xe7], sI .test [.r 15 8, .r 12 8])]

theorem decoded : ∀ p ∈ examples, decode p.1 = some (p.2, p.1.length) := by
  decide +kernel

-- Truncation, LOCK, unsupported legacy prefixes, another /group, and memory
-- TEST are deliberately outside the two added register forms.
def rejected : List Bytes := [
  [0x80], [0x80,0xff], [0x40,0x80,0xff], [0x84], [0x45,0x84],
  [0xf0,0x80,0xff,0x45], [0xf0,0x84,0xc9],
  [0x66,0x80,0xff,0x45], [0xf2,0x84,0xc9], [0xf3,0x84,0xc9],
  [0x80,0xc0,0x45], [0x84,0x09]]

theorem rejects : ∀ bs ∈ rejected, decode bs = none := by decide +kernel

def byteReg (n : Fin 20) : E :=
  if n.val < 16 then (E.reg n).trunc 8 else (E.reg (n.val - 16)).ext 8 8

private theorem read_byte (n : Fin 20) :
    Operand.read 8 (.r n 8) = some (byteReg n) ∧
    (Operand.r n 8).width = some 8 := by
  by_cases h : n.val < 16 <;> simp [Operand.read, Operand.width, byteReg, h, n.isLt, okWidth]

-- These equalities specify the entire micro-operation: only the four modelled
-- flags change, with no operand write, memory access, jump or undefined value.
theorem cmp_effect (n : Fin 20) (v : W) :
    sem (sI .cmp [.r n 8, .imm v]) = some
      ({ sets := subFlags 8 (byteReg n) (.c (W.ext v 0 8)) (.c 0)
          (.sub (byteReg n) (.c (W.ext v 0 8))) } : Micro) := by
  unfold sem
  change (binary (.r n 8) (.imm v) false (fun w a b =>
    (.sub a b, subFlags w a b (.c 0) (.sub a b)))).map _ = _
  simp only [binary, (read_byte n).1, (read_byte n).2, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem test_effect (n m : Fin 20) :
    sem (sI .test [.r n 8, .r m 8]) = some
      ({ sets := logicFlags 8 (.and (byteReg n) (byteReg m)) } : Micro) := by
  unfold sem
  change (binary (.r n 8) (.r m 8) false (fun w a b =>
    (.and a b, logicFlags w (.and a b)))).map _ = _
  simp only [binary, (read_byte n).1, (read_byte n).2, (read_byte m).1, Option.bind_eq_bind, Option.bind_some]
  rfl

#print axioms decoded
#print axioms rejects
#print axioms cmp_effect
#print axioms test_effect
end ProcessorByte
