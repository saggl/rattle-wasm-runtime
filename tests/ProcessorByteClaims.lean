-- SPDX-License-Identifier: Apache-2.0
-- Expanded statements prevent changes to the encodings and full micro-effects.
import ProcessorByte
open Isa Isa.Core Isa.X86 Isa.X86.Dec ProcessorByte
attribute [local irreducible] byteReg

example : ∀ p ∈ [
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
  ([0x4f,0x84,0xe7], sI .test [.r 15 8, .r 12 8])], decode p.1 = some (p.2, p.1.length) :=
  @decoded

example : ∀ bs ∈ [
  [0x80], [0x80,0xff], [0x40,0x80,0xff], [0x84], [0x45,0x84],
  [0xf0,0x80,0xff,0x45], [0xf0,0x84,0xc9],
  [0x66,0x80,0xff,0x45], [0xf2,0x84,0xc9], [0xf3,0x84,0xc9],
  [0x80,0xc0,0x45], [0x84,0x09]], decode bs = none :=
  @rejects

example : ∀ (n : Fin 20) (v : W),
    sem (sI .cmp [.r n 8, .imm v]) = some
      ({ sets := subFlags 8 (byteReg n) (.c (W.ext v 0 8)) (.c 0)
          (.sub (byteReg n) (.c (W.ext v 0 8))) } : Micro) :=
  @cmp_effect

example : ∀ (n m : Fin 20),
    sem (sI .test [.r n 8, .r m 8]) = some
      ({ sets := logicFlags 8 (.and (byteReg n) (byteReg m)) } : Micro) :=
  @test_effect
