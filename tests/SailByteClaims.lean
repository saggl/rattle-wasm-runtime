-- SPDX-License-Identifier: Apache-2.0
import SailX86.All
open Isa Isa.Core Isa.X86 Isa.X86.Dec SailX86

example : ∀ (bs : Bytes) (h : Hd), hd bs = some h →
    (h.plain && h.op == 0x80#8 && regF bs h.k == 7#3 &&
      (h.rm bs h.k).isReg && bs.length == (h.rm bs h.k).fin + 1) = true →
    Executes bs [] (sI .cmp [.r (reg8 h.rex (h.rm bs h.k).n) 8,
      .imm ((bs.getD (h.rm bs h.k).fin 0#8).setWidth 64)]) :=
  @cmpImmByte

example : ∀ (bs : Bytes) (h : Hd), hd bs = some h →
    (h.plain && h.op == 0x84#8 && (h.rm bs h.k).isReg &&
      bs.length == (h.rm bs h.k).fin) = true →
    Executes bs [] (sI .test [.r (reg8 h.rex (h.rm bs h.k).n) 8,
      .r (reg8 h.rex (reg4 h.r (regF bs h.k))) 8]) :=
  @testRegByte
