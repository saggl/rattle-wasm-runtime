-- SPDX-License-Identifier: Apache-2.0
import SailX86.All
open Isa Isa.Core Isa.X86 Isa.X86.Dec SailX86

example : ∀ bs h, hd bs = some h →
    (!h.o66 && !h.f2 && h.f3 && h.w && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xbc#8 &&
      bs.length == (h.rm bs (h.k + 1)).fin) = true →
    Executes bs [.bmi] (sI .tzcnt [.r (reg4 h.r (regF bs (h.k + 1))) 64, (h.rm bs (h.k + 1)).op 64]) :=
  @tzcnt64
