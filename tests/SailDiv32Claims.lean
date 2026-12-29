-- SPDX-License-Identifier: Apache-2.0
import SailX86.All
open Isa Isa.Core Isa.X86 Isa.X86.Dec SailX86

example : ∀ (bs : Bytes) (h : Hd), hd bs = some h →
    (h.plain && h.op == 0xf7#8 && !h.w && (h.rm bs h.k).isReg &&
      regF bs h.k == 6#3 && bs.length == h.k + 1) = true →
    Executes bs [] (sI .div [.r (h.rm bs h.k).n 32]) :=
  @div32
