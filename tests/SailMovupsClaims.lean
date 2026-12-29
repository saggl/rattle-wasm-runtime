-- SPDX-License-Identifier: Apache-2.0
import SailX86.All
open Isa Isa.Core Isa.X86 Isa.X86.Dec SailX86

example : ∀ (bs : Bytes) (h : Hd), hd bs = some h →
    (h.plain && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x10#8 &&
      bs.length == (h.rm bs (h.k + 1)).fin) = true →
    Executes bs [] (vI .movups [.v (reg4 h.r (regF bs (h.k + 1))) 128,
      (h.rm bs (h.k + 1)).vop 128]) :=
  @movupsLoad

example : ∀ (bs : Bytes) (h : Hd), hd bs = some h →
    (h.plain && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0x11#8 &&
      bs.length == (h.rm bs (h.k + 1)).fin) = true →
    Executes bs [] (vI .movups [(h.rm bs (h.k + 1)).vop 128,
      .v (reg4 h.r (regF bs (h.k + 1))) 128]) :=
  @movupsStore
