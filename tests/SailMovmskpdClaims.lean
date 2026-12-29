-- SPDX-License-Identifier: Apache-2.0
import SailX86.All
open Isa Isa.Core Isa.X86 Isa.X86.Dec SailX86

example : ∀ bs h, vhd bs = some h →
    (h.map == 1 && h.pp == 1#2 && h.op == 0x50#8 && h.v == 0 && (h.rm bs).isReg &&
      bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true →
    Executes bs [] (vI .vmovmskpd [.r (reg4 h.r (regF bs h.k)) 32, (h.rm bs).vop h.vl]) :=
  @vMovmskpd
