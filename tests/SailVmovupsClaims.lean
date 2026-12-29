-- SPDX-License-Identifier: Apache-2.0
import SailX86.All
open Isa Isa.Core Isa.X86 Isa.X86.Dec SailX86

example : ∀ (bs : Bytes) (h : VH), vhd bs = some h →
    (h.map == 1 && h.pp == 0#2 && h.op == 0x10#8 && h.v == 0 &&
      bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true →
    Executes bs [] (vI .vmovups [.v (reg4 h.r (regF bs h.k)) h.vl, (h.rm bs).vop h.vl]) :=
  @vexUpsLoad

example : ∀ (bs : Bytes) (h : VH), vhd bs = some h →
    (h.map == 1 && h.pp == 0#2 && h.op == 0x11#8 && h.v == 0 &&
      bs.length == (h.rm bs).fin && vexOk [] h.map h.op h.pfx (bs.getD h.k 0#8)) = true →
    Executes bs [] (vI .vmovups [(h.rm bs).vop h.vl, .v (reg4 h.r (regF bs h.k)) h.vl]) :=
  @vexUpsStore
