-- SPDX-License-Identifier: Apache-2.0
import SailX86.All
open Isa Isa.Core Isa.X86 Isa.X86.Dec SailX86

example : ∀ bs h, hd bs = some h →
    (!h.o66 && !h.f2 && h.f3 && h.op == 0x0f#8 && bs.getD h.k 0#8 == 0xbd#8 &&
      bs.length == (h.rm bs (h.k + 1)).fin) = true →
    Executes bs [.lzcnt] (sI .lzcnt [.r (reg4 h.r (regF bs (h.k + 1))) h.os, (h.rm bs (h.k + 1)).op h.os]) :=
  @lzcntF

-- Protect the meaning and classification of the newly introduced feature.
example : (fun σ => Need.holds σ .lzcnt) =
    (fun σ => get σ _root_.X86.Register.has_lzcnt = true) :=
  @Eq.refl (St → Prop) (fun σ => Need.holds σ .lzcnt)

example : needs [0xf3] (sI .lzcnt [.r 8 32, .r 1 32]) = [.lzcnt] :=
  @Eq.refl (List Need) (needs [0xf3] (sI .lzcnt [.r 8 32, .r 1 32]))
