-- SPDX-License-Identifier: Apache-2.0
import ProcessorResizeEnter
open Isa Isa.Core ProcessorResizeEnter
attribute [local irreducible] runM BitVec.sub

set_option maxRecDepth 8192

example : ∀ (base : W) (s : State) (u : Nat → Loc → W)
    (_empty : s.reg 2 = 0) (_size : s.reg 8 = 8)
    (_positive : 0 < (s.reg 1).toNat) (_fits : (s.reg 1).toNat < 2^60)
    (_loaded : ∀ k b, bs[k]? = some b → s.mem (base + BitVec.ofNat 64 k) = b)
    (_pc : s.rip = base) (_codeRoom : base.toNat + 172 ≤ 2^64),
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (out.reg 6).toNat = (s.reg 1).toNat*8 ∧ out.reg 2 = s.reg 9 ∧
      out.reg 7 = base-50992 ∧ out.rip = base-3872 ∧
      out.reg 4 = s.reg 4 ∧ out.mem = s.mem ∧
      (∀ l, l ∉ [0,1,2,6,7,10,16,17,18,19] → out.reg l = s.reg l) ∧
      (∀ e ∈ es, e.size = 0 ∧ (e.rip-base).toNat < 172) :=
  @ProcessorResizeEnter.enters
