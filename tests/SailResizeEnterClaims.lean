-- SPDX-License-Identifier: Apache-2.0
import SailResizeEnter
open Isa Isa.Core ProcessorResizeEnter
attribute [local irreducible] SailX86.Has SailX86.Setup.can BitVec.sub

set_option maxRecDepth 8192

example : ∀ (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (_empty : s.reg 2 = 0) (_size : s.reg 8 = 8)
    (_positive : 0 < (s.reg 1).toNat) (_fits : (s.reg 1).toNat < 2^60)
    (_loaded : ∀ k b, bs[k]? = some b → s.mem (base + BitVec.ofNat 64 k) = b)
    (_pc : s.rip = base) (_codeRoom : base.toNat + 172 ≤ 2^64)
    (_relation : SailX86.Rel T s σ)
    (_pages : ∀ k < 172+14, T.can (·.r) (base + BitVec.ofNat 64 k) ∧ T.can (·.x) (base + BitVec.ofNat 64 k))
    (_features : ∀ a, (a-base).toNat < 172 → SailX86.Has σ s.mem a),
    ∃ τ out es, SailX86.Goes T Observer.standard img base s.mem (fun e => e.size = 0) s σ es out τ ∧
      SailX86.Rel T out τ ∧
      (out.reg 6).toNat = (s.reg 1).toNat*8 ∧ out.reg 2 = s.reg 9 ∧
      out.reg 7 = base-50992 ∧ out.rip = base-3872 ∧
      out.reg 4 = s.reg 4 ∧ out.mem = s.mem ∧
      (∀ l, l ∉ [0,1,2,6,7,10,16,17,18,19] → out.reg l = s.reg l) :=
  @SailResizeEnter.result
