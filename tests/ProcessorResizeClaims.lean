-- SPDX-License-Identifier: Apache-2.0
-- Expanded statement protects full inputs, specification and execution boundary.
import ProcessorResize

open Isa Isa.Core ProcessorResize
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word runM

example : ∀ (base : W) (s : State) (u : Nat → Loc → W)
    (_invalid : 2^63 ≤ (s.reg 1).toNat ∨ 2^63 ≤ (s.reg 1).toNat*(s.reg 8).toNat)
    (_loaded : ∀ k b, bs[k]? = some b → s.mem (base + BitVec.ofNat 64 k) = b)
    (_pc : s.rip = base)
    (_codeRoom : base.toNat + 172 ≤ 2^64)
    (_stackRoom : (s.reg 4).toNat + 8 ≤ 2^64),
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      out.reg 0 = 1 ∧ out.reg 2 = 0 ∧
      out.rip = s.mem.word (s.reg 4) 8 0 ∧ out.reg 4 = s.reg 4+8 ∧
      out.mem = s.mem ∧
      (∀ l, l ∉ [0,2,4,10,16,17,18,19] → out.reg l = s.reg l) ∧
      (∀ e ∈ es, e.size = 0 ∨
        (e.isStore = false ∧ (s.reg 4).toNat ≤ e.addr.toNat ∧ e.addr.toNat+e.size ≤ (s.reg 4).toNat+8)) ∧
      (∀ e ∈ es, (e.rip-base).toNat < 172) :=
  @ProcessorResize.rejects
