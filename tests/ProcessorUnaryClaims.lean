-- SPDX-License-Identifier: Apache-2.0
-- Expanded statement: no symbolic path, contract or output abbreviation.
import ProcessorUnary

open Isa Isa.Core ProcessorUnary

set_option maxRecDepth 8192

attribute [local irreducible] Mem.word runM RuntimeUnary.unary_integer

example : ∀ (base : W) (s : State) (u : Nat → Loc → W)
    (_loaded : ∀ k b, bs[k]? = some b → s.mem (base + BitVec.ofNat 64 k) = b)
    (_pc : s.rip = base)
    (_codeRoom : base.toNat + 278 ≤ 2^64)
    (_stackRoom : (s.reg 4).toNat + 8 ≤ 2^64),
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (match RuntimeUnary.unary_integer ((s.reg 7).toNat % 256) (s.reg 6).toNat with
       | none => out.reg 0 = 0
       | some v => out.reg 0 = 1 ∧ (out.reg 2).toNat = v) ∧
      out.rip = s.mem.word (s.reg 4) 8 0 ∧ out.reg 4 = s.reg 4+8 ∧
      out.mem = s.mem ∧
      (∀ l, l ∉ [0,1,2,4,7,8,9,11,16,17,18,19] → out.reg l = s.reg l) ∧
      (∀ e ∈ es, e.size = 0 ∨
        (e.isStore = false ∧ (s.reg 4).toNat ≤ e.addr.toNat ∧ e.addr.toNat+e.size ≤ (s.reg 4).toNat+8)) :=
  @ProcessorUnary.result
