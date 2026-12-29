-- SPDX-License-Identifier: Apache-2.0
-- The model witness retains its concrete address, flags and MXCSR limits.
import SailDivision32

open Isa Isa.Core ProcessorDivision32
set_option maxRecDepth 8192
attribute [local irreducible] SailX86.Setup.can
  Mem.word RuntimeDivision.divide

example : ∀ (base : W) (s : State)
    (_loaded : ∀ k b, bs[k]? = some b → s.mem (base + BitVec.ofNat 64 k) = b)
    (_pc : s.rip = base)
    (_codeRoom : base.toNat + 232 + 14 ≤ 2^21)
    (_stackRoom : (s.reg 4).toNat + 8 ≤ 2^22)
    (_flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (_mxcsr : (s.reg Loc.mxcsr).toNat < 2^16),
    ∃ T σ τ out es, SailX86.Rel T s σ ∧
      (∀ k < 232+14, T.can (·.r) (base + BitVec.ofNat 64 k) ∧
        T.can (·.x) (base + BitVec.ofNat 64 k)) ∧
      SailX86.Goes T Observer.standard img base s.mem
        (fun e => e.size = 0 ∨ (e.isStore = false ∧ (s.reg 4).toNat ≤ e.addr.toNat ∧
          e.addr.toNat+e.size ≤ (s.reg 4).toNat+8)) s σ es out τ ∧
      SailX86.Rel T out τ ∧
      (match RuntimeDivision.divide 32 (2^31) ((s.reg 7).toNat % 256)
          ((s.reg 6).toNat % 2^32) ((s.reg 2).toNat % 2^32) with
       | none => out.reg 0 = 0
       | some v => out.reg 0 = 1 ∧ (out.reg 2).toNat = v) ∧
      out.rip = s.mem.word (s.reg 4) 8 0 ∧ out.reg 4 = s.reg 4+8 ∧
      out.mem = s.mem ∧
      (∀ l, l ∉ [0,1,2,4,6,7,8,9,11,16,17,18,19] → out.reg l = s.reg l) :=
  @SailDivision32.hosted
