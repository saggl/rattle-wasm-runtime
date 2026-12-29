-- SPDX-License-Identifier: Apache-2.0
import SailSlots
open Isa Isa.Core ProcessorSlots
attribute [local irreducible] output Room ReturnSeparate Mem.word Mem.write BitVec.add BitVec.sub
  SailX86.Has SailX86.Setup.can Nat.add

example : ∀ (base : W) (s : State)
    (_loaded : (ProcessorRun.image bs).In base s.mem) (_pc : s.rip = base)
    (_room : Room s) (_return : ReturnSeparate s)
    (_codeRoom : base.toNat + 177 + 14 ≤ 2^21)
    (_readRoom : ∀ a ∈ [s.reg 7+16,s.reg 7+8,s.reg 4], a.toNat+8 ≤ 2^22)
    (_writeRoom : 2^21 ≤ (s.reg 7+16).toNat ∧ (s.reg 7+16).toNat+8 ≤ 2^22)
    (_flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (_mxcsr : (s.reg Loc.mxcsr).toNat < 2^16),
    ∃ T σ τ es, SailX86.Rel T s σ ∧
      (∀ k < 177+14, T.can (·.r) (base+BitVec.ofNat 64 k) ∧ T.can (·.x) (base+BitVec.ofNat 64 k)) ∧
      SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem
        (fun e => ((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
          if e.isStore then e.addr = s.reg 7+16 else e.addr ∈ [s.reg 7+16,s.reg 7+8,s.reg 4])) ∧
          (e.rip-base).toNat < 24) s σ es (output s) τ ∧
      SailX86.Rel T (output s) τ :=
  @SailSlots.hosted
