-- SPDX-License-Identifier: Apache-2.0
-- Exact final-state and capacity statements are expanded in ProcessorSlots*Claims.
import SailSlots
open Isa Isa.Core ProcessorSlots
attribute [local irreducible] output Room ReturnSeparate Mem.word Mem.write BitVec.add BitVec.sub
  SailX86.Has SailX86.Setup.can

example : ∀ (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (_loaded : (ProcessorRun.image bs).In base s.mem) (_pc : s.rip = base)
    (_room : Room s) (_return : ReturnSeparate s)
    (_code : ∀ k < 177, 8 ≤ (base+BitVec.ofNat 64 k-(s.reg 7+16)).toNat)
    (_relation : SailX86.Rel T s σ)
    (_pages : ∀ k < 177+14, T.can (·.r) (base+BitVec.ofNat 64 k) ∧ T.can (·.x) (base+BitVec.ofNat 64 k))
    (_features : ∀ a, (a-base).toNat < 24 → SailX86.Has σ s.mem a)
    (_reads : ∀ a ∈ [s.reg 7+16,s.reg 7+8,s.reg 4], ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (_writes : ∀ j < 8, T.can (·.w) (s.reg 7+16+BitVec.ofNat 64 j)),
    ∃ τ es, SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem
      (fun e => ((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
        if e.isStore then e.addr = s.reg 7+16 else e.addr ∈ [s.reg 7+16,s.reg 7+8,s.reg 4])) ∧
        (e.rip-base).toNat < 24) s σ es (output s) τ ∧
      SailX86.Rel T (output s) τ :=
  @SailSlots.result
