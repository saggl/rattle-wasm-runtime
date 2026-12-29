-- SPDX-License-Identifier: Apache-2.0
-- ProcessorSlotsEnterClaims expands the shared inputs, state and stack conditions.
import SailSlots
open Isa Isa.Core ProcessorSlots
attribute [local irreducible] entryOutput ProcessorSlots.Empty StackRoom PointerSeparate Mem.word Mem.write BitVec.add BitVec.sub
  SailX86.Has SailX86.Setup.can

example : ∀ (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (_loaded : (ProcessorRun.image bs).In base s.mem) (_pc : s.rip = base)
    (_empty : Empty s) (_nonzero : s.reg 6 ≠ 0) (_stack : StackRoom s) (_pointer : PointerSeparate s)
    (_code : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48], ∀ k < 177,
      8 ≤ (base+BitVec.ofNat 64 k-a).toNat)
    (_relation : SailX86.Rel T s σ)
    (_pages : ∀ k < 177+14, T.can (·.r) (base+BitVec.ofNat 64 k) ∧ T.can (·.x) (base+BitVec.ofNat 64 k))
    (_features : ∀ a, (a-base).toNat < 126 → SailX86.Has σ s.mem a)
    (_reads : ∀ a ∈ [s.reg 7+16,s.reg 7+8,s.reg 7], ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (_writes : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48], ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j)),
    ∃ τ es, SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem
      (fun e => ((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
        e.addr ∈ if e.isStore then [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48]
          else [s.reg 7+16,s.reg 7+8,s.reg 7])) ∧ (e.rip-base).toNat < 126)
      s σ es (entryOutput base s) τ ∧ SailX86.Rel T (entryOutput base s) τ :=
  @SailSlots.enters
