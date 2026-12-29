-- SPDX-License-Identifier: Apache-2.0
-- Exact native outcomes are independently expanded in ProcessorCall*Claims.
import SailCall
open Isa Isa.Core ProcessorCall
attribute [local irreducible] entryState resumeState Mem.word Mem.write BitVec.add BitVec.sub BitVec.neg SailX86.Has SailX86.Setup.can

example : ∀ (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (_loaded : (ProcessorRun.image bs).In base s.mem) (_pc : s.rip = base)
    (_separate : ∀ a ∈ entryStores s, ∀ k < 117, 8 ≤ (base+BitVec.ofNat 64 k-a).toNat)
    (_relation : SailX86.Rel T s σ)
    (_pages : ∀ k < 117+14, T.can (·.r) (base+BitVec.ofNat 64 k) ∧ T.can (·.x) (base+BitVec.ofNat 64 k))
    (_features : ∀ a, (a-base).toNat < 117 → SailX86.Has σ s.mem a)
    (_readable : ∀ a ∈ entryReads s, ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (_writable : ∀ a ∈ entryStores s, ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j)),
    ∃ τ es,
      SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem
        (fun e => (e.size = 0 ∧ e.isStore = false) ∨
          (e.size = 8 ∧ e.addr ∈ if e.isStore then entryStores s else entryReads s)) s σ es (entryState base s) τ ∧
      SailX86.Rel T (entryState base s) τ :=
  @SailCall.enters
