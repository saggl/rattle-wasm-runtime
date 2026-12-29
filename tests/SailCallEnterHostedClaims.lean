-- SPDX-License-Identifier: Apache-2.0
-- Exact native outcomes are independently expanded in ProcessorCall*Claims.
import SailCall
open Isa Isa.Core ProcessorCall
attribute [local irreducible] entryState resumeState Mem.word Mem.write BitVec.add BitVec.sub BitVec.neg SailX86.Has SailX86.Setup.can

example : ∀ (base : W) (s : State)
    (_loaded : (ProcessorRun.image bs).In base s.mem) (_pc : s.rip = base)
    (_codeRoom : base.toNat + 117 + 14 ≤ 2^21)
    (_readRoom : ∀ a ∈ entryReads s, a.toNat+8 ≤ 2^22)
    (_writeRoom : ∀ a ∈ entryStores s, 2^21 ≤ a.toNat ∧ a.toNat+8 ≤ 2^22)
    (_flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (_mxcsr : (s.reg Loc.mxcsr).toNat < 2^16),
    ∃ T σ τ es, SailX86.Rel T s σ ∧
      (∀ k < 117+14, T.can (·.r) (base+BitVec.ofNat 64 k) ∧ T.can (·.x) (base+BitVec.ofNat 64 k)) ∧
      SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem
        (fun e => (e.size = 0 ∧ e.isStore = false) ∨
          (e.size = 8 ∧ e.addr ∈ if e.isStore then entryStores s else entryReads s)) s σ es (entryState base s) τ ∧
      SailX86.Rel T (entryState base s) τ :=
  @SailCall.enters_hosted
