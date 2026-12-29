-- SPDX-License-Identifier: Apache-2.0
import SailCopyWide
open Isa Isa.Core
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval
attribute [local irreducible] ProcessorCopyLoopMachine.iterate ProcessorCopyLoopMachine.pair

example : ∀ (base : W) (s : State),
    let copied := ProcessorCopyLarge.finished base
      (ProcessorCopyLoopMachine.iterate base (((s.reg 0).toNat-1-(64-(s.reg 1).toNat%32))/64)
        (ProcessorCopyWideMachine.alignment base
          (ProcessorCopyLarge.compared (ProcessorCopyLarge.prepared base s) (base+394))))
    let footprint : Event → Prop := fun e =>
      (e.size = 0 ∧ e.isStore = false) ∨ (e.size = 32 ∧
        (e.addr-(if e.isStore then s.reg 1 else s.reg 3)).toNat+32 ≤ (s.reg 0).toNat)
    ∀ (_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base+361) (_large : 128 < (s.reg 0).toNat)
    (_apart : ∀ j < (s.reg 0).toNat, (s.reg 0).toNat ≤ (s.reg 3+BitVec.ofNat 64 j-s.reg 1).toNat)
    (_codeRoom : base.toNat+518+14 ≤ 2^21)
    (_readRoom : (s.reg 3).toNat+(s.reg 0).toNat ≤ 2^22)
    (_writeRoom : 2^21 ≤ (s.reg 1).toNat ∧ (s.reg 1).toNat+(s.reg 0).toNat ≤ 2^22)
    (_flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (_mxcsr : (s.reg Loc.mxcsr).toNat < 2^16),
    ∃ T σ τ out es, SailX86.Rel T s σ ∧
      (∀ i < 518+14, T.can (·.r) (base+BitVec.ofNat 64 i) ∧ T.can (·.x) (base+BitVec.ofNat 64 i)) ∧
      SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem footprint s σ es out τ ∧
      SailX86.Rel T out τ ∧ out = copied ∧ out.rip = base+300 ∧ out.reg 4 = s.reg 4 ∧
      ∀ a, out.mem a = if (a-s.reg 1).toNat < (s.reg 0).toNat then
        s.mem (s.reg 3+(a-s.reg 1)) else s.mem a :=
  @SailCopyWide.hosted
