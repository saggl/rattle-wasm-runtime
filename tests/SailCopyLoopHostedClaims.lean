-- SPDX-License-Identifier: Apache-2.0
import SailCopyLoop
open Isa Isa.Core ProcessorCopyLoopMachine
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval List.range

example : ∀ (base : W) (s : State) (n : Nat),
    let footprint : Event → Prop := fun e =>
      (e.size = 0 ∧ e.isStore = false) ∨ (e.size = 32 ∧
        (e.addr-(s.reg 0+(if e.isStore then s.reg 1 else s.reg 3))).toNat+32 ≤ 64*n)
    ∀ (_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base+408) (_positive : 0 < n)
    (_bound : (s.reg 0).toNat+64*n < 2^64)
    (_before : (s.reg 0).toNat+64*(n-1) < (s.reg 2).toNat)
    (_stop : (s.reg 2).toNat ≤ (s.reg 0).toNat+64*n)
    (_apart : ∀ j < 64*n, 64*n ≤ (s.reg 0+s.reg 3+BitVec.ofNat 64 j-(s.reg 0+s.reg 1)).toNat)
    (_codeRoom : base.toNat+518+14 ≤ 2^21)
    (_readRoom : (s.reg 0+s.reg 3).toNat+64*n ≤ 2^22)
    (_writeRoom : 2^21 ≤ (s.reg 0+s.reg 1).toNat ∧ (s.reg 0+s.reg 1).toNat+64*n ≤ 2^22)
    (_flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (_mxcsr : (s.reg Loc.mxcsr).toNat < 2^16),
    ∃ T σ τ out es, SailX86.Rel T s σ ∧
      (∀ i < 518+14, T.can (·.r) (base+BitVec.ofNat 64 i) ∧ T.can (·.x) (base+BitVec.ofNat 64 i)) ∧
      SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem footprint s σ es out τ ∧
      SailX86.Rel T out τ ∧
      out = iterate base n s ∧ out.rip = base+439 ∧
      out.reg 0 = s.reg 0+BitVec.ofNat 64 (64*n) ∧
      (∀ l, l ∉ [0,16,17,18,19] ++ (List.range 8).map (Loc.v 0) ++ (List.range 8).map (Loc.v 1) → out.reg l = s.reg l) ∧
      ∀ a, out.mem a = if (a-(s.reg 0+s.reg 1)).toNat < 64*n then
        s.mem (s.reg 0+s.reg 3+(a-(s.reg 0+s.reg 1))) else s.mem a :=
  @SailCopyLoop.hosted
