-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopySelect
open Isa Isa.Core
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval List.range List.flatMap

example : ∀ (base : W) (s : State) (u : Nat → Loc → W),
    let target : Nat := if (s.reg 0).toNat ≤ 16 then 157 else if (s.reg 0).toNat ≤ 32 then 464
      else if (s.reg 0).toNat ≤ 64 then 491 else 361
    let bound : W := if (s.reg 0).toNat ≤ 16 then 7 else if (s.reg 0).toNat ≤ 32 then 32 else 64
    let expected : State :=
      {reg := setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 0) bound 0),
        (19,Op.eval (.ovfSub 64) (s.reg 0) bound 0),
        (17,W.ofBool (W.ext (s.reg 0-bound) 0 64 = 0)),(18,W.ext (s.reg 0-bound) (64-1) 1)]
       mem := s.mem
       rip := base+BitVec.ofNat 64 target}
    ∀ (_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base+131) (_lo : 8 ≤ (s.reg 0).toNat),
    ∃ n es, runM X86.fetch Observer.standard n u s = some (expected,es) ∧
      ∀ e ∈ es, (e.size = 0 ∧ e.isStore = false) ∧ (e.rip-base).toNat < 518 :=
  @ProcessorCopySelect.result
