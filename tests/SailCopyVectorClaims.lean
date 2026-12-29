-- SPDX-License-Identifier: Apache-2.0
import SailCopyVector
open Isa Isa.Core ProcessorCopyVector
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval

example : ∀ (base : W) (wide : Bool) (s : State) (T : SailX86.Setup) (σ : SailX86.St),
    let w : Nat := if wide then 32 else 16
    let q := s.reg 0+(-(BitVec.ofNat 64 w))
    let first := [s.mem.word (s.reg 3) w 0,s.mem.word (s.reg 3) w 1] ++
      (if wide then [s.mem.word (s.reg 3) w 2,s.mem.word (s.reg 3) w 3] else [])
    let last := [s.mem.word (q+s.reg 3) w 0,s.mem.word (q+s.reg 3) w 1] ++
      (if wide then [s.mem.word (q+s.reg 3) w 2,s.mem.word (q+s.reg 3) w 3] else [])
    let expected : State :=
      {reg := setAll (setAll (setAll s.reg
        [(0,q),(16,Op.eval (.carry 64) (s.reg 0) (-(BitVec.ofNat 64 w)) 0),
         (19,Op.eval (.ovfAdd 64) (s.reg 0) (-(BitVec.ofNat 64 w)) 0),(17,W.ofBool (q=0)),(18,W.ext q 63 1)])
        [(Loc.v 1 0,s.mem.word (s.reg 3) w 0),
         (Loc.v 1 1,s.mem.word (s.reg 3) w 1),
         (Loc.v 1 2,if wide then s.mem.word (s.reg 3) w 2 else 0),
         (Loc.v 1 3,if wide then s.mem.word (s.reg 3) w 3 else 0),
         (Loc.v 1 4,0),
         (Loc.v 1 5,0),
         (Loc.v 1 6,0),
         (Loc.v 1 7,0)])
        [(Loc.v 0 0,s.mem.word (q+s.reg 3) w 0),
         (Loc.v 0 1,s.mem.word (q+s.reg 3) w 1),
         (Loc.v 0 2,if wide then s.mem.word (q+s.reg 3) w 2 else 0),
         (Loc.v 0 3,if wide then s.mem.word (q+s.reg 3) w 3 else 0),
         (Loc.v 0 4,0),
         (Loc.v 0 5,0),
         (Loc.v 0 6,0),
         (Loc.v 0 7,0)]
       mem := (s.mem.write (s.reg 1) w first).write (q+s.reg 1) w last
       rip := base+300}
    let footprint : Event → Prop := fun e =>
      (e.size = 0 ∧ e.isStore = false) ∨ (e.size = w ∧
        e.addr ∈ if e.isStore then [s.reg 1,q+s.reg 1] else [s.reg 3,q+s.reg 3])
    ∀ (_lo : w ≤ (s.reg 0).toNat) (_hi : (s.reg 0).toNat ≤ 2*w)
    (_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base+BitVec.ofNat 64 (if wide then 491 else 464))
    (_code : ∀ a ∈ [s.reg 1,q+s.reg 1], ∀ i < 518, w ≤ (base+BitVec.ofNat 64 i-a).toNat)
    (_relation : SailX86.Rel T s σ)
    (_pages : ∀ i < 518+14, T.can (·.r) (base+BitVec.ofNat 64 i) ∧ T.can (·.x) (base+BitVec.ofNat 64 i))
    (_features : ∀ a, (a-base).toNat < 518 → SailX86.Has σ s.mem a)
    (_reads : ∀ a ∈ [s.reg 3,q+s.reg 3], ∀ j < w, T.can (·.r) (a+BitVec.ofNat 64 j))
    (_writes : ∀ a ∈ [s.reg 1,q+s.reg 1], ∀ j < w, T.can (·.w) (a+BitVec.ofNat 64 j)),
    ∃ τ out es, SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem footprint s σ es out τ ∧
      SailX86.Rel T out τ ∧ out = expected ∧
      ∀ a, out.mem a = if (a-s.reg 1).toNat < (s.reg 0).toNat then
        s.mem (s.reg 3+(a-s.reg 1)) else s.mem a :=
  @SailCopyVector.result
