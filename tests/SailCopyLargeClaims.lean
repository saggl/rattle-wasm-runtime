-- SPDX-License-Identifier: Apache-2.0
import SailCopyLarge
open Isa Isa.Core ProcessorCopyLarge
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval

example : ∀ (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St),
    let q := s.reg 0+(-64)
    let words0 := [s.mem.word (s.reg 3) 32 0,s.mem.word (s.reg 3) 32 1,s.mem.word (s.reg 3) 32 2,s.mem.word (s.reg 3) 32 3]
    let words1 := [s.mem.word (s.reg 3+32) 32 0,s.mem.word (s.reg 3+32) 32 1,s.mem.word (s.reg 3+32) 32 2,s.mem.word (s.reg 3+32) 32 3]
    let words2 := [s.mem.word (q+s.reg 3) 32 0,s.mem.word (q+s.reg 3) 32 1,s.mem.word (q+s.reg 3) 32 2,s.mem.word (q+s.reg 3) 32 3]
    let words3 := [s.mem.word (q+(s.reg 3+32)) 32 0,s.mem.word (q+(s.reg 3+32)) 32 1,s.mem.word (q+(s.reg 3+32)) 32 2,s.mem.word (q+(s.reg 3+32)) 32 3]
    let initial := setAll s.reg [(2,q)]
    let reg5 := setAll initial
      [(Loc.v 5 0,s.mem.word (s.reg 3) 32 0),
       (Loc.v 5 1,s.mem.word (s.reg 3) 32 1),
       (Loc.v 5 2,s.mem.word (s.reg 3) 32 2),
       (Loc.v 5 3,s.mem.word (s.reg 3) 32 3),
       (Loc.v 5 4,0),
       (Loc.v 5 5,0),
       (Loc.v 5 6,0),
       (Loc.v 5 7,0)]
    let reg4 := setAll reg5
      [(Loc.v 4 0,s.mem.word (s.reg 3+32) 32 0),
       (Loc.v 4 1,s.mem.word (s.reg 3+32) 32 1),
       (Loc.v 4 2,s.mem.word (s.reg 3+32) 32 2),
       (Loc.v 4 3,s.mem.word (s.reg 3+32) 32 3),
       (Loc.v 4 4,0),
       (Loc.v 4 5,0),
       (Loc.v 4 6,0),
       (Loc.v 4 7,0)]
    let reg3 := setAll reg4
      [(Loc.v 3 0,s.mem.word (q+s.reg 3) 32 0),
       (Loc.v 3 1,s.mem.word (q+s.reg 3) 32 1),
       (Loc.v 3 2,s.mem.word (q+s.reg 3) 32 2),
       (Loc.v 3 3,s.mem.word (q+s.reg 3) 32 3),
       (Loc.v 3 4,0),
       (Loc.v 3 5,0),
       (Loc.v 3 6,0),
       (Loc.v 3 7,0)]
    let reg2 := setAll reg3
      [(Loc.v 2 0,s.mem.word (q+(s.reg 3+32)) 32 0),
       (Loc.v 2 1,s.mem.word (q+(s.reg 3+32)) 32 1),
       (Loc.v 2 2,s.mem.word (q+(s.reg 3+32)) 32 2),
       (Loc.v 2 3,s.mem.word (q+(s.reg 3+32)) 32 3),
       (Loc.v 2 4,0),
       (Loc.v 2 5,0),
       (Loc.v 2 6,0),
       (Loc.v 2 7,0)]
    let expected : State :=
      {reg := setAll reg2 [(16,Op.eval (.borrow 64) (s.reg 0) 128 0),
        (19,Op.eval (.ovfSub 64) (s.reg 0) 128 0),(17,W.ofBool (s.reg 0-128=0)),(18,W.ext (s.reg 0-128) 63 1)]
       mem := (((s.mem.write (s.reg 1) 32 words0).write (s.reg 1+32) 32 words1).write
         (q+s.reg 1) 32 words2).write (q+(s.reg 1+32)) 32 words3
       rip := base+300}
    let footprint : Event → Prop := fun e =>
      (e.size = 0 ∧ e.isStore = false) ∨ (e.size = 32 ∧
        e.addr ∈ if e.isStore then [s.reg 1,s.reg 1+32,q+s.reg 1,q+(s.reg 1+32)]
          else [s.reg 3,s.reg 3+32,q+s.reg 3,q+(s.reg 3+32)])
    ∀ (_lo : 64 ≤ (s.reg 0).toNat) (_hi : (s.reg 0).toNat ≤ 128)
    (_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base+361)
    (_code : ∀ a ∈ [s.reg 1,s.reg 1+32,q+s.reg 1,q+(s.reg 1+32)],
      ∀ i < 518, 32 ≤ (base+BitVec.ofNat 64 i-a).toNat)
    (_relation : SailX86.Rel T s σ)
    (_pages : ∀ i < 518+14, T.can (·.r) (base+BitVec.ofNat 64 i) ∧ T.can (·.x) (base+BitVec.ofNat 64 i))
    (_features : ∀ a, (a-base).toNat < 518 → SailX86.Has σ s.mem a)
    (_reads : ∀ a ∈ [s.reg 3,s.reg 3+32,q+s.reg 3,q+(s.reg 3+32)], ∀ j < 32, T.can (·.r) (a+BitVec.ofNat 64 j))
    (_writes : ∀ a ∈ [s.reg 1,s.reg 1+32,q+s.reg 1,q+(s.reg 1+32)], ∀ j < 32, T.can (·.w) (a+BitVec.ofNat 64 j)),
    ∃ τ out es, SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem footprint s σ es out τ ∧
      SailX86.Rel T out τ ∧ out = expected ∧
      ∀ a, out.mem a = if (a-s.reg 1).toNat < (s.reg 0).toNat then
        s.mem (s.reg 3+(a-s.reg 1)) else s.mem a :=
  @SailCopyLarge.result
