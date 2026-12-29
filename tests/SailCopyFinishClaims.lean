-- SPDX-License-Identifier: Apache-2.0
import SailCopyFinish
open Isa Isa.Core ProcessorCopyFinish
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval List.range List.flatMap

example : ∀ (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St),
    let q := s.reg 0+(-8)
    let copied : State :=
      {reg := setAll s.reg [(0,q),(7,s.mem.word (s.reg 3) 8 0),(2,s.mem.word (q+s.reg 3) 8 0),
        (16,Op.eval (.carry 64) (s.reg 0) (-8) 0),(19,Op.eval (.ovfAdd 64) (s.reg 0) (-8) 0),
        (17,W.ofBool (q=0)),(18,W.ext q 63 1)]
       mem := (s.mem.write (s.reg 1) 8 [s.mem.word (s.reg 3) 8 0]).write (q+s.reg 1) 8 [s.mem.word (q+s.reg 3) 8 0]
       rip := base+300}
    let copyAccess : Event → Prop := fun e =>
      (e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
        e.addr ∈ if e.isStore then [s.reg 1,q+s.reg 1] else [s.reg 3,q+s.reg 3])
    let footprint : Event → Prop := fun e => copyAccess e ∨
      (e.isStore = false ∧ (e.size = 0 ∨ e.size = 8 ∧
        e.addr ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152]))
    ∀ (_lo : 8 ≤ (s.reg 0).toNat) (_hi : (s.reg 0).toNat ≤ 16)
    (_loaded : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base+157)
    (_code : ∀ a ∈ [s.reg 1,q+s.reg 1], ∀ i < 518, 8 ≤ (base+BitVec.ofNat 64 i-a).toNat)
    (_stack : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],
      ∀ j < 8, (s.reg 0).toNat ≤ (a+BitVec.ofNat 64 j-s.reg 1).toNat)
    (_relation : SailX86.Rel T s σ)
    (_pages : ∀ i < 518+14, T.can (·.r) (base+BitVec.ofNat 64 i) ∧ T.can (·.x) (base+BitVec.ofNat 64 i))
    (_features : ∀ a, (a-base).toNat < 518 → SailX86.Has σ s.mem a)
    (_reads : ∀ a ∈ [s.reg 3,q+s.reg 3], ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (_stackReads : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],
      ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (_writes : ∀ a ∈ [s.reg 1,q+s.reg 1], ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j)),
    ∃ τ out es, SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem footprint s σ es out τ ∧
      SailX86.Rel T out τ ∧ out = ProcessorCopyReturn.output copied ∧
      out.reg 4 = s.reg 4+160 ∧ out.rip = s.mem.word (s.reg 4+152) 8 0 ∧
      out.reg 0 = s.mem.word (s.reg 4+32) 8 0 ∧
      out.reg 2 = s.mem.word (s.reg 4+40) 8 0 ∧
      out.reg 1 = s.mem.word (s.reg 4+48) 8 0 ∧
      out.reg 5 = s.mem.word (s.reg 4+136) 8 0 ∧
      out.reg 3 = s.mem.word (s.reg 4+144) 8 0 ∧
      ∀ a, out.mem a = if (a-s.reg 1).toNat < (s.reg 0).toNat then
        s.mem (s.reg 3+(a-s.reg 1)) else s.mem a :=
  @SailCopyFinish.result
