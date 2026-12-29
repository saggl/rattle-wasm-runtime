-- SPDX-License-Identifier: Apache-2.0
import SailCopyWideBody
open Isa Isa.Core
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] ProcessorCopyLoopMachine.iterate ProcessorCopyLoopMachine.pair
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval List.range List.flatMap

example : ∀ (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St),
    let chosen := ProcessorCopySelect.output base s
    let copied := ProcessorCopyWide.output base chosen
    let footprint : Event → Prop := fun e =>
      ((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 32 ∧
        (e.addr-(if e.isStore then s.reg 1 else s.reg 3)).toNat+32 ≤ (s.reg 0).toNat)) ∨
      (e.isStore = false ∧ (e.size = 0 ∨ e.size = 8 ∧
        e.addr ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152]))
    ∀ (_large : 128 < (s.reg 0).toNat)
    (_apart : ∀ j < (s.reg 0).toNat, (s.reg 0).toNat ≤ (s.reg 3+BitVec.ofNat 64 j-s.reg 1).toNat)
    (_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base+131)
    (_code : ∀ i < 518, (s.reg 0).toNat ≤ (base+BitVec.ofNat 64 i-s.reg 1).toNat)
    (_stack : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],
      ∀ j < 8, (s.reg 0).toNat ≤ (a+BitVec.ofNat 64 j-s.reg 1).toNat)
    (_relation : SailX86.Rel T s σ)
    (_pages : ∀ i < 518+14, T.can (·.r) (base+BitVec.ofNat 64 i) ∧ T.can (·.x) (base+BitVec.ofNat 64 i))
    (_features : ∀ a, (a-base).toNat < 518 → SailX86.Has σ s.mem a)
    (_reads : ∀ j < (s.reg 0).toNat, T.can (·.r) (s.reg 3+BitVec.ofNat 64 j))
    (_stackReads : ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],
      ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (_writes : ∀ j < (s.reg 0).toNat, T.can (·.w) (s.reg 1+BitVec.ofNat 64 j)),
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
  @SailCopyWideBody.result
