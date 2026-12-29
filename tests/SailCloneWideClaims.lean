-- SPDX-License-Identifier: Apache-2.0
import SailCloneWide
open Isa Isa.Core
open ProcessorCopy (bs)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub Op.eval

example : ∀ (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St),
    let pointer := s.mem.word (s.reg 7+0) 8 0
    let capacity := s.mem.word (s.reg 7+8) 8 0
    let count := s.mem.word (s.reg 7+16) 8 0
    let stores := [s.reg 4-8,s.reg 4-16,s.reg 4-24,s.reg 4-152,s.reg 4-144,s.reg 4-136,
      s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-160]
    let size := (s.reg 2).toNat*8
    let dst := count*8+(pointer+0)
    let m0 := ((s.mem.write (s.reg 4-8) 8 [s.reg 3]).write (s.reg 4-16) 8 [s.reg 5]).write (s.reg 4-24) 8 [s.reg 2]
    let m1 := (m0.write (s.reg 4-152) 8 [pointer]).write (s.reg 4-144) 8 [capacity]
    let m2 := (m1.write (s.reg 4-136) 8 [count]).write (s.reg 4-120) 8 [pointer]
    let m3 := (m2.write (s.reg 4-112) 8 [capacity]).write (s.reg 4-104) 8 [count]
    let frame := (m3.write (s.reg 4-160) 8 [base+83]).write (s.reg 4-104) 8 [count+s.reg 2]
    let readAddresses := [s.reg 7,s.reg 7+8,s.reg 7+16,s.reg 4-160,s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]
    let footprint : Event → Prop := fun e => (e.size = 0 ∧ e.isStore = false) ∨
      (e.size = 8 ∧ e.addr ∈ if e.isStore then stores else readAddresses) ∨
      (0 < e.size ∧ e.size ≤ 32 ∧ (e.addr-(if e.isStore then dst else s.reg 6)).toNat+e.size ≤ size)
    ∀ (_image : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base)
    (_stack : 160 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat ≤ (s.reg 4).toNat-152)
    (_descriptor : ∀ a ∈ [s.reg 4-8,s.reg 4-16,s.reg 4-24], ∀ off ∈ [0,8,16], ∀ j < 8,
      8 ≤ (s.reg 7+BitVec.ofNat 64 off+BitVec.ofNat 64 j-a).toNat)
    (_code : ∀ a ∈ stores, ∀ i < 518, 8 ≤ (base+BitVec.ofNat 64 i-a).toNat)
    (_slots : ∀ i v, ProcessorSlots.bs[i]? = some v → s.mem (base+992+BitVec.ofNat 64 i) = v)
    (_slotsCode : ∀ a ∈ stores, ∀ i < 177, 8 ≤ (base+992+BitVec.ofNat 64 i-a).toNat)
    (_room : count.toNat ≤ capacity.toNat ∧ (s.reg 2).toNat ≤ capacity.toNat-count.toNat)
    (_large : 16 < (s.reg 2).toNat) (_fits : (s.reg 2).toNat < 2^61)
    (_copyCode : ∀ i < 518, size ≤ (base+BitVec.ofNat 64 i-dst).toNat)
    (_copyStack : ∀ a ∈ [s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-16,s.reg 4-8,s.reg 4],
      ∀ j < 8, size ≤ (a+BitVec.ofNat 64 j-dst).toNat)
    (_source : ∀ j < size, ∀ a ∈ stores, 8 ≤ (s.reg 6+BitVec.ofNat 64 j-a).toNat)
    (_apart : ∀ j < size, size ≤ (s.reg 6+BitVec.ofNat 64 j-dst).toNat)
    (_relation : SailX86.Rel T s σ)
    (_pages : ∀ i < 1169+14, T.can (·.r) (base+BitVec.ofNat 64 i) ∧ T.can (·.x) (base+BitVec.ofNat 64 i))
    (_features : ∀ a, (a-base).toNat < 1169 → SailX86.Has σ s.mem a)
    (_readable : ∀ a ∈ readAddresses, ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (_writable : ∀ a ∈ stores, ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j))
    (_copyReads : ∀ j < size, T.can (·.r) (s.reg 6+BitVec.ofNat 64 j))
    (_copyWrites : ∀ j < size, T.can (·.w) (dst+BitVec.ofNat 64 j)),
    ∃ τ out es, SailX86.Goes T Observer.standard (ProcessorRun.image (s.mem.bytes base 1169)) base s.mem footprint s σ es out τ ∧
      SailX86.Rel T out τ ∧
      (out.reg 4 = s.reg 4+8 ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧
      out.reg 0 = pointer ∧ out.reg 2 = capacity ∧ out.reg 1 = count+s.reg 2 ∧
      out.reg 5 = s.reg 5 ∧ out.reg 3 = s.reg 3 ∧
      ∀ a, out.mem a = if (a-dst).toNat < size then s.mem (s.reg 6+(a-dst)) else frame a) :=
  @SailCloneWide.result
