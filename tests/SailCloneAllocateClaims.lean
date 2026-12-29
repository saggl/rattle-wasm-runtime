-- SPDX-License-Identifier: Apache-2.0
import SailCloneAllocate
open Isa Isa.Core
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write Mem.bytes runM BitVec.add BitVec.sub BitVec.mul BitVec.ushiftRight

attribute [local irreducible] ProcessorCloneEnter.output ProcessorSlots.growthOutput ProcessorResizeOrAbort.entryOutput ProcessorSlots.growthWanted ProcessorCopyReturn.output ProcessorCopyBody.copied ProcessorCopyWideBody.copied ProcessorCloneResume.output ProcessorCloneAllocate.Trace ProcessorCloneAllocate.FinishTrace

example : ∀ (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St),
    let slot := ProcessorCloneEnter.output base s
    let sb := base+992
    let wb := sb-21808
    let hb := wb+48-3872
    let entered := ProcessorSlots.growthOutput sb slot
    let inner := ProcessorResizeOrAbort.entryOutput wb entered
    let m := inner.mem
    let t := inner.reg 14+(hb+268825280)
    let h := m.word t 8 0
    let k := (BitVec.ofNat 64 ((inner.reg 1).toNat*8)+15) >>> 4
    let p := m.word (k*8+(h+32)) 8 0
    let b := m.word (p+16) 8 0
    let nxt := m.word b 8 0
    let used := m.word (p+24) 8 0
    let cap := ProcessorSlots.growthWanted slot
    let size := (s.reg 2).toNat*8
    let initialStores := [s.reg 4-8,s.reg 4-16,s.reg 4-24,s.reg 4-152,s.reg 4-144,s.reg 4-136,
      s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-160]
    let allocatedStores := [slot.reg 4-16,slot.reg 4-8,slot.reg 4-24,slot.reg 4-48,slot.reg 4-64,
      p+16,p+24,slot.reg 7,slot.reg 7+8,slot.reg 7+16]
    let stores := initialStores ++ allocatedStores
    let readAddresses := [s.reg 7,s.reg 7+8,s.reg 7+16,s.reg 4-160,s.reg 4-120,s.reg 4-112,s.reg 4-104,
      s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4] ++ [slot.reg 7,slot.reg 7+8,slot.reg 7+16,
      t,k*8+(h+32),p+16,b,p+24,slot.reg 4-64,slot.reg 4-48,slot.reg 4-24,slot.reg 4-16,slot.reg 4-8,slot.reg 4]
    let frame := ((((m.write (p+16) 8 [nxt]).write (p+24) 8 [used+1]).write (slot.reg 7) 8 [b]).write
      (slot.reg 7+8) 8 [cap]).write (slot.reg 7+16) 8 [slot.reg 6]
    let image := ProcessorRun.image (s.mem.bytes hb 25809)
    let footprint : Event → Prop := fun e => e.size = 0 ∨
      (e.size = 8 ∧ e.addr ∈ if e.isStore then stores else readAddresses) ∨
      (0 < e.size ∧ e.size ≤ 32 ∧ (e.addr-(if e.isStore then b else s.reg 6)).toNat+e.size ≤ size)
    ∀ (_image : ∀ i v, ProcessorCopy.bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base)
    (_stack : 224 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat ≤ (s.reg 4).toNat-216)
    (_descriptor : ∀ a ∈ [s.reg 4-8,s.reg 4-16,s.reg 4-24], ∀ off ∈ [0,8,16], ∀ j < 8,
      8 ≤ (s.reg 7+BitVec.ofNat 64 off+BitVec.ofNat 64 j-a).toNat)
    (_slots : ∀ i v, ProcessorSlots.bs[i]? = some v → s.mem (sb+BitVec.ofNat 64 i) = v)
    (_slotsCode : ∀ a ∈ initialStores, ∀ i < 177, 8 ≤ (sb+BitVec.ofNat 64 i-a).toNat)
    (_empty : s.mem.word (s.reg 7+16) 8 0 = 0 ∧ s.mem.word (s.reg 7+8) 8 0 = 0)
    (_positive : 0 < (s.reg 2).toNat) (_small : (s.reg 2).toNat ≤ 128)
    (_entryCode : ∀ a ∈ [slot.reg 4-16,slot.reg 4-8,slot.reg 4-24,slot.reg 4-48], ∀ i < 177, 8 ≤ (sb+BitVec.ofNat 64 i-a).toNat)
    (_wrapperLoaded : ∀ i v, ProcessorResizeOrAbort.bs[i]? = some v → entered.mem (wb+BitVec.ofNat 64 i) = v)
    (_wrapperCode : ∀ i < 39, 8 ≤ (wb+BitVec.ofNat 64 i-(entered.reg 4-16)).toNat)
    (_resizeLoaded : ∀ i v, ProcessorResizeEnter.bs[i]? = some v → m (wb+48+BitVec.ofNat 64 i) = v)
    (_heapLoaded : ∀ i v, ProcessorHeap.bs[i]? = some v → m (hb+BitVec.ofNat 64 i) = v)
    (_codeRoom : (wb+48).toNat+172 ≤ 2^64)
    (_local : h ≠ 0) (_page : p ≠ 0) (_block : b ≠ 0)
    (_ret : ∀ a ∈ [p+16,p+24], ∀ j < 8, 8 ≤ (inner.reg 4+BitVec.ofNat 64 j-a).toNat)
    (_heapCode : ∀ a ∈ [p+16,p+24], ∀ i < 392, 8 ≤ (hb+BitVec.ofNat 64 i-a).toNat)
    (_keepWrapper : ∀ a ∈ [p+16,p+24], ∀ i < 39, 8 ≤ (wb+BitVec.ofNat 64 i-a).toNat)
    (_keepReturn : ∀ a ∈ [p+16,p+24], ∀ j < 8, 8 ≤ (slot.reg 4-48+BitVec.ofNat 64 j-a).toNat)
    (_savedSeparate : ∀ a ∈ [slot.reg 4-64,p+16,p+24], ∀ b ∈ [slot.reg 4-24,slot.reg 4-16,slot.reg 4-8,slot.reg 4,slot.reg 7+16],
      ∀ j < 8, 8 ≤ (b+BitVec.ofNat 64 j-a).toNat)
    (_allocatorCode : ∀ a ∈ [slot.reg 4-64,p+16,p+24], ∀ i < 177, 8 ≤ (sb+BitVec.ofNat 64 i-a).toNat)
    (_resumeCode : ∀ a ∈ [slot.reg 7,slot.reg 7+8,slot.reg 7+16], ∀ i < 177, 8 ≤ (sb+BitVec.ofNat 64 i-a).toNat)
    (_reserveCode : ∀ a ∈ stores, ∀ i < 518, 8 ≤ (base+BitVec.ofNat 64 i-a).toNat)
    (_outer : ∀ a ∈ [p+16,p+24], ∀ q ∈ [s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4], ∀ j < 8,
      8 ≤ (q+BitVec.ofNat 64 j-a).toNat)
    (_copyCode : ∀ i < 518, size ≤ (base+BitVec.ofNat 64 i-b).toNat)
    (_copyStack : ∀ a ∈ [s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-16,s.reg 4-8,s.reg 4], ∀ j < 8,
      size ≤ (a+BitVec.ofNat 64 j-b).toNat)
    (_source : ∀ j < size, ∀ a ∈ stores, 8 ≤ (s.reg 6+BitVec.ofNat 64 j-a).toNat)
    (_apart : 16 < (s.reg 2).toNat → ∀ j < size, size ≤ (s.reg 6+BitVec.ofNat 64 j-b).toNat)
    (_relation : SailX86.Rel T s σ)
    (_pages : SailX86.Pages T image hb)
    (_features : ∀ a, (a-hb).toNat < 25809 → SailX86.Has σ s.mem a)
    (_readable : ∀ a ∈ readAddresses, ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (_writable : ∀ a ∈ stores, ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j))
    (_copyReads : ∀ j < size, T.can (·.r) (s.reg 6+BitVec.ofNat 64 j))
    (_copyWrites : ∀ j < size, T.can (·.w) (b+BitVec.ofNat 64 j)),
    ∃ τ out es, SailX86.Goes T Observer.standard image hb s.mem footprint s σ es out τ ∧
      SailX86.Rel T out τ ∧
      ((out.reg 4 = s.reg 4+8 ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧
       out.reg 0 = b ∧ out.reg 2 = cap ∧ out.reg 1 = s.reg 2 ∧
       out.reg 5 = s.reg 5 ∧ out.reg 3 = s.reg 3 ∧
       ∀ a, out.mem a = if (a-b).toNat < size then s.mem (s.reg 6+(a-b)) else frame a) ∧ (out.reg 2).toNat = max 4 (s.reg 2).toNat) :=
  @SailCloneAllocate.result
