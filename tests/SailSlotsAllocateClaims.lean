-- SPDX-License-Identifier: Apache-2.0
import SailSlotsAllocate
open Isa Isa.Core ProcessorSlotsAllocate
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write Mem.bytes runM BitVec.add BitVec.sub BitVec.mul BitVec.ushiftRight

example : ∀ (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St),
    let wb := base-21808
    let hb := wb+48-3872
    let entered := ProcessorSlots.growthOutput base s
    let inner := ProcessorResizeOrAbort.entryOutput wb entered
    let m := inner.mem
    let t := inner.reg 14+(hb+268825280)
    let h := m.word t 8 0
    let k := (BitVec.ofNat 64 ((inner.reg 1).toNat*8)+15) >>> 4
    let p := m.word (k*8+(h+32)) 8 0
    let b := m.word (p+16) 8 0
    let nxt := m.word b 8 0
    let used := m.word (p+24) 8 0
    let entryAccess : Event → Prop := fun e =>
      (((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
        e.addr ∈ if e.isStore then [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48]
          else [s.reg 7+16,s.reg 7+8,s.reg 7])) ∧ (e.rip-base).toNat < 126)
    let wrapperAccess : Event → Prop := fun e =>
      ((((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧ e.isStore = true ∧ e.addr = entered.reg 4-16)) ∧
          (e.rip-wb).toNat < 39) ∨
        ((e.size = 0 ∧ (e.rip-(wb+48)).toNat < 172) ∨
          (((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
            if e.isStore then e.addr ∈ [p+16,p+24] else e.addr ∈ [t,k*8+(h+32),p+16,b,p+24,inner.reg 4])) ∧
            (e.rip-hb).toNat < 392)) ∨
        (((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧ e.isStore = false ∧ e.addr = entered.reg 4)) ∧
          (e.rip-wb).toNat < 39))
    let footprint : Event → Prop := fun e => entryAccess e ∨ wrapperAccess e ∨
      (((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
        e.addr ∈ if e.isStore then [s.reg 7,s.reg 7+8,s.reg 7+16]
          else [s.reg 4-8,s.reg 4-24,s.reg 4-16,s.reg 7+16,s.reg 4])) ∧
        (e.rip-base).toNat ∈ [126,131,136,139,144,148,153,156,19,23])
    let image := ProcessorRun.image (s.mem.bytes hb 25809)
    ∀ (_empty : s.mem.word (s.reg 7+16) 8 0 = 0 ∧ s.mem.word (s.reg 7+8) 8 0 = 0)
    (_positive : 0 < (s.reg 6).toNat) (_small : (s.reg 6).toNat ≤ 128)
    (_stack : 64 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat ≤ (s.reg 4).toNat-56)
    (_loaded : ∀ i v, ProcessorSlots.bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base)
    (_pointer : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24], ∀ j < 8, 8 ≤ (s.reg 7+BitVec.ofNat 64 j-a).toNat)
    (_entryCode : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48], ∀ i < 177, 8 ≤ (base+BitVec.ofNat 64 i-a).toNat)
    (_wrapperLoaded : ∀ i v, ProcessorResizeOrAbort.bs[i]? = some v → entered.mem (wb+BitVec.ofNat 64 i) = v)
    (_wrapperCode : ∀ i < 39, 8 ≤ (wb+BitVec.ofNat 64 i-(entered.reg 4-16)).toNat)
    (_resizeLoaded : ∀ i v, ProcessorResizeEnter.bs[i]? = some v → m (wb+48+BitVec.ofNat 64 i) = v)
    (_heapLoaded : ∀ i v, ProcessorHeap.bs[i]? = some v → m (hb+BitVec.ofNat 64 i) = v)
    (_codeRoom : (wb+48).toNat+172 ≤ 2^64)
    (_local : h ≠ 0) (_page : p ≠ 0) (_block : b ≠ 0)
    (_ret : ∀ a ∈ [p+16,p+24], ∀ j < 8, 8 ≤ (inner.reg 4+BitVec.ofNat 64 j-a).toNat)
    (_heapCode : ∀ a ∈ [p+16,p+24], ∀ i < 392, 8 ≤ (hb+BitVec.ofNat 64 i-a).toNat)
    (_keepWrapper : ∀ a ∈ [p+16,p+24], ∀ i < 39, 8 ≤ (wb+BitVec.ofNat 64 i-a).toNat)
    (_keepReturn : ∀ a ∈ [p+16,p+24], ∀ j < 8, 8 ≤ (s.reg 4-48+BitVec.ofNat 64 j-a).toNat)
    (_savedSeparate : ∀ a ∈ [s.reg 4-64,p+16,p+24], ∀ b ∈ [s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4,s.reg 7+16],
      ∀ j < 8, 8 ≤ (b+BitVec.ofNat 64 j-a).toNat)
    (_countSeparate : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48], ∀ j < 8, 8 ≤ (s.reg 7+16+BitVec.ofNat 64 j-a).toNat)
    (_slotsCode : ∀ a ∈ [s.reg 4-64,p+16,p+24], ∀ i < 177, 8 ≤ (base+BitVec.ofNat 64 i-a).toNat)
    (_resumeReads : (∀ j < 8, 8 ≤ (s.reg 4-24+BitVec.ofNat 64 j-s.reg 7).toNat) ∧
      (∀ a ∈ [s.reg 7,s.reg 7+8], ∀ j < 8, 8 ≤ (s.reg 4-16+BitVec.ofNat 64 j-a).toNat) ∧
      (∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16], ∀ j < 8, 8 ≤ (s.reg 4+BitVec.ofNat 64 j-a).toNat))
    (_resumeCode : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16], ∀ i < 177, 8 ≤ (base+BitVec.ofNat 64 i-a).toNat)
    (_relation : SailX86.Rel T s σ)
    (_pages : ∀ i < (s.mem.bytes hb 25809).length+14,
      T.can (·.r) (hb+BitVec.ofNat 64 i) ∧ T.can (·.x) (hb+BitVec.ofNat 64 i))
    (_features : ∀ a, (a-hb).toNat < 25809 → SailX86.Has σ s.mem a)
    (_readable : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16,t,k*8+(h+32),p+16,b,p+24,s.reg 4-64,s.reg 4-48,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4], ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (_writable : ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48,s.reg 4-64,p+16,p+24,s.reg 7,s.reg 7+8,s.reg 7+16], ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j)),
    ∃ τ out es, SailX86.Goes T Observer.standard image hb s.mem footprint s σ es out τ ∧
      SailX86.Rel T out τ ∧
      out.reg 0 = ProcessorSlots.growthWanted s ∧ out.reg 2 = s.reg 7 ∧
      out.reg 4 = s.reg 4+8 ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧
      out.mem = ((((m.write (p+16) 8 [nxt]).write (p+24) 8 [used+1]).write (s.reg 7) 8 [b]).write
        (s.reg 7+8) 8 [ProcessorSlots.growthWanted s]).write (s.reg 7+16) 8 [s.reg 6] ∧
      (out.mem.word (s.reg 7+16) 8 0).toNat = (s.reg 6).toNat ∧
      (s.reg 6).toNat ≤ (out.reg 0).toNat ∧
      (∀ l, l ∉ [0,1,2,4,6,7,8,9,10,16,17,18,19] → out.reg l = s.reg l) :=
  @SailSlotsAllocate.result
