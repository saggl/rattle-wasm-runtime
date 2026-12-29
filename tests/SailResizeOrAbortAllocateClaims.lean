-- SPDX-License-Identifier: Apache-2.0
import SailResizeOrAbortAllocate
open Isa Isa.Core ProcessorResizeOrAbort
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write Mem.bytes runM BitVec.add BitVec.sub BitVec.mul BitVec.ushiftRight

example : ∀ (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St),
    let entered := entryOutput base s
    let m := entered.mem
    let hb := base+48-3872
    let t := entered.reg 14+(hb+268825280)
    let h := m.word t 8 0
    let k := (BitVec.ofNat 64 ((entered.reg 1).toNat*8)+15) >>> 4
    let p := m.word (k*8+(h+32)) 8 0
    let b := m.word (p+16) 8 0
    let nxt := m.word b 8 0
    let used := m.word (p+24) 8 0
    let image := ProcessorRun.image (s.mem.bytes hb 4044)
    let footprint : Event → Prop := fun e => ((((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧ e.isStore = true ∧ e.addr = s.reg 4-16)) ∧
            (e.rip-base).toNat < 39) ∨
        ((e.size = 0 ∧ (e.rip-(base+48)).toNat < 172) ∨
          (((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
            if e.isStore then e.addr ∈ [p+16,p+24] else e.addr ∈ [t,k*8+(h+32),p+16,b,p+24,entered.reg 4])) ∧
            (e.rip-hb).toNat < 392)) ∨
        (((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧ e.isStore = false ∧ e.addr = s.reg 4)) ∧
          (e.rip-base).toNat < 39))
    ∀ (_empty : s.reg 2 = 0) (_size : s.reg 8 = 8)
    (_positive : 0 < (s.reg 1).toNat) (_small : (s.reg 1).toNat ≤ 128) (_align : (s.reg 9).toNat ≤ 16)
    (_stack : 8 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat ≤ (s.reg 4).toNat-8)
    (_loaded : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base) (_entryCode : ∀ i < 39, 8 ≤ (base+BitVec.ofNat 64 i-(s.reg 4-16)).toNat)
    (_resizeLoaded : ∀ i v, ProcessorResizeEnter.bs[i]? = some v → m (base+48+BitVec.ofNat 64 i) = v)
    (_heapLoaded : ∀ i v, ProcessorHeap.bs[i]? = some v → m (hb+BitVec.ofNat 64 i) = v)
    (_codeRoom : (base+48).toNat+172 ≤ 2^64)
    (_local : h ≠ 0) (_page : p ≠ 0) (_block : b ≠ 0)
    (_ret : ∀ a ∈ [p+16,p+24], ∀ j < 8, 8 ≤ (entered.reg 4+BitVec.ofNat 64 j-a).toNat)
    (_heapCode : ∀ a ∈ [p+16,p+24], ∀ i < 392, 8 ≤ (hb+BitVec.ofNat 64 i-a).toNat)
    (_keepCode : ∀ a ∈ [p+16,p+24], ∀ i < 39, 8 ≤ (base+BitVec.ofNat 64 i-a).toNat)
    (_keepReturn : ∀ a ∈ [p+16,p+24], ∀ j < 8, 8 ≤ (s.reg 4+BitVec.ofNat 64 j-a).toNat)
    (_relation : SailX86.Rel T s σ)
    (_pages : ∀ i < (s.mem.bytes hb 4044).length+14,
      T.can (·.r) (hb+BitVec.ofNat 64 i) ∧ T.can (·.x) (hb+BitVec.ofNat 64 i))
    (_features : ∀ a, (a-hb).toNat < 4044 → SailX86.Has σ s.mem a)
    (_reads : ∀ a ∈ [t,k*8+(h+32),p+16,b,p+24,s.reg 4-16,s.reg 4], ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (_writes : ∀ a ∈ [s.reg 4-16,p+16,p+24], ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j)),
    ∃ τ out es, SailX86.Goes T Observer.standard image hb s.mem footprint s σ es out τ ∧
      SailX86.Rel T out τ ∧
      out.reg 0 = b ∧ out.reg 2 = b ∧ out.reg 4 = s.reg 4+8 ∧
      out.rip = s.mem.word (s.reg 4) 8 0 ∧
      out.mem = (m.write (p+16) 8 [nxt]).write (p+24) 8 [used+1] ∧
      (out.reg 6).toNat = (s.reg 1).toNat*8 ∧
      (∀ l, l ∉ [0,1,2,4,6,7,8,9,10,16,17,18,19] → out.reg l = s.reg l) :=
  @SailResizeOrAbortAllocate.result
