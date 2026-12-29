-- SPDX-License-Identifier: Apache-2.0
import SailHeap
open Isa Isa.Core ProcessorHeap
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
attribute [local irreducible] Mem.word Mem.write runM BitVec.add BitVec.sub BitVec.mul BitVec.ushiftRight SailX86.Has SailX86.Setup.can

example : ∀ (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St),
    let t := s.reg 14+(base+268825280)
    let h := s.mem.word t 8 0
    let k := (s.reg 6+15) >>> 4
    let p := s.mem.word (k*8+(h+32)) 8 0
    let b := s.mem.word (p+16) 8 0
    let nxt := s.mem.word b 8 0
    let used := s.mem.word (p+24) 8 0
    let out : State :=
      {reg := setAll s.reg [(0,0),(1,p),(2,b),(4,s.reg 4+8),(7,h),(8,k),(9,s.reg 2),(16,0),(17,1),(18,0),(19,0)]
       mem := (s.mem.write (p+16) 8 [nxt]).write (p+24) 8 [used+1]
       rip := s.mem.word (s.reg 4) 8 0}
    ∀ (_loaded : ∀ i v, bs[i]? = some v → s.mem (base+BitVec.ofNat 64 i) = v)
    (_pc : s.rip = base)
    (_room : 0 < (s.reg 6).toNat ∧ (s.reg 6).toNat ≤ 1024 ∧ (s.reg 2).toNat ≤ 16 ∧ h ≠ 0 ∧ p ≠ 0 ∧ b ≠ 0)
    (_ret : ∀ a ∈ [p+16,p+24], ∀ j < 8, 8 ≤ (s.reg 4+BitVec.ofNat 64 j-a).toNat)
    (_code : ∀ a ∈ [p+16,p+24], ∀ i < 392, 8 ≤ (base+BitVec.ofNat 64 i-a).toNat)
    (_relation : SailX86.Rel T s σ)
    (_pages : ∀ i < 392+14, T.can (·.r) (base+BitVec.ofNat 64 i) ∧ T.can (·.x) (base+BitVec.ofNat 64 i))
    (_features : ∀ a, (a-base).toNat < 392 → SailX86.Has σ s.mem a)
    (_reads : ∀ a ∈ [t,k*8+(h+32),p+16,b,p+24,s.reg 4], ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (_writes : ∀ a ∈ [p+16,p+24], ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j)),
    ∃ τ es, SailX86.Goes T Observer.standard (ProcessorRun.image bs) base s.mem
      (fun e => ((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
          if e.isStore then e.addr ∈ [p+16,p+24] else e.addr ∈ [t,k*8+(h+32),p+16,b,p+24,s.reg 4])) ∧
        (e.rip-base).toNat < 392) s σ es out τ ∧ SailX86.Rel T out τ :=
  @SailHeap.result
