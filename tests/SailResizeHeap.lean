-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorResizeHeap

noncomputable section
namespace SailResizeHeap
open Isa Isa.Core ProcessorResizeHeap
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write
-- The actual memory span from heap entry through the end of resize.
-- Bytes between the two routines remain arbitrary and are never executed here.
def img (base : W) (s : State) : Image :=
  ProcessorRun.image (s.mem.bytes (heapBase base) 4044)

private theorem inside (base : W) (s : State) (e : Event) (h : Access base s e) :
    (img base s).Runs (heapBase base) e := by
  change (e.rip-heapBase base).toNat < (s.mem.bytes (heapBase base) 4044).length
  simp only [Mem.bytes,List.length_map,List.length_range]
  rcases h with ⟨_,h⟩ | ⟨_,h⟩
  · change (e.rip-base).toNat < 172 at h
    have eq : e.rip-heapBase base = (e.rip-base)+3872 := by simp [heapBase]; bv_omega
    rw [eq,BitVec.toNat_add]
    change ((e.rip-base).toNat+3872)%2^64 < 4044
    omega
  · change (e.rip-heapBase base).toNat < 392 at h
    omega

theorem result (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (empty : s.reg 2 = 0) (size : s.reg 8 = 8)
    (positive : 0 < (s.reg 1).toNat) (small : (s.reg 1).toNat ≤ 128)
    (align : (s.reg 9).toNat ≤ 16)
    (loaded : ProcessorResizeEnter.img.In base s.mem)
    (heapLoaded : (ProcessorRun.image ProcessorHeap.bs).In (heapBase base) s.mem)
    (pc : s.rip = base) (codeRoom : base.toNat + ProcessorResizeEnter.bs.length ≤ 2^64)
    (localNonzero : ProcessorHeap.localHeap (heapBase base) (inputs s) ≠ 0)
    (page : ProcessorHeap.page (heapBase base) (inputs s) ≠ 0)
    (block : ProcessorHeap.block (heapBase base) (inputs s) ≠ 0)
    (ret : ProcessorHeap.ReturnSeparate (heapBase base) (inputs s))
    (code : ProcessorHeap.CodeSeparate (heapBase base) (inputs s))
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T (img base s) (heapBase base))
    (features : ∀ a, (a-heapBase base).toNat < 4044 → SailX86.Has σ s.mem a)
    (reads : ∀ a ∈ [ProcessorHeap.tlsAddress (heapBase base) (inputs s),
      ProcessorHeap.binAddress (heapBase base) (inputs s),ProcessorHeap.page (heapBase base) (inputs s)+16,
      ProcessorHeap.block (heapBase base) (inputs s),ProcessorHeap.page (heapBase base) (inputs s)+24,s.reg 4],
      ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (writes : ∀ a ∈ [ProcessorHeap.page (heapBase base) (inputs s)+16,ProcessorHeap.page (heapBase base) (inputs s)+24],
      ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j)) :
    ∃ τ out es, SailX86.Goes T Observer.standard (img base s) (heapBase base) s.mem (Access base s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  have allowed e (h : Access base s e) : SailX86.Allowed T e := by
    intro j hj
    rcases h with ⟨zero,_⟩ | ⟨h,_⟩
    · omega
    rcases h with ⟨zero,_⟩ | ⟨size,addr⟩
    · omega
    cases st : e.isStore
    · rw [st] at addr
      exact reads e.addr addr j (by omega)
    · rw [st] at addr
      exact writes e.addr addr j (by omega)
  have runs u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (Outcome base s out ∧ ∀ e ∈ es, (img base s).Runs (heapBase base) e) ∧
      ∀ e ∈ es, Access base s e ∧ (img base s).Runs (heapBase base) e := by
    obtain ⟨n,out,es,ran,r0,r2,r4,rip,mem,bytes,frame,safe⟩ := ProcessorResizeHeap.result base s u empty size positive small align
      loaded heapLoaded pc codeRoom localNonzero page block ret code
    exact ⟨n,out,es,ran,⟨⟨r0,r2,r4,rip,mem,bytes,frame⟩,fun e he => inside base s e (safe e he)⟩,
      fun e he => ⟨safe e he,inside base s e (safe e he)⟩⟩
  obtain ⟨τ,out,es,goes,answer,_⟩ := SailX86.carry SailX86.walks
    (by decide : .accessMask ∈ Observer.standard) relation pages allowed runs
    (fun _ _ q e he _ => features e.rip (by
      have h := q.2 e he
      change (e.rip-heapBase base).toNat < (s.mem.bytes (heapBase base) 4044).length at h
      simpa only [Mem.bytes,List.length_map,List.length_range] using h))
  exact ⟨τ,out,es,goes,SailReturn.related goes,answer⟩

-- A bounded processor model witness, not actual Linux process initialization.
theorem hosted (base : W) (s : State)
    (empty : s.reg 2 = 0) (size : s.reg 8 = 8)
    (positive : 0 < (s.reg 1).toNat) (small : (s.reg 1).toNat ≤ 128)
    (align : (s.reg 9).toNat ≤ 16)
    (loaded : ProcessorResizeEnter.img.In base s.mem)
    (heapLoaded : (ProcessorRun.image ProcessorHeap.bs).In (heapBase base) s.mem)
    (pc : s.rip = base)
    (localNonzero : ProcessorHeap.localHeap (heapBase base) (inputs s) ≠ 0)
    (page : ProcessorHeap.page (heapBase base) (inputs s) ≠ 0)
    (block : ProcessorHeap.block (heapBase base) (inputs s) ≠ 0)
    (ret : ProcessorHeap.ReturnSeparate (heapBase base) (inputs s))
    (codeRoom : (heapBase base).toNat + 4044 + 14 ≤ 2^21)
    (readRoom : ∀ a ∈ [ProcessorHeap.tlsAddress (heapBase base) (inputs s),
      ProcessorHeap.binAddress (heapBase base) (inputs s),ProcessorHeap.page (heapBase base) (inputs s)+16,
      ProcessorHeap.block (heapBase base) (inputs s),ProcessorHeap.page (heapBase base) (inputs s)+24,s.reg 4],
      a.toNat+8 ≤ 2^22)
    (writeRoom : ∀ a ∈ [ProcessorHeap.page (heapBase base) (inputs s)+16,ProcessorHeap.page (heapBase base) (inputs s)+24],
      2^21 ≤ a.toNat ∧ a.toNat+8 ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T (img base s) (heapBase base) ∧
      SailX86.Goes T Observer.standard (img base s) (heapBase base) s.mem (Access base s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  have length : (img base s).bytes.length = 4044 := by
    simp only [img,ProcessorRun.image,Mem.bytes,List.length_map,List.length_range]
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted (I := img base s) (base := heapBase base)
    (by simpa only [length] using codeRoom) s flags mxcsr
  have reads a (ha : a ∈ [ProcessorHeap.tlsAddress (heapBase base) (inputs s),
      ProcessorHeap.binAddress (heapBase base) (inputs s),ProcessorHeap.page (heapBase base) (inputs s)+16,
      ProcessorHeap.block (heapBase base) (inputs s),ProcessorHeap.page (heapBase base) (inputs s)+24,s.reg 4])
      j (hj : j < 8) : T.can (·.r) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 := by
      have := readRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,false,[]⟩ (Or.inr ⟨bound,by simp⟩) 0 (by simp)
    simpa using h
  have writes a (ha : a ∈ [ProcessorHeap.page (heapBase base) (inputs s)+16,ProcessorHeap.page (heapBase base) (inputs s)+24])
      j (hj : j < 8) : T.can (·.w) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 ∧ 2^21 ≤ (a+BitVec.ofNat 64 j).toNat := by
      have := writeRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,true,[]⟩ (Or.inr ⟨bound.1,by simpa using bound.2⟩) 0 (by simp)
    simpa using h
  have code : ProcessorHeap.CodeSeparate (heapBase base) (inputs s) := by
    intro a ha k hk
    have := writeRoom a ha
    change k < 392 at hk
    rw [BitVec.toNat_sub,BitVec.toNat_add (heapBase base) (BitVec.ofNat 64 k),BitVec.toNat_ofNat]
    omega
  have resizeRoom : base.toNat + ProcessorResizeEnter.bs.length ≤ 2^64 := by
    have back : base = heapBase base+3872 := by simp [heapBase]; bv_omega
    rw [back,BitVec.toNat_add]
    change ((heapBase base).toNat+3872)%2^64+172 ≤ 2^64
    omega
  obtain ⟨τ,out,es,goes,related,answer⟩ := result base s T σ empty size positive small align loaded heapLoaded
    pc resizeRoom localNonzero page block ret code relation pages (fun a _ => features a) reads writes
  exact ⟨T,σ,τ,out,es,relation,pages,goes,related,answer⟩

#print axioms result
#print axioms hosted
end SailResizeHeap
