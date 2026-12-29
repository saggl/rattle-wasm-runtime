-- SPDX-License-Identifier: Apache-2.0
import SailSlotsAllocate
import ProcessorCloneAllocate
noncomputable section
namespace SailCloneAllocate
open Isa Isa.Core ProcessorCloneAllocate
open ProcessorSlotsAllocate (wrapperBase heapBase view page block SavedSeparate)
open ProcessorSlots (growthOutput)
open ProcessorCloneEnter (field)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write Mem.bytes

def origin (base : W) : W := heapBase (base+992)
def img (base : W) (s : State) : Image := ProcessorRun.image (s.mem.bytes (origin base) 25809)

def Outcome (base : W) (s out : State) : Prop :=
  ProcessorCloneAllocate.Outcome base s out ∧ (out.reg 2).toNat = max 4 (s.reg 2).toNat

private theorem inside (base : W) (s mid : State) (e : Event)
    (trace : Trace base s e ∨ FinishTrace base mid e) : (img base s).Runs (origin base) e := by
  have clone (h : (ProcessorRun.image ProcessorCopy.bs).Runs base e) : (img base s).Runs (origin base) e := by
    change (e.rip-base).toNat < 518 at h
    have offset : base = origin base+24640 := by
      simp only [origin,heapBase,wrapperBase,ProcessorResizeOrAbortAllocate.heapBase,ProcessorResizeHeap.heapBase]
      bv_omega
    have eq : e.rip-origin base = (e.rip-base)+24640 := by bv_omega
    change (e.rip-origin base).toNat < (s.mem.bytes (origin base) 25809).length
    simp only [Mem.bytes,List.length_map,List.length_range]
    rw [eq,BitVec.toNat_add]
    change ((e.rip-base).toNat+24640)%2^64 < 25809
    omega
  rcases trace with entry | finish
  · rcases entry with ⟨_,pos⟩ | allocation
    · exact clone pos
    · have h := SailSlotsAllocate.inside (base+992) (entered base s) e allocation
      change (e.rip-origin base).toNat < (s.mem.bytes (origin base) 25809).length
      change (e.rip-origin base).toNat < ((entered base s).mem.bytes (origin base) 25809).length at h
      simpa only [Mem.bytes,List.length_map,List.length_range] using h
  · exact finish.elim (fun h => clone h.2) (fun h => clone h.2)

theorem result (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : (ProcessorRun.image ProcessorCopy.bs).In base s.mem) (pc : s.rip = base)
    (stack : StackRoom s) (descriptor : ProcessorCloneEnter.DescriptorSeparate s)
    (slots : (ProcessorRun.image ProcessorSlots.bs).In (base+992) s.mem)
    (slotsCode : ProcessorCloneReserve.Separate base s)
    (empty : field s 16 = 0 ∧ field s 8 = 0)
    (positive : 0 < (s.reg 2).toNat) (small : (s.reg 2).toNat ≤ 128)
    (entryCode : ProcessorSlots.EntrySeparate (base+992) (entered base s))
    (wrapperLoaded : (ProcessorRun.image ProcessorResizeOrAbort.bs).In (wrapperBase (base+992)) (growthOutput (base+992) (entered base s)).mem)
    (wrapperCode : ProcessorResizeOrAbort.EntrySeparate (wrapperBase (base+992)) (growthOutput (base+992) (entered base s)))
    (resizeLoaded : ProcessorResizeEnter.img.In (wrapperBase (base+992)+48)
      (ProcessorResizeOrAbort.entryOutput (wrapperBase (base+992)) (growthOutput (base+992) (entered base s))).mem)
    (heapLoaded : (ProcessorRun.image ProcessorHeap.bs).In (heapBase (base+992))
      (ProcessorResizeOrAbort.entryOutput (wrapperBase (base+992)) (growthOutput (base+992) (entered base s))).mem)
    (codeRoom : (wrapperBase (base+992)+48).toNat+172 ≤ 2^64)
    (localNonzero : ProcessorHeap.localHeap (heapBase (base+992)) (view (base+992) (entered base s)) ≠ 0)
    (pageNonzero : page (base+992) (entered base s) ≠ 0) (blockNonzero : block (base+992) (entered base s) ≠ 0)
    (ret : ProcessorHeap.ReturnSeparate (heapBase (base+992)) (view (base+992) (entered base s)))
    (heapCode : ProcessorHeap.CodeSeparate (heapBase (base+992)) (view (base+992) (entered base s)))
    (keepWrapper : ∀ a ∈ [page (base+992) (entered base s)+16,page (base+992) (entered base s)+24], ∀ i < 39,
      8 ≤ (wrapperBase (base+992)+BitVec.ofNat 64 i-a).toNat)
    (keepReturn : ∀ a ∈ [page (base+992) (entered base s)+16,page (base+992) (entered base s)+24], ∀ j < 8,
      8 ≤ ((entered base s).reg 4-48+BitVec.ofNat 64 j-a).toNat)
    (savedSeparate : SavedSeparate (base+992) (entered base s))
    (allocatorCode : ∀ a ∈ [(entered base s).reg 4-64,page (base+992) (entered base s)+16,page (base+992) (entered base s)+24], ∀ i < 177,
      8 ≤ ((base+992)+BitVec.ofNat 64 i-a).toNat)
    (resumeCode : ∀ a ∈ [(entered base s).reg 7,(entered base s).reg 7+8,(entered base s).reg 7+16], ∀ i < 177,
      8 ≤ ((base+992)+BitVec.ofNat 64 i-a).toNat)
    (reserveCode : ∀ p ∈ writeAddresses base s, ∀ i < ProcessorCopy.bs.length,
      8 ≤ (base+BitVec.ofNat 64 i-p).toNat)
    (outer : OuterSeparate base s)
    (copyCode : CopyCodeSeparate base s) (copyStack : CopyStackSeparate base s)
    (source : ∀ j < length s, ∀ p ∈ writeAddresses base s, 8 ≤ (s.reg 6+BitVec.ofNat 64 j-p).toNat)
    (apart : 16 < (s.reg 2).toNat → CopySeparate base s)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T (img base s) (origin base))
    (features : ∀ a, (a-origin base).toNat < 25809 → SailX86.Has σ s.mem a)
    (readable : ∀ a ∈ readAddresses base s, ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (writable : ∀ a ∈ writeAddresses base s, ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j))
    (copyReads : ∀ j < length s, T.can (·.r) (s.reg 6+BitVec.ofNat 64 j))
    (copyWrites : ∀ j < length s, T.can (·.w) (destination base s+BitVec.ofNat 64 j)) :
    ∃ τ out es, SailX86.Goes T Observer.standard (img base s) (origin base) s.mem (Footprint base s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  have allowed e (h : Footprint base s e) : SailX86.Allowed T e := by
    intro j hj
    rcases h with zero | ⟨size,addr⟩ | ⟨_,_,span⟩
    · omega
    · cases st : e.isStore
      · rw [st] at addr
        exact readable e.addr addr j (by omega)
      · rw [st] at addr
        exact writable e.addr addr j (by omega)
    · have address (p : W) : e.addr+BitVec.ofNat 64 j = p+BitVec.ofNat 64 ((e.addr-p).toNat+j) := by
        rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
        bv_omega
      cases st : e.isStore
      · simp only [st,Bool.false_eq_true,↓reduceIte] at span
        rw [address (s.reg 6)]
        exact copyReads _ (by omega)
      · simp only [st,↓reduceIte] at span
        rw [address (destination base s)]
        exact copyWrites _ (by omega)
  have runs u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (Outcome base s out ∧ ∀ e ∈ es, (img base s).Runs (origin base) e) ∧
      ∀ e ∈ es, Footprint base s e ∧ (img base s).Runs (origin base) e := by
    obtain ⟨n,mid,_,out,es,ran,reserved,_,answer,capacity,trace⟩ := ProcessorCloneAllocate.result base s u loaded pc stack descriptor
      slots slotsCode empty positive small entryCode wrapperLoaded wrapperCode resizeLoaded heapLoaded codeRoom
      localNonzero pageNonzero blockNonzero ret heapCode keepWrapper keepReturn savedSeparate allocatorCode resumeCode
      reserveCode outer copyCode copyStack source apart
    exact ⟨n,out,es,ran,⟨⟨answer,capacity⟩,fun e he => inside base s mid e (trace e he).2⟩,
      fun e he => ⟨(trace e he).1,inside base s mid e (trace e he).2⟩⟩
  obtain ⟨τ,out,es,goes,answer,_⟩ := SailX86.carry SailX86.walks
    (by decide : .accessMask ∈ Observer.standard) relation pages allowed runs
    (fun _ _ q e he _ => features e.rip (by
      have h := q.2 e he
      change (e.rip-origin base).toNat < (s.mem.bytes (origin base) 25809).length at h
      simpa only [Mem.bytes,List.length_map,List.length_range] using h))
  exact ⟨τ,out,es,goes,SailReturn.related goes,answer⟩

#print axioms result
theorem hosted (base : W) (s : State)
    (loaded : (ProcessorRun.image ProcessorCopy.bs).In base s.mem) (pc : s.rip = base)
    (stack : StackRoom s) (descriptor : ProcessorCloneEnter.DescriptorSeparate s)
    (slots : (ProcessorRun.image ProcessorSlots.bs).In (base+992) s.mem)
    (slotsCode : ProcessorCloneReserve.Separate base s)
    (empty : field s 16 = 0 ∧ field s 8 = 0)
    (positive : 0 < (s.reg 2).toNat) (small : (s.reg 2).toNat ≤ 128)
    (entryCode : ProcessorSlots.EntrySeparate (base+992) (entered base s))
    (wrapperLoaded : (ProcessorRun.image ProcessorResizeOrAbort.bs).In (wrapperBase (base+992)) (growthOutput (base+992) (entered base s)).mem)
    (wrapperCode : ProcessorResizeOrAbort.EntrySeparate (wrapperBase (base+992)) (growthOutput (base+992) (entered base s)))
    (resizeLoaded : ProcessorResizeEnter.img.In (wrapperBase (base+992)+48)
      (ProcessorResizeOrAbort.entryOutput (wrapperBase (base+992)) (growthOutput (base+992) (entered base s))).mem)
    (heapLoaded : (ProcessorRun.image ProcessorHeap.bs).In (heapBase (base+992))
      (ProcessorResizeOrAbort.entryOutput (wrapperBase (base+992)) (growthOutput (base+992) (entered base s))).mem)
    (codeRoom : (wrapperBase (base+992)+48).toNat+172 ≤ 2^64)
    (localNonzero : ProcessorHeap.localHeap (heapBase (base+992)) (view (base+992) (entered base s)) ≠ 0)
    (pageNonzero : page (base+992) (entered base s) ≠ 0) (blockNonzero : block (base+992) (entered base s) ≠ 0)
    (ret : ProcessorHeap.ReturnSeparate (heapBase (base+992)) (view (base+992) (entered base s)))
    (heapCode : ProcessorHeap.CodeSeparate (heapBase (base+992)) (view (base+992) (entered base s)))
    (keepWrapper : ∀ a ∈ [page (base+992) (entered base s)+16,page (base+992) (entered base s)+24], ∀ i < 39,
      8 ≤ (wrapperBase (base+992)+BitVec.ofNat 64 i-a).toNat)
    (keepReturn : ∀ a ∈ [page (base+992) (entered base s)+16,page (base+992) (entered base s)+24], ∀ j < 8,
      8 ≤ ((entered base s).reg 4-48+BitVec.ofNat 64 j-a).toNat)
    (savedSeparate : SavedSeparate (base+992) (entered base s))
    (allocatorCode : ∀ a ∈ [(entered base s).reg 4-64,page (base+992) (entered base s)+16,page (base+992) (entered base s)+24], ∀ i < 177,
      8 ≤ ((base+992)+BitVec.ofNat 64 i-a).toNat)
    (resumeCode : ∀ a ∈ [(entered base s).reg 7,(entered base s).reg 7+8,(entered base s).reg 7+16], ∀ i < 177,
      8 ≤ ((base+992)+BitVec.ofNat 64 i-a).toNat)
    (reserveCode : ∀ p ∈ writeAddresses base s, ∀ i < ProcessorCopy.bs.length,
      8 ≤ (base+BitVec.ofNat 64 i-p).toNat)
    (outer : OuterSeparate base s)
    (copyCode : CopyCodeSeparate base s) (copyStack : CopyStackSeparate base s)
    (source : ∀ j < length s, ∀ p ∈ writeAddresses base s, 8 ≤ (s.reg 6+BitVec.ofNat 64 j-p).toNat)
    (apart : 16 < (s.reg 2).toNat → CopySeparate base s)
    (codeBound : (origin base).toNat+25809+14 ≤ 2^21)
    (readRoom : ∀ a ∈ readAddresses base s, a.toNat+8 ≤ 2^22)
    (writeRoom : ∀ a ∈ writeAddresses base s, 2^21 ≤ a.toNat ∧ a.toNat+8 ≤ 2^22)
    (sourceRoom : (s.reg 6).toNat+length s ≤ 2^22)
    (copyRoom : 2^21 ≤ (destination base s).toNat ∧ (destination base s).toNat+length s ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T (img base s) (origin base) ∧
      SailX86.Goes T Observer.standard (img base s) (origin base) s.mem (Footprint base s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  have size : (img base s).bytes.length = 25809 := by simp [img,ProcessorRun.image,Mem.bytes]
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted (I := img base s)
    (by simpa only [size] using codeBound) s flags mxcsr
  have readable (a : W) (ha : a ∈ readAddresses base s) j (hj : j < 8) : T.can (·.r) (a+BitVec.ofNat 64 j) :=
    allowed ⟨0,a,8,false,[]⟩ (Or.inr ⟨readRoom a ha,by simp⟩) j hj
  have writable (a : W) (ha : a ∈ writeAddresses base s) j (hj : j < 8) : T.can (·.w) (a+BitVec.ofNat 64 j) :=
    allowed ⟨0,a,8,true,[]⟩ (Or.inr ⟨(writeRoom a ha).2,by simpa using (writeRoom a ha).1⟩) j hj
  have copyReads j (hj : j < length s) : T.can (·.r) (s.reg 6+BitVec.ofNat 64 j) :=
    allowed ⟨0,s.reg 6,length s,false,[]⟩ (Or.inr ⟨sourceRoom,by simp⟩) j hj
  have copyWrites j (hj : j < length s) : T.can (·.w) (destination base s+BitVec.ofNat 64 j) :=
    allowed ⟨0,destination base s,length s,true,[]⟩ (Or.inr ⟨copyRoom.2,by simpa using copyRoom.1⟩) j hj
  obtain ⟨τ,out,es,goes,related,answer⟩ := result base s T σ loaded pc stack descriptor
    slots slotsCode empty positive small entryCode wrapperLoaded wrapperCode resizeLoaded heapLoaded codeRoom
    localNonzero pageNonzero blockNonzero ret heapCode keepWrapper keepReturn savedSeparate allocatorCode resumeCode
    reserveCode outer copyCode copyStack source apart relation pages (fun a _ => features a) readable writable copyReads copyWrites
  exact ⟨T,σ,τ,out,es,relation,pages,goes,related,answer⟩

#print axioms hosted
end SailCloneAllocate
