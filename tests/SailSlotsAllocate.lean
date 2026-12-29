-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorSlotsAllocate
noncomputable section
namespace SailSlotsAllocate
open Isa Isa.Core ProcessorSlotsAllocate
open ProcessorSlots (growthOutput)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write Mem.bytes

def img (base : W) (s : State) : Image := ProcessorRun.image (s.mem.bytes (heapBase base) 25809)
def Outcome (base : W) (s out : State) : Prop :=
      out.reg 0 = ProcessorSlots.growthWanted s ∧ out.reg 2 = s.reg 7 ∧
      out.reg 4 = s.reg 4+8 ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧
      out.mem = finalMemory base s ∧
      (out.mem.word (s.reg 7+16) 8 0).toNat = (s.reg 6).toNat ∧
      (s.reg 6).toNat ≤ (out.reg 0).toNat ∧
      (∀ l, l ∉ [0,1,2,4,6,7,8,9,10,16,17,18,19] → out.reg l = s.reg l)

def reads (base : W) (s : State) : List W :=
  [s.reg 7,s.reg 7+8,s.reg 7+16,
   ProcessorHeap.tlsAddress (heapBase base) (view base s),ProcessorHeap.binAddress (heapBase base) (view base s),
   page base s+16,block base s,page base s+24,s.reg 4-64,s.reg 4-48,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]
def writes (base : W) (s : State) : List W :=
  [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48,s.reg 4-64,page base s+16,page base s+24,s.reg 7,s.reg 7+8,s.reg 7+16]

private theorem inside (base : W) (s : State) (e : Event) (h : Access base s e) :
    (img base s).Runs (heapBase base) e := by
  change (e.rip-heapBase base).toNat < (s.mem.bytes (heapBase base) 25809).length
  simp only [Mem.bytes,List.length_map,List.length_range]
  have within (origin : W) (offset len : Nat) (originEq : origin = heapBase base+BitVec.ofNat 64 offset)
      (small : offset+len ≤ 25809) (pos : (e.rip-origin).toNat < len) :
      (e.rip-heapBase base).toNat < 25809 := by
    have eq : e.rip-heapBase base = (e.rip-origin)+BitVec.ofNat 64 offset := by rw [originEq]; bv_omega
    rw [eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    have bound := (e.rip-origin).isLt
    change ((e.rip-origin).toNat+offset%2^64)%2^64 < 25809
    omega
  have slots : base = heapBase base+25632 := by
    simp only [heapBase,wrapperBase,ProcessorResizeOrAbortAllocate.heapBase,ProcessorResizeHeap.heapBase]
    bv_omega
  have wrapper : wrapperBase base = heapBase base+3824 := by
    simp only [heapBase,ProcessorResizeOrAbortAllocate.heapBase,ProcessorResizeHeap.heapBase]
    bv_omega
  have resize : wrapperBase base+48 = heapBase base+3872 := by
    simp only [heapBase,ProcessorResizeOrAbortAllocate.heapBase,ProcessorResizeHeap.heapBase]
    bv_omega
  rcases h with h | h | h
  · exact within base 25632 126 slots (by decide) h.2
  · rcases h with h | h | h
    · exact within (wrapperBase base) 3824 39 wrapper (by decide) h.2
    · rcases h with h | h
      · exact within (wrapperBase base+48) 3872 172 resize (by decide) h.2
      · have hb : (e.rip-heapBase base).toNat < 392 := h.2
        omega
    · exact within (wrapperBase base) 3824 39 wrapper (by decide) h.2
  · apply within base 25632 177 slots (by decide)
    have h := h.2
    change (e.rip-base).toNat ∈ [126,131,136,139,144,148,153,156,19,23] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega

private theorem locations (base : W) (s : State) (e : Event) (h : Access base s e) :
    e.size = 0 ∨ (e.size = 8 ∧ e.addr ∈ if e.isStore then writes base s else reads base s) := by
  have sp : (growthOutput base s).reg 4 = s.reg 4-48 := rfl
  have inner : (ProcessorResizeOrAbort.entryOutput (wrapperBase base) (growthOutput base s)).reg 4 = s.reg 4-64 := by
    rw [ProcessorResizeOrAbort.entry_sp,sp]
    bv_omega
  have call : (growthOutput base s).reg 4-16 = s.reg 4-64 := by rw [sp]; bv_omega
  rcases h with ⟨h,_⟩ | h | ⟨h,_⟩
  · rcases h with ⟨zero,_⟩ | ⟨size,addr⟩
    · exact Or.inl zero
    · refine Or.inr ⟨size,?_⟩
      cases st : e.isStore <;> simp only [st,Bool.false_eq_true,↓reduceIte] at addr ⊢
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
        rcases addr with addrEq | addrEq | addrEq <;> simp [reads,addrEq]
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
        rcases addr with addrEq | addrEq | addrEq | addrEq <;> simp [writes,addrEq]
  · rcases h with ⟨h,_⟩ | h | ⟨h,_⟩
    · rcases h with ⟨zero,_⟩ | ⟨size,store,addr⟩
      · exact Or.inl zero
      · exact Or.inr ⟨size,by rw [store,addr,call]; simp [writes]⟩
    · rcases h with ⟨zero,_⟩ | ⟨h,_⟩
      · exact Or.inl zero
      · rcases h with ⟨zero,_⟩ | ⟨size,addr⟩
        · exact Or.inl zero
        · refine Or.inr ⟨size,?_⟩
          change (if e.isStore then e.addr ∈ [page base s+16,page base s+24]
            else e.addr ∈ [ProcessorHeap.tlsAddress (heapBase base) (view base s),ProcessorHeap.binAddress (heapBase base) (view base s),
              page base s+16,block base s,page base s+24,
              (ProcessorResizeOrAbort.entryOutput (wrapperBase base) (growthOutput base s)).reg 4]) at addr
          rw [inner] at addr
          cases st : e.isStore <;> simp only [st,Bool.false_eq_true,↓reduceIte] at addr ⊢
          · simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
            rcases addr with addrEq | addrEq | addrEq | addrEq | addrEq | addrEq <;> simp [reads,addrEq]
          · simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
            rcases addr with addrEq | addrEq <;> simp [writes,addrEq]
    · rcases h with ⟨zero,_⟩ | ⟨size,store,addr⟩
      · exact Or.inl zero
      · exact Or.inr ⟨size,by rw [store,addr,sp]; simp [reads]⟩
  · rcases h with ⟨zero,_⟩ | ⟨size,addr⟩
    · exact Or.inl zero
    · refine Or.inr ⟨size,?_⟩
      cases st : e.isStore <;> simp only [st,Bool.false_eq_true,↓reduceIte] at addr ⊢
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
        rcases addr with addrEq | addrEq | addrEq | addrEq | addrEq <;> simp [reads,addrEq]
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
        rcases addr with addrEq | addrEq | addrEq <;> simp [writes,addrEq]

theorem result (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (empty : ProcessorSlots.Empty s)
    (positive : 0 < (s.reg 6).toNat) (small : (s.reg 6).toNat ≤ 128)
    (stack : StackRoom s)
    (loaded : (ProcessorRun.image ProcessorSlots.bs).In base s.mem) (pc : s.rip = base)
    (pointer : ProcessorSlots.PointerSeparate s) (entryCode : ProcessorSlots.EntrySeparate base s)
    (wrapperLoaded : (ProcessorRun.image ProcessorResizeOrAbort.bs).In (wrapperBase base) (growthOutput base s).mem)
    (wrapperCode : ProcessorResizeOrAbort.EntrySeparate (wrapperBase base) (growthOutput base s))
    (resizeLoaded : ProcessorResizeEnter.img.In (wrapperBase base+48)
      (ProcessorResizeOrAbort.entryOutput (wrapperBase base) (growthOutput base s)).mem)
    (heapLoaded : (ProcessorRun.image ProcessorHeap.bs).In (heapBase base)
      (ProcessorResizeOrAbort.entryOutput (wrapperBase base) (growthOutput base s)).mem)
    (codeRoom : (wrapperBase base+48).toNat+172 ≤ 2^64)
    (localNonzero : ProcessorHeap.localHeap (heapBase base) (view base s) ≠ 0)
    (pageNonzero : page base s ≠ 0) (blockNonzero : block base s ≠ 0)
    (ret : ProcessorHeap.ReturnSeparate (heapBase base) (view base s))
    (heapCode : ProcessorHeap.CodeSeparate (heapBase base) (view base s))
    (keepWrapper : ∀ a ∈ [page base s+16,page base s+24], ∀ i < 39,
      8 ≤ (wrapperBase base+BitVec.ofNat 64 i-a).toNat)
    (keepReturn : ∀ a ∈ [page base s+16,page base s+24], ∀ j < 8,
      8 ≤ (s.reg 4-48+BitVec.ofNat 64 j-a).toNat)
    (savedSeparate : SavedSeparate base s)
    (countSeparate : ProcessorSlots.CountSeparate s)
    (slotsCode : ∀ a ∈ [s.reg 4-64,page base s+16,page base s+24], ∀ i < 177,
      8 ≤ (base+BitVec.ofNat 64 i-a).toNat)
    (resumeReads : ResumeReads s)
    (resumeCode : ∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16], ∀ i < 177,
      8 ≤ (base+BitVec.ofNat 64 i-a).toNat)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T (img base s) (heapBase base))
    (features : ∀ a, (a-heapBase base).toNat < 25809 → SailX86.Has σ s.mem a)
    (readable : ∀ a ∈ reads base s, ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (writable : ∀ a ∈ writes base s, ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j)) :
    ∃ τ out es, SailX86.Goes T Observer.standard (img base s) (heapBase base) s.mem (Access base s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  have allowed e (h : Access base s e) : SailX86.Allowed T e := by
    intro j hj
    rcases locations base s e h with zero | ⟨size,addr⟩
    · omega
    · cases st : e.isStore
      · rw [st] at addr
        exact readable e.addr addr j (by omega)
      · rw [st] at addr
        exact writable e.addr addr j (by omega)
  have runs u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (Outcome base s out ∧ ∀ e ∈ es, (img base s).Runs (heapBase base) e) ∧
      ∀ e ∈ es, Access base s e ∧ (img base s).Runs (heapBase base) e := by
    obtain ⟨n,out,es,ran,r0,r2,r4,rip,mem,count,bound,frame,safe⟩ := ProcessorSlotsAllocate.result base s u empty positive small
      stack loaded pc pointer entryCode wrapperLoaded wrapperCode resizeLoaded heapLoaded codeRoom
      localNonzero pageNonzero blockNonzero ret heapCode keepWrapper keepReturn savedSeparate
      countSeparate slotsCode resumeReads resumeCode
    exact ⟨n,out,es,ran,⟨⟨r0,r2,r4,rip,mem,count,bound,frame⟩,fun e he => inside base s e (safe e he)⟩,
      fun e he => ⟨safe e he,inside base s e (safe e he)⟩⟩
  obtain ⟨τ,out,es,goes,answer,_⟩ := SailX86.carry SailX86.walks
    (by decide : .accessMask ∈ Observer.standard) relation pages allowed runs
    (fun _ _ q e he _ => features e.rip (by
      have h := q.2 e he
      change (e.rip-heapBase base).toNat < (s.mem.bytes (heapBase base) 25809).length at h
      simpa only [Mem.bytes,List.length_map,List.length_range] using h))
  exact ⟨τ,out,es,goes,SailReturn.related goes,answer⟩

#print axioms result

-- Constructs a bounded model setup; no assertion about Linux initialization.
theorem hosted (base : W) (s : State)
    (empty : ProcessorSlots.Empty s)
    (positive : 0 < (s.reg 6).toNat) (small : (s.reg 6).toNat ≤ 128)
    (stack : StackRoom s)
    (loaded : (ProcessorRun.image ProcessorSlots.bs).In base s.mem) (pc : s.rip = base)
    (pointer : ProcessorSlots.PointerSeparate s)
    (wrapperLoaded : (ProcessorRun.image ProcessorResizeOrAbort.bs).In (wrapperBase base) (growthOutput base s).mem)
    (resizeLoaded : ProcessorResizeEnter.img.In (wrapperBase base+48)
      (ProcessorResizeOrAbort.entryOutput (wrapperBase base) (growthOutput base s)).mem)
    (heapLoaded : (ProcessorRun.image ProcessorHeap.bs).In (heapBase base)
      (ProcessorResizeOrAbort.entryOutput (wrapperBase base) (growthOutput base s)).mem)
    (localNonzero : ProcessorHeap.localHeap (heapBase base) (view base s) ≠ 0)
    (pageNonzero : page base s ≠ 0) (blockNonzero : block base s ≠ 0)
    (ret : ProcessorHeap.ReturnSeparate (heapBase base) (view base s))
    (keepReturn : ∀ a ∈ [page base s+16,page base s+24], ∀ j < 8,
      8 ≤ (s.reg 4-48+BitVec.ofNat 64 j-a).toNat)
    (savedSeparate : SavedSeparate base s)
    (countSeparate : ProcessorSlots.CountSeparate s)
    (resumeReads : ResumeReads s)
    (codeRoom : (heapBase base).toNat+25809+14 ≤ 2^21)
    (readRoom : ∀ a ∈ reads base s, a.toNat+8 ≤ 2^22)
    (writeRoom : ∀ a ∈ writes base s, 2^21 ≤ a.toNat ∧ a.toNat+8 ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T (img base s) (heapBase base) ∧
      SailX86.Goes T Observer.standard (img base s) (heapBase base) s.mem (Access base s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  have length : (img base s).bytes.length = 25809 := by
    simp only [img,ProcessorRun.image,Mem.bytes,List.length_map,List.length_range]
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted (I := img base s) (base := heapBase base)
    (by simpa only [length] using codeRoom) s flags mxcsr
  have readable a (ha : a ∈ reads base s) j (hj : j < 8) : T.can (·.r) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 := by
      have := readRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,false,[]⟩ (Or.inr ⟨bound,by simp⟩) 0 (by simp)
    simpa using h
  have writable a (ha : a ∈ writes base s) j (hj : j < 8) : T.can (·.w) (a+BitVec.ofNat 64 j) := by
    have bound : (a+BitVec.ofNat 64 j).toNat+1 ≤ 2^22 ∧ 2^21 ≤ (a+BitVec.ofNat 64 j).toNat := by
      have := writeRoom a ha
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    have h := allowed ⟨0,a+BitVec.ofNat 64 j,1,true,[]⟩ (Or.inr ⟨bound.1,by simpa using bound.2⟩) 0 (by simp)
    simpa using h
  have below (origin : W) (offset len : Nat) (originEq : origin = heapBase base+BitVec.ofNat 64 offset)
      (small : offset+len ≤ 25809) : origin.toNat+len ≤ 2^21 := by
    rw [originEq,BitVec.toNat_add,BitVec.toNat_ofNat]
    change ((heapBase base).toNat+offset%2^64)%2^64+len ≤ 2^21
    omega
  have slotsBound : base.toNat+177 ≤ 2^21 := below base 25632 177 (by
    simp only [heapBase,wrapperBase,ProcessorResizeOrAbortAllocate.heapBase,ProcessorResizeHeap.heapBase]
    bv_omega) (by decide)
  have wrapperBound : (wrapperBase base).toNat+39 ≤ 2^21 := below (wrapperBase base) 3824 39 (by
    simp only [heapBase,ProcessorResizeOrAbortAllocate.heapBase,ProcessorResizeHeap.heapBase]
    bv_omega) (by decide)
  have resizeBound : (wrapperBase base+48).toNat+172 ≤ 2^21 := below (wrapperBase base+48) 3872 172 (by
    simp only [heapBase,ProcessorResizeOrAbortAllocate.heapBase,ProcessorResizeHeap.heapBase]
    bv_omega) (by decide)
  have separate (origin a : W) (len : Nat) (ha : a ∈ writes base s) (room : origin.toNat+len ≤ 2^21)
      i (hi : i < len) : 8 ≤ (origin+BitVec.ofNat 64 i-a).toNat := by
    have := writeRoom a ha
    rw [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have entryCode : ProcessorSlots.EntrySeparate base s := by
    intro a ha i hi
    apply separate base a 177 _ slotsBound i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp [writes]
  have wrapperCode : ProcessorResizeOrAbort.EntrySeparate (wrapperBase base) (growthOutput base s) := by
    intro i hi
    have eq : (growthOutput base s).reg 4-16 = s.reg 4-64 := by
      change s.reg 4-48-16 = s.reg 4-64
      bv_omega
    rw [eq]
    exact separate (wrapperBase base) (s.reg 4-64) 39 (by simp [writes]) wrapperBound i hi
  have heapCode : ProcessorHeap.CodeSeparate (heapBase base) (view base s) := by
    intro a ha i hi
    apply separate (heapBase base) a 392 _ (by omega) i hi
    change a ∈ [page base s+16,page base s+24] at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl <;> simp [writes]
  have keepWrapper a (ha : a ∈ [page base s+16,page base s+24]) i (hi : i < 39) :
      8 ≤ (wrapperBase base+BitVec.ofNat 64 i-a).toNat := by
    apply separate (wrapperBase base) a 39 _ wrapperBound i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl <;> simp [writes]
  have slotsCode a (ha : a ∈ [s.reg 4-64,page base s+16,page base s+24]) i (hi : i < 177) :
      8 ≤ (base+BitVec.ofNat 64 i-a).toNat := by
    apply separate base a 177 _ slotsBound i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp [writes]
  have resumeCode a (ha : a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16]) i (hi : i < 177) :
      8 ≤ (base+BitVec.ofNat 64 i-a).toNat := by
    apply separate base a 177 _ slotsBound i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp [writes]
  obtain ⟨τ,out,es,goes,related,answer⟩ := result base s T σ empty positive small stack loaded pc pointer entryCode
    wrapperLoaded wrapperCode resizeLoaded heapLoaded (by omega) localNonzero pageNonzero blockNonzero
    ret heapCode keepWrapper keepReturn savedSeparate countSeparate slotsCode resumeReads resumeCode
    relation pages (fun a _ => features a) readable writable
  exact ⟨T,σ,τ,out,es,relation,pages,goes,related,answer⟩

#print axioms hosted
end SailSlotsAllocate
