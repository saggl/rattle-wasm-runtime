-- SPDX-License-Identifier: Apache-2.0
import ProcessorSlots
import ProcessorResizeOrAbortAllocate

namespace ProcessorSlotsAllocate
open Isa Isa.Core Isa.X86
open ProcessorSlots (growthOutput)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

def wrapperBase (base : W) : W := base-21808
def heapBase (base : W) : W := ProcessorResizeOrAbortAllocate.heapBase (wrapperBase base)
def view (base : W) (s : State) : State :=
  ProcessorResizeOrAbortAllocate.view (wrapperBase base) (growthOutput base s)
def page (base : W) (s : State) : W := ProcessorHeap.page (heapBase base) (view base s)
def memory (base : W) (s : State) : Mem := ProcessorHeap.memory (heapBase base) (view base s)
def block (base : W) (s : State) : W := ProcessorHeap.block (heapBase base) (view base s)

def StackRoom (s : State) : Prop :=
  64 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat ≤ (s.reg 4).toNat-56

def SavedSeparate (base : W) (s : State) : Prop :=
  ∀ a ∈ [s.reg 4-64,page base s+16,page base s+24],
    ∀ b ∈ [s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4,s.reg 7+16],
      ∀ j < 8, 8 ≤ (b+BitVec.ofNat 64 j-a).toNat

-- The actual wrapper and heap establish the prospective Saved contract.
theorem allocated (base : W) (s : State) (u : Nat → Loc → W)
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
    (savedSeparate : SavedSeparate base s) :
    ∃ n returned es, runM X86.fetch Observer.standard n u s = some (returned,es) ∧
      returned.reg 0 = block base s ∧ returned.mem = memory base s ∧
      returned.rip = base+126 ∧ ProcessorSlots.Saved base s returned ∧
      (returned.reg 6).toNat = max 4 (s.reg 6).toNat*8 ∧
      (∀ l, l ∉ [0,1,2,4,6,7,8,9,10,16,17,18,19] → returned.reg l = s.reg l) ∧
      ∀ e ∈ es, (ProcessorSlots.EntryAccess s e ∧ (e.rip-base).toNat < 126) ∨
        ProcessorResizeOrAbortAllocate.Trace (wrapperBase base) (growthOutput base s) e := by
  have growth : ProcessorSlots.GrowthRoom s := by
    rcases empty with ⟨cnt,cap⟩
    simp only [ProcessorSlots.GrowthRoom,cnt,cap]
    change 0 ≤ 0 ∧ 0 < (s.reg 6).toNat ∧ 0+(s.reg 6).toNat < 2^64
    have bound := (s.reg 6).isLt
    exact ⟨by omega,positive,by omega⟩
  have slotsStack : ProcessorSlots.StackRoom s := ⟨by have := stack.1; omega,stack.2.1,by have := stack.2.2; omega⟩
  have wrapperStack : ProcessorResizeOrAbort.StackRoom (growthOutput base s) := by
    have sp : (growthOutput base s).reg 4 = s.reg 4-48 := by simp [growthOutput,setAll]
    have lim : (growthOutput base s).reg 15 = s.reg 15 := by simp [growthOutput,setAll]
    have spNat : ((growthOutput base s).reg 4).toNat = (s.reg 4).toNat-48 := by
      rw [sp,BitVec.toNat_sub]
      change (2^64-48+(s.reg 4).toNat)%2^64 = (s.reg 4).toNat-48
      have bound := (s.reg 4).isLt
      have := stack.1
      omega
    unfold ProcessorResizeOrAbort.StackRoom
    rw [spNat,lim]
    rcases stack with ⟨lo,hi,lim⟩
    omega
  have wanted : (ProcessorSlots.growthWanted s).toNat = max 4 (s.reg 6).toNat := by
    have h := ProcessorSlots.growth_wanted_size s growth.2.2
    rw [empty.1,empty.2] at h
    simpa using h
  have wantBounds : 0 < ((growthOutput base s).reg 1).toNat ∧ ((growthOutput base s).reg 1).toNat ≤ 128 := by
    simp only [growthOutput,setAll,Nat.reduceEqDiff,↓reduceIte]
    rw [wanted]
    omega
  obtain ⟨n,xs,enter,first⟩ := ProcessorSlots.enters_growth base s u loaded pc growth slotsStack pointer entryCode
  obtain ⟨k,returned,ys,allocate,r0,_,sp,rip,mem,bytes,frame,last⟩ := ProcessorResizeOrAbortAllocate.result
    (wrapperBase base) (growthOutput base s) (fun t => u (t+n))
    (by simpa [growthOutput,setAll] using empty.2) (by simp [growthOutput,setAll])
    wantBounds.1 wantBounds.2 (by simp [growthOutput,setAll]) wrapperStack wrapperLoaded (by change base+(-21808) = base-21808; bv_omega) wrapperCode
    resizeLoaded heapLoaded codeRoom localNonzero pageNonzero blockNonzero ret heapCode keepWrapper keepReturn
  refine ⟨n+k,returned,xs++ys,Isa.Link.runM_append enter allocate,r0,mem,?_,?_,?_,?_,?_⟩
  · exact rip.trans (ProcessorSlots.growth_stack base s).1
  · refine ⟨sp,?_⟩
    intro b hb
    rw [mem]
    change (ProcessorHeap.memory (heapBase base) (view base s)).word b 8 0 = _
    unfold ProcessorHeap.memory
    rw [ProcessorRun.word_outside _ _ _ _ (savedSeparate _ (by simp [page]) b hb)]
    rw [ProcessorRun.word_outside _ _ _ _ (savedSeparate _ (by simp [page]) b hb)]
    change ((ProcessorResizeOrAbort.entryOutput (wrapperBase base) (growthOutput base s)).mem).word b 8 0 = _
    rw [ProcessorResizeOrAbort.entry_memory]
    have sp0 : (growthOutput base s).reg 4-16 = s.reg 4-64 := by
      change s.reg 4-48-16 = s.reg 4-64
      bv_omega
    rw [sp0,ProcessorRun.word_outside _ _ _ _ (savedSeparate _ (by simp [page]) b hb)]
  · rw [bytes]
    change (ProcessorSlots.growthWanted s).toNat*8 = _
    rw [wanted]
  · intro l hl
    have h := frame l hl
    rw [h]
    simp only [growthOutput,setAll]
    simp_all
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact Or.inl (first e he)
    · exact Or.inr (last e he)

#print axioms allocated

def ResumeReads (s : State) : Prop :=
  (∀ j < 8, 8 ≤ (s.reg 4-24+BitVec.ofNat 64 j-s.reg 7).toNat) ∧
  (∀ a ∈ [s.reg 7,s.reg 7+8], ∀ j < 8, 8 ≤ (s.reg 4-16+BitVec.ofNat 64 j-a).toNat) ∧
  (∀ a ∈ [s.reg 7,s.reg 7+8,s.reg 7+16], ∀ j < 8, 8 ≤ (s.reg 4+BitVec.ofNat 64 j-a).toNat)

def finalMemory (base : W) (s : State) : Mem :=
  (((memory base s).write (s.reg 7) 8 [block base s]).write (s.reg 7+8) 8 [ProcessorSlots.growthWanted s]).write
    (s.reg 7+16) 8 [s.reg 6]

def Access (base : W) (s : State) (e : Event) : Prop :=
  (ProcessorSlots.EntryAccess s e ∧ (e.rip-base).toNat < 126) ∨
  ProcessorResizeOrAbortAllocate.Trace (wrapperBase base) (growthOutput base s) e ∨
  (((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
    e.addr ∈ if e.isStore then [s.reg 7,s.reg 7+8,s.reg 7+16]
      else [s.reg 4-8,s.reg 4-24,s.reg 4-16,s.reg 7+16,s.reg 4])) ∧ ProcessorSlots.ResumePC base e)

theorem result (base : W) (s : State) (u : Nat → Loc → W)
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
      8 ≤ (base+BitVec.ofNat 64 i-a).toNat) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      out.reg 0 = ProcessorSlots.growthWanted s ∧ out.reg 2 = s.reg 7 ∧
      out.reg 4 = s.reg 4+8 ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧
      out.mem = finalMemory base s ∧
      (out.mem.word (s.reg 7+16) 8 0).toNat = (s.reg 6).toNat ∧
      (s.reg 6).toNat ≤ (out.reg 0).toNat ∧
      (∀ l, l ∉ [0,1,2,4,6,7,8,9,10,16,17,18,19] → out.reg l = s.reg l) ∧
      ∀ e ∈ es, Access base s e := by
  obtain ⟨n,returned,xs,ran,r0,mem,pcReturn,saved,_,frame,first⟩ := allocated base s u empty positive small
    stack loaded pc pointer entryCode wrapperLoaded wrapperCode resizeLoaded heapLoaded codeRoom
    localNonzero pageNonzero blockNonzero ret heapCode keepWrapper keepReturn savedSeparate
  have sumFits : (ProcessorSlots.count s).toNat+(s.reg 6).toNat < 2^64 := by
    rw [empty.1]
    change 0+(s.reg 6).toNat < 2^64
    simpa only [Nat.zero_add] using (s.reg 6).isLt
  obtain ⟨desc,req,cap,cnt,outer⟩ := ProcessorSlots.returned_inputs base s returned countSeparate saved
  have sp : returned.reg 4 = s.reg 4-40 := by
    have h := saved.1
    change returned.reg 4 = s.reg 4-48+8 at h
    rw [h]
    bv_omega
  have midLoaded : (ProcessorRun.image ProcessorSlots.bs).In base returned.mem := by
    intro i v hv
    have iBound : i < 177 := List.getElem?_eq_some_iff.mp hv |>.1
    change returned.mem (base+BitVec.ofNat 64 i) = v
    rw [mem]
    unfold memory ProcessorHeap.memory
    rw [Mem.write,ite_eq_right (Nat.not_lt.mpr (slotsCode _ (by simp [page]) i iBound))]
    rw [Mem.write,ite_eq_right (Nat.not_lt.mpr (slotsCode _ (by simp [page]) i iBound))]
    change (ProcessorResizeOrAbort.entryOutput (wrapperBase base) (growthOutput base s)).mem (base+BitVec.ofNat 64 i) = v
    rw [ProcessorResizeOrAbort.entry_memory]
    have sp0 : (growthOutput base s).reg 4-16 = s.reg 4-64 := by
      change s.reg 4-48-16 = s.reg 4-64
      bv_omega
    rw [sp0,Mem.write,ite_eq_right (Nat.not_lt.mpr (slotsCode _ (by simp) i iBound))]
    change (ProcessorSlots.growthMemory base s) (base+BitVec.ofNat 64 i) = v
    unfold ProcessorSlots.growthMemory ProcessorSlots.growthWords ProcessorSlots.entrySaved
    rw [Mem.write,ite_eq_right (Nat.not_lt.mpr (entryCode _ (by simp) i iBound))]
    rw [Mem.write,ite_eq_right (Nat.not_lt.mpr (entryCode _ (by simp) i iBound))]
    rw [Mem.write,ite_eq_right (Nat.not_lt.mpr (entryCode _ (by simp) i iBound))]
    rw [Mem.write,ite_eq_right (Nat.not_lt.mpr (entryCode _ (by simp) i iBound))]
    exact loaded i v hv
  have reads : ProcessorSlots.ResumeSeparate returned := by
    unfold ProcessorSlots.ResumeSeparate
    rw [desc,sp]
    have a : s.reg 4-40+16 = s.reg 4-24 := by bv_omega
    have b : s.reg 4-40+24 = s.reg 4-16 := by bv_omega
    rw [a,b,BitVec.sub_add_cancel]
    exact resumeReads
  have code : ProcessorSlots.ResumeCodeSeparate base returned := by
    unfold ProcessorSlots.ResumeCodeSeparate
    rw [desc]
    exact resumeCode
  obtain ⟨k,ys,resumed,last,size,bound,rsp,rip⟩ := ProcessorSlots.resumes_saved base s returned (fun t => u (t+n))
    sumFits countSeparate saved midLoaded pcReturn reads code
  refine ⟨n+k,ProcessorSlots.resumeOutput returned,xs++ys,Isa.Link.runM_append ran resumed,?_,?_,rsp,rip,?_,?_,?_,?_,?_⟩
  · simpa only [ProcessorSlots.resumeOutput,setAll,Nat.reduceEqDiff,↓reduceIte] using cap
  · simpa only [ProcessorSlots.resumeOutput,setAll,Nat.reduceEqDiff,↓reduceIte] using desc
  · change ProcessorSlots.resumeMemory returned = finalMemory base s
    unfold ProcessorSlots.resumeMemory ProcessorSlots.resizeMemory finalMemory
    rw [mem,desc,req,cap,cnt,r0,empty.1]
    simp
  · have zero : (0 : W).toNat = 0 := by decide
    rw [empty.1,zero,Nat.zero_add] at size
    exact size
  · change (s.reg 6).toNat ≤ (ProcessorSlots.resizedCapacity returned).toNat
    have zero : (0 : W).toNat = 0 := by decide
    rw [empty.1,zero,Nat.zero_add] at bound
    exact bound
  · intro l hl
    have h := frame l hl
    simp only [ProcessorSlots.resumeOutput,setAll]
    simp_all
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases first e he with he | he
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
    · have h := last e he
      refine Or.inr (Or.inr ⟨?_,h.2⟩)
      simpa only [ProcessorSlots.ResumeAccess,desc,sp,
        show s.reg 4-40+32 = s.reg 4-8 by bv_omega,
        show s.reg 4-40+16 = s.reg 4-24 by bv_omega,
        show s.reg 4-40+24 = s.reg 4-16 by bv_omega,
        BitVec.sub_add_cancel] using h.1

#print axioms result

def stores (base : W) (s : State) : List W :=
  [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48,s.reg 4-64,
    page base s+16,page base s+24,s.reg 7,s.reg 7+8,s.reg 7+16]

def reads (base : W) (s : State) : List W :=
  [s.reg 7,s.reg 7+8,s.reg 7+16,
   ProcessorHeap.tlsAddress (heapBase base) (view base s),ProcessorHeap.binAddress (heapBase base) (view base s),
   page base s+16,block base s,page base s+24,s.reg 4-64,s.reg 4-48,s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]

theorem locations (base : W) (s : State) (e : Event) (h : Access base s e) :
    e.size = 0 ∨ (e.size = 8 ∧ e.addr ∈ if e.isStore then stores base s else reads base s) := by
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
        rcases addr with addrEq | addrEq | addrEq | addrEq <;> simp [stores,addrEq]
  · rcases h with ⟨h,_⟩ | h | ⟨h,_⟩
    · rcases h with ⟨zero,_⟩ | ⟨size,store,addr⟩
      · exact Or.inl zero
      · exact Or.inr ⟨size,by rw [store,addr,call]; simp [stores]⟩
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
            rcases addr with addrEq | addrEq <;> simp [stores,addrEq]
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
        rcases addr with addrEq | addrEq | addrEq <;> simp [stores,addrEq]


theorem store_address (base : W) (s : State) (e : Event)
    (access : Access base s e) (store : e.isStore = true) :
    e.size = 0 ∨ (e.size = 8 ∧ e.addr ∈ stores base s) := by
  rcases locations base s e access with zero | ⟨size,addr⟩
  · exact Or.inl zero
  · exact Or.inr ⟨size,by simpa only [store,↓reduceIte] using addr⟩

theorem final_words (base : W) (s : State) :
    (finalMemory base s).word (s.reg 7) 8 0 = block base s ∧
    (finalMemory base s).word (s.reg 7+8) 8 0 = ProcessorSlots.growthWanted s ∧
    (finalMemory base s).word (s.reg 7+16) 8 0 = s.reg 6 := by
  unfold finalMemory
  refine ⟨?_,?_,ProcessorRun.word_write _ _ _⟩
  · rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega),
      ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega),ProcessorRun.word_write]
  · rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega),ProcessorRun.word_write]

theorem preserves (base : W) (s out : State) (n : Nat) (u : Nat → Loc → W) (es : List Event)
    (ran : runM X86.fetch Observer.standard n u s = some (out,es))
    (access : ∀ e ∈ es, Access base s e) (a : W)
    (outside : ∀ p ∈ stores base s, 8 ≤ (a-p).toNat) : out.mem a = s.mem a := by
  apply ProcessorRun.runM_memory ran
  intro e he store
  rcases store_address base s e (access e he) store with zero | ⟨size,addr⟩
  · rw [zero]; exact Nat.zero_le _
  · rw [size]; exact outside e.addr addr

#print axioms final_words

end ProcessorSlotsAllocate
