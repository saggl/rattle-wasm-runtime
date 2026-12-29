-- SPDX-License-Identifier: Apache-2.0
import ProcessorCloneReserve
import ProcessorSlotsAllocate
import ProcessorCloneWithin
import ProcessorCopyWideBody
open Isa Isa.Core
namespace ProcessorCloneAllocate
open ProcessorSlotsAllocate
open ProcessorSlots (growthOutput)
open ProcessorCloneEnter (field)
abbrev entered := ProcessorCloneEnter.output
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

def StackRoom (s : State) : Prop :=
  224 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat ≤ (s.reg 4).toNat-216

theorem stack_room (base : W) (s : State) (room : StackRoom s) :
    ProcessorCloneEnter.StackRoom s ∧ ProcessorSlotsAllocate.StackRoom (entered base s) := by
  have sp : (entered base s).reg 4 = s.reg 4-160 := rfl
  have lim : (entered base s).reg 15 = s.reg 15 := by simp [entered,ProcessorCloneEnter.output,setAll]
  have spNat : ((entered base s).reg 4).toNat = (s.reg 4).toNat-160 := by
    rw [sp,BitVec.toNat_sub]
    have bound := (s.reg 4).isLt
    have := room.1
    change (2^64-160+(s.reg 4).toNat)%2^64 = (s.reg 4).toNat-160
    omega
  unfold ProcessorCloneEnter.StackRoom ProcessorSlotsAllocate.StackRoom
  rw [spNat,lim]
  rcases room with ⟨lo,hi,lim⟩
  omega

private theorem stack_separation (base : W) (s : State) :
    ProcessorSlots.PointerSeparate (entered base s) ∧
    ProcessorSlots.CountSeparate (entered base s) ∧
    ProcessorSlotsAllocate.ResumeReads (entered base s) := by
  have sp : (entered base s).reg 4 = s.reg 4-160 := rfl
  have arg : (entered base s).reg 7 = s.reg 4-120 := by simp [entered,ProcessorCloneEnter.output,setAll]
  unfold ProcessorSlots.PointerSeparate ProcessorSlots.CountSeparate ProcessorSlotsAllocate.ResumeReads
  rw [sp,arg]
  constructor
  · intro a ha j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl <;> bv_omega
  constructor
  · intro a ha j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> bv_omega
  refine ⟨?_,?_,?_⟩
  · intro j hj; bv_omega
  · intro a ha j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl <;> bv_omega
  · intro a ha j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl <;> bv_omega

def Trace (base : W) (s : State) (e : Event) : Prop :=
  (ProcessorCloneEnter.Access s e ∧ (ProcessorRun.image ProcessorCopy.bs).Runs base e) ∨
    ProcessorSlotsAllocate.Access (base+992) (entered base s) e

def Reserved (base : W) (s out : State) : Prop :=
  out.reg 4 = s.reg 4-152 ∧ out.rip = base+83 ∧
      out.reg 3 = s.reg 6 ∧ out.reg 5 = 0 ∧
      out.mem = finalMemory (base+992) (entered base s) ∧
      (∀ a, (∀ p ∈ stores (base+992) (entered base s), 8 ≤ (a-p).toNat) →
        out.mem a = (entered base s).mem a)

theorem reserve (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image ProcessorCopy.bs).In base s.mem) (pc : s.rip = base)
    (stack : StackRoom s) (descriptor : ProcessorCloneEnter.DescriptorSeparate s)
    (code : ProcessorCloneEnter.Separate base s)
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
      8 ≤ ((base+992)+BitVec.ofNat 64 i-a).toNat) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      Reserved base s out ∧
      ∀ e ∈ es, Trace base s e := by
  have rooms := stack_room base s stack
  have separation := stack_separation base s
  obtain ⟨cnt,cap,returnWord⟩ := ProcessorCloneReserve.fields base s
  have empty' : ProcessorSlots.Empty (entered base s) := by
    exact ⟨cnt.trans empty.1,cap.trans empty.2⟩
  have request : (entered base s).reg 6 = s.reg 2 := by simp [entered,ProcessorCloneEnter.output,setAll]
  obtain ⟨n,xs,enter,first⟩ := ProcessorCloneEnter.enters base s u loaded pc rooms.1 descriptor code
  obtain ⟨k,out,ys,allocate,_,_,sp,rip,mem,_,_,frame,last⟩ := ProcessorSlotsAllocate.result
    (base+992) (entered base s) (fun t => u (t+n)) empty'
    (by rw [request]; exact positive) (by rw [request]; exact small) rooms.2
    (ProcessorCloneReserve.entry_image base s slots slotsCode) rfl separation.1 entryCode
    wrapperLoaded wrapperCode resizeLoaded heapLoaded codeRoom localNonzero pageNonzero blockNonzero
    ret heapCode keepWrapper keepReturn savedSeparate separation.2.1 allocatorCode separation.2.2 resumeCode
  refine ⟨n+k,out,xs++ys,Isa.Link.runM_append enter allocate,⟨?_,rip.trans returnWord,?_,?_,mem,?_⟩,?_⟩
  · change out.reg 4 = s.reg 4-152
    rw [sp]
    change s.reg 4-160+8 = s.reg 4-152
    bv_omega
  · exact (frame 3 (by decide)).trans (by simp [entered,ProcessorCloneEnter.output,setAll])
  · exact (frame 5 (by decide)).trans (by simpa [entered,ProcessorCloneEnter.output,setAll] using empty.1)
  · exact ProcessorSlotsAllocate.preserves (base+992) (entered base s) out k (fun t => u (t+n)) ys allocate last
  · intro e he
    exact (List.mem_append.mp he).elim (fun h => Or.inl (first e h)) (fun h => Or.inr (last e h))



def OuterSeparate (base : W) (s : State) : Prop :=
  ∀ p ∈ [page (base+992) (entered base s)+16,page (base+992) (entered base s)+24],
    ∀ a ∈ [s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4], ∀ j < 8, 8 ≤ (a+BitVec.ofNat 64 j-p).toNat

def destination (base : W) (s : State) : W := block (base+992) (entered base s)
def capacity (base : W) (s : State) : W := ProcessorSlots.growthWanted (entered base s)
def length (s : State) : Nat := (s.reg 2).toNat*8

theorem capacity_size (base : W) (s : State)
    (empty : ProcessorCloneEnter.field s 16 = 0 ∧ ProcessorCloneEnter.field s 8 = 0) :
    (capacity base s).toNat = max 4 (s.reg 2).toNat := by
  obtain ⟨cnt,cap,_⟩ := ProcessorCloneReserve.fields base s
  change ProcessorSlots.count (entered base s) = ProcessorCloneEnter.field s 16 at cnt
  change ProcessorSlots.capacity (entered base s) = ProcessorCloneEnter.field s 8 at cap
  have req : (entered base s).reg 6 = s.reg 2 := by simp [entered,ProcessorCloneEnter.output,setAll]
  have noWrap : (ProcessorSlots.count (entered base s)).toNat+((entered base s).reg 6).toNat < 2^64 := by
    rw [cnt,empty.1,req]
    simpa using (s.reg 2).isLt
  have size := ProcessorSlots.growth_wanted_size (entered base s) noWrap
  rw [cnt,cap,empty.1,empty.2,req] at size
  simpa [capacity] using size

theorem saved_words (base : W) (s out : State) (reserved : Reserved base s out)
    (outer : OuterSeparate base s) :
    out.mem.word (out.reg 4+32) 8 0 = destination base s ∧
    out.mem.word (out.reg 4+40) 8 0 = capacity base s ∧
    out.mem.word (out.reg 4+48) 8 0 = s.reg 2 ∧
    out.mem.word (out.reg 4+128) 8 0 = s.reg 2 ∧
    out.mem.word (out.reg 4+136) 8 0 = s.reg 5 ∧
    out.mem.word (out.reg 4+144) 8 0 = s.reg 3 ∧
    out.mem.word (out.reg 4+152) 8 0 = s.mem.word (s.reg 4) 8 0 := by
  obtain ⟨sp,_,_,_,mem,keep⟩ := reserved
  have ensp : (entered base s).reg 4 = s.reg 4-160 := rfl
  have arg : (entered base s).reg 7 = s.reg 4-120 := by simp [entered,ProcessorCloneEnter.output,setAll]
  have req : (entered base s).reg 6 = s.reg 2 := by simp [entered,ProcessorCloneEnter.output,setAll]
  have words := final_words (base+992) (entered base s)
  rw [arg,req] at words
  have saved := ProcessorCloneEnter.stack base s
  have kept (a : W) (ha : a ∈ [s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4]) :
      out.mem.word a 8 0 = (entered base s).mem.word a 8 0 := by
    apply Isa.Abi.word_congr
    intro j hj _
    simp only [Nat.mul_zero,Nat.zero_add]
    apply keep
    intro p hp
    simp only [stores,ensp,arg,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | hp | hp | rfl | rfl | rfl
    all_goals try (simp only [List.mem_cons,List.not_mem_nil,or_false] at ha; rcases ha with rfl | rfl | rfl | rfl <;> bv_omega)
    · rw [hp]; exact outer (page (base+992) (entered base s)+16) (by simp) a ha j hj
    · rw [hp]; exact outer (page (base+992) (entered base s)+24) (by simp) a ha j hj
  rw [sp]
  rw [show s.reg 4-152+32 = s.reg 4-120 by bv_omega,
    show s.reg 4-152+40 = s.reg 4-120+8 by bv_omega,
    show s.reg 4-152+48 = s.reg 4-120+16 by bv_omega,
    show s.reg 4-152+128 = s.reg 4-24 by bv_omega,
    show s.reg 4-152+136 = s.reg 4-16 by bv_omega,
    show s.reg 4-152+144 = s.reg 4-8 by bv_omega,
    show s.reg 4-152+152 = s.reg 4 by bv_omega]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mem]; exact words.1
  · rw [mem]; exact words.2.1
  · rw [mem]; exact words.2.2
  · rw [kept _ (by simp)]; exact saved.2.2.1
  · rw [kept _ (by simp)]; exact saved.2.1
  · rw [kept _ (by simp)]; exact saved.1
  · rw [kept _ (by simp)]; exact saved.2.2.2.2.2.2.2.2.2.2

def writeAddresses (base : W) (s : State) : List W :=
  ProcessorCloneEnter.addresses s ++ stores (base+992) (entered base s)

theorem trace_store (base : W) (s : State) (e : Event) (trace : Trace base s e)
    (store : e.isStore = true) : e.size = 0 ∨ (e.size = 8 ∧ e.addr ∈ writeAddresses base s) := by
  rcases trace with ⟨entry,_⟩ | allocation
  · rcases entry with zero | ⟨size,addr⟩
    · exact Or.inl zero.1
    · simp only [store,↓reduceIte] at addr
      exact Or.inr ⟨size,List.mem_append_left _ addr⟩
  · rcases store_address (base+992) (entered base s) e allocation store with zero | ⟨size,addr⟩
    · exact Or.inl zero
    · exact Or.inr ⟨size,List.mem_append_right _ addr⟩

theorem original_byte (base : W) (s out : State) (n : Nat) (u : Nat → Loc → W) (es : List Event)
    (ran : runM X86.fetch Observer.standard n u s = some (out,es))
    (trace : ∀ e ∈ es, Trace base s e) (a : W)
    (outside : ∀ p ∈ writeAddresses base s, 8 ≤ (a-p).toNat) : out.mem a = s.mem a := by
  apply ProcessorRun.runM_memory ran
  intro e he store
  rcases trace_store base s e (trace e he) store with zero | ⟨size,addr⟩
  · rw [zero]; exact Nat.zero_le _
  · rw [size]; exact outside e.addr addr

theorem loaded_image (base : W) (s out : State) (n : Nat) (u : Nat → Loc → W) (es : List Event)
    (ran : runM X86.fetch Observer.standard n u s = some (out,es))
    (trace : ∀ e ∈ es, Trace base s e)
    (loaded : (ProcessorRun.image ProcessorCopy.bs).In base s.mem)
    (code : ∀ p ∈ writeAddresses base s, ∀ i < ProcessorCopy.bs.length,
      8 ≤ (base+BitVec.ofNat 64 i-p).toNat) : (ProcessorRun.image ProcessorCopy.bs).In base out.mem := by
  intro i v hv
  exact (original_byte base s out n u es ran trace _
    (fun p hp => code p hp i (List.getElem?_eq_some_iff.mp hv).1)).trans (loaded i v hv)

abbrev prepared (base : W) (mid : State) (v : W) := ProcessorCloneResume.output base mid v

theorem selected_values (base : W) (s mid : State) (reserved : Reserved base s mid)
    (outer : OuterSeparate base s) :
    ProcessorCloneResume.amount mid = s.reg 2 ∧
    ProcessorCloneResume.requested mid = s.reg 2 ∧
    ProcessorCloneResume.pointer mid = destination base s := by
  have saved := saved_words base s mid reserved outer
  unfold ProcessorCloneResume.amount ProcessorCloneResume.requested ProcessorCloneResume.pointer
  rw [saved.2.2.1,saved.2.2.2.1,saved.1,reserved.2.2.2.1]
  exact ⟨by bv_omega,rfl,rfl⟩

theorem prepared_values (base : W) (s mid : State) (v : W) (reserved : Reserved base s mid)
    (outer : OuterSeparate base s) :
    (prepared base mid v).reg 0 = s.reg 2 <<< (3 : Nat) ∧
    (prepared base mid v).reg 1 = destination base s ∧
    (prepared base mid v).reg 3 = s.reg 6 ∧
    (prepared base mid v).reg 4 = s.reg 4-152 ∧
    (prepared base mid v).mem = mid.mem := by
  have values := selected_values base s mid reserved outer
  simp only [prepared,ProcessorCloneResume.output,setAll,Nat.reduceEqDiff,↓reduceIte,
    values.1,values.2.2,reserved.2.2.2.1]
  exact ⟨trivial,by bv_omega,reserved.2.2.1,reserved.1,trivial⟩

def Outcome (base : W) (s out : State) : Prop :=
  out.reg 4 = s.reg 4+8 ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧
  out.reg 0 = destination base s ∧ out.reg 2 = capacity base s ∧ out.reg 1 = s.reg 2 ∧
  out.reg 5 = s.reg 5 ∧ out.reg 3 = s.reg 3 ∧
  ∀ a, out.mem a = if (a-destination base s).toNat < length s then
    s.mem (s.reg 6+(a-destination base s)) else (finalMemory (base+992) (entered base s)) a

theorem copied_outcome (base : W) (s mid out : State) (v : W) (reserved : Reserved base s mid)
    (outer : OuterSeparate base s) (fits : (s.reg 2).toNat < 2^61)
    (source : ∀ j < length s, mid.mem (s.reg 6+BitVec.ofNat 64 j) = s.mem (s.reg 6+BitVec.ofNat 64 j))
    (copied : ProcessorCopyFinish.Copied (prepared base mid v) out) : Outcome base s out := by
  obtain ⟨sp,ret,r0,r2,r1,r5,r3,mem⟩ := copied
  have p := prepared_values base s mid v reserved outer
  have sameSp : (prepared base mid v).reg 4 = mid.reg 4 := rfl
  have saved := saved_words base s mid reserved outer
  rw [p.2.2.2.1,show s.reg 4-152+160 = s.reg 4+8 by bv_omega] at sp
  rw [sameSp,p.2.2.2.2,saved.2.2.2.2.2.2] at ret
  rw [sameSp,p.2.2.2.2,saved.1] at r0
  rw [sameSp,p.2.2.2.2,saved.2.1] at r2
  rw [sameSp,p.2.2.2.2,saved.2.2.1] at r1
  rw [sameSp,p.2.2.2.2,saved.2.2.2.2.1] at r5
  rw [sameSp,p.2.2.2.2,saved.2.2.2.2.2.1] at r3
  refine ⟨sp,ret,r0,r2,r1,r5,r3,?_⟩
  intro a
  have moved := mem a
  rw [p.1,p.2.1,p.2.2.1,p.2.2.2.2,ProcessorCloneWithin.byte_count_bounded s fits] at moved
  change out.mem a = if (a-destination base s).toNat < length s then
    mid.mem (s.reg 6+(a-destination base s)) else mid.mem a at moved
  rw [moved]
  split
  · rename_i inside
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using source (a-destination base s).toNat inside
  · rw [reserved.2.2.2.2.1]



def CopyCodeSeparate (base : W) (s : State) : Prop :=
  ∀ i < ProcessorCopy.bs.length, length s ≤ (base+BitVec.ofNat 64 i-destination base s).toNat

def CopyStackSeparate (base : W) (s : State) : Prop :=
  ∀ a ∈ [s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-16,s.reg 4-8,s.reg 4],
    ∀ j < 8, length s ≤ (a+BitVec.ofNat 64 j-destination base s).toNat

def CopySeparate (base : W) (s : State) : Prop :=
  ∀ j < length s, length s ≤ (s.reg 6+BitVec.ofNat 64 j-destination base s).toNat

def FinishTrace (base : W) (mid : State) (e : Event) : Prop :=
  (ProcessorCloneResume.Access mid e ∧ (ProcessorRun.image ProcessorCopy.bs).Runs base e) ∨
    (ProcessorCopyBody.Access (prepared base mid 0) e ∧ (ProcessorRun.image ProcessorCopy.bs).Runs base e)

def finished (base : W) (s mid : State) (v : W) : State :=
  if (s.reg 2).toNat ≤ 16 then ProcessorCopyReturn.output (ProcessorCopyBody.copied base (prepared base mid v))
  else ProcessorCopyReturn.output (ProcessorCopyWideBody.copied base (prepared base mid v))

private theorem copy_separate (base : W) (s mid : State) (v : W) (reserved : Reserved base s mid)
    (outer : OuterSeparate base s) (fits : (s.reg 2).toNat < 2^61)
    (code : CopyCodeSeparate base s) (stack : CopyStackSeparate base s) :
    ProcessorCopyBody.Separate base (prepared base mid v) ∧ ProcessorCopyFinish.StackSeparate (prepared base mid v) := by
  have p := prepared_values base s mid v reserved outer
  have count : ((prepared base mid v).reg 0).toNat = length s := by
    rw [p.1,ProcessorCloneWithin.byte_count_bounded s fits]; rfl
  constructor
  · intro i hi; rw [count,p.2.1]; exact code i hi
  · intro a ha j hj
    rw [count,p.2.1]
    rw [p.2.2.2.1] at ha
    rw [show s.reg 4-152+32 = s.reg 4-120 by bv_omega,
      show s.reg 4-152+40 = s.reg 4-112 by bv_omega,
      show s.reg 4-152+48 = s.reg 4-104 by bv_omega,
      show s.reg 4-152+136 = s.reg 4-16 by bv_omega,
      show s.reg 4-152+144 = s.reg 4-8 by bv_omega,
      show s.reg 4-152+152 = s.reg 4 by bv_omega] at ha
    exact stack a ha j hj

theorem finish (base : W) (s mid : State) (u : Nat → Loc → W)
    (reserved : Reserved base s mid) (outer : OuterSeparate base s)
    (positive : 0 < (s.reg 2).toNat) (fits : (s.reg 2).toNat < 2^61)
    (loaded : (ProcessorRun.image ProcessorCopy.bs).In base mid.mem)
    (code : CopyCodeSeparate base s) (stack : CopyStackSeparate base s)
    (apart : 16 < (s.reg 2).toNat → CopySeparate base s)
    (source : ∀ j < length s, mid.mem (s.reg 6+BitVec.ofNat 64 j) = s.mem (s.reg 6+BitVec.ofNat 64 j)) :
    ∃ n v out es, runM X86.fetch Observer.standard n u mid = some (out,es) ∧
      out = finished base s mid v ∧ Outcome base s out ∧ ∀ e ∈ es, FinishTrace base mid e := by
  have values := selected_values base s mid reserved outer
  have nonzero : ProcessorCloneResume.requested mid ≠ 0 := by
    rw [values.2.1]
    intro zero; rw [zero] at positive
    exact (by decide : ¬ 0 < (0 : W).toNat) positive
  obtain ⟨xs,resume,first⟩ := ProcessorCloneResume.result base mid u loaded reserved.2.1
    (values.1.trans values.2.1.symm) nonzero
  let v := u 7 19
  have p := prepared_values base s mid v reserved outer
  have count : ((prepared base mid v).reg 0).toNat = length s := by
    rw [p.1,ProcessorCloneWithin.byte_count_bounded s fits]; rfl
  have image : (ProcessorRun.image ProcessorCopy.bs).In base (prepared base mid v).mem := loaded
  have separate := copy_separate base s mid v reserved outer fits code stack
  have copying : ∃ k out ys, runM X86.fetch Observer.standard k (fun t => u (t+10)) (prepared base mid v) = some (out,ys) ∧
      out = finished base s mid v ∧ ProcessorCopyFinish.Copied (prepared base mid v) out ∧
      ∀ e ∈ ys, ProcessorCopyBody.Access (prepared base mid 0) e ∧ (ProcessorRun.image ProcessorCopy.bs).Runs base e := by
    by_cases small : (s.reg 2).toNat ≤ 16
    · obtain ⟨k,out,ys,ran,answer,safe⟩ := ProcessorCopyBody.result base (prepared base mid v) (fun t => u (t+10))
        (by rw [count]; unfold length; omega) (by rw [count]; unfold length; omega) image rfl separate.1 separate.2
      exact ⟨k,out,ys,ran,by simpa only [finished,small,↓reduceIte] using answer.1,answer.2,safe⟩
    · have large : 16 < (s.reg 2).toNat := by omega
      have apart' : ProcessorCopyWide.Separate (prepared base mid v) := by
        unfold ProcessorCopyWide.Separate
        rw [count,p.2.1,p.2.2.1]
        exact apart large
      obtain ⟨k,out,ys,ran,answer,safe⟩ := ProcessorCopyWideBody.result base (prepared base mid v) (fun t => u (t+10))
        (by rw [count]; unfold length; omega) apart' image rfl separate.1 separate.2
      exact ⟨k,out,ys,ran,by simpa only [finished,small,↓reduceIte] using answer.1,answer.2,
        fun e he => ⟨ProcessorCopyWideBody.bounded_access _ _ (safe e he).1,(safe e he).2⟩⟩
  obtain ⟨k,out,ys,copy,exactState,answer,last⟩ := copying
  refine ⟨10+k,v,out,xs++ys,Isa.Link.runM_append resume copy,exactState,
    copied_outcome base s mid out v reserved outer fits source answer,?_⟩
  intro e he
  exact (List.mem_append.mp he).elim (fun h => Or.inl (first e h)) (fun h => Or.inr (last e h))



def readAddresses (base : W) (s : State) : List W :=
  ProcessorCloneWithin.reads s ++ ProcessorSlotsAllocate.reads (base+992) (entered base s)

def Footprint (base : W) (s : State) (e : Event) : Prop :=
  e.size = 0 ∨
    (e.size = 8 ∧ e.addr ∈ if e.isStore then writeAddresses base s else readAddresses base s) ∨
    (0 < e.size ∧ e.size ≤ 32 ∧
      (e.addr-(if e.isStore then destination base s else s.reg 6)).toNat+e.size ≤ length s)

theorem footprint (base : W) (s mid : State) (e : Event) (reserved : Reserved base s mid)
    (outer : OuterSeparate base s) (fits : (s.reg 2).toNat < 2^61)
    (trace : Trace base s e ∨ FinishTrace base mid e) : Footprint base s e := by
  have p := prepared_values base s mid 0 reserved outer
  have count : ((prepared base mid 0).reg 0).toNat = length s := by
    rw [p.1,ProcessorCloneWithin.byte_count_bounded s fits]; rfl
  have frameRead (addr : e.addr ∈ [mid.reg 4+48,mid.reg 4+128,mid.reg 4+32]) :
      e.addr ∈ readAddresses base s := by
    apply List.mem_append_left
    rw [reserved.1] at addr
    rw [show s.reg 4-152+48 = s.reg 4-104 by bv_omega,
      show s.reg 4-152+128 = s.reg 4-24 by bv_omega,
      show s.reg 4-152+32 = s.reg 4-120 by bv_omega] at addr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
    rcases addr with h | h | h <;> simp [ProcessorCloneWithin.reads,h]
  rcases trace with entry | finish
  · rcases entry with ⟨entry,_⟩ | allocation
    · rcases entry with ⟨zero,_⟩ | ⟨size,addr⟩
      · exact Or.inl zero
      · apply Or.inr; apply Or.inl; refine ⟨size,?_⟩
        cases st : e.isStore <;> simp only [st,Bool.false_eq_true,↓reduceIte] at addr ⊢
        · apply List.mem_append_left
          simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
          rcases addr with h | h | h <;> simp [ProcessorCloneWithin.reads,h]
        · exact List.mem_append_left _ addr
    · rcases ProcessorSlotsAllocate.locations (base+992) (entered base s) e allocation with zero | ⟨size,addr⟩
      · exact Or.inl zero
      · apply Or.inr; apply Or.inl; refine ⟨size,?_⟩
        cases st : e.isStore <;> simp only [st,Bool.false_eq_true,↓reduceIte] at addr ⊢
        all_goals exact List.mem_append_right _ addr
  · rcases finish with ⟨resume,_⟩ | ⟨copy,_⟩
    · obtain ⟨store,zero | ⟨size,addr⟩⟩ := resume
      · exact Or.inl zero
      · apply Or.inr; apply Or.inl; refine ⟨size,?_⟩
        simp only [store,Bool.false_eq_true,↓reduceIte]
        exact frameRead addr
    · rcases copy with copying | returning
      · rcases copying with ⟨zero,_⟩ | ⟨lo,hi,span⟩
        · exact Or.inl zero
        · apply Or.inr; apply Or.inr; refine ⟨lo,hi,?_⟩
          rw [count,p.2.1,p.2.2.1] at span
          exact span
      · obtain ⟨store,zero | ⟨size,addr⟩⟩ := returning
        · exact Or.inl zero
        · apply Or.inr; apply Or.inl; refine ⟨size,?_⟩
          simp only [store,Bool.false_eq_true,↓reduceIte]
          apply List.mem_append_left
          rw [p.2.2.2.1] at addr
          rw [show s.reg 4-152+32 = s.reg 4-120 by bv_omega,
            show s.reg 4-152+40 = s.reg 4-112 by bv_omega,
            show s.reg 4-152+48 = s.reg 4-104 by bv_omega,
            show s.reg 4-152+136 = s.reg 4-16 by bv_omega,
            show s.reg 4-152+144 = s.reg 4-8 by bv_omega,
            show s.reg 4-152+152 = s.reg 4 by bv_omega] at addr
          simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
          rcases addr with h | h | h | h | h | h <;> simp [ProcessorCloneWithin.reads,h]



theorem result (base : W) (s : State) (u : Nat → Loc → W)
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
    (apart : 16 < (s.reg 2).toNat → CopySeparate base s) :
    ∃ n mid v out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      Reserved base s mid ∧ out = finished base s mid v ∧ Outcome base s out ∧
      (out.reg 2).toNat = max 4 (s.reg 2).toNat ∧
      ∀ e ∈ es, Footprint base s e ∧ (Trace base s e ∨ FinishTrace base mid e) := by
  have code : ProcessorCloneEnter.Separate base s := by
    intro a ha i hi
    exact reserveCode a (List.mem_append_left _ ha) i hi
  obtain ⟨n,mid,xs,allocate,reserved,first⟩ := reserve base s u loaded pc stack descriptor code slots slotsCode
    empty positive small entryCode wrapperLoaded wrapperCode resizeLoaded heapLoaded codeRoom
    localNonzero pageNonzero blockNonzero ret heapCode keepWrapper keepReturn savedSeparate allocatorCode resumeCode
  have midLoaded := loaded_image base s mid n u xs allocate first loaded reserveCode
  have kept j (hj : j < length s) := original_byte base s mid n u xs allocate first _ (source j hj)
  obtain ⟨k,v,out,ys,copied,exactState,answer,last⟩ := finish base s mid (fun t => u (t+n))
    reserved outer positive (by omega) midLoaded copyCode copyStack apart kept
  refine ⟨n+k,mid,v,out,xs++ys,Isa.Link.runM_append allocate copied,reserved,exactState,answer,?_,?_⟩
  · rw [answer.2.2.2.1,capacity_size base s empty]
  · intro e he
    have trace : Trace base s e ∨ FinishTrace base mid e :=
      (List.mem_append.mp he).elim (fun h => Or.inl (first e h)) (fun h => Or.inr (last e h))
    exact ⟨footprint base s mid e reserved outer (by omega) trace,trace⟩

#print axioms reserve
#print axioms saved_words
#print axioms capacity_size
#print axioms footprint
#print axioms result
end ProcessorCloneAllocate
