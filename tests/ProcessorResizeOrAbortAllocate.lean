-- SPDX-License-Identifier: Apache-2.0
import ProcessorResizeOrAbort
import ProcessorResizeHeap
namespace ProcessorResizeOrAbortAllocate
open Isa Isa.Core Isa.X86
open ProcessorResizeOrAbort (entryOutput)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

def heapBase (base : W) : W := ProcessorResizeHeap.heapBase (base+48)
def view (base : W) (s : State) : State := ProcessorResizeHeap.inputs (entryOutput base s)
def Trace (base : W) (s : State) (e : Event) : Prop :=
  (ProcessorResizeOrAbort.EntryAccess s e ∧ (ProcessorRun.image ProcessorResizeOrAbort.bs).Runs base e) ∨
  ProcessorResizeHeap.Access (base+48) (entryOutput base s) e ∨
  (((e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧ e.isStore = false ∧ e.addr = s.reg 4)) ∧
    (ProcessorRun.image ProcessorResizeOrAbort.bs).Runs base e)

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (empty : s.reg 2 = 0) (size : s.reg 8 = 8)
    (positive : 0 < (s.reg 1).toNat) (small : (s.reg 1).toNat ≤ 128) (align : (s.reg 9).toNat ≤ 16)
    (stack : ProcessorResizeOrAbort.StackRoom s)
    (loaded : (ProcessorRun.image ProcessorResizeOrAbort.bs).In base s.mem)
    (pc : s.rip = base) (entryCode : ProcessorResizeOrAbort.EntrySeparate base s)
    (resizeLoaded : ProcessorResizeEnter.img.In (base+48) (entryOutput base s).mem)
    (heapLoaded : (ProcessorRun.image ProcessorHeap.bs).In (heapBase base) (entryOutput base s).mem)
    (codeRoom : (base+48).toNat + ProcessorResizeEnter.bs.length ≤ 2^64)
    (localNonzero : ProcessorHeap.localHeap (heapBase base) (view base s) ≠ 0)
    (page : ProcessorHeap.page (heapBase base) (view base s) ≠ 0)
    (block : ProcessorHeap.block (heapBase base) (view base s) ≠ 0)
    (ret : ProcessorHeap.ReturnSeparate (heapBase base) (view base s))
    (heapCode : ProcessorHeap.CodeSeparate (heapBase base) (view base s))
    (keepCode : ∀ a ∈ [ProcessorHeap.page (heapBase base) (view base s)+16,ProcessorHeap.page (heapBase base) (view base s)+24],
      ∀ i < ProcessorResizeOrAbort.bs.length, 8 ≤ (base+BitVec.ofNat 64 i-a).toNat)
    (keepReturn : ∀ a ∈ [ProcessorHeap.page (heapBase base) (view base s)+16,ProcessorHeap.page (heapBase base) (view base s)+24],
      ∀ j < 8, 8 ≤ (s.reg 4+BitVec.ofNat 64 j-a).toNat) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      out.reg 0 = ProcessorHeap.block (heapBase base) (view base s) ∧
      out.reg 2 = ProcessorHeap.block (heapBase base) (view base s) ∧
      out.reg 4 = s.reg 4+8 ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧
      out.mem = ProcessorHeap.memory (heapBase base) (view base s) ∧
      (out.reg 6).toNat = (s.reg 1).toNat*8 ∧ ProcessorResizeHeap.Frame s out ∧
      ∀ e ∈ es, Trace base s e := by
  obtain ⟨n,xs,enter,first⟩ := ProcessorResizeOrAbort.enters base s u loaded pc stack entryCode
  have er l (h : l ∉ [4,16,17,18,19]) := ProcessorResizeOrAbort.entry_register base s l h
  obtain ⟨k,mid,ys,allocate,r0,r2,sp,rip,mem,bytes,regs,second⟩ := ProcessorResizeHeap.result (base+48) (entryOutput base s)
    (fun t => u (t+n)) (by rw [er 2 (by decide)]; exact empty) (by rw [er 8 (by decide)]; exact size)
    (by rw [er 1 (by decide)]; exact positive) (by rw [er 1 (by decide)]; exact small)
    (by rw [er 9 (by decide)]; exact align) resizeLoaded heapLoaded rfl codeRoom localNonzero page block ret heapCode
  have target : mid.rip = base+18 := rip.trans (ProcessorResizeOrAbort.entry_return base s)
  have afterStack : mid.reg 4+8 = s.reg 4 := by
    rw [sp,ProcessorResizeOrAbort.entry_sp]
    bv_omega
  have midLoaded : (ProcessorRun.image ProcessorResizeOrAbort.bs).In base mid.mem := by
    intro i v hv
    change mid.mem (base+BitVec.ofNat 64 i) = v
    rw [mem]
    change (ProcessorHeap.memory (heapBase base) (view base s)) (base+BitVec.ofNat 64 i) = v
    unfold ProcessorHeap.memory
    rw [Mem.write,ite_eq_right (Nat.not_lt.mpr (keepCode _ (by simp) i (List.getElem?_eq_some_iff.mp hv |>.1)))]
    rw [Mem.write,ite_eq_right (Nat.not_lt.mpr (keepCode _ (by simp) i (List.getElem?_eq_some_iff.mp hv |>.1)))]
    exact ProcessorResizeOrAbort.entry_loaded base s loaded entryCode i v hv
  have outer : mid.mem.word (s.reg 4) 8 0 = s.mem.word (s.reg 4) 8 0 := by
    rw [mem]
    change (ProcessorHeap.memory (heapBase base) (view base s)).word (s.reg 4) 8 0 = _
    unfold ProcessorHeap.memory
    rw [ProcessorRun.word_outside _ _ _ _ (keepReturn _ (by simp))]
    rw [ProcessorRun.word_outside _ _ _ _ (keepReturn _ (by simp))]
    exact ProcessorResizeOrAbort.entry_outer_return base s
  obtain ⟨r,zs,resume,last⟩ := ProcessorResizeOrAbort.resumes base mid (fun t => u ((t+k)+n)) midLoaded target r0
  refine ⟨n+(k+r),ProcessorResizeOrAbort.resumeOutput mid,xs++(ys++zs),
    Isa.Link.runM_append enter (Isa.Link.runM_append allocate resume),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [ProcessorResizeOrAbort.resumeOutput,setAll,heapBase,view] using r2
  · simpa [ProcessorResizeOrAbort.resumeOutput,setAll,heapBase,view] using r2
  · change mid.reg 4+16 = s.reg 4+8
    rw [sp,ProcessorResizeOrAbort.entry_sp]
    bv_omega
  · change mid.mem.word (mid.reg 4+8) 8 0 = _
    rw [afterStack]
    exact outer
  · exact mem
  · change (mid.reg 6).toNat = _
    rw [bytes,er 1 (by decide)]
  · intro l hl
    have hl' : l ∉ [4,16,17,18,19] := by simp_all [ProcessorResizeHeap.Frame]
    have frame := (regs l hl).trans (er l hl')
    simp only [ProcessorResizeOrAbort.resumeOutput,setAll]
    simp_all [ProcessorResizeHeap.Frame]
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact Or.inl (first e he)
    rcases List.mem_append.mp he with he | he
    · exact Or.inr (Or.inl (second e he))
    · have h := last e he
      refine Or.inr (Or.inr ⟨?_,h.2⟩)
      simpa only [ProcessorResizeOrAbort.ResumeAccess,afterStack] using h.1

#print axioms result
end ProcessorResizeOrAbortAllocate
