-- SPDX-License-Identifier: Apache-2.0
import ProcessorResizeEnter
import ProcessorHeap

namespace ProcessorResizeHeap
open Isa Isa.Core Isa.X86
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

def heapBase (base : W) : W := base-3872
-- Only the heap allocator's inputs are changed in this specification view.
def inputs (s : State) : State :=
  {s with reg := setAll s.reg [(6,BitVec.ofNat 64 ((s.reg 1).toNat*8)),(2,s.reg 9)]}

def Frame (s out : State) : Prop :=
  ∀ l, l ∉ [0,1,2,4,6,7,8,9,10,16,17,18,19] → out.reg l = s.reg l


def Outcome (base : W) (s out : State) : Prop :=
  out.reg 0 = 0 ∧ out.reg 2 = ProcessorHeap.block (heapBase base) (inputs s) ∧
      out.reg 4 = s.reg 4+8 ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧
      out.mem = ProcessorHeap.memory (heapBase base) (inputs s) ∧
      (out.reg 6).toNat = (s.reg 1).toNat*8 ∧ Frame s out

def Access (base : W) (s : State) (e : Event) : Prop :=
  (e.size = 0 ∧ ProcessorResizeEnter.img.Runs base e) ∨
        (ProcessorHeap.Access (heapBase base) (inputs s) e ∧
          (ProcessorRun.image ProcessorHeap.bs).Runs (heapBase base) e)

-- Composes the real tail jump and heap return without assuming a callee result.
theorem result (base : W) (s : State) (u : Nat → Loc → W)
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
    (code : ProcessorHeap.CodeSeparate (heapBase base) (inputs s)) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      out.reg 0 = 0 ∧ out.reg 2 = ProcessorHeap.block (heapBase base) (inputs s) ∧
      out.reg 4 = s.reg 4+8 ∧ out.rip = s.mem.word (s.reg 4) 8 0 ∧
      out.mem = ProcessorHeap.memory (heapBase base) (inputs s) ∧
      (out.reg 6).toNat = (s.reg 1).toNat*8 ∧ Frame s out ∧
      ∀ e ∈ es, (e.size = 0 ∧ ProcessorResizeEnter.img.Runs base e) ∨
        (ProcessorHeap.Access (heapBase base) (inputs s) e ∧
          (ProcessorRun.image ProcessorHeap.bs).Runs (heapBase base) e) := by
  obtain ⟨n,mid,xs,enter,amount,alignment,_,entry,stack,mem,frame,first⟩ :=
    ProcessorResizeEnter.enters base s u empty size positive (by omega) loaded pc codeRoom
  have amountWord : mid.reg 6 = BitVec.ofNat 64 ((s.reg 1).toNat*8) := by
    apply BitVec.eq_of_toNat_eq
    rw [amount,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have thread : mid.reg 14 = s.reg 14 := frame 14 (by decide)
  have memView : mid.mem = (inputs s).mem := mem
  have regView (l : Loc) (h : l ∈ [2,4,6,14]) : mid.reg l = (inputs s).reg l := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · simpa [inputs,setAll] using alignment
    · simpa [inputs,setAll] using stack
    · simpa [inputs,setAll] using amountWord
    · simpa [inputs,setAll] using thread
  have tls : ProcessorHeap.tlsAddress (heapBase base) mid = ProcessorHeap.tlsAddress (heapBase base) (inputs s) := by
    simp only [ProcessorHeap.tlsAddress,regView 14 (by simp)]
  have heap : ProcessorHeap.localHeap (heapBase base) mid = ProcessorHeap.localHeap (heapBase base) (inputs s) := by
    simp only [ProcessorHeap.localHeap,memView,tls]
  have bin : ProcessorHeap.bin mid = ProcessorHeap.bin (inputs s) := by
    simp only [ProcessorHeap.bin,regView 6 (by simp)]
  have binAddr : ProcessorHeap.binAddress (heapBase base) mid = ProcessorHeap.binAddress (heapBase base) (inputs s) := by
    simp only [ProcessorHeap.binAddress,bin,heap]
  have pg : ProcessorHeap.page (heapBase base) mid = ProcessorHeap.page (heapBase base) (inputs s) := by
    simp only [ProcessorHeap.page,memView,binAddr]
  have blk : ProcessorHeap.block (heapBase base) mid = ProcessorHeap.block (heapBase base) (inputs s) := by
    simp only [ProcessorHeap.block,memView,pg]
  have next : ProcessorHeap.nextBlock (heapBase base) mid = ProcessorHeap.nextBlock (heapBase base) (inputs s) := by
    simp only [ProcessorHeap.nextBlock,memView,blk]
  have used : ProcessorHeap.used (heapBase base) mid = ProcessorHeap.used (heapBase base) (inputs s) := by
    simp only [ProcessorHeap.used,memView,pg]
  have room : ProcessorHeap.Room (heapBase base) mid := by
    exact ⟨by omega,by omega,by simpa [alignment] using align,by simpa [heap] using localNonzero,
      by simpa [pg] using page,by simpa [blk] using block⟩
  have ret' : ProcessorHeap.ReturnSeparate (heapBase base) mid := by
    simpa only [ProcessorHeap.ReturnSeparate,pg,regView 4 (by simp)] using ret
  have code' : ProcessorHeap.CodeSeparate (heapBase base) mid := by
    simpa only [ProcessorHeap.CodeSeparate,pg] using code
  obtain ⟨k,ys,allocate,last⟩ := ProcessorHeap.result (heapBase base) mid (fun t => u (t+n))
    (by simpa only [mem] using heapLoaded) entry room ret' code'
  refine ⟨n+k,ProcessorHeap.output (heapBase base) mid,xs++ys,
    Isa.Link.runM_append enter allocate,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rfl
  · simpa [ProcessorHeap.output,setAll] using blk
  · simpa [ProcessorHeap.output,setAll] using stack
  · simp only [ProcessorHeap.output,mem,stack]
  · simp only [ProcessorHeap.output,ProcessorHeap.memory,memView,pg,next,used]
  · simpa [ProcessorHeap.output,setAll] using amount
  · intro l hl
    have hl' : l ∉ [0,1,2,6,7,10,16,17,18,19] := by simp_all
    have h := frame l hl'
    simp only [ProcessorHeap.output,setAll]
    simp_all
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact Or.inl (first e he)
    · have h := last e he
      refine Or.inr ⟨?_,h.2⟩
      simpa only [ProcessorHeap.Access,pg,blk,tls,binAddr,regView 4 (by simp)] using h.1

#print axioms result
end ProcessorResizeHeap
