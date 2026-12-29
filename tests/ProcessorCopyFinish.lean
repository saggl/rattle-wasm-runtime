-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopyReturn
open Isa Isa.Core
namespace ProcessorCopyFinish
open ProcessorCopy (bs)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

def StackSeparate (s : State) : Prop :=
  ∀ a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152],
    ∀ j < 8, (s.reg 0).toNat ≤ (a+BitVec.ofNat 64 j-s.reg 1).toNat

def Access (s : State) (e : Event) : Prop := ProcessorCopy.Access s e ∨ ProcessorCopyReturn.Access s e

private theorem loaded (base : W) (s : State)
    (image : (ProcessorRun.image bs).In base s.mem) (code : ProcessorCopy.Separate base s) :
    (ProcessorRun.image bs).In base (ProcessorCopy.output base s).mem := by
  intro i v hv
  have bound : i < bs.length := List.getElem?_eq_some_iff.mp hv |>.1
  change ProcessorCopy.memory s (base+BitVec.ofNat 64 i) = v
  unfold ProcessorCopy.memory
  rw [Mem.write,ite_eq_right (Nat.not_lt.mpr (code _ (by simp) i bound))]
  rw [Mem.write,ite_eq_right (Nat.not_lt.mpr (code _ (by simp) i bound))]
  exact image i v hv

private theorem stack_word (s : State) (lo : 8 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 16)
    (stack : StackSeparate s) (a : W)
    (addr : a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152]) :
    (ProcessorCopy.memory s).word a 8 0 = s.mem.word a 8 0 := by
  apply Isa.Abi.word_congr
  intro j hj _
  simp only [Nat.mul_zero,Nat.zero_add]
  rw [ProcessorCopy.memory_spec s lo hi,ite_eq_right (Nat.not_lt.mpr (stack a addr j hj))]

def Copied (s out : State) : Prop :=
  out.reg 4 = s.reg 4+160 ∧ out.rip = s.mem.word (s.reg 4+152) 8 0 ∧
  out.reg 0 = s.mem.word (s.reg 4+32) 8 0 ∧
  out.reg 2 = s.mem.word (s.reg 4+40) 8 0 ∧
  out.reg 1 = s.mem.word (s.reg 4+48) 8 0 ∧
  out.reg 5 = s.mem.word (s.reg 4+136) 8 0 ∧
  out.reg 3 = s.mem.word (s.reg 4+144) 8 0 ∧
  ∀ a, out.mem a = if (a-s.reg 1).toNat < (s.reg 0).toNat then
    s.mem (s.reg 3+(a-s.reg 1)) else s.mem a

def Outcome (base : W) (s out : State) : Prop :=
  out = ProcessorCopyReturn.output (ProcessorCopy.output base s) ∧
  Copied s out

private theorem outcome (base : W) (s : State) (lo : 8 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 16)
    (stack : StackSeparate s) : Outcome base s (ProcessorCopyReturn.output (ProcessorCopy.output base s)) := by
  have read := stack_word s lo hi stack
  have restored := ProcessorCopyReturn.restores (ProcessorCopy.output base s)
  have sp : (ProcessorCopy.output base s).reg 4 = s.reg 4 := by simp [ProcessorCopy.output,setAll]
  rw [sp] at restored
  simp only [show (ProcessorCopy.output base s).mem = ProcessorCopy.memory s from rfl,
    read (s.reg 4+32) (by simp),read (s.reg 4+40) (by simp),read (s.reg 4+48) (by simp),
    read (s.reg 4+136) (by simp),read (s.reg 4+144) (by simp),read (s.reg 4+152) (by simp)] at restored
  exact ⟨rfl,restored.1,restored.2.1,restored.2.2.1,restored.2.2.2.1,
    restored.2.2.2.2.1,restored.2.2.2.2.2.1,restored.2.2.2.2.2.2,
    ProcessorCopy.memory_spec s lo hi⟩

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (lo : 8 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 16)
    (image : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base+157)
    (code : ProcessorCopy.Separate base s) (stack : StackSeparate s) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧ Outcome base s out ∧
      ∀ e ∈ es, Access s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,xs,copied,_,copyTrace⟩ := ProcessorCopy.result base s u lo hi image pc code
  obtain ⟨k,ys,returned,returnTrace⟩ := ProcessorCopyReturn.result base (ProcessorCopy.output base s)
    (fun t => u (t+n)) (loaded base s image code) rfl
  refine ⟨n+k,ProcessorCopyReturn.output (ProcessorCopy.output base s),xs++ys,
    Isa.Link.runM_append copied returned,outcome base s lo hi stack,?_⟩
  intro e he
  rcases List.mem_append.mp he with left | right
  · exact ⟨Or.inl (copyTrace e left).1,(copyTrace e left).2⟩
  · have access := (returnTrace e right).1
    have same : (ProcessorCopy.output base s).reg 4 = s.reg 4 := by simp [ProcessorCopy.output,setAll]
    rw [ProcessorCopyReturn.Access,same] at access
    exact ⟨Or.inr access,(returnTrace e right).2⟩

#print axioms result
end ProcessorCopyFinish
