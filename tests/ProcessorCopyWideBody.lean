-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopyBody
import ProcessorCopySelect
import ProcessorCopyWide
import ProcessorCopyFinish
open Isa Isa.Core
namespace ProcessorCopyWideBody
open ProcessorCopy (bs)
open ProcessorCopyFinish (StackSeparate)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

abbrev selected (base : W) (s : State) := ProcessorCopySelect.output base s
open ProcessorCopySelect (low)
attribute [local simp] low

def copied (base : W) (s : State) : State := ProcessorCopyWide.output base (selected base s)
def Access (s : State) (e : Event) : Prop := ProcessorCopyWide.Access s e ∨ ProcessorCopyReturn.Access s e

theorem copied_memory (base : W) (s : State) (large : 128 < (s.reg 0).toNat)
    (apart : ProcessorCopyWide.Separate s) (a : W) :
    (copied base s).mem a = if (a-s.reg 1).toNat < (s.reg 0).toNat then
      s.mem (s.reg 3+(a-s.reg 1)) else s.mem a := by
  have large' : 128 < ((selected base s).reg 0).toNat := by rwa [low base s 0 (by decide)]
  have apart' : ProcessorCopyWide.Separate (selected base s) := by
    simpa only [ProcessorCopyWide.Separate,low base s 0 (by decide),low base s 1 (by decide),low base s 3 (by decide)] using apart
  have h := ProcessorCopyWide.memory_spec base (selected base s) large' apart' a
  have mem : (selected base s).mem = s.mem := rfl
  simp only [low base s 0 (by decide),low base s 1 (by decide),low base s 3 (by decide),mem] at h
  exact h

theorem copied_sp (base : W) (s : State) : (copied base s).reg 4 = s.reg 4 :=
  (ProcessorCopyWide.stack base (selected base s)).trans (low base s 4 (by decide))

private theorem copied_pc (base : W) (s : State) : (copied base s).rip = base+300 := rfl

private theorem copy_run (base : W) (s : State) (u : Nat → Loc → W)
    (large : 128 < (s.reg 0).toNat) (apart : ProcessorCopyWide.Separate s)
    (image : (ProcessorRun.image bs).In base s.mem) (code : ProcessorCopyWide.CodeSeparate base s) :
    ∃ n es, runM X86.fetch Observer.standard n u (selected base s) = some (copied base s,es) ∧
      ∀ e ∈ es, ProcessorCopyWide.Access s e ∧ (ProcessorRun.image bs).Runs base e := by
  have large' : 128 < ((selected base s).reg 0).toNat := by rwa [low base s 0 (by decide)]
  have apart' : ProcessorCopyWide.Separate (selected base s) := by
    simpa only [ProcessorCopyWide.Separate,low base s 0 (by decide),low base s 1 (by decide),low base s 3 (by decide)] using apart
  have code' : ProcessorCopyWide.CodeSeparate base (selected base s) := by
    simpa only [ProcessorCopyWide.CodeSeparate,low base s 0 (by decide),low base s 1 (by decide)] using code
  have pc : (selected base s).rip = base+361 := by
    have no16 : ¬ (s.reg 0).toNat ≤ 16 := by omega
    have no32 : ¬ (s.reg 0).toNat ≤ 32 := by omega
    have no64 : ¬ (s.reg 0).toNat ≤ 64 := by omega
    simp only [selected,ProcessorCopySelect.output,ProcessorCopySelect.target,ProcessorRun.compareState,no16,no32,no64,↓reduceIte]
    rfl
  obtain ⟨n,out,es,ran,answer,safe⟩ := ProcessorCopyWide.result base (selected base s) u image pc large' apart' code'
  rw [answer.1] at ran
  refine ⟨n,es,ran,?_⟩
  intro e he
  have h := safe e he
  simpa only [ProcessorCopyWide.Access,low base s 0 (by decide),low base s 1 (by decide),low base s 3 (by decide)] using h

private theorem loaded (base : W) (s : State)
    (large : 128 < (s.reg 0).toNat) (apart : ProcessorCopyWide.Separate s)
    (image : (ProcessorRun.image bs).In base s.mem) (code : ProcessorCopyWide.CodeSeparate base s) :
    (ProcessorRun.image bs).In base (copied base s).mem := by
  intro i v hv
  have bound : i < bs.length := List.getElem?_eq_some_iff.mp hv |>.1
  rw [copied_memory base s large apart,ite_eq_right (Nat.not_lt.mpr (code i bound))]
  exact image i v hv

private theorem stack_word (base : W) (s : State)
    (large : 128 < (s.reg 0).toNat) (apart : ProcessorCopyWide.Separate s)
    (stack : StackSeparate s) (a : W)
    (addr : a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152]) :
    (copied base s).mem.word a 8 0 = s.mem.word a 8 0 := by
  apply Isa.Abi.word_congr
  intro j hj _
  simp only [Nat.mul_zero,Nat.zero_add]
  rw [copied_memory base s large apart,ite_eq_right (Nat.not_lt.mpr (stack a addr j hj))]

def Outcome (base : W) (s out : State) : Prop :=
  out = ProcessorCopyReturn.output (copied base s) ∧
  ProcessorCopyFinish.Copied s out

private theorem outcome (base : W) (s : State)
    (large : 128 < (s.reg 0).toNat) (apart : ProcessorCopyWide.Separate s)
    (stack : StackSeparate s) : Outcome base s (ProcessorCopyReturn.output (copied base s)) := by
  have read := stack_word base s large apart stack
  have restored := ProcessorCopyReturn.restores (copied base s)
  rw [copied_sp] at restored
  simp only [read (s.reg 4+32) (by simp),read (s.reg 4+40) (by simp),read (s.reg 4+48) (by simp),
    read (s.reg 4+136) (by simp),read (s.reg 4+144) (by simp),read (s.reg 4+152) (by simp)] at restored
  exact ⟨rfl,restored.1,restored.2.1,restored.2.2.1,restored.2.2.2.1,
    restored.2.2.2.2.1,restored.2.2.2.2.2.1,restored.2.2.2.2.2.2,
    copied_memory base s large apart⟩

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (large : 128 < (s.reg 0).toNat) (apart : ProcessorCopyWide.Separate s)
    (image : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base+131)
    (code : ProcessorCopyWide.CodeSeparate base s) (stack : StackSeparate s) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧ Outcome base s out ∧
      ∀ e ∈ es, Access s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,xs,chosen,selectTrace⟩ := ProcessorCopySelect.result base s u image pc (by omega)
  obtain ⟨k,ys,moved,copyTrace⟩ := copy_run base s (fun t => u (t+n)) large apart image code
  have copiedRun := Isa.Link.runM_append chosen moved
  obtain ⟨r,zs,returned,returnTrace⟩ := ProcessorCopyReturn.result base (copied base s)
    (fun t => u (t+(n+k))) (loaded base s large apart image code) (copied_pc base s)
  refine ⟨n+k+r,ProcessorCopyReturn.output (copied base s),(xs++ys)++zs,
    Isa.Link.runM_append copiedRun returned,outcome base s large apart stack,?_⟩
  intro e he
  rcases List.mem_append.mp he with first | last
  · rcases List.mem_append.mp first with select | copy
    · exact ⟨Or.inl (Or.inl (selectTrace e select).1),(selectTrace e select).2⟩
    · exact ⟨Or.inl (copyTrace e copy).1,(copyTrace e copy).2⟩
  · have access := (returnTrace e last).1
    rw [ProcessorCopyReturn.Access,copied_sp] at access
    exact ⟨Or.inr access,(returnTrace e last).2⟩

theorem bounded_access (s : State) (e : Event) (h : ProcessorCopyWideBody.Access s e) :
    ProcessorCopyBody.Access s e := by
  rcases h with copy | ret
  · apply Or.inl
    rcases copy with zero | ⟨size,span⟩
    · exact Or.inl zero
    · exact Or.inr ⟨by omega,by omega,by rwa [size]⟩
  · exact Or.inr ret

#print axioms result
end ProcessorCopyWideBody
