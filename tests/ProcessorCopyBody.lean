-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopySelect
import ProcessorCopyLarge
import ProcessorCopyFinish
open Isa Isa.Core
namespace ProcessorCopyBody
open ProcessorCopy (bs)
open ProcessorCopyFinish (StackSeparate)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

abbrev selected (base : W) (s : State) := ProcessorCopySelect.output base s
private theorem low (base : W) (s : State) (l : Loc) (h : l < 16) :
    (selected base s).reg l = s.reg l := by
  have a : l ≠ 16 := by intro eq; subst l; exact (by decide : ¬ (16 : Loc) < 16) h
  have b : l ≠ 17 := by intro eq; subst l; exact (by decide : ¬ (17 : Loc) < 16) h
  have c : l ≠ 18 := by intro eq; subst l; exact (by decide : ¬ (18 : Loc) < 16) h
  have d : l ≠ 19 := by intro eq; subst l; exact (by decide : ¬ (19 : Loc) < 16) h
  simp [selected,ProcessorCopySelect.output,ProcessorRun.compareState,setAll,a,b,c,d]
attribute [local simp] low

def copied (base : W) (s : State) : State :=
  if (s.reg 0).toNat ≤ 16 then ProcessorCopy.output base (selected base s)
  else if (s.reg 0).toNat ≤ 32 then ProcessorCopyVector.output base false (selected base s)
  else if (s.reg 0).toNat ≤ 64 then ProcessorCopyVector.output base true (selected base s)
  else ProcessorCopyLarge.output base (selected base s)

def Separate (base : W) (s : State) : Prop :=
  ∀ i < bs.length, (s.reg 0).toNat ≤ (base+BitVec.ofNat 64 i-s.reg 1).toNat

def CopyAccess (s : State) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨
    (0 < e.size ∧ e.size ≤ 32 ∧
      (e.addr-(if e.isStore then s.reg 1 else s.reg 3)).toNat+e.size ≤ (s.reg 0).toNat)
def Access (s : State) (e : Event) : Prop := CopyAccess s e ∨ ProcessorCopyReturn.Access s e

private theorem outside (x dst off : W) (n w : Nat)
    (span : off.toNat+w ≤ n) (apart : n ≤ (x-dst).toNat) :
    w ≤ (x-(off+dst)).toNat := by
  have eq : x-(off+dst) = (x-dst)-off := by bv_omega
  rw [eq,BitVec.toNat_sub]
  have := off.isLt
  have := (x-dst).isLt
  omega

private theorem scalar_separate (base : W) (s : State)
    (lo : 8 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 16) (code : Separate base s) :
    ProcessorCopy.Separate base (selected base s) := by
  intro a ha i hiCode
  simp only [low _ _ 1 (by decide),ProcessorCopy.tail,low _ _ 0 (by decide),List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · have := code i hiCode
    omega
  · apply outside _ _ _ (s.reg 0).toNat 8 _ (code i hiCode)
    bv_omega

private theorem vector_separate (base : W) (s : State) (wide : Bool)
    (lo : ProcessorCopyVector.width wide ≤ (s.reg 0).toNat)
    (hi : (s.reg 0).toNat ≤ 2*ProcessorCopyVector.width wide) (code : Separate base s) :
    ProcessorCopyVector.Separate base wide (selected base s) := by
  intro a ha i hiCode
  simp only [low _ _ 1 (by decide),ProcessorCopyVector.tail,low _ _ 0 (by decide),List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl
  · have := code i hiCode
    omega
  · apply outside _ _ _ (s.reg 0).toNat (ProcessorCopyVector.width wide) _ (code i hiCode)
    cases wide <;> simp only [ProcessorCopyVector.delta,ProcessorCopyVector.width,↓reduceIte] at * <;> bv_omega

private theorem large_separate (base : W) (s : State)
    (lo : 64 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 128) (code : Separate base s) :
    ProcessorCopyLarge.Separate base (selected base s) := by
  intro a ha i hiCode
  simp only [low _ _ 1 (by decide),ProcessorCopyLarge.tail,low _ _ 0 (by decide),List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · have := code i hiCode
    omega
  · have h := outside (base+BitVec.ofNat 64 i) (s.reg 1) 32 (s.reg 0).toNat 32 (by change 64 ≤ (s.reg 0).toNat; exact lo) (code i hiCode)
    simpa only [BitVec.add_comm 32 (s.reg 1)] using h
  · apply outside _ _ _ (s.reg 0).toNat 32 _ (code i hiCode)
    bv_omega
  · have eq : s.reg 0+(-64)+(s.reg 1+32) = (s.reg 0+(-32))+s.reg 1 := by bv_omega
    rw [eq]
    apply outside _ _ _ (s.reg 0).toNat 32 _ (code i hiCode)
    bv_omega

private theorem scalar_access (base : W) (s : State)
    (lo : 8 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 16)
    (e : Event) (access : ProcessorCopy.Access (selected base s) e) : CopyAccess s e := by
  rcases access with empty | ⟨size,addr⟩
  · exact Or.inl empty
  · apply Or.inr
    refine ⟨by omega,by omega,?_⟩
    rw [size]
    cases store : e.isStore <;> rw [store] at addr <;>
      simp only [Bool.false_eq_true,↓reduceIte,ProcessorCopy.tail,low _ _ 0 (by decide),low _ _ 1 (by decide),low _ _ 3 (by decide),List.mem_cons,List.not_mem_nil,or_false] at addr ⊢ <;>
      rcases addr with addr | addr <;> rw [addr] <;> bv_omega

private theorem vector_access (base : W) (s : State) (wide : Bool)
    (lo : ProcessorCopyVector.width wide ≤ (s.reg 0).toNat)
    (hi : (s.reg 0).toNat ≤ 2*ProcessorCopyVector.width wide)
    (e : Event) (access : ProcessorCopyVector.Access wide (selected base s) e) : CopyAccess s e := by
  rcases access with empty | ⟨size,addr⟩
  · exact Or.inl empty
  · apply Or.inr
    have widthBounds : 0 < ProcessorCopyVector.width wide ∧ ProcessorCopyVector.width wide ≤ 32 := by cases wide <;> decide
    refine ⟨by omega,by omega,?_⟩
    rw [size]
    cases store : e.isStore <;> rw [store] at addr <;>
      simp only [Bool.false_eq_true,↓reduceIte,ProcessorCopyVector.tail,low _ _ 0 (by decide),low _ _ 1 (by decide),low _ _ 3 (by decide),List.mem_cons,List.not_mem_nil,or_false] at addr ⊢ <;>
      rcases addr with addr | addr <;> rw [addr] <;>
      cases wide <;> simp only [ProcessorCopyVector.delta,ProcessorCopyVector.width,↓reduceIte] at * <;> bv_omega

private theorem large_access (base : W) (s : State)
    (lo : 64 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 128)
    (e : Event) (access : ProcessorCopyLarge.Access (selected base s) e) : CopyAccess s e := by
  rcases access with empty | ⟨size,addr⟩
  · exact Or.inl empty
  · apply Or.inr
    refine ⟨by omega,by omega,?_⟩
    rw [size]
    cases store : e.isStore <;> rw [store] at addr <;>
      simp only [Bool.false_eq_true,↓reduceIte,ProcessorCopyLarge.tail,low _ _ 0 (by decide),low _ _ 1 (by decide),low _ _ 3 (by decide),List.mem_cons,List.not_mem_nil,or_false] at addr ⊢ <;>
      rcases addr with addr | addr | addr | addr <;> rw [addr] <;> bv_omega

private theorem copied_memory (base : W) (s : State)
    (lo : 8 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 128) (a : W) :
    (copied base s).mem a = if (a-s.reg 1).toNat < (s.reg 0).toNat then
      s.mem (s.reg 3+(a-s.reg 1)) else s.mem a := by
  have c := low base s 0 (by decide)
  have d := low base s 1 (by decide)
  have r := low base s 3 (by decide)
  have m : (selected base s).mem = s.mem := rfl
  unfold copied
  split
  · rename_i small
    change ProcessorCopy.memory (selected base s) a = _
    simpa only [c,d,r,m] using ProcessorCopy.memory_spec (selected base s) (by rwa [c]) (by rwa [c]) a
  · rename_i large
    split
    · rename_i medium
      change ProcessorCopyVector.memory false (selected base s) a = _
      have lower : 16 ≤ ((selected base s).reg 0).toNat := by rw [c]; omega
      have upper : ((selected base s).reg 0).toNat ≤ 32 := by rw [c]; exact medium
      simpa only [c,d,r,m] using ProcessorCopyVector.memory_spec false (selected base s) lower upper a
    · rename_i wide
      split
      · rename_i medium
        change ProcessorCopyVector.memory true (selected base s) a = _
        have lower : 32 ≤ ((selected base s).reg 0).toNat := by rw [c]; omega
        have upper : ((selected base s).reg 0).toNat ≤ 64 := by rw [c]; exact medium
        simpa only [c,d,r,m] using ProcessorCopyVector.memory_spec true (selected base s) lower upper a
      · rename_i wide64
        change ProcessorCopyLarge.memory (selected base s) a = _
        have lower : 64 ≤ ((selected base s).reg 0).toNat := by rw [c]; omega
        simpa only [c,d,r,m] using ProcessorCopyLarge.memory_spec (selected base s) lower (by rwa [c]) a

private theorem copied_sp (base : W) (s : State) : (copied base s).reg 4 = s.reg 4 := by
  unfold copied
  split <;> (try split) <;> (try split) <;>
    simp [ProcessorCopy.output,ProcessorCopyVector.output,ProcessorCopyVector.shortened,
      ProcessorCopyVector.loaded,ProcessorCopyLarge.output,ProcessorCopyLarge.shifted,
      ProcessorCopyLarge.compared,setAll,Loc.v] <;> rfl

private theorem copied_pc (base : W) (s : State) : (copied base s).rip = base+300 := by
  unfold copied
  split <;> (try split) <;> (try split) <;> rfl

private theorem copy_run (base : W) (s : State) (u : Nat → Loc → W)
    (lo : 8 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 128)
    (image : (ProcessorRun.image bs).In base s.mem) (code : Separate base s) :
    ∃ n es, runM X86.fetch Observer.standard n u (selected base s) = some (copied base s,es) ∧
      ∀ e ∈ es, CopyAccess s e ∧ (ProcessorRun.image bs).Runs base e := by
  have count := low base s 0 (by decide)
  by_cases small : (s.reg 0).toNat ≤ 16
  · have pc : (selected base s).rip = base+157 := by
      simp only [selected,ProcessorCopySelect.output,ProcessorCopySelect.target,
        ProcessorRun.compareState,small,↓reduceIte]
      rfl
    obtain ⟨n,es,ran,_,trace⟩ := ProcessorCopy.result base (selected base s) u
      (by rwa [count]) (by rwa [count]) image pc (scalar_separate base s lo small code)
    refine ⟨n,es,?_,fun e he => ⟨scalar_access base s lo small e (trace e he).1,(trace e he).2⟩⟩
    simpa only [copied,small,↓reduceIte] using ran
  · by_cases medium : (s.reg 0).toNat ≤ 32
    · have lower : 16 ≤ (s.reg 0).toNat := by omega
      have pc : (selected base s).rip = ProcessorCopyVector.position base false 0 := by
        simp only [selected,ProcessorCopySelect.output,ProcessorCopySelect.target,
          ProcessorRun.compareState,small,medium,↓reduceIte]
        rfl
      obtain ⟨n,es,ran,_,trace⟩ := ProcessorCopyVector.result base false (selected base s) u
        (by rwa [count]) (by rwa [count]) image pc (vector_separate base s false lower medium code)
      refine ⟨n,es,?_,fun e he => ⟨vector_access base s false lower medium e (trace e he).1,(trace e he).2⟩⟩
      simpa only [copied,small,medium,↓reduceIte] using ran
    · by_cases wide : (s.reg 0).toNat ≤ 64
      · have lower : 32 ≤ (s.reg 0).toNat := by omega
        have pc : (selected base s).rip = ProcessorCopyVector.position base true 0 := by
          simp only [selected,ProcessorCopySelect.output,ProcessorCopySelect.target,
            ProcessorRun.compareState,small,medium,wide,↓reduceIte]
          rfl
        obtain ⟨n,es,ran,_,trace⟩ := ProcessorCopyVector.result base true (selected base s) u
          (by rwa [count]) (by rwa [count]) image pc (vector_separate base s true lower wide code)
        refine ⟨n,es,?_,fun e he => ⟨vector_access base s true lower wide e (trace e he).1,(trace e he).2⟩⟩
        simpa only [copied,small,medium,wide,↓reduceIte] using ran
      · have lower : 64 ≤ (s.reg 0).toNat := by omega
        have pc : (selected base s).rip = base+361 := by
          simp only [selected,ProcessorCopySelect.output,ProcessorCopySelect.target,
            ProcessorRun.compareState,small,medium,wide,↓reduceIte]
          rfl
        obtain ⟨n,es,ran,_,trace⟩ := ProcessorCopyLarge.result base (selected base s) u
          (by rwa [count]) (by rwa [count]) image pc (large_separate base s lower hi code)
        refine ⟨n,es,?_,fun e he => ⟨large_access base s lower hi e (trace e he).1,(trace e he).2⟩⟩
        simpa only [copied,small,medium,wide,↓reduceIte] using ran

private theorem loaded (base : W) (s : State)
    (lo : 8 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 128)
    (image : (ProcessorRun.image bs).In base s.mem) (code : Separate base s) :
    (ProcessorRun.image bs).In base (copied base s).mem := by
  intro i v hv
  have bound : i < bs.length := List.getElem?_eq_some_iff.mp hv |>.1
  rw [copied_memory base s lo hi,ite_eq_right (Nat.not_lt.mpr (code i bound))]
  exact image i v hv

private theorem stack_word (base : W) (s : State)
    (lo : 8 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 128)
    (stack : StackSeparate s) (a : W)
    (addr : a ∈ [s.reg 4+32,s.reg 4+40,s.reg 4+48,s.reg 4+136,s.reg 4+144,s.reg 4+152]) :
    (copied base s).mem.word a 8 0 = s.mem.word a 8 0 := by
  apply Isa.Abi.word_congr
  intro j hj _
  simp only [Nat.mul_zero,Nat.zero_add]
  rw [copied_memory base s lo hi,ite_eq_right (Nat.not_lt.mpr (stack a addr j hj))]

def Outcome (base : W) (s out : State) : Prop :=
  out = ProcessorCopyReturn.output (copied base s) ∧
  out.reg 4 = s.reg 4+160 ∧ out.rip = s.mem.word (s.reg 4+152) 8 0 ∧
  out.reg 0 = s.mem.word (s.reg 4+32) 8 0 ∧
  out.reg 2 = s.mem.word (s.reg 4+40) 8 0 ∧
  out.reg 1 = s.mem.word (s.reg 4+48) 8 0 ∧
  out.reg 5 = s.mem.word (s.reg 4+136) 8 0 ∧
  out.reg 3 = s.mem.word (s.reg 4+144) 8 0 ∧
  ∀ a, out.mem a = if (a-s.reg 1).toNat < (s.reg 0).toNat then
    s.mem (s.reg 3+(a-s.reg 1)) else s.mem a

private theorem outcome (base : W) (s : State)
    (lo : 8 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 128)
    (stack : StackSeparate s) : Outcome base s (ProcessorCopyReturn.output (copied base s)) := by
  have read := stack_word base s lo hi stack
  have restored := ProcessorCopyReturn.restores (copied base s)
  rw [copied_sp] at restored
  simp only [read (s.reg 4+32) (by simp),read (s.reg 4+40) (by simp),read (s.reg 4+48) (by simp),
    read (s.reg 4+136) (by simp),read (s.reg 4+144) (by simp),read (s.reg 4+152) (by simp)] at restored
  exact ⟨rfl,restored.1,restored.2.1,restored.2.2.1,restored.2.2.2.1,
    restored.2.2.2.2.1,restored.2.2.2.2.2.1,restored.2.2.2.2.2.2,
    copied_memory base s lo hi⟩

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (lo : 8 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 128)
    (image : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base+131)
    (code : Separate base s) (stack : StackSeparate s) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧ Outcome base s out ∧
      ∀ e ∈ es, Access s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,xs,chosen,selectTrace⟩ := ProcessorCopySelect.result base s u image pc lo
  obtain ⟨k,ys,moved,copyTrace⟩ := copy_run base s (fun t => u (t+n)) lo hi image code
  have copiedRun := Isa.Link.runM_append chosen moved
  obtain ⟨r,zs,returned,returnTrace⟩ := ProcessorCopyReturn.result base (copied base s)
    (fun t => u (t+(n+k))) (loaded base s lo hi image code) (copied_pc base s)
  refine ⟨n+k+r,ProcessorCopyReturn.output (copied base s),(xs++ys)++zs,
    Isa.Link.runM_append copiedRun returned,outcome base s lo hi stack,?_⟩
  intro e he
  rcases List.mem_append.mp he with first | last
  · rcases List.mem_append.mp first with select | copy
    · exact ⟨Or.inl (Or.inl (selectTrace e select).1),(selectTrace e select).2⟩
    · exact ⟨Or.inl (copyTrace e copy).1,(copyTrace e copy).2⟩
  · have access := (returnTrace e last).1
    rw [ProcessorCopyReturn.Access,copied_sp] at access
    exact ⟨Or.inr access,(returnTrace e last).2⟩

#print axioms result
end ProcessorCopyBody
