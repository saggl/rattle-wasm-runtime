-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopyWideMachine
import ProcessorCopyWideSpec
open Isa Isa.Core Isa.X86
open ProcessorRun (RunWith)
namespace ProcessorCopyWide
open ProcessorCopy (bs env)
open ProcessorCopyWideMachine (setup start count)
open ProcessorCopyLoopMachine (iterate)
open ProcessorCopyLarge (prepared finished)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write
private theorem fin2 : ((2 : Fin 16) : Nat) = 2 := rfl
private theorem fin3 : ((3 : Fin 16) : Nat) = 3 := rfl
private theorem fin4 : ((4 : Fin 16) : Nat) = 4 := rfl
private theorem fin5 : ((5 : Fin 16) : Nat) = 5 := rfl
attribute [local simp] fin2 fin3 fin4 fin5

def looped (base : W) (s : State) : State := iterate base (count s) (setup base s)
def output (base : W) (s : State) : State := finished base (looped base s)

theorem setup_low (base : W) (s : State) (l : Loc) (low : l < 16) (keep : l ∉ [0,2,7]) :
    (setup base s).reg l = s.reg l := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
  have outside (r : Nat) (bound : 16 ≤ r) : l ≠ r := Nat.ne_of_lt (Nat.lt_of_lt_of_le low bound)
  have saved : l ∉ [0,7,16,17,18,19] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨keep.1,keep.2.2,outside 16 (by decide),outside 17 (by decide),outside 18 (by decide),outside 19 (by decide)⟩
  rw [ProcessorCopyWideMachine.setup_register base s l saved]
  simp [prepared,ProcessorCopyLarge.shifted,ProcessorCopyVector.loaded,setAll,Loc.v,outside,keep.2.1]

theorem loop_saved (base : W) (s : State) (l : Loc)
    (keep : l ∉ [0,7,16,17,18,19] ++ (List.range 8).map (Loc.v 0) ++ (List.range 8).map (Loc.v 1)) :
    (looped base s).reg l = (prepared base s).reg l := by
  have a : l ∉ [0,16,17,18,19] ++ (List.range 8).map (Loc.v 0) ++ (List.range 8).map (Loc.v 1) := by
    simp_all only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or,not_false_eq_true]
  have b : l ∉ [0,7,16,17,18,19] := by
    simp_all only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or,not_false_eq_true]
  exact (ProcessorCopyLoopMachine.iterate_register base (setup base s) (count s) l a).trans
    (ProcessorCopyWideMachine.setup_register base s l b)

theorem loop_counter (base : W) (s : State) (large : 128 < (s.reg 0).toNat) :
    0 < count s ∧ ((setup base s).reg 0).toNat+64*count s < 2^64 ∧
    ((setup base s).reg 0).toNat+64*(count s-1) < ((setup base s).reg 2).toNat ∧
    ((setup base s).reg 2).toNat ≤ ((setup base s).reg 0).toNat+64*count s := by
  have bounds := ProcessorCopyWideMachine.count_bounds s large
  have index := ProcessorCopyWideMachine.setup_index base s
  have tail : ((setup base s).reg 2).toNat = (s.reg 0).toNat-64 := by
    rw [ProcessorCopyWideMachine.setup_tail]
    rw [← BitVec.sub_eq_add_neg,BitVec.toNat_sub]
    change (2^64-64+(s.reg 0).toNat)%2^64 = (s.reg 0).toNat-64
    have := (s.reg 0).isLt
    omega
  rw [index,tail]
  have := (s.reg 0).isLt
  omega

theorem output_memory (base : W) (s : State) :
    (output base s).mem = ProcessorCopyLarge.write64
      (ProcessorCopyLarge.write64 (looped base s).mem s.mem (s.reg 1) (s.reg 3)) s.mem
      (ProcessorCopyLarge.tail s+s.reg 1) (ProcessorCopyLarge.tail s+s.reg 3) := by
  simp only [output,finished,ProcessorCopyVector.stored,fin2,fin3,fin4,fin5]
  simp only [loop_saved base s 1 (by decide),loop_saved base s 2 (by decide),
    loop_saved base s (Loc.v 5 0) (by decide),loop_saved base s (Loc.v 5 1) (by decide),
    loop_saved base s (Loc.v 5 2) (by decide),loop_saved base s (Loc.v 5 3) (by decide),
    loop_saved base s (Loc.v 4 0) (by decide),loop_saved base s (Loc.v 4 1) (by decide),
    loop_saved base s (Loc.v 4 2) (by decide),loop_saved base s (Loc.v 4 3) (by decide),
    loop_saved base s (Loc.v 3 0) (by decide),loop_saved base s (Loc.v 3 1) (by decide),
    loop_saved base s (Loc.v 3 2) (by decide),loop_saved base s (Loc.v 3 3) (by decide),
    loop_saved base s (Loc.v 2 0) (by decide),loop_saved base s (Loc.v 2 1) (by decide),
    loop_saved base s (Loc.v 2 2) (by decide),loop_saved base s (Loc.v 2 3) (by decide)]
  simp [prepared,ProcessorCopyLarge.shifted,ProcessorCopyVector.loaded,setAll,Loc.v,
    ProcessorCopyLarge.write64,ProcessorCopyVector.words,ProcessorCopyVector.width,ProcessorCopyLarge.tail,BitVec.add_assoc]

def Separate (s : State) : Prop :=
  ∀ j < (s.reg 0).toNat, (s.reg 0).toNat ≤ (s.reg 3+BitVec.ofNat 64 j-s.reg 1).toNat

private theorem translated (i src dst j : W) : i+src+j-(i+dst) = src+j-dst := by
  have left : i+src+j = (src+j)+i := by ac_rfl
  have right : i+dst = dst+i := by ac_rfl
  rw [left,right]
  apply BitVec.sub_eq_iff_eq_add.mpr
  rw [← BitVec.add_assoc,BitVec.sub_add_cancel]

theorem loop_memory (base : W) (s : State) (large : 128 < (s.reg 0).toNat) (apart : Separate s) :
    (looped base s).mem = ProcessorCopyWideSpec.middle s.mem (s.reg 1) (s.reg 3) (start s) (64*count s) := by
  have bounds := ProcessorCopyWideMachine.count_bounds s large
  have startBound := ProcessorCopyWideMachine.start_bounds s
  have within := (s.reg 0).isLt
  have index : (setup base s).reg 0 = BitVec.ofNat 64 (start s) := by
    apply BitVec.eq_of_toNat_eq
    rw [ProcessorCopyWideMachine.setup_index,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : start s < 2^64)]
  have disjoint : ProcessorCopyLoop.Separate (setup base s) (count s) := by
    intro j hj
    rw [setup_low base s 3 (by decide) (by decide),setup_low base s 1 (by decide) (by decide),translated]
    have h := apart j (by omega)
    omega
  funext a
  have h := ProcessorCopyLoop.iterate_memory base (setup base s) (count s) (by omega) disjoint a
  simp only [setup_low base s 1 (by decide) (by decide),setup_low base s 3 (by decide) (by decide),
    ProcessorCopyWideMachine.setup_memory,index,ProcessorCopyWideSpec.shifted_address] at h
  exact h

theorem memory_spec (base : W) (s : State) (large : 128 < (s.reg 0).toNat) (apart : Separate s) (a : W) :
    (output base s).mem a = if (a-s.reg 1).toNat < (s.reg 0).toNat then
      s.mem (s.reg 3+(a-s.reg 1)) else s.mem a := by
  have bounds := ProcessorCopyWideMachine.count_bounds s large
  have startBound := ProcessorCopyWideMachine.start_bounds s
  have tail : ProcessorCopyLarge.tail s = BitVec.ofNat 64 ((s.reg 0).toNat-64) := by
    apply BitVec.eq_of_toNat_eq
    unfold ProcessorCopyLarge.tail
    rw [← BitVec.sub_eq_add_neg,BitVec.toNat_sub,BitVec.toNat_ofNat]
    change (2^64-64+(s.reg 0).toNat)%2^64 = ((s.reg 0).toNat-64)%2^64
    have := (s.reg 0).isLt
    omega
  rw [output_memory,loop_memory base s large apart,tail]
  exact ProcessorCopyWideSpec.memory s.mem (s.reg 1) (s.reg 3) a (s.reg 0).toNat (start s) (64*count s)
    large (s.reg 0).isLt startBound.2 bounds.2.2.2 (by omega)

def Access (s : State) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨ (e.size = 32 ∧
    (e.addr-(if e.isStore then s.reg 1 else s.reg 3)).toNat+32 ≤ (s.reg 0).toNat)

private theorem end_span (ptr len addr : W) (large : 128 < len.toNat)
    (inside : addr ∈ [ptr,ptr+32,len+(-64)+ptr,len+(-64)+(ptr+32)]) :
    (addr-ptr).toNat+32 ≤ len.toNat := by
  have tail : (len+(-64)).toNat = len.toNat-64 := by
    rw [← BitVec.sub_eq_add_neg,BitVec.toNat_sub]
    change (2^64-64+len.toNat)%2^64 = len.toNat-64
    have := len.isLt
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl
  · simp only [BitVec.sub_self,BitVec.toNat_ofNat,Nat.zero_mod,Nat.zero_add]
    omega
  · rw [BitVec.add_comm ptr,BitVec.add_sub_cancel]
    change 32+32 ≤ len.toNat
    omega
  · rw [BitVec.add_sub_cancel,tail]
    omega
  · have eq : len+(-64)+(ptr+32) = (len+(-64)+32)+ptr := by ac_rfl
    rw [eq,BitVec.add_sub_cancel,BitVec.toNat_add,tail]
    change (len.toNat-64+32)%2^64+32 ≤ len.toNat
    omega

private theorem end_access (s : State) (large : 128 < (s.reg 0).toNat) (e : Event)
    (h : ProcessorCopyLarge.Access s e) : Access s e := by
  rcases h with zero | ⟨size,addr⟩
  · exact Or.inl zero
  · refine Or.inr ⟨size,?_⟩
    cases st : e.isStore <;> simp only [st,Bool.false_eq_true,↓reduceIte] at addr ⊢
    · exact end_span (s.reg 3) (s.reg 0) e.addr large addr
    · exact end_span (s.reg 1) (s.reg 0) e.addr large addr

private theorem loop_access (base : W) (s : State) (large : 128 < (s.reg 0).toNat) (e : Event)
    (h : ProcessorCopyLoopMachine.Footprint (setup base s) (count s) e) : Access s e := by
  rcases h with zero | ⟨size,span⟩
  · exact Or.inl zero
  · refine Or.inr ⟨size,?_⟩
    rw [setup_low base s 1 (by decide) (by decide),setup_low base s 3 (by decide) (by decide)] at span
    have shift : e.addr-(if e.isStore then s.reg 1 else s.reg 3) =
        (e.addr-((setup base s).reg 0+(if e.isStore then s.reg 1 else s.reg 3)))+(setup base s).reg 0 := by
      rw [BitVec.add_comm ((setup base s).reg 0),← BitVec.sub_sub,BitVec.sub_add_cancel]
    rw [shift,BitVec.toNat_add,ProcessorCopyWideMachine.setup_index]
    have bounds := ProcessorCopyWideMachine.count_bounds s large
    omega

private theorem finish_access (base : W) (s : State) (large : 128 < (s.reg 0).toNat) (e : Event)
    (h : ProcessorCopyLarge.FinishAccess (looped base s) e) : Access s e := by
  rcases h with zero | ⟨size,store,addr⟩
  · exact Or.inl zero
  · refine Or.inr ⟨size,?_⟩
    rw [loop_saved base s 1 (by decide),loop_saved base s 2 (by decide)] at addr
    simp only [store,↓reduceIte]
    have one : (prepared base s).reg 1 = s.reg 1 := by
      simp [prepared,ProcessorCopyLarge.shifted,ProcessorCopyVector.loaded,setAll,Loc.v]
    have two : (prepared base s).reg 2 = s.reg 0+(-64) := by
      simp [prepared,ProcessorCopyLarge.shifted,ProcessorCopyVector.loaded,setAll,Loc.v]
    rw [one,two] at addr
    exact end_span (s.reg 1) (s.reg 0) e.addr large addr


theorem run (base : W) (s : State) (pc : s.rip = base+361) (large : 128 < (s.reg 0).toNat) :
    RunWith (Access s) (env base) s (output base s) := by
  have c := loop_counter base s large
  have body := ProcessorCopyLoopMachine.iterate_run base (setup base s) (count s) rfl c.1 c.2.1 c.2.2.1 c.2.2.2
  have next := ProcessorCopyLoopMachine.iterate_next base (setup base s) (count s) c.1 c.2.1 c.2.2.2
  exact RunWith.trans (RunWith.map (ProcessorCopyWideMachine.setup_run base s pc large) (end_access s large))
    (RunWith.trans (RunWith.map body (loop_access base s large))
      (RunWith.map (ProcessorCopyLarge.finish_run base (looped base s) next) (finish_access base s large)))

def CodeSeparate (base : W) (s : State) : Prop :=
  ∀ i < bs.length, (s.reg 0).toNat ≤ (base+BitVec.ofNat 64 i-s.reg 1).toNat

theorem stack (base : W) (s : State) : (output base s).reg 4 = s.reg 4 := by
  change (looped base s).reg 4 = s.reg 4
  rw [loop_saved base s 4 (by decide)]
  simp [prepared,ProcessorCopyLarge.shifted,ProcessorCopyVector.loaded,setAll,Loc.v]

def Outcome (base : W) (s out : State) : Prop :=
  out = output base s ∧ out.rip = base+300 ∧ out.reg 4 = s.reg 4 ∧
  ∀ a, out.mem a = if (a-s.reg 1).toNat < (s.reg 0).toNat then
    s.mem (s.reg 3+(a-s.reg 1)) else s.mem a

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (image : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base+361)
    (large : 128 < (s.reg 0).toNat) (apart : Separate s) (code : CodeSeparate base s) :
    ∃ k out es, runM X86.fetch Observer.standard k u s = some (out,es) ∧
      Outcome base s out ∧ ∀ e ∈ es, Access s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨k,es,ran,safe⟩ := run base s pc large u
  have inside := ProcessorRun.run_inside bs base Observer.standard k u s _ es ran
  have miss e (he : e ∈ es) : Isa.Link.Misses (ProcessorRun.image bs) base e := by
    intro store i hi
    rcases safe e he with ⟨_,no⟩ | ⟨size,span⟩
    · simp [store] at no
    · simp only [store,↓reduceIte] at span
      rw [size]
      have window := ProcessorCopyWideSpec.address_span (e.addr-s.reg 1).toNat 32 (s.reg 1)
        (base+BitVec.ofNat 64 i) (Nat.lt_of_le_of_lt span (s.reg 0).isLt)
      simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.sub_add_cancel] at window
      intro hit
      have covered := (window.mp hit).2
      have outside := code i hi
      omega
  exact ⟨k,output base s,es,ProcessorRun.run_loaded bs base Observer.standard k u s _ es image ran miss,
    ⟨rfl,rfl,stack base s,memory_spec base s large apart⟩,fun e he => ⟨safe e he,inside e he⟩⟩

#print axioms result
#print axioms run
#print axioms loop_memory
#print axioms memory_spec
#print axioms loop_counter
#print axioms output_memory
end ProcessorCopyWide
