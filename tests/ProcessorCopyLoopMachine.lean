-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopyLarge
open Isa Isa.Core Isa.X86
open ProcessorRun (RunWith compareState)
namespace ProcessorCopyLoopMachine
open ProcessorCopy (bs env)
open ProcessorCopyVector (loaded stored words)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write
private theorem trunc (x : W) : W.ext x 0 64 = x := by
  simp only [W.ext,Nat.shiftRight_zero,Nat.mod_eq_of_lt x.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq]
private theorem decoded_at (base : W) (o len : Nat) (i : Instr)
    (small : o < 2^64) (dec : decode (bs.drop o) = some (i,len)) :
    (env base).code (base+BitVec.ofNat 64 o) = some (i.seenBy Observer.standard,base+BitVec.ofNat 64 (o+len)) :=
  ProcessorRun.code_at bs base Observer.standard o len i small dec

def advanced (s : State) (nx : W) : State :=
  {s with reg := setAll s.reg [(0,s.reg 0+64),(16,Op.eval (.carry 64) (s.reg 0) 64 0),
    (19,Op.eval (.ovfAdd 64) (s.reg 0) 64 0),(17,W.ofBool (s.reg 0+64=0)),
    (18,W.ext (s.reg 0+64) 63 1)],rip := nx}

private theorem step408 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+408) :
    step (env base) u s = some (loaded true 1 s (base+413) (s.reg 0+(s.reg 3+0)),⟨s.rip,s.reg 0+(s.reg 3+0),32,false,[]⟩) := by
  have h := decoded_at base 408 5 {mn := .v .vmovups,ops := [.v 1 256,.mem {base := some 3,index := some (0,1)}]} (by decide) (by decide +kernel)
  change (env base).code (base+408) = some ({mn := .v .vmovups,ops := [.v 1 256,.mem {base := some 3,index := some (0,1)}]},base+413) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 0+(s.reg 3+0)).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step413 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+413) :
    step (env base) u s = some (loaded true 0 s (base+419) (s.reg 0+(s.reg 3+32)),⟨s.rip,s.reg 0+(s.reg 3+32),32,false,[]⟩) := by
  have h := decoded_at base 413 6 {mn := .v .vmovups,ops := [.v 0 256,.mem {base := some 3,index := some (0,1),disp := 32}]} (by decide) (by decide +kernel)
  change (env base).code (base+413) = some ({mn := .v .vmovups,ops := [.v 0 256,.mem {base := some 3,index := some (0,1),disp := 32}]},base+419) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 0+(s.reg 3+32)).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step419 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+419) :
    step (env base) u s = some (stored true 1 s (base+424) (s.reg 0+(s.reg 1+0)),⟨s.rip,s.reg 0+(s.reg 1+0),32,true,[]⟩) := by
  have h := decoded_at base 419 5 {mn := .v .vmovups,ops := [.mem {base := some 1,index := some (0,1)},.v 1 256]} (by decide) (by decide +kernel)
  change (env base).code (base+419) = some ({mn := .v .vmovups,ops := [.mem {base := some 1,index := some (0,1)},.v 1 256]},base+424) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 0+(s.reg 1+0)).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step424 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+424) :
    step (env base) u s = some (stored true 0 s (base+430) (s.reg 0+(s.reg 1+32)),⟨s.rip,s.reg 0+(s.reg 1+32),32,true,[]⟩) := by
  have h := decoded_at base 424 6 {mn := .v .vmovups,ops := [.mem {base := some 1,index := some (0,1),disp := 32},.v 0 256]} (by decide) (by decide +kernel)
  change (env base).code (base+424) = some ({mn := .v .vmovups,ops := [.mem {base := some 1,index := some (0,1),disp := 32},.v 0 256]},base+430) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 0+(s.reg 1+32)).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step430 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+430) :
    step (env base) u s = some (advanced s (base+434),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 430 4 {mn := .s .add,ops := [.r 0 64,.imm 64]} (by decide) (by decide +kernel)
  change (env base).code (base+430) = some ({mn := .s .add,ops := [.r 0 64,.imm 64]},base+434) at h
  rw [step,pc,h,← pc]
  rfl

private theorem step434 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+434) :
    step (env base) u s = some (compareState s (base+437) 64 (s.reg 0) (s.reg 2),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 434 3 {mn := .s .cmp,ops := [.r 0 64,.r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base+434) = some ({mn := .s .cmp,ops := [.r 0 64,.r 2 64]},base+437) at h
  rw [step,pc,h,← pc]
  change (some (⟨setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 0) (s.reg 2) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 0) (s.reg 2) 0),
    (17,W.ofBool (s.reg 0-s.reg 2=0)),(18,W.ext (s.reg 0-s.reg 2) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

private theorem step437 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+437) :
    step (env base) u s = some ({s with rip := if s.reg 16=0 then base+439 else base+408},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 437 2 {mn := .s (.jcc .b),ops := [.rel (-31)]} (by decide) (by decide +kernel)
  change (env base).code (base+437) = some ({mn := .s (.jcc .b),ops := [.rel (-31)]},base+439) at h
  rw [step,pc,h,← pc]
  change some ({s with rip := if s.reg 16=0 then base+439 else base+439+(-31)},_) = _
  rw [show base+439+(-31)=base+408 by bv_omega]
  rfl

-- One iteration: load both source vectors before either destination store.
def pair (base : W) (s : State) : State :=
  let a := loaded true 1 s (base+413) (s.reg 0+(s.reg 3+0))
  let b := loaded true 0 a (base+419) (a.reg 0+(a.reg 3+32))
  let c := stored true 1 b (base+424) (b.reg 0+(b.reg 1+0))
  let d := stored true 0 c (base+430) (c.reg 0+(c.reg 1+32))
  let e := advanced d (base+434)
  let f := compareState e (base+437) 64 (e.reg 0) (e.reg 2)
  {f with rip := if f.reg 16=0 then base+439 else base+408}

def Access (s : State) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨ (e.size = 32 ∧ e.addr ∈
    if e.isStore then [s.reg 0+(s.reg 1+0),s.reg 0+(s.reg 1+32)]
    else [s.reg 0+(s.reg 3+0),s.reg 0+(s.reg 3+32)])

private theorem run (base : W) (s : State) (pc : s.rip = base+408) :
    RunWith (Access s) (env base) s (pair base s) := by
  apply RunWith.trans (RunWith.one (fun u => step408 base _ u pc) (Or.inr ⟨rfl,by simp⟩))
  apply RunWith.trans (RunWith.one (fun u => step413 base _ u rfl) (Or.inr ⟨rfl,by simp [loaded,setAll,Loc.v]⟩))
  apply RunWith.trans (RunWith.one (fun u => step419 base _ u rfl) (Or.inr ⟨rfl,by simp [loaded,setAll,Loc.v]⟩))
  apply RunWith.trans (RunWith.one (fun u => step424 base _ u rfl) (Or.inr ⟨rfl,by simp [stored,loaded,setAll,Loc.v]⟩))
  apply RunWith.trans (RunWith.one (fun u => step430 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step434 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  exact RunWith.one (fun u => step437 base _ u rfl) (Or.inl ⟨rfl,rfl⟩)

theorem pair_index (base : W) (s : State) : (pair base s).reg 0 = s.reg 0+64 := by
  simp [pair,loaded,stored,advanced,compareState,setAll,Loc.v]

theorem pair_register (base : W) (s : State) (l : Loc)
    (keep : l ∉ [0,16,17,18,19] ++ (List.range 8).map (Loc.v 0) ++ (List.range 8).map (Loc.v 1)) :
    (pair base s).reg l = s.reg l := by
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or,List.mem_map] at keep
  have zero k (hk : k < 8) : l ≠ Loc.v 0 k := by
    intro eq
    exact keep.1.2 ⟨k,List.mem_range.mpr hk,eq.symm⟩
  have one k (hk : k < 8) : l ≠ Loc.v 1 k := by
    intro eq
    exact keep.2 ⟨k,List.mem_range.mpr hk,eq.symm⟩
  have fin0 : ((0 : Fin 16) : Nat) = 0 := rfl
  have fin1 : ((1 : Fin 16) : Nat) = 1 := rfl
  simp only [pair,loaded,stored,advanced,compareState,setAll,fin0,fin1]
  simp only [keep.1.1.1,keep.1.1.2.1,keep.1.1.2.2.1,keep.1.1.2.2.2.1,keep.1.1.2.2.2.2,
    zero 0 (by decide),zero 1 (by decide),zero 2 (by decide),zero 3 (by decide),
    zero 4 (by decide),zero 5 (by decide),zero 6 (by decide),zero 7 (by decide),
    one 0 (by decide),one 1 (by decide),one 2 (by decide),one 3 (by decide),
    one 4 (by decide),one 5 (by decide),one 6 (by decide),one 7 (by decide),↓reduceIte]

theorem pair_memory (base : W) (s : State) :
    (pair base s).mem = ProcessorCopyLarge.write64 s.mem s.mem (s.reg 0+s.reg 1) (s.reg 0+s.reg 3) := by
  simp [pair,loaded,stored,advanced,compareState,setAll,Loc.v,ProcessorCopyLarge.write64,
    words,ProcessorCopyVector.width,BitVec.add_assoc]

theorem pair_next (base : W) (s : State) :
    (pair base s).rip = if (s.reg 0+64).toNat < (s.reg 2).toNat then base+408 else base+439 := by
  simp only [pair,loaded,stored,advanced,compareState,setAll,Loc.v,Nat.reduceEqDiff,↓reduceIte]
  simp only [Op.eval,W.ofBool]
  have bound := (s.reg 2).isLt
  split <;> simp_all
  rw [Nat.mod_eq_of_lt bound]
  split <;> split <;> first | rfl | omega

def registers (s : State) : Loc → W :=
  let first := setAll s.reg [(Loc.v 1 0,s.mem.word (s.reg 0+s.reg 3) 32 0),
    (Loc.v 1 1,s.mem.word (s.reg 0+s.reg 3) 32 1),
    (Loc.v 1 2,s.mem.word (s.reg 0+s.reg 3) 32 2),
    (Loc.v 1 3,s.mem.word (s.reg 0+s.reg 3) 32 3),
    (Loc.v 1 4,0),
    (Loc.v 1 5,0),
    (Loc.v 1 6,0),
    (Loc.v 1 7,0)]
  let second := setAll first [(Loc.v 0 0,s.mem.word (s.reg 0+s.reg 3+32) 32 0),
    (Loc.v 0 1,s.mem.word (s.reg 0+s.reg 3+32) 32 1),
    (Loc.v 0 2,s.mem.word (s.reg 0+s.reg 3+32) 32 2),
    (Loc.v 0 3,s.mem.word (s.reg 0+s.reg 3+32) 32 3),
    (Loc.v 0 4,0),
    (Loc.v 0 5,0),
    (Loc.v 0 6,0),
    (Loc.v 0 7,0)]
  let x := s.reg 0+64
  setAll second [(0,x),(16,Op.eval (.borrow 64) x (s.reg 2) 0),
    (19,Op.eval (.ovfSub 64) x (s.reg 2) 0),(17,W.ofBool (x-s.reg 2=0)),(18,W.ext (x-s.reg 2) 63 1)]

theorem pair_registers (base : W) (s : State) : (pair base s).reg = registers s := by
  funext l
  simp [pair,registers,loaded,stored,advanced,compareState,setAll,Loc.v,ProcessorCopyVector.width,BitVec.add_assoc]
  simp only [trunc]
  by_cases a : l = 18 <;> by_cases b : l = 17 <;> by_cases c : l = 19 <;> by_cases d : l = 16 <;>
    simp only [a,b,c,d,↓reduceIte]



-- RAX advances by 64; RDX is the unsigned exclusive loop threshold.
def iterate (base : W) : Nat → State → State
  | 0, s => s
  | n+1, s => iterate base n (pair base s)

theorem iterate_index (base : W) (s : State) (n : Nat) :
    (iterate base n s).reg 0 = s.reg 0+BitVec.ofNat 64 (64*n) := by
  induction n generalizing s with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate,ih,pair_index]
    rw [Nat.mul_add,BitVec.ofNat_add]
    simp only [Nat.mul_one,BitVec.add_assoc]
    congr 1
    exact BitVec.add_comm _ _

theorem iterate_register (base : W) (s : State) (n : Nat) (l : Loc)
    (keep : l ∉ [0,16,17,18,19] ++ (List.range 8).map (Loc.v 0) ++ (List.range 8).map (Loc.v 1)) :
    (iterate base n s).reg l = s.reg l := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [iterate,ih,pair_register base s l keep]

def Footprint (s : State) (n : Nat) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨ (e.size = 32 ∧
    (e.addr-(s.reg 0+(if e.isStore then s.reg 1 else s.reg 3))).toNat+32 ≤ 64*n)

private theorem pair_access (s : State) (n : Nat) (positive : 0 < n)
    (e : Event) (h : Access s e) : Footprint s n e := by
  rcases h with zero | ⟨size,addr⟩
  · exact Or.inl zero
  · apply Or.inr; refine ⟨size,?_⟩
    cases st : e.isStore <;> rw [st] at addr <;>
      simp only [Bool.false_eq_true,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false] at addr ⊢ <;>
      rcases addr with addr | addr <;> rw [addr] <;> bv_omega

private theorem later_access (base : W) (s : State) (n : Nat)
    (e : Event) (h : Footprint (pair base s) n e) : Footprint s (n+1) e := by
  rcases h with zero | ⟨size,span⟩
  · exact Or.inl zero
  · apply Or.inr; refine ⟨size,?_⟩
    rw [pair_index,pair_register base s 1 (by decide),pair_register base s 3 (by decide)] at span
    have eq : e.addr-(s.reg 0+(if e.isStore then s.reg 1 else s.reg 3)) =
        (e.addr-(s.reg 0+64+(if e.isStore then s.reg 1 else s.reg 3)))+64 := by bv_omega
    rw [eq,BitVec.toNat_add]
    change ((e.addr-(s.reg 0+64+(if e.isStore then s.reg 1 else s.reg 3))).toNat+64)%2^64+32 ≤ 64*(n+1)
    omega

private theorem mapRun {env : Env} {s out : State} {P Q : Event → Prop}
    (run : RunWith P env s out) (allows : ∀ e, P e → Q e) : RunWith Q env s out := by
  intro u
  obtain ⟨n,es,ran,safe⟩ := run u
  exact ⟨n,es,ran,fun e he => allows e (safe e he)⟩

theorem iterate_run (base : W) (s : State) (n : Nat) (pc : s.rip = base+408)
    (positive : 0 < n) (bound : (s.reg 0).toNat+64*n < 2^64)
    (before : (s.reg 0).toNat+64*(n-1) < (s.reg 2).toNat)
    (stop : (s.reg 2).toNat ≤ (s.reg 0).toNat+64*n) :
    RunWith (Footprint s n) (env base) s (iterate base n s) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    have first := mapRun (run base s pc) (pair_access s (n+1) positive)
    cases n with
    | zero => exact first
    | succ k =>
      have value : ((pair base s).reg 0).toNat = (s.reg 0).toNat+64 := by
        rw [pair_index,BitVec.toNat_add]
        change ((s.reg 0).toNat+64)%2^64 = (s.reg 0).toNat+64
        omega
      have next : (pair base s).rip = base+408 := by
        rw [pair_next]
        apply ite_eq_left
        have val : (s.reg 0+64).toNat = (s.reg 0).toNat+64 := by rw [← pair_index base s]; exact value
        rw [val]
        omega
      have tail : ((pair base s).reg 2).toNat = (s.reg 2).toNat := by rw [pair_register base s 2 (by decide)]
      have rest := ih (pair base s) next (by omega) (by rw [value]; omega)
        (by rw [value,tail]; omega) (by rw [value,tail]; omega)
      exact RunWith.trans first (mapRun rest (later_access base s (k+1)))

theorem iterate_next (base : W) (s : State) (n : Nat)
    (positive : 0 < n) (bound : (s.reg 0).toNat+64*n < 2^64)
    (stop : (s.reg 2).toNat ≤ (s.reg 0).toNat+64*n) :
    (iterate base n s).rip = base+439 := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    have value : ((pair base s).reg 0).toNat = (s.reg 0).toNat+64 := by
      rw [pair_index,BitVec.toNat_add]
      change ((s.reg 0).toNat+64)%2^64 = (s.reg 0).toNat+64
      omega
    cases n with
    | zero =>
      change (pair base s).rip = _
      rw [pair_next]
      apply ite_eq_right
      have val : (s.reg 0+64).toNat = (s.reg 0).toNat+64 := by rw [← pair_index base s]; exact value
      rw [val]
      omega
    | succ k =>
      apply ih (pair base s) (by omega)
      · rw [value]; omega
      · rw [value,pair_register base s 2 (by decide)]; omega

theorem iterate_zero (base : W) (s : State) : iterate base 0 s = s := rfl

theorem iterate_succ (base : W) (s : State) (n : Nat) :
    iterate base (n+1) s = iterate base n (pair base s) := rfl



#print axioms pair_registers
#print axioms pair_memory
#print axioms pair_next
#print axioms iterate_zero
#print axioms iterate_succ
#print axioms iterate_run
#print axioms iterate_next
end ProcessorCopyLoopMachine
