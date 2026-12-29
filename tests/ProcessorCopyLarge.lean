-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopyVector
open Isa Isa.Core Isa.X86
open ProcessorRun (RunWith)
namespace ProcessorCopyLarge
open ProcessorCopy (bs env)
open ProcessorCopyVector (loaded stored words)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

private theorem fin3 : ((3 : Fin 16) : Nat) = 3 := rfl
private theorem fin4 : ((4 : Fin 16) : Nat) = 4 := rfl
private theorem fin5 : ((5 : Fin 16) : Nat) = 5 := rfl
attribute [local simp] fin3 fin4 fin5

def shifted (s : State) (nx : W) : State :=
  {s with reg := setAll s.reg [(2,s.reg 0+(-64))],rip := nx}
def compared (s : State) (nx : W) : State :=
  {s with reg := setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 0) 128 0),
    (19,Op.eval (.ovfSub 64) (s.reg 0) 128 0),(17,W.ofBool (s.reg 0-128=0)),(18,W.ext (s.reg 0-128) 63 1)],rip := nx}

private theorem decoded_at (base : W) (o len : Nat) (i : Instr)
    (small : o < 2^64) (dec : decode (bs.drop o) = some (i,len)) :
    (env base).code (base+BitVec.ofNat 64 o) = some (i.seenBy Observer.standard,base+BitVec.ofNat 64 (o+len)) := by
  exact ProcessorRun.code_at bs base Observer.standard o len i small dec

private theorem step361 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+361) :
    step (env base) u s = some (shifted s (base+365),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 361 4 {mn := .s .lea,ops := [.r 2 64,.mem {base := some 0,disp := -64}]} (by decide) (by decide +kernel)
  change (env base).code (base+361) = some ({mn := .s .lea,ops := [.r 2 64,.mem {base := some 0,disp := -64}]},base+365) at h
  rw [step,pc,h,← pc]
  rfl

private theorem step365 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+365) :
    step (env base) u s = some (loaded true 5 s (base+369) (s.reg 3+0),⟨s.rip,s.reg 3+0,32,false,[]⟩) := by
  have h := decoded_at base 365 4 {mn := .v .vmovups,ops := [.v 5 256,.mem {base := some 3}]} (by decide) (by decide +kernel)
  change (env base).code (base+365) = some ({mn := .v .vmovups,ops := [.v 5 256,.mem {base := some 3}]},base+369) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 3+0).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step369 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+369) :
    step (env base) u s = some (loaded true 4 s (base+374) (s.reg 3+32),⟨s.rip,s.reg 3+32,32,false,[]⟩) := by
  have h := decoded_at base 369 5 {mn := .v .vmovups,ops := [.v 4 256,.mem {base := some 3,disp := 32}]} (by decide) (by decide +kernel)
  change (env base).code (base+369) = some ({mn := .v .vmovups,ops := [.v 4 256,.mem {base := some 3,disp := 32}]},base+374) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 3+32).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step374 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+374) :
    step (env base) u s = some (loaded true 3 s (base+379) (s.reg 2+(s.reg 3+0)),⟨s.rip,s.reg 2+(s.reg 3+0),32,false,[]⟩) := by
  have h := decoded_at base 374 5 {mn := .v .vmovups,ops := [.v 3 256,.mem {base := some 3,index := some (2,1)}]} (by decide) (by decide +kernel)
  change (env base).code (base+374) = some ({mn := .v .vmovups,ops := [.v 3 256,.mem {base := some 3,index := some (2,1)}]},base+379) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 2+(s.reg 3+0)).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step379 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+379) :
    step (env base) u s = some (loaded true 2 s (base+385) (s.reg 2+(s.reg 3+32)),⟨s.rip,s.reg 2+(s.reg 3+32),32,false,[]⟩) := by
  have h := decoded_at base 379 6 {mn := .v .vmovups,ops := [.v 2 256,.mem {base := some 3,index := some (2,1),disp := 32}]} (by decide) (by decide +kernel)
  change (env base).code (base+379) = some ({mn := .v .vmovups,ops := [.v 2 256,.mem {base := some 3,index := some (2,1),disp := 32}]},base+385) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 2+(s.reg 3+32)).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step439 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+439) :
    step (env base) u s = some (stored true 5 s (base+443) (s.reg 1+0),⟨s.rip,s.reg 1+0,32,true,[]⟩) := by
  have h := decoded_at base 439 4 {mn := .v .vmovups,ops := [.mem {base := some 1},.v 5 256]} (by decide) (by decide +kernel)
  change (env base).code (base+439) = some ({mn := .v .vmovups,ops := [.mem {base := some 1},.v 5 256]},base+443) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 1+0).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step443 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+443) :
    step (env base) u s = some (stored true 4 s (base+448) (s.reg 1+32),⟨s.rip,s.reg 1+32,32,true,[]⟩) := by
  have h := decoded_at base 443 5 {mn := .v .vmovups,ops := [.mem {base := some 1,disp := 32},.v 4 256]} (by decide) (by decide +kernel)
  change (env base).code (base+443) = some ({mn := .v .vmovups,ops := [.mem {base := some 1,disp := 32},.v 4 256]},base+448) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 1+32).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step448 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+448) :
    step (env base) u s = some (stored true 3 s (base+453) (s.reg 2+(s.reg 1+0)),⟨s.rip,s.reg 2+(s.reg 1+0),32,true,[]⟩) := by
  have h := decoded_at base 448 5 {mn := .v .vmovups,ops := [.mem {base := some 1,index := some (2,1)},.v 3 256]} (by decide) (by decide +kernel)
  change (env base).code (base+448) = some ({mn := .v .vmovups,ops := [.mem {base := some 1,index := some (2,1)},.v 3 256]},base+453) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 2+(s.reg 1+0)).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step453 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+453) :
    step (env base) u s = some (stored true 2 s (base+459) (s.reg 2+(s.reg 1+32)),⟨s.rip,s.reg 2+(s.reg 1+32),32,true,[]⟩) := by
  have h := decoded_at base 453 6 {mn := .v .vmovups,ops := [.mem {base := some 1,index := some (2,1),disp := 32},.v 2 256]} (by decide) (by decide +kernel)
  change (env base).code (base+453) = some ({mn := .v .vmovups,ops := [.mem {base := some 1,index := some (2,1),disp := 32},.v 2 256]},base+459) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 2+(s.reg 1+32)).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step385 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+385) :
    step (env base) u s = some (compared s (base+392),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 385 7 {mn := .s .cmp,ops := [.r 0 64,.imm 128]} (by decide) (by decide +kernel)
  change (env base).code (base+385) = some ({mn := .s .cmp,ops := [.r 0 64,.imm 128]},base+392) at h
  rw [step,pc,h,← pc]
  rfl

private theorem step392 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+392)
    (jump : s.reg 16 ||| s.reg 17 ≠ 0) :
    step (env base) u s = some ({s with rip := base+439},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 392 2 {mn := .s (.jcc .be),ops := [.rel 45]} (by decide) (by decide +kernel)
  change (env base).code (base+392) = some ({mn := .s (.jcc .be),ops := [.rel 45]},base+394) at h
  rw [step,pc,h,← pc]
  change some ({s with rip := if s.reg 16 ||| s.reg 17 = 0 then base+394 else base+394+45},_) = _
  rw [ite_eq_right jump]
  simp only [BitVec.add_assoc]
  rfl

private theorem step459 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+459) :
    step (env base) u s = some ({s with rip := base+300},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 459 5 {mn := .s .jmp,ops := [.rel (-164)]} (by decide) (by decide +kernel)
  change (env base).code (base+459) = some ({mn := .s .jmp,ops := [.rel (-164)]},base+464) at h
  rw [step,pc,h,← pc]
  change (some ({s with rip := base+464+(-164)},_) : Option (State × Event)) = _
  simp only [BitVec.add_assoc]
  rfl

def tail (s : State) : W := s.reg 0+(-64)
def memory (s : State) : Mem :=
  (((s.mem.write (s.reg 1) 32 (words true s.mem (s.reg 3))).write (s.reg 1+32) 32 (words true s.mem (s.reg 3+32))).write
    (tail s+s.reg 1) 32 (words true s.mem (tail s+s.reg 3))).write (tail s+(s.reg 1+32)) 32 (words true s.mem (tail s+(s.reg 3+32)))
def prepared (base : W) (s : State) : State :=
  let a := shifted s (base+365)
  let b := loaded true 5 a (base+369) (a.reg 3+0)
  let c := loaded true 4 b (base+374) (b.reg 3+32)
  let d := loaded true 3 c (base+379) (c.reg 2+(c.reg 3+0))
  loaded true 2 d (base+385) (d.reg 2+(d.reg 3+32))
def output (base : W) (s : State) : State :=
  let a := shifted s (base+300)
  let b := loaded true 5 a (base+300) (s.reg 3)
  let c := loaded true 4 b (base+300) (s.reg 3+32)
  let d := loaded true 3 c (base+300) (tail s+s.reg 3)
  let e := loaded true 2 d (base+300) (tail s+(s.reg 3+32))
  {compared e (base+300) with mem := memory s}
def Access (s : State) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨ (e.size = 32 ∧
    e.addr ∈ if e.isStore then [s.reg 1,s.reg 1+32,tail s+s.reg 1,tail s+(s.reg 1+32)]
      else [s.reg 3,s.reg 3+32,tail s+s.reg 3,tail s+(s.reg 3+32)])
def raw (base : W) (s : State) : State :=
  let a := compared (prepared base s) (base+439)
  let b := stored true 5 a (base+443) (a.reg 1+0)
  let c := stored true 4 b (base+448) (b.reg 1+32)
  let d := stored true 3 c (base+453) (c.reg 2+(c.reg 1+0))
  let e := stored true 2 d (base+459) (d.reg 2+(d.reg 1+32))
  {e with rip := base+300}

def finished (base : W) (s : State) : State :=
  let a := stored true 5 s (base+443) (s.reg 1+0)
  let b := stored true 4 a (base+448) (a.reg 1+32)
  let c := stored true 3 b (base+453) (b.reg 2+(b.reg 1+0))
  let d := stored true 2 c (base+459) (c.reg 2+(c.reg 1+32))
  {d with rip := base+300}

def FinishAccess (s : State) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨ (e.size = 32 ∧ e.isStore = true ∧
    e.addr ∈ [s.reg 1,s.reg 1+32,s.reg 2+s.reg 1,s.reg 2+(s.reg 1+32)])

theorem prepare_run (base : W) (s : State) (pc : s.rip = base+361) :
    RunWith (Access s) (env base) s (prepared base s) := by
  apply RunWith.trans (RunWith.one (fun u => step361 base _ u pc) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step365 base _ u rfl) (Or.inr ⟨rfl,by simp [shifted,setAll]⟩))
  apply RunWith.trans (RunWith.one (fun u => step369 base _ u rfl) (Or.inr ⟨rfl,by simp [loaded,shifted,setAll,Loc.v]⟩))
  apply RunWith.trans (RunWith.one (fun u => step374 base _ u rfl) (Or.inr ⟨rfl,by simp [loaded,shifted,tail,setAll,Loc.v]⟩))
  exact RunWith.one (fun u => step379 base _ u rfl) (Or.inr ⟨rfl,by simp [loaded,shifted,tail,setAll,Loc.v]⟩)

theorem finish_run (base : W) (s : State) (pc : s.rip = base+439) :
    RunWith (FinishAccess s) (env base) s (finished base s) := by
  apply RunWith.trans (RunWith.one (fun u => step439 base _ u pc) (Or.inr ⟨rfl,rfl,by simp⟩))
  apply RunWith.trans (RunWith.one (fun u => step443 base _ u rfl) (Or.inr ⟨rfl,rfl,by simp [stored]⟩))
  apply RunWith.trans (RunWith.one (fun u => step448 base _ u rfl) (Or.inr ⟨rfl,rfl,by simp [stored]⟩))
  apply RunWith.trans (RunWith.one (fun u => step453 base _ u rfl) (Or.inr ⟨rfl,rfl,by simp [stored]⟩))
  exact RunWith.one (fun u => step459 base _ u rfl) (Or.inl ⟨rfl,rfl⟩)

private theorem raw_exact (base : W) (s : State) : raw base s = output base s := by
  simp [raw,output,prepared,shifted,compared,loaded,stored,memory,words,tail,setAll,Loc.v,ProcessorCopyVector.width]

private theorem jump (s : State) (nx : W) (hi : (s.reg 0).toNat ≤ 128) :
    (compared s nx).reg 16 ||| (compared s nx).reg 17 ≠ 0 := by
  by_cases lt : (s.reg 0).toNat < 128
  · simp [compared,setAll,Op.eval,W.ofBool,Nat.mod_eq_of_lt (s.reg 0).isLt,lt,BitVec.or_eq_zero_iff]
  · have eq : s.reg 0 = 128 := by apply BitVec.eq_of_toNat_eq; change (s.reg 0).toNat = 128; omega
    simp [compared,setAll,eq,Op.eval,W.ofBool]

private theorem run (base : W) (s : State) (pc : s.rip = base+361) (hi : (s.reg 0).toNat ≤ 128) :
    RunWith (Access s) (env base) s (raw base s) := by
  apply RunWith.trans (RunWith.one (fun u => step361 base _ u pc) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step365 base _ u rfl) (Or.inr ⟨rfl,by simp [shifted,setAll]⟩))
  apply RunWith.trans (RunWith.one (fun u => step369 base _ u rfl) (Or.inr ⟨rfl,by simp [loaded,shifted,setAll,Loc.v]⟩))
  apply RunWith.trans (RunWith.one (fun u => step374 base _ u rfl) (Or.inr ⟨rfl,by simp [loaded,shifted,tail,setAll,Loc.v]⟩))
  apply RunWith.trans (RunWith.one (fun u => step379 base _ u rfl) (Or.inr ⟨rfl,by simp [loaded,shifted,tail,setAll,Loc.v]⟩))
  apply RunWith.trans (RunWith.one (fun u => step385 base _ u rfl) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step392 base _ u rfl (jump _ _ (by simpa [loaded,shifted,setAll,Loc.v] using hi))) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step439 base _ u rfl) (Or.inr ⟨rfl,by simp [compared,loaded,shifted,setAll,Loc.v]⟩))
  apply RunWith.trans (RunWith.one (fun u => step443 base _ u rfl) (Or.inr ⟨rfl,by simp [stored,compared,loaded,shifted,setAll,Loc.v]⟩))
  apply RunWith.trans (RunWith.one (fun u => step448 base _ u rfl) (Or.inr ⟨rfl,by simp [stored,compared,loaded,shifted,tail,setAll,Loc.v]⟩))
  apply RunWith.trans (RunWith.one (fun u => step453 base _ u rfl) (Or.inr ⟨rfl,by simp [stored,compared,loaded,shifted,tail,setAll,Loc.v]⟩))
  exact RunWith.one (fun u => step459 base _ u rfl) (Or.inl ⟨rfl,rfl⟩)

def Separate (base : W) (s : State) : Prop :=
  ∀ a ∈ [s.reg 1,s.reg 1+32,tail s+s.reg 1,tail s+(s.reg 1+32)], ∀ i < bs.length, 32 ≤ (base+BitVec.ofNat 64 i-a).toNat

private theorem pair (base : W) (s : State) (u : Nat → Loc → W)
    (image : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base+361)
    (code : Separate base s) (hi : (s.reg 0).toNat ≤ 128) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (output base s,es) ∧
      ∀ e ∈ es, Access s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,es,ran,safe⟩ := run base s pc hi u
  have inside := ProcessorRun.run_inside bs base Observer.standard n u s _ es ran
  have miss e (he : e ∈ es) : Isa.Link.Misses (ProcessorRun.image bs) base e := by
    intro store i hi
    rcases safe e he with ⟨_,no⟩ | ⟨size,addr⟩
    · simp [store] at no
    · rw [store] at addr
      rw [size]
      exact Nat.not_lt.mpr (code e.addr addr i hi)
  have fetched := ProcessorRun.run_loaded bs base Observer.standard n u s _ es image ran miss
  rw [raw_exact] at fetched
  exact ⟨n,es,fetched,fun e he => ⟨safe e he,inside e he⟩⟩

private theorem word_bytes (m : Mem) (a : W) (j : Nat) (bound : j < 32) :
    byteOf (words true m a) j = m (a+BitVec.ofNat 64 j) := by
  have lookup : (words true m a).getD (j/8) 0 = m.word a 32 (j/8) := by
    have h : j/8=0 ∨ j/8=1 ∨ j/8=2 ∨ j/8=3 := by omega
    rcases h with h | h | h | h <;> simp [words,ProcessorCopyVector.width,h]
  have bound8 : j%8 < 8 := Nat.mod_lt _ (by decide)
  have index : 8*(j/8)+j%8 = j := by omega
  have read := Isa.Abi.word_byte m a 32 (j/8) (j%8) bound8 (by omega)
  rw [index] at read
  rw [read]
  simp only [byteOf,lookup,Nat.div_eq_of_lt bound8,Nat.mod_eq_of_lt bound8,List.getD_cons_zero]

private theorem write32 (m original : Mem) (dst src a : W) :
    (m.write dst 32 (words true original src)) a =
      if (a-dst).toNat < 32 then original (src+(a-dst)) else m a := by
  unfold Mem.write
  split
  · rename_i h
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using word_bytes original src (a-dst).toNat h
  · rfl

def write64 (m original : Mem) (dst src : W) : Mem :=
  (m.write dst 32 (words true original src)).write (dst+32) 32 (words true original (src+32))

theorem write64_spec (m original : Mem) (dst src a : W) :
    write64 m original dst src a =
      if (a-dst).toNat < 64 then original (src+(a-dst)) else m a := by
  unfold write64
  rw [write32,write32]
  have distance : a-(dst+32) = (a-dst)-32 := by bv_omega
  have distanceNat : (a-(dst+32)).toNat = (2^64-32+(a-dst).toNat)%2^64 := by
    rw [distance,BitVec.toNat_sub]
    rfl
  have within : (a-dst).toNat < 2^64 := (a-dst).isLt
  have addr : src+32+(a-(dst+32)) = src+(a-dst) := by bv_omega
  rw [addr]
  by_cases last : (a-(dst+32)).toNat < 32
  · have all : (a-dst).toNat < 64 := by omega
    simp only [last,all,↓reduceIte]
  · by_cases first : (a-dst).toNat < 32
    · have all : (a-dst).toNat < 64 := by omega
      simp only [last,first,all,↓reduceIte]
    · have outside : ¬ (a-dst).toNat < 64 := by omega
      simp only [last,first,outside,↓reduceIte]

theorem memory_spec (s : State) (lo : 64 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 128) (a : W) :
    memory s a = if (a-s.reg 1).toNat < (s.reg 0).toNat then
      s.mem (s.reg 3+(a-s.reg 1)) else s.mem a := by
  have shortNat : (tail s).toNat = (s.reg 0).toNat-64 := by
    have short : tail s = s.reg 0-64 := by unfold tail; bv_omega
    rw [short,BitVec.toNat_sub]
    change (2^64-64+(s.reg 0).toNat)%2^64 = (s.reg 0).toNat-64
    omega
  have distance : a-(tail s+s.reg 1) = (a-s.reg 1)-tail s := by bv_omega
  have distanceNat : (a-(tail s+s.reg 1)).toNat =
      (2^64-(tail s).toNat+(a-s.reg 1).toNat)%2^64 := by
    rw [distance,BitVec.toNat_sub]
  have within : (a-s.reg 1).toNat < 2^64 := (a-s.reg 1).isLt
  have split64 : memory s = write64 (write64 s.mem s.mem (s.reg 1) (s.reg 3)) s.mem
      (tail s+s.reg 1) (tail s+s.reg 3) := by
    simp only [memory,write64,BitVec.add_assoc]
  rw [split64,write64_spec,write64_spec]
  have addr : tail s+s.reg 3+(a-(tail s+s.reg 1)) = s.reg 3+(a-s.reg 1) := by bv_omega
  rw [addr]
  by_cases last : (a-(tail s+s.reg 1)).toNat < 64
  · have all : (a-s.reg 1).toNat < (s.reg 0).toNat := by omega
    simp only [last,all,↓reduceIte]
  · by_cases first : (a-s.reg 1).toNat < 64
    · have all : (a-s.reg 1).toNat < (s.reg 0).toNat := by omega
      simp only [last,first,all,↓reduceIte]
    · have outside : ¬ (a-s.reg 1).toNat < (s.reg 0).toNat := by omega
      simp only [last,first,outside,↓reduceIte]

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (lo : 64 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 128)
    (image : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base+361)
    (code : Separate base s) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (output base s,es) ∧
      (∀ a, (output base s).mem a = if (a-s.reg 1).toNat < (s.reg 0).toNat then
        s.mem (s.reg 3+(a-s.reg 1)) else s.mem a) ∧
      ∀ e ∈ es, Access s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,es,ran,trace⟩ := pair base s u image pc code hi
  exact ⟨n,es,ran,memory_spec s lo hi,trace⟩

#print axioms result
#print axioms memory_spec
#print axioms prepare_run
#print axioms finish_run
end ProcessorCopyLarge
