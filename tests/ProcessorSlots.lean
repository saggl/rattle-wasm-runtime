-- SPDX-License-Identifier: Apache-2.0
-- add_slots paths: existing capacity, resize-call setup and resize continuation.
-- The allocator body and overflow paths remain outside these proofs.
import ProcessorRun
open Isa Isa.Core Isa.X86
open ProcessorRun (move compareState RunWith retState)
namespace ProcessorSlots
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option Elab.async false
-- INPUTS

def env (base : W) : Env := (ProcessorRun.codeEnv bs base).seenBy Observer.standard
private theorem decoded_at (base : W) (offset len : Nat) (i : Instr)
    (small : offset < 2^64) (dec : decode (bs.drop offset) = some (i,len)) :
    (env base).code (base + BitVec.ofNat 64 offset) =
      some (i.seenBy Observer.standard, base + BitVec.ofNat 64 (offset+len)) :=
  ProcessorRun.code_at bs base Observer.standard offset len i small dec

def count (s : State) : W := s.mem.word (s.reg 7+16) 8 0
def capacity (s : State) : W := s.mem.word (s.reg 7+8) 8 0

private theorem trunc (v : W) : W.ext v 0 64 = v := by
  simp [W.ext,Nat.mod_eq_of_lt v.isLt]

def subtract (s : State) (nx : W) : State :=
  move (compareState s nx 64 (s.reg 0) (s.reg 1)) nx 0 (s.reg 0-s.reg 1)

def addMemory (s : State) (nx : W) : State :=
  let a := count s
  let b := s.reg 6
  { reg := setAll s.reg [(16, Op.eval (.carry 64) a b 0), (19,Op.eval (.ovfAdd 64) a b 0),
      (17,W.ofBool (a+b = 0)),(18,W.ext (a+b) 63 1)]
    mem := s.mem.write (s.reg 7+16) 8 [a+b]
    rip := nx }

private theorem step0 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+0) :
    step (env base) u s = some (move s (base+4) 1 (s.mem.word (s.reg 7+16) 8 0),⟨s.rip,s.reg 7+16,8,false,[s.mem.word (s.reg 7+16) 8 0]⟩) := by
  have h := decoded_at base 0 4 {mn := .s .mov,ops := [.r 1 64,.mem {base := some 7,disp := 16,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+0) = some ({mn := .s .mov,ops := [.r 1 64,.mem {base := some 7,disp := 16,size := 8}]},base+4) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 7+16).toNat % 1 == 0) && true then
    some (move s (base+4) 1 (s.mem.word (s.reg 7+16) 8 0),⟨s.rip,s.reg 7+16,8,false,[s.mem.word (s.reg 7+16) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step4 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+4) :
    step (env base) u s = some (move s (base+8) 2 (s.mem.word (s.reg 7+8) 8 0),⟨s.rip,s.reg 7+8,8,false,[s.mem.word (s.reg 7+8) 8 0]⟩) := by
  have h := decoded_at base 4 4 {mn := .s .mov,ops := [.r 2 64,.mem {base := some 7,disp := 8,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+4) = some ({mn := .s .mov,ops := [.r 2 64,.mem {base := some 7,disp := 8,size := 8}]},base+8) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 7+8).toNat % 1 == 0) && true then
    some (move s (base+8) 2 (s.mem.word (s.reg 7+8) 8 0),⟨s.rip,s.reg 7+8,8,false,[s.mem.word (s.reg 7+8) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step8 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+8) :
    step (env base) u s = some (move s (base+11) 0 (s.reg 2),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 8 3 {mn := .s .mov,ops := [.r 0 64,.r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base+8) = some ({mn := .s .mov,ops := [.r 0 64,.r 2 64]},base+11) at h
  rw [step,pc,h]
  rw [← pc]
  rfl

private theorem step11 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+11) :
    step (env base) u s = some (subtract s (base+14),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 11 3 {mn := .s .sub,ops := [.r 0 64,.r 1 64]} (by decide) (by decide +kernel)
  change (env base).code (base+11) = some ({mn := .s .sub,ops := [.r 0 64,.r 1 64]},base+14) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨setAll s.reg [(0,s.reg 0-s.reg 1),
    (16,Op.eval (.borrow 64) (s.reg 0) (s.reg 1) 0), (19,Op.eval (.ovfSub 64) (s.reg 0) (s.reg 1) 0),
    (17,W.ofBool (s.reg 0-s.reg 1 = 0)),(18,W.ext (s.reg 0-s.reg 1) 63 1)],s.mem,_⟩,
    ⟨s.rip,0,0,false,[]⟩) : Option (State × Event)) = _
  simp only [subtract,compareState,trunc,move,setAll]
  congr 3
  funext l
  by_cases h : l = 0 <;> simp [h]

private theorem step14 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+14) :
    step (env base) u s = some (compareState s (base+17) 64 (s.reg 0) (s.reg 6),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 14 3 {mn := .s .cmp,ops := [.r 0 64,.r 6 64]} (by decide) (by decide +kernel)
  change (env base).code (base+14) = some ({mn := .s .cmp,ops := [.r 0 64,.r 6 64]},base+17) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 0) (s.reg 6) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 0) (s.reg 6) 0),
    (17,W.ofBool (s.reg 0-s.reg 6 = 0)),(18,W.ext (s.reg 0-s.reg 6) 63 1)],s.mem,_⟩,
    ⟨s.rip,0,0,false,[]⟩) : Option (State × Event)) = _
  simp only [compareState,trunc]

private theorem step17 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+17) (cf : s.reg 16 = 0) :
    step (env base) u s = some ({s with rip := base+19},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 17 2 {mn := .s (.jcc .b),ops := [.rel 5]} (by decide) (by decide +kernel)
  change (env base).code (base+17) = some ({mn := .s (.jcc .b),ops := [.rel 5]},base+19) at h
  rw [step,pc,h]
  rw [← pc]
  change some ({s with rip := if s.reg 16 = 0 then base+19 else base+19+5},_) = _
  rw [cf]
  rfl

private theorem step19 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+19) :
    step (env base) u s = some (addMemory s (base+23),⟨s.rip,s.reg 7+16,8,true,[]⟩) := by
  have h := decoded_at base 19 4 {mn := .s .add,ops := [.mem {base := some 7,disp := 16,size := 8},.r 6 64]} (by decide) (by decide +kernel)
  change (env base).code (base+19) = some ({mn := .s .add,ops := [.mem {base := some 7,disp := 16,size := 8},.r 6 64]},base+23) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 7+16).toNat % 1 == 0) && true then
    some (addMemory s (base+23),⟨s.rip,s.reg 7+16,8,true,[]⟩)
    else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step23 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+23) :
    step (env base) u s = some (retState s,⟨s.rip,s.reg 4,8,false,[]⟩) := by
  have h := decoded_at base 23 1 {mn := .s .ret} (by decide) (by decide +kernel)
  change (env base).code (base+23) = some ({mn := .s .ret},base+24) at h
  exact ProcessorRun.ret _ s u _ (by simpa only [pc] using h)

def prepared (base : W) (s : State) : State :=
  let a := move s (base+4) 1 (count s)
  let b := move a (base+8) 2 (capacity a)
  let c := move b (base+11) 0 (b.reg 2)
  let d := subtract c (base+14)
  compareState d (base+17) 64 (d.reg 0) (d.reg 6)

def raw (base : W) (s : State) : State :=
  retState (addMemory {prepared base s with rip := base+19} (base+23))

def Room (s : State) : Prop :=
  (count s).toNat ≤ (capacity s).toNat ∧
  (s.reg 6).toNat ≤ (capacity s).toNat - (count s).toNat

def Access (s : State) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
    if e.isStore then e.addr = s.reg 7+16 else e.addr ∈ [s.reg 7+16,s.reg 7+8,s.reg 4])

private theorem fits (base : W) (s : State) (room : Room s) : (prepared base s).reg 16 = 0 := by
  have cb := (count s).isLt
  have kb := (capacity s).isLt
  have nb := (s.reg 6).isLt
  rcases room with ⟨le,fit⟩
  simp [prepared,subtract,compareState,move,setAll,count,capacity,Op.eval,W.ofBool]
  simp [count,capacity] at cb kb le fit
  omega

private theorem inside (base : W) (k : Nat) (small : k < 24) :
    (base+BitVec.ofNat 64 k-base).toNat < 24 := by
  have sub : base+BitVec.ofNat 64 k-base = BitVec.ofNat 64 k := by bv_omega
  simp only [sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k < 2^64)]
  exact small

private theorem runs (base : W) (s : State) (pc : s.rip = base+0) (room : Room s) :
    RunWith (fun e => Access s e ∧ (e.rip-base).toNat < 24) (env base) s (raw base s) := by
  apply RunWith.trans (RunWith.one (fun u => step0 base _ u pc)
    ⟨Or.inr ⟨rfl,List.Mem.head _⟩,by simp [pc]⟩)
  apply RunWith.trans (RunWith.one (fun u => step4 base _ u rfl)
    ⟨Or.inr ⟨rfl,List.Mem.tail _ (List.Mem.head _)⟩,inside base 4 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step8 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside base 8 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step11 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside base 11 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step14 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside base 14 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step17 base _ u rfl (fits base s room))
    ⟨Or.inl ⟨rfl,rfl⟩,inside base 17 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step19 base _ u rfl) ⟨Or.inr ⟨rfl,rfl⟩,inside base 19 (by decide)⟩)
  exact RunWith.one (fun u => step23 base _ u rfl)
    ⟨Or.inr ⟨rfl,List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩,inside base 23 (by decide)⟩

def ReturnSeparate (s : State) : Prop :=
  ∀ j < 8, 8 ≤ (s.reg 4+BitVec.ofNat 64 j-(s.reg 7+16)).toNat

def memory (s : State) : Mem := s.mem.write (s.reg 7+16) 8 [count s+s.reg 6]

private theorem return_kept (s : State) (separate : ReturnSeparate s) :
    (memory s).word (s.reg 4) 8 0 = s.mem.word (s.reg 4) 8 0 :=
  ProcessorRun.word_outside s.mem (s.reg 4) (s.reg 7+16) (count s+s.reg 6) separate

def output (s : State) : State :=
  {reg := setAll s.reg [(0,capacity s-count s),(1,count s),(2,capacity s),(4,s.reg 4+8),
      (16,Op.eval (.carry 64) (count s) (s.reg 6) 0),
      (19,Op.eval (.ovfAdd 64) (count s) (s.reg 6) 0),
      (17,W.ofBool (count s+s.reg 6 = 0)),(18,W.ext (count s+s.reg 6) 63 1)]
   mem := memory s
   rip := s.mem.word (s.reg 4) 8 0}

private theorem raw_exact (base : W) (s : State) (sep : ReturnSeparate s) : raw base s = output s := by
  have ret := return_kept s sep
  simp only [memory,count] at ret
  simp [raw,prepared,subtract,compareState,move,addMemory,retState,output,memory,count,capacity,setAll]
  constructor
  · funext l
    by_cases h0 : l = 0 <;> by_cases h1 : l = 1 <;> by_cases h2 : l = 2 <;> by_cases h4 : l = 4 <;>
      by_cases h16 : l = 16 <;> by_cases h17 : l = 17 <;> by_cases h18 : l = 18 <;> by_cases h19 : l = 19 <;>
      simp_all <;> rfl
  · simpa using ret

def CodeSeparate (base : W) (s : State) : Prop :=
  ∀ k < bs.length, 8 ≤ (base+BitVec.ofNat 64 k-(s.reg 7+16)).toNat

private theorem misses (base : W) (s : State) (sep : CodeSeparate base s) (e : Event)
    (h : Access s e) : Isa.Link.Misses (ProcessorRun.image bs) base e := by
  intro stored k hk
  rcases h with ⟨_,no⟩ | ⟨size,addr⟩
  · simp [stored] at no
  · rw [stored] at addr
    rw [size,addr]
    exact Nat.not_lt.mpr (sep k hk)

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base)
    (room : Room s) (ret : ReturnSeparate s) (code : CodeSeparate base s) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (output s,es) ∧
      ∀ e ∈ es, Access s e ∧ (e.rip-base).toNat < 24 := by
  obtain ⟨n,es,ran,safe⟩ := runs base s (by simpa using pc) room u
  refine ⟨n,es,?_,safe⟩
  rw [← raw_exact base s ret]
  exact ProcessorRun.run_loaded bs base Observer.standard n u s _ es loaded ran
    (fun e he => misses base s code e (safe e he).1)

theorem growth (s : State) (room : Room s) :
    ((output s).mem.word (s.reg 7+16) 8 0).toNat = (count s).toNat+(s.reg 6).toNat ∧
      (count s).toNat+(s.reg 6).toNat ≤ (capacity s).toNat := by
  have cap := (capacity s).isLt
  have bound : (count s).toNat+(s.reg 6).toNat ≤ (capacity s).toNat := by
    rcases room with ⟨le,fit⟩
    omega
  constructor
  · change ((s.mem.write (s.reg 7+16) 8 [count s+s.reg 6]).word (s.reg 7+16) 8 0).toNat = _
    rw [ProcessorRun.word_write,BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
  · exact bound

-- Resize continuation: the allocator itself remains outside this proof.

def store (s : State) (nx p v : W) : State :=
  {s with mem := s.mem.write p 8 [v], rip := nx}
private theorem step126 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+126) :
    step (env base) u s = some (move s (base+131) 4 (s.reg 4+40),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 126 5 {mn := .s .lea, ops := [.r 4 64,.mem {base := some 4,disp := 40}]} (by decide) (by decide +kernel)
  change (env base).code (base+126) = some ({mn := .s .lea, ops := [.r 4 64,.mem {base := some 4,disp := 40}]},base+131) at h
  rw [step,pc,h]
  rw [← pc]

  rfl
private theorem step131 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+131) :
    step (env base) u s = some (move s (base+136) 2 (s.mem.word (s.reg 4+(-8)) 8 0),⟨s.rip,s.reg 4+(-8),8,false,[s.mem.word (s.reg 4+(-8)) 8 0]⟩) := by
  have h := decoded_at base 131 5 {mn := .s .mov, ops := [.r 2 64,.mem {base := some 4,disp := -8,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+131) = some ({mn := .s .mov, ops := [.r 2 64,.mem {base := some 4,disp := -8,size := 8}]},base+136) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+(-8)).toNat % 1 == 0) && true then
    some (move s (base+136) 2 (s.mem.word (s.reg 4+(-8)) 8 0),⟨s.rip,s.reg 4+(-8),8,false,[s.mem.word (s.reg 4+(-8)) 8 0]⟩) else none : Option (State × Event)) = _
  simp only [Nat.mod_one]
  rfl
private theorem step136 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+136) :
    step (env base) u s = some (store s (base+139) (s.reg 2) (s.reg 0),⟨s.rip,s.reg 2,8,true,[]⟩) := by
  have h := decoded_at base 136 3 {mn := .s .mov, ops := [.mem {base := some 2,size := 8},.r 0 64]} (by decide) (by decide +kernel)
  change (env base).code (base+136) = some ({mn := .s .mov, ops := [.mem {base := some 2,size := 8},.r 0 64]},base+139) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 2+0).toNat % 1 == 0) && true then
    some (store s (base+139) (s.reg 2+0) (s.reg 0),⟨s.rip,s.reg 2+0,8,true,[]⟩) else none : Option (State × Event)) = _
  have z : s.reg 2+0 = s.reg 2 := by bv_omega
  simp only [z,Nat.mod_one]
  rfl
private theorem step139 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+139) :
    step (env base) u s = some (move s (base+144) 0 (s.mem.word (s.reg 4+(-24)) 8 0),⟨s.rip,s.reg 4+(-24),8,false,[s.mem.word (s.reg 4+(-24)) 8 0]⟩) := by
  have h := decoded_at base 139 5 {mn := .s .mov, ops := [.r 0 64,.mem {base := some 4,disp := -24,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+139) = some ({mn := .s .mov, ops := [.r 0 64,.mem {base := some 4,disp := -24,size := 8}]},base+144) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+(-24)).toNat % 1 == 0) && true then
    some (move s (base+144) 0 (s.mem.word (s.reg 4+(-24)) 8 0),⟨s.rip,s.reg 4+(-24),8,false,[s.mem.word (s.reg 4+(-24)) 8 0]⟩) else none : Option (State × Event)) = _
  simp only [Nat.mod_one]
  rfl
private theorem step144 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+144) :
    step (env base) u s = some (store s (base+148) (s.reg 2+8) (s.reg 0),⟨s.rip,s.reg 2+8,8,true,[]⟩) := by
  have h := decoded_at base 144 4 {mn := .s .mov, ops := [.mem {base := some 2,disp := 8,size := 8},.r 0 64]} (by decide) (by decide +kernel)
  change (env base).code (base+144) = some ({mn := .s .mov, ops := [.mem {base := some 2,disp := 8,size := 8},.r 0 64]},base+148) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 2+8).toNat % 1 == 0) && true then
    some (store s (base+148) (s.reg 2+8) (s.reg 0),⟨s.rip,s.reg 2+8,8,true,[]⟩) else none : Option (State × Event)) = _
  simp only [Nat.mod_one]
  rfl
private theorem step148 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+148) :
    step (env base) u s = some (move s (base+153) 6 (s.mem.word (s.reg 4+(-16)) 8 0),⟨s.rip,s.reg 4+(-16),8,false,[s.mem.word (s.reg 4+(-16)) 8 0]⟩) := by
  have h := decoded_at base 148 5 {mn := .s .mov, ops := [.r 6 64,.mem {base := some 4,disp := -16,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+148) = some ({mn := .s .mov, ops := [.r 6 64,.mem {base := some 4,disp := -16,size := 8}]},base+153) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4+(-16)).toNat % 1 == 0) && true then
    some (move s (base+153) 6 (s.mem.word (s.reg 4+(-16)) 8 0),⟨s.rip,s.reg 4+(-16),8,false,[s.mem.word (s.reg 4+(-16)) 8 0]⟩) else none : Option (State × Event)) = _
  simp only [Nat.mod_one]
  rfl
private theorem step153 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+153) :
    step (env base) u s = some (move s (base+156) 7 (s.reg 2),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 153 3 {mn := .s .mov, ops := [.r 7 64,.r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base+153) = some ({mn := .s .mov, ops := [.r 7 64,.r 2 64]},base+156) at h
  rw [step,pc,h]
  rw [← pc]

  rfl
private theorem step156 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+156) :
    step (env base) u s = some ({s with rip := base+19},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 156 5 {mn := .s .jmp, ops := [.rel (-142)]} (by decide) (by decide +kernel)
  change (env base).code (base+156) = some ({mn := .s .jmp, ops := [.rel (-142)]},base+161) at h
  rw [step,pc,h]
  rw [← pc]
  change (some (⟨s.reg,s.mem,base+161+(-142)⟩,⟨s.rip,0,0,false,[]⟩) : Option (State × Event)) = _
  simp only [BitVec.add_assoc]
  rfl


def descriptor (s : State) : W := s.mem.word (s.reg 4+32) 8 0
def requested (s : State) : W := s.mem.word (s.reg 4+24) 8 0
def resizedCapacity (s : State) : W := s.mem.word (s.reg 4+16) 8 0
def originalCount (s : State) : W := s.mem.word (descriptor s+16) 8 0

def resumePrepared (base : W) (s : State) : State :=
  let a := move s (base+131) 4 (s.reg 4+40)
  let b := move a (base+136) 2 (a.mem.word (a.reg 4+(-8)) 8 0)
  let c := store b (base+139) (b.reg 2) (b.reg 0)
  let d := move c (base+144) 0 (c.mem.word (c.reg 4+(-24)) 8 0)
  let e := store d (base+148) (d.reg 2+8) (d.reg 0)
  let f := move e (base+153) 6 (e.mem.word (e.reg 4+(-16)) 8 0)
  move f (base+156) 7 (f.reg 2)

def resumeRaw (base : W) (s : State) : State :=
  retState (addMemory {resumePrepared base s with rip := base+19} (base+23))

def ResumeAccess (s : State) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
    e.addr ∈ if e.isStore then [descriptor s,descriptor s+8,descriptor s+16]
      else [s.reg 4+32,s.reg 4+16,s.reg 4+24,descriptor s+16,s.reg 4+40])

def ResumePC (base : W) (e : Event) : Prop :=
  (e.rip-base).toNat ∈ [126,131,136,139,144,148,153,156,19,23]
private theorem resumeInside (base : W) (k : Nat) (hk : k ∈ [126,131,136,139,144,148,153,156,19,23]) :
    (base+BitVec.ofNat 64 k-base).toNat ∈ [126,131,136,139,144,148,153,156,19,23] := by
  have sub : base+BitVec.ofNat 64 k-base = BitVec.ofNat 64 k := by bv_omega
  have bound : k < 2^64 := by simp at hk; omega
  simpa only [sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
private theorem resumeRuns (base : W) (s : State) (pc : s.rip = base+126) :
    RunWith (fun e => ResumeAccess s e ∧ ResumePC base e) (env base) s (resumeRaw base s) := by
  have n8 : s.reg 4+40+(-8) = s.reg 4+32 := by bv_omega
  have n24 : s.reg 4+40+(-24) = s.reg 4+16 := by bv_omega
  have n16 : s.reg 4+40+(-16) = s.reg 4+24 := by bv_omega
  apply RunWith.trans (RunWith.one (fun u => step126 base _ u pc)
    ⟨Or.inl ⟨rfl,rfl⟩,by change (s.rip-base).toNat ∈ _; rw [pc]; exact resumeInside base 126 (by simp)⟩)
  apply RunWith.trans (RunWith.one (fun u => step131 base _ u rfl) ⟨by
    apply Or.inr; refine ⟨rfl,?_⟩
    change s.reg 4+40+(-8) ∈ _
    rw [n8]
    exact List.Mem.head _,resumeInside base 131 (by simp)⟩)
  apply RunWith.trans (RunWith.one (fun u => step136 base _ u rfl) ⟨by
    apply Or.inr; refine ⟨rfl,?_⟩
    change s.mem.word (s.reg 4+40+(-8)) 8 0 ∈ _
    rw [n8]
    exact List.Mem.head _,resumeInside base 136 (by simp)⟩)
  apply RunWith.trans (RunWith.one (fun u => step139 base _ u rfl) ⟨by
    apply Or.inr; refine ⟨rfl,?_⟩
    change s.reg 4+40+(-24) ∈ _
    rw [n24]
    exact List.Mem.tail _ (List.Mem.head _),resumeInside base 139 (by simp)⟩)
  apply RunWith.trans (RunWith.one (fun u => step144 base _ u rfl) ⟨by
    apply Or.inr; refine ⟨rfl,?_⟩
    change s.mem.word (s.reg 4+40+(-8)) 8 0+8 ∈ _
    rw [n8]
    exact List.Mem.tail _ (List.Mem.head _),resumeInside base 144 (by simp)⟩)
  apply RunWith.trans (RunWith.one (fun u => step148 base _ u rfl) ⟨by
    apply Or.inr; refine ⟨rfl,?_⟩
    change s.reg 4+40+(-16) ∈ _
    rw [n16]
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),resumeInside base 148 (by simp)⟩)
  apply RunWith.trans (RunWith.one (fun u => step153 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,resumeInside base 153 (by simp)⟩)
  apply RunWith.trans (RunWith.one (fun u => step156 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,resumeInside base 156 (by simp)⟩)
  apply RunWith.trans (RunWith.one (fun u => step19 base _ u rfl) ⟨by
    apply Or.inr; refine ⟨rfl,?_⟩
    change s.mem.word (s.reg 4+40+(-8)) 8 0+16 ∈ _
    rw [n8]
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),resumeInside base 19 (by simp)⟩)
  exact RunWith.one (fun u => step23 base _ u rfl)
    ⟨Or.inr ⟨rfl,List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))⟩,
      resumeInside base 23 (by simp)⟩

-- Each condition protects a read that follows a descriptor write.
def ResumeSeparate (s : State) : Prop :=
  (∀ j < 8, 8 ≤ (s.reg 4+16+BitVec.ofNat 64 j-descriptor s).toNat) ∧
  (∀ a ∈ [descriptor s,descriptor s+8], ∀ j < 8,
    8 ≤ (s.reg 4+24+BitVec.ofNat 64 j-a).toNat) ∧
  (∀ a ∈ [descriptor s,descriptor s+8,descriptor s+16], ∀ j < 8,
    8 ≤ (s.reg 4+40+BitVec.ofNat 64 j-a).toNat)

private theorem count_kept (m : Mem) (d v : W) (off : Nat) (hoff : off = 0 ∨ off = 8) :
    (m.write (d+BitVec.ofNat 64 off) 8 [v]).word (d+16) 8 0 = m.word (d+16) 8 0 := by
  apply ProcessorRun.word_outside
  intro j hj
  have sub : d+16+BitVec.ofNat 64 j-(d+BitVec.ofNat 64 off) =
      BitVec.ofNat 64 (16+j)-BitVec.ofNat 64 off := by
    simp only [BitVec.ofNat_add]
    bv_omega
  rw [sub,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

def resizeMemory (s : State) : Mem :=
  (s.mem.write (descriptor s) 8 [s.reg 0]).write (descriptor s+8) 8 [resizedCapacity s]

def resumeMemory (s : State) : Mem :=
  (resizeMemory s).write (descriptor s+16) 8 [originalCount s+requested s]

def resumeOutput (s : State) : State :=
  {reg := setAll s.reg [(0,resizedCapacity s),(2,descriptor s),(4,s.reg 4+48),
      (6,requested s),(7,descriptor s),
      (16,Op.eval (.carry 64) (originalCount s) (requested s) 0),
      (19,Op.eval (.ovfAdd 64) (originalCount s) (requested s) 0),
      (17,W.ofBool (originalCount s+requested s = 0)),
      (18,W.ext (originalCount s+requested s) 63 1)]
   mem := resumeMemory s
   rip := s.mem.word (s.reg 4+40) 8 0}
private theorem prepared_exact (base : W) (s : State) (sep : ResumeSeparate s) :
    resumePrepared base s =
      {reg := setAll s.reg [(0,resizedCapacity s),(2,descriptor s),(4,s.reg 4+40),
        (6,requested s),(7,descriptor s)],mem := resizeMemory s,rip := base+156} := by
  have h16 := ProcessorRun.word_outside s.mem (s.reg 4+16) (descriptor s) (s.reg 0) sep.1
  have h24 (m : Mem) (a : W) (ha : a ∈ [descriptor s,descriptor s+8]) (v : W) :=
    ProcessorRun.word_outside m (s.reg 4+24) a v (sep.2.1 a ha)
  have norm (sp : W) : sp+40+(-8) = sp+32 ∧ sp+40+(-24) = sp+16 ∧ sp+40+(-16) = sp+24 := by bv_omega
  simp only [resumePrepared,move,store,Nat.reduceEqDiff,↓reduceIte]
  rw [(norm (s.reg 4)).1,(norm (s.reg 4)).2.1,(norm (s.reg 4)).2.2]
  have h24a := h24 (s.mem.write (descriptor s) 8 [s.reg 0]) (descriptor s+8) (by simp) (resizedCapacity s)
  have h24b := h24 s.mem (descriptor s) (by simp) (s.reg 0)
  simp only [descriptor,resizedCapacity] at h16 h24a h24b
  rw [h16,h24a,h24b]
  congr 1
  funext l
  simp only [setAll,resizedCapacity,requested,descriptor]
  by_cases h0 : l = 0 <;> by_cases h2 : l = 2 <;> by_cases h4 : l = 4 <;>
    by_cases h6 : l = 6 <;> by_cases h7 : l = 7 <;> simp_all
private theorem resume_exact (base : W) (s : State) (sep : ResumeSeparate s) :
    resumeRaw base s = resumeOutput s := by
  have hc : (resizeMemory s).word (descriptor s+16) 8 0 = originalCount s := by
    calc
      _ = (s.mem.write (descriptor s) 8 [s.reg 0]).word (descriptor s+16) 8 0 :=
        count_kept _ (descriptor s) _ 8 (by simp)
      _ = originalCount s := by
        have h := count_kept s.mem (descriptor s) (s.reg 0) 0 (by simp)
        simpa [originalCount] using h
  have hr : (resumeMemory s).word (s.reg 4+40) 8 0 = s.mem.word (s.reg 4+40) 8 0 := by
    unfold resumeMemory resizeMemory
    rw [ProcessorRun.word_outside _ _ _ _ (sep.2.2 _ (by simp)),
      ProcessorRun.word_outside _ _ _ _ (sep.2.2 _ (by simp)),
      ProcessorRun.word_outside _ _ _ _ (sep.2.2 _ (by simp))]
  unfold resumeRaw
  rw [prepared_exact base s sep]
  simp only [retState,addMemory,count,setAll,Nat.reduceEqDiff,↓reduceIte]
  rw [hc]
  change ({reg := _,mem := resumeMemory s,rip := (resumeMemory s).word (s.reg 4+40) 8 0} : State) = _
  rw [hr]
  unfold resumeOutput
  congr 1
  funext l
  simp only [setAll]
  by_cases h0 : l = 0 <;> by_cases h2 : l = 2 <;> by_cases h4 : l = 4 <;>
    by_cases h6 : l = 6 <;> by_cases h7 : l = 7 <;>
    by_cases h16 : l = 16 <;> by_cases h17 : l = 17 <;> by_cases h18 : l = 18 <;> by_cases h19 : l = 19 <;>
    simp_all [BitVec.add_assoc]

def ResumeCodeSeparate (base : W) (s : State) : Prop :=
  ∀ a ∈ [descriptor s,descriptor s+8,descriptor s+16], ∀ k < bs.length,
    8 ≤ (base+BitVec.ofNat 64 k-a).toNat
private theorem resumeMisses (base : W) (s : State) (sep : ResumeCodeSeparate base s) (e : Event)
    (h : ResumeAccess s e) : Isa.Link.Misses (ProcessorRun.image bs) base e := by
  intro stored k hk
  rcases h with ⟨_,no⟩ | ⟨size,addr⟩
  · simp [stored] at no
  · rw [stored] at addr
    rw [size]
    exact Nat.not_lt.mpr (sep e.addr addr k hk)

-- Starts at the resize call's return PC, without assuming the callee returned.
theorem resumes (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base+126)
    (separate : ResumeSeparate s) (code : ResumeCodeSeparate base s) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (resumeOutput s,es) ∧
      ∀ e ∈ es, ResumeAccess s e ∧ ResumePC base e := by
  obtain ⟨n,es,ran,safe⟩ := resumeRuns base s pc u
  refine ⟨n,es,?_,safe⟩
  rw [← resume_exact base s separate]
  exact ProcessorRun.run_loaded bs base Observer.standard n u s _ es loaded ran
    (fun e he => resumeMisses base s code e (safe e he).1)

def ResumeRoom (s : State) : Prop :=
  (originalCount s).toNat ≤ (resizedCapacity s).toNat ∧
  (requested s).toNat ≤ (resizedCapacity s).toNat-(originalCount s).toNat

theorem resumed_growth (s : State) (room : ResumeRoom s) :
    ((resumeOutput s).mem.word (descriptor s+16) 8 0).toNat =
      (originalCount s).toNat+(requested s).toNat ∧
      (originalCount s).toNat+(requested s).toNat ≤ (resizedCapacity s).toNat := by
  have cap := (resizedCapacity s).isLt
  have bound : (originalCount s).toNat+(requested s).toNat ≤ (resizedCapacity s).toNat := by
    rcases room with ⟨le,fit⟩
    omega
  constructor
  · change (((resizeMemory s).write (descriptor s+16) 8 [originalCount s+requested s]).word
      (descriptor s+16) 8 0).toNat = _
    rw [ProcessorRun.word_write,BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
  · exact bound

-- Resize-call setup, including capacity growth and the empty-vector specialization.
def addRegister (s : State) (nx : W) (dst : Loc) (a b : W) : State :=
  {s with reg := setAll s.reg [(dst,a+b),(16,Op.eval (.carry 64) a b 0),
    (19,Op.eval (.ovfAdd 64) a b 0),(17,W.ofBool (a+b = 0)),(18,W.ext (a+b) 63 1)],rip := nx}
def cmovBelow (s : State) (nx : W) (dst src : Loc) : State :=
  move s nx dst (if s.reg 16 = 0 then s.reg dst else s.reg src)
def resizeCalled (s : State) (base : W) : State :=
  {reg := setAll s.reg [(4,s.reg 4-8)],mem := s.mem.write (s.reg 4-8) 8 [base+126],rip := base+(-21808)}

private theorem step24 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+24) :
    step (env base) u s = some (move s (base+29) 4 (s.reg 4+(-40)),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 24 5 {mn := .s .lea, ops := [.r 4 64,.mem {base := some 4,disp := -40}]} (by decide) (by decide +kernel)
  change (env base).code (base+24) = some ({mn := .s .lea, ops := [.r 4 64,.mem {base := some 4,disp := -40}]},base+29) at h
  rw [step,pc,h]
  rw [← pc]

  rfl

private theorem step29 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+29) :
    step (env base) u s = some (addRegister s (base+32) 1 (s.reg 1) (s.reg 6),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 29 3 {mn := .s .add, ops := [.r 1 64,.r 6 64]} (by decide) (by decide +kernel)
  change (env base).code (base+29) = some ({mn := .s .add, ops := [.r 1 64,.r 6 64]},base+32) at h
  rw [step,pc,h]
  rw [← pc]

  rfl

private theorem step34 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+34) :
    step (env base) u s = some (store s (base+39) (s.reg 4+24) (s.reg 6),⟨s.rip,s.reg 4+24,8,true,[]⟩) := by
  have h := decoded_at base 34 5 {mn := .s .mov, ops := [.mem {base := some 4,disp := 24,size := 8},.r 6 64]} (by decide) (by decide +kernel)
  change (env base).code (base+34) = some ({mn := .s .mov, ops := [.mem {base := some 4,disp := 24,size := 8},.r 6 64]},base+39) at h
  rw [step,pc,h]
  rw [← pc]

  change (if ((s.reg 4+24).toNat % 1 == 0) && true then
    some (store s (base+39) (s.reg 4+24) (s.reg 6),⟨s.rip,s.reg 4+24,8,true,[]⟩) else none : Option (State × Event)) = _
  simp only [Nat.mod_one]
  rfl

private theorem step39 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+39) :
    step (env base) u s = some (store s (base+44) (s.reg 4+32) (s.reg 7),⟨s.rip,s.reg 4+32,8,true,[]⟩) := by
  have h := decoded_at base 39 5 {mn := .s .mov, ops := [.mem {base := some 4,disp := 32,size := 8},.r 7 64]} (by decide) (by decide +kernel)
  change (env base).code (base+39) = some ({mn := .s .mov, ops := [.mem {base := some 4,disp := 32,size := 8},.r 7 64]},base+44) at h
  rw [step,pc,h]
  rw [← pc]

  change (if ((s.reg 4+32).toNat % 1 == 0) && true then
    some (store s (base+44) (s.reg 4+32) (s.reg 7),⟨s.rip,s.reg 4+32,8,true,[]⟩) else none : Option (State × Event)) = _
  simp only [Nat.mod_one]
  rfl

private theorem step44 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+44) :
    step (env base) u s = some (move s (base+48) 0 (s.reg 2+s.reg 2),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 44 4 {mn := .s .lea, ops := [.r 0 64,.mem {base := some 2,index := some (2,1)}]} (by decide) (by decide +kernel)
  change (env base).code (base+44) = some ({mn := .s .lea, ops := [.r 0 64,.mem {base := some 2,index := some (2,1)}]},base+48) at h
  rw [step,pc,h]
  rw [← pc]

  change some (move s (base+48) 0 (s.reg 2+(s.reg 2+0)),_) = _
  have h : s.reg 2+(s.reg 2+0) = s.reg 2+s.reg 2 := by bv_omega
  rw [h]
  rfl

private theorem step48 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+48) :
    step (env base) u s = some (compareState s (base+51) 64 (s.reg 0) (s.reg 2),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 48 3 {mn := .s .cmp, ops := [.r 0 64,.r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base+48) = some ({mn := .s .cmp, ops := [.r 0 64,.r 2 64]},base+51) at h
  rw [step,pc,h]
  rw [← pc]

  change (some (⟨setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 0) (s.reg 2) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 0) (s.reg 2) 0), (17,W.ofBool ((s.reg 0)-(s.reg 2) = 0)),
    (18,W.ext ((s.reg 0)-(s.reg 2)) 63 1)],s.mem,_⟩,⟨s.rip,0,0,false,[]⟩) : Option (State × Event)) = _
  simp only [compareState,trunc]

private theorem step51 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+51) :
    step (env base) u s = some (move s (base+58) 8 (-1),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 51 7 {mn := .s .mov, ops := [.r 8 64,.imm (-1)]} (by decide) (by decide +kernel)
  change (env base).code (base+51) = some ({mn := .s .mov, ops := [.r 8 64,.imm (-1)]},base+58) at h
  rw [step,pc,h]
  rw [← pc]

  rfl

private theorem step58 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+58) :
    step (env base) u s = some (cmovBelow s (base+62) 0 8,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 58 4 {mn := .s ( .cmov .b ), ops := [.r 0 64,.r 8 64]} (by decide) (by decide +kernel)
  change (env base).code (base+58) = some ({mn := .s ( .cmov .b ), ops := [.r 0 64,.r 8 64]},base+62) at h
  rw [step,pc,h]
  rw [← pc]

  rfl

private theorem step62 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+62) :
    step (env base) u s = some (move s (base+65) 8 (s.reg 1),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 62 3 {mn := .s .mov, ops := [.r 8 64,.r 1 64]} (by decide) (by decide +kernel)
  change (env base).code (base+62) = some ({mn := .s .mov, ops := [.r 8 64,.r 1 64]},base+65) at h
  rw [step,pc,h]
  rw [← pc]

  rfl

private theorem step65 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+65) :
    step (env base) u s = some (compareState s (base+68) 64 (s.reg 1) (s.reg 0),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 65 3 {mn := .s .cmp, ops := [.r 1 64,.r 0 64]} (by decide) (by decide +kernel)
  change (env base).code (base+65) = some ({mn := .s .cmp, ops := [.r 1 64,.r 0 64]},base+68) at h
  rw [step,pc,h]
  rw [← pc]

  change (some (⟨setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 1) (s.reg 0) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 1) (s.reg 0) 0), (17,W.ofBool ((s.reg 1)-(s.reg 0) = 0)),
    (18,W.ext ((s.reg 1)-(s.reg 0)) 63 1)],s.mem,_⟩,⟨s.rip,0,0,false,[]⟩) : Option (State × Event)) = _
  simp only [compareState,trunc]

private theorem step68 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+68) :
    step (env base) u s = some (cmovBelow s (base+72) 8 0,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 68 4 {mn := .s ( .cmov .b ), ops := [.r 8 64,.r 0 64]} (by decide) (by decide +kernel)
  change (env base).code (base+68) = some ({mn := .s ( .cmov .b ), ops := [.r 8 64,.r 0 64]},base+72) at h
  rw [step,pc,h]
  rw [← pc]

  rfl

private theorem step72 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+72) :
    step (env base) u s = some (compareState s (base+76) 64 (s.reg 8) 4,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 72 4 {mn := .s .cmp, ops := [.r 8 64,.imm 4]} (by decide) (by decide +kernel)
  change (env base).code (base+72) = some ({mn := .s .cmp, ops := [.r 8 64,.imm 4]},base+76) at h
  rw [step,pc,h]
  rw [← pc]

  change (some (⟨setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 8) (4) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 8) (4) 0), (17,W.ofBool ((s.reg 8)-(4) = 0)),
    (18,W.ext ((s.reg 8)-(4)) 63 1)],s.mem,_⟩,⟨s.rip,0,0,false,[]⟩) : Option (State × Event)) = _
  simp only [compareState,trunc]

private theorem step76 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+76) :
    step (env base) u s = some (move s (base+81) 0 4,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 76 5 {mn := .s .mov, ops := [.r 0 32,.imm 4]} (by decide) (by decide +kernel)
  change (env base).code (base+76) = some ({mn := .s .mov, ops := [.r 0 32,.imm 4]},base+81) at h
  rw [step,pc,h]
  rw [← pc]

  rfl

private theorem step81 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+81) :
    step (env base) u s = some (cmovBelow s (base+85) 8 0,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 81 4 {mn := .s ( .cmov .b ), ops := [.r 8 64,.r 0 64]} (by decide) (by decide +kernel)
  change (env base).code (base+81) = some ({mn := .s ( .cmov .b ), ops := [.r 8 64,.r 0 64]},base+85) at h
  rw [step,pc,h]
  rw [← pc]

  rfl

private theorem step85 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+85) :
    step (env base) u s = some (store s (base+90) (s.reg 4+16) (s.reg 8),⟨s.rip,s.reg 4+16,8,true,[]⟩) := by
  have h := decoded_at base 85 5 {mn := .s .mov, ops := [.mem {base := some 4,disp := 16,size := 8},.r 8 64]} (by decide) (by decide +kernel)
  change (env base).code (base+85) = some ({mn := .s .mov, ops := [.mem {base := some 4,disp := 16,size := 8},.r 8 64]},base+90) at h
  rw [step,pc,h]
  rw [← pc]

  change (if ((s.reg 4+16).toNat % 1 == 0) && true then
    some (store s (base+90) (s.reg 4+16) (s.reg 8),⟨s.rip,s.reg 4+16,8,true,[]⟩) else none : Option (State × Event)) = _
  simp only [Nat.mod_one]
  rfl

private theorem step90 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+90) :
    step (env base) u s = some (move s (base+93) 6 (s.mem.word (s.reg 7+0) 8 0),⟨s.rip,s.reg 7+0,8,false,[s.mem.word (s.reg 7+0) 8 0]⟩) := by
  have h := decoded_at base 90 3 {mn := .s .mov, ops := [.r 6 64,.mem {base := some 7,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+90) = some ({mn := .s .mov, ops := [.r 6 64,.mem {base := some 7,size := 8}]},base+93) at h
  rw [step,pc,h]
  rw [← pc]

  change (if ((s.reg 7+0).toNat % 1 == 0) && true then
    some (move s (base+93) 6 (s.mem.word (s.reg 7+0) 8 0),⟨s.rip,s.reg 7+0,8,false,[s.mem.word (s.reg 7+0) 8 0]⟩) else none : Option (State × Event)) = _
  simp only [Nat.mod_one]
  rfl

private theorem step93 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+93) :
    step (env base) u s = some (move s (base+97) 7 (s.reg 4+0),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 93 4 {mn := .s .lea, ops := [.r 7 64,.mem {base := some 4}]} (by decide) (by decide +kernel)
  change (env base).code (base+93) = some ({mn := .s .lea, ops := [.r 7 64,.mem {base := some 4}]},base+97) at h
  rw [step,pc,h]
  rw [← pc]

  rfl

private theorem step97 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+97) :
    step (env base) u s = some (move s (base+100) 1 (s.reg 8),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 97 3 {mn := .s .mov, ops := [.r 1 64,.r 8 64]} (by decide) (by decide +kernel)
  change (env base).code (base+97) = some ({mn := .s .mov, ops := [.r 1 64,.r 8 64]},base+100) at h
  rw [step,pc,h]
  rw [← pc]

  rfl

private theorem step100 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+100) :
    step (env base) u s = some (move s (base+106) 8 8,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 100 6 {mn := .s .mov, ops := [.r 8 32,.imm 8]} (by decide) (by decide +kernel)
  change (env base).code (base+100) = some ({mn := .s .mov, ops := [.r 8 32,.imm 8]},base+106) at h
  rw [step,pc,h]
  rw [← pc]

  rfl

private theorem step106 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+106) :
    step (env base) u s = some (move s (base+112) 9 8,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 106 6 {mn := .s .mov, ops := [.r 9 32,.imm 8]} (by decide) (by decide +kernel)
  change (env base).code (base+106) = some ({mn := .s .mov, ops := [.r 9 32,.imm 8]},base+112) at h
  rw [step,pc,h]
  rw [← pc]

  rfl

private theorem step112 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+112) :
    step (env base) u s = some (compareState s (base+115) 64 (s.reg 4) (s.reg 15),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 112 3 {mn := .s .cmp, ops := [.r 4 64,.r 15 64]} (by decide) (by decide +kernel)
  change (env base).code (base+112) = some ({mn := .s .cmp, ops := [.r 4 64,.r 15 64]},base+115) at h
  rw [step,pc,h]
  rw [← pc]

  change (some (⟨setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 4) (s.reg 15) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 4) (s.reg 15) 0), (17,W.ofBool ((s.reg 4)-(s.reg 15) = 0)),
    (18,W.ext ((s.reg 4)-(s.reg 15)) 63 1)],s.mem,_⟩,⟨s.rip,0,0,false,[]⟩) : Option (State × Event)) = _
  simp only [compareState,trunc]

private theorem step17_taken (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+17) (cf : s.reg 16 ≠ 0) :
    step (env base) u s = some ({s with rip := base+24},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 17 2 {mn := .s (.jcc .b),ops := [.rel 5]} (by decide) (by decide +kernel)
  change (env base).code (base+17) = some ({mn := .s (.jcc .b),ops := [.rel 5]},base+19) at h
  rw [step,pc,h]
  rw [← pc]
  change some ({s with rip := if s.reg 16 = 0 then base+19 else base+19+5},_) = _
  rw [ite_eq_right cf]
  congr 2
  simp only [BitVec.add_assoc]
  rfl

private theorem step32 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+32) (cf : s.reg 16 = 0) :
    step (env base) u s = some ({s with rip := base+34},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 32 2 {mn := .s (.jcc .b),ops := [.rel 127]} (by decide) (by decide +kernel)
  change (env base).code (base+32) = some ({mn := .s (.jcc .b),ops := [.rel 127]},base+34) at h
  rw [step,pc,h]
  rw [← pc]
  change some ({s with rip := if s.reg 16 = 0 then base+34 else base+34+127},_) = _
  rw [cf]
  rfl

private theorem step115 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+115)
    (cc : s.reg 18 ^^^ s.reg 19 = 0) :
    step (env base) u s = some ({s with rip := base+121},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 115 6 {mn := .s (.jcc .l),ops := [.rel 189863]} (by decide) (by decide +kernel)
  change (env base).code (base+115) = some ({mn := .s (.jcc .l),ops := [.rel 189863]},base+121) at h
  rw [step,pc,h]
  rw [← pc]
  change some ({s with rip := if s.reg 18 ^^^ s.reg 19 = 0 then base+121 else base+121+189863},_) = _
  rw [cc]
  rfl

private theorem step121 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+121) :
    step (env base) u s = some (resizeCalled s base,⟨s.rip,s.reg 4-8,8,true,[]⟩) := by
  have h := decoded_at base 121 5 {mn := .s .call,ops := [.rel (-21934)]} (by decide) (by decide +kernel)
  change (env base).code (base+121) = some ({mn := .s .call,ops := [.rel (-21934)]},base+126) at h
  rw [step,pc,h]
  rw [← pc]
  change (if ((s.reg 4-8).toNat % 1 == 0) && true then
    some (⟨setAll s.reg [(4,s.reg 4-8)],s.mem.write (s.reg 4-8) 8 [base+126],base+126+(-21934)⟩,
      ⟨s.rip,s.reg 4-8,8,true,[]⟩) else none : Option (State × Event)) = _
  simp only [Nat.mod_one]
  change (some (⟨setAll s.reg [(4,s.reg 4-8)],s.mem.write (s.reg 4-8) 8 [base+126],base+126+(-21934)⟩,⟨s.rip,s.reg 4-8,8,true,[]⟩) : Option (State × Event)) = _
  simp only [BitVec.add_assoc]
  rfl

def Empty (s : State) : Prop := count s = 0 ∧ capacity s = 0

def entryCount (base : W) (s : State) : State :=
  let a := move {prepared base s with rip := base+24} (base+29) 4 (s.reg 4+(-40))
  {addRegister a (base+32) 1 (a.reg 1) (a.reg 6) with rip := base+34}

def entryCapacity (base : W) (s : State) : State :=
  let a := entryCount base s
  let b := store a (base+39) (a.reg 4+24) (a.reg 6)
  let c := store b (base+44) (b.reg 4+32) (b.reg 7)
  let d := move c (base+48) 0 (c.reg 2+c.reg 2)
  let e := compareState d (base+51) 64 (d.reg 0) (d.reg 2)
  let f := move e (base+58) 8 (-1)
  let g := cmovBelow f (base+62) 0 8
  let h := move g (base+65) 8 (g.reg 1)
  let i := compareState h (base+68) 64 (h.reg 1) (h.reg 0)
  let j := cmovBelow i (base+72) 8 0
  let k := compareState j (base+76) 64 (j.reg 8) 4
  let l := move k (base+81) 0 4
  cmovBelow l (base+85) 8 0

def entryChecked (base : W) (s : State) : State :=
  let a := entryCapacity base s
  let b := store a (base+90) (a.reg 4+16) (a.reg 8)
  let c := move b (base+93) 6 (b.mem.word (b.reg 7+0) 8 0)
  let d := move c (base+97) 7 (c.reg 4+0)
  let e := move d (base+100) 1 (d.reg 8)
  let f := move e (base+106) 8 8
  let g := move f (base+112) 9 8
  compareState g (base+115) 64 (g.reg 4) (g.reg 15)

def entryRaw (base : W) (s : State) : State :=
  resizeCalled {entryChecked base s with rip := base+121} base

def wanted (s : State) : W := if (s.reg 6).toNat < 4 then 4 else s.reg 6


def doubled (s : State) : W :=
  if (capacity s+capacity s).toNat < (capacity s).toNat then -1 else capacity s+capacity s

def demanded (s : State) : W := count s+s.reg 6

def growing (s : State) : W :=
  if (demanded s).toNat < (doubled s).toNat then doubled s else demanded s

def growthWanted (s : State) : W := if (growing s).toNat < 4 then 4 else growing s

private theorem doubled_size (s : State) :
    (doubled s).toNat = min (2^64-1) (2*(capacity s).toNat) := by
  have bound := (capacity s).isLt
  unfold doubled
  rw [BitVec.toNat_add]
  split
  · rename_i h
    have big : 2^64 ≤ 2*(capacity s).toNat := by omega
    rw [Nat.min_eq_left (by omega)]
    decide
  · rename_i h
    have small : 2*(capacity s).toNat < 2^64 := by omega
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega),Nat.min_eq_right (by omega)]
    omega

private theorem growing_size (s : State) :
    (growing s).toNat = max (demanded s).toNat (doubled s).toNat := by
  unfold growing
  split
  · rename_i h
    rw [Nat.max_eq_right (by omega)]
  · rename_i h
    rw [Nat.max_eq_left (by omega)]

theorem growth_wanted_size (s : State)
    (room : (count s).toNat+(s.reg 6).toNat < 2^64) :
    (growthWanted s).toNat =
      max 4 (max ((count s).toNat+(s.reg 6).toNat) (min (2^64-1) (2*(capacity s).toNat))) := by
  have required : (demanded s).toNat = (count s).toNat+(s.reg 6).toNat := by
    exact Nat.mod_eq_of_lt room
  have want : (growthWanted s).toNat = max 4 (growing s).toNat := by
    unfold growthWanted
    split
    · rename_i h
      rw [Nat.max_eq_left (by omega)]
      rfl
    · rename_i h
      rw [Nat.max_eq_right (by omega)]
  rw [want,growing_size,required,doubled_size]


def entrySaved (s : State) : Mem :=
  (s.mem.write (s.reg 4-16) 8 [s.reg 6]).write (s.reg 4-8) 8 [s.reg 7]

def entryWords (s : State) : Mem :=
  (entrySaved s).write (s.reg 4-24) 8 [wanted s]

private theorem empty_branch (base : W) (s : State) (empty : Empty s) (nonzero : s.reg 6 ≠ 0) :
    (prepared base s).reg 16 ≠ 0 := by
  have en := empty.1
  have ec := empty.2
  simp only [count,capacity] at en ec
  have bound := (s.reg 6).isLt
  have pos : 0 < (s.reg 6).toNat := by
    have h : (s.reg 6).toNat ≠ 0 := by intro h; apply nonzero; exact BitVec.eq_of_toNat_eq h
    omega
  simp only [prepared,subtract,compareState,move,setAll,count,capacity,Nat.reduceEqDiff,↓reduceIte,en,ec]
  simpa [Op.eval,W.ofBool,Nat.mod_eq_of_lt bound] using (Nat.ne_of_gt pos)

private theorem empty_carry (base : W) (s : State) (empty : Empty s) :
    (addRegister (move {prepared base s with rip := base+24} (base+29) 4 (s.reg 4+(-40)))
      (base+32) 1 (count s) (s.reg 6)).reg 16 = 0 := by
  have bound := (s.reg 6).isLt
  simp [addRegister,setAll,empty.1,Op.eval,W.ofBool,Nat.mod_eq_of_lt bound]
  exact bound

private theorem cmov_borrow (a b x y : W) :
    (if Op.eval (.borrow 64) a b 0 = 0 then x else y) =
      if a.toNat < b.toNat then y else x := by
  by_cases h : a.toNat < b.toNat <;>
    simp [Op.eval,W.ofBool,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt,h]

private theorem full_capacity_exact (base : W) (s : State) :
    entryCapacity base s =
      {reg := setAll s.reg [(0,4),(1,demanded s),(2,capacity s),(4,s.reg 4-40),(8,growthWanted s),
        (16,Op.eval (.borrow 64) (growing s) 4 0),
        (19,Op.eval (.ovfSub 64) (growing s) 4 0),
        (17,W.ofBool (growing s-4 = 0)),(18,W.ext (growing s-4) 63 1)],
       mem := entrySaved s,rip := base+85} := by
  have n40 : s.reg 4+(-40) = s.reg 4-40 := by bv_omega
  have n24 : s.reg 4-40+24 = s.reg 4-16 := by bv_omega
  have n32 : s.reg 4-40+32 = s.reg 4-8 := by bv_omega
  simp only [entryCapacity,entryCount,prepared,subtract,compareState,move,store,addRegister,cmovBelow,
    count,capacity,setAll,Nat.reduceEqDiff,↓reduceIte]
  simp only [trunc,n24,n32,n40]
  simp only [cmov_borrow]
  change ({reg := _,mem := entrySaved s,rip := base+85} : State) = _
  congr 1
  funext l
  by_cases h0 : l = 0 <;> by_cases h1 : l = 1 <;> by_cases h2 : l = 2 <;> by_cases h4 : l = 4 <;>
    by_cases h8 : l = 8 <;> by_cases h16 : l = 16 <;> by_cases h17 : l = 17 <;> by_cases h18 : l = 18 <;>
    by_cases h19 : l = 19 <;> simp_all [doubled,demanded,growing,growthWanted,count,capacity]
  all_goals rfl

private theorem capacity_exact (base : W) (s : State) (empty : Empty s) :
    entryCapacity base s =
      {reg := setAll s.reg [(0,4),(1,s.reg 6),(2,0),(4,s.reg 4-40),(8,wanted s),
        (16,Op.eval (.borrow 64) (s.reg 6) 4 0),
        (19,Op.eval (.ovfSub 64) (s.reg 6) 4 0),
        (17,W.ofBool (s.reg 6-4 = 0)),(18,W.ext (s.reg 6-4) 63 1)],
       mem := entrySaved s,rip := base+85} := by
  rw [full_capacity_exact]
  simp [demanded,doubled,growing,growthWanted,wanted,empty.1,empty.2]

-- A nonnegative ordered subtraction has neither a negative result nor signed overflow.
private theorem comparison_safe (a b : W) (small : a.toNat < 2^63) (le : b.toNat ≤ a.toNat) :
    W.ext (a-b) 63 1 ^^^ Op.eval (.ovfSub 64) a b 0 = 0 := by
  have ba := a.isLt
  have bb := b.isLt
  have diff : (a-b).toNat = a.toNat-b.toNat := by rw [BitVec.toNat_sub]; omega
  have neg : W.ext (a-b) 63 1 = 0 := by
    simp only [W.ext,diff,Nat.shiftRight_eq_div_pow]
    rw [Nat.div_eq_of_lt (by omega)]
    rfl
  have aval : W.sval a 64 = (a.toNat : Int) := by
    simp only [W.sval,Nat.mod_eq_of_lt ba]
    rw [ite_eq_left (by omega)]
  have bval : W.sval b 64 = (b.toNat : Int) := by
    simp only [W.sval,Nat.mod_eq_of_lt bb]
    rw [ite_eq_left (by omega)]
  have ovf : Op.eval (.ovfSub 64) a b 0 = 0 := by
    change W.ofBool (2 * (W.sval a 64-W.sval b 64-(((0 : W).toNat % 2 : Nat) : Int)) < -(2^64 : Nat) ||
      (2^64 : Nat) ≤ 2 * (W.sval a 64-W.sval b 64-(((0 : W).toNat % 2 : Nat) : Int))) = 0
    rw [aval,bval]
    simp [W.ofBool]
    omega
  rw [neg,ovf]
  rfl

def StackRoom (s : State) : Prop :=
  48 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat ≤ (s.reg 4).toNat-40

private theorem stack_ready (base : W) (s : State) (room : StackRoom s) :
    (entryChecked base s).reg 18 ^^^ (entryChecked base s).reg 19 = 0 := by
  unfold entryChecked
  rw [full_capacity_exact base s]
  simp only [compareState,move,store,setAll,Nat.reduceEqDiff,↓reduceIte]
  change W.ext (s.reg 4-40-s.reg 15) 63 1 ^^^ Op.eval (.ovfSub 64) (s.reg 4-40) (s.reg 15) 0 = 0
  have val : (s.reg 4-40).toNat = (s.reg 4).toNat-40 := by
    rw [BitVec.toNat_sub]
    have bound := (s.reg 4).isLt
    rcases room with ⟨lo,hi,lim⟩
    have forty : (40 : W).toNat = 40 := by decide
    omega
  apply comparison_safe
  · rw [val]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) room.2.1
  · rw [val]
    exact room.2.2

def EntryAccess (s : State) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
    e.addr ∈ if e.isStore then [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48]
      else [s.reg 7+16,s.reg 7+8,s.reg 7])

private theorem inside126 (base : W) (k : Nat) (small : k < 126) :
    (base+BitVec.ofNat 64 k-base).toNat < 126 := by
  have sub : base+BitVec.ofNat 64 k-base = BitVec.ofNat 64 k := by bv_omega
  simp only [sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k < 2^64)]
  exact small

private theorem count_run_flags (base : W) (s : State) (pc : s.rip = base) (branch : (prepared base s).reg 16 ≠ 0)
    (carry : (addRegister (move {prepared base s with rip := base+24} (base+29) 4 (s.reg 4+(-40)))
      (base+32) 1 (count s) (s.reg 6)).reg 16 = 0) :
    RunWith (fun e => EntryAccess s e ∧ (e.rip-base).toNat < 126) (env base) (s) (entryCount base s) := by
  apply RunWith.trans (RunWith.one (fun u => step0 base _ u (by simpa using pc)) ⟨Or.inr ⟨rfl,List.Mem.head _⟩,by simp [pc]⟩)
  apply RunWith.trans (RunWith.one (fun u => step4 base _ u rfl) ⟨Or.inr ⟨rfl,List.Mem.tail _ (List.Mem.head _)⟩,inside126 base 4 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step8 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 8 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step11 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 11 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step14 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 14 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step17_taken base _ u rfl branch) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 17 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step24 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 24 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step29 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 29 (by decide)⟩)
  exact RunWith.one (fun u => step32 base _ u rfl carry) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 32 (by decide)⟩

private theorem capacity_run (base : W) (s : State) :
    RunWith (fun e => EntryAccess s e ∧ (e.rip-base).toNat < 126) (env base) (entryCount base s) (entryCapacity base s) := by
  apply RunWith.trans (RunWith.one (fun u => step34 base _ u rfl) ⟨by
      apply Or.inr; refine ⟨rfl,?_⟩
      change s.reg 4+(-40)+24 ∈ _
      rw [show s.reg 4+(-40)+24 = s.reg 4-16 by bv_omega]
      exact List.Mem.head _,inside126 base 34 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step39 base _ u rfl) ⟨by
      apply Or.inr; refine ⟨rfl,?_⟩
      change s.reg 4+(-40)+32 ∈ _
      rw [show s.reg 4+(-40)+32 = s.reg 4-8 by bv_omega]
      exact List.Mem.tail _ (List.Mem.head _),inside126 base 39 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step44 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 44 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step48 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 48 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step51 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 51 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step58 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 58 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step62 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 62 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step65 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 65 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step68 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 68 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step72 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 72 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step76 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 76 (by decide)⟩)
  exact RunWith.one (fun u => step81 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 81 (by decide)⟩

private theorem call_run (base : W) (s : State) (room : StackRoom s) :
    RunWith (fun e => EntryAccess s e ∧ (e.rip-base).toNat < 126) (env base) (entryCapacity base s) (entryRaw base s) := by

  have ready := stack_ready base s room
  unfold entryRaw entryChecked at ready ⊢
  rw [full_capacity_exact base s] at ready ⊢

  apply RunWith.trans (RunWith.one (fun u => step85 base _ u rfl) ⟨by
      apply Or.inr; refine ⟨rfl,?_⟩
      change s.reg 4-40+16 ∈ _
      rw [show s.reg 4-40+16 = s.reg 4-24 by bv_omega]
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),inside126 base 85 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step90 base _ u rfl) ⟨by
      apply Or.inr; refine ⟨rfl,?_⟩
      change s.reg 7+0 ∈ _
      rw [show s.reg 7+0 = s.reg 7 by bv_omega]
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)),inside126 base 90 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step93 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 93 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step97 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 97 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step100 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 100 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step106 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 106 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step112 base _ u rfl) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 112 (by decide)⟩)
  apply RunWith.trans (RunWith.one (fun u => step115 base _ u rfl ready) ⟨Or.inl ⟨rfl,rfl⟩,inside126 base 115 (by decide)⟩)
  exact RunWith.one (fun u => step121 base _ u rfl) ⟨by
      apply Or.inr; refine ⟨rfl,?_⟩
      change s.reg 4-40-8 ∈ _
      rw [show s.reg 4-40-8 = s.reg 4-48 by bv_omega]
      exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))),inside126 base 121 (by decide)⟩

private theorem entry_run (base : W) (s : State) (pc : s.rip = base)
    (empty : Empty s) (nonzero : s.reg 6 ≠ 0) (room : StackRoom s) :
    RunWith (fun e => EntryAccess s e ∧ (e.rip-base).toNat < 126) (env base) s (entryRaw base s) :=
  RunWith.trans (count_run_flags base s pc (empty_branch base s empty nonzero) (empty_carry base s empty))
    (RunWith.trans (capacity_run base s) (call_run base s room))

def PointerSeparate (s : State) : Prop :=
  ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24], ∀ j < 8,
    8 ≤ (s.reg 7+BitVec.ofNat 64 j-a).toNat

private theorem entry_pointer (s : State) (sep : PointerSeparate s) :
    (entryWords s).word (s.reg 7) 8 0 = s.mem.word (s.reg 7) 8 0 := by
  unfold entryWords entrySaved
  rw [ProcessorRun.word_outside _ _ _ _ (sep _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
    ProcessorRun.word_outside _ _ _ _ (sep _ (List.Mem.tail _ (List.Mem.head _))),
    ProcessorRun.word_outside _ _ _ _ (sep _ (List.Mem.head _))]

def entryMemory (base : W) (s : State) : Mem :=
  (entryWords s).write (s.reg 4-48) 8 [base+126]

def entryOutput (base : W) (s : State) : State :=
  {reg := setAll s.reg [(0,4),(1,wanted s),(2,0),(4,s.reg 4-48),
      (6,s.mem.word (s.reg 7) 8 0),(7,s.reg 4-40),(8,8),(9,8),
      (16,Op.eval (.borrow 64) (s.reg 4-40) (s.reg 15) 0),
      (19,Op.eval (.ovfSub 64) (s.reg 4-40) (s.reg 15) 0),
      (17,W.ofBool (s.reg 4-40-s.reg 15 = 0)),(18,W.ext (s.reg 4-40-s.reg 15) 63 1)]
   mem := entryMemory base s
   rip := base+(-21808)}

private theorem entry_exact (base : W) (s : State) (empty : Empty s) (sep : PointerSeparate s) :
    entryRaw base s = entryOutput base s := by
  have pointer := entry_pointer s sep
  unfold entryWords at pointer
  have n16 : s.reg 4-40+16 = s.reg 4-24 := by bv_omega
  have n48 : s.reg 4-40-8 = s.reg 4-48 := by bv_omega
  have z7 : s.reg 7+0 = s.reg 7 := by bv_omega
  have z4 : s.reg 4-40+0 = s.reg 4-40 := by bv_omega
  unfold entryRaw entryChecked
  rw [capacity_exact base s empty]
  simp only [move,store,compareState,resizeCalled,setAll,Nat.reduceEqDiff,↓reduceIte]
  simp only [n16,n48,z7,z4,trunc]
  rw [pointer]
  unfold entryOutput entryMemory entryWords
  congr 1
  funext l
  simp only [setAll]
  by_cases h0 : l = 0
  · simp [h0]
  by_cases h1 : l = 1
  · simp [h1]
  by_cases h2 : l = 2
  · simp [h2]
  by_cases h4 : l = 4
  · simp [h4]
  by_cases h6 : l = 6
  · simp [h6]
  by_cases h7 : l = 7
  · simp [h7]
  by_cases h8 : l = 8
  · simp [h8]
  by_cases h9 : l = 9
  · simp [h9]
  by_cases h16 : l = 16
  · simp [h16]
  by_cases h17 : l = 17
  · simp [h17]
  by_cases h18 : l = 18
  · simp [h18]
  by_cases h19 : l = 19
  · simp [h19]
  simp [h0,h1,h2,h4,h6,h7,h8,h9,h16,h17,h18,h19]

def EntrySeparate (base : W) (s : State) : Prop :=
  ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48], ∀ k < bs.length,
    8 ≤ (base+BitVec.ofNat 64 k-a).toNat

private theorem entryMisses (base : W) (s : State) (sep : EntrySeparate base s) (e : Event)
    (h : EntryAccess s e) : Isa.Link.Misses (ProcessorRun.image bs) base e := by
  intro stored k hk
  rcases h with ⟨_,no⟩ | ⟨size,addr⟩
  · simp [stored] at no
  · rw [stored] at addr
    rw [size]
    exact Nat.not_lt.mpr (sep e.addr addr k hk)

-- The actual resize body is not executed or assumed.
theorem enters (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base)
    (empty : Empty s) (nonzero : s.reg 6 ≠ 0) (room : StackRoom s)
    (pointer : PointerSeparate s) (code : EntrySeparate base s) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (entryOutput base s,es) ∧
      ∀ e ∈ es, EntryAccess s e ∧ (e.rip-base).toNat < 126 := by
  obtain ⟨n,es,ran,safe⟩ := entry_run base s pc empty nonzero room u
  refine ⟨n,es,?_,safe⟩
  rw [← entry_exact base s empty pointer]
  exact ProcessorRun.run_loaded bs base Observer.standard n u s _ es loaded ran
    (fun e he => entryMisses base s code e (safe e he).1)

theorem wanted_size (s : State) :
    (wanted s).toNat = max 4 (s.reg 6).toNat ∧
      (s.reg 6).toNat ≤ (wanted s).toNat ∧ 4 ≤ (wanted s).toNat := by
  unfold wanted
  split
  · rename_i h
    have four : (4 : W).toNat = 4 := by decide
    rw [four,Nat.max_eq_left (by omega)]
    exact ⟨rfl,by omega,Nat.le_refl _⟩
  · rename_i h
    rw [Nat.max_eq_right (by omega)]
    exact ⟨rfl,Nat.le_refl _,by omega⟩

def GrowthRoom (s : State) : Prop :=
  (count s).toNat ≤ (capacity s).toNat ∧
  (capacity s).toNat-(count s).toNat < (s.reg 6).toNat ∧
  (count s).toNat+(s.reg 6).toNat < 2^64

private theorem growth_branch (base : W) (s : State) (room : GrowthRoom s) :
    (prepared base s).reg 16 ≠ 0 := by
  have sub : (capacity s-count s).toNat = (capacity s).toNat-(count s).toNat := by
    rw [BitVec.toNat_sub]
    have := (capacity s).isLt
    have := (count s).isLt
    rcases room with ⟨le,_,_⟩
    omega
  simp only [prepared,subtract,compareState,move,setAll,count,capacity,Nat.reduceEqDiff,↓reduceIte]
  change Op.eval (.borrow 64) (capacity s-count s) (s.reg 6) 0 ≠ 0
  simp [Op.eval,W.ofBool,Nat.mod_eq_of_lt (s.reg 6).isLt,sub]
  have := (capacity s).isLt
  have := room.2.1
  omega

private theorem growth_carry (base : W) (s : State) (room : GrowthRoom s) :
    (addRegister (move {prepared base s with rip := base+24} (base+29) 4 (s.reg 4+(-40)))
      (base+32) 1 (count s) (s.reg 6)).reg 16 = 0 := by
  simp [addRegister,setAll,Op.eval,W.ofBool,Nat.mod_eq_of_lt (count s).isLt,
    Nat.mod_eq_of_lt (s.reg 6).isLt,Nat.not_le.mpr room.2.2]
def growthWords (s : State) : Mem :=
  (entrySaved s).write (s.reg 4-24) 8 [growthWanted s]

private theorem growth_pointer (s : State) (sep : PointerSeparate s) :
    (growthWords s).word (s.reg 7) 8 0 = s.mem.word (s.reg 7) 8 0 := by
  unfold growthWords entrySaved
  rw [ProcessorRun.word_outside _ _ _ _ (sep _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))),
    ProcessorRun.word_outside _ _ _ _ (sep _ (List.Mem.tail _ (List.Mem.head _))),
    ProcessorRun.word_outside _ _ _ _ (sep _ (List.Mem.head _))]

def growthMemory (base : W) (s : State) : Mem :=
  (growthWords s).write (s.reg 4-48) 8 [base+126]

def growthOutput (base : W) (s : State) : State :=
  {reg := setAll s.reg [(0,4),(1,growthWanted s),(2,capacity s),(4,s.reg 4-48),
      (6,s.mem.word (s.reg 7) 8 0),(7,s.reg 4-40),(8,8),(9,8),
      (16,Op.eval (.borrow 64) (s.reg 4-40) (s.reg 15) 0),
      (19,Op.eval (.ovfSub 64) (s.reg 4-40) (s.reg 15) 0),
      (17,W.ofBool (s.reg 4-40-s.reg 15 = 0)),(18,W.ext (s.reg 4-40-s.reg 15) 63 1)]
   mem := growthMemory base s
   rip := base+(-21808)}

private theorem growth_exact (base : W) (s : State) (sep : PointerSeparate s) :
    entryRaw base s = growthOutput base s := by
  have pointer := growth_pointer s sep
  unfold growthWords at pointer
  have n16 : s.reg 4-40+16 = s.reg 4-24 := by bv_omega
  have n48 : s.reg 4-40-8 = s.reg 4-48 := by bv_omega
  have z7 : s.reg 7+0 = s.reg 7 := by bv_omega
  have z4 : s.reg 4-40+0 = s.reg 4-40 := by bv_omega
  unfold entryRaw entryChecked
  rw [full_capacity_exact base s]
  simp only [move,store,compareState,resizeCalled,setAll,Nat.reduceEqDiff,↓reduceIte]
  simp only [n16,n48,z7,z4,trunc]
  rw [pointer]
  unfold growthOutput growthMemory growthWords
  congr 1
  funext l
  simp only [setAll]
  by_cases h0 : l = 0
  · simp [h0]
  by_cases h1 : l = 1
  · simp [h1]
  by_cases h2 : l = 2
  · simp [h2]
  by_cases h4 : l = 4
  · simp [h4]
  by_cases h6 : l = 6
  · simp [h6]
  by_cases h7 : l = 7
  · simp [h7]
  by_cases h8 : l = 8
  · simp [h8]
  by_cases h9 : l = 9
  · simp [h9]
  by_cases h16 : l = 16
  · simp [h16]
  by_cases h17 : l = 17
  · simp [h17]
  by_cases h18 : l = 18
  · simp [h18]
  by_cases h19 : l = 19
  · simp [h19]
  simp [h0,h1,h2,h4,h6,h7,h8,h9,h16,h17,h18,h19]

theorem enters_growth (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base)
    (growth : GrowthRoom s) (room : StackRoom s)
    (pointer : PointerSeparate s) (code : EntrySeparate base s) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (growthOutput base s,es) ∧
      ∀ e ∈ es, EntryAccess s e ∧ (e.rip-base).toNat < 126 := by
  have ran := RunWith.trans (count_run_flags base s pc (growth_branch base s growth) (growth_carry base s growth))
    (RunWith.trans (capacity_run base s) (call_run base s room))
  obtain ⟨n,es,ran,safe⟩ := ran u
  refine ⟨n,es,?_,safe⟩
  rw [← growth_exact base s pointer]
  exact ProcessorRun.run_loaded bs base Observer.standard n u s _ es loaded ran
    (fun e he => entryMisses base s code e (safe e he).1)


private theorem stack_word_other (m : Mem) (sp v : W) (a b : Nat)
    (ha : a+8 ≤ 2^64) (hb : b+8 ≤ 2^64) (apart : a+8 ≤ b ∨ b+8 ≤ a) :
    (m.write (sp-BitVec.ofNat 64 b) 8 [v]).word (sp-BitVec.ofNat 64 a) 8 0 =
      m.word (sp-BitVec.ofNat 64 a) 8 0 := by
  apply ProcessorRun.word_outside
  intro j hj
  have diff : sp-BitVec.ofNat 64 a+BitVec.ofNat 64 j-(sp-BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (b+j)-BitVec.ofNat 64 a := by
    rw [BitVec.ofNat_add]
    bv_omega
  rw [diff,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

section
attribute [local irreducible] Mem.word Mem.write

private theorem saved_stack (base : W) (s : State) (cap : W) :
    let out : State := {s with
      reg := setAll s.reg [(4,s.reg 4-48)],
      mem := ((entrySaved s).write (s.reg 4-24) 8 [cap]).write (s.reg 4-48) 8 [base+126]}
    out.mem.word (out.reg 4) 8 0 = base+126 ∧
    out.mem.word (out.reg 4+24) 8 0 = cap ∧
    out.mem.word (out.reg 4+32) 8 0 = s.reg 6 ∧
    out.mem.word (out.reg 4+40) 8 0 = s.reg 7 ∧
    out.mem.word (out.reg 4+48) 8 0 = s.mem.word (s.reg 4) 8 0 := by
  change (((entrySaved s).write (s.reg 4-24) 8 [cap]).write (s.reg 4-48) 8 [base+126]).word (s.reg 4-48) 8 0 = base+126 ∧
    (((entrySaved s).write (s.reg 4-24) 8 [cap]).write (s.reg 4-48) 8 [base+126]).word (s.reg 4-48+24) 8 0 = cap ∧
    (((entrySaved s).write (s.reg 4-24) 8 [cap]).write (s.reg 4-48) 8 [base+126]).word (s.reg 4-48+32) 8 0 = s.reg 6 ∧
    (((entrySaved s).write (s.reg 4-24) 8 [cap]).write (s.reg 4-48) 8 [base+126]).word (s.reg 4-48+40) 8 0 = s.reg 7 ∧
    (((entrySaved s).write (s.reg 4-24) 8 [cap]).write (s.reg 4-48) 8 [base+126]).word (s.reg 4-48+48) 8 0 = s.mem.word (s.reg 4) 8 0
  rw [show s.reg 4-48+24 = s.reg 4-24 by bv_omega,
    show s.reg 4-48+32 = s.reg 4-16 by bv_omega,
    show s.reg 4-48+40 = s.reg 4-8 by bv_omega,
    BitVec.sub_add_cancel]
  have keep (m : Mem) (b : Nat) (v : W) (hb : b+8 ≤ 2^64) (pos : 8 ≤ b) :
      (m.write (s.reg 4-BitVec.ofNat 64 b) 8 [v]).word (s.reg 4) 8 0 = m.word (s.reg 4) 8 0 := by
    simpa using stack_word_other m (s.reg 4) v 0 b (by decide) hb (Or.inl pos)
  unfold entrySaved
  simp only [BitVec.ofNat_eq_ofNat]
  refine ⟨ProcessorRun.word_write _ _ _,?_,?_,?_,?_⟩
  · rw [stack_word_other _ (s.reg 4) _ 24 48 (by decide) (by decide) (by decide),ProcessorRun.word_write]
  · rw [stack_word_other _ (s.reg 4) _ 16 48 (by decide) (by decide) (by decide),
      stack_word_other _ (s.reg 4) _ 16 24 (by decide) (by decide) (by decide),
      stack_word_other _ (s.reg 4) _ 16 8 (by decide) (by decide) (by decide),ProcessorRun.word_write]
  · rw [stack_word_other _ (s.reg 4) _ 8 48 (by decide) (by decide) (by decide),
      stack_word_other _ (s.reg 4) _ 8 24 (by decide) (by decide) (by decide),ProcessorRun.word_write]
  · rw [keep _ 48 _ (by decide) (by decide),keep _ 24 _ (by decide) (by decide),
      keep _ 8 _ (by decide) (by decide),keep _ 16 _ (by decide) (by decide)]

theorem entry_stack (base : W) (s : State) :
    let out := entryOutput base s
    out.mem.word (out.reg 4) 8 0 = base+126 ∧
    out.mem.word (out.reg 4+24) 8 0 = wanted s ∧
    out.mem.word (out.reg 4+32) 8 0 = s.reg 6 ∧
    out.mem.word (out.reg 4+40) 8 0 = s.reg 7 ∧
    out.mem.word (out.reg 4+48) 8 0 = s.mem.word (s.reg 4) 8 0 :=
  saved_stack base s (wanted s)

theorem growth_stack (base : W) (s : State) :
    let out := growthOutput base s
    out.mem.word (out.reg 4) 8 0 = base+126 ∧
    out.mem.word (out.reg 4+24) 8 0 = growthWanted s ∧
    out.mem.word (out.reg 4+32) 8 0 = s.reg 6 ∧
    out.mem.word (out.reg 4+40) 8 0 = s.reg 7 ∧
    out.mem.word (out.reg 4+48) 8 0 = s.mem.word (s.reg 4) 8 0 :=
  saved_stack base s (growthWanted s)

-- The descriptor count must survive the four writes before entering the allocator.
def CountSeparate (s : State) : Prop :=
  ∀ a ∈ [s.reg 4-16,s.reg 4-8,s.reg 4-24,s.reg 4-48], ∀ j < 8,
    8 ≤ (s.reg 7+16+BitVec.ofNat 64 j-a).toNat

theorem growth_count (base : W) (s : State) (sep : CountSeparate s) :
    (growthOutput base s).mem.word (s.reg 7+16) 8 0 = count s := by
  change (growthMemory base s).word (s.reg 7+16) 8 0 = count s
  unfold growthMemory growthWords entrySaved count
  rw [ProcessorRun.word_outside _ _ _ _ (sep _ (by simp)),
    ProcessorRun.word_outside _ _ _ _ (sep _ (by simp)),
    ProcessorRun.word_outside _ _ _ _ (sep _ (by simp)),
    ProcessorRun.word_outside _ _ _ _ (sep _ (by simp))]

-- A prospective callee contract: no assertion that the allocator satisfies it.
def Saved (base : W) (s returned : State) : Prop :=
  returned.reg 4 = (growthOutput base s).reg 4+8 ∧
  ∀ a ∈ [s.reg 4-24,s.reg 4-16,s.reg 4-8,s.reg 4,s.reg 7+16],
    returned.mem.word a 8 0 = (growthOutput base s).mem.word a 8 0

theorem returned_inputs (base : W) (s returned : State)
    (sep : CountSeparate s) (saved : Saved base s returned) :
    descriptor returned = s.reg 7 ∧ requested returned = s.reg 6 ∧
    resizedCapacity returned = growthWanted s ∧ originalCount returned = count s ∧
    returned.mem.word (returned.reg 4+40) 8 0 = s.mem.word (s.reg 4) 8 0 := by
  have stack : returned.reg 4 = s.reg 4-40 := by
    have h := saved.1
    change returned.reg 4 = s.reg 4-48+8 at h
    have norm : s.reg 4-48+8 = s.reg 4-40 := by bv_omega
    exact h.trans norm
  have words := growth_stack base s
  change (growthMemory base s).word (s.reg 4-48) 8 0 = base+126 ∧
    (growthMemory base s).word (s.reg 4-48+24) 8 0 = growthWanted s ∧
    (growthMemory base s).word (s.reg 4-48+32) 8 0 = s.reg 6 ∧
    (growthMemory base s).word (s.reg 4-48+40) 8 0 = s.reg 7 ∧
    (growthMemory base s).word (s.reg 4-48+48) 8 0 = s.mem.word (s.reg 4) 8 0 at words
  rw [show s.reg 4-48+24 = s.reg 4-24 by bv_omega,
    show s.reg 4-48+32 = s.reg 4-16 by bv_omega,
    show s.reg 4-48+40 = s.reg 4-8 by bv_omega,
    BitVec.sub_add_cancel] at words
  have desc : descriptor returned = s.reg 7 := by
    unfold descriptor
    rw [stack,show s.reg 4-40+32 = s.reg 4-8 by bv_omega,saved.2 _ (by simp)]
    exact words.2.2.2.1
  refine ⟨desc,?_,?_,?_,?_⟩
  · unfold requested
    rw [stack,show s.reg 4-40+24 = s.reg 4-16 by bv_omega,saved.2 _ (by simp)]
    exact words.2.2.1
  · unfold resizedCapacity
    rw [stack,show s.reg 4-40+16 = s.reg 4-24 by bv_omega,saved.2 _ (by simp)]
    exact words.2.1
  · unfold originalCount
    rw [desc,saved.2 _ (by simp)]
    exact growth_count base s sep
  · rw [stack,BitVec.sub_add_cancel,saved.2 _ (by simp)]
    exact words.2.2.2.2

theorem returned_growth (base : W) (s returned : State)
    (sumFits : (count s).toNat+(s.reg 6).toNat < 2^64)
    (sep : CountSeparate s) (saved : Saved base s returned) :
    ResumeRoom returned ∧
    ((resumeOutput returned).mem.word (s.reg 7+16) 8 0).toNat =
      (count s).toNat+(s.reg 6).toNat ∧
    (count s).toNat+(s.reg 6).toNat ≤ (resizedCapacity returned).toNat := by
  obtain ⟨desc,req,cap,cnt,_⟩ := returned_inputs base s returned sep saved
  have bound : (count s).toNat+(s.reg 6).toNat ≤ (growthWanted s).toNat := by
    rw [growth_wanted_size s sumFits]
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have room : ResumeRoom returned := by
    unfold ResumeRoom
    rw [cnt,req,cap]
    omega
  refine ⟨room,?_,?_⟩
  · simpa only [desc,cnt,req] using (resumed_growth returned room).1
  · rw [cap]
    exact bound

-- Resume only after the actual callee has established these explicit postconditions.
theorem resumes_saved (base : W) (s returned : State) (u : Nat → Loc → W)
    (sumFits : (count s).toNat+(s.reg 6).toNat < 2^64)
    (sep : CountSeparate s) (saved : Saved base s returned)
    (loaded : (ProcessorRun.image bs).In base returned.mem) (pc : returned.rip = base+126)
    (reads : ResumeSeparate returned) (code : ResumeCodeSeparate base returned) :
    ∃ n es, runM X86.fetch Observer.standard n u returned = some (resumeOutput returned,es) ∧
      (∀ e ∈ es, ResumeAccess returned e ∧ ResumePC base e) ∧
      ((resumeOutput returned).mem.word (s.reg 7+16) 8 0).toNat =
        (count s).toNat+(s.reg 6).toNat ∧
      (count s).toNat+(s.reg 6).toNat ≤ (resizedCapacity returned).toNat ∧
      (resumeOutput returned).reg 4 = s.reg 4+8 ∧
      (resumeOutput returned).rip = s.mem.word (s.reg 4) 8 0 := by
  obtain ⟨n,es,ran,access⟩ := resumes base returned u loaded pc reads code
  obtain ⟨_,size,bound⟩ := returned_growth base s returned sumFits sep saved
  refine ⟨n,es,ran,access,size,bound,?_,?_⟩
  · have stack := saved.1
    change returned.reg 4 = s.reg 4-48+8 at stack
    change returned.reg 4+48 = s.reg 4+8
    rw [stack]
    bv_omega
  · exact (returned_inputs base s returned sep saved).2.2.2.2

end
#print axioms result
#print axioms growth
#print axioms resumes
#print axioms resumed_growth
#print axioms enters
#print axioms wanted_size
#print axioms enters_growth
#print axioms growth_wanted_size
#print axioms entry_stack
#print axioms growth_stack
#print axioms growth_count
#print axioms returned_inputs
#print axioms returned_growth
#print axioms resumes_saved
end ProcessorSlots
