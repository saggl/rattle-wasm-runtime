-- SPDX-License-Identifier: Apache-2.0
-- Existing-capacity path of add_slots; resizing and overflow remain outside this proof.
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

#print axioms result
#print axioms growth
#print axioms resumes
#print axioms resumed_growth
end ProcessorSlots
