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
    (memory s).word (s.reg 4) 8 0 = s.mem.word (s.reg 4) 8 0 := by
  apply Isa.Abi.word_congr
  intro j hj _
  simp only [memory,Mem.write,Nat.mul_zero,Nat.zero_add]
  exact ite_eq_right (Nat.not_lt.mpr (separate j hj))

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

#print axioms result
#print axioms growth
end ProcessorSlots
