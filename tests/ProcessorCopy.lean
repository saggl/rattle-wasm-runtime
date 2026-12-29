-- SPDX-License-Identifier: Apache-2.0
import ProcessorRun
open Isa Isa.Core Isa.X86
open ProcessorRun (move RunWith)
namespace ProcessorCopy
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option Elab.async false
attribute [local irreducible] Mem.word Mem.write
-- INPUTS

def env (base : W) : Env := (ProcessorRun.codeEnv bs base).seenBy Observer.standard
private theorem decoded_at (base : W) (offset len : Nat) (i : Instr)
    (small : offset < 2^64) (dec : decode (bs.drop offset) = some (i,len)) :
    (env base).code (base+BitVec.ofNat 64 offset) =
      some (i.seenBy Observer.standard,base+BitVec.ofNat 64 (offset+len)) :=
  ProcessorRun.code_at bs base Observer.standard offset len i small dec

def shortened (s : State) (nx : W) : State :=
  {s with reg := setAll s.reg [(0,s.reg 0+(-8)),(16,Op.eval (.carry 64) (s.reg 0) (-8) 0),
    (19,Op.eval (.ovfAdd 64) (s.reg 0) (-8) 0),(17,W.ofBool (s.reg 0+(-8)=0)),(18,W.ext (s.reg 0+(-8)) 63 1)],rip := nx}
def store (s : State) (nx a v : W) : State := {s with mem := s.mem.write a 8 [v],rip := nx}

private theorem step157 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+157) :
    step (env base) u s = some (shortened s (base+161),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 157 4 {mn := .s .add,ops := [.r 0 64,.imm (-8)]} (by decide) (by decide +kernel)
  change (env base).code (base+157) = some ({mn := .s .add,ops := [.r 0 64,.imm (-8)]},base+161) at h
  rw [step,pc,h,← pc]
  rfl

private theorem step161 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+161) :
    step (env base) u s = some (move s (base+164) 7 (s.mem.word (s.reg 3+0) 8 0),⟨s.rip,s.reg 3+0,8,false,[s.mem.word (s.reg 3+0) 8 0]⟩) := by
  have h := decoded_at base 161 3 {mn := .s .mov,ops := [.r 7 64,.mem {base := some 3,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+161) = some ({mn := .s .mov,ops := [.r 7 64,.mem {base := some 3,size := 8}]},base+164) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 3+0).toNat % 1 == 0) && true then
    some (move s (base+164) 7 (s.mem.word (s.reg 3+0) 8 0),⟨s.rip,s.reg 3+0,8,false,[s.mem.word (s.reg 3+0) 8 0]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step164 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+164) :
    step (env base) u s = some (move s (base+168) 2 (s.mem.word (s.reg 0+(s.reg 3+0)) 8 0),⟨s.rip,s.reg 0+(s.reg 3+0),8,false,[]⟩) := by
  have h := decoded_at base 164 4 {mn := .s .mov,ops := [.r 2 64,.mem {base := some 3,index := some (0,1),size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+164) = some ({mn := .s .mov,ops := [.r 2 64,.mem {base := some 3,index := some (0,1),size := 8}]},base+168) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 0+(s.reg 3+0)).toNat % 1 == 0) && true then
    some (move s (base+168) 2 (s.mem.word (s.reg 0+(s.reg 3+0)) 8 0),⟨s.rip,s.reg 0+(s.reg 3+0),8,false,[]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step168 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+168) :
    step (env base) u s = some (store s (base+171) (s.reg 1+0) (s.reg 7),⟨s.rip,s.reg 1+0,8,true,[]⟩) := by
  have h := decoded_at base 168 3 {mn := .s .mov,ops := [.mem {base := some 1,size := 8},.r 7 64]} (by decide) (by decide +kernel)
  change (env base).code (base+168) = some ({mn := .s .mov,ops := [.mem {base := some 1,size := 8},.r 7 64]},base+171) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 1+0).toNat % 1 == 0) && true then
    some (store s (base+171) (s.reg 1+0) (s.reg 7),⟨s.rip,s.reg 1+0,8,true,[]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step171 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+171) :
    step (env base) u s = some (store s (base+175) (s.reg 0+(s.reg 1+0)) (s.reg 2),⟨s.rip,s.reg 0+(s.reg 1+0),8,true,[]⟩) := by
  have h := decoded_at base 171 4 {mn := .s .mov,ops := [.mem {base := some 1,index := some (0,1),size := 8},.r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base+171) = some ({mn := .s .mov,ops := [.mem {base := some 1,index := some (0,1),size := 8},.r 2 64]},base+175) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 0+(s.reg 1+0)).toNat % 1 == 0) && true then
    some (store s (base+175) (s.reg 0+(s.reg 1+0)) (s.reg 2),⟨s.rip,s.reg 0+(s.reg 1+0),8,true,[]⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]

private theorem step175 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+175) :
    step (env base) u s = some ({s with rip := base+300},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 175 2 {mn := .s .jmp,ops := [.rel 123]} (by decide) (by decide +kernel)
  change (env base).code (base+175) = some ({mn := .s .jmp,ops := [.rel 123]},base+177) at h
  rw [step,pc,h,← pc]
  change (some ({s with rip := base+177+123},_) : Option (State × Event)) = _
  simp only [BitVec.add_assoc]
  rfl


def tail (s : State) : W := s.reg 0+(-8)
def memory (s : State) : Mem :=
  (s.mem.write (s.reg 1) 8 [s.mem.word (s.reg 3) 8 0]).write (tail s+s.reg 1) 8 [s.mem.word (tail s+s.reg 3) 8 0]
def output (base : W) (s : State) : State :=
  {reg := setAll s.reg [(0,tail s),(7,s.mem.word (s.reg 3) 8 0),(2,s.mem.word (tail s+s.reg 3) 8 0),
    (16,Op.eval (.carry 64) (s.reg 0) (-8) 0),(19,Op.eval (.ovfAdd 64) (s.reg 0) (-8) 0),
    (17,W.ofBool (tail s=0)),(18,W.ext (tail s) 63 1)]
   mem := memory s
   rip := base+300}
def Access (s : State) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
    e.addr ∈ if e.isStore then [s.reg 1,tail s+s.reg 1] else [s.reg 3,tail s+s.reg 3])
def raw (base : W) (s : State) : State :=
  let a := shortened s (base+161)
  let b := move a (base+164) 7 (a.mem.word (a.reg 3+0) 8 0)
  let c := move b (base+168) 2 (b.mem.word (b.reg 0+(b.reg 3+0)) 8 0)
  let d := store c (base+171) (c.reg 1+0) (c.reg 7)
  let e := store d (base+175) (d.reg 0+(d.reg 1+0)) (d.reg 2)
  {e with rip := base+300}

private theorem raw_exact (base : W) (s : State) : raw base s = output base s := by
  simp only [raw,output,shortened,move,store,memory,tail,setAll,Nat.reduceEqDiff,↓reduceIte]
  congr 1
  · funext l
    by_cases h0 : l = 0 <;> by_cases h2 : l = 2 <;> by_cases h7 : l = 7 <;>
      by_cases h16 : l = 16 <;> by_cases h17 : l = 17 <;> by_cases h18 : l = 18 <;> by_cases h19 : l = 19 <;>
      simp_all <;> (congr 1 <;> bv_omega)
  · rw [show s.reg 1+0 = s.reg 1 by bv_omega, show s.reg 3+0 = s.reg 3 by bv_omega]

private theorem run (base : W) (s : State) (pc : s.rip = base+157) :
    RunWith (Access s) (env base) s (raw base s) := by
  apply RunWith.trans (RunWith.one (fun u => step157 base _ u pc) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step161 base _ u rfl) (Or.inr ⟨rfl,by simp [shortened,setAll]⟩))
  apply RunWith.trans (RunWith.one (fun u => step164 base _ u rfl) (Or.inr ⟨rfl,by simp [move,shortened,tail,setAll]⟩))
  apply RunWith.trans (RunWith.one (fun u => step168 base _ u rfl) (Or.inr ⟨rfl,by simp [move,shortened,setAll]⟩))
  apply RunWith.trans (RunWith.one (fun u => step171 base _ u rfl) (Or.inr ⟨rfl,by simp [store,move,shortened,tail,setAll]⟩))
  exact RunWith.one (fun u => step175 base _ u rfl) (Or.inl ⟨rfl,rfl⟩)

def Separate (base : W) (s : State) : Prop :=
  ∀ a ∈ [s.reg 1,tail s+s.reg 1], ∀ i < bs.length, 8 ≤ (base+BitVec.ofNat 64 i-a).toNat

-- The two source words are loaded before either destination word is written.
private theorem pair (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base+157)
    (code : Separate base s) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (output base s,es) ∧
      ∀ e ∈ es, Access s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,es,ran,safe⟩ := run base s pc u
  have inside := ProcessorRun.run_inside bs base Observer.standard n u s _ es ran
  have miss e (he : e ∈ es) : Isa.Link.Misses (ProcessorRun.image bs) base e := by
    intro store i hi
    rcases safe e he with ⟨_,no⟩ | ⟨size,addr⟩
    · simp [store] at no
    · rw [store] at addr
      rw [size]
      exact Nat.not_lt.mpr (code e.addr addr i hi)
  have fetched := ProcessorRun.run_loaded bs base Observer.standard n u s _ es loaded ran miss
  rw [raw_exact] at fetched
  exact ⟨n,es,fetched,fun e he => ⟨safe e he,inside e he⟩⟩


-- Word stores copy the original source bytes even when source and destination overlap.
private theorem write_copy (m original : Mem) (dst src a : W) :
    (m.write dst 8 [original.word src 8 0]) a =
      if (a-dst).toNat < 8 then original (src+(a-dst)) else m a := by
  unfold Mem.write
  split
  · rename_i h
    have read := Isa.Abi.word_byte original src 8 0 (a-dst).toNat h (by simpa using h)
    simpa only [Nat.mul_zero,Nat.zero_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] using read.symm
  · rfl

theorem memory_spec (s : State) (lo : 8 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 16) (a : W) :
    memory s a = if (a-s.reg 1).toNat < (s.reg 0).toNat then
      s.mem (s.reg 3+(a-s.reg 1)) else s.mem a := by
  have short : tail s = s.reg 0-8 := by unfold tail; bv_omega
  have shortNat : (tail s).toNat = (s.reg 0).toNat-8 := by
    rw [short,BitVec.toNat_sub]
    change (2^64-8+(s.reg 0).toNat)%2^64 = (s.reg 0).toNat-8
    omega
  have distance : a-(tail s+s.reg 1) = (a-s.reg 1)-tail s := by bv_omega
  have distanceNat : (a-(tail s+s.reg 1)).toNat =
      (2^64-(tail s).toNat+(a-s.reg 1).toNat)%2^64 := by
    rw [distance,BitVec.toNat_sub]
  have within : (a-s.reg 1).toNat < 2^64 := (a-s.reg 1).isLt
  unfold memory
  rw [write_copy,write_copy]
  have addr : tail s+s.reg 3+(a-(tail s+s.reg 1)) = s.reg 3+(a-s.reg 1) := by bv_omega
  rw [addr]
  by_cases last : (a-(tail s+s.reg 1)).toNat < 8
  · have all : (a-s.reg 1).toNat < (s.reg 0).toNat := by omega
    simp only [last,all,↓reduceIte]
  · by_cases first : (a-s.reg 1).toNat < 8
    · have all : (a-s.reg 1).toNat < (s.reg 0).toNat := by omega
      simp only [last,first,all,↓reduceIte]
    · have outside : ¬ (a-s.reg 1).toNat < (s.reg 0).toNat := by omega
      simp only [last,first,outside,↓reduceIte]


-- Entry at the eight-byte scalar-copy branch; the caller establishes the length bounds.
theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (lo : 8 ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 16)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base+157)
    (code : Separate base s) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (output base s,es) ∧
      (∀ a, (output base s).mem a = if (a-s.reg 1).toNat < (s.reg 0).toNat then
        s.mem (s.reg 3+(a-s.reg 1)) else s.mem a) ∧
      ∀ e ∈ es, Access s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,es,ran,trace⟩ := pair base s u loaded pc code
  exact ⟨n,es,ran,memory_spec s lo hi,trace⟩

#print axioms result

#print axioms memory_spec

end ProcessorCopy
