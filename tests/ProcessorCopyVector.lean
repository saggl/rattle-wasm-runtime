-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopy
open Isa Isa.Core Isa.X86
open ProcessorRun (RunWith)
namespace ProcessorCopyVector
open ProcessorCopy (bs env)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

def width (wide : Bool) : Nat := if wide then 32 else 16
def offset (wide : Bool) : Nat := if wide then 491 else 464
def position (base : W) (wide : Bool) (n : Nat) : W := base+BitVec.ofNat 64 (offset wide+n)
def delta (wide : Bool) : W := -(BitVec.ofNat 64 (width wide))
def shortened (wide : Bool) (s : State) (nx : W) : State :=
  {s with reg := setAll s.reg [(0,s.reg 0+delta wide),(16,Op.eval (.carry 64) (s.reg 0) (delta wide) 0),
    (19,Op.eval (.ovfAdd 64) (s.reg 0) (delta wide) 0),(17,W.ofBool (s.reg 0+delta wide=0)),(18,W.ext (s.reg 0+delta wide) 63 1)],rip := nx}
def loaded (wide : Bool) (d : Fin 16) (s : State) (nx a : W) : State :=
  {s with reg := setAll s.reg [(Loc.v d 0,s.mem.word a (width wide) 0),(Loc.v d 1,s.mem.word a (width wide) 1),
    (Loc.v d 2,if wide then s.mem.word a (width wide) 2 else 0),(Loc.v d 3,if wide then s.mem.word a (width wide) 3 else 0),
    (Loc.v d 4,0),(Loc.v d 5,0),(Loc.v d 6,0),(Loc.v d 7,0)],rip := nx}
def stored (wide : Bool) (d : Fin 16) (s : State) (nx a : W) : State :=
  {s with mem := s.mem.write a (width wide) ([s.reg (Loc.v d 0),s.reg (Loc.v d 1)]++(if wide then [s.reg (Loc.v d 2),s.reg (Loc.v d 3)] else [])),rip := nx}

private theorem decoded_at (base : W) (wide : Bool) (o len : Nat) (i : Instr)
    (small : offset wide+o < 2^64) (dec : decode (bs.drop (offset wide+o)) = some (i,len)) :
    (env base).code (position base wide o) = some (i.seenBy Observer.standard,position base wide (o+len)) := by
  have h := ProcessorRun.code_at bs base Observer.standard (offset wide+o) len i small dec
  simpa only [env,position,Nat.add_assoc] using h

private theorem step0 (base : W) (wide : Bool) (s : State) (u : Loc → W) (pc : s.rip = position base wide 0) :
    step (env base) u s = some (shortened wide s (position base wide 4),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base wide 0 4 {mn := .s .add,ops := [.r 0 64,.imm (delta wide)]}
    (by cases wide <;> decide) (by cases wide <;> decide +kernel)
  cases wide <;> rw [step,pc,h,← pc] <;> rfl

private theorem step4 (base : W) (wide : Bool) (s : State) (u : Loc → W) (pc : s.rip = position base wide 4) :
    step (env base) u s = some (loaded wide 1 s (position base wide 8) (s.reg 3+0),⟨s.rip,s.reg 3+0,width wide,false,[]⟩) := by
  have h := decoded_at base wide 4 4 {mn := .v .vmovups,ops := [.v 1 (if wide then 256 else 128),.mem {base := some 3}]}
    (by cases wide <;> decide) (by cases wide <;> decide +kernel)
  rw [step,pc,h,← pc]
  cases wide <;>
    change (if ((s.reg 3+0).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  all_goals simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]; rfl

private theorem step8 (base : W) (wide : Bool) (s : State) (u : Loc → W) (pc : s.rip = position base wide 8) :
    step (env base) u s = some (loaded wide 0 s (position base wide 13) (s.reg 0+(s.reg 3+0)),⟨s.rip,s.reg 0+(s.reg 3+0),width wide,false,[]⟩) := by
  have h := decoded_at base wide 8 5 {mn := .v .vmovups,ops := [.v 0 (if wide then 256 else 128),.mem {base := some 3,index := some (0,1)}]}
    (by cases wide <;> decide) (by cases wide <;> decide +kernel)
  rw [step,pc,h,← pc]
  cases wide <;>
    change (if ((s.reg 0+(s.reg 3+0)).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  all_goals simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]; rfl

private theorem step13 (base : W) (wide : Bool) (s : State) (u : Loc → W) (pc : s.rip = position base wide 13) :
    step (env base) u s = some (stored wide 1 s (position base wide 17) (s.reg 1+0),⟨s.rip,s.reg 1+0,width wide,true,[]⟩) := by
  have h := decoded_at base wide 13 4 {mn := .v .vmovups,ops := [.mem {base := some 1},.v 1 (if wide then 256 else 128)]}
    (by cases wide <;> decide) (by cases wide <;> decide +kernel)
  rw [step,pc,h,← pc]
  cases wide <;>
    change (if ((s.reg 1+0).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  all_goals simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]; rfl

private theorem step17 (base : W) (wide : Bool) (s : State) (u : Loc → W) (pc : s.rip = position base wide 17) :
    step (env base) u s = some (stored wide 0 s (position base wide 22) (s.reg 0+(s.reg 1+0)),⟨s.rip,s.reg 0+(s.reg 1+0),width wide,true,[]⟩) := by
  have h := decoded_at base wide 17 5 {mn := .v .vmovups,ops := [.mem {base := some 1,index := some (0,1)},.v 0 (if wide then 256 else 128)]}
    (by cases wide <;> decide) (by cases wide <;> decide +kernel)
  rw [step,pc,h,← pc]
  cases wide <;>
    change (if ((s.reg 0+(s.reg 1+0)).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  all_goals simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]; rfl

private theorem step22 (base : W) (wide : Bool) (s : State) (u : Loc → W) (pc : s.rip = position base wide 22) :
    step (env base) u s = some ({s with rip := base+300},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base wide 22 5 {mn := .s .jmp,ops := [.rel (300-BitVec.ofNat 64 (offset wide+27))]}
    (by cases wide <;> decide) (by cases wide <;> decide +kernel)
  rw [step,pc,h,← pc]
  change (some ({s with rip := position base wide 27+(300-BitVec.ofNat 64 (offset wide+27))},
    ⟨s.rip,0,0,false,[]⟩) : Option (State × Event)) = _
  have same : position base wide 27+(300-BitVec.ofNat 64 (offset wide+27)) = base+300 := by
    unfold position
    bv_omega
  rw [same]

def tail (wide : Bool) (s : State) : W := s.reg 0+delta wide
def words (wide : Bool) (m : Mem) (a : W) : List W :=
  [m.word a (width wide) 0,m.word a (width wide) 1] ++
    (if wide then [m.word a (width wide) 2,m.word a (width wide) 3] else [])
def memory (wide : Bool) (s : State) : Mem :=
  (s.mem.write (s.reg 1) (width wide) (words wide s.mem (s.reg 3))).write (tail wide s+s.reg 1) (width wide)
    (words wide s.mem (tail wide s+s.reg 3))
def output (base : W) (wide : Bool) (s : State) : State :=
  let a := shortened wide s (base+300)
  let b := loaded wide 1 a (base+300) (s.reg 3)
  let c := loaded wide 0 b (base+300) (tail wide s+s.reg 3)
  {c with mem := memory wide s}
def Access (wide : Bool) (s : State) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨ (e.size = width wide ∧
    e.addr ∈ if e.isStore then [s.reg 1,tail wide s+s.reg 1] else [s.reg 3,tail wide s+s.reg 3])
def raw (base : W) (wide : Bool) (s : State) : State :=
  let a := shortened wide s (position base wide 4)
  let b := loaded wide 1 a (position base wide 8) (a.reg 3+0)
  let c := loaded wide 0 b (position base wide 13) (b.reg 0+(b.reg 3+0))
  let d := stored wide 1 c (position base wide 17) (c.reg 1+0)
  let e := stored wide 0 d (position base wide 22) (d.reg 0+(d.reg 1+0))
  {e with rip := base+300}

private theorem raw_exact (base : W) (wide : Bool) (s : State) : raw base wide s = output base wide s := by
  cases wide <;> simp [raw,output,shortened,loaded,stored,memory,words,tail,setAll,Loc.v]

private theorem run (base : W) (wide : Bool) (s : State) (pc : s.rip = position base wide 0) :
    RunWith (Access wide s) (env base) s (raw base wide s) := by
  apply RunWith.trans (RunWith.one (fun u => step0 base wide _ u pc) (Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step4 base wide _ u rfl) (Or.inr ⟨rfl,by simp [shortened,setAll]⟩))
  apply RunWith.trans (RunWith.one (fun u => step8 base wide _ u rfl) (Or.inr ⟨rfl,by simp [loaded,shortened,tail,setAll,Loc.v]⟩))
  apply RunWith.trans (RunWith.one (fun u => step13 base wide _ u rfl) (Or.inr ⟨rfl,by simp [loaded,shortened,setAll,Loc.v]⟩))
  apply RunWith.trans (RunWith.one (fun u => step17 base wide _ u rfl) (Or.inr ⟨rfl,by simp [stored,loaded,shortened,tail,setAll,Loc.v]⟩))
  exact RunWith.one (fun u => step22 base wide _ u rfl) (Or.inl ⟨rfl,rfl⟩)

def Separate (base : W) (wide : Bool) (s : State) : Prop :=
  ∀ a ∈ [s.reg 1,tail wide s+s.reg 1], ∀ i < bs.length, width wide ≤ (base+BitVec.ofNat 64 i-a).toNat

private theorem pair (base : W) (wide : Bool) (s : State) (u : Nat → Loc → W)
    (image : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = position base wide 0)
    (code : Separate base wide s) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (output base wide s,es) ∧
      ∀ e ∈ es, Access wide s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,es,ran,safe⟩ := run base wide s pc u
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

private theorem word_bytes (wide : Bool) (m : Mem) (a : W) (j : Nat) (bound : j < width wide) :
    byteOf (words wide m a) j = m (a+BitVec.ofNat 64 j) := by
  have lookup : (words wide m a).getD (j/8) 0 = m.word a (width wide) (j/8) := by
    cases wide
    · have h : j/8=0 ∨ j/8=1 := by change j < 16 at bound; omega
      rcases h with h | h <;> simp [words,h]
    · have h : j/8=0 ∨ j/8=1 ∨ j/8=2 ∨ j/8=3 := by change j < 32 at bound; omega
      rcases h with h | h | h | h <;> simp [words,h]
  have bound8 : j%8 < 8 := Nat.mod_lt _ (by decide)
  have index : 8*(j/8)+j%8 = j := by omega
  have read := Isa.Abi.word_byte m a (width wide) (j/8) (j%8) bound8 (by omega)
  rw [index] at read
  rw [read]
  simp only [byteOf,lookup,Nat.div_eq_of_lt bound8,Nat.mod_eq_of_lt bound8,List.getD_cons_zero]

private theorem write_copy (wide : Bool) (m original : Mem) (dst src a : W) :
    (m.write dst (width wide) (words wide original src)) a =
      if (a-dst).toNat < width wide then original (src+(a-dst)) else m a := by
  unfold Mem.write
  split
  · rename_i h
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using word_bytes wide original src (a-dst).toNat h
  · rfl

theorem memory_spec (wide : Bool) (s : State)
    (lo : width wide ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 2*width wide) (a : W) :
    memory wide s a = if (a-s.reg 1).toNat < (s.reg 0).toNat then
      s.mem (s.reg 3+(a-s.reg 1)) else s.mem a := by
  have shortNat : (tail wide s).toNat = (s.reg 0).toNat-width wide := by
    have short : tail wide s = s.reg 0-BitVec.ofNat 64 (width wide) := by unfold tail delta; bv_omega
    rw [short,BitVec.toNat_sub,BitVec.toNat_ofNat]
    cases wide <;> simp only [width,↓reduceIte] at * <;> omega
  have distance : a-(tail wide s+s.reg 1) = (a-s.reg 1)-tail wide s := by bv_omega
  have distanceNat : (a-(tail wide s+s.reg 1)).toNat =
      (2^64-(tail wide s).toNat+(a-s.reg 1).toNat)%2^64 := by
    rw [distance,BitVec.toNat_sub]
  have within : (a-s.reg 1).toNat < 2^64 := (a-s.reg 1).isLt
  have widthBounds : 0 < width wide ∧ 2*width wide ≤ 64 := by cases wide <;> decide
  unfold memory
  rw [write_copy,write_copy]
  have addr : tail wide s+s.reg 3+(a-(tail wide s+s.reg 1)) = s.reg 3+(a-s.reg 1) := by bv_omega
  rw [addr]
  by_cases last : (a-(tail wide s+s.reg 1)).toNat < width wide
  · have all : (a-s.reg 1).toNat < (s.reg 0).toNat := by omega
    simp only [last,all,↓reduceIte]
  · by_cases first : (a-s.reg 1).toNat < width wide
    · have all : (a-s.reg 1).toNat < (s.reg 0).toNat := by omega
      simp only [last,first,all,↓reduceIte]
    · have outside : ¬ (a-s.reg 1).toNat < (s.reg 0).toNat := by omega
      simp only [last,first,outside,↓reduceIte]

theorem result (base : W) (wide : Bool) (s : State) (u : Nat → Loc → W)
    (lo : width wide ≤ (s.reg 0).toNat) (hi : (s.reg 0).toNat ≤ 2*width wide)
    (image : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = position base wide 0)
    (code : Separate base wide s) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (output base wide s,es) ∧
      (∀ a, (output base wide s).mem a = if (a-s.reg 1).toNat < (s.reg 0).toNat then
        s.mem (s.reg 3+(a-s.reg 1)) else s.mem a) ∧
      ∀ e ∈ es, Access wide s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,es,ran,trace⟩ := pair base wide s u image pc code
  exact ⟨n,es,ran,memory_spec wide s lo hi,trace⟩

#print axioms result
#print axioms memory_spec

end ProcessorCopyVector
