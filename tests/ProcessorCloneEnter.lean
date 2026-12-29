-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopy
open Isa Isa.Core Isa.X86
open ProcessorRun (move compareState RunWith)
namespace ProcessorCloneEnter
open ProcessorCopy (bs env store)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write
private theorem trunc (x : W) : W.ext x 0 64 = x := by
  simp only [W.ext,Nat.shiftRight_zero,Nat.mod_eq_of_lt x.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq]
private theorem decoded_at (base : W) (o len : Nat) (i : Instr)
    (small : o < 2^64) (dec : decode (bs.drop o) = some (i,len)) :
    (env base).code (base+BitVec.ofNat 64 o) = some (i.seenBy Observer.standard,base+BitVec.ofNat 64 (o+len)) :=
  ProcessorRun.code_at bs base Observer.standard o len i small dec

def pushed (s : State) (nx : W) (r : Loc) : State :=
  {reg := setAll s.reg [(4,s.reg 4-8)],mem := s.mem.write (s.reg 4-8) 8 [s.reg r],rip := nx}
def called (base : W) (s : State) : State :=
  {reg := setAll s.reg [(4,s.reg 4-8)],mem := s.mem.write (s.reg 4-8) 8 [base+83],rip := base+992}

private theorem step0 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+0) :
    step (env base) u s = some (pushed s (base+1) 3,⟨s.rip,s.reg 4-8,8,true,[]⟩) := by
  have h := decoded_at base 0 1 {mn := .s .push,ops := [.r 3 64]} (by decide) (by decide +kernel)
  change (env base).code (base+0) = some ({mn := .s .push,ops := [.r 3 64]},base+1) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4-8).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step1 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+1) :
    step (env base) u s = some (pushed s (base+2) 5,⟨s.rip,s.reg 4-8,8,true,[]⟩) := by
  have h := decoded_at base 1 1 {mn := .s .push,ops := [.r 5 64]} (by decide) (by decide +kernel)
  change (env base).code (base+1) = some ({mn := .s .push,ops := [.r 5 64]},base+2) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4-8).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step2 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+2) :
    step (env base) u s = some (move s (base+10) 4 (s.reg 4+(-136)),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 2 8 {mn := .s .lea,ops := [.r 4 64,.mem {base := some 4,disp := -136}]} (by decide) (by decide +kernel)
  change (env base).code (base+2) = some ({mn := .s .lea,ops := [.r 4 64,.mem {base := some 4,disp := -136}]},base+10) at h
  rw [step,pc,h,← pc]
  rfl

private theorem step10 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+10) :
    step (env base) u s = some (move s (base+13) 3 (s.reg 6),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 10 3 {mn := .s .mov,ops := [.r 3 64,.r 6 64]} (by decide) (by decide +kernel)
  change (env base).code (base+10) = some ({mn := .s .mov,ops := [.r 3 64,.r 6 64]},base+13) at h
  rw [step,pc,h,← pc]
  rfl

private theorem step13 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+13) :
    step (env base) u s = some (store s (base+21) (s.reg 4+128) (s.reg 2),⟨s.rip,s.reg 4+128,8,true,[]⟩) := by
  have h := decoded_at base 13 8 {mn := .s .mov,ops := [.mem {base := some 4,disp := 128,size := 8},.r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base+13) = some ({mn := .s .mov,ops := [.mem {base := some 4,disp := 128,size := 8},.r 2 64]},base+21) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4+128).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step21 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+21) :
    step (env base) u s = some (move s (base+24) 8 (s.mem.word (s.reg 7+0) 8 0),⟨s.rip,s.reg 7+0,8,false,[s.mem.word (s.reg 7+0) 8 0]⟩) := by
  have h := decoded_at base 21 3 {mn := .s .mov,ops := [.r 8 64,.mem {base := some 7,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+21) = some ({mn := .s .mov,ops := [.r 8 64,.mem {base := some 7,size := 8}]},base+24) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 7+0).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step24 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+24) :
    step (env base) u s = some (move s (base+28) 0 (s.mem.word (s.reg 7+8) 8 0),⟨s.rip,s.reg 7+8,8,false,[s.mem.word (s.reg 7+8) 8 0]⟩) := by
  have h := decoded_at base 24 4 {mn := .s .mov,ops := [.r 0 64,.mem {base := some 7,disp := 8,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+24) = some ({mn := .s .mov,ops := [.r 0 64,.mem {base := some 7,disp := 8,size := 8}]},base+28) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 7+8).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step28 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+28) :
    step (env base) u s = some (move s (base+32) 5 (s.mem.word (s.reg 7+16) 8 0),⟨s.rip,s.reg 7+16,8,false,[s.mem.word (s.reg 7+16) 8 0]⟩) := by
  have h := decoded_at base 28 4 {mn := .s .mov,ops := [.r 5 64,.mem {base := some 7,disp := 16,size := 8}]} (by decide) (by decide +kernel)
  change (env base).code (base+28) = some ({mn := .s .mov,ops := [.r 5 64,.mem {base := some 7,disp := 16,size := 8}]},base+32) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 7+16).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step32 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+32) :
    step (env base) u s = some (store s (base+36) (s.reg 4+0) (s.reg 8),⟨s.rip,s.reg 4+0,8,true,[]⟩) := by
  have h := decoded_at base 32 4 {mn := .s .mov,ops := [.mem {base := some 4,size := 8},.r 8 64]} (by decide) (by decide +kernel)
  change (env base).code (base+32) = some ({mn := .s .mov,ops := [.mem {base := some 4,size := 8},.r 8 64]},base+36) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4+0).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step36 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+36) :
    step (env base) u s = some (store s (base+41) (s.reg 4+8) (s.reg 0),⟨s.rip,s.reg 4+8,8,true,[]⟩) := by
  have h := decoded_at base 36 5 {mn := .s .mov,ops := [.mem {base := some 4,disp := 8,size := 8},.r 0 64]} (by decide) (by decide +kernel)
  change (env base).code (base+36) = some ({mn := .s .mov,ops := [.mem {base := some 4,disp := 8,size := 8},.r 0 64]},base+41) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4+8).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step41 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+41) :
    step (env base) u s = some (store s (base+46) (s.reg 4+16) (s.reg 5),⟨s.rip,s.reg 4+16,8,true,[]⟩) := by
  have h := decoded_at base 41 5 {mn := .s .mov,ops := [.mem {base := some 4,disp := 16,size := 8},.r 5 64]} (by decide) (by decide +kernel)
  change (env base).code (base+41) = some ({mn := .s .mov,ops := [.mem {base := some 4,disp := 16,size := 8},.r 5 64]},base+46) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4+16).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step46 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+46) :
    step (env base) u s = some (store s (base+51) (s.reg 4+32) (s.reg 8),⟨s.rip,s.reg 4+32,8,true,[]⟩) := by
  have h := decoded_at base 46 5 {mn := .s .mov,ops := [.mem {base := some 4,disp := 32,size := 8},.r 8 64]} (by decide) (by decide +kernel)
  change (env base).code (base+46) = some ({mn := .s .mov,ops := [.mem {base := some 4,disp := 32,size := 8},.r 8 64]},base+51) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4+32).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step51 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+51) :
    step (env base) u s = some (store s (base+56) (s.reg 4+40) (s.reg 0),⟨s.rip,s.reg 4+40,8,true,[]⟩) := by
  have h := decoded_at base 51 5 {mn := .s .mov,ops := [.mem {base := some 4,disp := 40,size := 8},.r 0 64]} (by decide) (by decide +kernel)
  change (env base).code (base+51) = some ({mn := .s .mov,ops := [.mem {base := some 4,disp := 40,size := 8},.r 0 64]},base+56) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4+40).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step56 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+56) :
    step (env base) u s = some (store s (base+61) (s.reg 4+48) (s.reg 5),⟨s.rip,s.reg 4+48,8,true,[]⟩) := by
  have h := decoded_at base 56 5 {mn := .s .mov,ops := [.mem {base := some 4,disp := 48,size := 8},.r 5 64]} (by decide) (by decide +kernel)
  change (env base).code (base+56) = some ({mn := .s .mov,ops := [.mem {base := some 4,disp := 48,size := 8},.r 5 64]},base+61) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4+48).toNat % 1 == 0) && true then some (_,_) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte]
  rfl

private theorem step61 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+61) :
    step (env base) u s = some (move s (base+66) 7 (s.reg 4+32),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 61 5 {mn := .s .lea,ops := [.r 7 64,.mem {base := some 4,disp := 32}]} (by decide) (by decide +kernel)
  change (env base).code (base+61) = some ({mn := .s .lea,ops := [.r 7 64,.mem {base := some 4,disp := 32}]},base+66) at h
  rw [step,pc,h,← pc]
  rfl

private theorem step66 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+66) :
    step (env base) u s = some (move s (base+69) 6 (s.reg 2),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 66 3 {mn := .s .mov,ops := [.r 6 64,.r 2 64]} (by decide) (by decide +kernel)
  change (env base).code (base+66) = some ({mn := .s .mov,ops := [.r 6 64,.r 2 64]},base+69) at h
  rw [step,pc,h,← pc]
  rfl

private theorem step69 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+69) :
    step (env base) u s = some (compareState s (base+72) 64 (s.reg 4) (s.reg 15),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 69 3 {mn := .s .cmp,ops := [.r 4 64,.r 15 64]} (by decide) (by decide +kernel)
  change (env base).code (base+69) = some ({mn := .s .cmp,ops := [.r 4 64,.r 15 64]},base+72) at h
  rw [step,pc,h,← pc]
  change (some (⟨setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 4) (s.reg 15) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 4) (s.reg 15) 0),(17,W.ofBool (s.reg 4-s.reg 15=0)),
    (18,W.ext (s.reg 4-s.reg 15) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

private theorem step72 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+72)
    (cc : s.reg 18 ^^^ s.reg 19 = 0) :
    step (env base) u s = some ({s with rip := base+78},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 72 6 {mn := .s (.jcc .l),ops := [.rel 190898]} (by decide) (by decide +kernel)
  change (env base).code (base+72) = some ({mn := .s (.jcc .l),ops := [.rel 190898]},base+78) at h
  rw [step,pc,h,← pc]
  change some ({s with rip := if s.reg 18 ^^^ s.reg 19 = 0 then base+78 else base+78+190898},_) = _
  rw [cc]
  rfl

private theorem step78 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+78) :
    step (env base) u s = some (called base s,⟨s.rip,s.reg 4-8,8,true,[]⟩) := by
  have h := decoded_at base 78 5 {mn := .s .call,ops := [.rel 909]} (by decide) (by decide +kernel)
  change (env base).code (base+78) = some ({mn := .s .call,ops := [.rel 909]},base+83) at h
  rw [step,pc,h,← pc]
  change (if ((s.reg 4-8).toNat % 1 == 0) && true then
    some (⟨setAll s.reg [(4,s.reg 4-8)],s.mem.write (s.reg 4-8) 8 [base+83],base+83+909⟩,
      ⟨s.rip,s.reg 4-8,8,true,[]⟩) else none : Option (State × Event)) = _
  simp only [Nat.mod_one,beq_self_eq_true,Bool.and_self,↓reduceIte,BitVec.add_assoc]
  rfl

def stacked (base : W) (s : State) : State :=
  let s1 := pushed s (base+1) 3
  let s2 := pushed s1 (base+2) 5
  let s3 := move s2 (base+10) 4 (s2.reg 4+(-136))
  let s4 := move s3 (base+13) 3 (s3.reg 6)
  store s4 (base+21) (s4.reg 4+128) (s4.reg 2)
def loaded (base : W) (s : State) : State :=
  let s5 := stacked base s
  let s6 := move s5 (base+24) 8 (s5.mem.word (s5.reg 7+0) 8 0)
  let s7 := move s6 (base+28) 0 (s6.mem.word (s6.reg 7+8) 8 0)
  move s7 (base+32) 5 (s7.mem.word (s7.reg 7+16) 8 0)
def filled (base : W) (s : State) : State :=
  let s8 := loaded base s
  let s9 := store s8 (base+36) (s8.reg 4+0) (s8.reg 8)
  let s10 := store s9 (base+41) (s9.reg 4+8) (s9.reg 0)
  let s11 := store s10 (base+46) (s10.reg 4+16) (s10.reg 5)
  let s12 := store s11 (base+51) (s11.reg 4+32) (s11.reg 8)
  let s13 := store s12 (base+56) (s12.reg 4+40) (s12.reg 0)
  store s13 (base+61) (s13.reg 4+48) (s13.reg 5)
def checked (base : W) (s : State) : State :=
  let s14 := filled base s
  let s15 := move s14 (base+66) 7 (s14.reg 4+32)
  let s16 := move s15 (base+69) 6 (s15.reg 2)
  compareState s16 (base+72) 64 (s16.reg 4) (s16.reg 15)

def raw (base : W) (s : State) : State := called base {checked base s with rip := base+78}


def saved (s : State) : Mem :=
  ((s.mem.write (s.reg 4-8) 8 [s.reg 3]).write (s.reg 4-16) 8 [s.reg 5]).write (s.reg 4-24) 8 [s.reg 2]
def field (s : State) (off : Nat) : W := s.mem.word (s.reg 7+BitVec.ofNat 64 off) 8 0
def words (s : State) : Mem :=
  let m := saved s
  let a := (m.write (s.reg 4-152) 8 [field s 0]).write (s.reg 4-144) 8 [field s 8]
  let b := (a.write (s.reg 4-136) 8 [field s 16]).write (s.reg 4-120) 8 [field s 0]
  (b.write (s.reg 4-112) 8 [field s 8]).write (s.reg 4-104) 8 [field s 16]
def memory (base : W) (s : State) : Mem := (words s).write (s.reg 4-160) 8 [base+83]
def output (base : W) (s : State) : State :=
  {reg := setAll s.reg [(0,field s 8),(3,s.reg 6),(4,s.reg 4-160),(5,field s 16),
    (6,s.reg 2),(7,s.reg 4-120),(8,field s 0),
    (16,Op.eval (.borrow 64) (s.reg 4-152) (s.reg 15) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 4-152) (s.reg 15) 0),
    (17,W.ofBool (s.reg 4-152-s.reg 15=0)),(18,W.ext (s.reg 4-152-s.reg 15) 63 1)]
   mem := memory base s
   rip := base+992}
def DescriptorSeparate (s : State) : Prop :=
  ∀ a ∈ [s.reg 4-8,s.reg 4-16,s.reg 4-24], ∀ off ∈ [0,8,16], ∀ j < 8,
    8 ≤ (s.reg 7+BitVec.ofNat 64 off+BitVec.ofNat 64 j-a).toNat
private theorem saved_field (s : State) (sep : DescriptorSeparate s) (off : Nat) (h : off ∈ [0,8,16]) :
    (saved s).word (s.reg 7+BitVec.ofNat 64 off) 8 0 = field s off := by
  unfold saved
  rw [ProcessorRun.word_outside _ _ _ _ (sep _ (by simp) off h),
    ProcessorRun.word_outside _ _ _ _ (sep _ (by simp) off h),
    ProcessorRun.word_outside _ _ _ _ (sep _ (by simp) off h)]
  rfl

private theorem stacked_exact (base : W) (s : State) : stacked base s =
    {reg := setAll s.reg [(3,s.reg 6),(4,s.reg 4-152)],mem := saved s,rip := base+21} := by
  have sub16 : s.reg 4-8-8 = s.reg 4-16 := by bv_omega
  have frame : s.reg 4-16+(-136) = s.reg 4-152 := by bv_omega
  have spill : s.reg 4-152+128 = s.reg 4-24 := by bv_omega
  simp only [stacked,pushed,move,store,setAll,Nat.reduceEqDiff,↓reduceIte,sub16,frame,spill,saved]
  congr 1
  funext l
  by_cases h3 : l = 3 <;> by_cases h4 : l = 4 <;> simp [h3,h4]

private theorem loaded_exact (base : W) (s : State) (sep : DescriptorSeparate s) : loaded base s =
    {reg := setAll s.reg [(3,s.reg 6),(4,s.reg 4-152),(8,field s 0),(0,field s 8),(5,field s 16)],
     mem := saved s,rip := base+32} := by
  rw [loaded,stacked_exact]
  simp only [move,setAll,Nat.reduceEqDiff,↓reduceIte]
  change ({reg := _,mem := saved s,rip := base+32} : State) = _
  have f0 := saved_field s sep 0 (by simp)
  have f8 := saved_field s sep 8 (by simp)
  have f16 := saved_field s sep 16 (by simp)
  change (saved s).word (s.reg 7+0) 8 0 = field s 0 at f0
  change (saved s).word (s.reg 7+8) 8 0 = field s 8 at f8
  change (saved s).word (s.reg 7+16) 8 0 = field s 16 at f16
  rw [f0,f8,f16]

private theorem filled_exact (base : W) (s : State) (sep : DescriptorSeparate s) : filled base s =
    {reg := (loaded base s).reg,mem := words s,rip := base+61} := by
  have a8 : s.reg 4-152+8 = s.reg 4-144 := by bv_omega
  have a16 : s.reg 4-152+16 = s.reg 4-136 := by bv_omega
  have a32 : s.reg 4-152+32 = s.reg 4-120 := by bv_omega
  have a40 : s.reg 4-152+40 = s.reg 4-112 := by bv_omega
  have a48 : s.reg 4-152+48 = s.reg 4-104 := by bv_omega
  simp only [filled,loaded_exact base s sep,store,setAll,Nat.reduceEqDiff,↓reduceIte,
    a8,a16,a32,a40,a48,words]
  rw [show s.reg 4-152+(0 : W) = s.reg 4-152 by bv_omega]

private theorem raw_exact (base : W) (s : State) (sep : DescriptorSeparate s) : raw base s = output base s := by
  have a32 : s.reg 4-152+32 = s.reg 4-120 := by bv_omega
  have call : s.reg 4-152-8 = s.reg 4-160 := by bv_omega
  simp only [raw,checked,filled_exact base s sep,loaded_exact base s sep,called,move,compareState,
    setAll,Nat.reduceEqDiff,↓reduceIte,trunc,a32,call]
  unfold output memory
  congr 1
  funext l
  by_cases h : l ∈ [0,3,4,5,6,7,8,16,17,18,19]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    simp only [setAll]
    simp_all only [↓reduceIte]


def StackRoom (s : State) : Prop :=
  160 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat < 2^63 ∧ (s.reg 15).toNat ≤ (s.reg 4).toNat-152
def addresses (s : State) : List W :=
  [s.reg 4-8,s.reg 4-16,s.reg 4-24,s.reg 4-152,s.reg 4-144,s.reg 4-136,
   s.reg 4-120,s.reg 4-112,s.reg 4-104,s.reg 4-160]
def Access (s : State) (e : Event) : Prop :=
  (e.size = 0 ∧ e.isStore = false) ∨ (e.size = 8 ∧
    e.addr ∈ if e.isStore then addresses s else [s.reg 7,s.reg 7+8,s.reg 7+16])
def Separate (base : W) (s : State) : Prop :=
  ∀ a ∈ addresses s, ∀ i < bs.length, 8 ≤ (base+BitVec.ofNat 64 i-a).toNat

private theorem run (base : W) (s : State) (pc : s.rip = base) (room : StackRoom s) (sep : DescriptorSeparate s) :
    RunWith (Access s) (env base) s (raw base s) := by
  have cc : (checked base s).reg 18 ^^^ (checked base s).reg 19 = 0 := by
    simp only [checked,filled_exact base s sep,loaded_exact base s sep,move,compareState,setAll,Nat.reduceEqDiff,↓reduceIte]
    change W.ext (s.reg 4-152-s.reg 15) 63 1 ^^^ Op.eval (.ovfSub 64) (s.reg 4-152) (s.reg 15) 0 = 0
    have val : (s.reg 4-152).toNat = (s.reg 4).toNat-152 := by
      rw [BitVec.toNat_sub]
      change (2^64-152+(s.reg 4).toNat)%2^64 = (s.reg 4).toNat-152
      have := (s.reg 4).isLt
      have := room.1
      omega
    apply ProcessorRun.comparison_safe
    · rw [val]; have := room.2.1; omega
    · rw [val]; exact room.2.2
  apply RunWith.trans (RunWith.one (fun u => step0 base _ u (by simpa using pc)) (by
    apply Or.inr
    refine ⟨rfl,?_⟩
    change s.reg 4-8 ∈ addresses s
    have addr : s.reg 4-8 = s.reg 4-8 := by bv_omega
    rw [addr]
    simp [addresses]))
  apply RunWith.trans (RunWith.one (fun u => step1 base _ u rfl) (by
    apply Or.inr
    refine ⟨rfl,?_⟩
    change s.reg 4-8-8 ∈ addresses s
    have addr : s.reg 4-8-8 = s.reg 4-16 := by bv_omega
    rw [addr]
    simp [addresses]))
  apply RunWith.trans (RunWith.one (fun u => step2 base _ u rfl) (by
    exact Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step10 base _ u rfl) (by
    exact Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step13 base _ u rfl) (by
    apply Or.inr
    refine ⟨rfl,?_⟩
    change s.reg 4-8-8+(-136)+128 ∈ addresses s
    have addr : s.reg 4-8-8+(-136)+128 = s.reg 4-24 := by bv_omega
    rw [addr]
    simp [addresses]))
  apply RunWith.trans (RunWith.one (fun u => step21 base _ u rfl) (by
    apply Or.inr
    refine ⟨rfl,?_⟩
    change s.reg 7+0 ∈ [s.reg 7,s.reg 7+8,s.reg 7+16]
    simp))
  apply RunWith.trans (RunWith.one (fun u => step24 base _ u rfl) (by
    apply Or.inr
    refine ⟨rfl,?_⟩
    change s.reg 7+8 ∈ [s.reg 7,s.reg 7+8,s.reg 7+16]
    simp))
  apply RunWith.trans (RunWith.one (fun u => step28 base _ u rfl) (by
    apply Or.inr
    refine ⟨rfl,?_⟩
    change s.reg 7+16 ∈ [s.reg 7,s.reg 7+8,s.reg 7+16]
    simp))
  apply RunWith.trans (RunWith.one (fun u => step32 base _ u rfl) (by
    apply Or.inr
    refine ⟨rfl,?_⟩
    change s.reg 4-8-8+(-136)+0 ∈ addresses s
    have addr : s.reg 4-8-8+(-136)+0 = s.reg 4-152 := by bv_omega
    rw [addr]
    simp [addresses]))
  apply RunWith.trans (RunWith.one (fun u => step36 base _ u rfl) (by
    apply Or.inr
    refine ⟨rfl,?_⟩
    change s.reg 4-8-8+(-136)+8 ∈ addresses s
    have addr : s.reg 4-8-8+(-136)+8 = s.reg 4-144 := by bv_omega
    rw [addr]
    simp [addresses]))
  apply RunWith.trans (RunWith.one (fun u => step41 base _ u rfl) (by
    apply Or.inr
    refine ⟨rfl,?_⟩
    change s.reg 4-8-8+(-136)+16 ∈ addresses s
    have addr : s.reg 4-8-8+(-136)+16 = s.reg 4-136 := by bv_omega
    rw [addr]
    simp [addresses]))
  apply RunWith.trans (RunWith.one (fun u => step46 base _ u rfl) (by
    apply Or.inr
    refine ⟨rfl,?_⟩
    change s.reg 4-8-8+(-136)+32 ∈ addresses s
    have addr : s.reg 4-8-8+(-136)+32 = s.reg 4-120 := by bv_omega
    rw [addr]
    simp [addresses]))
  apply RunWith.trans (RunWith.one (fun u => step51 base _ u rfl) (by
    apply Or.inr
    refine ⟨rfl,?_⟩
    change s.reg 4-8-8+(-136)+40 ∈ addresses s
    have addr : s.reg 4-8-8+(-136)+40 = s.reg 4-112 := by bv_omega
    rw [addr]
    simp [addresses]))
  apply RunWith.trans (RunWith.one (fun u => step56 base _ u rfl) (by
    apply Or.inr
    refine ⟨rfl,?_⟩
    change s.reg 4-8-8+(-136)+48 ∈ addresses s
    have addr : s.reg 4-8-8+(-136)+48 = s.reg 4-104 := by bv_omega
    rw [addr]
    simp [addresses]))
  apply RunWith.trans (RunWith.one (fun u => step61 base _ u rfl) (by
    exact Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step66 base _ u rfl) (by
    exact Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step69 base _ u rfl) (by
    exact Or.inl ⟨rfl,rfl⟩))
  apply RunWith.trans (RunWith.one (fun u => step72 base _ u rfl cc) (by
    exact Or.inl ⟨rfl,rfl⟩))
  exact RunWith.one (fun u => step78 base _ u rfl) (by
    apply Or.inr
    refine ⟨rfl,?_⟩
    change s.reg 4-8-8+(-136)-8 ∈ addresses s
    have addr : s.reg 4-8-8+(-136)-8 = s.reg 4-160 := by bv_omega
    rw [addr]
    simp [addresses])

theorem enters (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base)
    (room : StackRoom s) (descriptor : DescriptorSeparate s) (code : Separate base s) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (output base s,es) ∧
      ∀ e ∈ es, Access s e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,es,ran,safe⟩ := run base s pc room descriptor u
  have inside := ProcessorRun.run_inside bs base Observer.standard n u s _ es ran
  have miss e (he : e ∈ es) : Isa.Link.Misses (ProcessorRun.image bs) base e := by
    intro store i hi
    rcases safe e he with ⟨_,no⟩ | ⟨size,addr⟩
    · simp [store] at no
    · rw [store] at addr
      rw [size]
      exact Nat.not_lt.mpr (code e.addr addr i hi)
  have fetched := ProcessorRun.run_loaded bs base Observer.standard n u s _ es loaded ran miss
  rw [raw_exact base s descriptor] at fetched
  exact ⟨n,es,fetched,fun e he => ⟨safe e he,inside e he⟩⟩

-- Read back the constructed frame and preserve the caller's return word.
theorem stack (base : W) (s : State) :
    (memory base s).word (s.reg 4-8) 8 0 = s.reg 3 ∧
    (memory base s).word (s.reg 4-16) 8 0 = s.reg 5 ∧
    (memory base s).word (s.reg 4-24) 8 0 = s.reg 2 ∧
    (memory base s).word (s.reg 4-152) 8 0 = field s 0 ∧
    (memory base s).word (s.reg 4-144) 8 0 = field s 8 ∧
    (memory base s).word (s.reg 4-136) 8 0 = field s 16 ∧
    (memory base s).word (s.reg 4-120) 8 0 = field s 0 ∧
    (memory base s).word (s.reg 4-112) 8 0 = field s 8 ∧
    (memory base s).word (s.reg 4-104) 8 0 = field s 16 ∧
    (memory base s).word (s.reg 4-160) 8 0 = base+83 ∧
    (memory base s).word (s.reg 4) 8 0 = s.mem.word (s.reg 4) 8 0 := by
  unfold memory words saved
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩
  · rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    exact ProcessorRun.word_write _ _ _
  · rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    exact ProcessorRun.word_write _ _ _
  · rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    exact ProcessorRun.word_write _ _ _
  · rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    exact ProcessorRun.word_write _ _ _
  · rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    exact ProcessorRun.word_write _ _ _
  · rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    exact ProcessorRun.word_write _ _ _
  · rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    exact ProcessorRun.word_write _ _ _
  · rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    exact ProcessorRun.word_write _ _ _
  · rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    exact ProcessorRun.word_write _ _ _
  · exact ProcessorRun.word_write _ _ _
  · rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]
    rw [ProcessorRun.word_outside _ _ _ _ (by intro j hj; bv_omega)]

theorem original_byte (base : W) (s : State) (a : W)
    (separate : ∀ p ∈ addresses s, 8 ≤ (a-p).toNat) : (output base s).mem a = s.mem a := by
  change (memory base s) a = s.mem a
  have outside p (hp : p ∈ addresses s) : ¬ (a-p).toNat < 8 := Nat.not_lt.mpr (separate p hp)
  unfold memory words saved
  simp only [Mem.write]
  rw [ite_eq_right (outside (s.reg 4-160) (by simp [addresses]))]
  rw [ite_eq_right (outside (s.reg 4-104) (by simp [addresses]))]
  rw [ite_eq_right (outside (s.reg 4-112) (by simp [addresses]))]
  rw [ite_eq_right (outside (s.reg 4-120) (by simp [addresses]))]
  rw [ite_eq_right (outside (s.reg 4-136) (by simp [addresses]))]
  rw [ite_eq_right (outside (s.reg 4-144) (by simp [addresses]))]
  rw [ite_eq_right (outside (s.reg 4-152) (by simp [addresses]))]
  rw [ite_eq_right (outside (s.reg 4-24) (by simp [addresses]))]
  rw [ite_eq_right (outside (s.reg 4-16) (by simp [addresses]))]
  rw [ite_eq_right (outside (s.reg 4-8) (by simp [addresses]))]

theorem image_preserved (base : W) (s : State) (I : Image) (origin : W)
    (image : I.In origin s.mem)
    (code : ∀ a ∈ addresses s, ∀ i < I.bytes.length, 8 ≤ (origin+BitVec.ofNat 64 i-a).toNat) :
    I.In origin (output base s).mem := by
  intro i v hv
  exact (original_byte base s _ (fun a ha => code a ha i (List.getElem?_eq_some_iff.mp hv).1)).trans (image i v hv)

theorem loaded_image (base : W) (s : State)
    (image : (ProcessorRun.image bs).In base s.mem) (code : Separate base s) :
    (ProcessorRun.image bs).In base (output base s).mem :=
  image_preserved base s (ProcessorRun.image bs) base image code

#print axioms enters
#print axioms stack
#print axioms loaded_image
#print axioms image_preserved
end ProcessorCloneEnter
