-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopyLoop
open Isa Isa.Core Isa.X86
open ProcessorRun (RunWith)
namespace ProcessorCopyWideMachine
open ProcessorCopy (bs env)
open ProcessorCopyLarge (prepared compared finished)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write
private theorem fin2 : ((2 : Fin 16) : Nat) = 2 := rfl
private theorem fin3 : ((3 : Fin 16) : Nat) = 3 := rfl
private theorem fin4 : ((4 : Fin 16) : Nat) = 4 := rfl
private theorem fin5 : ((5 : Fin 16) : Nat) = 5 := rfl
attribute [local simp] fin2 fin3 fin4 fin5
private theorem decoded_at (base : W) (o len : Nat) (i : Instr)
    (small : o < 2^64) (dec : decode (bs.drop o) = some (i,len)) :
    (env base).code (base+BitVec.ofNat 64 o) = some (i.seenBy Observer.standard,base+BitVec.ofNat 64 (o+len)) :=
  ProcessorRun.code_at bs base Observer.standard o len i small dec

def moved (s : State) (nx : W) : State := {s with reg := setAll s.reg [(7,s.reg 1)],rip := nx}
def masked (s : State) (nx : W) : State :=
  let value := W.ext (s.reg 7) 0 32 &&& 31
  {s with reg := setAll s.reg [(7,W.ext value 0 32),(16,0),(19,0),
    (17,W.ofBool (W.ext value 0 32=0)),(18,W.ext value 31 1)],rip := nx}
def initialized (s : State) (nx : W) : State := {s with reg := setAll s.reg [(0,64)],rip := nx}
def aligned (s : State) (nx : W) : State :=
  {s with reg := setAll s.reg [(0,s.reg 0-s.reg 7),(16,Op.eval (.borrow 64) (s.reg 0) (s.reg 7) 0),
    (19,Op.eval (.ovfSub 64) (s.reg 0) (s.reg 7) 0),(17,W.ofBool (s.reg 0-s.reg 7=0)),
    (18,W.ext (s.reg 0-s.reg 7) 63 1)],rip := nx}

private theorem step385 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+385) :
    step (env base) u s = some (compared s (base+392),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 385 7 {mn := .s .cmp,ops := [.r 0 64,.imm 128]} (by decide) (by decide +kernel)
  change (env base).code (base+385) = some ({mn := .s .cmp,ops := [.r 0 64,.imm 128]},base+392) at h
  rw [step,pc,h,← pc]
  rfl

private theorem step392 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+392)
    (noJump : s.reg 16 ||| s.reg 17 = 0) :
    step (env base) u s = some ({s with rip := base+394},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 392 2 {mn := .s (.jcc .be),ops := [.rel 45]} (by decide) (by decide +kernel)
  change (env base).code (base+392) = some ({mn := .s (.jcc .be),ops := [.rel 45]},base+394) at h
  rw [step,pc,h,← pc]
  change some ({s with rip := if s.reg 16 ||| s.reg 17 = 0 then base+394 else base+394+45},_) = _
  rw [ite_eq_left noJump]
  rfl

private theorem step394 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+394) :
    step (env base) u s = some (moved s (base+397),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 394 3 {mn := .s .mov,ops := [.r 7 64,.r 1 64]} (by decide) (by decide +kernel)
  change (env base).code (base+394) = some ({mn := .s .mov,ops := [.r 7 64,.r 1 64]},base+397) at h
  rw [step,pc,h,← pc]
  rfl

private theorem step397 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+397) :
    step (env base) u s = some (masked s (base+400),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 397 3 {mn := .s .and,ops := [.r 7 32,.imm 31]} (by decide) (by decide +kernel)
  change (env base).code (base+397) = some ({mn := .s .and,ops := [.r 7 32,.imm 31]},base+400) at h
  rw [step,pc,h,← pc]
  rfl

private theorem step400 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+400) :
    step (env base) u s = some (initialized s (base+405),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 400 5 {mn := .s .mov,ops := [.r 0 32,.imm 64]} (by decide) (by decide +kernel)
  change (env base).code (base+400) = some ({mn := .s .mov,ops := [.r 0 32,.imm 64]},base+405) at h
  rw [step,pc,h,← pc]
  rfl

private theorem step405 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+405) :
    step (env base) u s = some (aligned s (base+408),⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 405 3 {mn := .s .sub,ops := [.r 0 64,.r 7 64]} (by decide) (by decide +kernel)
  change (env base).code (base+405) = some ({mn := .s .sub,ops := [.r 0 64,.r 7 64]},base+408) at h
  rw [step,pc,h,← pc]
  rfl

def alignment (base : W) (s : State) : State :=
  let a := moved s (base+397)
  let b := masked a (base+400)
  let c := initialized b (base+405)
  aligned c (base+408)

def setup (base : W) (s : State) : State :=
  alignment base (compared (prepared base s) (base+394))

theorem alignment_state (base : W) (s : State) : alignment base s =
    let q := W.ext (W.ext (s.reg 1) 0 32 &&& 31) 0 32
    let x := 64-q
    {reg := setAll s.reg [(7,q),(0,x),(16,Op.eval (.borrow 64) 64 q 0),
      (19,Op.eval (.ovfSub 64) 64 q 0),(17,W.ofBool (x=0)),(18,W.ext x 63 1)],
     mem := s.mem,rip := base+408} := by
  change ({reg := (alignment base s).reg,mem := s.mem,rip := base+408} : State) = _
  congr 1
  funext l
  simp [alignment,aligned,initialized,masked,moved,setAll]
  by_cases a : l = 18 <;> by_cases b : l = 17 <;> by_cases c : l = 19 <;> by_cases d : l = 16 <;>
    by_cases e : l = 0 <;> by_cases f : l = 7 <;> simp only [a,b,c,d,e,f,↓reduceIte,Nat.reduceEqDiff]

private theorem noJump (s : State) (nx : W) (large : 128 < (s.reg 0).toNat) :
    (compared s nx).reg 16 ||| (compared s nx).reg 17 = 0 := by
  have no : ¬ (s.reg 0).toNat < 128 := by omega
  have nonzero : s.reg 0-128 ≠ 0 := by
    intro equal
    have eq := BitVec.sub_eq_iff_eq_add.mp equal
    have value := congrArg BitVec.toNat eq
    change (s.reg 0).toNat = 128 at value
    omega
  simp [compared,setAll,Op.eval,W.ofBool,Nat.mod_eq_of_lt (s.reg 0).isLt,no]
  exact nonzero

private def Empty (e : Event) : Prop := e.size = 0 ∧ e.isStore = false

private theorem choose_run (base : W) (s : State) (pc : s.rip = base+385)
    (large : 128 < (s.reg 0).toNat) :
    RunWith Empty (env base) s (compared s (base+394)) := by
  apply RunWith.trans (RunWith.one (fun u => step385 base s u pc) ⟨rfl,rfl⟩)
  exact RunWith.one (fun u => step392 base (compared s (base+392)) u rfl
    (noJump s (base+392) large)) ⟨rfl,rfl⟩

private theorem alignment_run (base : W) (s : State) (pc : s.rip = base+394) :
    RunWith Empty (env base) s (alignment base s) := by
  apply RunWith.trans (RunWith.one (fun u => step394 base s u pc) ⟨rfl,rfl⟩)
  apply RunWith.trans (RunWith.one (fun u => step397 base _ u rfl) ⟨rfl,rfl⟩)
  apply RunWith.trans (RunWith.one (fun u => step400 base _ u rfl) ⟨rfl,rfl⟩)
  exact RunWith.one (fun u => step405 base _ u rfl) ⟨rfl,rfl⟩

private theorem widen (s : State) {base : W} {a b : State}
    (run : RunWith Empty (env base) a b) : RunWith (ProcessorCopyLarge.Access s) (env base) a b := by
  intro u
  obtain ⟨n,es,ran,safe⟩ := run u
  exact ⟨n,es,ran,fun e he => Or.inl (safe e he)⟩

theorem setup_run (base : W) (s : State) (pc : s.rip = base+361) (large : 128 < (s.reg 0).toNat) :
    RunWith (ProcessorCopyLarge.Access s) (env base) s (setup base s) := by
  have high : 128 < ((prepared base s).reg 0).toNat := by
    simpa [prepared,ProcessorCopyLarge.shifted,ProcessorCopyVector.loaded,setAll,Loc.v] using large
  exact RunWith.trans (ProcessorCopyLarge.prepare_run base s pc)
    (RunWith.trans (widen s (choose_run base (prepared base s) rfl high))
      (widen s (alignment_run base (compared (prepared base s) (base+394)) rfl)))

private theorem mask_nat (x : W) : (W.ext (W.ext x 0 32 &&& 31) 0 32).toNat = x.toNat%32 := by
  simp only [W.ext,Nat.shiftRight_zero,BitVec.toNat_ofNat,BitVec.toNat_and]
  change (((x.toNat%2^32)%2^64 &&& (2^5-1))%2^32)%2^64 = x.toNat%32
  rw [Nat.and_two_pow_sub_one_eq_mod]
  change ((((x.toNat%2^32)%2^64)%32)%2^32)%2^64 = x.toNat%32
  rw [Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2^64),Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 2^32)]
  have h := Nat.mod_lt x.toNat (by decide : 0 < 32)
  rw [Nat.mod_eq_of_lt (by omega : x.toNat%32 < 2^32),Nat.mod_eq_of_lt (by omega : x.toNat%32 < 2^64)]

def start (s : State) : Nat := 64-(s.reg 1).toNat%32
def count (s : State) : Nat := ((s.reg 0).toNat-1-start s)/64

theorem setup_index (base : W) (s : State) : ((setup base s).reg 0).toNat = start s := by
  simp only [setup,alignment,aligned,initialized,masked,moved,compared,setAll,Nat.reduceEqDiff,↓reduceIte]
  have low : (prepared base s).reg 1 = s.reg 1 := by
    simp [prepared,ProcessorCopyLarge.shifted,ProcessorCopyVector.loaded,setAll,Loc.v]
  rw [low,BitVec.toNat_sub,mask_nat]
  change (2^64-(s.reg 1).toNat%32+64)%2^64 = 64-(s.reg 1).toNat%32
  omega

theorem setup_memory (base : W) (s : State) : (setup base s).mem = s.mem := rfl

theorem setup_tail (base : W) (s : State) : (setup base s).reg 2 = s.reg 0+(-64) := by
  simp [setup,alignment,aligned,initialized,masked,moved,compared,prepared,ProcessorCopyLarge.shifted,ProcessorCopyVector.loaded,setAll,Loc.v]

theorem setup_register (base : W) (s : State) (l : Loc)
    (keep : l ∉ [0,7,16,17,18,19]) : (setup base s).reg l = (prepared base s).reg l := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
  simp only [setup,alignment,aligned,initialized,masked,moved,compared,setAll,
    keep.1,keep.2.1,keep.2.2.1,keep.2.2.2.1,keep.2.2.2.2.1,keep.2.2.2.2.2,↓reduceIte]

theorem start_bounds (s : State) : 33 ≤ start s ∧ start s ≤ 64 := by unfold start; omega

theorem count_bounds (s : State) (large : 128 < (s.reg 0).toNat) :
    0 < count s ∧ start s+64*count s < (s.reg 0).toNat ∧
    start s+64*(count s-1) < (s.reg 0).toNat-64 ∧
    (s.reg 0).toNat-64 ≤ start s+64*count s := by
  have := start_bounds s
  unfold count
  omega

#print axioms alignment_state
#print axioms setup_run
#print axioms setup_index
#print axioms count_bounds
end ProcessorCopyWideMachine
