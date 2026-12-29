-- SPDX-License-Identifier: Apache-2.0
import ProcessorCopy
open Isa Isa.Core Isa.X86
open ProcessorRun (compareState RunWith)
namespace ProcessorCopySelect
open ProcessorCopy (bs env)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write

def Access (e : Event) : Prop := e.size = 0 ∧ e.isStore = false
private theorem trunc (x : W) : W.ext x 0 64 = x := by
  simp only [W.ext,Nat.shiftRight_zero,Nat.mod_eq_of_lt x.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq]
private theorem decoded_at (base : W) (o len : Nat) (i : Instr)
    (small : o < 2^64) (dec : decode (bs.drop o) = some (i,len)) :
    (env base).code (base+BitVec.ofNat 64 o) = some (i.seenBy Observer.standard,base+BitVec.ofNat 64 (o+len)) :=
  ProcessorRun.code_at bs base Observer.standard o len i small dec

private theorem above (s : State) (nx k : W) :
    (compareState s nx 64 (s.reg 0) k).reg 16 ||| (compareState s nx 64 (s.reg 0) k).reg 17 = 0 ↔
      k.toNat < (s.reg 0).toNat := by
  by_cases gt : k.toNat < (s.reg 0).toNat
  · have ne : s.reg 0-k ≠ 0 := by bv_omega
    have no : ¬ (s.reg 0).toNat < k.toNat := by omega
    simp [compareState,setAll,Op.eval,trunc,W.ofBool,Nat.mod_eq_of_lt (s.reg 0).isLt,
      Nat.mod_eq_of_lt k.isLt,no,gt]
    exact ne
  · have le : (s.reg 0).toNat ≤ k.toNat := by omega
    by_cases lt : (s.reg 0).toNat < k.toNat
    · simp [compareState,setAll,Op.eval,trunc,W.ofBool,Nat.mod_eq_of_lt (s.reg 0).isLt,
        Nat.mod_eq_of_lt k.isLt,lt,gt,BitVec.or_eq_zero_iff]
    · have eq : s.reg 0=k := by apply BitVec.eq_of_toNat_eq; omega
      simp [compareState,setAll,Op.eval,trunc,W.ofBool,eq]

private theorem cmp131 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+131) :
    step (env base) u s = some (compareState s (base+135) 64 (s.reg 0) 16,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 131 4 {mn := .s .cmp,ops := [.r 0 64,.imm 16]} (by decide) (by decide +kernel)
  change (env base).code (base+131) = some ({mn := .s .cmp,ops := [.r 0 64,.imm 16]},base+135) at h
  rw [step,pc,h,← pc]
  change (some (⟨setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 0) 16 0),
    (19,Op.eval (.ovfSub 64) (s.reg 0) 16 0),(17,W.ofBool (s.reg 0-16=0)),
    (18,W.ext (s.reg 0-16) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

private theorem jump135 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+135) :
    step (env base) u s = some ({s with rip := if s.reg 16 ||| s.reg 17 = 0 then base+345 else base+141},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 135 6 {mn := .s (.jcc .a),ops := [.rel 204]} (by decide) (by decide +kernel)
  change (env base).code (base+135) = some ({mn := .s (.jcc .a),ops := [.rel 204]},base+141) at h
  rw [step,pc,h,← pc]
  change some ({s with rip := if W.ofBool (s.reg 16 ||| s.reg 17 = 0) = 0 then base+141 else base+141+204},_) = _
  by_cases h : s.reg 16 ||| s.reg 17 = 0 <;> simp only [W.ofBool,h,decide_true,decide_false,BitVec.add_assoc] <;> rfl

private theorem pair131 (base : W) (s : State) (pc : s.rip = base+131) :
    RunWith Access (env base) s (compareState s (if (s.reg 0).toNat ≤ 16 then base+141 else base+345) 64 (s.reg 0) 16) := by
  apply RunWith.trans (RunWith.one (fun u => cmp131 base s u pc) ⟨rfl,rfl⟩)
  have next := RunWith.one (fun u => jump135 base (compareState s (base+135) 64 (s.reg 0) 16) u rfl) (show Access ⟨base+135,0,0,false,[]⟩ from ⟨rfl,rfl⟩)
  have condition := above s (base+135) 16
  change (_ = 0 ↔ 16 < (s.reg 0).toNat) at condition
  simp only [condition] at next
  by_cases le : (s.reg 0).toNat ≤ 16
  · have no : ¬ 16 < (s.reg 0).toNat := by omega
    simpa only [le,no,↓reduceIte,compareState] using next
  · have gt : 16 < (s.reg 0).toNat := by omega
    simpa only [le,gt,↓reduceIte,compareState] using next

private theorem cmp141 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+141) :
    step (env base) u s = some (compareState s (base+145) 64 (s.reg 0) 3,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 141 4 {mn := .s .cmp,ops := [.r 0 64,.imm 3]} (by decide) (by decide +kernel)
  change (env base).code (base+141) = some ({mn := .s .cmp,ops := [.r 0 64,.imm 3]},base+145) at h
  rw [step,pc,h,← pc]
  change (some (⟨setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 0) 3 0),
    (19,Op.eval (.ovfSub 64) (s.reg 0) 3 0),(17,W.ofBool (s.reg 0-3=0)),
    (18,W.ext (s.reg 0-3) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

private theorem jump145 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+145) :
    step (env base) u s = some ({s with rip := if s.reg 16 ||| s.reg 17 = 0 then base+147 else base+253},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 145 2 {mn := .s (.jcc .be),ops := [.rel 106]} (by decide) (by decide +kernel)
  change (env base).code (base+145) = some ({mn := .s (.jcc .be),ops := [.rel 106]},base+147) at h
  rw [step,pc,h,← pc]
  change some ({s with rip := if s.reg 16 ||| s.reg 17 = 0 then base+147 else base+147+106},_) = _
  simp only [BitVec.add_assoc]
  rfl

private theorem pair141 (base : W) (s : State) (pc : s.rip = base+141) :
    RunWith Access (env base) s (compareState s (if (s.reg 0).toNat ≤ 3 then base+253 else base+147) 64 (s.reg 0) 3) := by
  apply RunWith.trans (RunWith.one (fun u => cmp141 base s u pc) ⟨rfl,rfl⟩)
  have next := RunWith.one (fun u => jump145 base (compareState s (base+145) 64 (s.reg 0) 3) u rfl) (show Access ⟨base+145,0,0,false,[]⟩ from ⟨rfl,rfl⟩)
  have condition := above s (base+145) 3
  change (_ = 0 ↔ 3 < (s.reg 0).toNat) at condition
  simp only [condition] at next
  by_cases le : (s.reg 0).toNat ≤ 3
  · have no : ¬ 3 < (s.reg 0).toNat := by omega
    simpa only [le,no,↓reduceIte,compareState] using next
  · have gt : 3 < (s.reg 0).toNat := by omega
    simpa only [le,gt,↓reduceIte,compareState] using next

private theorem cmp147 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+147) :
    step (env base) u s = some (compareState s (base+151) 64 (s.reg 0) 7,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 147 4 {mn := .s .cmp,ops := [.r 0 64,.imm 7]} (by decide) (by decide +kernel)
  change (env base).code (base+147) = some ({mn := .s .cmp,ops := [.r 0 64,.imm 7]},base+151) at h
  rw [step,pc,h,← pc]
  change (some (⟨setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 0) 7 0),
    (19,Op.eval (.ovfSub 64) (s.reg 0) 7 0),(17,W.ofBool (s.reg 0-7=0)),
    (18,W.ext (s.reg 0-7) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

private theorem jump151 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+151) :
    step (env base) u s = some ({s with rip := if s.reg 16 ||| s.reg 17 = 0 then base+157 else base+329},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 151 6 {mn := .s (.jcc .be),ops := [.rel 172]} (by decide) (by decide +kernel)
  change (env base).code (base+151) = some ({mn := .s (.jcc .be),ops := [.rel 172]},base+157) at h
  rw [step,pc,h,← pc]
  change some ({s with rip := if s.reg 16 ||| s.reg 17 = 0 then base+157 else base+157+172},_) = _
  simp only [BitVec.add_assoc]
  rfl

private theorem pair147 (base : W) (s : State) (pc : s.rip = base+147) :
    RunWith Access (env base) s (compareState s (if (s.reg 0).toNat ≤ 7 then base+329 else base+157) 64 (s.reg 0) 7) := by
  apply RunWith.trans (RunWith.one (fun u => cmp147 base s u pc) ⟨rfl,rfl⟩)
  have next := RunWith.one (fun u => jump151 base (compareState s (base+151) 64 (s.reg 0) 7) u rfl) (show Access ⟨base+151,0,0,false,[]⟩ from ⟨rfl,rfl⟩)
  have condition := above s (base+151) 7
  change (_ = 0 ↔ 7 < (s.reg 0).toNat) at condition
  simp only [condition] at next
  by_cases le : (s.reg 0).toNat ≤ 7
  · have no : ¬ 7 < (s.reg 0).toNat := by omega
    simpa only [le,no,↓reduceIte,compareState] using next
  · have gt : 7 < (s.reg 0).toNat := by omega
    simpa only [le,gt,↓reduceIte,compareState] using next

private theorem cmp345 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+345) :
    step (env base) u s = some (compareState s (base+349) 64 (s.reg 0) 32,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 345 4 {mn := .s .cmp,ops := [.r 0 64,.imm 32]} (by decide) (by decide +kernel)
  change (env base).code (base+345) = some ({mn := .s .cmp,ops := [.r 0 64,.imm 32]},base+349) at h
  rw [step,pc,h,← pc]
  change (some (⟨setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 0) 32 0),
    (19,Op.eval (.ovfSub 64) (s.reg 0) 32 0),(17,W.ofBool (s.reg 0-32=0)),
    (18,W.ext (s.reg 0-32) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

private theorem jump349 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+349) :
    step (env base) u s = some ({s with rip := if s.reg 16 ||| s.reg 17 = 0 then base+351 else base+464},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 349 2 {mn := .s (.jcc .be),ops := [.rel 113]} (by decide) (by decide +kernel)
  change (env base).code (base+349) = some ({mn := .s (.jcc .be),ops := [.rel 113]},base+351) at h
  rw [step,pc,h,← pc]
  change some ({s with rip := if s.reg 16 ||| s.reg 17 = 0 then base+351 else base+351+113},_) = _
  simp only [BitVec.add_assoc]
  rfl

private theorem pair345 (base : W) (s : State) (pc : s.rip = base+345) :
    RunWith Access (env base) s (compareState s (if (s.reg 0).toNat ≤ 32 then base+464 else base+351) 64 (s.reg 0) 32) := by
  apply RunWith.trans (RunWith.one (fun u => cmp345 base s u pc) ⟨rfl,rfl⟩)
  have next := RunWith.one (fun u => jump349 base (compareState s (base+349) 64 (s.reg 0) 32) u rfl) (show Access ⟨base+349,0,0,false,[]⟩ from ⟨rfl,rfl⟩)
  have condition := above s (base+349) 32
  change (_ = 0 ↔ 32 < (s.reg 0).toNat) at condition
  simp only [condition] at next
  by_cases le : (s.reg 0).toNat ≤ 32
  · have no : ¬ 32 < (s.reg 0).toNat := by omega
    simpa only [le,no,↓reduceIte,compareState] using next
  · have gt : 32 < (s.reg 0).toNat := by omega
    simpa only [le,gt,↓reduceIte,compareState] using next

private theorem cmp351 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+351) :
    step (env base) u s = some (compareState s (base+355) 64 (s.reg 0) 64,⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 351 4 {mn := .s .cmp,ops := [.r 0 64,.imm 64]} (by decide) (by decide +kernel)
  change (env base).code (base+351) = some ({mn := .s .cmp,ops := [.r 0 64,.imm 64]},base+355) at h
  rw [step,pc,h,← pc]
  change (some (⟨setAll s.reg [(16,Op.eval (.borrow 64) (s.reg 0) 64 0),
    (19,Op.eval (.ovfSub 64) (s.reg 0) 64 0),(17,W.ofBool (s.reg 0-64=0)),
    (18,W.ext (s.reg 0-64) 63 1)],s.mem,_⟩,_) : Option (State × Event)) = _
  simp only [compareState,trunc]
  rfl

private theorem jump355 (base : W) (s : State) (u : Loc → W) (pc : s.rip = base+355) :
    step (env base) u s = some ({s with rip := if s.reg 16 ||| s.reg 17 = 0 then base+361 else base+491},⟨s.rip,0,0,false,[]⟩) := by
  have h := decoded_at base 355 6 {mn := .s (.jcc .be),ops := [.rel 130]} (by decide) (by decide +kernel)
  change (env base).code (base+355) = some ({mn := .s (.jcc .be),ops := [.rel 130]},base+361) at h
  rw [step,pc,h,← pc]
  change some ({s with rip := if s.reg 16 ||| s.reg 17 = 0 then base+361 else base+361+130},_) = _
  simp only [BitVec.add_assoc]
  rfl

private theorem pair351 (base : W) (s : State) (pc : s.rip = base+351) :
    RunWith Access (env base) s (compareState s (if (s.reg 0).toNat ≤ 64 then base+491 else base+361) 64 (s.reg 0) 64) := by
  apply RunWith.trans (RunWith.one (fun u => cmp351 base s u pc) ⟨rfl,rfl⟩)
  have next := RunWith.one (fun u => jump355 base (compareState s (base+355) 64 (s.reg 0) 64) u rfl) (show Access ⟨base+355,0,0,false,[]⟩ from ⟨rfl,rfl⟩)
  have condition := above s (base+355) 64
  change (_ = 0 ↔ 64 < (s.reg 0).toNat) at condition
  simp only [condition] at next
  by_cases le : (s.reg 0).toNat ≤ 64
  · have no : ¬ 64 < (s.reg 0).toNat := by omega
    simpa only [le,no,↓reduceIte,compareState] using next
  · have gt : 64 < (s.reg 0).toNat := by omega
    simpa only [le,gt,↓reduceIte,compareState] using next

private theorem count (s : State) (nx k : W) :
    (compareState s nx 64 (s.reg 0) k).reg 0 = s.reg 0 := by
  simp [compareState,setAll]
private theorem replace_compare (s : State) (p q a b : W) :
    compareState (compareState s p 64 (s.reg 0) a) q 64 (s.reg 0) b =
      compareState s q 64 (s.reg 0) b := by
  simp only [compareState,setAll]
  congr 1
  funext l
  by_cases h16 : l=16 <;> by_cases h17 : l=17 <;> by_cases h18 : l=18 <;>
    by_cases h19 : l=19 <;> simp_all

def target (s : State) : Nat :=
  if (s.reg 0).toNat ≤ 16 then 157 else if (s.reg 0).toNat ≤ 32 then 464
    else if (s.reg 0).toNat ≤ 64 then 491 else 361
def limit (s : State) : W :=
  if (s.reg 0).toNat ≤ 16 then 7 else if (s.reg 0).toNat ≤ 32 then 32 else 64
def output (base : W) (s : State) : State :=
  compareState s (base+BitVec.ofNat 64 (target s)) 64 (s.reg 0) (limit s)

theorem low (base : W) (s : State) (l : Loc) (h : l < 16) :
    (output base s).reg l = s.reg l := by
  have a : l ≠ 16 := by intro eq; subst l; exact (by decide : ¬ (16 : Loc) < 16) h
  have b : l ≠ 17 := by intro eq; subst l; exact (by decide : ¬ (17 : Loc) < 16) h
  have c : l ≠ 18 := by intro eq; subst l; exact (by decide : ¬ (18 : Loc) < 16) h
  have d : l ≠ 19 := by intro eq; subst l; exact (by decide : ¬ (19 : Loc) < 16) h
  simp [output,ProcessorRun.compareState,setAll,a,b,c,d]

private theorem run (base : W) (s : State) (pc : s.rip = base+131)
    (lo : 8 ≤ (s.reg 0).toNat) : RunWith Access (env base) s (output base s) := by
  by_cases small : (s.reg 0).toNat ≤ 16
  · have a : RunWith Access (env base) s (compareState s (base+141) 64 (s.reg 0) 16) := by
      simpa only [small,↓reduceIte] using pair131 base s pc
    have no3 : ¬ (s.reg 0).toNat ≤ 3 := by omega
    have b : RunWith Access (env base) (compareState s (base+141) 64 (s.reg 0) 16)
        (compareState s (base+147) 64 (s.reg 0) 3) := by
      simpa only [count,no3,↓reduceIte,replace_compare] using
        pair141 base (compareState s (base+141) 64 (s.reg 0) 16) rfl
    have no7 : ¬ (s.reg 0).toNat ≤ 7 := by omega
    have c : RunWith Access (env base) (compareState s (base+147) 64 (s.reg 0) 3)
        (compareState s (base+157) 64 (s.reg 0) 7) := by
      simpa only [count,no7,↓reduceIte,replace_compare] using
        pair147 base (compareState s (base+147) 64 (s.reg 0) 3) rfl
    simp only [output,target,limit,small,↓reduceIte]
    change RunWith Access (env base) s (compareState s (base+157) 64 (s.reg 0) 7)
    exact RunWith.trans a (RunWith.trans b c)
  · have a : RunWith Access (env base) s (compareState s (base+345) 64 (s.reg 0) 16) := by
      simpa only [small,↓reduceIte] using pair131 base s pc
    by_cases medium : (s.reg 0).toNat ≤ 32
    · have b : RunWith Access (env base) (compareState s (base+345) 64 (s.reg 0) 16)
          (compareState s (base+464) 64 (s.reg 0) 32) := by
        simpa only [count,medium,↓reduceIte,replace_compare] using
          pair345 base (compareState s (base+345) 64 (s.reg 0) 16) rfl
      simp only [output,target,limit,small,medium,↓reduceIte]
      change RunWith Access (env base) s (compareState s (base+464) 64 (s.reg 0) 32)
      exact RunWith.trans a b
    · have b : RunWith Access (env base) (compareState s (base+345) 64 (s.reg 0) 16)
          (compareState s (base+351) 64 (s.reg 0) 32) := by
        simpa only [count,medium,↓reduceIte,replace_compare] using
          pair345 base (compareState s (base+345) 64 (s.reg 0) 16) rfl
      have c : RunWith Access (env base) (compareState s (base+351) 64 (s.reg 0) 32)
          (compareState s (if (s.reg 0).toNat ≤ 64 then base+491 else base+361) 64 (s.reg 0) 64) := by
        simpa only [count,replace_compare] using
          pair351 base (compareState s (base+351) 64 (s.reg 0) 32) rfl
      have all := RunWith.trans a (RunWith.trans b c)
      by_cases last : (s.reg 0).toNat ≤ 64
      · simp only [output,target,limit,small,medium,last,↓reduceIte]
        change RunWith Access (env base) s (compareState s (base+491) 64 (s.reg 0) 64)
        simpa only [last,↓reduceIte] using all
      · simp only [output,target,limit,small,medium,last,↓reduceIte]
        change RunWith Access (env base) s (compareState s (base+361) 64 (s.reg 0) 64)
        simpa only [last,↓reduceIte] using all

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (image : (ProcessorRun.image bs).In base s.mem) (pc : s.rip = base+131)
    (lo : 8 ≤ (s.reg 0).toNat) :
    ∃ n es, runM X86.fetch Observer.standard n u s = some (output base s,es) ∧
      ∀ e ∈ es, Access e ∧ (ProcessorRun.image bs).Runs base e := by
  obtain ⟨n,es,ran,safe⟩ := run base s pc lo u
  have inside := ProcessorRun.run_inside bs base Observer.standard n u s _ es ran
  have miss e (he : e ∈ es) : Isa.Link.Misses (ProcessorRun.image bs) base e := by
    intro store
    have no := (safe e he).2
    simp [store] at no
  have fetched := ProcessorRun.run_loaded bs base Observer.standard n u s _ es image ran miss
  exact ⟨n,es,fetched,fun e he => ⟨safe e he,inside e he⟩⟩

#print axioms result
end ProcessorCopySelect
