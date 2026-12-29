-- SPDX-License-Identifier: Apache-2.0
import Isa.Sym.Sound
import Isa.LinkSound
import Isa.AbiLemmas

namespace ProcessorResize
open Isa Isa.Core Isa.X86 Isa.Sym
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
-- INPUTS

def scan : Nat → Nat → List Byte → List (Nat × Nat × Instr)
  | 0, _, _ => []
  | n+1, off, bytes => match X86.decode bytes with
    | none => []
    | some (ins,len) => (off,len,ins)::scan n (off+len) (bytes.drop len)
def rows := scan bs.length 0 bs
def offsets := rows.map (·.1)
def instr (r : Nat × Nat × Instr) : Instr :=
  {r.2.2 with ops := r.2.2.ops.map fun o => match o with
    | .rel d =>
      let target := (BitVec.ofNat 64 (r.1+r.2.1)+d).toNat
      if offsets.contains target then .label (.code (offsets.idxOf target)) else .rel d
    | o => o}
def prog : Program := ⟨rows.map instr,[],[]⟩
def img : Image := ⟨false,bs,offsets++[bs.length],[]⟩

theorem linked (base : W) : Link.Linked prog img Observer.standard base :=
  Link.Linked.ofParts 48 1 (by decide +kernel) (by decide +kernel) nofun
    fun j hj => by
      have : j = 0 := by omega
      subst j
      decide +kernel

def job : Job := {
  entry := 0, regions := [⟨0,0,8,false⟩], aligns := [],
  pre := [(.reg 4,.ptr 0 0),(.cell 0 0,.inp 2),(.reg 1,.inp 0),(.reg 8,.inp 1)],
  nArg := 2, pub := [0,1], outs := [.reg 0,.reg 2], steps := 11, uses := [], path := [true,true] }

-- Both rejection paths return the same tag and preserve the same frame.
def rejectedContract : Contract :=
{ entry := 0,
   regions := [{ base := 0, lo := 0, hi := 8, w := false }],
   aligns := [],
   pre := [(.reg 4, .ptr 0 0),
           (.cell 0 0, .inp 2),
           (.reg 1, .inp 0),
           (.reg 8, .inp 1)],
   post := [(.reg 0, .out 0),
            (.reg 2, .out 1),
            (.reg 1, .inp 0),
            (.reg 4, .ptr 0 8),
            (.reg 8, .inp 1),
            (.reg 10, .any),
            (.reg 16, .c 0),
            (.reg 17, .c 1),
            (.reg 18, .c 0),
            (.reg 19, .c 0)],
   exit := .inp 2,
   pub := [0, 1] }

-- Literal path certificates are checked against the decoded instructions.
def highCert : Contract × Fn :=
(rejectedContract,
 { nIn := 2,
   body := [.op .sub (.n 0) (.c 0x0000000000008001#64) (.c 0),
            .op (.borrow 64) (.n 0) (.c 0x0000000000008001#64) (.c 0),
            .op .mux (.n 3) (.n 1) (.c 0xffffffffffffffff#64),
            .op .sub (.n 4) (.c 0x0000000000008000#64) (.c 0),
            .op (.borrow 64) (.n 4) (.c 0x0000000000008000#64) (.c 0),
            .op .eqz (.n 5) (.c 0) (.c 0),
            .op .or (.n 6) (.n 7) (.c 0),
            .op .eqz (.n 8) (.c 0) (.c 0),
            .assert (.n 9),
            .cat [{ src := .n 0, lo := 63, len := 1 }],
            .assert (.n 10)],
   outs := [.c 1, .c 0] })

def productCert : Contract × Fn :=
(rejectedContract,
 { nIn := 2,
   body := [.op .sub (.n 0) (.c 0x0000000000008001#64) (.c 0),
            .op (.borrow 64) (.n 0) (.c 0x0000000000008001#64) (.c 0),
            .op .mux (.n 3) (.n 1) (.c 0xffffffffffffffff#64),
            .op .sub (.n 4) (.c 0x0000000000008000#64) (.c 0),
            .op (.borrow 64) (.n 4) (.c 0x0000000000008000#64) (.c 0),
            .op .eqz (.n 5) (.c 0) (.c 0),
            .op .or (.n 6) (.n 7) (.c 0),
            .op .eqz (.n 8) (.c 0) (.c 0),
            .assert (.n 9),
            .cat [{ src := .n 0, lo := 63, len := 1 }],
            .op .eqz (.n 10) (.c 0) (.c 0),
            .assert (.n 11),
            .op .eqz (.n 1) (.c 0) (.c 0),
            .op .eqz (.n 12) (.c 0) (.c 0),
            .assert (.n 13),
            .op
              .div2 (.c 0) (.c 0x7fffffffffffffff#64) (.n 1),
            .op
              .rem2 (.c 0) (.c 0x7fffffffffffffff#64) (.n 1),
            .op
              .ltu (.c 0) (.n 1) (.c 0),
            .assert (.n 16),
            .op .sub (.n 0) (.n 14) (.c 0),
            .op (.borrow 64) (.n 0) (.n 14) (.c 0),
            .op .eqz (.n 17) (.c 0) (.c 0),
            .op .or (.n 18) (.n 19) (.c 0),
            .op .eqz (.n 20) (.c 0) (.c 0),
            .assert (.n 21)],
   outs := [.c 1, .c 0] })

def calls : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
def cert (i : Fin 2) : Contract × Fn := if i.val = 0 then highCert else productCert
def pathJob (i : Fin 2) : Job := if i.val = 0 then job else
  {job with steps := 18, path := [true,false,false,true]}
theorem checked_paths : ∀ i, check prog (pathJob i) = some (cert i) := by decide +kernel
theorem valid_path (i : Fin 2) : img.Valid (fun x => x.toNat % 1 = 0)
    Observer.standard (cert i).1 ((cert i).2.eval calls) ((cert i).2.Pre calls) := by
  apply Link.valid (p := prog) (o := Observer.standard)
    (by decide +kernel) (by simp) (by decide +kernel)
    (Link.fits_ok (I := img) (al := 1) (by decide +kernel))
    (fun base _ => linked base)
  intro env loaded
  exact check_sound loaded (checked_paths i) (by
    have noUses : ∀ i, (pathJob i).uses = [] := by decide +kernel
    simp [noUses])

def clobbers : List Loc := [0,2,4,10,16,17,18,19]

def shape (c : Contract) : Prop :=
  c.entry = 0 ∧ c.regions = job.regions ∧ c.aligns = [] ∧ c.pre = job.pre ∧
  c.exit = .inp 2 ∧
  [(.reg 0,.out 0),(.reg 2,.out 1),(.reg 4,.ptr 0 8),(.reg 1,.inp 0),(.reg 8,.inp 1)].all (c.post.contains ·) = true ∧
  c.post.all (fun e => match e.1 with
    | .reg l => clobbers.contains l || decide (e = (.reg 1,.inp 0)) || decide (e = (.reg 8,.inp 1))
    | _ => false) = true
instance (c : Contract) : Decidable (shape c) := by unfold shape; infer_instance

theorem shapes : ∀ i, shape (cert i).1 := by decide +kernel

theorem execute_path (i : Fin 2) (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (codeRoom : base.toNat + bs.length ≤ 2^64)
    (stackRoom : (s.reg 4).toNat + 8 ≤ 2^64)
    (condition : (cert i).2.Pre calls [s.reg 1,s.reg 8,s.mem.word (s.reg 4) 8 0]) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      out.reg 0 = ((cert i).2.eval calls [s.reg 1,s.reg 8,s.mem.word (s.reg 4) 8 0]).getD 0 0 ∧
      out.reg 2 = ((cert i).2.eval calls [s.reg 1,s.reg 8,s.mem.word (s.reg 4) 8 0]).getD 1 0 ∧
      out.rip = s.mem.word (s.reg 4) 8 0 ∧ out.reg 4 = s.reg 4+8 ∧
      out.mem = s.mem ∧
      (∀ l, l ∉ clobbers → out.reg l = s.reg l) ∧
      (∀ e ∈ es, e.size = 0 ∨
        (e.isStore = false ∧ (s.reg 4).toNat ≤ e.addr.toNat ∧ e.addr.toNat+e.size ≤ (s.reg 4).toNat+8)) ∧
      (∀ e ∈ es, img.Runs base e) := by
  obtain ⟨entry,regions,aligns,inputs,exit,places,touched⟩ := shapes i
  have place p (hp : p ∈ [(.reg 0,.out 0),(.reg 2,.out 1),(.reg 4,.ptr 0 8),(.reg 1,.inp 0),(.reg 8,.inp 1)]) :
      p ∈ (cert i).1.post := List.contains_iff_mem.mp (List.all_eq_true.mp places p hp)
  let β : Nat → W := fun _ => s.reg 4
  let xs := [s.reg 1,s.reg 8,s.mem.word (s.reg 4) 8 0]
  have all : (cert i).1.all img.program = [⟨0,0,8,false⟩] := by
    change [] ++ (cert i).1.regions = _
    rw [regions]
    rfl
  have layout : Layout (img.symbols base) img.program (cert i).1 β := by
    constructor
    · intro j d h; cases h
    · intro r hr
      rw [all] at hr
      have : r = ⟨0,0,8,false⟩ := by simpa using hr
      subst r
      exact stackRoom
    · rw [aligns]; simp
    · intro r hr r' hr' writable
      rw [all] at hr
      have : r = ⟨0,0,8,false⟩ := by simpa using hr
      subst r
      cases writable
  have pre : (cert i).1.Pre (img.symbols base) img.program β xs s := by
    constructor
    · rw [entry]
      change s.rip = base + 0
      simpa using pc
    · intro j d h; cases h
    · intro p hp
      rw [inputs] at hp
      change p ∈ [(.reg 4,.ptr 0 0),(.cell 0 0,.inp 2),(.reg 1,.inp 0),(.reg 8,.inp 1)] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · change s.reg 4 = s.reg 4 + 0; simp
      · refine ⟨s.mem.word (s.reg 4) 8 0, rfl, ?_⟩
        intro r hr j hj inside
        simpa [addr,β] using Abi.word_byte s.mem (s.reg 4) 8 0 j hj (by simpa using hj)
      · rfl
      · rfl
  obtain ⟨trace,pad,_,run⟩ := (valid_path i).2 base ⟨codeRoom, Nat.mod_one _⟩
  obtain ⟨n,out,es,ran,_,post,safe⟩ := run β xs s u layout pre condition loaded (by
    intro r hr writable
    rw [regions] at hr
    have : r = ⟨0,0,8,false⟩ := by simpa [job] using hr
    subst r
    cases writable)
  refine ⟨n,out,es,ran,?_,?_,?_,?_,?_,?_,?_,fun e he => (safe e he).2⟩
  · exact post.places (.reg 0,.out 0) (place (.reg 0,.out 0) (by decide))
  · exact post.places (.reg 2,.out 1) (place (.reg 2,.out 1) (by decide))
  · have := post.rip
    rw [exit] at this
    exact this
  · exact post.places (.reg 4,.ptr 0 8) (place (.reg 4,.ptr 0 8) (by decide))
  · funext a
    rcases post.mem a with h | ⟨r,hr,w,_⟩
    · exact h
    · rw [regions] at hr
      have : r = ⟨0,0,8,false⟩ := by simpa [job] using hr
      subst r
      cases w
  · intro l hl
    by_cases h : l = 1
    · subst l
      exact post.places (.reg 1,.inp 0) (place (.reg 1,.inp 0) (by decide))
    by_cases h8 : l = 8
    · subst l
      exact post.places (.reg 8,.inp 1) (place (.reg 8,.inp 1) (by decide))
    apply post.regs
    intro v hv
    have t := List.all_eq_true.mp touched (.reg l,v) hv
    simp [hl,h,h8] at t
  · intro e he
    by_cases zero : e.size = 0
    · exact Or.inl zero
    have t := (safe e he).1
    rw [Event.Safe, all] at t
    rcases t with h | ⟨r,hr,o,lo,hi,ad,st⟩
    · exact Or.inl h
    have : r = ⟨0,0,8,false⟩ := by simpa using hr
    subst r
    refine Or.inr ⟨?_,?_,?_⟩
    · cases h : e.isStore
      · rfl
      · exact False.elim (Bool.noConfusion (st h))
    all_goals
      simp only [addr,β] at ad
      rw [ad,BitVec.toNat_add,BitVec.toNat_ofNat]
      dsimp only at lo hi
      have := (s.reg 4).isLt
      omega


end ProcessorResize
