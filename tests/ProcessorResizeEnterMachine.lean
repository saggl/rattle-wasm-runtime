-- SPDX-License-Identifier: Apache-2.0
import ProcessorResizeMachine
open Isa Isa.Core Isa.X86 Isa.Sym
namespace ProcessorResizeEnter
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
abbrev bs := ProcessorResize.bs
abbrev rows := ProcessorResize.rows
abbrev offsets := ProcessorResize.offsets

def instr (r : Nat × Nat × Instr) : Instr :=
  {r.2.2 with ops := r.2.2.ops.map fun o => match o with
    | .rel d =>
      let target := (BitVec.ofNat 64 (r.1+r.2.1)+d).toNat
      if offsets.contains target then .label (.code (offsets.idxOf target))
      else if r.1 = 124 then .label (.code 49) else .rel d
    | .mem m => if r.1 = 111 then .mem {sym := some (.code 50)} else .mem m
    | o => o}
def prog : Program := ⟨rows.map instr,[],[]⟩
def img : Image := ⟨false,bs,offsets++[bs.length,2^64-3872,2^64-50992],[]⟩

theorem linked (base : W) : Link.Linked prog img Observer.standard base :=
  Link.Linked.ofParts 48 1 (by decide +kernel) (by decide +kernel) nofun
    fun j hj => by
      have : j = 0 := by omega
      subst j
      decide +kernel

def job : Job := {
  entry := 0, regions := [], aligns := [],
  pre := [(.reg 1,.inp 0),(.reg 2,.c 0),(.reg 8,.c 8),(.reg 9,.inp 1)],
  nArg := 2, pub := [0,1], outs := [.reg 6], uses := [], steps := 15,
  path := [false,true] }

def smallCert : Contract × Fn :=
({ entry := 0,
   regions := [],
   aligns := [],
   pre := [(.reg 1, .inp 0),
           (.reg 2, .c 0),
           (.reg 8, .c 8),
           (.reg 9, .inp 1)],
   post := [(.reg 6, .out 0),
            (.reg 0, .any),
            (.reg 1, .any),
            (.reg 2, .inp 1),
            (.reg 7, .code 50),
            (.reg 8, .c 8),
            (.reg 9, .inp 1),
            (.reg 10, .c 0),
            (.reg 16, .c 0),
            (.reg 17, .any),
            (.reg 18, .any),
            (.reg 19, .c 0)],
   exit := .code 49,
   pub := [0, 1] },
 { nIn := 2,
   body := [.op .sub (.n 0) (.c 0x0000000000008001#64) (.c 0),
            .op (.borrow 64) (.n 0) (.c 0x0000000000008001#64) (.c 0),
            .op
              .mux (.n 3) (.c 8) (.c 0xffffffffffffffff#64),
            .op .sub (.n 4) (.c 0x0000000000008000#64) (.c 0),
            .op (.borrow 64) (.n 4) (.c 0x0000000000008000#64) (.c 0),
            .op .eqz (.n 5) (.c 0) (.c 0),
            .op .or (.n 6) (.n 7) (.c 0),
            .op .eqz (.n 8) (.c 0) (.c 0),
            .op .eqz (.n 9) (.c 0) (.c 0),
            .assert (.n 10),
            .op
              (.smulh) (.n 0) (.c 8) (.c 0),
            .cat
              [{ src := .c 0, lo := 0, len := 3 },
               { src := .n 0, lo := 0, len := 61 }],
            .op
              (.sar) (.n 12) (.c 0x000000000000003f#64) (.c 0),
            .op (.xor) (.n 11) (.n 13) (.c 0),
            .op .eqz (.n 14) (.c 0) (.c 0),
            .op .eqz (.n 12) (.c 0) (.c 0),
            .op .eqz (.n 16) (.c 0) (.c 0),
            .assert (.n 17)],
   outs := [.n 12] })

def largeCert : Contract × Fn :=
({ entry := 0,
   regions := [],
   aligns := [],
   pre := [(.reg 1, .inp 0),
           (.reg 2, .c 0),
           (.reg 8, .c 8),
           (.reg 9, .inp 1)],
   post := [(.reg 6, .out 0),
            (.reg 0, .c 0x0fffffffffffffff#64),
            (.reg 1, .any),
            (.reg 2, .inp 1),
            (.reg 7, .code 50),
            (.reg 8, .c 8),
            (.reg 9, .inp 1),
            (.reg 10, .c 0),
            (.reg 16, .c 0),
            (.reg 17, .any),
            (.reg 18, .any),
            (.reg 19, .c 0)],
   exit := .code 49,
   pub := [0, 1] },
 { nIn := 2,
   body := [.op .sub (.n 0) (.c 0x0000000000008001#64) (.c 0),
            .op (.borrow 64) (.n 0) (.c 0x0000000000008001#64) (.c 0),
            .op
              .mux (.n 3) (.c 8) (.c 0xffffffffffffffff#64),
            .op .sub (.n 4) (.c 0x0000000000008000#64) (.c 0),
            .op (.borrow 64) (.n 4) (.c 0x0000000000008000#64) (.c 0),
            .op .eqz (.n 5) (.c 0) (.c 0),
            .op .or (.n 6) (.n 7) (.c 0),
            .op .eqz (.n 8) (.c 0) (.c 0),
            .assert (.n 9),
            .cat [{ src := .n 0, lo := 63, len := 1 }],
            .op .eqz (.n 10) (.c 0) (.c 0),
            .assert (.n 11),
            .op .sub (.n 0) (.c 0x0fffffffffffffff#64) (.c 0),
            .op (.borrow 64) (.n 0) (.c 0x0fffffffffffffff#64) (.c 0),
            .op .eqz (.n 12) (.c 0) (.c 0),
            .op .or (.n 13) (.n 14) (.c 0),
            .op .eqz (.n 15) (.c 0) (.c 0),
            .op .eqz (.n 16) (.c 0) (.c 0),
            .assert (.n 17),
            .op
              (.smulh) (.n 0) (.c 8) (.c 0),
            .cat
              [{ src := .c 0, lo := 0, len := 3 },
               { src := .n 0, lo := 0, len := 61 }],
            .op
              (.sar) (.n 19) (.c 0x000000000000003f#64) (.c 0),
            .op (.xor) (.n 18) (.n 20) (.c 0),
            .op .eqz (.n 21) (.c 0) (.c 0),
            .op .eqz (.n 19) (.c 0) (.c 0),
            .op .eqz (.n 23) (.c 0) (.c 0),
            .assert (.n 24)],
   outs := [.n 19] })

def calls : Calls := ⟨fun _ _ => [],fun _ _ => True⟩
def cert (i : Fin 2) : Contract × Fn := if i.val = 0 then smallCert else largeCert
def pathJob (i : Fin 2) : Job := if i.val = 0 then job else
  {job with steps := 25, path := [true,false,false,true]}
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
def clobbers : List Loc := [0,1,2,6,7,10,16,17,18,19]
def shape (c : Contract) : Prop :=
  c.entry = 0 ∧ c.regions = [] ∧ c.aligns = [] ∧ c.pre = job.pre ∧
  c.exit = .code 49 ∧
  [(.reg 6,.out 0),(.reg 2,.inp 1),(.reg 7,.code 50),(.reg 8,.c 8),(.reg 9,.inp 1)].all (c.post.contains ·) = true ∧
  c.post.all (fun e => match e.1 with
    | .reg l => clobbers.contains l || decide (e = (.reg 8,.c 8)) || decide (e = (.reg 9,.inp 1))
    | _ => false) = true
instance (c : Contract) : Decidable (shape c) := by unfold shape; infer_instance
theorem shapes : ∀ i, shape (cert i).1 := by decide +kernel

theorem execute_path (i : Fin 2) (base : W) (s : State) (u : Nat → Loc → W)
    (empty : s.reg 2 = 0) (size : s.reg 8 = 8)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (codeRoom : base.toNat + bs.length ≤ 2^64)
    (condition : (cert i).2.Pre calls [s.reg 1,s.reg 9]) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      out.reg 6 = ((cert i).2.eval calls [s.reg 1,s.reg 9]).getD 0 0 ∧
      out.reg 2 = s.reg 9 ∧ out.reg 7 = base-50992 ∧ out.rip = base-3872 ∧
      out.mem = s.mem ∧ (∀ l, l ∉ clobbers → out.reg l = s.reg l) ∧
      (∀ e ∈ es, e.size = 0 ∧ img.Runs base e) := by
  obtain ⟨entry,regions,aligns,inputs,exit,places,touched⟩ := shapes i
  have place p (hp : p ∈ [(.reg 6,.out 0),(.reg 2,.inp 1),(.reg 7,.code 50),(.reg 8,.c 8),(.reg 9,.inp 1)]) :
      p ∈ (cert i).1.post := List.contains_iff_mem.mp (List.all_eq_true.mp places p hp)
  let β : Nat → W := fun _ => 0
  let xs := [s.reg 1,s.reg 9]
  have all : (cert i).1.all img.program = [] := by
    change [] ++ (cert i).1.regions = _
    rw [regions]
    rfl
  have layout : Layout (img.symbols base) img.program (cert i).1 β := by
    constructor
    · intro j d h; cases h
    · intro r hr; rw [all] at hr; cases hr
    · rw [aligns]; simp
    · intro r hr; rw [all] at hr; cases hr
  have pre : (cert i).1.Pre (img.symbols base) img.program β xs s := by
    constructor
    · rw [entry]
      change s.rip = base+0
      simpa using pc
    · intro j d h; cases h
    · intro p hp
      rw [inputs] at hp
      change p ∈ [(.reg 1,.inp 0),(.reg 2,.c 0),(.reg 8,.c 8),(.reg 9,.inp 1)] at hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · rfl
      · exact empty
      · exact size
      · rfl
  obtain ⟨trace,pad,_,run⟩ := (valid_path i).2 base ⟨codeRoom,Nat.mod_one _⟩
  obtain ⟨n,out,es,ran,_,post,safe⟩ := run β xs s u layout pre condition loaded (by
    intro r hr; rw [regions] at hr; cases hr)
  refine ⟨n,out,es,ran,?_,?_,?_,?_,?_,?_,?_⟩
  · exact post.places (.reg 6,.out 0) (place _ (by decide))
  · exact post.places (.reg 2,.inp 1) (place _ (by decide))
  · have h := post.places (.reg 7,.code 50) (place _ (by decide))
    change out.reg 7 = base+BitVec.ofNat 64 (2^64-50992) at h
    exact h.trans (by bv_omega)
  · have h := post.rip
    rw [exit] at h
    change out.rip = base+BitVec.ofNat 64 (2^64-3872) at h
    exact h.trans (by bv_omega)
  · funext a
    rcases post.mem a with h | ⟨r,hr,_⟩
    · exact h
    · rw [regions] at hr; cases hr
  · intro l hl
    by_cases h8 : l = 8
    · subst l
      exact (post.places (.reg 8,.c 8) (place _ (by decide))).trans size.symm
    by_cases h9 : l = 9
    · subst l
      exact post.places (.reg 9,.inp 1) (place _ (by decide))
    apply post.regs
    intro v hv
    have t := List.all_eq_true.mp touched (.reg l,v) hv
    simp [hl,h8,h9] at t
  · intro e he
    refine ⟨?_,(safe e he).2⟩
    have h := (safe e he).1
    simpa [Event.Safe,all] using h

end ProcessorResizeEnter
