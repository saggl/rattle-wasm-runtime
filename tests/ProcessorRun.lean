-- SPDX-License-Identifier: Apache-2.0
import Isa.LinkSound
import Isa.AbiLemmas

open Isa Isa.Core Isa.X86
namespace ProcessorRun

def codeEnv (bs : List Byte) (base : W) : Env where
  code a := (Isa.X86.decode (bs.drop (a - base).toNat)).map fun p => (p.1, a + BitVec.ofNat 64 p.2)
  sym _ := 0

theorem code_at (bs : List Byte) (base : W) (o : Observer) (offset len : Nat) (i : Instr)
    (small : offset < 2^64) (dec : decode (bs.drop offset) = some (i, len)) :
    ((codeEnv bs base).seenBy o).code (base + BitVec.ofNat 64 offset) =
      some (i.seenBy o, base + BitVec.ofNat 64 (offset + len)) := by
  have off : (base + BitVec.ofNat 64 offset - base).toNat = offset := by
    rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  simp only [Env.seenBy, codeEnv, off, dec, Option.map_some, Isa.Link.at_add]

def image (bs : List Byte) : Image := ⟨false, bs, [], []⟩

-- If the finite code decoder takes a step, fetching the same loaded bytes does too.
theorem fetch_eq (bs : List Byte) (base : W) (s : State)
    (loaded : (image bs).In base s.mem) (i : Instr) (nx : W)
    (h : (codeEnv bs base).code s.rip = some (i,nx)) :
    (X86.fetch s.mem).code s.rip = some (i,nx) := by
  obtain ⟨⟨inst,n⟩, dec, eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  have fetched := Isa.Link.fetch_code (I := image bs) loaded (by simp [image])
    (a := (s.rip-base).toNat) (by exact dec)
  have back : base + BitVec.ofNat 64 (s.rip-base).toNat = s.rip := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have result := fetched.1
  change (X86.fetch s.mem).code (base + BitVec.ofNat 64 (s.rip-base).toNat) =
    some (inst, base + BitVec.ofNat 64 ((s.rip-base).toNat + n)) at result
  simpa only [← Isa.Link.at_add, back] using result

-- A loaded image and non-overwriting stores suffice to transfer a finite run.
theorem step_loaded (bs : List Byte) (base : W) (s out : State) (e : Event)
    (o : Observer) (u : Loc → W) (loaded : (image bs).In base s.mem)
    (h : step ((codeEnv bs base).seenBy o) u s = some (out, e)) :
    stepM X86.fetch o u s = some (out, e) ∧
      (Isa.Link.Misses (image bs) base e → (image bs).In base out.mem) := by
  cases c : (codeEnv bs base).code s.rip with
  | none => simp [step, Env.seenBy, c] at h
  | some p =>
    obtain ⟨i, nx⟩ := p
    have fetched := fetch_eq bs base s loaded i nx c
    simp only [step, Env.seenBy, c, Option.map_some] at h
    constructor
    · simp only [stepM, step, Env.seenBy, fetched, Option.map_some]
      exact h
    · cases semEq : sem (i.seenBy o) with
      | none => simp [semEq] at h
      | some μ =>
        simp only [semEq] at h
        exact Isa.Link.in_step loaded h

theorem run_loaded (bs : List Byte) (base : W) (o : Observer) (n : Nat)
    (u : Nat → Loc → W) (s out : State) (es : List Event)
    (loaded : (image bs).In base s.mem)
    (h : run ((codeEnv bs base).seenBy o) n u s = some (out, es))
    (stores : ∀ e ∈ es, Isa.Link.Misses (image bs) base e) :
    runM X86.fetch o n u s = some (out, es) := by
  induction n generalizing u s es with
  | zero => exact h
  | succ n ih =>
    simp only [run] at h
    cases a : step ((codeEnv bs base).seenBy o) (u 0) s with
    | none => simp [a] at h
    | some p =>
      obtain ⟨s1,e⟩ := p
      simp only [a] at h
      cases b : run ((codeEnv bs base).seenBy o) n (fun t => u (t + 1)) s1 with
      | none => simp [b] at h
      | some q =>
        obtain ⟨s2, rest⟩ := q
        simp only [b, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have st := step_loaded bs base s s1 e o (u 0) loaded a
        exact Isa.Link.runM_cons st.1
          (ih _ _ _ (st.2 (stores e (by simp))) b (fun x hx => stores x (by simp [hx])))

-- Every successful decoded step is inside the finite source image.

theorem step_inside (bs : List Byte) (base : W) (o : Observer)
    (s out : State) (e : Event) (u : Loc → W)
    (h : step ((codeEnv bs base).seenBy o) u s = some (out,e)) :
    (image bs).Runs base e := by
  cases c : (codeEnv bs base).code s.rip with
  | none => simp [step, Env.seenBy, c] at h
  | some p =>
    obtain ⟨i,nx⟩ := p
    obtain ⟨⟨inst,n⟩,dec,eq⟩ := Option.map_eq_some_iff.mp c
    cases eq
    cases semEq : sem (inst.seenBy o) with
    | none => simp [step, Env.seenBy, c, semEq] at h
    | some μ =>
      simp only [step, Env.seenBy, c, Option.map_some, semEq] at h
      change (e.rip-base).toNat < bs.length
      rw [(Isa.Link.step_mem h).1]
      apply Nat.lt_of_not_le
      intro outside
      rw [List.drop_eq_nil_of_le outside] at dec
      cases dec

theorem run_inside (bs : List Byte) (base : W) (o : Observer) (n : Nat)
    (u : Nat → Loc → W) (s out : State) (es : List Event)
    (h : run ((codeEnv bs base).seenBy o) n u s = some (out,es)) :
    ∀ e ∈ es, (image bs).Runs base e := by
  induction n generalizing u s es with
  | zero =>
    simp only [run,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | succ n ih =>
    simp only [run] at h
    cases a : step ((codeEnv bs base).seenBy o) (u 0) s with
    | none => simp [a] at h
    | some p =>
      obtain ⟨s1,e⟩ := p
      simp only [a] at h
      cases b : run ((codeEnv bs base).seenBy o) n (fun t => u (t+1)) s1 with
      | none => simp [b] at h
      | some q =>
        obtain ⟨s2,rest⟩ := q
        simp only [b,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact step_inside bs base o s s1 x (u 0) a
        · exact ih _ _ _ b x hx

-- Finite executions with a proved event property, for every choice of unspecified values.
def RunWith (allowed : Event → Prop) (env : Env) (s out : State) : Prop :=
  ∀ u, ∃ n es, run env n u s = some (out, es) ∧ ∀ e ∈ es, allowed e

theorem RunWith.one {allowed : Event → Prop} {env : Env} {s out : State} {e : Event}
    (h : ∀ u, step env u s = some (out,e)) (ok : allowed e) : RunWith allowed env s out := by
  intro u
  exact ⟨1, [e], by simp [run, h], by simpa using ok⟩

theorem RunWith.trans {allowed : Event → Prop} {env : Env} {s mid out : State}
    (a : RunWith allowed env s mid) (b : RunWith allowed env mid out) : RunWith allowed env s out := by
  intro u
  obtain ⟨n, xs, ha, sa⟩ := a u
  obtain ⟨k, ys, hb, sb⟩ := b (fun t => u (t+n))
  exact ⟨n+k, xs++ys, Isa.Abi.run_append env n k u s mid out xs ys ha hb,
    fun e he => (List.mem_append.mp he).elim (sa e) (sb e)⟩

theorem RunWith.map {env : Env} {s out : State} {P Q : Event → Prop}
    (run : RunWith P env s out) (allows : ∀ e, P e → Q e) : RunWith Q env s out := by
  intro u
  obtain ⟨n,es,ran,safe⟩ := run u
  exact ⟨n,es,ran,fun e he => allows e (safe e he)⟩

abbrev ReadOnlyRun := RunWith (fun e => e.isStore = false)

theorem ReadOnlyRun.one {env : Env} {s out : State} {e : Event}
    (h : ∀ u, step env u s = some (out,e)) (readonly : e.isStore = false) :
    ReadOnlyRun env s out := RunWith.one h readonly

theorem ReadOnlyRun.trans {env : Env} {s mid out : State}
    (a : ReadOnlyRun env s mid) (b : ReadOnlyRun env mid out) : ReadOnlyRun env s out :=
  RunWith.trans a b

-- Reading back a full word observes the value written, including across address wrap.
theorem word_write (m : Mem) (p v : W) :
    (m.write p 8 [v]).word p 8 0 = v := by
  apply Isa.Abi.eq_of_bytes
  intro j hj
  have h := Isa.Abi.word_byte (m.write p 8 [v]) p 8 0 j hj (by simpa using hj)
  rw [← h]
  simp only [Mem.write,Nat.mul_zero,Nat.zero_add]
  have sub : p+BitVec.ofNat 64 j-p = BitVec.ofNat 64 j := by bv_omega
  rw [sub]
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),ite_eq_left hj]

-- A word read is preserved when none of its bytes are written.
theorem word_outside (m : Mem) (p q v : W)
    (sep : ∀ j < 8, 8 ≤ (p+BitVec.ofNat 64 j-q).toNat) :
    (m.write q 8 [v]).word p 8 0 = m.word p 8 0 := by
  apply Isa.Abi.word_congr
  intro j hj _
  simp only [Mem.write,Nat.mul_zero,Nat.zero_add]
  exact ite_eq_right (Nat.not_lt.mpr (sep j hj))

def move (s : State) (nx : W) (dst : Loc) (value : W) : State :=
  { s with
    reg := fun l => if l = dst then value else s.reg l
    rip := nx }

def compareState (s : State) (nx : W) (w : Nat) (a b : W) : State :=
  { s with
    reg := setAll s.reg [(16, Op.eval (.borrow w) a b 0), (19, Op.eval (.ovfSub w) a b 0),
      (17, W.ofBool (W.ext (a - b) 0 w = 0)), (18, W.ext (a - b) (w-1) 1)]
    rip := nx }

-- A nonnegative ordered subtraction has neither a negative result nor signed overflow.
theorem comparison_safe (a b : W) (small : a.toNat < 2^63) (le : b.toNat ≤ a.toNat) :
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


def zeroState (s : State) (nx : W) : State :=
  { s with
    reg := (fun l => if l = 17 then 1 else if l = 0 ∨ l = 16 ∨ l = 18 ∨ l = 19 then 0 else s.reg l)
    rip := nx }

theorem xor0 (env : Env) (s : State) (u : Loc → W) (nx : W)
    (code : env.code s.rip = some ({mn := .s .xor, ops := [.r 0 32, .r 0 32]}, nx)) :
    step env u s = some (zeroState s nx, ⟨s.rip, 0, 0, false, []⟩) := by
  rw [step, code]
  let v := W.ext (s.reg 0) 0 32 ^^^ W.ext (s.reg 0) 0 32
  change (some (⟨setAll s.reg [(0, W.ext v 0 32), (16, 0), (19, 0),
    (17, W.ofBool (W.ext v 0 32 = 0)), (18, W.ext v 31 1)], s.mem, nx⟩,
    ⟨s.rip, 0, 0, false, []⟩) : Option (State × Event)) = _
  simp [v, setAll, zeroState, W.ext, W.ofBool]
  funext l
  by_cases a : l = 0 <;> by_cases b : l = 16 <;>
    by_cases c : l = 17 <;> by_cases d : l = 18 <;>
    by_cases e : l = 19 <;> simp_all

def retState (s : State) : State :=
  { s with
    reg := fun l => if l = 4 then s.reg 4 + 8 else s.reg l
    rip := s.mem.word (s.reg 4) 8 0 }

theorem ret (env : Env) (s : State) (u : Loc → W) (nx : W)
    (code : env.code s.rip = some ({mn := .s .ret}, nx)) :
    step env u s = some (retState s, ⟨s.rip, s.reg 4, 8, false, []⟩) := by
  rw [step, code]
  change (if ((s.reg 4).toNat % 1 == 0) && true then
    some (retState s, ⟨s.rip, s.reg 4, 8, false, []⟩) else none : Option (State × Event)) = _
  simp [Nat.mod_one]


theorem stepM_memory {fetch : Mem → Env} {o : Observer} {u : Loc → W}
    {s out : State} {e : Event} (ran : stepM fetch o u s = some (out,e))
    (a : W) (outside : e.isStore = true → e.size ≤ (a-e.addr).toNat) :
    out.mem a = s.mem a := by
  unfold stepM step at ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
    · exact (Isa.Link.step_mem ran).2 a (fun h => Nat.not_lt.mpr (outside h))

-- Bytes outside every recorded store retain their initial values.
theorem runM_memory {fetch : Mem → Env} {o : Observer} {n : Nat}
    {u : Nat → Loc → W} {s out : State} {es : List Event}
    (ran : runM fetch o n u s = some (out,es)) (a : W)
    (outside : ∀ e ∈ es, e.isStore = true → e.size ≤ (a-e.addr).toNat) :
    out.mem a = s.mem a := by
  induction n generalizing u s es with
  | zero =>
    cases ran
    rfl
  | succ n ih =>
    unfold runM at ran
    split at ran
    · cases ran
    · rename_i s1 e step
      split at ran
      · cases ran
      · rename_i s2 rest run
        cases ran
        exact (ih run (fun e he => outside e (by simp [he]))).trans
          (stepM_memory step a (outside e (by simp)))

#print axioms run_loaded
#print axioms run_inside
#print axioms runM_memory
end ProcessorRun
