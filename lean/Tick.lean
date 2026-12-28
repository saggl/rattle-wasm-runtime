-- SPDX-License-Identifier: Apache-2.0
import TickCode
import Guest
import Resume

namespace Tick
open Integer (leb)
open Invocation (Memory)
open Entry (Frame Instance)
open Cycle (Store Item Control)
open Guest (Activation)
open CycleDispatch (Record operands)
open Evaluate (Block)
open Resume (Layout)
open Wrapper (Regs)

structure Rules where
  control : List Item → Control → List Nat → Item → Bool → Option (Control × List Nat)
  advance : Batch.Bindings → Activation → List Nat → Item → Option Activation

-- Begin AnTT equations
def tick_rule (rules : Rules) (refs : Batch.Bindings) (code : List Item) (next : Control)
    (frame : Activation) (args : List Nat) (item : Item) (returns : Bool) :=
    cond (leb 2 item.1 && leb item.1 15)
      (match (rules.control code next frame.1 item returns) with
        | none => none
        | some (dest, values) => some (dest, (values, frame.2.1, frame.2.2))
      )
      (match (rules.advance refs frame args item) with
        | none => none
        | some state => some (next, state)
      )

def tick := tick_rule
-- End AnTT equations

structure Call where
  target : Nat
  result : Nat
  regs : Wrapper.Registers
  args : Nat × Nat × Nat
  control : Fin 4 → Nat
  values : Results.Buffer
  store : Nat
  locals : Results.Buffer
  item : Record

def call (sp pos ptr n : Nat) (b : Block) (r : Record) : Call :=
  ⟨InstructionCode.actionOffset,sp+512,((pos+120)%2^64,ptr,n,sp+400,sp+432,b 2),
    (b 4,sp+488,b 5%256),fun i => b ⟨i.val+6, by omega⟩,
    operands b,b 19,⟨b 13,b 14,b 15⟩,r⟩

structure Branch where
  target : Nat
  regs : Wrapper.Registers
  control : Fin 4 → Nat
  values : Results.Buffer
  item : Record

structure Advance where
  target : Nat
  regs : Nat × Nat × Nat × Nat × Nat
  values : Results.Buffer
  store : Nat
  locals : Results.Buffer
  item : Record

structure Helpers where
  branch : Memory → Branch → Option (Memory × Regs)
  advance : Memory → Advance → Option (Memory × Regs)

def branch (sp : Nat) (c : Call) : Branch :=
  let (_,ptr,n,_,_,_) := c.regs
  ⟨TickCode.branchOffset,(ptr,n,sp+264,sp+296,sp+320,c.args.2.2%256),c.control,c.values,c.item⟩

def Branch.returns (c : Branch) : Bool :=
  let (_,_,_,_,_,r9) := c.regs
  decide (r9 ≠ 0)

def advance (sp : Nat) (c : Call) : Advance :=
  let (refs,_,_,_,_,arg) := c.regs
  ⟨TickCode.advanceOffset,(refs,sp+264,arg,c.args.1,sp+320),c.values,c.store,c.locals,c.item⟩

abbrev Reply := Fin 11 → Nat

-- Only words 0 and 1 are live on failure. In particular the error
-- path of branch does not initialize the last word of the reply.
def failed (store : Nat) : Reply := fun i => if i = 0 then store else 0

def branched (c : Call) (v : Regs) : Reply :=
  if v.rdx = 0 then failed c.store else
  fun i => [v.rax,v.rdx,v.rcx,v.rsi,v.rdi,v.r8,v.r9,c.store,
    c.locals.ptr,c.locals.cap,c.locals.len][i.val]?.getD 0

def advanced (c : Call) (v : Regs) : Reply :=
  if v.rax = 0 then failed v.rdx else
  fun i => [c.control 0,c.control 1,c.control 2,c.control 3,
    v.rax,v.rdx,v.rcx,v.rsi,v.rdi,v.r8,v.r9][i.val]?.getD 0

def run (h : Helpers) (limit rsp : Nat) (m : Memory) (c : Call) : Option (Memory × Reply) := do
  let (_,_,_,ctrl,frame,_) := c.regs
  guard (TickCode.checked ∧ c.target = InstructionCode.actionOffset ∧ c.result = rsp+512 ∧
    ctrl = rsp+400 ∧ frame = rsp+432 ∧ c.args.2.1 = rsp+488 ∧ limit+384 ≤ rsp ∧ rsp < 2^63)
  let op := c.item.op % 256
  if 2 ≤ op ∧ op ≤ 15 then
    let (after,v) ← h.branch m (branch (rsp-384) c)
    return (after,branched c v)
  else
    let (after,v) ← h.advance m (advance (rsp-384) c)
    return (after,advanced c v)

-- Instruction reads the label pointer at offset 8 before using
-- either the successful state or the store at offset zero.
def resumed (b : Block) (r : Reply) : Block :=
  fun i => match i.val with
    | 5 => b 5 % 256
    | 6 => r 0 | 7 => r 1 | 8 => r 2 | 9 => r 3
    | 10 => r 4 | 11 => r 5 | 12 => r 6
    | 13 => r 8 | 14 => r 9 | 15 => r 10
    | 19 => r 7
    | _ => b i

-- State the two helper contracts on their returned registers,
-- independently of the eleven words packed by tick.
def moved (b : Block) (v : Regs) : Block :=
  fun i => match i.val with
    | 5 => b 5 % 256
    | 6 => v.rax | 7 => v.rdx | 8 => v.rcx | 9 => v.rsi
    | 10 => v.rdi | 11 => v.r8 | 12 => v.r9
    | _ => b i

def changed (b : Block) (v : Regs) : Block :=
  fun i => match i.val with
    | 5 => b 5 % 256
    | 10 => v.rax | 11 => v.rdx | 12 => v.rcx
    | 13 => v.rdi | 14 => v.r8 | 15 => v.r9
    | 19 => v.rsi
    | _ => b i

theorem packed (rsp pos ptr n : Nat) (b : Block) (r : Record) (v : Regs) :
    let c := call rsp pos ptr n b r
    (v.rdx ≠ 0 → resumed b (branched c v) = moved b v) ∧
    (v.rax ≠ 0 → resumed b (advanced c v) = changed b v) := by
  constructor <;> intro ok <;> first | rw [branched,if_neg ok] | rw [advanced,if_neg ok]
  all_goals
    funext i
    obtain ⟨k,hk⟩ := i
    simp only [resumed,moved,changed]
    split <;> first | rfl | (subst k; rfl) | (split <;> first | contradiction | rfl)

def updated (f : Frame) (prev : List Frame) (dest : Control) (state : Activation) : Cycle.State :=
  ((f.1,f.2.1,f.2.2.1,dest,state.1,state.2.2),prev,state.2.1)

variable (l : Layout) (rules : Rules) (h : Helpers) (rsp pos ptr n : Nat)
  (m : Memory) (b : Block) (r : Record) (inst : Instance) (code : List Item)
  (f : Frame) (prev : List Frame) (s : Store) (item : Item)

structure Ready : Prop where
  control : 2 ≤ item.1 → item.1 ≤ 15 →
    let c := branch (rsp-384) (call rsp pos ptr n b r)
    ∃ after v, h.branch m c = some (after,v) ∧
      match rules.control code f.2.2.2.1 f.2.2.2.2.1 item c.returns with
      | none => v.rdx = 0 ∧ l.store after (b 19) s
      | some (dest,xs) => v.rdx ≠ 0 ∧
        l.active after (moved b v) (updated f prev dest (xs,s,f.2.2.2.2.2))
  ordinary : ¬ (2 ≤ item.1 ∧ item.1 ≤ 15) →
    let c := call rsp pos ptr n b r
    ∃ after v, h.advance m (advance (rsp-384) c) = some (after,v) ∧
      match rules.advance inst.refs (f.2.2.2.2.1,s,f.2.2.2.2.2) f.2.1 item with
      | none => v.rax = 0 ∧ l.store after v.rdx s
      | some state => v.rax ≠ 0 ∧ b 7 ≠ 0 ∧
        l.active after (changed b v) (updated f prev f.2.2.2.1 state)

theorem result (limit : Nat) (space : limit+384 ≤ rsp) (user : rsp < 2^63)
    (data : Ready l rules h rsp pos ptr n m b r inst code f prev s item)
    (opcode : r.op%256 = item.1) (flag : b 5 % 256 = f.2.2.1.toNat) :
    ∃ after v, run h limit rsp m (call rsp pos ptr n b r) = some (after,v) ∧
      match tick rules inst.refs code f.2.2.2.1 (f.2.2.2.2.1,s,f.2.2.2.2.2) f.2.1 item f.2.2.1 with
      | none => v 1 = 0 ∧ l.store after (v 0) s
      | some (dest,state) => v 1 ≠ 0 ∧ l.active after (resumed b v) (updated f prev dest state) := by
  simp only [run,call,guard,TickCode.matched,space,user,and_self,if_true,pure_bind,
    tick,tick_rule,leb,opcode,← Bool.decide_and]
  by_cases ctrl : 2 ≤ item.1 ∧ item.1 ≤ 15
  · obtain ⟨after,v,ran,valid⟩ := data.control ctrl.1 ctrl.2
    have returns : (branch (rsp-384) (call rsp pos ptr n b r)).returns = f.2.2.1 := by
      simp only [Branch.returns,branch,call,Nat.mod_mod,flag]
      cases f.2.2.1 <;> rfl
    rw [returns] at valid
    simp only [call] at ran
    rw [if_pos ctrl,decide_eq_true ctrl,cond_true,ran]
    refine ⟨_,_,rfl,?_⟩
    cases t : rules.control code f.2.2.2.1 f.2.2.2.2.1 item f.2.2.1 with
    | none =>
      rw [t] at valid
      rw [branched,if_pos valid.1]
      exact ⟨rfl,valid.2⟩
    | some dest =>
      obtain ⟨dest,xs⟩ := dest
      rw [t] at valid
      obtain ⟨nz,live⟩ := valid
      have same := (packed rsp pos ptr n b r v).1 nz
      simp only [call] at same
      simp only [same]
      refine ⟨?_,live⟩
      rw [branched,if_neg nz]
      exact nz
  · obtain ⟨after,v,ran,valid⟩ := data.ordinary ctrl
    simp only [call] at ran
    rw [if_neg ctrl,decide_eq_false ctrl,cond_false,ran]
    refine ⟨_,_,rfl,?_⟩
    cases t : rules.advance inst.refs (f.2.2.2.2.1,s,f.2.2.2.2.2) f.2.1 item with
    | none =>
      rw [t] at valid
      rw [advanced,if_pos valid.1]
      exact ⟨rfl,valid.2⟩
    | some state =>
      rw [t] at valid
      obtain ⟨nz,labels,live⟩ := valid
      have same := (packed rsp pos ptr n b r v).2 nz
      simp only [call] at same
      simp only [same]
      refine ⟨?_,live⟩
      rw [advanced,if_neg nz]
      exact labels

end Tick
