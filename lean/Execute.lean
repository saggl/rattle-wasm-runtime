-- SPDX-License-Identifier: Apache-2.0
import Enter

namespace Execute
open Invocation (Memory)
open Entry (Frame Instance)
open Cycle (Store Item)
open CycleDispatch (Record operands callers Active)
open Evaluate (Block)
open Resume (Layout Exit returned)
open Command.Fault

-- R11 receives the transition. RDI, RSI, RDX, RCX, R8 and R9 carry
-- the instance slice, selected instance, code slice and pending machine.
-- The seventh argument points to the three copied instruction words.
structure Call where
  target : Nat
  result : Nat
  regs : Wrapper.Registers
  stack : Nat
  machine : Block
  item : Record

def call (c : Evaluate.Call) (rsp pos ptr n : Nat) (r : Record) (next : Block) : Call :=
  ⟨CycleCode.instructionOffset,c.result,(c.instances,c.count,pos,ptr,n,rsp+272),rsp+224,next,r⟩

structure Tick where
  target : Nat
  result : Nat
  regs : Wrapper.Registers
  args : Nat × Nat × Nat
  control : Fin 4 → Nat
  values : Results.Buffer
  store : Nat
  locals : Results.Buffer
  item : Record

abbrev Reply := Fin 11 → Nat
structure Helpers where
  resize : Results.Resize
  vectors : Enter.Vectors
  tick : Memory → Tick → Option (Memory × Reply)

def tick (sp pos ptr n : Nat) (b : Block) (r : Record) : Tick :=
  ⟨InstructionCode.actionOffset,sp+512,((pos+120)%2^64,ptr,n,sp+400,sp+432,b 2),
    (b 4,sp+488,b 5%256),fun i => b ⟨i.val+6, by omega⟩,
    operands b,b 19,⟨b 13,b 14,b 15⟩,r⟩

-- After tick the nonzero labels pointer at RSP + 520 indicates
-- success. The store is word 7 on success and word 0 on failure.
def resumed (b : Block) (r : Reply) : Block :=
  fun i => match i.val with
    | 5 => b 5 % 256
    | 6 => r 0 | 7 => r 1 | 8 => r 2 | 9 => r 3
    | 10 => r 4 | 11 => r 5 | 12 => r 6
    | 13 => r 8 | 14 => r 9 | 15 => r 10
    | 19 => r 7
    | _ => b i

def classify (op : Nat) : Nat :=
  if op = 0 then 1 else
  if 40 ≤ op ∧ op ≤ 62 then 1 else
  if 109 ≤ op ∧ op ≤ 112 then 1 else
  if 127 ≤ op ∧ op ≤ 130 then 1 else
  if 168 ≤ op ∧ op ≤ 171 then 1 else
  if 174 ≤ op ∧ op ≤ 177 then 1 else 2

set_option maxRecDepth 4096 in
theorem fault : ∀ op : Fin 256, classify op = Invoke.faultByte (Guest.failed_step op) := by
  decide

def finish (op : Nat) (b : Block) (out : Memory × Reply) : Exit :=
  let (m,r) := out
  (m, if r 1 = 0 then Resume.failed (classify op) (r 0) else resumed b r)

def invoke (h : Helpers) (limit sp base count pos ptr n : Nat) (m : Memory)
    (b : Block) (r : Record) : Option Exit := do
  let op := r.op % 256
  if op = 16 ∨ op = 17 then
    let some (x,_) ← Leb128.run m limit sp r.data r.len
      | return (m,Resume.failed 2 (b 19))
    let j := x % 2^32
    if op = 17 then
      let some k := Resume.pop m (operands b) | return (m,Resume.failed 2 (b 19))
      let some a ← Indirect.run m limit sp (Indirect.call m base count pos (b 19) j k)
        | return (m,Resume.failed 1 (b 19))
      Enter.run h.vectors h.resize limit sp m (Enter.call sp base count b (b 12-1) a)
    else
      Enter.run h.vectors h.resize limit sp m (Enter.call sp base count b (b 12) (Resolution.address m pos (b 0) j))
  else
    return finish op b (← h.tick m (tick sp pos ptr n b r))

def run (h : Helpers) (limit : Nat) (m : Memory) (c : Call) : Option Exit := do
  let (base,count,pos,ptr,n,pending) := c.regs
  let rsp := c.stack - 224
  guard (InstructionCode.checked ∧ c.target = CycleCode.instructionOffset ∧
    c.result = rsp+800 ∧ pending = rsp + 272 ∧ c.stack = rsp+224 ∧ limit+880 ≤ rsp ∧ rsp < 2^63)
  invoke h limit (rsp-880) base count pos ptr n m c.machine c.item

variable (l : Layout) (action : Guest.Tick) (all : List Instance) (h : Helpers)
  (sp base pos ptr n : Nat) (m : Memory) (b : Block) (r : Record)
  (inst : Instance) (code : List Item) (f : Frame) (prev : List Frame) (s : Store) (item : Item)

def advanced :=
  action inst.refs code f.2.2.2.1 (f.2.2.2.2.1,s,f.2.2.2.2.2) f.2.1 item f.2.2.1

def updated (dest : Cycle.Control) (state : Guest.Activation) : Cycle.State :=
  ((f.1,f.2.1,f.2.2.1,dest,state.1,state.2.2),prev,state.2.1)

def shorter := Resume.withStack f (f.2.2.2.2.1.take (f.2.2.2.2.1.length-1))

-- Helper postconditions apply only to the actual arguments on
-- the path where the call occurs. The decoder uses the same heap.
structure Ready : Prop where
  room : pos+208 < 2^64
  functions : Resolution.functions m pos inst.refs.functions
  direct : item.1 = 16 → ∀ j width, Leb128.u32_prefix item.2 = some (j,width) →
    let a := Batch.func_addr f.1.1 inst.refs.functions j
    Enter.Ready l h.vectors h.resize (sp-576) base m (Enter.call sp base all.length b (b 12) a)
      (b 19) all f prev s
  indirect : item.1 = 17 → ∀ j width k, Leb128.u32_prefix item.2 = some (j,width) →
    f.2.2.2.2.1[f.2.2.2.2.1.length-1]? = some k →
    let addr := Guest.indirect all inst s.other.2 j (k%2^32)
    Indirect.Layout m base pos (b 19) all inst s.other.2 ∧
    ∀ a, addr = some a →
      Enter.Ready l h.vectors h.resize (sp-576) base m (Enter.call sp base all.length b (b 12-1) a)
        (b 19) all (shorter f) prev s
  step : item.1 ≠ 16 → item.1 ≠ 17 →
    ∃ after v, h.tick m (tick sp pos ptr n b r) = some (after,v) ∧
      match advanced action inst code f s item with
      | none => v 1 = 0 ∧ l.store after (v 0) s
      | some (dest,state) => v 1 ≠ 0 ∧
        l.active after (resumed b v) (updated f prev dest state)

private theorem ordinary (limit : Nat)
    (data : Ready l action all h sp base pos ptr n m b r inst code f prev s item)
    (opcode : r.op%256 = item.1) (a : item.1 ≠ 16) (d : item.1 ≠ 17) :
    returned l (invoke h limit sp base all.length pos ptr n m b r)
      (Guest.call_instruction action all inst code (f,prev,s) item) := by
  obtain ⟨after,v,ran,valid⟩ := data.step a d
  simp only [invoke,opcode,if_neg (show ¬ (item.1 = 16 ∨ item.1 = 17) by simp [a,d]),
    ran,Option.bind_eq_bind,Option.some_bind,Guest.call_instruction,Integer.eqb,
    show (item.1 == 16) = false by simpa using a,
    show (item.1 == 17) = false by simpa using d,Bool.or_self,cond_false]
  unfold advanced at valid
  cases out : action inst.refs code f.2.2.2.1 (f.2.2.2.2.1,s,f.2.2.2.2.2) f.2.1 item f.2.2.1 with
  | none =>
    rw [out] at valid
    obtain ⟨zero,store⟩ := valid
    have same := fault ⟨item.1,by rw [← opcode]; omega⟩
    change classify item.1 = Invoke.faultByte (Guest.failed_step item.1) at same
    have small : Invoke.faultByte (Guest.failed_step item.1) < 256 := by
      cases Guest.failed_step item.1 <;> decide
    simp only [finish,if_pos zero,same]
    exact ⟨_,_,rfl,rfl,Nat.mod_eq_of_lt small,store⟩
  | some val =>
    obtain ⟨dest,state⟩ := val
    rw [out] at valid
    obtain ⟨nz,live⟩ := valid
    simp only [finish,if_neg nz]
    exact ⟨_,_,rfl,live⟩

private theorem popped (xs : List Nat) (data : Results.stored m (operands b) xs) :
    Results.stored m ⟨b 10,b 11,b 12-1⟩ (xs.take (xs.length-1)) := by
  obtain ⟨len,cap,room,words⟩ := data
  simp only [operands] at len cap room
  simp only [Results.stored,List.length_take,Nat.min_eq_left (Nat.sub_le _ _)]
  refine ⟨by omega,by omega,room,?_⟩
  intro i hi
  rw [List.getElem_take]
  exact words _ _

private theorem calls (limit : Nat) (space : limit+576 ≤ sp) (user : sp < 2^63)
    (live : l.store m (b 19) s) (active : Active m b f)
    (data : Ready l action all h sp base pos ptr n m b r inst code f prev s item)
    (bytes : CycleDispatch.itemAt m r item) (op : item.1 = 16 ∨ item.1 = 17) :
    returned l (invoke h limit sp base all.length pos ptr n m b r)
      (Guest.call_instruction action all inst code (f,prev,s) item) := by
  obtain ⟨opcode,len,bs⟩ := bytes
  obtain ⟨decoded,small⟩ := Leb128.result m limit sp r.data item.2 bs (by omega) user
  have yes : (Integer.eqb item.1 16 || Integer.eqb item.1 17) = true := by
    simpa [Integer.eqb] using op
  simp only [invoke,opcode,if_pos op,len,decoded,Option.bind_eq_bind,Option.some_bind,
    Guest.call_instruction,yes,cond_true,Leb128.read_u32]
  cases hit : Leb128.u32_prefix item.2 with
  | none => exact ⟨_,_,rfl,rfl,rfl,live⟩
  | some val =>
    obtain ⟨j,width⟩ := val
    have fits := (small j width hit).1
    simp only [Nat.mod_eq_of_lt fits]
    rcases op with plain|dynamic
    · have ne : item.1 ≠ 17 := by omega
      simp only [if_neg ne,show Integer.eqb item.1 17 = false by simp [Integer.eqb,ne],
        cond_false,active.instanceId,Resolution.function m pos f.1.1 j _ data.room data.functions]
      exact Enter.result l h.vectors h.resize base m all f prev s limit sp b (b 12) _
        space user live active.stack (data.direct plain j width hit)
    · simp only [if_pos dynamic,show Integer.eqb item.1 17 = true by simp [Integer.eqb,dynamic],
        cond_true,Cycle.get_elem?,(Resume.popped _ _ _ active.stack).1]
      cases top : f.2.2.2.2.1[f.2.2.2.2.1.length-1]? with
      | none => exact ⟨_,_,rfl,rfl,rfl,live⟩
      | some k =>
        obtain ⟨layout,entered⟩ := data.indirect dynamic j width k hit top
        simp only [Indirect.result _ _ _ _ _ _ _ _ _ j k fits (show limit+184 ≤ sp by omega) user layout,
          Option.bind_eq_bind,Option.some_bind]
        cases found : Guest.indirect all inst s.other.2 j (k%2^32) with
        | none => exact ⟨_,_,rfl,rfl,rfl,live⟩
        | some a =>
          exact Enter.result l h.vectors h.resize base m all (shorter f) prev s limit sp b (b 12-1) a
            space user live (popped _ _ _ active.stack) (entered a found)

set_option maxRecDepth 4096 in
theorem result (rsp limit : Nat) (space : limit+1456 ≤ rsp) (user : rsp < 2^63)
    (live : l.store m (b 19) s) (active : Active m b f)
    (data : Ready l action all h (rsp-880) base pos ptr n m b r inst code f prev s item)
    (bytes : CycleDispatch.itemAt m r item) :
    returned l (run h limit m (call (Evaluate.call (rsp+640) base all.length) rsp pos ptr n r b))
      (Guest.call_instruction action all inst code (f,prev,s) item) := by
  simp only [run,call,Evaluate.call,guard,InstructionCode.matched,Nat.add_sub_cancel,
    show rsp+640+160 = rsp+800 by omega,show limit+880 ≤ rsp by omega,
    user,and_self,if_true,pure_bind]
  by_cases op : item.1 = 16 ∨ item.1 = 17
  · exact calls l action all h _ _ _ _ _ _ _ _ _ _ _ _ _ _ limit (by omega) (by omega)
      live active data bytes op
  · exact ordinary l action all h _ _ _ _ _ _ _ _ _ _ _ _ _ _ limit data bytes.1
      (fun a => op (.inl a)) (fun d => op (.inr d))

end Execute
