-- SPDX-License-Identifier: Apache-2.0
import Resume
import OutputMemory

namespace Step
open Invocation (Memory)
open Entry (Frame Instance)
open Cycle (Store Task Instruction)
open CycleDispatch (Work Active operands callers)
open Evaluate (Block)
open Results (Buffer Resize)
open Resume (Layout Exit returned)
open Command.Result

-- R11 receives the transition. RDI, RSI, RDX, RCX, R8 and R9 carry
-- the instance slice, selected instance, code slice and pending machine.
-- The seventh argument points to the three copied instruction words.
structure Call where
  target : Nat
  result : Nat
  regs : Wrapper.Registers
  stack : Nat
  machine : Block
  item : CycleDispatch.Record

structure Helpers where
  resize : Resize
  instruction : Memory → Call → Option Exit

def call (c : Evaluate.Call) (rsp pos ptr n : Nat) (r : CycleDispatch.Record) (next : Block) : Call :=
  ⟨CycleCode.instructionOffset,c.result,(c.instances,c.count,pos,ptr,n,rsp+272),rsp+224,next,r⟩

def empty : Buffer := ⟨16,0,0⟩

-- The two resize calls have different element sizes. The input
-- path always starts with an empty word vector at RSP + 224.
def read (resize : Resize) (limit rsp : Nat) (m : Memory) (b : Block) (x : Nat) :=
  let (next,v) := Results.append resize (rsp+224) m empty x
  Resume.run resize limit rsp next v (callers b) (b 19)

-- The allocator's return value and heap are used only on the growth
-- path in Output.run. RDI there points to the spill at RSP - 16.
def grow (resize : Resize) (rsp : Nat) (m : Memory) (ptr : Nat) :=
  let len := m.word ((ptr+104) % 2^64)
  resize m RequestCode.resizeOffset
    (rsp-16,m.word ((ptr+88) % 2^64),len,max 8 ((2*len)%2^64),1,1)

def write (resize : Resize) (limit rsp : Nat) (m : Memory) (b : Block) (x : Nat) :
    Option Exit := do
  let alloc := grow resize rsp m (b 19)
  let out ← Output.run Output.code (Request.heap m) ⟨rsp,[]⟩ 1050 limit (b 19) x alloc.1
  let after := out.effects.foldl (OutputMemory.applyEvent alloc.2) m
  if out.rax % 256 = 255 then
    Resume.run resize limit rsp after empty (callers b) out.rdx
  else return (after,Resume.failed (out.rax % 256) out.rdx)

def perform (h : Helpers) (limit : Nat) (c : Evaluate.Call) (rsp : Nat) (m : Memory) (b : Block) :
    Work → Option Exit
  | .fail tag => some (m,Resume.failed tag (b 19))
  | .read x => read h.resize limit rsp m b x
  | .emit x => write h.resize limit rsp m b x
  | .leave => Resume.run h.resize limit rsp m (operands b) (callers b) (b 19)
  | .execute pos ptr n item next => h.instruction m (call c rsp pos ptr n item next)

-- Evaluate passes the same temporary at RSP + 160 in RDX and R11.
-- The private cycle frame takes 640 bytes including saved words and RET.
def run (h : Helpers) (limit : Nat) : Evaluate.Helper := fun c m b => do
  guard CycleCode.checked
  guard (c.target = Evaluate.cycleOffset ∧ c.arg = c.result ∧
    limit+800 ≤ c.arg ∧ c.arg < 2^63)
  perform h limit c (c.arg-800) m b (CycleDispatch.choose m b c.instances c.count)

variable (l : Layout) (resize : Resize) (rsp : Nat)

def channel (m : Memory) (b : Block) (prev : List Frame) (s : Store) :=
  let ptr := b 19
  let (fresh,grown) := grow resize rsp m ptr
  ptr+112 ≤ 2^64 ∧
  ∃ buf, Output.represents (Request.heap m) ptr fresh (Cycle.unpack s) buf ∧
    ∀ v, buf = some v → v.size < v.limit →
      (v.size = v.cap → grown.word (ptr+80) = v.limit ∧ Output.contents grown.byte fresh v.bytes) ∧
      ∀ x after, x < 256 →
        Output.image (Request.heap after) ptr ⟨v.dest fresh,v.room,v.limit,v.bytes ++ [x]⟩ →
        OutputMemory.intact (OutputMemory.start m grown v) after ptr (v.dest fresh+v.size) →
        Resume.ready l resize rsp (callers b) ptr prev {s with output := some (v.limit,v.bytes ++ [x])} after

def readable (m : Memory) (b : Block) (prev : List Frame) (s : Store) :=
  Results.growth resize (rsp+224) (Resume.ready l resize rsp (callers b) (b 19) prev s) m empty []

private theorem stored (m : Memory) : Results.stored m empty [] :=
  ⟨rfl,by decide,by decide,fun i hi => by simp at hi⟩

private theorem input (limit : Nat) (space : limit+560 ≤ rsp) (user : rsp < 2^63)
    (m : Memory) (b : Block) (prev : List Frame) (s : Store) (x : Nat) (byte : x < 256)
    (data : readable l resize rsp m b prev s) :
    returned l (read resize limit rsp m b x) (Cycle.resume [x] prev s) := by
  have allocated := data rfl
  have valid := Results.written _ _ _ _ x allocated (show 0 < (4:Nat) by decide) (by omega)
  exact Resume.result l resize limit rsp _ _ _ _ [x] prev s space user valid.1
    (valid.2 _ (fun _ _ => rfl))

private theorem fault (m : Memory) (ptr : Nat) (s : Store) (f : Command.Fault)
    (live : l.store m ptr s) :
    returned l (some (m,Resume.failed (Invoke.faultByte f) ptr)) (.Failed f s) := by
  cases f <;> exact ⟨_,_,rfl,rfl,rfl,live⟩

private theorem output (limit : Nat) (space : limit+560 ≤ rsp) (user : rsp < 2^63)
    (m : Memory) (b : Block) (prev : List Frame) (s : Store) (x : Nat) (fits : x < 2^64)
    (live : l.store m (b 19) s) (data : channel l resize rsp m b prev s) :
    returned l (write resize limit rsp m b x)
      (match Cycle.write_byte s x with
       | Err (fault,t) => .Failed fault t
       | Ok t => Cycle.resume [] prev t) := by
  let a := grow resize rsp m (b 19)
  obtain ⟨room,buf,image,kept⟩ := data
  have result := Output.result (Request.heap m) ⟨rsp,[]⟩ 1050 limit (b 19) a.1
    (BitVec.ofNat 64 x) (Cycle.unpack s) buf image room ⟨user,by change limit+56 ≤ rsp; omega⟩
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits] at result
  unfold Cycle.write_byte
  rcases eq : Output.write_byte (Cycle.unpack s) x with t|⟨f,t⟩
  · rw [eq] at result
    obtain ⟨v,present,byte,available,rfl,ran⟩ := result
    obtain ⟨copied,separate⟩ := kept v present available
    subst buf
    obtain ⟨_,before,valid⟩ := image
    obtain ⟨after,unchanged⟩ := OutputMemory.effect m a.2 (b 19) a.1 rsp x v
      before valid byte available copied
    have ready := separate x _ byte after unchanged
    simp only [write,← show a = grow resize rsp m (b 19) from rfl,ran,
      Option.bind_eq_bind,Option.some_bind,if_pos (show (255:Nat)%256 = 255 by decide)]
    exact Resume.result l resize limit rsp _ empty _ _ [] prev _ space user (stored _) ready
  · rw [eq] at result
    obtain ⟨rfl,ran⟩ := result
    have tag : Output.tag f % 256 = Invoke.faultByte f := by cases f <;> rfl
    have bad : Invoke.faultByte f ≠ 255 := by cases f <;> decide
    simp only [write,← show a = grow resize rsp m (b 19) from rfl,ran,
      Option.bind_eq_bind,Option.some_bind,tag,if_neg bad,List.foldl_nil]
    exact fault l m _ s f live

variable (exec : Instruction) (all : List Instance) (h : Helpers) (base : Nat)

-- The instruction helper is given the selected record, the pending
-- machine with PC advanced, and the original caller's result pointer.
-- No helper decides which operation, error or return this step takes.
structure Contracts : Prop where
  view : ∀ m b f prev s, l.active m b (f,prev,s) →
    CycleDispatch.layout m base all ∧ Active m b f
  read : ∀ m b f prev s x, l.active m b (f,prev,s) → Cycle.select all f = .read x →
    readable l h.resize rsp m b prev s
  write : ∀ m b f prev s x, l.active m b (f,prev,s) → Cycle.select all f = .emit x →
    channel l h.resize rsp m b prev s
  leave : ∀ m b f prev s, l.active m b (f,prev,s) → Cycle.select all f = .leave →
    Resume.ready l h.resize rsp (callers b) (b 19) prev s m
  instruction : ∀ m b f prev s inst code item ptr n r,
    l.active m b (f,prev,s) → Cycle.select all f = .execute inst code item →
    all[f.1.1]? = some inst →
    CycleDispatch.stream m ptr n code → CycleDispatch.itemAt m r item →
    Active m (CycleDispatch.advance b) (Cycle.pending f) →
    returned l (h.instruction m
      (call (Evaluate.call (rsp+640) base all.length) rsp (base+208*f.1.1) ptr n r
        (CycleDispatch.advance b)))
      (exec all inst code (Cycle.pending f,prev,s) item)

set_option maxRecDepth 4096
private theorem action (limit : Nat) (space : limit+560 ≤ rsp) (user : rsp < 2^63)
    (spec : Contracts l rsp exec all h base)
    (m : Memory) (b : Block) (f : Frame) (prev : List Frame) (s : Store)
    (live : l.active m b (f,prev,s)) (work : Work) (task : Task)
    (selected : Cycle.select all f = task)
    (same : CycleDispatch.agrees m base b f all work task) :
    returned l (perform h limit (Evaluate.call (rsp+640) base all.length) rsp m b work)
      (Cycle.perform exec all f prev s task) := by
  have state : l.store m (b 19) s := l.current _ _ _ live
  cases work <;> cases task <;> simp only [CycleDispatch.agrees] at same <;> try contradiction
  · rw [same]
    exact fault l _ _ _ _ state
  · obtain ⟨rfl,byte⟩ := same
    exact input l h.resize rsp limit space user m b prev s _ byte (spec.read _ _ _ _ _ _ live selected)
  · obtain ⟨rfl,fits⟩ := same
    exact output l h.resize rsp limit space user m b prev s _ fits state
      (spec.write _ _ _ _ _ _ live selected)
  · exact Resume.result l h.resize limit rsp m _ _ _ _ prev s space user
      (spec.view _ _ _ _ _ live).2.stack (spec.leave _ _ _ _ _ live selected)
  · obtain ⟨hit,rfl,data,item,rfl,active⟩ := same
    exact spec.instruction _ _ _ _ _ _ _ _ _ _ _ live selected hit data item active

theorem result (limit sp : Nat) (space : limit+1200 ≤ sp) (user : sp+160 < 2^63)
    (spec : Contracts l (sp-640) exec all h base) :
    Evaluate.contract l (Cycle.cycle exec) all (run h limit) (Evaluate.call sp base all.length) := by
  intro m b s live
  obtain ⟨f,prev,t⟩ := s
  obtain ⟨data,active⟩ := spec.view _ _ _ _ _ live
  have same := CycleDispatch.selected m base b f all data active
  have done := action l (sp-640) exec all h base limit (by omega) (by omega) spec
    m b f prev t live _ _ rfl same
  rw [show sp-640+640 = sp by omega] at done
  rw [Cycle.dispatch]
  simp only [run,Evaluate.call,guard,CycleCode.matched,show limit+800 ≤ sp+160 by omega,
    user,and_self,if_true,pure_bind,show sp+160-800 = sp-640 by omega]
  exact done

end Step
