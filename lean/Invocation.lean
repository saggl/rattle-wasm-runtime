-- SPDX-License-Identifier: Apache-2.0
import ProviderCall

namespace Invocation
open Wrapper Command Command.Result Invoke

-- The two views of the readable heap are parameters. An installation
-- can replace the instance vector and mutate the store.
structure Memory where
  word : Nat → Nat
  byte : Constant.Memory

structure Helpers where
  alloc : Regs
  createStore : Nat → List Nat → Memory
  install : Memory → Transfer.Call → Regs × Memory
  batch : Memory → Transfer.Batch → Regs
  dispose : Memory → Transfer.Released → Regs
  afterDrop : Regs
  scratch : Nat → Nat → Nat
  old : Transfer.State

-- Carry just the live words from the initial block or a taken back
-- edge. RBP and the frame fields come from these projections, never
-- from the source provider list.
structure Live where
  rsp : Nat
  base : Nat
  count : Nat
  index : Nat
  world : Regs
  saved : Registers

def state (h : Helpers) (m : Memory) (l : Live) : Transfer.State :=
  let (a,b,c,d,e,f) := l.saved
  let r := l.world
  ⟨l.rsp, (fun i => if i = 5 then l.base else h.old.regs i),
   (fun off => match off with
    | 24 => a | 32 => b | 40 => c | 48 => d | 56 => e | 64 => f
    | 72 => l.count | 80 => l.index
    | 192 => r.rax | 200 => r.rdx | 208 => r.rcx | 216 => r.rsi
    | 224 => r.rdi | 232 => r.r8 | 240 => r.r9
    | _ => h.old.stack off), m.word⟩

-- The saved words above the 312-byte spill area are disjoint from
-- transfers and preserved by callees. Only two fault slots in the
-- spill area are live at any exit.
structure Caller where
  stack : Dispatch.Stack
  live : Saved

def leave (h : Helpers) (k : Caller) (sp pc : Nat) (r batch : Regs)
    (tag fault : Nat) : Invoke.State :=
  let v := k.live
  let spills := List.ofFn (fun i : Fin 39 =>
    if i.val = 19 then fault else if i.val = 20 then tag else h.old.stack (8*i.val))
  let words := spills ++ v.r13 :: v.r12 :: v.rbp :: v.rbx :: 78 :: k.stack.words
  ⟨pc,r,⟨sp,words⟩,batch,h.afterDrop⟩

private def call (h : Helpers) (m : Memory) (a : Transfer.Call) := (h.install m a).1

-- The count bounds recursion. Each arm is guarded by the actual
-- branch outcome, including the final test and loop back edge.
def loop (h : Helpers) (k : Caller) : Nat → Live → Memory → Option Invoke.State
  | 0, l, m => do
    let s := state h m l
    let (pc,_,_) ← Visit.run (ProviderCall.heap s m.byte) (decide (l.index ≠ 0)) (ProviderCall.frame s)
    guard (pc = Transfer.startOffset)
    let (init,args) ← Transfer.mainCall s (call h m)
    let (r,after) := h.install m init
    match args with
    | none => return leave h k l.rsp mainOffset r h.afterDrop 0 0
    | some b => return leave h k l.rsp b.pc r (h.batch after b) 0 0
  | rest+1, l, m => do
    let s := state h m l
    match ← ProviderCall.run s m.byte (decide (l.index ≠ 0)) (h.scratch l.index) (call h m) with
    | .cleanup calls =>
      return leave h k l.rsp calls.pc (h.dispose m calls) h.afterDrop 0 0
    | .install args (.failure pc tag fault) =>
      return leave h k l.rsp pc (call h m args) h.afterDrop tag fault
    | .install args (.more pc base count i world saved) =>
      guard (pc = backOffset)
      loop h k rest ⟨l.rsp,base,count,i,world,saved⟩ (h.install m args).2

def arrive (h : Helpers) (k : Caller) (limit : Nat)
    (args : Wrapper.Arguments) : Option Invoke.State := do
  let t ← Transfer.setup h.old limit k.stack.rsp args h.alloc
  let f := t.providers
  loop h k f.count ⟨t.rsp,f.rbp,f.count,f.index,t.world,t.saved⟩ (h.createStore h.alloc.rdx t.store)

def exits (k : Caller) (heap : Heap) (out : Option Invoke.State) (o : Origin) :=
  ∃ s, out = some s ∧ frame s k.live 78 k.stack ∧ reaches heap s o

private theorem validFrame (h : Helpers) (k : Caller) (sp pc : Nat) (r batch : Regs)
    (tag fault : Nat) (space : sp+352 = k.stack.rsp) (user : k.stack.rsp < 2^63) :
    frame (leave h k sp pc r batch tag fault) k.live 78 k.stack := by
  refine ⟨space,user,?_⟩
  simp [leave, List.drop_append]

-- An input description fixes the public slices and their addresses.
-- The payload word of a missing optional budget is unconstrained.
structure Input where
  sources : Providers
  input : List Nat
  expect : Expect
  items : List Request
  budget : Option Nat
  pages : Nat
  base : Nat
  bytes : Nat
  requests : Nat
  mode : Nat
  extra : Nat

def modeByte : Expect → Nat
  | .Success => 0
  | .StartTrap => 1
  | .LinkFailure => 2

def Input.args (j : Input) : Wrapper.Arguments :=
  ((j.base,j.sources.length,j.bytes,j.input.length,j.mode,j.requests),
   j.items.length,j.budget.isSome.toNat,j.budget.getD j.extra,j.pages)

def Input.live (j : Input) (sp i : Nat) (r : Regs) : Live :=
  ⟨sp,j.base,j.sources.length,i,r,(j.bytes,j.input.length,j.mode,j.requests,j.items.length,j.pages)⟩

def words (r : Regs) := [r.rax,r.rdx,r.rcx,r.rsi,r.rdi,r.r8,r.r9]

variable {I S : Type} (c : Calls I S) (j : Input)

-- The installer owns the representation of closures and store contents.
-- Its invariant includes any disjointness and capacity requirements.
structure Representation (I S : Type) where
  owned : Memory → Regs → World I S → Prop
  itemsAt : Memory → Nat → List Request → Prop

variable (rep : Representation I S)

def represents (m : Memory) (r : Regs) (w : World I S) :=
  rep.owned m r w ∧ r.rcx = w.1.length ∧ r.rsi+112 < 2^64 ∧
  r.rdi = w.2.2.1.isSome.toNat ∧ (∀ n, w.2.2.1 = some n → r.r8 = n) ∧ r.r9 = w.2.2.2

-- Payloads are read at byte offsets 24 and 40. The capacity at 32
-- is irrelevant to the byte slice passed to the callee.
def payload (m : Memory) (pos : Nat) : Provider → Prop
  | .WasmModule bs | .Bytes bs =>
    Compare.bytes m.byte (m.word (pos+24)) bs ∧ m.word (pos+40) = bs.length
  | .Sink n => m.word (pos+24) = n

def descriptors (m : Memory) : Nat → Providers → Prop
  | _, [] => True
  | i, (name,p) :: rest =>
    Visit.record ⟨some ∘ m.word,m.byte⟩ j.base i name p ∧
    payload m (j.base+i*48) p ∧ descriptors m (i+1) rest

structure Ready (i : Nat) (rest : Providers) (m : Memory) (r : Regs) (w : World I S) : Prop where
  world : represents rep m r w
  lookup : r.rax + 208*r.rcx < 2^64 ∧ Lookup.layout c.keyOf ⟨some ∘ m.word,m.byte⟩ r.rax w.1
  providers : descriptors j m i rest
  input : Compare.bytes m.byte j.bytes j.input
  items : rep.itemsAt m j.requests j.items

-- Check the actual argument vector against typed slices. In particular
-- no installer is allowed to supply the name in place of its payload.
def accepts (m : Memory) (a : Transfer.Call) (name : List Nat) (p : Provider) :=
  ∃ key, Compare.bytes m.byte key name ∧ match p with
    | .WasmModule bs => a.target = Transfer.instantiateOffset ∧
      ∃ ptr, Compare.bytes m.byte ptr bs ∧ a.args = [key,name.length,ptr,bs.length,0]
    | .Bytes bs => a.target = Transfer.inputOffset ∧
      ∃ ptr, Compare.bytes m.byte ptr bs ∧ a.args = [key,name.length,ptr,bs.length]
    | .Sink n => a.target = Transfer.outputOffset ∧ a.args = [key,name.length,n]

private theorem passed (h : Helpers) (sp i : Nat) (m : Memory) (r : Regs) (name : List Nat) (p : Provider)
    (desc : Visit.record ⟨some ∘ m.word,m.byte⟩ j.base i name p)
    (data : payload m (j.base+i*48) p) :
    accepts m (ProviderCall.arguments (state h m (j.live sp i r)) p) name p := by
  obtain ⟨key,_,ptr,size,bytes,_,_⟩ := desc
  simp only [Function.comp_apply, Option.some.injEq] at ptr size
  refine ⟨key,bytes,?_⟩
  cases p with
  | WasmModule bs | Bytes bs =>
    obtain ⟨content,len⟩ := data
    exact ⟨rfl,_,content,by simp [ProviderCall.arguments, state, Input.live, ptr, size, len]⟩
  | Sink n =>
    change m.word (j.base+i*48+24) = n at data
    exact ⟨rfl,by simp [ProviderCall.arguments, state, Input.live, ptr, size, data]⟩

variable (h : Helpers) (heap : Heap) (sp : Nat)

def returnedWorld (out : Regs × Memory) (expected : Result (World I S) Fault)
    (ok : Memory → Regs → World I S → Prop) :=
  match expected with
  | Err f => out.1.rdi = 2 ∧ out.1.rax % 256 = faultByte f
  | Ok w => out.1.rdi ≠ 2 ∧ ok out.2 out.1 w

def initial (h : Helpers) (j : Input) : Regs :=
  ⟨16,0,0,h.alloc.rdx,j.budget.isSome.toNat,j.budget.getD j.extra,0⟩

def empty (h : Helpers) (pages : Nat) :=
  h.createStore h.alloc.rdx [16,0,0,pages,16,0,0,16,0,0,0,0,0,0]

def failed (e : Expect) := match e with | .Success => false | _ => true

-- Contracts for the unverified calls only. None of these hypotheses
-- specifies which branch is taken, which helper is called or the
-- overall invocation result. Failure needs no readable successor.
structure Contracts : Prop where
  allocated : h.alloc.rax % 2^32 = 0
  fresh : Ready c j rep 0 j.sources (empty h j.pages) (initial h j)
    ([], c.empty_store j.pages, (j.budget,0))
  provider : ∀ i name p rest m r w (a : Transfer.Call),
    Ready c j rep i ((name,p)::rest) m r w →
    w.1.findIdx? (fun x => Lookup.text_eq (c.keyOf x) name) = none →
    a.pointer = sp+248 → a.world = words r → accepts m a name p →
    returnedWorld (h.install m a) (install c w name p) (Ready c j rep (i+1) rest)
  main : ∀ m r w,
    Ready c j rep j.sources.length [] m r w →
    returnedWorld (h.install m ⟨Transfer.instantiateOffset,sp+248,words r,
      [0,j.bytes,j.input.length,j.mode]⟩) (c.instantiate w [] j.input j.expect)
      (fun after out next => represents rep after out next ∧ rep.itemsAt after j.requests j.items)
  requests : ∀ m r w id,
    represents rep m r w → rep.itemsAt m j.requests j.items →
    reportAt heap (h.batch m ⟨requestsOffset,
      (r.rax,r.rcx,id,(failed j.expect).toNat,r.rsi,j.requests),
      (j.items.length,sp+272,j.pages),(r.rdi,r.r8,r.r9)⟩)
      (c.requests w.1 id (failed j.expect) w.2.1 w.2.2 j.pages [] j.items)

private theorem mode (e : Expect) (n : Nat) (ok : n % 256 = modeByte e) :
    decide (n % 256 ≠ 0) = failed e := by
  cases e <;> simp [ok,modeByte,failed]

variable (k : Caller)

private theorem last (m : Memory) (r : Regs) (w : World I S)
    (space : sp+352 = k.stack.rsp) (user : k.stack.rsp < 2^63)
    (tag : j.mode % 256 = modeByte j.expect) (spec : Contracts c j rep h heap sp)
    (ready : Ready c j rep j.sources.length [] m r w) :
    exits k heap (loop h k 0 (j.live sp j.sources.length r) m)
      (finish c j.input j.expect j.items j.pages w) := by
  let s := state h m (j.live sp j.sources.length r)
  have stop := Visit.finished (ProviderCall.heap s m.byte) (decide (j.sources.length ≠ 0))
    (ProviderCall.frame s) rfl
  have ptr : (sp + 248) % 2^64 = sp + 248 := Nat.mod_eq_of_lt (by omega)
  have fuel : (sp + 272) % 2^64 = sp + 272 := Nat.mod_eq_of_lt (by omega)
  let a := Transfer.Call.mk Transfer.instantiateOffset (sp+248) (words r)
    [0,j.bytes,j.input.length,j.mode]
  let out := h.install m a
  let b := Transfer.Batch.mk requestsOffset
    (out.1.rax,out.1.rcx,w.1.length,(failed j.expect).toNat,out.1.rsi,j.requests)
    (j.items.length,sp+272,j.pages) (out.1.rdi,out.1.r8,out.1.r9)
  have send : Transfer.mainCall s (call h m) =
      some (a,if out.1.rdi = 2 then none else some b) := by
    rw [Transfer.main]
    simp only [s, state, Input.live, List.map_cons, List.map_nil, ptr, fuel, mode _ _ tag]
    unfold b out a words call
    rw [ready.world.2.1]
  have contract : returnedWorld out (c.instantiate w [] j.input j.expect)
      (fun after result next => represents rep after result next ∧ rep.itemsAt after j.requests j.items) :=
    spec.main m r w ready
  simp only [loop, show (j.live sp j.sources.length r).index = j.sources.length from rfl,
    stop, Option.bind_eq_bind, Option.some_bind, guard, show 1451 = Transfer.startOffset from rfl,
    if_true, pure_bind, send, finish]
  cases result : c.instantiate w [] j.input j.expect with
  | Err f =>
    rw [result] at contract
    obtain ⟨disc,low⟩ := contract
    simp only [if_pos disc]
    exact ⟨_,rfl,validFrame _ _ _ _ _ _ _ _ space user,rfl,disc,low⟩
  | Ok next =>
    rw [result] at contract
    obtain ⟨disc,valid,items⟩ := contract
    simp only [if_neg disc]
    exact ⟨_,rfl,validFrame _ _ _ _ _ _ _ _ space user,rfl,
      spec.requests _ _ _ w.1.length valid items⟩

private theorem visits (i : Nat) (xs : Providers) (m : Memory) (r : Regs) (w : World I S)
    (space : sp+352 = k.stack.rsp) (user : k.stack.rsp < 2^63)
    (tag : j.mode % 256 = modeByte j.expect) (bound : j.base + j.sources.length*48 < 2^64)
    (spec : Contracts c j rep h heap sp) (remaining : i + xs.length = j.sources.length)
    (ready : Ready c j rep i xs m r w) :
    exits k heap (loop h k xs.length (j.live sp i r) m)
      (providers c (finish c j.input j.expect j.items j.pages) w xs) := by
  induction xs generalizing i m r w with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at remaining
    subst i
    exact last c j rep h heap sp k m r w space user tag spec ready
  | cons item rest ih =>
    obtain ⟨name,p⟩ := item
    obtain ⟨desc,data,_⟩ := ready.providers
    simp only [List.length_cons] at remaining
    let s := state h m (j.live sp i r)
    let a := ProviderCall.arguments s p
    let out := h.install m a
    have branch := ProviderCall.result c s m.byte (decide (i ≠ 0)) (h.scratch i) w.1 name p (call h m)
      (show i < j.sources.length by omega) bound (show sp+312 < 2^64 by omega)
      ready.world.2.2.1 ⟨ready.world.2.1,ready.lookup⟩ desc
    simp only [List.length_cons, loop, show (j.live sp i r).index = i from rfl, branch, providers]
    cases hit : w.1.findIdx? (fun x => Lookup.text_eq (c.keyOf x) name) with
    | some _ =>
      exact ⟨_,rfl,validFrame _ _ _ _ _ _ _ _ space user,rfl⟩
    | none =>
      have contract : returnedWorld out (install c w name p) (Ready c j rep (i+1) rest) :=
        spec.provider i name p rest m r w a ready hit rfl rfl (passed j h sp i m r name p desc data)
      simp only [ProviderCall.resumed, show call h m (ProviderCall.arguments s p) = out.1 from rfl]
      cases result : install c w name p with
      | Err f =>
        rw [result] at contract
        obtain ⟨disc,low⟩ := contract
        simp only [if_pos disc]
        refine ⟨_,rfl,validFrame _ _ _ _ _ _ _ _ space user,rfl,?_,out.1.rax,?_,low⟩
        · exact congrArg some disc
        · rfl
      | Ok next =>
        rw [result] at contract
        obtain ⟨disc,valid⟩ := contract
        simp only [if_neg disc, Option.bind_eq_bind, Option.some_bind, guard, if_true, pure_bind]
        exact ih (i+1) out.2 out.1 next (by omega) valid

theorem reached (limit : Nat) (space : limit+352 ≤ k.stack.rsp) (user : k.stack.rsp < 2^63)
    (tag : j.mode % 256 = modeByte j.expect) (bound : j.base + j.sources.length*48 < 2^64)
    (spec : Contracts c j rep h heap (k.stack.rsp-352)) :
    exits k heap (arrive h k limit j.args)
      (route c j.sources j.input j.expect j.items j.budget j.pages) := by
  have setup := Transfer.initialized h.old limit k.stack.rsp j.args h.alloc space user spec.allocated
  simp only [arrive, setup, Option.bind_eq_bind, Option.some_bind]
  exact visits c j rep h heap _ k 0 j.sources _ _ _ (by omega) user tag bound spec
    (by simp) spec.fresh

-- The wrapper loads the last three stack arguments into RBX, RBP
-- and R12 before calling invoke. Its R13 still holds the caller's word.
def caller (j : Input) (rsp ret : Nat) (tail : List Nat) (v : Saved) : Caller :=
  ⟨callFrame (before rsp j.args tail) ret v j.args.2,
    ⟨j.budget.isSome.toNat,j.budget.getD j.extra,j.pages,v.r13⟩⟩

theorem result (limit ret rsp : Nat) (tail : List Nat) (v : Saved)
    (user : rsp < 2^63) (space : limit + 528 ≤ rsp)
    (tag : j.mode % 256 = modeByte j.expect) (bound : j.base + j.sources.length*48 < 2^64)
    (spec : Contracts c j rep h heap (rsp-528)) :
    let k := caller j rsp ret tail v
    let s := before rsp j.args tail
    ∃ regs, Wrapper.run code (complete (arrive h k limit)) limit ret s v j.args.1 =
      some ⟨regs,v,ret,s⟩ ∧
      ∀ reply, readReply heap regs = some reply ↔
        recover reply = some (invoke c j.sources j.input j.expect j.items j.budget j.pages) := by
  let k := caller j rsp ret tail v
  have stack : k.stack.rsp = rsp-176 := rfl
  obtain ⟨s,entered,valid,exit⟩ := reached c j rep h heap k limit (by omega) (by omega) tag bound
    (by rw [show k.stack.rsp-352 = rsp-528 by omega]; exact spec)
  exact Invoke.result c _ _ _ _ _ _ _ j.args limit ret rsp tail v k.live heap s user space
    entered valid exit

end Invocation
