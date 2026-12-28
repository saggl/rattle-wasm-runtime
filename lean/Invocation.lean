-- SPDX-License-Identifier: Apache-2.0
import ProviderCall
import Relocate
import Arguments

namespace Invocation
open Wrapper Command Command.Result Invoke

-- A single heap supplies the byte slices and little-endian word
-- loads. The model assumes the accessed regions are mapped.
structure Memory where
  raw : Relocate.Memory

def Memory.word (m : Memory) := Relocate.word m.raw
def Memory.byte (m : Memory) : Constant.Memory := some ∘ m.raw

structure Helpers where
  alloc : Regs
  allocated : Memory
  install : Memory → Transfer.Call → Regs × Memory
  batch : Memory → Transfer.Batch → Option (Regs × Heap)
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

-- An error carries no vector. Only the request handler can return
-- an observable heap, paired with the registers from that same run.
def emptyHeap : Heap := fun _ _ _ _ => none

-- The count bounds recursion. Each arm is guarded by the actual
-- branch outcome, including the final test and loop back edge.
def loop (h : Helpers) (k : Caller) : Nat → Live → Memory → Option (Invoke.State × Heap)
  | 0, l, m => do
    let s := state h m l
    let (pc,_,_) ← Visit.run (ProviderCall.heap s m.byte) (decide (l.index ≠ 0)) (ProviderCall.frame s)
    guard (pc = Transfer.startOffset)
    let (init,args) ← Transfer.mainCall s (call h m)
    let (r,after) := h.install m init
    match args with
    | none => return (leave h k l.rsp mainOffset r h.afterDrop 0 0,emptyHeap)
    | some b =>
      let (regs,heap) ← h.batch after b
      return (leave h k l.rsp b.pc r regs 0 0,heap)
  | rest+1, l, m => do
    let s := state h m l
    match ← ProviderCall.run s m.byte (decide (l.index ≠ 0)) (h.scratch l.index) (call h m) with
    | .cleanup calls =>
      return (leave h k l.rsp calls.pc (h.dispose m calls) h.afterDrop 0 0,emptyHeap)
    | .install args (.failure pc tag fault) =>
      return (leave h k l.rsp pc (call h m args) h.afterDrop tag fault,emptyHeap)
    | .install args (.more pc base count i world saved) =>
      guard (pc = backOffset)
      loop h k rest ⟨l.rsp,base,count,i,world,saved⟩ (h.install m args).2

def createStore (h : Helpers) (values : List Nat) : Memory :=
  ⟨Relocate.writeWords h.allocated.raw h.alloc.rdx values⟩

def arrive (h : Helpers) (k : Caller) (limit : Nat)
    (args : Wrapper.Arguments) : Option (Invoke.State × Heap) := do
  let t ← Transfer.setup h.old limit k.stack.rsp args h.alloc
  let f := t.providers
  loop h k f.count ⟨t.rsp,f.rbp,f.count,f.index,t.world,t.saved⟩ (createStore h t.store)

def exits (k : Caller) (out : Option (Invoke.State × Heap)) (o : Origin) :=
  ∃ s heap, out = some (s,heap) ∧ frame s k.live 78 k.stack ∧ reaches heap s o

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
abbrev Representation (I S : Type) := Memory → Regs → World I S → Prop

variable (rep : Representation I S)

def represents (m : Memory) (r : Regs) (w : World I S) :=
  rep m r w ∧ r.rcx = w.1.length ∧ r.rsi+112 < 2^64 ∧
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

-- Seven words per request: export name, optional argument vector
-- and optional provider name. A null pointer distinguishes absence
-- from an empty slice, including a call with zero arguments.
def argsAt (m : Memory) (pos : Nat) : Option (List Nat) → Prop
  | none => m.word (pos+16) = 0
  | some xs =>
    let ptr := m.word (pos+16)
    ptr ≠ 0 ∧ ptr + 8*xs.length < 2^64 ∧ m.word (pos+32) = xs.length ∧
    ∃ vs, Arguments.words ⟨some ∘ m.word,m.byte⟩ ptr vs ∧ vs.map BitVec.toNat = xs

def targetAt (m : Memory) (pos : Nat) : Option (List Nat) → Prop
  | none => m.word (pos+40) = 0
  | some key => m.word (pos+40) ≠ 0 ∧ m.word (pos+48) = key.length ∧
    Compare.bytes m.byte (m.word (pos+40)) key

def itemsAt (m : Memory) : Nat → List Request → Prop
  | _, [] => True
  | pos, (name,args,target) :: rest =>
    pos+56 < 2^64 ∧ m.word (pos+8) = name.length ∧ Compare.bytes m.byte (m.word pos) name ∧
    argsAt m pos args ∧ targetAt m pos target ∧ itemsAt m (pos+56) rest

private theorem octets {m : Constant.Memory} {ptr : Nat} {xs : List Nat}
    (bytes : Compare.bytes m ptr xs) : Octets xs := by
  obtain ⟨_,bs,_,eq⟩ := bytes
  exact (bounded 8 xs).mpr ⟨bs,eq⟩

private theorem sources (m : Memory) (i : Nat) (xs : Providers) (ok : descriptors j m i xs) :
    Sources xs ∧ ∀ key cap, (key,Provider.Sink cap) ∈ xs → cap < 2^64 := by
  induction xs generalizing i with
  | nil => simp [Sources, All]
  | cons item rest ih =>
    obtain ⟨name,p⟩ := item
    obtain ⟨_,data,tail⟩ := ok
    obtain ⟨valid,small⟩ := ih (i+1) tail
    simp only [Sources, All]
    refine ⟨⟨?_,valid⟩,?_⟩
    · cases p with
      | WasmModule _ | Bytes _ => exact octets data.1
      | Sink _ => exact True.intro
    · intro key cap found
      rcases List.mem_cons.mp found with eq | later
      · cases eq
        change m.word (j.base+i*48+24) = cap at data
        rw [← data]
        apply Relocate.wordFits
      · exact small key cap later

private theorem requests (m : Memory) (pos : Nat) (xs : List Request) (ok : itemsAt m pos xs) :
    Inputs xs ∧ xs.length < 2^64 := by
  suffices Inputs xs ∧ (xs ≠ [] → pos + 56*xs.length < 2^64) by
    refine ⟨this.1,?_⟩
    by_cases nil : xs = []
    · simp [nil]
    · have := this.2 nil; omega
  induction xs generalizing pos with
  | nil => simp [Inputs, All]
  | cons item rest ih =>
    obtain ⟨name,args,target⟩ := item
    obtain ⟨room,_,_,data,_,tail⟩ := ok
    obtain ⟨valid,size⟩ := ih (pos+56) tail
    simp only [Inputs, All]
    refine ⟨⟨?_,valid⟩,?_⟩
    · cases args with
      | none => exact True.intro
      | some xs =>
        obtain ⟨_,_,_,vs,_,eq⟩ := data
        exact (bounded 64 xs).mpr ⟨vs,eq⟩
    · intro _
      rw [List.length_cons]
      by_cases empty : rest = []
      · simpa [empty] using room
      · have := size empty; omega

-- Recover both the AnTT input precondition and the additional length
-- and capacity bounds used by RuntimeCorrectness.report_fits in Coq.
def Input.conditions (j : Input) :=
  Prepared j.sources j.input j.items ∧ j.items.length < 2^64 ∧ j.pages < 2^64 ∧
  ∀ key cap, (key,Provider.Sink cap) ∈ j.sources → cap < 2^64

theorem prepared (m : Memory) (records : descriptors j m 0 j.sources)
    (bytes : Compare.bytes m.byte j.bytes j.input) (batch : itemsAt m j.requests j.items)
    (pages : j.pages < 2^64) : j.conditions := by
  obtain ⟨good,sinks⟩ := sources j m 0 _ records
  obtain ⟨args,size⟩ := requests m j.requests _ batch
  exact ⟨⟨good,octets bytes,args⟩,size,pages,sinks⟩

structure Ready (i : Nat) (rest : Providers) (m : Memory) (r : Regs) (w : World I S) : Prop where
  world : represents rep m r w
  lookup : r.rax + 208*r.rcx < 2^64 ∧ Lookup.layout c.keyOf ⟨some ∘ m.word,m.byte⟩ r.rax w.1
  providers : descriptors j m i rest
  input : Compare.bytes m.byte j.bytes j.input
  items : itemsAt m j.requests j.items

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

variable (h : Helpers) (sp : Nat)

def returnedWorld (out : Regs × Memory) (expected : Result (World I S) Fault)
    (ok : Memory → Regs → World I S → Prop) :=
  match expected with
  | Err f => out.1.rdi = 2 ∧ out.1.rax % 256 = faultByte f
  | Ok w => out.1.rdi ≠ 2 ∧ ok out.2 out.1 w

def initial (h : Helpers) (j : Input) : Regs :=
  ⟨16,0,0,h.alloc.rdx,j.budget.isSome.toNat,j.budget.getD j.extra,0⟩

def fields (pages : Nat) : List Nat := [16,0,0,pages,16,0,0,16,0,0,0,0,0,0]

def outside (h : Helpers) (m : Memory) :=
  Relocate.unchanged m.raw h.allocated.raw h.alloc.rdx 0 112

theorem initialized (pages : Nat) (fits : pages < 2^64) :
    let m := createStore h (fields pages)
    Relocate.contains m.raw h.alloc.rdx (fields pages) ∧ outside h m := by
  apply Relocate.written
  simp [fields, fits]

def failed (e : Expect) := match e with | .Success => false | _ => true

-- Contracts for the unverified calls only. None of these hypotheses
-- specifies which branch is taken, which helper is called or the
-- overall invocation result. Failure needs no readable successor.
structure Installers : Prop where
  allocated : h.alloc.rax % 2^32 = 0
  room : h.alloc.rdx + 112 < 2^64
  pages : j.pages < 2^64
  -- Input regions are readable and independent of the allocated box.
  supplied : ∀ m, outside h m → descriptors j m 0 j.sources ∧
    Compare.bytes m.byte j.bytes j.input ∧ itemsAt m j.requests j.items
  -- Interpret the empty vectors and page quota at the allocated address.
  fresh : ∀ m, outside h m → Relocate.contains m.raw h.alloc.rdx (fields j.pages) →
    rep m (initial h j) ([], c.empty_store j.pages, (j.budget,0))
  provider : ∀ i name p rest m r w (a : Transfer.Call),
    Ready c j rep i ((name,p)::rest) m r w →
    w.1.findIdx? (fun x => Lookup.text_eq (c.keyOf x) name) = none →
    a.pointer = sp+248 → a.world = words r → accepts m a name p →
    returnedWorld (h.install m a) (install c w name p) (Ready c j rep (i+1) rest)
  main : ∀ m r w,
    Ready c j rep j.sources.length [] m r w →
    returnedWorld (h.install m ⟨Transfer.instantiateOffset,sp+248,words r,
      [0,j.bytes,j.input.length,j.mode]⟩) (c.instantiate w [] j.input j.expect)
      (fun after out next => represents rep after out next ∧ itemsAt after j.requests j.items)

structure Contracts extends Installers c j rep h sp : Prop where
  requests : ∀ m r w id,
    represents rep m r w → itemsAt m j.requests j.items →
    ∃ regs heap, h.batch m ⟨requestsOffset,
      (r.rax,r.rcx,id,(failed j.expect).toNat,r.rsi,j.requests),
      (j.items.length,sp+272,j.pages),(r.rdi,r.r8,r.r9)⟩ = some (regs,heap) ∧
      reportAt heap regs (c.requests w.1 id (failed j.expect) w.2.1 w.2.2 j.pages [] j.items)

private theorem first (spec : Contracts c j rep h sp) :
    Ready c j rep 0 j.sources (createStore h (fields j.pages)) (initial h j)
      ([], c.empty_store j.pages, (j.budget,0)) := by
  obtain ⟨store,kept⟩ := initialized h j.pages spec.pages
  obtain ⟨descs,bytes,items⟩ := spec.supplied _ kept
  refine ⟨⟨spec.fresh _ kept store,rfl,spec.room,rfl,?_,rfl⟩,⟨by simp [initial],True.intro⟩,descs,bytes,items⟩
  intro n someBudget
  change j.budget = some n at someBudget
  simp [initial, someBudget]

private theorem mode (e : Expect) (n : Nat) (ok : n % 256 = modeByte e) :
    decide (n % 256 ≠ 0) = failed e := by
  cases e <;> simp [ok,modeByte,failed]

variable (k : Caller)

private theorem last (m : Memory) (r : Regs) (w : World I S)
    (space : sp+352 = k.stack.rsp) (user : k.stack.rsp < 2^63)
    (tag : j.mode % 256 = modeByte j.expect) (spec : Contracts c j rep h sp)
    (ready : Ready c j rep j.sources.length [] m r w) :
    exits k (loop h k 0 (j.live sp j.sources.length r) m)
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
      (fun after result next => represents rep after result next ∧ itemsAt after j.requests j.items) :=
    spec.main m r w ready
  simp only [loop, show (j.live sp j.sources.length r).index = j.sources.length from rfl,
    stop, Option.bind_eq_bind, Option.some_bind, guard, show 1451 = Transfer.startOffset from rfl,
    if_true, pure_bind, send, finish]
  cases result : c.instantiate w [] j.input j.expect with
  | Err f =>
    rw [result] at contract
    obtain ⟨disc,low⟩ := contract
    simp only [if_pos disc]
    exact ⟨_,emptyHeap,rfl,validFrame _ _ _ _ _ _ _ _ space user,rfl,disc,low⟩
  | Ok next =>
    rw [result] at contract
    obtain ⟨disc,valid,items⟩ := contract
    simp only [if_neg disc]
    obtain ⟨regs,heap,ran,report⟩ := spec.requests _ _ _ w.1.length valid items
    change h.batch out.2 b = some (regs,heap) at ran
    simp only [ran, Option.bind_eq_bind, Option.some_bind]
    exact ⟨_,heap,rfl,validFrame _ _ _ _ _ _ _ _ space user,rfl,report⟩

private theorem visits (i : Nat) (xs : Providers) (m : Memory) (r : Regs) (w : World I S)
    (space : sp+352 = k.stack.rsp) (user : k.stack.rsp < 2^63)
    (tag : j.mode % 256 = modeByte j.expect) (bound : j.base + j.sources.length*48 < 2^64)
    (spec : Contracts c j rep h sp) (remaining : i + xs.length = j.sources.length)
    (ready : Ready c j rep i xs m r w) :
    exits k (loop h k xs.length (j.live sp i r) m)
      (providers c (finish c j.input j.expect j.items j.pages) w xs) := by
  induction xs generalizing i m r w with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at remaining
    subst i
    exact last c j rep h sp k m r w space user tag spec ready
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
      exact ⟨_,emptyHeap,rfl,validFrame _ _ _ _ _ _ _ _ space user,rfl⟩
    | none =>
      have contract : returnedWorld out (install c w name p) (Ready c j rep (i+1) rest) :=
        spec.provider i name p rest m r w a ready hit rfl rfl (passed j h sp i m r name p desc data)
      simp only [ProviderCall.resumed, show call h m (ProviderCall.arguments s p) = out.1 from rfl]
      cases result : install c w name p with
      | Err f =>
        rw [result] at contract
        obtain ⟨disc,low⟩ := contract
        simp only [if_pos disc]
        refine ⟨_,emptyHeap,rfl,validFrame _ _ _ _ _ _ _ _ space user,rfl,?_,out.1.rax,?_,low⟩
        · exact congrArg some disc
        · rfl
      | Ok next =>
        rw [result] at contract
        obtain ⟨disc,valid⟩ := contract
        simp only [if_neg disc, Option.bind_eq_bind, Option.some_bind, guard, if_true, pure_bind]
        exact ih (i+1) out.2 out.1 next (by omega) valid

theorem reached (limit : Nat) (space : limit+352 ≤ k.stack.rsp) (user : k.stack.rsp < 2^63)
    (tag : j.mode % 256 = modeByte j.expect) (bound : j.base + j.sources.length*48 < 2^64)
    (spec : Contracts c j rep h (k.stack.rsp-352)) :
    exits k (arrive h k limit j.args)
      (route c j.sources j.input j.expect j.items j.budget j.pages) := by
  have setup := Transfer.initialized h.old limit k.stack.rsp j.args h.alloc space user spec.allocated
  simp only [arrive, setup, Option.bind_eq_bind, Option.some_bind]
  exact visits c j rep h _ k 0 j.sources _ _ _ (by omega) user tag bound spec
    (by simp) (first c j rep h _ spec)

-- The wrapper loads the last three stack arguments into RBX, RBP
-- and R12 before calling invoke. Its R13 still holds the caller's word.
def caller (j : Input) (rsp ret : Nat) (tail : List Nat) (v : Saved) : Caller :=
  ⟨callFrame (before rsp j.args tail) ret v j.args.2,
    ⟨j.budget.isSome.toNat,j.budget.getD j.extra,j.pages,v.r13⟩⟩

theorem result (limit ret rsp : Nat) (tail : List Nat) (v : Saved)
    (user : rsp < 2^63) (space : limit + 528 ≤ rsp)
    (tag : j.mode % 256 = modeByte j.expect) (bound : j.base + j.sources.length*48 < 2^64)
    (spec : Contracts c j rep h (rsp-528)) :
    let k := caller j rsp ret tail v
    let s := before rsp j.args tail
    j.conditions ∧
    ∃ state heap regs, arrive h k limit j.args = some (state,heap) ∧
      Wrapper.run code (complete (fun args => (arrive h k limit args).map Prod.fst)) limit ret s v j.args.1 =
      some ⟨regs,v,ret,s⟩ ∧
      ∀ reply, readReply heap regs = some reply ↔
        recover reply = some (invoke c j.sources j.input j.expect j.items j.budget j.pages) := by
  constructor
  · obtain ⟨records,bytes,items⟩ := spec.supplied h.allocated (fun _ _ => rfl)
    exact prepared j h.allocated records bytes items spec.pages
  let k := caller j rsp ret tail v
  have stack : k.stack.rsp = rsp-176 := rfl
  obtain ⟨s,heap,entered,valid,exit⟩ := reached c j rep h k limit (by omega) (by omega) tag bound
    (by rw [show k.stack.rsp-352 = rsp-528 by omega]; exact spec)
  refine ⟨s,heap,?_⟩
  obtain ⟨regs,done,answer⟩ := Invoke.result c j.sources j.input j.expect j.items j.budget j.pages
    (fun args => (arrive h k limit args).map Prod.fst) j.args limit ret rsp tail v k.live heap s user space
    (by simp [entered]) valid exit
  exact ⟨regs,entered,done,answer⟩

end Invocation
