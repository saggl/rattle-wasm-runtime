-- SPDX-License-Identifier: Apache-2.0
import Results

namespace RequestLoop
open Invocation Batch
open Resolution (Triple)
open Command.Result Command.Fault

-- RSP, immutable spill slots and the mutable state at the loop head.
structure Context where
  rsp : Nat
  frame : Request.Frame
  pages : Nat

structure State where
  mem : Memory
  ptr : Nat
  fuel : Triple
  buf : Results.Buffer

structure Helpers where
  execute : Memory → Resolution.Call → Option (Wrapper.Regs × Memory)
  resize : Results.Resize

abbrev Exit := Wrapper.Regs × Wrapper.Heap

def fail (rdx : Nat) : Exit :=
  (⟨2,rdx,0,0,0,0,0⟩,emptyHeap)

def finish (k : Context) (t : State) : Exit :=
  (Results.finish t.mem t.ptr k.pages t.fuel.2.2 t.buf,Results.heap t.mem)

def push (h : Helpers) (k : Context) (t : State) (x : Nat) : State :=
  let out := Results.append h.resize (k.rsp+296) t.mem t.buf x
  {t with mem := out.1, buf := out.2}

-- Return registers at +1374. On failure RDX holds the fault.
-- On success RDX is the store and ECX tags the optional RSI.
def resumed (h : Helpers) (k : Context) (t : State) (cont : State → Option Exit)
    (out : Wrapper.Regs × Memory) : Option Exit :=
  let r := out.1
  if r.rax % 2^32 = 1 then some (fail r.rdx) else
  let next := State.mk out.2 r.rdx (r.rdi,r.r8,r.r9) t.buf
  cont (if r.rcx % 2^32 = 1 then push h k next r.rsi else next)

def act (h : Helpers) (k : Context) (t : State) (cont : State → Option Exit) :
    Option Resolution.Work → Option Exit
  | none => none
  | some .reject => some (fail 2)
  | some (.push x) => cont (push h k t x)
  | some (.execute args) => (h.execute t.mem args).bind (resumed h k t cont)

-- The count bounds the recursion. Request.run performs the initial
-- test and both back edges have identical operands and body target.
def loop (h : Helpers) (k : Context) : Nat → Nat → State → Option Exit
  | 0, i, t => do
    let .finished 2361 ← Request.run t.mem {k.frame with index := i} | none
    return finish k t
  | n+1, i, t =>
    act h k t (loop h k n ((i+1) % 2^64))
      (Resolution.run t.mem {k.frame with index := i} k.rsp t.ptr t.fuel)

def run (h : Helpers) (limit sp : Nat) (m : Memory) (b : Transfer.Batch) : Option Exit := do
  guard RequestCode.checked
  let init ← Request.enter limit sp b
  let (p,cap,len) := init.results
  loop h ⟨init.rsp,init.frame,init.pages⟩ init.frame.count init.frame.index
    ⟨m,init.store,init.fuel,⟨p,cap,len⟩⟩

variable {I S : Type}

structure Plan (I S : Type) where
  instances : List (Instance I)
  failed : Bool
  items : List Command.Request
  execute : Run I S
  -- Represents all data private to the execution helper.
  owns : Memory → Nat → Store S → Prop

structure Live (p : Plan I S) (k : Context) (ptr : Nat) (s : Store S) (m : Memory) : Prop where
  layout : Resolution.Layout m k.frame ptr p.instances s p.failed p.items
  remaining : m.word (ptr+24) = s.pages_left
  output : Results.channel m ptr s.output
  other : p.owns m ptr s

def bounded (b : Invoke.Fuel) :=
  b.2 < 2^64 ∧ ∀ n, b.1 = some n → n < 2^64

def metered (r : Triple) (budget : Invoke.Fuel) :=
  r.1 = budget.1.isSome.toNat ∧ (∀ n, budget.1 = some n → r.2.1 = n) ∧
  r.2.2 = budget.2 ∧ bounded budget

def valid (p : Plan I S) (k : Context) (t : State) (s : Store S)
    (budget : Invoke.Fuel) (xs : List Nat) :=
  metered t.fuel budget ∧ Results.valid (Live p k t.ptr s) t.mem t.buf xs

def result (p : Plan I S) (k : Context) (t : State) (xs : List Nat)
    (out : Wrapper.Regs × Memory) :
    Command.Result (Store S × Option Nat) (Command.Fault × Store S) × Invoke.Fuel → Prop
  | (.Err (fault,_),_) => out.1.rax % 2^32 = 1 ∧ out.1.rdx % 256 = Invoke.faultByte fault
  | (.Ok (s,value),budget) =>
    let r := out.1
    r.rax % 2^32 ≠ 1 ∧ valid p k ⟨out.2,r.rdx,(r.rdi,r.r8,r.r9),t.buf⟩ s budget xs ∧
    match value with
    | none => r.rcx % 2^32 ≠ 1
    | some x => r.rcx % 2^32 = 1 ∧ r.rsi = x ∧ x < 2^64

-- These obligations concern single calls. They do not specify
-- the order of requests, which path is taken or the final report.
structure Contracts (p : Plan I S) (k : Context) (h : Helpers) : Prop where
  resize : ∀ t s budget xs, valid p k t s budget xs → xs.length < p.items.length →
    Results.growth h.resize (k.rsp+296) (Live p k t.ptr s) t.mem t.buf xs
  execute : ∀ t s budget xs addr args c,
    valid p k t s budget xs → xs.length < p.items.length →
    Resolution.ready t.mem k.frame k.rsp t.ptr t.fuel addr args c →
    ∃ out, h.execute t.mem c = some out ∧
      result p k t xs out (p.execute p.instances addr args s budget)

def returned (out : Option Exit) (report : Command.Report) :=
  ∃ regs heap, out = some (regs,heap) ∧ Wrapper.reportAt heap regs report

private theorem error (f : Command.Fault) (r : Nat) (tag : r % 256 = Invoke.faultByte f) :
    returned (some (fail r)) (.Err f) := by
  refine ⟨_,_,rfl,rfl,?_⟩
  cases f <;> exact tag

variable (p : Plan I S) (k : Context) (h : Helpers)

private theorem pushed (spec : Contracts p k h) (t : State) (s : Store S)
    (b : Invoke.Fuel) (xs : List Nat) (x : Nat) (ok : valid p k t s b xs)
    (pending : xs.length < p.items.length) (fits : x < 2^64) :
    valid p k (push h k t x) s b (xs ++ [x]) :=
  ⟨ok.1,Results.appended _ _ _ _ _ _ _ ok.2 (spec.resize _ _ _ _ ok pending) fits⟩

def continues (p : Plan I S) (k : Context) (i : Nat) (cont : State → Option Exit)
    (next : Store S → Invoke.Fuel → List Nat → Command.Report) :=
  ∀ t s budget xs, valid p k t s budget xs → xs.length ≤ i → returned (cont t) (next s budget xs)

private theorem step (spec : Contracts p k h) (t : State) (s : Store S)
    (b : Invoke.Fuel) (xs : List Nat) (ok : valid p k t s b xs)
    (cont : State → Option Exit) (next : Store S → Invoke.Fuel → List Nat → Command.Report)
    (i : Nat) (count : xs.length ≤ i) (pending : i < p.items.length)
    (more : continues p k (i+1) cont next) (work : Option Resolution.Work) (task : Option Task)
    (same : Resolution.agrees t.mem k.frame k.rsp t.ptr t.fuel work task) :
    returned (act h k t cont work) (perform p.execute p.instances s b xs next task) := by
  rcases work with _|(_|x|c) <;> rcases task with _|(⟨addr,args⟩|⟨y⟩) <;>
    simp only [Resolution.agrees] at same <;> try contradiction
  · exact error Unsupported 2 rfl
  · obtain ⟨rfl,fits⟩ := same
    exact more _ _ _ _ (pushed p k h spec t s b xs x ok (by omega) fits) (by simp; omega)
  · obtain ⟨out,ran,resultOk⟩ := spec.execute _ _ _ _ addr args c ok (by omega) same
    simp only [act,ran,Option.some_bind,resumed,perform]
    rcases eq : p.execute p.instances addr args s b with ⟨(⟨after,value⟩|⟨fault,_⟩),left⟩
    · rw [eq] at resultOk
      obtain ⟨tag,live,payload⟩ := resultOk
      rw [if_neg tag]
      cases value with
      | none =>
        rw [if_neg payload]
        exact more _ _ _ xs live (by omega)
      | some x =>
        obtain ⟨present,eqx,bound⟩ := payload
        rw [if_pos present,eqx]
        exact more _ _ _ _ (pushed p k h spec _ _ _ _ _ live (by omega) bound) (by simp; omega)
    · rw [eq] at resultOk
      obtain ⟨tag,low⟩ := resultOk
      rw [if_pos tag]
      exact error fault _ low

-- Neither the call arguments nor the representation depend on which
-- index the loop is about to inspect. Only dispatch uses that index.
set_option maxRecDepth 4096

private theorem resolution (t : State) (s : Store S) (i : Nat) (q : Command.Request)
    (live : Live p k t.ptr s t.mem) (hit : p.items[i]? = some q) :
    Resolution.agrees t.mem k.frame k.rsp t.ptr t.fuel
      (Resolution.run t.mem {k.frame with index := i} k.rsp t.ptr t.fuel)
      (operation p.instances s q.2.1 (target p.instances k.frame.main p.failed q)) := by
  let f := {k.frame with index := i}
  have layout : Resolution.Layout t.mem f t.ptr p.instances s p.failed p.items :=
    ⟨live.layout.size,live.layout.room,live.layout.names,live.layout.flag,live.layout.count,
      live.layout.items,live.layout.exports,live.layout.refs,live.layout.box,live.layout.data⟩
  have act := Resolution.item t.mem f k.rsp t.ptr t.fuel p.instances s p.failed p.items q layout hit
  have same (w : Option Resolution.Work) (op : Option Task) :
      Resolution.agrees t.mem f k.rsp t.ptr t.fuel w op =
        Resolution.agrees t.mem k.frame k.rsp t.ptr t.fuel w op := by
    rcases w with _|(_|_|_) <;> rcases op with _|(_|_) <;> rfl
  rw [← same]
  exact act

theorem batch (spec : Contracts p k h) (bound : p.items.length < 2^64)
    (i : Nat) (rest : List Command.Request)
    (suffix : p.items.drop i = rest) (size : i+rest.length = p.items.length) :
    continues p k i (loop h k rest.length i)
      (fun s b xs => requests p.execute p.instances k.frame.main p.failed s b k.pages xs rest) := by
  induction rest generalizing i with
  | nil =>
    intro t s b xs ok count
    have live := ok.2.2 t.mem (fun _ _ => rfl)
    have stop := Request.finished t.mem {k.frame with index := i}
      (show i = k.frame.count by rw [live.layout.count]; exact size)
    simp only [List.length_nil,loop,stop,Option.bind_eq_bind,Option.some_bind]
    refine ⟨_,_,rfl,?_⟩
    rw [ok.1.2.2.1]
    exact Results.report _ _ _ _ _ _ _ _ _ _ _ live.layout.box live.remaining live.output ok.2.1
  | cons q rest ih =>
    intro t s b xs ok count
    have live := ok.2.2 t.mem (fun _ _ => rfl)
    have hit : p.items[i]? = some q := by
      have hd := congrArg List.head? suffix
      simpa using hd
    have tail : p.items.drop (i+1) = rest := by
      rw [← List.drop_drop, suffix]
      rfl
    simp only [List.length_cons] at size
    have more := ih (i+1) tail (by omega)
    simp only [List.length_cons,loop,Nat.mod_eq_of_lt (show i+1 < 2^64 by omega)]
    rw [Batch.step]
    exact step p k h spec t s b xs ok _ _ i count (by omega) more _ _ (resolution p k t s i q live hit)

def context (j : Input) (sp : Nat) (r : Wrapper.Regs) (id : Nat) : Context :=
  ⟨sp-448,⟨r.rax,r.rcx,id,(failed j.expect).toNat,j.requests,j.items.length,0⟩,j.pages⟩

private theorem empty (P : Memory → Prop) (m : Memory) (live : P m) :
    Results.valid P m ⟨16,0,0⟩ [] := by
  refine ⟨⟨rfl,by decide,by decide,fun i hi => by simp at hi⟩,?_⟩
  intro n same
  have eq : n.raw = m.raw := by
    funext i
    exact same i (by simp; omega)
  cases n
  cases m
  cases eq
  exact live

theorem entered (j : Input) (limit sp : Nat) (m : Memory) (r : Wrapper.Regs) (id : Nat)
    (s : Store S) (b : Invoke.Fuel)
    (room : limit+448 ≤ sp) (user : sp < 2^63)
    (same : p.items = j.items) (flag : p.failed = failed j.expect)
    (bound : j.items.length < 2^64)
    (live : Live p (context j sp r id) r.rsi s m)
    (budget : metered (r.rdi,r.r8,r.r9) b)
    (spec : Contracts p (context j sp r id) h) :
    returned (run h limit sp m ⟨Invoke.requestsOffset,
      (r.rax,r.rcx,id,(failed j.expect).toNat,r.rsi,j.requests),
      (j.items.length,sp+272,j.pages),(r.rdi,r.r8,r.r9)⟩)
      (requests p.execute p.instances id (failed j.expect) s b j.pages [] j.items) := by
  have more := batch p _ h spec (by rw [same]; exact bound) 0 j.items
    (by simp [same]) (by simp [same])
  have start := Request.entered j limit sp id r room user
  simp only [run,guard,RequestCode.matched,if_true,pure_bind,start,Option.bind_eq_bind,Option.some_bind]
  have done := more ⟨m,r.rsi,(r.rdi,r.r8,r.r9),⟨16,0,0⟩⟩ s b [] ⟨budget,empty _ _ live⟩ (Nat.le_refl 0)
  rw [flag] at done
  exact done

-- Instantiate the two previously abstract request handlers. The
-- installers now supply the instance, store and request layouts.
abbrev Calls (I S : Type) := Invoke.Calls (Instance I) (Store S)
abbrev Rep (I S : Type) := Representation (Instance I) (Store S)

def calls (c : Calls I S) (exec : Run I S) : Calls I S :=
  {c with keyOf := Instance.name, requests := requests exec}

def helpers (a : Invocation.Helpers) (h : Helpers) (limit sp : Nat) : Invocation.Helpers :=
  {a with batch := run h limit sp}

def plan (j : Input) (exec : Run I S) (all : List (Instance I))
    (owns : Memory → Nat → Store S → Prop) : Plan I S :=
  ⟨all,failed j.expect,j.items,exec,owns⟩

def installed (j : Input) (exec : Run I S) (rep : Rep I S) (h : Helpers) (sp : Nat) :=
  ∀ m r w id, represents rep m r w → itemsAt m j.requests j.items →
    bounded w.2.2 ∧ ∃ owns, Live (plan j exec w.1 owns) (context j sp r id) r.rsi w.2.1 m ∧
      Contracts (plan j exec w.1 owns) (context j sp r id) h

theorem command (j : Input) (c : Calls I S) (exec : Run I S) (rep : Rep I S)
    (a : Invocation.Helpers) (limit ret rsp : Nat) (tail : List Nat) (v : Wrapper.Saved)
    (user : rsp < 2^63) (space : limit + 976 ≤ rsp)
    (tag : j.mode % 256 = modeByte j.expect) (bound : j.base + j.sources.length*48 < 2^64)
    (load : Installers (calls c exec) j rep (helpers a h limit (rsp-528)) (rsp-528))
    (start : installed j exec rep h (rsp-528)) :
    let k := caller j rsp ret tail v
    let s := Wrapper.before rsp j.args tail
    let enter := arrive (helpers a h limit (rsp-528)) k limit
    j.conditions ∧
    ∃ state heap regs, enter j.args = some (state,heap) ∧
      Wrapper.run Wrapper.code (Invoke.complete (fun args => (enter args).map Prod.fst))
        limit ret s v j.args.1 = some ⟨regs,v,ret,s⟩ ∧
      ∀ reply, Wrapper.readReply heap regs = some reply ↔
        Command.recover reply = some
          (Invoke.invoke (calls c exec) j.sources j.input j.expect j.items j.budget j.pages) := by
  apply Invocation.result _ _ _ _ _ _ _ _ _ user (by omega) tag bound
  refine ⟨load,?_⟩
  intro m r w id ok items
  obtain ⟨fits,owns,live,spec⟩ := start _ _ _ id ok items
  obtain ⟨sources,input,requests⟩ := load.supplied a.allocated (fun _ _ => rfl)
  have size := (prepared j _ sources input requests load.pages).2.1
  exact entered (plan j exec w.1 owns) h j limit (rsp-528) m r id w.2.1 w.2.2
    (by omega) (by omega) rfl rfl size live
    ⟨ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2,fits⟩ spec

end RequestLoop
