-- SPDX-License-Identifier: Apache-2.0
import Run
import Step

namespace Execution
open Invocation
open RequestLoop (Context State Live valid metered)
open Entry (Program)
open Cycle (Resources)

variable (p : RequestLoop.Plan Program Resources) (k : Context)
  (rules : Tick.Rules) (h : Step.Helpers)

abbrev run (rules : Tick.Rules) := Entry.run (Cycle.cycle (Guest.call_instruction (Tick.tick rules)))

def engine (limit : Nat) : Run.Helpers := ⟨h.resize,Step.run h limit⟩

private theorem billed (r : Resolution.Triple) (b : Invoke.Fuel) (n left : Nat)
    (ok : metered r b) (room : n < 2^64) (remaining : left ≤ n) :
    metered (r.1,r.2.1,Run.charged r.2.2 n left) (Run.bill b n left) := by
  obtain ⟨tag,cap,spent,bound⟩ := ok
  refine ⟨tag,cap,?_,?_,bound.2⟩
  · rw [spent]
    exact Run.saturation b n left bound.1 room remaining
  · simp only [Run.bill,Integer.ltb]
    by_cases small : b.2 + (n-left) < 2^64
    · rw [decide_eq_true small]
      exact small
    · rw [decide_eq_false small]
      exact (by decide : (2:Nat)^64-1 < 2^64)

-- A cycle must preserve the layout of the installed instances and
-- the live request and results buffers.
def restored (t : State) (xs : List Nat) (l : Evaluate.Layout Resources) :=
  ∀ m ptr s, l.store m ptr s → Results.valid (Live p k ptr s) m t.buf xs

private theorem finished (t : State) (xs : List Nat) (l : Evaluate.Layout Resources)
    (b : Invoke.Fuel) (limit : Nat) (out : Evaluate.Exit) (ans : Entry.Outcome Resources × Nat)
    (room : limit < 2^64) (remaining : ans.2 ≤ limit)
    (ok : metered t.fuel b) (stable : restored p k t xs l) (effect : Evaluate.agrees l out ans) :
    RequestLoop.result p k t xs (Run.finish t.fuel limit out) (ans.1,Run.bill b limit ans.2) := by
  rcases ans with ⟨(⟨s,value⟩|⟨f,s⟩),left⟩
  · obtain ⟨used,tag,store,word⟩ := effect
    refine ⟨?_,⟨?_,stable _ _ _ store⟩,?_⟩
    · simp [Run.finish,tag]
    · simp only [Run.finish,used]
      exact billed _ _ _ _ ok room remaining
    · cases value <;> exact word
  · obtain ⟨_,tag,low,_⟩ := effect
    exact ⟨by simp [Run.finish,tag],low⟩

-- The active layout must survive the instruction call, allocation
-- and caller restoration, including all live data in earlier frames.
def prepared :=
  ∀ t s budget xs, valid p k t s budget xs → xs.length < p.items.length →
    Run.layout t.mem k.frame.instances p.instances ∧
    ∀ i j arg (vs : List (BitVec 64)) n ret,
    arg ≠ 0 → arg + 8*vs.length < 2^64 → Arguments.words (Request.heap t.mem) arg vs →
    Run.selected p.instances i j (vs.map BitVec.toNat) = some (n,ret) →
    let rsp := k.rsp-288
    let keep := fun m => Results.valid (Live p k t.ptr s) m t.buf xs
    Clone.fresh h.resize rsp t.mem arg vs.length keep ∧
    ∀ (b : Results.Buffer) m, b.ptr ≠ 0 → Results.stored m b (vs.map BitVec.toNat) → keep m →
    ∃ l : Evaluate.Layout Resources,
      l.active m (Run.machine i j b ret t.ptr)
        (Run.initial (i,j) (vs.map BitVec.toNat) ret,[],s) ∧
      restored p k t xs l ∧
      Step.Contracts l (rsp-352-640) rules p.instances h k.frame.instances

set_option maxRecDepth 4096
theorem result (limit : Nat) (room : limit+2736 ≤ k.rsp) (user : k.rsp < 2^63)
    (spec : prepared p k rules h)
    (t : State) (s : Batch.Store Resources) (budget : Invoke.Fuel) (xs : List Nat)
    (addr : Batch.Address) (args : List Nat) (call : Resolution.Call)
    (ok : valid p k t s budget xs) (pending : xs.length < p.items.length)
    (ready : Resolution.ready t.mem k.frame k.rsp t.ptr t.fuel addr args call) :
    ∃ out, Run.run (engine h limit) limit k.rsp t.mem call = some out ∧
      RequestLoop.result p k t xs out (run rules p.instances addr args s budget) := by
  unfold run
  obtain ⟨i,j⟩ := addr
  obtain ⟨arg,vs,rfl,nz,bound,words,rfl⟩ := ready
  rw [List.length_map] at bound ⊢
  have live := ok.2.2 t.mem (fun _ _ => rfl)
  obtain ⟨data,start⟩ := spec t s budget xs ok pending
  rw [live.layout.size,Run.started (engine h limit) limit k.rsp _ _ _ _ _ _ _ _ _ _ (by omega)
    user data words bound ok.1,Run.entry]
  cases hit : Run.selected p.instances i j (vs.map BitVec.toNat) with
  | none => exact ⟨_,rfl,rfl,rfl⟩
  | some info =>
    obtain ⟨n,ret⟩ := info
    obtain ⟨fresh,init⟩ := start _ _ _ _ _ _ nz bound words hit
    obtain ⟨b,m,cloned,ptr,stored,kept⟩ := Clone.result h.resize limit (k.rsp-288)
      t.mem arg vs _ ok.2 (by omega) (by omega) bound words fresh
    obtain ⟨l,active,stable,contracts⟩ := init b m ptr stored kept
    have one := Step.result l rules p.instances h k.frame.instances limit (k.rsp-288-352)
      (by omega) (by omega) contracts
    obtain ⟨e,executed,correct⟩ := Evaluate.result l (Cycle.cycle (Guest.call_instruction (Tick.tick rules))) p.instances
      (Step.run h limit) limit (k.rsp-288)
      k.frame.instances (Run.allowance budget n) (by omega) (by omega) one _ _ _ active
    simp only [engine,cloned,executed,Option.bind_eq_bind,Option.some_bind]
    have size := (Run.checkedEntry t.mem k.frame.instances i j arg p.instances vs
      data words bound).2 n ret hit
    have fits := Run.fits budget n ok.1.2.2.2 size
    exact ⟨_,rfl,finished p k t xs l budget _ e _ fits
      (Entry.remaining _ _ _ _) ok.1 stable correct⟩

def helpers (limit sp : Nat) : RequestLoop.Helpers :=
  ⟨Run.run (engine h limit) limit (sp-448),h.resize⟩

def ready :=
  prepared p k rules h ∧
  ∀ t s budget xs, valid p k t s budget xs → xs.length < p.items.length →
    Results.growth h.resize (k.rsp+296) (Live p k t.ptr s) t.mem t.buf xs

def installed (j : Input) (rep : RequestLoop.Rep Program Resources) (sp : Nat) :=
  ∀ m r w id, represents rep m r w → itemsAt m j.requests j.items →
    RequestLoop.bounded w.2.2 ∧ ∃ owns,
      let plan := RequestLoop.plan j (run rules) w.1 owns
      let ctx := RequestLoop.context j sp r id
      Live plan ctx r.rsi w.2.1 m ∧ ready plan ctx rules h

-- Through instruction and nested entry we need 3712 bytes,
-- including return addresses. Nested helpers need additional space.
theorem command (j : Input) (c : RequestLoop.Calls Program Resources) (rep : RequestLoop.Rep Program Resources)
    (a : Invocation.Helpers)
    (limit ret rsp : Nat) (tail : List Nat) (v : Wrapper.Saved)
    (user : rsp < 2^63) (space : limit + 3712 ≤ rsp)
    (tag : j.mode % 256 = modeByte j.expect) (bound : j.base + j.sources.length*48 < 2^64)
    (load : Installers (RequestLoop.calls c (run rules)) j rep
      (RequestLoop.helpers a (helpers h limit (rsp-528)) limit (rsp-528)) (rsp-528))
    (start : installed rules h j rep (rsp-528)) :
    let k := caller j rsp ret tail v
    let s := Wrapper.before rsp j.args tail
    let rh := helpers h limit (rsp-528)
    let enter := arrive (RequestLoop.helpers a rh limit (rsp-528)) k limit
    j.conditions ∧
    ∃ state heap regs, enter j.args = some (state,heap) ∧
      Wrapper.run Wrapper.code (Invoke.complete (fun args => (enter args).map Prod.fst))
        limit ret s v j.args.1 = some ⟨regs,v,ret,s⟩ ∧
      ∀ reply, Wrapper.readReply heap regs = some reply ↔
        Command.recover reply = some (Invoke.invoke (RequestLoop.calls c (run rules))
          j.sources j.input j.expect j.items j.budget j.pages) := by
  apply RequestLoop.command (helpers h limit (rsp-528)) j c (run rules) rep a
    limit ret rsp tail v user (by omega) tag bound load
  intro m r w id ok items
  obtain ⟨fits,owns,live,spec,growth⟩ := start _ _ _ id ok items
  refine ⟨fits,owns,live,growth,?_⟩
  intro t s budget xs addr args call valid pending passed
  exact result _ (RequestLoop.context j (rsp-528) r id) rules h limit
    (by simp [RequestLoop.context]; omega) (by simp [RequestLoop.context]; omega)
    spec t s budget xs addr args call valid pending passed

end Execution
