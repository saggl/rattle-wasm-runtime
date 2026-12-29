-- SPDX-License-Identifier: Apache-2.0
-- Reviewed block-model contracts, including the helper obligations they assume.
-- Protecting these statements does not discharge those obligations.
import Execution

attribute [local irreducible] Run.inspect Run.selected Evaluate.run
  Results.valid Clone.fresh Nat.sub

namespace Run
open Invocation (Memory)
open Entry (Instance)

example : ∀ (m : Memory) (base i j arg : Nat) (all : List Instance) (xs : List (BitVec 64))
    (_data : layout m base all) (_words : Arguments.words (Request.heap m) arg xs)
    (_bound : arg+8*xs.length < 2^64),
    let choice := selected all i j (xs.map BitVec.toNat)
    inspect m base all.length i j arg xs.length = some choice ∧
      ∀ n ret, choice = some (n,ret) → n+1 < 2^64 :=
  @Run.checkedEntry
end Run

namespace Evaluate
open Invocation (Memory)
open Entry

example : ∀ {S : Type} (l : Layout S) (cycle : Cycle S) (all : List Instance) (helper : Helper)
    (limit sp base fuel : Nat) (_room : limit+352 ≤ sp) (_user : sp < 2^63)
    (_spec : ∀ m b s, l.active m b s →
      ∃ after out, helper (call (sp-352) base all.length) m b = some (after,out) ∧
        transition l after out (cycle all s))
    (m : Memory) (b : Block) (s : State S) (_live : l.active m b s),
    ∃ e, run helper limit sp base all.length fuel m b = some e ∧
      agrees l e (execution cycle fuel all s) :=
  @Evaluate.result
end Evaluate

namespace Execution
open Invocation
open RequestLoop (Context State Live valid)
open Entry (Program)
open Cycle (Resources)

example : ∀ (p : RequestLoop.Plan Program Resources) (k : Context)
    (rules : Tick.Rules) (h : Step.Helpers)
    (limit : Nat) (_room : limit+2736 ≤ k.rsp) (_user : k.rsp < 2^63)
    (_spec : ∀ t s budget xs, valid p k t s budget xs → xs.length < p.items.length →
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
        Step.Contracts l (rsp-352-640) rules p.instances h k.frame.instances)
    (t : State) (s : Batch.Store Resources) (budget : Invoke.Fuel) (xs : List Nat)
    (addr : Batch.Address) (args : List Nat) (call : Resolution.Call)
    (_ok : valid p k t s budget xs) (_pending : xs.length < p.items.length)
    (_ready : Resolution.ready t.mem k.frame k.rsp t.ptr t.fuel addr args call),
    ∃ out, Run.run (engine h limit) limit k.rsp t.mem call = some out ∧
      RequestLoop.result p k t xs out (run rules p.instances addr args s budget) :=
  @Execution.result
end Execution
