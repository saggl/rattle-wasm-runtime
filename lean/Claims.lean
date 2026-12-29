-- SPDX-License-Identifier: Apache-2.0
-- Reviewed statements. Keep independent of the proofs, including binder order.
import Execution
import Relocate

namespace Arguments
open Load (Heap Read)

example : ∀ (h : Heap) (ptr arg : Nat) (ts : List (BitVec 8)) (xs : List (BitVec 64))
    (_params : Constant.slice h.byte ptr ts) (_args : words h arg xs)
    (_table : ptr + ts.length < 2^64) (_vector : arg + 8*xs.length < 2^64),
    run code h ptr ts.length arg xs.length =
      some ((accepts (ts.map BitVec.toNat) (xs.map BitVec.toNat)).toNat, reads ptr arg ts xs) :=
  @Arguments.result

example : ∀ (ts : List (BitVec 8)) (xs : List (BitVec 64)) (ptr arg : Nat) (r : Read)
    (_access : r ∈ reads ptr arg ts xs),
    (r.2 = 1 ∧ ptr ≤ r.1 ∧ r.1 < ptr + ts.length) ∨
    (r.2 = 8 ∧ arg ≤ r.1 ∧ r.1 + 8 ≤ arg + 8*xs.length) :=
  @Arguments.within

end Arguments

namespace Relocate

example : ∀ (m : Memory) (base lo hi : Nat) (rows : List (Nat × Nat))
    (_valid : table m lo hi (base+first) rows) (_count : first + 24 * rows.length = stop)
    (_separate : entry + code.length ≤ lo) (_ordered : lo ≤ hi) (_fits : base + hi ≤ 2^64),
    run code base rows.length m = some (applyRows base m rows) ∧
    unchanged (applyRows base m rows) m base lo hi :=
  @Relocate.result

end Relocate

namespace Command

example : ∀ (sources : Providers) (input : List Nat) (items : List Request),
    Prepared sources input items ↔
      (∀ item ∈ sources, sourceFits item.2) ∧ Fits 8 input ∧
      (∀ item ∈ items, ∀ xs, item.2.1 = some xs → Fits 64 xs) :=
  @Command.prepared

example : ∀ (r : Report) (v : Reply), command r = v ↔ recover v = some r :=
  @Command.exact_result

end Command

namespace Execution
open Invocation
open Entry (Program)
open Cycle (Resources)

attribute [local irreducible] Execution.helpers Invocation.arrive Wrapper.run
  Wrapper.readReply Invoke.invoke RequestLoop.helpers Nat.sub

set_option maxRecDepth 8192

example : ∀ (rules : Tick.Rules) (h : Step.Helpers)
    (j : Input) (c : RequestLoop.Calls Program Resources) (rep : RequestLoop.Rep Program Resources)
    (a : Invocation.Helpers)
    (limit ret rsp : Nat) (tail : List Nat) (v : Wrapper.Saved)
    (_user : rsp < 2^63) (_space : limit + 3712 ≤ rsp)
    (_tag : j.mode % 256 = modeByte j.expect) (_bound : j.base + j.sources.length*48 < 2^64)
    (_load : Installers (RequestLoop.calls c (run rules)) j rep
      (RequestLoop.helpers a (helpers h limit (rsp-528)) limit (rsp-528)) (rsp-528))
    (_start : installed rules h j rep (rsp-528)),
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
          j.sources j.input j.expect j.items j.budget j.pages) :=
  @Execution.command

end Execution
