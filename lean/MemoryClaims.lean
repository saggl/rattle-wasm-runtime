-- SPDX-License-Identifier: Apache-2.0
-- Reviewed block-model statements, independent of their proof bodies.
-- These protect existing contracts; they are not independent processor proofs.
import Execution
import Write

-- Keep changed addresses and frame offsets from expanding reads or the machine.
attribute [local irreducible] Relocate.word Clone.run

namespace Constant
example : ∀ (mem : Memory) (limit ret : Nat) (xs : List (BitVec 8))
    (s : Dispatch.Stack) (rbx ptr : Nat) (_readable : slice mem ptr xs)
    (_bounds : ptr + xs.length < 2^64) (_user : s.rsp < 2^63)
    (_space : limit + 32 * frames xs ≤ s.rsp),
    run code mem limit s ret rbx ptr xs.length =
      some ⟨Integer.constant_bits (xs.map BitVec.toNat), rbx, ret, s, accesses ptr xs⟩ :=
  @Constant.result
end Constant

namespace Load
example : ∀ (h : Heap) (base : Nat) (ps : List Page)
    (_layout : Layout h base ps) (signed : Bool) (fuel : Nat)
    (s : Dispatch.Stack) (ret limit addr n : Nat) (saved : Saved)
    (_address : addr < 2^32) (_size : n < 2^32) (_user : s.rsp < 2^63)
    (_budget : max 1 n ≤ fuel) (_space : limit + 48 * max 1 n ≤ s.rsp),
    ∃ reads, run code h base ps.length limit signed fuel s ret saved addr n =
      some ⟨load_bytes n (contents ps) addr signed, saved, ret, s, reads⟩ ∧
      ∀ r ∈ reads, allowed base ps r :=
  @Load.result
end Load

namespace Write
example : ∀ (mem : Constant.Memory) (ps updated : Pages) (addr ptr j : Nat)
    (xs : List (BitVec 8)) (_source : Constant.slice mem ptr xs)
    (_valid : ptr + xs.length < 2^64) (_address : addr < 2^32)
    (_wrote : run code putCode mem ps addr ptr xs.length = some updated),
    Load.read_byte updated j =
      if addr ≤ j ∧ j < 2^32 then
        (xs[j-addr]?.map BitVec.toNat).getD (Load.read_byte ps j)
      else Load.read_byte ps j :=
  @Write.effect
end Write

namespace Clone
open Invocation
example : ∀ (m : Relocate.Memory) (src dst count : Nat)
    (_disjoint : apart src dst (8*count)) (_fits : 8*count < 2^64),
    let after := copy m src dst (8*count)
    (∀ i, i < count → Relocate.word after (dst+8*i) = Relocate.word m (src+8*i)) ∧
      Relocate.unchanged after m dst 0 (8*count) :=
  @Clone.effect

example : ∀ (resize : Results.Resize) (limit sp : Nat) (m : Memory) (src : Nat)
    (xs : List (BitVec 64)) (P : Memory → Prop) (_live : P m)
    (_room : limit+208 ≤ sp) (_user : sp < 2^63) (_bound : src+8*xs.length < 2^64)
    (_words : Arguments.words (Request.heap m) src xs)
    (_alloc : fresh resize sp m src xs.length P),
    ∃ b after, run resize limit sp m (sp+64) (16,0,0) src xs.length = some (b,after) ∧
      b.ptr ≠ 0 ∧ Results.stored after b (xs.map BitVec.toNat) ∧ P after :=
  @Clone.result
end Clone
