-- SPDX-License-Identifier: Apache-2.0
-- Expanded statements include the complete effect, timing observations and fault guard.
import ProcessorDiv32
open Isa Isa.Core Isa.X86 Isa.X86.Dec ProcessorDiv32

example : ∀ p ∈ [
  ([0xf7,0xf1], sI .div [.r 1 32]),
  ([0xf7,0xf0], sI .div [.r 0 32]),
  ([0xf7,0xf2], sI .div [.r 2 32]),
  ([0xf7,0xf7], sI .div [.r 7 32]),
  ([0x41,0xf7,0xf0], sI .div [.r 8 32]),
  ([0x41,0xf7,0xf7], sI .div [.r 15 32]),
  ([0x40,0xf7,0xf6], sI .div [.r 6 32]),
  ([0x45,0xf7,0xf1], sI .div [.r 9 32]),
  ([0x4b,0xf7,0xf1], sI .div [.r 9 64]),
  ([0xf7,0xd1], sI .not [.r 1 32])], decode p.1 = some (p.2, p.1.length) :=
  @decoded

example : ∀ bs ∈ [
  [0xf7], [0x41,0xf7], [0xf7,0x31], [0x66,0xf7,0xf1],
  [0xf0,0xf7,0xf1], [0xf2,0xf7,0xf1], [0xf3,0xf7,0xf1], [0xf7,0xf9]], decode bs = none :=
  @rejects

example : ∀ (c : Fin 16),
    sem (sI .div [.r c 32]) = some
      ({ sets := [(rax, .op .div2 (.c 0#64)
                    (((E.reg rdx).ext 0 32).shl 32 |>.or ((E.reg rax).ext 0 32)) ((E.reg c).ext 0 32)),
                  (rdx, .op .rem2 (.c 0#64)
                    (((E.reg rdx).ext 0 32).shl 32 |>.or ((E.reg rax).ext 0 32)) ((E.reg c).ext 0 32))],
         undef := [.cf, .zf, .sf, .of],
         leaks := [(E.reg rdx).ext 0 32, (E.reg rax).ext 0 32, (E.reg c).ext 0 32],
         require := [.op2 .ltu ((E.reg rdx).ext 0 32) ((E.reg c).ext 0 32)] } : Micro) :=
  @effect

example : ∀ (d a c : BitVec 32),
    d.toNat < c.toNat ↔ c.toNat ≠ 0 ∧ (d ++ a).toNat / c.toNat < 2 ^ 32 :=
  @bound_exact
