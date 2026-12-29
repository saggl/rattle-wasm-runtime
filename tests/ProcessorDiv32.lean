-- SPDX-License-Identifier: Apache-2.0
import Isa.X86.Decode
import Isa.Sem
open Isa Isa.Core Isa.X86 Isa.X86.Dec
namespace ProcessorDiv32
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

-- All register groups, accumulator aliases, ignored REX fields, and adjacent
-- existing NOT/64-bit DIV encodings. Memory DIV remains outside the new row.
def examples : List (Bytes × Instr) := [
  ([0xf7,0xf1], sI .div [.r 1 32]),
  ([0xf7,0xf0], sI .div [.r 0 32]),
  ([0xf7,0xf2], sI .div [.r 2 32]),
  ([0xf7,0xf7], sI .div [.r 7 32]),
  ([0x41,0xf7,0xf0], sI .div [.r 8 32]),
  ([0x41,0xf7,0xf7], sI .div [.r 15 32]),
  ([0x40,0xf7,0xf6], sI .div [.r 6 32]),
  ([0x45,0xf7,0xf1], sI .div [.r 9 32]),
  ([0x4b,0xf7,0xf1], sI .div [.r 9 64]),
  ([0xf7,0xd1], sI .not [.r 1 32])]

theorem decoded : ∀ p ∈ examples, decode p.1 = some (p.2, p.1.length) := by decide +kernel

def rejected : List Bytes := [
  [0xf7], [0x41,0xf7], [0xf7,0x31], [0x66,0xf7,0xf1],
  [0xf0,0xf7,0xf1], [0xf2,0xf7,0xf1], [0xf3,0xf7,0xf1], [0xf7,0xf9]]

theorem rejects : ∀ bs ∈ rejected, decode bs = none := by decide +kernel

-- Full effect, including the fault guard, undefined flags and the standard
-- timing observer's three words (high dividend, low dividend, divisor).
-- All expressions read the input registers, also when the divisor is EAX/EDX.
theorem effect (c : Fin 16) :
    sem (sI .div [.r c 32]) = some
      ({ sets := [(rax, .op .div2 (.c 0#64)
                    (((E.reg rdx).ext 0 32).shl 32 |>.or ((E.reg rax).ext 0 32)) ((E.reg c).ext 0 32)),
                  (rdx, .op .rem2 (.c 0#64)
                    (((E.reg rdx).ext 0 32).shl 32 |>.or ((E.reg rax).ext 0 32)) ((E.reg c).ext 0 32))],
         undef := [.cf, .zf, .sf, .of],
         leaks := [(E.reg rdx).ext 0 32, (E.reg rax).ext 0 32, (E.reg c).ext 0 32],
         require := [.op2 .ltu ((E.reg rdx).ext 0 32) ((E.reg c).ext 0 32)] } : Micro) := by
  revert c
  decide +kernel

-- The high-word guard is exactly nonzero divisor and quotient fitting in EAX.
theorem bound_exact (d a c : BitVec 32) :
    d.toNat < c.toNat ↔ c.toNat ≠ 0 ∧ (d ++ a).toNat / c.toNat < 2 ^ 32 := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt a.isLt, Nat.shiftLeft_eq]
  have al := a.isLt
  constructor
  · intro h
    have hl : (d.toNat + 1) * 2 ^ 32 ≤ c.toNat * 2 ^ 32 := Nat.mul_le_mul_right _ h
    exact ⟨by omega, Nat.div_lt_of_lt_mul (by omega)⟩
  · rintro ⟨nz, q⟩
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < c.toNat)).mp q
    omega

#print axioms decoded
#print axioms rejects
#print axioms effect
#print axioms bound_exact
end ProcessorDiv32
