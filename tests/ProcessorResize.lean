-- SPDX-License-Identifier: Apache-2.0
import ProcessorResizeMachine
import Isa.FnTerm
namespace ProcessorResize
open Isa Isa.Core Isa.X86 Isa.Sym
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem high_pre (count size ret : W) (high : 2^63 ≤ count.toNat) :
    highCert.2.Pre calls [count,size,ret] := by
  have cb := count.isLt
  have sb := size.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts,List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true]
  word_nat
  simp only [Nat.mod_eq_of_lt count.isLt]
  simp [show ¬ count.toNat < 32769 by omega]
  omega

theorem product_pre (count size ret : W)
    (low : count.toNat < 2^63) (large : 2^63 ≤ count.toNat*size.toNat) :
    productCert.2.Pre calls [count,size,ret] := by
  have cb := count.isLt
  have sb := size.isLt
  have nz : size.toNat ≠ 0 := by intro z; simp [z] at large
  have slow : 32768 < count.toNat ∨ 32768 < size.toNat := by
    by_cases hc : 32768 < count.toNat
    · exact Or.inl hc
    by_cases hs : 32768 < size.toNat
    · exact Or.inr hs
    have bound := Nat.mul_le_mul (show count.toNat ≤ 32768 by omega) (show size.toNat ≤ 32768 by omega)
    omega
  have quotient : (2^63-1)/size.toNat < count.toNat := by
    exact (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have qb : (9223372036854775807 / size.toNat) < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  have divword : (Op.eval .div2 0 9223372036854775807 size).toNat =
      9223372036854775807 / size.toNat := by
    simp [Op.eval,Nat.mod_eq_of_lt qb]
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts,List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true]
  word_nat
  simp only [Nat.mod_eq_of_lt count.isLt]
  by_cases small : count.toNat < 32769
  all_goals simp_all
  all_goals omega

theorem rejected_values (i : Fin 2) (count size ret : W) :
    (cert i).2.eval calls [count,size,ret] = [1,0] := by
  by_cases h : i.val = 0
  all_goals simp only [cert,h,ite_true,ite_false]
  all_goals simp only [reduceFnEval]
  all_goals rfl

-- The count and byte product are mathematical naturals, without word wrapping.
theorem rejects (base : W) (s : State) (u : Nat → Loc → W)
    (invalid : 2^63 ≤ (s.reg 1).toNat ∨ 2^63 ≤ (s.reg 1).toNat*(s.reg 8).toNat)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (codeRoom : base.toNat + bs.length ≤ 2^64)
    (stackRoom : (s.reg 4).toNat + 8 ≤ 2^64) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      out.reg 0 = 1 ∧ out.reg 2 = 0 ∧
      out.rip = s.mem.word (s.reg 4) 8 0 ∧ out.reg 4 = s.reg 4+8 ∧
      out.mem = s.mem ∧
      (∀ l, l ∉ [0,2,4,10,16,17,18,19] → out.reg l = s.reg l) ∧
      (∀ e ∈ es, e.size = 0 ∨
        (e.isStore = false ∧ (s.reg 4).toNat ≤ e.addr.toNat ∧ e.addr.toNat+e.size ≤ (s.reg 4).toNat+8)) ∧
      (∀ e ∈ es, img.Runs base e) := by
  have choose : ∃ i : Fin 2, (cert i).2.Pre calls [s.reg 1,s.reg 8,s.mem.word (s.reg 4) 8 0] := by
    by_cases h : 2^63 ≤ (s.reg 1).toNat
    · exact ⟨0,high_pre _ _ _ h⟩
    · exact ⟨1,product_pre _ _ _ (by omega) (by omega)⟩
  obtain ⟨i,condition⟩ := choose
  obtain ⟨n,out,es,ran,rax,rdx,ret,sp,mem,regs,safe,inside⟩ :=
    execute_path i base s u loaded pc codeRoom stackRoom condition
  rw [rejected_values] at rax rdx
  exact ⟨n,out,es,ran,rax,rdx,ret,sp,mem,regs,safe,inside⟩
#print axioms rejects
end ProcessorResize
