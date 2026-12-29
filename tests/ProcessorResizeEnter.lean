-- SPDX-License-Identifier: Apache-2.0
import ProcessorResizeEnterMachine
import Isa.FnTerm
namespace ProcessorResizeEnter
open Isa Isa.Core Isa.X86 Isa.Sym
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem small_pre (count align : W) (positive : 0 < count.toNat)
    (small : count.toNat ≤ 32768) : smallCert.2.Pre calls [count,align] := by
  have cb := count.isLt
  have boundary : ¬ 32769 ≤ count.toNat := by omega
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts,List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true]
  word_nat
  simp only [Nat.mod_eq_of_lt count.isLt]
  simp_all
  omega

theorem large_pre (count align : W) (large : 32768 < count.toNat)
    (fits : count.toNat < 2^60) : largeCert.2.Pre calls [count,align] := by
  have cb := count.isLt
  have boundary : 32769 ≤ count.toNat := by omega
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts,List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true]
  word_nat
  simp only [Nat.mod_eq_of_lt count.isLt]
  simp_all
  omega

theorem values (i : Fin 2) (count align : W) (fits : count.toNat < 2^60) :
    (cert i).2.eval calls [count,align] = [BitVec.ofNat 64 (count.toNat*8)] := by
  by_cases h : i.val = 0
  all_goals simp only [cert,h,ite_true,ite_false]
  all_goals simp only [reduceFnEval]
  all_goals simp [piece,Nat.mod_eq_of_lt (show count.toNat < 2305843009213693952 by omega),Nat.mul_comm]
  all_goals try omega

-- This stops at the real heap entry; allocation is neither assumed nor executed.
theorem enters (base : W) (s : State) (u : Nat → Loc → W)
    (empty : s.reg 2 = 0) (size : s.reg 8 = 8)
    (positive : 0 < (s.reg 1).toNat) (fits : (s.reg 1).toNat < 2^60)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (codeRoom : base.toNat + bs.length ≤ 2^64) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (out.reg 6).toNat = (s.reg 1).toNat*8 ∧ out.reg 2 = s.reg 9 ∧
      out.reg 7 = base-50992 ∧ out.rip = base-3872 ∧
      out.reg 4 = s.reg 4 ∧ out.mem = s.mem ∧
      (∀ l, l ∉ [0,1,2,6,7,10,16,17,18,19] → out.reg l = s.reg l) ∧
      (∀ e ∈ es, e.size = 0 ∧ img.Runs base e) := by
  have choose : ∃ i : Fin 2, (cert i).2.Pre calls [s.reg 1,s.reg 9] := by
    by_cases small : (s.reg 1).toNat ≤ 32768
    · exact ⟨0,small_pre _ _ positive small⟩
    · exact ⟨1,large_pre _ _ (by omega) fits⟩
  obtain ⟨i,condition⟩ := choose
  obtain ⟨n,out,es,ran,amount,align,heap,pc',mem,regs,safe⟩ :=
    execute_path i base s u empty size loaded pc codeRoom condition
  rw [values i _ _ fits] at amount
  refine ⟨n,out,es,ran,?_,align,heap,pc',regs 4 (by decide),mem,regs,safe⟩
  rw [amount]
  change ((s.reg 1).toNat*8) % 2^64 = (s.reg 1).toNat*8
  exact Nat.mod_eq_of_lt (by omega)
#print axioms enters
end ProcessorResizeEnter
