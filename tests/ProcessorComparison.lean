-- SPDX-License-Identifier: Apache-2.0
import ProcessorComparisonMachine
import ProcessorComparisonSpec
import Isa.FnTerm

namespace ProcessorComparison
open Isa Isa.Core Isa.X86 Isa.Sym
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option Elab.async false

theorem word64 (a : W) : a.toNat % 18446744073709551616 = a.toNat :=
  Nat.mod_eq_of_lt a.isLt

theorem pre0 (x y sign op ret : W) (h : condition 0 x y sign op) :
    cert0.2.Pre calls [x,y,sign,op,ret] := by
  change (¬same x y sign) ∧ (op.toNat % 256 ∉ [70,71,72,73,74,75,76,77,78]) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same]
  all_goals omega

theorem pre1 (x y sign op ret : W) (h : condition 1 x y sign op) :
    cert1.2.Pre calls [x,y,sign,op,ret] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 78) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same]
  all_goals omega

theorem pre2 (x y sign op ret : W) (h : condition 2 x y sign op) :
    cert2.2.Pre calls [x,y,sign,op,ret] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 77) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same]
  all_goals omega

theorem pre3 (x y sign op ret : W) (h : condition 3 x y sign op) :
    cert3.2.Pre calls [x,y,sign,op,ret] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 76 ∧ signedLess x y sign) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same,signedLess]
  all_goals omega

theorem pre4 (x y sign op ret : W) (h : condition 4 x y sign op) :
    cert4.2.Pre calls [x,y,sign,op,ret] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 76 ∧ ¬signedLess x y sign) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same,signedLess]
  all_goals omega

theorem pre5 (x y sign op ret : W) (h : condition 5 x y sign op) :
    cert5.2.Pre calls [x,y,sign,op,ret] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 75) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same]
  all_goals omega

theorem pre6 (x y sign op ret : W) (h : condition 6 x y sign op) :
    cert6.2.Pre calls [x,y,sign,op,ret] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 74 ∧ signedLess x y sign) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same,signedLess]
  all_goals omega

theorem pre7 (x y sign op ret : W) (h : condition 7 x y sign op) :
    cert7.2.Pre calls [x,y,sign,op,ret] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 74 ∧ ¬signedLess x y sign) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same,signedLess]
  all_goals omega

theorem pre8 (x y sign op ret : W) (h : condition 8 x y sign op) :
    cert8.2.Pre calls [x,y,sign,op,ret] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 73) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same]
  all_goals omega

theorem pre9 (x y sign op ret : W) (h : condition 9 x y sign op) :
    cert9.2.Pre calls [x,y,sign,op,ret] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 72) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same]
  all_goals omega

theorem pre10 (x y sign op ret : W) (h : condition 10 x y sign op) :
    cert10.2.Pre calls [x,y,sign,op,ret] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 71) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same]
  all_goals omega

theorem pre11 (x y sign op ret : W) (h : condition 11 x y sign op) :
    cert11.2.Pre calls [x,y,sign,op,ret] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 70) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same]
  all_goals omega

theorem pre12 (x y sign op ret : W) (h : condition 12 x y sign op) :
    cert12.2.Pre calls [x,y,sign,op,ret] := by
  change (same x y sign) ∧ (op.toNat % 256 ∉ [70,71,72,73,74,75,76,77,78]) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same]
  all_goals omega

theorem pre13 (x y sign op ret : W) (h : condition 13 x y sign op) :
    cert13.2.Pre calls [x,y,sign,op,ret] := by
  change (same x y sign) ∧ (op.toNat % 256 = 78) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same]
  all_goals omega

theorem pre14 (x y sign op ret : W) (h : condition 14 x y sign op) :
    cert14.2.Pre calls [x,y,sign,op,ret] := by
  change (same x y sign) ∧ (op.toNat % 256 = 77) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same]
  all_goals omega

theorem pre15 (x y sign op ret : W) (h : condition 15 x y sign op) :
    cert15.2.Pre calls [x,y,sign,op,ret] := by
  change (same x y sign) ∧ (op.toNat % 256 = 76 ∧ signedLess x y sign) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same,signedLess]
  all_goals omega

theorem pre16 (x y sign op ret : W) (h : condition 16 x y sign op) :
    cert16.2.Pre calls [x,y,sign,op,ret] := by
  change (same x y sign) ∧ (op.toNat % 256 = 76 ∧ ¬signedLess x y sign) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same,signedLess]
  all_goals omega

theorem pre17 (x y sign op ret : W) (h : condition 17 x y sign op) :
    cert17.2.Pre calls [x,y,sign,op,ret] := by
  change (same x y sign) ∧ (op.toNat % 256 = 75) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same]
  all_goals omega

theorem pre18 (x y sign op ret : W) (h : condition 18 x y sign op) :
    cert18.2.Pre calls [x,y,sign,op,ret] := by
  change (same x y sign) ∧ (op.toNat % 256 = 74 ∧ signedLess x y sign) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same,signedLess]
  all_goals omega

theorem pre19 (x y sign op ret : W) (h : condition 19 x y sign op) :
    cert19.2.Pre calls [x,y,sign,op,ret] := by
  change (same x y sign) ∧ (op.toNat % 256 = 74 ∧ ¬signedLess x y sign) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same,signedLess]
  all_goals omega

theorem pre20 (x y sign op ret : W) (h : condition 20 x y sign op) :
    cert20.2.Pre calls [x,y,sign,op,ret] := by
  change (same x y sign) ∧ (op.toNat % 256 = 73) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same]
  all_goals omega

theorem pre21 (x y sign op ret : W) (h : condition 21 x y sign op) :
    cert21.2.Pre calls [x,y,sign,op,ret] := by
  change (same x y sign) ∧ (op.toNat % 256 = 72) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same]
  all_goals omega

theorem pre22 (x y sign op ret : W) (h : condition 22 x y sign op) :
    cert22.2.Pre calls [x,y,sign,op,ret] := by
  change (same x y sign) ∧ (op.toNat % 256 = 71) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same]
  all_goals omega

theorem pre23 (x y sign op ret : W) (h : condition 23 x y sign op) :
    cert23.2.Pre calls [x,y,sign,op,ret] := by
  change (same x y sign) ∧ (op.toNat % 256 = 70) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat
  all_goals simp_all [same]
  all_goals omega

theorem eq_decide (x y : Nat) : (x == y) = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem difference_zero (x y : W) :
    (18446744073709551616 - y.toNat + x.toNat) % 18446744073709551616 = 0 ↔ x.toNat = y.toNat := by
  have := x.isLt
  have := y.isLt
  omega

theorem value0 (x y sign op ret : W) (h : condition 0 x y sign op) :
    cert0.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (¬same x y sign) ∧ (op.toNat % 256 ∉ [70,71,72,73,74,75,76,77,78]) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt]
  all_goals omega

theorem value1 (x y sign op ret : W) (h : condition 1 x y sign op) :
    cert1.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 78) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt]
  all_goals omega

theorem value2 (x y sign op ret : W) (h : condition 2 x y sign op) :
    cert2.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 77) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt, difference_zero]
  all_goals omega

theorem value3 (x y sign op ret : W) (h : condition 3 x y sign op) :
    cert3.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 76 ∧ signedLess x y sign) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same,signedLess, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt]
  all_goals omega

theorem value4 (x y sign op ret : W) (h : condition 4 x y sign op) :
    cert4.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 76 ∧ ¬signedLess x y sign) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same,signedLess, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt, difference_zero, eq_decide]
  all_goals omega

theorem value5 (x y sign op ret : W) (h : condition 5 x y sign op) :
    cert5.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 75) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt, difference_zero]
  all_goals omega

theorem value6 (x y sign op ret : W) (h : condition 6 x y sign op) :
    cert6.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 74 ∧ signedLess x y sign) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same,signedLess, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt]
  all_goals omega

theorem value7 (x y sign op ret : W) (h : condition 7 x y sign op) :
    cert7.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 74 ∧ ¬signedLess x y sign) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same,signedLess, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt, difference_zero]
  all_goals omega

theorem value8 (x y sign op ret : W) (h : condition 8 x y sign op) :
    cert8.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 73) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt]
  all_goals omega

theorem value9 (x y sign op ret : W) (h : condition 9 x y sign op) :
    cert9.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 72) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt]
  all_goals omega

theorem value10 (x y sign op ret : W) (h : condition 10 x y sign op) :
    cert10.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 71) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt, difference_zero]
  all_goals omega

theorem value11 (x y sign op ret : W) (h : condition 11 x y sign op) :
    cert11.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (¬same x y sign) ∧ (op.toNat % 256 = 70) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt, difference_zero, eq_decide]
  all_goals omega

theorem value12 (x y sign op ret : W) (h : condition 12 x y sign op) :
    cert12.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (same x y sign) ∧ (op.toNat % 256 ∉ [70,71,72,73,74,75,76,77,78]) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt]
  all_goals omega

theorem value13 (x y sign op ret : W) (h : condition 13 x y sign op) :
    cert13.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (same x y sign) ∧ (op.toNat % 256 = 78) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt]
  all_goals omega

theorem value14 (x y sign op ret : W) (h : condition 14 x y sign op) :
    cert14.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (same x y sign) ∧ (op.toNat % 256 = 77) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt, difference_zero]
  all_goals omega

theorem value15 (x y sign op ret : W) (h : condition 15 x y sign op) :
    cert15.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (same x y sign) ∧ (op.toNat % 256 = 76 ∧ signedLess x y sign) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same,signedLess, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt]
  all_goals omega

theorem value16 (x y sign op ret : W) (h : condition 16 x y sign op) :
    cert16.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (same x y sign) ∧ (op.toNat % 256 = 76 ∧ ¬signedLess x y sign) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same,signedLess, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt, difference_zero, eq_decide]
  all_goals omega

theorem value17 (x y sign op ret : W) (h : condition 17 x y sign op) :
    cert17.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (same x y sign) ∧ (op.toNat % 256 = 75) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt, difference_zero]
  all_goals omega

theorem value18 (x y sign op ret : W) (h : condition 18 x y sign op) :
    cert18.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (same x y sign) ∧ (op.toNat % 256 = 74 ∧ signedLess x y sign) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same,signedLess, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt]
  all_goals omega

theorem value19 (x y sign op ret : W) (h : condition 19 x y sign op) :
    cert19.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (same x y sign) ∧ (op.toNat % 256 = 74 ∧ ¬signedLess x y sign) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same,signedLess, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt, difference_zero]
  all_goals omega

theorem value20 (x y sign op ret : W) (h : condition 20 x y sign op) :
    cert20.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (same x y sign) ∧ (op.toNat % 256 = 73) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt]
  all_goals omega

theorem value21 (x y sign op ret : W) (h : condition 21 x y sign op) :
    cert21.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (same x y sign) ∧ (op.toNat % 256 = 72) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt]
  all_goals omega

theorem value22 (x y sign op ret : W) (h : condition 22 x y sign op) :
    cert22.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (same x y sign) ∧ (op.toNat % 256 = 71) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt, difference_zero]
  all_goals omega

theorem value23 (x y sign op ret : W) (h : condition 23 x y sign op) :
    cert23.2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  change (same x y sign) ∧ (op.toNat % 256 = 70) at h
  have xb := x.isLt
  have yb := y.isLt
  have sb := sign.isLt
  simp only [reduceFnEval,List.cons.injEq,and_true]
  apply BitVec.eq_of_toNat_eq
  word_nat
  try simp only [word64]
  by_cases xs : x.toNat < sign.toNat <;> by_cases ys : y.toNat < sign.toNat <;>
    by_cases xy : x.toNat < y.toNat <;> by_cases yx : y.toNat < x.toNat <;> by_cases eq : x.toNat = y.toNat
  all_goals simp_all [same, RuntimeComparison.compare,
    RuntimeComparison.eqb, RuntimeComparison.ltb, RuntimeComparison.leb,
    ← Nat.not_lt, difference_zero, eq_decide]
  all_goals omega

theorem pre_path (i : Fin 24) (x y sign op ret : W) (h : condition i x y sign op) :
    (cert i).2.Pre calls [x,y,sign,op,ret] := by
  rcases i with ⟨i,hi⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show cert ⟨0,hi⟩ = cert0 from rfl]
    exact pre0 x y sign op ret h
  · rw [show cert ⟨1,hi⟩ = cert1 from rfl]
    exact pre1 x y sign op ret h
  · rw [show cert ⟨2,hi⟩ = cert2 from rfl]
    exact pre2 x y sign op ret h
  · rw [show cert ⟨3,hi⟩ = cert3 from rfl]
    exact pre3 x y sign op ret h
  · rw [show cert ⟨4,hi⟩ = cert4 from rfl]
    exact pre4 x y sign op ret h
  · rw [show cert ⟨5,hi⟩ = cert5 from rfl]
    exact pre5 x y sign op ret h
  · rw [show cert ⟨6,hi⟩ = cert6 from rfl]
    exact pre6 x y sign op ret h
  · rw [show cert ⟨7,hi⟩ = cert7 from rfl]
    exact pre7 x y sign op ret h
  · rw [show cert ⟨8,hi⟩ = cert8 from rfl]
    exact pre8 x y sign op ret h
  · rw [show cert ⟨9,hi⟩ = cert9 from rfl]
    exact pre9 x y sign op ret h
  · rw [show cert ⟨10,hi⟩ = cert10 from rfl]
    exact pre10 x y sign op ret h
  · rw [show cert ⟨11,hi⟩ = cert11 from rfl]
    exact pre11 x y sign op ret h
  · rw [show cert ⟨12,hi⟩ = cert12 from rfl]
    exact pre12 x y sign op ret h
  · rw [show cert ⟨13,hi⟩ = cert13 from rfl]
    exact pre13 x y sign op ret h
  · rw [show cert ⟨14,hi⟩ = cert14 from rfl]
    exact pre14 x y sign op ret h
  · rw [show cert ⟨15,hi⟩ = cert15 from rfl]
    exact pre15 x y sign op ret h
  · rw [show cert ⟨16,hi⟩ = cert16 from rfl]
    exact pre16 x y sign op ret h
  · rw [show cert ⟨17,hi⟩ = cert17 from rfl]
    exact pre17 x y sign op ret h
  · rw [show cert ⟨18,hi⟩ = cert18 from rfl]
    exact pre18 x y sign op ret h
  · rw [show cert ⟨19,hi⟩ = cert19 from rfl]
    exact pre19 x y sign op ret h
  · rw [show cert ⟨20,hi⟩ = cert20 from rfl]
    exact pre20 x y sign op ret h
  · rw [show cert ⟨21,hi⟩ = cert21 from rfl]
    exact pre21 x y sign op ret h
  · rw [show cert ⟨22,hi⟩ = cert22 from rfl]
    exact pre22 x y sign op ret h
  · rw [show cert ⟨23,hi⟩ = cert23 from rfl]
    exact pre23 x y sign op ret h

theorem value_path (i : Fin 24) (x y sign op ret : W) (h : condition i x y sign op) :
    (cert i).2.eval calls [x,y,sign,op,ret] =
      [BitVec.ofNat 64 (RuntimeComparison.compare (op.toNat % 256) x.toNat y.toNat sign.toNat).toNat] := by
  rcases i with ⟨i,hi⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show cert ⟨0,hi⟩ = cert0 from rfl]
    exact value0 x y sign op ret h
  · rw [show cert ⟨1,hi⟩ = cert1 from rfl]
    exact value1 x y sign op ret h
  · rw [show cert ⟨2,hi⟩ = cert2 from rfl]
    exact value2 x y sign op ret h
  · rw [show cert ⟨3,hi⟩ = cert3 from rfl]
    exact value3 x y sign op ret h
  · rw [show cert ⟨4,hi⟩ = cert4 from rfl]
    exact value4 x y sign op ret h
  · rw [show cert ⟨5,hi⟩ = cert5 from rfl]
    exact value5 x y sign op ret h
  · rw [show cert ⟨6,hi⟩ = cert6 from rfl]
    exact value6 x y sign op ret h
  · rw [show cert ⟨7,hi⟩ = cert7 from rfl]
    exact value7 x y sign op ret h
  · rw [show cert ⟨8,hi⟩ = cert8 from rfl]
    exact value8 x y sign op ret h
  · rw [show cert ⟨9,hi⟩ = cert9 from rfl]
    exact value9 x y sign op ret h
  · rw [show cert ⟨10,hi⟩ = cert10 from rfl]
    exact value10 x y sign op ret h
  · rw [show cert ⟨11,hi⟩ = cert11 from rfl]
    exact value11 x y sign op ret h
  · rw [show cert ⟨12,hi⟩ = cert12 from rfl]
    exact value12 x y sign op ret h
  · rw [show cert ⟨13,hi⟩ = cert13 from rfl]
    exact value13 x y sign op ret h
  · rw [show cert ⟨14,hi⟩ = cert14 from rfl]
    exact value14 x y sign op ret h
  · rw [show cert ⟨15,hi⟩ = cert15 from rfl]
    exact value15 x y sign op ret h
  · rw [show cert ⟨16,hi⟩ = cert16 from rfl]
    exact value16 x y sign op ret h
  · rw [show cert ⟨17,hi⟩ = cert17 from rfl]
    exact value17 x y sign op ret h
  · rw [show cert ⟨18,hi⟩ = cert18 from rfl]
    exact value18 x y sign op ret h
  · rw [show cert ⟨19,hi⟩ = cert19 from rfl]
    exact value19 x y sign op ret h
  · rw [show cert ⟨20,hi⟩ = cert20 from rfl]
    exact value20 x y sign op ret h
  · rw [show cert ⟨21,hi⟩ = cert21 from rfl]
    exact value21 x y sign op ret h
  · rw [show cert ⟨22,hi⟩ = cert22 from rfl]
    exact value22 x y sign op ret h
  · rw [show cert ⟨23,hi⟩ = cert23 from rfl]
    exact value23 x y sign op ret h

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (codeRoom : base.toNat + bs.length ≤ 2^64)
    (stackRoom : (s.reg 4).toNat + 8 ≤ 2^64) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (out.reg 0).toNat = (RuntimeComparison.compare ((s.reg 7).toNat % 256)
        (s.reg 6).toNat (s.reg 2).toNat (s.reg 1).toNat).toNat ∧
      out.rip = s.mem.word (s.reg 4) 8 0 ∧ out.reg 4 = s.reg 4+8 ∧
      out.mem = s.mem ∧
      (∀ l, l ∉ [0,1,4,6,8,9,16,17,18,19] → out.reg l = s.reg l) ∧
      (∀ e ∈ es, e.size = 0 ∨
        (e.isStore = false ∧ (s.reg 4).toNat ≤ e.addr.toNat ∧ e.addr.toNat+e.size ≤ (s.reg 4).toNat+8)) ∧
      (∀ e ∈ es, img.Runs base e) := by
  have condition := condition_chosen (s.reg 6) (s.reg 2) (s.reg 1) (s.reg 7)
  obtain ⟨n,out,es,ran,rax,ret,sp,mem,regs,safe,inside⟩ :=
    execute_path (choose (s.reg 6) (s.reg 2) (s.reg 1) (s.reg 7)) base s u loaded pc codeRoom stackRoom
      (pre_path _ _ _ _ _ _ condition)
  refine ⟨n,out,es,ran,?_,ret,sp,mem,regs,safe,inside⟩
  have answer := value_path _ (s.reg 6) (s.reg 2) (s.reg 1) (s.reg 7) (s.mem.word (s.reg 4) 8 0) condition
  rw [answer] at rax
  simp only [List.getD_cons_zero] at rax
  rw [rax,BitVec.toNat_ofNat]
  cases RuntimeComparison.compare ((s.reg 7).toNat % 256)
    (s.reg 6).toNat (s.reg 2).toNat (s.reg 1).toNat <;> simp

#print axioms result

end ProcessorComparison
