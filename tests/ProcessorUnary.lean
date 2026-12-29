-- SPDX-License-Identifier: Apache-2.0
import ProcessorUnaryMachine
import ProcessorUnarySpec
import Isa.FnTerm

namespace ProcessorUnary
open Isa Isa.Core Isa.X86 Isa.Sym
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem eqz32Pre (x op ret : W) (h : (op.toNat % 256) = 69) : eqz32Cert.2.Pre calls [x,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  simp [Op.eval, piece, W.ofBool, h]
  all_goals try simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  all_goals omega
theorem eqz64Pre (x op ret : W) (h : (op.toNat % 256) = 80) : eqz64Cert.2.Pre calls [x,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  simp [Op.eval, piece, W.ofBool, h]
  all_goals try simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  all_goals omega
theorem rejectLowPre (x op ret : W) (h : (op.toNat % 256) < 103 ∧ (op.toNat % 256) ≠ 69 ∧ (op.toNat % 256) ≠ 80) : rejectLowCert.2.Pre calls [x,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  simp [Op.eval, piece, W.ofBool, h]
  all_goals try simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  all_goals omega
theorem clz32Pre (x op ret : W) (h : (op.toNat % 256) = 103) : clz32Cert.2.Pre calls [x,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  simp [Op.eval, piece, W.ofBool, h]
  all_goals try simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  all_goals omega
theorem ctz32Pre (x op ret : W) (h : (op.toNat % 256) = 104) : ctz32Cert.2.Pre calls [x,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  simp [Op.eval, piece, W.ofBool, h]
  all_goals try simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  all_goals omega
theorem pop32Pre (x op ret : W) (h : (op.toNat % 256) = 105) : pop32Cert.2.Pre calls [x,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  simp [Op.eval, piece, W.ofBool, h]
  all_goals try simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  all_goals omega
theorem rejectMiddlePre (x op ret : W) (h : 106 ≤ (op.toNat % 256) ∧ (op.toNat % 256) < 121) : rejectMiddleCert.2.Pre calls [x,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  simp [Op.eval, piece, W.ofBool, h]
  all_goals try simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  all_goals omega
theorem clz64Pre (x op ret : W) (h : (op.toNat % 256) = 121) : clz64Cert.2.Pre calls [x,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  simp [Op.eval, piece, W.ofBool, h]
  all_goals try simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  all_goals omega
theorem ctz64Pre (x op ret : W) (h : (op.toNat % 256) = 122) : ctz64Cert.2.Pre calls [x,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  simp [Op.eval, piece, W.ofBool, h]
  all_goals try simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  all_goals omega
theorem pop64Pre (x op ret : W) (h : (op.toNat % 256) = 123) : pop64Cert.2.Pre calls [x,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  simp [Op.eval, piece, W.ofBool, h]
  all_goals try simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  all_goals omega
theorem rejectHighPre (x op ret : W) (h : 124 ≤ (op.toNat % 256) ∧ (op.toNat % 256) ≠ 167 ∧ (op.toNat % 256) ≠ 172 ∧ (op.toNat % 256) ≠ 173) : rejectHighCert.2.Pre calls [x,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  simp [Op.eval, piece, W.ofBool]
  all_goals try simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  all_goals omega
theorem wrap32Pre (x op ret : W) (h : (op.toNat % 256) = 167) : wrap32Cert.2.Pre calls [x,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  simp [Op.eval, piece, W.ofBool, h]
  all_goals try simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  all_goals omega
theorem extendLowPre (x op ret : W) (h : (op.toNat % 256) = 172 ∧ x.toNat < 2^31) : extendLowCert.2.Pre calls [x,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  simp [Op.eval, piece, W.ofBool, h]
  all_goals try simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  all_goals omega
theorem extendHighPre (x op ret : W) (h : (op.toNat % 256) = 172 ∧ 2^31 ≤ x.toNat) : extendHighCert.2.Pre calls [x,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  simp [Op.eval, piece, W.ofBool, h]
  all_goals try simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  all_goals omega
theorem extendUnsignedPre (x op ret : W) (h : (op.toNat % 256) = 173) : extendUnsignedCert.2.Pre calls [x,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  simp [Op.eval, piece, W.ofBool, h]
  all_goals try simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  all_goals omega

theorem cat32 (σ : Nat → W) (i : Nat) :
    catEval σ [⟨.n i,0,32⟩] = low32 (σ i) := by rfl

theorem cat8 (σ : Nat → W) (i : Nat) :
    catEval σ [⟨.n i,0,8⟩] = W.ext (σ i) 0 8 := by rfl

theorem sub_eval (a b c : W) : Op.eval .sub a b c = a-b := by rfl
theorem add_eval (a b c : W) : Op.eval .add a b c = a+b := by rfl
theorem and_eval (a b c : W) : Op.eval .and a b c = a &&& b := by rfl
theorem pop_eval (a b c : W) : Op.eval .popcnt a b c = pop a := by rfl
theorem lz_eval (a b c : W) : Op.eval .lzcnt a b c = leading a := by rfl
theorem eqz_eval (a b c : W) : Op.eval .eqz a b c = W.ofBool (a=0) := by rfl

theorem clz32Value (x op ret : W) : clz32Cert.2.eval calls [x,op,ret] =
    [1, low32 (leading (low32 x) - 32)] := by
  generalize hs : clz32Cert.2.nodes calls.fn [x,op,ret] = σ
  have nodes := Fn.nodes_sat calls clz32Cert.2 [x,op,ret] (by decide +kernel)
  rw [hs] at nodes
  simp only [clz32Cert, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd] at nodes
  rcases nodes with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h25, h26, h27, h28,_⟩
  have h0 := Fn.nodes_in calls clz32Cert.2 [x,op,ret] 0 (by decide)
  rw [hs] at h0
  change σ 0 = x at h0
  unfold Fn.eval
  rw [hs]
  change [1,σ 28] = _
  simp only [cat32,lz_eval,sub_eval,h0,h25,h26,h27,h28,BitVec.ofNat_eq_ofNat]
  try rfl

theorem ctz32Value (x op ret : W) : ctz32Cert.2.eval calls [x,op,ret] =
    [1, low32 (pop (low32 (low32 (low32 x &&& low32 (0-low32 x)) - 1)))] := by
  generalize hs : ctz32Cert.2.nodes calls.fn [x,op,ret] = σ
  have nodes := Fn.nodes_sat calls ctz32Cert.2 [x,op,ret] (by decide +kernel)
  rw [hs] at nodes
  simp only [ctz32Cert, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd] at nodes
  rcases nodes with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h29, h30, h31, h32, h33, h34, h35, h36, h37,_⟩
  have h0 := Fn.nodes_in calls ctz32Cert.2 [x,op,ret] 0 (by decide)
  rw [hs] at h0
  change σ 0 = x at h0
  unfold Fn.eval
  rw [hs]
  change [1,σ 37] = _
  simp only [cat32,sub_eval,and_eval,pop_eval,h0,h29,h30,h31,h32,h33,h34,h35,h36,h37,BitVec.ofNat_eq_ofNat]
  try rfl

theorem pop32Value (x op ret : W) : pop32Cert.2.eval calls [x,op,ret] =
    [1, low32 (pop (low32 x))] := by
  generalize hs : pop32Cert.2.nodes calls.fn [x,op,ret] = σ
  have nodes := Fn.nodes_sat calls pop32Cert.2 [x,op,ret] (by decide +kernel)
  rw [hs] at nodes
  simp only [pop32Cert, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd] at nodes
  rcases nodes with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h28, h29, h30,_⟩
  have h0 := Fn.nodes_in calls pop32Cert.2 [x,op,ret] 0 (by decide)
  rw [hs] at h0
  change σ 0 = x at h0
  unfold Fn.eval
  rw [hs]
  change [1,σ 30] = _
  simp only [cat32,pop_eval,h0,h28,h29,h30,BitVec.ofNat_eq_ofNat]
  try rfl

theorem clz64Value (x op ret : W) : clz64Cert.2.eval calls [x,op,ret] =
    [1, low32 (leading x)] := by
  generalize hs : clz64Cert.2.nodes calls.fn [x,op,ret] = σ
  have nodes := Fn.nodes_sat calls clz64Cert.2 [x,op,ret] (by decide +kernel)
  rw [hs] at nodes
  simp only [clz64Cert, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd] at nodes
  rcases nodes with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h37, h38,_⟩
  have h0 := Fn.nodes_in calls clz64Cert.2 [x,op,ret] 0 (by decide)
  rw [hs] at h0
  change σ 0 = x at h0
  unfold Fn.eval
  rw [hs]
  change [1,σ 38] = _
  simp only [lz_eval,cat32,h0,h37,h38,BitVec.ofNat_eq_ofNat]
  try rfl

theorem ctz64Value (x op ret : W) : ctz64Cert.2.eval calls [x,op,ret] =
    [1, low32 (pop ((x &&& (0-x)) + 0xffffffffffffffff))] := by
  generalize hs : ctz64Cert.2.nodes calls.fn [x,op,ret] = σ
  have nodes := Fn.nodes_sat calls ctz64Cert.2 [x,op,ret] (by decide +kernel)
  rw [hs] at nodes
  simp only [ctz64Cert, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd] at nodes
  rcases nodes with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h41, h42, h43, h44, h45,_⟩
  have h0 := Fn.nodes_in calls ctz64Cert.2 [x,op,ret] 0 (by decide)
  rw [hs] at h0
  change σ 0 = x at h0
  unfold Fn.eval
  rw [hs]
  change [1,σ 45] = _
  simp only [sub_eval,and_eval,add_eval,pop_eval,cat32,h0,h41,h42,h43,h44,h45,BitVec.ofNat_eq_ofNat]
  try rfl

theorem pop64Value (x op ret : W) : pop64Cert.2.eval calls [x,op,ret] =
    [1, low32 (pop x)] := by
  generalize hs : pop64Cert.2.nodes calls.fn [x,op,ret] = σ
  have nodes := Fn.nodes_sat calls pop64Cert.2 [x,op,ret] (by decide +kernel)
  rw [hs] at nodes
  simp only [pop64Cert, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd] at nodes
  rcases nodes with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h40, h41,_⟩
  have h0 := Fn.nodes_in calls pop64Cert.2 [x,op,ret] 0 (by decide)
  rw [hs] at h0
  change σ 0 = x at h0
  unfold Fn.eval
  rw [hs]
  change [1,σ 41] = _
  simp only [pop_eval,cat32,h0,h40,h41,BitVec.ofNat_eq_ofNat]
  try rfl

theorem wrap32Value (x op ret : W) : wrap32Cert.2.eval calls [x,op,ret] =
    [1, low32 x] := by
  generalize hs : wrap32Cert.2.nodes calls.fn [x,op,ret] = σ
  have nodes := Fn.nodes_sat calls wrap32Cert.2 [x,op,ret] (by decide +kernel)
  rw [hs] at nodes
  simp only [wrap32Cert, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd] at nodes
  rcases nodes with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h34,_⟩
  have h0 := Fn.nodes_in calls wrap32Cert.2 [x,op,ret] 0 (by decide)
  rw [hs] at h0
  change σ 0 = x at h0
  unfold Fn.eval
  rw [hs]
  change [1,σ 34] = _
  simp only [cat32,h0,h34,BitVec.ofNat_eq_ofNat]
  try rfl

theorem extendHighValue (x op ret : W) : extendHighCert.2.eval calls [x,op,ret] =
    [1, 0xffffffff00000000 + x] := by
  generalize hs : extendHighCert.2.nodes calls.fn [x,op,ret] = σ
  have nodes := Fn.nodes_sat calls extendHighCert.2 [x,op,ret] (by decide +kernel)
  rw [hs] at nodes
  simp only [extendHighCert, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd] at nodes
  rcases nodes with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h41,_⟩
  have h0 := Fn.nodes_in calls extendHighCert.2 [x,op,ret] 0 (by decide)
  rw [hs] at h0
  change σ 0 = x at h0
  unfold Fn.eval
  rw [hs]
  change [1,σ 41] = _
  simp only [add_eval,h0,h41,BitVec.ofNat_eq_ofNat]
  simp [BitVec.add_comm]

theorem extendLowValue (x op ret : W) : extendLowCert.2.eval calls [x,op,ret] = [1,x] := by
  generalize hs : extendLowCert.2.nodes calls.fn [x,op,ret] = σ
  have nodes := Fn.nodes_sat calls extendLowCert.2 [x,op,ret] (by decide +kernel)
  rw [hs] at nodes
  simp only [extendLowCert, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd] at nodes
  rcases nodes with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,_⟩
  have h0 := Fn.nodes_in calls extendLowCert.2 [x,op,ret] 0 (by decide)
  rw [hs] at h0
  change σ 0 = x at h0
  unfold Fn.eval
  rw [hs]
  change [1,σ 0] = _
  simp only [h0,BitVec.ofNat_eq_ofNat]
  try rfl

theorem extendUnsignedValue (x op ret : W) : extendUnsignedCert.2.eval calls [x,op,ret] = [1,x] := by
  generalize hs : extendUnsignedCert.2.nodes calls.fn [x,op,ret] = σ
  have nodes := Fn.nodes_sat calls extendUnsignedCert.2 [x,op,ret] (by decide +kernel)
  rw [hs] at nodes
  simp only [extendUnsignedCert, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd] at nodes
  rcases nodes with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,_⟩
  have h0 := Fn.nodes_in calls extendUnsignedCert.2 [x,op,ret] 0 (by decide)
  rw [hs] at h0
  change σ 0 = x at h0
  unfold Fn.eval
  rw [hs]
  change [1,σ 0] = _
  simp only [h0,BitVec.ofNat_eq_ofNat]
  try rfl

theorem eqz32Value (x op ret : W) : eqz32Cert.2.eval calls [x,op,ret] =
    [1, W.ofBool (x=0)] := by
  generalize hs : eqz32Cert.2.nodes calls.fn [x,op,ret] = σ
  have nodes := Fn.nodes_sat calls eqz32Cert.2 [x,op,ret] (by decide +kernel)
  rw [hs] at nodes
  simp only [eqz32Cert, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd] at nodes
  rcases nodes with ⟨_, _, _, _, _, h6,_⟩
  have h0 := Fn.nodes_in calls eqz32Cert.2 [x,op,ret] 0 (by decide)
  rw [hs] at h0
  change σ 0 = x at h0
  unfold Fn.eval
  rw [hs]
  change [1,σ 6] = _
  simp only [eqz_eval,h0,h6,BitVec.ofNat_eq_ofNat]
  try rfl

theorem eqz64Value (x op ret : W) : eqz64Cert.2.eval calls [x,op,ret] =
    [1, W.ofBool (x=0)] := by
  generalize hs : eqz64Cert.2.nodes calls.fn [x,op,ret] = σ
  have nodes := Fn.nodes_sat calls eqz64Cert.2 [x,op,ret] (by decide +kernel)
  rw [hs] at nodes
  simp only [eqz64Cert, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd] at nodes
  rcases nodes with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h12,_⟩
  have h0 := Fn.nodes_in calls eqz64Cert.2 [x,op,ret] 0 (by decide)
  rw [hs] at h0
  change σ 0 = x at h0
  unfold Fn.eval
  rw [hs]
  change [1,σ 12] = _
  simp only [eqz_eval,h0,h12,BitVec.ofNat_eq_ofNat]
  try rfl

theorem rejectLowValue (x op ret : W) : rejectLowCert.2.eval calls [x,op,ret] =
    [0, W.ext op 0 8] := by
  generalize hs : rejectLowCert.2.nodes calls.fn [x,op,ret] = σ
  have nodes := Fn.nodes_sat calls rejectLowCert.2 [x,op,ret] (by decide +kernel)
  rw [hs] at nodes
  simp only [rejectLowCert, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd] at nodes
  rcases nodes with ⟨h2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,_⟩
  have h1 := Fn.nodes_in calls rejectLowCert.2 [x,op,ret] 1 (by decide)
  rw [hs] at h1
  change σ 1 = op at h1
  unfold Fn.eval
  rw [hs]
  change [0,σ 2] = _
  simp only [cat8,h1,h2,BitVec.ofNat_eq_ofNat]
  try rfl

theorem rejectMiddleValue (x op ret : W) : rejectMiddleCert.2.eval calls [x,op,ret] =
    [0, W.ext op 0 8] := by
  generalize hs : rejectMiddleCert.2.nodes calls.fn [x,op,ret] = σ
  have nodes := Fn.nodes_sat calls rejectMiddleCert.2 [x,op,ret] (by decide +kernel)
  rw [hs] at nodes
  simp only [rejectMiddleCert, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd] at nodes
  rcases nodes with ⟨h2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,_⟩
  have h1 := Fn.nodes_in calls rejectMiddleCert.2 [x,op,ret] 1 (by decide)
  rw [hs] at h1
  change σ 1 = op at h1
  unfold Fn.eval
  rw [hs]
  change [0,σ 2] = _
  simp only [cat8,h1,h2,BitVec.ofNat_eq_ofNat]
  try rfl

theorem rejectHighValue (x op ret : W) : rejectHighCert.2.eval calls [x,op,ret] =
    [0, W.ext op 0 8] := by
  generalize hs : rejectHighCert.2.nodes calls.fn [x,op,ret] = σ
  have nodes := Fn.nodes_sat calls rejectHighCert.2 [x,op,ret] (by decide +kernel)
  rw [hs] at nodes
  simp only [rejectHighCert, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd] at nodes
  rcases nodes with ⟨h2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,_⟩
  have h1 := Fn.nodes_in calls rejectHighCert.2 [x,op,ret] 1 (by decide)
  rw [hs] at h1
  change σ 1 = op at h1
  unfold Fn.eval
  rw [hs]
  change [0,σ 2] = _
  simp only [cat8,h1,h2,BitVec.ofNat_eq_ofNat]
  try rfl

def choose (x op : W) : Fin 15 :=
  let b := op.toNat % 256
  if b = 69 then 0 else if b = 80 then 1 else if b < 103 then 2 else
  if b = 103 then 3 else if b = 104 then 4 else if b = 105 then 5 else if b < 121 then 6 else
  if b = 121 then 7 else if b = 122 then 8 else if b = 123 then 9 else
  if b = 167 then 11 else if b = 172 then (if x.toNat < 2^31 then 12 else 13) else
  if b = 173 then 14 else 10

def condition (i : Fin 15) (x op : W) : Prop :=
  let b := op.toNat % 256
  [b = 69,
   b = 80,
   b < 103 ∧ b ≠ 69 ∧ b ≠ 80,
   b = 103,
   b = 104,
   b = 105,
   106 ≤ b ∧ b < 121,
   b = 121,
   b = 122,
   b = 123,
   124 ≤ b ∧ b ≠ 167 ∧ b ≠ 172 ∧ b ≠ 173,
   b = 167,
   b = 172 ∧ x.toNat < 2^31,
   b = 172 ∧ 2^31 ≤ x.toNat,
   b = 173].getD i.val False

theorem condition_chosen (x op : W) : condition (choose x op) x op := by
  by_cases h0 : (op.toNat % 256) = 69
  · rw [show choose x op = 0 from by simp_all [choose]]
    change (op.toNat % 256) = 69
    omega
  by_cases h1 : (op.toNat % 256) = 80
  · rw [show choose x op = 1 from by simp_all [choose]]
    change (op.toNat % 256) = 80
    omega
  by_cases h2 : (op.toNat % 256) < 103
  · rw [show choose x op = 2 from by simp_all [choose]]
    change (op.toNat % 256) < 103 ∧ (op.toNat % 256) ≠ 69 ∧ (op.toNat % 256) ≠ 80
    omega
  by_cases h3 : (op.toNat % 256) = 103
  · rw [show choose x op = 3 from by simp_all [choose]]
    change (op.toNat % 256) = 103
    omega
  by_cases h4 : (op.toNat % 256) = 104
  · rw [show choose x op = 4 from by simp_all [choose]]
    change (op.toNat % 256) = 104
    omega
  by_cases h5 : (op.toNat % 256) = 105
  · rw [show choose x op = 5 from by simp_all [choose]]
    change (op.toNat % 256) = 105
    omega
  by_cases h6 : (op.toNat % 256) < 121
  · rw [show choose x op = 6 from by simp_all [choose]]
    change 106 ≤ (op.toNat % 256) ∧ (op.toNat % 256) < 121
    omega
  by_cases h7 : (op.toNat % 256) = 121
  · rw [show choose x op = 7 from by simp_all [choose]]
    change (op.toNat % 256) = 121
    omega
  by_cases h8 : (op.toNat % 256) = 122
  · rw [show choose x op = 8 from by simp_all [choose]]
    change (op.toNat % 256) = 122
    omega
  by_cases h9 : (op.toNat % 256) = 123
  · rw [show choose x op = 9 from by simp_all [choose]]
    change (op.toNat % 256) = 123
    omega
  by_cases h10 : (op.toNat % 256) = 167
  · rw [show choose x op = 11 from by simp_all [choose]]
    change (op.toNat % 256) = 167
    omega
  by_cases h11 : (op.toNat % 256) = 172
  · by_cases hx : x.toNat < 2^31
    · rw [show choose x op = 12 from by simp_all [choose]]
      change (op.toNat % 256) = 172 ∧ x.toNat < 2^31
      omega
    · rw [show choose x op = 13 from by simp_all [choose]]
      change (op.toNat % 256) = 172 ∧ 2^31 ≤ x.toNat
      omega
  by_cases h12 : (op.toNat % 256) = 173
  · rw [show choose x op = 14 from by simp_all [choose]]
    change (op.toNat % 256) = 173
    omega
  rw [show choose x op = 10 from by simp [choose, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]]
  change 124 ≤ (op.toNat % 256) ∧ (op.toNat % 256) ≠ 167 ∧ (op.toNat % 256) ≠ 172 ∧ (op.toNat % 256) ≠ 173
  omega

theorem pre_path (i : Fin 15) (x op ret : W) (h : condition i x op) :
    (cert i).2.Pre calls [x,op,ret] := by
  rcases i with ⟨i,hi⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show cert ⟨0,hi⟩ = eqz32Cert from rfl]
    exact eqz32Pre x op ret h
  · rw [show cert ⟨1,hi⟩ = eqz64Cert from rfl]
    exact eqz64Pre x op ret h
  · rw [show cert ⟨2,hi⟩ = rejectLowCert from rfl]
    exact rejectLowPre x op ret h
  · rw [show cert ⟨3,hi⟩ = clz32Cert from rfl]
    exact clz32Pre x op ret h
  · rw [show cert ⟨4,hi⟩ = ctz32Cert from rfl]
    exact ctz32Pre x op ret h
  · rw [show cert ⟨5,hi⟩ = pop32Cert from rfl]
    exact pop32Pre x op ret h
  · rw [show cert ⟨6,hi⟩ = rejectMiddleCert from rfl]
    exact rejectMiddlePre x op ret h
  · rw [show cert ⟨7,hi⟩ = clz64Cert from rfl]
    exact clz64Pre x op ret h
  · rw [show cert ⟨8,hi⟩ = ctz64Cert from rfl]
    exact ctz64Pre x op ret h
  · rw [show cert ⟨9,hi⟩ = pop64Cert from rfl]
    exact pop64Pre x op ret h
  · rw [show cert ⟨10,hi⟩ = rejectHighCert from rfl]
    exact rejectHighPre x op ret h
  · rw [show cert ⟨11,hi⟩ = wrap32Cert from rfl]
    exact wrap32Pre x op ret h
  · rw [show cert ⟨12,hi⟩ = extendLowCert from rfl]
    exact extendLowPre x op ret h
  · rw [show cert ⟨13,hi⟩ = extendHighCert from rfl]
    exact extendHighPre x op ret h
  · rw [show cert ⟨14,hi⟩ = extendUnsignedCert from rfl]
    exact extendUnsignedPre x op ret h

theorem pre_chosen (x op ret : W) : (cert (choose x op)).2.Pre calls [x,op,ret] :=
  pre_path _ x op ret (condition_chosen x op)

def Agrees : Option Nat → W → W → Prop
  | none, tag, _ => tag = 0
  | some v, tag, value => tag = 1 ∧ value.toNat = v

def Output (x op ret : W) (i : Fin 15) : Prop :=
  Agrees (RuntimeUnary.unary_integer (op.toNat % 256) x.toNat)
    (((cert i).2.eval calls [x,op,ret]).getD 0 0)
    (((cert i).2.eval calls [x,op,ret]).getD 1 0)

theorem eqz32Output (x op ret : W) (h : op.toNat % 256 = 69) : Output x op ret 0 := by
  unfold Output
  simp only [show cert 0 = eqz32Cert from rfl]
  change Agrees _ ((eqz32Cert.2.eval calls [x,op,ret]).getD 0 0) ((eqz32Cert.2.eval calls [x,op,ret]).getD 1 0)
  simp only [eqz32Value, h]
  simp [RuntimeUnary.unary_integer, RuntimeUnary.eqb, RuntimeUnary.leb, Agrees, W.ofBool, BitVec.toNat_eq]
  split <;> simp

theorem eqz64Output (x op ret : W) (h : op.toNat % 256 = 80) : Output x op ret 1 := by
  unfold Output
  simp only [show cert 1 = eqz64Cert from rfl]
  change Agrees _ ((eqz64Cert.2.eval calls [x,op,ret]).getD 0 0) ((eqz64Cert.2.eval calls [x,op,ret]).getD 1 0)
  simp only [eqz64Value, h]
  simp [RuntimeUnary.unary_integer, RuntimeUnary.eqb, RuntimeUnary.leb, Agrees, W.ofBool, BitVec.toNat_eq]
  split <;> simp

theorem clz32Output (x op ret : W) (h : op.toNat % 256 = 103) : Output x op ret 3 := by
  unfold Output
  simp only [show cert 3 = clz32Cert from rfl]
  change Agrees _ ((clz32Cert.2.eval calls [x,op,ret]).getD 0 0) ((clz32Cert.2.eval calls [x,op,ret]).getD 1 0)
  simp only [clz32Value, h]
  change (1 : W) = 1 ∧ (low32 (leading (low32 x) - 32)).toNat = RuntimeUnary.count_bits 32 103 (x.toNat % 2^32)
  constructor
  · rfl
  · simpa only [RuntimeUnary.count_bits, RuntimeUnary.eqb, Bool.cond_eq_ite, beq_iff_eq, Nat.reduceBEq, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false, RuntimeUnary.log2] using leading32_value x

theorem ctz32Output (x op ret : W) (h : op.toNat % 256 = 104) : Output x op ret 4 := by
  unfold Output
  simp only [show cert 4 = ctz32Cert from rfl]
  change Agrees _ ((ctz32Cert.2.eval calls [x,op,ret]).getD 0 0) ((ctz32Cert.2.eval calls [x,op,ret]).getD 1 0)
  simp only [ctz32Value, h]
  change (1 : W) = 1 ∧ (low32 (pop (low32 (low32 (low32 x &&& low32 (0-low32 x)) - 1)))).toNat = RuntimeUnary.count_bits 32 104 (x.toNat % 2^32)
  constructor
  · rfl
  · simpa only [RuntimeUnary.count_bits, RuntimeUnary.eqb, Bool.cond_eq_ite, beq_iff_eq, Nat.reduceBEq, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false, RuntimeUnary.bit_and] using ctz32_value x

theorem pop32Output (x op ret : W) (h : op.toNat % 256 = 105) : Output x op ret 5 := by
  unfold Output
  simp only [show cert 5 = pop32Cert from rfl]
  change Agrees _ ((pop32Cert.2.eval calls [x,op,ret]).getD 0 0) ((pop32Cert.2.eval calls [x,op,ret]).getD 1 0)
  simp only [pop32Value, h]
  change (1 : W) = 1 ∧ (low32 (pop (low32 x))).toNat = RuntimeUnary.count_bits 32 105 (x.toNat % 2^32)
  constructor
  · rfl
  · simpa only [RuntimeUnary.count_bits, RuntimeUnary.eqb, Bool.cond_eq_ite, beq_iff_eq, Nat.reduceBEq, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false] using pop32_value x

theorem clz64Output (x op ret : W) (h : op.toNat % 256 = 121) : Output x op ret 7 := by
  unfold Output
  simp only [show cert 7 = clz64Cert from rfl]
  change Agrees _ ((clz64Cert.2.eval calls [x,op,ret]).getD 0 0) ((clz64Cert.2.eval calls [x,op,ret]).getD 1 0)
  simp only [clz64Value, h]
  change (1 : W) = 1 ∧ (low32 (leading x)).toNat = RuntimeUnary.count_bits 64 103 x.toNat
  constructor
  · rfl
  · simpa only [RuntimeUnary.count_bits, RuntimeUnary.eqb, Bool.cond_eq_ite, beq_iff_eq, Nat.reduceBEq, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false, RuntimeUnary.log2] using leading_value x

theorem ctz64Output (x op ret : W) (h : op.toNat % 256 = 122) : Output x op ret 8 := by
  unfold Output
  simp only [show cert 8 = ctz64Cert from rfl]
  change Agrees _ ((ctz64Cert.2.eval calls [x,op,ret]).getD 0 0) ((ctz64Cert.2.eval calls [x,op,ret]).getD 1 0)
  simp only [ctz64Value, h]
  change (1 : W) = 1 ∧ (low32 (pop ((x &&& (0-x)) + 0xffffffffffffffff))).toNat = RuntimeUnary.count_bits 64 104 x.toNat
  constructor
  · rfl
  · simpa only [RuntimeUnary.count_bits, RuntimeUnary.eqb, Bool.cond_eq_ite, beq_iff_eq, Nat.reduceBEq, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false, RuntimeUnary.bit_and] using ctz64_value x

theorem pop64Output (x op ret : W) (h : op.toNat % 256 = 123) : Output x op ret 9 := by
  unfold Output
  simp only [show cert 9 = pop64Cert from rfl]
  change Agrees _ ((pop64Cert.2.eval calls [x,op,ret]).getD 0 0) ((pop64Cert.2.eval calls [x,op,ret]).getD 1 0)
  simp only [pop64Value, h]
  change (1 : W) = 1 ∧ (low32 (pop x)).toNat = RuntimeUnary.count_bits 64 105 x.toNat
  constructor
  · rfl
  · simpa only [RuntimeUnary.count_bits, RuntimeUnary.eqb, Bool.cond_eq_ite, beq_iff_eq, Nat.reduceBEq, Bool.true_eq, Bool.false_eq_true, ite_true, ite_false] using pop_value x

theorem wrap32Output (x op ret : W) (h : op.toNat % 256 = 167) : Output x op ret 11 := by
  unfold Output
  simp only [show cert 11 = wrap32Cert from rfl]
  change Agrees _ ((wrap32Cert.2.eval calls [x,op,ret]).getD 0 0) ((wrap32Cert.2.eval calls [x,op,ret]).getD 1 0)
  simp only [wrap32Value, h]
  constructor
  · rfl
  · exact low32_nat x

theorem extendLowOutput (x op ret : W) (h : op.toNat % 256 = 172) (hx : x.toNat < 2^31) : Output x op ret 12 := by
  unfold Output
  simp only [show cert 12 = extendLowCert from rfl]
  change Agrees _ ((extendLowCert.2.eval calls [x,op,ret]).getD 0 0) ((extendLowCert.2.eval calls [x,op,ret]).getD 1 0)
  simp only [extendLowValue, h]
  simp [RuntimeUnary.unary_integer, RuntimeUnary.eqb, RuntimeUnary.leb, Agrees, Nat.not_le.mpr hx]

theorem extendHighOutput (x op ret : W) (h : op.toNat % 256 = 172) (hx : 2^31 ≤ x.toNat) : Output x op ret 13 := by
  unfold Output
  simp only [show cert 13 = extendHighCert from rfl]
  change Agrees _ ((extendHighCert.2.eval calls [x,op,ret]).getD 0 0) ((extendHighCert.2.eval calls [x,op,ret]).getD 1 0)
  simp only [extendHighValue, h]
  simp [RuntimeUnary.unary_integer, RuntimeUnary.eqb, RuntimeUnary.leb, Agrees, hx, BitVec.toNat_add, Nat.add_comm]

theorem extendUnsignedOutput (x op ret : W) (h : op.toNat % 256 = 173) : Output x op ret 14 := by
  unfold Output
  simp only [show cert 14 = extendUnsignedCert from rfl]
  change Agrees _ ((extendUnsignedCert.2.eval calls [x,op,ret]).getD 0 0) ((extendUnsignedCert.2.eval calls [x,op,ret]).getD 1 0)
  simp only [extendUnsignedValue, h]
  constructor
  · rfl
  · rfl

theorem rejected (b x : Nat)
    (h : ¬(b = 69 ∨ b = 80) ∧ ¬(103 ≤ b ∧ b ≤ 105) ∧
      ¬(121 ≤ b ∧ b ≤ 123) ∧ b ≠ 167 ∧ b ≠ 172 ∧ b ≠ 173) :
    RuntimeUnary.unary_integer b x = none := by
  simp [RuntimeUnary.unary_integer, RuntimeUnary.eqb, RuntimeUnary.leb, Bool.cond_eq_ite,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]

theorem rejectLowOutput (x op ret : W) (h : op.toNat % 256 < 103 ∧ op.toNat % 256 ≠ 69 ∧ op.toNat % 256 ≠ 80) : Output x op ret 2 := by
  unfold Output
  simp only [show cert 2 = rejectLowCert from rfl]
  rw [rejected _ _ (by omega)]
  change Agrees none ((rejectLowCert.2.eval calls [x,op,ret]).getD 0 0) _
  simp only [rejectLowValue]
  rfl

theorem rejectMiddleOutput (x op ret : W) (h : 106 ≤ op.toNat % 256 ∧ op.toNat % 256 < 121) : Output x op ret 6 := by
  unfold Output
  simp only [show cert 6 = rejectMiddleCert from rfl]
  rw [rejected _ _ (by omega)]
  change Agrees none ((rejectMiddleCert.2.eval calls [x,op,ret]).getD 0 0) _
  simp only [rejectMiddleValue]
  rfl

theorem rejectHighOutput (x op ret : W) (h : 124 ≤ op.toNat % 256 ∧ op.toNat % 256 ≠ 167 ∧ op.toNat % 256 ≠ 172 ∧ op.toNat % 256 ≠ 173) : Output x op ret 10 := by
  unfold Output
  simp only [show cert 10 = rejectHighCert from rfl]
  rw [rejected _ _ (by omega)]
  change Agrees none ((rejectHighCert.2.eval calls [x,op,ret]).getD 0 0) _
  simp only [rejectHighValue]
  rfl

theorem output_path (i : Fin 15) (x op ret : W) (h : condition i x op) : Output x op ret i := by
  rcases i with ⟨i,hi⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact eqz32Output x op ret h
  · exact eqz64Output x op ret h
  · exact rejectLowOutput x op ret h
  · exact clz32Output x op ret h
  · exact ctz32Output x op ret h
  · exact pop32Output x op ret h
  · exact rejectMiddleOutput x op ret h
  · exact clz64Output x op ret h
  · exact ctz64Output x op ret h
  · exact pop64Output x op ret h
  · exact rejectHighOutput x op ret h
  · exact wrap32Output x op ret h
  · exact extendLowOutput x op ret h.1 h.2
  · exact extendHighOutput x op ret h.1 h.2
  · exact extendUnsignedOutput x op ret h

theorem output_chosen (x op ret : W) : Output x op ret (choose x op) :=
  output_path _ x op ret (condition_chosen x op)

theorem result_in_image (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (codeRoom : base.toNat + bs.length ≤ 2^64)
    (stackRoom : (s.reg 4).toNat + 8 ≤ 2^64) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (match RuntimeUnary.unary_integer ((s.reg 7).toNat % 256) (s.reg 6).toNat with
       | none => out.reg 0 = 0
       | some v => out.reg 0 = 1 ∧ (out.reg 2).toNat = v) ∧
      out.rip = s.mem.word (s.reg 4) 8 0 ∧ out.reg 4 = s.reg 4+8 ∧
      out.mem = s.mem ∧
      (∀ l, l ∉ [0,1,2,4,7,8,9,11,16,17,18,19] → out.reg l = s.reg l) ∧
      (∀ e ∈ es, e.size = 0 ∨
        (e.isStore = false ∧ (s.reg 4).toNat ≤ e.addr.toNat ∧ e.addr.toNat+e.size ≤ (s.reg 4).toNat+8)) ∧
      (∀ e ∈ es, img.Runs base e) := by
  obtain ⟨n,out,es,ran,rax,rdx,pc',sp,mem,regs,safe,runs⟩ :=
    execute_path (choose (s.reg 6) (s.reg 7)) base s u loaded pc codeRoom stackRoom
      (pre_chosen (s.reg 6) (s.reg 7) (s.mem.word (s.reg 4) 8 0))
  refine ⟨n,out,es,ran,?_,pc',sp,mem,regs,safe,runs⟩
  have answer := output_chosen (s.reg 6) (s.reg 7) (s.mem.word (s.reg 4) 8 0)
  unfold Output at answer
  rw [← rax,← rdx] at answer
  cases h : RuntimeUnary.unary_integer ((s.reg 7).toNat % 256) (s.reg 6).toNat with
  | none => simpa only [h,Agrees] using answer
  | some v => simpa only [h,Agrees] using answer

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (codeRoom : base.toNat + bs.length ≤ 2^64)
    (stackRoom : (s.reg 4).toNat + 8 ≤ 2^64) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (match RuntimeUnary.unary_integer ((s.reg 7).toNat % 256) (s.reg 6).toNat with
       | none => out.reg 0 = 0
       | some v => out.reg 0 = 1 ∧ (out.reg 2).toNat = v) ∧
      out.rip = s.mem.word (s.reg 4) 8 0 ∧ out.reg 4 = s.reg 4+8 ∧
      out.mem = s.mem ∧
      (∀ l, l ∉ [0,1,2,4,7,8,9,11,16,17,18,19] → out.reg l = s.reg l) ∧
      (∀ e ∈ es, e.size = 0 ∨
        (e.isStore = false ∧ (s.reg 4).toNat ≤ e.addr.toNat ∧ e.addr.toNat+e.size ≤ (s.reg 4).toNat+8)) := by
  obtain ⟨n,out,es,ran,answer,pc',sp,mem,regs,safe,_⟩ :=
    result_in_image base s u loaded pc codeRoom stackRoom
  exact ⟨n,out,es,ran,answer,pc',sp,mem,regs,safe⟩
#print axioms result

end ProcessorUnary
