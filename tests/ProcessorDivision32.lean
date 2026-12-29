-- SPDX-License-Identifier: Apache-2.0
import ProcessorDivision32Machine
import ProcessorDivision32Spec
import Isa.FnTerm

namespace ProcessorDivision32
open Isa Isa.Core Isa.X86 Isa.Sym
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem zeroPre (x y op ret : W) (h : y.toNat % 2^32 = 0) : zeroCert.2.Pre calls [x,y,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  simp [Op.eval, piece, W.ofBool, h]
  all_goals try simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  all_goals simp_all
  all_goals omega

theorem unsignedPre (x y op ret : W) (hy : y.toNat % 2^32 ≠ 0)
    (hop : op.toNat % 256 = 110) : unsignedQuotCert.2.Pre calls [x,y,op,ret] := by
  have hy64 : y.toNat % 4294967296 % 18446744073709551616 ≠ 0 := by omega
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  simp [Op.eval, piece, W.ofBool, hop,
    Nat.mod_eq_of_lt (show y.toNat % 2^32 < 2^64 by omega),hy]
  all_goals try simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at *
  all_goals simp_all
theorem remainderLowPre (x y op ret : W) (hy : y.toNat % 2^32 ≠ 0)
    (hop : op.toNat % 256 ≠ 109 ∧ op.toNat % 256 ≠ 110 ∧ op.toNat % 256 ≠ 112)
    (hx : x.toNat % 2^32 < 2^31) : remLowCert.2.Pre calls [x,y,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  by_cases sy : y.toNat % 2^32 < 2^31
  all_goals simp_all
  all_goals try omega
theorem remainderHighPre (x y op ret : W) (hy : y.toNat % 2^32 ≠ 0)
    (hop : op.toNat % 256 ≠ 109 ∧ op.toNat % 256 ≠ 110 ∧ op.toNat % 256 ≠ 112) (hx : 2^31 ≤ x.toNat % 2^32) : remHighCert.2.Pre calls [x,y,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  by_cases sx : x.toNat % 2^32 < 2^31 <;> by_cases sy : y.toNat % 2^32 < 2^31
  all_goals simp_all
  all_goals try omega

theorem unsignedRemPre (x y op ret : W) (hy : y.toNat % 2^32 ≠ 0)
    (hop : op.toNat % 256 = 112) (_hx : True) : unsignedRemCert.2.Pre calls [x,y,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  by_cases sx : x.toNat % 2^32 < 2^31 <;> by_cases sy : y.toNat % 2^32 < 2^31
  all_goals simp_all
  all_goals try omega

theorem signedSamePre (x y op ret : W) (hy : y.toNat % 2^32 ≠ 0)
    (hop : op.toNat % 256 = 109) (hx : x.toNat % 2^32 ≠ 2^31 ∧ (x.toNat % 2^32 < 2^31 ↔ y.toNat % 2^32 < 2^31)) : quotSameCert.2.Pre calls [x,y,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  by_cases sx : x.toNat % 2^32 < 2^31 <;> by_cases sy : y.toNat % 2^32 < 2^31
  all_goals simp_all
  all_goals try omega

theorem signedOppositePre (x y op ret : W) (hy : y.toNat % 2^32 ≠ 0)
    (hop : op.toNat % 256 = 109) (hx : x.toNat % 2^32 ≠ 2^31 ∧ ¬(x.toNat % 2^32 < 2^31 ↔ y.toNat % 2^32 < 2^31)) : quotOppositeCert.2.Pre calls [x,y,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  by_cases sx : x.toNat % 2^32 < 2^31 <;> by_cases sy : y.toNat % 2^32 < 2^31
  all_goals simp_all
  all_goals try omega

theorem minimumOppositePre (x y op ret : W) (hy : y.toNat % 2^32 ≠ 0)
    (hop : op.toNat % 256 = 109) (hx : x.toNat % 2^32 = 2^31 ∧ y.toNat % 2^32 < 2^31) : minOppositeCert.2.Pre calls [x,y,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  by_cases sx : x.toNat % 2^32 < 2^31 <;> by_cases sy : y.toNat % 2^32 < 2^31
  all_goals simp_all
  all_goals try omega

theorem minimumSamePre (x y op ret : W) (_hy : y.toNat % 2^32 ≠ 0)
    (hop : op.toNat % 256 = 109) (hx : x.toNat % 2^32 = 2^31 ∧ 2^31 ≤ y.toNat % 2^32 ∧ y.toNat % 2^32 ≠ 2^32-1) : minSameCert.2.Pre calls [x,y,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  by_cases sx : x.toNat % 2^32 < 2^31 <;> by_cases sy : y.toNat % 2^32 < 2^31
  all_goals simp_all
  all_goals try omega

theorem overflowPre (x y op ret : W) (_hy : y.toNat % 2^32 ≠ 0)
    (hop : op.toNat % 256 = 109) (hx : x.toNat % 2^32 = 2^31 ∧ y.toNat % 2^32 = 2^32-1) : overflowCert.2.Pre calls [x,y,op,ret] := by
  apply Fn.pre_of _ _ _ (by decide +kernel)
  simp only [reduceFnAsserts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, and_true]
  word_nat
  by_cases sx : x.toNat % 2^32 < 2^31 <;> by_cases sy : y.toNat % 2^32 < 2^31
  all_goals simp_all
  all_goals try omega


theorem zeroValue (x y op ret : W) : zeroCert.2.eval calls [x,y,op,ret] = [0,y] := by
  simp only [reduceFnEval]
  rfl

theorem unsignedValue (x y op ret : W) : unsignedQuotCert.2.eval calls [x,y,op,ret] =
    [1,BitVec.ofNat 64 ((x.toNat % 2^32) / (y.toNat % 2^32))] := by
  simp only [reduceFnEval]
  simp [Op.eval, piece, Nat.mod_eq_of_lt (show x.toNat % 2^32 < 2^64 by omega),
    Nat.mod_eq_of_lt (show y.toNat % 2^32 < 2^64 by omega)]

theorem overflowValue (x y op ret : W) : overflowCert.2.eval calls [x,y,op,ret] = [0,y] := by
  simp only [reduceFnEval]
  rfl

theorem unsignedRemValue (x y op ret : W) : unsignedRemCert.2.eval calls [x,y,op,ret] =
    [1,BitVec.ofNat 64 ((x.toNat % 2^32) % (y.toNat % 2^32))] := by
  simp only [reduceFnEval]
  simp [Op.eval, piece, Nat.mod_eq_of_lt (show x.toNat % 2^32 < 2^64 by omega),
    Nat.mod_eq_of_lt (show y.toNat % 2^32 < 2^64 by omega)]

theorem remValue (x y op ret : W) : remLowCert.2.eval calls [x,y,op,ret] =
    [1,BitVec.ofNat 64 (mag (x.toNat % 2^32) % mag (y.toNat % 2^32))] := by
  simp only [reduceFnEval,List.cons.injEq,and_true]
  constructor
  · rfl
  · apply BitVec.eq_of_toNat_eq
    word_nat
    simp only [rem2_nat]
    word_nat
    simp only [cut64,magnitude,mag64,Nat.zero_mul,Nat.zero_add]
theorem sameValue (x y op ret : W) : quotSameCert.2.eval calls [x,y,op,ret] =
    [1,BitVec.ofNat 64 (mag (x.toNat % 2^32) / mag (y.toNat % 2^32))] := by
  simp only [reduceFnEval,List.cons.injEq,and_true]
  constructor
  · rfl
  · apply BitVec.eq_of_toNat_eq
    word_nat
    simp only [div2_nat]
    word_nat
    simp only [cut64,magnitude,mag64,Nat.zero_mul,Nat.zero_add]

theorem minSameValue (x y op ret : W) : minSameCert.2.eval calls [x,y,op,ret] =
    [1,BitVec.ofNat 64 (mag (x.toNat % 2^32) / mag (y.toNat % 2^32))] := by
  simp only [reduceFnEval,List.cons.injEq,and_true]
  constructor
  · rfl
  · apply BitVec.eq_of_toNat_eq
    word_nat
    simp only [div2_nat]
    word_nat
    simp only [cut64,magnitude,mag64,Nat.zero_mul,Nat.zero_add]

theorem oppositeValue (x y op ret : W) : quotOppositeCert.2.eval calls [x,y,op,ret] =
    [1,BitVec.ofNat 64 ((2^32 - (mag (x.toNat % 2^32) / mag (y.toNat % 2^32))) % 2^32)] := by
  simp only [reduceFnEval,List.cons.injEq,and_true]
  constructor
  · rfl
  · apply BitVec.eq_of_toNat_eq
    word_nat
    simp only [div2_nat]
    word_nat
    simp only [cut64,magnitude,mag64,Nat.zero_mul,Nat.zero_add]
    have bound := Nat.lt_of_le_of_lt (Nat.div_le_self (mag (x.toNat % 2^32)) (mag (y.toNat % 2^32)))
      (mag_bound (x.toNat % 2^32) (by omega))
    simp only [Nat.reducePow] at bound
    omega

theorem minOppositeValue (x y op ret : W) : minOppositeCert.2.eval calls [x,y,op,ret] =
    [1,BitVec.ofNat 64 ((2^32 - (mag (x.toNat % 2^32) / mag (y.toNat % 2^32))) % 2^32)] := by
  simp only [reduceFnEval,List.cons.injEq,and_true]
  constructor
  · rfl
  · apply BitVec.eq_of_toNat_eq
    word_nat
    simp only [div2_nat]
    word_nat
    simp only [cut64,magnitude,mag64,Nat.zero_mul,Nat.zero_add]
    have bound := Nat.lt_of_le_of_lt (Nat.div_le_self (mag (x.toNat % 2^32)) (mag (y.toNat % 2^32)))
      (mag_bound (x.toNat % 2^32) (by omega))
    simp only [Nat.reducePow] at bound
    omega

theorem negativeRemValue (x y op ret : W) : remHighCert.2.eval calls [x,y,op,ret] =
    [1,BitVec.ofNat 64 ((2^32 - (mag (x.toNat % 2^32) % mag (y.toNat % 2^32))) % 2^32)] := by
  simp only [reduceFnEval,List.cons.injEq,and_true]
  constructor
  · rfl
  · apply BitVec.eq_of_toNat_eq
    word_nat
    simp only [rem2_nat]
    word_nat
    simp only [cut64,magnitude,mag64,Nat.zero_mul,Nat.zero_add]
    have bound := Nat.lt_of_le_of_lt (Nat.mod_le (mag (x.toNat % 2^32)) (mag (y.toNat % 2^32)))
      (mag_bound (x.toNat % 2^32) (by omega))
    simp only [Nat.reducePow] at bound
    omega


def choose (x y op : W) : Fin 10 :=
  if y.toNat % 2^32 = 0 then 0
  else if op.toNat % 256 = 110 then 8
  else if op.toNat % 256 = 112 then 9
  else if op.toNat % 256 = 109 then
    if x.toNat % 2^32 = 2^31 ∧ y.toNat % 2^32 = 2^32-1 then 7
    else if x.toNat % 2^32 = 2^31 then
      if y.toNat % 2^32 < 2^31 then 5 else 6
    else if (x.toNat % 2^32 < 2^31 ↔ y.toNat % 2^32 < 2^31) then 3 else 4
  else if x.toNat % 2^32 < 2^31 then 1 else 2

theorem pre_chosen (x y op ret : W) : (cert (choose x y op)).2.Pre calls [x,y,op,ret] := by
  unfold choose
  split
  · rename_i h; exact zeroPre x y op ret h
  · rename_i hy
    split
    · rename_i hop; exact unsignedPre x y op ret hy hop
    · rename_i nu
      split
      · rename_i hop; exact unsignedRemPre x y op ret hy hop trivial
      · rename_i nr
        split
        · rename_i hop
          split
          · rename_i h; exact overflowPre x y op ret hy hop h
          · rename_i no
            split
            · rename_i hx
              split
              · rename_i hy'; exact minimumOppositePre x y op ret hy hop ⟨hx,hy'⟩
              · rename_i hy'; exact minimumSamePre x y op ret hy hop ⟨hx,by omega,by omega⟩
            · rename_i hx
              split
              · rename_i signs; exact signedSamePre x y op ret hy hop ⟨hx,signs⟩
              · rename_i signs; exact signedOppositePre x y op ret hy hop ⟨hx,signs⟩
        · rename_i ns
          split
          · rename_i hx; exact remainderLowPre x y op ret hy ⟨ns,nu,nr⟩ hx
          · rename_i hx; exact remainderHighPre x y op ret hy ⟨ns,nu,nr⟩ (by omega)

@[simp] theorem cert_0 : cert 0 = zeroCert := rfl
@[simp] theorem cert_1 : cert 1 = remLowCert := rfl
@[simp] theorem cert_2 : cert 2 = remHighCert := rfl
@[simp] theorem cert_3 : cert 3 = quotSameCert := rfl
@[simp] theorem cert_4 : cert 4 = quotOppositeCert := rfl
@[simp] theorem cert_5 : cert 5 = minOppositeCert := rfl
@[simp] theorem cert_6 : cert 6 = minSameCert := rfl
@[simp] theorem cert_7 : cert 7 = overflowCert := rfl
@[simp] theorem cert_8 : cert 8 = unsignedQuotCert := rfl
@[simp] theorem cert_9 : cert 9 = unsignedRemCert := rfl

def expected (r : Option Nat) (y : W) : List W :=
  match r with
  | none => [0,y]
  | some v => [1,BitVec.ofNat 64 v]

theorem values_chosen (x y op ret : W) :
    (cert (choose x y op)).2.eval calls [x,y,op,ret] =
      expected (RuntimeDivision.divide 32 (2^31) (op.toNat % 256) (x.toNat % 2^32) (y.toNat % 2^32)) y := by
  rw [divide_spec _ _ _ (by omega) (by omega)]
  unfold choose
  split
  · rename_i h; simpa [expected,h] using zeroValue x y op ret
  · rename_i hy
    split
    · rename_i hop; simpa [expected,hy,hop] using unsignedValue x y op ret
    · rename_i nu
      split
      · rename_i hop; simpa [expected,hy,nu,hop] using unsignedRemValue x y op ret
      · rename_i nr
        split
        · rename_i hop
          split
          · rename_i h; simpa [*, expected] using overflowValue x y op ret
          · rename_i no
            split
            · rename_i hx
              have ny : y.toNat % 2^32 ≠ 2^32-1 := by omega
              split
              · rename_i hy'; simpa [*, expected, RuntimeDivision.negate] using minOppositeValue x y op ret
              · rename_i hy'; simpa [*, expected] using minSameValue x y op ret
            · rename_i hx
              split
              · rename_i signs; simpa [*, expected] using sameValue x y op ret
              · rename_i signs; simpa [*, expected, RuntimeDivision.negate] using oppositeValue x y op ret
        · rename_i ns
          split
          · rename_i hx; simpa [*, expected] using remValue x y op ret
          · rename_i hx; simpa [*, expected, RuntimeDivision.negate] using negativeRemValue x y op ret

theorem result (base : W) (s : State) (u : Nat → Loc → W)
    (loaded : img.In base s.mem) (pc : s.rip = base)
    (codeRoom : base.toNat + bs.length ≤ 2^64)
    (stackRoom : (s.reg 4).toNat + 8 ≤ 2^64) :
    ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (match RuntimeDivision.divide 32 (2^31) ((s.reg 7).toNat % 256)
          ((s.reg 6).toNat % 2^32) ((s.reg 2).toNat % 2^32) with
       | none => out.reg 0 = 0
       | some v => out.reg 0 = 1 ∧ (out.reg 2).toNat = v) ∧
      out.rip = s.mem.word (s.reg 4) 8 0 ∧ out.reg 4 = s.reg 4+8 ∧
      out.mem = s.mem ∧
      (∀ l, l ∉ [0,1,2,4,6,7,8,9,11,16,17,18,19] → out.reg l = s.reg l) ∧
      (∀ e ∈ es, e.size = 0 ∨
        (e.isStore = false ∧ (s.reg 4).toNat ≤ e.addr.toNat ∧ e.addr.toNat+e.size ≤ (s.reg 4).toNat+8)) ∧
      (∀ e ∈ es, img.Runs base e) := by
  obtain ⟨n,out,es,ran,rax,rdx,ret,sp,mem,regs,safe,inside⟩ :=
    execute_path (choose (s.reg 6) (s.reg 2) (s.reg 7)) base s u loaded pc codeRoom stackRoom
      (pre_chosen (s.reg 6) (s.reg 2) (s.reg 7) (s.mem.word (s.reg 4) 8 0))
  refine ⟨n,out,es,ran,?_,ret,sp,mem,regs,safe,inside⟩
  have answer := values_chosen (s.reg 6) (s.reg 2) (s.reg 7) (s.mem.word (s.reg 4) 8 0)
  rw [answer] at rax rdx
  cases h : RuntimeDivision.divide 32 (2^31) ((s.reg 7).toNat % 256)
      ((s.reg 6).toNat % 2^32) ((s.reg 2).toNat % 2^32) with
  | none => simpa [expected,h] using rax
  | some v =>
    simp only [expected,h,List.getD_cons_zero] at rax
    simp only [expected,h,List.getD_cons_succ,List.getD_cons_zero] at rdx
    refine ⟨rax,?_⟩
    have bound := divide_bound _ _ _ v (by omega) (by omega) h
    rw [rdx,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
#print axioms result
end ProcessorDivision32
