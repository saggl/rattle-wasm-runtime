-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorImmediate
noncomputable section
namespace SailImmediate
open Isa Isa.Core ProcessorImmediate ProcessorDecoder
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write Mem.bytes

def img (base : W) (s : State) : Image := ProcessorRun.image (s.mem.bytes (target base) 50039)

theorem inside (base : W) (s : State) (e : Event) (h : Inside base e) : (img base s).Runs (target base) e := by
  change (e.rip-target base).toNat < (s.mem.bytes (target base) 50039).length
  simp only [Mem.bytes,List.length_map,List.length_range]
  rcases h with caller | decoder
  · change (e.rip-base).toNat < 59 at caller
    have shift : e.rip-target base = (e.rip-base)+49980 := by unfold target; bv_omega
    rw [shift,BitVec.toNat_add]
    change ((e.rip-base).toNat+49980)%2^64 < 50039
    omega
  · change (e.rip-target base).toNat < 161 at decoder
    omega

theorem result (base : W) (s : State) (xs : List Byte) (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : (ProcessorRun.image bs).In base s.mem)
    (decoder : (ProcessorRun.image ProcessorLeb128.bs).In (target base) s.mem)
    (pc : s.rip = base) (len : (length s).toNat = xs.length) (room : Room s)
    (sep : Separate s xs) (bytes : Bytes s.mem (pointer s) xs)
    (code : CodeSeparate s base bs) (callee : CodeSeparate s (target base) ProcessorLeb128.bs)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T (img base s) (target base))
    (features : ∀ a, (a-target base).toNat < 50039 → SailX86.Has σ s.mem a)
    (access : ∀ e, Allowed s xs e → SailX86.Allowed T e) :
    ∃ τ out es, SailX86.Goes T Observer.standard (img base s) (target base) s.mem
        (Allowed s xs) s σ es out τ ∧ Result base s out xs ∧ SailX86.Rel T out τ := by
  have runs u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (Result base s out xs ∧ ∀ e ∈ es, (img base s).Runs (target base) e) ∧
      ∀ e ∈ es, Allowed s xs e ∧ (img base s).Runs (target base) e := by
    obtain ⟨n,out,es,ran,answer,safe⟩ := ProcessorImmediate.result base s xs u loaded decoder pc len room sep bytes code callee
    have positions e he := inside base s e (safe e he).2
    exact ⟨n,out,es,ran,⟨answer,positions⟩,fun e he => ⟨(safe e he).1,positions e he⟩⟩
  obtain ⟨τ,out,es,goes,answer,_⟩ := SailX86.carry SailX86.walks
    (by decide : .accessMask ∈ Observer.standard) relation pages access runs
    (fun _ _ q e he _ => features e.rip (by
      have h := q.2 e he
      simpa only [img,ProcessorRun.image,Mem.bytes,List.length_map,List.length_range,Image.Runs] using h))
  exact ⟨τ,out,es,goes,answer,SailReturn.related goes⟩

theorem hosted (base : W) (s : State) (xs : List Byte)
    (loaded : (ProcessorRun.image bs).In base s.mem)
    (decoder : (ProcessorRun.image ProcessorLeb128.bs).In (target base) s.mem)
    (pc : s.rip = base) (len : (length s).toNat = xs.length)
    (sep : Separate s xs) (bytes : Bytes s.mem (pointer s) xs)
    (codeRoom : (target base).toNat+50039+14 ≤ 2^21)
    (stackRoom : 2^21 ≤ (s.reg 4).toNat-160 ∧ (s.reg 4).toNat+169 ≤ 2^22)
    (limit : (s.reg 15).toNat+160 ≤ (s.reg 4).toNat)
    (inputs : ∀ a ∈ pointers (pointer s) xs, a.toNat < 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T (img base s) (target base) ∧
      SailX86.Goes T Observer.standard (img base s) (target base) s.mem
        (Allowed s xs) s σ es out τ ∧ Result base s out xs ∧ SailX86.Rel T out τ := by
  have imageRoom : (target base).toNat+(img base s).bytes.length+14 ≤ 2^21 := by
    simpa only [img,ProcessorRun.image,Mem.bytes,List.length_map,List.length_range] using codeRoom
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted
    (I := img base s) (base := target base) imageRoom s flags mxcsr
  have room : Room s := ⟨by have := stackRoom.2; omega,limit⟩
  have callee : CodeSeparate s (target base) ProcessorLeb128.bs := by
    intro i hi
    left
    change i < 161 at hi
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    have lower := stackRoom.1
    omega
  have code : CodeSeparate s base bs := by
    intro i hi
    left
    change i < 59 at hi
    have shift : base+BitVec.ofNat 64 i = target base+BitVec.ofNat 64 (49980 + i) := by
      unfold target
      rw [BitVec.ofNat_add]
      bv_omega
    rw [shift,BitVec.toNat_add,BitVec.toNat_ofNat]
    have lower := stackRoom.1
    omega
  have access e (h : Allowed s xs e) : SailX86.Allowed T e := by
    apply allowed e
    rcases h with quiet | byte | word | words | opcode
    · exact Or.inl quiet.2
    · right
      have bound := inputs e.addr byte.2.2
      refine ⟨?_,?_⟩
      · rw [byte.2.1]; omega
      · intro store; rw [byte.1] at store; cases store
    · right
      refine ⟨?_,fun _ => Nat.le_trans stackRoom.1 word.2.1⟩
      rw [word.1]
      have := stackRoom.2
      omega
    · right
      refine ⟨?_,?_⟩
      · rw [words.2.1]
        have addr := words.2.2
        simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
        rcases addr with h | h
        · rw [h,BitVec.toNat_add]
          have := stackRoom.2
          change ((s.reg 4).toNat+72)%2^64+8 ≤ 2^22
          omega
        · rw [h,BitVec.toNat_add]
          have := stackRoom.2
          change ((s.reg 4).toNat+80)%2^64+8 ≤ 2^22
          omega
      · intro store; rw [words.1] at store; cases store
    · right
      refine ⟨?_,?_⟩
      · rw [opcode.2.1,opcode.2.2,BitVec.toNat_add]
        have := stackRoom.2
        change ((s.reg 4).toNat+168)%2^64+1 ≤ 2^22
        omega
      · intro store; rw [opcode.1] at store; cases store
  obtain ⟨τ,out,es,goes,answer,related⟩ := result base s xs T σ loaded decoder pc len room sep bytes code callee
    relation pages (fun a _ => features a) access
  exact ⟨T,σ,τ,out,es,relation,pages,goes,answer,related⟩

#print axioms result
#print axioms hosted
end SailImmediate
