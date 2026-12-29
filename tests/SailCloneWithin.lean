-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorCloneWithin
noncomputable section
namespace SailCloneWithin
open Isa Isa.Core ProcessorCloneWithin
open ProcessorCloneEnter (addresses)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write Mem.bytes

def img (base : W) (s : State) : Image := ProcessorRun.image (s.mem.bytes base 1169)

private theorem inside (base : W) (s : State) (e : Event) (h : Trace base s e) :
    (img base s).Runs base e := by
  change (e.rip-base).toNat < (s.mem.bytes base 1169).length
  simp only [Mem.bytes,List.length_map,List.length_range]
  rcases h with ⟨_,pos⟩ | ⟨_,pos⟩ | ⟨_,pos⟩ | ⟨_,pos⟩
  · change (e.rip-base).toNat < 518 at pos
    omega
  · have eq : e.rip-base = (e.rip-(base+992))+992 := by bv_omega
    rw [eq,BitVec.toNat_add]
    change ((e.rip-(base+992)).toNat+992)%2^64 < 1169
    omega
  · change (e.rip-base).toNat < 518 at pos
    omega
  · change (e.rip-base).toNat < 518 at pos
    omega

def Execution (base : W) (s : State) : Prop :=
  ∀ u, ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
    Outcome base s out ∧ ∀ e ∈ es, Footprint s e ∧ Trace base s e

theorem transfer (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (executes : Execution base s)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T (img base s) base)
    (features : ∀ a, (a-base).toNat < 1169 → SailX86.Has σ s.mem a)
    (readable : ∀ a ∈ reads s, ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (writable : ∀ a ∈ addresses s, ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j))
    (copyReads : ∀ j < length s, T.can (·.r) (s.reg 6+BitVec.ofNat 64 j))
    (copyWrites : ∀ j < length s, T.can (·.w) (destination s+BitVec.ofNat 64 j)) :
    ∃ τ out es, SailX86.Goes T Observer.standard (img base s) base s.mem (Footprint s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  have allowed e (h : Footprint s e) : SailX86.Allowed T e := by
    intro j hj
    rcases h with ⟨zero,_⟩ | ⟨size,addr⟩ | ⟨_,_,span⟩
    · omega
    · cases st : e.isStore
      · rw [st] at addr
        exact readable e.addr addr j (by omega)
      · rw [st] at addr
        exact writable e.addr addr j (by omega)
    · have address (p : W) : e.addr+BitVec.ofNat 64 j = p+BitVec.ofNat 64 ((e.addr-p).toNat+j) := by
        rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
        bv_omega
      cases st : e.isStore
      · simp only [st,Bool.false_eq_true,↓reduceIte] at span
        rw [address (s.reg 6)]
        exact copyReads _ (by omega)
      · simp only [st,↓reduceIte] at span
        rw [address (destination s)]
        exact copyWrites _ (by omega)
  have runs u : ∃ n out es, runM X86.fetch Observer.standard n u s = some (out,es) ∧
      (Outcome base s out ∧ ∀ e ∈ es, (img base s).Runs base e) ∧
      ∀ e ∈ es, Footprint s e ∧ (img base s).Runs base e := by
    obtain ⟨n,out,es,ran,answer,safe⟩ := executes u
    exact ⟨n,out,es,ran,⟨answer,fun e he => inside base s e (safe e he).2⟩,
      fun e he => ⟨(safe e he).1,inside base s e (safe e he).2⟩⟩
  obtain ⟨τ,out,es,goes,answer,_⟩ := SailX86.carry SailX86.walks
    (by decide : .accessMask ∈ Observer.standard) relation pages allowed runs
    (fun _ _ q e he _ => features e.rip (by
      have h := q.2 e he
      change (e.rip-base).toNat < (s.mem.bytes base 1169).length at h
      simpa only [Mem.bytes,List.length_map,List.length_range] using h))
  exact ⟨τ,out,es,goes,SailReturn.related goes,answer⟩


theorem result (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : (ProcessorRun.image ProcessorCopy.bs).In base s.mem) (pc : s.rip = base)
    (stack : ProcessorCloneEnter.StackRoom s) (descriptor : ProcessorCloneEnter.DescriptorSeparate s)
    (code : ProcessorCloneEnter.Separate base s)
    (slots : (ProcessorRun.image ProcessorSlots.bs).In (base+992) s.mem)
    (slotsCode : ProcessorCloneReserve.Separate base s) (room : ProcessorCloneReserve.Room s)
    (lo : 1 ≤ (s.reg 2).toNat) (hi : (s.reg 2).toNat ≤ 16)
    (copyCode : CodeSeparate base s) (copyStack : StackSeparate s) (source : SourceSeparate s)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T (img base s) base)
    (features : ∀ a, (a-base).toNat < 1169 → SailX86.Has σ s.mem a)
    (readable : ∀ a ∈ reads s, ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (writable : ∀ a ∈ addresses s, ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j))
    (copyReads : ∀ j < length s, T.can (·.r) (s.reg 6+BitVec.ofNat 64 j))
    (copyWrites : ∀ j < length s, T.can (·.w) (destination s+BitVec.ofNat 64 j)) :
    ∃ τ out es, SailX86.Goes T Observer.standard (img base s) base s.mem (Footprint s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  have executes : Execution base s := by
    intro u
    obtain ⟨n,_,out,es,ran,_,answer,safe⟩ := ProcessorCloneWithin.result base s u loaded pc stack descriptor code
      slots slotsCode room lo hi copyCode copyStack source
    exact ⟨n,out,es,ran,answer,safe⟩
  exact transfer base s T σ executes relation pages features readable writable copyReads copyWrites


theorem hosted_execution (base : W) (s : State)
    (executes : ProcessorCloneEnter.StackRoom s → ProcessorCloneEnter.Separate base s →
      ProcessorCloneReserve.Separate base s → CodeSeparate base s → Execution base s)
    (codeRoom : base.toNat+1169+14 ≤ 2^21)
    (readRoom : (s.reg 7).toNat+24 ≤ 2^22)
    (stackRoom : 2^21+160 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat+8 ≤ 2^22)
    (limit : (s.reg 15).toNat ≤ (s.reg 4).toNat-152)
    (sourceRoom : length s = 0 ∨ (s.reg 6).toNat+length s ≤ 2^22)
    (writeRoom : length s = 0 ∨ (2^21 ≤ (destination s).toNat ∧ (destination s).toNat+length s ≤ 2^22))
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T (img base s) base ∧
      SailX86.Goes T Observer.standard (img base s) base s.mem (Footprint s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  have codeSize : base.toNat+(s.mem.bytes base 1169).length+14 ≤ 2^21 := by
    simpa only [Mem.bytes,List.length_map,List.length_range] using codeRoom
  obtain ⟨T,σ,relation,pages,features,allowed⟩ := SailX86.hosted (I := img base s) (base := base) codeSize s flags mxcsr
  have stackSpan k (small : k ≤ 160) :
      2^21 ≤ (s.reg 4-BitVec.ofNat 64 k).toNat ∧ (s.reg 4-BitVec.ofNat 64 k).toNat+8 ≤ 2^22 := by
    rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  have writeBounds a (ha : a ∈ addresses s) : 2^21 ≤ a.toNat ∧ a.toNat+8 ≤ 2^22 := by
    simp only [addresses,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact stackSpan 8 (by decide)
    · exact stackSpan 16 (by decide)
    · exact stackSpan 24 (by decide)
    · exact stackSpan 152 (by decide)
    · exact stackSpan 144 (by decide)
    · exact stackSpan 136 (by decide)
    · exact stackSpan 120 (by decide)
    · exact stackSpan 112 (by decide)
    · exact stackSpan 104 (by decide)
    · exact stackSpan 160 (by decide)
  have descriptorSpan k (small : k ≤ 16) : (s.reg 7+BitVec.ofNat 64 k).toNat+8 ≤ 2^22 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have readBounds a (ha : a ∈ reads s) : a.toNat+8 ≤ 2^22 := by
    simp only [reads,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · exact descriptorSpan 8 (by decide)
    · exact descriptorSpan 16 (by decide)
    · exact (stackSpan 160 (by decide)).2
    · exact (stackSpan 120 (by decide)).2
    · exact (stackSpan 112 (by decide)).2
    · exact (stackSpan 104 (by decide)).2
    · exact (stackSpan 24 (by decide)).2
    · exact (stackSpan 16 (by decide)).2
    · exact (stackSpan 8 (by decide)).2
    · exact stackRoom.2
  have readable (a : W) (ha : a ∈ reads s) j (hj : j < 8) : T.can (·.r) (a+BitVec.ofNat 64 j) :=
    allowed ⟨0,a,8,false,[]⟩ (Or.inr ⟨readBounds a ha,by simp⟩) j hj
  have writable (a : W) (ha : a ∈ addresses s) j (hj : j < 8) : T.can (·.w) (a+BitVec.ofNat 64 j) :=
    allowed ⟨0,a,8,true,[]⟩ (Or.inr ⟨(writeBounds a ha).2,by simpa using (writeBounds a ha).1⟩) j hj
  have copyReads j (hj : j < length s) : T.can (·.r) (s.reg 6+BitVec.ofNat 64 j) := by
    rcases sourceRoom with empty | sourceRoom
    · omega
    · exact allowed ⟨0,s.reg 6,length s,false,[]⟩ (Or.inr ⟨sourceRoom,by simp⟩) j hj
  have copyWrites j (hj : j < length s) : T.can (·.w) (destination s+BitVec.ofNat 64 j) := by
    rcases writeRoom with empty | writeRoom
    · omega
    · exact allowed ⟨0,destination s,length s,true,[]⟩ (Or.inr ⟨writeRoom.2,by simpa using writeRoom.1⟩) j hj
  have stack : ProcessorCloneEnter.StackRoom s := ⟨by omega,by omega,limit⟩
  have code : ProcessorCloneEnter.Separate base s := by
    intro a ha i hiCode
    obtain ⟨lower,upper⟩ := writeBounds a ha
    change i < 518 at hiCode
    rw [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
    have := a.isLt
    omega
  have slotsCode : ProcessorCloneReserve.Separate base s := by
    intro a ha i hiCode
    obtain ⟨lower,upper⟩ := writeBounds a ha
    change i < 177 at hiCode
    rw [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat]
    rw [show (992 : W).toNat = 992 by decide]
    have := a.isLt
    omega
  have copyCode : CodeSeparate base s := by
    rcases writeRoom with empty | writeRoom
    · intro i _
      rw [empty]
      exact Nat.zero_le _
    · intro i hiCode
      change i < 518 at hiCode
      rw [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
      have := (destination s).isLt
      omega
  obtain ⟨τ,out,es,goes,related,answer⟩ := transfer base s T σ
    (executes stack code slotsCode copyCode) relation pages (fun a _ => features a) readable writable copyReads copyWrites
  exact ⟨T,σ,τ,out,es,relation,pages,goes,related,answer⟩


theorem hosted (base : W) (s : State)
    (loaded : (ProcessorRun.image ProcessorCopy.bs).In base s.mem) (pc : s.rip = base)
    (descriptor : ProcessorCloneEnter.DescriptorSeparate s)
    (slots : (ProcessorRun.image ProcessorSlots.bs).In (base+992) s.mem) (room : ProcessorCloneReserve.Room s)
    (lo : 1 ≤ (s.reg 2).toNat) (hi : (s.reg 2).toNat ≤ 16)
    (copyStack : StackSeparate s) (source : SourceSeparate s)
    (codeRoom : base.toNat+1169+14 ≤ 2^21)
    (readRoom : (s.reg 7).toNat+24 ≤ 2^22)
    (stackRoom : 2^21+160 ≤ (s.reg 4).toNat ∧ (s.reg 4).toNat+8 ≤ 2^22)
    (limit : (s.reg 15).toNat ≤ (s.reg 4).toNat-152)
    (sourceRoom : (s.reg 6).toNat+length s ≤ 2^22)
    (writeRoom : 2^21 ≤ (destination s).toNat ∧ (destination s).toNat+length s ≤ 2^22)
    (flags : ∀ l ∈ [Loc.cf,Loc.zf,Loc.sf,Loc.of], (s.reg l).toNat < 2)
    (mxcsr : (s.reg Loc.mxcsr).toNat < 2^16) :
    ∃ T σ τ out es, SailX86.Rel T s σ ∧ SailX86.Pages T (img base s) base ∧
      SailX86.Goes T Observer.standard (img base s) base s.mem (Footprint s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  apply hosted_execution base s ?_ codeRoom readRoom stackRoom limit (Or.inr sourceRoom) (Or.inr writeRoom) flags mxcsr
  intro stack code slotsCode copyCode u
  obtain ⟨n,_,out,es,ran,_,answer,safe⟩ := ProcessorCloneWithin.result base s u loaded pc stack descriptor code
    slots slotsCode room lo hi copyCode copyStack source
  exact ⟨n,out,es,ran,answer,safe⟩

#print axioms result
#print axioms hosted
end SailCloneWithin
