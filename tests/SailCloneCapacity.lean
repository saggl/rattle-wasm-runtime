-- SPDX-License-Identifier: Apache-2.0
import SailReturn
import ProcessorCloneCapacity
import SailCloneWithin
noncomputable section
namespace SailCloneCapacity
open Isa Isa.Core ProcessorCloneWithin
open ProcessorCloneEnter (addresses)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
attribute [local irreducible] Mem.word Mem.write Mem.bytes

open SailCloneWithin (img)
open ProcessorCloneWide (CopySeparate)

theorem result (base : W) (s : State) (T : SailX86.Setup) (σ : SailX86.St)
    (loaded : (ProcessorRun.image ProcessorCopy.bs).In base s.mem) (pc : s.rip = base)
    (stack : ProcessorCloneEnter.StackRoom s) (descriptor : ProcessorCloneEnter.DescriptorSeparate s)
    (code : ProcessorCloneEnter.Separate base s)
    (slots : (ProcessorRun.image ProcessorSlots.bs).In (base+992) s.mem)
    (slotsCode : ProcessorCloneReserve.Separate base s) (room : ProcessorCloneReserve.Room s)
    (fits : (s.reg 2).toNat < 2^61)
    (copyCode : CodeSeparate base s) (copyStack : StackSeparate s) (source : SourceSeparate s) (apart : 16 < (s.reg 2).toNat → CopySeparate s)
    (relation : SailX86.Rel T s σ) (pages : SailX86.Pages T (img base s) base)
    (features : ∀ a, (a-base).toNat < 1169 → SailX86.Has σ s.mem a)
    (readable : ∀ a ∈ reads s, ∀ j < 8, T.can (·.r) (a+BitVec.ofNat 64 j))
    (writable : ∀ a ∈ addresses s, ∀ j < 8, T.can (·.w) (a+BitVec.ofNat 64 j))
    (copyReads : ∀ j < length s, T.can (·.r) (s.reg 6+BitVec.ofNat 64 j))
    (copyWrites : ∀ j < length s, T.can (·.w) (destination s+BitVec.ofNat 64 j)) :
    ∃ τ out es, SailX86.Goes T Observer.standard (img base s) base s.mem (Footprint s) s σ es out τ ∧
      SailX86.Rel T out τ ∧ Outcome base s out := by
  have executes : SailCloneWithin.Execution base s := by
    intro u
    obtain ⟨n,_,out,es,ran,_,answer,safe⟩ := ProcessorCloneCapacity.result base s u loaded pc stack descriptor code
      slots slotsCode room fits copyCode copyStack source apart
    exact ⟨n,out,es,ran,answer,safe⟩
  exact SailCloneWithin.transfer base s T σ executes relation pages features readable writable copyReads copyWrites

theorem hosted (base : W) (s : State)
    (loaded : (ProcessorRun.image ProcessorCopy.bs).In base s.mem) (pc : s.rip = base)
    (descriptor : ProcessorCloneEnter.DescriptorSeparate s)
    (slots : (ProcessorRun.image ProcessorSlots.bs).In (base+992) s.mem) (room : ProcessorCloneReserve.Room s)
    (copyStack : StackSeparate s) (source : SourceSeparate s) (apart : 16 < (s.reg 2).toNat → CopySeparate s)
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
  have fits : (s.reg 2).toNat < 2^61 := by
    rcases sourceRoom with empty | bound <;> unfold length at * <;> omega
  apply SailCloneWithin.hosted_execution base s ?_ codeRoom readRoom stackRoom limit sourceRoom writeRoom flags mxcsr
  intro stack code slotsCode copyCode u
  obtain ⟨n,_,out,es,ran,_,answer,safe⟩ := ProcessorCloneCapacity.result base s u loaded pc stack descriptor code
    slots slotsCode room fits copyCode copyStack source apart
  exact ⟨n,out,es,ran,answer,safe⟩

#print axioms result
#print axioms hosted
end SailCloneCapacity
