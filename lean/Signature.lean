-- SPDX-License-Identifier: Apache-2.0
import IndirectCode
import Compare

namespace Signature
open Compare (Bytes word)

-- VPCMPEQB produces a byte of ones on equality. After AND of the
-- four 32-byte vectors and their high and low halves, sign bit i
-- requires equality at i, i+16, ..., i+112. A single XMM load uses
-- the same mask with just one group.
private def movemask (bit : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => (bit n).toNat * 2^n + movemask bit n

private theorem mask (bit : Nat → Bool) (n : Nat) :
    movemask bit n < 2^n ∧
    (movemask bit n = 2^n-1 ↔ ∀ i < n, bit i = true) := by
  induction n with
  | zero => simp [movemask]
  | succ n ih =>
    have positive : 0 < 2^n := Nat.pow_pos (by decide)
    rw [movemask, Nat.pow_succ]
    have split : (∀ i < n+1, bit i = true) ↔ bit n = true ∧ ∀ i < n, bit i = true := by
      exact ⟨fun h => ⟨h n (by omega),fun i hi => h i (by omega)⟩,
        fun ⟨last,h⟩ i hi => if eq : i = n then eq.symm ▸ last else h i (by omega)⟩
    rw [split,← ih.2]
    cases bit n <;> simp <;> omega

variable (xs ys : Bytes)

private def lanes (p groups : Nat) :=
  movemask (fun i => (List.range groups).all fun j => xs[p+(16*j+i)]? == ys[p+(16*j+i)]?) 16

private theorem full (p groups : Nat) :
    lanes xs ys p groups = 65535 ↔ ∀ i < 16*groups, xs[p+i]? = ys[p+i]? := by
  unfold lanes
  rw [show (65535:Nat) = 2^16-1 by decide, (mask _ _).2]
  simp only [List.all_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · intro h i hi
    have eq := h (i%16) (by omega) (i/16) (by omega)
    rw [Nat.div_add_mod] at eq
    exact eq
  · exact fun h i hi j hj => h (16*j+i) (by omega)

-- The 1, 4 and 8 byte scalar tests are little-endian loads.
-- Unrolled groups of byte tests have the same equality condition.
private def test (p w : Nat) :=
  if w = 128 then decide (lanes xs ys p 8 = 65535)
  else if w = 16 then decide (lanes xs ys p 1 = 65535)
  else decide (word ((xs.drop p).take w) = word ((ys.drop p).take w))

private theorem tested (len : xs.length = ys.length) (p w : Nat) :
    test xs ys p w = true ↔ ∀ i < w, xs[p+i]? = ys[p+i]? := by
  unfold test
  split
  · next eq => subst w; rw [decide_eq_true_eq]; exact full xs ys p 8
  split
  · next eq => subst w; rw [decide_eq_true_eq]; exact full xs ys p 1
  rw [decide_eq_true_eq, Compare.sameWord _ _ (by simp [len])]
  constructor
  · intro eq i hi
    have := congrArg (fun z => z[i]?) eq
    simpa [List.getElem?_take,hi] using this
  · intro eq
    apply List.ext_getElem?
    intro i
    by_cases h : i < w
    · simp [List.getElem?_take,h,eq i h]
    · simp [List.getElem?_take,h]

-- RCX advances by one word. CMOVAE clamps the final load to
-- length - width. For the byte loop, length is the trip count.
private def short (n w : Nat) :=
  (List.range ((n-1)/w+1)).all fun i => test xs ys (min (w*i) (n-w)) w

private theorem covers (n w j : Nat) (size : w = 1 ∨ w = 4 ∨ w = 8)
    (room : w ≤ n) (inside : j < n) :
    j/w < (n-1)/w+1 ∧
    let pos := min (w*(j/w)) (n-w)
    pos ≤ j ∧ j < pos+w := by
  rcases size with rfl|rfl|rfl <;> dsimp <;> omega

private theorem small (len : xs.length = ys.length) (w : Nat)
    (size : w = 1 ∨ w = 4 ∨ w = 8) (room : w ≤ xs.length) :
    short xs ys xs.length w = true ↔ xs = ys := by
  simp only [short,List.all_eq_true,List.mem_range,tested xs ys len]
  constructor
  · intro h
    apply List.ext_getElem len
    intro j inx iny
    obtain ⟨loop,lo,hi⟩ := covers xs.length w j size room inx
    let p := min (w*(j/w)) (xs.length-w)
    have eq := h (j/w) loop (j-p) (by unfold p; omega)
    rw [Nat.add_sub_of_le lo,List.getElem?_eq_getElem inx,List.getElem?_eq_getElem iny] at eq
    exact Option.some.inj eq
  · rintro rfl; simp

-- are_equal receives equal lengths of at least 256. A mismatch in
-- its first four byte checks restarts at zero in the scalar tail.
-- The main loop processes XMM windows until both the cursor and
-- remaining length permit four YMM loads. RAX advances to the end
-- of the window, including when CMOVB backs up the final XMM load.
private def width (fast : Bool) (n pos : Nat) :=
  if fast && decide (8 ≤ n-pos) then
    if 128 ≤ pos ∧ 128 ≤ n-pos then 128 else 16
  else if pos < n-4 then 4 else 1

private def scan (fast : Bool) (n : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, pos =>
    if pos ≥ n then true else
    let w := width fast n pos
    let p := min pos (n-w)
    test xs ys p w && scan fast n fuel (p+w)

private theorem bounds (fast : Bool) (n pos : Nat) (large : 256 ≤ n) (lt : pos < n) :
    let w := width fast n pos
    let p := min pos (n-w)
    p ≤ pos ∧ pos < p+w ∧ p+w ≤ n := by
  unfold width
  split <;> split <;> dsimp <;> omega

private theorem scanned (len : xs.length = ys.length) (large : 256 ≤ xs.length)
    (fast : Bool) (fuel pos : Nat) (enough : xs.length-pos < fuel)
    (prior : ∀ i < pos, xs[i]? = ys[i]?) :
    scan xs ys fast xs.length fuel pos = true ↔ xs = ys := by
  induction fuel generalizing pos with
  | zero => omega
  | succ fuel ih =>
    rw [scan]
    split
    · next done =>
      refine ⟨fun _ => List.ext_getElem? fun i => ?_,fun _ => rfl⟩
      by_cases inside : i < pos
      · exact prior i inside
      · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
    next more =>
      let w := width fast xs.length pos
      let p := min pos (xs.length-w)
      obtain ⟨lo,adv,_⟩ := bounds fast xs.length pos large (by omega)
      rw [Bool.and_eq_true,tested xs ys len]
      by_cases hit : ∀ i < w, xs[p+i]? = ys[p+i]?
      · rw [and_iff_right hit,ih (p+w) (by unfold p w; omega)]
        intro i hi
        by_cases before : i < pos
        · exact prior i before
        have eq := hit (i-p) (by omega)
        rw [Nat.add_sub_of_le (show p ≤ i by unfold p w; omega)] at eq
        exact eq
      · exact ⟨fun h => False.elim (hit h.1),fun eq => False.elim (hit (by simp [eq]))⟩

private def compare :=
  let n := xs.length
  if n ≥ 256 then scan xs ys (test xs ys 0 4) n (n+1) 0
  else if 8 ≤ n then short xs ys n 8
  else if 4 ≤ n then short xs ys n 4
  else if n = 0 then true else short xs ys n 1

private theorem compared (len : xs.length = ys.length) :
    compare xs ys = true ↔ xs = ys := by
  simp only [compare]
  split
  · exact scanned xs ys len (by omega) _ _ _ (by omega) (by simp)
  split
  · exact small xs ys len _ (by decide) (by omega)
  split
  · exact small xs ys len _ (by decide) (by omega)
  split
  · rw [List.eq_nil_of_length_eq_zero (show xs.length = 0 by omega),
        List.eq_nil_of_length_eq_zero (show ys.length = 0 by omega)]
    simp
  · exact small xs ys len _ (by decide) (by omega)

-- The equality call takes two slice descriptors, abstracting the
-- stack copy of the expected one. The long path makes one more
-- call after reserving an eight-byte alignment slot.
def run (mem : Constant.Memory) (limit sp p n q k : Nat) : Option Bool := do
  guard (IndirectCode.checked ∧ limit+8 ≤ sp ∧ sp < 2^63)
  if n ≠ k then return false
  guard (n < 256 ∨ limit+24 ≤ sp)
  guard (p+n < 2^64 ∧ q+k < 2^64)
  return compare (← Constant.readBytes mem p n) (← Constant.readBytes mem q k)

theorem result (mem : Constant.Memory) (limit sp p q : Nat) (a b : List Nat)
    (left : Compare.bytes mem p a) (right : Compare.bytes mem q b)
    (room : limit+24 ≤ sp) (user : sp < 2^63) :
    run mem limit sp p a.length q b.length = some (a == b) := by
  simp only [run,guard,IndirectCode.matched,show limit+8 ≤ sp by omega,user,room,
    left.1,right.1,and_self,or_true,if_true,pure_bind]
  by_cases len : a.length = b.length
  · obtain ⟨_,x,hx,rfl⟩ := left
    obtain ⟨_,y,hy,rfl⟩ := right
    simp only [List.length_map] at len ⊢
    simp only [if_neg (show ¬ x.length ≠ y.length from fun h => h len),Constant.readable _ _ _ hx,Constant.readable _ _ _ hy,
      Option.bind_eq_bind,Option.some_bind]
    apply congrArg some
    apply Bool.eq_iff_iff.mpr
    rw [compared x y len,beq_iff_eq,Compare.mapped]
  · have ne : a ≠ b := fun h => len (congrArg List.length h)
    simp [len,ne]

end Signature
