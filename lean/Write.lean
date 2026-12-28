-- SPDX-License-Identifier: Apache-2.0
import Load
import Constant

namespace Write
open Load (get_or)
open Integer (ltb)
open List (length take replicate set)

abbrev Pages := List (List Nat)

-- Begin AnTT equations
def pad (xs : List α) (n : Nat) (d : α) : List α := cond (ltb (length xs) n) (take n xs ++ replicate (n - length xs) d) xs

def put (pages : Pages) (addr byte : Nat) : Pages :=
    let i := addr / 65536
    let table := pad pages (i + 1) []
    let page := pad (get_or table i []) 65536 0
    set table i (set page (addr % 65536) byte)

def write_bytes : Pages → Nat → List Nat → Pages
  | pages, _, [] => pages
  | pages, addr, (byte :: rest) => cond (ltb addr (2 ^ 32))
    (write_bytes (put pages addr byte) (addr + 1) rest) pages

def commit : Pages → List (Nat × List Nat) → Pages
  | pages, [] => pages
  | pages, (item :: rest) => commit (write_bytes pages item.1 item.2) rest
-- End AnTT equations

-- A vector resize preserves existing entries. Only newly allocated
-- slots receive the default. The page copy replaces one contiguous range.
private theorem padded (xs : List α) (n : Nat) (d : α) : n ≤ (pad xs n d).length := by
  simp only [pad, ltb, cond_eq_if, decide_eq_true_eq]
  split
  · simp only [List.length_take, List.length_append, List.length_replicate]; omega
  · omega

private theorem full (xs : List α) (d : α) (h : n ≤ xs.length) : pad xs n d = xs := by
  simp [pad, ltb, Nat.not_lt.mpr h]

private def copy (page : List Nat) (offset : Nat) (data : List Nat) :=
  page.take offset ++ data ++ page.drop (offset + data.length)

private theorem copy_cons (page : List Nat) (offset b : Nat) (bs : List Nat)
    (inside : offset < page.length) :
    copy (page.set offset b) (offset+1) bs = copy page offset (b::bs) := by
  have before : (page.set offset b).take (offset+1) = page.take offset ++ [b] := by
    rw [List.set_eq_take_append_cons_drop, if_pos inside, List.take_append_eq_append_take,
      List.length_take, Nat.min_eq_left (Nat.le_of_lt inside), List.take_take, Nat.min_eq_right (by omega)]
    simp [show offset+1-offset = 1 by omega]
  unfold copy
  rw [before, List.drop_set_of_lt _ _ (by omega), List.length_cons,
    show offset+1+bs.length = offset+(bs.length+1) by omega]
  simp

-- With the page allocated, subsequent writes in the same page do
-- not resize either vector. The address after the last byte may be 2^32.
private theorem same_page (table : Pages) (i : Nat) (slot : i < table.length)
    (index : i < 65536) (page data : List Nat) (offset : Nat)
    (size : 65536 ≤ page.length) (fits : offset + data.length ≤ 65536) :
    write_bytes (table.set i page) (i * 65536 + offset) data =
      table.set i (copy page offset data) := by
  induction data generalizing page offset with
  | nil => simp [write_bytes, copy]
  | cons b bs ih =>
    simp only [List.length_cons] at fits
    have region : i*65536 + offset < 2^32 := by omega
    have pos : (i*65536+offset) / 65536 = i := by omega
    have off : (i*65536+offset) % 65536 = offset := by omega
    rw [write_bytes, show ltb (i*65536 + offset) (2^32) = true by simp [ltb, region]]
    simp only [cond_true, put, pos, off,
      full (table.set i page) [] (show i + 1 ≤ (table.set i page).length by simp; omega),
      get_or, List.getElem?_set_self slot, Option.getD_some, full page 0 size, List.set_set]
    rw [Nat.add_assoc, ih _ _ (by simp; exact size) (by omega), copy_cons _ _ _ _ (by omega)]

private theorem chunk (pages : Pages) (addr b : Nat) (bs : List Nat)
    (address : addr < 2^32) (fits : addr % 65536 + (b::bs).length ≤ 65536) :
    let i := addr / 65536
    let table := pad pages (i+1) []
    let page := pad (get_or table i []) 65536 0
    write_bytes pages addr (b::bs) = table.set i (copy page (addr % 65536) (b::bs)) := by
  intro i table page
  have size : 65536 ≤ page.length := padded _ _ _
  have slot : i < table.length := padded _ _ _
  simp only [List.length_cons] at fits
  have eq : addr + 1 = i*65536 + (addr%65536 + 1) := by unfold i; omega
  rw [write_bytes, show ltb addr (2^32) = true by simp [ltb, address], cond_true, eq]
  change write_bytes (table.set i (page.set (addr%65536) b)) _ _ = _
  rw [same_page table i slot (by unfold i; omega) _ _ _ (by simp; exact size) (by omega),
    copy_cons _ _ _ _ (by omega)]


-- wasm::memory::put. The two specializations of Vec::resize have
-- the same symbol name. Their arguments and targets differ.
def slotsOffset : Int := -126688
def bytesOffset : Int := -124560
def copyOffset : Nat := 110528
def putCode : List Nat :=
  [0x48, 0x83, 0xec, 0x58, 0x4c, 0x39, 0xfc, 0x0f, 0x8c, 0x73, 0x10, 0x01,
   0x00, 0x8b, 0xf6, 0x44, 0x8b, 0xc6, 0x41, 0xc1, 0xe8, 0x10, 0x4c, 0x8b,
   0x4f, 0x10, 0x4d, 0x3b, 0xc1, 0x72, 0x5c, 0x4d, 0x8d, 0x48, 0x01, 0x48,
   0xc7, 0x44, 0x24, 0x40, 0x10, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x44, 0x24,
   0x48, 0x00, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x44, 0x24, 0x50, 0x00, 0x00,
   0x00, 0x00, 0x48, 0x89, 0x3c, 0x24, 0x48, 0x89, 0x54, 0x24, 0x08, 0x48,
   0x89, 0x4c, 0x24, 0x10, 0x48, 0x89, 0x74, 0x24, 0x18, 0x4c, 0x89, 0x44,
   0x24, 0x20, 0x49, 0x8b, 0xf1, 0x48, 0x8d, 0x54, 0x24, 0x40, 0xe8, 0xbd,
   0x10, 0xfe, 0xff, 0x48, 0x8b, 0x3c, 0x24, 0x48, 0x8b, 0x54, 0x24, 0x08,
   0x48, 0x8b, 0x4c, 0x24, 0x10, 0x48, 0x8b, 0x74, 0x24, 0x18, 0x4c, 0x8b,
   0x44, 0x24, 0x20, 0x48, 0x8b, 0x3f, 0x4f, 0x8d, 0x04, 0x40, 0x4e, 0x8d,
   0x0c, 0xc7, 0x4e, 0x8b, 0x54, 0xc7, 0x10, 0x49, 0x81, 0xfa, 0x00, 0x00,
   0x01, 0x00, 0x73, 0x41, 0x48, 0x89, 0x54, 0x24, 0x08, 0x48, 0x89, 0x4c,
   0x24, 0x10, 0x48, 0x89, 0x74, 0x24, 0x18, 0x48, 0x89, 0x7c, 0x24, 0x28,
   0x4c, 0x89, 0x44, 0x24, 0x30, 0x49, 0x8b, 0xf9, 0xbe, 0x00, 0x00, 0x01,
   0x00, 0x33, 0xd2, 0xe8, 0xb4, 0x18, 0xfe, 0xff, 0x48, 0x8b, 0x54, 0x24,
   0x08, 0x48, 0x8b, 0x4c, 0x24, 0x10, 0x48, 0x8b, 0x74, 0x24, 0x18, 0x48,
   0x8b, 0x7c, 0x24, 0x28, 0x4c, 0x8b, 0x44, 0x24, 0x30, 0x81, 0xe6, 0xff,
   0xff, 0x00, 0x00, 0x4a, 0x8b, 0x3c, 0xc7, 0x4c, 0x8d, 0x04, 0x0e, 0x48,
   0x8d, 0x3c, 0x37, 0x4c, 0x2b, 0xc6, 0x48, 0x85, 0xc9, 0x76, 0x0b, 0x48,
   0x8b, 0xf2, 0x49, 0x8b, 0xd0, 0xe8, 0xc6, 0xae, 0x01, 0x00, 0x48, 0x83,
   0xc4, 0x58, 0xc3]

private inductive Part where
  | start (shift ready grow : Nat)
  | slots (target : Int) (next : Nat)
  | page (capacity enough short : Nat)
  | bytes (target : Int) (size next : Nat)
  | offset (mask empty next : Nat)
  | transfer (target next : Nat)
  | leave
  deriving DecidableEq

private def forward {α : Type} (next d : Nat) (k : Nat → α) :=
  if d < 128 then some (k (next+d)) else none

private def part (bs : List Nat) (pc : Nat) : Option Part :=
  match pc with
  -- SUB RSP,88; guard; MOV ESI,ESI; SHR R8D,k; CMP R8,[RDI+16]; JB.
  | 0 => do
    let k ← bs[pc+21]?
    let d ← bs[pc+30]?
    guard ((bs.drop pc).take 31 == [0x48, 0x83, 0xec, 0x58, 0x4c, 0x39, 0xfc, 0x0f, 0x8c,
      0x73, 0x10, 1, 0, 0x8b, 0xf6, 0x44, 0x8b, 0xc6, 0x41, 0xc1, 0xe8, k, 0x4c, 0x8b, 0x4f,
      0x10, 0x4d, 0x3b, 0xc1, 0x72, d])
    forward (pc+31) d fun t => .start (k % 32) t (pc+31)
  -- Resize to R8+1 with [16,0,0]. Spill and restore RDI,RDX,RCX,RSI,R8.
  | 31 => do
    let lo ← bs[pc+64]?
    let hi ← bs[pc+65]?
    guard ((bs.drop pc).take 92 == [0x4d, 0x8d, 0x48, 1, 0x48, 0xc7, 0x44, 0x24, 0x40, 0x10,
      0, 0, 0, 0x48, 0xc7, 0x44, 0x24, 0x48, 0, 0, 0, 0, 0x48, 0xc7, 0x44, 0x24, 0x50, 0,
      0, 0, 0, 0x48, 0x89, 0x3c, 0x24, 0x48, 0x89, 0x54, 0x24, 8, 0x48, 0x89, 0x4c, 0x24,
      0x10, 0x48, 0x89, 0x74, 0x24, 0x18, 0x4c, 0x89, 0x44, 0x24, 0x20, 0x49, 0x8b, 0xf1,
      0x48, 0x8d, 0x54, 0x24, 0x40, 0xe8, lo, hi, 0xfe, 0xff, 0x48, 0x8b, 0x3c, 0x24, 0x48,
      0x8b, 0x54, 0x24, 8, 0x48, 0x8b, 0x4c, 0x24, 0x10, 0x48, 0x8b, 0x74, 0x24, 0x18, 0x4c,
      0x8b, 0x44, 0x24, 0x20])
    some (.slots ((pc:Int)+68+lo+256*hi-131072) (pc+92))
  -- R9 = [RDI]+8*(R8+2*R8). Compare [R9+16] to the page size; JAE.
  | 123 => do
    let k ← bs[pc+21]?
    let d ← bs[pc+24]?
    guard ((bs.drop pc).take 25 == [0x48, 0x8b, 0x3f, 0x4f, 0x8d, 4, 0x40, 0x4e, 0x8d, 0x0c,
      0xc7, 0x4e, 0x8b, 0x54, 0xc7, 0x10, 0x49, 0x81, 0xfa, 0, 0, k, 0, 0x73, d])
    forward (pc+25) d fun t => .page (k*65536) t (pc+25)
  -- Resize R9 with zero. Spill and restore RDX,RCX,RSI,RDI,R8.
  | 148 => do
    let k ← bs[pc+31]?
    let lo ← bs[pc+36]?
    let hi ← bs[pc+37]?
    guard ((bs.drop pc).take 65 == [0x48, 0x89, 0x54, 0x24, 8, 0x48, 0x89, 0x4c, 0x24, 0x10,
      0x48, 0x89, 0x74, 0x24, 0x18, 0x48, 0x89, 0x7c, 0x24, 0x28, 0x4c, 0x89, 0x44, 0x24,
      0x30, 0x49, 0x8b, 0xf9, 0xbe, 0, 0, k, 0, 0x33, 0xd2, 0xe8, lo, hi, 0xfe, 0xff, 0x48,
      0x8b, 0x54, 0x24, 8, 0x48, 0x8b, 0x4c, 0x24, 0x10, 0x48, 0x8b, 0x74, 0x24, 0x18, 0x48,
      0x8b, 0x7c, 0x24, 0x28, 0x4c, 0x8b, 0x44, 0x24, 0x30])
    some (.bytes ((pc:Int)+40+lo+256*hi-131072) (k*65536) (pc+65))
  -- Mask ESI; add offset to page pointer; R8 = (RSI+RCX)-RSI; TEST RCX; JBE.
  | 213 => do
    let lo ← bs[pc+2]?
    let hi ← bs[pc+3]?
    let d ← bs[pc+25]?
    guard ((bs.drop pc).take 26 == [0x81, 0xe6, lo, hi, 0, 0, 0x4a, 0x8b, 0x3c, 0xc7, 0x4c,
      0x8d, 4, 0x0e, 0x48, 0x8d, 0x3c, 0x37, 0x4c, 0x2b, 0xc6, 0x48, 0x85, 0xc9, 0x76, d])
    forward (pc+26) d fun t => .offset (lo+hi*256) t (pc+26)
  -- RSI = RDX; RDX = R8; CALL rattle_copy.
  | 239 => do
    let lo ← bs[pc+7]?
    let hi ← bs[pc+8]?
    guard ((bs.drop pc).take 11 == [0x48, 0x8b, 0xf2, 0x49, 0x8b, 0xd0, 0xe8, lo, hi, 1, 0])
    some (.transfer (pc+11+lo+256*hi+65536) (pc+11))
  -- ADD RSP,88; RET.
  | 250 => do
    guard ((bs.drop pc).take 5 == [0x48, 0x83, 0xc4, 0x58, 0xc3])
    some .leave
  | _ => none

set_option maxRecDepth 4096
private theorem start : part putCode 0 = some (.start 16 123 31) := by decide
private theorem slots : part putCode 31 = some (.slots slotsOffset 123) := by decide
private theorem page : part putCode 123 = some (.page 65536 213 148) := by decide
private theorem bytes : part putCode 148 = some (.bytes bytesOffset 65536 213) := by decide
private theorem offset : part putCode 213 = some (.offset 65535 250 239) := by decide
private theorem transfer : part putCode 239 = some (.transfer copyOffset 250) := by decide
private theorem leave : part putCode 250 = some .leave := by decide

-- Abstract typed vectors, disjoint from the source bytes and stack.
-- Both library calls must return with the saved spills intact.
private def resize (xs : List α) (n : Nat) (d : α) := xs ++ replicate (n-xs.length) d

private theorem resize_eq (xs : List α) (n : Nat) (d : α) (short : xs.length < n) :
    resize xs n d = pad xs n d := by
  simp [resize, pad, ltb, short, List.take_of_length_le (Nat.le_of_lt short)]

private def slotAt (bs : List Nat) (pages : Pages) (esi : Nat) :
    Option (Nat × Pages × Nat) := do
  let some (.start k ready grow) := part bs 0 | none
  let i := (esi % 2^32) >>> k
  if i < pages.length then return (i, pages, ready)
  let some (.slots target pc) := part bs grow | none
  guard (target = slotsOffset)
  return (i, resize pages (i+1) [], pc)

private def pageAt (bs : List Nat) (pc : Nat) (xs : List Nat) :
    Option (List Nat × Nat) := do
  let some (.page n ready grow) := part bs pc | none
  if xs.length ≥ n then return (xs, ready)
  let some (.bytes target size next) := part bs grow | none
  guard (target = bytesOffset)
  return (resize xs size 0, next)

private theorem table_ready (ps : Pages) (addr : Nat) (bounds : addr < 2^32) :
    slotAt putCode ps addr = some (addr / 65536, pad ps (addr / 65536 + 1) [], 123) := by
  have shift : addr >>> 16 = addr / 65536 := Nat.shiftRight_eq_div_pow addr 16
  by_cases h : addr / 65536 < ps.length
  · simp [slotAt, start, Nat.mod_eq_of_lt bounds, shift, h, full ps [] (show addr/65536+1 ≤ ps.length from h)]
  · simp [slotAt, start, Nat.mod_eq_of_lt bounds, shift, h, slots, guard, resize_eq ps _ []
      (show ps.length < addr/65536+1 by omega)]

private theorem page_ready (xs : List Nat) :
    pageAt putCode 123 xs = some (pad xs 65536 0, 213) := by
  by_cases h : 65536 ≤ xs.length
  · simp [pageAt, page, h, full xs 0 h]
  · simp [pageAt, page, h, bytes, guard, resize_eq xs 65536 0 (by omega)]

private def read (mem : Constant.Memory) (ptr : Nat) : Nat → Option (List Nat)
  | 0 => some []
  | n+1 => do
    let x ← mem ptr
    let xs ← read mem (ptr+1) n
    return x.toNat :: xs

private theorem readable (mem : Constant.Memory) (ptr : Nat) (xs : List (BitVec 8))
    (ok : Constant.slice mem ptr xs) :
    read mem ptr xs.length = some (xs.map BitVec.toNat) := by
  induction xs generalizing ptr with
  | nil => rfl
  | cons x xs ih => simp [read, ok.1, ih _ ok.2]

private def moveBytes (bs : List Nat) (next : Nat) (mem : Constant.Memory)
    (addr ptr len : Nat) (dest : List Nat) : Option (List Nat) := do
  let some (.offset mask empty move) := part bs next | none
  let off := (addr % 2^32) &&& mask
  let (page, ret) ← if len = 0 then pure (dest, empty) else do
    let some (.transfer target ret) := part bs move | none
    guard (target = copyOffset)
    let count := ((off+len) % 2^64 + 2^64 - off) % 2^64
    guard (off + count ≤ dest.length ∧ ptr + count < 2^64)
    let data ← read mem ptr count
    pure (copy dest off data, ret)
  let some .leave := part bs ret | none
  return page

private theorem moved (mem : Constant.Memory) (addr ptr : Nat) (dest : List Nat)
    (data : List (BitVec 8)) (source : Constant.slice mem ptr data)
    (address : addr < 2^32) (positive : 0 < data.length)
    (enough : addr % 65536 + data.length ≤ dest.length) (valid : ptr + data.length < 2^64) :
    moveBytes putCode 213 mem addr ptr data.length dest =
      some (copy dest (addr%65536) (data.map BitVec.toNat)) := by
  have mask : addr &&& 65535 = addr % 65536 := Nat.and_pow_two_sub_one_eq_mod addr 16
  have count : ((addr % 65536 + data.length) % 2^64 + 2^64 - addr % 65536) % 2^64 = data.length := by omega
  simp [moveBytes, offset, Nat.mod_eq_of_lt address, mask, Nat.ne_of_gt positive,
    transfer, guard, count, enough, valid, readable mem ptr data source, leave]

private def putRun (bs : List Nat) (mem : Constant.Memory) (pages : Pages)
    (addr ptr len : Nat) : Option Pages := do
  let (i, table, pc) ← slotAt bs pages addr
  let xs ← table[i]?
  let (dest, next) ← pageAt bs pc xs
  let page ← moveBytes bs next mem addr ptr len dest
  return table.set i page

theorem put_result (mem : Constant.Memory) (pages : Pages) (addr ptr : Nat)
    (data : List (BitVec 8)) (source : Constant.slice mem ptr data)
    (address : addr < 2^32) (positive : 0 < data.length)
    (fits : addr % 65536 + data.length ≤ 65536) (valid : ptr + data.length < 2^64) :
    putRun putCode mem pages addr ptr data.length = some (write_bytes pages addr (data.map BitVec.toNat)) := by
  let i := addr / 65536
  let table := pad pages (i+1) []
  have slot : i < table.length := padded _ _ _
  have hit : table[i]? = some (get_or table i []) := by
    simp [get_or, List.getElem?_eq_getElem slot]
  have enough := Nat.le_trans fits (padded (get_or table i []) 65536 0)
  have bulk : write_bytes pages addr (data.map BitVec.toNat) =
      table.set i (copy (pad (get_or table i []) 65536 0) (addr%65536) (data.map BitVec.toNat)) := by
    cases data with
    | nil => contradiction
    | cons b bs => exact chunk pages addr _ _ address (by simpa using fits)
  unfold table i at hit enough bulk
  simp only [putRun, table_ready pages addr address, Option.bind_eq_bind, Option.some_bind, hit,
    page_ready, moved mem addr ptr _ data source address positive enough valid, bulk]
  rfl

-- wasm::memory::write. R12 is the 64-bit position, RDX the source,
-- RBP the remaining length and RBX the size of the next copy.
def putOffset : Nat := 208
def code : List Nat :=
  [0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x48, 0x83, 0xec, 0x18, 0x4c, 0x39,
   0xfc, 0x0f, 0x8c, 0x3d, 0x11, 0x01, 0x00, 0x4c, 0x8b, 0x07, 0x4c, 0x8b,
   0x4f, 0x08, 0x48, 0x8b, 0x7f, 0x10, 0x44, 0x8b, 0xe6, 0x4c, 0x89, 0x04,
   0x24, 0x4c, 0x89, 0x4c, 0x24, 0x08, 0x48, 0x89, 0x7c, 0x24, 0x10, 0x4c,
   0x8b, 0xea, 0x48, 0x8b, 0xe9, 0x49, 0x8b, 0xd5, 0x48, 0x85, 0xed, 0x74,
   0x70, 0x49, 0xbb, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x4d,
   0x3b, 0xe3, 0x72, 0x22, 0x48, 0x8b, 0x3c, 0x24, 0x48, 0x8b, 0x4c, 0x24,
   0x08, 0x48, 0x8b, 0x74, 0x24, 0x10, 0x48, 0x8b, 0xc7, 0x48, 0x8b, 0xd1,
   0x48, 0x8b, 0xce, 0x48, 0x83, 0xc4, 0x18, 0x41, 0x5d, 0x41, 0x5c, 0x5d,
   0x5b, 0xc3, 0x41, 0x8b, 0xcc, 0x81, 0xe1, 0xff, 0xff, 0x00, 0x00, 0xb8,
   0x00, 0x00, 0x01, 0x00, 0x48, 0x2b, 0xc1, 0x48, 0x8b, 0xc8, 0x48, 0x3b,
   0xe9, 0x48, 0x8b, 0xd9, 0x48, 0x0f, 0x42, 0xdd, 0x4c, 0x8d, 0x2c, 0x1a,
   0x48, 0x2b, 0xeb, 0x48, 0x8d, 0x3c, 0x24, 0x49, 0x8b, 0xf4, 0x48, 0x8b,
   0xcb, 0xe8, 0x2e, 0x00, 0x00, 0x00, 0x4c, 0x03, 0xe3, 0x49, 0x8b, 0xd5,
   0x48, 0x85, 0xed, 0x75, 0x90, 0x48, 0x8b, 0x3c, 0x24, 0x48, 0x8b, 0x54,
   0x24, 0x08, 0x48, 0x8b, 0x4c, 0x24, 0x10, 0x48, 0x8b, 0xc7, 0x48, 0x83,
   0xc4, 0x18, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]

private inductive Block where
  | start (empty more : Nat)
  | check (bound more stop : Nat)
  | call (mask size target ret : Nat)
  | next (more done : Nat)
  | leave
  deriving DecidableEq

private def back {α : Type} (next d : Nat) (k : Nat → α) :=
  if d ≥ 128 ∧ 256 ≤ next+d then some (k (next+d-256)) else none

private def fetch (bs : List Nat) (pc : Nat) : Option Block :=
  match pc with
  -- Save RBX,RBP,R12,R13 and the page vector; MOV R12D,ESI; TEST RBP; JE.
  | 0 => do
    let d ← bs[pc+60]?
    guard ((bs.drop pc).take 61 == [0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x48, 0x83, 0xec,
      0x18, 0x4c, 0x39, 0xfc, 0x0f, 0x8c, 0x3d, 0x11, 1, 0, 0x4c, 0x8b, 7, 0x4c, 0x8b, 0x4f,
      8, 0x48, 0x8b, 0x7f, 0x10, 0x44, 0x8b, 0xe6, 0x4c, 0x89, 4, 0x24, 0x4c, 0x89, 0x4c,
      0x24, 8, 0x48, 0x89, 0x7c, 0x24, 0x10, 0x4c, 0x8b, 0xea, 0x48, 0x8b, 0xe9, 0x49, 0x8b,
      0xd5, 0x48, 0x85, 0xed, 0x74, d])
    forward (pc+61) d fun t => .start t (pc+61)
  -- MOVABS R11,imm64; CMP R12,R11; JB.
  | 61 => do
    let k ← bs[pc+6]?
    let d ← bs[pc+14]?
    guard ((bs.drop pc).take 15 == [0x49, 0xbb, 0, 0, 0, 0, k, 0, 0, 0, 0x4d, 0x3b, 0xe3,
      0x72, d])
    forward (pc+15) d fun t => .check (k*2^32) t (pc+15)
  -- Return vector through RDI,RCX,RSI in RAX,RDX,RCX; restore and RET.
  | 76 => do
    guard ((bs.drop pc).take 34 == [0x48, 0x8b, 0x3c, 0x24, 0x48, 0x8b, 0x4c, 0x24, 8, 0x48,
      0x8b, 0x74, 0x24, 0x10, 0x48, 0x8b, 0xc7, 0x48, 0x8b, 0xd1, 0x48, 0x8b, 0xce, 0x48,
      0x83, 0xc4, 0x18, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3])
    some .leave
  -- Mask ECX, subtract from EAX's page size, CMOVB RBX,RBP. Advance R13, subtract RBX; CALL.
  | 110 => do
    let lo ← bs[pc+5]?
    let hi ← bs[pc+6]?
    let k ← bs[pc+12]?
    let d ← bs[pc+48]?
    guard ((bs.drop pc).take 52 == [0x41, 0x8b, 0xcc, 0x81, 0xe1, lo, hi, 0, 0, 0xb8, 0, 0,
      k, 0, 0x48, 0x2b, 0xc1, 0x48, 0x8b, 0xc8, 0x48, 0x3b, 0xe9, 0x48, 0x8b, 0xd9, 0x48,
      0x0f, 0x42, 0xdd, 0x4c, 0x8d, 0x2c, 0x1a, 0x48, 0x2b, 0xeb, 0x48, 0x8d, 0x3c, 0x24,
      0x49, 0x8b, 0xf4, 0x48, 0x8b, 0xcb, 0xe8, d, 0, 0, 0])
    some (.call (lo+256*hi) (k*65536) (pc+52+d) (pc+52))
  -- ADD R12,RBX; MOV RDX,R13; TEST RBP; JNE.
  | 162 => do
    let d ← bs[pc+10]?
    guard ((bs.drop pc).take 11 == [0x4c, 3, 0xe3, 0x49, 0x8b, 0xd5, 0x48, 0x85, 0xed, 0x75,
      d])
    back (pc+11) d fun t => .next t (pc+11)
  -- Return vector in RAX,RDX,RCX; restore and RET.
  | 173 => do
    guard ((bs.drop pc).take 28 == [0x48, 0x8b, 0x3c, 0x24, 0x48, 0x8b, 0x54, 0x24, 8, 0x48,
      0x8b, 0x4c, 0x24, 0x10, 0x48, 0x8b, 0xc7, 0x48, 0x83, 0xc4, 0x18, 0x41, 0x5d, 0x41,
      0x5c, 0x5d, 0x5b, 0xc3])
    some .leave
  | _ => none

private theorem entry : fetch code 0 = some (.start 173 61) := by decide
private theorem check : fetch code 61 = some (.check (2^32) 110 76) := by decide
private theorem stop : fetch code 76 = some .leave := by decide
private theorem call : fetch code 110 = some (.call 65535 65536 putOffset 162) := by decide
private theorem next : fetch code 162 = some (.next 61 173) := by decide
private theorem done : fetch code 173 = some .leave := by decide

-- Model only returning library calls. The page vector occupies the
-- three words at RSP. The two returns load them in the same order.
private def loop (bs putBs : List Nat) (mem : Constant.Memory) :
    Nat → Nat → Pages → Nat → Nat → Nat → Option Pages
  | 0, _, _, _, _, _ => none
  | fuel+1, pc, pages, pos, ptr, len => do
    match ← fetch bs pc with
    | .leave => return pages
    | .check bound more stop =>
      if pos ≥ bound then
        let some .leave := fetch bs stop | none
        return pages
      let some (.call mask size target ret) := fetch bs more | none
      guard (target = putOffset)
      let space := size - ((pos % 2^32) &&& mask)
      let n := if len < space then len else space
      let r13 := (ptr+n) % 2^64
      let rbp := len-n
      let updated ← putRun putBs mem pages pos ptr n
      let some (.next more done) := fetch bs ret | none
      loop bs putBs mem fuel (if rbp ≠ 0 then more else done) updated ((pos+n) % 2^64) r13 rbp
    | _ => none

def run (bs putBs : List Nat) (mem : Constant.Memory) (pages : Pages)
    (addr ptr len : Nat) : Option Pages := do
  let some (.start empty more) := fetch bs 0 | none
  loop bs putBs mem (len+1) (if len = 0 then empty else more) pages (addr % 2^32) ptr len

private theorem append (ps : Pages) (addr : Nat) (xs ys : List Nat)
    (fits : addr + xs.length ≤ 2^32) :
    write_bytes ps addr (xs ++ ys) = write_bytes (write_bytes ps addr xs) (addr+xs.length) ys := by
  induction xs generalizing ps addr with
  | nil => simp [write_bytes]
  | cons b xs ih =>
    simp only [List.length_cons] at fits
    have inside : ltb addr (2^32) = true := by simp [ltb]; omega
    simp only [List.cons_append, write_bytes, inside, cond_true, List.length_cons]
    rw [show addr+(xs.length+1) = addr+1+xs.length by omega]
    exact ih _ (addr+1) (by omega)

private theorem split_source (mem : Constant.Memory) (ptr n : Nat) (xs : List (BitVec 8))
    (ok : Constant.slice mem ptr xs) (fits : n ≤ xs.length) :
    Constant.slice mem ptr (xs.take n) ∧ Constant.slice mem (ptr+n) (xs.drop n) := by
  induction n generalizing ptr xs with
  | zero => exact ⟨trivial, ok⟩
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨a,b⟩ := ih (ptr+1) xs ok.2 (by simpa using fits)
      rw [show ptr+(n+1) = ptr+1+n by omega]
      exact ⟨⟨ok.1,a⟩,b⟩

private theorem copy_loop (mem : Constant.Memory) (fuel : Nat) (ps : Pages)
    (addr ptr : Nat) (xs : List (BitVec 8)) (source : Constant.slice mem ptr xs)
    (valid : ptr + xs.length < 2^64) (budget : xs.length < fuel) :
    loop code putCode mem fuel (if xs.length = 0 then 173 else 61) ps addr ptr xs.length =
      some (write_bytes ps addr (xs.map BitVec.toNat)) := by
  induction fuel generalizing ps addr ptr xs with
  | zero => omega
  | succ fuel ih =>
    by_cases empty : xs.length = 0
    · have eq : xs = [] := by simpa using empty
      subst xs
      simp [loop, done, write_bytes]
    rw [if_neg empty, loop]
    by_cases overflow : addr ≥ 2^32
    · have eq : write_bytes ps addr (xs.map BitVec.toNat) = ps := by
        cases xs <;> simp [write_bytes, ltb, Nat.not_lt.mpr overflow]
      simp [check, overflow, stop, eq]
    have address : addr < 2^32 := by omega
    let size := 65536 - addr % 65536
    let n := if xs.length < size then xs.length else size
    have pos : 0 < n := by unfold n size; split <;> omega
    have fits : n ≤ xs.length := by unfold n; split <;> omega
    have room : addr%65536 + n ≤ 65536 := by unfold n size; split <;> omega
    have bound : addr+n ≤ 2^32 := by omega
    have len : (xs.take n).length = n := by rw [List.length_take, Nat.min_eq_left fits]
    obtain ⟨front, rest⟩ := split_source mem ptr n xs source fits
    have move := put_result mem ps addr ptr (xs.take n) front address (by omega) (by omega) (by omega)
    rw [len] at move
    have after := ih (write_bytes ps addr ((xs.take n).map BitVec.toNat)) (addr+n) (ptr+n) (xs.drop n)
      rest (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
    rw [List.length_drop] at after
    have whole := append ps addr ((xs.take n).map BitVec.toNat) ((xs.drop n).map BitVec.toNat)
      (by rw [List.length_map, len]; exact bound)
    rw [← List.map_append, List.take_append_drop, List.length_map, len] at whole
    have mask : addr &&& 65535 = addr % 65536 := Nat.and_pow_two_sub_one_eq_mod addr 16
    simp only [check, Option.bind_eq_bind, Option.some_bind, overflow, if_false, call, guard,
      ↓reduceIte, pure_bind, Nat.mod_eq_of_lt address, mask]
    simp only [move, Option.bind_eq_bind, Option.some_bind, next, Nat.mod_eq_of_lt (show addr+n < 2^64 by omega),
      Nat.mod_eq_of_lt (show ptr+n < 2^64 by omega), ne_eq, ite_not, whole]
    exact after

theorem result (mem : Constant.Memory) (ps : Pages) (addr ptr : Nat)
    (xs : List (BitVec 8)) (source : Constant.slice mem ptr xs)
    (valid : ptr + xs.length < 2^64) (address : addr < 2^32) :
    run code putCode mem ps addr ptr xs.length = some (write_bytes ps addr (xs.map BitVec.toNat)) := by
  simp only [run, entry, Nat.mod_eq_of_lt address]
  exact copy_loop mem _ ps addr ptr xs source valid (by omega)

-- wasm::memory::commit passes segments in order to the same write loop.
def writeOffset : Nat := 144
def commitCode : List Nat :=
  [0x53, 0x55, 0x41, 0x54, 0x48, 0x83, 0xec, 0x20, 0x4c, 0x39, 0xfc, 0x0f,
   0x8c, 0xcf, 0x11, 0x01, 0x00, 0x48, 0x8b, 0x0f, 0x4c, 0x8b, 0x47, 0x08,
   0x48, 0x8b, 0x7f, 0x10, 0x48, 0x8b, 0xde, 0x4c, 0x8b, 0xe2, 0x33, 0xed,
   0x48, 0x8b, 0xd5, 0x49, 0x3b, 0xd4, 0x73, 0x46, 0x48, 0x8d, 0x6a, 0x01,
   0x48, 0x8d, 0x14, 0x52, 0x8b, 0x34, 0xd3, 0x4c, 0x8b, 0x4c, 0xd3, 0x10,
   0x48, 0x8b, 0x54, 0xd3, 0x08, 0x48, 0x89, 0x0c, 0x24, 0x4c, 0x89, 0x44,
   0x24, 0x08, 0x48, 0x89, 0x7c, 0x24, 0x10, 0x48, 0x8d, 0x3c, 0x24, 0x49,
   0x8b, 0xc9, 0xe8, 0x35, 0x00, 0x00, 0x00, 0x4c, 0x8b, 0xd0, 0x48, 0x8b,
   0xf1, 0x49, 0x8b, 0xca, 0x4c, 0x8b, 0xc2, 0x48, 0x8b, 0xfe, 0x48, 0x8b,
   0xd5, 0x49, 0x3b, 0xd4, 0x72, 0xba, 0x48, 0x8b, 0xc1, 0x49, 0x8b, 0xd0,
   0x48, 0x8b, 0xcf, 0x48, 0x83, 0xc4, 0x20, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]

private inductive SegmentBlock where
  | start (more done : Nat)
  | call (target ret : Nat)
  | next (more done : Nat)
  | leave
  deriving DecidableEq

private def segment (bs : List Nat) (pc : Nat) : Option SegmentBlock :=
  match pc with
  -- Save registers; guard; load page vector; RBX = items, R12 = length, RBP = 0; JAE.
  | 0 => do
    let d ← bs[pc+43]?
    guard ((bs.drop pc).take 44 == [0x53, 0x55, 0x41, 0x54, 0x48, 0x83, 0xec, 0x20, 0x4c,
      0x39, 0xfc, 0x0f, 0x8c, 0xcf, 0x11, 1, 0, 0x48, 0x8b, 0x0f, 0x4c, 0x8b, 0x47, 8, 0x48,
      0x8b, 0x7f, 0x10, 0x48, 0x8b, 0xde, 0x4c, 0x8b, 0xe2, 0x33, 0xed, 0x48, 0x8b, 0xd5,
      0x49, 0x3b, 0xd4, 0x73, d])
    forward (pc+44) d (.start (pc+44))
  -- RBP = RDX+1; load ESI, R9 and RDX from RBX+24*RDX; spill page vector; CALL.
  | 44 => do
    let d ← bs[pc+43]?
    guard ((bs.drop pc).take 47 == [0x48, 0x8d, 0x6a, 1, 0x48, 0x8d, 0x14, 0x52, 0x8b, 0x34,
      0xd3, 0x4c, 0x8b, 0x4c, 0xd3, 0x10, 0x48, 0x8b, 0x54, 0xd3, 8, 0x48, 0x89, 0x0c, 0x24,
      0x4c, 0x89, 0x44, 0x24, 8, 0x48, 0x89, 0x7c, 0x24, 0x10, 0x48, 0x8d, 0x3c, 0x24, 0x49,
      0x8b, 0xc9, 0xe8, d, 0, 0, 0])
    some (.call (pc+47+d) (pc+47))
  -- Move RAX,RDX,RCX to RCX,R8,RDI; RDX = RBP; CMP RDX,R12; JB.
  | 91 => do
    let d ← bs[pc+22]?
    guard ((bs.drop pc).take 23 == [0x4c, 0x8b, 0xd0, 0x48, 0x8b, 0xf1, 0x49, 0x8b, 0xca,
      0x4c, 0x8b, 0xc2, 0x48, 0x8b, 0xfe, 0x48, 0x8b, 0xd5, 0x49, 0x3b, 0xd4, 0x72, d])
    back (pc+23) d fun t => .next t (pc+23)
  -- Return vector in RAX,RDX,RCX; restore stack and saved registers; RET.
  | 114 => do
    guard ((bs.drop pc).take 18 == [0x48, 0x8b, 0xc1, 0x49, 0x8b, 0xd0, 0x48, 0x8b, 0xcf,
      0x48, 0x83, 0xc4, 0x20, 0x41, 0x5c, 0x5d, 0x5b, 0xc3])
    some .leave
  | _ => none

private theorem first : segment commitCode 0 = some (.start 44 114) := by decide
private theorem item : segment commitCode 44 = some (.call writeOffset 91) := by decide
private theorem advance : segment commitCode 91 = some (.next 44 114) := by decide
private theorem finish : segment commitCode 114 = some .leave := by decide

-- Each borrowed data segment is a dword and two machine words. The
-- four padding bytes after its address need not be initialized.
structure Input where
  dword : Nat → Option (BitVec 32)
  heap : Load.Heap

structure Segment where
  addr : BitVec 32
  ptr : Nat
  data : List (BitVec 8)

def placement (s : Segment) := (s.addr.toNat, s.data.map BitVec.toNat)

def layout (h : Input) (ptr : Nat) : List Segment → Prop
  | [] => True
  | x :: xs =>
    h.dword ptr = some x.addr ∧ h.heap.word (ptr+16) = some x.data.length ∧
    h.heap.word (ptr+8) = some x.ptr ∧ x.ptr+x.data.length < 2^64 ∧
    Constant.slice h.heap.byte x.ptr x.data ∧ layout h (ptr+24) xs

private def segments (bs writeBs putBs : List Nat) (h : Input) (base count : Nat) :
    Nat → Nat → Nat → Pages → Option Pages
  | 0, _, _, _ => none
  | fuel+1, pc, i, ps => do
    match ← segment bs pc with
    | .leave => return ps
    | .call target ret =>
      guard (target = writeOffset)
      let rbp := (i+1) % 2^64
      let rdx := (i+i*2) % 2^64
      let slot := (base+rdx*8) % 2^64
      let addr ← h.dword slot
      let len ← h.heap.word ((slot+16) % 2^64)
      let ptr ← h.heap.word ((slot+8) % 2^64)
      let updated ← run writeBs putBs h.heap.byte ps addr.toNat ptr len
      let some (.next more done) := segment bs ret | none
      segments bs writeBs putBs h base count fuel (if rbp < count then more else done) rbp updated
    | _ => none

def applySegments (bs writeBs putBs : List Nat) (h : Input) (ps : Pages) (base count : Nat) := do
  let some (.start more done) := segment bs 0 | none
  segments bs writeBs putBs h base count (count+1) (if 0 < count then more else done) 0 ps

private theorem ordered (h : Input) (ps : Pages) (base count i : Nat) (xs : List Segment)
    (source : layout h (base+24*i) xs) (valid : base+24*count < 2^64) (size : i+xs.length = count) :
    segments commitCode code putCode h base count (xs.length+1) (if i < count then 44 else 114) i ps =
      some (commit ps (xs.map placement)) := by
  induction xs generalizing i ps with
  | nil =>
    simp at size
    subst i
    simp [segments, finish, commit]
  | cons x xs ih =>
    obtain ⟨addr,len,ptr,bounds,readable,tail⟩ := source
    simp only [List.length_cons] at size
    have inside : i < count := by omega
    have nextIndex : (i+1) % 2^64 = i+1 := Nat.mod_eq_of_lt (by omega)
    have scale : (i+i*2) % 2^64 = i+i*2 := Nat.mod_eq_of_lt (by omega)
    have slot : (base+(i+i*2)*8) % 2^64 = base+24*i := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have lenAt : (base+24*i+16) % 2^64 = base+24*i+16 := Nat.mod_eq_of_lt (by omega)
    have ptrAt : (base+24*i+8) % 2^64 = base+24*i+8 := Nat.mod_eq_of_lt (by omega)
    have written := result _ ps _ _ _ readable bounds x.addr.isLt
    rw [show base+24*i+24 = base+24*(i+1) by omega] at tail
    rw [List.length_cons, if_pos inside, segments]
    simp only [item, guard, ↓reduceIte, pure_bind, Option.bind_eq_bind, Option.some_bind, scale, slot,
      addr, lenAt, len, ptrAt, ptr, written, advance, nextIndex, List.map_cons, commit]
    exact ih _ (i+1) tail (by omega)

theorem commit_result (h : Input) (ps : Pages) (base : Nat) (xs : List Segment)
    (source : layout h base xs) (valid : base+24*xs.length < 2^64) :
    applySegments commitCode code putCode h ps base xs.length = some (commit ps (xs.map placement)) := by
  simp only [applySegments, first]
  exact ordered h ps base xs.length 0 xs (by simpa) valid (by simp)

private theorem pad_read (xs : List α) (n i : Nat) (d : α) :
    get_or (pad xs n d) i d = get_or xs i d := by
  by_cases short : xs.length < n
  · simp only [pad, ltb, short, decide_true, cond_true, List.take_of_length_le (Nat.le_of_lt short),
      get_or, List.getElem?_append, List.getElem?_replicate]
    split
    · rfl
    · rw [List.getElem?_eq_none (show xs.length ≤ i by omega)]
      split <;> rfl
  · rw [full _ _ (by omega)]

private theorem set_read (xs : List α) (d x : α) (i j : Nat) (ok : i < xs.length) :
    get_or (xs.set i x) j d = if j = i then x else get_or xs j d := by
  unfold get_or
  by_cases h : j = i
  · subst j
    simp [List.getElem?_set_self ok]
  · simp [h, List.getElem?_set_ne (Ne.symm h)]

private theorem put_read (ps : Pages) (i x j : Nat) :
    Load.read_byte (put ps i x) j = if j = i then x else Load.read_byte ps j := by
  unfold Load.read_byte put
  simp only [set_read _ _ _ _ _ (show i/65536 < (pad ps (i/65536+1) []).length from padded _ _ _)]
  split
  · rename_i same
    have eq : j%65536 = i%65536 ↔ j = i := by omega
    rw [set_read _ _ _ _ _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (padded _ _ _))]
    simp only [eq, pad_read, same]
  · rw [pad_read, if_neg (show j ≠ i by omega)]

private theorem write_read (ps : Pages) (addr j : Nat) (data : List Nat) :
    Load.read_byte (write_bytes ps addr data) j =
      if addr ≤ j ∧ j < 2^32 then get_or data (j-addr) (Load.read_byte ps j)
      else Load.read_byte ps j := by
  induction data generalizing ps addr with
  | nil => simp [write_bytes, get_or]
  | cons b bs ih =>
    by_cases inside : addr < 2^32
    · rw [write_bytes, show ltb addr (2^32) = true by simp [ltb, inside], cond_true, ih, put_read]
      by_cases same : j = addr
      · subst j; simp [inside, get_or, show ¬(addr+1 ≤ addr) by omega]
      · rw [if_neg same]
        by_cases hit : addr ≤ j ∧ j < 2^32
        · rw [if_pos (show addr+1 ≤ j ∧ j < 2^32 by omega), if_pos hit,
            show j-addr = j-(addr+1)+1 by omega]
          simp only [get_or, List.getElem?_cons_succ]
        · rw [if_neg (show ¬(addr+1 ≤ j ∧ j < 2^32) by omega), if_neg hit]
    · simp [write_bytes, ltb, inside, show ¬(addr ≤ j ∧ j < 2^32) by omega]

-- A read outside the supplied slice, including any address beyond
-- 32 bits, returns the old value. No assumption on addr+length is needed.
theorem effect (mem : Constant.Memory) (ps updated : Pages) (addr ptr j : Nat)
    (xs : List (BitVec 8)) (source : Constant.slice mem ptr xs)
    (valid : ptr + xs.length < 2^64) (address : addr < 2^32)
    (wrote : run code putCode mem ps addr ptr xs.length = some updated) :
    Load.read_byte updated j =
      if addr ≤ j ∧ j < 2^32 then
        (xs[j-addr]?.map BitVec.toNat).getD (Load.read_byte ps j)
      else Load.read_byte ps j := by
  rw [result mem ps addr ptr xs source valid address] at wrote
  cases wrote
  rw [write_read, get_or, List.getElem?_map]

end Write
