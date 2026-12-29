# Independent processor coverage

The pinned processor model cannot yet execute every native routine in this
runtime. Its decoder deliberately supports a subset of x86 encodings. The
current audit establishes the supported prefixes and the first gap in each
code list; it does not bypass unsupported instructions or replace their
meaning with the project's handwritten block semantics.

The baseline model revision is `a9d52cd52f439085d5bcb306a8c318cd258878e9`,
checked with Lean 4.34.1. The [runner](tests/processor_proof.py) requires
that exact revision and a clean processor-note source tree. The optional
[processor extension](tests/processor.patch) is applied to an exported Git
tree in a separate cache, whose sources are checked byte-for-byte before
each build. Linux CI checks both versions and retains its
existing toolchain pins. [Apple Silicon instructions](MACOS.md) reproduce
the same checks with native ARM64 proof checkers.

## Pinned baseline evidence

| Check | Established result |
|---|---|
| `ProcessorArguments.result` | Complete fetched-byte execution of the 93-byte `wasm::execute::accepts`, against the AnTT argument equations, with return and frame conditions. |
| `ProcessorRelocate.result` / `traced` | Complete fetched-byte execution of the 55-byte startup relocation loop, against the existing ordered-update specification, with code preservation, bounded stores, table-only reads and instruction-image membership. |
| `ProcessorResolution.resolves` | Fetched-byte execution of the 65-byte function-address block, against the AnTT `func_addr` equations, with explicit table layout, next-PC and frame conditions. |
| `ProcessorGlobal.reads` | Fetched-byte execution of the 71-byte global-read block, against the AnTT `read_global` equations, with both bounds checks, explicit layouts, success/failure exits and frame conditions. |
| `ProcessorConstant.result` | Complete fetched-byte execution of the 108-byte signed-constant decoder, including recursive calls, the AnTT result, caller restoration, input preservation and bounded stack effects. |
| `ProcessorLeb128.result` / `u32_result` | Complete fetched-byte execution of the 161-byte unsigned LEB128 decoder, including recursive calls, exact rejection or value/width results, caller restoration and bounded stack effects. |
| Original decoder claims | All 44 instructions in those two routines match the reviewed operations, operands and instruction lengths. |
| [Coverage claims](tests/ProcessorCoverage.lean) | The exact supported prefix of every one of the 100 literal code lists used by the ELF checks: 2,837 instructions and 13,141 bytes. |
| Complete lists | 61 lists, totaling 7,678 bytes, decode completely and each decoded instruction has defined semantics. These include whole routines and individual blocks. |
| Incomplete lists | 39 lists stop at a decoder gap. Their remaining suffixes are unexamined by this audit. |
| Independent replay | All 184 processor claims and their dependencies: 11,549 declarations accepted by con-leche in verified mode. |

The [coverage record](tests/processor_coverage.tsv) gives each list's total
size, supported prefix length, instruction count and stopping reason.
The runner extracts the same literals that the ELF checks use and rejects
missing, duplicate or stale records. Lean proves every recorded outcome
with kernel reduction. The scanner requires positive instruction lengths
inside the supplied list, defined instruction semantics, and consumption
of every byte before reporting `complete`.

Four additional statement mutations distinguish a complete body from an
unsupported suffix and protect the prefix length and instruction count.
Together with the execution, call-boundary and reservation claims,
the baseline processor runner rejects 1,391 altered statements. The original 143
runtime theorems remain a separate check, with fourteen protected statement types
and 94 mutations, including the [memory contracts](lean/MemoryClaims.lean).

## Relocation trace and Sail execution

[ProcessorRelocate.traced](tests/ProcessorRelocate.lean) strengthens the existing
relocation proof without changing `result` or its protected statement. Every
nonempty read stays within the original relocation table, from `base + first`
through `base + stop`. Stores retain their full-byte bounds within the writable
segment. The loop applies the original rows in order, preserves memory outside
that segment, keeps the stated register frame and exits at the first instruction
after the 55-byte loop.

[ProcessorRun.run_inside](tests/ProcessorRun.lean) establishes instruction-image
membership for any successful run through the finite byte decoder. It follows
from successful decoding and the processor's event semantics, without assuming
code membership. The relocation theorem carries this property through the
loaded-byte transfer. Six [generic trace mutations](tests/ProcessorRunClaims.lean)
and eighteen [relocation trace mutations](tests/ProcessorRelocateTraceClaims.lean)
protect the new guarantees; the original nine relocation mutations remain.

[SailRelocate](tests/SailRelocate.lean) carries the loop through the complete Sail
simulation. The conditional theorem requires a related starting state, readable
and executable code pages including fourteen trailing bytes, the instruction
features, readable table bytes and writable destination bytes. The result
preserves the ordered memory update, frame and exit. It makes no callee assumption.
Its separate hosted theorem constructs a model with code below 2 MiB and the
writable segment within 2–4 MiB, retaining the flag and MXCSR constraints.
Twenty-eight [conditional](tests/SailRelocateClaims.lean) and twenty-five
[hosted](tests/SailRelocateHostedClaims.lean) mutations protect these statements.

Neither relocation theorem establishes how Linux loads the ELF, initializes
the table or reaches this loop; the remaining startup code and actual process
setup are open.

## Argument-checker trace and Sail execution

[ProcessorArguments.traced](tests/ProcessorArguments.lean) preserves the original
argument theorem and adds an exact description of the permitted read locations.
Every nonempty data event reads a parameter byte, an eight-byte argument word,
or the original eight-byte return slot. All events are non-stores, and every
instruction event lies inside the 93-byte image. Addresses use the processor's
64-bit word arithmetic. The theorem adds no premises to the original result:
unequal list lengths, arbitrary parameter bytes and arbitrary argument words
remain covered by the current AnTT `accepts` equations.

The loop proof threads read permissions through its parameter and argument
slices. Its public trace theorem instantiates those permissions with the
original input locations. Twenty-four
[trace mutations](tests/ProcessorArgumentsTraceClaims.lean) protect that
footprint, result, input representation and register frame. The original seven
argument-statement mutations remain unchanged.

[SailArguments](tests/SailArguments.lean) uses the read footprint to transfer
the computation, return and frame through Sail. Its conditional theorem requires
the initial state relation, executable/readable code including fourteen trailing
bytes, instruction features and read permission for the input buffers and return
slot. Its hosted witness constructs a model with code below 2 MiB and those
readable ranges below 4 MiB, under the stated flag and MXCSR constraints.
Thirty-one [conditional](tests/SailArgumentsClaims.lean) and thirty-one
[hosted](tests/SailArgumentsHostedClaims.lean) mutations protect the boundary.

All six scoped routine/loop execution proofs now have Sail execution and model
witness theorems, as do the function-address and global-read blocks below.
Actual caller initialization, Linux loading and whole-executable composition
remain open.

## Function-address execution

[ProcessorResolution](tests/ProcessorResolution.lean) follows all 16 decoded
instructions in `Resolution.addressCode`, branching on the imported-function
count. An imported index loads its owner/local pair from a 16-byte table
entry. A local index keeps the current module ID and subtracts the imported
count. `resolves` proves agreement with the existing AnTT `at_index` and
`func_addr` equations, generated by the same translator as the runtime suite.
The runner extracts the exact code list consumed by the ELF checks.

The theorem starts at this internal block and ends 65 bytes later. It
preserves all memory and every register location except RAX, RCX, RDX, RSI,
RDI, R11 and the four modelled flags. It uses the standard observer and
allows every choice of unspecified values. Seventeen statement mutations
protect the computation, input stack slots, table layout, exit, frame and
store prohibition.

The caller must establish the loaded image, entry PC and table layout in
the processor's total byte memory. The layout identifies the imported
count and both words of each entry. It does not establish mapped pages,
read permissions, a nonwrapping allocation or the surrounding wrapper's
initialization. This is a block execution proof, not another complete
routine proof or a proof of the whole call path.

## Global-read execution

[ProcessorGlobal](tests/ProcessorGlobal.lean) follows all 16 instructions in
`Resolution.readCode`. It first checks the requested reference index, then
the global index loaded from that reference. An out-of-range index exits
at `base + 71` with R13 unchanged. Success loads the global value into R13
and jumps to `base + 233`. `reads` proves agreement with the generated AnTT
`read_global` equations, including both failure cases.

The `Layout` premise identifies the reference table's 16-byte entries and
the value table's 8-byte entries. It retains the reference metadata in the
specification; this block reads only the global index. The proof preserves
all memory and every register location outside RAX, RCX, RDX, RBP, RSI, RDI,
R11, R13 and the four modelled flags. Twenty-seven
[statement mutations](tests/ProcessorGlobalClaims.lean) protect both bounds
checks, stack slots, table fields, strides, output, exits, frame and observer.

Like the function-address proof, this starts from an already loaded code
image and total byte memory. It does not establish page permissions,
nonwrapping allocations, the caller's layout initialization or execution
of either successor block. Those remain composition obligations.

## Lookup-block traces and Sail execution

`ProcessorResolution.traced_resolves` and `ProcessorGlobal.traced_reads`
retain their original input premises and results while bounding every data
read and keeping instruction events inside the respective 65-byte and 71-byte
images. Both traces prohibit stores, including zero-size events. The original
`result`, `resolves` and `reads` statements remain unchanged as corollaries.

The function-address footprint contains six eight-byte locations: two caller
stack slots, the import pointer and count, and the two words of the selected
import entry. The global-read footprint contains eight: two stack slots,
the reference pointer and count, the value pointer and count, the selected
reference and its selected value. These sets use modular word addresses.
They conservatively include locations beyond a failed bounds check; the proof
bounds permitted reads without asserting that every listed location is read.
Twenty-two [function-address](tests/ProcessorResolutionTraceClaims.lean) and
twenty-six [global-read](tests/ProcessorGlobalTraceClaims.lean) mutations protect
the new trace statements alongside their existing result and layout protection.

[SailResolution](tests/SailResolution.lean) and [SailGlobal](tests/SailGlobal.lean)
carry the AnTT results, successor addresses, unchanged memory and register
frames through the independently checked Sail simulation. Each conditional
theorem requires the initial state relation, instruction features, executable
and readable code plus fourteen trailing bytes, and read permission for every
byte of each listed word. Each hosted theorem constructs a satisfying Sail
model when the code plus padding fits below 2 MiB, each listed word fits below
4 MiB, flags are bit-valued and MXCSR fits in 16 bits. The conservative read
premises apply even to listed words a particular path does not consume.
Fifty-eight function-address and sixty-six global-read Sail mutations protect
these statements. The source runner shares the byte extraction and AnTT
translation with the processor suite.

These are internal block proofs. They stop before either block's continuation
and do not add to the count of six complete routine/loop proofs. The caller's
layouts, allocation validity, actual page mappings and Linux process setup
remain open obligations.

## Native call setup and result continuation

[ProcessorCall.enters](tests/ProcessorCall.lean) checks the first 74 bytes of
`Resolution.callCode`, including the hardware `CALL`. Thirteen instructions
copy the three budget words from stack offsets 56/64/72 to 296/304/312,
pass RBX and the budget-copy pointer at offsets 0/8, and prepare the instance
vector and resolved function address in registers. The call writes `base+74`
at the original RSP minus eight and transfers to `base-34980`. R8/R9 retain
the argument slice. The theorem gives the exact final register file and all
six ordered eight-byte writes, using the original input memory for each load.
It stops at the callee entry.

[ProcessorCall.resumes](tests/ProcessorCall.lean) starts at `base+74` in an
arbitrary returned state. Nine instructions store RDX/RSI at stack offsets
120/128, move RCX into RBP and RAX into RCX, and store RDI/R8/R9 at 56/64/72.
The low 32 bits of RAX select the success continuation at `base+117` when
equal to one, or the failure continuation at `base+279` otherwise. Upper
status bits are unrestricted. The exact final state includes the comparison
flags and all five writes.

Both segments execute fetched bytes under the independent processor model,
retain every untouched register and memory byte through their exact-state
conclusions, and bound every data event to the listed words. The continuation
has no data reads. Stores must be disjoint from the entire loaded 117-byte
image; all addresses use modular word arithmetic. No callee behavior, return,
or relationship between the two input states is assumed. Thirty-two
[entry mutations](tests/ProcessorCallEnterClaims.lean) and thirty
[continuation mutations](tests/ProcessorCallResumeClaims.lean) protect the
memory effects, registers, target and return PCs, status width, code separation
and event boundaries.

[SailCall](tests/SailCall.lean) carries each segment's exact state and footprint
through Sail, under the initial state relation, instruction features,
readable/executable image plus fourteen trailing bytes, and per-byte stack
permissions. Separate model witnesses construct Sail executions with code
below 2 MiB, readable words below 4 MiB and writable words within 2–4 MiB,
with bit-valued flags and 16-bit MXCSR. The witnesses derive code separation
from those ranges. Eighty-four additional Sail statement mutations protect
the permissions, state relations, outcomes and witness bounds. The callee target is the final PC of the entry
segment;
executing its first instruction requires additional loading and page premises.

`ProcessorCall.entry_stack` reads back the return address, both stack
arguments and the three copied budget words from the proved entry state.
`resume_stack` reads back the two saved result words and updated budget triple
from the continuation state. Their memory proofs handle modular addresses
and require no additional layout or nonwrapping assumptions. Eighteen
[statement mutations](tests/ProcessorCallStackClaims.lean) protect the read
widths, offsets, source states and values. These are consequences of the
exact-state execution proofs, not additional executions or callee proofs.

These are two more internal-block proofs, not a complete caller/callee proof
or two additional complete routines. Establishing the caller's input layout,
proving `wasm::execute::run`, and composing its return with the continuation
remain open.

## Slot reservation within existing capacity

[ProcessorSlots.result](tests/ProcessorSlots.lean) executes the first eight
instructions of `Clone.slotsCode` when the descriptor's count does not exceed
capacity and the request fits the remaining capacity. It increments only the
count word at RDI+16, returns through the original stack word and advances RSP
by eight. Its exact final state retains every other memory byte and register
except RAX/RCX/RDX, RSP and the arithmetic flags. `growth` proves that reading
back the updated count yields the mathematical sum without wrap and that the
sum stays within the original capacity.

The runner extracts the full 177-byte image, including the unsupported `UD2`
suffix. The trace proves every executed instruction has an offset below 24:
this path reaches neither resizing nor the overflow handler. Its only data
accesses are the capacity/count words and return slot. The count update must
be disjoint from every return-slot byte and the full code image. Addresses
remain modular. Thirty-five processor statement mutations protect the entry
conditions, count growth, exact final state and event bounds.

[SailSlots](tests/SailSlots.lean) transfers this path through Sail with explicit
state, page and byte-access permissions. Instruction features are needed only
within the executed prefix; page permissions cover the full image and fourteen
trailing bytes. Its hosted witness places code below 2 MiB, readable words below
4 MiB and the updated word within 2–4 MiB. Forty-five Sail mutations protect
these statements. This is a partial allocator path, leaving the six complete
routine/loop proofs unchanged. Backing-allocation ownership, resizing, overflow
and actual process initialization remain open.

## Slot reservation after the resize call

`ProcessorSlots.resumes` starts at offset 126, the resize call's return PC,
in an arbitrary state. Ten instructions restore the stack pointer, load the
saved descriptor, write the returned RAX pointer and saved capacity, reload the
requested count, and jump back to the count update and return. The theorem
retains all three ordered descriptor writes. It gives the exact register
file, including arithmetic flags, and returns through the continuation input's
word at RSP+40 with final RSP advanced by 48. The descriptor, request and
capacity come from that input's stack offsets 32, 24 and 16 respectively;
the initial count comes from its descriptor word at offset 16.

The separation premises protect each saved word read after a descriptor
write, and every store is disjoint from the complete 177-byte code image.
The trace restricts data accesses to those words and instruction addresses to
the ten executed offsets, excluding the allocator, overflow handler and `UD2`.
`resumed_growth` separately proves nonwrapping count growth when the saved
capacity covers the count and request. Forty-one processor mutations protect
these statements. The shared `ProcessorRun.word_outside` lemma preserves word
reads across disjoint writes, including modular addresses.

`SailSlots.resumes` and `resumes_hosted` carry the exact continuation through
Sail with per-byte read/write permissions and a bounded model witness. Their
forty-six mutations protect the setup, footprint and final-state relation.
These are partial-path results. They assume no allocator behavior or return;
the allocator implementation and relationship between the pre-call and
returned states remain open.

## Resize-call setup for an empty vector

`ProcessorSlots.enters` proves the thirty-instruction path from entry through
the hardware `CALL` when both count and capacity are zero and the request is
nonzero. `wanted_size` proves the selected capacity is exactly the maximum of
four and the requested count. Execution stops at `base-21808`, with the return
address `base+126` stored on the stack. RDI points to the reserved stack area,
RSI contains the original descriptor pointer word, RDX is zero, RCX contains
the selected capacity, and R8/R9 are eight. The exact final state retains the
four ordered stack writes, final flags, RAX and every untouched register and
memory byte. RSP moves down by 48 bytes.

The stack premise requires at least 48 bytes below the initial RSP, an initial
RSP below the signed boundary, and R15 at or below RSP minus forty. The proof
derives the overflow-check branch outcome from those numeric bounds. The
three saved-word writes must preserve the descriptor pointer read, and all
four writes must miss the full code image. Data events stay within the three
descriptor words and four stack words; every instruction offset is below 126.
Forty-four processor mutations protect the setup and capacity statements.

`SailSlots.enters` transfers this path through Sail, and `enters_hosted`
constructs its bounded model witness. Fifty-two mutations protect their page,
feature, access and state-relation premises and conclusions. These proofs
execute no instruction at the allocator target and establish no return or
allocation outcome. The actual allocator, caller initialization and composition
with the continuation remain open. The complete routine/loop count remains eight.

## Resize-call setup for general growth

`ProcessorSlots.enters_growth` covers the same thirty-instruction path for any
valid count/capacity pair with insufficient spare capacity, provided the old
count plus the requested count is below 2⁶⁴. These numeric premises prove both
the initial branch and the absence of carry at the count addition. The proof
shares instruction-path lemmas with the unchanged empty-vector theorem.

`growth_wanted_size` proves the selected capacity is
`max 4 (max (count + request) (min (2⁶⁴ − 1) (2 * capacity)))`.
This includes the saturation case when doubling the capacity wraps. The exact
output state passes the original capacity in RDX and the selected capacity in
RCX, retains all four stack writes, and preserves every other memory byte and
untouched register. Its stack bounds, pointer-read separation, code separation
and access footprint match the empty-vector setup. Forty-seven additional
processor mutations protect the growth premises, capacity formula and result.

`SailSlots.enters_growth` transfers that execution to Sail, and `growth_hosted`
constructs its bounded model witness. Fifty additional mutations protect the
Sail boundary. Count-addition overflow and invalid descriptors are excluded by
explicit premises; allocator execution, allocation success and return remain
open. This extends a partial path and adds no complete routine proof.

## Saved state across the allocator boundary

`entry_stack` and `growth_stack` read back the setup's return address, selected
capacity, request and descriptor, and prove that the original caller's return
word survives the four writes. These identities hold under modular addressing
without an extra stack-bound premise. `growth_count` preserves the descriptor's
count when all eight bytes of that word miss the four stack writes.

`Saved` states the remaining callee obligations needed for input recovery:
restore RSP by eight from the call-entry state and preserve the selected
capacity, request, descriptor, original return word and descriptor count.
`returned_inputs` recovers the continuation's inputs from these conditions.
`returned_growth` derives its capacity condition from the original count
addition and the proved growth formula.

`resumes_saved` then executes the continuation from a supplied returned state
at `base+126`. It retains the loaded-code and read/write-separation premises
of `resumes`. The final count is the original count plus the request, fits
the selected capacity, and returns to the original caller's return word with
RSP advanced by eight. Its exact state and access footprint remain those of
the earlier continuation theorem. Seventy-one additional statement mutations
protect these six claims.

These generic saved-state lemmas assume the returned state and memory conditions.
[The bounded empty-vector composition](#empty-vector-slot-reservation-through-the-real-allocator)
below derives them from actual wrapper and heap execution for requests of 1–128
slots. Other allocation paths and preservation of other caller data remain
open. The complete routine count is unchanged.

## Resize size rejection

[ProcessorResize.rejects](tests/ProcessorResize.lean) executes the size-rejection
paths of the 172-byte `alloc::vec::buffer::resize`. Its count is RCX and its
element size is R8. If the count is at least 2⁶³ or their mathematical product
is at least 2⁶³, it returns the error tag RAX = 1 and RDX = 0. The product in
this condition is a natural-number product, with no machine-word wrapping.

[The machine proof](tests/ProcessorResizeMachine.lean) links all 48 decoded
instructions to their bytes; two literal certificates check the selected
rejection traces. The first path rejects the
count's sign bit. The second proves the unsigned DIV guard and connects the
comparison with `(2^63-1)/size` to the product bound. The proof also shows that
the fast check for operands at most 32,768 cannot bypass either rejection.
It needs no assumption about the old buffer, old capacity, alignment or heap.

The theorem requires the loaded image, entry RIP and nonwrapping code and
return-slot ranges. It returns through the original eight-byte stack word,
advances RSP by eight, preserves all memory and every register outside the
listed clobbers, and confines nonempty data events to the return slot. Every
instruction event remains in the image. The unchanged upstream processor
model and the extension both check this theorem. The ELF audit now compares
the complete resize symbol with [the shared bytes](lean/Resize.lean).

[SailResize](tests/SailResize.lean) transfers the same rejection and frame
through Sail, retaining the state relation, page permissions, feature and
return-slot requirements. Its witness constructs a model setup with code
and padding below 2 MiB and the return slot below 4 MiB, under the existing
flag and MXCSR constraints. Twenty-three processor, three coverage and
fifty-five Sail mutations protect these statements.

These are complete rejection paths, not a complete resize proof. Successful
allocation, reallocation, the aborting wrapper and the heap implementation
remain open. No allocator contract is discharged by this result, and the
complete routine/loop count remains eight.

## Empty-vector resize reaches the heap

[ProcessorResizeEnter.enters](tests/ProcessorResizeEnter.lean) follows the
same 172-byte image through the heap tail call for an empty vector of
eight-byte elements. It assumes RDX = 0, R8 = 8 and a count strictly between
zero and 2⁶⁰ in RCX. The old buffer and alignment argument are arbitrary.
Two checked certificates cover the 15-instruction fast path and the
25-instruction path through the division guard.

At the real allocator entry, `base-3872`, RSI holds the mathematical
`count*8`, RDX holds the original R9 alignment and RDI is `base-50992`.
RSP and memory are unchanged, with the remaining register frame explicit.
All events have size zero and an instruction address inside the resize
image. Only loaded bytes, entry RIP and a nonwrapping code range are needed;
there is no return-slot premise. The unchanged and extended models both
check this path. The native ELF audit additionally checks the tail-call
symbol's relative offset.

[The linking proof](tests/ProcessorResizeEnterMachine.lean) reuses the resize
bytes and decoding rows. It connects the jump at byte 124 and the LEA at
byte 111 to their exact external addresses, while checking all 48 original
instructions. [SailResizeEnter](tests/SailResizeEnter.lean) transfers the
execution with code-page and feature premises; its hosted witness requires
code and padding below 2 MiB and the existing flag/MXCSR bounds. Its empty
data footprint introduces no stack-address bound. Twenty-one processor
and fifty-one Sail statement mutations protect these claims.

This result stops before the heap executes. It supplies no allocated buffer,
allocation success, return or ownership guarantee. The heap implementation,
reallocation and complete caller composition remain open; the complete
routine/loop count stays six.

## Small-bin heap allocation

[ProcessorHeap.result](tests/ProcessorHeap.lean) executes the 29-instruction
short success path in the complete 392-byte heap allocator image. The size
in RSI must be between 1 and 1024 bytes and RDX at most 16. The loaded local
heap, selected page and free-list head must be nonzero. This is a machine
execution condition; in particular, allowing RDX=0 does not prove that zero
is a valid allocator API alignment.

The local heap is read at `R14 + base + 268825280`. The size class is
`ceil(size/16)`, proved between 1 and 64 by `bin_spec`. Its page pointer is
read from `localHeap + 32 + class*8`; page offsets 16 and 24 contain the
free-list head and usage count. The first word of the selected block is
the next free block. Execution returns RAX=0 and RDX equal to the original
head, changes the page head to that next pointer, and increments usage.
`metadata` proves the natural increment when the original usage is less
than 2^64−1. The execution theorem itself retains modular increment semantics.

The exact output specifies all registers, flags and memory. It returns through
the original stack word and advances RSP by eight. The only stores are the
two page metadata words. Read events are restricted to the heap slot, bin
entry, page head, selected block, usage word and return slot; instruction
events remain inside the image. Code bytes and the original return word must
be separate from both metadata writes. The undefined overflow flag from SHR
is overwritten by TEST before any subsequent conditional jump.

[SailHeap](tests/SailHeap.lean) transfers this path through the complete Sail
simulation under explicit state, page, feature and data-permission premises.
Its bounded model witness puts code and fetch padding below 2 MiB, reads
below 4 MiB, and metadata stores in 2–4 MiB, with the usual flag and MXCSR
bounds. This witness is not the actual Linux setup: with R14=0, the ELF's
heap slot at `0x1006f080` exceeds its read bound. The conditional theorem
allows larger addresses. The native ELF audit matches the full function and
checks that the unique eight-byte `heap::HEAP` object lies in the writable
segment at the proved relative displacement.

Fifty-two processor statement mutations protect the execution, size-class
arithmetic and metadata results. Three more protect the allocator's coverage
record in each processor runner. Ninety-four Sail mutations protect both
execution boundaries. The baseline decodes only the first 348 bytes;
the extension decodes all 392. The proved success path uses baseline
instructions and does not traverse the unsupported suffix.

Heap initialization, ownership, block size and alignment, large requests,
empty-bin fallback, reallocation and caller composition remain open. No
callee result or operating-system allocation is assumed by this path proof.
It is not a complete allocator proof; the complete routine/loop count remains eight.

## Empty-vector allocation through resize

[ProcessorResizeHeap.result](tests/ProcessorResizeHeap.lean) composes the real
resize tail jump with the heap's small-bin path and its return. For an empty
buffer, eight-byte elements, a count from 1 through 128 and alignment at most
16, it starts at `alloc::vec::buffer::resize` and returns through the original
stack word. RAX is zero, RDX is the selected free-list head, RSI contains the
natural byte count, and RSP advances by eight. The exact memory result is the
two heap metadata writes. All other memory and the stated register frame are
preserved. The heap layout and separation conditions still apply.

The proof derives the allocator inputs from `ProcessorResizeEnter.enters`,
including the retained R14 thread base and stack pointer. It invokes the
fetched-byte heap execution theorem and appends the two machine runs,
shifting the index of unspecified processor values correctly. No prospective
callee contract supplies the result. Events belong to one of the two images;
the resize prefix has no data access and the heap accesses retain their
original footprint. Forty-five expanded statement mutations protect this
composition, including both loaded images, the target displacement, size
calculation, heap layout, return, memory, frame and events.

[SailResizeHeap](tests/SailResizeHeap.lean) carries the combined run through
Sail. Its image is the original memory span of 4,044 bytes from the heap entry
to the end of resize. Bytes between the routines remain arbitrary, and the
processor trace still restricts execution to the two proved images. Page and
feature premises cover the full span, including fourteen trailing fetch
bytes. The bounded witness places the span below 2 MiB and retains the heap
read/write ranges and flag/MXCSR bounds. Its 112 mutations protect conditional
execution and the witness. As with the individual heap witness, this does not
establish the actual Linux TLS mapping or initial heap state.

This closes the native callee assumption for this resize success path only.
Heap ownership, returned-block size/alignment, the aborting wrapper, larger
requests, fallback paths and reallocation remain open. The complete routine
count remains eight.

## Resize wrapper through allocation and return

[ProcessorResizeOrAbort](tests/ProcessorResizeOrAbort.lean) proves the wrapper's
entry and success continuation from its complete 39-byte image. Entry checks
the stack limit, reserves eight bytes and executes the real `CALL`, storing
its return address at the original RSP minus sixteen. The continuation checks
the allocator's success status, moves RDX into RAX and returns through the
original caller's stack word. The separate entry and continuation theorems
make no assertion that the intervening call succeeds.

[ProcessorResizeOrAbortAllocate.result](tests/ProcessorResizeOrAbortAllocate.lean)
closes that call for an empty vector, eight-byte elements, a count from 1
through 128 and alignment at most sixteen. It composes entry, resize's actual
tail jump, small-bin allocation and the wrapper's continuation. RAX and RDX
contain the selected free-list block, RSP advances by eight, and the final
memory contains the call-stack write and two heap metadata writes. The proof
preserves the original caller's return word and all registers outside the
explicit clobber list. No assumed callee postcondition supplies these results.

The initial stack pointer must be below the signed 64-bit boundary, with the
stack limit no greater than RSP minus eight. Loaded resize and heap images and
the heap layout are stated in the memory after the wrapper's call-stack write;
that memory is an explicit function of the input state. Separate premises
protect the wrapper image and both return words from subsequent writes.
The 105 processor statement mutations cover the exact entry/continuation
states and expanded composed outcome.

[SailResizeOrAbortAllocate](tests/SailResizeOrAbortAllocate.lean) transfers this
run through Sail, using the original 4,044-byte memory span containing the
heap, wrapper and resize. Its conditional theorem and bounded witness retain
page, feature, stack, heap and state-relation premises. Another 140 statement
mutations protect these boundaries. The native ELF checks now match the full
wrapper image and all three relative targets, including the unexecuted
stack-overflow and out-of-memory paths.

Those failure paths, heap initialization, returned-block ownership and size,
larger requests and reallocation remain open. The wrapper's final `UD2` stays
in the coverage audit as an unsupported instruction; the proved success path
does not execute it. This adds a partial call path, leaving the complete
routine/loop count at six.

## Empty-vector slot reservation through the real allocator

[ProcessorSlotsAllocate.allocated](tests/ProcessorSlotsAllocate.lean) connects
slot reservation to the wrapper, resize and small-bin heap execution. For an
initially empty descriptor and a request from 1 through 128 eight-byte slots,
it derives the rounded capacity and proves that the actual callee returns to
`add_slots + 126`. The allocator now establishes `ProcessorSlots.Saved` on
this path: the stack pointer and five saved words agree with the state at the
call boundary. The proof assumes explicit byte separation for those words;
it does not assume a callee result or memory-preservation contract.

`ProcessorSlotsAllocate.result` then executes the existing continuation. It
writes the selected block pointer, capacity and requested count into the
original descriptor and returns through the caller's original stack word.
The final memory retains the four initial stack writes, the wrapper's call
write, the two heap metadata writes and the three descriptor writes. The
count equals the original request and does not exceed the returned capacity.
The register frame and event footprint cover the complete composed path.
Another 156 processor statement mutations protect the call-boundary and
final outcomes, including the saved words and all image-separation premises.

[SailSlotsAllocate](tests/SailSlotsAllocate.lean) transfers that same run
through Sail. The original memory span is 25,809 bytes from the heap entry to
the end of `add_slots`; bytes between the four proved images remain arbitrary.
Its bounded witness separates the executable span below 2 MiB from writes in
2–4 MiB and retains readable-word, stack, flag, MXCSR and heap-layout limits.
Another 188 mutations protect the conditional transfer and model witness.
These are model conditions, not established properties of Linux startup.

This closes the assumed allocator return and saved-state preservation for
this bounded empty-vector success path. It does not establish ownership or
size/alignment of the selected block, behavior for nonempty vectors, larger
requests, fallback allocation, aborts or stack-overflow handling. The complete
routine/loop count remains eight.

## Scalar and vector copy blocks

[ProcessorCopy.result](tests/ProcessorCopy.lean) executes the six instructions
at `Clone.code + 157`, ending at the continuation at byte 300. For lengths
from eight through sixteen bytes, it loads the first and last eight bytes
before either store. The exact final state includes RAX's length adjustment,
RDI/RDX's loaded words, the arithmetic flags and both destination writes.

`memory_spec` proves the byte effect independently of the instruction trace:
inside the modular destination interval, the result is the corresponding byte
of the original source; outside it, memory is unchanged. The source and
destination may overlap, including equality, and addresses may wrap in the
processor's total-memory model. Code separation remains a premise. The proof
uses the existing ELF-matched 518-byte image; it adds no new literal code list.
Thirty-seven statement mutations protect the byte effect, exact state, entry,
continuation and footprint.

[ProcessorCopyVector.result](tests/ProcessorCopyVector.lean) uses the reviewed
processor extension for the analogous 128-bit and 256-bit VEX paths at bytes
464 and 491. Each path has six instructions and ends at byte 300. The proved
length ranges are 16–32 and 32–64 bytes respectively. Both loads precede both
stores, giving the same original-source byte specification even when the
ranges overlap. The result specifies both vector registers, including the
cleared upper lanes, the length adjustment and flags. Forty-seven mutations
protect both widths, every vector lane and the memory effect.

[SailCopy](tests/SailCopy.lean) and [SailCopyVector](tests/SailCopyVector.lean)
transfer these exact executions through Sail with explicit code, feature,
read and write permissions. Their bounded witnesses put code below 2 MiB,
readable words below 4 MiB and writable words in 2–4 MiB. The scalar and vector
boundaries reject another 76 and 112 mutations respectively. These witnesses
retain the flag/MXCSR requirements and do not establish Linux mappings.

These are internal-block proofs. They do not execute the preceding allocation
and length-selection code, the shared return, the larger copy paths or their
loop. The complete routine/loop count remains eight.

[ProcessorCopyLarge.result](tests/ProcessorCopyLarge.lean) extends the internal
copy coverage to lengths 64–128. It executes twelve instructions from byte
361 to byte 300, including the comparison that skips the larger loop. Four
256-bit loads precede all four stores. The proof specifies RDX, all four
vector registers and their cleared upper lanes, the comparison flags, every
copied byte and the unchanged memory outside the destination. Source and
destination may overlap or wrap in the total-memory model. Another 62
statement mutations protect this path. Its Sail transfer and bounded witness
add 142 mutations and retain the same explicit feature and page premises.
This statement ends at byte 300; the composed body proof below connects
selection and return for these lengths. The loop and larger-copy composition
are proved separately below.

[ProcessorCopyReturn.result](tests/ProcessorCopyReturn.lean) separately executes
the eight-instruction shared return at bytes 300–328. It reads the three-word
result, restores RBP and RBX, advances RSP by 160 bytes and returns through
the original stack word at offset 152. It preserves memory and every other
register except the upper lanes cleared by `VZEROUPPER`: lanes 2–7 of vector
registers 0–15 are zero, while their low lanes and vector registers 16–31
retain their values. Its footprint permits only six stack words. This proof
works with the pinned baseline, and 25 mutations protect its exact statement.

[SailCopyReturn](tests/SailCopyReturn.lean) transfers the same return under
explicit code, feature and stack-read permissions. The bounded witness puts
code below 2 MiB and the six stack reads below 4 MiB, retaining the flag and
MXCSR constraints. Its 66 mutations protect those premises and the result.
The complete routine/loop count remains eight.

[ProcessorCopyFinish.result](tests/ProcessorCopyFinish.lean) composes the
8–16-byte scalar copy with that return: fourteen instructions from byte 157
through the real RET. It derives preservation of the loaded code from the
copy's store separation. A byte-level separation premise keeps all six saved
stack words outside the copied destination interval; their values are then
proved unchanged from the copy's memory equation. The resulting execution
returns the original result words and return address, restores RBP/RBX and
RSP, and retains the exact copied-byte equation and outside-memory preservation.
It assumes neither an abstract callee result nor saved-register preservation.
The shared return's `restores` lemma supplies the register equations.

Forty-one processor and 99 Sail mutations protect this composed statement,
including the saved-stack separation and original-memory results. The Sail
transfer requires both the copy accesses and six stack reads; its bounded
witness retains stack separation. These remain conditional path proofs.
That scalar statement starts after path selection.

[ProcessorCopySelect.result](tests/ProcessorCopySelect.lean) executes the actual
length-selection comparisons and branches from byte 131. For every length of
at least eight bytes, it reaches byte 157, 464, 491 or 361 according to the
16-, 32- and 64-byte thresholds. It preserves memory and all registers except
the comparison flags, whose exact values come from the final comparison.
Twenty-five mutations protect the thresholds, targets, flags and empty
memory-access footprint. This selector alone places no upper bound on length.

[ProcessorCopyBody.result](tests/ProcessorCopyBody.lean) composes that selector,
the selected copy block and the actual shared return for lengths 8–128. The
byte equation uses the original source even when source and destination
overlap or wrap in the total-memory model. Every nonempty copy access spans
at most 32 bytes and stays entirely within the source or destination interval;
all other data accesses are the six saved stack reads. Separation of the
copied interval from code and those stack bytes supplies code and stack
preservation. The exact final state includes all register, flag and vector-lane
effects, the original result words and return address, and restored RSP/RBP/RBX.
No abstract copy, callee-result or saved-state contract replaces executed code.

Forty processor and 97 Sail mutations protect this body and its two Sail
statements. The Sail transfer retains explicit instruction features, page
permissions, source/destination access and stack-read premises. Its bounded
witness places code below 2 MiB and source/stack reads below 4 MiB, with the
complete destination interval between 2 and 4 MiB. It retains saved-stack
separation. The composed existing-capacity path below supplies entry and reservation.
The zero-length and larger-copy paths are proved below. Allocation growth
remains open.


[ProcessorCloneEnter.enters](tests/ProcessorCloneEnter.lean) separately executes
all nineteen prologue instructions from byte zero through the actual CALL at
byte 78. Starting at stack pointer `p`, the slot helper begins at `base+992`
with RSP `p−160`, return address `base+83`, descriptor pointer `p−120` and
the original requested count in RSI. RBX preserves the original source pointer;
RBP holds the original vector length. The statement specifies every changed
register and comparison flag and all ten eight-byte writes: the saved RBX/RBP,
requested count, two descriptor copies and CALL return address.

The original descriptor must exclude the two pushes and count spill that
precede its loads. All stack writes must exclude the loaded clone image.
The stack premise supplies room for 160 bytes, a nonnegative signed stack
pointer and the exact stack-limit guard. `stack` reads back all ten constructed
words and proves that the caller's return word is unchanged; `loaded_image`
proves code preservation. The two existing allocation proofs now reuse the
same signed stack-comparison lemma in `ProcessorRun`.

Fifty-seven processor and 128 Sail mutations protect the prologue statements.
The [Sail transfer](tests/SailCloneEnter.lean) retains explicit code pages,
instruction features, three descriptor reads and ten stack writes. Its bounded
witness places the entire written frame between 2 and 4 MiB and the descriptor
below 4 MiB; descriptor separation and the stack-limit premise remain explicit.
This path stops at helper entry. It does not execute allocation or establish
the complete clone routine.

[ProcessorCloneReserve](tests/ProcessorCloneReserve.lean) joins the prologue to
`ProcessorSlots.result` at the actual `base+992` helper address. For a valid
vector with room for the request, it derives the helper's descriptor fields
from the constructed frame and returns to `base+83`, updating its copied count.
It proves both loaded images survive the preceding writes. The separate
[continuation](tests/ProcessorCloneResume.lean) executes ten instructions to
`base+131` when the reserved count matches the nonzero request. Its exact state
retains the shift's arbitrary overflow flag; it adds no source-memory premise.

[ProcessorCloneWithin.result](tests/ProcessorCloneWithin.lean) composes these
paths with size selection, the copy blocks and the shared return for 1–16
eight-byte elements within existing capacity. It derives the original caller
return word, restored RBX/RBP and RSP, original pointer and capacity, and the
increased count. Every destination byte equals the corresponding original
source byte, including overlapping source/destination intervals. All other
memory equals the precisely specified frame writes. Source separation from
those earlier frame writes and destination separation from the saved words
remain explicit. This is a bounded path of the routine, not a proof of its
allocation-growth or arbitrary-size behavior.

The statement also retains the copy body's full resulting state and bounds
all accesses to the descriptor, eleven read words, ten write words or the
copy intervals. Thirty-nine reservation, 27 continuation and 64 composed-path
mutations protect these processor statements. The
[Sail transfer](tests/SailCloneWithin.lean) covers a single execution across
the clone and helper images. Its 143 mutations protect the byte result,
footprint, return state and setup premises. The bounded witness supplies code
below 2 MiB and source/descriptor reads below 4 MiB, with the entire written
frame and destination between 2 and 4 MiB. It retains descriptor, source/frame
and destination/saved-word separation. Linux process setup and allocation growth
remain open. The zero-length and larger-copy paths are handled separately below.

[ProcessorCloneResume.zero](tests/ProcessorCloneResume.lean) executes the
seven-instruction continuation for a zero request. It follows the real branch
to the shared return at `base+300`, without shifting the count or reading the
source pointer. Its exact state and trace reject 23 statement mutations.

[ProcessorCloneZero.result](tests/ProcessorCloneZero.lean) joins the prologue,
existing-capacity helper, zero continuation and shared return. It proves the
complete final state, including vector upper-lane clearing, original caller
return word, restored RBX/RBP/RSP, unchanged descriptor values and the exact
frame writes. It requires a valid descriptor and the existing stack/code
separation premises, but no source or copy-destination bounds. The reservation
module now owns the shared stack readback and code-preservation lemmas used by
both the zero and nonzero paths. Fifty-seven mutations protect the normalized
zero-path statement, including the absence of a source-bound premise.

[SailCloneZero](tests/SailCloneZero.lean) transfers that same exact state and
bounds all accesses to the descriptor and frame. Its 129 mutations protect the
conditional result and bounded witness. The witness includes all eight bytes
of the caller return word within the readable address range; it retains valid
descriptor, separation and stack-limit premises. This closes the zero-request
case under those premises. The larger-copy path follows below; general
allocation remains open.

[ProcessorCopyLoop.result](tests/ProcessorCopyLoop.lean) executes the seven
instructions at bytes 408–438 for an arbitrary positive number of iterations,
ending at byte 439. Each iteration loads two 32-byte vectors before storing
them, advances RAX by 64 and compares it with RDX. The counter premises place
RDX after the last loop-entry counter and at or before the final counter, and
exclude counter overflow. They determine the iteration count; no loop-execution
contract is assumed.

The result specifies the exact recursively constructed state, the final RAX
and instruction address, and every unchanged register. In particular, it
preserves the vectors holding the first and last 64 source bytes for the
surrounding path. `iterate_memory` proves that every destination byte comes
from the original source and that memory outside the copied interval is
unchanged. This loop requires disjoint source and destination intervals;
addresses may still wrap in the processor's total-memory model. Code separation
protects the loaded 518-byte image. All data events are 32-byte accesses wholly
inside the corresponding source or destination interval.

Seventy-one processor statement mutations protect the normalized vector and
flag effects, recursion, loop bounds, original-source byte equation, register
frame, code preservation and footprint. [SailCopyLoop](tests/SailCopyLoop.lean)
transfers the execution under explicit state, page, feature and access premises.
Its bounded witness retains the counter and separation premises and places
code below 2 MiB, source reads below 4 MiB and destination writes in 2–4 MiB.
Seventy-three Sail mutations protect both statements. The following proofs
connect this internal loop to the larger-copy path and its caller.

[ProcessorCopyWide.result](tests/ProcessorCopyWide.lean) executes the complete
copy block from byte 361 to byte 300 for every byte length above 128. It
preloads the first and last 64 source bytes, follows the comparison and
alignment instructions, runs the loop and performs the saved endpoint stores.
The initial loop counter is `64 - destination % 32`, between 33 and 64;
the iteration count is `(length - 1 - initial counter) / 64`. The arithmetic
proof establishes termination without counter overflow and shows that the
middle copies and endpoint stores cover the whole destination interval.
Every resulting byte comes from the original source; bytes outside the
destination remain unchanged. Source/destination disjointness and loaded-code
separation are explicit modular-address premises. Fifty processor and 67 Sail
mutations protect the result, alignment state, counter bounds and witnesses.

[ProcessorCopyWideBody.result](tests/ProcessorCopyWideBody.lean) starts at
the actual size selector at byte 131 and continues through that block and
the shared native return. It specifies the complete final state, the original
caller return word, RSP advanced by 160, restored RBP/RBX and the three result
words. Stack separation proves that copying preserves those saved words.
Its 35 processor and 87 Sail mutations protect the byte equation, exact state,
selector entry, stack reads and setup conditions. The short-copy statements
retain their original overlap support.

[ProcessorCloneWide.result](tests/ProcessorCloneWide.lean) completes the
larger-request path from clone entry through the real reservation helper,
copy and caller return when existing capacity is sufficient. It covers more
than 16 eight-byte elements, with the request below `2^61` so multiplication
by eight does not wrap. It preserves the original pointer and capacity,
returns the increased element count, restores the saved registers and specifies
the full copy and reservation-frame memory effects. Source separation from
the frame writes connects the copied bytes to memory before clone entry.
The source and destination copy intervals must also be disjoint.

Seventy processor mutations, including the byte-count conversion, and 147 Sail
mutations protect this composition. [SailCloneWide](tests/SailCloneWide.lean)
transfers it under explicit system premises and supplies a bounded witness.
That witness derives the multiplication bound from its source-memory limit.
The short and large paths share the normalized copy/return contract and Sail
transfer infrastructure; the existing protected theorem statements are unchanged.
[ProcessorCloneCapacity.result](tests/ProcessorCloneCapacity.lean) unifies all
three request-size cases below `2^61` within existing capacity. Its exact
final state selects the zero, short or large result, and its common outcome
specifies the original-source byte equation, exact frame writes, result words,
caller return and restored registers. Source/destination disjointness is
required only above 16 elements, preserving the short path's overlap support.
Source/frame and copy-separation conditions are vacuous for zero requests.

Seventy processor and 150 Sail mutations protect this unified statement,
including both size boundaries and the conditional separation premise.
[SailCloneCapacity](tests/SailCloneCapacity.lean) provides the system transfer
and a bounded witness. The witness requires no source or destination address
bounds when the request is zero; its nonzero branch derives the multiplication
bound from the source-memory limit. The earlier short and large Sail statements
retain their signatures. The empty-vector allocation path below extends the
composition to one growth case. Linux process mappings and complete executable
verification remain open.

## Clone execution through allocation

[ProcessorCloneAllocate.result](tests/ProcessorCloneAllocate.lean) executes clone
entry, reservation, the resize wrapper and small-bin heap allocator, continuation,
copy and the real caller return for an initially empty vector requesting 1–128
eight-byte elements. It returns the selected block pointer, capacity exactly
`max 4 request` and the requested count. RSP advances by eight, RBX/RBP and the
original return word are restored, and every destination byte comes from memory
before clone entry. Outside the destination, the memory equation retains the
exact prologue, allocator, heap-metadata and descriptor writes.

The proof derives the allocator's pointer/count separation and continuation
reads from the clone frame. It needs 224 bytes of stack address room and a stack
limit at or below entry RSP minus 216. Heap metadata must preserve the outer
saved words, and the original source must miss all prologue and allocator stores.
Source/destination disjointness is required only above 16 elements. Code images
and their separation are explicit, including the wrapper and heap images in the
specified states after the actual earlier calls.

[ProcessorCloneImages.allocation_images](tests/ProcessorCloneImages.lean) derives
the wrapper, resize and heap image premises from images in the original memory.
It requires their bytes to miss the fifteen eight-byte stores made by clone
entry, slot-reservation entry and the wrapper's call. The proof follows those
concrete memory updates; it assumes no successful execution or later loaded
image. Shared byte/image preservation lemmas now also supply the existing clone
and reservation image proofs without changing their statements. Twenty-five
mutations protect the original images, all store addresses, code lengths and
the intermediate states. Heap validity and Linux executable loading remain
separate obligations.

[ProcessorCloneMetadata.metadata](tests/ProcessorCloneMetadata.lean) likewise
derives the five allocator metadata values from original memory: the local heap,
bin page, selected block, next free block and usage count. Its premise requires
each byte of those five words to miss the same fifteen frame stores. The heap
model owns the general `metadata_congr` lemma: equal TLS/size inputs and equality
of these five words suffice, even when other memory differs. Twenty-seven
mutations protect this comparison and the clone-frame word preservation.
This establishes preservation of the supplied metadata, not its validity or
ownership of the selected block.

`ProcessorRun.runM_memory` derives byte preservation outside all recorded stores
from the processor's step semantics, for arbitrary fetch functions, observers,
step counts and unspecified-value choices. `ProcessorSlotsAllocate` now owns
its shared read/store footprint and descriptor-word lemmas; the existing Sail
allocator statements retain their types. Twenty mutations protect the new byte
and descriptor-word boundaries. Another 87 protect the expanded clone result,
including the allocation writes, exact copy selection, capacity and footprint.

[SailCloneAllocate](tests/SailCloneAllocate.lean) transfers this execution using
the same 25,809-byte span from heap entry through the reservation helper. The
clone code also lies in this span. Its bounded witness constructs a Sail setup
with that executable span below 2 MiB and writes in 2–4 MiB, under explicit read,
copy, flag and MXCSR limits. It retains the execution theorem's heap, stack,
image and separation premises. Another 180 mutations protect both Sail statements.

This proves a bounded empty-vector success path. It does not prove heap ownership,
the selected block's size/alignment, nonempty resizing, larger allocations,
heap expansion, aborts, stack-overflow handling or Linux initialization. The
complete routine/loop count remains eight.

## Byte CMP and TEST extension

The patch adds two register forms: byte immediate `CMP` (`80 /7`) and
byte register `TEST` (`84 /r`). It reuses the existing scalar semantics
and byte-register mapping, including AH–BH without REX and SPL–DIL or
R8B–R15B with REX. It leaves unsupported memory forms and prefixes outside
these rows. No existing theorem statement or processor semantics changes.

[ProcessorByte](tests/ProcessorByte.lean) checks 15 exact encodings and
12 rejected byte sequences, including truncation, LOCK, prefixes, register
aliases and immediate boundaries. Two general theorems specify the full
micro-operation for every byte register: only CF, OF, ZF and SF are updated,
with no operand write, memory access, jump or undefined model value. The
model does not represent AF or PF. Nine statement mutations protect
these claims.

## MOVUPS extension

Two further rows decode legacy SSE `MOVUPS` (`0F 10 /r` and `0F 11 /r`),
including register-to-register and memory forms. They reuse the existing
`sseMove` semantics without modification: a 16-byte unaligned transfer,
with the upper vector lanes preserved. REX, SIB and displacement decoding
remain owned by the existing field decoder.

[ProcessorMovups](tests/ProcessorMovups.lean) checks 14 exact encodings and
13 rejected sequences. Three general equalities specify the entire load,
store and register-move micro-effects, including width, alignment, lane
order and absence of additional register writes. The
[expanded statements](tests/ProcessorMovupsClaims.lean) have twelve
mutations covering register extension, direction, signed displacement,
index selection, RIP-relative addressing, truncation, width, alignment,
lane order and upper-lane preservation. Three further coverage mutations
protect the now-complete `EnterCode.pushCode` list.

## VMOVUPS extension

Two VEX rows add `VMOVUPS` (`VEX.0F 10 /r` and `VEX.0F 11 /r`), using the
existing `Vec.move` semantics. Both 128- and 256-bit widths, two- and
three-byte VEX prefixes, register and memory forms are supported. These
writes clear vector lanes above the selected width. Stores change only
memory. Neither transfer requires natural alignment.

[ProcessorVmovups](tests/ProcessorVmovups.lean) checks 16 exact encodings
and 13 rejected sequences. Three general equalities specify the complete
load, store and register effects for every permitted register and both
widths, including aliasing. Sixteen
[statement mutations](tests/ProcessorVmovupsClaims.lean) protect VEX fields,
direction, width, addressing, reserved `vvvv`, the neighboring `VMOVUPD`
prefix, transfer size, alignment and upper-lane clearing. Three more coverage
mutations protect the decoding results for `Clone.code` and `IndirectCode.runsCode`.

## VANDPS extension

One VEX row adds `VANDPS` (`VEX.0F 54 /r`), reusing the existing bitwise
semantics. [ProcessorVandps](tests/ProcessorVandps.lean) checks nine exact
encodings and twelve rejected sequences. Two general theorems specify all
register and memory effects for every source and destination register and
both vector widths: bitwise AND, upper-lane clearing, an unaligned memory
read where present, and no other register or memory writes. The statements
include aliased operands. Fifteen
[mutations](tests/ProcessorVandpsClaims.lean) protect the operands, VEX fields,
addressing, transfer size, alignment and complete effects.

The Sail `vAndps` theorem proves the new decoder row sound for both widths
and register or memory sources. Its
[expanded row statement](tests/SailVandpsClaims.lean) has six mutations,
including the opcode, prefix, source selection, register extension, width
and reserved-field policy.

## 32-bit unsigned DIV extension

One register-only row adds `DIV r32` (`F7 /6`), reusing the existing scalar
semantics. [ProcessorDiv32](tests/ProcessorDiv32.lean) checks ten exact
encodings and eight rejected sequences, including accumulator aliases,
extended registers, ignored REX fields, prefixes and unsupported memory forms.
A general equality specifies the complete effect for all sixteen divisors:
EDX:EAX form the 64-bit dividend, quotient and remainder replace
RAX and RDX with zero-extended 32-bit results, four modeled flags become
unspecified, and the standard timing observer records the three input words.
The high-word guard is proved equivalent to a nonzero divisor and a quotient
that fits in 32 bits. No new fault-handling theorem is claimed.

Eighteen [statement mutations](tests/ProcessorDiv32Claims.lean) protect
these operands, widths, outputs, observations, undefined flags and the exact
guard. Three additional coverage mutations protect `Division.code32`.
The Sail `div32` theorem proves the row sound under the existing execution
premises, including the guard. Six [Sail mutations](tests/SailDiv32Claims.lean)
protect the opcode, width, register-only restriction, selector and length.

## TZCNT and VMOVMSKPD extensions

One legacy row adds 64-bit `TZCNT` (`F3 REX.W 0F BC /r`) for register and
memory sources. [ProcessorTzcnt](tests/ProcessorTzcnt.lean) checks nine exact
encodings and eleven rejected sequences. Two general equalities specify the
entire effects: the destination receives the trailing-zero count, CF reports
zero input, ZF reports zero result, and SF/OF are unspecified. Memory sources
read eight bytes without an alignment requirement. The other registers and
memory are preserved. Seventeen [mutations](tests/ProcessorTzcntClaims.lean)
protect the operands, widths, addresses, flags, access and absence of extra effects.

The Sail `tzcnt64` proof relates Sail's popcount-based CTZ algorithm to the
model's recursive count for arbitrary 64-bit words, including zero returning
64. It proves the flag identities and both operand forms. The new instruction's
`needs` classification uses the existing `.bmi` requirement (BMI1 and BMI2),
which is stronger than TZCNT's BMI1 requirement and is met by the runtime's
x86-64-v3 target. This changes feature classification only for the newly decoded
instruction. Seven [Sail mutations](tests/SailTzcntClaims.lean) protect that
premise, the prefix, width, opcode, operands and length.

After TZCNT, the next rejected encoding in `Compare.code` was `VMOVMSKPD`
at byte 278. One VEX row now decodes that register-only instruction at both
128 and 256 bits, reusing the existing sign-bit semantics.
[ProcessorMovmskpd](tests/ProcessorMovmskpd.lean) checks seven exact encodings,
including neighboring VMOVMSKPS, and eleven rejected sequences. A general
equality specifies every effect: the two or four 64-bit lane sign bits fill
the destination general register's low bits in lane order, with the remaining
bits zero. It has no vector, flag or memory writes. Eleven
[processor mutations](tests/ProcessorMovmskpdClaims.lean) and six
[Sail mutations](tests/SailMovmskpdClaims.lean) protect the encoding, operands,
widths, reserved fields, bit positions and complete effect. Three coverage
mutations protect the now-complete `Compare.code` list. The cumulative
processor suite now rejects 2,259 statement mutations, including the trace, LZCNT, unary, division, comparison, saved-state and resize checks.

## LZCNT extension

One legacy row adds 32-bit and 64-bit `LZCNT` (`F3 0F BD /r`, with
REX.W selecting 64 bits), using the existing scalar semantics.
[ProcessorLzcnt](tests/ProcessorLzcnt.lean) checks sixteen exact encodings
and fourteen rejected sequences. General effect equalities cover every
register pair, including aliases, and memory sources at both widths.
The 32-bit result clears the destination's upper half. CF reports zero
input, ZF reports zero result, SF/OF are unspecified, and memory sources
read four or eight bytes without an alignment requirement.
Twenty [statement mutations](tests/ProcessorLzcntClaims.lean) protect
these operands, widths, accesses, flags and complete effects. Three
additional mutations protect the complete `Unary.code` coverage claim.

The Sail `lzcntF` proof relates Sail's smear-and-popcount algorithm to the
model's leading-zero count for arbitrary inputs, including zero returning
the operand width. The feature vocabulary gains `.lzcnt`, defined by Sail's
`has_lzcnt` register. The `needs` classification applies it to LZCNT, and
both feature witnesses establish its enabled and disabled cases. The new
premise is necessary because the encoding executes BSR when LZCNT is
unavailable. Eight [Sail mutations](tests/SailLzcntClaims.lean) protect the
row, its feature premise, the feature's definition and its classification.
Existing instruction semantics and system/page premises remain unchanged.

## Complete integer-unary execution

[ProcessorUnary.result](tests/ProcessorUnary.lean) proves fetched-byte
execution of the 278-byte, 87-instruction `wasm::integer::unary` routine.
The result agrees with the current AnTT `unary_integer` equations for
every 64-bit RSI input and every low opcode byte of RDI. It covers both
zero tests, six count operations, wrapping, signed and unsigned extension,
and rejection of every other opcode. This is a third complete routine
execution proof, alongside `accepts` and relocation.

The [machine proof](tests/ProcessorUnaryMachine.lean) reuses the independent
model's proved symbolic executor. Fifteen certificates cover every feasible
path. Each certificate is checked in Lean's kernel against the program
decoded from the byte list used by the ELF checks. `Link.valid` transfers
the result to instruction fetch from memory. The certificates are proof
inputs checked against the code, not trusted block semantics or test traces.
The [arithmetic proof](tests/ProcessorUnarySpec.lean) connects the extracted
word functions to the generated AnTT equations, including 32-bit truncation
and the processor's population-count and leading-zero definitions.

The theorem requires the loaded image, entry RIP, a nonwrapping code range
and a nonwrapping eight-byte return slot. It returns to the original stack
word, advances RSP by eight, preserves all memory and all register locations
outside RAX, RCX, RDX, RSP, RDI, R8, R9, R11 and the four modelled flags.
Every nonempty data event is a read within that return slot. Zero-size events
retain the upstream safety predicate; no exact trace or unconditional
event-store-flag theorem is claimed. Nineteen
[statement mutations](tests/ProcessorUnaryClaims.lean) protect this boundary.
Mapped pages, instruction features, Sail system configuration and the
surrounding caller remain open composition obligations.

## Unary execution on Sail

[SailUnary.result](tests/SailUnary.lean) transfers the complete unary result
to the generated x86 Sail model. It uses the independently checked `walks`
and `carry` correspondence. The processor proof now retains instruction
membership for every event; its previously exported result is unchanged.
The resulting `Goes` derivation follows Sail steps without a fault and
relates the final Sail state to the state satisfying the AnTT result,
return, stack, memory and register-frame conditions. Its data-access
predicate permits only reads within the original return slot, with the
same exception for zero-size events.

The initial Sail state must satisfy `Rel`, which includes the system
configuration, address translation, registers and readable memory. The
image plus fourteen trailing bytes must occupy readable, executable pages.
The processor must supply the features needed at every address in the
image, and each byte of the return slot must be readable. These are explicit
premises, not conclusions about the Linux process.

`SailUnary.hosted` proves these conditions can hold: for each loaded input
state with the code and fourteen-byte padding below 2 MiB, the return slot
below 4 MiB, bit-valued flags and a 16-bit MXCSR, it constructs related Sail
initial and final states and a successful execution with the same result.
It reuses the upstream page-table and feature witness. This is a concrete
model construction, not an ELF-loading or physical-hardware theorem.
The expanded [conditional statement](tests/SailUnaryClaims.lean) and
[witness statement](tests/SailUnaryHostedClaims.lean) have thirty-eight
mutations protecting their assumptions, state relation and results.

## Complete 32-bit division execution

[ProcessorDivision32.result](tests/ProcessorDivision32.lean) proves fetched-byte
execution of the 232-byte, 80-instruction `Division.code32` helper against the
current AnTT `divide` equations. Both operands are truncated to 32 bits; the
low byte of RDI selects the operation. Zero divisors and signed minimum-value
division by minus one return the failure tag. Other opcode bytes follow the
helper's signed-remainder fallback, as the AnTT helper specifies; they are
not rejected by this routine.

Ten literal certificates in [the machine proof](tests/ProcessorDivision32Machine.lean)
are kernel-checked by `Sym.check` against the decoded bytes. `pre_chosen`
and `values_chosen` cover every pair of 64-bit input registers and every
opcode byte. The [arithmetic proof](tests/ProcessorDivision32Spec.lean)
connects the unsigned hardware quotient/remainder and sign adjustments to
the generated AnTT equations. There are no assumed callees, nonzero-divisor
premises or restrictions on the upper input bits. Every modeled DIV guard
is proved from the input cases; it is not added as an assumption. The proof
also covers the paths that return the runtime's failure tag.

The theorem assumes a loaded image, entry RIP and nonwrapping code and
return-slot ranges. It returns to the original eight-byte stack word,
advances RSP by eight, preserves all memory and every register outside the
explicit clobber list, and confines nonempty data events to reads within
the return slot. Every instruction event belongs to the loaded image.
Twenty-six [statement mutations](tests/ProcessorDivision32Claims.lean)
protect the inputs, arithmetic specification and execution boundary.
This is the fourth complete routine proof under the independent processor
model; the function-address and global-read results remain block proofs.

[SailDivision32.result](tests/SailDivision32.lean) transfers the same result
to the generated Sail model, retaining the initial `Rel`, readable/executable
image plus fourteen trailing bytes, instruction-feature and readable-return-slot
premises. `SailDivision32.hosted` constructs satisfying initial and final
Sail states when the code plus padding fits below 2 MiB, the return slot
fits below 4 MiB, flags are bit-valued and MXCSR fits in 16 bits. These are
model witnesses, not Linux-loader or physical-hardware proofs. Forty-five
additional [conditional](tests/SailDivision32Claims.lean) and
[witness](tests/SailDivision32HostedClaims.lean) mutations protect the Sail
boundary, including availability when the divisor is zero.

[SailReturn](tests/SailReturn.lean) now owns the common return-slot permission
argument and application of `carry` for unary and division. The two expanded
unary theorem statements and their thirty-eight mutations are unchanged.

## Complete 64-bit division execution

[ProcessorDivision64.result](tests/ProcessorDivision64.lean) proves the
279-byte, 85-instruction `Division.code64` helper against AnTT `divide`
with width 64 and sign threshold 2⁶³. It consumes the entire RSI and RDX
words and the low byte of RDI. The normalized helper opcode convention,
zero-divisor failure, signed-overflow failure and signed-remainder fallback
are the same as for the 32-bit helper.

Ten independently checked path certificates establish the complete fetched-byte
execution with no assumed callees or restrictions on the operands. The result
includes the exact success payload, failure tag, return address, stack advance,
memory preservation, register frame and image membership. RSI is preserved on
every path. Every nonempty data event reads within the original eight-byte
return slot. Twenty-six [statement mutations](tests/ProcessorDivision64Claims.lean)
protect these guarantees, including full-width inputs, the 2⁶³ sign threshold
and RSI preservation. Both division proofs share the exact generated AnTT
equations through [ProcessorDivisionSpec](tests/ProcessorDivisionSpec.lean).

[SailDivision64](tests/SailDivision64.lean) uses the same return-slot bridge
as unary and 32-bit division. It proves conditional Sail execution and a
constructed model witness under the explicit page, feature, state, address,
flag and MXCSR premises described above. Forty-five additional
[conditional](tests/SailDivision64Claims.lean) and
[witness](tests/SailDivision64HostedClaims.lean) mutations protect these
boundaries. Actual Linux process setup and caller composition remain open.
This is the fifth complete routine proof under the independent processor
model and the third routine with these Sail execution and witness theorems.

## Complete integer-comparison execution

[ProcessorComparison.result](tests/ProcessorComparison.lean) proves fetched-byte
execution of the 296-byte, 94-instruction `wasm::integer::compare` helper.
RAX contains the Boolean result of the current AnTT `compare` equations
for the low opcode byte of RDI, the full RSI/RDX operands and the full RCX
sign threshold. The theorem covers every input word and opcode byte; it does
not restrict RCX to 2³¹ or 2⁶³. Opcode bytes outside 70–78 use the helper's
unsigned greater-or-equal fallback, including the normal code 79. This
routine returns a Boolean, not a success/failure tag.

Twenty-four certificates in [the machine proof](tests/ProcessorComparisonMachine.lean)
cover both sign-comparison branches and every operation path. `condition_chosen`
proves input coverage, `pre_path` discharges each symbolic precondition, and
`value_path` connects the computed register value to AnTT. The proof checks
the decoded bytes with the independent symbolic executor and assumes no
callees. It returns through the original eight-byte stack word, advances
RSP by eight and preserves memory, RDX, RDI and all registers outside the
explicit clobber list. Nonempty data events read only that return slot;
every instruction event belongs to the loaded image. Twenty-eight
[statement mutations](tests/ProcessorComparisonClaims.lean) protect input
generality, the sign threshold, result, return and access boundaries.

[SailComparison](tests/SailComparison.lean) carries the result through the
shared return-slot bridge. Its conditional theorem and hosted witness retain
the same explicit system, page, feature, address, flag and MXCSR limits as
the other leaf proofs. Forty-eight additional
[conditional](tests/SailComparisonClaims.lean) and
[witness](tests/SailComparisonHostedClaims.lean) mutations protect those
statements. The caller must still establish its operand width, sign threshold
and normalized comparison opcode; its surrounding execution is not proved
here. This is the sixth complete native routine/loop proof and the fourth
routine with these Sail execution and witness theorems.

## Complete signed-constant decoder execution

[ProcessorConstant.result](tests/ProcessorConstant.lean) proves the complete
108-byte, 37-instruction `wasm::integer::constant` routine against the current
AnTT `constant_bits` equations. It covers empty input, both terminal-byte
cases and arbitrary finite continuation chains. Recursive calls execute the
same independently decoded image; there is no assumed recursive-callee contract.
The result uses 64-bit wrapping arithmetic, including negative terminal groups.
This helper computes a value; it does not validate signed-LEB128 encodings.

The theorem assumes the input bytes at RDI, their length in RSI, sufficient
stack space above R15, and separation of the writable frame from input and
code. The frame count includes the extra empty call when every input byte has
its continuation bit set. With entry stack pointer `sp`, stores stay in
`[sp + 8 - 32*frames xs, sp)`. Stack reads may also use the original eight-byte
return word. The result restores RBX, advances RSP by eight, returns through
that original word and preserves every byte outside the frame. Input
preservation follows from these memory effects and the stated separation.
All instruction events remain within the loaded image, and non-stack reads
are bounded to the supplied input addresses.

The [machine](tests/ProcessorConstantMachine.lean),
[block](tests/ProcessorConstantBlocks.lean) and
[state/frame](tests/ProcessorConstantState.lean) lemmas compose the actual
PUSH, CALL, POP and RET operations. The continuation proof quantifies over
all unspecified shift-overflow values and shows that ADD overwrites the flag
before it can affect the result. Thirty-five
[statement mutations](tests/ProcessorConstantClaims.lean) protect the result,
stack guard, frame size, code/input separation, memory effects and recursion.

[SailConstant](tests/SailConstant.lean) transfers the same result through the
complete Sail simulation under explicit state-relation, page, feature and
access-permission premises. Its hosted theorem constructs a bounded setup
with code and its fourteen-byte padding below 2 MiB, the writable frame
within 2–4 MiB and readable input addresses below 4 MiB. Sixteen
[Sail mutations](tests/SailConstantClaims.lean) protect these boundaries.
This is the seventh complete routine/loop proof. The actual caller, stack
allocation, Linux loading and process setup remain open.

## Complete unsigned LEB128 decoder execution

[ProcessorLeb128.result](tests/ProcessorLeb128.lean) proves the complete
161-byte, 56-instruction `wasm::leb128::decode` routine against the current
AnTT `unsigned` equations. The bound in RDX is at most 2³². Empty input,
out-of-bound terminal bytes, exhausted bounds and recursive rejection all
return EAX = 0. Successful decoding returns EAX = 1, the exact value in
RDX and the consumed width in RCX. It preserves RBX, every other register
outside the explicit clobber list, the original return word, input bytes
and memory outside the writable stack interval.

Every recursive call executes the same independently decoded image.
The proof follows the bound's division by 128 and proves that combining
seven-bit groups does not wrap the 32-bit result. The width is positive
and no larger than the input length. SHR leaves its overflow flag
unspecified before CALL; the callee's stack subtraction overwrites it.
The return-side SHL similarly leaves overflow unspecified until ADD.
Both execution proofs quantify over every permitted unspecified value.

The general theorem uses a proof depth with
`bound ≤ 128^(depth+1)` and reserves `32*(depth+1)` bytes including the
original return word. [ProcessorLeb128.u32_result](tests/ProcessorLeb128.lean)
specializes the entry bound to 2³² and the depth to four, yielding the
AnTT `u32_prefix` result with five stack frames. With entry RSP = `sp`,
stores stay in `[sp + 8 - 160, sp)` and stack reads may extend through
`sp + 8`. The theorem requires sufficient space above R15, a nonnegative
signed stack pointer, readable input and separation of the writable frame
from input and code. It does not execute the surrounding `decode_u32` or
`read_u32` caller wrappers or prove their entry conditions.

The two decoders share [byte, stack and prologue lemmas](tests/ProcessorDecoder.lean).
Their instruction-step proofs still decode their own ELF-matched byte lists.
The signed-constant theorem statements retain their previous guarantees.
Sixty-seven [general](tests/ProcessorLeb128Claims.lean) and
[u32-specific](tests/ProcessorLeb128U32Claims.lean) statement mutations protect
the unsigned result, bounds, frame, register restoration and event footprint.

[SailLeb128](tests/SailLeb128.lean) supplies conditional Sail execution and
a bounded model witness with the same result. Thirty-one mutations protect
its state relation, instruction features, pages, access permissions and
address bounds. The witness puts code and its fourteen-byte padding below
2 MiB, the writable frame within 2–4 MiB and readable input below 4 MiB.
Actual caller setup, Linux loading, stack-overflow handling and the full
executable remain open. This is the eighth complete routine/loop proof.

## Interpreter immediate decoding through the native callee

[ProcessorImmediate.result](tests/ProcessorImmediate.lean) connects the
59-byte, eleven-instruction `InstructionCode.immediateCode` block to the
complete unsigned decoder. It loads the input pointer and length from
RSP + 72 and RSP + 80, sets the u32 bound, executes CALL and the recursive
decoder, then follows the caller's return path. There is no callee-behavior
hypothesis. Both code images are required only in the initial memory;
their preservation across stack stores is derived.

Rejection reaches block offset 2,287 with RAX and R10 zero. Success retains
the exact value in RDX/R9/RBP and consumed width in RCX, with RAX/R10 one.
The original opcode byte at RSP + 168 selects offset 59 for opcode 17
and offset 218 otherwise. The proof stops at these continuation entries;
it does not execute the selected direct or indirect call.

The result restores the block's original RSP, preserves RBX and the
registers outside the explicit clobber list, and preserves all memory
outside `[sp - 160, sp)`. Input preservation follows from the stated
separation. Events read only the supplied input bytes, descriptor words,
opcode byte and bounded stack words; stores stay within the stack frame.
Every executed instruction belongs to the caller or decoder image.
Forty [statement mutations](tests/ProcessorImmediateClaims.lean) protect
the input layout, relative call target, branch targets, values and effects.

[SailImmediate](tests/SailImmediate.lean) transfers the composed execution
using a memory image spanning both code lists. The span contains 50,039
bytes; this does not assert execution correctness of the intervening code.
Its hosted witness places the span and fourteen-byte padding below 2 MiB,
the writable stack frame and caller fields within 2–4 MiB, and readable
input below 4 MiB. Thirty-four Sail mutations protect the conditional and
hosted statements. Actual interpreter entry, process setup and the rest
of instruction dispatch remain open. The complete routine/loop count
remains eight.

## Extended coverage and correspondence

The [extended coverage record](tests/processor_extended_coverage.tsv) proves
all 100 outcomes again. It finds 5,477 instructions in 26,006 supported
bytes; 98 lists totaling 25,794 bytes decode completely. All 22 lists
previously blocked by MOVUPS are complete. VMOVUPS also completes `Clone.code`,
VANDPS completes `IndirectCode.runsCode`, 32-bit DIV completes `Division.code32`,
TZCNT plus VMOVMSKPD complete `Compare.code`, and LZCNT completes `Unary.code`.
All 261 exported processor claims and their 13,320 declarations pass con-leche
in verified mode. These counts establish decoder coverage and preserve the
eight routine/loop execution proofs and the function-address, global-read, call-boundary
and reservation, resize and small-bin heap paths; they do not prove execution
correctness of the other lists.

The patch proves `SailX86.cmpImmByte`, `testRegByte`, `movupsLoad`,
`movupsStore`, `vexUpsLoad`, `vexUpsStore`, `vAndps`, `div32`, `tzcnt64`,
`vMovmskpd` and `lzcntF`, installs their row-soundness
proofs, and rebuilds the general `decode_refines`, `simulates` and `walks`
chain. The generated Sail models
remain unchanged. The separate
[statement/axiom record](tests/sail-extended-report.txt) preserves the eleven
upstream statements and records the eleven instruction-family additions plus
the unchanged floating-point packing statement, 87 legacy and 192 VEX decoder
rows, and the extended sample-encoding hash. Fifty-seven Sail statement
mutations protect the added families and the packing theorem. Sail's system, state-relation,
access and feature premises still apply.

Con-leche independently accepts all 23 reported claims, the seventy-six runtime execution and witness claims
and their 35,839 declarations in verified mode. These include the general `simulates` and
`walks` theorems, decoder refinement, enabled/disabled state witnesses,
encoding checks, and call-contract corollaries. The runner exports the names
from the checked statement/axiom record and the runtime modules, including
every dependency. All 138 extended Compose/SailX86 modules and 110 runtime
proof modules also pass Lean-checker replay, which uses Lean's own kernel.
The combined Sail suite rejects 3,166 statement mutations. Each runtime witness
discharges its premises for a constructed model setup; establishing the
correspondence for the actual Linux process remains open.

The full export originally exhausted con-leche's fixed reduction fuel at
`SailX86.Fp.components`. The patch now changes only that theorem's proof:
a direct concatenation identity replaces the final arithmetic certificate.
Its sign, exponent bound, arbitrary mantissa, result and axiom report are
unchanged. Six [statement mutations](tests/SailFloatClaims.lean) protect that
boundary. The checker, its fuel and all floating-point definitions remain
unchanged. Nanoda still overflows its stack on the revised full export with one thread
and the maximum macOS process stack. Con-leche supplies the successful
independent replay.

## Remaining decoder gaps with the extension

The remaining gaps are final two-byte `UD2` instructions in two incomplete lists.
The instruction was identified with Apple's LLVM disassembler; the formal
evidence is the extended Lean decoder's rejection of the actual bytes.

| Encoding family | Lists | Examples: code list and byte offset |
|---|---:|---|
| `UD2` | 2 | `Clone.slotsCode + 175`, `ResizeOrAbort.code + 37` |

A successful execution theorem through an unsupported instruction cannot
hold under this decoder. Further whole-runtime execution verification
requires extending the independently checked decoder and semantics and
re-establishing the corresponding Sail proofs. An intentional trap such
as `UD2` additionally needs an explicit fault specification or a proof
that the verified entry conditions cannot reach it. Marking a gap as
complete, ignoring a suffix, or replacing an instruction with an assumed
block effect would not discharge these obligations.

## Remaining connections

The native execution proofs start with code and inputs already in
the model's total byte memory. The caller must establish the input
representations and bounds. The independent `accepts` proof establishes the
AnTT result and permitted read locations; it does not identify its entire
ordered trace with the older block model. Relocation assumes the initial ELF
image, valid relative records, and a writable segment disjoint from code and
the table.

The native Mac Sail checks reproduce the pinned baseline and reviewed
extension, including generated-file digests, exact statement/axiom reports
and independent replay. The runtime execution theorems retain explicit
page permissions, system configuration, instruction features and initial
state relations. Their hosted witnesses construct bounded model setups;
establishing those conditions for the actual process remains open.

Linux loading, physical processor behavior, process I/O, allocation,
cleanup, the remaining native routines and the compiler's documented
verification gaps also remain outside the established end-to-end proof.
The runtime is not fully formally verified.
