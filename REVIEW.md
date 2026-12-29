# Reviewing the runtime proofs

The central question is whether a WebAssembly Core 1.0 binary, its
providers and a batch of requests produce the specified result or first
failure. Start with [`command`](src/main.rt) and its
[AnTT contract](specs/Lib.antt). The contract begins with bytes and
parsed requests in memory. The unconfined `main` handles files, parsing
CLI options, output formatting and process exits outside that contract.

## Phase 3 review

Phase 3 closed on 28 December 2026 when the project owner confirmed
completion of the independent review.
The [review checkpoint](https://github.com/saggl/rattle-wasm-runtime/tree/a827db5e652e452d814a6441429840fa7baee937)
and [its CI run](https://github.com/saggl/rattle-wasm-runtime/actions/runs/52271574195)
identify the source and build used for the review package. The tested
executable had SHA-256
`8ce261666efae99a7d3ebccb554a76c4d6f3bef817c21b84d4702dba02d5aac4`.
The [native assumptions](README.md#native-code-and-trusted-components)
remain open. Later compiler builds require a fresh comparison.

The [first Rattle Foundation comparison](https://github.com/saggl/rattle-wasm-runtime/actions/runs/52276782910/job/161666900787)
reproduced that digest with the pinned compiler. Preview 4 accepted the
same source, specifications and proofs, but its executable had SHA-256
`2a625e613a11a3cab24aba393fc2a5dc8f31cc89e54e6a40ba35d5843df031f9`.
Keep the two builds separate when reviewing disassembly and call targets.

## Phase 4: independent argument and relocation execution

[ProcessorArguments.result](tests/ProcessorArguments.lean) now follows all
32 instructions of the 93-byte `wasm::execute::accepts` routine in the
independent processor model, including fetch from the loaded bytes. Trace
the input registers and byte/word representations through `scan`, the
two failure returns and `finish`. The specification is generated from the
existing AnTT argument equations by [the runner](tests/processor_proof.py).
Review `accepts_eq` as well as the final theorem.

[ProcessorRun.run_loaded](tests/ProcessorRun.lean) connects the finite byte
decoder to memory fetch at every step. Its store premise preserves the
code image. For `accepts`, the proof establishes that every event is a
non-store. Check that the return uses the original stack word and that
the expanded [protected statement](tests/ProcessorClaims.lean) includes
memory, RSP and saved-register preservation. Seven altered statements
are rejected, and con-leche checks the theorem's exported dependencies.

`ProcessorArguments.traced` retains the same premises and adds the exact
permitted read locations and instruction-image membership. Follow `Readable`
through `scan`: each consumed parameter permits one byte read, each consumed
argument permits an eight-byte read, and every return uses the original stack
slot. `readable_of_index` connects those slices to the public `Reads` footprint.
Twenty-four [trace mutations](tests/ProcessorArgumentsTraceClaims.lean) protect
the footprint, input representation, result, return and saved registers.

The model has total byte memory and modular addresses. Input lists must
match that memory, and their lengths must fit the 64-bit counters. Mapped
pages, canonical addresses, ELF loading and the caller's establishment of
these premises are separate obligations. The older `Arguments` proof's
exact read trace has not yet been connected to this independent trace.

[SailArguments](tests/SailArguments.lean) carries this result through the
independently replayed Sail simulation. Check that the input and return-slot
page premises cover every byte of the proved footprint. Its separate witness
constructs a related Sail state with code below 2 MiB and readable input/stack
ranges below 4 MiB, retaining the flag and MXCSR constraints. Thirty-one
conditional and thirty-one hosted-statement mutations protect the setup and
result. The original argument theorem remains unchanged, and the witness does
not establish those premises for a Linux process.

[ProcessorRelocate.result](tests/ProcessorRelocate.lean) now follows all
12 instructions of the startup relocation loop from the loaded bytes.
The conclusion uses the original `Relocate.applyRows` specification.
Inspect [the memory bridge](tests/ProcessorMemory.lean): its read and
write lemmas require the complete access to fit in the 64-bit address
space. In `scan`, the table remains in the unchanged prefix while writes
are applied in order, including overlapping destinations. The loop exits
because its live RSI equals the table end, not because a bound forces it
to stop. Its frame preserves RSP and every general register except RAX,
RCX, RBX, RSI and RDI; the last three have specified final values.

Check `misses` and `run_loaded` together: the store footprint proved by
the loop preserves every byte fetched as an instruction. The expanded
[relocation statement](tests/ProcessorRelocateClaims.lean) protects the
load-bias generality, record stride and order, unchanged bytes, register
frame, final RSI and RIP, whole-store bound and observer. Nine altered
types are rejected, and con-leche replays these processor claims in
verified mode. Mapped pages, canonical addresses, the initial ELF image,
and the rest of `_start` remain separate obligations.

The stronger [relocation trace](tests/ProcessorRelocateTraceClaims.lean) preserves
that statement and adds table-only nonempty reads and instruction-image membership.
Review `Accesses`, the two loads in `body`, the advancing table interval in `scan`,
and the generic `ProcessorRun.run_inside` proof. Eighteen trace mutations and six
generic image-membership mutations protect the added results.
[SailRelocate](tests/SailRelocate.lean) uses these bounds to discharge Sail's
per-access permissions from readable table and writable segment premises.
Its result retains the exact ordered update, memory frame, register frame and
exit. The hosted witness puts code below 2 MiB and writable destinations within
2–4 MiB, with the usual flag and MXCSR constraints. Fifty-three Sail statement
mutations protect the conditional result and witness. This supplies a model
witness, not a Linux loader proof or execution of the rest of `_start`.

[ProcessorResolution.resolves](tests/ProcessorResolution.lean) follows both
branches of the internal function-address block. Trace the loaded stack
slots to the imported count and table pointer, then the 16-byte pair or
local-index subtraction. Its `Layout` must identify the imported table
already represented by memory; it establishes no page permissions. The
proof ends at the next block, preserves memory and the stated register
frame, and uses the generated AnTT `func_addr` specification. Seventeen
[statement mutations](tests/ProcessorResolutionClaims.lean) protect that
boundary and layout. The surrounding call path still needs composition.

[ProcessorGlobal.reads](tests/ProcessorGlobal.lean) follows both bounds checks
in the internal global-read block. Trace the stack-loaded instance position
to the reference pointer/count at offsets 144/160, then the global-value
pointer/count at RBX offsets 32/48. Check the 16-byte reference and 8-byte
value strides. Failure must preserve R13 and exit at `base + 71`; success
must load R13 and exit at `base + 233`. The layout preserves the reference
metadata in the specification, although this block reads only its index.
Twenty-seven [statement mutations](tests/ProcessorGlobalClaims.lean) protect
these premises and conclusions. Memory is unchanged and no store events
occur. The successor blocks remain unproved here.

The stronger `traced_resolves` and `traced_reads` statements additionally bound
all data reads and instruction addresses. Check each `addresses` list against
the loads in `prefix_run`, the imported/indexed path, and the successful global
read. Six word locations suffice for function addresses and eight for global
reads. These are conservative sets: locations beyond a failed bounds check
remain in the set. Forty-eight new processor mutations protect the trace
boundaries without changing the existing result or layout statements.

[SailResolution](tests/SailResolution.lean) and [SailGlobal](tests/SailGlobal.lean)
require read permission for all eight bytes of each listed word. Their hosted
witnesses place code and padding below 2 MiB and require each listed word below
4 MiB. Check the original AnTT outcomes, both failure continuations of the
global read, memory preservation and register frames in the expanded Sail
claims. The four statements have 124 mutations. These witnesses establish a
bounded model setup; they do not prove the actual caller's layouts or pages,
or execution after the selected continuation.

The [native call-boundary proofs](tests/ProcessorCall.lean) cover setup through
`CALL` and the separate result continuation. Compare the expanded exact-state
[entry](tests/ProcessorCallEnterClaims.lean) and
[continuation](tests/ProcessorCallResumeClaims.lean) contracts with all 22
instructions of `Resolution.callCode`. `load_store` establishes that the
setup's earlier writes do not alter its later source words, including under
modular addressing. Check the return word at RSP minus eight, the relative
callee address, all stack field offsets and the low-32-bit status comparison.
The image-separation premise must include every store, including `CALL`.
The two contracts reject 62 mutations. They make no callee assumption and
assert no relationship between the setup's final state and the continuation's
initial state. That relationship still needs a proof of the intervening call.

The [stack readback statements](tests/ProcessorCallStackClaims.lean) expose
the saved return address, stack arguments, copied budget and continuation
result words. Their eighteen mutations check offsets, widths and whether a
value comes from the original or final memory. The readback lemmas add no
entry assumptions and preserve modular-address generality.

[SailCall](tests/SailCall.lean) transfers these exact outcomes with per-byte
read and write permissions. Its bounded model witnesses derive image
separation from code below 2 MiB and writable words in 2–4 MiB. The Sail
statement checks protect these setup requirements and final-state relations;
the processor statement checks expand the shared exact-state definitions.
Neither the target's next instruction nor the selected continuation is executed
by these proofs.

[ProcessorSlots](tests/ProcessorSlots.lean) covers reservation when the current
capacity suffices. Trace the capacity/count loads, unsigned subtraction and
comparison to the count update and return. `Room` requires an ordered count
and capacity and a request within the remaining capacity. `growth` connects
the written word to a natural-number sum with no wrap. The shared
`ProcessorRun.word_write` readback lemma also serves the call-stack proofs.

The input image retains all 177 original bytes. Check that the event bound is
24 bytes, so this path cannot reach resizing, overflow or the unsupported
`UD2`. Code separation covers the whole image, and return separation covers
every byte of the original stack word. Thirty-five processor mutations protect
these conditions and the expanded exact state. [SailSlots](tests/SailSlots.lean)
adds conditional execution and a bounded model witness with forty-five further
mutations. Its feature premise follows the executed prefix, while page
permissions cover the full image plus padding. This partial path proves no
backing-allocation ownership or behavior of the resize/overflow branches.

The [resize continuation](tests/ProcessorSlotsResumeClaims.lean) starts at
offset 126 in an arbitrary returned state. Check the descriptor pointer at
RSP+32, saved request at RSP+24, saved capacity at RSP+16 and return word at
RSP+40. The final state advances RSP by 48 and retains the pointer, capacity
and count writes in order. `ResumeSeparate` protects only reads occurring
after a descriptor write; `ResumeCodeSeparate` covers all three stores and
the full image. The exact instruction-address set excludes every call and
the trap suffix. The growth corollary adds the capacity premise explicitly.
Forty-one new processor mutations protect these statements.

The two Sail continuation statements add forty-six mutations. Their model
witness retains stack separation, places code below 2 MiB and writable
descriptor words in 2–4 MiB, and derives code separation from those bounds.
Neither the processor nor Sail statement establishes that an allocator call
returns, preserves the saved words, or produces the pointer in RAX. These
remain obligations for composing the two native paths with the actual callee.

The [empty-vector setup](tests/ProcessorSlotsEnterClaims.lean) separately
follows thirty instructions through `CALL`. Check the zero count/capacity
and nonzero request premises, the natural stack bounds used to justify the
signed comparison, and the descriptor-read separation from earlier writes.
The exact state includes all six allocator argument registers, the saved
request/descriptor/capacity, pushed return address and relative callee target.
`wanted_size` proves the capacity is `max 4 request` without restricting the
request's word value. Forty-four processor mutations protect this boundary.

The Sail setup and witness add fifty-two mutations. Their footprint includes
the call's return-address write; their page premises retain the complete image
and padding. The target's first instruction is outside these executions.
This establishes setup for an empty descriptor, leaving allocation behavior
and caller/callee composition open.

The [general growth setup](tests/ProcessorSlotsEnterGrowthClaims.lean) adds
valid nonzero-capacity descriptors. Review the three `GrowthRoom` inequalities:
count fits in capacity, the request exceeds spare capacity, and count addition
does not wrap. `growth_branch` and `growth_carry` derive the machine guards from
these inequalities. `full_capacity_exact` follows the conditional moves, and
the [capacity statement](tests/ProcessorSlotsGrowthCapacityClaims.lean) fixes the
maximum of four, the required count and saturating capacity doubling. RDX must
retain the original capacity. The empty-vector theorem keeps its original type;
its capacity effect now follows from the shared general proof.

Forty-seven processor and fifty Sail mutations protect this extension. Both
Sail statements retain the original page, feature and access requirements.
These are call-setup results; they do not discharge the allocator's contract
or its possible failure paths.

The [stack readback claims](tests/ProcessorSlotsStackClaims.lean) check both
setup states, including the pushed return address and original caller's return
word. Their shared proof uses disjoint offsets modulo 2⁶⁴; it adds no stack
bound. The [count claim](tests/ProcessorSlotsCountClaims.lean) separately needs
all eight bytes of the descriptor count to miss all four stack writes.

[Returned input recovery](tests/ProcessorSlotsReturnedInputsClaims.lean)
expands `Saved`: the supplied state restores RSP by eight and retains the five
words needed by the continuation. Check every slot offset and which memory
snapshot it preserves. The [growth claim](tests/ProcessorSlotsReturnedGrowthClaims.lean)
derives `ResumeRoom` from these words and the caller's nonoverflowing count
addition. It supplies no allocator execution or successful allocation.

[resumes_saved](tests/ProcessorSlotsResumeSavedClaims.lean) applies the actual
fetched-byte continuation proof after those postconditions hold. It still
requires the return PC, loaded image and separation of descriptor writes from
code and subsequent stack reads. Check its original count, capacity bound,
caller return word and final RSP against the initial caller state. Seventy-one
mutations protect these six statements. They do not establish that the allocator
returns or that other caller memory survives it.

The [resize rejection statement](tests/ProcessorResizeClaims.lean) covers a
count or byte product outside the signed allocation-size limit. Trace RCX
and R8 through the 32,768 fast checks, signed-count rejection and unsigned
division. `product_pre` proves the division guard and its comparison from
the natural-number product; a wrapped product is not an adequate replacement.
The two literal path certificates return the error tag and zero payload
without calling the heap. Their register frame, unchanged memory, return
address, stack increment and event footprint are explicit.

The complete 172-byte symbol is compared with the ELF and has its own
protected decoding record. Twenty-three execution and three coverage
mutations protect this addition. [SailResizeClaims](tests/SailResizeClaims.lean)
and [its witness](tests/SailResizeHostedClaims.lean) add fifty-five mutations
covering the rejection condition, result and system premises. The successful
allocation paths and `resize_or_abort` remain outside these proofs; this does
not discharge the saved-state obligations above.

The [heap-entry statement](tests/ProcessorResizeEnterClaims.lean) takes an
empty buffer, eight-byte elements and `0 < count < 2^60` through both size
checks to the actual heap entry. Review the external labels for the LEA
at byte 111 and jump at byte 124, and the ELF target comparison. RSI must
contain the natural product, RDX the original alignment, and RSP and memory
must be preserved. The trace has no data access; a stack-bound premise
would unnecessarily restrict this theorem. Twenty-one processor and
fifty-one [Sail](tests/SailResizeEnterClaims.lean)/[witness](tests/SailResizeEnterHostedClaims.lean)
mutations protect the exact boundary. No heap instruction is executed and
no allocation postcondition is assumed or discharged.

[ProcessorHeap.result](tests/ProcessorHeap.lean) follows the small-bin heap
success path. Trace the loaded TLS slot, bin index, page and block through
`run_prefix`, `run_selected` and `run_finish`, then inspect `raw_exact`.
The SHR overflow flag is unspecified; `select_run` must quantify over every
choice and prove that TEST overwrites it before branching. The two metadata
writes must preserve code and the original return word. `bin_spec` connects
the word computation to natural ceiling division; `metadata` distinguishes
the unconditional modular increment from a natural increment under a bound.
The full image and the heap data-symbol displacement are matched against the ELF.

The expanded [processor statement](tests/ProcessorHeapClaims.lean) and its
arithmetic/metadata statements have 52 mutations; coverage adds three per
runner. [SailHeap](tests/SailHeap.lean) adds 94 mutations for conditional
execution and the bounded model witness. Check each byte permission and
retain the final state relation. The bounded witness does not describe the
actual Linux TLS slot when R14=0. Initial heap layout, ownership, allocation
size/alignment guarantees and fallback execution remain unproved. This adds
a partial path, not a seventh complete routine.

[ProcessorResizeHeap.result](tests/ProcessorResizeHeap.lean) composes resize
and the small-bin allocator without a callee postcondition. Check that the
natural byte count, alignment, R14, stack and memory facts establish the
heap entry conditions, then follow `Isa.Link.runM_append` with the shifted
unspecified-value sequence. The output must return through the original
stack word and retain the exact two metadata writes and register frame.
Forty-five statement mutations protect this combined result.

[SailResizeHeap](tests/SailResizeHeap.lean) uses the original memory's 4,044-byte
span containing both images. Its `inside` lemma proves that either original
instruction footprint lies in that span. Bytes in the gap are unrestricted;
the proof must not replace them with a fabricated instruction stream.
The Sail permissions cover the span and fetch padding, and the two state
relations remain visible. Another 112 mutations protect these conditional
and bounded-model claims. Heap initialization, ownership and the aborting
wrapper remain separate obligations.

[ProcessorResizeOrAbort](tests/ProcessorResizeOrAbort.lean) follows the wrapper's
stack check and `CALL`, then separately the success continuation. Check the
signed comparison's bounds, the sixteen-byte stack displacement and the exact
return word. Its helper lemmas establish memory, register and return-slot
readback without assuming anything about the callee.

[ProcessorResizeOrAbortAllocate.result](tests/ProcessorResizeOrAbortAllocate.lean)
composes those runs with the proved resize/heap path. Loaded resize/heap bytes
and layout values refer to the explicit memory after the wrapper's call-stack
write. Follow preservation of the wrapper image, inner return and outer
return through the two heap writes. Check both shifted unspecified-value
sequences in `runM_append`. The final memory retains all three writes and RAX
contains the selected block. The 105 processor mutations protect these
expanded statements; another 140 protect the conditional Sail transfer and
bounded witness. The actual ELF checks match all 39 wrapper bytes and its
resize, stack-overflow and out-of-memory targets. The two failure paths and
`UD2` delivery remain unproved; this is still a partial success path.

[ProcessorSlotsAllocate](tests/ProcessorSlotsAllocate.lean) composes reservation,
the actual resize wrapper and allocator, and the final descriptor updates.
In `allocated`, check that an empty vector produces a capacity between four
and 128, the wrapper's stack check is justified, and every saved word survives
the actual call and heap writes. `SavedSeparate` protects the four saved stack
words and the descriptor count. The proof establishes `ProcessorSlots.Saved`
instead of assuming it.

In `result`, follow those facts through `returned_inputs` and `resumes_saved`.
The final memory includes all ten stores, the descriptor count equals the
original request, and the original caller's return word is preserved. The
156 expanded processor mutations protect both statements. The Sail transfer
uses the original 25,809-byte memory span, with instruction events confined
to the proved paths; 188 further mutations protect its explicit setup and
bounded witness. Heap ownership, allocation size/alignment and the remaining
paths still require proofs.

[ProcessorCopy](tests/ProcessorCopy.lean) follows the two scalar loads and
stores in the clone helper, from byte 157 to byte 300. Check that both source
words come from the original memory before the first store. `memory_spec`
uses modular intervals, permits source/destination overlap and preserves all
bytes outside the destination. Its bounds are inclusive at eight and sixteen.
The 37 mutations protect both this byte equation and the expanded execution
state, including flags and the code-separation premise.

[ProcessorCopyVector](tests/ProcessorCopyVector.lean) follows the VEX paths
at bytes 464 and 491, with 16–32 and 32–64 byte ranges. Check all eight lanes
of each vector register: the selected low lanes come from the original source
and the rest are zero. The two stores retain their original loaded values
even when destination ranges overlap. The 47 processor mutations protect
both widths and every lane. The scalar and vector Sail transfers add 76 and
112 mutations for the exact result, feature/page requirements and bounded
witnesses. None of these proofs selects the block from the routine entry or
executes the shared return and larger copy loop.

[ProcessorCopyLarge](tests/ProcessorCopyLarge.lean) follows the twelve-instruction
64–128-byte path from byte 361 through the comparison and four stores to byte
300. Its four loads all precede those stores. Review `write64_spec` and
`memory_spec` for the two adjacent 32-byte stores and the overlapping endpoint
ranges. The byte equation still uses the original source. Its 62 processor
and 142 Sail mutations protect the four vector registers, flags, exact
memory result and the setup premises. This remains an internal path proof.

[ProcessorCopyReturn](tests/ProcessorCopyReturn.lean) checks the shared return
separately. Follow its six stack loads through the three result registers,
RBP/RBX restoration and RET. `upper` clears exactly the six upper lanes of
each of the first sixteen vector registers; it preserves all other locations.
The final RSP is the entry RSP plus 160, and RIP is the original word at offset
152. Twenty-five processor and 66 Sail statement mutations protect these
properties. This block proof does not establish the preceding caller layout.

[ProcessorCopyFinish](tests/ProcessorCopyFinish.lean) connects the scalar
copy to that return. Inspect `loaded` for both stores preserving every code
byte and `stack_word` for all bytes of the six saved stack words. Trace the
unknown instruction values through `Isa.Link.runM_append`; the return starts
with the copy's actual memory and the shifted value stream. `Outcome` relates
the final result words and return address to the original memory while
retaining the byte-copy equation. Its 41 processor and 99 Sail mutations
protect the connection, including stack separation and both access footprints.
The bounded Sail witness retains the stack separation premise. The proof
starts at the scalar block, so it leaves caller layout, allocation and path
selection open.

[ProcessorCopySelect](tests/ProcessorCopySelect.lean) supplies the size-selection
trace from byte 131, including the comparisons that exclude the sub-word arms.
Check lengths 8, 16/17, 32/33 and 64/65 against the selected targets and the
final comparison flags. Its 25 mutations protect the selector independently
of subsequent instructions that overwrite those flags.

[ProcessorCopyBody](tests/ProcessorCopyBody.lean) connects selection, copying
and return for 8–128 bytes. In `outside`, check modular distances and the
entire store span, then follow each decoded block's access list into
`CopyAccess`. Its bound includes the access size; an in-range start address
alone is insufficient. `copied_memory` relates every selected block to the
original source, which supplies code preservation and all saved stack words.
`runM_append` carries the actual states and shifted unknown-value streams
through both joins. Forty processor and 97 Sail mutations protect these
properties and the explicit setup conditions. The following proofs supply
frame construction, existing-capacity reservation, the zero-length exit and
the larger-copy path. Allocation growth remains open.


[ProcessorCloneEnter](tests/ProcessorCloneEnter.lean) derives the actual clone
frame before the slot call. Check the first three stores against
`DescriptorSeparate`: the descriptor is read only after those writes. Follow
`stacked`, `loaded`, `filled` and `checked` to the normalized final state.
The 136-byte frame plus two pushes and the CALL consume 160 bytes. `stack`
checks both descriptor copies, saved registers, count and return addresses;
`loaded_image` excludes all ten stores from the clone bytes. The CALL target is
`base+992`, and its saved return is `base+83`. Fifty-seven processor and 128
Sail mutations protect these statements. The shared signed-comparison lemma
must retain both the nonnegative bound and the order premise. The bounded
Sail witness supplies a writable frame but retains descriptor separation;
it does not establish a Linux stack or execute the helper.

[ProcessorCloneReserve](tests/ProcessorCloneReserve.lean) reads the helper's
count, capacity and return word from the prologue frame. Check that its code
separation includes both the clone and the helper at `base+992`, and that its
room premise bounds count addition. The helper's return reaches `base+83`.
[ProcessorCloneResume](tests/ProcessorCloneResume.lean) then executes the actual
count check, nonzero branch, shift and address calculation. The shift's
undefined overflow bit must remain arbitrary at the correct step index.

[ProcessorCloneWithin](tests/ProcessorCloneWithin.lean) joins entry, reservation,
continuation and the bounded copy/return proof for 1–16 elements. Trace the
saved-stack readback and original-source preservation into `Outcome`; source
bytes must exclude all preceding frame stores. Destination writes must preserve
the saved descriptor, registers and return word. The full copy-body outcome
remains in the processor result alongside the normalized caller-facing result.
The 130 new processor mutations and 143 Sail mutations protect these contracts.
The Sail witness spans both loaded code images and still requires the stated
separation and existing-capacity conditions. It proves neither allocation growth
nor the larger-copy path; the zero-length case follows below.

[ProcessorCloneZero](tests/ProcessorCloneZero.lean) composes the zero-request
path without source-memory premises. Trace the seven-instruction continuation
through its taken branch at byte 112 to byte 300, then the shared return.
`exact_state` normalizes every register and frame write; `restores` identifies
the original descriptor, caller return and saved registers. The shared
`ProcessorCloneReserve.stack` and `loaded_image` lemmas now serve both paths.
The 80 new processor and 129 Sail mutations cover this branch, complete final
state, absence of source-bound restrictions, footprint and setup premises.
Check that the hosted stack range includes the caller's full return word and
that the output memory retains the prologue writes even for an empty request.

[ProcessorCopyLoop](tests/ProcessorCopyLoop.lean) proves the internal loop
at bytes 408–438. Trace both vector loads before both stores in
`ProcessorCopyLoopMachine.pair`, then the counter increment and unsigned
branch. The normalized `pair_registers` statement records both vectors,
upper-lane clearing and all comparison flags. The recursion statements and
`iterate_run` connect those actual instructions across every iteration.
The last-entry and final-counter inequalities select the terminating
iteration; the final counter must fit in 64 bits.

In `iterate_memory`, check how disjoint modular intervals preserve original
source bytes across earlier stores. Unlike the preloaded short-copy blocks,
this statement does require source/destination separation. The arithmetic
identities only reorganize modular addresses; they add no alignment premise.
The register frame preserves the endpoint vectors needed by the surrounding
path. Seventy-one processor and 73 Sail mutations protect these statements,
including recursion, code separation, full access spans, state relations and
bounded setup witnesses. The loop ends at byte 439.

[ProcessorCopyWideMachine](tests/ProcessorCopyWideMachine.lean) connects the
preloaded endpoint vectors and actual alignment instructions to that loop.
Check `count_bounds` at both alignment extremes and at lengths just above
128. [ProcessorCopyWideSpec.memory](tests/ProcessorCopyWideSpec.lean) proves
coverage by the middle copies and saved endpoint stores. It reasons about
modular intervals, without adding a non-wrapping address premise.
[ProcessorCopyWide](tests/ProcessorCopyWide.lean) combines the byte equation,
execution trace and code preservation. Fifty processor and 67 Sail mutations
protect the setup, count, result and bounded witness.

[ProcessorCopyWideBody](tests/ProcessorCopyWideBody.lean) follows the actual
size selector through copying and the shared return. Check that stack-word
preservation is derived from copy separation and that the caller return word
comes from the original entry memory. Its 35 processor and 87 Sail mutations
protect the final state, result words, restored registers and all access spans.
`ProcessorCopyFinish.Copied` names the normalized copy/return contract shared
with the existing short-copy proofs; their protected statements remain identical.

[ProcessorCloneWide](tests/ProcessorCloneWide.lean) composes the real prologue,
reservation call, continuation, large copy and return. The request must exceed
16 elements and be below `2^61`; existing capacity must contain it. Trace the
byte-count conversion and distinguish source separation from the prologue's
frame writes from source/destination disjointness during copying. The final
memory equation uses the original source and retains the exact frame writes
outside the destination. Seventy processor and 147 Sail mutations protect
these claims. The bounded Sail witness derives the size bound from its memory
limit. Its shared transfer and setup proofs preserve the existing short-path
statements. Allocation growth remains outside this composition.

[ProcessorCloneCapacity](tests/ProcessorCloneCapacity.lean) combines the zero,
short and large cases without changing their proofs or protected statements.
Review both branches of its exact-output expression, the common normalized
outcome and the trace embedding for the zero path. Its request bound is
`<2^61`, and source/destination disjointness applies only when the request
exceeds 16 elements. Seventy processor and 150 Sail mutations protect the
unified contracts. In [SailCloneCapacity.hosted](tests/SailCloneCapacity.lean),
check that zero requests need no source or destination address bounds. The
shared setup proof discharges their copy permissions and code separation
vacuously; nonzero requests retain the existing bounded-memory requirements.
Mutation checks protect both zero-length disjunctions and prevent an added
positivity premise from excluding the zero case.

[ProcessorCloneAllocate](tests/ProcessorCloneAllocate.lean) connects the empty-vector
allocation result to clone entry and copying for 1–128 elements. Review
`stack_room` at the 224-byte stack boundary and the stack limit of entry RSP minus
216. `stack_separation` derives the allocator's descriptor/count and continuation
read conditions from the actual prologue addresses. `saved_words` must preserve
the original request, RBX/RBP and outer return word across the heap metadata writes;
its metadata separation is an explicit premise.

Follow `ProcessorRun.runM_memory` from `Isa.Link.step_mem` through the step-count
induction. It requires each recorded store to miss the queried byte, using modular
address differences; it adds no non-wrapping address premise. The allocator's
shared `locations` proof supplies the store footprint used by `preserves`.
Twelve mutations protect this generic byte theorem and eight protect the final
descriptor words. The existing allocator Sail statement fixtures must still pass
after their read/write definitions move to the processor layer.

Check `capacity_size`, the original-source preservation in `copied_outcome`, and
the exact copy branch in `finished`. The source must miss every earlier write;
source/destination disjointness applies only above 16 elements. The final statement
exposes the restored caller state, capacity `max 4 request`, complete byte equation
and bounded footprint. Its 87 mutations include all loaded-image and separation
premises, the allocator's state snapshots and metadata writes, and both copy paths.
The 180 Sail mutations additionally protect the original memory image, page and
feature premises, permissions, relation and bounded setup. These proofs do not
establish ownership or block size/alignment, and the bounded witness retains the
execution theorem's structural premises.

[ProcessorCloneImages](tests/ProcessorCloneImages.lean) discharges the three
intermediate loaded-image premises from original-memory images and separation.
Trace its fifteen store addresses through clone entry, `growthMemory` and
`entry_memory`, especially the final call write at entry RSP minus 224.
The image lemmas preserve arbitrary image bytes using modular address
differences. The expanded statement checks protect the 39-, 172- and 392-byte
images and distinguish the wrapper-entry state from the inner-call state.
The earlier execution statements remain unchanged; this does not establish
Linux loading or the heap's structural invariants.

[ProcessorCloneMetadata](tests/ProcessorCloneMetadata.lean) applies the same
frame-byte proof to all eight bytes of the five metadata words. Check the
dependent lookup order in `ProcessorHeap.metadata_congr`: TLS pointer, bin entry,
page free-list head, the selected block's link and page usage. Its reference
state retains the computed allocator registers and substitutes only the original
memory. Twenty-seven mutations protect the registers, offsets, widths, complete
read/store sets and returned equalities. No nonzero, ownership or free-list
validity fact follows merely from preserving these values.

[ProcessorUnary.result](tests/ProcessorUnary.lean) proves the complete
278-byte, 87-instruction unary routine with the reviewed processor extension.
In [the machine proof](tests/ProcessorUnaryMachine.lean), `linked` connects
the decoded instructions and branch labels to the original bytes.
`checked_paths` kernel-checks fifteen literal symbolic-execution certificates;
`valid_path` applies the upstream `Sym.check_sound` and `Link.valid` theorems.
There are no assumed callees. Review `condition_chosen` and `pre_path` to
check exhaustive input coverage, including invalid opcodes and both sides
of the signed-extension boundary. The argument is the entire RSI word;
only the low byte of RDI selects an operation.

[ProcessorUnarySpec](tests/ProcessorUnarySpec.lean) relates the processor's
word operations to the current AnTT equations, generated by the existing
translator with the arithmetic helpers from `lean/Integer.lean`.
Inspect the population-count induction, truncation lemmas and leading-zero
formula, then follow the path outputs through `output_chosen` to `result`.
The expanded [statement](tests/ProcessorUnaryClaims.lean) has nineteen mutations
protecting the loaded bytes, input generality, nonwrapping ranges, result,
return, stack, memory, register frame and access bounds. Every nonempty
data event is a read within the original eight-byte return slot. The theorem
does not constrain the store flag of zero-size events or prove an exact
trace. Sail page, feature and system premises and the caller's establishment
of the entry conditions remain separate obligations.

[SailUnary.result](tests/SailUnary.lean) applies the Sail correspondence to
this routine. Review the retained `Image.Runs` facts in `result_in_image`,
the readable-return-slot argument and the application of `SailX86.carry`
in the shared [SailReturn](tests/SailReturn.lean) bridge.
`Goes` records the related steps and absence of faults; the final `Rel`
connects the abstract register and memory result to Sail. The hypotheses
still require the initial relation, readable/executable image plus fourteen
bytes, instruction features and readable return slot. `SailUnary.hosted`
constructs a satisfying model setup under explicit 2 MiB/4 MiB address,
flag and MXCSR limits. It does not construct an operating-system process.
Thirty-eight additional statement mutations protect these two boundaries.

[ProcessorDivision32.result](tests/ProcessorDivision32.lean) proves the complete
232-byte, 80-instruction division helper. Trace its ten kernel-checked
certificates through `checked_paths`, `valid_path`, `pre_chosen` and
`values_chosen`. Both RSI and RDX are truncated to 32 bits, while RDI's low
byte selects the operation. Zero divisors and signed overflow return a
failure tag; opcode bytes other than 109, 110 and 112 follow the AnTT
helper's signed-remainder fallback. Do not describe those bytes as rejected.
The [arithmetic proof](tests/ProcessorDivision32Spec.lean) connects unsigned
hardware division and sign corrections to the generated AnTT equations.
No callee contract, nonzero-divisor premise or upper-bit restriction is
assumed. Twenty-six [statement mutations](tests/ProcessorDivision32Claims.lean)
protect these inputs, specification parameters, failure and success outputs,
return, stack, memory, register frame and event bounds. Every instruction
event lies in the loaded image; nonempty data events read only the original
return slot. Caller setup and process-level assumptions remain separate.

[SailDivision32](tests/SailDivision32.lean) carries the same result to Sail
through that bridge. Its conditional theorem retains the initial relation,
code-page permissions including fourteen trailing bytes, instruction features
and readable return slot. The hosted theorem constructs a model under the
same 2 MiB/4 MiB, flag and MXCSR limits as unary. Forty-five additional
statement mutations protect both theorem boundaries, including the absence
of a nonzero-divisor premise. The bridge refactor preserves both expanded
unary statements and their existing mutation checks.

[ProcessorDivision64.result](tests/ProcessorDivision64.lean) extends that
coverage to the complete 279-byte, 85-instruction helper with unrestricted
64-bit operands. Its ten certificates follow the same branch structure,
but all magnitude and sign-correction arithmetic is 64-bit. Check the 2⁶³
threshold and full-width inputs in the [expanded statement](tests/ProcessorDivision64Claims.lean).
RSI is preserved: `shapes` checks its input-valued postcondition on every
certificate, and `execute_path` includes it in the register frame.
Twenty-six new mutations protect the processor result. Both widths now
import one [generated AnTT specification](tests/ProcessorDivisionSpec.lean);
the previously protected 32-bit statement is unchanged.
[SailDivision64](tests/SailDivision64.lean) adds conditional execution and
hosted-witness results with forty-five further statement mutations. Its
setup and loader limitations match the other two Sail routine proofs.

[ProcessorComparison.result](tests/ProcessorComparison.lean) proves the entire
296-byte, 94-instruction comparison helper. Follow its 24 checked certificates
through the sign-branch and opcode selection in `condition_chosen`, then the
precondition and value lemmas. RDI contributes only its low opcode byte;
RSI, RDX and the RCX sign threshold remain unrestricted 64-bit words. RAX
returns the Boolean AnTT result. Codes outside 70–78 follow the unsigned
greater-or-equal fallback, rather than a failure path. Check RDX and RDI
preservation in `shapes` and `execute_path`. Twenty-eight
[processor statement mutations](tests/ProcessorComparisonClaims.lean) and
fifty Sail statement mutations protect these guarantees and the
conditional/hosted Sail boundaries. Caller normalization and process setup
remain separate obligations.

Review [ProcessorConstant](tests/ProcessorConstant.lean) against the 108 bytes
in [Constant.code](lean/Constant.lean), rather than the older handwritten
block model. The runner regenerates its bytes and AnTT equations from the
same sources used by the existing ELF and runtime checks. Follow the empty,
positive, negative and recursive paths. The recursive case must use the
proved execution of the same image, including CALL's return-address store
and the final POP/RET, without a callee hypothesis.

Check that `frames [] = 1`, including the empty call after an all-continuation
input. The writable interval is `[sp + 8 - 32*frames xs, sp)`, while reads
may extend through the caller's return word. Trace preservation of the saved
RBX and return address across the child's frame, the original input bytes,
and all memory outside the parent frame. The signed stack comparison must
follow from the natural stack bounds. The shift's unspecified overflow value
must disappear when ADD overwrites flags; it is not assumed to be zero.
Thirty-five [processor mutations](tests/ProcessorConstantClaims.lean) protect
these statements and the byte/frame recursion equations.

[SailConstant](tests/SailConstant.lean) adds conditional execution and a
bounded model witness, retaining the native result and frame. Sixteen
[mutations](tests/SailConstantClaims.lean) protect state relation, instruction
features, pages, access permissions and the hosted bounds. These results do
not establish that a real Linux caller supplies the input layout, stack
space or processor setup, and they do not make this value helper an encoding
validator.

Review [ProcessorLeb128](tests/ProcessorLeb128.lean) against the 161 bytes
in [Leb128.code](lean/Leb128.lean) and the regenerated AnTT `unsigned`
equations. Follow empty input, terminal success and rejection, an exhausted
bound, recursive rejection and recursive success. The result tag must be
exactly zero or one; on success check both RDX's value and RCX's width.
The recursive CALL must use the proved child execution without a callee
hypothesis. Check the `bound / 128` step, the five-frame u32 corollary,
32-bit group combination and preservation of the parent's saved words.

Trace the arbitrary SHR overflow value across CALL into the callee's stack
subtraction, and the arbitrary SHL overflow value into ADD on return. Neither
value may be fixed by an assumption. Inspect the shared
[decoder stack lemmas](tests/ProcessorDecoder.lean), then compare the signed
and unsigned loaded-byte results with their protected statements. The 67
new processor mutations protect the general and u32-specific contracts;
31 Sail mutations protect their conditional execution and hosted bounds.
These results do not execute the caller wrappers or establish Linux setup.

Review [ProcessorImmediate](tests/ProcessorImmediate.lean) against
`InstructionCode.immediateCode`. Check the pointer and length loads at
RSP + 72/+80, the callee at block base minus 49,980, and the return address
at block base plus 25. The proof must derive the callee's five-frame stack
bound, input representation and loaded image from the original caller
state. Follow the actual decoder result through the return, preserving
the original opcode at RSP + 168. Rejection goes to offset 2,287; opcode
17 selects offset 59 on success, and other opcodes select offset 218.
Check RBP's zero extension against the decoder's proved u32 value bound.

The [expanded contract](tests/ProcessorImmediateClaims.lean) has forty
mutations. Inspect the 160-byte writable frame and the instruction-event
membership in both images. [SailImmediate](tests/SailImmediate.lean) uses
a 50,039-byte image spanning the two lists; it proves only the actual
trace within that span. Thirty-four further mutations protect its state,
page, feature, permission and bounded-witness premises. No continuation
call or Linux setup is established by these theorems.

Before extending these proofs to another routine, consult the
[independent coverage audit](PROCESSOR.md). It checks all 100 code lists
used by the ELF tests. The pinned baseline records gaps in 39 lists; the
reviewed processor extension reduces that to two.
For each claim, trace `scan` from the exact literal bytes to either full
consumption or the first rejected encoding. A supported prefix proves
neither the semantics of its unexamined suffix nor a complete execution.
The representative protected statements reject altered byte and
instruction counts and any change between completion and a decoder gap.

Review the twenty-two-file [processor patch](tests/processor.patch) separately
from the pristine upstream tree. Follow its eleven new decoder rows through
the general Sail family proofs, `legacyAlu_ok`, `legacyCompiled_ok`,
`legacyRare_ok`, `vexVMoves_ok`, `vexOther_ok`, `vexMasks_ok`, and `SailX86.simulates`.
The existing instruction semantics, register/memory relation and upstream
theorem types are unchanged. The proof-only rewrite of `SailX86.Fp.components`
uses the natural value of a bit-vector concatenation, avoiding the reduction
fuel failure in the original arithmetic certificate. Its exponent premise
and arbitrary mantissa must remain unchanged. Six
[SailFloatClaims](tests/SailFloatClaims.lean) mutations protect the statement.
The Sail runner exports all 23 names in its checked statement/axiom record
and the seventy-six runtime execution and witness claims. Con-leche accepts their 35,839
declarations in verified mode, including `simulates`, `walks`, state witnesses
and call-contract corollaries. The feature vocabulary now also includes LZCNT;
review its meaning and the extended enabled/disabled witnesses. The new TZCNT
form uses the existing `.bmi` feature premise;
review its added `needs` case alongside the decoder row. [ProcessorByteClaims](tests/ProcessorByteClaims.lean) and
[SailByteClaims](tests/SailByteClaims.lean) protect the byte aliases,
immediates, lengths and flag-only effects. The runners reject nine and six
altered byte statements respectively. [ProcessorMovupsClaims](tests/ProcessorMovupsClaims.lean)
and [SailMovupsClaims](tests/SailMovupsClaims.lean) add twelve and six mutations
for both MOVUPS opcode directions, addressing, 16-byte unaligned transfers
and preservation of upper vector lanes. Three additional coverage mutations
protect `EnterCode.pushCode`. [ProcessorVmovupsClaims](tests/ProcessorVmovupsClaims.lean)
and [SailVmovupsClaims](tests/SailVmovupsClaims.lean) add sixteen and six
mutations for VEX widths, reserved fields, register aliases, address decoding,
transfer effects and upper-lane clearing. Three more coverage mutations protect
the complete `Clone.code` and now-complete `IndirectCode.runsCode`.
[ProcessorVandpsClaims](tests/ProcessorVandpsClaims.lean) and
[SailVandpsClaims](tests/SailVandpsClaims.lean) add fifteen and six mutations
for the bitwise operation, three operands, VEX fields, widths, memory effects
and upper-lane clearing. The Sail statement expands the complete decoder row;
changing its referenced row definition must not silently change the claim.
[ProcessorDiv32Claims](tests/ProcessorDiv32Claims.lean) and
[SailDiv32Claims](tests/SailDiv32Claims.lean) add eighteen and six mutations
for register DIV: dividend halves, aliased divisors, quotient/remainder outputs,
zero extension, undefined flags, timing observations, the exact nonzero and
quotient-fit guard, and decoding. Three coverage mutations protect the complete
`Division.code32` list. The successful Sail execution theorem requires that
guard; it does not prove fault delivery for invalid division.
[ProcessorTzcntClaims](tests/ProcessorTzcntClaims.lean) and
[SailTzcntClaims](tests/SailTzcntClaims.lean) add seventeen and seven mutations
for 64-bit trailing-zero count, flags, memory reads and the BMI feature premise.
Trace the popcount/count identity, especially its zero-input case.
[ProcessorMovmskpdClaims](tests/ProcessorMovmskpdClaims.lean) and
[SailMovmskpdClaims](tests/SailMovmskpdClaims.lean) add eleven and six mutations
for sign-bit extraction, lane order, output width and VEX restrictions. Three
coverage mutations protect the complete `Compare.code` list.
[ProcessorLzcntClaims](tests/ProcessorLzcntClaims.lean) and
[SailLzcntClaims](tests/SailLzcntClaims.lean) add twenty and eight mutations
for both widths, aliases, zero extension, flags, memory reads and the explicit
LZCNT feature. Trace the smear/popcount identity for zero and nonzero inputs,
and check `Need.holds`, `needs`, `boot` and `bare` together. Three coverage
mutations protect the complete `Unary.code` list.
Compare both coverage records: a newly complete list has a decoding proof, not a new whole-routine execution proof.

The [execution statement checks](lean/ExecutionClaims.lean) expand the helper
premise of `Evaluate.result` and the allocation, live-buffer preservation and
step-contract premises of `Execution.result`. They also protect
`Run.checkedEntry`, including rejection and the code-size bound. Thirty-eight
mutations cover these three statements. Thirteen additional command mutations
protect the mode byte, provider stride, installation premise, stack offsets,
return address, input bytes, request list, page budget and both directions of
reply recovery. The runtime suite now rejects 94 mutations across fourteen
statement types. A timeout or elaboration failure is not accepted as a
mutation rejection: the runner requires a type mismatch. The contracts and
their remaining assumptions are unchanged.

## Trace a claim

The runtime [memory statement checks](lean/MemoryClaims.lean) protect
`Constant.result`, `Load.result`, `Write.effect`, `Clone.effect` and `Clone.result`.
Their 37 mutations preserve both the useful guarantees and the explicit limits:
signed constant values and stack frames, load width/fuel and read permissions,
write fallback bytes and the 32-bit address boundary, disjoint copy ranges,
and the allocator's preservation of the live predicate. The write theorem does
not acquire an extra premise that the entire destination slice fits below
2³². A timeout or recursion-limit error does not count as a rejected mutation;
the runner requires a type mismatch. Definitions shared with these statements
still need separate review, and their handwritten block semantics remain a
trust boundary pending independent native execution proofs.

| Question | Where to start | What to check |
|---|---|---|
| Which bytes pass validation? | [`CheckedModule.decision`](tests/CheckedModule.v.in), [`CoreModule.valid`](tests/CoreModule.v) | Compare the grammar, index bounds and extra typing conditions with the [Core 1.0 recommendation](https://www.w3.org/TR/2019/REC-wasm-core-1-20191205/). Check both directions, including rejected encodings. |
| Which report can the program return? | [`RuntimeCorrectness.from_prepared`](tests/RuntimeCorrectness.v), [`MixedBatch.batch`](tests/MixedBatch.v) | Follow the same provider plan from bytes through startup and all requests. Inspect the hypotheses on argument words, capacities and budgets. |
| Which executions does that cover? | [`MixedCalls.observed` and `without_fuel`](tests/MixedCalls.v), [`Reference.action`](tests/Reference.v) | Trace a return, trap and live fuel cut through suspended callers. Compare a terminal resource failure with a live cut. Follow a loop back edge through `next_action` and `productive` to [`CombinedStore.diverges`](tests/CombinedStore.v). Check which paths the pairing permits. |
| What differs from WasmCert v1.0? | [`CoreNumbers.calculation`](tests/CoreNumbers.v), [`MemoryLoads`](tests/MemoryLoads.v.in) | Check the explicit rules for 36 numeric operations and five signed loads against Core, especially NaNs, signed zero, shifts and sign extension. |
| What can a guest observe or change? | [`CapabilitySafety.guards`](tests/CapabilitySafety.v), [`ReadIsolation`](tests/ReadIsolation.v), [`MixedAllocation`](tests/MixedAllocation.v) | Check permission changes during linking, imported memory aliases, overlapping segments and what survives a startup trap. |
| How much fuel suffices? | [`FuelReplay.all_limits` and `minimum`](tests/FuelReplay.v), [AnTT fuel proof](proofs/Fuel.antt) | Check the first fault across shared limits, including zero and the maximum. Distinguish default per-call allowances and the effect of a saturated step count. |

## Check the connections

1. Follow one equation through [the Coq translation](tests/wasmcert_proof.py)
   and [the Lean comparison](tests/lean_proof.py). For example, trace
   `write_bytes` from [Linear.antt](specs/Linear.antt) to
   [`StoreViews.write_read`](tests/StoreViews.v.in) and
   [`Write.effect`](lean/Write.lean). Check indexing, subtraction, default
   values and the representation of vectors. Each kernel checks its own
   statements. The translation and shared primitives still need review.
   For calls, compare [the Coq cycle](tests/RuntimeCycle.v.in) with
   [the Lean cycle](lean/Cycle.lean). Trace the last operand and
   last caller through `resume_project`. Follow a direct call and an
   indirect type mismatch through [RuntimeInstruction.dispatch](tests/RuntimeInstruction.v.in).
   Trace `local.tee` and a write to an imported global through
   `RuntimeInstruction.variables`. Check where `slot` gets its bound
   after earlier calls have changed the store.
   In [RuntimeOperands.result](tests/RuntimeOperands.v.in), trace the
   operand order of `select` and an integer division by zero. Check how
   `typed` obtains both operand widths and how `integer_pair` rules out a
   successful floating-point operation after a failed integer operation.
   Compare [RuntimeFloat.conversion](tests/RuntimeFloat.v.in) with
   [CoreFloat.trunc_raw_step](proofs/CoreFloat.antt). Check the widening
   step, how the Coq translation interprets `truncate` and what
   `RuntimeOperands.fallback` does with a second operand on a trap.
   For signed zeros and NaNs, trace both orders through `extreme_exact`.
   In [RuntimeMemory.result](tests/RuntimeMemory.v.in), trace a store to
   an imported memory after growth. Follow the offset through `read_exact`
   and `offset`, then compare the byte order and bounds checks in `write`.
   Check why replacing a slot on a failed growth leaves the store intact.
   In [RuntimeControl.result](tests/RuntimeControl.v.in), trace a
   `br_table` default target through nested blocks. Compare the label
   retained for a pending `end` with the one kept for a loop. Check
   how `step_fit` bounds the depth at a loop entry and how
   [MixedCalls.raw_execution](tests/MixedCalls.v) carries that bound
   through calls and returns. Check that the host index comes from the
   [loader](tests/MixedLinking.v) and the one-result bound comes from
   [the typed control stack](tests/StructuredExecution.v).
   In [RuntimeBatch.exact](tests/RuntimeBatch.v), follow a provider
   start, a main start that traps as expected and a later call to the
   provider. Check which store and budget reach that call. Compare
   `RuntimeBatch.run` with `EntryExecution.run` on a rejected argument
   and a zero fuel limit. Confirm that `RuntimeCorrectness.invoke` uses
   the runtime loop for all three entry points.
2. Compare the disassembly of the tested executable with the block
   semantics in Lean. [`check_native_code`](tests/decoder.py) checks ELF
   symbol bytes and relative call targets. Compare the load mappings
   and the records read by the loop in `_start` with the hypotheses of
   [`Relocate.result`](lean/Relocate.lean). Inspect register widths, flags,
   stack and heap assumptions, and the contracts for calls out of each
   routine. Trace a provider name through [`Invoke.Visit.dispatch`](lean/Invoke.lean),
   [`Lookup.result`](lean/Lookup.lean) and [`Compare.result`](lean/Compare.lean).
   Check the stride, the low 32 bits of each tag and the overlapping
   final load. Compare the actual registers and stack words at each
   installer call with [`Transfer.result`](lean/Transfer.lean). Check how
   [`ProviderCall.result`](lean/ProviderCall.lean) uses the branch address
   and R12 to select the record. Trace all four exits from
   [`Invocation.reached`](lean/Invocation.lean) through
   [`Wrapper.result`](lean/Wrapper.lean). Inspect `Invocation.Contracts`,
   especially the store representation, preservation of unread inputs
   and the request handler's result. Compare the 56-byte request layout
   and [`Request.item`](lean/Request.lean) with both `request_id` rules.
   Trace a zero-argument call and a global read through
   [`Export.item`](lean/Export.lean). Check the kind byte, the packed
   index and the first matching name. Follow a re-export through
   [`Resolution.item`](lean/Resolution.lean) to the actual arguments of
   `run`. In [`RequestLoop.command`](lean/RequestLoop.lean), check how
   each call or global read changes the next iteration. Trace a resize,
   a later failure and a successful batch with an empty output sink.
   Check the returned vector against [`Results.report`](lean/Results.lean)
   and the stack words assumed preserved by `Invocation.leave` against
   each call and store.
   Follow the single-call obligation into [`Execution.command`](lean/Execution.lean).
   Check a rejected argument, a host function and a Wasm body in
   [`Run.checkedEntry`](lean/Run.lean). Compare the slot allocation and
   the source and destination ranges in [`Clone.result`](lean/Clone.lean)
   for zero, one and seventeen arguments. Check that the selected
   `add_slots` uses eight-byte elements and that the middle loop leaves
   no gap for any destination alignment. Trace the shared and default
   allowances through `Run.limit` and `Run.saturation`. Compare the
   160-byte copies and the byte at offset 40 with
   [`Evaluate.result`](lean/Evaluate.lean). Use [`Entry.trace`](lean/Entry.lean)
   to distinguish zero fuel from a terminal step spending the last unit.
   Inspect the initial frame and preservation assumptions in
   `Execution.prepared` and the single-step premise in `Evaluate.contract`.
   Compare the [seven blocks of `cycle`](lean/CycleCode.lean) with
   [`CycleDispatch.selected`](lean/CycleDispatch.lean) and
   [`Cycle.dispatch`](lean/Cycle.lean). Check an out-of-range input
   offset, an empty body and a final instruction. Check the width of
   the opcode independently of the two words holding the immediate slice.
   Follow [`Step.result`](lean/Step.lean) into [`Resume.result`](lean/Resume.lean)
   for both an empty and a nonempty caller stack. Compare `Resume.caller`
   with the memory preserved by a resize. In the output path, check
   [`OutputMemory.effect`](lean/OutputMemory.lean) against the buffer
   and descriptor addresses before and after the write.
   Trace a five-byte type index through [Leb128.result](lean/Leb128.lean)
   and [Execute.result](lean/Execute.lean). Check the selector width
   and operand count passed to `resolve` and `enter`. Compare the
   failure tags for all 256 opcodes with [Guest.failed_step](lean/Guest.lean).
   Follow an overwritten slot through [Indirect.result](lean/Indirect.lean).
   Check the 40-byte segment stride, the 16-byte address stride and
   both slice descriptors copied from the expected type. In
   [Signature.result](lean/Signature.lean), compare the last scalar load
   and the AVX2 mask with the [native blocks](lean/IndirectCode.lean).
   Trace a 263-byte signature with a mismatch in byte 256.
   In [Enter.result](lean/Enter.lean), compare a direct call with an
   indirect call that consumes the same arguments plus a selector.
   Trace a rejected argument with 1,023 callers to check fault priority.
   For a full buffer, follow the 128-byte resize stride and the eight
   writes through `Enter.pushed` and `Enter.reloaded` to `Resume.load`.
   Check the new length in word 12. Trace the byte store at RSP + 552
   through `Enter.restoredFlag`. Leave the next seven bytes arbitrary
   and follow the low byte of word 5 into R9 in `Tick.result`.
   Inspect the vector and layout premises in `Enter.Ready`.
   In [Tick.result](lean/Tick.lean), check the opcode boundaries at
   1, 2, 15 and 16. Check why opcode 16 bypasses `tick` in
   `Execute.result`. Compare the two success
   layouts in `Tick.packed` with the [native stores](lean/TickCode.lean).
   On failure, check which register signals the error and which store
   survives. Inspect the contracts for `branch` and `advance` in
   `Tick.Ready`.
3. Review the [trusted components](README.md#native-code-and-trusted-components)
   and [Rattle's verdict recheck](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/bootstrap/recheck/README.md).
   The standard build uses the distributed compiler. A separate two-kernel
   recheck needs the claim, verdict and dependency caches in isolation.
   Upstream reports about 41 GB for rechecking its compiler with
   `KERNEL=both`. That figure covers the compiler example. A recheck
   would still leave the source-to-MIR correspondence, executable loading
   and process I/O to justify.

## Reproduce the evidence

Use one clean Git revision for all checks. Record its full commit ID,
the executable SHA-256 printed by `check`, the tool versions and the
assumption reports. The [workflow](.github/workflows/check.yml) specifies
the dependencies for each job.

On x86-64-v3 Linux with [the build prerequisites](README.md#build-and-test)
and 6 GiB free, run

```sh
git rev-parse HEAD
./check "$HOME/tmp/rattle-wasm-runtime"
python3 -B tests/wasmcert.py "$HOME/tmp/rattle-wasm-runtime/leb128"
```

On Debian 12 with the [Coq packages](README.md#shared-equations), run
`python3 -B tests/wasmcert_proof.py`. Check the full `coqchk` context
separately from the dependencies of the three command theorems. Those
theorems use classical logic, functional extensionality, `sig_forall_dec`
and `sig_not_dec`.

With [the pinned Lean toolchain](lean/lean-toolchain), run
`python3 -B tests/lean_proof.py`. The transitive axiom check permits
`propext`, `Classical.choice` and `Quot.sound`.

Record findings against a specific theorem and revision. Identify any
missing premise, give the smallest example that distinguishes the
behaviors if applicable, and state which downstream claims it affects.
