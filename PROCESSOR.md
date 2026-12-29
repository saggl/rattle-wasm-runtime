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
| `ProcessorRelocate.result` | Complete fetched-byte execution of the 55-byte startup relocation loop, against the existing ordered-update specification, with code preservation and bounded stores. |
| Original decoder claims | All 44 instructions in those two routines match the reviewed operations, operands and instruction lengths. |
| [Coverage claims](tests/ProcessorCoverage.lean) | The exact supported prefix of every one of the 97 literal code lists used by the ELF checks: 2,690 instructions and 12,584 bytes. |
| Complete lists | 60 lists, totaling 7,506 bytes, decode completely and each decoded instruction has defined semantics. These include whole routines and individual blocks. |
| Incomplete lists | 37 lists stop at a decoder gap. Their remaining suffixes are unexamined by this audit. |
| Independent replay | All 102 processor claims and their dependencies: 5,592 declarations accepted by con-leche in verified mode. |

The [coverage record](tests/processor_coverage.tsv) gives each list's total
size, supported prefix length, instruction count and stopping reason.
The runner extracts the same literals that the ELF checks use and rejects
missing, duplicate or stale records. Lean proves every recorded outcome
with kernel reduction. The scanner requires positive instruction lengths
inside the supplied list, defined instruction semantics, and consumption
of every byte before reporting `complete`.

Four additional statement mutations distinguish a complete body from an
unsupported suffix and protect the prefix length and instruction count.
Together with the argument and relocation claims, the processor runner
rejects 20 altered statements. The original 143 runtime theorems and their
six statement mutations remain a separate check.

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
model does not represent AF or PF. Nine new statement mutations protect
these claims, bringing the byte-only suite to 29 mutations.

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
protect the now-complete `EnterCode.pushCode` list. Together with the
existing checks, the extended processor suite rejects 44 mutations.

The [extended coverage record](tests/processor_extended_coverage.tsv) proves
all 97 outcomes again. It finds 5,012 instructions in 24,269 supported
bytes; 91 lists totaling 23,353 bytes decode completely. All 22 lists
previously blocked by MOVUPS are complete. The six other gaps are unchanged.
All 111 exported processor claims and their 5,619 declarations pass con-leche
in verified mode. These counts establish decoder coverage and preserve the
two previous execution proofs; they do not prove execution correctness of the other lists.

The patch proves `SailX86.cmpImmByte`, `testRegByte`, `movupsLoad` and
`movupsStore`, installs their row-soundness proofs, and rebuilds the general
`decode_refines`, `simulates` and `walks` chain. The generated Sail models
remain unchanged. The separate
[statement/axiom record](tests/sail-extended-report.txt) preserves the eleven
upstream statements and records the four additions, 84 legacy decoder rows,
and the extended sample-encoding hash. Twelve Sail statement mutations
protect the byte and MOVUPS family statements. Sail's system, state-relation,
access and feature premises still apply.

Con-leche independently accepts the four added Sail family proofs and all
9,454 exported declarations in verified mode. All 138 extended Compose/SailX86
modules also pass Lean-checker replay, which uses Lean's own kernel.

Full independent replay remains open. The earlier export including
`simulates` and `walks` hit the pinned con-leche checker's fixed reduction-fuel
limit at the existing `SailX86.Fp.components` theorem. Nanoda also overflowed
its stack on that export, including in single-thread mode with the maximum
macOS process stack. Neither attempt is a successful proof replay.

## Remaining decoder gaps with the extension

These are the first gaps in the six incomplete lists, grouped by encoding.
Instruction names were inspected with Apple's LLVM disassembler; the
formal evidence is the extended Lean decoder's rejection of the actual
bytes. Later gaps may remain after these are addressed.

| Encoding family | Lists | Examples: code list and byte offset |
|---|---:|---|
| AVX `VMOVUPS` | 2 | `Clone.code + 365`, `IndirectCode.runsCode + 85` |
| `TZCNT` | 1 | `Compare.code + 207` |
| `UD2` | 1 | `Clone.slotsCode + 175` |
| 32-bit `DIV` | 1 | `Division.code32 + 25` |
| 32-bit `LZCNT` | 1 | `Unary.code + 59` |

A successful execution theorem through an unsupported instruction cannot
hold under this decoder. Further whole-runtime execution verification
requires extending the independently checked decoder and semantics and
re-establishing the corresponding Sail proofs. An intentional trap such
as `UD2` additionally needs an explicit fault specification or a proof
that the verified entry conditions cannot reach it. Marking a gap as
complete, ignoring a suffix, or replacing an instruction with an assumed
block effect would not discharge these obligations.

## Remaining connections

The two complete execution proofs start with code and inputs already in
the model's total byte memory. The caller must establish the input
representations and bounds. `accepts` still needs its exact read trace
connected to the older `Arguments` proof. Relocation assumes the initial
ELF image, valid relative records, and a writable segment disjoint from
code and the table.

The native Mac Sail run reproduces the pinned upstream correspondence,
including generated-file digests, 11 statement and axiom reports, and
Lean-checker replay of 138 modules. It does not supply the runtime-specific
page permissions, system configuration, instruction-feature premises or
state relation. Extending decoder coverage must preserve that distinction.

Linux loading, physical processor behavior, process I/O, allocation,
cleanup, the remaining native routines and the compiler's documented
verification gaps also remain outside the established end-to-end proof.
The runtime is not fully formally verified.
