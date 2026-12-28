# Independent processor coverage

The pinned processor model cannot yet execute every native routine in this
runtime. Its decoder deliberately supports a subset of x86 encodings. The
current audit establishes the supported prefixes and the first gap in each
code list; it does not bypass unsupported instructions or replace their
meaning with the project's handwritten block semantics.

The model revision is `a9d52cd52f439085d5bcb306a8c318cd258878e9`, checked
with Lean 4.34.1. The [runner](tests/processor_proof.py) requires that exact
revision and a clean processor-note source tree. Linux CI retains its
existing toolchain pins. [Apple Silicon instructions](MACOS.md) reproduce
the same checks with native ARM64 proof checkers.

## Evidence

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

## Current decoder gaps

These are the first gaps in the 37 incomplete lists, grouped by encoding.
Instruction names were inspected with Apple's LLVM disassembler; the
formal evidence is the pinned Lean decoder's rejection of the actual
bytes. Later gaps may remain after these are addressed.

| Encoding family | Lists | Examples: code list and byte offset |
|---|---:|---|
| Byte `CMP` with immediate | 8 | `Unary.code + 4`, `Arithmetic.code32 + 21`, `Wrapper.code + 142` |
| Byte `TEST` | 5 | `Load.code + 84`, `Run.code + 394`, `IndirectCode.resolveCode + 215` |
| SSE `MOVUPS` | 20 | `Evaluate.code + 26`, `CycleCode.startCode + 35`, `EnterCode.pushCode + 0` |
| AVX `VMOVUPS` | 2 | `Clone.code + 365`, `IndirectCode.runsCode + 85` |
| `TZCNT` | 1 | `Compare.code + 207` |
| `UD2` | 1 | `Clone.slotsCode + 175` |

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
