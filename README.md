# rattle-wasm-runtime

A WebAssembly Core 1.0 interpreter written in [Rattle](https://github.com/anthropics/rattle)
for x86-64-v3 Linux. It [decodes](src/decoder.rt), [validates](src/validation.rt)
and [runs](src/execute.rt) standalone and linked Wasm binaries. The host can
supply read-only input, bound the output and set a shared execution budget.

Our goal is to prove that the native executable implements the WebAssembly
specification, from the bytes the host supplies to the result it receives.
We use AnTT to check the runtime's contracts for success and failure.
For example, if the last call in a batch runs out of fuel, the caller
gets an error and no partial results.

> **Research prototype.** Use trusted examples. The native executable has
> no established isolation guarantee for hostile code. Rattle is an
> experimental toolchain with [known verification gaps](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md).

[Run an example](#build-and-test) · [Run a Rust guest](#run-a-rust-guest) ·
[CLI reference](#cli-reference) · [Proofs and tests](#proofs-and-tests) ·
[WasmCert comparison](#independent-comparison-with-wasmcert) ·
[Lean 4 checks](#lean-4-checks) · [Review the proofs](REVIEW.md)

## What the proofs cover

| Stage | What the AnTT proofs establish |
|---|---|
| [Decoding](#what-is-checked) and [validation](#function-validation) | For every byte string, the decoder and validator agree with the project's reference rules on acceptance and rejection. The decoder handles all 11 standard sections. |
| [Linking and startup](#from-module-bytes-to-exported-functions) | The model resolves imports, checks segment placement and tracks which changes to provider state survive a startup trap. |
| [Execution](#exact-results-for-startup-and-request-batches) | Across all Core 1.0 instruction families, the invocation contract and a second evaluator agree on the result of a batch or its first error. |
| [Resources](#execution-fuel) and [host access](#host-capabilities) | The model accounts for interpreter steps and memory pages. Guest reads use supplied bytes, and successful output stays within the host's byte limit. |

**Where the proofs stop.** The comparison starts with in-memory bytes and
parsed requests. The reference rules are handwritten and share some
definitions with the runtime contracts. [Coq](#from-module-bytes-to-module-typing)
checks acceptance and rejection against a [separate byte grammar](tests/CoreModule.v)
and WasmCert typing with Core 1.0 side conditions. For every valid
encoding, the loader gets the same module the grammar describes.
The proof covers all eleven standard sections. Coq also proves that the
[Rattle library's byte rules](tests/LibraryNames.v.in) accept exactly
[sequences of UTF-8 scalar encodings](tests/UnicodeNames.v.in).
The [instantiation comparison](#from-validation-to-instantiation)
checks imports, global values, memory bytes and table entries.

[RuntimeCorrectness.from_bytes](tests/RuntimeCorrectness.v) connects
admission, startup and all requests in a batch. For any supplied
modules, [host capabilities](#host-calls-and-resource-limits) and
budgets, Coq proves there is exactly one report. It contains the
ordered results or output bytes and usage counts, or the first failure.
[Coq](tests/Command.v.in) and [Lean](lean/Command.lean) check both
sides of the Rattle command contract. Its input condition requires
byte-sized module and buffer contents and 64-bit request arguments.
`RuntimeCorrectness.from_prepared` applies the execution proof directly
to those inputs. Its `invoke` function validates the binary providers
and main module from their bytes. It uses the [translated runtime
loop](tests/RuntimeBatch.v) for each start function and requested call.
Coq proves that the loop yields a particular report exactly when the
batch rules derive that report. The command turns it into a success
value or a status code.

[Before startup](tests/MixedAllocation.v), allocation preserves all
existing globals and the host output. Only bytes and table slots
covered by the module's segments can change in imported resources.
Every guest step preserves memories and globals outside the executing
module's bindings. Changing data outside the bindings of the modules
a call enters cannot affect its result or fuel use. The proof covers
cuts through loops and recursion. After linking, changing unread input
bytes has no effect as long as out-of-range reads still fail.

For [WebAssembly-only providers](tests/LinkedRequests.v.in), Coq also
follows the same execution through WasmCert stores and frames, including
failed imports and out-of-bounds segments. For mixed programs,
[Coq](tests/MixedCalls.v) follows guest and host calls in one WasmCert
store. [Separate lookup rules](tests/MixedImports.v) check which imports
and requested exports resolve, including re-exports and missing fields.
The [loader proof](tests/MixedLinking.v) supplies the initial
matching closures, tables, globals and memories for every successful
installation and after calls with the public 64-bit argument format.
[Coq replays](tests/MixedBatch.v) each startup and passes the
resulting store from one request to the next, including indirect calls
to byte capabilities. For every matching starting store, the metered
replay rules admit exactly the runtime model's report. For each typed
entry, [Coq](tests/MixedCalls.v) also relates finite and infinite runs
to the mixed execution rules without choosing a fuel budget. An
infinite run yields an infinite sequence of WasmCert reductions or
explicit Core corrections starting at the invocation.

The [reference rules](tests/Reference.v) use WasmCert reductions and
explicit rules for 36 numeric instructions and five signed loads.
These account for differences in the pinned model, including shift
counts and [sign extension](#memory-loads). Coq also checks
[float truncation](#float-to-integer-truncation) from raw bits.
Agreement with the W3C specification on every rejected byte string
and on general execution remains open.

The comparison excludes file handling, CLI formatting and the behavior
of the physical processor and operating system. Lean checks the compiled
[command wrapper, provider lookup, argument checks, host writes, integer
operations, signed constants and memory helpers](#native-code-and-trusted-components)
under a small x86-64 model. [Execution.command](lean/Execution.lean)
follows the wrapper through installation calls, request selection,
function entry, dispatch, host calls and returns to the returned data
or first error. It assumes correct installation, memory layouts,
allocation, vector splitting, cleanup and the two helpers that execute
control and operand instructions.
The model uses handwritten instruction and block semantics.
Verifying the entire executable remains open.

## Build and test

For native proof checking on Apple Silicon, see [the macOS development
environment](MACOS.md). The runtime target and Linux CI remain x86-64-v3.

On x86-64-v3 Linux, install Bash, curl, GNU tar and coreutils, gzip,
GNU binutils (including `readelf` under `/usr/bin`), bubblewrap with
user namespaces enabled, and Python 3. Choose a build
directory with 6 GiB free. Keep zstd installed if you have the original
cached rattleup archive.

```sh
./check "$HOME/tmp/rattle-wasm-runtime"
```

The first run downloads about 1.2 GB. [The check script](check) pins the
toolchain, test tools and fixtures by SHA-256, runs the proof checker and tests
without network access, and installs the executable in the build directory
only after both pass. It prints the SHA-256 of the tested executable so
you can compare a local build with the same commit in CI. Later runs
reuse only the downloads.

The [CI workflow](https://github.com/saggl/rattle-wasm-runtime/actions/workflows/check.yml)
also runs the [WasmCert comparisons](#independent-comparison-with-wasmcert)
and checks the Coq and Lean proofs in separate jobs.

### Run two calls with one budget

The executable is named `leb128` after the project's first decoder.
This example creates `add.wasm` in the current directory and calls its
exported `add(i32, i32) -> i32` function twice. It needs only the build
above and GNU coreutils.

```sh
runtime="$HOME/tmp/rattle-wasm-runtime/leb128"
echo 'AGFzbQEAAAABBwFgAn9/AX8DAgEABwcBA2FkZAAACgkBBwAgACABags=' | base64 --decode > add.wasm
"$runtime" --validate < add.wasm
"$runtime" --usage --fuel 8 --invoke add 20 22 --invoke add 2 3 < add.wasm
# stdout
# 42
# 5
# stderr
# fuel=8 memory_pages=0 output_bytes=0
```

Each call costs four steps. Two `local.get` instructions load the arguments,
`i32.add` adds them and the function completes. Change `--fuel 8` to
`--fuel 7` and the command exits with status 4. Even though the first
call completed, the runtime prints neither result.

### Benchmarks

`./check` also times recursive Fibonacci, a 64 KiB memory scan, loading a
1 MiB data segment and three loops of 4,000 stores each. The loops read
either the latest value or untouched bytes, with stores to one address
or alternating between two. Each benchmark reports median wall time over
five runs after one warm-up, including process startup and module validation.
Compare runs on the same machine. Timing has no pass threshold.

## CLI reference

<details>
<summary>Show examples for decoding integers, sections and whole modules</summary>

```sh
printf '\345\216\046' | "$HOME/tmp/rattle-wasm-runtime/leb128"
# 624485 3
printf '\000asm\001\000\000\000\001\001\000' | "$HOME/tmp/rattle-wasm-runtime/leb128" --sections
# 1
printf '\000asm\001\000\000\000\001\006\001\140\001\177\001\176' | "$HOME/tmp/rattle-wasm-runtime/leb128" --types
# (func (param i32) (result i64))
printf '\000asm\001\000\000\000\001\004\001\140\000\000\002\011\001\003env\001f\000\000' \
  | "$HOME/tmp/rattle-wasm-runtime/leb128" --imports
# (import "env" "f" (func (type 0)))
printf '\000asm\001\000\000\000\001\005\001\140\001\177\000\003\002\001\000\012\004\001\002\000\013' \
  | "$HOME/tmp/rattle-wasm-runtime/leb128" --functions
# (func (type 0) (param i32))
printf '\000asm\001\000\000\000\001\007\001\140\002\177\177\001\177\003\002\001\000\007\007\001\003add\000\000\012\011\001\007\000\040\000\040\001\152\013' \
  | "$HOME/tmp/rattle-wasm-runtime/leb128" --module
# (func (param i32 i32) (result i32))
# (func (type 0) (param i32 i32) (result i32))
# (export "add" (func 0))
# (code (local.get 0) (local.get 1) (i32.add) (end))
printf '\000asm\001\000\000\000\004\005\001\160\001\000\003' | "$HOME/tmp/rattle-wasm-runtime/leb128" --tables
# (table 0 3 funcref)
printf '\000asm\001\000\000\000\005\004\001\001\001\002' | "$HOME/tmp/rattle-wasm-runtime/leb128" --memories
# (memory 1 2)
printf '\000asm\001\000\000\000\006\006\001\177\001\101\052\013' | "$HOME/tmp/rattle-wasm-runtime/leb128" --globals
# (mut i32) i32.const 2a
printf '\000asm\001\000\000\000\005\003\001\000\001\007\005\001\001m\002\000' \
  | "$HOME/tmp/rattle-wasm-runtime/leb128" --exports
# (export "m" (memory 0))
printf '\000asm\001\000\000\000\001\004\001\140\000\000\003\002\001\000\010\001\000\012\004\001\002\000\013' \
  | "$HOME/tmp/rattle-wasm-runtime/leb128" --start
# (start 0)
printf '\000asm\001\000\000\000\004\004\001\160\000\001\011\006\001\000\101\000\013\000' \
  | "$HOME/tmp/rattle-wasm-runtime/leb128" --elements
# (elem 0 (i32.const 00))
printf '\000asm\001\000\000\000\005\003\001\000\001\013\011\001\000\101\000\013\003Hi\000' \
  | "$HOME/tmp/rattle-wasm-runtime/leb128" --data
# (data 0 (i32.const 00) "Hi\00")
```

</details>

With no arguments, the CLI reads up to five bytes from standard input and
prints the decimal value and prefix length. It may read past the prefix.
Use the length from [`decode_u32`](src/leb128.rt) to advance a caller's slice.

All module modes read all of standard input into memory and check the
header and every section boundary before printing anything.

- `--invoke NAME [ARG ...]` validates the module and runs one exported
  function. Arguments and results are unsigned decimal bit patterns,
  so `4294967295` represents `i32` minus one and `1065353216` represents
  `f32` positive one. A function without a
  result produces no output. For the `add`
  module above, `"$runtime" --invoke add 20 22 < add.wasm` prints `42`.
  Repeat `--invoke` to call exports on the same instance in order.
- `--get NAME` reads an exported global. Mix it with `--invoke` to observe
  state changes. For example, `leb128 --get count --invoke inc --get count
  < counter.wasm` reads `count` before and after calling `inc`. Each result
  gets its own line.
- `--instantiate` validates the module, initializes its state and runs
  the start function if present. It requires no export.
- Put `--link NAME FILE` before an execution command to provide a Wasm
  instance under a UTF-8 name. Repeat it in dependency order. A provider
  can import earlier providers. Duplicate names, missing exports and
  incompatible types fail with status 1. Only paths supplied on the command
  line are opened. Import names never trigger file or host API lookups.
- Use [`--input NAME FILE`](#read-only-input) to supply a read-only byte
  sequence. It shares the provider namespace and ordering rules of `--link`.
- Use [`--output NAME LIMIT`](#bounded-output) to collect up to `LIMIT`
  bytes from the guest. This selects raw bytes as the only stdout format
  for the command, including `--instantiate`.
- Use [`--fuel N`](#execution-fuel) once before the execution command to
  share `N` interpreter steps across all start functions and calls.
- Use [`--memory-pages N`](#linear-memory) once to cap the total size of
  all Wasm memories at `N` pages of 64 KiB each. Both limits can appear
  before, between or after provider options, ahead of the execution command.
- Add [`--usage`](#resource-usage) once before an execution command for a
  summary on stderr. It works with the default limits too.
- `--invoke-from NAME FUNCTION [ARG ...]` and `--get-from NAME GLOBAL`
  select a provider. For example, `leb128 --link counter counter.wasm
  --invoke run --get-from counter count < app.wasm` calls the application's
  `run` and reads the provider's `count` in the same session.
- For conformance tests, put `--expect-link-failure` or `--expect-start-trap`
  before a provider request. The first requires a valid module that fails
  import resolution or segment placement. The second requires a trap in
  the start function. Both apply only to the module on standard input.
  Only `--get-from` and `--invoke-from` can observe the remaining state.
  A successful start returns status 1 in these modes. A provider's own
  startup trap still returns status 3.
- `--validate` decodes the entire module and checks every function body.
  It prints nothing. Run `leb128 --validate < example.wasm` and check for
  exit status 0. Status 1 means decoding or validation failed.
- `--module` decodes the whole module before printing the standard sections
  in order, using the formats below. A malformed section anywhere in the
  file causes exit status 1 with no output. An empty module succeeds
  with no output. Custom sections are omitted.
- `--sections` prints the number of sections, including custom sections.
  It does not check payloads.
- `--types` prints one signature per line in type index order. An absent
  type section or a vector of zero types produces no output. A type section
  with no bytes is malformed because even a zero count needs an encoding.
- `--imports` checks the type and import sections and prints one declaration
  per import, in file order. It escapes quotes, backslashes, control bytes
  and non-ASCII bytes as two-digit hex escapes. It never loads host code.
- `--functions` prints each locally defined function's type index and
  signature in declaration order. It skips imports. A module with no local
  functions produces no output.
- `--code` prints one body per local function. Local groups show a decimal
  count and value type. Indices are decimal. For example, `(call 3)` uses
  function index 3 and `(call_indirect (type 1))` uses type index 1.
  Constants show the original immediate bytes in hexadecimal. Loads and
  stores show the alignment exponent and byte offset in decimal. For example,
  `(i32.load align_log2=2 offset=12)` requests four-byte alignment.
  Control instructions appear in byte order, including each `else` and
  `end`. In `(br_table 0 1 2)`, the first two numbers are branch targets
  and the last is the default. Malformed or unsupported instructions
  cause the entire command to fail with exit status 1 and no output.
- `--tables` and `--memories` print the local declaration of the selected
  kind, if present. Each mode also checks the types and imports. Use
  `--imports` to see imported declarations.
- `--globals` prints each local global's type, mutability and initializer.
  Numeric constants show the original immediate bytes in hexadecimal, in
  file order. A `global.get` shows the imported global index in decimal.
- `--exports` checks the declarations above and prints each export's name,
  kind and index in file order. Names use the same escapes as `--imports`.
  An absent export section or an empty export vector produces no output.
- `--start` checks the types, imports, local functions and code framing,
  then prints the start function index if present. It never calls the function.
- `--elements` prints each segment's table index, offset expression and
  function indices in file order. As with `--globals`, constant immediates
  are hexadecimal bytes. Indices are decimal. An absent section or an
  empty segment vector produces no output.
- `--data` prints each segment's memory index, offset and quoted payload.
  The payload can contain any bytes. It uses the same hex escapes as
  `--imports`. An empty payload prints as `""`.

All modes exit with 0 on success, 1 for invalid or unsupported input at
the selected layer, and 2 for an I/O error or invalid arguments.
Execution exits with 3 on a WebAssembly trap and 4 when it exceeds the
call depth, instruction or output limit, or when initial memory exceeds
the page budget. A failed call stops the sequence.
The CLI prints results only after every call succeeds.

### Execution fuel

`--fuel` accepts an unsigned decimal count from 0 through 2⁶⁴ − 1. It
replaces the default per-call budgets with a single command budget.
Provider start functions run first, followed by the main module's start
function and the requested calls in order. Even an explicitly expected
startup trap consumes the steps it took to reach the trap.

Each executed instruction and each function completion costs one step.
The [two-call example](#run-two-calls-with-one-budget) spends eight steps.
With zero steps a module without a start function can still be instantiated
and its globals read. Fuel limits interpreter steps only. Decoding,
validation, linking, segment initialization, CLI global reads and I/O
consume no steps. Fuel places no direct limit on elapsed time or memory.

### Resource usage

With `--usage`, successful execution writes one line to stderr after flushing
stdout. The [example above](#run-two-calls-with-one-budget) shows all three fields.

`fuel` counts all steps taken, including starts and host calls. With the
default per-call limits, the reported total saturates at 2⁶⁴ − 1.
`memory_pages` counts the logical 64 KiB pages held across all instances.
`output_bytes` counts bytes written through `--output` and excludes numeric
results. A trap or exhausted budget produces no report. A failure writing
the report returns status 2 and stdout may already have been delivered.

### Host capabilities

The guest starts with no host imports. The caller chooses which providers
to make available and in what order. A module can import from **any**
earlier provider. Put a module before an input or output to keep it from
importing that capability directly. A later module can still pass data or
functions back through shared memory, globals or tables. A provider can
also re-export a capability. Treat the whole linked command as one trust
domain.

The [capability proofs](proofs/Capabilities.antt) cover linked providers,
startup and request batches in the AnTT model.

* `origin` and `authority` relate the final instance list to the host's
  provider list in both directions. Host functions occur only at the
  supplied indices and retain their names and input bytes.
* `read` returns the supplied byte at the given index and traps outside
  the input. `write` checks the value before capacity. An invalid byte
  traps even if the buffer is full. Neither failure changes the store.
* `call` preserves the output capacity and existing byte prefix even on
  a trap or resource limit. `invocation` shows that a successful command
  returns numbers without an output provider, or a byte vector within
  the supplied limit with one. Two output providers preclude success.

These guarantees apply to the runtime's in-memory interface. They do
not cover the CLI's file handling or prevent data sharing between linked
modules.

Use `--imports` on each module to inspect what it requests without running
its start function. The linker resolves names only against supplied
providers. There is no implicit WASI, filesystem, network or environment
access. Fuel, pages and output limits apply to the whole command when
supplied. They do not bound overall host resource use.

### Read-only input

The CLI reads each `--input` file once before starting any module. It accepts
empty files and up to 16 MiB per file. A larger file or a read error ends the
command with status 2. The guest receives no path or file handle. Any module
linked after the input can import it and share its contents with others.

The input exports an immutable `i32` global named `length` and a function
`read` that takes an unsigned `i32` byte offset. It returns an `i32` from
0 to 255. An offset at or beyond `length` traps, including every read from
an empty input. Reads leave the WebAssembly store unchanged.

This example uses WABT's `wat2wasm` to build a module that reads the last
byte of a nonempty input.

```sh
cat > last.wat <<'WAT'
(module
  (import "payload" "length" (global $n i32))
  (import "payload" "read" (func $read (param i32) (result i32)))
  (func (export "last") (result i32)
    global.get $n i32.const 1 i32.sub call $read))
WAT
wat2wasm last.wat -o last.wasm
printf '\000\377' > payload.bin
"$HOME/tmp/rattle-wasm-runtime/leb128" --input payload payload.bin --invoke last < last.wasm
# 255
```

### Bounded output

Supply one `--output NAME LIMIT` before the modules that need it. The limit
is a decimal byte count from 0 to 16,777,216 (16 MiB). The provider exports
only `write`, which takes one `i32` and returns nothing. Values outside
0–255 trap. Each successful call appends one byte. All modules, start
functions and subsequent calls share the same budget.

The CLI buffers the bytes until the command succeeds, then writes them to
stdout in order without a trailing newline. It omits all decimal results,
including global reads. If linking or execution fails, the CLI discards the
buffer. The test mode `--expect-start-trap` treats the expected trap as
success and preserves earlier writes. An I/O error during the final stdout
write can leave partial output.

This example copies three binary bytes through the guest. The caller
chooses the input file and where to redirect stdout. The guest has no
filesystem access.

```sh
cat > copy.wat <<'WAT'
(module
  (import "payload" "read" (func $read (param i32) (result i32)))
  (import "sink" "write" (func $write (param i32)))
  (func (export "copy") (param i32)
    local.get 0 call $read call $write))
WAT
wat2wasm copy.wat -o copy.wasm
printf '\000\200\377' > payload.bin
"$HOME/tmp/rattle-wasm-runtime/leb128" --input payload payload.bin --output sink 3 --fuel 18 --memory-pages 0 \
  --invoke copy 0 --invoke copy 1 --invoke copy 2 < copy.wasm > copied.bin
cmp payload.bin copied.bin
```

### Run a Rust guest

The [uppercase example](examples/uppercase.rs) converts ASCII letters to
uppercase and preserves every other byte. It uses Rust's `wasm32v1-none`
target for WebAssembly 1.0 and requires no allocator, Cargo packages or
WASI. Only this example needs Rust. From the repository root, with the
target installed (`rustup target add wasm32v1-none`), run

```sh
rustc --edition 2024 --target wasm32v1-none --crate-type cdylib \
  -C opt-level=s -C strip=symbols examples/uppercase.rs -o uppercase.wasm
printf 'Hello, Wasm!\n' > message.txt
size=$(wc -c < message.txt)
"$HOME/tmp/rattle-wasm-runtime/leb128" --usage --memory-pages 16 --fuel 1000 \
  --input input message.txt --output output "$size" --invoke uppercase "$size" \
  < uppercase.wasm
# HELLO, WASM!
# fuel=348 memory_pages=16 output_bytes=13
```

The caller passes the byte count as the function argument and output
limit. A count beyond the supplied input traps. The example uses Rust
1.100.1, whose linker reserves 16 pages for the stack. Different builds
can change the memory and step counts. The runtime checks the compiled
module. The Rust source and compiler are outside the Rattle proofs.

## What is checked

[`specs/Lib.antt`](specs/Lib.antt) transcribes the
[unsigned integer grammar](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/binary/values.rst)
using an exclusive limit of 2ⁿ for `uN`. A continuation divides the limit by
128. For `u32` the fifth byte must therefore be below 16. Both `02` and
`82 00` encode 2, consuming one and two bytes respectively.

[The integer proofs](proofs/Binary.antt) describe a complete LEB128
field by its remaining bit width. `Binary.sound` and `Binary.complete`
prove that parsing recognizes exactly these fields. `Binary.unique`
shows that two valid prefixes of the same input end at the same byte.
`Binary.range` bounds the unsigned value or the signed difference
before modular arithmetic. The comparison covers all three integer
encodings in Core 1.0, including legal padding and rejected unused bits.

The [section reader](src/sections.rt) checks the magic bytes and version
against the [module grammar](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/binary/modules.rst).
Standard sections use IDs 1–11 in strictly increasing order.
Custom sections (ID 0) may repeat anywhere. Each size is a `u32` LEB128
prefix. The reader returns the ID, a slice of exactly the declared length
and the remaining bytes, or fails if the payload would exceed the input.

[`Binary.exact`](proofs/Binary.antt) compares the scan with parsing a
list of sections and looking up the payload for each id. It covers both
modes of custom name checking. `Binary.typed` also compares the type
section with rules for parameter and result vectors. The reference
decoder checks the one-result limit while reading each signature.

[`Sections.decoded`](proofs/Sections.antt) proves that the module decoder
and the reference grammar return the same module or both reject the
input for every byte string. It composes the section framing and type
proofs with the [declaration rules](proofs/Declarations.antt) for imports,
functions, tables and memories. The remaining rules cover globals,
export names and indices, start functions, element segments, function
bodies and data segments. [`Instructions.exact`](proofs/Instructions.antt)
checks the code section against a recursive parse that tracks nested
blocks and the availability of `else` in each frame.

The grammar follows the prototype's split between decoding and
validation. For example, the decoder already checks type indices and
the single-result restriction. The comparison proves agreement at
that boundary. It does not establish that the split itself matches the
W3C distinction between malformed and invalid modules.

[`Binary.utf8`](proofs/Binary.antt) connects the name check to the
[UTF-8 grammar](https://github.com/WebAssembly/spec/blob/977f97014c962f7bd1291fcc6d28b41a924882bf/document/core/binary/values.rst#names).
Accepted bytes split into encodings of Unicode scalar values, and any
such concatenation passes the check. The rules exclude overlong forms,
surrogates and code points above U+10FFFF.

The whole-module decoder scans the file once. It checks that every
[custom section](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/binary/modules.rst#custom-section)
starts with a length-prefixed UTF-8 name that fits inside that section.
Names may be empty or repeated. Bytes after the name can have any value.
The section-specific commands keep unrelated payloads opaque.

The module holds the decoded declarations, segments and function bodies.
The decoder shares type and import information across sections and pairs
function declarations with bodies by position. It includes the declaration
checks described below. Operand stack typing and branch target checks
remain separate from decoding.

The [type decoder](src/signatures.rt) consumes the entire section 1 payload.
Each [function type](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/binary/types.rst)
starts with `60` in hex, followed by two length-prefixed vectors of
`i32`, `i64`, `f32` or `f64` tags. The decoder borrows both vectors from
the payload and appends a signature only after reading both. It never
reserves storage based on the declared count. The module reader separately
applies the [1.0 validation rule](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/valid/types.rst)
that each signature has at most one result.

The [import decoder](src/imports.rt) reads both length-prefixed names with
Rattle's UTF-8 checker. It preserves empty names, embedded zeros and duplicate
imports. It decodes the four [import descriptions](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/binary/modules.rst#import-section)
and requires the entries to consume the entire payload. The module reader
then checks that function type indices exist, table and memory minima do
not exceed their maxima, and memory limits fit within 65,536 pages. Global
types use a numeric value tag and a mutability byte of 0 or 1.

The [function decoder](src/functions.rt) reads the vector of type indices in
[section 3](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/binary/modules.rst#function-section).
It rejects indices outside the type section and preserves repeated indices.
Section 10 must contain one length-prefixed body per local function. An
absent section counts as zero entries. Both sections must be consumed
exactly. Each body needs room for at least a locals count and an end byte.
In `--functions` mode the decoder skips the body contents and the import payload.

The [code decoder](src/code.rt) reads [section 10](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/binary/modules.rst#code-section)
using the type and function sections. It keeps local declarations grouped,
including groups of size zero. The total must be below 2³². A large count
never causes the decoder to allocate a slot for each local. Parameters come
first in the local index space. Each body must end exactly at its declared
boundary with an `end` opcode. A byte equal to `0x0b` inside an immediate
does not terminate the expression.

The decoder supports all WebAssembly 1.0 [numeric instructions](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/binary/instructions.rst#numeric-instructions).
Four constants carry immediate bytes. The other 123 operations, from
`i32.eqz` through `f64.reinterpret_i64`, each occupy one byte. These include
integer and floating-point arithmetic, comparisons, bit operations and
conversions.

All 25 WebAssembly 1.0 [memory instructions](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/binary/instructions.rst#memory-instructions)
are supported. The 14 loads and nine stores encode the alignment exponent
and offset as two unsigned LEB128 integers. Both may use padding within
the five-byte limit for a `u32`. The reserved byte after `memory.size` or
`memory.grow` must be exactly `00`. Checking that memory exists and that
the alignment fits the access width belongs to module validation.

The [variable instructions](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/binary/instructions.rst#variable-instructions)
`local.get`, `local.set`, `local.tee`, `global.get` and `global.set` each
carry one unsigned LEB128 index. The decoder checks local indices against
the function's parameters and locals. The [call instructions](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/binary/instructions.rst#control-instructions)
use the same index encoding. In WebAssembly 1.0, `call_indirect` also
requires a literal `00` after the type index. The table element index
comes from the operand stack.

The decoder tracks nested `block`, `loop` and `if` instructions on an
explicit stack. Each opens with a single byte for an empty result (`40`)
or one numeric value type. Only the innermost open `if` can accept an
`else`, and only once. Each nested `end` closes one construct. The
function needs its own final `end` after all constructs have closed.

`br` and `br_if` each carry one unsigned label index. `br_table` carries a
count, that many label indices and a mandatory default label. The decoder
reads the labels without allocating a vector from the declared count.
It retains the original immediate bytes, including any valid padding.

The decoder also accepts `drop`, `select`, `unreachable`, `nop` and `return`.
In function bodies, `--code` leaves bounds checks for label, global,
function and type indices to module validation. It also skips
checks for global mutability, table availability, stack types and function
results. For example, a `drop` on an empty stack can decode successfully.

The [table and memory decoder](src/limits.rt) checks section 4 or 5 using
the same [type readers](src/descriptors.rt) as imports. A table must have
the element type `funcref`. Memory limits count 64 KiB pages. The
[WebAssembly 1.0 limit](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/valid/modules.rst)
is one table and one memory per module, including imports. Each mode checks
this rule for the selected kind only. Neither mode allocates the declared
table or memory.

The [global decoder](src/globals.rt) checks section 6 against the
[constant expression rules](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/valid/instructions.rst#constant-expressions).
Each initializer must supply one value of the declared type and end with
`0b`. A `global.get` may reference only an immutable imported global.
The reader checks signed LEB128 length and sign extension for integer
constants and preserves all floating-point bit patterns. It does not
evaluate initializers.

The [export decoder](src/exports.rt) reads [section 7](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/binary/modules.rst#export-section).
It counts imports before local declarations separately for functions, tables,
memories and globals. Each index must be below the total for its kind. Two
names can refer to the same entry. Names must be unique across all kinds,
including the empty name. The decoder compares the original UTF-8 bytes
without normalization. It checks each name against all earlier names, so
the number of comparisons grows quadratically with the number of exports.

The [start decoder](src/start.rt) requires [section 8](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/binary/modules.rst#start-section)
to contain exactly one unsigned function index when present. The index
counts imported functions first, skipping other kinds of imports, then
local functions in declaration order. The [start function](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/valid/modules.rst#start-function)
must exist and take no parameters and return no results (`[] → []`).

The [segment decoder](src/segments.rt) checks the target and offset of
each segment, even when its payload is empty. The target must be imported
or defined locally. The offset must be an `i32.const` or a `global.get` of
an immutable imported `i32`.

- [Element segments](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/binary/modules.rst#element-section)
  in section 9 reference table 0. Each function index must refer to an
  imported or local function. Indices may repeat.
- [Data segments](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/binary/modules.rst#data-section)
  in section 11 reference memory 0. Each byte count must fit within
  the section. The decoder borrows the payload directly from the input.

Segments may overlap. Checking whether they fit the actual table or
memory requires instantiation, which the decoder does not perform.

### Function validation

The [validator](src/validation.rt) follows the Core 1.0
[validation algorithm](https://github.com/WebAssembly/spec/blob/wg-1.0/document/core/appendix/algorithm.rst).
It resolves direct and indirect calls, looks up local types without expanding
local groups, checks global mutability and requires a memory for each memory
instruction. An access may specify any alignment up to its natural width.

The [operand stack](src/stack.rt) holds types. Each control frame records
the height on entry, the expected result and whether the rest of the block
is unreachable. A pop cannot consume an enclosing frame's operands. After
an unconditional branch, a pop at the frame boundary can match any type.
Values pushed after that branch still have to match subsequent instructions.
Every branch table target must have the same label type, including the
default. Branches to loops take no values in WebAssembly 1.0.

For example, a function containing just `drop` and `end` decodes with
`--module` but fails `--validate` because its operand stack starts empty.
[`Validation.exact`](proofs/Validation.antt) proves agreement on acceptance
and rejection of complete function bodies. The comparison puts the
innermost frame and top operand first. It expands local groups and
builds the function and global index spaces as lists in the proof.
It assigns numeric instruction types by family and derives the largest
allowed alignment from the number of bytes each load or store accesses.
The runtime keeps locals compressed even for a group of 2³² − 1 locals.

The [whole-function proofs](#whole-function-typing) also show how little
state a nested block needs. It starts with an empty operand stack and can
refer to the enclosing labels by depth. The parent keeps its own operands.

Successful validation leaves import linking and instantiation unchecked.

### From module bytes to exported functions

The [module proof](proofs/Module.antt) connects the decoder, validator,
allocator and interpreter for one Wasm module loaded into an empty list
of instances. Successful instantiation in this setting implies that the
module has no imports.

* `Module.load` starts with bytes and a successful `instantiate` result.
  The section scan supplies the actual function bodies, local types,
  global initializers and data bytes. Successful validation and placement
  establish the conditions needed for execution, including a memory
  binding for every body with a memory instruction.
* `Module.startup_supported` rules out `Unsupported` during startup once
  a module without imports has passed validation, reservation and
  allocation. The start function can still trap or exhaust a resource.
* `Module.invoke_export` takes the function index found by a successful
  name lookup. It proves that the declaration exists. Given arguments
  that fit the signature, execution returns the declared result shape
  and width, traps or exhausts a resource. In all three cases the store
  remains usable by subsequent calls.
* [`Placement.allocation`](proofs/Placement.antt) proves that a validated
  module without imports allocates exactly when every element and data
  segment fits. The proof adds each unsigned offset and length without
  wraparound and compares the sum with the initial table or memory size.
  An empty segment can start exactly at the end. A failed placement
  leaves the original store, page allowance and fuel intact when the
  host expects a link failure.
* [`Requests.public_call`](proofs/Requests.antt) covers the public
  `execute::invoke` contract in normal mode without providers. It takes
  arbitrary module bytes and requests with unsigned 64-bit arguments.
  A rejected module or unresolved import yields `Unsupported`.
  An insufficient page allowance yields `Exhausted` before placement.
  Otherwise an out-of-range segment yields `Unsupported`.
* Once placement succeeds, a request with the wrong name, kind, arity,
  argument width or provider prevents success. An earlier trap or
  resource limit can stop execution before that request. A well-typed
  batch excludes `Unsupported`. Success yields one number per global
  read or non-void call with the declared widths in request order.
  Failures return no partial vector of replies.

The [linked execution proof](proofs/Linked.antt) covers lists of Wasm
modules, read-only byte inputs and a bounded output. `Linked.providers`
follows each successful load from the empty store. `Linked.load` checks
the new module alongside earlier instances, including the effects of
its start function. A start function can itself be imported.

[`Requests.linked`](proofs/Requests.antt) covers the public invocation
model in all three modes. Provider load errors propagate before the
main module runs. `Linked.classify` distinguishes failed validation,
unresolved imports, page reservation failure, failed allocation and
startup. It uses the model's resolution and allocation results.

* In normal mode, a batch can read globals and call functions in the
  main module or a named provider. The proof follows re-exports to
  the defining instance.
* An expected link failure returns the original instances, store and
  fuel. Invalid bytes and a denied page reservation still fail.
* After an expected startup trap, `Linked.observed_trap` identifies the
  exact store and fuel left by the trapping function. Requests can
  name only providers. A provider can still reach a callback installed
  in its table by the module whose start function trapped.

In all three modes, `Requests.linked` assumes module and input bytes
in the range 0–255 and request arguments that fit in 64 bits. It checks
provider identity in both directions. Each supplied provider occupies
its declared position and every host function comes from a supplied
provider. The immutable length of each input stays equal to its byte
count through later loads, global writes and recursive calls.

After an accepted load, a well-typed batch succeeds, traps or exhausts
a resource. A bad request precludes success. With no output provider,
success returns numbers of the declared widths in order. With an output
provider, success returns the accumulated bytes within the supplied
limit. Startup and later calls share that limit.

These are theorems about the AnTT model used in the Rattle contracts.
They do not prove that the decoder accepts exactly the standard's valid
modules, that each return value and trap agrees with the written
standard, or that the compiled executable isolates untrusted guests.

### Linking and execution

The [missing_provider proof](proofs/Lib.antt) shows that an unknown
provider anywhere in a module's import list makes resolution fail,
regardless of the bindings established by earlier imports.

The [linker](src/linking.rt) matches imports by module name, export name and
kind. It checks function parameter and result types, global value types
and mutability, and table and memory limits. A supplied memory can meet a
minimum through growth. A requested maximum requires a declared maximum
no larger than the requested one. Reexports preserve the original addresses
and limits.

Parameters and results use the four WebAssembly 1.0 numeric types.
The interpreter supports numeric
operations and conversions, constants, `nop`, `drop`, `select`,
`unreachable`, locals, globals, structured control flow, loads and
stores, `memory.size` and `memory.grow`. Direct and indirect calls can use the
same instructions.
The validator checks every function, including code that never runs.

Each command creates a [fresh store](src/instance.rt) shared by the supplied
modules. Each definition gets its own storage. Imports refer to the
provider's storage. Immutable imported globals can supply initial values
and segment offsets. The interpreter prepares the new globals and all
table and memory writes before changing any shared state. An import or
segment failure leaves the original store intact. Once initialization
succeeds, the interpreter runs the start function once if present.
A startup trap normally ends the command. Writes completed before
the trap persist, including functions installed in imported tables. Those
functions keep their defining instance even when startup fails. The failed
module's exports remain unavailable.

The [local variable store](src/locals.rt) starts with the arguments and
zeroes for other locals. It keeps one slot per assigned local, so a loop
can update the same local repeatedly without growing the store. Declaring
unused locals takes no extra slots. The [control stack](src/control.rt) tracks block boundaries, loop
entry points and branch results. A branch to the outermost label returns
from the function.

The interpreter keeps an explicit call stack. Each function has its own
arguments, locals, operands and control stack. Each call uses the defining
module's global, memory, table and function bindings, even across a
reexport. For [indirect calls](src/indirect.rt), the last segment covering
a table entry supplies its function. The interpreter compares parameter
and result types, allowing equal signatures at distinct type indices.
An absent entry or signature mismatch traps.

The [control proofs](proofs/CoreControl.antt) check individual steps against
handwritten [Core 1.0 control rules](https://github.com/WebAssembly/spec/blob/977f97014c962f7bd1291fcc6d28b41a924882bf/document/core/exec/instructions.rst#L627-L949).
They show how the interpreter finds a matching `else` or `end`, selects a
`br_table` entry or its default, and discards inner labels and temporary
operands. A loop branch keeps the loop label and restarts the body.
A block exit or return can carry one result.

For calls, the proofs check argument order, the saved return position,
the caller's remaining operands and locals, and how a result reaches the
caller. Indirect calls check parameter and result types at the resolved
address.

The [recursive call proof](proofs/Calls.antt) covers all Core 1.0 opcodes
across linked Wasm instances. Direct calls, table calls and public
requests use the same entry checks for guest and host functions.
A host frame takes one cycle. A read returns the supplied byte or traps
out of bounds. A write appends a byte, traps on an invalid value or
exhausts the shared output limit. Each suspended frame retains the caller's
module, locals, remaining operands and validation state. The callee
uses its own code and bindings. The [argument proof](proofs/Arguments.antt)
shows that the validator's reverse pops select the arguments passed
in declaration order.

The [function linking proof](proofs/FunctionLinking.antt) follows
function indices through mixed imports and local declarations.
Appending another instance preserves each resolved signature. For an
indirect call, a failed table lookup or signature check traps before
entering the callee. A provider can call back into a later module through
a shared table.

`Linked.execution` starts with a resolved function and accepted arguments.
For every fuel budget it rules out `Unsupported`. A successful return has
the declared shape and width. On return, trap or exhaustion, every
memory still has a flat byte representation and aliases of each global
still agree on type, mutability and value width. Table entries and the
numbers of memories and globals stay fixed. Remaining page allowance
cannot increase. `Calls.invocation` retains the more specific effects for
a standalone instance. `Calls.execution_result` shows that exhaustion
with fuel left requires at least 1,024 charged steps from the root
unless an output provider has reached its limit.

The [leaf call proof](proofs/LeafCalls.antt) connects call entry, execution
and return for a callee that makes no further calls. Given a resolved
direct or indirect call with the required arguments, `call` applies
the [function body proof](#structured-control-flow)
below. After charging for the call, the callee runs with the remaining
fuel. If it returns, the caller resumes at its next instruction with its
own locals, labels and earlier operands, plus any result. The caller
inherits the updated store and remaining fuel. A trap or fuel exhaustion
stops execution without resuming the caller.

This leaf result allows an arbitrary stack of suspended callers and
multiple instances. It assumes the call site and argument types are
correct.

The prototype permits 1,024 active calls. Without `--fuel`, each start
function and requested call gets a fresh budget of one plus the larger of
1,500,000 and the entry function's instruction count. This allows a full
64 KiB page scan in the official memory growth tests. These limits are
specific to the prototype.

The [execution loop](src/execute.rt) charges a step before each transition.
A host `read` or `write` completes in one step in addition to the calling
instruction. Nested calls use the same counter. The [loop invariant](proofs/Invariants.antt)
relates both the outcome and remaining fuel to the [AnTT model](specs/Lib.antt).
The [entry contract](src/execute.rt) checks that the step count never
decreases and stays within a supplied command limit. Each subsequent
start or call receives the remaining fuel.

The [fuel proof](proofs/Fuel.antt) shows that the reported count is
the minimum explicit fuel limit for a successful command. If a command
succeeds with `--fuel` and reports `n` steps, replaying the same inputs
with any limit of at least `n` produces the same response, step count
and page usage. Every smaller limit yields `Exhausted`. This includes
linked modules, expected link failures or startup traps, host reads
and writes, and batches of requests. The theorem concerns the shared
limit supplied to `execute::invoke`.

[FuelReplay.minimum](tests/FuelReplay.v) proves the same threshold for
the Coq batch relation starting from provider and module bytes. It also
covers successful runs with the default per-call budget. If the reported
count is below 2⁶⁴ − 1, that count suffices as a shared limit for the
entire replay. At 2⁶⁴ − 1 a default run may have saturated the counter.
Every smaller limit still exhausts, but the count alone can no longer
guarantee that a replay will succeed.

[FuelReplay.all_limits](tests/FuelReplay.v) also covers traps, rejected
commands and runs that exhaust every allowance. Fix the module bytes,
providers, requests, startup mode and page quota. Either every explicit
64-bit fuel limit yields `Exhausted`, or there is a least limit that
produces a different report. Every smaller limit exhausts. Every larger
limit produces that same report, including the first fault if there is
one. This classification does not distinguish an infinite loop from
other causes of exhaustion, such as a full output buffer.

### Exact results for startup and request batches

[`Reports.public`](proofs/Reports.antt) proves that the public invocation
model and a separate evaluator produce the same report or the same
first error. It applies to byte-valued modules and inputs, bounded
output providers and word-valued arguments. It covers provider and
main start functions, expected link failures and startup traps,
invalid requests, global reads and calls across linked instances.
There is no restriction on the instructions in a validated body.

The reference evaluator resolves function signatures and global slots
by indexing the linked instances. A missing slot or a mismatched argument
list rejects the request. The proof covers these checks for the main
instance, named providers and re-exported functions.

The [CLI](src/main.rt) proves the input bounds required by that theorem
at the call to `command`. The [loop invariants](proofs/Invariants.antt)
track module and input providers and every request in the batch.
[`Reports.command_result`](proofs/Reports.antt) connects the total function's
contract to the reference result. Success returns values or buffered
bytes, fuel used, pages allocated and the output byte count. Failure
returns only a status code, 1 for rejection, 3 for a trap or 4 for
exhaustion. A failed batch releases no partial report.

[RuntimeCorrectness.public](tests/RuntimeCorrectness.v) proves that each
batch has exactly one command result. Coq and Lean check the same five
equations in [Lib.antt](specs/Lib.antt) against an inverse that recovers
the original report. The inverse rejects unrecognized statuses, a nonzero
byte count for a numeric response and any count that differs from the
length of the returned output. This check is part of the proof and adds
no runtime work.

The proof starts with the parsed requests and the bytes supplied by
the host. Argument parsing, file contents, formatting, writes and the
process exit itself remain outside this functional guarantee. The CLI
also uses status 2 for argument and I/O errors.

Before execution, [`Imports.exact`](proofs/Imports.antt) compares the
loader with rules that resolve each import to a typed external value,
then collect the bindings in declaration order. Names match byte for
byte. Function signatures compare parameter and result types across
modules. Tables and memories must satisfy the requested minimum and
maximum, including after growth and re-export.

[`Initialization.exact`](proofs/Initialization.antt) compares allocation
with a construction of the new store from the old one. It checks all
element and data ranges using the starting offset as a 32-bit word and
the end as an unbounded sum. `Initialization.constant` uses the reference
index decoder for imported globals, signed base-128 digits for integers
and little-endian bit patterns for floats. `Initialization.initialized`
proves the resulting flat byte sequence and the value at every address.
The last segment covering an address supplies its byte. Addresses outside
all segments retain their old values, including in imported memory.
A failed placement leaves the provider store unchanged. A start
function that traps can leave earlier writes visible.

[`Machine.exact`](proofs/Machine.antt) compares the outcome, store and
remaining fuel from any reachable machine state for any budget.
The proof relates one charged step at a time, then uses induction on
fuel. It covers loops and recursive calls even when the budget runs
out. It makes no claim that an arbitrary Wasm program terminates.

The evaluator uses the following rules for
[Core 1.0 instructions](https://github.com/WebAssembly/spec/blob/977f97014c962f7bd1291fcc6d28b41a924882bf/document/core/exec/instructions.rst).

* The [operand rules](proofs/Reduction.antt) put the top value first.
  They decode integer literals with unbounded base-128 digits and a
  sign correction, and floating-point literals with a little-endian sum.
  Locals are a function from indices to values.
* The [control rules](proofs/Continuations.antt) count labels from the
  innermost construct. They compute the distance to the matching
  delimiter, select a branch table entry or its default, and retain
  only the target's stack prefix and any branch result.
* [Calls](proofs/Machine.antt) remove arguments from the top of the
  stack and restore their parameter order. Indirect calls search
  element segments newest first. Returning restores the suspended
  frame and pushes any result. Host reads and writes also use this rule.
* The [memory rules](proofs/ArrayMemory.antt) read a flat byte sequence
  and decode the offset independently. `ArrayMemory.stored` proves that
  flattening a write replaces the corresponding byte range.
  `ArrayMemory.grown` proves that successful growth appends zeroes.

[`Machine.Derives`](proofs/Machine.antt) describes a finite run without
consulting a fuel budget. Each charged step records its resulting store.
`Machine.unique` proves that both result and store sequence are unique.
`Machine.accounted` recovers this sequence for every return, trap or
terminal resource failure from a well-typed linked call. If fuel runs
out first, the proof gives the exact number of steps and the resulting
store, even for an infinite loop. This covers recursion and host calls.
`Machine.trace_of` and `Machine.witness_result` prove both directions.
Every evaluation has a trace or a live prefix, and every such witness
determines the exact outcome and remaining fuel. [Coq](tests/MachineTrace.v.in)
also connects this characterization to [mixed execution](tests/MixedExecution.v)
at every reachable stage of loading and running a batch.

`Machine.metered_call` proves that replay under any budget agrees with
the runtime. A shorter budget stops at the corresponding store and
reports exhaustion. The usage counter saturates at the maximum `u64`.
The trace exists only in the proof. A loop can run forever without fuel
limits, and the proof makes no general termination claim.

For bodies without calls or nested control, [`Evaluation.outcome`](proofs/Evaluation.antt)
also computes a value or trap and the store after each charged step
without consulting a budget. `Evaluation.unmetered` proves that the
default allowance suffices for those bodies.

The reference validator and decoder use the same integer field rules
and function index spaces. Public argument checking allows the full
64-bit range for `i64` and `f64`, and requires the upper 32 bits to be
zero for `i32` and `f32`. The proof uses the types of the resolved
function, including calls through re-exports.

Some definitions remain shared between the runtime contract and the
reference rules. These include the UTF-8 predicate proved above, host
instance layouts, store representation, byte writer, resource limits
and mathematical integer and floating-point operations. Floating-point
arithmetic chooses a canonical NaN.
The reference rules are handwritten. Their correspondence with the W3C
specification and the native executable remains an open proof obligation.

### Integer operations

The [integer operations](src/integer.rt) use bit patterns for both signed
and unsigned arithmetic. Division by zero, remainder by zero and signed
division of the minimum value by minus one trap. Signed remainder in
that last case returns zero. Signed division rounds toward zero, so
`-7 / 2` gives `-3`. A signed right shift rounds down, so `-7 >> 1` gives `-4`.

The [integer proofs](proofs/CoreInteger.antt) relate the [AnTT model](specs/Integer.antt)
to handwritten rules for 61 Core 1.0 [integer operations](https://github.com/WebAssembly/spec/blob/977f97014c962f7bd1291fcc6d28b41a924882bf/document/core/exec/numerics.rst#L140-L614)
and [integer conversions](https://github.com/WebAssembly/spec/blob/977f97014c962f7bd1291fcc6d28b41a924882bf/document/core/exec/numerics.rst#L1371-L1413).
For each decoded opcode with operands that fit their declared widths,
AnTT checks the validator's input and result types and one interpreter
step. Success replaces just the operands with the result. A trap produces
no result. Arithmetic results fit the operand width, and bit counts never
exceed it. The proofs also cover bitwise operations, shifts, rotations,
comparisons, zero tests, wrapping and both extensions.
Constants and conversions involving floats are outside these proofs.

### Floating point

The [floating-point operations](src/floating.rt) use Rattle's IEEE 754
model for `f32` and `f64`. Arithmetic chooses a positive canonical NaN
whenever the result is NaN. Both `min` and `max` propagate NaNs and
order negative zero before positive zero. Reinterpretation, `abs`, `neg` and
`copysign` operate directly on the bits. This preserves NaN payloads,
including the quiet bit, and distinguishes the signs of zero.

The [numeric conversions](src/conversions.rt) round integers directly to
the target precision. Conversion to an integer truncates toward zero and
then checks the destination range. NaNs, infinities and out-of-range values
trap. A negative fraction greater than −1 converts to unsigned zero.

The [floating-point proofs](proofs/CoreFloat.antt) cover the other 62
numeric operators without immediates. Together with the integer proofs,
they check the validator's types and one interpreter step for all 123.
They assume a decoded instruction and operands that fit their declared
widths. The [Core 1.0 rules](https://github.com/WebAssembly/spec/blob/977f97014c962f7bd1291fcc6d28b41a924882bf/document/core/exec/numerics.rst#L616-L1364)
are handwritten in AnTT and rely on Rattle's IEEE 754 model. The proofs
check ties to even, comparisons with NaNs, signed zeroes in `min` and
`max`, and the bits preserved by sign operations and reinterpretation.
For arithmetic results, encoding and decoding recovers the same IEEE value,
including the chosen canonical NaN. `CoreFloat.permitted_nan` describes
the [permitted NaN bit patterns](https://github.com/WebAssembly/spec/blob/977f97014c962f7bd1291fcc6d28b41a924882bf/document/core/exec/numerics.rst#L721-L744)
for either width. The positive canonical result belongs to both the
canonical and arithmetic sets, for any input signs and payloads.

For [float-to-integer conversions](https://github.com/WebAssembly/spec/blob/977f97014c962f7bd1291fcc6d28b41a924882bf/document/core/exec/numerics.rst#L1415-L1465),
the proofs compare the runtime's range check with the exact truncated
integer. For example, `i32.trunc_f64_s(-2147483648.5)` returns the minimum
signed `i32`. The [pinned reference interpreter](https://github.com/WebAssembly/spec/blob/977f97014c962f7bd1291fcc6d28b41a924882bf/interpreter/exec/i32_convert.ml#L25-L33)
checks the untruncated input and traps for this case.
The [Coq comparison](#float-to-integer-truncation) also checks the
input bits and identifies where WasmCert's signed conversions disagree.

### Structured control flow

The [function proof](proofs/Structured.antt) connects decoding, validation
and execution for Core 1.0 functions without calls.
It covers all 123 numeric operators, the four constants, all 25 memory
instructions, locals, globals, stack operations and nested control flow.

Three results explain how validation predicts the next runtime stack.

* The [delimiter proof](proofs/Delimiters.antt) shows that the interpreter
  can find the matching `else` or `end` in a validated body. It checks
  the types at the destination even when the skipped code contains
  unreachable instructions or nested blocks.
* The [frame proof](proofs/Frames.antt) relates runtime labels to the
  validator's control stack. Entering and leaving blocks, loops and
  conditionals preserves the operand types below each frame.
* The [branch proof](proofs/Branches.antt) covers `br`, `br_if`, `br_table`
  and `return`. It checks the label selected by the actual table index
  or the default. Branching to a loop restores the entry stack. Other
  targets can take one result. A false `br_if` pops only the condition.

The [local variable proofs](proofs/CoreLocals.antt) show that parameters
start with the supplied arguments and other locals start at zero. A write
changes what a read at that index returns and leaves all other indices
unchanged. The interpreter stores only the slots written so far.

The [global linking proof](proofs/GlobalLinking.antt) starts with
byte-valued global section contents and a consistent type and mutability
for each existing provider slot. Given successful checking, import resolution
and allocation, `linked` shows that every declared global resolves to
a slot of the right type, mutability and value width. A global initializer
can read only an immutable import.

The [global access proof](proofs/Globals.antt) uses that binding for
bodies that access globals. A write preserves the binding and leaves
unrelated slots unchanged. `read_after_write` checks that another import
of the same slot sees the new value. `Linked.allocated` extends the
shared layout with fresh slots and keeps earlier bindings valid.

`Structured.body_result` checks the interpreter loop for every fuel
budget. The proof follows the remaining fuel because a branch can
revisit earlier instructions. A successful return has the declared
result width. A trap requires a potentially trapping instruction in
the body. Exhaustion leaves no fuel. All three outcomes exclude
`Unsupported` and preserve the global and memory guarantees. A validated
loop can still exhaust any finite budget.

`Structured.invocation` assumes the resolved function and signature
match the decoded, validated body, the signature and local types are
valid and the 64-bit arguments pass the entry check. Bodies that use
memory also require a resolved memory matching the flat byte sequence
described below. These are type and memory preservation results. Full
equivalence of every execution to the written standard remains open.

The [single-path proof](proofs/Preservation.antt) gives stronger fuel
guarantees for the subset without nested control constructs. An early
exit skips the remaining instructions. A successful call uses one step
per executed instruction plus one for the implicit end. If a call traps
after `n` steps, instruction `n` must be a potentially trapping operation.
Only the completed prefix can change memory.

### Linear memory

`--memory-pages` accepts an unsigned decimal count from 0 through 2⁶⁴ − 1.
Each memory definition consumes its initial size once, including in linked
modules. Imports and re-exports share that memory. For example, two
one-page memories under `--memory-pages 3` leave one page for either to
grow. A zero budget still allows memories with zero initial pages.

If the initial size will not fit, execution ends with status 4 before
segment placement. Failed linking or placement consumes no pages. An
expected start trap retains the pages allocated up to the trap.

[`PageBudget`](proofs/PageBudget.antt) proves that the sum of all memory
sizes plus the remaining allowance stays constant through linking,
initialization, growth and execution. This includes failed growth and
traps. The runtime computes usage by subtracting the remaining allowance.
[`Reports.exact`](proofs/Reports.antt) proves that this equals the sum
of logical pages in the final store. Importing the same memory multiple
times never increases that sum.

Each [memory](src/memory.rt) uses a directory of 64 KiB pages.
Instantiation and growth reserve logical pages. The first write to a
page allocates its bytes and extends the directory through that page
if needed. Untouched pages read as zero, even across a gap in a 4 GiB
memory. Repeated stores update the same bytes in place. Each byte lookup
uses a page index and an offset, independent of the number of stores.

The interpreter checks all data segments before writing any of them to
shared memory, then applies them in order. Stores and data segments copy
one slice per page, replacing only the bytes they cover. The
[AnTT proofs](proofs/Lib.antt) show that these copies agree with the
[byte-by-byte specification](specs/Linear.antt). An in-bounds write
preserves the bounds of one directory entry per logical page and at most
65,536 bytes per entry.

The page budget limits logical Wasm memory. Writing a single byte can
allocate a full page. The directory, spare allocation capacity and other
runtime state also use host memory. The proofs do not bound process memory.

The [address check](specs/Linear.antt) adds the offset to the unsigned
base address without wrapping. The entire access must fit. An out-of-bounds
load or store traps, including an access that crosses the last byte.
Growth returns the old size in 64 KiB pages or `4294967295` if it would
exceed the declared maximum, 65,536 pages per memory or the remaining
command budget. Omitting `--memory-pages` leaves the per-memory limits in
effect. The [growth contract](src/memory.rt) preserves the sum of the
memory size and remaining budget. Failed growth leaves both the memory
and the budget unchanged. Existing data survives growth.

#### Checking the Core 1.0 memory rules

The [memory proofs](proofs/CoreMemory.antt) compare the interpreter's
[`apply_memory`](specs/Lib.antt) with a flat sequence of bytes for all
25 [Core 1.0 memory opcodes](https://github.com/WebAssembly/spec/blob/977f97014c962f7bd1291fcc6d28b41a924882bf/document/core/binary/instructions.rst#L131-L159).
`Matches` relates the page count and every byte to that sequence, with
zeroes beyond its end. The flat sequence exists only in the proof.

| Core rule | What AnTT checks |
| --- | --- |
| [Allocation and data segments](https://github.com/WebAssembly/spec/blob/977f97014c962f7bd1291fcc6d28b41a924882bf/document/core/exec/modules.rst#L638-L678) | `initial` starts with zeroes. For byte payloads, `segment_writes` shows that successfully prepared segments replace in-bounds slices in order. |
| [Loads](https://github.com/WebAssembly/spec/blob/977f97014c962f7bd1291fcc6d28b41a924882bf/document/core/exec/instructions.rst#L394-L466) | `load_step` reconstructs the little-endian bit pattern, applies sign extension where required and leaves memory unchanged. |
| [Stores](https://github.com/WebAssembly/spec/blob/977f97014c962f7bd1291fcc6d28b41a924882bf/document/core/exec/instructions.rst#L470-L543) | `store_step` replaces only the selected slice with the low bytes of the value. Both loads and stores trap exactly when the full access exceeds the byte length. |
| [Size and growth](https://github.com/WebAssembly/spec/blob/977f97014c962f7bd1291fcc6d28b41a924882bf/document/core/exec/instructions.rst#L546-L625) | `memory_size` counts pages. `memory_grow` appends zeroes or returns the failure value with memory and budget intact. Core permits the host to refuse growth. |

The [memory proofs for sequences](proofs/MemoryEffects.antt) connect
these rules to execution across multiple instructions. For byte-valued
data segments,
`local_region` establishes the flat representation after successful
allocation with a valid initial page count. `imported_region` preserves
it when applying segments to an imported memory that already satisfies
the representation.

Memory operations can change only the bound memory and page budget.
Imports that share its slot see the
same writes. Other memory slots, globals, table entries and host output
stay unchanged. The declared maximum stays fixed, and each new page
consumes exactly one page of budget. Without a completed store or
`memory.grow`, memory and its budget stay unchanged.

The rules are a handwritten reading of the standard. Reviewing that
translation remains part of the trust boundary.

### Proofs and tests

Rattle checks termination without panic and agreement with the AnTT
specification on success and failure for the decoders, section count,
signatures, imports, local declarations, exports, start function, segments
and function bodies. The validator's contract covers acceptance and rejection
from the original bytes through the last function result. Its AnTT model uses
the [stack rules](specs/Stack.antt) and [instruction types](specs/Operators.antt).
The integer decoder returns a value in range and a positive length within
the input. A successful load or store argument consumes at least two bytes
and fits within the remaining input. The [loop invariant](proofs/Invariants.antt) bounds the count and
relates the remaining scan to the original input. Each successful section
step shortens the remaining input, even for an empty payload. The
[proofs for borrowed values](proofs/Lib.antt) show that adding each entry
preserves the sequence of decoded types, imports, functions, globals,
exports, segments, instructions or bodies. Lookup proofs relate the borrowed
type and function tables to the signatures and declarations in the specification.
The execution contract starts with the supplied bytes and requests. It
covers provider resolution, instantiation, calls, global reads and faults.
The translation of the written standard into AnTT still requires human review.

The [pinned WebAssembly 1.0 suite](https://github.com/WebAssembly/spec/tree/977f97014c962f7bd1291fcc6d28b41a924882bf/test/core)
ships as a single checked archive. The validator tests compare exit status
and empty output for 2,527 binaries. They cover 877 valid modules, 989
invalid modules and 661 malformed binaries. The valid group includes 97
modules with expected linking or instantiation failures. For all 701 modules
in the six binary fixture files, the runner also compares WABT's output
byte for byte with the original strings, including padded encodings.

The interpreter tests check **15,788 returns, 458 traps and 15 resource
limits** across 60 scripts. The runner accounts for 71 of the 73 core
scripts. The two remaining scripts, `token.wast` and
`utf8-invalid-encoding.wast`, contain only text syntax cases. The binary
interpreter also skips 252 malformed text cases in the other scripts.
The runner supplies a Wasm implementation of
the suite's `spectest` module with no-op print functions. It calls the
export containing a NUL byte in `names.wast` through a Wasm alias because
Linux cannot pass that name in an argument.

Separate instantiation checks cover all 877 valid binaries. Of the 715
without imports, 696 start successfully, 18 have segments that do not fit
and one traps during startup. Of the 162 with imports, 84 start successfully,
77 fail linking or segment placement and one traps during startup.

[Executable tests](tests/decoder.py) check 61 unsigned and 20 signed fields from
[binary-leb128.wast](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/binary-leb128.wast)
and 32 header cases from [binary.wast](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/binary.wast).
The tests reuse 55 unsigned cases as complete modules, including 12 with
malformed load or store arguments. They check 30 section count and size
cases and 15 invalid encodings of the reserved byte for `call_indirect`,
`memory.size` and `memory.grow`. The code tests cover the two official local count cases,
six function/code count cases and all 20 signed constants
in both global initializers and function bodies. The two official UTF-8 suites for
[module](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/utf8-import-module.wast)
and [field](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/utf8-import-field.wast)
names supply 352 malformed modules.
Whole-module tests cover all ten [custom section cases](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/custom.wast)
and 176 [malformed UTF-8 custom names](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/utf8-custom-section-id.wast).
One module contains all 11 standard sections interleaved with custom
sections. The tests add a trailing byte to each standard payload in turn
and check that the decoder rejects the whole file without printing.

The tests use [WABT's wast2json](https://github.com/WebAssembly/wabt/releases/tag/1.0.42)
to convert nine modules from [start.wast](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/start.wast),
41 from [elem.wast](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/elem.wast)
and 45 from [data.wast](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/data.wast)
to binary. In temporary copies, the tests spell four table references as
`(table $t)` and four memory references as `(memory $m)` so WABT recognizes
them. The declaration checks include a start function that traps and 26
modules whose segments fail to fit at instantiation. The interpreter tests
read memory after startup in both self-contained examples with a `get`
export. They also exercise all four numeric types in
[globals.wast](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/globals.wast),
mutations across calls and a trap during startup.

For numeric instructions, WABT assembles the first module from each of
nine official test files. The tests compare the decoded operator names
and local indices against the original text for all 123 functions. They
also run the 700 return assertions and 18 trap assertions from
[i32.wast](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/i32.wast)
and [i64.wast](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/i64.wast).
The `f32_cmp` and `f64_cmp` suites supply 4,800 comparisons. The
`f32_bitwise` and `f64_bitwise` suites supply 720 exact bit-pattern checks.
The tests also run 5,000 arithmetic assertions from `f32.wast` and
`f64.wast`, plus 342 returns and 67 traps from `conversions.wast`.
The runner translates the older NaN assertion syntax for WABT and checks
the interpreter's canonical choice for both classes of arithmetic NaN.

For memory instructions, the decoder tests inspect the first 23 modules from
[align.wast](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/align.wast)
and all six from [memory_size.wast](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/memory_size.wast).
The decoder reads the bodies of the two modules with invalid result types.
The interpreter tests run 251 return assertions and 32 trap assertions from
[address.wast](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/address.wast)
and [memory.wast](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/memory.wast).
Additional cases exercise overlapping segments and stores, growth failure,
zero initialization and the last byte of a 4 GiB memory.

The tests compare decoded function bodies in all 30 modules from
[linking.wast](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/linking.wast).
These cover imported and local function indices, global reads and writes,
and indirect calls with different type indices. The runner checks 62 returns
and 19 traps in this script. It inspects provider memory and tables in
the process that attempted instantiation. These checks cover rejected
imports, segments that would only partially fit and writes that persist
after a startup trap. The runner rebuilds providers between module cases
and replays the script's `set_mut` and `grow` calls through small Wasm
start functions. This keeps the earlier global update and the growth to
five pages visible to subsequent modules.

For structured control flow, the tests compare the decoded instructions,
result types and branch labels with WABT's `wasm-objdump` in 267 binaries
from the official `block`, `loop`, `if`, `br`, `br_if` and `br_table` suites.
These include modules with type errors or unknown labels. The tests skip
14 malformed text cases and check all three binary branch table count
cases from `binary.wast` directly.

The interpreter also runs 647 return assertions and one trap from
these six suites and the `local_get`, `local_set`, `local_tee` and `return`
suites. A separate example checks that an endless loop exhausts its budget.

The test runner executes successful calls in script order on each instance.
It replays the preceding successful calls when checking a trap or exhaustion
that ends the command. The selected failures have no side effects needed by
later assertions. Stateful cases include the six reads in `start.wast`,
all 46 assertions in `globals.wast`, all 36 assertions in
`memory_size.wast` and all 84 in `memory_grow.wast`, including six
full-page scans for zero initialization. The tests also run 49 return
assertions from `load.wast`, `store.wast` and `stack.wast`.

The [direct](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/call.wast)
and [indirect](https://github.com/WebAssembly/spec/blob/wg-1.0/test/core/call_indirect.wast)
call suites supply 163 return, 14 trap and four exhaustion assertions.
These include factorial, Fibonacci, mutual recursion and dispatch through
structurally equivalent types.

Additional cases cover truncation, trailing bytes, all 256 final byte
values for maximum-length `u32`, `s32` and `s64` fields, section
ordering, payload lengths, value tags, signature order and result arity.
A module with all 11 sections exercises padded lengths, trailing bytes
and truncations in each payload. The AnTT model starts with the
supplied input bytes and output budget. It covers linking, reads, writes,
traps, budget exhaustion, the bytes returned on success and the reported
fuel and page counts. CLI file handling, the 16 MiB caps, stream I/O and
text formatting are outside the proofs.

### Native code and trusted components

The [native tests](tests/decoder.py) locate 62 function symbols and one data symbol
with GNU `readelf`. They compare 25,971 bytes with Lean across 37 complete
symbol bodies and the relocation loop in `_start`. The build checks
59 relative target offsets. The proofs below
specify which paths and behaviors the byte checks cover. Run
[the build](#build-and-test) and the [Lean checks](#lean-4-checks)
on the same revision to reproduce both checks.

**Startup relocations.** The pinned executable maps three disjoint
regions for constants, code and writable data. Its own startup code
reads 230 relative relocations. The native test checks the load
mappings and reads the records at the addresses used by the loop.
Every eight-byte write fits in the data segment.
[Relocate.result](lean/Relocate.lean) checks the loop's 55 bytes,
including the three PC-relative addresses and both jumps. For any
load address where the image fits, the loop applies the records in
order and preserves every byte outside the writable segment, including
the code and the relocation table itself. This assumes the mapped bytes
at loop entry. The Linux loader and the rest of `_start` remain outside
the proof.

[ProcessorRelocate.result](tests/ProcessorRelocate.lean) proves the same
ordered updates under the independent processor's instruction semantics,
fetching all 12 instructions from memory. Its memory bridge proves that
the processor's modular addresses and little-endian writes implement the
existing `Relocate.applyRows` specification under the nonwrapping image
bounds. Stores preserve the code image at every step. The final state is
at the instruction after the loop, with RBX equal to the load bias and
RSI and RDI at the table end; all other general registers except RAX and
RCX are preserved. Every store stays within the writable segment, and
every byte outside it remains unchanged. This establishes execution in
the processor model, with the same initial table and image obligations;
it does not establish Linux loading or Sail's system and page premises.

**Command wrapper.** [Wrapper.lean](lean/Wrapper.lean) checks the
378-byte `wasm::command` symbol. It follows six register and four stack
arguments into the call to `wasm::execute::invoke`. Given a valid report
back from that call, `Wrapper.result` proves that the wrapper returns
exactly the [command result](lean/Command.lean). Success preserves the
vector contents, step and page counts. The output byte count is zero
for numbers and the vector length for bytes. Errors return status 1,
3 or 4. Both paths skip the destructor calls and restore the caller's
live stack, saved registers and return address.

The proof assumes the calling convention, a stable interpretation of
the returned vector in memory and a stack pointer below 2⁶³ with 184
writable bytes above the stack limit. This includes both return addresses.
The conversion of CLI inputs to argument words remains outside the proof.

**Invocation.** [Invoke.report](lean/Invoke.lean) distinguishes
a duplicate name, a failed provider, a failed main module and the result
of processing requests. It proves that these four cases yield exactly
the [AnTT invocation result](specs/Lib.antt) for any list of providers.
Lean and Coq read the same two `load_providers` equations and the same
`invoke` equation. Lean treats instance names, installation, the
initial store and request processing as parameters.

The executable check requires all 17 blocks in `wasm::execute::invoke`
to be contiguous and cover the symbol exactly. Lean checks the blocks
under the following conditions.

* [Transfer.initialized](lean/Transfer.lean) assumes sufficient stack
  space and a successful allocation. It checks which arguments survive
  the call and how the seven vector stores initialize the 112-byte
  store, including the page quota. [Invocation.initialized](lean/Invocation.lean)
  proves that all 14 words read back correctly and every byte outside
  the allocation stays unchanged.
* [Invoke.Visit.result](lean/Invoke.lean) follows the initial loop test,
  the 48-byte provider records, the compiled name lookup and the back
  edge. Given readable records at every reached index and the specified
  installer behavior, it chooses the same exit and report as the AnTT
  equations. A duplicate skips installation.
* [ProviderCall.result](lean/ProviderCall.lean) follows the actual branch
  address and record offset from lookup into cleanup or one of the
  three installers. `Transfer.result` checks which arguments it passes
  and follows the seven returned words through the register moves and
  stack slots to a fault or the next iteration. `Transfer.main` checks
  the main module's empty name, the original instance count, the flag
  for an expected failure and the arguments passed to `requests`.
  `Transfer.disposed` checks the destructor arguments and order on
  duplicate names, including the optional output vector.
* `Invoke.returned` handles four exits. The compiled code returns a
  fixed error for a duplicate, recovers a fault from the stack or a
  register, or saves six report fields across cleanup. `Invoke.result`
  follows the return into the command wrapper and restores the
  original caller's stack and saved registers. The two frames occupy
  528 bytes, including both return addresses. Nested calls need more.

[Invocation.result](lean/Invocation.lean) joins these blocks. The loop
starts with the incoming count and reads the provider records from
memory. It passes the selected name and payload to the installer and
uses the returned instance vector, store and budget on the next visit.
The proof derives the exit and live result fields for each path. The
wrapper restores the caller and returns a reply that decodes to exactly
the AnTT invocation report. The same byte image supplies little-endian
words and byte slices. `Invocation.prepared` recovers the AnTT input
precondition and the bounds on request count, page quota and sink
capacities used in the Coq proof.

This result assumes `Invocation.Contracts`. The allocator must succeed,
the initialized store and input slices must represent the supplied
values, and installers must implement their typed operations and preserve
the remaining inputs. The request handler must return a correctly
represented report. The next proof discharges that last obligation.
The model assumes the calling convention, disjoint mapped storage, a
preserved caller frame and stable result vectors across cleanup. It omits the address of the zero-length
name. The checks of the overflow and allocation failure branches identify
their targets only.

**Request selection.** [Request.entered](lean/Request.lean) checks the
frame at the first loop test given the arguments assembled by
`Transfer.main` and 448 more bytes of stack. `Request.item` checks each
reached 56-byte request against both [`request_id` rules](specs/Lib.antt),
also used by [Coq](tests/Requests.v.in). A named request must select a
provider before the main instance. An unnamed request cannot use a main
module that failed to start. The proof checks the selected instance's
export slice, name and kind passed to the lookup. A null argument pointer
selects a global. A non-null empty vector calls a function with no arguments.
[Export.item](lean/Export.lean) follows that selection through the
148-byte `wasm::linking::exported` routine. Given readable 24-byte export
records, it finds the first matching name and kind, checks the low
32-bit tag and extracts the index from the high 32 bits. Missing
providers and exports skip address lookup.

**Request execution.** [Resolution.item](lean/Resolution.lean) follows
the selected index through the two inlined address calculations. A
function import supplies an instance and a function index. A local
function uses the selected instance and subtracts the import count.
The proof checks the registers, argument words and stack slots passed
to `wasm::execute::run`. A global read checks the reference index and
then the shared store index. Either missing slot rejects the request.

[RequestLoop.command](lean/RequestLoop.lean) uses all 24 blocks of
`requests`. It instantiates the handler in `Invocation.result` with
the [batch equations](lean/Batch.lean) shared with Coq. For any number
of requests, a failed lookup returns `Unsupported` and a failing call
returns its fault. Successful calls carry the new store and budget to
the next request. The loop appends at most one word per request.
[Results.appended](lean/Results.lean) checks the capacity calculation
and the little-endian write. Earlier words and bytes outside the written
slot are preserved after any resize. At completion, `Results.report`
checks the saturating page count and the choice of result vector.
A present output sink takes precedence even if it is empty. The wrapper
reads the selected vector from the final memory of that execution.

The three frames require 976 bytes before nested calls.
`RequestLoop.installed` assumes the installed layouts are readable
and separate from result storage. `RequestLoop.Contracts` assumes
each execution helper implements a single `run` and preserves the
unread inputs and accumulated results. Resizing must succeed, retain
the old words and preserve disjoint storage. The checks of cleanup
code cover block encodings and call targets. Destructors, allocation
and the full semantics of the instruction encodings still need
independent verification.

**Function entry and evaluation.** [Execution.command](lean/Execution.lean)
discharges the single-call obligation in `RequestLoop.command`. It uses
the [entry equations](lean/Entry.lean) from [Lib.antt](specs/Lib.antt)
and checks all 894 bytes of `run` and 673 bytes of `evaluate`.

* [Run.checkedEntry](lean/Run.lean) follows the instance, function and
  body indices and the argument check. A missing entry or mismatched
  arguments returns `Unsupported` without charging fuel. A host function
  has code size zero.
* [Clone.result](lean/Clone.lean) checks the 518-byte `with_clones`
  and the 177-byte `add_slots` specialization used by `run`. With
  no arguments the vector stays empty. Otherwise the allocator must
  supply separate space for at least four words or the argument count,
  whichever is larger. `Clone.effect` checks the overlapping first and
  last writes and the 64-byte loop for longer vectors. Each word reads
  back as the supplied argument. Bytes outside the copied range stay
  unchanged by the copy.
* `Run.limit` gives a shared call the unspent part of its limit, or zero
  if already spent. Without a shared limit it gives the call the larger
  of 1,500,001 and the code size plus one. `Run.saturation` caps the
  cumulative charge at 2⁶⁴ − 1. `Entry.remaining` proves that the unused
  allowance cannot exceed the supplied allowance.
* [Evaluate.result](lean/Evaluate.lean) follows the 160-byte machine
  through the loop. The byte at offset 40 distinguishes a live frame
  (0 or 1), a return (2) and a failure (3). Each cycle consumes one
  step, including the terminal cycle. At zero fuel the loop reports
  exhaustion with the current store. [Entry.trace](lean/Entry.lean)
  relates the result and unused fuel in both directions to a finite
  execution or a live cut for any deterministic cycle.
* [CycleDispatch.selected](lean/CycleDispatch.lean) checks the choices
  in the [seven blocks of `cycle`](lean/CycleCode.lean) against
  [the AnTT dispatch rule](lean/Cycle.lean). It follows the 208-byte
  instance, 48-byte body and 24-byte instruction records. A guest step
  selects the opcode and immediate slice and advances the program
  counter once. At the end of the body the frame returns instead.
  Host reads check the full 64-bit offset before loading a byte.
  Missing arguments and invalid function indices return `Unsupported`.

* [Resume.result](lean/Resume.lean) checks the 2,034-byte
  [return routine](lean/ResumeCode.lean). A top-level call returns
  zero or one word and rejects extra values. A nested return pops
  one 128-byte caller and appends the last result, if present, to
  its operand stack. The proof uses the same vector growth and word
  write as the request loop.
* [Leb128.result](lean/Leb128.lean) checks the 161-byte unsigned
  decoder used for function and type indices. For every readable
  slice, the result agrees with `u32_prefix`, including failure.
  Success gives a value below 2³² and a positive width within the slice.
  Five recursive frames suffice.
* [Execute.result](lean/Execute.lean) checks the 2,789-byte
  [instruction dispatcher](lean/InstructionCode.lean) against
  [the call rules](lean/Guest.lean). A direct call selects an imported
  or local function address. An indirect call pops a selector and
  passes its low 32 bits to the resolver. A failed lookup traps.
  For other instructions, `Execute.fault` checks the distinction
  between a trap and an unsupported operation for all 256 opcodes.
* [Indirect.result](lean/Indirect.lean) checks the resolver, table
  lookup and signature check against `Guest.indirect`. The last
  segment covering the slot supplies the address. An absent table,
  empty slot, unknown type, missing function or signature mismatch
  rejects the call. A mismatch never restores an older target.
  [Signature.result](lean/Signature.lean) checks parameter and result
  byte equality, including overlapping scalar loads and the AVX2
  path for slices of at least 256 bytes. The [five routines](lean/IndirectCode.lean)
  cover 1,180 bytes. Native tests overwrite a slot with a function
  that differs in a single parameter and invoke both slots.
* [Enter.result](lean/Enter.lean) checks the 2,639-byte
  [nested call routine](lean/EnterCode.lean) against `Guest.call_enter`.
  The parameter count determines how many operands become arguments.
  An indirect call removes its table selector first. A short stack or
  rejected argument returns `Unsupported` before the depth check.
  With 1,023 suspended callers, another valid call returns `Exhausted`.
  Otherwise `Enter.pushed` proves that the 128-byte write preserves
  every earlier frame. `Enter.reloaded` proves that the address used
  by `resume` reads back all 16 saved words, including the shortened
  operand vector, even if the caller buffer moved. Only the low byte
  of word 5 records whether the caller returns a value.
  `Enter.restoredFlag` proves that the flag survives restoration for
  any contents of the seven padding bytes.
* [Tick.result](lean/Tick.lean) checks the 1,335-byte
  [non-call dispatcher](lean/TickCode.lean) against the same
  `tick_rule` that [Coq](tests/RuntimeInstruction.v.in) uses.
  Opcodes 2 through 15 go to `branch`. The remaining non-call
  instructions go to `advance`. Lean checks that the flag passed to
  `branch` in R9 agrees with the active frame. On success, `Tick.packed` checks
  how each helper's registers become the next machine state.
  On failure, a zero RDX from `branch` keeps the original store.
  A zero RAX from `advance` selects the store returned in RDX.
* [Step.result](lean/Step.lean) connects dispatch to the evaluation
  loop. A successful read supplies one zero-extended byte. A successful
  write resumes with an empty vector. Host faults return immediately.
  For a guest instruction the proof checks the selected record, code
  slice, instance address and advanced machine passed to the callee.

The path from the command wrapper through `instruction` and `enter`
requires 3,712 bytes of stack, including return addresses. Decoding
and indirect resolution return before `enter` uses that stack space.
`Execution.installed` assumes readable layouts, representable budgets
and a correctly represented initial frame given the copied vector.
`Clone.fresh` requires a successful resize that preserves the source
and the caller's live data. The copy and slot helpers together use
208 bytes of stack inside the allowance for `evaluate`. Allocation
needs additional space.
`Enter.Ready` requires readable declarations and a valid caller vector.
It assumes the library splits the operands at the requested index,
preserves the store and signatures, and supplies enough space on growth.
The layout must represent the fresh callee and the saved caller after
the write. `Execute.Ready` also requires the type and segment layouts
for indirect calls. For other instructions, `Tick.Ready` assumes that
the selected helper implements its rule and preserves the required
memory layout. A successful `advance` needs a nonzero label pointer.
`Step.Contracts` assumes the input and output buffers are
separate from live data and that saved frames satisfy `Resume.ready`.
The latter requires the layout of the restored caller to remain valid
when the operand vector changes. These assumptions and those about
installers, allocation, cleanup and the calling convention remain open.

[Coq](tests/RuntimeCorrectness.v) and Lean share the three
[`ReportFits` equations](specs/Lib.antt). When the request count,
page limit and sink capacities fit in 64 bits, Coq proves that the
computed report meets these bounds. [MixedBatch.results](tests/MixedBatch.v)
recovers each numeric result from a WasmCert value and proves there is
at most one word per request. Output bytes come from the bounded sink.
`Wrapper.representable` proves that these field widths are necessary
and sufficient to represent the report with 64-bit registers and an
abstract vector of 8-bit bytes or 64-bit words.

**Provider lookup.** [Lookup.result](lean/Lookup.lean) checks the
151-byte `wasm::linking::provider` loop on readable, nonwrapping
slices. It follows 208-byte instance records, compares name lengths
and calls `rattle_compare` only for equal lengths. The result is absent
or the index of the first matching name, even if several instances
have that name. `Lookup.first` proves agreement with Lean's list search,
which the invocation proof uses to detect duplicates. Coq and Lean read
the same [two provider equations](specs/Lib.antt).

[Compare.result](lean/Compare.lean) checks the 486-byte
`rattle_compare` helper. Its low 32 result bits are zero exactly when
the byte sequences are equal. Lean models the short loads, overlapping
final word, groups of four words and vector comparisons. On a mismatch
it checks how subtraction and the trailing-zero count select a differing
byte. The model assumes two readable slices. It abstracts over the order
of reads and proves only the equality test used by lookup.

The native tests vary names around 8, 32 and 160 bytes and place a
difference in each vector of a second 128-byte iteration. Each case
updates one provider, observes both and tries to register a duplicate.

**Argument checking.** [Arguments.result](lean/Arguments.lean) checks
the 93-byte `wasm::execute::accepts` loop on readable, nonwrapping
slices of type tags and argument words. It proves the exact return
value in RAX and the addresses read. The loop checks that the counts
match and reads a word only for an `i32` or `f32` parameter, where the
word must fit in 32 bits. `Arguments.within` bounds all reads by the
two slices.

[ProcessorArguments.result](tests/ProcessorArguments.lean) also proves the
return value using note 000015's independent instruction semantics and
instruction fetch from memory. It uses the same argument equations,
requires the two list lengths to fit the machine counters, and includes
empty lists, mismatched lengths and early rejection. For every choice of
unspecified processor values, execution terminates with the specified
Boolean in RAX, leaves memory unchanged, restores RIP from the eight-byte
stack word, advances RSP by eight, and preserves RBX, RBP, RSI, RDI and
R12–R15. Every recorded event is a non-store.

This theorem assumes the code and input representations are already in
the model's total byte memory. It does not establish mapped pages,
canonical addresses or operating-system behavior. Exact read-address
agreement and bounds still use the handwritten `Arguments` model above.

Coq and Lean use the same three [argument equations](specs/Lib.antt).
For linked guest and host functions,
[MixedLinking.arguments](tests/MixedLinking.v) proves that a call
passes this check at its resolved address exactly when a registered
function accepts WasmCert values with those bit patterns. A missing
target or invalid argument list leaves the store and budget unchanged.

**Host output.** [Output.result](lean/Output.lean) checks the 216-byte
`wasm::execute::write_byte` routine against the [AnTT write
rule](specs/Lib.antt). For every 64-bit argument it checks the return
tag, store pointer, live stack, return address and writes. Invalid
bytes trap before the quota check. An absent channel and a full channel
have different failure tags. On any failure the routine emits no writes
to the store or buffer.

`Output.within` bounds the new byte by both the allocation and the
host limit. `Output.stored` checks the resulting descriptor and every
byte, including when a full vector grows. Lean checks the call target,
arguments and use of the returned pointer. It assumes the allocator
returns a valid buffer with the old bytes intact and preserves the
limit and stack spills. Allocation failure can abort the process.
[OutputMemory.effect](lean/OutputMemory.lean) replays the writes in
one byte image. It proves that the descriptor and appended byte read
back correctly and that every byte outside those regions is unchanged
from the original heap, or from the heap returned by the allocator
after a resize. The model assumes a capacity below 2⁶³ and a disjoint
stack. The caller needs 56 bytes above the stack limit plus the
allocator's own stack space.

**Signed constants.** [Constant.lean](lean/Constant.lean) checks all
108 bytes of `wasm::integer::constant`. For any readable slice,
`Constant.result` follows the conditional branches and the backward
recursive call. It proves the AnTT result in RAX, the return address,
restoration of RBX and the live stack, and the exact list of addresses
read. `Constant.within` bounds those reads by the slice. For a signed
LEB128 encoding, including padding, `Constant.signed` proves that RAX
contains the mathematical integer modulo 2⁶⁴.

The slice must fit without address wrap and be disjoint from the
writable stack. The stack pointer starts below 2⁶³. Each call needs
32 bytes above the stack limit, including its return address. For a
valid `i32` immediate 160 bytes suffice, and for `i64` 320 bytes suffice.
The function receives a slice after decoding. It does not check the
encoding or the caller's choice of slice.

**Memory loads.** [Load.result](lean/Load.lean) checks all 230 bytes of
`wasm::memory::load`. For every 32-bit address and width, the helper
returns the [AnTT result](specs/Linear.antt) and restores the saved
registers, stack and return address. Each heap read lies inside the
descriptor table or a backing page. Missing pages and bytes read as
zero. The proof covers reads across page boundaries and sign extension
of the most significant byte.

The model assumes readable, nonwrapping descriptors and byte slices
separate from the stack. RSP starts below 2⁶³. Each call needs 48
writable bytes above the stack limit, so 384 suffice for a Core load.
`Load.within` proves that the helper signals failure exactly when the
range exceeds the 32-bit address space. The caller must first check the
logical memory size. Coq checks that [caller rule](#memory-loads).
The compiled caller remains outside this native proof.

**Memory writes.** [Write.lean](lean/Write.lean) checks three routines
against the same six AnTT equations as [StoreViews](tests/StoreViews.v.in).
`Write.put_result` covers the 255-byte single-page helper, including
extension of the page table and zero padding of short pages.
`Write.result` covers the 201-byte loop that splits a source slice into
page-sized chunks. `Write.effect` proves what a subsequent read returns
at every address. Only the supplied range below 2³² changes. The loop
stops at that boundary, so a long slice cannot wrap around to byte zero.
`Write.commit_result` covers the 132-byte loop that applies data segments
in order, including empty and overlapping segments.

The model reads source bytes and segment descriptors from nonwrapping
slices. It treats destination vectors as separate typed storage. It
assumes a valid vector layout, enough stack, successful allocation,
and the library contracts for resizing and copying. The native checks
distinguish the two identically named resize targets by their symbol
sizes. Their bodies, the copy implementation, and the callers that
check logical memory bounds remain outside these proofs.

**Unary integers.** [Unary.result](lean/Unary.lean) checks the
278-byte `wasm::integer::unary` for all opcode bytes and every 64-bit
input register. It covers both zero tests, six bit counts, wrapping
and signed and unsigned extension. Other codes return the failure tag.
The model counts bits for `LZCNT` and `POPCNT` and checks the
32-bit moves used to return the counts. The processor must support
these instructions. The caller must pass a zero-extended i32 for
`i32.eqz` and both extensions.

**Binary integers.** [Dispatch.result](lean/Dispatch.lean) covers all
256 opcode bytes in the 338-byte `wasm::integer::binary`. The 50
binary integer operations have the result specified by
[`binary_integer`](specs/Integer.antt). The other 206 bytes return
the failure tag. At the final `RET`, RAX holds the tag and RDX holds
the value on success. The stack pointer and live stack words are
restored. An error leaves the payload unspecified.

* [Native.lean](lean/Native.lean) checks the 296-byte comparison routine
  by individual register and flag effects. It proves a unique result
  for every pair of operands for each of the 20 comparisons.
* [Arithmetic.lean](lean/Arithmetic.lean) checks the 367-byte and
  382-byte arithmetic routines in basic blocks. It follows conditional
  jumps, masks the shift counts and checks both halves of each rotation,
  including a zero count. Signed right shift uses a logical shift
  between two complements on negative inputs.
* [Division.lean](lean/Division.lean) checks the 232-byte and 279-byte
  division routines. Zero divisors and signed division overflow return
  the failure tag. The proof rules out a processor division fault.
  Signed remainder of the minimum integer by −1 succeeds with zero.

The model takes the opcode from DIL and operands from RSI and RDX.
Only the 32-bit comparisons require zero-extended inputs. The caller
narrows the operands for 32-bit arithmetic. The stack pointer starts
below 2⁶³. Comparisons need 48 writable bytes above R15. For arithmetic
80 bytes suffice, including the 24-byte local frame and the nested
call to division. The model tracks live slots in the caller, treats
the arithmetic routines' temporary spills as local to their blocks,
and stops before the outer return address is popped.

**Trust boundary.** These are small models of the instructions and
blocks used in this build. Their semantics, the ELF inspection and
correspondence with the processor need independent review. The proofs
exclude stack overflow, ELF loading and the behavior of the complete
process.

Rattle's [backend refinement theorem](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/refinement/README.md)
relates verified MIR to a model of Linux and x86-64 for builds without
foreign code. The [command](src/main.rt) has a result contract. The
[unconfined](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md)
CLI entry point has no contract connecting process I/O to that result.
The AnTT kernel, elaborator and caches, source-to-MIR translation,
library contracts, compiler bootstrap and build driver are trusted.
The model assumes Linux 6.18 behavior, a fair scheduler, ordinary
files and no external process modification. Stack or allocation
failure can still stop execution.

The build trusts the rattleup community distribution, including its
compiler and prechecked dependencies. The original release is offline.
Fresh builds fetch the pinned toolchain layer from
[the full Rattle image](https://github.com/nwnuyhs/rattle-docker/blob/74686dd46d20aeabfee7cbc619300821394dc8d2/Dockerfile).
The script verifies the digest before extraction and runs the compiler
inside bubblewrap. It never runs the container image.

This build uses Anthropic's research preview. Its [trusted base and known gaps](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md)
apply, including the assumptions about the machine, scheduling and resource
exhaustion.

**Comparing compilers.** [Rattle Foundation](https://github.com/rattle-foundation/rattle)
is a volunteer continuation with its own [threat model](https://github.com/rattle-foundation/rattle/blob/9e57822798fe1ee3dd8db771fc9cd88ac631c053/rattle/docs/THREAT_MODEL.md).
In the [first comparison](https://github.com/saggl/rattle-wasm-runtime/actions/runs/52276782910/job/161666900787),
[Preview 4](https://github.com/rattle-foundation/rattle/releases/tag/v0.1.0-preview.4)
proved the unchanged program and passed the WasmCert examples. It produced
a different executable. The [Phase 3 review](REVIEW.md#phase-3-review)
and the native Lean checks apply to the pinned build.

To compare both compilers, run [the workflow manually](https://github.com/saggl/rattle-wasm-runtime/actions/workflows/check.yml)
or use Python 3.11 or newer and xz on the build host and run

```sh
./check "$HOME/tmp/rattle-wasm-runtime" --compare-foundation
```

The second sandbox runs `cargo-rattle prove --offline --no-cache`, the
same Core tests and the WasmCert examples. It trusts the standard library
proofs in the downloaded kit. A native mismatch stops the pinned build.
For Preview 4 the comparison reports the first mismatch and continues
testing behavior. A failed proof or behavioral test stops either build.
Only the pinned executable is installed.

### Lean 4 checks

[Claims.lean](lean/Claims.lean) checks six theorem types against the
reviewed statements for argument values and reads, relocation, prepared
inputs, command results and native execution. CI changes one premise or
conclusion in each expected type and requires Lean to reject the change.
[MemoryClaims.lean](lean/MemoryClaims.lean) protects five more existing
block-model contracts: signed constants, loads, write effects, copying and
allocation. Its 37 mutations cover input representations, address and stack
bounds, fuel, preserved data and the allocator premise.
[ExecutionClaims.lean](lean/ExecutionClaims.lean) adds entry selection, the
evaluation loop and single-call execution. It expands the cycle-helper and
allocation/preservation premises instead of hiding them behind a shared
predicate. Additional command mutations protect input, resource, stack,
return and result boundaries. The runtime suite protects fourteen theorem
types with 94 mutations. These checks do not discharge the helper assumptions
or replace independent processor execution proofs.
Definitions shared with the proof still need separate review.
[ProcessorClaims.lean](tests/ProcessorClaims.lean) additionally protects
the independent argument-execution theorem, spelling out its return
conditions. Seven mutations must fail with type mismatches: an extra
equal-length premise, changed memory preservation, return-address width,
stack increment, store prohibition, observer or specification input.
[ProcessorRelocateClaims.lean](tests/ProcessorRelocateClaims.lean) protects
the independent relocation theorem with nine further mutations covering
an added load-bias premise, record stride and order, memory and register
preservation, final pointer and PC, store extent and observer.
[ProcessorResolutionClaims.lean](tests/ProcessorResolutionClaims.lean) protects
the function-address block and table layout with seventeen mutations,
including the result registers, imported-table stride, exit PC, memory
preservation and register frame.
[ProcessorGlobalClaims.lean](tests/ProcessorGlobalClaims.lean) protects the
global-read block with twenty-seven mutations covering its two bounds checks,
layouts, success/failure exits, result register, memory and register frame.

The manual [Independent Lean checks](.github/workflows/independent.yml)
workflow runs two additional checks inspired by
[Anthropic's proof audits](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/tools/lean).

* The [processor comparison](tests/Processor.lean) uses Lean 4.34.1 and
  [note 000015](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model)
  to check the lengths, operations and operands of all 32 instructions in
  `wasm::execute::accepts` and 12 in the startup relocation loop.
  Each instruction must decode from its own bytes and have a defined
  operation in the model. [ProcessorArguments](tests/ProcessorArguments.lean)
  proves the complete `accepts` execution, and
  [ProcessorRun.run_loaded](tests/ProcessorRun.lean) transfers finite
  decoded-code runs to memory-fetching runs when stores preserve the code.
  The argument checker's trace proof bounds all reads to the original parameter
  bytes, argument words and return slot, and keeps instructions inside the
  loaded image. [SailArguments](tests/SailArguments.lean) carries its result,
  return and frame through Sail, with explicit buffer/page premises and a
  bounded model witness. The caller's actual setup remains open.
  [ProcessorRelocate](tests/ProcessorRelocate.lean) proves the relocation
  loop against the existing ordered-update specification, using
  [ProcessorMemory](tests/ProcessorMemory.lean) to relate the byte models.
  Its stronger trace theorem bounds reads to the relocation table and writes
  to the writable segment, with every instruction event inside the loop image.
  [SailRelocate](tests/SailRelocate.lean) transfers that execution to Sail under
  explicit page, state and feature premises, and constructs a bounded model
  witness. The actual ELF loading and remaining startup code stay open.
  [ProcessorResolution](tests/ProcessorResolution.lean) follows the 65-byte
  function-address block through both branches to the next block. Its result
  agrees with the AnTT `func_addr` equations for the specified table layout.
  [ProcessorGlobal](tests/ProcessorGlobal.lean) follows the 71-byte global-read
  block through both bounds checks, agreeing with AnTT `read_global` on the
  returned value or failure exit under explicit reference/value layouts.
  Their trace theorems bound the read locations and instruction addresses.
  [SailResolution](tests/SailResolution.lean) and [SailGlobal](tests/SailGlobal.lean)
  transfer these block results to Sail with explicit read/page premises and
  bounded model witnesses. They stop before executing the successor blocks;
  the caller's layouts and actual process setup remain open.
  [ProcessorCall](tests/ProcessorCall.lean) also proves the exact stack and
  register effects of the call setup through `CALL` and of the separate
  result continuation. It preserves the low-32-bit status test and bounds
  every stack access. [SailCall](tests/SailCall.lean) transfers both segments
  with explicit page permissions and bounded model witnesses. Proving the
  intervening callee and composing its return remain open.
  [ProcessorSlots](tests/ProcessorSlots.lean) proves the existing-capacity path
  of slot reservation: eight instructions update the count without wrap and
  return with exact register and memory effects. Its trace stays within the
  first 24 bytes of the full 177-byte image, avoiding resizing and overflow.
  [SailSlots](tests/SailSlots.lean) transfers this partial path with explicit
  setup premises and a bounded model witness. The resize call, overflow path and
  backing-allocation ownership remain open.
  Its separate `resumes` theorem follows all ten instructions after the resize
  call, including the three descriptor writes, count update and return.
  The Sail transfer retains that exact state and access footprint. These
  continuation proofs start in an arbitrary returned state; the allocator
  and its relationship to the caller's saved state remain unproved.
  The separate `enters` theorem covers setup through `CALL` for a nonzero
  request on an empty vector, proving the capacity is `max 4 request`, the
  allocator arguments, stack writes and return address. It also has a Sail
  transfer and bounded model witness. `enters_growth` extends this setup to
  valid nonzero capacities when count addition fits in 64 bits, with a proved
  saturating capacity-growth formula and corresponding Sail theorems. Both
  stop before the allocator executes; allocation and complete call composition
  remain open.
  The saved-stack lemmas recover the continuation's inputs when a supplied
  returned state restores RSP and preserves five specified words.
  `resumes_saved` then proves the count update, capacity bound and original
  caller's return address. The bounded empty-vector allocation path below now
  establishes those preservation conditions; the general obligation remains open.
  [ProcessorResize](tests/ProcessorResize.lean) separately proves that the
  native resize helper rejects every count or mathematical byte product
  outside the signed size limit. These paths preserve memory and return
  without calling the heap. Their Sail correspondence retains the system
  premises; successful allocation and reallocation remain open.
  [ProcessorResizeEnter](tests/ProcessorResizeEnter.lean) follows a valid,
  nonempty request for eight-byte elements on an empty vector to the real
  heap entry, with exact size and alignment arguments and unchanged memory
  and RSP. Its Sail transfer needs no stack bound. Heap execution, allocation
  success and ownership remain open.
  With the reviewed processor extension, [ProcessorUnary](tests/ProcessorUnary.lean)
  proves the complete 278-byte integer-unary routine against AnTT
  `unary_integer`. It covers every opcode byte and 64-bit input value,
  including rejection, and proves return, stack, memory and register-frame
  conditions. The model's proved symbolic executor checks all fifteen paths
  against the fetched bytes; no handwritten block semantics replace them.
  [ProcessorDivision32](tests/ProcessorDivision32.lean) proves the complete
  232-byte division helper against AnTT `divide`, with both inputs truncated
  to 32 bits. Ten kernel-checked certificates cover zero divisors, signed
  overflow, quotients, remainders and the helper's signed-remainder fallback
  for other opcode bytes. It proves return, stack, memory, register-frame and
  access conditions with no assumed callees or nonzero-divisor premise.
  [ProcessorDivision64](tests/ProcessorDivision64.lean) proves the corresponding
  279-byte helper for unrestricted 64-bit operands and additionally preserves
  RSI. The two helpers share the generated AnTT equations.
  [ProcessorComparison](tests/ProcessorComparison.lean) proves the complete
  296-byte comparison helper against AnTT `compare`, for every input word,
  opcode byte and sign threshold. Its 24 checked paths return the Boolean
  result in RAX, preserve RDX/RDI and establish the same return-slot boundary.
  [SailUnary](tests/SailUnary.lean), [SailDivision32](tests/SailDivision32.lean),
  [SailDivision64](tests/SailDivision64.lean) and [SailComparison](tests/SailComparison.lean)
  carry these results to Sail execution under explicit system, page, feature
  and state-relation premises. Separate theorems construct satisfying Sail
  setups within stated address limits; Linux loading remains outside the proof.
  Con-leche replays these claims in verified mode. The normal build
  matches the byte lists against the ELF. Independent execution proofs
  for the other native routines remain open.
  [ProcessorHeap](tests/ProcessorHeap.lean) also proves the allocator's
  small-bin success path: it returns the free-list head, updates the head and
  usage words, and preserves all other memory. Its Sail transfer retains
  explicit page, state and feature premises. Heap initialization, ownership,
  block size/alignment guarantees and fallback paths remain open.
  [ProcessorResizeHeap](tests/ProcessorResizeHeap.lean) composes resize with
  that allocation path for empty vectors of up to 128 eight-byte elements,
  including the real tail jump and return. Its Sail transfer retains those
  same heap assumptions and explicit system permissions.
  [ProcessorResizeOrAbortAllocate](tests/ProcessorResizeOrAbortAllocate.lean)
  also proves the wrapper's actual call and return for that success path,
  preserving the caller's stack word and bounding the three memory writes.
  Its Sail transfer keeps the same explicit setup limits; abort and
  stack-overflow handling remain unproved.
  [ProcessorSlotsAllocate](tests/ProcessorSlotsAllocate.lean) composes slot
  reservation with that real allocator path for 1–128 slots on an empty vector.
  It derives the saved-state conditions, executes the final descriptor updates,
  and proves the count, capacity bound, caller return and all ten memory writes.
  Its Sail transfer retains explicit heap, stack and process-model premises.
  [ProcessorCopy](tests/ProcessorCopy.lean),
  [ProcessorCopyVector](tests/ProcessorCopyVector.lean) and
  [ProcessorCopyLarge](tests/ProcessorCopyLarge.lean) prove the clone helper's
  scalar and VEX copy blocks for 8–128 bytes, with exact register, flag and
  memory effects and Sail correspondence. Both endpoints are loaded before
  storing, so the byte results permit overlapping source/destination ranges.
  [ProcessorCopyReturn](tests/ProcessorCopyReturn.lean) separately proves the
  shared return, including saved registers, stack restoration, memory preservation
  and vector upper-lane clearing, with a Sail transfer and bounded witness.
  [ProcessorCopyBody](tests/ProcessorCopyBody.lean) follows the actual size-selection
  branches through those copies and the shared return for 8–128 bytes. It derives
  preservation of the loaded code and saved stack words, and bounds every copy
  access to the source or destination interval.
  [ProcessorCloneEnter](tests/ProcessorCloneEnter.lean) separately executes the
  prologue through the actual slot-helper CALL, with exact descriptor copies,
  saved stack words and a Sail transfer.
  [ProcessorCloneWithin](tests/ProcessorCloneWithin.lean) composes that prologue,
  the real slot-helper call and return, continuation, size selection and copy
  through the caller return for 1–16 eight-byte elements within existing capacity.
  It derives the original return word, saved registers, updated descriptor and
  copied bytes, with an explicit footprint and Sail correspondence.
  [ProcessorCloneZero](tests/ProcessorCloneZero.lean) separately executes a zero
  request from entry through the real helper and caller return. It preserves
  the descriptor values and saved registers, specifies the complete final state
  and frame writes, and requires no source-memory bound. It also has a Sail
  transfer and bounded witness. [ProcessorCopyLoop](tests/ProcessorCopyLoop.lean)
  proves the larger path's internal 64-byte loop for arbitrary iteration counts,
  including original-source bytes, register preservation and bounded accesses,
  with a Sail transfer and bounded witness. It requires disjoint source and
  destination intervals. [ProcessorCopyWide](tests/ProcessorCopyWide.lean)
  connects the alignment setup, loop and endpoint stores for every byte length
  above 128. [ProcessorCopyWideBody](tests/ProcessorCopyWideBody.lean) follows
  the size selector through that copy and the real return instruction.
  [ProcessorCloneWide](tests/ProcessorCloneWide.lean) composes clone entry,
  the reservation helper and that return for larger requests within existing
  capacity, with explicit non-overflow and memory-separation premises. These
  results have Sail transfers and bounded witnesses.
  [ProcessorCloneCapacity](tests/ProcessorCloneCapacity.lean) combines the zero,
  short and large paths in one theorem for all requests below `2^61` within
  existing capacity. It retains short-copy overlap support and requires
  source/destination disjointness only above 16 elements. Its Sail witness
  requires no source or destination address bounds for zero requests.
  [ProcessorCloneAllocate](tests/ProcessorCloneAllocate.lean) also proves the
  complete success path for an initially empty vector requesting 1–128 elements:
  the real allocator calls, copy and caller return. It returns capacity
  `max 4 request` and specifies the original-source bytes, saved registers and
  allocation/frame writes. Its Sail transfer and bounded witness retain explicit
  heap-layout and separation premises. [Code-image preservation](tests/ProcessorCloneImages.lean)
  derives the allocator's intermediate loaded images from the original memory
  and separation from the preceding stack stores. Nonempty resizing, larger allocations,
  fallback paths and heap ownership remain open.
  [ProcessorConstant](tests/ProcessorConstant.lean) proves the complete decoder
  for signed constants, including recursive calls, against the current AnTT value
  equations. Its loaded-byte result restores the caller, preserves input bytes
  and bounds all stack effects under explicit space and separation conditions.
  [SailConstant](tests/SailConstant.lean) supplies the corresponding Sail execution
  and a bounded model witness. Establishing these conditions for actual callers
  and Linux process setup remains open.
  [ProcessorLeb128](tests/ProcessorLeb128.lean) proves the complete unsigned
  LEB128 helper, including recursive rejection and exact successful values and
  consumed widths. Its u32 corollary needs five stack frames and retains the
  explicit input/code separation and caller-state premises.
  [SailLeb128](tests/SailLeb128.lean) transfers that execution to Sail and
  constructs a bounded witness. The `decode_u32` and `read_u32` wrappers remain open.
  [ProcessorImmediate](tests/ProcessorImmediate.lean) composes the interpreter's
  immediate-argument block with the complete decoder, including the actual
  call, return and success/failure branches. It preserves the input and caller
  fields under explicit stack and separation premises, with corresponding
  [Sail execution and witness proofs](tests/SailImmediate.lean). The selected
  direct or indirect call continuation remains outside this result.
  The [coverage audit](PROCESSOR.md) additionally checks all 100 native
  code lists: the pinned baseline fully decodes 61 lists. A separately built
  reviewed processor extension fully decodes 98, with the final `UD2` trap
  in two lists still unsupported. Its supported prefixes contain 5,477
  instructions with defined semantics. Con-leche replays both suites. The extension includes Sail
  instruction correspondence. The native Mac checks also replay all 23 reported
  Sail claims plus seventy-six runtime execution and witness claims and their 35,839 declarations
  with con-leche, including the complete general simulation proof. Establishing
  Sail's setup premises for the actual process remains open. Decoder coverage does not
  prove execution of those routines.
* [Kernel replay](tests/replay.py) uses the project Lean version to export
  the named theorems and their dependencies. It checks the list of
  exported theorems before running nanoda from Lean 4.35.0. Con-leche
  from that release rejects Lean 4.15's definition of `Nat.ble`, so its
  replay covers only the newer processor proofs.
  This checks the proof terms. The exporter, statements and their
  correspondence with the runtime still need review.

The [local Sail check](MACOS.md#native-x86-correspondence-checks) reproduced
the patched x86 model's generated hashes, built the upstream correspondence
proofs, matched all 11 statement and axiom reports, and replayed all 138
Compose and SailX86 modules with Lean's checker. Connecting the runtime's
new execution theorem to Sail's system and access premises remains open.
This does not constitute a physical-processor or Linux-process proof.

[Lean](lean/Integer.lean) checks all 50 binary integer opcodes against
its built-in bit vectors. The proofs cover every pair of `i32` or `i64`
operands, including signed and unsigned comparisons, wrapping arithmetic,
division, remainder, bitwise operations, shifts and rotations. A zero
divisor traps. Dividing the smallest signed integer by −1 traps too,
while the corresponding remainder is zero. Shifts and rotations reduce
the count modulo the word width.

[Machine.lean](lean/Machine.lean) checks nine equations from
[Machine.antt](proofs/Machine.antt) for any deterministic step function.
For every budget, a trace or live prefix describes exactly the result
the evaluator returns. Coq instantiates the argument with the actual
step rules of the model. [Command.lean](lean/Command.lean) checks the
twelve input equations, three report bounds and five result cases from
[Lib.antt](specs/Lib.antt).
It proves that the input condition holds exactly when every module
and input buffer can be represented as 8-bit vectors and every request
argument as a 64-bit vector, preserving every element. Coq proves the
same bounds and connects them to the mixed batch replay. A sink has
no byte vector. Its separate size limit is a CLI policy.

With Python 3 and [Elan](https://github.com/leanprover/elan) or the
[pinned Lean version](lean/lean-toolchain) on your path, run

```sh
python3 -B tests/lean_proof.py
```

[IntegerBridge](tests/IntegerBridge.v.in) checks the same ten
[AnTT equations](specs/Integer.antt) in Coq. Two define the signed
constant decoder. Coq proves agreement with the [signed LEB128
grammar](tests/IntegerFields.v) and the words pushed by `i32.const`
and `i64.const`. Six equations connect the result or trap for each of
the 50 binary integer opcodes to the operand stack and one charged
step. Coq uses the WasmCert operators with the Core shift count.

The two remaining equations cover the 11 unary integer operations.
Coq proves that the implementation agrees with the corresponding
[execution rules](tests/NumericSteps.v.in) on bounded operands. For
trailing zeros, it proves that isolating the lowest set bit, subtracting
one and counting the set bits gives exactly the number of zeros before
the first one. A zero input yields the word width. Both kernels use
the rotation and population count formulas from the pinned
[Rattle library](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/library/core/specs/Numbers/Bits.antt).

Both [Lean](tests/lean_proof.py) and [Coq](tests/wasmcert_proof.py) read
the same equations from the source. Each kernel checks its own theorem.
The translations and the interpretation of primitive operations still
require review. The Lean check treats warnings, including unfinished
proofs, as errors and requires no additional Lean packages. CI also
checks the transitive assumptions of the public theorems listed in
[the script](tests/lean_proof.py). Only `propext`, `Classical.choice`
and `Quot.sound` are allowed. The
[native proofs](#native-code-and-trusted-components) cover startup
relocations, integer operations, signed constants, memory loads and
writes, host writes, provider and export lookup, argument checks and
copying, function entry, evaluation, dispatch, indirect resolution,
returns, request batches, invocation and the command wrapper.
Floating point, guest control flow and module
installation still need machine-code proofs.

### Independent comparison with WasmCert

#### Instruction typing

The [AnTT](proofs/WasmCert.antt) and [Coq](tests/StackTyping.v) proofs
cover all 159 non-control instructions and 11 control instructions
in Core 1.0 at the level of individual typing rules. AnTT checks the
validator's `step`. Coq uses WasmCert-Coq v1.0's type checker reflection
theorem and typing inversion lemmas to prove rules for the declarative
`be_typing` judgment.

The single-instruction typing proofs cover arbitrary concrete stack
prefixes. For example, `i64.eq` consumes two `i64` values and produces
one `i32`. The shared tables list the top operand, second operand and
result type. Type `64` marks an absent operand or result.

| Instructions | What the proofs check |
|---|---|
| `nop` and `unreachable` | A no-op preserves the stack. Unreachable code admits arbitrary output types in Coq. AnTT checks the transition to the unreachable state. |
| `block`, `loop` and `if` | A block or conditional branches to its result type. A loop branches to its empty input type. Both arms of a conditional must produce the declared result. |
| `br`, `br_if`, `br_table` and `return` | Branches need the target operands. Conditional fallthrough retains those operands. Table targets must agree, including the default. Return requires the function result. |
| `call` and `call_indirect` | Direct calls look up a function. Indirect calls require a table, a type index and an `i32` selector above the arguments. Both consume the declared parameters and return the declared results. |
| `drop` and `select` | Drop removes one operand of any value type. Select requires two values of the same type and an `i32` condition, leaving one value of the common type. |
| Three local and two global instructions | The index must exist and the stack must match the declared type. Global writes require mutability. A local tee preserves the assigned operand. The parser and typing proofs cover arbitrary indices. |
| 123 numeric operators | The same signature table agrees with AnTT's `numeric_effect` and the rules for the instructions parsed by WasmCert from each opcode byte. |
| Four constants | Coq checks signed integer fields and every four- or eight-byte floating-point payload. Each decoded constant pushes its own type. |
| 23 loads and stores | A second table gives the stack effect and maximum alignment exponent. The proofs require memory, reject excessive alignment and cover arbitrary decoded offsets. |
| `memory.size` and `memory.grow` | Both require memory. Size pushes an `i32`. Grow replaces an `i32` with an `i32`. Both proofs use the reserved zero byte. |

The control proofs use different representations. Coq checks structured
instructions given typing judgments for their bodies. AnTT checks entry,
`else` and `end` on a flat instruction stream. It checks closing an arm
with concrete or polymorphic operands, including an omitted result in
unreachable code. The `entry` and `branches` lemmas assume reachable
frames with concrete operands and allow arbitrary frame heights. Branch targets
come from the [label and table proofs](proofs/Validation.antt).

For calls the proofs cover arbitrary parameter lists and Core 1.0
signatures with at most one result. Table contents and dynamic signature
checks belong to execution.

#### From index bytes to instructions

[IndexDecoding](tests/IndexDecoding.v.in) uses the AnTT equations for
[unsigned field width](proofs/Binary.antt) and [index value](proofs/Reduction.antt).
For any successful `u32` read on bytes, Coq proves that the field consumes
at most five bytes, the value fits in 32 bits and WasmCert reads the same
value with exactly the same bytes left over. The proof covers padded
encodings and arbitrary suffixes.

[IntegerFields](tests/IntegerFields.v) gives a grammar for signed and
unsigned LEB128. Each continuation contributes seven low bits. The last
byte must fit the remaining width, with sign extension for negative values.
Coq proves both directions between this grammar and the translated width
and value calculations. For indices it also identifies the exact suffix.

For a complete instruction, Coq follows WasmCert's `run_parse_be` through
opcode dispatch for the five variable instructions, both calls, `br`,
`br_if` and `br_table`. The indirect call proof requires the index to be
followed by a single reserved zero byte. The table proof reads a count,
that many labels and a mandatory default label.

The correspondence runs from successful AnTT reads to WasmCert. Two
parser differences affect the scope of that claim.

**Index lengths.** WasmCert v1.0 accepts both five and six bytes for a
padded zero in `local.get` and `call_indirect`. The [Coq examples](tests/StackTyping.v)
record both results. Core 1.0 limits a `u32` to five bytes. The
[runtime tests](tests/decoder.py) check that our decoder accepts the
five-byte form and rejects the six-byte form for both instructions.

**Empty branch tables.** The instruction `0e 80 00 00` has a padded
target count of zero and a default depth of zero. Our decoder accepts it.
WasmCert v1.0 requires a single `00` for the empty vector, so the parser
proof imposes this restriction only for an empty target list. The typing
proof covers both encodings and checks that every target, including the
default, exists and has the same label type.

#### Constants and memory instructions

For `i32.const` and `i64.const`, Coq proves that a complete field accepted
by the signed width rule parses to the difference of the two naturals in
AnTT's [signed digit calculation](proofs/Reduction.antt), reduced to the
instruction's bit width. For `f32.const` and `f64.const`, it proves that
WasmCert constructs the float from the same little-endian bits. This
uses the pinned x86-64 CompCert configuration.

Coq checks all 23 load and store opcodes for arbitrary encoded `u32`
alignment exponents and offsets. These fields may include padding.
The [v1.0 parser](https://github.com/WasmCert/WasmCert-Rocq/blob/1fda06ea0d52caae1ece83af109b48a9838b3869/theories/binary_format_parser.v#L260-L267)
decodes `i64.store8`, `i64.store16` and `i64.store32` with an `i32`
value operand. The proof records that result separately. The typing
comparison uses the Core `i64` constructors for these stores. The
[native tests](tests/decoder.py) change the value to `i32` in the
official `align.wast` examples and check that decoding succeeds and
validation fails.

#### Operand stacks in reachable and unreachable code

[AnTT](proofs/WasmCert.antt) and [Coq](tests/StackTyping.v) each define
`frame_view`. It lists the operands above the current frame boundary,
top first. A flag records whether missing operands are allowed. The tag
`0` means an unknown operand. A failed check has its own representation.
AnTT proves that restoring the saved lower stack recovers the original
state for every valid frame height. Coq proves that distinct WasmCert
checker states have distinct views.

Both scoped checkers use this representation throughout the function.
For instructions with a fixed signature, each checker pops the inputs
in reverse order and pushes the declared result, if any. For example,
`call_indirect` pops the selector before the arguments. In unreachable
code the frame may supply missing operands, but a known operand of the
wrong type still fails.

`select` needs the types of its two candidates. Two unknown candidates
give an unknown result. With one missing candidate and one known `i32`,
the result must be `i32`. The [shared examples](proofs/FunctionTyping.antt)
check that `i32.eqz` then passes and `i64.eqz` fails.

When `br_if` targets an `i32` label, its fallthrough path must put an
`i32` back on the stack even if the operand was unknown. Another pair
uses the same two `eqz` instructions to check the fallthrough type.
These are typing checks in unreachable code.

#### Whole-function typing

Consider an `i32` on the stack just before a block with no result.
The block can run `nop` and leave that value for the parent. Replacing
`nop` with `drop` fails validation because the block starts with an empty
stack. It cannot consume the parent's `i32`.

[AnTT](proofs/FunctionTyping.antt) proves that every successfully decoded
expression has a nested representation that emits exactly the original
instruction list. Making an omitted `else` explicit preserves the result.
The [scoped checker](proofs/ScopedTyping.antt) checks this tree using the
function's typing context, the current operands and a list of label types,
innermost first. It checks each arm independently and gives the parent
only the declared result. The `function_section` theorem proves that this
check over all definitions in a decoded module agrees with `checked_module`
on acceptance and rejection at arbitrary nesting depth.

[Coq](tests/FunctionTyping.v) starts from WasmCert's nested instructions.
It proves that a flat traversal with a control stack reproduces WasmCert's
checker for every input stack, including polymorphic and failed states.
The Coq proof also covers a scoped checker with the same stack and label
order as AnTT. It computes each stack update directly. For Core 1.0
labels and return types, `leaf_correct` proves that these updates agree
with WasmCert's `check_single` for every ordinary instruction. The checker
uses WasmCert's instruction constructors and predicates for conversions
and memory alignments.

In Core 1.0, structured instructions take no parameters. Both structured
instructions and functions return at most one value. Under these restrictions,
`scoped_function_typing` proves that the checker accepts exactly the
functions satisfying `module_func_typing`
for a given signature. The `scoped_functions` theorem connects the list of
checks to WasmCert's executable function checker when the enclosing locals
and labels are empty, as they are at module scope.

Both scoped checkers look up branch targets by depth and check `return`
against the function result. A branch to a loop takes no operands even
when the loop returns an `i32`. Including that loop in a `br_table` that
otherwise expects an `i32` fails validation. Even unreachable code must
name a valid default target.

Both kernels and the native CLI check the same 32 encoded expressions.
Sixteen must pass and sixteen must fail type checking. They include the
examples above, omitted `else` arms, recursion and unreachable code.
Coq checks all 32 expressions through WasmCert's parser and the scanner
below. It also wraps each in a module with type, function and code
sections and checks the decoded declarations and instructions. Coq
also runs the full validator on the same exported functions as the CLI.
A parse failure fails the comparison even when the expected typing
result is rejection.

#### From module bytes to module typing

[CoreModule.decision](tests/CoreModule.v) checks the decoder and validator
together. For **every byte string**, the loader gets a module if and only
if the bytes have a valid encoding in the separate Core 1.0 grammar.
When the encoding describes a particular module, the proof identifies
that same module at the loader. No parse success is assumed.

[CheckedModule.decision](tests/CheckedModule.v.in) gives the same
equivalence for a function taking just the bytes. It uses the
[`checked_module` and `valid_bodies` equations](specs/Lib.antt) and the
[scoped function checker](proofs/ScopedTyping.antt). Coq recovers each
expression tree from the flat tokens and grouped locals. It proves
that nested delimiters and immediate bytes survive this round trip,
and that validation uses the declared signatures, imported resources
and global types of the decoded module. This reconstruction is part
of the comparison. The runtime validates the flat tokens directly.

* [CoreInstructions](tests/CoreInstructions.v) specifies the opcodes,
  immediate fields, nested arms and delimiters. A local index is just an
  unsigned integer in the grammar. Typing proves that the decoder's early
  index check cannot reject a valid instruction, even inside a nested arm.
  The [comparison script](tests/wasmcert_proof.py) reads the
  [binary grammar](https://github.com/WebAssembly/spec/blob/977f97014c962f7bd1291fcc6d28b41a924882bf/document/core/binary/instructions.rst)
  and [instruction index](https://github.com/WebAssembly/spec/blob/977f97014c962f7bd1291fcc6d28b41a924882bf/document/core/appendix/index-instructions.rst)
  from the [same revision](tests/core-version) as the official tests.
  For every byte, input suffix and local count, `indexed_widths`
  checks which immediate the decoder reads and how many bytes it needs.
  The comparison uses the operand form in each production, including
  the required zero after a type index in `call_indirect`. For ordinary
  instructions, `operand_exact` proves that the field fits and passes
  the local index check exactly when the corresponding prefix has a
  grammar derivation with an in-range local index. The separate tree
  proof checks nesting. Exactly 172 byte values, including `else` and
  `end`, admit a complete immediate in some context. The other 84
  always fail. Coq checks the constructors for all 123 numeric operators and
  23 loads and stores against the translated mnemonics. The script
  compares the stack effects for bytes 0x28 through 0xBF. These checks
  cover opcode assignments and types. The meaning of each operation
  and the translation of the specification still need review.
* [CoreFunctions](tests/CoreFunctions.v) connects signatures, declarations
  and sized bodies. It expands runs of locals and checks the combined
  count against the 32-bit limit.
* [CoreSections](tests/CoreSections.v) specifies the section order,
  names, limits, imports, exports and start index. A missing vector and
  an explicitly empty vector both describe an empty list.
* [CoreInitializers](tests/CoreInitializers.v) uses ordinary expressions
  for global initializers and segment offsets. Each instruction in a
  constant expression pushes one value. A well-typed initializer must
  therefore contain exactly one instruction.

The validity judgment combines WasmCert typing with Core restrictions
including unique export names, at most one memory and table, the page
limit and imported-only offset references. This is a handwritten
formalization. The theorem does not establish that the formalization
captures every rule of the W3C document.

[ModuleValidation](tests/ModuleValidation.v.in) checks the assembly rule
from [Sections.antt](proofs/Sections.antt). For every successful decode,
`module_validation` constructs a corresponding WasmCert module. Its
`module_type_checker` succeeds exactly when the translated function
checks pass. On success, WasmCert's
[soundness theorem](https://github.com/WasmCert/WasmCert-Rocq/blob/1fda06ea0d52caae1ece83af109b48a9838b3869/theories/interp_instantiate_sound.v#L14)
gives a proof of `module_typing` with the resolved import and export types.

[ModuleCompleteness](tests/ModuleCompleteness.v) proves the converse.
For any module with a WasmCert typing derivation, the reference checker
returns exactly those import and export types. For a decoded module,
the translated function checks therefore pass if and only if the
corresponding module has a typing derivation. A rejection rules out
every choice of import and export types for that module.

The `assembly_exact` theorem works in both directions from the binary
layout of the container, types, declarations and code, given the other
section reads. [SectionPayloads](tests/SectionPayloads.v) proves those
reads from the encoded fields. The `accepted` theorem starts with a
layout for all eleven standard sections, matching function bodies and
a WasmCert typing derivation. It proves that the translated decoder
returns the specified sections and the translated function checks pass.
The layout includes Core-specific restrictions such as a single memory
and distinct export names. It relates signed initializers to the LEB128
grammar. With the UTF-8 checker, `name_grammar` characterizes import and
export names by a `u32` byte count followed by encoded Unicode scalars.
[ModuleEncoding](tests/ModuleEncoding.v) proves the reverse direction.
With this checker the decoder succeeds exactly when the bytes have that
eleven-section layout. The proof recovers the import types, function
bodies, globals and segments used in validation, even if a body fails
typing. This intermediate layout includes static checks.
`CoreModule.exact_module` relates it to the separate grammar for typed
modules.

The proof checks that each export refers to an existing function, table,
memory or global. It also proves that export names are unique, a condition
the pinned WasmCert checker omits. A start function must take no arguments
and return no results. Element and data segments must target an existing
table or memory and have an `i32` offset. Every element function index
must resolve.

For example, the [shared modules](tests/context_cases.py) include a
module that uses the same immutable imported global for both segment
offsets. Adding local globals preserves that reference. Using a local
global as the offset source fails decoding. Whether a segment fits at
its computed address is checked during instantiation.

#### From validation to instantiation

[Instantiation](tests/Instantiation.v.in) uses the same module for typing
and instantiation. For every successful decode, `from_bytes` proves that
checking the translated validation and import rules before calling
WasmCert gives the same result as supplying the resolved addresses directly.
Success gives both a module typing derivation and WasmCert's relational
`instantiate` judgment.

[ImportResolution](tests/ImportResolution.v.in) selects the first provider
with the requested name and looks up the export by name and kind. It
compares function signatures, global types and mutability, and current
table and memory sizes and limits. WasmCert takes store addresses as
input. The proof uses exports from already instantiated providers
and models type checking on those addresses in Coq.

For functions, `allocated_function` proves that allocation preserves
the address mapping. Given matching imports, every valid function index
in the new instance maps to the address WasmCert uses for calls and
exports. A re-export keeps its provider's address. A new function gets
the old store length plus its local index.

The [allocation rules](proofs/Initialization.antt) also preserve the
addresses of globals, memories and tables. With matching imports and
store lengths, each successfully initialized global gets the next slot.
An imported memory retains its address. A new one uses the previous
memory count. Table references use the owning instance's index, so the
proof tracks which instances actually allocated a table. Instances
without a table and those importing one allocate no new table address.

[OffsetEvaluation](tests/OffsetEvaluation.v.in) covers both forms of
segment offset. When WasmCert evaluates an offset, the translated rules
produce the same unsigned 32-bit address. The proof covers signed LEB128
literals in `i32.const` and imported globals in `global.get`.
[GlobalValues](tests/GlobalValues.v) derives the values from the original
store and the decoded initializer expressions. The comparison covers
both integer widths and the raw bits of `f32` and `f64`, including NaN
payloads. Appending local globals cannot redirect a read from an import.

[SegmentPlacement](tests/SegmentPlacement.v.in) proves that, given the
same resources, the translated placement check accepts exactly the ranges
WasmCert accepts. Only the starting address wraps to 32 bits. A nonempty
segment starting at the end of memory fails. New memory contains zero
bytes and new table slots are empty. The proof compares the resulting
bytes and function addresses after any number of writes in declaration
order, including overlapping writes.

[SharedStore](tests/SharedStore.v) connects these results in
`linked_store`. For a successful instantiation of the module built from
the decoded bytes, it compares global values and the contents of the
selected memory and table before startup. The proof assumes matching
import references and initial contents. It covers memories up to 4 GiB.
Other memories and tables keep their contents.

[LinkedStores](tests/LinkedStores.v) derives the initial contents and
the 4 GiB bound from the decoded declarations. At each step, the model
replays initialization using the previous globals, sparse pages and
table entries. The proof covers all resources, including those created
partway through the chain.

[LinkedExports](tests/LinkedExports.v) proves `linked_stores` for any
number of successfully linked modules without start functions. Starting
from an empty store, the model computes import addresses from provider
names and decoded export declarations. The proof checks each exported
index against its instance and shows that re-exporting a function, global,
memory or table preserves its address. The resulting registry and store
agree with WasmCert after each successful link.

For the next module, `missing_import` proves that binding fails exactly
when lookup in the corresponding registry fails. A missing provider,
missing field or wrong export kind stops the replay before that module
can write any segments. This theorem concerns name and kind lookup.
The store comparison assumes successful type and placement checks.
It excludes host resource budgets.

The [shared example](tests/context_cases.py) loads two copies of a
provider, then re-exports all four kinds from the second. Coq checks
the addresses that a fourth module imports. In the native test that
module writes 42 through the shared memory and calls the original reader
through the shared table. The first copy still reads zero. Three variants
change just the last import. Coq checks that each still decodes and fails
lookup. The CLI checks that both providers still read zero.

[StoreViews](tests/StoreViews.v.in) checks what a guest can read from
those resources. It relates Rattle's sparse pages to WasmCert's byte
list at every in-bounds address. It also relates the history of element
segments to the function address or empty slot at each table index.
The linked CLI example in [decoder.py](tests/decoder.py) exercises both.
Two modules write across a page boundary, with an unrelated allocation
between them. An earlier provider calls through its re-exported table
and reads one byte from each writer.

WasmCert returns the start address before executing it. For the next
successfully instantiated module, `prepare_next` checks the store and
the optional start address together. The address identifies the defining
function even when the start is an import forwarded by another provider.
Replay stops at this boundary, before registering the new exports.

For a limited class of starts, `run_start` also proves a WasmCert
execution from invocation to normal completion or a trap.
[GlobalWrites](tests/GlobalWrites.v) covers sequences of numeric
constants immediately followed by `global.set`, interleaved with `nop`.
The function may declare locals and end normally, return early or trap
at `unreachable`. Each write must resolve through the defining instance
to a mutable global of the same type. The proof relates the resulting
global bits to the ordered updates and preserves the memories and tables.
Writes before a trap survive. Later instructions do not run.

This theorem starts from the WasmCert closure and a derivation of the
supported instructions. It leaves general interpreter equivalence open.
On normal completion it also establishes agreement for the extended
provider registry.

[MemoryWrites](tests/MemoryWrites.v) compares full-width and packed
stores with WasmCert. `execute_store` checks the entire effective range
before writing. The address and static offset add without wrapping.
In bounds, all reads from the updated sparse pages agree with the
reference memory. Out of bounds, the instruction traps with the store
unchanged. The comparison uses WasmCert for numeric serialization
and packed truncation.

#### Calls and control flow during startup

Given a finite execution in the Coq model, `run_mixed_start` proves
that the selected function can take the corresponding WasmCert steps
and reach a matching store. This includes nested calls that trap after
a write. The proof does not yet show that the native interpreter always
produces such an execution.

[LocalValues](tests/LocalValues.v.in) checks the translated AnTT
equations for `local.get`, `local.set` and `local.tee` against WasmCert
frames. The sparse representation starts with arguments and implicit
zeros. A write updates one local, preserving all other slots and types.

[ControlExecution](tests/ControlExecution.v) checks how blocks, loops
and conditionals save and restore operands. A branch to a loop restarts
its body. A branch to a block or function exits it. The proof handles
`br_if`, the default and indexed targets of `br_table`, early returns
and traps through nested labels.

[ControlTargets](tests/ControlTargets.v.in) checks how the interpreter
finds these destinations in flat code. Starting from a corresponding
instruction tree, the scan skips nested delimiters and selects the
right arm with or without an explicit `else`. The table lookup decodes
the selected depth from the immediate bytes. Given matching active
labels, saved operands and result arity, `branch_execution` relates
the interpreter's new position and stack to WasmCert reductions.
For a forward jump the interpreter also consumes the target `end`.
Separate proofs cover the implicit function label and `return`.

[CallDispatch](tests/CallDispatch.v) resolves calls through the current
instance. It checks table entries against the history of element writes
and covers missing entries and signature mismatches. The
[execution proof](tests/FunctionExecution.v) switches to the callee's
defining instance and returns typed results to the caller. A separate
induction checks a recursive countdown for every unsigned i32 input
under WasmCert's unbounded call semantics.

[MemoryGrowth](tests/MemoryGrowth.v) compares page counts and growth
for page-aligned memories with zero initialization. The model checks
the declared maximum, the Core limit and the remaining shared budget.
Successful growth preserves the old bytes and exposes zeros. A failed
request returns all ones and leaves the store unchanged. In WasmCert,
growth may fail even when the size is within the limits.

The [shared example](tests/CallExample.v) runs the same binaries through
Coq and the native tests. One caller passes 41 directly. A second
caller takes a loop back edge, gets the old size with `memory.grow 0`
and calls through its table. Both use the same provider.
The provider adds its own global value of 1, writes 42 to that global
and stores a byte in shared memory. The caller has a separate global
whose value stays 7.

| Provider outcome | First two memory bytes in hex | Caller behavior |
|---|---|---|
| Returns 42 | `2a 2a` | Stores the return value in byte one |
| Traps after the write | `2a 00` | Skips the store and propagates the trap |

The startup comparison uses WasmCert's empty host and unbounded call
stack. The [metered call proof](#host-calls-and-resource-limits) checks
host transitions and resource limits separately.

[FrameSteps](tests/FrameSteps.v.in) checks the interpreter's top-first
operand stack against the sparse local frame and WasmCert's values.
The proofs cover local access, `select`, all four constant formats and
the operand counts of all 123 numeric instructions.
[NumericSteps](tests/NumericSteps.v.in) checks both integer zero tests,
all 20 integer comparisons, the three integer casts and all four
reinterpretations against WasmCert. Reinterpretation preserves the
exact bits of NaNs. It also connects the [truncation proofs](#float-to-integer-truncation)
to the interpreter stack.

[IntegerSteps](tests/IntegerSteps.v) checks the six bit counts and 30
binary arithmetic and bitwise instructions. It compares the equations in
[CoreInteger.antt](proofs/CoreInteger.antt) with WasmCert's 32-bit and
64-bit words. This includes division by zero, signed overflow and the
sign of the remainder. For rotations, the proof shows that the two
shifted parts have no overlapping set bits.

Core reduces shift counts modulo the word width. WasmCert v1.0 passes
the entire count to CompCert for `shl`, `shr_s` and `shr_u`.
For example, shifting i32 one left by 32 yields one in Core and zero in
the pinned reference. For these six instructions the replay rule
specifies the source of each destination bit. Shifted-in bits are
zero except on arithmetic right shifts, which copy the sign bit.
[CoreNumbers.shift_exact](tests/CoreNumbers.v) proves that a typed
result satisfies these bit rules exactly when it is the WasmCert
result with the reduced count. Coq proves the original WasmCert
step when the count is already in range.

[FloatSteps](tests/FloatSteps.v) checks the twelve floating-point
comparisons, eight integer-to-float conversions, promotion and demotion.
Precision changes agree exactly for non-NaNs. Both sides return a
canonical NaN for NaN inputs, and the proof allows either reference
sign. The proof of `abs`, `neg` and `copysign` uses the sign bit above
the exponent and fraction. All other bits survive, including a NaN's
payload. WasmCert v1.0 implements a sign change in `copysign` with
`opp`, which leaves the NaN payload unspecified. The comparison with
that step excludes a sign change on a NaN.

[FloatArithmetic](tests/FloatArithmetic.v) checks the remaining 22
floating-point instructions on raw stack words. Flocq supplies the IEEE
operations for both precisions. For finite inputs the proofs give the
rounded real value and sign for the four rounding modes and square root
on its domain. They also cover signed overflow to infinity for addition,
subtraction, multiplication and division. A finite, nonzero numerator
divided by either zero yields a signed infinity. The minimum and maximum
proofs distinguish the signs of tied zeros.
Every arithmetic NaN result is the positive canonical NaN.

Coq checks two cases where WasmCert v1.0 disagrees with Core in both
precisions. The following results are for the translated evaluator.

| Expression | Core and evaluator | WasmCert v1.0 |
|---|---|---|
| `sqrt(-0)` | −0 | NaN |
| `-1 / +0` | −∞ | +∞ |

`load_add_store` proves the effect of three operations.
A full-width or unsigned integer load reads the original bytes. Addition
wraps at 32 or 64 bits. The store writes the requested bytes, even when
the source and destination overlap.
The sequence proof covers successful signed loads only when sign
extension leaves the value unchanged, due to the
[reference limitation](#memory-loads).

The [shared startup examples](tests/context_cases.py) cover a locally
defined start and a start imported through a relay. In the relay cases
the consumer starts at index zero. That import points to function one
in the original provider. Function zero would give the opposite result.
WasmCert parses and instantiates all three modules and its reduction
rules establish the outcome. The CLI runs the same binaries. In two
cases the provider writes 1 and then 42 before returning or trapping.
Its getter reads 42 in both cases, confirming that the later write of 7
did not execute.

The [linked batch proof](tests/LinkedRequests.v.in) carries these
effects across startup and subsequent requests. An expected start
trap retains the post-trap store and remaining fuel. An expected link
failure preserves the original state.

#### Host calls and resource limits

[HostExecution](tests/HostExecution.v.in) defines a WasmCert host with
two capabilities. An input function carries its immutable bytes. An
output function can append a byte to a bounded channel. Coq proves
that the host relation admits exactly the returns and traps of the
translated AnTT read and write equations for a supplied byte buffer.
It also checks the WasmCert invocation step. Neither operation changes
the Wasm store. A failed operation preserves the output prefix.
An invalid byte traps even if the channel is full. A valid byte at the
limit causes resource exhaustion, which has no Core trap step.

[HostExecution.write_agrees](tests/HostExecution.v.in) checks the order
of these tests. The library checks the value first and the machine
model looks for the channel first. They disagree only when the value
exceeds 255 and there is no channel. [CapabilitySafety.authorize](tests/CapabilitySafety.v)
proves that every dispatched writer has its channel installed.

[CapabilitySafety.from_bytes](tests/CapabilitySafety.v) starts with
an arbitrary ordered list of named WebAssembly binaries, input buffers
and output limits. It checks the provider list, main module and request
batch using the translated loader and evaluator. An input read uses the
exact buffer supplied at that provider index. An output write requires
an installed sink at its supplied index. A successful output report
contains only bytes and fits that sink's limit.

The proof covers stores between links, after allocation and before
startup, and after calls. At every execution prefix it checks which
host operation the next frame can perform, including prefixes before
traps and resource cuts. It also checks the page balance and the shared
fuel counter.

[MixedExecution.trace_exact](tests/MixedExecution.v) proves that a
sequence of steps with saved callers gives exactly the evaluator's
outcome and unused fuel. A zero budget stops before dispatch. A host
step requires the matching capability at its original provider index.
[HostHistory.execution](tests/HostHistory.v) extracts the ordered host
calls from the evaluator and replays them in a single WasmCert store
of installed host functions. Each invocation sees the channel left by
the previous one. Adding a provider preserves earlier host addresses.
A trap ends the sequence. A full sink stops a valid write without a
Core reduction. Even for a malformed frame, an argument too large for
an i32 must trap without changing the channel.

[HostHistory.unread](tests/HostHistory.v) compares two executions after
the host has installed the input buffers. For each read the first run
attempts, the replacement buffer must return the same byte or fail at
the same index. All other bytes can change. Coq proves the second run
then makes the same host calls in the same order, leaves the same store
and returns the same result or fault with the same fuel left.
`unread_call` carries this guarantee through call entry and billing.
The comparison starts at the same linked state. Loading a new provider
can itself fail, for example if its input is too long.

[MixedBatch.batch_exact](tests/MixedBatch.v) extends this equivalence
to every start and request. The replay sums WasmCert's `mem_size`
over the final store. [MixedBatch.page_count](tests/MixedBatch.v)
proves this agrees with the runtime's page accounting, including
growth. Importing one memory twice cannot double the charge.
[RuntimeCorrectness.deterministic](tests/RuntimeCorrectness.v)
proves existence and uniqueness of the report from the raw modules,
buffers and limits. It needs no assumption that decoding, linking or
execution succeeds.

[GuestTransitions](tests/GuestTransitions.v) checks call dispatch,
including indirect calls through the final table after all segment
writes. It uses the [shared integer rules](#lean-4-checks) for
bounded unary and binary integer operands. The mixed proof still shares
control, state and some numeric primitives with the translated model.

[CombinedStore](tests/CombinedStore.v) preserves guest function addresses
and puts the installed byte capabilities after the guest closures.
[MixedCalls.execution](tests/MixedCalls.v) then follows a typed invocation
through direct and indirect calls, nested guest frames and host reads
and writes in this store. It uses WasmCert reductions with the explicit
[Core corrections](tests/Reference.v). Returns and traps reach the
corresponding result and channel. A fuel, depth or output limit stops
at a live prefix. The next invocation can reuse the resulting store
and function addresses.

Each `MixedCalls.charged` step pairs a [guest or authorized host
transition](tests/MixedExecution.v) with a WasmCert reduction path
through the current frame and suspended callers. `MixedCalls.path_of`
joins the entry, live steps and final transition into one path.
`MixedCalls.replay` recovers the invocation result and its exact
fuel charge from this evidence. A fuel cut leaves the next operation
unexecuted. A terminal step consumes one more unit of fuel.

For the same typed entry, `MixedCalls.without_fuel` starts from one
configuration for all budgets. `finite_exact` proves that terminating
mixed traces and the translated `Machine.Derives` relation agree on
the outcome and every intermediate store. `infinite_exact` constructs
an infinite sequence of paired steps exactly when no such finite trace
exists. `cut_stream` gives the live stack, store and matching configuration
after any finite number of steps. A call-depth or output limit ends a
finite trace. With one extra unit of fuel it leaves that unit unused.
An infinite execution consumes every finite allowance.

A runtime step may need zero reference reductions. For example, after a
branch the interpreter can still have an end marker to consume.
[`MixedCalls.productive`](tests/MixedCalls.v) proves that an infinite
run cannot consist of such steps forever. Count the remaining flat
instructions plus one return in each active and suspended frame. Each
empty path decreases that sum. A call that pushes a frame has a dispatch
reduction, and a branch back to a loop has a branch reduction even if
the same instructions reappear. Starting at the invocation, each step
of [`CombinedStore.diverges`](tests/CombinedStore.v) requires one WasmCert
reduction or one explicit Core correction.

The converse in `infinite_exact` applies to paired steps. Each requires
a guest or authorized host transition and a matching reference path.
Whether every independently chosen WasmCert execution has such a
pairing remains open.

[MixedLinking.staged](tests/MixedLinking.v) constructs the closures and
resolves function imports at every stage, including before startup.
[MixedTables](tests/MixedTables.v) tracks the owner of each imported
table and resolves its slots after all element segments are applied.
Later writes can replace an earlier entry with a host function. Empty
slots and indices outside the table give the same failed lookup.

[MixedData](tests/MixedData.v) constructs the matching globals and
memories. It checks initializer values and types, imported input lengths,
shared memory limits and overlapping data segments. `MixedLinking.calls`
then derives the simulation for any typed entry at a reachable stage.
This includes states after startup and earlier calls. Previous request
arguments must fit the public 64-bit representation. The capability
proof still covers arbitrary natural numbers internally.

[MixedImports.exact](tests/MixedImports.v) characterizes a successful
import list by a sequence of bindings. Each import names the first
matching provider and a member of its exports with the right kind.
Function signatures and global types and mutability must match.
Table and memory limits use the current size, including growth by an
earlier start. Resolution fails exactly when no such sequence exists.
The loader proves unique export names for guests and byte providers.

`MixedImports.address` gives the function address at an index. The
first indices retain the addresses of the imports in declaration order.
The rest count from zero in the local definitions. The same rule covers
re-exports, element segments, start functions and calls from the host.

`MixedImports.request` applies the same membership test to requests.
A named request can only select a provider before the main instance.
An unqualified request requires a visible main instance. These rules
also cover an empty provider name and a hidden main after a startup trap.

[MixedBatch.grant](tests/MixedBatch.v) describes host installation
using WasmCert signatures and the public export names. A reader adds
an immutable `i32` length and a `read` function carrying the supplied
bytes. A writer adds a `write` function and an empty bounded channel.
An input length that cannot fit in 32 bits or a second writer rejects
the installation. Each new function keeps its slot in the host registry
through all later installations. Neither provider consumes fuel or
guest pages.

[MixedAllocation.exact](tests/MixedAllocation.v) characterizes allocation
by the initial values, destination addresses, segment intervals and
resulting store. Every initializer reads the globals that existed
before allocation. Segment offsets are i32 values. Their end positions
use unbounded addition. Empty segments can start at the end of the
destination. Allocation fails exactly when no such store exists.

For element segments, Coq checks the destination table and resolves
each function in order. For data segments, `MixedAllocation.cell`
specifies the size and contents of the page and the page list after
each byte write. Gaps in a page read as zero and skipped pages remain
empty. Segments apply in declaration order, so the last write wins
where segments overlap.

`MixedAllocation.staged` proves that every successful installation at
a reachable stage preserves the old globals and the host channel.
Each existing memory keeps its size and limit. Every byte and table
slot outside the selected segment intervals keeps its value, including
when several instances share a resource. The guarantee holds up to
entry into the start function, which can perform its own writes.

For every start function, `MixedBatch.start_call` obtains a WasmCert
invocation with no parameters or results. A start can refer to an
earlier definition. When a provider is added, the proof reconstructs
the store from the new runtime state. Within a batch of requests,
`MixedBatch.replay` keeps the same function addresses and passes each
final WasmCert store directly to the next request. It reads global
values from that store and stops at the first fault.
`MixedBatch.replay_exact` proves both directions for every caller
frame and matching initial store, including after an expected start
trap. With 64-bit arguments, a single replay suffices to establish the
report. [MixedLinking.preserved](tests/MixedLinking.v) derives store
agreement after each observed call. Every such replay yields the
computed report and that report always has a replay. Only the internal
model can supply arguments wider than 64 bits. In that case the proof
uses the guest and host transition rules directly.

The reverse direction uses the metered steps paired with WasmCert
reductions. WasmCert alone has no such fuel or output policy.
The proof shares the runtime's store representation, resource policy
and some guest state, control and numeric operations. It reconstructs
WasmCert stores between provider installations. Deriving the entire
linking decision from a separate WasmCert loader and accounting for
every possible reference execution remain open.

[MeteredCalls](tests/MeteredCalls.v.in) checks the call and evaluation
equations in [Machine.antt](proofs/Machine.antt). For any fuel budget,
execution either stops at a terminal transition with an exact step count
or uses all its fuel and retains the store at that point. From an empty
caller stack, every prefix has at most 1,023 suspended callers. Exhaustion
with fuel left requires at least 1,024 charged steps or a full output
channel. An indirect call checks the slot and signature before testing
depth. Entering a host function and running it cost one step each.

[StoreEffects](tests/StoreEffects.v.in) checks the global, memory and
output updates used by this evaluator. Start with memories within their
limits, zero bytes beyond each allocation and an output channel within
its quota, if supplied. For any fuel budget, `execution_safety` proves
that allocated pages plus the remaining allowance stay constant. The
limits and zero tails hold through returns, traps and exhaustion.
The evaluator can only append bytes to a supplied channel within its
original quota. It preserves the table entries and every memory slot
outside those selected by the linked instances. This last guarantee
counts slot zero as selected for an absent binding, following the
evaluator's default.

[BindingSafety](tests/BindingSafety.v) removes this exception for
validated guests, including those linked to host functions. It follows
each global and memory instruction from WasmCert typing to the flat
instruction stream. Import resolution and allocation give each such
instruction a real binding. A guest without a memory cannot use the
default to reach another module's slot zero.

At each step, the proof uses the bindings of the **executing module**.
A callee can change a memory shared with its caller, but must preserve
every slot outside its own bindings. This also applies to globals.
A guest instruction preserves the output channel. Only a host step can
append a byte.

[ReadIsolation.call](tests/ReadIsolation.v) compares two runs of
the same call. Keep the linked code, arguments, fuel and remaining
page allowance fixed. The stores need only agree on the memories,
globals and table slots bound to instances entered before the first
run stops. If the writer runs, the output channel must also agree.
The second run produces the same return value or fault, spends the
same fuel and leaves the visible state equal. The proof uses the
first run to determine the set of instances. It does not assume the
second run follows the same path. The shared page allowance is
observable because it can affect whether `memory.grow` succeeds.

[StateAccess](tests/StateAccess.v) checks the instruction fetched by
the evaluator against the corresponding WasmCert step. The proof uses
matching global and memory bindings and relates sparse pages to the
reference bytes. It covers both global instructions, all loads and
stores, bounds traps, `memory.size` and `memory.grow`. For signed loads
it checks the raw reference bytes and applies the Core sign rule
separately. Growth checks the memory maximum, the Core limit and the
remaining page budget. Failure returns `-1` and leaves the store intact.

The evaluator uses the translated operand and local rules. For each
float-to-integer conversion, `MeteredCalls.truncation` proves that a
failed conversion charges one step and traps, and a successful one
continues with the converted word and the remaining fuel.
The same fuel rule handles integer arithmetic, bit counts, floating-point
arithmetic, rounding and traps.
`compare_branch` checks two consecutive instructions. Given their
bytes and typed operands, the interpreter spends two units of fuel
and takes the branch selected by WasmCert's integer or floating-point
comparison.

[EntryExecution](tests/EntryExecution.v.in) connects the decoder to the
first frame of a defined function. The same function index determines
the signature, grouped locals, flat instructions and WasmCert body.
Given the installed instance and matching WasmCert closure, the invocation
starts with corresponding locals, labels and operands.

The Coq translation of `run` checks the entry address, code size and
arguments, then uses the evaluator in `Machine.Match`. In AnTT,
`Machine.exact` proves that this evaluator agrees with runtime execution
on live states. Coq checks charging against both budget policies. With
a shared budget, a valid starting counter stays between its original
value and the limit. A live fuel cut can resume with additional fuel,
including all suspended callers. Extra fuel cannot change an outcome
that already reached a terminal step.

[RuntimeCycle](tests/RuntimeCycle.v.in) also follows the library's
actual frame order. It reads the same `cycle`, `resume`, `finish_values`
and `execution` equations as Lean. [RuntimeInstruction](tests/RuntimeInstruction.v.in)
checks direct and indirect calls. The typed frame supplies the arguments,
the linked program supplies the function signature and the last matching
table segment determines the target. An absent or mistyped target traps
even at maximum call depth.

Coq follows `tick_rule` and `advance` through the five local and global
instructions. A write consumes the last operand, with `local.tee` keeping
one copy. The sparse local map must give the same answer at every index
after a write. For globals, the proof uses the installed bindings and
the current WasmCert store to show that the slot exists.

[RuntimeOperands.result](tests/RuntimeOperands.v.in) relates the last
elements of the runtime stack to the typed operands. It covers the four
constants, `nop`, `drop`, `select` and all 123 numeric instructions.
The proof checks that a failed division, remainder or truncation still
traps when the dispatcher tries another operation. This holds even
when more operands remain. `RuntimeInstruction.stack_step` also covers
`unreachable` with any stack.

[RuntimeFloat](tests/RuntimeFloat.v.in) checks the floating-point
dispatch equations using the same Flocq primitives as `NumericSteps`.
It proves that canonicalizing NaN inputs preserves the chosen arithmetic
results and checks how `min` and `max` break ties between signed zeros.
For float-to-integer conversions the Coq translation interprets
`truncate` with the existing range rule. It proves that widening an
`f32` first gives the same result or trap as reading its original fields.
The primitive interpretation and the translation between proof systems
remain part of the trust boundary.

[RuntimeMemory.result](tests/RuntimeMemory.v.in) checks all 23 loads
and stores, `memory.size` and `memory.grow`. It obtains the memory slot
from the installed bindings and looks up its current contents. The
proof follows both unsigned fields of the memory argument, checks the
address and width, and relates sparse page updates to the typed machine.
An out-of-bounds access traps. A refused growth returns the all-ones
`i32` and preserves the memory and page budget.

[RuntimeControl.result](tests/RuntimeControl.v.in) checks the library's
forward scan, branch table selection and stack unwinding. A branch to a
block keeps its label until the interpreter consumes the matching `end`.
A branch to a loop returns to its first instruction. `step_fit` proves
that the number of open labels fits in the prefix already scanned, even
after a backward jump or a return to a suspended caller.

For a typed entry, [MixedCalls.raw_entry](tests/MixedCalls.v) proves
that both versions of `run` give the same result or fault, store and
fuel counter for every budget. The proof derives agreement at each
instruction from the typing and store invariants. It covers both
guest and host entries, including a cut in a nested call.

[RuntimeBatch.exact](tests/RuntimeBatch.v) extends the comparison to
the whole command. Both evaluators use the same translated provider,
instantiation and request rules. One runs the library's `cycle` with
the last operand on top. The other runs `step_once` with the first
operand on top. For every public argument list, Coq proves that a
rejection before entry leaves the store and budget unchanged or that
the loader supplies a typed entry. The proof carries the resulting
state through provider starts, the main start and every later request.
This includes a trapping start when the host expects that trap.

[FrameExecution.from_bytes](tests/FrameExecution.v) derives execution
for functions made up of constants, `local.get`, `local.set`, `local.tee`,
`nop`, `drop`, `select`, `unreachable` and [87 numeric instructions](tests/NumericExecution.v).
These include all comparisons, both zero tests, integer bit counts,
addition, subtraction, multiplication, division, remainder, bitwise
operations and rotations, floating-point `abs` and `neg`, conversions
from integers, unsigned float-to-integer truncation and all four
reinterpretations. Starting with the decoded module, the proof uses the
function's WasmCert typing derivation to construct its steps.
For any matching arguments, the translated evaluator and the installed
WasmCert function return the same values or both trap. The store stays
unchanged. The evaluator charges one step per instruction it reaches.
A successful return costs one more step. A trap consumes the failing
instruction's step and skips the rest of the body. Any smaller allowance
produces exhaustion, even if only the trap or return is pending.

[StructuredExecution.from_bytes](tests/StructuredExecution.v) extends
that instruction set with nested blocks, loops, both forms of `if`,
`br`, `br_if`, `br_table` and `return`. It derives a matching WasmCert
execution for every fuel allowance. For example, a branch out of a block
lands on the closing `end` marker. The proof accounts for the step needed
to consume that marker, even when fuel runs out there. A branch back to
a loop resumes at the first instruction in its body.

The theorem requires a decoded and validated module, matching arguments
and an installed WasmCert closure. It gives the result or trap and the
exact fuel charge, or a corresponding live state after all available
steps. It requires no termination assumption.

[ModuleExecution.from_bytes](tests/ModuleExecution.v) also covers
`call` and `call_indirect`, including mutual recursion. It derives
the installed closures from successful WasmCert instantiation. This
theorem requires no function imports and matching table entries in both
stores. For a module without a table, `no_table` discharges the table
condition.

`ModuleExecution.accepted_execution` starts with a particular well-typed
WasmCert module and its encoding in the project's grammar. It proves
that decoding and function validation succeed and applies the execution
theorem to that same module. The encoding relates the function bodies,
global initializers, elements and data to the bytes in both directions.

[Initialization.from_bytes](tests/Initialization.v.in) derives the initial
state for a module with no imports, given successful WasmCert instantiation
in an empty store. It checks every page quota. A quota below the declared
minimum fails reservation. Otherwise the proof accounts for all pages,
derives the global and memory bindings, and checks indirect calls against
the initialized table, including overlapping segments and out-of-range
indices. The first call is the start function if present. Without a start
the theorem allows any defined function with matching arguments. Export
selection is a separate step.

[Requests.raw](tests/Requests.v.in) covers that selection and an entire
batch for a standalone module. Each request supplies an export name,
optional argument words and an optional provider name. The proof derives
the target and argument types, or explains rejection by a missing provider,
missing export of the requested kind, wrong arity or out-of-range word.
It assumes each supplied argument fits in 64 bits, as in the parsed API.

The [call sequence proof](tests/CallSequence.v) carries the same reference
store from a successful start to the first request and between successive
calls. Later calls and global reads see earlier writes. The batch shares
one fuel counter and reports the final allocated page count. A failed
start or request ends the batch without returning partial results.
This proof uses the translated request equations and the project's Core
reference rules. It assumes successful WasmCert instantiation and covers
the normal startup policy, where a start trap is an error.

[CallExecution.invoke](tests/CallExecution.v) handles a set of linked
functions given corresponding bindings, signatures, tables and typed
closures. The proof follows suspended callers, restores their stacks
on return and propagates traps through the entire call chain. An invalid
indirect target traps even at the depth limit. A valid call at that
limit charges one last step and reports exhaustion with 1,023 suspended
callers. Running out of fuel earlier leaves a resumable execution prefix.

[LinkedExecution.from_bytes](tests/LinkedExecution.v) derives the function
bindings for a chain of decoded modules. It assumes successful WasmCert
links from an empty store and no start functions. The proof follows
named imports through re-exports, checks the signature of each resolved
function and keeps earlier code available as new modules append their
functions. With matching initial stores and data bindings, a public
function selected by provider and export name has a corresponding
execution for any matching arguments and fuel budget.

For modules that import and define only functions,
[RuntimeImports.from_bytes](tests/RuntimeImports.v.in) derives the initial
conditions and follows the translated runtime's instance records through
allocation and named calls. The execution theorem still assumes
successful WasmCert links.

For all four import kinds, `accepts_exact` checks both directions of
import resolution against first-match lookup and WasmCert's external
type checks. It covers missing names, wrong export kinds, function
signatures, global types and mutability, table limits and the current
size and maximum of a memory. `resolve_exact` also relates each resulting
binding to its defining address. These comparisons assume corresponding
provider stores and resource bindings.

[LinkedAllocation.from_bytes](tests/LinkedAllocation.v) follows the next
successful WasmCert instantiation up to the start function. Given matching
providers and stores, it derives the runtime imports, initialized globals,
sparse memories and table entries. An imported memory costs no additional
pages. A new memory must fit the remaining quota. The proof relates the
shared entry log to each table's own writes, including overwrites through
an imported table, and checks that every installed target belongs to the
extended program.

[LinkedPrograms.from_bytes](tests/LinkedPrograms.v) repeats this construction
from an empty store for any number of decoded modules without starts.
It recovers [types and limits](tests/LinkedMetadata.v) after each allocation
and checks [which slots each module owns or shares](tests/LinkedBindings.v).
Given successful WasmCert links, the translated runtime installs the chain
exactly when the quota covers the sum of newly defined memories' initial
sizes. With sufficient pages, every exported function found by provider
and name has a corresponding execution for matching arguments and any
fuel budget.

[LinkedPlacement](tests/LinkedPlacement.v) proves that when imports match
and a typed module initializes successfully, WasmCert can instantiate it.
Both sides evaluate offsets using the same imported globals and check the
actual size of each destination, including imported tables and memories.
Together with the allocation proof, this accounts for rejected segments
as well as successful writes. The runtime checks the page quota first.

[LinkedStartup.from_bytes](tests/LinkedStartup.v.in) follows a list of
named WebAssembly binaries from an empty store. Each start may call
earlier providers, including through a re-export. The proof carries the
resulting store and fuel into the next link. Memory growth can affect
both the next import check and the pages left for a new allocation.
Duplicate names, decoding or typing failures, incompatible imports,
out-of-bounds segments, traps and resource cuts stop the list.
The theorem uses the translated `load_providers` and `instantiate`
equations. Its provider list contains only WebAssembly modules.

[LinkedRequests.from_bytes](tests/LinkedRequests.v.in) connects the
provider chain to the main module and the translated `invoke` and
`requests` equations. Coq chooses the WasmCert modules before the caller
supplies requests, startup policy, fuel or pages. For each request, it
checks the selected export against the reference registry, including
re-exports. Calls take typed arguments or reject the submitted words.
Global reads use the store left by preceding calls. The result contains
the ordered values and usage counters or the first failure.

An expected import or segment failure leaves the providers untouched.
An expected start trap keeps the writes and fuel charges from startup.
In both cases, only named providers remain available to requests.
Exhaustion cannot satisfy either expectation. The theorem takes arbitrary
binary inputs and parsed requests with 64-bit argument words.

[StateExecution](tests/StateExecution.v) extends both call theorems
with global reads and writes, full-width and unsigned loads, all stores,
`memory.size` and `memory.grow`. This requires matching initial values,
memory bytes, limits and bindings, valid sparse memories and an output
channel within its quota. A caller resumes with the callee's updated
store. Writes before a trap or a resource cutoff survive.

`ModuleExecution.private_slots` proves that every global and memory slot
outside the selected module's bindings keeps its original value, even
when other modules are installed. A missing memory binding grants no
access to slot zero. Table entries and output stay unchanged. For linked
calls, the protected slots are those outside the bindings of all modules
supplying functions to the program.

The two reference modes have different guarantees.

* With the original rules, [`Reference.replay`](tests/Reference.v)
  translates the entire execution back to WasmCert v1.0 reductions.
  This mode covers the 87 numeric instructions above and excludes
  signed packed loads.
* `ModuleExecution.from_bytes true true` enables state changes and
  [explicit arithmetic rules](tests/CoreNumbers.v) for the other 36
  numeric instructions. These use masked shift counts, signed truncation
  ranges, IEEE operations and bit-preserving sign replacement. For the
  five signed loads, WasmCert supplies the raw bytes or bounds trap and
  the Core rule determines the extended word. `Reference.disjoint`
  excludes the original rule for each of these instructions.
  `ModuleExecution.all_supported` proves by induction on the decoded
  tree that this mode needs no instruction filter.

For the 36 numeric instructions, `CoreNumbers.execute` proves both
directions for a typed instruction and its operands. A result satisfies
the reference rule exactly when it has the required type and the
interpreter pushes its raw bits. A trap corresponds to a failed stack
step. The proof works with any remaining stack and locals.
`CoreNumbers.unique` rules out a second result, including one that
differs only in the payload of a NaN.

The whole execution proof gives a forward simulation to the project's
reference rules. Some floating-point primitives are shared. Proving
independent agreement with the full W3C semantics remains open.

#### Float-to-integer truncation

For all eight truncation opcodes, `CoreFloat.trunc_raw_step` relates
the AnTT stack transition to an integer formula on the input bits.
[Coq](tests/TruncationBits.v.in) reads those equations from
[CoreFloat.antt](proofs/CoreFloat.antt) and proves that splitting the
word into sign, exponent and fraction agrees with Flocq's decoder.
The [range proof](tests/Truncation.v.in) checks the result bits or trap
after truncation toward zero. It covers both zeros, subnormals, negative
fractions, infinities and NaNs.

`truncation_step` connects the decoded opcode and result to the execution
rules for all unsigned inputs. For signed conversions, the following
intervals of the **truncated integer** are excluded from the comparison
with WasmCert v1.0. The independent range proof still covers them.

| Target | Where the pinned reference differs from Core 1.0 |
|---|---|
| Signed i32 | [Unsigned dispatch](https://github.com/WasmCert/WasmCert-Rocq/blob/1fda06ea0d52caae1ece83af109b48a9838b3869/theories/operations.v#L629-L644) traps on [−2³¹, 0) and accepts [2³¹, 2³²). |
| Signed i64 | [The i32 upper bound](https://github.com/WasmCert/WasmCert-Rocq/blob/1fda06ea0d52caae1ece83af109b48a9838b3869/theories/numerics.v#L1793-L1800) causes a trap on [2³¹, 2⁶³). |

Both discrepancies affect f32 and f64. The native tests check −1 and 2³¹ for
signed i32 and the first disputed value, the largest representable value
below 2⁶³ and 2⁶³ itself for signed i64.

#### Memory loads

[MemoryLoads](tests/MemoryLoads.v.in) checks all 14 Core 1.0 loads
against the instruction table used for validation. Given matching
memories, `execute_load` proves that an out-of-bounds read traps without
changing the store. A successful read gets the same little-endian bits
from the sparse pages and WasmCert's byte list. Full-width and unsigned
loads also agree on the result bits, including floating-point NaN payloads.

[LoadBytes.exact_load](tests/LoadBytes.v.in) compares the Rattle
`memory_load` contract with the step used in [StateAccess.read](tests/StateAccess.v).
It checks the full effective address before reading any bytes. The
proof follows the recursive [byte reader](specs/Linear.antt) through
64-bit sign extension and narrowing to the destination width. It
accounts for the opposite stack orders and proves the same result
or failure for all 14 opcodes. Lean reads the same `read_byte` and
`load_bytes` equations for the [compiled helper](#native-code-and-trusted-components).

The [pinned WasmCert version](https://github.com/WasmCert/WasmCert-Rocq/blob/1fda06ea0d52caae1ece83af109b48a9838b3869/theories/operations.v#L348-L363)
leaves `sign_extend` unimplemented. For example, `i32.load8_s` on
`0xff` gives 255 there. Core requires −1, represented as `0xffffffff`.
The Coq example `signed_ff` checks this difference. For the five
signed loads both replay relations use CompCert's `Zsign_ext`.
`signed_bits` proves that every bit above the packed value copies its
sign bit and every lower bit is unchanged. The `extension` theorem
proves that the translated AnTT rule gives that same word at the
destination width. The native tests check both interpretations of
the same bytes at the end of a shared memory.

#### From module bytes to function validation

[ModuleFraming](tests/ModuleFraming.v.in) starts at the first byte.
`container_exact` proves that the translated decoder recognizes the
Core 1.0 header, consumes each length-delimited section and selects
the correct payload for each of the eleven standard section IDs.
Standard IDs must increase strictly. Custom sections can appear
anywhere. When name checking is enabled, the proof passes each custom
section's length-delimited name to a supplied UTF-8 checker.

[UnicodeNames](tests/UnicodeNames.v.in) supplies a checker for this
parameter and for imports and exports. It selects a candidate width from
the first byte and checks the scalar equations from
[Binary.antt](proofs/Binary.antt). Rattle's library checks one byte at a
time, tracking the previous byte and how many continuation bytes remain.
`Binary.library_name` proves that the seven equations translated into Coq
implement the library predicate `is_utf8`. [LibraryNames.agrees](tests/LibraryNames.v.in)
proves that these equations and the scalar checker agree on every input,
including incomplete sequences. [CheckedModule.decision](tests/CheckedModule.v.in)
uses this equality for the module's names. The native tests also cover
truncated, overlong, surrogate and out-of-range encodings.

[ModuleContext](tests/ModuleContext.v.in) connects the decoded sections
in `context_from_bytes`. Whenever the translated context decoder
succeeds, it constructs a WasmCert typing context and proves that both
function checkers agree on whether all defined functions pass. A
well-formed function can still fail typing.

[ModuleUniqueness](tests/ModuleUniqueness.v) proves that the same bytes
identify at most one module under the project's grammar. This includes
branch tables and stores where the pinned parser differs from Core 1.0.
[LinkedStartup.admission](tests/LinkedStartup.v.in) proves that the
loader receives a module exactly when the bytes represent a module
with a WasmCert typing derivation. A failed decode rules out every
representation in this grammar. [CoreModule](tests/CoreModule.v)
removes the decoder representation from the acceptance condition.

[ContextDecoding](tests/ContextDecoding.v.in) resolves imported functions
against the decoded type section. It checks that imports and local
definitions together provide at most one table and one memory. Global
initializers can use a numeric constant or read an immutable imported
global of the right type. A mutable import still occupies its index.
For example, with a mutable `i32` global, a memory and an immutable
`i64` global imported in that order, `global.get 1` can initialize an
`i64`. The memory does not count toward the global index.

The [pinned WasmCert limit check](https://github.com/WasmCert/WasmCert-Rocq/blob/1fda06ea0d52caae1ece83af109b48a9838b3869/theories/instantiation_spec.v#L280-L294)
uses a ceiling of 2³² for memory. Core 1.0 limits memory to 65,536
pages. Coq proves that the translated decoder enforces the Core bound
and that accepted limits pass WasmCert's check. The converse fails.

[FunctionSections](tests/FunctionSections.v.in) starts with the payloads
of the **type**, **function** and **code** sections. Any of the three
may be absent. `decode_exact` proves that the translated AnTT decoder
succeeds exactly when the bytes match the grammar for those sections.
It checks each signature, resolves every function's type index and
requires one code entry per declared function.

[CodeSection](tests/CodeSection.v.in) proves that each entry consumes
exactly its declared size. Its local groups have valid types, and the
total number of declared locals is below 2³². The expression sees only
the bytes left inside that entry, so it cannot use the next function's
bytes to finish an operand or supply a missing `end`.

`functions_from_bytes` constructs the corresponding WasmCert functions.
`context_from_bytes` supplies the imports, global definitions, tables
and memories required by that theorem and proves import type resolution.
The [shared context cases](tests/context_cases.py) exercise the Coq and
Rattle decoders with padded section sizes, conflicting resources, mixed
imports and all five initializer forms.

#### From expression bytes to function typing

In `41 0b 0b`, the first `0b` is the operand of `i32.const 11`. Only the
second ends the expression. Removing it leaves an incomplete expression.
Adding a byte after it also fails decoding.

[BodyStream](tests/BodyStream.v.in) starts immediately after a function's
local declarations and reads through its final `end`. It recovers operand
boundaries and nested blocks, loops and conditionals from the bytes.
`exact_body` proves that the scanner succeeds exactly on the layouts
described by the instruction grammar, including the local index bounds.
`expression_agrees` proves that the translated AnTT parser either returns
the same instructions in flat order or fails together with the scanner.

Given a typing context, parameter and local types, and Core 1.0 signatures,
`expression_typing` proves that the checker accepts exactly the expressions
with a valid layout and a corresponding WasmCert instruction tree satisfying
`be_typing`. The checker distinguishes a decoding failure (`None`) from a
decoded expression that fails typing (`Some false`). The proof uses
WasmCert's instruction constructors directly, including for the parser
discrepancies described above.

#### Shared equations

The Coq proofs use 488 distinct equations from the AnTT sources.
For example, the loop rule puts an empty label on the label stack even
when the loop returns a value. Coq checks that equation for arbitrary
loop bodies, enclosing labels and parent stacks.

| AnTT source | What Coq checks |
|---|---|
| [Module framing](proofs/Binary.antt) and [byte equality](proofs/Imports.antt) | The header, section sizes, order and payload lookups agree with the byte grammar. |
| [Module assembly](proofs/Sections.antt) | Exports, start and both segment kinds type-check in the decoded context. Accepted modules satisfy WasmCert's module typing judgment. |
| [Import lookup](proofs/Imports.antt) | Given WasmCert provider exports, the translated resolver agrees with first-match lookup and WasmCert's external type checks. |
| [Runtime imports](specs/Lib.antt) | Given matching providers and stores, the runtime's instance records give the same import decisions and addresses for functions, globals, tables and memories. |
| [Instantiation](specs/Lib.antt) | The checked module's imports, page reservation, allocation and optional start determine the next store and fuel or the first failure. |
| [Placement](proofs/Initialization.antt) and [initialization](proofs/CoreMemory.antt) | For matching global values and resources, the evaluated offsets, bounds checks and ordered writes agree with WasmCert. |
| [Allocation](proofs/Initialization.antt) | The initial page charge, global slots, sparse memories and element histories of an import-free module supply the execution proof's initial state. |
| [Loads](proofs/CoreMemory.antt) | The opcode selects the right source width, destination width and signedness. The little-endian value and its extension agree with the arithmetic rule. |
| [Truncation](proofs/CoreFloat.antt) | The input fields, truncation toward zero, range checks and output bits agree with the arithmetic rule for all eight float-to-integer conversions. |
| [Machine](proofs/Machine.antt) | The interpreter charges for calls, host access, traps and returns. Its input and output rules agree with a WasmCert host for supplied byte buffers. |
| [Runtime frames](specs/Lib.antt) | The last caller resumes first. Calls, returns and the five variable instructions agree with the top-first machine on typed executions. |
| [Runtime operands](specs/Lib.antt), [floating-point operations](specs/Floating.antt) and [conversions](specs/Conversions.antt) | The raw stack and typed machine agree on constants, stack operations and all 123 numeric instructions, including traps. |
| [Runtime memory](specs/Lib.antt) and [growth](specs/Linear.antt) | Both machines select the installed memory, consume the same operands and agree on the result, memory contents, page budget and traps. |
| [Runtime control](specs/Lib.antt) | The scanner and branch table find the typed target. A jump retains exactly the required operands and labels. |
| [Entry and budgets](specs/Lib.antt) | The entry checks select the decoded body and initialize the frame. The shared counter accounts for each charged step up to a terminal transition or a fuel cut. |
| [Command contract](specs/Lib.antt) | The input condition matches byte and word ranges. Successful results retain the output byte count. Each failure maps to its own status. |
| [Invocation and requests](specs/Lib.antt) | A batch can call the main module or an earlier provider. The host receives ordered results, fuel and pages, or the first failure. |
| [Store updates](proofs/ArrayMemory.antt) | Every execution prefix preserves page accounting, memory limits, unselected memory slots and output permissions. |
| [Control flow](proofs/Continuations.antt) | The flat instruction scan and label stack locate branch destinations and retain the carried operands for corresponding nested code. |
| [Operand stack](proofs/Evaluation.antt) and [numeric dispatch](proofs/Reduction.antt) | Local changes agree with the sparse frame. Integer casts and reinterpretations preserve the specified bits. Truncation consumes fuel on success and on a trap. |
| [Floating-point operations](proofs/CoreFloat.antt) | Comparisons use IEEE equality and ordering. Conversions interpret signedness or change precision. Arithmetic and rounding use Flocq with explicit NaN and signed-zero rules. |
| [Integer operations](proofs/CoreInteger.antt) | The interpreter computes the specified bit counts, comparisons, results and traps for both word widths, reducing shift counts as Core requires. |
| [Startup](proofs/Linked.antt) | Given an execution outcome, an expected trap retains the resulting store and fuel. Exhaustion cannot satisfy an expected trap. |
| [Type tags](specs/Lib.antt) | WasmCert's value and block type parsers agree with the tag rules for all 256 bytes. The accepted lists of value tags are exactly the encodings of lists of WasmCert value types. This assumes the vector length has already been decoded. |
| [Signatures](proofs/Binary.antt), [type indices](proofs/Declarations.antt) and [code entries](proofs/Instructions.antt) | The three section payloads determine the function signatures, grouped locals and expressions. All vectors consume exactly their declared counts. |
| [Imports and resources](proofs/Declarations.antt) and [global initializers](proofs/Sections.antt) | Accepted declarations produce a WasmCert context with resolved imports, valid resource limits and well-typed global initializers. |
| [Numeric and memory operators](specs/Operators.antt) | Coq uses the four AnTT definitions directly to check the stack updates for all four constant types, 123 numeric operators and 23 load and store constructors. The proofs cover arbitrary stacks, memory presence, alignments and offsets. |
| [Local variables](specs/Lib.antt) | For decoded indices and typed writes, sparse local reads, assignments and operand stack updates agree with WasmCert frames. |
| [Operand frames](proofs/FrameRules.antt) | The top-first stack operations satisfy the equations for popping, pushing, `select`, calls, branches and closing a frame, including failed and unreachable states. |
| [Declarations](proofs/Declarations.antt) and [validation](proofs/Validation.antt) | Import counts, function indices, global types and mutability, and expanded local groups agree with WasmCert's context after resolving imports and function signatures. |
| [Variables and calls](proofs/ScopedTyping.antt) | For any decoded index and checker stack, the five local and global instructions, `call` and `call_indirect` produce the same frame as WasmCert's `check_single`. |
| [Index fields](proofs/Binary.antt) and [branches](proofs/Validation.antt) | Coq checks unsigned index decoding, branch depths, table targets and return types. The branch proofs cover arbitrary stacks and Core 1.0 label types. |
| [Instruction streams](proofs/Instructions.antt) and [tree traversal](proofs/FunctionTyping.antt) | The flat parser agrees with the nested scanner on operand lengths, delimiters and consumption of the entire expression. |
| [Function bodies](proofs/ScopedTyping.antt) | The scoped Coq checker satisfies the equations for function entry, instruction sequences, nested arms and failure. An omitted `else` corresponds to an empty second arm. |

The numeric proof uses WasmCert's decoded one-byte instructions. The
memory proof starts with Core constructors and decoded immediates, so
the three narrow `i64` stores are independent of WasmCert's parser
discrepancy. Coq also checks the stack effects of `memory.size` and
`memory.grow` separately against their expected updates.

[Indexed.projection](tests/TypingBridge.v.in) puts parameters before declared locals and imports
before definitions. `Indexed.checked_context` shows that a successful
WasmCert module check supplies the resolved imports and signatures this
proof needs and uses the same module context to check functions.

`Indexed.indexed_updates` assumes the type section has at most one result
per signature and both sides use the same decoded index. It covers
out-of-range indices, writes to immutable globals and indirect calls
without a table. For indirect calls the checker consumes the `i32` table
index before the arguments. If the index reader fails, all seven AnTT
rules reject. The decoding proofs above establish the common index for
well-formed immediate fields.

[FunctionBridge.instruction_step](tests/FunctionBridge.v.in) proves that the translated AnTT rule
for an opcode and its immediate bytes produces the same frame as the
corresponding WasmCert instruction. It covers failed and unreachable
stacks. `function_agrees` lifts this result through sequences, blocks,
loops and both arms of conditionals. For corresponding trees with Core
1.0 signatures, the translated checker accepts exactly when WasmCert's
declarative `be_typing` judgment holds.

`parsed_function` uses WasmCert's instruction parser at every ordinary
instruction in the tree. It assumes the instruction boundaries, nesting
and block result tags are already known. It excludes the three narrow
`i64` stores and padded empty branch tables described above.
`functions_agree` compares the checks for all defined functions after
import and signature resolution. It takes corresponding trees as input,
so it covers the Core constructors for those parser exceptions too.

The [CI script](tests/wasmcert_proof.py) matches each AnTT left-hand side
to one slot per template that uses it. The template supplies Coq
patterns for recursive cases. Python translates the terms, including matches and record fields.
Missing, duplicate or unexpected cases fail the build.
The script also checks archive digests, builds the required theories,
copies the signature tables and examples into equalities checked by Coq,
and rechecks every proof file with `coqchk`. CI checks the full context
for new axioms, including admitted proofs, and for disabled universe,
recursion or positivity checks. It separately checks the assumptions
of [`RuntimeCorrectness.from_prepared`](tests/RuntimeCorrectness.v),
[`FuelReplay.minimum` and `FuelReplay.all_limits`](tests/FuelReplay.v).
For example, WasmCert assumes that a host application exists in its
progress proof. The combined theorem does not depend on that assumption.
To reproduce it on Debian 12 with `ca-certificates`, `make`, `python3`,
`coq`, `libcoq-mathcomp-ssreflect`, `libcoq-ext-lib` and `libcoq-flocq`
installed, run

```sh
python3 -B tests/wasmcert_proof.py
```

**What remains open.** AnTT and Coq check separate theorems. The
translation script and the interpretation of AnTT terms in Coq still
require review. The name comparison covers the library specification.
The compiled UTF-8 routine and a full comparison of the separate grammar
against the W3C specification remain open. The comparison uses
WasmCert's instruction constructors directly where its experimental
v1.0 parser differs from Core. The Coq proofs inherit classical logic,
functional extensionality and equality of dependent transports
(`Eqdep.Eq_rect_eq.eq_rect_eq`). The build log prints the assumptions
for individual theorems.
The combined theorem uses classical logic, functional extensionality
and two decision principles from Coq’s real-number library
(`sig_forall_dec` and `sig_not_dec`). It does not
establish correctness of the compiler or the native executable.

#### Executable comparisons

After the proved build, CI runs the [comparison](tests/wasmcert.py)
against the binary modules and recorded interpreter results in
[WasmCert-Coq v1.0](https://github.com/WasmCert/WasmCert-Rocq/tree/1fda06ea0d52caae1ece83af109b48a9838b3869/tests).
The script verifies the archive digest and reads the examples as data.
It checks validation separately so an absent export cannot be confused
with a rejected module. Thirteen examples agree. WasmCert completes
the million-call example, while this runtime returns status 4 at its
1,024-frame limit. Two calls check the exact boundary. CI also builds
a well-typed module for every immediate-free numeric operator, executes 123 cases
that preserve a stack prefix and checks 445 rejections for missing
operands, incorrect operand types or incorrect result types.

```sh
python3 tests/wasmcert.py "$HOME/tmp/rattle-wasm-runtime/leb128"
```

For a live comparison, supply a locally built interpreter. We tested
[WasmCert-Rocq at 98c33ee](https://github.com/WasmCert/WasmCert-Rocq/tree/98c33ee39d37f86c02d53678da57368efb54d2f9),
a newer interpreter that also supports later WebAssembly features.
The inputs here stay within Core 1.0.

```sh
python3 tests/wasmcert.py "$HOME/tmp/rattle-wasm-runtime/leb128" \
  --reference /path/to/wasm_rocq_interpreter.exe
```

The live comparison runs the 32 [function examples](#whole-function-typing)
as complete modules. The interpreters agreed on 16 validation rejections,
11 return values and five traps. They also matched the exact result bits
for one typed input per immediate-free operator.

The script also substitutes all 123 operators and
`unreachable` into the upstream addition example. With two `i32`
operands and an `i32` result, the interpreters agreed on 98 invalid
modules, 25 returns and one trap. These executions give evidence
for those specific inputs.

## Development

OpenAI Codex wrote the Rattle implementation, AnTT specifications and proofs,
tests, build script, CI workflow and documentation.

## License

[Apache License 2.0](LICENSE)

## Support

If you find this project useful, you can [support my open-source work through GitHub Sponsors](https://github.com/sponsors/saggl).
