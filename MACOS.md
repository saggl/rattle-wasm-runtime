# Developing on Apple Silicon

The proof checkers run natively on ARM64. The runtime still targets
x86-64-v3 Linux. Keep the pinned compiler, executable byte checks and
Linux CI as the evidence for that target. An ARM64 proof-checker build
does not turn the runtime into an ARM64 executable.

## Optional Linux execution with Colima and Rosetta

The complete pinned Linux build and conformance suite also passed on this Mac
in an existing ARM64 Colima VM with Rosetta enabled and 4 KiB Linux pages.
The executable's SHA-256 was
`8ce261666efae99a7d3ebccb554a76c4d6f3bef817c21b84d4702dba02d5aac4`,
identical to Linux x86-64 CI. The run took 606 seconds. Rosetta supplies
execution-test evidence; it does not prove physical x86 execution or replace CI.

The optional [container recipe](macos/linux.Dockerfile) keeps Bash, Python,
binutils and bubblewrap native to ARM64, with the two amd64 runtime libraries
needed by the pinned compiler and WABT tools. The Ubuntu base image is pinned;
APT host-package versions are resolved when the image is built. The compiler,
WABT and fixture archives retain the checksums in `check`.

Use a Linux filesystem directory in the VM with at least 6 GiB free.
Extracting the compiler onto the macOS shared filesystem failed on its
read-only archive directories. The commands below use the existing `colima`
Docker context explicitly; they do not change the default context or VM settings.
Place these cached downloads in `$cache/linux-build` first:

- `rattle-3237c1496.tar.gz`
- `wabt-1.0.42-linux-x64.tar.gz`
- `spec-977f97014c962f7bd1291fcc6d28b41a924882bf.tar.gz`

`check` verifies all three before extraction. From the repository root:

```sh
docker --context colima build --platform linux/arm64 \
  -f macos/linux.Dockerfile -t rattle-local-build:ubuntu26-arm64 macos
colima ssh -- mkdir -p rattle-wasm-runtime-build
vm_build=$(colima ssh -- realpath rattle-wasm-runtime-build)
docker --context colima run --name rattle-wasm-check --platform linux/arm64 \
  --network none --cpus 2 --memory 6g --pids-limit 512 \
  --security-opt seccomp=unconfined --security-opt apparmor=unconfined \
  --security-opt systempaths=unconfined --cap-add SYS_ADMIN \
  --mount type=bind,src="$PWD",dst=/project,readonly \
  --mount type=bind,src="$vm_build",dst=/build \
  --mount type=bind,src="$cache/linux-build",dst=/downloads,readonly \
  rattle-local-build:ubuntu26-arm64 bash -ec '
    cp /downloads/rattle-3237c1496.tar.gz /downloads/wabt-1.0.42-linux-x64.tar.gz \
      /downloads/spec-977f97014c962f7bd1291fcc6d28b41a924882bf.tar.gz /build/
    ./check /build
  '
docker --context colima cp rattle-wasm-check:/build/leb128 "$cache/linux-build/leb128"
shasum -a 256 "$cache/linux-build/leb128"
```

The additional container permissions were necessary for bubblewrap's namespace
setup under this VM, including with native ARM64 bubblewrap. They relax the
outer container's isolation; the unchanged inner build/test sandbox still runs
without network access. The container has no credentials, a read-only project
mount and a dedicated writable build directory. Use a fresh container name on
subsequent runs or remove only this task's stopped container after collecting
its result.

The offline `tests/wasmcert.py --archive` comparison also passed against this
executable in the same image: 13 matching examples, one expected depth limit,
two boundary calls, 123 numeric signatures, 123 preserved prefixes, 445
rejections and 32 function bodies. These are execution comparisons, separate
from the native ARM64 Coq proof checks below.

## Lean and independent kernels

Install the Xcode command-line tools, GitHub CLI, Python 3.11 or newer
and zstd. With Homebrew already installed:

```sh
HOMEBREW_NO_AUTO_UPDATE=1 HOMEBREW_NO_INSTALL_CLEANUP=1 brew install gh python@3.14 zstd
cache="$HOME/Library/Caches/rattle-wasm-runtime"
./setup-macos "$cache"
source "$cache/lean-env"
python3.14 -B tests/lean_proof.py
```

`setup-macos` checks SHA-256 before extracting each official ARM64 release.
It installs Lean 4.15.0 for the existing runtime proofs, 4.34.1 for the
processor model, and 4.35.0 for con-leche and nanoda. It changes no shell
startup files or project toolchain pins. Allow about 12 GiB for these
archives and extracted tools. The 4.15 archive predates GitHub's published
asset digests; its checksum records the archive obtained from the official
release. This pins subsequent downloads, not the authenticity of that
first acquisition.

Fetch the same exporter revisions as Linux CI into a separate directory:

```sh
mkdir -p "$cache/sources"
gh repo clone leanprover/lean4export "$cache/sources/exporter-4.15"
git -C "$cache/sources/exporter-4.15" checkout --detach 20c4a64aa1b76f7c79a6db15d089084359f8c3dc
gh repo clone leanprover/lean4export "$cache/sources/exporter-4.34"
git -C "$cache/sources/exporter-4.34" checkout --detach 076e8e57707e813375e8f9da8bf989799ace9680
```

On macOS 26, the old bundled linker can produce an exporter rejected by
dyld with `__DATA_CONST segment missing SG_READ_ONLY flag`. Use Apple
Clang to build that exporter, with GMP from the pinned Lean distribution.
Clean a previous build first because changing `LEAN_CC` alone does not
invalidate Lake's existing executable.

```sh
(
  cd "$cache/sources/exporter-4.15"
  PATH="$LEAN415/bin:$PATH" lake clean
  LEAN_CC=/usr/bin/clang MACOSX_DEPLOYMENT_TARGET=14.0 \
    LIBRARY_PATH="$LEAN415/lib" PATH="$LEAN415/bin:$PATH" lake build lean4export
)
python3.14 -B tests/lean_proof.py \
  --replay "$cache/sources/exporter-4.15/.lake/build/bin/lean4export"
```

This changes the host build of the exporter, not the Lean kernel or the
proof statements. Nanoda checks the exported terms independently.

For the processor checks:

```sh
gh repo clone anthropics/crypto-notes "$cache/sources/processor-model" -- --filter=blob:none --no-checkout
git -C "$cache/sources/processor-model" sparse-checkout set notes/000015-processor-model tools/lean
git -C "$cache/sources/processor-model" checkout --detach a9d52cd52f439085d5bcb306a8c318cd258878e9
(
  cd "$cache/sources/exporter-4.34"
  PATH="$LEAN434/bin:$PATH" lake build lean4export
)
PATH="$LEAN434/bin:$PATH" python3.14 -B tests/processor_proof.py \
  --model "$cache/sources/processor-model/notes/000015-processor-model/lean" \
  --replay "$cache/sources/exporter-4.34/.lake/build/bin/lean4export"
```

The shared runner extracts the exact literal byte lists also used by the
ELF tests, checks the Lean version and theorem assumptions, verifies that
every requested theorem was exported, and invokes con-leche in verified
mode. It does not execute x86 instructions on the Mac.

The runtime Lean suite now protects fourteen theorem statement types with 94
mutations, including five [memory contracts](lean/MemoryClaims.lean) and
three [execution contracts](lean/ExecutionClaims.lean). All 143
runtime theorems and their 6,439 declarations still replay with the pinned
Lean 4.15 exporter and nanoda. No proof statement or toolchain pin changes
are needed for the additional statement checks.

## Native AnTT checking

The pinned AnTT source builds as ARM64 Mach-O executables on this Mac with
its own pinned Rust nightly. Keep its Rust installation and build products
under the project cache; this does not change Homebrew Rust or the default
toolchain of another project.

```sh
cache="$HOME/Library/Caches/rattle-wasm-runtime"
mkdir -p "$cache/rust-install" "$cache/sources"
curl -fsSL --retry 3 \
  https://static.rust-lang.org/rustup/archive/1.29.4/aarch64-apple-darwin/rustup-init \
  -o "$cache/rust-install/rustup-init"
printf '%s  %s\n' \
  217d1f3386b158fa54c14e234bf59b060abfb955d511e2603e94ace0467796f8 \
  "$cache/rust-install/rustup-init" | shasum -a 256 --check || exit 1
chmod +x "$cache/rust-install/rustup-init"
export RUSTUP_HOME="$cache/rustup" CARGO_HOME="$cache/cargo"
export CARGO_TARGET_DIR="$cache/build/antt-arm64"
"$cache/rust-install/rustup-init" -y --no-modify-path \
  --default-toolchain none --profile minimal
export PATH="$CARGO_HOME/bin:$PATH"
rustup toolchain install nightly-2026-08-15 --profile minimal \
  --component clippy --component rustfmt
gh repo clone anthropics/rattle "$cache/sources/rattle-recheck" -- --filter=blob:none --no-checkout
git -C "$cache/sources/rattle-recheck" sparse-checkout set antt
git -C "$cache/sources/rattle-recheck" checkout --detach 3237c1496bb7566637d2bacf51c67d8c984d4e56
(
  cd "$cache/sources/rattle-recheck/antt"
  cargo build --release --locked -p antt -p antt-core
  cargo test --release --locked -p antt-judge --tests -- --test-threads=2
  "$CARGO_TARGET_DIR/release/antt" check fixtures/surface/libraries/basic/src/App/Main.antt
  "$CARGO_TARGET_DIR/release/antt-core" --kernel new --show coe-pi \
    kernels/judge/tests/rules.core.antt
)
```

Use the clone commands for a fresh checkout. The build used Rust
`1.99.0-nightly (d453bdd8f 2026-08-14)` and finished in 11 minutes 35 seconds.
All 86 main-kernel unit and integration tests passed. The basic library
fixture admitted its declaration without holes, and the core checker
accepted the 42-item cubical rules fixture. Its printed `coe-pi` statement
reported no axioms or native extensions. These are host-tool validation
results, not additional runtime correctness theorems.

Two upstream platform limits remain. The AnTT cache obtains its build ID
through `/proc/self/exe`; on macOS, AnTT reports that caching is disabled
and checks without reading or writing caches. The slow `proved` kernel is
explicitly Linux-only: asking for it on macOS exits with status 2.
`--kernel both` therefore cannot complete on macOS either. Keep those guards
and do not report the native main-kernel run as a two-kernel replay.

The upstream verdict-recheck pipeline requires complete checked dependency
files, an independently supplied claim and Linux for the slow kernel.
The normal distribution's interface files do not satisfy that requirement.
The two kernels also share serialization code and ancestry; their agreement
is an additional check with documented trust assumptions. The slow kernel's
upstream verification proof is not published. See the pinned
[core-checker contract](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/docs/core-checker.md)
and [verdict-recheck requirements](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/bootstrap/recheck/README.md).


## Coq

Use a separate opam root and switch. The proof versions match Debian
bookworm CI: Coq 8.16.1, MathComp ssreflect 1.15.0, ExtLib 0.11.7 and
Flocq 4.1.0. The host OCaml compiler is independent of the modeled
CompCert target, which remains x86-64.

```sh
HOMEBREW_NO_AUTO_UPDATE=1 HOMEBREW_NO_INSTALL_CLEANUP=1 brew install opam gmp pkgconf
export OPAMROOT="$cache/opam"
opam init --bare --no-setup --yes
opam switch create coq-8.16.1 ocaml-base-compiler.4.14.5 --jobs=8 --yes
gh repo clone coq/opam-coq-archive "$cache/sources/coq-packages"
git -C "$cache/sources/coq-packages" checkout --detach 39ff49be3a18fbb4e1b482004f793b3d7c026a0d
opam repository add coq-released "$cache/sources/coq-packages/released" --switch=coq-8.16.1 --yes
opam install --switch=coq-8.16.1 --jobs=8 --yes \
  dune.3.6.2 ocamlfind.1.9.8 zarith.1.14 coq.8.16.1 \
  coq-mathcomp-ssreflect.1.15.0 coq-ext-lib.0.11.7 coq-flocq.4.1.0
```

OCaml 4.14.2 built on this Mac but Dune crashed while configuring Coq,
under both Dune 3.23.1 and 3.6.2. With OCaml 4.14.5 the same configuration
proceeded. This is a host-tool compatibility observation, not a change to
Coq's proof assumptions.

The optional `--archives` argument makes the proof run use only local
source archives, with the original digest checks and no download fallback:

```sh
mkdir -p "$cache/archives"
gh api https://codeload.github.com/WasmCert/WasmCert-Rocq/tar.gz/1fda06ea0d52caae1ece83af109b48a9838b3869 \
  > "$cache/archives/WasmCert-Rocq-1fda06ea0d52caae1ece83af109b48a9838b3869.tar.gz"
gh api https://codeload.github.com/coq-community/parseque/tar.gz/v0.2.1 \
  > "$cache/archives/parseque-v0.2.1.tar.gz"
gh api https://codeload.github.com/AbsInt/CompCert/tar.gz/v3.12 \
  > "$cache/archives/CompCert-v3.12.tar.gz"
gh api https://codeload.github.com/WebAssembly/spec/tar.gz/977f97014c962f7bd1291fcc6d28b41a924882bf \
  > "$cache/archives/spec-977f97014c962f7bd1291fcc6d28b41a924882bf.tar.gz"
opam exec --switch=coq-8.16.1 -- python3.14 -B tests/wasmcert_proof.py --archives "$cache/archives"
```

The default invocation used by Linux CI is unchanged.

[`macos/coq.export`](macos/coq.export) records the working switch, including
package metadata and source checksums. To restore it into an empty switch,
use `opam switch create coq-8.16.1 --empty --yes`, then
`opam switch import macos/coq.export --switch=coq-8.16.1 --jobs=8 --yes`.

## Sail and the memory budget

The pinned [processor note's Sail instructions](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000015-processor-model/lean/sail/README.md)
report 64 GB and three to six hours for both models. Most time goes to
the generated Arm model. An x86 proof is data for the host Lean kernel;
its proof checking does not require an x86 host. Start with the SailX86
target and a small number of workers, leaving memory for macOS. Measure
peak memory before increasing concurrency. Do not equate 18 cores with
18 safe simultaneous large Lean jobs.

The source-generation pins are Sail `9bd2f40e655dbd8bbc6f717bf0eef466be04acde`,
lean-sail `e4745c82fe329f162700020dcd31da6b342473b9`, sail-x86
`1829cb6ecc5f924b0fd920582953a2402357a12a` and sail-arm
`329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8`. The build also needs OCaml 5.3
and Dune 3.23, in a switch separate from Coq. Preserve the upstream patches
and compare generated Lean against `generated.txt` before using its
theorems. A successful build alone does not establish those checks.

### Native x86 correspondence checks

The x86 model can be generated and checked without generating the Arm
model. The shared [Sail runner](tests/sail_proof.py) requires a clean pinned
processor note, checks both generated-file digests, builds unchanged
Compose and SailX86 sources in a separate Lake project, and compares the
statement and axiom report byte for byte with the upstream record. Its
optional replay checks every Compose and SailX86 module with `leanchecker`.
That replay uses Lean's kernel; it is distinct from con-leche and nanoda.

Use the isolated opam root from the Coq instructions. OCaml 5.3.0's
configuration detects `pipe2` and `dup3` in this Mac's SDK even though they
are unavailable on the running OS. Disable those two feature probes while
building the host compiler. The [frozen switch](macos/sail.export) includes
the complete working dependency versions, metadata and source checksums.

```sh
HOMEBREW_NO_AUTO_UPDATE=1 HOMEBREW_NO_INSTALL_CLEANUP=1 brew install z3
opam switch create sail-5.3.0 --empty --yes
ac_cv_func_pipe2=no ac_cv_func_dup3=no \
  opam switch import macos/sail.export --switch=sail-5.3.0 --jobs=8 --yes

gh repo clone rems-project/sail "$cache/sources/sail"
git -C "$cache/sources/sail" checkout --detach 9bd2f40e655dbd8bbc6f717bf0eef466be04acde
(
  cd "$cache/sources/sail"
  opam exec --switch=sail-5.3.0 -- dune build --release
  opam exec --switch=sail-5.3.0 -- dune install --prefix "$cache/sail-0.20.3"
)

mkdir -p "$cache/sail-work"
gh repo clone rems-project/lean-sail "$cache/sail-work/lean-sail"
git -C "$cache/sail-work/lean-sail" checkout --detach e4745c82fe329f162700020dcd31da6b342473b9
gh repo clone shina-lab/sail-x86 "$cache/sail-work/sail-x86"
git -C "$cache/sail-work/sail-x86" checkout --detach 1829cb6ecc5f924b0fd920582953a2402357a12a
model="$cache/sources/processor-model/notes/000015-processor-model/lean"
python3.14 "$model/sail/patch.py" lean-sail "$cache/sail-work/lean-sail"
python3.14 "$model/sail/patch.py" x86-sail "$cache/sail-work/sail-x86/model" "$cache/sail-work/X86Ext.lean"
(
  cd "$cache/sail-work/sail-x86/model"
  ulimit -s hard
  "$cache/sail-0.20.3/bin/sail" --lean --lean-force-output \
    --lean-output-dir "$cache/sail-work" -o x86 --lean-noncomputable \
    --lean-line-width 100000 --lean-import-file "$cache/sail-work/X86Ext.lean" \
    --memo-z3 --all-modules x86.sail_project
)
python3.14 "$model/sail/patch.py" x86-lean "$cache/sail-work/x86/X86"
PATH="$LEAN434/bin:$PATH" python3.14 -B tests/sail_proof.py \
  --model "$model" --models "$cache/sail-work" --work "$cache/sail-check" --replay
```

Apply the patches once to fresh checkouts. The commands above used Z3
5.4.1 on this Mac. The generated x86 digest was
`f5d072484d6dcbce61b5fc11b5cb8e1a340b59dd95d922fb9b435c15bdcc42ec`;
the patched lean-sail digest was
`c69deee020ffa17586b9174d2f5fa079974045cd86abba6299724818ee8ca0b9`.
Both match the pinned upstream records.

Generation took 247 seconds; `/usr/bin/time -l` reported 2.8 GB maximum
resident memory. The initial correspondence build took 520 seconds and
reported 16.2 GB maximum resident memory. With two workers and a 65,520 KiB
Lean stack, all 11 reported theorems matched the upstream statements and
standard-axiom reports, and all 138 Compose and SailX86 modules passed
Lean-checker replay. These measurements cover x86 only. They are evidence
that 128 GB is sufficient for this checked configuration, not a bound for
the Arm model or a larger worker count.

The baseline runner does not run hardware comparisons or mutation tests, and does
not connect these theorems to a particular runtime routine. Those remain
separate obligations. No Linux CI platform, pin or existing job changes
are required for this local Sail check.

### Reviewed processor extension

Keep the baseline checkout and build above. These commands create a separate
source tree from the same Git revision and apply only the repository's
`tests/processor.patch`. Cached source is compared byte-for-byte with
that result on every invocation; unexpected edits cause a failure. The
content-addressed source cache is shared by the processor and Sail builds.

```sh
PATH="$LEAN434/bin:$PATH" python3.14 -B tests/processor_proof.py \
  --model "$model" --extension "$cache/processor-extensions" \
  --replay "$cache/sources/exporter-4.34/.lake/build/bin/lean4export"
PATH="$LEAN434/bin:$PATH" python3.14 -B tests/sail_proof.py \
  --model "$model" --models "$cache/sail-work" \
  --work "$cache/sail-full-replay" --extension "$cache/processor-extensions" --replay \
  --exporter "$cache/sources/exporter-4.34/.lake/build/bin/lean4export"
```

The extended processor suite checks 255 claims, rejects 2,152 statement
mutations, and replays 12,834 declarations with con-leche in verified mode.
The extended Sail build matches its separate 23-theorem statement/axiom
record and additionally checks seventy-two runtime execution and witness claims.
It rejects 3,101 statement mutations and replays all 138 Compose/SailX86 modules
and ninety-four runtime proof modules with Lean's checker. Its generated-file hashes are identical
to the baseline. This establishes correspondence for the eleven added
instruction forms under the stated Sail premises, including the added LZCNT
feature requirement. The routine/loop, internal-block, reservation, resize and
heap execution theorems retain explicit system, page, feature and initial-state
premises. Their separate witnesses
construct satisfying Sail setups within stated address limits. It does not establish
Linux process setup or supply native x86 hardware tests.

`--exporter` exports all 23 reported Sail claims, including `simulates`,
`walks`, the state witnesses and call-contract corollaries, plus the seventy-two
runtime execution and witness claims. Con-leche accepts all 35,334 declarations in verified mode.
During development, byte-identical statement fixtures and mutation lists retain
their previous mutation results. Every fixture is checked against the current
imports; changed and added proof modules are rebuilt, and every theorem in the
combined export is independently replayed. The commands above
run the full suites; Linux CI runs both complete processor suites with a
90-minute timeout to accommodate the expanded checks.

The clone-allocation composition covers an initially empty vector requesting
1–128 elements through the actual allocator, copy and caller return. Its Sail
witness is a constructed bounded model setup; heap ownership, nonempty growth
and the Linux process remain outside this result. The generic memory-frame and
descriptor-word additions are also checked against the unextended pinned model.

Measured cached-build runs include mutation checks, export, con-leche and
Lean-checker replay, with two workers:

| Runtime proofs included | Export | Modules replayed | Seconds | Peak RSS |
|---|---:|---:|---:|---:|
| General simulation only | 888 MiB | 138 | 581 | 17.8 GiB |
| Unary | 950 MiB | 142 | 666 | 17.8 GiB |
| Unary and 32-bit division | 954 MiB | 147 | 765 | 17.9 GiB |
| Both division widths | 956 MiB | 152 | 831 | 17.9 GiB |
| Comparison added | 963 MiB | 156 | 930 | 19.3 GiB |
| Relocation added | 966 MiB | 162 | 1,027 | 19.2 GiB |
| Argument checker added | 970 MiB | 164 | 1,125 | 19.2 GiB |

Before adding runtime proofs, the 23-claim export contained 28,452 declarations.
The earlier reduction-fuel failure at `SailX86.Fp.components` is resolved by
a proof-only rewrite in the reviewed patch. Its exact statement, axioms and
floating-point definitions are unchanged; six mutations protect that
statement. The pinned checker and its reduction fuel are unchanged.

Nanoda still overflows its stack on the revised full export with one thread
and the maximum macOS process stack. The retry took 93 seconds and reported
12.1 GiB maximum resident memory. That failure is not proof evidence;
con-leche supplies the successful independent replay of the full simulation.
The processor and Sail statement checks run at most two isolated Lean
processes concurrently and report their results in mutation order. The timing
records above used sequential mutations; build and replay concurrency is unchanged.
The lookup-block run replayed 168 modules in 1,378 seconds at 19.2 GiB peak
RSS while the processor suites also ran. This is a shared-load measurement,
not a timing comparison with the earlier runs.
The call-boundary run replayed 170 modules in 1,043 seconds at 19.2 GiB peak
RSS, including 556 mutations and the full con-leche replay. Its mutation
checks used two workers, so its timing is not directly comparable with the
earlier sequential runs.
The existing-capacity reservation run replayed 172 modules in 1,128 seconds
at 19.2 GiB peak RSS, including 601 mutations and the full con-leche replay.
The processor suites and continuation proof development also ran on the host.
The resize-continuation run also replayed 172 modules, in 1,182 seconds at
19.2 GiB peak RSS, with 647 mutations and 33,172 declarations accepted by
con-leche. Other processor checks and proof development shared the host.
Use a fresh Sail `--work` directory if the reviewed patch changes.

Keep these obligations separate:

| Work | Host requirement and evidence |
|---|---|
| Lean proofs of an x86 model | Native ARM64 Lean can check them; record proof and axiom checks. |
| Generating patched Sail models | Reproduce pinned sources, patches and generated-file digests; native macOS portability still needs validation. |
| Upstream processor comparisons | Linux signal frames and 4 KiB pages; macOS uses 16 KiB pages on this machine. |
| Upstream `doubles` tests | An x86-64 processor with FMA. |
| Full x86 mutation tests | The upstream requirements include AVX-512, IFMA, VBMI2, VNNI, GFNI and VAES. |
| Rattle executable tests | Linux x86-64-v3 and bubblewrap; retained in CI. |

An ARM64 Linux VM can supply Linux APIs and 4 KiB pages. It cannot provide
native x86 hardware evidence. QEMU results must be labeled as emulation
tests. The upstream script can skip unsupported stages; a skipped stage
must not be reported as a successful verification.

Sail correspondence also assumes the upstream state relation, patches,
mapped pages, system configuration and absence of external interference.
It does not prove that the physical processor implements Sail, or cover
ELF loading and the complete Linux process.

## Initial machine audit

On 28 December 2026: Apple M5 Max, 18 CPU cores, 128 GiB RAM, macOS 26.7.3,
about 843 GiB initially free, Apple Clang 21.0.0, Python 3.14.6 and GitHub
CLI 2.92.0. The clean starting revision was `793cdfd12bf9109c986c664c5ccb160b34fcb91b`;
its normal and independent Linux CI runs both passed.

Native Lean checked all 143 runtime theorems and all six statement
mutations. Nanoda accepted the export's 6,439 declarations. The two
processor decoder theorems passed with Lean 4.34.1 and con-leche accepted
4,013 declarations in verified mode. These counts describe the starting
proof suite, not a complete native execution proof.

After adding independent `accepts` and startup-relocation execution, the
processor runner checked five theorem exports, rejected 16 statement
mutations and replayed 5,287 declarations with con-leche in verified mode.
It also checks the existing relocation specification with Lean 4.34.1;
only deprecated tactic-alias warnings in that 4.15 source are suppressed.
The 143-theorem runtime suite, its six protected statements and its
6,439-declaration nanoda replay passed again with the original toolchain.

The full native Coq run also passed, including `coqchk`, its context audit
and the command-theorem assumption checks. The Rattle compiler and native
executable tests still require the retained Linux x86-64 CI jobs.

The subsequent [coverage audit](PROCESSOR.md) added 97 kernel-checked
prefix claims, bringing the processor export to 102 claims and 5,592
declarations accepted by con-leche. Four further statement mutations
were rejected, for 20 processor mutations in total. The audit found the first
unsupported encoding in 37 of the 97 code lists; those gaps are recorded
as failures to decode, not successful execution checks.
