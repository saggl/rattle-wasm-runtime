# SPDX-License-Identifier: Apache-2.0
"""Compare the proved executable with WasmCert's Core 1.0 examples and optional live interpreter."""

import argparse
import ast
import hashlib
import io
from pathlib import Path
import re
import struct
import subprocess
import tarfile
import tempfile
import urllib.request


REV, SHA256 = Path(__file__).with_name("wasmcert-version").read_text().split()


def source(repo, rev, digest, archive=None):
    if archive is None:
        url = f"https://codeload.github.com/{repo}/tar.gz/{rev}"
        with urllib.request.urlopen(url, timeout=60) as response:
            data = response.read()
    else:
        data = archive.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f"Unexpected {repo} source archive digest")
    return tarfile.open(fileobj=io.BytesIO(data))


def fixtures(path=None):
    with source("WasmCert/WasmCert-Rocq", REV, SHA256, path) as archive:
        for member in archive:
            if member.name.endswith(".md") and "/tests/" in member.name:
                doc = archive.extractfile(member).read().decode()
                for name, export, result in re.findall(
                    r"^\$ wasm_coq_interpreter (\w+\.wasm) -r (\w+).*\n([^\n]*)", doc, re.M
                ):
                    binary = archive.extractfile(f"WasmCert-Rocq-{REV}/tests/{name}").read()
                    yield name, export, result, binary


def proof_table(name, module="WasmCert"):
    proof = Path(__file__).resolve().parents[1] / "proofs" / f"{module}.antt"
    table, = re.findall(rf"^{name} = (\[[0-9()\[\], \n]+\n\])$", proof.read_text(), re.M)
    return ast.literal_eval(table)


def function_examples():
    rows = proof_table("examples", "FunctionTyping")
    if [expected for expected, _ in rows] != [1, 0] * 16:
        raise SystemExit("Expected 16 pairs of accepted and rejected function bodies")
    return [(bool(expected), bytes(body)) for expected, body in rows]


def signatures():
    rows = proof_table("rows")
    tags = range(124, 128)
    if len(rows) != 0xC0 - 0x41 or rows[:4] != [(64, 64, t) for t in reversed(tags)]:
        raise SystemExit("Expected four constant types followed by 123 numeric effects")
    if any(
        top not in tags or out not in tags or second not in (64, top) for top, second, out in rows[4:]
    ):
        raise SystemExit("Expected one Core 1.0 signature per numeric opcode")
    return rows


def value(text):
    if not text:
        return None
    kind, number = text.split()
    if kind in ("i32.const", "i64.const"):
        return int(number) % (1 << int(kind[1:3]))
    if kind in ("f32.const", "f64.const"):
        # v1.0 prints raw bits. Newer versions print a hexadecimal float.
        if "p" in number:
            fmt = "<f" if kind == "f32.const" else "<d"
            return int.from_bytes(struct.pack(fmt, float.fromhex(number)), "little")
        return int(number, 16)
    raise ValueError(f"Unexpected reference result {text!r}")


def reference(executable, path, export, argument=None):
    cmd = [executable, path, "-r", export]
    if argument is not None:
        cmd.extend(["-a", f"i32.const {argument}"])
    result = subprocess.run(cmd, capture_output=True, timeout=30, text=True)
    text = re.sub(r"\x1b\[[0-9;]*m", "", result.stdout).strip()
    if result.returncode == 123:
        if "unknown function" in result.stderr or "specified function does not exist" in result.stderr:
            return "missing"
        # Generated modules have no imports, segments or start function.
        if "instantiation error" in result.stderr:
            return "invalid"
    if result.returncode or result.stderr:
        raise SystemExit(f"{path.name} {export}: reference failed: {result!r}")
    if text.startswith("Execution returned a trap"):
        return "trap"
    return value(text)


def validate(runtime, binary, label, valid):
    check = subprocess.run([runtime, "--validate"], input=binary, capture_output=True, timeout=10)
    if (check.returncode, check.stdout, check.stderr) != (int(not valid), b"", b""):
        raise SystemExit(f"{label}: expected valid={valid}, got {check!r}")


def compare(runtime, binary, label, export, expected, argument=None):
    validate(runtime, binary, label, expected != "invalid")
    if expected == "invalid":
        return
    cmd = [runtime, "--invoke", export]
    if argument is not None:
        cmd.append(str(argument))
    status = {"missing": 1, "trap": 3, "limit": 4}.get(expected, 0)
    output = f"{expected}\n".encode() if isinstance(expected, int) else b""
    result = subprocess.run(cmd, input=binary, capture_output=True, timeout=10)
    if (result.returncode, result.stdout, result.stderr) != (status, output, b""):
        raise SystemExit(f"{label}: expected {expected!r}, got {result!r}")


def single_function(output, expression):
    # One exported function, no parameters or locals, one-byte lengths.
    body = b"\x00" + expression
    if len(body) + 2 >= 128:
        raise ValueError("Body too long for a single-byte section length")
    return (bytes.fromhex("0061736d 01000000 01 05 01 60 00 01") + bytes([output])
            + bytes.fromhex("03 02 01 00 07 08 01 04 6d61696e 00 00")
            + bytes([10, len(body) + 2, 1, len(body)]) + body)


def functions(runtime, interpreter, path):
    rows = function_examples()
    traps = rejected = 0
    for i, (valid, expression) in enumerate(rows, 1):
        binary = single_function(127, expression)
        label = f"function example {i}"
        decoded = subprocess.run([runtime, "--module"], input=binary, capture_output=True, timeout=10)
        if decoded.returncode or decoded.stderr or b"(code " not in decoded.stdout:
            raise SystemExit(f"{label}: failed to decode: {decoded!r}")
        if interpreter:
            path.write_bytes(binary)
            result = reference(interpreter, path, "main")
            if valid and not (isinstance(result, int) or result == "trap"):
                raise SystemExit(f"{label}: expected a return or trap, got {result!r}")
            if not valid and result != "invalid":
                raise SystemExit(f"{label}: expected rejection, got {result!r}")
            compare(runtime, binary, label, "main", result)
            traps += result == "trap"
            rejected += result == "invalid"
        else:
            validate(runtime, binary, label, valid)
    print(f"Matched {len(rows)} decoded function bodies with AnTT and Coq expectations")
    if interpreter:
        print(f"Live functions matched ({rejected} invalid, traps={traps}, {len(rows) - traps - rejected} returns)")


def numeric_module(op, inputs, output, prefix=False):
    code = bytearray()
    if prefix:
        code.extend([0x41, 42])
        output = 127
    for tag, n in zip(inputs, (3, 2)):
        code.append(0x41 + 127 - tag)
        code.extend(struct.pack({127: "B", 126: "B", 125: "<f", 124: "<d"}[tag], n))
    code.append(op)
    if prefix:
        code.append(0x1A)  # Drop the numeric result, returning the untouched i32.
    return single_function(output, code + b"\x0b")


def numeric(runtime, interpreter, path):
    rejected = 0
    for op, (top, second, out) in enumerate(signatures()[4:], 0x45):
        label = f"opcode {op:#x}"
        inputs = [top] if second == 64 else [second, top]
        binary = numeric_module(op, inputs, out)
        if interpreter:
            path.write_bytes(binary)
            expected = reference(interpreter, path, "main")
            if not isinstance(expected, int):
                raise SystemExit(f"{label}: expected a live result, got {expected!r}")
            compare(runtime, binary, label, "main", expected)
        else:
            validate(runtime, binary, label, True)
        compare(runtime, numeric_module(op, inputs, out, prefix=True), label + " prefix", "main", 42)
        invalid = [("underflow", inputs[:-1], out), ("wrong result", inputs, out ^ 1)]
        for i in range(len(inputs)):
            wrong = inputs.copy()
            wrong[i] ^= 1
            invalid.append((f"operand {i}", wrong, out))
        for reason, args, result in invalid:
            validate(runtime, numeric_module(op, args, result), f"{label} {reason}", False)
            rejected += 1
    print(f"Checked 123 numeric signatures, 123 preserved prefixes and {rejected} rejections")
    if interpreter:
        print("Matched all 123 typed numeric results with the live interpreter")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("runtime", type=Path)
    parser.add_argument("--reference", type=Path)
    parser.add_argument("--archive", type=Path, help="use a local copy of the pinned WasmCert source archive")
    args = parser.parse_args()
    args.runtime = args.runtime.resolve()
    if args.reference:
        args.reference = args.reference.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "case.wasm"
        seen = set()
        add = b""
        for name, export, result, binary in fixtures(args.archive):
            if name == "add.wasm":
                add = binary
            label = f"{name} {export}"
            seen.add(label)
            expected = "missing" if "unknown function" in result else value(result)
            if args.reference:
                path.write_bytes(binary)
                actual = reference(args.reference, path, export)
                if actual != expected:
                    raise SystemExit(f"{label}: recorded {expected!r}, live reference {actual!r}")
            if name == "bigrec.wasm":
                # WasmCert completes 2**20 calls. Our runtime caps depth at 1024.
                expected = "limit"
                for n in (1023, 1024):
                    if args.reference and reference(args.reference, path, "idrec", n) != n:
                        raise SystemExit(f"idrec {n}: unexpected reference result")
                    compare(args.runtime, binary, f"idrec {n}", "idrec", n if n == 1023 else "limit", n)
            compare(args.runtime, binary, label, export, expected)
        if len(seen) != 14:
            raise SystemExit(f"Unexpected WasmCert examples: {seen}")
        print("WasmCert v1.0: 13 matching examples, one expected depth limit, two boundary calls")
        numeric(args.runtime, args.reference, path)
        functions(args.runtime, args.reference, path)

        if args.reference:
            if not add.endswith(b"\x6a\x0b"):
                raise SystemExit("Unexpected add.wasm body")
            # Substitute each immediate-free Core numeric instruction in
            # the same two-i32 context, plus unreachable to exercise traps.
            rejected = traps = 0
            for op in [0, *range(0x45, 0xC0)]:
                binary = add[:-2] + bytes([op, 11])
                path.write_bytes(binary)
                expected = reference(args.reference, path, "main")
                compare(args.runtime, binary, f"opcode {op:#x}", "main", expected)
                rejected += expected == "invalid"
                traps += expected == "trap"
            print(f"Matched 124 live cases ({rejected} invalid, traps={traps}, {124 - rejected - traps} returns)")


if __name__ == "__main__":
    main()
