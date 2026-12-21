# SPDX-License-Identifier: Apache-2.0
"""Compare the proved executable with WasmCert's Core 1.0 examples and optional live interpreter."""

import argparse
import hashlib
import io
from pathlib import Path
import re
import struct
import subprocess
import tarfile
import tempfile
import urllib.request


REV = "1fda06ea0d52caae1ece83af109b48a9838b3869"
SHA256 = "8295e054ab54879001731ba9223adf9965b22a090b013ac5539a88a705eba595"


def fixtures():
    url = f"https://codeload.github.com/WasmCert/WasmCert-Rocq/tar.gz/{REV}"
    with urllib.request.urlopen(url, timeout=60) as response:
        data = response.read()
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise SystemExit("Unexpected WasmCert source archive digest")
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        for member in archive:
            if member.name.endswith(".md") and "/tests/" in member.name:
                doc = archive.extractfile(member).read().decode()
                for name, export, result in re.findall(
                    r"^\$ wasm_coq_interpreter (\w+\.wasm) -r (\w+).*\n([^\n]*)", doc, re.M
                ):
                    binary = archive.extractfile(f"WasmCert-Rocq-{REV}/tests/{name}").read()
                    yield name, export, result, binary


def value(text):
    if not text:
        return None
    kind, number = text.split()
    if kind == "i32.const":
        return int(number) % (1 << 32)
    if kind == "f32.const":
        # v1.0 prints raw bits. Newer versions print a hexadecimal float.
        if "p" in number:
            return int.from_bytes(struct.pack("<f", float.fromhex(number)), "little")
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


def compare(runtime, binary, label, export, expected, argument=None):
    check = subprocess.run([runtime, "--validate"], input=binary, capture_output=True, timeout=10)
    if (check.returncode, check.stdout, check.stderr) != (int(expected == "invalid"), b"", b""):
        raise SystemExit(f"{label}: unexpected validation for {expected!r}: {check!r}")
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("runtime", type=Path)
    parser.add_argument("--reference", type=Path)
    args = parser.parse_args()
    args.runtime = args.runtime.resolve()
    if args.reference:
        args.reference = args.reference.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "case.wasm"
        seen = set()
        add = b""
        for name, export, result, binary in fixtures():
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
