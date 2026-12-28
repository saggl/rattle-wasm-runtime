# SPDX-License-Identifier: Apache-2.0
"""Read the literal bytes shared by the ELF checks and processor proofs."""

import re


def lean_bytes(source, name):
    literal = source.split(f"def {name} : List Nat :=", 1)[1].split("]", 1)[0].strip()
    if not re.fullmatch(r"\[0x[0-9a-f]{2}(?:,\s+0x[0-9a-f]{2})*", literal):
        raise SystemExit(f"Expected {name} as a literal list of bytes")
    return bytes(int(byte, 16) for byte in literal[1:].split(","))
