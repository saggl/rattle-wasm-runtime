# SPDX-License-Identifier: Apache-2.0
"""Check instruction and function typing against a fresh build of WasmCert-Coq v1.0."""

from pathlib import Path
import subprocess
import tempfile

from wasmcert import REV, SHA256, function_examples, proof_table, signatures, source


def stack_proof():
    # Coq checks the explicit rows by conversion without parsing pretty-printed terms.
    numeric = "; ".join(map(str, signatures()))
    memory = "; ".join(map(str, proof_table("memory_rows")))
    return Path(__file__).with_name("StackTyping.v").read_text() + f"""
Example shared_numeric :
  List.map constant_effect constants ++ List.map effect instructions = [:: {numeric}].
Proof. vm_compute. reflexivity. Qed.

Example shared_memory : List.map memory_row accesses = [:: {memory}].
Proof. vm_compute. reflexivity. Qed.
"""


def function_proof():
    cases = function_examples()
    expressions = ";\n    ".join(
        "[:: " + "; ".join(f"x{b:02x}" for b in code) + "]" for _, code in cases
    )
    expected = "; ".join("Some true" if valid else "Some false" for valid, _ in cases)
    return Path(__file__).with_name("FunctionTyping.v").read_text() + f"""
Example shared_functions :
  List.map example [:: {expressions}] = [:: {expected}].
Proof. vm_compute. reflexivity. Qed.
"""


def prove(work):
    # Load only regular .v files from the required theory directories.
    theories = {
        f"WasmCert-Rocq-{REV}/theories": "Wasm",
        "parseque-0.2.1/src": "parseque",
        "CompCert-3.12/lib": "compcert.lib",
        "CompCert-3.12/common": "compcert.common",
        "CompCert-3.12/x86_64": "compcert.x86_64",
    }
    paths = ["-Q", "proof", "Proof"]
    for folder, name in theories.items():
        (work / folder).mkdir(parents=True)
        paths.extend(["-Q" if name == "parseque" else "-R", folder, name])

    files = []
    for repo, rev, digest in [
        ("WasmCert/WasmCert-Rocq", REV, SHA256),
        ("coq-community/parseque", "v0.2.1",
         "9ab8866df3c119bc9e638948c4c788fbf4c916aeb2f20a7248b402052b59c9d4"),
        ("AbsInt/CompCert", "v3.12",
         "ebd1d1f281995ed874736b20f178361120fe1df59dda9bf4be431fab864cf7d4"),
    ]:
        with source(repo, rev, digest) as archive:
            for member in archive:
                path = Path(member.name)
                if not member.isfile() or path.suffix != ".v" or str(path.parent) not in theories:
                    continue
                (work / path).write_bytes(archive.extractfile(member).read())
                # Optional interpreter and processor builtins use unrelated libraries.
                if not path.name.endswith("_itree.v") and path.name != "Builtins.v":
                    files.append(str(path))

    (work / "proof").mkdir()
    proofs = {"StackTyping": stack_proof(), "FunctionTyping": function_proof()}
    for name, text in proofs.items():
        path = f"proof/{name}.v"
        (work / path).write_text(text)
        files.append(path)
    subprocess.run(["coq_makefile", "-docroot", "Wasm", *paths, *files,
                    "-arg", "-w", "-arg", "-notation-overridden,-abstract-large-number",
                    "-o", "Makefile"], cwd=work, check=True)
    subprocess.run(["make", "-j2", *[f"proof/{p}.vo" for p in proofs]], cwd=work, check=True)
    subprocess.run(["coqchk", "-silent", *paths, *[f"Proof.{p}" for p in proofs]], cwd=work, check=True)
    print("Checked 159 non-control and 11 control instruction typing rules and whole-function typing")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        prove(Path(tmp))
