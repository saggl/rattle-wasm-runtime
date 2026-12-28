# SPDX-License-Identifier: Apache-2.0
"""Replay the reviewed Lean claims with two independent kernels."""

import json
from pathlib import Path
import subprocess


def replay(exporter, env, modules, theorems):
    work = Path(env["LEAN_PATH"])
    export = work / "claims.ndjson"
    with export.open("wb") as stream:
        subprocess.run([exporter, *modules, "--", *theorems], stdout=stream, env=env, check=True)

    # Export format 3.1 interns names by component. Check that the exporter
    # actually included every requested theorem before accepting either replay.
    names = {0: ""}
    missing = set(theorems)
    with export.open("rb") as stream:
        for line in stream:
            if not line.startswith((b'{"in":', b'{"thm":')):
                continue
            row = json.loads(line)
            if "in" in row:
                part = row.get("str") or row["num"]
                parent = names[part["pre"]]
                names[row["in"]] = (parent + "." if parent else "") + str(part.get("str", part.get("i")))
            else:
                missing.discard(names[row["thm"]["name"]])
    if missing:
        raise ValueError(f"Missing exported theorems: {sorted(missing)}")
    print(f"Exported all {len(theorems)} Lean theorems", flush=True)

    config = work / "nanoda.json"
    config.write_text(json.dumps({
        "export_file_path": str(export), "use_stdin": False, "num_threads": 1,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": True, "nat_extension": True, "string_extension": True,
        "print_axioms": False, "print_success_message": True,
    }))
    subprocess.run(["con-leche", "--verified", "--jobs=2", export], check=True)
    subprocess.run(["nanoda_bin", config], check=True)
