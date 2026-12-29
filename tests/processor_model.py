# SPDX-License-Identifier: Apache-2.0
"""Keep the pinned processor baseline separate from the reviewed processor extension."""

import hashlib
import io
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile


REV = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
PATCH = Path(__file__).with_name("processor.patch")


def baseline(model):
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=model, text=True).strip()
    if revision != REV:
        raise ValueError(f"Expected processor-model revision {REV}, got {revision}")
    status = subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=normal", "--", "."],
                                     cwd=model.parent, text=True)
    if status:
        raise ValueError(f"Processor note has local source changes:\n{status}")


def extension(model, cache):
    """Export the pinned tree, apply the patch, and verify any cached source byte-for-byte."""
    baseline(model)
    prefix = subprocess.check_output(["git", "rev-parse", "--show-prefix"], cwd=model, text=True).strip().rstrip("/")
    root = subprocess.check_output(["git", "rev-parse", "--show-toplevel"], cwd=model, text=True).strip()
    archive = subprocess.check_output(["git", "archive", f"{REV}:{prefix}"], cwd=root)
    digest = hashlib.sha256(REV.encode() + PATCH.read_bytes()).hexdigest()
    destination = cache.resolve() / digest
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp)
        with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
            tar.extractall(source, filter="data")
        subprocess.run(["git", "apply", "--check", str(PATCH)], cwd=source, check=True)
        subprocess.run(["git", "apply", str(PATCH)], cwd=source, check=True)
        if not destination.exists():
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copytree(source, destination)
        expected = {p.relative_to(source): p.read_bytes() for p in source.rglob("*") if p.is_file()}
        actual = {}
        for path in destination.rglob("*"):
            relative = path.relative_to(destination)
            if relative.parts[0] == ".lake":
                continue
            if path.is_symlink():
                raise ValueError(f"Unexpected source symlink: {path}")
            if path.is_file() and (relative != Path("lake-manifest.json") or relative in expected):
                actual[relative] = path.read_bytes()
        if destination.is_symlink() or actual != expected:
            raise ValueError(f"Extended processor source differs from the pinned tree plus patch: {destination}")
    print(f"Verified processor extension source: {digest}", flush=True)
    return destination
