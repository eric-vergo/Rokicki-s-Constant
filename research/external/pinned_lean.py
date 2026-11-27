"""Compile digest-checked original Rule30PrizeKit modules into the local build tree."""
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

import hashlib
from pathlib import Path
import subprocess
import urllib.request


def compile_modules(lean, env, source, output, revision, modules):
    base = f"https://raw.githubusercontent.com/WolframInstitute/Rule30PrizeKit/{revision}"
    for module, digest in modules:
        rel = Path(*module.split(".")).with_suffix(".lean")
        path = source / rel
        if path.is_file():
            data = path.read_bytes()
        else:
            folder = "equivalents" if module.startswith("Rule30Equivalents.") else "lean"
            with urllib.request.urlopen(f"{base}/{folder}/{rel.as_posix()}", timeout=60) as response:
                data = response.read(1_500_001)
        if len(data) > 1_500_000 or hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f"Source digest mismatch or oversized source for {module}")
        if not path.is_file():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        dest = (output / rel).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([lean, "-o", dest, rel], cwd=source, env=env, check=True)
