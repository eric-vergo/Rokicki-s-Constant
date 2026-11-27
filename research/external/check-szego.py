#!/usr/bin/env python3
"""Check the natural boundary of the original generating function on the project's Lean pins.

Run from the research checkout after lake build. Only the twelve pinned upstream source files
are fetched, into the ignored build directory. No upstream sources are modified.
"""
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

import hashlib
import os
from pathlib import Path
import subprocess
import urllib.request

REVISION = "fe21c6e1d73fe7cc27072bdd764d0242c99fb727"
BASE = f"https://raw.githubusercontent.com/WolframInstitute/Rule30PrizeKit/{REVISION}"
MODULES = (
    ("Rule30Equivalents.SzegoPolynomial", "868fdd979d6ffc45d1d50fef6103d1dbc8f85a3a3d4303095321721e27461555"),
    ("Rule30Equivalents.SzegoContour", "d5d0f358bba907ea4a9dbf5e98913a1afdbfede2ef77fc02126b051a418d63d6"),
    ("Ruliology.CellularAutomata.Rule30Jen", "0700944834df40a026191a7fe4c1ab22114c6509a319afc1d71877e30a22c6bc"),
    ("Ruliology.CellularAutomata.Rule30Prize", "9d6bc9deff317ec056d9d321c1fb0373fdaba808d91112da3c7870e7562f283c"),
    ("Rule30Equivalents.Basic", "e17c0cc81fbeeb2a6e3ded6435a86ffb279da4bf48446c5d658492e196b595e3"),
    ("Rule30Equivalents.ShiftOrbit", "c6f4bc52323c83df867d8628739c2643344332e5bcc76fbb4e91036e157fefd2"),
    ("Ruliology.CellularAutomata.Rule30MaskedJen", "44fe75c8865d6edd4a6cddeeec9430d32fed7e06e47803c35b267024192dbfb5"),
    ("Ruliology.CellularAutomata.Rule30StripCertificates", "9a359c0afc4151b62bcb7a05f240a56c37f3c93d3233bb1f0a0af4d54b72fb94"),
    ("Rule30Equivalents.WordsAutomata", "b65826036813b71d23b8c70f525bf80ef40060e660333dd3e69af0bf3703d31c"),
    ("Rule30Equivalents.ApproximateRecurrence", "d7fcf2a31c9c2f8a51680dd548301325348cd40c6b40bbbdea6c0b05040cc8ff"),
    ("Rule30Equivalents.NaturalBoundary", "7febf1b0727e0f2523a6c594ea7b223eb3892baa81e7c71349949453d8aab6e2"),
    ("Rule30Equivalents.Szego", "d46551abc8b4f3361e0908bbae7f857cccf5f829c5b7349e838296c49aa463bb"),
)


def main():
    project = Path(__file__).resolve().parents[2]
    scratch = project / ".lake" / "szego-check"
    source = scratch / "source"
    outputs = scratch / "oleans"
    lean = subprocess.check_output(["lake", "env", "which", "lean"], cwd=project, text=True).strip()
    paths = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True
    ).strip().split(os.pathsep)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(outputs), *(str(project / p) for p in paths)]))
    for module, digest in MODULES:
        rel = Path(*module.split(".")).with_suffix(".lean")
        path = source / rel
        if path.is_file():
            data = path.read_bytes()
        else:
            folder = "equivalents" if module.startswith("Rule30Equivalents.") else "lean"
            with urllib.request.urlopen(f"{BASE}/{folder}/{rel.as_posix()}", timeout=60) as response:
                data = response.read()
        if hashlib.sha256(data).hexdigest() != digest:
            raise SystemExit(f"Source digest mismatch for {module}")
        if not path.is_file():
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        dest = (outputs / rel).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run([lean, "-o", dest, rel], cwd=source, env=env, check=True)
    subprocess.run([lean, "research/external/Szego.lean"], cwd=project, env=env, check=True)


if __name__ == "__main__":
    main()
