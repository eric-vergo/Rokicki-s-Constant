# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex
"""Pin and build just the Subspace Theorem imports for check-mixed-native.sh."""

import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / ".lake/scratch/tau437"
SOURCE = BASE / "source"
MATH = BASE / "mathlib"
BUILD = BASE / "build"
BIN = Path(os.environ["LEAN_SYSROOT"]) / "bin"
PREPARE = sys.argv[1:] == ["--prepare"]
THEOREM = "TauCeti.NumberTheory.DiophantineApproximation.Subspace.Theorem"
IMPORT = re.compile(r"^(?:(?:public|meta|private|all) )*import (?:all )?([.\w]+)", re.M)


def git(path, *args, data=None):
    return subprocess.check_output(["git", *args], cwd=path, input=data, text=True).strip()


def module(name):
    if not re.fullmatch(r"\w+(?:\.\w+)*", name):
        raise ValueError(name)
    return name.replace(".", "/") + ".lean"


def checkout(path, url, rev, sparse=False):
    if path.resolve() != path:
        raise ValueError(f"Unexpected symlink at {path}")
    if PREPARE and (not path.exists() or not any(path.iterdir())):
        path.mkdir(parents=True, exist_ok=True)
        git(path, "init", "-q")
        git(path, "remote", "add", "origin", url)
        filters = ["--filter=blob:none"] if sparse else []
        git(path, "fetch", "--depth=1", "--no-tags", *filters, "origin", rev)
        if git(path, "rev-parse", "FETCH_HEAD") != rev:
            raise ValueError(f"Unexpected fetch at {path}")
        if sparse:
            git(path, "sparse-checkout", "init", "--no-cone")
            git(path, "sparse-checkout", "set", "--no-cone", "--stdin",
                data="/LICENSE\n/lean-toolchain\n/lakefile.toml\n/lake-manifest.json\n/"
                     + module(THEOREM) + "\n")
        git(path, "checkout", "-q", "--detach", rev)
    if not path.is_dir():
        raise SystemExit("Run bash research/check-mixed-native.sh --prepare first.")
    if path.resolve() != path or git(path, "rev-parse", "HEAD") != rev:
        raise ValueError(f"Unexpected path or revision at {path}")
    if git(path, "status", "--porcelain", "--untracked-files=no"):
        raise ValueError(f"Tracked source changes at {path}")
    print(path.name, rev, flush=True)


def dependencies():
    checkout(SOURCE, "https://github.com/TauCetiProject/TauCeti.git", os.environ["TAUSHA"], True)
    packages = json.loads((SOURCE / "lake-manifest.json").read_text())["packages"]
    paths = []
    for p in packages:
        name = p["name"]
        if not re.fullmatch(r"\w+", name) or not p["url"].startswith("https://github.com/"):
            raise ValueError(name)
        path = MATH if name == "mathlib" else MATH / ".lake/packages" / name
        if name == "mathlib" and p["rev"] != os.environ["MATHSHA"]:
            raise ValueError("Mismatched Mathlib pin")
        checkout(path, p["url"], p["rev"])
        paths.append(path / ".lake/build/lib/lean")
    return ":".join(map(str, paths[::-1] + [BIN.parent / "lib/lean"]))


def closure():
    pending = {THEOREM, "research.external.DyadicRepeat", "research.external.BlockSum",
               "research.external.MixedShiftSize", "research.external.CarryBlock",
               "research.CarryTile", "research.RidoutBoundary"}
    graph, math = {}, set()
    while pending:
        missing = [module(m) for m in pending if m.startswith("TauCeti.")
                   and not (SOURCE / module(m)).exists()]
        if missing:
            if not PREPARE:
                raise FileNotFoundError(missing[0])
            git(SOURCE, "sparse-checkout", "add", "--stdin",
                data="".join("/" + m + "\n" for m in sorted(missing)))
        batch, pending = pending, set()
        for m in sorted(batch):
            directory = SOURCE if m.startswith("TauCeti.") else ROOT
            imports = IMPORT.findall((directory / module(m)).read_text())
            graph[m] = []
            for dep in imports:
                if dep.startswith("Mathlib."):
                    math.add(dep)
                elif dep.startswith(("TauCeti.", "RokickiConstant.", "research.")):
                    graph[m].append(dep)
                    if dep not in graph and dep not in batch:
                        pending.add(dep)
                else:
                    raise ValueError(f"Unrecognized import {dep} in {m}")
    order = [m for m in graphlib.TopologicalSorter(graph).static_order()
             if m.startswith("TauCeti.")]
    if len(order) != 895:
        raise ValueError(f"Unexpected external closure of size {len(order)}")
    # Check the raw imported source bytes even when the index has skip-worktree entries.
    tracked = {}
    for line in git(SOURCE, "ls-tree", "-r", "HEAD", "--", "TauCeti").splitlines():
        entry, path = line.split("\t", 1)
        tracked[path] = entry.split()[2]
    for m in order:
        path = module(m)
        content = (SOURCE / path).read_bytes()
        digest = hashlib.sha1(f"blob {len(content)}\0".encode() + content).hexdigest()
        if digest != tracked[path]:
            raise ValueError(f"Imported source differs from the pin: {path}")
    return order, math


def main():
    if Path.cwd() != BASE or Path(os.environ["HOME"]) != BASE / "home":
        raise SystemExit("Use bash research/check-mixed-native.sh")
    libpath = dependencies()
    order, math = closure()
    print(f"{len(order)} external sources, {len(math)} direct Mathlib imports", flush=True)
    if PREPARE:
        subprocess.run([BIN / "lake", "exe", "cache", "get", *sorted(math)], cwd=MATH, check=True)
    path = BASE / "libpath"
    if PREPARE:
        path.write_text(libpath + "\n")
    elif path.read_text().strip() != libpath:
        raise ValueError("Prepared library path differs from the pinned manifest")
    env = dict(os.environ, LEAN_PATH=str(BUILD) + ":" + libpath)
    for idx, m in enumerate(order, start=1):
        src = SOURCE / module(m)
        obj = (BUILD / module(m)).with_suffix(".olean")
        if obj.exists() and obj.stat().st_size and Path(str(obj) + ".private").is_file():
            continue
        if not PREPARE:
            raise FileNotFoundError(obj)
        obj.parent.mkdir(parents=True, exist_ok=True)
        print(f"{idx}/{len(order)} {m}", flush=True)
        subprocess.run([BIN / "lean", "-DwarningAsError=true", "-R", SOURCE, "-o", obj, src],
                       cwd=SOURCE, env=env, check=True)


if __name__ == "__main__":
    main()
