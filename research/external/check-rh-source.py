"""Compare pinned RH sources, with no Lean elaboration or execution of upstream code."""
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
URL = "https://github.com/openai/math.git"
PIN = "0a7d702ba75db81ba09de7600adeefcd637588c1"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
CHALLENGE = "lean/ComparatorChallenges/ExtendedRiemannHypothesis"
ERH = "lean/OAI/NumberTheory/ExtendedRiemannHypothesis/"
MAIN = ERH + "Main.lean"
SOLUTION = ERH + "FormalConjectures.lean"
IMPORT = re.compile(r"^(?:(?:public|private|meta) +)*import +(?:all +)?([\w.]+)$", re.M)


def check(ok, label):
    if not ok:
        raise SystemExit(f"Source check failed: {label}")


def git(repo, *args, data=None):
    # Do not follow replacements, invoke user hooks, or fetch missing objects implicitly.
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1",
               GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0")
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-c", "core.hooksPath=/dev/null",
         "-c", "gc.auto=0", *args], cwd=repo, input=data, env=env)


def read(repo, files, fetch):
    # In a disposable bare repository, fetch only the specified Git objects in batches.
    paths = sorted(files)
    if fetch:
        entries = git(repo, "ls-tree", "-r", PIN, "--", *paths).splitlines()
        ids = {entry.split()[2] for entry in entries}
        check(len(entries) == len(paths), "missing file in tree")
        git(repo, "fetch", "--no-auto-maintenance", "--no-write-fetch-head", "--no-tags",
            "--quiet", "--stdin", URL, data=b"".join(i + b"\n" for i in sorted(ids)))
    requests = "".join(f"{PIN}:{name}\n" for name in paths).encode()
    blobs = git(repo, "cat-file", "--batch", data=requests)
    result = {}
    pos = 0
    for name in paths:
        end = blobs.index(b"\n", pos)
        fields = blobs[pos:end].split()
        check(len(fields) == 3 and fields[1] == b"blob", name)
        pos = end + 1 + int(fields[2])
        result[name] = blobs[end+1:pos]
        pos += 1
    check(pos == len(blobs), "batch length")
    return result


def receipt(files, expected, label):
    lines = "".join(f"{hashlib.sha256(files[f]).hexdigest()}  {f}\n" for f in sorted(files))
    digest = hashlib.sha256(lines.encode()).hexdigest()
    check(digest == expected, label)
    print(f"{label} ({len(files)} files) {digest}")


def audit(repo, fetch=False):
    meta = read(repo, ["LICENSE", "lean/LICENSE", "lean/lean-toolchain", "lean/lakefile.lean",
                       "lean/lake-manifest.json", "lean/formalization.yaml",
                       CHALLENGE + ".lean", CHALLENGE + ".json"], fetch)
    receipt(meta, "8817dd6ec72eff2ad5a29653b211c3d353324eb9e20da10c1957a3ce83ec7391", "Release")
    check(meta["LICENSE"] == meta["lean/LICENSE"], "licence files")
    check(meta["lean/lean-toolchain"].strip() == b"leanprover/lean4:v4.34.1", "Lean")
    packages = json.loads(meta["lean/lake-manifest.json"])["packages"]
    check([p["rev"] for p in packages if p["name"] == "mathlib"] == [MATHLIB], "Mathlib")
    config = json.loads(meta[CHALLENGE + ".json"])
    check(config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"],
          "permitted axioms")

    # Read every literal OAI import reachable from the solution, including import all.
    # Stop at the Lean/Mathlib boundary. This is a module graph, not proof dependencies.
    sources, edges, external = {}, {}, set()
    pending = {SOLUTION}
    while pending:
        block = read(repo, pending, fetch)
        sources.update(block)
        pending = set()
        for name, blob in block.items():
            imports = set(IMPORT.findall(blob.decode()))
            edges[name] = {"lean/" + mod.replace(".", "/") + ".lean"
                           for mod in imports if mod.startswith("OAI.")}
            pending.update(edges[name] - sources.keys())
            external.update(m for m in imports if not m.startswith("OAI."))
    receipt(sources, "ff1ed87e45a584e909871a257b00c7406ad25cdb2b4552cf6807c9e19850e712",
            "Solution import closure")
    reached, todo = set(), {MAIN}
    while todo:
        name = todo.pop()
        reached.add(name)
        todo.update(edges[name] - reached)
    check(reached == sources.keys() - {SOLUTION}, "Main closure")
    check({m.split(".")[0] for m in external} == {"Lean", "Mathlib"}, "external roots")
    print(f"Main reaches {len(reached)} OAI files. Solution closure has "
          f"{sum(map(len, edges.values()))} local edges and {len(external)} external names.")

    # Compare exact spans, allowing only the explicit root qualifier on the RH type.
    challenge = meta[CHALLENGE + ".lean"].decode().splitlines()
    main = sources[MAIN].decode().splitlines()
    solution = sources[SOLUTION].decode().splitlines()
    check(challenge[57].removesuffix(" by") == main[23].replace("_root_.", ""), "RH type")
    check(challenge[72:76] == solution[45:49], "trivial zeros")
    check(challenge[80:84] == solution[178:182], "primitive GRH type")
    print("RH and primitive GRH headers and trivial-zero definitions match.")
    local = ["research/" + name + ".lean" for name in (
        "RHThresholdTargets", "RHThreshold", "RootAPTransfer", "RootDiscrepancyTargets",
        "RootGridGrowthTargets", "RootGridGrowth")]
    receipt({f: (ROOT / f).read_bytes() for f in local},
            "0e60281d7312d5a759c3616445be2bbcd56382dd430a93b7e6e753745b72286b", "Local transfers")
    print("Source only. No comparator, kernel, or transfer from zero locations was checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--repo", type=Path, help="local openai/math Git repository, read only")
    inputs.add_argument("--fetch", action="store_true", help="read pinned GitHub objects privately")
    args = parser.parse_args()
    if args.fetch:
        (ROOT / ".lake").mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=ROOT / ".lake", prefix="rh-source-") as tmp:
            git(tmp, "init", "--bare", "--quiet", "--template=")
            git(tmp, "fetch", "--no-auto-maintenance", "--no-tags", "--quiet",
                "--depth=1", "--filter=blob:none", URL, PIN)
            audit(tmp, fetch=True)
    else:
        audit(args.repo)
