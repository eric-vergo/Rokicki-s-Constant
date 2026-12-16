#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
"""Stand in for Lake in an isolated publication test. Never run Lean or compute examples."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys


def digest(data):
    """Hash the synthetic bytes in the same format as the generator."""
    return hashlib.sha256(data).hexdigest()


def write(path, data):
    """Write one synthetic file and return its digest."""
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    return digest(data)


def fixture(site, build, fault):
    """Produce a two-challenge receipt with one optional change before authentication."""
    pages = []
    inputs = []
    rows = []
    checkers = []
    key = digest(b"export")
    for name in ("con-leche", "con-ron"):
        sha = digest(Path(__file__).with_name(name).read_bytes())
        checkers.append(dict(name=name, version="4.36.0", sha256=sha, answer="accepted",
                             declarations=10, exportKey=key))
    for name, theorem in (("RhoIrrational", "rho_irrational"),
                          ("PrimeSeries", "RokickiConstant.PNT.irrational_prime_series")):
        folder = Path("Comparator") / name
        inputs.append(dict(name=name, challenge=write(folder / "Challenge.lean", b"challenge"),
                           solution=write(folder / "Solution.lean", b"solution"),
                           config=write(folder / "comparator.json", b"{}")))
        challenge = f"Comparator.{name}.Challenge"
        solution = f"Comparator.{name}.Solution"
        tag = digest("\n".join((name, challenge, solution, theorem)).encode())
        rows.append(dict(challenge=name, challengeModule=challenge, solutionModule=solution,
                         theorem=theorem, verdict="proved", solution="same", conditionsMet=True,
                         sorryFree=True, axiomsPermitted=True, axiomsNotAllowed=[], axioms=[],
                         permittedAxioms=["propext", "Classical.choice", "Quot.sound"],
                         headline="Project-Stats/#bp-headline-" + tag,
                         index="Comparator/#bp-result-" + tag,
                         target=f"{folder}/#bp-result-{tag}", href=f"{folder}/#challenge-file"))
    for page in ("Project-Stats/", "Comparator/", "Comparator/RhoIrrational/", "Comparator/PrimeSeries/"):
        html = b'<span class="bp_stats_verdict_proved"></span><span class="bp_stats_replay_accepted"></span>'
        pages.append(dict(path=page, sha256=write(site / page / "index.html", html)))
    data = dict(schema=1, build=build, reproducible=False, recorded=False, sources="as-built",
                outcome="accepted", exportBytes=1, records=10, constants=10, exportKey=key,
                checkers=checkers, declarations=[row["theorem"] for row in rows],
                inputs=inputs, comparisons=rows, pages=pages)
    if fault == "stale":
        data["build"] = "0" * 32
    elif fault == "reused":
        data["recorded"] = True
    elif fault in ("leche", "ron"):
        checkers.pop(int(fault == "ron"))
    elif fault == "program":
        checkers[0]["sha256"] = digest(b"other program")
    elif fault == "version":
        checkers[0]["version"] = "4.35.0"
    elif fault == "swapped":
        rows[0]["theorem"], rows[1]["theorem"] = rows[1]["theorem"], rows[0]["theorem"]
    elif fault == "unrelated":
        rows.pop()
        rows[0]["theorem"] = "other"
    elif fault in ("missingRho", "missingPrime"):
        rows.pop(int(fault == "missingPrime"))
    elif fault in ("duplicateRho", "duplicatePrime"):
        rows[:] = [rows[int(fault == "duplicatePrime")]] * 2
    elif fault == "unproved":
        rows[1]["verdict"] = "unknown"
    elif fault == "axiom":
        rows[0]["permittedAxioms"].append("sorryAx")
    elif fault == "link":
        rows[1]["href"] = rows[0]["href"]
    elif fault == "index":
        write(site / "Comparator/index.html", html + b"changed")
    elif fault == "page":
        write(site / "Project-Stats/index.html", html + b"changed")
    elif fault == "source":
        write(folder / "Solution.lean", b"changed")
    return json.dumps(data).encode()


def replace_directory(directory):
    """Put unrelated data beside identical contents at the same path."""
    original = directory.rename(directory.with_name(directory.name + "-original"))
    shutil.copytree(original, directory)
    write(directory / "other", b"preserve")
    Path("replacement").write_text(str(directory))


def main(args, fault):
    """Emulate the publication commands and print the generator's digest on stderr."""
    if args[0] == "build" or args == ["exe", "vbp", "comparator-check"]:
        return
    if args[:3] == ["exe", "vbp", "check"]:
        assert args[3] == "--site" and len(args) == 5
        site = Path(args[4])
        destination = Path.cwd() / "_out/site/html-multi"
        assert site.parent.parent == destination.parent
        assert (site / "index.html").is_file()
        if fault == "stageChange":
            write(site / "replay-evidence.json", b"{}")
        if fault == "redirectCheck":
            destination.parent.rename("_out/saved")
            destination.parent.symlink_to(Path.cwd().parent / f"{fault}-sibling")
        assert not destination.exists()
        if fault == "preview":
            write(destination / "index.html", b"preview")
        if fault == "emptyPreview":
            destination.mkdir()
        if fault == "changedDirectory":
            # Keep the receipt and every page identical in a different directory.
            original = site.rename(site.with_name("original"))
            shutil.copytree(original, site)
        if fault == "replaceStage":
            replace_directory(site.parent)
        if fault == "layoutError":
            print('{"ok":false,"errors":["Comparator layout: missing challenge"]}')
            sys.exit(1)
        # Simulate inconsistent process status or malformed output separately.
        reports = {
            "nonfinite": '{"ok":true,"errors":[],"manifestEntries":NaN}',
            "badCheck": '{"ok":false,"errors":["layout"]}',
            "nested": '{"ok":false,"errors":[],"detail":{"ok":true}}',
            "duplicateKey": '{"ok":false,"ok":true,"errors":[]}',
            "nonBoolean": '{"ok":1,"errors":[]}',
            "contradiction": '{"ok":true,"errors":["layout"]}',
            "multiple": '{"ok":false}\n{"ok":true,"errors":[]}',
            "truncated": '{"ok":true',
        }
        print(reports.get(fault, '{"apiStability":"unstable","ok":true,"errors":[]}'))
        if fault == "checkFailure":
            sys.exit("fixture check failure")
        return
    assert args[:3] == ["exe", "vbp", "build"]
    assert os.environ["VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD"] == ""
    build = os.environ["VERSO_BLUEPRINT_EVIDENCE_BUILD"]
    assert re.fullmatch("[a-f0-9]{32,64}", build)
    Path("id").write_text(build)
    assert args[3] == "--output" and len(args) == 5
    out = Path(args[4])
    assert out.is_absolute() and not list(out.iterdir())
    site = out / "html-multi"
    assert out.resolve() == out and Path.cwd() not in out.parents
    if fault == "replaceWork":
        replace_directory(out.parent)
        sys.exit("fixture work failure")
    if fault == "redirectBuild":
        Path("_out").symlink_to(Path.cwd().parent / f"{fault}-sibling")
    write(site / "index.html", b"")
    for name in ("manifest", "html-cache"):
        write(site / "-verso-data" / f"blueprint-{name}.json", b"{}")
    receipt = fixture(site, build, fault)
    if fault != "noReceipt":
        write(site / "replay-evidence.json", receipt)
    sha = digest(receipt) if fault != "digest" else "0" * 64
    if fault != "absent":
        print("Replay evidence SHA-256:", sha, file=sys.stderr)
    if fault in ("duplicate", "conflicting", "malformed"):
        extra = {"duplicate": sha, "conflicting": "1" * 64, "malformed": "bad"}
        print("Replay evidence SHA-256:", extra[fault], file=sys.stderr)
    if fault == "buildFailure":
        sys.exit("fixture build failure")


if __name__ == "__main__":
    main(sys.argv[1:], os.environ["CASE"])
