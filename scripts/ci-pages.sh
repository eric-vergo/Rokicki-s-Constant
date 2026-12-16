#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# Build the project and its Verso blueprint site for GitHub Pages
# (used by .github/workflows/blueprint.yml). Run from the repository root; the site is
# written to _out/site/html-multi/. Any failed step fails the script.

set -euo pipefail

# Check both components before creating, staging or promoting output.
check_parents() {
  if [[ -L _out || -L _out/site ]]; then
    echo "Publication requires real directories at _out and _out/site" >&2
    exit 1
  fi
}

check_parents
# Refuse to mix a publication with files from an existing preview.
destination=_out/site/html-multi
if [[ -e $destination || -L $destination ]]; then
  echo "Publication requires a fresh checkout without $destination" >&2
  exit 1
fi

# Keep the generator output outside the physical source tree.
project=$(pwd -P)
temporary=$(CDPATH= cd -P -- "${TMPDIR:-/tmp}" && pwd -P)
python3 -I -B - "$temporary" <<'PYTHON'
from pathlib import Path
import sys

temporary = Path(sys.argv[1]).resolve(strict=True)
project = Path.cwd()
if any(project.samefile(directory) for directory in (temporary, *temporary.parents)):
    sys.exit("Publication requires TMPDIR outside the project")
PYTHON

# Use the same installation selected by the workflow, independently of the site.
version=4.36.0
test "$(cat lean-toolchain)" = "leanprover/lean4:v$version"
bin=${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v$version/bin
lake=$bin/lake
actual=$("$bin/lean" --version)
[[ $actual == "Lean (version $version,"* ]] || { echo "Unexpected Lean version" >&2; exit 1; }

# Compute the expected program identities before the build.
checker_digest() {
  shasum -a 256 < "$bin/$1" | awk '{print $1}'
}
leche=$(checker_digest con-leche)
ron=$(checker_digest con-ron)

# The development, both solutions and both challenges.
"$lake" build
"$lake" build ComparatorChallenge RokickiConstantPNT PrimeSeriesChallenge PrimeSeriesSolution

# The layout of the Comparator challenges (Comparator/<Name>/), checked from the files alone.
"$lake" exe vbp comparator-check

tools=$project/.lake/packages/VersoBlueprint/scripts
verifier=$tools/check_replay_evidence.py
promoter=$tools/promote_site.py
if [[ ! -f $verifier ]]; then
  echo "Publication requires a Verso Blueprint revision with replay evidence" >&2
  exit 1
fi
if [[ ! -f $promoter ]]; then
  echo "Publication requires a Verso Blueprint revision with exclusive site promotion" >&2
  exit 1
fi

# Ask both checkers to replay the eligible named declarations and their dependencies.
# Keep the expected build identity and the trusted process log outside the site.
# Record a private directory's identity, or remove it only if that identity still matches.
private_directory() {
  python3 -I -B - "$@" <<'PYTHON'
import os
import shutil
import stat
import sys

path, *expected = sys.argv[1:]
try:
    info = os.lstat(path)
except FileNotFoundError:
    if expected:
        sys.exit(f"Skipping cleanup of missing directory: {path}")
    raise
identity = f"{info.st_dev}:{info.st_ino}"
if not stat.S_ISDIR(info.st_mode) or (expected and expected != [identity]):
    sys.exit(f"Skipping cleanup of changed directory: {path}")
if expected:
    shutil.rmtree(path)
else:
    print(identity)
PYTHON
}

# Check each private directory independently, even if the other one has changed.
cleanup() {
  local status=$?
  private_directory "$work" "$work_id" || status=1
  if [[ -n $stage ]]; then
    if [[ -L _out || -L _out/site ]]; then
      echo "Skipping cleanup of redirected stage: $stage" >&2
      status=1
    else
      private_directory "$stage" "$stage_id" || status=1
    fi
  fi
  exit "$status"
}
stage=
stage_id=
work=$(mktemp -d "$temporary/publication.XXXXXXXX")
work_id=$(private_directory "$work")
trap cleanup EXIT
mkdir "$work/site"
build=$(python3 -I -B -c 'import secrets; print(secrets.token_hex(32))')
echo "Publication build $build for Lean $version (con-leche $leche, con-ron $ron)"
VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD='' VERSO_BLUEPRINT_EVIDENCE_BUILD="$build" \
  "$lake" exe vbp build --output "$work/site" 2>&1 | tee "$work/generator.log"
digest=$(awk '/^Replay evidence SHA-256/ {
  count++
  if ($0 == "Replay evidence SHA-256: " $4) print $4
}
END { if (count != 1) exit 1 }' "$work/generator.log") && \
  [[ $digest =~ ^[a-f0-9]{64}$ ]] || {
    echo "Expected one replay evidence digest from the generator" >&2
    exit 1
  }

# Transfer across filesystems, if necessary, before checking the exact tree for upload.
generated=$work/site/html-multi
test -d "$generated"
test ! -L "$generated"
check_parents
mkdir -p _out/site
stage=$(mktemp -d "$project/_out/site/.publication.XXXXXXXX")
stage_id=$(private_directory "$stage")
site=$stage/html-multi
mv "$generated" "$site"
identity=$(python3 -I -B "$promoter" "$stage" "$project/$destination" --identify)
test -n "$identity"

# Require both a successful process and one unambiguous JSON report.
"$lake" exe vbp check --site "$site" | tee "$work/check.json"
python3 -I -B - "$work/check.json" <<'PYTHON'
import json
from pathlib import Path
import sys


def unique_fields(pairs):
    """Require each key in a report object to have one value."""
    fields = dict(pairs)
    if len(fields) != len(pairs):
        raise ValueError("duplicate report field")
    return fields


def invalid_number(token):
    """Reject nonfinite tokens outside JSON's number syntax."""
    raise ValueError(f"invalid number {token}")


try:
    text = Path(sys.argv[1]).read_text(encoding="utf-8")
    report = json.loads(text, object_pairs_hook=unique_fields, parse_constant=invalid_number)
except ValueError as err:
    sys.exit(f"Invalid vbp check report: {err}")
if not isinstance(report, dict) or report.get("ok") is not True or report.get("errors") != []:
    sys.exit("vbp check reported problems")
PYTHON

check_parents
test -f "$site"/index.html
test -f "$site"/-verso-data/blueprint-manifest.json
test -f "$site"/-verso-data/blueprint-html-cache.json

# Keep the visible badge checks alongside verification of the exact published comparisons.
grep -Eq 'class="[^"]*bp_stats_verdict_proved' "$site"/Project-Stats/index.html
grep -Eq 'class="[^"]*bp_stats_replay_accepted' "$site"/Project-Stats/index.html

python3 -I -B "$verifier" "$site" --project "$PWD" --build "$build" --sha256 "$digest" \
  --lean-version "$version" --con-leche "$leche" --con-ron "$ron" \
  --expect RhoIrrational Comparator.RhoIrrational.Challenge Comparator.RhoIrrational.Solution \
    rho_irrational \
  --expect PrimeSeries Comparator.PrimeSeries.Challenge Comparator.PrimeSeries.Solution \
    RokickiConstant.PNT.irrational_prime_series

# Require the directories identified before verification and exclude late previews atomically.
check_parents
python3 -I -B "$promoter" "$stage" "$project/$destination" --expect "$identity"
