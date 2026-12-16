#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# Build the project and its Verso blueprint site for GitHub Pages
# (used by .github/workflows/blueprint.yml). Run from the repository root; the site is
# written to _out/site/html-multi/. Any failed step fails the script.

set -euo pipefail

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

# Refuse to mix a publication with files from an existing preview.
site=_out/site/html-multi
if [[ -e $site || -L $site ]]; then
  echo "Publication requires a fresh checkout without $site" >&2
  exit 1
fi

# The development, both solutions and both challenges.
"$lake" build
"$lake" build ComparatorChallenge RokickiConstantPNT PrimeSeriesChallenge PrimeSeriesSolution

# The layout of the Comparator challenges (Comparator/<Name>/), checked from the files alone.
"$lake" exe vbp comparator-check

verifier=.lake/packages/VersoBlueprint/scripts/check_replay_evidence.py
if [[ ! -f $verifier ]]; then
  echo "Publication requires a Verso Blueprint revision with replay evidence" >&2
  exit 1
fi

# Ask both checkers to replay the eligible named declarations and their dependencies.
# Keep the expected build identity and the trusted process log outside the site.
work=$(mktemp -d "${TMPDIR:-/tmp}/publication.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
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

mkdir -p _out/site
mv "$work/site/html-multi" "$site"

# The consistency check of the generated site prints a JSON report with "ok": true or false.
report=$("$lake" exe vbp check | tail -n 1)
echo "$report"
case "$report" in
  *'"ok":true'*) ;;
  *) echo "vbp check reported problems" >&2; exit 1 ;;
esac

test -f _out/site/html-multi/index.html
test -f _out/site/html-multi/-verso-data/blueprint-manifest.json
test -f _out/site/html-multi/-verso-data/blueprint-html-cache.json

# Keep the visible badge checks alongside verification of the exact published comparisons.
grep -Eq 'class="[^"]*bp_stats_verdict_proved' _out/site/html-multi/Project-Stats/index.html
grep -Eq 'class="[^"]*bp_stats_replay_accepted' _out/site/html-multi/Project-Stats/index.html

python3 -I -B "$verifier" "$site" --project "$PWD" --build "$build" --sha256 "$digest" \
  --lean-version "$version" --con-leche "$leche" --con-ron "$ron" \
  --expect RhoIrrational Comparator.RhoIrrational.Challenge Comparator.RhoIrrational.Solution \
    rho_irrational \
  --expect PrimeSeries Comparator.PrimeSeries.Challenge Comparator.PrimeSeries.Solution \
    RokickiConstant.PNT.irrational_prime_series
