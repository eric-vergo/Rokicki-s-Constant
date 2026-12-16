#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude (Anthropic), GPT-6.3 Astra (OpenAI)
# Build the project and its Verso blueprint site for GitHub Pages
# (used by .github/workflows/blueprint.yml). Run from the repository root; the site is
# written to _out/site/html-multi/. Any failed step fails the script.

set -euo pipefail

# The development, both solutions and both challenges.
lake build
lake build ComparatorChallenge RokickiConstantPNT PrimeSeriesChallenge PrimeSeriesSolution

# The layout of the Comparator challenges (Comparator/<Name>/), checked from the files alone.
lake exe vbp comparator-check

# Ask con-leche and con-ron to replay the eligible named declarations and their dependencies.
# An empty record path disables reading and writing earlier acceptances for this build.
VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD='' lake exe vbp build

# The consistency check of the generated site prints a JSON report with "ok": true or false.
report=$(lake exe vbp check | tail -n 1)
echo "$report"
case "$report" in
  *'"ok":true'*) ;;
  *) echo "vbp check reported problems" >&2; exit 1 ;;
esac

test -f _out/site/html-multi/index.html
test -f _out/site/html-multi/-verso-data/blueprint-manifest.json
test -f _out/site/html-multi/-verso-data/blueprint-html-cache.json

# Require at least one proved verdict and an accepted replay. These checks do not identify
# which of the two theorems has the proved verdict.
grep -Eq 'class="[^"]*bp_stats_verdict_proved' _out/site/html-multi/Project-Stats/index.html
grep -Eq 'class="[^"]*bp_stats_replay_accepted' _out/site/html-multi/Project-Stats/index.html
