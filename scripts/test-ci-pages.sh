#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
# Run the publication command with a synthetic toolchain and the dependency's real verifier.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd -P)
verifier=$root/.lake/packages/VersoBlueprint/scripts/check_replay_evidence.py
test -f "$verifier"
work=$(mktemp -d "${TMPDIR:-/tmp}/publication.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
export ELAN_HOME=$work/elan
bin=$ELAN_HOME/toolchains/leanprover--lean4---v4.36.0/bin
mkdir -p "$bin"
export PATH="$bin:$PATH"
printf 'first checker' > "$bin/con-leche"
printf 'second checker' > "$bin/con-ron"
printf '#!/bin/sh\necho "Lean (version 4.36.0, test)"\n' > "$bin/lean"
cp "$root/scripts/site_fixture.py" "$bin/lake"
chmod +x "$bin/"*

# A new project per invocation keeps the publication destination empty.
publish() {
  mkdir -p "$work/$1/.lake/packages/VersoBlueprint/scripts"
  cd "$work/$1"
  cp "$root/lean-toolchain" .
  if [[ $1 != noVerifier ]]; then
    ln -s "$verifier" .lake/packages/VersoBlueprint/scripts/
  fi
  CASE=$1 "$root/scripts/ci-pages.sh" > log 2>&1
}

unset VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD
publish default || { cat log; exit 1; }
test -f _out/site/html-multi/replay-evidence.json
export VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD=local.json
publish inherited || { cat log; exit 1; }
test -f _out/site/html-multi/replay-evidence.json
if cmp -s "$work/default/id" "$work/inherited/id"; then
  echo "Repeated publication identifier" >&2
  exit 1
fi

# Check the diagnostic as well as the exit status so a fixture error cannot count as rejection.
reject() {
  if publish "$1" || ! grep -Fq "$2" log; then
    cat log >&2
    echo "Expected rejection of $1 ($2)" >&2
    exit 1
  fi
}

reject noVerifier 'Publication requires a Verso Blueprint revision'
for fault in absent duplicate conflicting malformed; do
  reject "$fault" 'Expected one replay evidence digest'
done
for fault in stale reused leche ron program version swapped unrelated missingRho missingPrime \
             duplicateRho duplicatePrime unproved axiom link index page source digest noReceipt; do
  reject "$fault" 'Replay evidence rejected'
done
reject badCheck 'vbp check reported problems'
reject buildFailure 'fixture build failure'
