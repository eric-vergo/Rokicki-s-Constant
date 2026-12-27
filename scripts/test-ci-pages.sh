#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
# Run the publication command with a synthetic toolchain and the real verifier and promotion tool.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd -P)
tools=$root/.lake/packages/VersoBlueprint/scripts
for tool in check_replay_evidence.py promote_site.py; do
  if [[ ! -f $tools/$tool ]]; then
    echo "Missing $tools/$tool: run \"lake exe cache get\" first" >&2
    exit 1
  fi
done
work=$(mktemp -d "${TMPDIR:-/tmp}/publication.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
# Without the packages this script must say what is missing.
mkdir -p "$work/bare/scripts"
cp "$root/scripts/test-ci-pages.sh" "$work/bare/scripts/"
if bash "$work/bare/scripts/test-ci-pages.sh" 2> "$work/bare/log" ||
   ! grep -Fq 'run "lake exe cache get" first' "$work/bare/log"; then
  echo "Expected a message about the missing packages" >&2
  exit 1
fi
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
    ln -s "$tools/check_replay_evidence.py" .lake/packages/VersoBlueprint/scripts/
  fi
  if [[ $1 != noPromoter ]]; then
    ln -s "$tools/promote_site.py" .lake/packages/VersoBlueprint/scripts/
  fi
  if [[ $1 == existing ]]; then
    mkdir -p _out/site/html-multi
    printf preview > _out/site/html-multi/index.html
  fi
  local temp=${TMPDIR:-/tmp}
  case $1 in
    outerLink|innerLink|redirectBuild|redirectCheck)
      mkdir "$work/$1-sibling"
      if [[ $1 == outerLink ]]; then ln -s "$work/$1-sibling" _out; fi
      if [[ $1 == innerLink ]]; then
        mkdir _out
        ln -s "$work/$1-sibling" _out/site
      fi
      ;;
    localTemp)
      mkdir local
      ln -s "$PWD/local" "$work/linked-temp"
      temp=$work/linked-temp
      ;;
    parentTemp)
      mkdir local
      ln -s "$PWD/local" "$work/child-link"
      temp=$work/child-link/..
      ;;
    replaceWork|replaceStage)
      temp=$work/$1-temp
      mkdir "$temp"
      ;;
    projectTemp) temp=$PWD ;;
    Cased)
      mkdir local
      temp=$work/cased/local
      ;;
    externalTemp)
      mkdir "$work/external"
      ln -s "$work/external" "$work/external-link"
      temp=$work/external-link
      ;;
  esac
  TMPDIR=$temp CASE=$1 "$root/scripts/ci-pages.sh" > log 2>&1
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
  local destination=_out/site/html-multi
  if [[ $1 == existing || $1 == preview ]]; then
    test "$(cat "$destination/index.html")" = preview
    test ! -e "$destination/html-multi"
  elif [[ $1 == emptyPreview ]]; then
    test -d "$destination"
    test -z "$(ls -A "$destination")"
  elif [[ -e $destination || -L $destination ]]; then
    echo "Rejected site left in $destination for $1" >&2
    exit 1
  fi
}

publish externalTemp || { cat log; exit 1; }
test -f _out/site/html-multi/replay-evidence.json
reject projectTemp 'Publication requires TMPDIR outside the project'
reject parentTemp 'Publication requires TMPDIR outside the project'
reject localTemp 'Publication requires TMPDIR outside the project'
# Exercise an alternate spelling only where it refers to the same directory.
mkdir "$work/Cased"
if [[ $work/Cased -ef $work/cased ]]; then
  reject Cased 'Publication requires TMPDIR outside the project'
fi
for fault in outerLink innerLink redirectBuild redirectCheck; do
  reject "$fault" 'Publication requires real directories'
  test -z "$(ls -A "$work/$fault-sibling")"
done
# Cleanup must leave a replacement intact and identify its path in the diagnostic.
reject_replacement() {
  reject "$1" "$2"
  local replacement
  replacement=$(cat replacement)
  grep -Fq "Skipping cleanup of changed directory: $replacement" log
  test "$(cat "$replacement/other")" = preserve
}

reject_replacement replaceStage 'Publication directories changed'
test -z "$(ls -A "$work/replaceStage-temp")"
reject_replacement replaceWork 'fixture work failure'
reject stageChange 'Replay evidence rejected'
reject noPromoter 'exclusive site promotion'
reject changedDirectory 'Publication directories changed'
reject noVerifier 'Publication requires a Verso Blueprint revision'
for fault in absent duplicate conflicting malformed; do
  reject "$fault" 'Expected one replay evidence digest'
done
for fault in stale reused leche ron program version swapped unrelated missingRho missingPrime \
             duplicateRho duplicatePrime unproved axiom link index page source digest noReceipt; do
  reject "$fault" 'Replay evidence rejected'
done
reject layoutError 'Comparator layout: missing challenge'
for fault in badCheck nested nonBoolean contradiction; do
  reject "$fault" 'vbp check reported problems'
done
for fault in duplicateKey multiple truncated nonfinite; do
  reject "$fault" 'Invalid vbp check report'
done
reject checkFailure 'fixture check failure'
reject existing 'Publication requires a fresh checkout'
reject preview 'Cannot promote site'
reject emptyPreview 'Cannot promote site'
reject buildFailure 'fixture build failure'
