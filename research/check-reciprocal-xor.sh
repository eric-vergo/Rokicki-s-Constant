#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "$PWD/.lake/reciprocal-xor.XXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research"
bin="$(lean --print-prefix)/bin"
lp=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$lp"
export LEAN_NUM_THREADS=1
"$bin/lean" --version
for m in GapWordNormality PrimeXorTargets ReciprocalXorTargets ReciprocalXorBins ReciprocalXor; do
  echo "Compiling research.$m"
  "$bin/lean" -j1 -DautoImplicit=false -o "$out/research/$m.olean" "research/$m.lean"
  case "$m" in
    ReciprocalXor*) "$bin/leanchecker" -v "research.$m" ;;
  esac
done
