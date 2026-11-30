#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex
#
# Verify all eleven stored witnesses and replay their Lean proofs on the project pin.
# Run from a prepared checkout with its usual core Lake targets already built.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
python3 -B scripts/polynomial_height.py verify research/certificates/polynomial-height/degree-*.json
mkdir -p .lake/scratch
objects=$(mktemp -d "$root/.lake/scratch/polynomial-height.XXXXXXXX")
trap 'rm -rf -- "$objects"' EXIT
mkdir -p "$objects/research"
export LEAN_PATH="$objects:$(lake env printenv LEAN_PATH)"
lean_bin="$(lean --print-prefix)/bin"
ulimit -s 65520
for name in PolynomialHeightTargets PolynomialHeightCertificate PolynomialHeightPrefix \
            PolynomialHeightPrimeInput PolynomialHeightReflection PolynomialHeightWitness \
            PolynomialHeightRokicki; do
  "$lean_bin/lean" -DautoImplicit=false -Ddoc.verso=true -R "$root" \
    -o "$objects/research/$name.olean" "research/$name.lean"
  "$lean_bin/leanchecker" -v "research.$name"
done
