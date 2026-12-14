#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "$PWD/.lake/word-collision.XXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research"
bin="$(lean --print-prefix)/bin"
lp=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$lp"
"$bin/lean" --version
for m in GapWordNormality WordCollision CollisionDiagonalTargets CollisionDiagonal \
    DyadicCollisionTargets DyadicCollision WordMultiplicityTargets WordMultiplicity \
    TypicalMultiplicityTargets TypicalMultiplicity TrimmedCollisionTargets TrimmedCollision \
    SeparatedCollisionTargets SeparatedCollision PrimeStripTargets PrimeStripHeight \
    SkipPairTargets OrderedPairCounting SkipPairLower SkipPairUpper PrimeStripReduction \
    SkipThresholdTargets SkipThreshold PrimeStripObstruction FreeOffsetTargets FreeOffset \
    EditPairTargets EditPairThreshold WordEditTargets WordEdit; do
  "$bin/lean" -DautoImplicit=false -o "$out/research/$m.olean" "research/$m.lean"
  "$bin/leanchecker" -v "research.$m"
done
