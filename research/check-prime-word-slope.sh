#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
set -euo pipefail
cd "$(dirname "$0")/.."
prefix="$PWD/.lake/shiu-check/elan/toolchains/leanprover--lean4---v4.33.0"
up="$PWD/.lake/shiu-check/source/src/latest"
test "$(git -C "$up/.lake/packages/mathlib" rev-parse HEAD)" = db584cd6d46c92f209a44c0f1c829460d327499d
out="$(mktemp -d "$PWD/.lake/word-slope.XXXXXX")"
trap 'rm -rf "$out"' EXIT
mkdir "$out/research"
export LEAN_PATH="$out" LEAN_SYSROOT="$prefix" LEAN_NUM_THREADS=1
for d in "$up"/.lake/packages/*/.lake/build/lib/lean; do
  [[ ! -d "$d" ]] || LEAN_PATH="$LEAN_PATH:$d"
done
ulimit -s 65520
"$prefix/bin/lean" --version | grep -F d8b18978322de05a8f3dba51ef03cf5461676c17
modules=(PrimeWordLoopWindowTargets PrimeWordLoopWalkTargets
  PrimeWordLoopWindow PrimeWordLoopWalk PrimeWordLoopCut PrimeWordLoopExcursion
  PrimeWordLoopBranch PrimeWordLoopBinary PrimeWordSlopeTargets
  PrimeWordSlopeFloorTargets PrimeWordSlopeFloor PrimeWordSlopeWindow PrimeWordSlopeWalk
  PrimeWordSlopeExcursion PrimeWordSlopeBranch PrimeWordSlope PrimeWordSlopeControls
  PrimeWordExtremalTargets PrimeWordExtremalBlocks PrimeWordSlopeControlTargets
  PrimeWordSlopePeakTargets PrimeWordSlopeSplice PrimeWordSlopeBlocks
  PrimeWordSlopePeak PrimeWordSlopeCapacity PrimeWordSlopeBoundary)
for m in "${modules[@]}"; do
  echo "Checking $m"
  "$prefix/bin/lean" -j1 -DautoImplicit=false -o "$out/research/$m.olean" "research/$m.lean"
done
for m in "${modules[@]}"; do
  "$prefix/bin/leanchecker" -v "research.$m"
done
