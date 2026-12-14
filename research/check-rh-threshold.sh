#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake/scratch
objects=$(mktemp -d "$PWD/.lake/scratch/rh-threshold.XXXXXXXX")
trap 'rm -rf -- "$objects"' EXIT
mkdir "$objects/research"
export LEAN_PATH="$objects:$(lake env printenv LEAN_PATH)"
lean_bin="$(lean --print-prefix)/bin"
for name in PrimeCountThresholdTargets ThresholdDecodingTargets PrimeThresholdRemainderTargets \
    PrimeCountThresholds ErdosResidueTargets ReplacementSectionFamily ReplacementSectionThresholds \
    PrimeThresholdRemainders ThresholdDecoding UniformThresholdDecoding ThresholdHorizonTargets \
    GrowingThresholdTargets ThresholdHorizon RHThresholdTargets RHThreshold; do
  "$lean_bin/lean" -DautoImplicit=false -R "$PWD" \
    -o "$objects/research/$name.olean" "research/$name.lean"
done
"$lean_bin/leanchecker" -v research.RHThreshold
"$lean_bin/lean" --stdin <<'LEAN'
import research.RHThreshold
#print axioms RokickiConstant.ErdosPrimeSeries.sqrtLogThresholdLaw_of_intervalCount
#print axioms RokickiConstant.ErdosPrimeSeries.sqrtLogThresholdLaw_of_liminf
LEAN
