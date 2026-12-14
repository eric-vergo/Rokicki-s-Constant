#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -I -B research/check-gap-prediction.py
out=$(mktemp -d "$PWD/.lake/gap-prediction.XXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research"
bin="$(lean --print-prefix)/bin"
lp=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$lp"
"$bin/lean" --version
for m in GapCarryTargets GapCarry GapCarryMeanTargets GapCarryMean GapMeanScaleTargets \
    GapPrimeScale GapTailScale GapMeanScale \
    PrimeSeriesTailBound PrimeSeriesCertificate GapTailWitness GapCarryPackets \
    GapPairTargets GapPair GapPairFixture GapForecastTargets GapForecast \
    GapForecastWrapTargets GapForecastWrap GapThresholdTargets GapThreshold; do
  "$bin/lean" -DautoImplicit=false -o "$out/research/$m.olean" "research/$m.lean"
  "$bin/leanchecker" -v "research.$m"
done
cat > "$out/Check.lean" <<'LEAN'
import research.GapPairFixture
import research.GapForecast
import research.GapThreshold
open RokickiConstant.GapCarry
#print axioms pairLatticeLaw_proof
#print axioms pairExclusionLaw_proof
#print axioms irrational_of_pairs
#print axioms pair_41
#print axioms forecastLaw_proof
#print axioms forecastCriterion_proof
#print axioms forecastWrapLaw_proof
#print axioms forecastCutoffLaw_proof
#print axioms thresholdCutoffLaw_proof
#print axioms thresholdCriterion_proof
LEAN
"$bin/lean" "$out/Check.lean"
