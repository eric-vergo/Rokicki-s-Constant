#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -I -B research/check-gap-mean.py
out=$(mktemp -d "$PWD/.lake/gap-mean.XXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research"
bin="$(lean --print-prefix)/bin"
lp=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$lp"
"$bin/lean" --version
for m in GapCarryTargets GapCarry GapCarryMeanTargets GapCarryMean GapMeanScaleTargets \
    GapPrimeScale GapTailScale GapMeanScale GapSwitchTargets GapOrbit GapSwitch \
    GapSparseSwitch GapBand GapTracking GapEditTargets GapCharge GapPacketEdit GapPrimeEdit \
    GapSparseModelTargets GapModelDigits GapCoordinateTargets GapCoordinate \
    GapCoordinateRecovery; do
  "$bin/lean" -DautoImplicit=false -o "$out/research/$m.olean" "research/$m.lean"
  "$bin/leanchecker" -v "research.$m"
done
cat > "$out/Check.lean" <<'LEAN'
import research.GapPrimeEdit
import research.GapCoordinateRecovery
open RokickiConstant.GapCarry
#print axioms meanCarryLaw_proof
#print axioms shellTailLaw_proof
#print axioms meanCarryCriterion_proof
#print axioms orbitMeanLaw_proof
#print axioms sparseSwitchLaw_proof
#print axioms switchTrackingLaw_proof
#print axioms packetEditLaw_proof
#print axioms primeEditLaw_proof
#print axioms RokickiConstant.GapModel.reading_eq
#print axioms RokickiConstant.GapModel.rationalReadingLaw_proof
#print axioms RokickiConstant.GapModel.coordinateLaw_proof
#print axioms RokickiConstant.GapModel.coordinateRecoveryLaw_proof
LEAN
"$bin/lean" "$out/Check.lean"
