#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "$PWD/.lake/digit-raw.XXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research"
bin="$(lean --print-prefix)/bin"
"$bin/lean" --version | grep -F 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
lp="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$out:$lp" LEAN_NUM_THREADS=1
ulimit -s 65520
if [[ $# -gt 1 ]]; then
  echo "Usage: bash research/check-digit-raw.sh [prepared-4.36-overlay]" >&2
  exit 2
fi
base=(
  MarkedMomentTargets MarkedMomentFinite MarkedMomentGeometric GapWordNormality WordCollision
  CollisionDiagonalTargets CollisionDiagonal DyadicCollisionTargets DyadicCollision
  WordMultiplicityTargets WordMultiplicity TypicalMultiplicityTargets TypicalMultiplicity
  TrimmedCollisionTargets TrimmedCollision SeparatedCollisionTargets SeparatedCollision
  PrimeStripTargets PrimeStripHeight PrimeMomentTargets PrimeMomentSparseTargets
  PrimeMomentBridge PrimeMomentNormality PrimeRaceTargets PrimeRaceEnergy SmoothedMomentTargets
  SmoothedMomentTransfer DampedRaceTargets PrimeXorTargets DampedRaceWalsh DuplicateRaceTargets
  DampedRaceProducts DuplicateRaceSquare AveragedRaceTargets PrimeTupleSelberg
  PrimeTupleLocalCounts PrimeTupleKernel PrimeTupleKernelCRT PrimeTupleGoodKernel
  PrimeTupleColoring PrimeTupleHarmonic PrimeTupleCollisions PrimeTupleDenominator
  PrimeTupleSieveAsymptotic GapWheelTargets PrimeGapDensity PrimeGapSieveRate
  PrimeTupleUpperBound GapCarryTargets GapCarry GapCarryMeanTargets GapCarryMean
  GapMeanScaleTargets GapPrimeScale GapTailScale GapMeanScale GapIntensityTargets
  PrimePairBandTargets PrimeTripleTargets PrimeTripleSupport PrimeTripleUniform PrimeTripleLoss
  AveragedRaceTail DuplicateRaceTransfer AveragedRace PrimeXorBridgeTargets PrimeXorOrderTargets
  SparseWalshTargets PrimeXorOrderBridgeTargets
)
if [[ $# == 1 ]]; then
  baseDir="$(cd "$1" && pwd)"
  inputs=()
  for m in "${base[@]}"; do inputs+=("research/$m.lean"); done
  git diff --exit-code fcee0d5 -- "${inputs[@]}"
fi
for m in "${base[@]}"; do
  if [[ $# == 1 ]]; then
    test -s "$baseDir/research/$m.olean"
    ln -s "$baseDir/research/$m.olean" "$out/research/"
  else
    echo "Compiling $m"
    "$bin/lean" -DautoImplicit=false -R "$PWD" -o "$out/research/$m.olean" "research/$m.lean"
  fi
done
# Re-elaborate the earlier angular and signed proof dependencies in this overlay.
prior=(
  DigitProfileTargets DigitFourierTargets DigitOrthogonal DigitLagPolynomial DigitTurnTargets
  DigitSignedTargets DigitTurnLimitTargets DigitPairLimitTargets DigitWeakTargets
  DigitTurnExtraction DigitTurnExpansion DigitTurn DigitTauberTargets DigitTauberPolynomial
  DigitTauberCutoff DigitTauber DigitCesaro DigitTurnLimit DigitTurnShift
  PrimeXorParityTargets PrimeXorParityBasics PrimeXorBlockSource PrimeXorParityLimit DigitAbel
  DigitProfile DigitParseval DigitArc DigitBoundary DigitWeakDensity DigitFourier
  DigitWeakCharacter DigitPairLimit DigitWeak SparseWalshMoment SparseWalsh DigitSigned
)
raw=(
  DigitRawTargets DigitRawWeakTargets DigitRawMeans DigitMomentTargets DigitMomentScalar
  DigitMomentSampling DigitMomentMixed DigitMomentVariance DigitMomentDescent DigitRawBridge
  DigitRaw DigitPrimeRaw DigitRawWeak
)
for m in "${prior[@]}" "${raw[@]}"; do
  echo "Checking $m"
  "$bin/lean" -DautoImplicit=false -R "$PWD" -o "$out/research/$m.olean" "research/$m.lean"
done
for m in "${raw[@]}"; do
  "$bin/leanchecker" -v "research.$m"
done
