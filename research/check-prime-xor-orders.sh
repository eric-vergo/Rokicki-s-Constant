#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "$PWD/.lake/prime-xor-orders.XXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research"
bin="$(lean --print-prefix)/bin"
lp=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$lp"
export LEAN_NUM_THREADS=1
"$bin/lean" --version
for m in PrimeTupleSelberg PrimeTupleLocalCounts PrimeTupleKernel PrimeTupleKernelCRT \
    PrimeTupleGoodKernel PrimeTupleColoring PrimeTupleHarmonic PrimeTupleCollisions \
    PrimeTupleDenominator PrimeTupleSieveAsymptotic GapWheelTargets PrimeGapDensity \
    PrimeGapSieveRate PrimeTupleUpperBound GapCarryTargets GapCarry GapCarryMeanTargets \
    GapCarryMean GapMeanScaleTargets GapPrimeScale GapTailScale GapMeanScale GapIntensityTargets \
    PrimePairBandTargets \
    PrimeTripleTargets PrimeTripleSupport PrimeTripleUniform PrimeTripleLoss \
    MarkedMomentTargets MarkedMomentFinite MarkedMomentGeometric GapWordNormality \
    WordCollision CollisionDiagonalTargets CollisionDiagonal DyadicCollisionTargets \
    DyadicCollision WordMultiplicityTargets WordMultiplicity TypicalMultiplicityTargets \
    TypicalMultiplicity TrimmedCollisionTargets TrimmedCollision SeparatedCollisionTargets \
    SeparatedCollision PrimeStripTargets PrimeStripHeight PrimeMomentTargets \
    PrimeMomentSparseTargets PrimeMomentBridge PrimeMomentNormality PrimeRaceTargets \
    PrimeRaceEnergy SmoothedMomentTargets SmoothedMomentTransfer DampedRaceTargets \
    DuplicateRaceTargets DampedRaceWalsh DampedRaceProducts DuplicateRaceSquare \
    DuplicateRaceTransfer AveragedRaceTargets AveragedRaceTail AveragedRace \
    PrimeXorTargets PrimeXorBridgeTargets PrimeXorExpansion PrimeXorRank PrimeXorMoving \
    PrimeXorSlices SparseWalshTargets SparseWalshMoment SparseWalsh \
    PrimeXorOrderTargets PrimeXorOrderBridgeTargets PrimeXorOrderMask PrimeXorOrderBoundary \
    PrimeXorOrderApprox PrimeXorOrderReverse PrimeXorOrderMoving PrimeXorOrderForward \
    PrimeXorParityTargets PrimeXorParityBasics PrimeXorParityLimit PrimeXorBlockSource \
    PrimeXorParity PrimeXorOrderExamplesTargets PrimeXorOrderExamples; do
  echo "Compiling research.$m"
  "$bin/lean" -j1 -DautoImplicit=false -o "$out/research/$m.olean" "research/$m.lean"
  case "$m" in
    SparseWalsh*|PrimeXorOrder*|PrimeXorParity*|PrimeXorBlockSource) "$bin/leanchecker" -v "research.$m" ;;
  esac
done
