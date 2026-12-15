#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "$PWD/.lake/prime-xor-joint.XXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research"
bin="$(lean --print-prefix)/bin"
lp=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$lp"
export LEAN_NUM_THREADS=1
"$bin/lean" --version
for m in GapWordNormality PrimeXorTargets MarkedMomentTargets MarkedMomentFinite \
    MarkedMomentGeometric WordCollision CollisionDiagonalTargets CollisionDiagonal \
    DyadicCollisionTargets DyadicCollision WordMultiplicityTargets WordMultiplicity \
    TypicalMultiplicityTargets TypicalMultiplicity TrimmedCollisionTargets TrimmedCollision \
    SeparatedCollisionTargets SeparatedCollision PrimeStripTargets PrimeStripHeight \
    PrimeMomentTargets PrimeMomentSparseTargets PrimeMomentBridge PrimeMomentNormality \
    PrimeRaceTargets PrimeRaceEnergy SmoothedMomentTargets SmoothedMomentTransfer \
    DampedRaceTargets DampedRaceWalsh DuplicateRaceTargets DampedRaceProducts \
    DuplicateRaceSquare AveragedRaceTargets PrimeTupleSelberg PrimeTupleLocalCounts \
    PrimeTupleKernel PrimeTupleKernelCRT PrimeTupleGoodKernel PrimeTupleColoring \
    PrimeTupleHarmonic PrimeTupleCollisions PrimeTupleDenominator PrimeTupleSieveAsymptotic \
    GapWheelTargets PrimeGapDensity PrimeGapSieveRate PrimeTupleUpperBound GapCarryTargets \
    GapCarry GapCarryMeanTargets GapCarryMean GapMeanScaleTargets GapPrimeScale GapTailScale \
    GapMeanScale GapIntensityTargets PrimePairBandTargets PrimeTripleTargets PrimeTripleSupport \
    PrimeTripleUniform PrimeTripleLoss AveragedRaceTail DuplicateRaceTransfer AveragedRace \
    PrimeXorBridgeTargets PrimeXorOrderTargets SparseWalshTargets PrimeXorOrderBridgeTargets \
    PrimeXorKernelTargets PrimePairSupport PrimePairUniform PrimePairLoss PrimeXorKernelPairs \
    PrimeXorKernelBuckets PrimeXorRank PrimeXorKernelTransfer PrimeXorOrderMask \
    PrimeXorExpansion PrimeXorMoving PrimeXorSlices PrimeXorOrderApprox PrimeXorOrderBoundary \
    SparseWalshMoment SparseWalsh PrimeXorOrderReverse PrimeXorKernelScore PrimeXorParityTargets \
    PrimeXorParityBasics PrimeXorParityLimit PrimeXorBlockSource PrimeXorOrderMoving \
    PrimeXorOrderForward PrimeXorParity \
    PrimeXorKernel PrimeXorDivergenceTargets PrimeXorNoFourTargets PrimeXorJointBridge \
    PrimeXorSparseBlocks PrimeXorDivergenceMass PrimeXorZeroBand PrimeXorDivergence \
    PrimeXorGridTargets PrimeXorGridPrefix PrimeXorGrid PrimeXorLocalSigns PrimeXorLocalMask \
    PrimeXorLocalRows PrimeXorFair PrimeXorJoint; do
  echo "Compiling research.$m"
  "$bin/lean" -j1 -DautoImplicit=false -o "$out/research/$m.olean" "research/$m.lean"
  case "$m" in
    PrimeXorKernel*|PrimeXorDivergence*|PrimeXorNoFourTargets|PrimeXorJoint*|\
    PrimeXorSparseBlocks|PrimeXorZeroBand|PrimeXorGrid*|PrimeXorLocal*|PrimeXorFair) "$bin/leanchecker" -v "research.$m" ;;
  esac
done
