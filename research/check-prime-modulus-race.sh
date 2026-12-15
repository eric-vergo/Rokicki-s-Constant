#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "$PWD/.lake/prime-completion.XXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research"
bin="$(lean --print-prefix)/bin"
lp=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$lp"
"$bin/lean" --version
for m in PrimeCompletionTargets PrimeGram PrimeCompletion PrimitiveMeanTargets PrimeTwistTargets \
    PrimeTwist PrimeTwistMean QuarterFamilyTargets QuarterFamily PrimeRemainderTargets \
    PrimeRemainder PrimeKernelTargets PrimeKernel PrimeKernelLowerTargets PrimeKernelLower \
    PrimeWindowTargets PrimeWindow PrimeCovarianceTargets PrimeCovariance PrimeProbe \
    PrimeExcursionTargets FiniteExcursion PowerScaleTargets PowerCost PowerScale \
    PowerDensityTargets PowerDensity PowerExcursion \
    RootGridPrefixTargets RootGridPrefix StammerDiscrepancyTargets StammerDiscrepancy \
    RootDiscrepancyTargets RootDiscrepancy RootPrimeIndex RootAPTransfer RootGridGrowthTargets \
    RootGridGrowth ConvergentError UnbalancedGridTargets UnbalancedGrid UnbalancedDenominator \
    ShellExcursionTargets ShellScale PowerDenominatorTargets PowerOrderTargets CenteredPeriod \
    PowerPeriod PowerOrder PowerDenominator PowerGridTargets PowerGrid \
    ProportionalDensity ProportionalGrid PowerRateTargets PowerRate \
    SignedGridTargets SignedGridLoss SignedGridScale SignedGrid \
    MixedPowerTargets BlockSumTargets SignedBlockTargets SignedBlock \
    CarryBlockTargets CarryResidual CarryOrderTargets CarryOrder \
    MixedSpacingTargets MixedSpacingOffset MixedSpacingGrid MixedSpacing MixedSpacingTransfer \
    MixedJointTargets MixedJoint MixedJointTransfer MixedShiftSize; do
  "$bin/lean" -DautoImplicit=false -o "$out/research/$m.olean" "research/$m.lean"
  "$bin/leanchecker" -v "research.$m"
done
