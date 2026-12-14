#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "$PWD/.lake/marked-moments.XXXXXX")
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
    MarkedMomentTargets MarkedMomentFinite MarkedMomentGeometric PrimeMomentTargets \
    PrimeMomentSparseTargets PrimeMomentBridge PrimeMomentNormality PrimeRaceTargets \
    PrimeRaceEnergy SmoothedMomentTargets SmoothedMomentTransfer SmoothedRace \
    FiniteMomentObstructionTargets FiniteMomentObstruction RaceLowerBoundTargets RaceLowerBound \
    RaceShellTargets RaceShell TwistedDivisorTargets TwistedDivisor \
    RamanujanRaceTargets RamanujanRace RaceShiftTargets RaceShift \
    RaceProjectionTargets RaceProjection ShellShiftTargets ShellShift \
    RaceCorrelationTargets RaceCorrelationCRT RaceCorrelation \
    ShellProgressionTargets ShellProgression DivisorBudgetTargets DivisorBudget \
    MeanProgressionTargets MeanProgression RaceLatticeTargets RaceLattice \
    RacePrimeCountTargets RacePrimeCount RaceBVTargets RaceBV \
    FoldedMassTargets DiagonalMass MassConvolution FoldedMass \
    MassFloorTargets HarmonicFloor MassFloor \
    RaceLogTargets RaceLogCost RaceLog; do
  "$bin/lean" -DautoImplicit=false -o "$out/research/$m.olean" "research/$m.lean"
  "$bin/leanchecker" -v "research.$m"
done

if [[ ${1:-} == --denominator ]]; then
  for m in RootGridPrefixTargets StammerDiscrepancyTargets RootDiscrepancyTargets \
      RootGridGrowthTargets UnbalancedGridTargets StammerDiscrepancy RootDiscrepancy \
      RootPrimeIndex RootAPTransfer RootGridPrefix RootGridGrowth UnbalancedGrid ConvergentError \
      UnbalancedDenominator ShellExcursionTargets RaceShellExcursionTargets RaceShellExcursion \
      ShellScale BalancedShell ShellDenominator RaceShellTransfer RaceDenominatorTargets \
      RaceGuard RaceDenominator LocalRaceTargets LocalRaceCount LocalPeriod LocalRaceCost \
      LocalRaceScale LocalRace HeightRaceTargets HeightRaceDensity HeightRaceGrowth \
      HeightRaceCost HeightRace; do
    "$bin/lean" -DautoImplicit=false -o "$out/research/$m.olean" "research/$m.lean"
    "$bin/leanchecker" -v "research.$m"
  done
fi
