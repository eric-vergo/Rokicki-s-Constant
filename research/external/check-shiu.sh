# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude (Anthropic), OpenAI Codex
#
# Check this project's prime-run classification in the same Lean kernel as the public
# bounded-span theorem `MaynardBFT.consecutive_primes` (plby/lean-proofs, Lean v4.33.0).
#
# The upstream checkout, its toolchain and its Mathlib build live in `.lake/shiu-check`
# (set up by `bash research/external/prepare-shiu.sh`). This script never builds,
# patches or downloads anything upstream: it runs the v4.33.0 `lean` binary directly on this
# project's portable modules, against the upstream `.olean` files, and writes its own `.olean`
# files to `.lake/shiu-check/adapter/build`.
#
# Pass --with-christol to check the finite-field and characteristic-zero theorems.
# The optional Christol source helper retrieves the 16 pinned files if absent from its cache.
# Usage: bash research/external/check-shiu.sh [--with-christol]
set -u

case "${1-}" in
  ""|--with-christol) ;;
  *) echo "Usage: bash research/external/check-shiu.sh [--with-christol]" >&2; exit 2 ;;
esac

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT" || exit 1
PROOF_VERIFY_ROOT="$ROOT/.lake/shiu-check"
ELAN_HOME="$PROOF_VERIFY_ROOT/elan"
export PROOF_VERIFY_ROOT ELAN_HOME
LEAN="$ELAN_HOME/toolchains/leanprover--lean4---v4.33.0/bin/lean"
UP="$PROOF_VERIFY_ROOT/source/src/latest"
OUT="$PROOF_VERIFY_ROOT/adapter/build"
if [ "$(git -C "$PROOF_VERIFY_ROOT/source" rev-parse HEAD 2>/dev/null)" != "8822f7ddef30fadbd92e1c6ab4ed897af356af5e" ]; then
  echo "The pinned external source is required. Run bash research/external/prepare-shiu.sh." >&2
  exit 2
fi
mkdir -p "$OUT"

# The options of this project's `lakefile.toml`.
OPTS="-DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3
  -Dpp.unicode.fun=true -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.longLine=true
  -Ddoc.verso=true -Dweak.doc.verso.suggestions=false"

"$LEAN" --version

RESULT="$UP/.lake/build/lib/lean/Util/MaynardTao/BFT/Result.olean"
if [ ! -f "$RESULT" ] || [ ! -f "$UP/.lake/build/lib/lean/PrimeNumberTheoremAnd/Wiener.olean" ]; then
  echo "Build the pinned external proof with bash research/external/prepare-shiu.sh." >&2
  exit 2
fi

# The upstream build outputs, including packages that live in a subdirectory of their
# repository (such as `BoundedGaps`).
LEAN_PATH="$OUT"
for d in "$UP"/.lake/packages/*/.lake/build/lib/lean "$UP"/.lake/packages/*/*/.lake/build/lib/lean
do
  [ -d "$d" ] && LEAN_PATH="$LEAN_PATH:$d"
done
LEAN_PATH="$LEAN_PATH:$UP/.lake/build/lib/lean"
export LEAN_PATH

# The project modules imported by the adapter, in dependency order, compiled from the sources of
# this checkout. The digit-density proof also imports the pinned Wiener module.
MODULES="
RokickiConstant/BinaryExpansion.lean
RokickiConstant/Defs.lean
RokickiConstant/General/Normal.lean
RokickiConstant/General/ErrorDistribution.lean
RokickiConstant/General/ResidueRuns.lean
RokickiConstant/General/Quartic.lean
RokickiConstant/General/RunDiscrepancy.lean
RokickiConstant/PartialSums.lean
RokickiConstant/Chi4.lean
RokickiConstantPNT/CharacterSums.lean
RokickiConstantPNT/DigitDensity.lean
RokickiConstant/General/Automatic.lean
RokickiConstant/General/FactorComplexity.lean
RokickiConstant/General/PrimeBlocks.lean
RokickiConstant/General/ReductionModP.lean
RokickiConstant/General/ClassSeries.lean
RokickiConstant/General/CharacterValues.lean
RokickiConstant/General/CharacterSeries.lean
RokickiConstant/EulerProduct.lean
RokickiConstant/CharacterSums.lean
RokickiConstant/General/EulerProduct.lean
RokickiConstant/General/CharacterSums.lean
RokickiConstant/General/Expansion.lean
RokickiConstant/General/Irrational.lean
RokickiConstant/General/Decoding.lean
RokickiConstant/General/BitCoordinates.lean
RokickiConstant/General/CoordinateIndependence.lean
RokickiConstant/General/Diophantine.lean
RokickiConstant/General/ErdosPrimeSeries.lean
RokickiConstant/General/CoordinateSize.lean
research/PrimeCountThresholdTargets.lean
research/PrimeCountThresholds.lean
research/PrimePowerSectionTargets.lean
research/PrimePowerSections.lean
research/PrimeExponentFunctionTargets.lean
research/PrimeExponentFunction.lean
RokickiConstant/General/ErdosSectionIndependence.lean
RokickiConstant/General/ErdosResidueCountermodel.lean
RokickiConstant/General/ErdosMultiscaleCountermodel.lean
research/ErdosResidueTargets.lean
research/ReplacementSectionFamily.lean
research/ReplacementSectionThresholds.lean
research/PrimeThresholdRemainderTargets.lean
research/PrimeThresholdRemainders.lean
research/PrescribedSections.lean
research/CrossBaseRelations.lean
research/CrossBaseRunGrowthTargets.lean
research/CrossBaseRunGrowth.lean
research/PeriodicRunGrowthTargets.lean
research/CrossBaseGridCoverageTargets.lean
research/CrossBaseGridCoverage.lean
research/CrossBaseTwoScale.lean
research/CrossBaseRepunitTwoScale.lean
research/CrossBaseIrrationalityTargets.lean
research/CrossBaseBilateral.lean
research/CrossBaseBilateralPhase.lean
research/CrossBaseRationalPhase.lean
research/CrossBaseBilateralPredecessor.lean
research/CrossBaseBilateralCompression.lean
research/CrossBaseSparseCoding.lean
research/CrossBaseIrrationality.lean
research/CrossBaseBiasTargets.lean
research/CrossBaseBias.lean
research/CrossBaseBiasLimit.lean
research/CrossBaseErrorCurveTargets.lean
research/CrossBaseErrorCurve.lean
RokickiConstant/General/OddPeriodApproximation.lean
research/CrossBaseBiasDecodingTargets.lean
research/CrossBaseBiasSeparation.lean
research/CrossBaseBiasDecoding.lean
research/CrossBaseBiasPrimeDecoding.lean
research/CrossBaseBiasOptimalTargets.lean
research/CrossBaseBiasFlip.lean
research/CrossBaseBiasOptimal.lean
research/CrossBaseShiftedSlopes.lean
research/CrossBaseDeepPredecessor.lean
research/CrossBaseTransientCoding.lean
research/CrossBasePowerSlopes.lean
research/CrossBaseBoundaryPrimes.lean
research/CrossBaseFullWidth.lean
research/CrossBaseRepeatedDigits.lean
research/CrossBaseBoundarySlopes.lean
research/CrossBaseGridPeriod.lean
research/CrossBaseFiniteStates.lean
research/CrossBaseOneSidedLift.lean
research/CrossBaseWideCoding.lean
research/CrossBaseWidePredecessor.lean
research/CrossBaseCycleGrowth.lean
research/CrossBaseSparseDenominator.lean
research/CrossBaseWideCycle.lean
research/CrossBaseOddSlopes.lean
research/CrossBaseMeanShifts.lean
research/CrossBaseSignedDyadic.lean
research/CrossBaseCoprimeTargets.lean
research/CrossBaseCoprimeGrid.lean
research/CrossBaseHalfPeriodTargets.lean
research/CrossBaseSignedPeriod.lean
research/CrossBaseHalfPeriod.lean
research/CrossBaseThirdTargets.lean
research/CrossBaseThirdMachine.lean
research/CrossBaseThirdWrap.lean
research/CrossBaseThirdDivision.lean
research/CrossBaseThirdCollision.lean
research/CrossBaseOddDifference.lean
research/CrossBaseQuarterPeriod.lean
research/CrossBaseEighthTargets.lean
research/CrossBaseEighthMachine.lean
research/CrossBaseEighthCertificate.lean
research/CrossBaseEighthCoverage.lean
research/CrossBaseEighthExclusion.lean
research/CrossBaseEighthDivision.lean
research/CrossBaseEighthSource.lean
research/CrossBaseEighthFraction.lean
research/CrossBaseEighthCoupling.lean
research/CrossBaseEighthRotation.lean
research/CrossBaseEighthCollision.lean
research/CrossBaseEighthPeriod.lean
research/CrossBaseDescentTargets.lean
research/CrossBaseDescent.lean
research/CrossBaseOppositeTargets.lean
research/CrossBaseOpposite.lean
research/CrossBaseOppositeGrid.lean
research/CrossBaseQuartetTargets.lean
research/CrossBaseQuartet.lean
research/CrossBaseQuartetWeights.lean
research/CrossBaseQuartetDifference.lean
research/CrossBaseQuartetGrid.lean
research/CrossBaseColumnTargets.lean
research/CrossBaseColumnGridTargets.lean
research/CrossBaseColumnCollision.lean
research/CrossBaseColumnSplit.lean
research/CrossBaseColumnPeriod.lean
research/CrossBaseColumnTransfer.lean
research/CrossBaseColumnPath.lean
research/CrossBaseColumnStart.lean
research/CrossBaseColumnGrid.lean
RokickiConstant/General/GeneratingSeries.lean
research/CrossBaseLayerTargets.lean
research/CrossBaseLayers.lean
research/CrossBaseLayerBound.lean
research/CrossBaseOrbitTargets.lean
research/CrossBaseOrbitExample.lean
research/CrossBaseOrbitPhase.lean
research/CrossBaseOrbitFactor.lean
research/CrossBaseOrbitBoundTargets.lean
research/CrossBaseOrbitSieve.lean
research/CrossBaseOrbitBound.lean
research/CrossBaseSyncTargets.lean
research/CrossBaseSyncWindow.lean
research/CrossBaseSyncTail.lean
research/CrossBaseSync.lean
research/CrossBaseRunContextTargets.lean
research/CrossBaseRunContext.lean
research/CrossBaseRaceTargets.lean
research/CrossBaseRace.lean
research/CrossBaseFifteenths.lean
research/CrossBaseFifteenthsWord.lean
research/CrossBaseLocalTargets.lean
research/CrossBaseLocalCarry.lean
research/CrossBaseLocalGrid.lean
research/CrossBaseLocalConverse.lean
research/CrossBaseLocal.lean
research/CrossBaseLocalWord.lean
research/CrossBaseFourTargets.lean
research/CrossBaseFour.lean
research/CrossBasePrimeWord.lean
research/CrossBaseFifteenthsRotation.lean
research/CrossBaseSubsum.lean
research/CrossBaseSubsumUniqueness.lean
research/CrossBaseSubsumPeriod.lean
research/CrossBaseSubsumExample.lean
research/CrossBaseRunBoundaryTargets.lean
research/CrossBaseSparseValuation.lean
research/CrossBaseRunBoundary.lean
research/CrossBasePowerReadings.lean
research/CrossBaseRationalCluster.lean
research/CrossBasePeriodicStarts.lean
research/IncreasingRunWords.lean
research/RecurrentPrimeWords.lean
research/IncreasingRunExact.lean
research/IncreasingRunStammering.lean
research/CharacterCyclotomicImage.lean
research/CharacterCoordinateTargets.lean
research/CharacterCoordinateRank.lean
research/CharacterCyclotomicRestriction.lean
research/CharacterOrbitTargets.lean
research/CharacterOrbitWeights.lean
research/CharacterOrbitRank.lean
research/CharacterOrbitFive.lean
research/CharacterTraceTargets.lean
research/CharacterTraceRank.lean
research/CharacterTraceComplex.lean
research/CharacterTraceFive.lean
research/CharacterTracePairs.lean
research/CharacterSubgroupTargets.lean
research/CharacterSubgroupRank.lean
research/CharacterSubgroupSixteen.lean
research/CharacterRationalWeightTargets.lean
research/CharacterRationalWeights.lean
research/CommonModulusTargets.lean
research/CommonModulusTransfer.lean
research/CommonModulusRelations.lean
research/CommonModulusFourFive.lean
research/CommonModulusQuadraticTargets.lean
research/CommonModulusQuadratic.lean
research/CommonModulusQuadraticFamily.lean
research/CommonModulusGeneratorTargets.lean
research/CommonModulusGenerators.lean
research/MahlerKernelTargets.lean
research/MahlerKernel.lean
research/MahlerBeckerTargets.lean
research/MahlerBecker.lean
research/MahlerMonomial.lean
research/MahlerDenominatorReduction.lean
research/MahlerRelations.lean
research/MahlerFiniteDenominatorTargets.lean
research/MahlerFiniteDenominator.lean
research/MahlerAllBasesTargets.lean
research/MahlerAllBases.lean
research/MahlerWeightTargets.lean
research/NativePrimeClassDensity.lean
research/MahlerNativeWeights.lean
research/MahlerWeightAffine.lean
research/MahlerWeightPrimitive.lean
research/MahlerRationalWeights.lean
research/MahlerAlgebraicWeightTargets.lean
research/MahlerAlgebraicNormalization.lean
research/MahlerResidueTransfer.lean
research/MahlerResidueWeights.lean
research/MahlerAlgebraicWeights.lean
research/CrossBaseBiasExcessTargets.lean
research/CrossBaseBiasLongRuns.lean
research/CrossBaseBiasRunEndTargets.lean
research/CrossBaseBiasRunEnds.lean
research/CrossBaseBiasBinaryGap.lean
research/CrossBaseBiasComparison.lean
research/CrossBaseBiasRunEndCost.lean
RokickiConstant/General/LeastNonresidue.lean
RokickiConstant/General/DiscreteLawTransfer.lean
RokickiConstantPNT/LeastNonresidue.lean
RokickiConstant/General/AnalyticContinuation.lean
research/PrimeCoefficientSeries.lean
research/PrimeCoefficientRadius.lean
research/PrimeCoefficientMahler.lean
research/PrimeCoefficientDilates.lean
research/PrimeCoefficientFrobenius.lean
research/IntegerSeriesBoundaryTargets.lean
RokickiConstantPNT/LeastNonresiduePrediction.lean
research/CrossBaseMeasurementGapTargets.lean
research/CrossBaseMeasurementEndpoints.lean
research/CrossBaseMeasurementGap.lean
research/GapWordNormality.lean
research/FoldedErrorNormalityTargets.lean
research/FoldedErrorDistribution.lean
research/FoldedErrorNormality.lean
research/MeasurementGapNormality.lean
research/DyadicPrimeRunsTargets.lean
research/DyadicPrimeRuns.lean
RokickiConstant/General/ErrorRate.lean
RokickiConstant/General/GridApproximation.lean
RokickiConstantPNT/Errors.lean
RokickiConstantPNT/OddPeriodApproximation.lean
research/ThirdGridApproximation.lean
research/ThirdGridPrimeClusters.lean
research/ShortPeriodRateTargets.lean
research/FixedGridPrimeClusters.lean
research/ShortPeriodRate.lean
research/FixedGridLossTargets.lean
research/FixedGridLoss.lean
"

# A module is recompiled when its source is newer than its `.olean`, and every module after a
# recompiled one is recompiled too.
stale=0
compile() {
  src="$1"
  base="${src%.lean}"
  olean="$OUT/$base.olean"
  if [ "$stale" = 0 ] && [ -f "$olean" ] && [ "$olean" -nt "$ROOT/$src" ]; then
    echo "== $src (up to date)"
    return 0
  fi
  stale=1
  mkdir -p "$OUT/$(dirname "$base")"
  echo "== $src"
  # shellcheck disable=SC2086
  "$LEAN" $OPTS -R "$ROOT" -o "$olean" -i "$OUT/$base.ilean" "$ROOT/$src"
}

for m in $MODULES; do
  compile "$m" || { echo "FAILED: $m"; exit 1; }
done

# Compile the named external adapter and retain its object so later proofs can import it.
audit_adapter() {
  name="$1"
  expected="$2"
  base="research/external/$name"
  log="$PROOF_VERIFY_ROOT/adapter/$name.out"
  mkdir -p "$OUT/research/external"
  echo "== $base.lean"
  # shellcheck disable=SC2086
  if ! "$LEAN" $OPTS -R "$ROOT" -o "$OUT/$base.olean" "$ROOT/$base.lean" > "$log" 2>&1; then
    cat "$log"
    return 1
  fi
  cat "$log"
  reports=$(grep -c "depends on axioms" "$log")
  standard=$(tr -d '\n' < "$log" | grep -o "depends on axioms: \[propext, *Classical.choice, *Quot.sound\]" | wc -l)
  if [ "$reports" -ne "$expected" ] || [ "$reports" -ne "$standard" ]; then
    echo "FAILED: expected $expected standard reports; found $reports total and $standard standard."
    return 1
  fi
  echo "OK: $reports axiom reports, all [propext, Classical.choice, Quot.sound]."
}

audit_adapter Shiu 9 && audit_adapter DyadicPrimeRuns 2 && audit_adapter FixedGridLoss 3 && audit_adapter RunDiscrepancy 7 && audit_adapter PrimeDigitInputs 1 &&
  audit_adapter Nonautomatic 6 && audit_adapter PrimeCoefficientDilates 1 && audit_adapter PrimeCoefficientFrobenius 4 &&
  audit_adapter MahlerKernel 3 && audit_adapter MahlerAllBases 1 && audit_adapter MahlerRationalWeights 1 && audit_adapter MahlerAlgebraicWeights 2 && audit_adapter BlockComplexity 3 &&
  audit_adapter ClassSeries 6 && audit_adapter CharacterSeries 9 && audit_adapter CharacterCoordinateRank 4 &&
  audit_adapter CharacterTraceRank 3 && audit_adapter CharacterOrbitRank 3 && audit_adapter CharacterSubgroupRank 2 &&
  audit_adapter CommonModulusRelations 6 && audit_adapter CommonModulusGenerators 2 &&
  audit_adapter CoordinateIndependence 10 && audit_adapter ErdosPrimeSeries 4 && audit_adapter PrimePowerSections 1 &&
  audit_adapter ReplacementSections 3 && audit_adapter ReplacementSectionFamily 6 &&
  audit_adapter ReplacementSectionThresholds 2 && audit_adapter PrescribedSections 1 &&
  audit_adapter CrossBaseRelations 5 && audit_adapter CrossBaseRunGrowth 2 &&
  audit_adapter CrossBaseTwoScale 2 && audit_adapter CrossBaseRepunit 1 && audit_adapter CrossBaseIrrationality 12 && audit_adapter CrossBaseBias 1 && audit_adapter CrossBaseBiasExcess 2 && audit_adapter CrossBaseBiasRunEnd 1 &&
  audit_adapter CrossBaseCoprimeGrid 7 && audit_adapter CrossBaseHalfPeriod 2 &&
  audit_adapter CrossBaseQuarterPeriod 2 && audit_adapter CrossBaseEighthPeriod 2 &&
  audit_adapter CrossBaseOpposite 2 && audit_adapter CrossBaseQuartet 2 &&
  audit_adapter CrossBaseColumn 2 && audit_adapter CrossBaseLayers 2 &&
  audit_adapter CrossBaseOrbit 2 && audit_adapter CrossBaseOrbitBound 1 &&
  audit_adapter CrossBaseSync 1 && audit_adapter CrossBaseRunContext 1 &&
  audit_adapter CrossBaseRace 1 && audit_adapter CrossBaseLocal 3 &&
  audit_adapter CrossBaseFour 3 || exit 1

if [ "${1-}" = "--with-christol" ]; then
  LEAN_PATH="$PROOF_VERIFY_ROOT/christol/build:$LEAN_PATH"
  export LEAN_PATH
  python3 -B research/external/build-christol.py || exit 1
  audit_adapter Christol 3 || exit 1
  audit_adapter CharacteristicZero 6 || exit 1
  audit_adapter PrimeCoefficientTranscendence 3 || exit 1
fi
