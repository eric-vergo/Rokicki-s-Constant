#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
set -euo pipefail
if [[ $# -gt 1 || ( $# -eq 1 && ${1:-} != --power && ${1:-} != --square && ${1:-} != --fourth &&
    ${1:-} != --window ) ]]; then
  echo "Usage: bash research/check-prime-lag.sh [--power|--square|--fourth|--window]" >&2
  exit 2
fi
cd "$(dirname "$0")/.."
root="$PWD"
out="$(mktemp -d "$root/.lake/prime-lag.XXXXXX")"
trap 'rm -rf "$out"' EXIT
mkdir -p "$out"/{research/external,RokickiConstant/General,src/research,src/RokickiConstant/General}
v="$root/.lake/shiu-check"
up="$v/source/src/latest"
prefix="$v/elan/toolchains/leanprover--lean4---v4.33.0"
pkg="$up/.lake/packages/BoundedGaps/BoundedGaps"
test "$(git -C "$up" rev-parse HEAD)" = 8822f7ddef30fadbd92e1c6ab4ed897af356af5e
test "$(git -C "$pkg" rev-parse HEAD)" = ffbb65c21afc8a36ace67720f1b0df1c63d26bd1
test "$(git -C "$up/.lake/packages/mathlib" rev-parse HEAD)" = db584cd6d46c92f209a44c0f1c829460d327499d
(cd "$pkg" && shasum -a 256 -c "$root/research/primitive-mean-sources.sha256" \
  "$root/research/prime-lag-sources.sha256")
lp="$out:$pkg/.lake/build/lib/lean:$v/adapter/build"
for d in "$up"/.lake/packages/*/.lake/build/lib/lean "$up"/.lake/packages/*/*/.lake/build/lib/lean; do
  if [[ -d "$d" ]]; then lp="$lp:$d"; fi
done
export LEAN_PATH="$lp:$up/.lake/build/lib/lean" LEAN_SYSROOT="$prefix" LEAN_NUM_THREADS=1
ulimit -s 65520
"$prefix/bin/lean" --version
# Match the exact transitive BoundedGaps imports resolved by this Lean to
# the two manifests. Source hashes do not substitute for kernel replay.
cat > "$out/LagInputs.lean" <<'LEAN'
import Lean
import BoundedGaps.BombieriVinogradov.Proof.MainTheorem

run_cmd do
  for m in (← Lean.getEnv).header.moduleNames do
    if Lean.Name.isPrefixOf `BoundedGaps m then
      IO.println s!"{← Lean.findOLean m}"
LEAN
"$prefix/bin/lean" -j1 -R "$out" "$out/LagInputs.lean" > "$out/inputs"
awk -v base="$pkg/.lake/build/lib/lean/" '{sub(/\.lean$/, ".olean", $2); print base $2}' \
  research/primitive-mean-sources.sha256 research/prime-lag-sources.sha256 | LC_ALL=C sort > "$out/expected"
LC_ALL=C sort "$out/inputs" > "$out/resolved"
diff -u "$out/expected" "$out/resolved"
# Keep the existing adapter read-only. ErdosTailOrbit is built locally.
for f in "$v"/adapter/build/RokickiConstant/{,General/}*.olean; do
  case "$f" in */ErdosTailOrbit.olean) continue;; esac
  ln -s "$f" "$out/${f#"$v/adapter/build/"}"
done

# Compatibility substitutions for the pinned 4.33 Mathlib. The race definitions
# use GapWordNormality only. Their unrelated collision proofs are unnecessary.
src="$out/src/research"
sed 's/import research.PrimeMomentNormality/import research.GapWordNormality/' \
  research/PrimeRaceTargets.lean > "$src/PrimeRaceTargets.lean"
for m in DiagonalMass RaceLattice; do
  sed -e '5i\
import research.external.PrimeLagCompat
' -e 's/Nat.squarefree_prod_primeFactors/lag_radical/' \
    -e 's/Nat.modEq_and_modEq_iff_modEq_lcm/lag_lcm/' \
    -e 's/Finset.prod_le_prod₀/Finset.prod_le_prod/' "research/$m.lean" > "$src/$m.lean"
done
for m in PrimeTupleHarmonic PrimeTupleKernelCRT; do
  sed -e 's/prod_le_prod₀/prod_le_prod/' -e 's/prod_le_one₀/prod_le_one/' \
    "research/$m.lean" > "$src/$m.lean"
done
for m in PrimeTripleSupport PrimeTupleUpperBound; do
  sed -e 's/prod_le_prod₀/Finset.prod_le_prod/' \
    -e "s/Nat.coprime_div_gcd_of_squarefree hd'/Nat.coprime_div_gcd_of_squarefree hd' hh.ne'/" \
    "research/$m.lean" > "$src/$m.lean"
done
for m in RaceCorrelationCRT RacePrimeCount RaceCorrelation; do
  sed -e 's/ite_eq_left/if_pos/' -e 's/ite_eq_right/if_neg/' \
    -e 's/\[add_apply, intCoe_apply\]/[ArithmeticFunction.add_apply, intCoe_apply]/' \
    "research/$m.lean" > "$src/$m.lean"
done
for m in RokickiConstant/General/ErdosTailOrbit research/PrimeGapDensity research/GapTailScale; do
  sed '/convert .* using 1$/s/$/ <;> try rfl/' "$m.lean" > "$out/src/$m.lean"
done

check_module() {
  local m="$1" dir="$root"
  if [[ -f "$out/src/$m.lean" ]]; then dir="$out/src"; fi
  echo "Checking $m"
  "$prefix/bin/lean" -j1 -DautoImplicit=false -R "$dir" -o "$out/$m.olean" "$dir/$m.lean"
}
check_module RokickiConstant/General/ErdosTailOrbit
for m in GapWordNormality external/PrimeLagCompat \
    PrimeRaceTargets PrimeRaceEnergy RaceLowerBoundTargets TwistedDivisorTargets \
    RamanujanRaceTargets RaceShiftTargets RaceProjectionTargets RaceShellTargets ShellShiftTargets \
    RaceCorrelationTargets ShellProgressionTargets RacePrimeCountTargets DivisorBudgetTargets \
    MeanProgressionTargets RaceBVTargets RaceLogTargets FoldedMassTargets MassFloorTargets \
    DiagonalMass RaceLowerBound TwistedDivisor RamanujanRace MassConvolution HarmonicFloor \
    FoldedMass MassFloor RaceLogCost RacePrimeCount RaceLatticeTargets RaceLattice DivisorBudget \
    RaceProjection RaceShift ShellShift RaceCorrelationCRT RaceCorrelation ShellProgression \
    MeanProgression RaceBV RaceLog PrimeTupleSelberg PrimeTupleLocalCounts PrimeTupleKernel \
    PrimeTupleKernelCRT PrimeTupleGoodKernel PrimeTupleColoring PrimeTupleHarmonic \
    PrimeTupleCollisions PrimeTupleDenominator PrimeTupleSieveAsymptotic GapWheelTargets \
    PrimeGapDensity PrimeGapSieveRate PrimeTupleUpperBound GapCarryTargets GapCarry \
    GapCarryMeanTargets GapCarryMean GapMeanScaleTargets GapPrimeScale GapTailScale GapMeanScale \
    GapIntensityTargets PrimePairBandTargets PrimeTripleTargets PrimeTripleSupport \
    PrimeTripleUniform PrimeTripleLoss PrimeTripleCount GapIntensity GapSmallTailTargets \
    PrimeTripleMoment PrimeLagTargets PrimeLagShellTargets PrimeLagFinite PrimeLagWindow \
    PrimeLagBalance PrimeLagEnergy PrimeLagScale PrimeLagCost PrimeLagShell PrimeLag \
    external/PrimeLagBV external/PrimeLag PrimeLagRealTargets PrimeLagReal external/PrimeLagReal; do
  check_module "research/$m"
done
target=research.external.PrimeLagReal
if [[ ${1:-} == --power || ${1:-} == --square || ${1:-} == --fourth || ${1:-} == --window ]]; then
  sed 's/one_le_prod₀/one_le_prod/g' research/PrimeMovingTuple.lean > "$src/PrimeMovingTuple.lean"
  for m in GapThinTargets PrimeMovingTuple PrimeDifferenceCutoff PrimeLagPowerTargets \
      PrimeLagLoss PrimeLagTuples PrimeLagForward PrimeLagWindowPower PrimeLagPowerBridgeTargets \
      PrimeLagCap PrimeLagPowerEnergy PrimeLagPower external/PrimeLagPower \
      PrimeLagPowerPrefixTargets external/PrimeLagPowerPrefix; do
    check_module "research/$m"
  done
  target=research.external.PrimeLagPowerPrefix
fi
if [[ ${1:-} == --square || ${1:-} == --fourth || ${1:-} == --window ]]; then
  for m in PrimeLagSquareTargets PrimeLagWeighted PrimeLagSquare PrimeLagProjection \
      PrimeLagShift PrimeLagSixth external/PrimeLagSquare PrimeLagUnitTargets PrimeLagShared \
      PrimeLagFactors PrimeLagUnitBlocks PrimeLagUnit PrimeLagMassTargets PrimeLagMainTargets \
      PrimeLagErrorTargets PrimeLagAnchorTargets PrimeLagSplit PrimeLagPartial PrimeLagMass \
      PrimeLagTurn PrimeLagDivisors PrimeLagAtom PrimeLagRepeated PrimeLagSideScale PrimeLagCenter \
      PrimeLagTestTargets PrimeLagAnchor PrimeLagTwoTest PrimeLagOscillation PrimeLagTestError \
      PrimeLagMajorTargets PrimeLagMajor PrimeLagTerms PrimeLagReindex PrimeLagAssemble \
      PrimeLagMain PrimeLagSide PrimeLagSideBound external/PrimeLagQuadratic \
      PrimeLagQuadraticPrefixTargets external/PrimeLagQuadraticPrefix external/PrimeLagAll; do
    check_module "research/$m"
  done
  target=research.external.PrimeLagAll
fi
if [[ ${1:-} == --fourth || ${1:-} == --window ]]; then
  for m in PrimeLagFourthTargets PrimeLagFourth PrimeLagBandTargets PrimeLagCapSlotsTargets \
      PrimeLagCapSlots external/PrimeLagFourth PrimeLagBandLocalTargets PrimeLagBandCount \
      PrimeLagBandGeneric PrimeLagBandCoeff PrimeLagBandLocal PrimeLagBandSlotsTargets \
      PrimeLagBandCRT PrimeLagBandTranspose PrimeLagBandSlots PrimeLagBandTail PrimeLagBandExpansion \
      PrimeLagBandSignTargets PrimeLagBandRow PrimeLagBandPair PrimeLagBandDistinct PrimeLagBandSign \
      PrimeLagBandLabelTargets PrimeLagBandPattern PrimeLagBandEvent PrimeLagBandMassTargets \
      PrimeLagBandHarmonic PrimeLagBandPartition PrimeLagBandSupport PrimeLagBandEuler \
      PrimeLagBandPositive PrimeLagBandMass external/PrimeLagFourthCheck; do
    check_module "research/$m"
  done
  target=research.external.PrimeLagFourthCheck
fi
if [[ ${1:-} == --window ]]; then
  for m in PrimeLagBandGlobalTargets PrimeLagFourthPrefixTargets PrimeLagTensorTargets \
      PrimeLagBandAnchorTargets PrimeLagBandEnvelope PrimeLagBandRestrict \
      PrimeLagBandSumTargets PrimeLagBandAnchor PrimeLagBandClassTargets \
      PrimeLagBandRateTargets PrimeLagBandWeight PrimeLagBandVisibleTargets PrimeLagBandClass \
      PrimeLagBandCoeffTargets PrimeLagBandOrient PrimeLagBandCost PrimeLagBandGlobal \
      PrimeLagBandMomentTargets PrimeLagBandPulse PrimeLagBandTuple PrimeLagBandSum \
      PrimeLagBandLoss PrimeLagBandSplit PrimeLagBandTensor PrimeLagBandWindowTargets \
      PrimeLagBandAtom PrimeLagBandVisible PrimeLagBandMultiplicity \
      PrimeLagBandCovarianceTargets PrimeLagBandCollect PrimeLagBandFew PrimeLagBandMany \
      PrimeLagBandCovariance PrimeLagBandSamples PrimeLagBandMoment PrimeLagBandTaper \
      PrimeLagBandCompare PrimeLagBandCap PrimeLagBandError PrimeLagBandDepth PrimeLagBandRate \
      PrimeLagBandRaw external/PrimeLagBandRate PrimeLagBandShort PrimeLagBandSide \
      PrimeLagBandWindowSplit external/PrimeLagBandSide PrimeLagBandCenter \
      PrimeLagBandParameterTargets PrimeLagBandShiftTargets PrimeLagBandWindow \
      PrimeLagBandLattice PrimeLagBandMixed \
      PrimeLagBandWidth external/PrimeLagBandWindow PrimeLagBandSquared \
      external/PrimeLagBandWidth PrimeLagBandNormalize PrimeLagBandProjection \
      external/PrimeLagFourThirds external/PrimeLagFourthPrefix \
      external/PrimeLagBandControls external/PrimeLagBandCheck; do
    check_module "research/$m"
  done
  target=research.external.PrimeLagBandCheck
fi
"$prefix/bin/leanchecker" --fresh -v "$target"
