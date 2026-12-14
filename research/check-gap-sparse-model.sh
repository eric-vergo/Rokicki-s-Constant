#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "$PWD/.lake/gap-sparse.XXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research"
bin="$(lean --print-prefix)/bin"
lp=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$lp"
"$bin/lean" --version
for m in GapSparseModelTargets GapWheelTargets PrimeGapDensity GapStageTargets GapStageInput \
    GapBoundedChain GapPackTargets GapLift GapSlots GapIntervalTargets GapInterval \
    GapLevelTargets GapLevels GapScheduleTargets GapScales GapSchedule GapIndex \
    GapGroupTargets GapGroup GapOutputTargets GapCodeSum GapGroupOutput GapOutput GapVirtual \
    GapCandidateTargets GapLocalBounds GapRealizes GapLocalStep GapCandidate GapEditCount \
    GapEvents GapCount GapSparseModel GapModelDigits GapCoordinateTargets GapCoordinate \
    GapCoordinateRecovery GapJointTargets GapNondyadic GapHighBits GapJoint; do
  "$bin/lean" -DautoImplicit=false -o "$out/research/$m.olean" "research/$m.lean"
  "$bin/leanchecker" -v "research.$m"
done
cat > "$out/Check.lean" <<'LEAN'
import research.GapJoint
open RokickiConstant.GapModel
#print axioms stageInputLaw_proof
#print axioms boundedChainLaw_proof
#print axioms slotLaw_proof
#print axioms commonLiftLaw_proof
#print axioms levelsLaw_proof
#print axioms scheduleLaw_proof
#print axioms Schedule.partitionLaw_proof
#print axioms Schedule.Partition.outputLaw_proof
#print axioms Schedule.Partition.candidateLaw_proof
#print axioms Schedule.Partition.countLaw_proof
#print axioms intervalLaw_proof
#print axioms sparseModelLaw_proof
#print axioms exists_rat_off_grid
#print axioms eventuallyEq_of_high
#print axioms frequent_changes
#print axioms jointSparseLaw_proof
LEAN
"$bin/lean" "$out/Check.lean"
