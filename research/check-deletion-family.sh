#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -I -B research/check-deletion-family.py
out=$(mktemp -d "$PWD/.lake/deletion-family.XXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research"
bin="$(lean --print-prefix)/bin"
lp=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$lp"
"$bin/lean" --version
for m in SparseDeletionTargets SparseDeletion DeletionIndependenceTargets \
    DeletionDerivative DeletionGrid DeletionLacunary DeletionLiouville \
    DeletionPairs DeletionSelector DeletionFamily DeletionPathTargets \
    DeletionPath DeletionExchangeTargets DeletionExchange DeletionAlgebraicTargets \
    DeletionHeight DeletionNorm DeletionEvaluation DeletionAffine DeletionSingleStep \
    DeletionBaseline DeletionConvergence DeletionAlgebraic DeletionMahlerTargets \
    DeletionIntegralForm DeletionFormScale DeletionExponent DeletionMahler \
    DeletionOrderTargets DeletionConjugate DeletionLeading DeletionSpecialization \
    DeletionSharpExponent DeletionMaskPoints DeletionOrder DeletionMaskField \
    DeletionRationalTargets DeletionRational DeletionExactTargets DeletionHeightGap \
    DeletionGapBound DeletionPolyEstimate DeletionSeparation DeletionInverse \
    DeletionInverseDegree DeletionNormBound DeletionExact DeletionPatternTargets DeletionPattern \
    DeletionRankTargets DeletionRow DeletionRank DeletionIdealTargets DeletionIdeal \
    DeletionActualTargets DeletionActual; do
  "$bin/lean" -DautoImplicit=false -o "$out/research/$m.olean" "research/$m.lean"
  "$bin/leanchecker" -v "research.$m"
done
cat > "$out/Check.lean" <<'LEAN'
import research.SparseDeletion
import research.DeletionActual
open RokickiConstant.SparseDeletion
#print axioms transferLaw_proof
#print axioms independentGridLaw_proof
#print axioms selector_family
#print axioms primeDeletionLaw_proof
#print axioms pathLaw_proof
#print axioms translatedLaw_proof
#print axioms path_exchange
#print axioms fullSelectorLaw_proof
#print axioms dependenceCriterion_proof
#print axioms mahlerCriterion_proof
#print axioms orderCriterion_proof
#print axioms maskFieldCriterion_proof
#print axioms switchedCriterion_proof
#print axioms rationalCriterion_proof
#print axioms exactCriterion_proof
#print axioms patternLaw_proof
#print axioms patternRankLaw_proof
#print axioms relativeRankLaw_proof
#print axioms patternIdealLaw_proof
#print axioms baseline_transcendental
#print axioms actualMaskLaw_proof
LEAN
"$bin/lean" "$out/Check.lean"
