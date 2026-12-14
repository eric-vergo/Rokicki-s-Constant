#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "$PWD/.lake/ridout.XXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research"
bin="$(lean --print-prefix)/bin"
lp=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$lp"
"$bin/lean" --version
for m in ThirdGridApproximation ThirdGridPrimeClusters ShortPeriodRateTargets \
    FixedGridPrimeClusters GridDenominators ConvergentError ConvergentOddParts \
    RidoutAtTwo RidoutConvergents ShiftedRidoutTargets ShiftedRidout \
    MixedPowerTargets MixedHeight RidoutBoundaryTargets RidoutBoundary RidoutScale \
    RidoutSubspace RothFinitenessTargets RothFiniteness; do
  "$bin/lean" -DautoImplicit=false -o "$out/research/$m.olean" "research/$m.lean"
  "$bin/leanchecker" -v "research.$m"
done
