#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex
set -euo pipefail

cd "$(dirname "$0")/.."
mkdir -p .lake/scratch
mean_build=$(mktemp -d "$PWD/.lake/scratch/least-nonresidue-mean.XXXXXX")
trap 'rm -rf -- "$mean_build"' EXIT
mkdir -p "$mean_build/research"
export LEAN_PATH="$mean_build:$(lake env printenv LEAN_PATH)"
modules=(
  PrimeTupleSelberg PrimeTupleLocalCounts PrimeTupleKernel PrimeTupleKernelCRT
  PrimeTupleGoodKernel LeastNonresidueSmallSieve LeastNonresidueProgression
  PredictionModulusTargets PredictionSpectrumTargets SpectrumTransferTargets
  SpectrumTransferMultiplicity LeastNonresidueLowRank QuadraticCharacterShift
  QuadraticCharacterPrefix LeastNonresidueSmoothPrefix MangoldtReciprocalWindow
  LeastNonresiduePointwise LeastNonresidueSieve LeastNonresidueSieveRange
  LeastNonresidueHighTail LeastNonresidueMiddleTail LeastNonresidueLowTail
  LeastNonresidueMeanTargets LeastNonresidueMean LeastNonresidueFullMean
)
for module in "${modules[@]}"; do
  lean -o "$mean_build/research/$module.olean" "research/$module.lean"
done
"$(lean --print-prefix)/bin/leanchecker" -v research.LeastNonresidueFullMean
