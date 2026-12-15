#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "$PWD/.lake/smooth.XXXXXX")
trap 'rm -rf "$out"' EXIT
bin="$(lean --print-prefix)/bin"
lp=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$lp" LEAN_NUM_THREADS=1
"$bin/lean" --version
for m in RokickiConstant/{BinaryExpansion,Defs,General/Expansion,PartialSums,Chi4,EulerProduct} \
    RokickiConstant/{CharacterSums,General/EulerProduct,General/CharacterSums,General/Irrational,General/Decoding} \
    research/{PrimeCompletion,PrimitiveMean,PrimeTwist,QuarterFamily,PrimeRemainder,PrimeKernel}Targets \
    research/{PrimeWindow,PrimeExcursion,RootGridPrefix,PowerDenominator,PowerOrder,PowerGrid}Targets \
    research/{PowerRate,MixedPower,WideOrder,WeightedResidual}Targets \
    research/{SmoothPackingTargets,SmoothBins,SmoothPacking,SmoothCount} \
    research/{SmoothModelTargets,SmoothModel,SmoothBridgeTargets,SmoothBridge} \
    research/{SmoothExampleTargets,SmoothExample}; do
  mkdir -p "$out/$(dirname "$m")"
  echo "Elaborating $m"
  "$bin/lean" -DmaxHeartbeats=800000 -DautoImplicit=false -R "$PWD" -o "$out/$m.olean" "$m.lean"
done
for m in SmoothPackingTargets SmoothBins SmoothPacking SmoothCount \
    SmoothModelTargets SmoothModel SmoothBridgeTargets SmoothBridge \
    SmoothExampleTargets SmoothExample; do
  "$bin/leanchecker" -v "research.$m"
done
