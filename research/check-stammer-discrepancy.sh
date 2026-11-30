#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
out="$(mktemp -d "$root/.lake/stammer-discrepancy.XXXXXX")"
trap 'rm -rf "$out"' EXIT
mkdir -p "$out"/{ErdosProblems/Erdos696,research/external}
v="$root/.lake/shiu-check"
up="$v/source/src/latest"
prefix="$v/elan/toolchains/leanprover--lean4---v4.33.0"
lp="$out:$v/adapter/build"
for d in "$up"/.lake/packages/*/.lake/build/lib/lean "$up"/.lake/packages/*/*/.lake/build/lib/lean; do
  if [[ -d "$d" ]]; then lp="$lp:$d"; fi
done
export LEAN_PATH="$lp:$up/.lake/build/lib/lean" LEAN_SYSROOT="$prefix"
# Lean resolves module roots in the first matching directory.
ln -s "$up/.lake/build/lib/lean/ErdosProblems/Erdos6" "$out/ErdosProblems/Erdos6"
for module in "$v"/adapter/build/research/*.olean; do
  name=${module##*/}
  case "$name" in StammerDiscrepancy*.olean|DyadicPrimeDeficit*.olean|DyadicGridEscape.olean|ConvergentError.olean|FixedGridLoss.olean|GrowingGrid*.olean|BaseGrid*.olean|PrimePowerGridEscape.olean|BaseSix*.olean|PureDyadicApproximation.olean|PrimeThresholdRemainders.olean|ThresholdDecoding*.olean|ThresholdPrefixCertificate.olean|ThresholdHorizon*.olean|GrowingThreshold*.olean|UniformThresholdDecoding.olean|PowerThresholdDecoding.olean|PrimeSeriesTailBound.olean) continue;; esac
  ln -s "$module" "$out/research/$name"
done
ln -s "$v/adapter/build/research/external/DyadicPrimeRuns.olean" "$out/research/external/DyadicPrimeRuns.olean"
ulimit -s 65520
for m in AnalyticDefinitions SiegelWalfiszScales PrimeCounting SiegelWalfisz; do
  module="ErdosProblems/Erdos696/$m"
  "$prefix/bin/lean" -R "$up" -o "$out/$module.olean" "$up/$module.lean"
  "$prefix/bin/leanchecker" "${module//\//.}"
done
for module in research/StammerDiscrepancyTargets research/StammerDiscrepancy research/external/StammerDiscrepancy \
    research/DyadicPrimeDeficitTargets research/external/DyadicPrimeDeficit \
    research/ConvergentError research/FixedGridLoss research/DyadicGridEscape research/external/DyadicGridEscape \
    research/GrowingGridTargets research/GrowingGrid research/external/GrowingGrid \
    research/PrimeThresholdRemainders research/ThresholdDecodingTargets research/ThresholdDecoding \
    research/PrimeSeriesTailBound research/ThresholdPrefixCertificate research/UniformThresholdDecoding \
    research/GrowingThresholdTargets research/GrowingThresholdDecoding research/PowerThresholdDecoding \
    research/external/ThresholdPrimeBins research/external/GrowingThresholdDecoding \
    research/ThresholdHorizonTargets research/ThresholdHorizon research/ThresholdHorizonEight research/external/ThresholdHorizon \
    research/BaseGridEscapeTargets research/BaseGridEscape research/BaseGridDenominators \
    research/BaseGridDensity research/PrimePowerGridEscape research/external/BaseGridEscape \
    research/PureDyadicApproximation research/BaseSixResidues research/BaseSixHandCheck; do
  "$prefix/bin/lean" -DautoImplicit=false -R "$root" -o "$out/$module.olean" "$module.lean"
  "$prefix/bin/leanchecker" -v "${module//\//.}"
done
