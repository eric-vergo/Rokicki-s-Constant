#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
v="$root/.lake/shiu-check"
up="$v/source/src/latest"
prefix="$v/elan/toolchains/leanprover--lean4---v4.33.0"
pkg="$up/.lake/packages/BoundedGaps/BoundedGaps"
test "$(git -C "$pkg" rev-parse HEAD)" = ffbb65c21afc8a36ace67720f1b0df1c63d26bd1
(cd "$pkg" && shasum -a 256 -c "$root/research/primitive-mean-sources.sha256")
out="$(mktemp -d "$root/.lake/primitive-mean.XXXXXX")"
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research/external"
lp="$out:$pkg/.lake/build/lib/lean:$v/adapter/build"
for d in "$up"/.lake/packages/*/.lake/build/lib/lean "$up"/.lake/packages/*/*/.lake/build/lib/lean; do
  if [[ -d "$d" ]]; then lp="$lp:$d"; fi
done
export LEAN_PATH="$lp:$up/.lake/build/lib/lean" LEAN_SYSROOT="$prefix"
ulimit -s 65520
"$prefix/bin/lean" --version
for m in PrimitiveMeanTargets external/PrimitiveMean PrimeTwistTargets PrimeTwist PrimeTwistMean \
    external/PrimeTwistMean QuarterFamilyTargets QuarterFamily external/QuarterFamily \
    PrimeCompletionTargets PrimeGram PrimeCompletion PrimeRemainderTargets PrimeRemainder \
    external/PrimeRemainder PrimeKernelTargets PrimeKernel PrimeKernelLowerTargets \
    PrimeKernelLower external/PrimeKernelLower \
    PrimeWindowTargets PrimeWindow PrimeCovarianceTargets PrimeCovariance PrimeProbe \
    PrimeExcursionTargets FiniteExcursion PowerScaleTargets PowerCost PowerScale \
    PowerDensityTargets PowerDensity PowerExcursion external/PowerExcursion; do
  "$prefix/bin/lean" -DautoImplicit=false -R "$root" -o "$out/research/$m.olean" "research/$m.lean"
done
"$prefix/bin/leanchecker" --fresh -v research.external.PowerExcursion
