#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
# Requires the prepared Mathlib packages from check-shiu.sh, no project oleans.
set -euo pipefail
cd "$(dirname "$0")/.."
prefix="$PWD/.lake/shiu-check/elan/toolchains/leanprover--lean4---v4.33.0"
pkgs="$PWD/.lake/shiu-check/source/src/latest/.lake/packages"
export LEAN_SYSROOT="$prefix" LEAN_NUM_THREADS=1
"$prefix/bin/lean" --version | grep -F d8b18978322de05a8f3dba51ef03cf5461676c17
git -C "$pkgs/mathlib" rev-parse HEAD | grep -Fx db584cd6d46c92f209a44c0f1c829460d327499d
out=$(mktemp -d "$PWD/.lake/prime-class-finite.XXXXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir "$out/research"
export LEAN_PATH="$out"
for d in mathlib plausible LeanSearchClient importGraph proofwidgets aesop Qq batteries; do
  path="$pkgs/$d/.lake/build/lib/lean"
  test -d "$path" && test ! -e "$path/research" || exit 1
  LEAN_PATH="$LEAN_PATH:$path"
done
ulimit -s 65520
modules=(PrimeBinaryTargets PrimeClassVarianceTargets PrimeClassVarianceProgression
  PrimeClassVarianceDiagonal PrimeClassVarianceShift PrimeClassVariancePair PrimeClassVariance
  PrimeClassEnergyTargets PrimeClassEnergyPair PrimeClassEnergy PrimeClassFiniteCheck)
for m in "${modules[@]}"; do
  echo "checking research.$m"
  "$prefix/bin/lean" -j1 -DautoImplicit=false -DwarningAsError=true -R "$PWD" \
    -o "$out/research/$m.olean" "research/$m.lean" | tee -a "$out/check.log"
done
test "$(grep -c 'depends on axioms:' "$out/check.log")" = 12
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/check.log")" = 12
for m in "${modules[@]}"; do
  "$prefix/bin/leanchecker" -v "research.$m"
done
