#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
out=$(mktemp -d "$root/.lake/root-discrepancy.XXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research"
case "${1:-4.36}" in
  4.36)
    prefix=$(lean --print-prefix)
    lp=$(lake env printenv LEAN_PATH)
    ;;
  4.33)
    v="$root/.lake/shiu-check"
    up="$v/source/src/latest"
    prefix="$v/elan/toolchains/leanprover--lean4---v4.33.0"
    lp="$v/adapter/build:$up/.lake/build/lib/lean"
    for d in "$up"/.lake/packages/*/.lake/build/lib/lean "$up"/.lake/packages/*/*/.lake/build/lib/lean; do
      if [[ -d "$d" ]]; then lp="$lp:$d"; fi
    done
    ;;
  *) echo "Usage: $0 [4.36|4.33]" >&2; exit 2 ;;
esac
export LEAN_SYSROOT="$prefix" LEAN_PATH="$out:$lp"
ulimit -s 65520
"$prefix/bin/lean" --version
modules=(StammerDiscrepancyTargets StammerDiscrepancy RootDiscrepancyTargets RootDiscrepancy \
    RootPrimeIndex RootAPTransfer RootGridPrefixTargets RootGridPrefix RootGridGrowthTargets RootGridGrowth \
    ConvergentError UnbalancedGridTargets UnbalancedGrid UnbalancedDenominator)
for m in "${modules[@]}"; do
  "$prefix/bin/lean" -DautoImplicit=false -R "$root" -o "$out/research/$m.olean" "research/$m.lean"
  "$prefix/bin/leanchecker" -v "research.$m"
done

# The unconditional closed result uses the unmodified cached Siegel–Walfisz proof on 4.33.
if [[ ${1:-4.36} == 4.33 ]]; then
  mkdir -p "$out/ErdosProblems/Erdos696" "$out/research/external"
  ln -s "$up/.lake/build/lib/lean/ErdosProblems/Erdos6" "$out/ErdosProblems/Erdos6"
  for name in AnalyticDefinitions SiegelWalfiszScales PrimeCounting SiegelWalfisz; do
    m="ErdosProblems/Erdos696/$name"
    "$prefix/bin/lean" -R "$up" -o "$out/$m.olean" "$up/$m.lean"
    "$prefix/bin/leanchecker" -v "${m//\//.}"
  done
  for name in StammerDiscrepancy UnbalancedDenominator; do
    m="research/external/$name"
    "$prefix/bin/lean" -DautoImplicit=false -R "$root" -o "$out/$m.olean" "$m.lean"
    "$prefix/bin/leanchecker" -v "${m//\//.}"
  done
fi
