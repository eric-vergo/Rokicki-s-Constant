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
ulimit -s 65520
for m in AnalyticDefinitions SiegelWalfiszScales PrimeCounting SiegelWalfisz; do
  module="ErdosProblems/Erdos696/$m"
  "$prefix/bin/lean" -R "$up" -o "$out/$module.olean" "$up/$module.lean"
  "$prefix/bin/leanchecker" "${module//\//.}"
done
for module in research/StammerDiscrepancyTargets research/StammerDiscrepancy research/external/StammerDiscrepancy; do
  "$prefix/bin/lean" -DautoImplicit=false -R "$root" -o "$out/$module.olean" "$module.lean"
  "$prefix/bin/leanchecker" -v "${module//\//.}"
done
