#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex
# Use the prepared 4.33 checkout and the local adapter for the fixed-grid inputs.
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
out="$(mktemp -d "$root/.lake/deletion-linear.XXXXXX")"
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
ln -s "$up/.lake/build/lib/lean/ErdosProblems/Erdos6" "$out/ErdosProblems/Erdos6"
for module in "$v"/adapter/build/research/*.olean; do
  name=${module##*/}
  case "$name" in
    StammerDiscrepancy*.olean|DyadicPrimeDeficit*.olean|DyadicGridEscape.olean|ConvergentError.olean|FixedGridLoss.olean|SparseDeletion*.olean|Deletion*.olean) continue;;
  esac
  ln -s "$module" "$out/research/$name"
done
ln -s "$v/adapter/build/research/external/DyadicPrimeRuns.olean" "$out/research/external/DyadicPrimeRuns.olean"
ulimit -s 65520
"$prefix/bin/lean" --version
for m in AnalyticDefinitions SiegelWalfiszScales PrimeCounting SiegelWalfisz; do
  module="ErdosProblems/Erdos696/$m"
  "$prefix/bin/lean" -R "$up" -o "$out/$module.olean" "$up/$module.lean"
  "$prefix/bin/leanchecker" -v "${module//\//.}"
done
for m in StammerDiscrepancyTargets StammerDiscrepancy external/StammerDiscrepancy \
    DyadicPrimeDeficitTargets external/DyadicPrimeDeficit ConvergentError FixedGridLoss \
    DyadicGridEscape external/DyadicGridEscape SparseDeletionTargets DeletionIndependenceTargets \
    DeletionDerivative DeletionGrid DeletionLacunary DeletionLiouville DeletionPairs \
    DeletionSelector DeletionFamily DeletionPathTargets DeletionPath DeletionExchangeTargets \
    DeletionExchange DeletionAlgebraicTargets DeletionBaseline DeletionConvergence \
    DeletionPolynomialTargets DeletionPolynomial DeletionLinear external/DeletionLinear; do
  module="research/$m"
  "$prefix/bin/lean" -DautoImplicit=false -R "$root" -o "$out/$module.olean" "$module.lean"
  "$prefix/bin/leanchecker" -v "${module//\//.}"
done
