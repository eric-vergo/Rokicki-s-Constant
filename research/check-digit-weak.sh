#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "$PWD/.lake/digit-weak.XXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research"
bin="$(lean --print-prefix)/bin"
"$bin/lean" --version | grep -F 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
lp="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$out:$lp" LEAN_NUM_THREADS=1
ulimit -s 65520
# Include the complete 4.36 Fourier addendum for one independent run.
for m in DigitProfileTargets DigitAbel DigitProfile DigitOrthogonal DigitParseval \
    DigitArc DigitBoundary DigitFourierTargets DigitLagPolynomial DigitFourier \
    DigitModeLower DigitWideArc DigitTauberTargets DigitTauberPolynomial \
    DigitTauberCutoff DigitTauber DigitCesaro DigitPairLimitTargets DigitPairLimit \
    DigitWeakTargets DigitWeakDensity DigitWeakCharacter DigitWeak; do
  echo "Angular $m"
  "$bin/lean" -DautoImplicit=false -R "$PWD" -o "$out/research/$m.olean" "research/$m.lean"
  "$bin/leanchecker" -v "research.$m"
done
