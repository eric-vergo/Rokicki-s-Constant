#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d "$PWD/.lake/two-square-dilation.XXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir -p "$out"/{research,RokickiConstant/General,RokickiConstantPNT}
bin="$(lean --print-prefix)/bin"
"$bin/lean" --version | grep -F 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
lp="$(lake env printenv LEAN_PATH)"
export LEAN_PATH="$out:$lp" LEAN_NUM_THREADS=1
ulimit -s 65520
mods=(RokickiConstant/BinaryExpansion RokickiConstant/General/Expansion
      RokickiConstant/PartialSums RokickiConstant/General/TwoSquares
      RokickiConstant/Defs RokickiConstant/Chi4
      RokickiConstantPNT/CharacterSums RokickiConstantPNT/DigitDensity
      research/TwoSquareParityTargets research/TwoSquareReciprocals
      research/TwoSquareDoubling research/TwoSquarePacking)
new=(research/TwoSquareDilationTargets research/TwoSquareDyadicMass
     research/TwoSquareDilationStep research/TwoSquareDilation
     research/TwoSquareBinCounts research/TwoSquareBin)
git diff --exit-code 9664aa6 -- "${mods[@]/%/.lean}"
for m in "${mods[@]}" "${new[@]}"; do
  echo "Checking $m"
  "$bin/lean" -j1 -DautoImplicit=false -R "$PWD" -o "$out/$m.olean" "$m.lean"
done
for m in "${new[@]}"; do
  "$bin/leanchecker" -v "${m//\//.}"
done
