#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
set -euo pipefail
# Source the checked shell proof to retain its private output directory, compiler,
# guards and exit cleanup. It completes all 19 fresh and stock checks first.
shell="$(dirname "$0")/check-prime-word-shell.sh"
[[ "$(shasum -a 256 "$shell" | cut -d' ' -f1)" == \
  2e051dbf01734e403af3ee70f11c8a860b8936f8ce35179acd57b75faf80032c ]]
source "$shell"

gainmods=()
for m in PrimeWordLoopTargets PrimeWordVisitTargets PrimeWordHeight PrimeWordVisit \
    PrimeWordInherit PrimeWordVisitCost PrimeWordVisitBound PrimeWordReturn PrimeWordGain \
    external/PrimeWordReturn PrimeWordLoopWindowTargets PrimeWordLoopWalkTargets \
    PrimeWordLoopWindow PrimeWordLoopWalk PrimeWordLoopCut PrimeWordLoopExcursion \
    PrimeWordLoopBranch PrimeWordLoopBinary PrimeWordLoop external/PrimeWordGain; do
  gainmods+=("research/$m")
  compile "research/$m"
done

# The added finite and first-visit proofs must leave the external import set unchanged.
sed 's/^import research.external.PrimeWordSix$/import research.external.PrimeWordGain/' \
  "$out/CheckImports.lean" > "$out/CheckGain.lean"
grep -qxF 'import research.external.PrimeWordGain' "$out/CheckGain.lean"
"$prefix/bin/lean" -j1 -R "$out" "$out/CheckGain.lean" | sort > "$out/gain-imports"
diff -u "$out/expected" "$out/gain-imports"
echo "Checked $(wc -l < "$out/gain-imports") compiled import paths for the combined theorem"
for m in "${gainmods[@]}"; do
  "$prefix/bin/leanchecker" -v "${m//\//.}"
done
verify_switch
bash research/check-prime-lag-even-receipts.sh "$base"
