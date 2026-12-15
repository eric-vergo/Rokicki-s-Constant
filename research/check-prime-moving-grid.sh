#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
if [[ $# -ne 2 || ! -d "$1" ]]; then
  echo "Usage: bash research/check-prime-moving-grid.sh .lake/<even> .lake/<grid-46>|--fresh" >&2
  exit 2
fi
base="$(cd "$1" && pwd -P)"
[[ "$base" == "$root"/.lake/* ]]
out="$(mktemp -d "$root/.lake/prime-moving-grid.XXXXXX")"
trap 'rm -rf "$out"' EXIT
mkdir -p "$out"/{research/external,RokickiConstant/General,RokickiConstantPNT}
export LC_ALL=C

# The receipt guard enforces the pinned source and object maps and rejects links.
bash research/check-prime-lag-even-receipts.sh "$base"
shasum -a 256 "$base/sources.sha256" "$base/oleans.sha256"
find "$base" -name '*.olean' -print > "$out/objects"
while IFS= read -r file; do
  ln -s "$file" "$out/${file#"$base/"}"
done < "$out/objects"

v="$root/.lake/shiu-check"
up="$v/source/src/latest"
prefix="$v/elan/toolchains/leanprover--lean4---v4.33.0"
pkg="$up/.lake/packages/BoundedGaps/BoundedGaps"
test "$(git -C "$up" rev-parse HEAD)" = 8822f7ddef30fadbd92e1c6ab4ed897af356af5e
test "$(git -C "$pkg" rev-parse HEAD)" = ffbb65c21afc8a36ace67720f1b0df1c63d26bd1
test "$(git -C "$up/.lake/packages/mathlib" rev-parse HEAD)" = db584cd6d46c92f209a44c0f1c829460d327499d
(cd "$pkg" && shasum -a 256 --quiet -c "$root/research/primitive-mean-sources.sha256")
for f in "$v"/adapter/build/RokickiConstant/{,General/}*.olean; do
  case "$f" in */ErdosTailOrbit.olean) continue;; esac
  ln -s "$f" "$out/${f#"$v/adapter/build/"}"
done
lp="$out:$pkg/.lake/build/lib/lean:$v/adapter/build"
for d in "$up"/.lake/packages/*/.lake/build/lib/lean "$up"/.lake/packages/*/*/.lake/build/lib/lean; do
  if [[ -d "$d" ]]; then lp="$lp:$d"; fi
done
export LEAN_PATH="$lp:$up/.lake/build/lib/lean" LEAN_SYSROOT="$prefix" LEAN_NUM_THREADS=1
ulimit -s 65520
"$prefix/bin/lean" --version | grep -F d8b18978322de05a8f3dba51ef03cf5461676c17

# Topological order of the extra inputs to proportionalGridLaw_proof.
inputs=(
  RokickiConstantPNT/CharacterSums RokickiConstantPNT/DigitDensity research/PrimeCompletionTargets
  research/PrimitiveMeanTargets research/PrimeTwistTargets research/QuarterFamilyTargets
  research/PrimeRemainderTargets research/PrimeKernelTargets research/PrimeWindowTargets
  research/PrimeExcursionTargets research/RootGridPrefixTargets research/PowerDenominatorTargets
  research/PowerOrderTargets research/PowerGridTargets research/RootGridPrefix research/PowerGrid
  research/PowerDensityTargets research/PrimeWindow research/PrimeCovarianceTargets
  research/PrimeCovariance research/PrimeProbe research/FiniteExcursion research/PowerDensity
  research/PowerScaleTargets research/PowerCost research/PowerScale research/PrimeKernel
  research/PrimeKernelLowerTargets research/PrimeKernelLower research/PowerExcursion
  research/CenteredPeriod research/PowerPeriod research/ProportionalDensity
  research/ProportionalGrid research/external/PrimitiveMean research/PrimeTwist
  research/PrimeTwistMean research/external/PrimeTwistMean research/QuarterFamily
  research/external/QuarterFamily research/PrimeGram research/PrimeCompletion
  research/PrimeRemainder research/external/PrimeRemainder research/external/PrimeKernelLower
  research/external/ProportionalGrid
)
sources=()
objects=()
for m in "${inputs[@]}"; do
  sources+=("$m.lean")
  objects+=("$m.olean")
done
verify_grid_sources() {
  shasum -a 256 "${sources[@]}" > "$out/grid-inputs"
  [[ "$(shasum -a 256 "$out/grid-inputs" | cut -d' ' -f1)" == \
    d97a2130e9459cfa9c4fc63031e9e60a42d1dd7c859590e88bc8a96a66d3c6f4 ]]
}
verify_grid() {
  verify_grid_sources
  (cd "$grid" && shasum -a 256 "${objects[@]}") > "$out/grid-objects"
  [[ "$(shasum -a 256 "$out/grid-objects" | cut -d' ' -f1)" == \
    eff22d8e08b848acd6a84f1d5c198d76d8737776d446ccdcad32e11cc43f30ed ]]
  echo "Verified all 46 proportional-grid sources and objects"
}
compile() {
  local m="$1"
  echo "Checking $m"
  test ! -e "$out/$m.olean"
  "$prefix/bin/lean" -j1 -DautoImplicit=false -R "$root" -o "$out/$m.olean" "$root/$m.lean"
}

verify_grid_sources
if [[ "$2" == --fresh ]]; then
  grid="$out"
  for m in "${inputs[@]}"; do compile "$m"; done
else
  grid="$(cd "$2" && pwd -P)"
  [[ "$grid" == "$root"/.lake/* ]]
  for f in "${objects[@]}"; do
    [[ -f "$grid/$f" && ! -L "$grid/$f" && ! -e "$out/$f" ]]
    ln -s "$grid/$f" "$out/$f"
  done
fi
verify_grid
newmods=()
for m in PrimeMovingGridTargets PrimeMovingGridScale PrimeMovingGridFinite PrimeMovingGrid \
    PrimeMovingGridSeparation external/PrimeMovingGrid; do
  newmods+=("research/$m")
  compile "research/$m"
done

# Inspect the combined endpoint itself. Compare every resolved BoundedGaps
# path to the checked manifests and verify the PNT modules.
cat > "$out/CheckImports.lean" <<'LEAN'
import Lean
import research.external.PrimeMovingGrid

run_cmd do
  for m in (← Lean.getEnv).header.moduleNames do
    if Lean.Name.isPrefixOf `BoundedGaps m || Lean.Name.isPrefixOf `ErdosProblems.Erdos696 m ||
        Lean.Name.isPrefixOf `RokickiConstantPNT m || m == `PrimeNumberTheoremAnd.Wiener then
      IO.println s!"{← Lean.findOLean m}"
LEAN
"$prefix/bin/lean" -j1 -R "$out" "$out/CheckImports.lean" | sort > "$out/resolved"
{
  awk -v base="$pkg/.lake/build/lib/lean/" '{sub(/\.lean$/, ".olean", $2); print base $2}' \
    research/primitive-mean-sources.sha256
  printf '%s\n' "$out"/RokickiConstantPNT/*.olean \
    "$up/.lake/build/lib/lean/PrimeNumberTheoremAnd/Wiener.olean"
} | sort > "$out/expected"
diff -u "$out/expected" "$out/resolved"
echo "Checked $(wc -l < "$out/resolved") compiled import paths"
for m in "${newmods[@]}"; do
  "$prefix/bin/leanchecker" -v "${m//\//.}"
done
verify_grid
bash research/check-prime-lag-even-receipts.sh "$base"
