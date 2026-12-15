#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
if [[ $# -ne 2 || ! -d "$1" ]]; then
  echo "Usage: bash research/check-prime-mersenne.sh .lake/<even> .lake/<switch-b233efc>|--fresh" >&2
  exit 2
fi
base="$(cd "$1" && pwd -P)"
[[ "$base" == "$root"/.lake/* ]]
out="$(mktemp -d "$root/.lake/prime-mersenne.XXXXXX")"
trap 'rm -rf "$out"' EXIT
mkdir -p "$out"/{research/external,RokickiConstant/General,RokickiConstantPNT,ErdosProblems/Erdos696}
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
(cd "$pkg" && shasum -a 256 --quiet -c "$root/research/primitive-mean-sources.sha256" \
    "$root/research/prime-lag-sources.sha256")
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

# Check upstream source bytes against the pinned commit. No upstream edits.
ln -s "$up/.lake/build/lib/lean/ErdosProblems/Erdos6" "$out/ErdosProblems/Erdos6"
pnt=(RokickiConstantPNT/CharacterSums RokickiConstantPNT/DigitDensity
  RokickiConstantPNT/LeastNonresidue)
upstream=()
for f in AnalyticDefinitions SiegelWalfiszScales PrimeCounting SiegelWalfisz; do
  upstream+=("ErdosProblems/Erdos696/$f")
done
localmods=()
for m in StammerDiscrepancyTargets StammerDiscrepancy external/StammerDiscrepancy \
    RootGridPrefixTargets PrimeTemplateTargets PrimeTemplateWindow PrimeTemplateMean \
    PrimeTemplateCharge PrimeTemplateBudget PrimeTemplateChangeTargets PrimeSwitchTargets \
    PrimeSwitchAverage PrimeSwitchVariation PrimeSwitchDirected PrimeSwitchScale \
    PrimeSwitchPrefix external/PrimeSwitch PrimeSwitchDyadicTargets external/PrimeSwitchDigits; do
  localmods+=("research/$m")
done

# Reconstruct both b233efc receipts from fixed paths, without trusting
# names, digest lists or search paths supplied by a retained directory.
sources=()
objects=()
for m in "${pnt[@]}" "${localmods[@]}"; do
  sources+=("$m.lean")
  objects+=("$m.olean")
done
sources+=(research/check-prime-switch.sh research/check-prime-lag-even-receipts.sh
  research/primitive-mean-sources.sha256 research/prime-lag-sources.sha256)
for m in "${upstream[@]}"; do
  sources+=(".lake/shiu-check/source/src/latest/$m.lean")
  objects+=("$m.olean")
done
verify_sources() {
  shasum -a 256 "${sources[@]}" > "$out/switch-inputs"
  [[ "$(shasum -a 256 "$out/switch-inputs" | cut -d' ' -f1)" == \
    3a3b95470a2096d61299d72da1bcada5808aea7a8c57f4cf884d43060c196bd7 ]]
}
verify_switch() {
  verify_sources
  (cd "$sw" && shasum -a 256 "${objects[@]}") > "$out/switch-objects"
  [[ "$(shasum -a 256 "$out/switch-objects" | cut -d' ' -f1)" == \
    09e491dd4ace57bdf7f182328d1e7f54f377d5588e2ea8c37d90f0000d37e4cc ]]
  echo "Verified b233efc inputs and all 26 object digests"
}

compile() {
  local m="$1"
  echo "Checking $m"
  test ! -e "$out/$m.olean"
  case "$m" in
    ErdosProblems/*)
      git -C "$up" cat-file blob "HEAD:src/latest/$m.lean" | cmp - "$up/$m.lean"
      "$prefix/bin/lean" -j1 -R "$up" -o "$out/$m.olean" "$up/$m.lean" ;;
    *)
      "$prefix/bin/lean" -j1 -DautoImplicit=false -R "$root" \
        -o "$out/$m.olean" "$root/$m.lean" ;;
  esac
}

verify_sources
if [[ "$2" == --fresh ]]; then
  sw="$out"
  for m in "${pnt[@]}" "${upstream[@]}" "${localmods[@]}"; do compile "$m"; done
else
  sw="$(cd "$2" && pwd -P)"
  [[ "$sw" == "$root"/.lake/* ]]
  for f in "${objects[@]}"; do
    [[ -f "$sw/$f" && ! -L "$sw/$f" && ! -e "$out/$f" ]]
    ln -s "$sw/$f" "$out/$f"
  done
fi
verify_switch
newmods=()
for m in PrimeSwitchAffineTargets RootGridPrefix PrimeSwitchUniformTargets \
    PrimeSwitchUniformAgreement PrimeSwitchUniformBlock PrimeSwitchUniformMean \
    PrimeSwitchUniformCharge PrimeSwitchUniformBudget PrimeSwitchUniformScale \
    PrimeSwitchUniformRotation PrimeSwitchUniformOrbit PrimeSwitchUniformNegation \
    PrimeSwitchUniformFamily PrimeSwitchUniformBiasTargets PrimeSwitchUniformConcrete \
    PrimeSwitchUniformBias external/PrimeSwitchUniform PrimeMersenneWeightTargets \
    PrimeMersenneColumn PrimeMersenneThreshold PrimeMersenneWeight PrimeMersenneDiscrepancy \
    PrimeMersenneRange PrimeMersenneExcess PrimeMersenneHeightTargets PrimeMersenneSwitch \
    PrimeMersenneHeight external/PrimeMersenne; do
  newmods+=("research/$m")
  compile "research/$m"
done

# Inspect the combined endpoint itself. Compare every resolved BoundedGaps
# path to the checked manifests and verify the pinned SW and PNT modules.
cat > "$out/CheckImports.lean" <<'LEAN'
import Lean
import research.external.PrimeMersenne

run_cmd do
  for m in (← Lean.getEnv).header.moduleNames do
    if Lean.Name.isPrefixOf `BoundedGaps m || Lean.Name.isPrefixOf `ErdosProblems.Erdos696 m ||
        Lean.Name.isPrefixOf `RokickiConstantPNT m || m == `PrimeNumberTheoremAnd.Wiener then
      IO.println s!"{← Lean.findOLean m}"
LEAN
"$prefix/bin/lean" -j1 -R "$out" "$out/CheckImports.lean" | sort > "$out/resolved"
{
  awk -v base="$pkg/.lake/build/lib/lean/" '{sub(/\.lean$/, ".olean", $2); print base $2}' \
    research/primitive-mean-sources.sha256 research/prime-lag-sources.sha256
  printf '%s\n' "$out"/RokickiConstantPNT/*.olean "$out"/ErdosProblems/Erdos696/*.olean \
    "$up/.lake/build/lib/lean/PrimeNumberTheoremAnd/Wiener.olean"
} | sort > "$out/expected"
diff -u "$out/expected" "$out/resolved"
echo "Checked $(wc -l < "$out/resolved") compiled import paths"
for m in "${newmods[@]}"; do
  "$prefix/bin/leanchecker" -v "${m//\//.}"
done
verify_switch
bash research/check-prime-lag-even-receipts.sh "$base"
