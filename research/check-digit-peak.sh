#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
if [[ $# -ne 1 || ! -d "$1" ]]; then
  echo "Usage: bash research/check-digit-peak.sh .lake/<reviewed-even-snapshot>" >&2
  exit 2
fi
base="$(cd "$1" && pwd -P)"
[[ "$base" == "$root"/.lake/* ]]
out="$(mktemp -d "$root/.lake/digit-peak.XXXXXX")"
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
mods=(RokickiConstantPNT/CharacterSums RokickiConstantPNT/DigitDensity
  RokickiConstantPNT/LeastNonresidue)
for m in DigitProfileTargets DigitAbel DigitProfile DigitOrthogonal DigitParseval \
    DigitFourierTargets DigitLagPolynomial DigitFourier DigitModeLower external/DigitModeLower \
    DigitPeakTargets DigitPeakSequenceTargets DigitPeakPhase DigitPeakAdjacent DigitPeakLocal \
    DigitPeakSigned DigitPeakRaw DigitPeakSequence external/DigitPeak; do
  mods+=("research/$m")
done
for m in "${mods[@]}"; do
  echo "Checking $m"
  test ! -e "$out/$m.olean"
  "$prefix/bin/lean" -j1 -DautoImplicit=false -R "$root" \
    -o "$out/$m.olean" "$root/$m.lean"
done
for m in "${mods[@]}"; do
  "$prefix/bin/leanchecker" -v "${m//\//.}"
done
bash research/check-prime-lag-even-receipts.sh "$base"
