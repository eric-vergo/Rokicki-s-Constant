#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
if [[ $# -ne 1 || ! -d "$1" ]]; then
  echo "Usage: bash research/check-prime-lag-linear.sh .lake/<reviewed-even-snapshot>" >&2
  exit 2
fi
base="$(cd "$1" && pwd -P)"
[[ "$base" == "$root"/.lake/* ]]
out="$(mktemp -d "$root/.lake/prime-linear.XXXXXX")"
trap 'rm -rf "$out"' EXIT
mkdir -p "$out"/{research/external,RokickiConstant/General}
export LC_ALL=C

# Require the 299-source receipt at 00d99e5. The caller supplies an already
# replayed overlay. Its object hashes are receipts, not proofs of provenance.
digest="$(shasum -a 256 "$base/sources.sha256")"
test "${digest%% *}" = d5d3acbc834bd986f405aad8d5c6f2f967078f3efd6f2e4edcba0d6899a2234b
awk '$2 ~ /\.lean$/ { sub(/\.lean$/, ".olean", $2); print $2 }' "$base/sources.sha256" |
  sort > "$out/expected"
awk 'NF != 2 || $2 !~ /^[a-zA-Z0-9_\/]+\.olean$/ { exit 1 } { print $2 }' "$base/oleans.sha256" |
  sort > "$out/resolved"
diff -u "$out/expected" "$out/resolved"
test "$(wc -l < "$out/expected")" -eq 295
shasum -a 256 -c "$base/sources.sha256" >/dev/null
(cd "$base" && shasum -a 256 -c oleans.sha256 >/dev/null)
shasum -a 256 "$base/sources.sha256" "$base/oleans.sha256"
while read -r file; do
  test -f "$base/$file" && test ! -L "$base/$file" && test ! -w "$base/$file" || exit 1
  ln -s "$base/$file" "$out/$file"
done < "$out/expected"

v="$root/.lake/shiu-check"
up="$v/source/src/latest"
prefix="$v/elan/toolchains/leanprover--lean4---v4.33.0"
pkg="$up/.lake/packages/BoundedGaps/BoundedGaps"
test "$(git -C "$up" rev-parse HEAD)" = 8822f7ddef30fadbd92e1c6ab4ed897af356af5e
test "$(git -C "$pkg" rev-parse HEAD)" = ffbb65c21afc8a36ace67720f1b0df1c63d26bd1
test "$(git -C "$up/.lake/packages/mathlib" rev-parse HEAD)" = db584cd6d46c92f209a44c0f1c829460d327499d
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
"$prefix/bin/lean" --version
for m in PrimeLagLinearTargets PrimeLagHighBarrier PrimeLagHighTrim PrimeLagHighOffCenterTargets \
    PrimeLagHighOdd PrimeLagHighOffCenter external/PrimeLagLinear external/PrimeLagOffCenter; do
  echo "Checking research/$m"
  test ! -e "$out/research/$m.olean"
  "$prefix/bin/lean" -j1 -DautoImplicit=false -R "$root" \
    -o "$out/research/$m.olean" "$root/research/$m.lean"
  "$prefix/bin/leanchecker" -v "research.${m//\//.}"
done
shasum -a 256 -c "$base/sources.sha256" >/dev/null
(cd "$base" && shasum -a 256 -c oleans.sha256 >/dev/null)
