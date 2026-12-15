#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
set -euo pipefail
if [[ $# -gt 1 ]]; then
  echo "Usage: bash research/check-digit-fourier.sh [even-snapshot-root]" >&2
  exit 2
fi
cd "$(dirname "$0")/.."
root="$PWD"
out="$(mktemp -d "$root/.lake/digit-fourier.XXXXXX")"
trap 'rm -rf "$out"' EXIT
mkdir -p "$out"/research/external
export LEAN_NUM_THREADS=1
ulimit -s 65520

mods=(DigitProfileTargets DigitAbel DigitProfile DigitOrthogonal DigitParseval)
if [[ $# == 0 ]]; then
  bin="$(lean --print-prefix)/bin"
  "$bin/lean" --version | grep -F 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
  lp="$(lake env printenv LEAN_PATH)"
  export LEAN_PATH="$out:$lp"
  mods+=(DigitArc DigitBoundary DigitFourierTargets DigitLagPolynomial DigitFourier
         DigitModeLower DigitWideArc)
else
  # Verify and reuse only the 295 named modules of the separate --even closure.
  snap="$(cd "$1" && pwd)"
  pin=00d99e5e91e8834282b150493ef43c58dfc0e6b3
  awk '{print $2}' "$snap/sources.sha256" | LC_ALL=C sort > "$out/sources"
  digest="$(shasum -a 256 "$out/sources")"
  test "${digest%% *}" = 5e34c65b064462fb41ebe6cfe746ac0971734f68491b39377dfef71b3dd0612d
  sed -n 's/\.lean$/.olean/p' "$out/sources" > "$out/oleans"
  awk '{print $2}' "$snap/oleans.sha256" | LC_ALL=C sort > "$out/actual"
  diff -u "$out/oleans" "$out/actual"
  git diff --exit-code "$pin" -- $(cat "$out/sources")
  shasum -a 256 --quiet -c "$snap/sources.sha256"
  (cd "$snap" && shasum -a 256 --quiet -c oleans.sha256)
  echo "Verified $pin and snapshot manifests (299 sources, 295 oleans)"
  v="$root/.lake/shiu-check"
  up="$v/source/src/latest"
  prefix="$v/elan/toolchains/leanprover--lean4---v4.33.0"
  bin="$prefix/bin"
  pkg="$up/.lake/packages/BoundedGaps/BoundedGaps"
  test "$(git -C "$up" rev-parse HEAD)" = 8822f7ddef30fadbd92e1c6ab4ed897af356af5e
  test "$(git -C "$pkg" rev-parse HEAD)" = ffbb65c21afc8a36ace67720f1b0df1c63d26bd1
  test "$(git -C "$up/.lake/packages/mathlib" rev-parse HEAD)" = db584cd6d46c92f209a44c0f1c829460d327499d
  (cd "$pkg" && shasum -a 256 --quiet -c "$root/research/primitive-mean-sources.sha256" \
    "$root/research/prime-lag-sources.sha256")
  mkdir -p "$out/RokickiConstant/General"
  for f in "$v"/adapter/build/RokickiConstant/{,General/}*.olean; do
    case "$f" in */ErdosTailOrbit.olean) continue;; esac
    ln -s "$f" "$out/${f#"$v/adapter/build/"}"
  done
  while read -r f; do ln -s "$snap/$f" "$out/$f"; done < "$out/oleans"
  lp="$out:$pkg/.lake/build/lib/lean:$v/adapter/build"
  for d in "$up"/.lake/packages/*/.lake/build/lib/lean "$up"/.lake/packages/*/*/.lake/build/lib/lean; do
    if [[ -d "$d" ]]; then lp="$lp:$d"; fi
  done
  export LEAN_PATH="$lp:$up/.lake/build/lib/lean" LEAN_SYSROOT="$prefix"
  "$bin/lean" --version | grep -F d8b18978322de05a8f3dba51ef03cf5461676c17
  mods+=(DigitFourierTargets DigitLagPolynomial DigitFourier DigitModeLower external/DigitModeLower)
fi
for m in "${mods[@]}"; do
  echo "Fourier $m"
  "$bin/lean" -DautoImplicit=false -R "$root" -o "$out/research/$m.olean" "research/$m.lean"
  "$bin/leanchecker" -v "research.${m//\//.}"
done
