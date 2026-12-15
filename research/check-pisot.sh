#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
#
# The 4.33 check uses the prepared prime-run dependencies from
# research/external/check-shiu.sh. Both checks keep new output isolated.
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
out="$(mktemp -d "$root/.lake/pisot.XXXXXX")"
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research/external"
modules=(PisotTargets PisotFinite PisotRuns Pisot PisotDigitTargets PisotDigits
         PisotGolden PisotFieldTargets PisotField PisotRelationTargets PisotRelation
         PisotPowerTargets PisotPower)
case "${1:-}" in
  4.36)
    bin="$(lean --print-prefix)/bin"
    "$bin/lean" --version | grep -F 'version 4.36.0,'
    export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
    ;;
  4.33)
    v="$root/.lake/shiu-check"
    up="$v/source/src/latest"
    test "$(git -C "$up" rev-parse HEAD)" = 8822f7ddef30fadbd92e1c6ab4ed897af356af5e
    export LEAN_SYSROOT="$v/elan/toolchains/leanprover--lean4---v4.33.0"
    bin="$LEAN_SYSROOT/bin"
    "$bin/lean" --version | grep -F 'version 4.33.0,'
    lp="$out:$v/adapter/build"
    for d in "$up"/.lake/packages/*/.lake/build/lib/lean "$up"/.lake/packages/*/*/.lake/build/lib/lean; do
      if [[ -d "$d" ]]; then lp="$lp:$d"; fi
    done
    export LEAN_PATH="$lp:$up/.lake/build/lib/lean"
    modules+=(external/Shiu external/Pisot external/PisotField external/PisotPower)
    ;;
  *) echo 'Usage: bash research/check-pisot.sh 4.36|4.33' >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
ulimit -s 65520
for m in "${modules[@]}"; do
  echo "Elaborating research/$m"
  "$bin/lean" -DautoImplicit=false -R "$root" -o "$out/research/$m.olean" "research/$m.lean"
  "$bin/leanchecker" -v "research.${m//\//.}"
done
