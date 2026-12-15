#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex
# Optional --prepare fetches the pinned sources and builds the external closure.
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
base="$root/.lake/scratch/tau437"
mkdir -p "$base"
cd "$base"
test "$PWD" = "$(pwd -P)"
export HOME="$base/home" ELAN_HOME="$base/elan" LAKE_HOME="$base/lake"
export XDG_DATA_HOME="$base/data" XDG_CONFIG_HOME="$base/config" XDG_STATE_HOME="$base/state"
export XDG_CACHE_HOME="$base/cache" XDG_RUNTIME_DIR="$base/run" TMPDIR="$base/tmp"
export MATHLIB_CACHE_DIR="$base/mathlib-cache" GIT_CONFIG_GLOBAL=/dev/null
export GIT_CONFIG_NOSYSTEM=1 GIT_TERMINAL_PROMPT=0 LEAN_NUM_THREADS=1
unset LEAN_PATH LEAN_SRC_PATH LAKE_PACKAGES_DIR
mkdir -p home elan lake data config state cache run tmp mathlib-cache
case "$(uname -s)-$(uname -m)" in
  Darwin-arm64)
    platform=darwin_aarch64
    sha=38509fdc22fe9a8f8d766faee8a209b982e26496b161bddc4dc111fbe3f369de ;;
  Darwin-x86_64)
    platform=darwin
    sha=7a23bfec26c3599a100850c47ed749572ca35b6221f53c6f3b676d23c62034eb ;;
  Linux-x86_64)
    platform=linux
    sha=21f6c1950765a2fcfd34d9925904fe0032f85ca0601df147037b38b3fe0a1ce6 ;;
  Linux-aarch64)
    platform=linux_aarch64
    sha=84b96ca8e0575f60294697b828aec80dd9f65f66e0c6025938d3add7e07b0048 ;;
  *) echo "No pinned release archive for this platform." >&2; exit 1 ;;
esac
case "${1-}" in
  --prepare|--joint|--wide|--shifts|--cluster|--shared|--far|--layers|--smooth|"") ;;
  *) echo "Usage: bash research/check-mixed-native.sh [--prepare|--joint|--wide|--shifts|--cluster|--shared|--far|--layers|--smooth]" >&2; exit 1 ;;
esac
name="lean-4.37.0-rc2-$platform"
export LEAN_SYSROOT="$base/$name"
export PATH="$LEAN_SYSROOT/bin:$PATH"
export TAUSHA=22551463964c5558f34eb05c0bf847b3daa36760
export MATHSHA=a7bad5ae42e320dcf36ebf887120108d5239c727
if [[ ${1-} = --prepare && ! -d "$LEAN_SYSROOT" ]]; then
  file="$name.tar.zst"
  if [[ ! -f "$file" ]]; then
    curl --retry 3 --proto '=https' -fsSL \
      "https://github.com/leanprover/lean4/releases/download/v4.37.0-rc2/$file" -o "$file.tmp"
    mv "$file.tmp" "$file"
  fi
  echo "$sha  $file" | shasum -a 256 -c -
  zstd -dc "$file" | tar -xf -
fi
bin="$LEAN_SYSROOT/bin"
"$bin/lean" --version | grep -F 97c12b4b3a30da846df0acb6ea9bedffa21428ea
python3 -I -B "$root/research/prepare-mixed-native.py" "$@"
if [[ ${1-} = --joint || ${1-} = --wide || ${1-} = --shifts || ${1-} = --cluster || ${1-} = --shared || ${1-} = --far || ${1-} = --layers || ${1-} = --smooth ]]; then
  ulimit -s 65520
  exec python3 -I -B "$root/research/check-joint-native.py" "$1"
fi
out=$(mktemp -d "$base/tmp/check.XXXXXX")
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$base/build:$(cat libpath)"
ulimit -s 65520
for m in RokickiConstant/{BinaryExpansion,Defs,General/Expansion,PartialSums,Chi4,EulerProduct} \
    RokickiConstant/{CharacterSums,General/EulerProduct,General/CharacterSums,General/Irrational} \
    research/{MixedPowerTargets,MixedHeight,MixedPower,MixedReturnTargets,MixedReturn,ConvergentError,RidoutAtTwo} \
    research/{ShiftedRidoutTargets,ShiftedRidout,RidoutBoundaryTargets,RidoutBoundary} \
    research/{RidoutScale,RidoutSubspace,RothFinitenessTargets,RothFiniteness} \
    research/external/{MixedSubspaceTargets,MixedStrip,MixedNorm,MixedForms,MixedHyperplane} \
    research/external/{MixedLocalTargets,MixedLocal,MixedConsequences,MixedSubspace} \
    research/{DyadicRepeatTargets,DyadicRepeat,BlockSumTargets,BlockSum} \
    research/{CarryBlockTargets,CarryResidual,CarryBlock,CarryTileTargets,CarryTile} \
    research/{MixedSpacingTargets,MixedJointTargets,MixedShiftSize} \
    research/external/{DyadicRepeat,BlockSum,CarryBlock,MixedShiftSize}; do
  mkdir -p "$out/$(dirname "$m")"
  echo "Elaborating $m"
  "$bin/lean" -DautoImplicit=false -R "$root" -o "$out/$m.olean" "$root/$m.lean"
done
cat > "$out/CheckMixed.lean" <<'LEAN'
import research.external.DyadicRepeat
import research.external.BlockSum
import research.external.CarryBlock
import research.external.MixedShiftSize
import research.CarryTile
import research.RidoutBoundary
LEAN
"$bin/lean" -R "$out" -o "$out/CheckMixed.olean" "$out/CheckMixed.lean"
"$bin/lean" --run "$root/research/check-carry-block.lean"
"$bin/leanchecker" --fresh -v CheckMixed
