#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex
#
# Fetch the isolated 4.33 proof environment and build the pinned bounded-span theorem.
# Run from the research checkout. This optional check downloads several gigabytes.
set -euo pipefail

project=$(git rev-parse --show-toplevel)
verify="$project/.lake/shiu-check"
revision=8822f7ddef30fadbd92e1c6ab4ed897af356af5e
upstream=https://github.com/plby/lean-proofs.git
mkdir -p "$verify"/{tmp,cache,elan}
export ELAN_HOME="$verify/elan"
export XDG_CACHE_HOME="$verify/cache"
export MATHLIB_CACHE_DIR="$verify/cache/mathlib"
export TMPDIR="$verify/tmp/"
export GIT_TERMINAL_PROMPT=0
export PYTHONDONTWRITEBYTECODE=1

if [[ ! -d "$verify/source/.git" ]]; then
  git clone --no-checkout --depth=1 --filter=blob:none "$upstream" "$verify/source"
  git -C "$verify/source" sparse-checkout set src/latest
  git -C "$verify/source" fetch --depth=1 origin "$revision"
  git -C "$verify/source" checkout --detach "$revision"
fi
if [[ $(git -C "$verify/source" rev-parse HEAD) != "$revision" ]]; then
  echo "The isolated proof checkout is at a different revision." >&2
  exit 1
fi
cd "$verify/source/src/latest"
elan toolchain install "$(cat lean-toolchain)"
lake env lean --version
# Lake fetches the revisions in the shipped manifest. Apply the compatibility patches
# declared by its pinned lakefile, allowing for a patch already applied by a Lake hook.
python3 - <<'PY'
from pathlib import Path
import re
import subprocess

for name, filename in re.findall(r'\("([^"]+)", "([^"]+\.patch)"\)', Path('lakefile.lean').read_text()):
    package = Path('.lake/packages') / name
    patch = (Path('patches') / filename).resolve()
    command = ['git', '-C', str(package), 'apply']
    if subprocess.run(command + ['--check', str(patch)], capture_output=True).returncode == 0:
        subprocess.run(command + [str(patch)], check=True)
    else:
        subprocess.run(command + ['--reverse', '--check', str(patch)], check=True)
PY
lake exe cache get
lake build Util.MaynardTao.BFT.Result PrimeNumberTheoremAnd.Wiener
lake env lean Util/MaynardTao/BFT/Result.lean
