# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude (Anthropic)
#
# Check this project's prime-run classification in the same Lean kernel as the public
# bounded-span theorem `MaynardBFT.consecutive_primes` (plby/lean-proofs, Lean v4.33.0).
#
# The upstream checkout, its toolchain and its Mathlib build live in `.lake/shiu-check`
# (set up by `bash research/external/prepare-shiu.sh`). This script never builds,
# patches or downloads anything upstream: it runs the v4.33.0 `lean` binary directly on this
# project's portable modules, against the upstream `.olean` files, and writes its own `.olean`
# files to `.lake/shiu-check/adapter/build`.
#
# Usage: bash research/external/check-shiu.sh
set -u

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT" || exit 1
PROOF_VERIFY_ROOT="$ROOT/.lake/shiu-check"
ELAN_HOME="$PROOF_VERIFY_ROOT/elan"
export PROOF_VERIFY_ROOT ELAN_HOME
LEAN="$ELAN_HOME/toolchains/leanprover--lean4---v4.33.0/bin/lean"
UP="$PROOF_VERIFY_ROOT/source/src/latest"
OUT="$PROOF_VERIFY_ROOT/adapter/build"
if [ "$(git -C "$PROOF_VERIFY_ROOT/source" rev-parse HEAD 2>/dev/null)" != "8822f7ddef30fadbd92e1c6ab4ed897af356af5e" ]; then
  echo "The pinned external source is required. Run bash research/external/prepare-shiu.sh." >&2
  exit 2
fi
mkdir -p "$OUT"

# The options of this project's `lakefile.toml`.
OPTS="-DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3
  -Dpp.unicode.fun=true -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.longLine=true
  -Ddoc.verso=true -Dweak.doc.verso.suggestions=false"

"$LEAN" --version

RESULT="$UP/.lake/build/lib/lean/Util/MaynardTao/BFT/Result.olean"
if [ ! -f "$RESULT" ]; then
  echo "Build the pinned external proof with bash research/external/prepare-shiu.sh." >&2
  exit 2
fi

# The upstream build outputs, including packages that live in a subdirectory of their
# repository (such as `BoundedGaps`).
LEAN_PATH="$OUT"
for d in "$UP"/.lake/packages/*/.lake/build/lib/lean "$UP"/.lake/packages/*/*/.lake/build/lib/lean
do
  [ -d "$d" ] && LEAN_PATH="$LEAN_PATH:$d"
done
LEAN_PATH="$LEAN_PATH:$UP/.lake/build/lib/lean"
export LEAN_PATH

# The project modules imported by the adapter, in dependency order, compiled from the sources of
# this checkout. They need Mathlib and Dirichlet's theorem only.
MODULES="
RokickiConstant/BinaryExpansion.lean
RokickiConstant/Defs.lean
RokickiConstant/General/Normal.lean
RokickiConstant/General/ErrorDistribution.lean
RokickiConstant/General/ResidueRuns.lean
RokickiConstant/General/Quartic.lean
"

# A module is recompiled when its source is newer than its `.olean`, and every module after a
# recompiled one is recompiled too.
stale=0
compile() {
  src="$1"
  base="${src%.lean}"
  olean="$OUT/$base.olean"
  if [ "$stale" = 0 ] && [ -f "$olean" ] && [ "$olean" -nt "$ROOT/$src" ]; then
    echo "== $src (up to date)"
    return 0
  fi
  stale=1
  mkdir -p "$OUT/$(dirname "$base")"
  echo "== $src"
  # shellcheck disable=SC2086
  "$LEAN" $OPTS -R "$ROOT" -o "$olean" -i "$OUT/$base.ilean" "$ROOT/$src"
}

for m in $MODULES; do
  compile "$m" || { echo "FAILED: $m"; exit 1; }
done

echo "== research/external/Shiu.lean"
LOG="$PROOF_VERIFY_ROOT/adapter/Shiu.out"
# shellcheck disable=SC2086
"$LEAN" $OPTS "$ROOT/research/external/Shiu.lean" > "$LOG" 2>&1
status=$?
cat "$LOG"
[ "$status" = 0 ] || { echo "FAILED: research/external/Shiu.lean"; exit 1; }
# Each axiom report must list exactly `propext`, `Classical.choice` and `Quot.sound`.
reports=$(grep -c "depends on axioms" "$LOG")
standard=$(tr -d '\n' < "$LOG" | grep -o "depends on axioms: \[propext, *Classical.choice, *Quot.sound\]" | wc -l)
if [ "$reports" -ne 9 ] || [ "$reports" -ne "$standard" ]; then
  echo "FAILED: expected nine standard reports; found $reports total and $standard standard."
  exit 1
fi
echo "OK: $reports axiom reports, all [propext, Classical.choice, Quot.sound]."
