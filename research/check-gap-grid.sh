#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
#
# One-kernel check using the prepared Shiu environment. This imports
# existing upstream oleans and never modifies the external checkout.
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
v="$root/.lake/shiu-check"
up="$v/source/src/latest"
bin="$v/elan/toolchains/leanprover--lean4---v4.33.0/bin"
test "$(git -C "$up" rev-parse HEAD)" = 8822f7ddef30fadbd92e1c6ab4ed897af356af5e
test "$(git -C "$up/.lake/packages/mathlib" rev-parse HEAD)" = db584cd6d46c92f209a44c0f1c829460d327499d
test "$(git -C "$up/.lake/packages/BoundedGaps" rev-parse HEAD)" = ffbb65c21afc8a36ace67720f1b0df1c63d26bd1
git -C "$up" diff --exit-code HEAD -- Util/MaynardTao
test -f "$up/.lake/build/lib/lean/Util/MaynardTao/BFT/Result.olean"
test -f "$v/adapter/build/RokickiConstant/General/ErdosPrimeSeries.olean"
shasum -a 256 -c research/gap-grid-sources.sha256
out="$(mktemp -d "$root/.lake/gap-grid.XXXXXX")"
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research/external"
lp="$out:$v/adapter/build"
for d in "$up"/.lake/packages/*/.lake/build/lib/lean "$up"/.lake/packages/*/*/.lake/build/lib/lean; do
  if [ -d "$d" ]; then lp="$lp:$d"; fi
done
export LEAN_PATH="$lp:$up/.lake/build/lib/lean"
export LEAN_SYSROOT="${bin%/bin}" PATH="$bin:$PATH" LEAN_NUM_THREADS=1
"$bin/lean" --version

# Assemble an import-light module from whole project declarations. Lean 4.33
# uses the former name StrictMono.range_inj and needs default transparency
# on one convert step. Neither substitution changes a declaration type.
# The other targets in these files are independent of the dyadic proof.
{
  echo 'import RokickiConstant.General.ErdosPrimeSeries'
  echo 'import Mathlib.Algebra.BigOperators.ModEq'
  echo 'import Mathlib.MeasureTheory.Measure.Lebesgue.Basic'
  echo 'open Filter Finset Real MeasureTheory Topology'
  echo 'namespace RokickiConstant.GapModel'
  sed -n '/^noncomputable def primes /p' research/GapSparseModelTargets.lean
  sed -n '/^noncomputable def term /p' research/GapIntervalTargets.lean
  sed -n '/^theorem primes_mono /p' research/GapStageInput.lean
  sed -n '/^def code /p' research/GapLift.lean
  sed -n '/^theorem code_sum /,/^$/p' research/GapCodeSum.lean
  echo 'namespace LiftCount'
  sed -n '/^def near /p' research/GapLiftShell.lean
  sed -n '/^noncomputable def delta /p; /^noncomputable def partialRead /p' research/GapLiftCover.lean
  echo 'end LiftCount'
  echo 'namespace MovingMod'
  echo 'open LiftCount ErdosPrimeSeries'
  sed -n '/^def bounded /,/^$/p' research/GapModLocal.lean
  sed -n '/^def fixedClusters /,/^def finiteRateLaw /{ /^\/-- At logarithmic/,$d; p; }' research/GapModDyadicTargets.lean
  for f in GapModOrder GapModBlock GapModTail; do
    sed -n '/^namespace MovingMod$/,/^end MovingMod$/{
      /^namespace MovingMod$/d; /^end MovingMod$/d; p;
    }' "research/$f.lean"
  done
  sed -n '/^lemma prefix_congr /,/^end MovingMod$/{ /^end MovingMod$/d; p; }' research/GapModPrefix.lean
  for f in GapModGrid GapModDivisor GapModDyadic; do
    sed -n '/^namespace MovingMod$/,/^end MovingMod$/{
      /^namespace MovingMod$/d; /^end MovingMod$/d; p;
    }' "research/$f.lean"
  done
  echo 'end MovingMod'
  echo 'end RokickiConstant.GapModel'
} | sed -e 's/\.range_inj_of_wellFoundedLT /.range_inj /' \
  -e 's/^    convert single_le_sum /    convert! single_le_sum /' > "$out/research/GapModDyadic.lean"

# Concatenate only project modules. Their declarations and proofs are
# unchanged. The existing signed dyadic definition is shared verbatim.
{
  echo 'import research.GapModDyadic'
  echo 'namespace RokickiConstant.GapModel'
  sed -n '/^def dyadic /p' research/GapJointTargets.lean
  echo 'end RokickiConstant.GapModel'
  for f in GapGridTargets GapGridFlat GapGridSigned GapGridOrbit GapGridRational GapGridSharp; do
    sed '/^import /d' "research/$f.lean"
  done
} > "$out/research/GapGridSharp.lean"

{
  echo 'import research.GapGridSharp'
  for f in GapGridUnionTargets GapGridMinorant GapGridUnion; do
    sed '/^import /d' "research/$f.lean"
  done
} > "$out/research/GapGridUnion.lean"

cp research/external/{GapModDyadic,GapGridRigid,GapGridFamily}.lean "$out/research/external/"
cd "$out"
for m in GapModDyadic external/GapModDyadic GapGridSharp external/GapGridRigid GapGridUnion external/GapGridFamily; do
  "$bin/lean" -DautoImplicit=false -o "research/$m.olean" "research/$m.lean"
  "$bin/leanchecker" -v "research.${m//\//.}"
done
