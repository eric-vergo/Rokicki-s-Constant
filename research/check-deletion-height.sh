#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex
# Generate candidate rows locally, then check all hypotheses in the Lean kernel.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
mkdir -p "$root/.lake/scratch"
out=$(mktemp -d "$root/.lake/scratch/deletion-height.XXXXXX")
trap 'rm -rf -- "$out"' EXIT
mkdir -p "$out/research"
bin="$(lean --print-prefix)/bin"
lp=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$lp"
ulimit -s 65520
"$bin/lean" --version
for m in SparseDeletionTargets DeletionIndependenceTargets DeletionDerivative \
    DeletionGrid DeletionLacunary DeletionLiouville DeletionPairs DeletionSelector \
    DeletionFamily PolynomialHeightTargets PolynomialHeightCertificate PolynomialHeightPrefix \
    PolynomialHeightPrimeInput PolynomialHeightReflection DeletionWitnessTargets DeletionPrefix \
    DeletionSlots DeletionBlocks DeletionIntervals DeletionCertificate; do
  "$bin/lean" -j1 -DautoImplicit=false -R "$root" -o "$out/research/$m.olean" "research/$m.lean"
  "$bin/leanchecker" -v "research.$m"
done
python3 -I -B research/generate-deletion-height.py > "$out/research/DeletionQuadratic.lean"
"$bin/lean" -j1 -DautoImplicit=false -R "$out" -o "$out/research/DeletionQuadratic.olean" \
  "$out/research/DeletionQuadratic.lean"
"$bin/leanchecker" -v research.DeletionQuadratic
cat > "$out/Check.lean" <<'LEAN'
import research.DeletionQuadratic
open RokickiConstant RokickiConstant.SparseDeletion
example (a : ℕ → Prop) : Height.ExcludesHeight (primeReading (selector a)) 2 (2^3690) :=
  quadraticMaskLaw_proof a
#print axioms RokickiConstant.SparseDeletion.quadraticMaskLaw_proof
LEAN
"$bin/lean" "$out/Check.lean"
