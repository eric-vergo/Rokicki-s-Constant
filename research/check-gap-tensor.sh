#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .lake/scratch
objects=$(mktemp -d "$PWD/.lake/scratch/gap-tensor.XXXXXXXX")
trap 'rm -rf -- "$objects"' EXIT
mkdir "$objects/research"
export LEAN_PATH="$objects:$(lake env printenv LEAN_PATH)"
lean_bin="$(lean --print-prefix)/bin"
for name in GapTensorTargets GapTensor ErdosResidueTargets GapCarryTargets GapTensorPackets; do
  "$lean_bin/lean" -DautoImplicit=false -R "$PWD" \
    -o "$objects/research/$name.olean" "research/$name.lean"
  case "$name" in
    GapTensor|GapTensorPackets) "$lean_bin/leanchecker" -v "research.$name";;
  esac
done
"$lean_bin/lean" --stdin <<'LEAN'
import research.GapTensor
import research.GapTensorPackets
#print axioms RokickiConstant.GapTensor.integralIdentityWindows_proof
#print axioms RokickiConstant.GapTensor.det_mod_two_of_identity
#print axioms RokickiConstant.GapTensor.exists_rational_packet_model
LEAN
