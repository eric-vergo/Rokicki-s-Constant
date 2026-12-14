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
for name in GapTensorTargets GapTensor ErdosResidueTargets GapCarryTargets GapTensorPackets GapTensorDynamic; do
  "$lean_bin/lean" -DautoImplicit=false -R "$PWD" \
    -o "$objects/research/$name.olean" "research/$name.lean"
  case "$name" in
    GapTensor|GapTensorPackets|GapTensorDynamic) "$lean_bin/leanchecker" -v "research.$name";;
  esac
done
"$lean_bin/lean" --stdin <<'LEAN'
import research.GapTensor
import research.GapTensorDynamic
#print axioms RokickiConstant.GapTensor.integralIdentityWindows_proof
#print axioms RokickiConstant.GapTensor.det_mod_two_of_identity
#print axioms RokickiConstant.GapTensor.exists_rational_packet_model
#print axioms RokickiConstant.GapTensor.exists_rational_dynamic_packet_model
#print axioms RokickiConstant.GapTensor.sublogAllowance_tendsto
#print axioms RokickiConstant.GapTensor.displacement_div_log_tendsto_zero
#print axioms RokickiConstant.GapTensor.eventually_constant_displacement_of_gap_modulus
#print axioms RokickiConstant.GapTensor.eventually_eq_of_displacement_lt_modulus
LEAN
