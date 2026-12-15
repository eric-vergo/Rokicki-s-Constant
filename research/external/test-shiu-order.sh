#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
set -euo pipefail
cd "$(dirname "$0")/../.."
script=research/external/check-shiu.sh
bash "$script" --check-order

# Feed a temporary copy to bash on stdin. Preserve the repository root
# while varying only the module list. None of these cases calls Lean.
check_rejection() {
  local mode="$1" expected="$2" result
  if result=$(awk -v mode="$mode" '
      /^ROOT=/ { print "ROOT=$PWD"; next }
      $0 == "RokickiConstant/General/GeneratingSeries.lean" {
        if (mode == "duplicate") print
        else next
      }
      { print }
      mode == "late" && $0 == "research/CrossBaseErrorCurveTargets.lean" {
        print "RokickiConstant/General/GeneratingSeries.lean"
      }
    ' "$script" | bash -s -- --check-order); then
    echo "Unexpected success for $mode" >&2
    exit 1
  fi
  echo "$mode: $result"
  [[ "$result" == $expected ]]
}

producer=RokickiConstant/General/GeneratingSeries.lean
diagnostic="research/CrossBaseErrorCurveTargets.lean:* requires an earlier input: $producer"
check_rejection late "$diagnostic"
check_rejection missing "$diagnostic"
check_rejection duplicate "Duplicate input: $producer"
