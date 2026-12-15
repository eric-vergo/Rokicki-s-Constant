#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
set -euo pipefail
if [[ $# -ne 0 ]]; then
  echo "Usage: bash research/check-prime-lag-even.sh" >&2
  exit 2
fi

# Use the pinned --window setup and elaborations. Replay once at the combined root.
base="$(dirname "$0")/check-prime-lag.sh"
digest="$(shasum -a 256 "$base")"
test "${digest%% *}" = fdcb2f33c4d4636bc8bc48fce2a8a6157294a15c322d90ba8e35bce25b7a57e4
source <(sed '$d' "$base") --window
test "$target" = research.external.PrimeLagBandCheck

for m in PrimeLagEvenTargets PrimeLagHighTargets PrimeLagTensorEventTargets \
    PrimeLagTensorSpace PrimeLagTensorVertex PrimeLagEvenTransferTargets \
    PrimeLagHighPrimeTargets PrimeLagNearLinear PrimeLagHighCap PrimeLagHighGeneric \
    PrimeLagHighGlobalTargets PrimeLagHighSlots PrimeLagTensorEliminate PrimeLagEvenTransfer \
    PrimeLagHighDepth PrimeLagHighWidthTargets PrimeLagHighCoeff PrimeLagHighCost \
    PrimeLagHighEnvelope PrimeLagHighMomentTargets PrimeLagTensorContract \
    external/PrimeLagEvenTransfer PrimeLagHighMixed PrimeLagHighRate PrimeLagHighLocal \
    PrimeLagHighWeight PrimeLagHighFiber PrimeLagHighWitness PrimeLagTensorGraph \
    PrimeLagHighSquared PrimeLagHighTail PrimeLagHighAverage PrimeLagTensorComplete \
    PrimeLagHighNormalize PrimeLagHighExpansion PrimeLagTensorSeparate PrimeLagHighGlobal \
    PrimeLagTensorEvent PrimeLagHighSum PrimeLagHighVisible PrimeLagHighMultiplicity \
    PrimeLagHighMoment PrimeLagHighRaw PrimeLagHighSide PrimeLagHighWindowSplit \
    PrimeLagHighCenter PrimeLagHighWindow PrimeLagHighProjection PrimeLagHighWidth \
    external/PrimeLagNearLinear external/PrimeLagEvenControls external/PrimeLagEvenCheck; do
  check_module "research/$m"
done
"$prefix/bin/leanchecker" --fresh -v research.external.PrimeLagEvenCheck
