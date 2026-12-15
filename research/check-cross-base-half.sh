#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex
#
# Focused check using the prepared Lean 4.33 prime adapter and its dependencies.
set -euo pipefail
cd "$(dirname "$0")/.."
v="$PWD/.lake/shiu-check"
up="$v/source/src/latest"
tree="$v/adapter/build"
prefix="$v/elan/toolchains/leanprover--lean4---v4.33.0"
if [[ $(git -C "$v/source" rev-parse HEAD 2>/dev/null) != 8822f7ddef30fadbd92e1c6ab4ed897af356af5e ||
      ! -f "$tree/research/external/CrossBaseRelations.olean" ||
      ! -f "$tree/research/CrossBaseCoprimeTargets.olean" ]]; then
  echo 'Requires the prepared local Lean 4.33 checkout and prime adapter. See research/external/check-shiu.sh.' >&2
  exit 2
fi
out=$(mktemp -d "$PWD/.lake/cross-base-half.XXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research/external"
for f in "$tree"/research/*.olean "$tree"/research/external/*.olean; do
  case "$f" in
    */CrossBaseCoprimeGrid.olean|*/CrossBaseHalfPeriod*.olean|*/CrossBaseSignedPeriod.olean) continue ;;
    */CrossBaseEighth*.olean|*/CrossBaseDescent*.olean|*/CrossBaseOpposite*.olean) continue ;;
    */CrossBaseQuartet*.olean|*/CrossBaseColumn*.olean) continue ;;
    */CrossBaseLayer*.olean|*/CrossBaseOrbit*.olean|*/CrossBaseSync*.olean) continue ;;
    */CrossBaseRunContext*.olean|*/CrossBaseRace*.olean|*/CrossBaseLocal*.olean) continue ;;
    */CrossBaseFour*.olean) continue ;;
    */PolynomialHeightPrefix.olean|*/PolynomialHeightPrimeInput.olean) continue ;;
    */CrossBaseThird*.olean|*/CrossBaseQuarterPeriod.olean|*/CrossBaseOddDifference.olean) continue ;;
  esac
  ln -s "$f" "$out/${f#"$tree/"}"
done
lp="$out:$tree:$up/.lake/build/lib/lean"
for d in "$up"/.lake/packages/*/.lake/build/lib/lean "$up"/.lake/packages/*/*/.lake/build/lib/lean; do
  if [[ -d "$d" ]]; then lp="$lp:$d"; fi
done
export LEAN_SYSROOT="$prefix" LEAN_PATH="$lp"
ulimit -s 65520
"$prefix/bin/lean" --version
if [[ ${1-} == --local ]]; then
  modules=(CrossBaseCoprimeGrid external/CrossBaseCoprimeGrid CrossBaseLayerTargets
    CrossBaseOrbitTargets CrossBaseOrbitPhase CrossBaseOrbitFactor CrossBaseSyncTargets
    CrossBaseSyncWindow CrossBaseSyncTail CrossBaseSync external/CrossBaseSync
    CrossBaseRunContextTargets CrossBaseRunContext external/CrossBaseRunContext
    CrossBaseRaceTargets CrossBaseRace external/CrossBaseRace CrossBaseLocalTargets
    CrossBaseLocalCarry CrossBaseLocalGrid CrossBaseLocalConverse CrossBaseLocal
    CrossBaseLocalWord external/CrossBaseLocal CrossBaseFourTargets CrossBaseFour
    external/CrossBaseFour PolynomialHeightPrefix PolynomialHeightPrimeInput
    CrossBaseLocalPrefixTargets CrossBaseLocalPrefix external/CrossBaseLocalPrefix)
else
  modules=(CrossBaseCoprimeGrid CrossBaseHalfPeriodTargets CrossBaseSignedPeriod \
    CrossBaseHalfPeriod external/CrossBaseHalfPeriod CrossBaseThirdTargets \
    CrossBaseThirdMachine CrossBaseThirdWrap CrossBaseThirdDivision CrossBaseThirdCollision \
    CrossBaseOddDifference CrossBaseQuarterPeriod external/CrossBaseQuarterPeriod \
    CrossBaseEighthTargets CrossBaseEighthMachine CrossBaseEighthCertificate \
    CrossBaseEighthCoverage CrossBaseEighthExclusion CrossBaseEighthDivision \
    CrossBaseEighthSource CrossBaseEighthFraction CrossBaseEighthCoupling \
    CrossBaseEighthRotation CrossBaseEighthCollision CrossBaseEighthPeriod \
    external/CrossBaseEighthPeriod CrossBaseDescentTargets CrossBaseDescent \
    CrossBaseOppositeTargets CrossBaseOpposite CrossBaseOppositeGrid external/CrossBaseOpposite \
    CrossBaseQuartetTargets CrossBaseQuartet CrossBaseQuartetWeights CrossBaseQuartetDifference \
    CrossBaseQuartetGrid external/CrossBaseQuartet \
    CrossBaseColumnTargets CrossBaseColumnGridTargets CrossBaseColumnCollision CrossBaseColumnSplit \
    CrossBaseColumnPeriod CrossBaseColumnTransfer CrossBaseColumnPath CrossBaseColumnStart \
    CrossBaseColumnGrid external/CrossBaseColumn external/CrossBaseCoprimeGrid \
    CrossBaseLayerTargets CrossBaseLayers CrossBaseLayerBound external/CrossBaseLayers \
    CrossBaseOrbitTargets CrossBaseOrbitExample CrossBaseOrbitPhase CrossBaseOrbitFactor \
    external/CrossBaseOrbit CrossBaseOrbitBoundTargets CrossBaseOrbitSieve CrossBaseOrbitBound \
    external/CrossBaseOrbitBound CrossBaseSyncTargets CrossBaseSyncWindow CrossBaseSyncTail \
    CrossBaseSync external/CrossBaseSync CrossBaseRunContextTargets CrossBaseRunContext \
    external/CrossBaseRunContext CrossBaseRaceTargets CrossBaseRace external/CrossBaseRace)
fi
for m in "${modules[@]}"; do
  test ! -L "$out/research/$m.olean"
  "$prefix/bin/lean" -DautoImplicit=false -R "$PWD" -o "$out/research/$m.olean" "research/$m.lean" |
    tee "$out/reports"
  tr -d '\n' < "$out/reports" > "$out/joined"
  expected=1
  case "$m" in
    *Targets|CrossBaseThirdWrap|CrossBaseThirdDivision) expected=0 ;;
    CrossBaseEighthMachine|CrossBaseEighthDivision|CrossBaseEighthSource) expected=0 ;;
    CrossBaseEighthFraction|CrossBaseEighthRotation) expected=0 ;;
    CrossBaseColumnSplit)
      if [[ $(grep -c 'depends on axioms:' "$out/reports") -ne 1 ]] ||
          ! grep -q 'split_next.*depends on axioms: \[propext, Quot.sound\]' "$out/reports"; then
        echo "Unexpected axiom report for $m" >&2
        exit 1
      fi
      continue ;;
    CrossBaseEighthCertificate)
      if [[ $(grep -c 'depends on axioms:' "$out/reports") -ne 2 ]] ||
          ! grep -q 'starts_checked.*depends on axioms: \[propext, Quot.sound\]' "$out/reports" ||
          ! grep -q 'windows_checked.*depends on axioms: \[propext\]' "$out/reports" ||
          grep -q 'sorry' "$out/reports"; then
        echo "Unexpected axiom report for $m" >&2
        exit 1
      fi
      continue ;;
    CrossBaseOrbitExample)
      grep -q 'not_signedOrbit_193.*depends on axioms: \[propext, *Quot.sound\]' "$out/joined" ||
        exit 1 ;;
    CrossBaseOrbitSieve)
      grep -q 'not_signedOrbit_449.*depends on axioms: \[propext, *Quot.sound\]' "$out/joined" ||
        exit 1
      grep -q 'cofactor_period.*depends on axioms: \[propext, *Quot.sound\]' "$out/joined" ||
        exit 1
      expected=0 ;;
    CrossBaseSyncWindow|PolynomialHeightPrefix) expected=0 ;;
    CrossBaseLocalCarry|CrossBaseLocalWord|CrossBaseLocalPrefix) expected=2 ;;
    CrossBaseFour) expected=2 ;;
    external/CrossBaseLocal|external/CrossBaseFour) expected=3 ;;
    external/CrossBaseLocalPrefix) expected=1 ;;
    CrossBaseSync|CrossBaseRace) expected=2 ;;
    external/CrossBaseRace) expected=1 ;;
    external/CrossBaseOrbitBound|external/CrossBaseSync|external/CrossBaseRunContext) expected=1 ;;
    CrossBaseDescent) expected=3 ;;
    external/CrossBaseCoprimeGrid) expected=7 ;;
    external/*) expected=2 ;;
  esac
  actual=$(tr -d '\n' < "$out/reports" |
    grep -o 'depends on axioms: \[propext, *Classical.choice, *Quot.sound\]' | wc -l || true)
  if [[ $actual -ne $expected ]] || grep -q 'sorry' "$out/reports"; then
    echo "Unexpected axiom report for $m" >&2
    exit 1
  fi
done
if [[ ${1-} == --local ]]; then
  for m in CrossBaseSync CrossBaseRunContext CrossBaseRace CrossBaseLocal CrossBaseFour CrossBaseLocalPrefix; do
    "$prefix/bin/leanchecker" -v "research.external.$m"
  done
  exit 0
fi
"$prefix/bin/leanchecker" -v research.external.CrossBaseHalfPeriod
"$prefix/bin/leanchecker" -v research.external.CrossBaseQuarterPeriod
"$prefix/bin/leanchecker" -v research.CrossBaseEighthCertificate
"$prefix/bin/leanchecker" -v research.external.CrossBaseEighthPeriod
"$prefix/bin/leanchecker" -v research.external.CrossBaseOpposite
"$prefix/bin/leanchecker" -v research.external.CrossBaseQuartet
"$prefix/bin/leanchecker" -v research.external.CrossBaseColumn
"$prefix/bin/leanchecker" -v research.external.CrossBaseLayers
"$prefix/bin/leanchecker" -v research.external.CrossBaseOrbit
"$prefix/bin/leanchecker" -v research.external.CrossBaseOrbitBound
"$prefix/bin/leanchecker" -v research.external.CrossBaseSync
"$prefix/bin/leanchecker" -v research.external.CrossBaseRunContext
"$prefix/bin/leanchecker" -v research.external.CrossBaseRace
