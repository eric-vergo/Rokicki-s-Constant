#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
# Standalone assembly. No existing project, PNT or Erdos696 object enters LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
export LC_ALL=C
v="$root/.lake/shiu-check"
up="$v/source/src/latest"
prefix="$v/elan/toolchains/leanprover--lean4---v4.33.0"
pkg="$up/.lake/packages/BoundedGaps/BoundedGaps"
out="$(mktemp -d "$root/.lake/prime-class-words.XXXXXXXX")"
trap 'rm -rf "$out"' EXIT
mkdir -p "$out"/{research/external,RokickiConstant/General,ErdosProblems/Erdos696}
test "$(git -C "$up" rev-parse HEAD)" = 8822f7ddef30fadbd92e1c6ab4ed897af356af5e
test "$(git -C "$pkg" rev-parse HEAD)" = ffbb65c21afc8a36ace67720f1b0df1c63d26bd1
test "$(git -C "$up/.lake/packages/mathlib" rev-parse HEAD)" = db584cd6d46c92f209a44c0f1c829460d327499d
export LEAN_PATH="$out:$pkg/.lake/build/lib/lean" LEAN_SYSROOT="$prefix" LEAN_NUM_THREADS=1
for d in mathlib plausible LeanSearchClient importGraph proofwidgets aesop Qq batteries; do
  path="$up/.lake/packages/$d/.lake/build/lib/lean"
  test -d "$path"
  LEAN_PATH="$LEAN_PATH:$path"
done
ulimit -s 65520
"$prefix/bin/lean" --version | grep -F d8b18978322de05a8f3dba51ef03cf5461676c17

native=(BinaryExpansion Defs General/ResidueRuns PartialSums Chi4 EulerProduct CharacterSums
  General/EulerProduct General/CharacterSums General/Expansion General/Irrational General/Decoding)
external=(AnalyticDefinitions SiegelWalfiszScales PrimeCounting SiegelWalfisz)
modules=(
  PrimeBinaryTargets PrimeClassTargets PrimeClassVarianceTargets PrimeClassVarianceProgression
  PrimeClassVarianceDiagonal PrimeClassVarianceShift PrimeClassVariancePair PrimeClassVariance
  PrimeClassEnergyTargets PrimeClassEnergyPair PrimeClassEnergy
  external/PrimeClassLeadTargets external/PrimeClassCount external/PrimeClassRate
  external/PrimeClassLead external/PrimeClassMixedTargets external/PrimeClassAtom
  external/PrimeClassMixed external/PrimeClassShell external/PrimeClassProjection
  external/PrimeClassPacketTargets external/PrimeClassPacket external/PrimeClassCost
  external/PrimeClassInput PrimeWordLoopWindowTargets PrimeWordLoopWalkTargets
  PrimeWordLoopWindow PrimeWordLoopWalk PrimeWordLoopCut PrimeWordLoopExcursion
  PrimeWordLoopBranch PrimeWordLoopBinary PrimeBinaryWordTargets PrimeBinaryRuns
  PrimeBinaryHeight PrimeBinaryVisits PrimeBinaryCost PrimeBinaryWords PrimeBinaryShift
  PrimeClassWordTargets PrimeClassWords PrimeClassDecoding external/PrimeClassWords
)
sources=(research/check-prime-class-words.sh research/primitive-mean-sources.sha256
  research/prime-lag-sources.sha256)
all=()
for m in "${native[@]}"; do all+=("RokickiConstant/$m"); done
for m in "${external[@]}"; do all+=("ErdosProblems/Erdos696/$m"); done
for m in "${modules[@]}"; do all+=("research/$m"); done
for m in "${all[@]}"; do
  case "$m" in
    ErdosProblems/*)
      git -C "$up" cat-file blob "HEAD:src/latest/$m.lean" | cmp - "$up/$m.lean"
      sources+=(".lake/shiu-check/source/src/latest/$m.lean") ;;
    *) sources+=("$m.lean") ;;
  esac
done
shasum -a 256 "${sources[@]}" > "$out/sources"
echo "Pinned ${#sources[@]} sources, manifests and launcher"
shasum -a 256 "$out/sources"
(cd "$pkg" && shasum -a 256 --quiet -c "$root/research/primitive-mean-sources.sha256" \
    "$root/research/prime-lag-sources.sha256")

for m in "${all[@]}"; do
  echo "Checking $m"
  test ! -e "$out/$m.olean"
  args=(-j1)
  origin="$root"
  case "$m" in
    ErdosProblems/*) origin="$up" ;;
    research/*) args+=(-DautoImplicit=false -DwarningAsError=true) ;;
    *) args+=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3) ;;
  esac
  "$prefix/bin/lean" "${args[@]}" -R "$origin" -o "$out/$m.olean" "$origin/$m.lean" |
    tee -a "$out/compile.log"
done
# Lean wraps long reports after commas. Parse only the exact ordered axiom
# triple and emit the declaration names, rejecting malformed continuations.
parse_reports() {
  awk '
    /depends on axioms:/ {
      if (pending || !match($0, /^\047[A-Za-z0-9_.]+\047 depends on axioms: /)) exit 1
      name = $0
      sub(/\047 depends on axioms: .*/, "", name)
      sub(/^\047/, "", name)
      list = substr($0, RLENGTH + 1)
      pending = 1
    }
    pending {
      if ($0 !~ /depends on axioms:/) list = list $0
      if (list !~ /\]/) next
      gsub(/,[[:space:]]*/, ",", list)
      if (list != "[propext,Classical.choice,Quot.sound]") exit 1
      print name
      pending = 0
    }
    END { if (pending) exit 1 }
  '
}
printf "'A' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n" |
  parse_reports | grep -Fxq A
if printf "'A' depends on axioms: [propext,\n Classical.choice,\n Quot.sound, extra]\n" |
    parse_reports > /dev/null; then
  echo "Axiom guard accepted a fourth axiom" >&2
  exit 1
fi
for m in "${modules[@]}"; do
  awk '/^#print axioms /{print $3}' "research/$m.lean"
done > "$out/declarations"
test "$(shasum -a 256 "$out/declarations" | cut -d' ' -f1)" = \
  fb616bf63660d97ea2837aefa932c20542925bcd0d0ce6b6602a767251c9abd3
parse_reports < "$out/compile.log" > "$out/reports"
cmp "$out/declarations" "$out/reports"
echo "Verified 53 ordered standard axiom reports and positive and negative fixtures"

# Verify the combined theorem's actual local imports and the precise subset
# of BoundedGaps involved in Siegel–Walfisz, using the existing two manifests.
cat > "$out/CheckImports.lean" <<'LEAN'
import Lean
import research.external.PrimeClassWords

run_cmd do
  for m in (← Lean.getEnv).header.moduleNames do
    if Lean.Name.isPrefixOf `BoundedGaps m || Lean.Name.isPrefixOf `ErdosProblems m ||
        Lean.Name.isPrefixOf `RokickiConstant m || Lean.Name.isPrefixOf `research m ||
        Lean.Name.isPrefixOf `RokickiConstantPNT m || Lean.Name.isPrefixOf `PrimeNumberTheoremAnd m then
      IO.println s!"{← Lean.findOLean m}"
LEAN
"$prefix/bin/lean" -j1 -R "$out" "$out/CheckImports.lean" | sort > "$out/resolved"
awk -v pre="$pkg/.lake/build/lib/lean/" 'index($0,pre)==1 {
  s=substr($0,length(pre)+1); sub(/\.olean$/, ".lean", s); print s
}' "$out/resolved" > "$out/used"
test "$(wc -l < "$out/used")" -eq 227
awk 'NR==FNR {seen[$1]=1; next} ($2 in seen)' "$out/used" \
  research/primitive-mean-sources.sha256 research/prime-lag-sources.sha256 | sort > "$out/manifest"
test "$(shasum -a 256 "$out/manifest" | cut -d' ' -f1)" = \
  89e23f00bb4eca9377aa3cab5803df9bc6154e1cfd86c20f99de93646582fdf4
{
  awk -v base="$pkg/.lake/build/lib/lean/" '{sub(/\.lean$/, ".olean", $2); print base $2}' "$out/manifest"
  for m in "${all[@]}"; do echo "$out/$m.olean"; done
} | sort > "$out/expected"
diff -u "$out/expected" "$out/resolved"
echo "Checked $(wc -l < "$out/resolved") actual compiled import paths"
for m in "${all[@]}"; do
  "$prefix/bin/leanchecker" -v "${m//\//.}"
done
shasum -a 256 --quiet -c "$out/sources"
echo "Completed ${#all[@]} fresh builds and stock replays, 53 standard reports"
