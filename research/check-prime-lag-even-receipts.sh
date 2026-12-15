#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
# Validate a retained 00d99e5 snapshot. Object receipts check consistency.
# Provenance still requires the separate fresh elaboration and kernel replay.
set -euo pipefail
export LC_ALL=C
fail() { echo "even snapshot: $*" >&2; exit 1; }
[[ $# == 1 ]] || fail 'expected a snapshot directory under .lake/'
cd "$(dirname "$0")/.."
root="$(pwd -P)"
case "$1" in
  /*) base="${1%/}" ;;
  *) base="$root/${1%/}" ;;
esac
[[ "$base" == "$root"/.lake/* && "$base" == "$(cd -P "$base" && pwd -P)" ]] ||
  fail 'expected a canonical local path without symlinks'
mkdir -p "$root/.lake/scratch"
tmp="$(mktemp -d "$root/.lake/scratch/even-receipts.XXXXXX")"
trap 'rm -rf "$tmp"' EXIT
pin=00d99e5e91e8834282b150493ef43c58dfc0e6b3
expected=71cf9666ff116779eb10721ade8f72a2a64f7b13bdeb98f24e36cea8ce3581ad

# Never pass a path from an untrusted receipt to a file reader.
for f in sources.sha256 oleans.sha256; do
  [[ -f "$base/$f" && ! -L "$base/$f" ]] || fail "invalid $f"
  sort "$base/$f" > "$tmp/$f"
done
[[ $(wc -l < "$base/sources.sha256") -eq 299 ]] || fail 'source count'
[[ $(wc -l < "$base/oleans.sha256") -eq 295 ]] || fail 'object count'
digest="$(shasum -a 256 "$tmp/sources.sha256")"
[[ "${digest%% *}" == "$expected" ]] || fail 'wrong source mapping'
awk '{print $2}' "$tmp/sources.sha256" | sort > "$tmp/paths"
sed -n 's/\.lean$/.olean/p' "$tmp/paths" | sort > "$tmp/objects"
paths=()
while IFS= read -r path; do paths+=("$path"); done < "$tmp/paths"
objects=()
while IFS= read -r path; do objects+=("$path"); done < "$tmp/objects"
git diff --quiet "$pin" -- "${paths[@]}" || fail 'source changes since pinned commit'
shasum -a 256 "${paths[@]}" | sort > "$tmp/live"
cmp -s "$tmp/live" "$tmp/sources.sha256" || fail 'live source digest mismatch'
(
  cd "$base"
  find . \( -type l -o \( -name '*.olean' \( ! -type f -o -perm -200 -o -perm -020 -o -perm -002 \) \) \) \
    -print > "$tmp/unsafe"
  [[ ! -s "$tmp/unsafe" ]] || fail 'symlink or writable/nonregular object'
  find . -name '*.olean' -print | sed 's|^\./||' | sort > "$tmp/actual"
  cmp -s "$tmp/objects" "$tmp/actual" || fail 'unexpected object paths'
  shasum -a 256 "${objects[@]}" | sort > "$tmp/rebuilt"
)
cmp -s "$tmp/rebuilt" "$tmp/oleans.sha256" || fail 'object receipt mismatch'
echo "Verified $pin: 299 sources, 295 read-only objects"
