#!/usr/bin/env bash
# Released under Apache 2.0 license as described in LICENSE.
# Authors: Eric Vergo, OpenAI Codex (GPT-6.3 Astra)
# Validate a sealed cf70e4e snapshot against the two matching full builds.
set -euo pipefail
export LC_ALL=C
test "$#" = 1
cd "$(dirname "$0")/.."
root="$(pwd -P)"
case "$1" in
  /*) base="${1%/}" ;;
  *) base="$root/${1%/}" ;;
esac
[[ "$base" == "$root"/.lake/* && "$base" == "$(cd -P "$base" && pwd -P)" ]]
tmp="$(mktemp -d "$root/.lake/class-receipt.XXXXXXXX")"
trap 'rm -rf "$tmp"' EXIT
(
  cd "$base"
  find . \( -type l -o ! \( -type f -o -type d \) -o -perm -200 -o -perm -020 -o -perm -002 \) -print > "$tmp/unsafe"
  test ! -s "$tmp/unsafe"
  test "$(shasum -a 256 sources.sha256 | cut -d' ' -f1)" = f8a12f495ffd531c11938dd819d81e530ac7d5ac6cffe9afcdcbf617a0adaa47
  test "$(shasum -a 256 oleans.sha256 | cut -d' ' -f1)" = 91b8a63b19e47a91f253dd9d53ce192a5b947f1ca7207a340044b06dea1b9a74
  { awk '{print $2}' oleans.sha256;printf "%s\n" sources.sha256 oleans.sha256; } | sort > "$tmp/expected"
  find . -type f | sed 's,^\./,,' | sort > "$tmp/actual"
  cmp -s "$tmp/expected" "$tmp/actual"
  shasum -a 256 --quiet -c oleans.sha256
)
shasum -a 256 --quiet -c "$base/sources.sha256"
echo "Verified cf70e4e source and object maps, read-only paths and live hashes"
