#!/usr/bin/env bash
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
# Exercise the publication script with a stand-in for Lake and a synthetic site.
set -euo pipefail

script=$(cd "$(dirname "$0")" && pwd)/ci-pages.sh
work=$(mktemp -d)
work=$(cd "$work" && pwd)
trap 'rm -rf "$work"' EXIT
cd "$work"
export PATH="$PWD:$PATH"

cat > lake <<'LAKE'
#!/usr/bin/env bash
set -euo pipefail
case "$*" in
  "exe vbp build")
    # An unset variable selects the default record. Only an empty value disables it.
    if [[ ${VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD-unset} != "" ]]; then
      echo "Publication build allows replay record reuse" >&2
      exit 1
    fi
    site=_out/site/html-multi
    mkdir -p "$site/-verso-data" "$site/Project-Stats"
    touch "$site/index.html" "$site/-verso-data/blueprint-"{manifest,html-cache}.json
    printf '%s\n' '<span class="bp_stats_verdict_proved"></span>' \
      '<span class="bp_stats_replay_accepted"></span>' > "$site/Project-Stats/index.html"
    ;;
  "exe vbp check") echo '{"ok":true}' ;;
  build*|"exe vbp comparator-check") ;;
  *) exit 1 ;;
esac
LAKE
chmod +x lake

# Exercise both the generator default and a record inherited from the caller.
unset VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD
bash "$script"
test -f _out/site/html-multi/Project-Stats/index.html
mkdir inherited
cd inherited
VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD=local.json bash "$script"
test -f _out/site/html-multi/Project-Stats/index.html
