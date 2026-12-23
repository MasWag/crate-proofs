#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
bin="${UTF16_PROOFS_BIN:-$PWD/../.work/selected-tools/cargo-proofs/bin}"
export PATH="$bin:$PATH"
cargo metadata --locked --offline --format-version 1 >/dev/null
# The recorder rejects nested -- options. Check the lock before invoking it.
targets=()
names="$(python3.11 -c 'import json; print("\n".join("verif/utf16_iter_rlib/" + name + ".coma" for name in json.load(open("targets.json"))["views"]))')"
while IFS= read -r name; do
    [[ -n "$name" ]] || exit 1
    targets+=("$name")
done <<< "$names"
cmd=(cargo creusot --no-cache --why3session -j 3 "${targets[@]}")
if [[ ${1:-} == --local ]]; then
    exec "${cmd[@]}"
fi
[[ $# == 0 && -x "$bin/cargo-proofs" ]] || {
    echo "Use --local or set UTF16_PROOFS_BIN to the pinned cargo-proofs bin directory" >&2
    exit 1
}
exec cargo proofs run --manifest-path Cargo.toml -- "${cmd[@]}"
