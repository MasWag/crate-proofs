#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
python3.11 "$root/../../scripts/aeneas-manage.py" setup "$root" "$@"
cache="$root/.work/unicode-reference"
ucd="$cache/DerivedCoreProperties.txt"
offline=false
sources_only=false
for arg in "$@"; do
    case "$arg" in
        --offline) offline=true ;;
        --sources-only) sources_only=true ;;
    esac
done
if [[ ! -f "$ucd" && "$offline" = false ]]; then
    mkdir -p "$cache"
    temporary="$(mktemp "$cache/DerivedCoreProperties.XXXXXXXX")"
    trap 'rm -f "$temporary"' EXIT
    curl --fail --silent --show-error --location \
        https://www.unicode.org/Public/18.0.0/ucd/DerivedCoreProperties.txt -o "$temporary"
    actual="$(shasum -a 256 "$temporary")"
    [[ "${actual%% *}" = 09c928886a178fcafd93c29e4bd59073a058e5a100b716d425cb563ab50f68c9 ]]
    mv "$temporary" "$ucd"
fi
python3.11 "$root/scripts/generate-unicode-spec.py" --check "$ucd"

if [[ "$sources_only" = false ]]; then
    export CARGO_HOME="${CARGO_HOME:-$root/.work/cargo-home}"
    cd "$root"
    if [[ "$offline" = true ]]; then
        cargo +1.94.1 fetch --offline --locked
    else
        cargo +1.94.1 fetch --locked
    fi
fi
