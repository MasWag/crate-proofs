#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
repo="$(cd "$root/../.." && pwd)"
profile="$root/aeneas/profiles/default"
tools="$root/.work/selected-tools/aeneas"
export PATH="$tools/bin:$tools/charon/bin:$PATH"
export RUSTUP_TOOLCHAIN
RUSTUP_TOOLCHAIN="$(python3.11 -c 'import json, sys; print(json.load(open(sys.argv[1]))["extraction_rust"])' "$profile/toolchain.lock.json")"
case "$(command -v aeneas)" in
    "$tools/bin/aeneas") ;;
    *) echo 'Run the managed setup first to select the pinned tools.' >&2; exit 1 ;;
esac
run="$(mktemp -d "$root/.work/release-boundaries-XXXXXXXX")"
export CARGO_TARGET_DIR="$root/.work/build/boundary-probes"
echo "Release boundary probe: $run"
python3.11 "$repo/scripts/aeneas-manage.py" check-source "$root" > "$run/source.log"

for entry in to_cesu8_internal decode_from_iter from_cesu8_internal is_valid_cesu8 is_valid_java_cesu8; do
    config="$run/$entry.json"
    python3.11 - "$entry" "$config" <<'PY'
import json, sys
entry, path = sys.argv[1:]
with open(path, "x") as file:
    json.dump({
        "entries": ["crate::" + entry],
        "llbc": "ReleaseProbe.llbc",
        "cargo_args": ["--lib", "--locked"],
        "models": {"ReleaseProbe.lean": [entry]},
    }, file, indent=2)
PY
    status=0
    python3.11 "$repo/scripts/aeneas-extract.py" "$root" \
        --config "$config" --output "$run/$entry" > "$run/$entry.log" 2>&1 || status=$?
    printf '%s\t%s\n' "$entry" "$status" | tee -a "$run/status.tsv"
done
