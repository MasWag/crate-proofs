#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
repo="$(cd "$root/../.." && pwd)"
tools="$root/.work/selected-tools/aeneas"
lock="$root/aeneas/profiles/default/toolchain.lock.json"
export PATH="$tools/bin:$tools/charon/bin:$PATH"
export RUSTUP_TOOLCHAIN
RUSTUP_TOOLCHAIN="$(python3.11 -c 'import json, sys; print(json.load(open(sys.argv[1]))["extraction_rust"])' "$lock")"
export CHARON_MIRI_SYSROOTS
CHARON_MIRI_SYSROOTS="$(rustc --print sysroot)"
export CARGO_TARGET_DIR="$root/.work/build/release-probes"

test "$(command -v aeneas)" = "$tools/bin/aeneas"
test "$(command -v charon)" = "$tools/charon/bin/charon"
run="$(mktemp -d "$root/.work/release-probes-XXXXXXXX")"
echo "Release extraction probes in $run"
python3.11 "$repo/scripts/aeneas-manage.py" check-source "$root" > "$run/source.log"
printf '%s\t%s\n' probe helper_exit > "$run/status.tsv"

for entry in transform lowercase uppercase capitalize to_snake_case; do
    config="$run/$entry.json"
    python3.11 - "$entry" "$config" <<'PY'
import json
import sys
from pathlib import Path

entry, path = sys.argv[1:]
config = {
    "entries": ["crate::" + entry],
    "llbc": "HeckProbe.llbc",
    "models": {"HeckProbe.lean": [entry]},
}
if entry == "to_snake_case":
    config["entries"] = []
    config["impl_entries"] = ["{impl crate::snake::ToSnakeCase for _}::to_snake_case"]
    config["models"]["HeckProbe.lean"] = ["str.Insts.HeckSnakeToSnakeCase.to_snake_case"]
Path(path).write_text(json.dumps(config, indent=2) + "\n")
PY
    status=0
    python3.11 "$repo/scripts/aeneas-extract.py" "$root" \
        --config "$config" --output "$run/$entry" > "$run/$entry.log" 2>&1 || status=$?
    printf '%s\t%s\n' "$entry" "$status" | tee -a "$run/status.tsv"
done
