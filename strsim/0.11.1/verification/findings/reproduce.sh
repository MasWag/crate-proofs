#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."

archive=.work/release.crate
if [[ ! -f "$archive" ]]; then
    mkdir -p .work
    curl -fsSL https://static.crates.io/crates/strsim/strsim-0.11.1.crate -o "$archive"
fi
printf '%s  %s\n' 7da8b5736845d9f2fcb837ea5d9e2628564b3b043a70948a3f0b778838c5fb4f "$archive" | shasum -a 256 -c -

work=$(mktemp -d .work/native-findings.XXXXXX)
tar -xf "$archive" -C "$work"
source_file="$work/strsim-0.11.1/src/lib.rs"
printf 'Native evidence directory: %s\n' "$work"
rustc +1.94.1 --version --verbose | tee "$work/rustc.txt"

reproduce_failure() {
    local binary=$1
    local evidence=$2
    local status=0
    "$binary" > "$evidence" 2>&1 || status=$?
    if [[ "$status" -ne 101 ]]; then
        cat "$evidence"
        printf 'Expected exit 101, observed %s\n' "$status" >&2
        exit 1
    fi
    cat "$evidence"
}

for profile in debug release; do
    flags=(-C opt-level=0 -C overflow-checks=yes)
    if [[ "$profile" == release ]]; then
        flags=(-C opt-level=3 -C overflow-checks=no)
    fi
    output="$work/$profile"
    mkdir "$output"
    rustc +1.94.1 --edition 2015 --crate-type rlib --crate-name strsim "${flags[@]}" \
        "$source_file" -o "$output/libstrsim.rlib"
    for name in sorensen_dice_unicode jaro_winkler_readme generic_iteration differential; do
        rustc +1.94.1 --edition 2021 "${flags[@]}" --extern "strsim=$output/libstrsim.rlib" \
            "verification/findings/$name.rs" -o "$output/$name"
    done
    reproduce_failure "$output/sorensen_dice_unicode" "$output/sorensen_dice_unicode.log"
    grep -F 'left: 0.4' "$output/sorensen_dice_unicode.log" >/dev/null
    reproduce_failure "$output/jaro_winkler_readme" "$output/jaro_winkler_readme.log"
    grep -F 'actual score: 0.8666666666666666' "$output/jaro_winkler_readme.log" >/dev/null
    reproduce_failure "$output/generic_iteration" "$output/generic_iteration.log"
    grep -F 'index out of bounds: the len is 0 but the index is 0' "$output/generic_iteration.log" >/dev/null
    "$output/differential" | tee "$output/differential.log"
done
