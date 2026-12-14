#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3.11 ../../scripts/aeneas-manage.py check-source .
dir=$(mktemp -d .work/native-review.XXXXXXXX)
rustc +1.94.1 --edition=2024 -O --crate-name clap_lex --crate-type rlib .work/source/src/lib.rs -o "$dir/libclap_lex.rlib"
rustc +1.94.1 --edition=2024 -O verification/native_review.rs --extern clap_lex="$dir/libclap_lex.rlib" -o "$dir/independent"
"$dir/independent"
