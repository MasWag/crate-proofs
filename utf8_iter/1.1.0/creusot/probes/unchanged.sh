#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
workspace="$(mktemp -d /private/tmp/utf8-iter-unchanged.XXXXXX)"
printf 'Probe workspace %s\n' "$workspace"
cp -R "$root/../.work/source/src" "$workspace/src"
cat > "$workspace/Cargo.toml" <<'MANIFEST'
[workspace]
[package]
name = "utf8_iter"
version = "1.1.0"
edition = "2021"
[dependencies]
utf_types = "=1.0.0"
creusot-std = "=0.14.0"
MANIFEST
# This import loads the verification model. It changes no release Rust body.
printf '\nextern crate creusot_std;\n' >> "$workspace/src/lib.rs"
cd "$workspace"
cargo creusot version
cargo generate-lockfile --offline
cargo creusot --only coma -- --lib --offline --locked
