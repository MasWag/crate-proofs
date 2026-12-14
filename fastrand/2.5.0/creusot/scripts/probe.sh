#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
root=$PWD
d=$(mktemp -d /private/tmp/fastrand-release.XXXXXXXX)
echo "$d"
cp -R ../.work/source/src Cargo.toml Cargo.lock why3find.json "$d"
cd "$d"
cat >>Cargo.toml <<'TOML'

[features]
default = ["std"]
std = ["alloc"]
alloc = []
js = ["std"]
TOML
sed -i '' 's/edition = "2021"/edition = "2018"/' Cargo.toml
printf '\nextern crate creusot_std;\n' >>src/lib.rs
for mode in std core; do
    flags=(--lib --locked --offline)
    if [[ "$mode" == core ]]; then flags+=(--no-default-features); fi
    if cargo creusot --only coma -- "${flags[@]}" >"$mode.log" 2>&1; then
        echo "$mode translated"
        mv verif "verif-$mode"
    else
        echo "$mode translation failed"
        grep -E '^error|^warning|^ *-->' "$mode.log" | head -24 || true
    fi
done
cmp "$root/../.work/source/src/global_rng.rs" src/global_rng.rs
{ cat "$root/../.work/source/src/lib.rs"; printf '\nextern crate creusot_std;\n'; } | cmp - src/lib.rs

# Separate model/visibility probe. No method body changes.
sed -i '' 's/derive(Debug, PartialEq, Eq)/derive(Debug, PartialEq, Eq, creusot_std::prelude::DeepModel)/;s/pub struct Rng(u64)/pub struct Rng(pub u64)/' src/lib.rs
cp src/lib.rs modeled.rs
probe() {
    local label=$1
    shift
    if cargo creusot --only coma -- --lib --locked --offline "$@" >"$label.log" 2>&1; then
        echo "$label translated"
        mv verif "verif-$label"
    else
        echo "$label failed"
        grep -E '^error|panicked at|not yet implemented|^ *-->' "$label.log" | head -18 || true
    fi
}
probe modeled-default
probe modeled-core --no-default-features
for f in f32 f64; do
    printf 'extern crate creusot_std;\npub fn scale(word:u64) -> %s { const MUL:%s = 1.0 / (1u64 << 63) as %s; (word >> 1) as %s * MUL }\n' "$f" "$f" "$f" "$f" >src/lib.rs
    probe "$f"
done
printf 'extern crate creusot_std;\npub fn letters() -> &\x27static [u8] { b"abc" }\n' >src/lib.rs
probe literal
printf 'extern crate creusot_std;\n#[derive(Debug)] pub struct Rng(pub u64);\n' >src/lib.rs
probe debug
printf 'extern crate creusot_std;\nuse core::ops::{RangeBounds, Bound};\npub fn start(r: impl RangeBounds<u32>) -> u32 { match r.start_bound() { Bound::Included(x) => *x, Bound::Excluded(x) => x.checked_add(1).unwrap(), Bound::Unbounded => 0 } }\n' >src/lib.rs
probe generic
# Isolate standard-library calls left after removing generator dependencies.
printf 'extern crate creusot_std;\npub fn nth<I: ExactSizeIterator>(mut it: I, k: usize) -> Option<I::Item> { if it.len() == 0 {None} else {it.nth(k)} }\n' >src/lib.rs
probe nth
printf 'extern crate creusot_std;\npub fn block(dst: &mut [u8], n: u64) { let mut chunks = dst.chunks_exact_mut(8); for chunk in chunks.by_ref() { chunk.copy_from_slice(&n.to_ne_bytes()); } }\n' >src/lib.rs
probe block
printf 'extern crate creusot_std;\npub fn take<I: IntoIterator>(source:I, amount:usize) -> Vec<I::Item> { let mut v = Vec::with_capacity(amount); let mut it = source.into_iter(); v.extend(it.by_ref().take(amount)); v }\n' >src/lib.rs
probe take
printf 'extern crate creusot_std;\nuse creusot_std::std::iter::ExactSizeIteratorSpec;\npub fn nth<I: ExactSizeIteratorSpec>(mut it: I, k: usize) -> Option<I::Item> { if it.len() == 0 {None} else {it.nth(k)} }\n' >src/lib.rs
probe nth-spec
printf 'extern crate creusot_std;\nuse creusot_std::std::ops::RangeBoundsSpec; use core::ops::Bound;\npub fn start(r: impl RangeBoundsSpec<u32>) -> u32 { match r.start_bound() { Bound::Included(x) => *x, Bound::Excluded(x) => x.checked_add(1).unwrap(), Bound::Unbounded => 0 } }\n' >src/lib.rs
probe range-spec
printf 'extern crate creusot_std;\npub fn identity(s: &[u8]) -> &[u8] { s }\n' >src/lib.rs
probe identity
