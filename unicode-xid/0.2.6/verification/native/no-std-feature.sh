#!/usr/bin/env bash
# Reproducer for UNICODE-XID-001 (native evidence, not proof).
# The unchanged release library builds for a target without `std`
# (riscv64gc-unknown-none-elf) with default features, i.e. WITHOUT the
# `no_std` feature, and the library source never reads that feature.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
TOOLCHAIN="${UNICODE_XID_NO_STD_TOOLCHAIN:-nightly-2026-09-17}"
cd "$ROOT"
if grep -rn 'feature *= *"no_std"' .work/source/src; then
  echo "unexpected: the library reads the no_std feature" >&2
  exit 1
fi
grep -n '^#!\[no_std\]' .work/source/src/lib.rs
cargo "+$TOOLCHAIN" build --locked --offline --lib --target riscv64gc-unknown-none-elf \
  --target-dir .work/target-no-std
cargo "+$TOOLCHAIN" build --locked --offline --lib --target riscv64gc-unknown-none-elf \
  --features no_std --target-dir .work/target-no-std
echo "Default-feature and no_std-feature builds both succeed for a target without std."
