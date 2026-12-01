#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
build="${AENEAS_RUN_DIR:?Use the managed verification run}/spec-equivalence"
mkdir "$build"
cp "$root/aeneas/profiles/default/proofs/Specs.lean" "$build/"
cp "$root/aeneas/profiles/core_adapted/proofs/IndexedSpecs.lean" "$build/"
cd "$build"
export LEAN_PATH="$build"
lean -o Specs.olean Specs.lean
lean -o IndexedSpecs.olean IndexedSpecs.lean
lean "$root/verification/SpecEquivalence.lean"
