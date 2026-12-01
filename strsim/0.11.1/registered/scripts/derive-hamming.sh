#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
subject="$root/.work/adapted-hamming"
staging="$(mktemp -d "$root/.work/hamming.XXXXXXXX")"
trap 'rm -rf "$staging"' EXIT

cp -R "$root/.work/source/." "$staging/"
cp "$root/Cargo.lock" "$staging/"
# The normalized release manifest uses ordinary Cargo paths. Give the derived
# subject its own workspace so it remains independent of the release tests.
printf '\n[workspace]\n' >> "$staging/Cargo.toml"
(cd "$staging" && patch --batch --forward --fuzz 0 -p1) \
    < "$root/verification/adaptations/hamming.patch"

if [[ "${1:-}" == --check ]]; then
    diff -qr -x target "$staging" "$subject"
else
    rm -rf "$subject"
    mv "$staging" "$subject"
fi
