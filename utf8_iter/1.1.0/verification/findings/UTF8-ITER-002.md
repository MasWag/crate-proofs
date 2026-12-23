# UTF8-ITER-002 — Generic offset documentation differs from reverse exhaustion

## Identity and classification

- Crate/version `utf8_iter/1.1.0`.
- Component and kind are release API documentation and documentation mismatch.
- Confidence is reproduced at pinned inputs. Resolution is open.
- First observed and last reproduced on 2026-12-02 (Asia/Tokyo).
- No upstream report filed for this investigation. The same relevant code and
  wording appear on upstream `main` at
  [17ac91ec](https://github.com/hsivonen/utf8_iter/blob/17ac91ec5c6e18cf31a38dc1c0a704aebd35bb1f/src/indices.rs).
  That revision was checked by source inspection. The upstream issue collection
  contained two closed pull requests and no matching standalone issue.
  [Issue collection](https://api.github.com/repos/hsivonen/utf8_iter/issues?state=all&per_page=100)

## Pinned inputs

The [source lock](../../source.lock.json) has SHA-256
`80e28e849e90cc6b962ec64795d09182b8fa2b20c554273927a59da7f1be4281`.
The registry archive SHA-256 is
`af3bd9d3e571c26fcce9d033b87ea5ab061b8d2ffe9b7a5675d810d68f03edf0`.
The [native environment](../native/README.md) uses pinned `utf_types` 1.0.0,
Rust 1.94.1, default features, `aarch64-apple-darwin` and dev overflow checks.
The affected documentation is in release `src/indices.rs` for
`Utf8CharIndicesWithHandler::offset` and `CharIndicesWithHandler::offset`.

## Expected and observed behavior

The generic methods' docs say that `offset()` returns the length of the
underlying string when no characters remain. For a one-byte `x`, calling
`next_back()` returns `Some((0, 'x'))` and empties the remainder. Both
generic methods then return 0. Forward exhaustion reports 1. The standard
library's `str::CharIndices` also reports 0 after reverse exhaustion in the
tested toolchain.

## Reproduction

From `utf8_iter/1.1.0/verification/native`, using the cached archives and
Rust 1.94.1, run:

```sh
cargo +1.94.1 run --offline --locked --target-dir ../../.work/native-target --bin exhausted-offset
```

[Reproducer](../native/src/bin/exhausted-offset.rs) SHA-256
`17bb3418c166a358f66602bd21101b4551da4c4910e3ea7583b288bdf3ab11c7`.
Exit 0 reproduced the observations and controls. The native output is
local-only at version-relative `.work/native-logs/exhausted-offset.log`, SHA-256
`f654ec11087dba2110a027eda5093b2015cfff790c1f4b91ef5f8118b77d5006`.
The primary independently reran the same command on 2026-12-02 with matching observations.

## Cause and scope

`offset()` reports bytes consumed from the front. Reverse consumption
shortens the remainder without moving that offset, including when the last
item was removed from the back. The example supplies evidence for a
documentation clarification. The plain and error-reporting wrapper docs
describe the current index offset without the underlying-length clause.

## Resolution and regression

Clarify that the offset marks the front of the remaining window even when
reverse iteration has exhausted it. No upstream docs change was tested.
