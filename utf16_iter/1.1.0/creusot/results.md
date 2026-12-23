# UTF-16 verification results

Local run on 2026-12-23, aarch64-apple-darwin, Rust nightly-2026-08-03,
Creusot 0.14.0 and utf_types 1.0.0. The [scope and runner](README.md)
describe the two source selections and their limits.

| Profile | Run | Method bodies | Trait refinements | Valid Why3 roots |
| --- | --- | ---: | ---: | ---: |
| views | `run-qemtyd1f` | 21 | 2 | 44/44 |
| reporting | `run-h914jb42` | 2 | 0 | 3/3 |

All selected modules had positive goal counts. Both fresh offline builds
and uncached prover runs exited successfully. The staged sources, locked
release, tools and input fingerprints matched before and after proving.
The 23 methods include 19 public methods and four internal ones. The
two generic handler accessors and the generic indexed offset already
have [Aeneas proofs](../aeneas/profiles/default/theorems.json). That leaves
20 additional methods, including 16 public ones. No decoding step, count
or size bound is included in these totals.

The local `.work/runs/<run>/result.json` files have these SHA-256 digests.

* views — `2835ef09d1331698261f29984c2a09f8399d74cd6c823feef5ef5ca112a3ae30`
* reporting — `1b93049409e32ffce521f55c89a798c52cca227fabb7817e31ea44d2d8ba75df`

In a separate disposable copy, changing only the indexed constructor's
postcondition from initial offset zero to one left `vc_new_H'0` unproved.
Local logs and the failing session are in `.work/negative-control`.

## Native tests

On the unchanged release, Rust 1.94.1 passed 13 unit tests, one offset
boundary test and one doctest. To repeat from this directory, run

```sh
VERIFY_NEUTRAL_CWD="$(mktemp -d)" CARGO_NET_OFFLINE=true bash ../scripts/native.sh
```

The local log is `../.work/creusot-native.log`. These tests are independent
of the formal checks.
