# Predicates over release blocks

This local Aeneas supplement checks `bit-vec` 0.10.2 with the default
features on `aarch64-apple-darwin`. It uses the original Rust at
`src/lib.rs` lines 1266–1276, 1502–1504 and 1520–1522. The previously
reviewed [predicate specifications](../profiles/adapted/specification.md)
use the same mathematical results for their rewritten loops.

## Public coverage

The three theorems require [LawfulBlock and Valid](../profiles/default/proofs/Specs.lean).
The generic block operations follow unsigned arithmetic, storage has the
required length and padding bits are zero. Concrete primitive operator
implementations remain trusted through `LawfulBlock`.

| Method | Lean theorem in `bit_vec.Proofs` | Result for logical bit list `m` |
| --- | --- | --- |
| `none` | [none_release](Pred.lean) | `ok (!(m.any id))` |
| `any` | [any_release](Pred.lean) | `ok (m.any id)` |
| `all` | [all_release](All.lean) | `ok (m.all id)` |

These are success equalities including the empty vector. For that vector
`none` and `all` return true and `any` returns false.

[Pred.lean](Pred.lean) proves by induction on the remaining slice that the
short-circuiting scan terminates with the specified Boolean observation.
It uses the release [Blocks::next proof](../counts/Blocks.lean).
[All.lean](All.lean) checks the stateful closure. Each call tests the
previous block and saves the current block. The initial previous value is
all ones. The final saved value must equal the mask for the logical bits
in the last block. [Logic.lean](Logic.lean) checks the mask computation and
connects the per-block tests to the logical bits, including partial blocks.

## Translation and trusted library behavior

The runner adds the three entry points to the default extraction. It
checks [generated file hashes](generated.sha256) and imports only the
generated types and functions alongside [explicit models](FunsExternal.lean).
The generated external template is checked for drift and excluded from
compilation. The translator warns that the iterator dictionary lacks
`all` and `size_hint`, and that the range step dictionary lacks two
overflowing methods. The predicate paths use direct calls to the modeled
`Iterator::all`, the extracted `Blocks::next`, slice iteration and optional
cloning. The slice size hint model and range stepping are unused here.

The model implements the [pinned standard library](core.sha256) behavior
of short-circuiting on the first false predicate, threading the advanced
iterator and capture through successful calls. Correspondence to Rust's
`try_fold` implementation and the library models of cloning and iteration
is trusted.

Aeneas emits an extra writeback function for the closure capturing
`last_word` by mutable reference. The stock `FnMut` dictionary has no
field for this result. Two local Lean syntax rules select library
signatures for this specific closure's `FnOnce` and `FnMut` dictionaries
and its call to `Iterator::all`. The adapter passes the generated callback
its current capture and applies the returned writeback. The checked
`captured_step` theorem shows this writeback is the identity and the
new capture equals the current block. This interpretation is specific to
this closure. The Rust source, generated files and tool binaries stay
unchanged.

## Replay

After preparing the [managed default package](../../README.md), run these
commands from the version directory.

```sh
bash aeneas/predicates/verify.sh
cargo +1.91.1 test --locked --offline --lib
cargo +1.91.1 test --locked --offline --lib --all-features
```

The proof runner uses the [same pinned inputs](../counts/inputs.sha256)
as the block-count supplement. It rebuilds the Lean modules in a fresh
directory and checks fingerprints before and after. The native library
runs are separate from the formal results. They passed 61 default-feature
and 64 all-feature tests on 2026-12-25.

Fresh replay `predicates.oZjtFxgc` passed on 2026-12-25. All three
generated files matched, every module compiled with Lean warnings treated
as errors and the input fingerprints agreed. The [audit](Audit.lean)
checked seven theorems and the three generated public functions. Every
root used only `propext`, `Classical.choice` and `Quot.sound`. This replay
is separate from the original managed audit and report mappings.
