# Creusot results for clap_lex 1.1.2

Creusot 0.14.0 closed **222 of 222 root goals in 76 generated modules** on aarch64-apple-darwin. This run covers the selected contracts in the verification workspace, including the adapted search, number and flag paths. [Evidence summary](evidence/summary.json)

## Checked behavior

| Surface | Checked contract |
| --- | --- |
| [`RawArgs` and `ArgCursor`](src/lib.rs) | `cursor` starts at zero. `next_os` and `next` return the optional argument and advance with saturation, even when the position is past the end. `peek_os` and `peek` report the same lookup without advancing. `is_end` checks the cursor against the list length. For `remaining`, the initial position is at most the length. The body sets the cursor to the length and checks the length and every item of any completed iterator trace against the original suffix. |
| [`OsStrExt` and `Split`](src/ext.rs) | `try_str` connects bytes to exact decoded text or an error at the maximal valid prefix. `starts_with`, `strip_prefix`, `contains`, `find`, and `split_once` check the specified prefix or first byte match, including empty patterns. For a nonempty delimiter, `split` and `Split::next` check the successive fields, pending suffix and stable exhaustion. Iterator laws and the rejoining lemma connect the completed output to the original bytes. |
| [`ParsedArg`](src/lib.rs) | The constructor preserves the argument. `to_value_os` exposes it and `to_value` returns exact UTF-8 or the original bytes. The six classifiers check their byte predicates. `to_long` splits at the first equal sign and decodes the name, preserving an optional value even when empty. `to_short` checks the prefix and initializes the flag state from the rest of the bytes. |
| [`ShortFlags`](src/lib.rs) | Construction separates the maximal valid scalar prefix and invalid suffix. `next_flag` and `Iterator::next` check a single scalar, the one-time invalid suffix and stable exhaustion. `advance_by` checks the exact state and error count on return. `next_value_os` returns the remaining bytes and clears the state. `is_empty` and `is_negative_number` check their exact conditions. |
| [Number scan](src/lib.rs) | The finite byte loop checks the whole-input grammar, including empty input, an optional decimal point after digits, and an exponent that needs digits. The indexed variant checks termination. |

The `remaining` trace assertion is internal to the body. Creusot 0.14.0 cannot use the opaque `impl Iterator` return type in the postcondition macro. `advance_by` keeps the release loop and checks partial correctness. The generated `Clone` and `Debug` goals for `ShortFlags` check their available type obligations. The selected contracts give no guarantee about clone equivalence or formatted text.

The proof uses a Unix encoded-byte model, exact standard UTF-8 observations, and the [standard `CharIndices::next` boundary](src/flags_model.rs). The contracts and correspondence review describe the altered executable expressions, the model assumptions and the conditions for claiming the listed properties. The checked code and the release remain separate subjects. [Contract interpretation](specification.md) · [Release correspondence](correspondence.md)

## Remaining scope

`RawArgs::from_args`, `RawArgs::new`, `From::from`, and `RawArgs::insert` still need contracts for environment input or the generic conversion iterator. `ParsedArg::display` still needs a model of the lossy conversion. The selected Creusot workspace leaves `seek` outside its proof because the modeled out-of-range signed cast did not establish the release's wraparound interpretation. The earlier Aeneas proof covers that method. [Translation probes](verification/translation.md) · [Aeneas results](../aeneas/profiles/default/results.md)

## Reproduction

On December 14, 2026, `run-lyykle4x` compiled in a fresh workspace outside the repository Cargo configuration, enumerated the generated roots with Why3, and matched that inventory against `targets.json`. Why3find ran with the cache disabled. The runner checked the reported proof trees and the valid results in the saved Why3 sessions. Rust sources, configuration and selected tool fingerprints matched before and after the run. The local archive retains both snapshots, the generated Coma and proof sessions, the locked Cargo metadata and the raw logs. [Expected roots](targets.json) · [Local archive](evidence/archive.json)

The independent native comparison passed in debug and optimized builds on Rust 1.94.1. Each build matched 65,547 argument inputs across the locked release and the verification workspace, including every two-byte Unix argument and the additional UTF-8, delimiter and cursor cases in the harness. These finite comparisons support source correspondence. Formal equivalence to the distributed release and formal equivalence between the two verifiers' specifications remain open. [Native comparison](native/comparison.rs)
