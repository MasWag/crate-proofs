# Trusted standard-library models

| Model | Where | Assumed | Not guaranteed |
| --- | --- | --- | --- |
| `String::new` | `src/lib.rs` `extern_spec!` | terminates and returns a string whose view is the empty sequence | allocation behaviour (none for an empty string) |
| `<String as Clone>::clone` | `src/lib.rs` `extern_spec!` | terminates and returns a string with the same view (character sequence) | allocation, capacity, out-of-memory abort |

All other calls use the contracts shipped with creusot-std 0.14.0 (pinned by `Cargo.lock` and
checked against its archive by the runner).
