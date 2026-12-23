# CESU-8 extraction boundaries

On 2026-11-28 UTC, the docs.rs latest release at [docs.rs](https://docs.rs/crate/cesu8/latest) resolved to `cesu8` 1.1.0. The unversioned crates.io API returned HTTP 403 during the latest-version check. The earlier successful version-specific registry capture pinned the archive at SHA-256 `6d43a04d8753f35258c91f8ec639f792891f748a1edbd759cf1dcea3382ad83c`. The full release inventory is in `source.lock.json`.

The probes used `aarch64-apple-darwin`, the default features, `cargo --lib --locked`, and the Aeneas and Charon revisions in the managed tool locks. Both tools were unpatched. The observed ancestor Cargo configuration supplied an unused `creusot-std` patch. The managed verification snapshots config file hashes and checks them again after verification. The observed `.cargo/config.toml` SHA-256 was `06f72117aa7d62643bcc985492d51243b06d64f8c28b1d766d35b3597f837bed`. Charon logged that Miri sysroot preparation could not write to its default cache in this session and used the pinned compiler's default sysroot.

Run the original-release probes after managed setup.

```bash
bash cesu8/1.1.0/scripts/probe-release-boundaries.sh
```

| Release entry | Observed result |
| --- | --- |
| `to_cesu8_internal`, `decode_from_iter`, `from_cesu8_internal` | Charon emitted LLBC. Aeneas exited 2 in signature translation at `core/src/iter/traits/iterator.rs:42`, with an internal error. |
| `is_valid_cesu8` | Aeneas emitted Lean containing axioms for `core.str.iter.Bytes`, its `Iterator::next`, and `str::bytes`. The shared extraction checker rejected the generated file. |
| `is_valid_java_cesu8` | Charon emitted LLBC. Aeneas exited 2 and reported `Unimplemented` at `core/src/str/pattern.rs:99`. |

The original probe evidence is in the local `.work/release-boundaries-U5nn9f6X/` run. For each `crate::...` selection, the script retains the exact extraction configuration, LLBC, diagnostics and status. The release surrogate and width helpers extract successfully under the default profile.

The indexed adaptation replaces iterator traversal and bulk appends with checked indexing and ordered writes. Separate private byte-slice inputs isolate the Rust string and ownership boundaries. The adapted cores `encode_bytes` and `decode_from_iter` and the byte scans regenerate as a Lean module free of generated axioms. Probes retaining the higher-level string wrappers emitted opaque declarations for `str::as_bytes`, `str::from_utf8`, `Utf8Error`, unchecked `String` construction and borrowed/owned library operations. Those wrapper probes therefore supply extraction diagnostics rather than theorem evidence. See the adapted profile for the exact source patch and proofs of translated byte-slice behavior.

The adapted fallback now has a total contract on every byte slice under its modeled length bound. A checked theorem equates the factored Lean step to the generated decoder branch tree, and the loop proof establishes both exact canonical acceptance and rejection when no grammar witness exists. The grammar and scalar-text formulations are equivalent. The adapted scans also have checked scalar-text corollaries. Public coverage still requires verification of the Rust string, UTF-8 validation and ownership paths and formal correspondence to the release functions.

## Explicit selection of standard-library bodies

Additional diagnostics explicitly included the relevant pinned standard-library definitions in Charon's selection. Charon produced LLBC for all five probes. Aeneas reported the failures below with the pinned compiler's default sysroot. The first attempt could not create the Miri cache staging directory. A retry with a writable cache reached the sysroot dependency download and failed to fetch `wasip1` because DNS resolution of `index.crates.io` failed, so Charon again used the default sysroot. These runs give evidence for the reported configuration.

| Selected path | Aeneas result |
| --- | --- |
| Release standard compatibility and isolated `str::as_bytes` | Exit 1. The `&str` to `&[u8]` transmutation fails in `core/src/str/mod.rs:516`. |
| Release Java compatibility with the character pattern implementation | Exit 2. Signature translation reports `Unimplemented` at `core/src/str/pattern.rs:99`. |
| Isolated first scalar through `str::chars` | Exit 1. The string byte-view transmutation fails, `Chars::next` reports an unexpected error at `core/src/str/iter.rs:42`, and `next_code_point` reaches a mutable-borrow copy error at `core/src/iter/traits/iterator.rs:78`. |
| Isolated `str::from_utf8` validation and unchecked conversion | Exit 1. The validator reports an inconsistent `PtrMetadata` projection at `core/src/str/validations.rs:128`, and the unchecked conversion rejects the reverse slice-to-string transmutation at `core/src/str/converts.rs:181`. |

The local directories `.work/str-selected-qEyfYfEh/` and `.work/str-miri-puniWO1Y/` retain the selection commands, statuses, LLBC and Aeneas diagnostics. The partial Lean files serve as diagnostics.

## Historical adapted decoder attempts

The adapted Lean probe `.work/decoder-step-proof/ArbitraryDebug.lean` exhausted its simplifier step budget in the generated decoder branch tree. The staged retry `ArbitraryFast.lean` reached the 2,000,000-heartbeat budget at `whnf`. Their logs are `debug-arbit.log` and `fast.log` in the same local directory. A subsequent branch-by-branch proof establishes rejection of a non-ASCII lead with width zero or four, except the Java C0 escape, and preserves the output vector on that step. The local conditional composition experiment `.work/adapted-lean-trial/ArbitraryCompose.lean` checked how whole-loop totality and exact grammar recognition would follow from a proof of every body branch. The complete branch premise remained open in that experiment. The conditional experiment is outside the maintained theorem inventory.

The staged retry was `bash cesu8/1.1.0/.work/decoder-step-proof/run.sh ArbitraryFast.lean` after preparing that scratch package. At line 786 Lean reported a deterministic timeout. The scratch source SHA-256 is `3c90f6093096e0f735b24cb3b3fa5e66ba3406027b2cf41ad8e99e489d4cb513`, and the log SHA-256 is `dcca9f487d79ac1e0cc9d883f92c05c936739f6f1ebee5ee7ed1a38ed2b9da5f`. The maintained proof factors the step in Lean and proves equality to the generated body.
