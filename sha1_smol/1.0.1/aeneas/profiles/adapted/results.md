# sha1_smol 1.0.1 — adapted profile results (add-only verification rewrite)

## Local replay on 2026-12-23

The offline replay `adapted-maqnk9hg` on `aarch64-apple-darwin` passed the
63-root Lean audit with matching input fingerprints. The extra roots include
the adapted ordering operations and slice conversion. The authored lemma
`digest_cmp_exact` replaces the earlier apostrophe-suffixed name to comply
with the managed audit identifier grammar. Its statement and proof are unchanged.
Managed lint passed for both profiles. The native checks passed separately.
These results concern functional contracts for the adapted implementation.
The release API mappings are unchanged.

## Previous evidence

Managed run `.work/runs/adapted-qqedvmxg` passed on `aarch64-apple-darwin`
(2026-12-15): derivation check of `.work/adapted`, native tests including the
release-vs-adapted differential test in debug and release, exact regeneration
of the extracted model, standard Lake build, the named theorem audit of 55
theorems, and identical before/after input fingerprints. Command, from the
version root:
`PATH=/opt/homebrew/opt/rustup/bin:$PATH RUSTUP_AUTO_INSTALL=0 bash scripts/verify.sh --offline --profile adapted`.

## What the adaptation is

`scripts/derive.py` builds `.work/adapted` from the checksum-checked release:
`src/lib.rs` is the release file followed by
[`adaptation/adapted.rs`](adaptation/adapted.rs); `Cargo.toml` is the release
manifest plus an empty `[workspace]`; nothing else changes. No release byte is
removed or modified. The added module `adapted` contains, each documented with
the release body it mirrors:

| Adapted item | Release body | Substitutions |
| --- | --- | --- |
| `as_block_adapted` | `as_block` | same `assert!`; raw-pointer cast → `<&[u8; 64]>::try_from` |
| `Sha1State::process_adapted` | `Sha1State::process` | verbatim except `for (i, word) in words.iter_mut().enumerate()` → index loop over the same 16 words |
| `input_adapted` | `Blocks::input` + `update` closure | closure body inlined; `clone_from_slice` (on `u8`) → `copy_from_slice`; `chunks(64)` → index loop over the same chunks; `assert_eq!(len, 0)` → `assert!(len == 0)` |
| `Sha1::update_adapted`, `from_adapted`, `digest_adapted` | `update`, `from`, `digest` | call the adapted helpers; `digest` uses `copy_from_slice` |
| `sha1_eq_adapted`, `blocks_eq_adapted` | derived `PartialEq` for `Sha1`; `Blocks::eq` | tuple comparison → component-wise `&&` |
| `digest_cmp_adapted` | derived `Ord` for `Digest` | `[u32; 5]` order → lexicographic element loop |

Correspondence to the release is **not proved**. It rests on review of these
substitutions and on the native differential test
`adapted::differential::update_digest_from_eq_cmp_agree` (thousands of random
and every two-call split of messages shorter than 200 bytes, plus 2000 random `process` blocks),
which passed in debug and release. **These theorems are proofs about the
adapted functions, not about the release APIs.**

## Core results against the FIPS 180-4 model (`Sha1Spec`)

| Theorem | Statement (premises) |
| --- | --- |
| `Sha1Proofs.process_correct` | `process_adapted` succeeds for every state and block and returns `compress H block` (FIPS §6.1.2, all 80 rounds and the final additions). |
| `Sha1Proofs.update_spec` | C-UPDATE: from `Rep s m`, `update_adapted s data` succeeds with `Rep s' (m ++ data)` (premise `8·|m ++ data| < 2^64`). |
| `Sha1Proofs.update_seq_spec` | C-UPDATE-SEQ: any sequence of updates from `Sha1::new` absorbs the concatenation. |
| `Sha1Proofs.multi_update_eq_one_shot` | Any split of a message into update calls gives the same `Digest` as one update with the whole message, and its words are `sha1Words` of the message. |
| `Sha1Proofs.digest_spec`, `digest_bytes_spec` | C-DIGEST: from `Rep s m` (`8·|m| < 2^64`), `digest_adapted` succeeds and `Digest::bytes` of the result is exactly `sha1 m` (padding §5.1.1, parsing §5.2.1, iteration §6.1.2). |
| `Sha1Proofs.from_spec` | C-FROM for every `AsRef<[u8]>` instance whose `as_ref` returns a slice `x` (`8·|x| < 2^64`). Generic over the instance: neither required concrete instance (`&[u8]`, `&str`) is discharged — the pinned backend models `AsRef` only for arrays and does not model `str::as_bytes`. |
| `Sha1Proofs.Digest.blocksOf_pad` | Pure lemma: the padded message's blocks are the processed blocks followed by the one or two blocks the code builds in `last`. |
| `Sha1Proofs.Update.input_spec` | Helper obligation for `Blocks::input`: buffered bytes, block count, `len` and chaining words after any input. |
| `Sha1Proofs.digest_cmp_spec` | C-DORD for the adapted `Ord::cmp`: lexicographic order of the five words as unsigned integers. |
| `Sha1Proofs.Compare.sha1_eq_spec` | Adapted derived `PartialEq` for `Sha1` is structural equality of every field, including all 64 buffer bytes. |

The spec model's own sanity checks (`Sha1Spec.lean`) evaluate the FIPS/NIST
vectors `""`, `"abc"` and the 56-byte two-block message, and the crate's
`"Hello World!"`, by kernel reduction.

## Checked refutations (adapted model)

| Inferred expectation (spec) | Theorem | Finding |
| --- | --- | --- |
| E-SHA1-OBS / E-SHA1-RESET: hashers of the same message compare equal | `sha1_eq_not_observational` (fresh hasher vs reset hasher with stale bytes) and `reset_not_eq_new` (any 1–63-byte input with a nonzero first byte, then `reset`) | [SHA1-004](../../../verification/findings/SHA1-004.md) |

## Not covered here

`PartialOrd::partial_cmp` for `Digest`, `PartialOrd`/`Ord` for `Sha1`, and
`FromStr for Digest` are not adapted (see the [API ledger](../default/api-inventory.md)).
The 35 release-body theorems of the default profile are re-audited here: the
Rust bodies are byte-identical, and the shared generated Lean definitions are
identical (only `Source:` comment paths differ).
