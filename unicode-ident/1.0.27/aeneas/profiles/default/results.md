# Verification results for unicode-ident 1.0.27

The managed default profile passed on 2026-11-30 JST on
`aarch64-apple-darwin` with the release's default build configuration.
Run `default-0ahth_n_` regenerated both maintained Lean models byte for byte,
rebuilt the local Lake package, audited 11 named theorems, and checked equal
before and after input fingerprints. The audit permits only `propext`,
`Classical.choice`, and `Quot.sound`.

| Subject | Checked guarantee |
| --- | --- |
| Adapted private `is_xid_start_codepoint` | For every modeled `u32` below U+110000, returns `Result.ok` with exact Unicode 18.0.0 `XID_Start` membership. |
| Adapted private `is_xid_continue_codepoint` | For the same domain, returns `Result.ok` with exact Unicode 18.0.0 `XID_Continue` membership. |
| Release `UNICODE_VERSION` | The constant extracted directly from the unchanged release equals `(18, 0, 0)`. |
| Supporting theorems | Prove generated execution agrees with mathematical bit lookup, check trie chunk bounds, prove the generated tables agree with the independently derived property ranges, and establish semantics of the range evaluator. |

The numeric domain includes surrogates, unassigned code points, and
noncharacters. The `Result.ok` statements cover successful checked array
accesses, casts, arithmetic and bit shifts in the generated 64-bit model.
The independent Unicode specification is regenerated from the pinned
Derived Core Properties file. The [theorem inventory](theorems.json) maps no
private theorem to a release callable.

## Extraction and release correspondence

The source lock pins the crates.io archive with SHA-256
`a2c754d6c33795a1c324727428e5a7dedb5b06195f9890bdbcba760d3e246563`.
The archive identifies release commit `c1ac3afb721f3cea6527bc2255340a04d0de3ca0`.
The profile uses unmodified Aeneas `be86ab0f1989d04944292b345b24c435be3ad10a`
and Charon `08d7c9d50144bd84848212c24701253585e90d1f`, extraction Rust
`nightly-2026-09-17`, native Rust `1.94.1`, and Lean `v4.35.0`.

The unchanged `is_xid_start` and `is_xid_continue` bodies reached LLBC
generation, but the Lean backend failed on each with `Unreachable`.
The diagnostic points to `extract/Extract.ml:487`. A separate minimal
`fn codepoint(ch: char) -> u32 { ch as u32 }` probe reached the same
backend error. The incomplete Lean from the release attempt is excluded.

The extraction input is replayed from the locked release and an explicit
patch. It uses numeric helpers with checked indexing and groups the
original table bytes into named 64-byte arrays. A flat numeric probe
extracted successfully, but its generated Lean exceeded the default
heartbeat and recursion limits. The grouped model built with the
unmodified tools and ordinary managed extraction.

The source-conversion boundary and the correspondence to the complete
release bodies are open. The public `char` wrappers and the original
unsafe leaf access have no direct formal execution theorem. The
[correspondence record](../../../verification/correspondence.md) describes
the source changes and input trust.

## Native observations

The managed run passed five release static-size tests and two release doc
tests. Independent native comparisons of the release and adapted code
with official Unicode data found zero mismatches for each predicate
over all 1,112,064 Rust scalar values. The release's separately run
compare test fails at U+0558 with the normalized archive's older
Unicode 16 reference dependency. See the [native record](../../../verification/native-results.md).

The independent [MSP430 finding](../../../verification/findings/UNICODE-IDENT-001.md)
shows that both release APIs classify U+10000 incorrectly in optimized
16-bit target code, where conversion to `usize` truncates its value.
This is code-generation evidence. It falls outside the 64-bit proof
scope and the managed native run.

## Reproduction and evidence

From the repository root after setup:

```sh
bash unicode-ident/1.0.27/scripts/verify.sh --offline
```

This run used the existing pinned Lake dependency cache. The runner
recorded inherited Cargo configuration identities before and after.
The outer Cargo lock includes an unused `creusot-std` patch entry
so that Cargo accepts it with the local ancestor configuration.
That crate is outside the resolved dependency graph.

The [audit summary](evidence/summary.json) and
[archive descriptor](evidence/archive.json) identify the accepted
run. The archive was verified locally and is stored under
`.work/evidence-archives`. The separately archived release extraction
probe, minimal character-cast probe, and MSP430 artifacts have SHA-256
digests `dc45226fe54a3af8179caf346412cd309eed5e12fb975e223f1bf80cc6efdc43`,
`36c811e251df72cd98d67986f2f6cae6db36455a35a6eb7ba19153cbec674af5`, and
`af5c05252fa2df052d154da87adb99c42c59bd74eca8c671cb840a41a1fcc43d`,
respectively. These archives are local-only.
