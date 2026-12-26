# Verification and publication review

## Report 116, 2026-12-26

[Report 116](https://proofs.rs/report/116) adds three claims for
[borrowed iteration](../bit-vec/0.10.2/publication/recordings/iter/README.md)
in bit-vec 0.10.2. The public APIs, preconditions, run ID and evidence links
matched the recording at [85ab9b7f](https://github.com/MasWag/crate-proofs/tree/85ab9b7f11177869e9771ce46ac94e638a2d82d6).
These claims cover iterator creation, forward traversal and stepping from
either end. [Report 111](https://proofs.rs/report/111) covers cloning,
skipping and length hints separately.

## Reports 108–115, 2026-12-25

[Eight Aeneas packages](supplemental-recordings.md) added 25 claims from
[source commit 8a1b9478](https://github.com/MasWag/crate-proofs/tree/8a1b94782cf4f0fd3a2439cc8ec072f4ad8817e3).
The public reports matched the submitted run IDs, APIs, preconditions and
evidence links. The service trimmed final newlines in the report text.
All earlier reports and findings retain their own scope.

## Reports 104–107, 2026-12-25

Four reports from [source commit b4e77d84](https://github.com/MasWag/crate-proofs/tree/b4e77d84c096e3ce6be44935506046e68876fa17)
added 78 claims. All public claims, preconditions, source links, run identifiers
and report text matched the validated submissions. These reports retain
the earlier claims and findings in their original reports.

| Report | Claims | Recording scope |
|---|---:|---|
| [104](https://proofs.rs/report/104) | 10 | Set and clear bit counts on five primitive types. The [recording copy](../bit-vec/0.10.2/creusot/population/publication/README.md) expands a macro to give each method its own source location. |
| [105](https://proofs.rs/report/105) | 60 | CRC clone and clone_from under the [static-reference and array-copy assumptions](../crc/3.4.0/publication/constructors-and-cloning.md). |
| [106](https://proofs.rs/report/106) | 5 | Construction of coherent sixteen-lane CRC tables for all five word types, subject to the width and polynomial bounds. |
| [107](https://proofs.rs/report/107) | 3 | Minimum exact CIDR covers for IPv4, IPv6 and mixed networks with valid prefixes. The [recording package](../ipnet/2.12.2/publication/aggregate/README.md) uses the reviewed runtime and library models. |

### Local proof work supporting these reports

The following results extend the December 24 work. All three packages
use their original release operations. Each linked verification procedure
describes its own translation and library assumptions.

| Package | New local result | Scope |
|---|---|---|
| [bit-vec 0.10.2](../bit-vec/0.10.2/creusot/population/README.md) | Creusot closed all 11 remaining block-counting bodies. The selection covers 184 of 197 closed roots. | Ten primitive counting contracts are trusted. The generic default requires a stronger count bound. Whole-vector counting is outside this run. |
| [crc 3.4.0](../crc/3.4.0/aeneas/profiles/stage2/results.md) | All five sixteen-lane constructors establish cache coherence. The managed profiles cover 111 of 171 callable instances. | The [60 additional clone proofs](../crc/3.4.0/aeneas/cloning/README.md) rely on static reference recovery. Digest has a static lifetime restriction and Crc uses a Copy-array model. |
| [ipnet 2.12.2](../ipnet/2.12.2/aeneas/aggregate/README.md) | Lean proved normal return, exact address union and minimum CIDR count for IPv4, IPv6 and mixed aggregation. | Requires valid prefixes and the reviewed standard-library models. Allocation failure is outside scope. |

The [local evidence inventory](local-evidence.md) records the earlier
untracked files separately from these new proof inputs. Its checksums
identify local copies and do not replace the underlying evidence.

## Reports 97–102, 2026-12-24

Six reports from [source commit 8031b880](https://github.com/MasWag/crate-proofs/tree/8031b88071c5acdff2bf19bd58501012030a6292)
added 262 claims and three findings. The public API identifiers, preconditions, evidence links,
run IDs and report prose matched the reviewed submissions.

| Report | Claims | Recording scope |
|---|---:|---|
| [97](https://proofs.rs/report/97) | 1 | Adapted u32 `BitSet::clone_from` with debug assertions disabled. Both byte constructors passed as supporting proofs. |
| [98](https://proofs.rs/report/98) | 2 | Both Unicode XID predicates under scalar normalization and a binary search success model. |
| [99](https://proofs.rs/report/99) | 10 | All ten scalar `decode_var` implementations. The recording copy expands the eight macro invocations for declaration discovery. |
| [100](https://proofs.rs/report/100) | 4 | Adapted SHA-1 initialization, reset, conditional digest and byte output. The recording used a ten-second solver setting for the four bodies. |
| [101](https://proofs.rs/report/101) | 85 | CRC stage 2, including ten new message contracts for `Table<16>`. The [recorder instructions](../crc/3.4.0/publication/README.md) explain how the local Lake dependency is built. |
| [102](https://proofs.rs/report/102) | 160 | Network arithmetic, containment, ranges and subnet iteration. The [recorder instructions](../ipnet/2.12.2/publication/README.md) describe the patched toolchain and editorial update. |

The 160 ipnet contracts refer to 151 distinct API labels. We checked the
three published findings against the historical schema and allocation
observations. Those optional integrations are outside the formal claims.

## Local proof work, 2026-12-24

These results extend the December 23 snapshot below. Root counts include supporting proofs. Native tests
and source comparisons are separate checks.

| Package | Locally checked scope | Limits |
|---|---|---|
| [crc](../crc/3.4.0/aeneas/profiles/stage2/results.md) | Ten new Aeneas and Lean proofs cover `Table<16>` checksum and digest update for all five storage types. Across all three table configurations this gives 15 of 15 specializations of each method and 106 of 171 callable instances overall. | The sixteen-row proofs require a coherent cache, `len + 16 <= usize::MAX` and the stated parameter and state bounds. Five constructors and 60 cloning instances remain outside coverage. |
| [integer-encoding](../integer-encoding/4.1.0/creusot/results.md) | Creusot checked 107 roots for the ten remaining scalar decoders. Together with Aeneas this covers 90 of 90 scalar method instances on the reviewed 64-bit target. | The two 64-bit decoders have termination proofs. The eight wrappers have partial correctness proofs. Generic and async I/O are outside scope. |
| [bit-set](../bit-set/0.11.1/creusot/results.md) | Creusot checked 290 of 290 release roots, including both `clone_from` trait refinements. | This uses the existing adapted u32 profile. The debug assertions require a valid source, leaving the two unrestricted debug refinements open. |
| [unicode-xid](../unicode-xid/0.2.6/aeneas/profiles/scalar/results.md) | Aeneas and Lean checked 16 roots for both classifiers against Unicode 16.0.0. The Rust statics are unchanged. | A separate scalar profile normalizes characters in the intermediate representation and models the success condition of standard binary search. |
| [sha1_smol](../sha1_smol/1.0.1/creusot/results.md) | Creusot checked all 121 selected roots for helpers, compression against a transcription, buffering, construction, reset, finalization and byte output. | The verification copy uses the documented adaptations. The streaming closure, `update` and `from` remain outside these proofs. |

For [ipnet](../ipnet/2.12.2/README.md), the retained audit of 625 roots for
160 mappings passed receipt and input checks. Recording rebuilt the Lean
models and checked all 160 mapped theorems without repeating extraction.
Aggregation still needs models for iterator adapters, sorting, mutable slice
writeback and vector extension.

## Review snapshot, 2026-12-23

The remaining sections describe the earlier review and its historical runs.
The local results above supersede the corresponding open items.

## Published work

The [inventory](publications.json) covers 71 public MasWag reports on 50 versions.
The [README](../README.md#public-reports) links each report. All public records
showed completed runs with zero failed checks. Their source commits are
ancestors of main. These are author-recorded runs. This review
did not replay every historical recording. Findings include conditions,
ambiguities and defects. Overlapping profiles count separately.

| Tool | Reports | Claims | Findings |
|---|---:|---:|---:|
| Aeneas | 42 | 495 | 40 |
| Creusot | 28 | 357 | 13 |
| Kani | 1 | 1 | 0 |

### Reports 86–96

All eleven reports use `132da558`. Their package files match the pushed
tip `ad5b67af`. The published API identifiers, paths, preconditions,
evidence lines, run IDs and report text matched the reviewed recordings.
The reports add 102 claims across seven new and four existing crate versions.
No new findings were submitted.

Eight Aeneas reports account for the 80 mappings below. The three Creusot
reports cover four [mime accessors](https://proofs.rs/report/86),
thirteen [humantime wrapper operations](https://proofs.rs/report/88)
and five [emoji predicates](https://proofs.rs/report/93). The proof of
`Mime::type_` remains supporting evidence outside the four mapped methods.
The humantime recording excludes adapted derives, parsing and formatting.
[Report 96](https://proofs.rs/report/96) records the phf_shared features
`default`, `ptrhash` and `std`. Its recording used the standalone package
feature fix described in the [recorder instructions](aeneas-recorder.md).

### Replay evidence for reports 85–96

[Report 85](https://proofs.rs/report/85) records the five Adler-32
contracts at `e73dd078`. The separate replay `check-Ds0CSVjE` regenerated
the same Lean model from the pinned submodule and audited 46 theorem roots.
Native tests passed separately with and without default features.

The following eight default profiles passed native checks, fresh extraction,
model comparison, theorem and axiom audits and before/after input checks.
Run IDs identify local evidence under each version's `.work/runs`.
Mappings count local theorem associations. Use the inventory above for
published coverage.

| Version | Run | Theorem roots | Mappings |
|---|---|---:|---:|
| base64ct/1.8.3 | default-pr_kdq0j | 4 | 2 |
| bytesize/2.9.0 | default-ri9ox_il | 23 | 23 |
| ipnetwork/0.21.1 | default-06nik65h | 16 | 16 |
| lru-slab/0.1.3 | default-mu8q__7p | 7 | 5 |
| phf_shared/0.14.0 | default-yw17xudk | 5 | 5 |
| siphasher/1.0.5 | default-6geqif3e | 23 | 23 |
| ucd-trie/0.1.8 | default-m5bq2t2n | 4 | 3 |
| utf16_iter/1.1.0 | default-plokcap_ | 3 | 3 |

All eight standalone packages passed the [input comparison](check-aeneas-publication.py),
the Lean build and the transitive axiom check for 80 mapped theorems.
For phf_shared use `--features ptrhash` with defaults enabled. The other
seven use default features. See the [recorder instructions](aeneas-recorder.md).

For ucd-trie, the two new theorems show that borrowing preserves all six
table sequences and that owned lookup implements the same membership
test under the table validity conditions. The builder and character
conversion remain outside scope. The base64ct profile covers line endings
and length helpers. The LRU and UTF-16 profiles cover observations.
The siphasher mappings do not establish the streaming algorithm.

The Creusot release selections also passed locally. See the current
[mime](../mime/0.3.18/creusot/results.md),
[humantime](../humantime/2.4.0/creusot/results.md),
[unicode-properties](../unicode-properties/0.1.5/creusot/README.md)
and [ident_case](../ident_case/1.0.1/creusot/results.md) profiles.
The last independently checks a default constructor already covered by
report 82. The humantime replay supersedes the historical drift notes below.
Its selected release and adapted goals have separate results.

### Historical profiles replayed on macOS arm64

All four runs passed fresh extraction, model comparison, the named theorem
and transitive axiom audits, and before/after input comparisons. Native
tests passed separately. The last column gives the SHA-256 prefix of
`.work/runs/<run>/result.json` in each workspace. These are local results.

| Workspace | Run | Theorem roots | API mappings | Receipt |
|---|---|---:|---:|---|
| crc/3.4.0 | `default-hoicuo0h` | 63 | 21 | `9dc19b9ee6ce1bff` |
| crc/3.4.0 | `stage2-_i65o0vb` | 700 | 75 | `325c1c9a42141f76` |
| integer-encoding/4.1.0/aeneas | `default-mikln6m5` | 163 | 80 | `eb6c1e505972881a` |
| ipnet/2.12.2 | `default-_94on_18` | 625 | 160 | `fbb8fbd952a56f58` |

- CRC default covers table access and marker copying. Stage 2 covers
  conditional checksum and update results for `Table<0>` and `Table<1>`.
  It requires a coherent cache for `Table<1>`. Digest initialization and
  finalization for `Table<16>` leave message processing open.
- Integer encoding covers 80 of 90 built-in scalar contracts. Ten additional
  short-buffer results concern existing mappings. Pointer-sized FixedInt
  proofs assume 64 bits. Generic and async I/O remain outside formal scope.
- IP network arithmetic and iterator contracts use the pinned runtime model.
  Runtime-check equality and shift overflow checks passed. Keep this run local.

The CRC adapters now create the catalog cache on first use. The shared runner
resolves the legacy Aeneas path in the ipnet Lake file to the pinned backend.
The five regenerated integer-encoding and ipnet files differ only in source
paths in comments. Linux models were neither refreshed nor tested.
The local tool builds used GNU Make 4.4.1 and an isolated OCaml 5.4.0 switch
configured with `ac_cv_func_pipe2=no` for macOS compatibility.

### Reports 74–84

The eleven reports add 88 public claims. Nine Aeneas reports account
for 84 claims. The two Creusot reports cover the data-encoding specification
constructors and the bit-set u32 implementations of Clone and Default.
For each report, the published API identifiers and paths, premises, evidence
lines, run ID, source revision and report text matched the reviewed recording
and configuration. No new findings were submitted.

Reports 74–77 and 81 use `a30ee4b4`. Reports 78–80 and 82–84 use
`e73dd078`, which clarifies the block type and parameter representation
requirements, narrows report wording and selects the exact package
version in the recorder. Neither change to the assumptions required
changing a Rust body or Lean theorem.

### Creusot follow-up

Reports [69](https://proofs.rs/report/69), [70](https://proofs.rs/report/70),
[71](https://proofs.rs/report/71), [72](https://proofs.rs/report/72) and
[73](https://proofs.rs/report/73) add 39 claims across five releases.
The public API paths, preconditions and evidence lines matched the recorded
contracts. Each report links to the pushed commit used by the recorder.
The local proofs also cover helpers, trait obligations and some methods
that the recorder cannot map to the public catalogue. For example, report
70 records input conversion and the optional callback wrapper. The
[reader profile](../untrusted/0.9.0/creusot/results.md) also checks the bulk
reader. The private slice conversion was excluded from the publication run.

These publications supersede the earlier Creusot readiness notes for these
five versions. Their separate Aeneas profiles retain their own status.

Use Python 3.11+ and a full Git checkout. The combined local command
`PYTHON=python3.12 bash scripts/test-publications.sh` checks the inventory,
the clock-dbm source archive and the repository test suite.
For the inventory alone, run `python3 scripts/check-publications.py`
offline. Add `--online` to compare the public catalogue and report metadata.
Review new or revised reports against the original run, source, profile and
premises before editing the JSON. Run with `--write-readme` to regenerate the
table. A report ID resolves under `https://proofs.rs/report/` and a run UUID
under `https://proofs.rs/api/v1/runs/{run}/sarif`. The profile is a short scope
label. Exact features and limitations remain in the report and its source.
The checker verifies metadata, history, selected file presence and TOML syntax.
It cannot validate contract adequacy or the recorder schema.

All 29 remote branch tips from this review were integrated. The standalone utf-8
history contributed its crate while shared helpers retained the dependency
trait selector and bs58 runner fix. The heck documentation links both tools.
The local clock-dbm wrapper and archive were reconciled with the publication
snapshot. Its archive comparison passed without a full Creusot replay.

The isolated checkout excludes the original machine-specific Cargo patch.
Locked offline metadata resolved for form_urlencoded, httpdate and percent-encoding.
The 57 historical lockfiles mentioning creusot-std 0.15.0-dev list it only as
an unused patch. Changing those files would change historical fingerprints.
The adler2 submodule pin matches release documentation and resolves upstream.
Its replay requires a submodule checkout.

The original working directory remains separate. Local differences including
the cesu8 development variant, lexical-parse-integer harness and leb128fmt draft
remain there. This branch uses the published lineages. Local receipts, raw logs
and unpublished workspaces were not imported as published code.

## Local follow-up

This section supersedes the initial candidate assessment below. All ten Aeneas
drafts passed the layout and package derivation checks. The table lists fresh
offline runs on Apple Silicon. Each entry gives a local run ID and its number
of audited theorem roots, including helpers. The audit and input hashes were
checked against the retained receipts. Configured native tests passed separately.
The 21 runs cover 124 default, 400 adapted and five iterator theorem roots.
For humantime the five Python bytecode files differed between directories.
Their hashes were checked against the retained isolated cache. The Python
sources matched the working tree. These local runs are separate from
the public reports listed in the inventory.

| Version | Default | Adapted | Iterator |
|---|---|---|---|
| anstyle-parse/1.0.1 | `default-1ebc7l06` (22) | `adapted-9vheaduo` (16) | — |
| bit-set/0.11.1 | `default-u3a3xrm4` (13) | `adapted-djjd14vc` (51) | — |
| bit-vec/0.10.2 | `default-amcwgrk6` (15) | `adapted-c23m0qrp` (41) | `iter-bzyqdykj` (5) |
| data-encoding/2.11.1 | `default-lhcwngeu` (18) | `adapted-vkh0k3ku` (64) | — |
| glob/0.3.4 | `default-r64ntw_j` (4) | `adapted-xfec_j0p` (39) | — |
| humantime/2.4.0 | `default-psqbgb1z` (3) | `adapted-vl_qu3at` (49) | — |
| ident_case/1.0.1 | `default-h8kg6o6y` (3) | `adapted-m3wldymb` (38) | — |
| mime/0.3.18 | `default-w7i4swka` (10) | `adapted-sygx4zon` (24) | — |
| sha1_smol/1.0.1 | `default-03yjk71v` (35) | `adapted-maqnk9hg` (63) | — |
| unicode-xid/0.2.6 | `default-82zejjh_` (1) | `adapted-tsr5fc8j` (15) | — |

- **ident_case** now builds with the missing modules. The three default
  mappings stay separate from the 38 adapted and supporting results.
- **data-encoding** also passed the Creusot replay `run-ve66c15w`, with
  45 roots across 15 modules and three native tests in each build mode.
  The clone contract preserves padding presence. The trusted character
  contract leaves its value unspecified.
- **glob** now documents the adapted escape round trip for all four settings
  of the two literal flags under case sensitivity, code-point agreement and
  `3 × length + 4 ≤ usize::MAX`. The general matcher counterexamples remain.
- **sha1_smol** passed lint after a theorem identifier was made compatible
  with the audit grammar. The expanded adapted audit checks functional
  behavior. The separate Creusot draft remains incomplete.
- **unicode-xid** still lacks release-body proofs for the proposed classifier
  mappings. Keep them out of a release report. The numeric transcription
  and the release constant have different scopes.
- **humantime** passed the expanded 49-root adapted audit. The parser returns
  the exact documented duration for valid UTF-8 inputs with no whitespace
  inside a number, a successful documented parse and the `SimpleSpans`
  bounds. The offset lemma describes the documentation model only.

### Publication selections

Commit `cc389dae` contains nine Aeneas packages with 84 mappings to
release APIs. The [recorder notes](aeneas-recorder.md) explain the
publication-only changes. For bit-set and data-encoding pass
`--no-default-features`. The other seven use default features.
Each package passed its derivation and mapping check in a clean snapshot.
All nine standalone Lean packages built from that snapshot with pinned
Lake dependencies. A separate local check used the recorder's theorem
and axiom audit on all 84 mappings. Every name resolved to a theorem
and the only permitted axioms were propext, Classical.choice and Quot.sound.
Supplementary proofs on adapted copies are excluded from the 84 mappings.
These checks provide no publication receipts. Consult the public inventory
for recorded runs. Draft investigation notes remain separate from the reports.

Two Creusot selections passed their package checks in the same snapshot.

- **bit-set** closed all 286 required roots in `run-1za3itkj` and 288 of
  290 overall. Byte packing uses the existing A5 byte reversal and S5 model
  under `8 * len <= usize::MAX`. The two `clone_from` bodies require valid
  sources, leaving their trait refinements open. The earlier standalone
  package closed 245 roots without byte packing or these bodies.
  [Report 81](https://proofs.rs/report/81) uses a narrower
  [24-module recording](../bit-set/0.11.1/creusot/publication/README.md)
  to avoid claims about the bundled bit-vector module.
  Native differential tests passed in debug and release builds.
- **data-encoding** maps only Specification::new and Default::default.
  The 45 local roots include supporting obligations.

Keep the other incomplete Creusot profiles separate. The humantime
inputs have changed since the retained runs. The sha1_smol records
establish translation and an inventory, with no completed proof receipt.
The unicode-xid draft changes table storage from static to const and
relies on a model of binary_search_by. It has no completed proof receipt.
Earlier profile status and run IDs below describe the initial snapshot.

## Initial candidate assessment

The ten versions below are local drafts. Review used isolated copies of
the original working tree, including its shared scripts. These results apply to
those inputs. Local-only drafts and raw run files are absent from a fresh clone.
Run IDs identify local records under each version's `.work/runs/` or
`creusot/.work/runs/`. Recheck inputs when porting a draft to this branch.

- **Review for limited default recording** — anstyle-parse, bit-set, bit-vec,
  data-encoding, glob, humantime and mime. Verify discovered API names,
  preconditions and report wording first. Remove or refresh statements about
  changed supporting profiles. None was recorded in this campaign.
- **Repair before recording** — ident_case has mismatched package files.
  sha1_smol has a managed lint failure and incomplete Creusot results.
- **Hold release mappings** — unicode-xid's two proposed claims rely on
  adapted models. Its freshly checked release constant is not a callable API.
- **Creusot** — no new package cleared all proof, derivation and recorder
  checks. Start with mime's recorder compatibility and the data-encoding
  inventory failure. The remaining dispositions are listed below.

## Aeneas readiness

All ten source inventories passed. Package checks use Python 3.12 and publication/check.py. Mappings count draft entries only. Runs use the locked offline default profile on aarch64-apple-darwin in an isolated copy. Passing requires regenerated models, a named theorem and transitive axiom audit, and stable fingerprints. Native tests are separate observations. No CLI recording or publication was attempted.

| Crate | Package | Mappings | Default replay and audited theorems | Native | Scope and remaining work |
|---|---|---:|---|---|---|
| anstyle-parse 1.0.1 | Pass | 15 | Pass, 22 (default-y7gxl0xq) | Pass | Params, iteration and traits. State transitions and parser advancement are adapted. |
| bit-set 0.11.1 | Pass | 11 | Pass, 13 (default-p5prr_9t) | Pass | u32 constructors, access, membership and clone require LawfulU32 and bit-vec 0.10.1. Set operations and iteration are adapted. |
| bit-vec 0.10.2 | Pass | 14 | Pass, 15 (default-8zgjdh2j) | Pass | Generic access, creation, clone and owning iteration assume LawfulBlock. Borrowed iteration has its own profile. Adapted growth and mutation evidence needs refresh. |
| data-encoding 2.11.1 | Pass | 16 | Pass, 18 (default-blyxd6yw) | Pass | Accessors, character tests and traits. Encoding and decoding use adapted bodies with changed proof files. |
| glob 0.3.4 | Pass | 4 | Pass, 4 (default-5maugfms) | Pass | MatchOptions only. Parser and matcher use adapted bodies with changed proof files. |
| humantime 2.4.0 | Pass | 2 | Pass, 3 (default-galkbmzj) | Pass | TimestampError traits only. Adapted duration and RFC 3339 processing has changed extraction and model inputs. |
| ident_case 1.0.1 | Fail | 3 | Pass, 3 (default-c302e3hv) | Pass | Default, equality and clone. Hold package. Adapted case conversion and spelling package lacks RoundTrip, Scratch and Utf8 and differs in Proofs.lean. |
| mime 0.3.18 | Pass | 7 | Pass, 10 (default-q99m7di7) | Pass | Selected accessors, constructor and traits. Parsing, comparisons and iteration rely on adaptations. |
| sha1_smol 1.0.1 | Pass | 12 | Pass, 35 (default-6qgqkdc_) | Pass | Construction, reset, bytes and traits. Compression, streaming and finalization are adapted. Hold adapted work. Current lint rejects the apostrophe in Sha1Proofs.digest_cmp_spec'. |
| unicode-xid 0.2.6 | Pass | 2 | Pass, 1 (default-aut5eixf) | Pass | Hold both proposed mappings. Only UNICODE_VERSION is proved on release code. Numeric transcriptions of XID lookups cannot establish the two release char methods. |

Adapted and bit-vec iter profiles were not replayed. The cited historical adapted runs for bit-vec, data-encoding, glob, humantime, ident_case and sha1_smol differ from current Lean or extraction files. Review those changes and rerun before relying on the supporting results. No release equivalence follows from differential tests.

Theorem names and modules for 84 of 86 draft entries appear in default inventories. The two exceptions are unicode-xid. Check API discovery for qualified names in mime, ident_case and data-encoding, and review expanded precondition prose in those packages and humantime. Mime::params covers iterator state only. Package derivation checks and managed-profile lint each passed for nine targets, with different exceptions as shown above.

## Creusot review of the ten candidates

Checks used isolated copies on Apple Silicon with Creusot 0.14.0. Run IDs below refer to local evidence under each Creusot workspace’s `.work/runs/`. Historical comparisons cover SHA-256 entries for repository files in `inputs-before.json`. Matching those files or passing a package checker alone does not establish a fresh proof or an accepted proofs.rs recording.

| Candidate | Evidence and scope | Blocker and next action |
| --- | --- | --- |
| anstyle-parse 1.0.1 | Derivation passed. Historical `run-955gl8fb` closed 193 selected roots for UTF-8 accumulation and construction. Parser state transitions and the full parser step remain excluded. | Parser specification, correspondence notes and targets changed. Replay the annotated copy, check publication-only exclusions and validate mappings for embedded utf8parse before recording. |
| bit-set 0.11.1 | Historical `run-8_99ujn6` closed 263/269 roots for a u32 profile with vendored bit-vec 0.10.1 and disclosed adaptations. Byte conversion and cloning depend on open helpers. | Package check failed for `src/bit_vec/mod.rs` and `src/iter.rs`. Recheck vendor correspondence, replay, regenerate the package and exclude conditional claims without closed dependencies. |
| bit-vec 0.10.2 | Historical `run-g8nlcbrd` closed 27 selected modules including one helper for an annotation-only copy. | Package source lacks newer accessor and removal contracts. The checker expects 32 modules. Reconcile the changed specification and targets, rederive and replay before updating counts. |
| data-encoding 2.11.1 | Historical `run-u1emp9xe` closed nine roots for defaults and traits, excluding encoding and decoding. Fresh `run-26i2vtrm` compiled then rejected eight unexpected Clone modules before proving. | Package source differs. Review new Clone derives, String model and refinements, classify every target and rerun before regenerating the package. |
| glob 0.3.4 | Feasibility probe only. No Creusot proof or package. | Keep parser and matcher claims out of Creusot until translation and UTF-8, string and ASCII model gaps are resolved. |
| humantime 2.4.0 | Draft checker matched 17 release and 10 adapted-derive entries against historical `run-yryz9lpj` for wrappers, constructors and traits. Parsing remains excluded. | Duration source and both adaptation and runner scripts changed. Replay both variants and their separate native comparisons, then refresh the mapping evidence. |
| ident_case 1.0.1 | Fresh `run-1xbmbat4` passed after retrying outside the sandbox. Only the release default returning RenameRule::None is claimed. Both equality targets stayed open as expected. Debug and release native tests passed separately. | No Creusot report package. Keep equality, case conversion and parsing excluded. |
| mime 0.3.18 | Historical `run-yq966cjw` matched local inputs and closed 38 selected roots. The nested `publication/creusot/crate` source, manifests and Why3 config match. All eight mapped methods match target names and declaration lines. | Validate the recording path and API import. Keep string boundary and offset premises beside accessor claims. No parser guarantee. |
| sha1_smol 1.0.1 | Package check passed for the annotated compression, buffering and finalization draft with adaptations A1–A3. `run-n3bmhqc5` timed out after 5,400 seconds. No complete run result located. | Replace the literal RESULT_PARAGRAPH placeholder only after a complete replay and audit. Keep update, streaming composition and from outside coverage. |
| unicode-xid 0.2.6 | Release classifier bodies with static-to-const tables and a trusted binary search contract. `run-u67j5jgd` timed out after 3,600 seconds. Later inventory generation supplies no proof. | Checker stops at missing publication Cargo.toml. Replay updated certificates and targets, audit both classifiers, run the native census separately and assemble the missing package. |

## Independent assessment of the original local evidence

The independent reviewer compared the ten Aeneas publication packages with their managed theorem inventories, Lean sources and the historical runs cited in each profile's results. Across 21 runs (default, adapted and the additional bit-vec iterator profile), all recorded statuses and theorem audits passed and every listed result-file SHA-256 matched the local file. These are historical records from the original workspace. They do not establish a fresh proof or authenticate the records themselves.

Nine packages propose 84 mappings whose ordered theorem names match their default inventories. Each corresponding module and theorem appeared in its historical audit. The draft package Lean files containing those declarations matched managed copies byte for byte. Trait names are qualified differently for data-encoding, ident_case and mime. For `Mime::params`, the theorem and premise preserve the representation-only limit even though the API label omits it. Confirm the recorder's discovered API names before submission. The two additional unicode-xid proposals match only adapted theorems.

The table compares existing path entries with SHA-256 values in the cited default run's input manifest against the original working tree. It excludes newly added paths absent from the manifest. A change to another verifier's files can affect the fingerprint without changing the theorem. Resolve drift before reusing any run as evidence for current inputs.

| Candidate | Default run | Differing paths | Review decision |
|---|---|---:|---|
| anstyle-parse | `default-a0va8v5w` | 9 | Creusot inputs changed. Recheck the UTF-8 path separately from the adapted parser state machine. The archive importer needs embedded module resolution. |
| bit-set | `default-edm40w6q` | 2 | Inspect the changed Creusot bit-vector and iterator files. Exclude the six recorded open roots from mapped claims. |
| bit-vec | `default-dj8eu86t` | 18 | Reconcile the adapted proofs, theorem inventory and report. Keep iterator support separate from the 14 default mappings. |
| data-encoding | `default-drnjde1t` | 4 | Recheck Creusot assumptions, source and comparisons. The release mappings do not establish the adapted codec. |
| glob | `default-ss6bw10y` | 2 | Replay the adapted API and escape proofs. Keep the four default mappings limited to MatchOptions. |
| humantime | `default-xasofslv` | 11 | Regenerate the adapted model and replay duration proofs. Separate the two error-value mappings from the parser and formatter work. |
| ident_case | `default-h_28hn1m` | 1 | Replay the changed adapted Proofs.lean. Only three release trait methods are mapped. |
| mime | `default-504mnc0c` | 0 | Validate the nested Creusot importer's eight mappings and boundary assumptions. Retain the limited parameter iterator guarantee. |
| sha1_smol | `default-txzn4_b_` | 10 | Reconcile the default specification, Lake configuration and adapted proof changes. Hold the Creusot draft pending a successful complete run. Its results page and report still contain placeholders. |
| unicode-xid | `default-6173nvjn` | 3 | Hold the two adapted-only mappings. The alternative Creusot draft still contains a run placeholder. Check its table storage change and binary search model independently. |

The reviewer also inspected the historical Creusot result records. The anstyle-parse, bit-set, bit-vec, data-encoding, humantime and mime runs report success within their selected scopes. The ident_case manifest records success with only the default constructor claimed. No successful Creusot result file was present for sha1_smol or unicode-xid in the original run directories. Glob had only feasibility probes. These checks concern recorded scope and consistency only.

## Historical backlog of 14 targets

This backlog describes the original local workspace. A mapping count is a draft inventory, not proof acceptance.

| Priority | Targets | Next check |
|---|---|---|
| 1 — Replay historical results | adler2 2.0.1, crc 3.4.0, integer-encoding 4.1.0, ipnet 2.12.2 | Restore the pinned adler2 submodule, separate both crc profiles, use the nested integer-encoding workspace and distinguish the latest ipnet acceptance from its earlier archive. Compare fresh runs with their original scope before packaging. |
| 2 — Validate draft mappings | bytesize 2.9.0 (23), ipnetwork 0.21.1 (16), phf_shared 0.14.0 (5), ucd-trie 0.1.8 (3) | Establish managed run evidence for arithmetic premises, prefix bounds, displacement and table membership respectively. No accepted local managed result file was found for these drafts. |
| 3 — Resolve core coverage | base64ct 1.8.3 (2), lru-slab 0.1.3 (5), siphasher 1.0.5 (23), utf16_iter 1.1.0 (3) | Audit current mappings and track codec, mutation invariants, streaming computation and bidirectional decoding separately from accessor or constructor results. No accepted local managed result file was found for these drafts. |
| 4 — Establish recordable scope | unicode-properties 0.1.5, untrusted 0.9.0 | Replay the five Creusot emoji predicates independently of table lookup. For untrusted, reproduce Lean name shadowing and callback extraction failures before proposing reader claims. |
