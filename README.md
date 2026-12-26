# Verified Rust crates for proofs.rs

This repository prepares independently verified Rust crate forks, contracts, reproducible evidence, and scope documentation for proofs.rs. Submission and publication are separate from local verification. Place each target under `<crate>/<version>/`, with its crate source, Cargo workspace, verification scripts, specifications, and results. Keep Cargo workspaces and lockfiles separate by version so multiple versions of the same package can be added. Do not add a Cargo workspace at the repository root.

## Public reports

The [publication inventory](verification/publications.json) ties each report to a source commit,
tool version, run and scope. Counts include overlapping profiles and tools. They describe
author-recorded claims for selected contracts. Follow each report for premises, adaptations,
trusted models and exclusions. Native observations and fresh candidate replays are tracked separately
in the [consolidation review](verification/consolidation.md).

<!-- publications:start -->

**90 reports across 54 crate versions** with 1221 recorded claims and 57 findings.

| Crate version | Reports by tool and revision | Claims | Findings |
|---|---|---:|---:|
| [adler 1.0.2](adler/1.0.2/) | [aeneas #49 v1](https://proofs.rs/report/49), [aeneas #50 v1](https://proofs.rs/report/50) | 22 | 0 |
| [adler2 2.0.1](adler2/2.0.1/) | [aeneas #85 v1](https://proofs.rs/report/85) | 5 | 0 |
| [adler32 1.2.0](adler32/1.2.0/) | [creusot #54 v1](https://proofs.rs/report/54), [aeneas #55 v1](https://proofs.rs/report/55) | 11 | 1 |
| [anstyle-parse 1.0.1](anstyle-parse/1.0.1/) | [creusot #73 v1](https://proofs.rs/report/73), [aeneas #78 v1](https://proofs.rs/report/78), [aeneas #109 v1](https://proofs.rs/report/109) | 25 | 0 |
| [base64ct 1.8.3](base64ct/1.8.3/) | [aeneas #89 v1](https://proofs.rs/report/89) | 2 | 0 |
| [bit-set 0.11.1](bit-set/0.11.1/) | [aeneas #79 v1](https://proofs.rs/report/79), [creusot #81 v1](https://proofs.rs/report/81), [creusot #97 v1](https://proofs.rs/report/97), [aeneas #112 v1](https://proofs.rs/report/112), [aeneas #114 v1](https://proofs.rs/report/114) | 19 | 0 |
| [bit-vec 0.10.2](bit-vec/0.10.2/) | [creusot #71 v1](https://proofs.rs/report/71), [aeneas #83 v1](https://proofs.rs/report/83), [creusot #104 v1](https://proofs.rs/report/104), [aeneas #108 v1](https://proofs.rs/report/108), [aeneas #110 v1](https://proofs.rs/report/110), [aeneas #111 v1](https://proofs.rs/report/111), [aeneas #113 v1](https://proofs.rs/report/113), [aeneas #116 v1](https://proofs.rs/report/116) | 45 | 1 |
| [bitflags 2.13.2](bitflags/2.13.2/) | [creusot #46 v1](https://proofs.rs/report/46), [aeneas #47 v1](https://proofs.rs/report/47) | 93 | 3 |
| [block-padding 0.4.2](block-padding/0.4.2/) | [aeneas #15 v1](https://proofs.rs/report/15), [kani #17 v1](https://proofs.rs/report/17) | 13 | 1 |
| [bs58 0.5.1](bs58/0.5.1/) | [aeneas #13 v1](https://proofs.rs/report/13), [creusot #19 v2](https://proofs.rs/report/19) | 25 | 6 |
| [bytesize 2.9.0](bytesize/2.9.0/) | [creusot #69 v1](https://proofs.rs/report/69), [aeneas #95 v1](https://proofs.rs/report/95) | 48 | 0 |
| [cesu8 1.1.0](cesu8/1.1.0/) | [creusot #43 v2](https://proofs.rs/report/43) | 6 | 1 |
| [clap_lex 1.1.2](clap_lex/1.1.2/) | [creusot #67 v1](https://proofs.rs/report/67), [aeneas #68 v1](https://proofs.rs/report/68) | 38 | 2 |
| [clock-dbm 0.1.0](clock-dbm/0.1.0/) | [creusot #38 v1](https://proofs.rs/report/38) | 70 | 0 |
| [const-oid 0.10.3](const-oid/0.10.3/) | [aeneas #60 v1](https://proofs.rs/report/60), [creusot #61 v1](https://proofs.rs/report/61) | 24 | 5 |
| [crc 3.4.0](crc/3.4.0/) | [aeneas #101 v1](https://proofs.rs/report/101), [aeneas #105 v1](https://proofs.rs/report/105), [aeneas #106 v1](https://proofs.rs/report/106) | 150 | 0 |
| [data-encoding 2.11.1](data-encoding/2.11.1/) | [creusot #74 v1](https://proofs.rs/report/74), [aeneas #77 v1](https://proofs.rs/report/77) | 18 | 0 |
| [diff 0.1.13](diff/0.1.13/) | [creusot #65 v1](https://proofs.rs/report/65) | 3 | 1 |
| [fastrand 2.5.0](fastrand/2.5.0/) | [aeneas #66 v1](https://proofs.rs/report/66) | 5 | 2 |
| [form_urlencoded 1.2.2](form_urlencoded/1.2.2/) | [creusot #52 v1](https://proofs.rs/report/52) | 12 | 0 |
| [fxhash 0.2.1](fxhash/0.2.1/) | [aeneas #37 v1](https://proofs.rs/report/37) | 24 | 0 |
| [glob 0.3.4](glob/0.3.4/) | [aeneas #75 v1](https://proofs.rs/report/75) | 4 | 0 |
| [heck 0.5.0](heck/0.5.0/) | [creusot #44 v1](https://proofs.rs/report/44), [aeneas #48 v1](https://proofs.rs/report/48) | 11 | 2 |
| [httpdate 1.0.3](httpdate/1.0.3/) | [creusot #51 v1](https://proofs.rs/report/51) | 13 | 0 |
| [humantime 2.4.0](humantime/2.4.0/) | [aeneas #76 v1](https://proofs.rs/report/76), [creusot #88 v1](https://proofs.rs/report/88) | 15 | 0 |
| [ident_case 1.0.1](ident_case/1.0.1/) | [aeneas #82 v1](https://proofs.rs/report/82) | 3 | 0 |
| [integer-encoding 4.1.0](integer-encoding/4.1.0/) | [creusot #99 v1](https://proofs.rs/report/99) | 10 | 0 |
| [ipnet 2.12.2](ipnet/2.12.2/) | [aeneas #102 v1](https://proofs.rs/report/102), [aeneas #107 v1](https://proofs.rs/report/107) | 163 | 3 |
| [ipnetwork 0.21.1](ipnetwork/0.21.1/) | [aeneas #87 v1](https://proofs.rs/report/87) | 16 | 0 |
| [jsonptr 0.8.2](jsonptr/0.8.2/) | [aeneas #41 v2](https://proofs.rs/report/41) | 29 | 8 |
| [leb128fmt 0.1.0](leb128fmt/0.1.0/) | [aeneas #42 v1](https://proofs.rs/report/42) | 53 | 4 |
| [lexical-core 1.0.6](lexical-core/1.0.6/) | [aeneas #36 v1](https://proofs.rs/report/36) | 6 | 2 |
| [lexical-parse-integer 1.0.6](lexical-parse-integer/1.0.6/) | [aeneas #35 v1](https://proofs.rs/report/35) | 13 | 2 |
| [lru-slab 0.1.3](lru-slab/0.1.3/) | [aeneas #90 v1](https://proofs.rs/report/90) | 5 | 0 |
| [mime 0.3.18](mime/0.3.18/) | [aeneas #80 v1](https://proofs.rs/report/80), [creusot #86 v1](https://proofs.rs/report/86) | 11 | 0 |
| [num-conv 0.2.2](num-conv/0.2.2/) | [aeneas #14 v1](https://proofs.rs/report/14) | 5 | 0 |
| [option-ext 0.2.0](option-ext/0.2.0/) | [aeneas #16 v1](https://proofs.rs/report/16), [creusot #18 v1](https://proofs.rs/report/18) | 4 | 0 |
| [percent-encoding 2.3.2](percent-encoding/2.3.2/) | [creusot #53 v1](https://proofs.rs/report/53) | 23 | 0 |
| [phf_shared 0.14.0](phf_shared/0.14.0/) | [aeneas #96 v1](https://proofs.rs/report/96) | 5 | 0 |
| [sha1_smol 1.0.1](sha1_smol/1.0.1/) | [aeneas #84 v1](https://proofs.rs/report/84), [creusot #100 v1](https://proofs.rs/report/100) | 16 | 0 |
| [siphasher 1.0.5](siphasher/1.0.5/) | [aeneas #94 v1](https://proofs.rs/report/94) | 23 | 0 |
| [strsim 0.11.1](strsim/0.11.1/) | [creusot #56 v2](https://proofs.rs/report/56), [aeneas #57 v1](https://proofs.rs/report/57) | 5 | 3 |
| [toml_write 0.1.2](toml_write/0.1.2/) | [aeneas #39 v1](https://proofs.rs/report/39) | 12 | 1 |
| [toml_writer 1.2.0+spec-1.1.0](toml_writer/1.2.0+spec-1.1.0/) | [aeneas #62 v1](https://proofs.rs/report/62), [aeneas #115 v1](https://proofs.rs/report/115) | 23 | 2 |
| [ucd-trie 0.1.8](ucd-trie/0.1.8/) | [aeneas #92 v1](https://proofs.rs/report/92) | 3 | 0 |
| [unicode-ident 1.0.27](unicode-ident/1.0.27/) | [creusot #45 v2](https://proofs.rs/report/45) | 2 | 1 |
| [unicode-properties 0.1.5](unicode-properties/0.1.5/) | [creusot #93 v1](https://proofs.rs/report/93) | 5 | 0 |
| [unicode-xid 0.2.6](unicode-xid/0.2.6/) | [aeneas #98 v1](https://proofs.rs/report/98) | 2 | 0 |
| [unindent 0.2.4](unindent/0.2.4/) | [aeneas #20 v2](https://proofs.rs/report/20), [creusot #22 v1](https://proofs.rs/report/22) | 3 | 1 |
| [untrusted 0.9.0](untrusted/0.9.0/) | [creusot #70 v1](https://proofs.rs/report/70) | 2 | 0 |
| [urlencoding 2.1.3](urlencoding/2.1.3/) | [creusot #63 v1](https://proofs.rs/report/63), [aeneas #64 v1](https://proofs.rs/report/64) | 12 | 1 |
| [utf-8 0.7.6](utf-8/0.7.6/) | [aeneas #40 v1](https://proofs.rs/report/40) | 7 | 2 |
| [utf16_iter 1.1.0](utf16_iter/1.1.0/) | [creusot #72 v1](https://proofs.rs/report/72), [aeneas #91 v1](https://proofs.rs/report/91) | 5 | 0 |
| [utf8_iter 1.1.0](utf8_iter/1.1.0/) | [aeneas #58 v1](https://proofs.rs/report/58), [creusot #59 v1](https://proofs.rs/report/59) | 54 | 2 |

<!-- publications:end -->

## Native tests and differential comparisons

The [clock-dbm 0.1.0 release replay](clock-dbm/0.1.0/README.md) uses its own
pinned Creusot 0.14.0 environment.

Use ordinary Rust/Cargo on PATH, a native linker, Bash, and Python 3. The repository selects Rust 1.91.0 through `rust-toolchain.toml`; Rustup installs it if necessary. No formal verification environment activation is needed:

```bash
bash form_urlencoded/1.2.2/scripts/run-differential.sh
bash percent-encoding/2.3.2/verification/differential/run-full-scope.sh
bash httpdate/1.0.3/scripts/check-correspondence.sh
```

The runners preserve the caller's `CARGO_HOME` and `RUSTUP_HOME`, use locked dependencies, and may download missing packages. Set `CARGO_NET_OFFLINE=true` to require an existing cache. The first two commands include native tests and feature checks; httpdate's standalone native tests can be run with `cargo test --locked --release --manifest-path httpdate/1.0.3/Cargo.toml`. Native results are separate from formal evidence. Dedicated formal setup and activation below are only needed for proof workflows.

## Local macOS arm64 tools

For a native Apple Silicon tool installation, use the [local setup guide](verification/local-macos.md). It installs pinned tools separately from the existing user Creusot installation and checks a fresh sample proof. The runners now select the local toolchain on macOS; the httpdate platform review is linked from that guide. See each version’s results for actual crate evidence.

## Shared tool environment

The recorded cloud setup uses Linux x86_64; native macOS arm64 is also available through the [local setup guide](verification/local-macos.md). For the cloud setup, prepare the three repositories and commits recorded in `verification/toolchain-repositories.json` under `/workspace`. Rust 1.91.0, Creusot 0.13.0, nightly-2026-06-22, cargo-proofs 0.3.4, and the Why3 / Why3find / prover pins are recorded in the root `scripts/` and `verification/toolchain-opam.export`. The shared Why3find configuration is the root `why3find.json`. Each version's `why3find.json` refers to it.

To set up the environment from scratch:

```bash
bash scripts/setup-cloud.sh
source scripts/activate.sh
bash scripts/check-tools.sh
```

If setup is already complete, run activate and check. Check verifies an independent bootstrap sample proof; it does not check the results for individual crates. Environment packages and tool data are stored in `/workspace/.cargo`, `/workspace/.rustup`, `/workspace/.opam`, and `/workspace/.local`.

## Aeneas + Lean workflow

For new Aeneas targets, start with the [managed new-crate procedure](verification/templates/aeneas-managed/README.md) and the [Aeneas/Lean skill](.agents/skills/aeneas-lean-verification/SKILL.md).
The [management guide](verification/aeneas-management.md) describes checksum-pinned
source restoration, isolated tool caches, profile-specific proofs and setup/verify
entry points. Existing targets retain their own instructions until migrated.

Shared helpers include `scripts/aeneas-manage.py` for managed setup/verification,
`scripts/aeneas-extract.py` for selected-body extraction, and `scripts/aeneas-audit.py`
for named-theorem and transitive-axiom audits. These do not establish automatic
whole-crate verification or proofs.rs recording. Read each target's contracts,
results and trust boundaries; native tests remain separate from formal proof.
The [evidence guide](verification/publication.md) explains local archives and
current-input versus historical acceptance.

## Selected reproduction guides

Follow the commands and verification scope documented in each version's README, AGENTS.md, and skill. Use the selected workspace manifest for Cargo commands and the target’s documented verification entry point. Place additional crates and versions in the same layout.

Start investigations of a new crate with the [playbook](verification/playbook.md) and
[plan template](verification/templates/crate-plan.md).
The [shared skill](.agents/skills/creusot-verification/SKILL.md) collects practices from httpdate for type boundaries, failure contracts,
trait refinement, external models, diagnostics, and correspondence comparison.
The [shared tools](verification/tools.md) handle release provenance capture and read-only audits of saved proof bundles.
Contracts, API/features selection, fresh proof runners, and differential comparison corpora are defined per crate/version.
Do not treat hyper or atoi as verified; first assess feasibility on an important pure core.

| Crate | Version | Procedure and scope |
| --- | --- | --- |
| adler2 | 2.0.1 | [Aeneas/Lean harness](adler2/2.0.1/README.md) / [results](adler2/2.0.1/verification/results.md) |
| ipnet | 2.12.2 | [Aeneas/Lean harness](ipnet/2.12.2/README.md) / [scope and results](ipnet/2.12.2/aeneas/profiles/default/results.md) / [findings](ipnet/2.12.2/verification/findings/README.md) |
| httpdate | 1.0.3 | [Procedure](httpdate/1.0.3/README.md) / [scope and recorded results](httpdate/1.0.3/verification/coverage.md) |
| form_urlencoded | 1.2.2 | [Scope](form_urlencoded/1.2.2/verification/coverage.md) / [recorded results](form_urlencoded/1.2.2/verification/results.md) |
| percent-encoding | 2.3.2 | [Scope](percent-encoding/2.3.2/verification/coverage.md) / [recorded results](percent-encoding/2.3.2/verification/results.md) |
| unindent | 0.2.4 | [Aeneas procedure](unindent/0.2.4/README.md) / [separate Creusot adaptation](unindent/0.2.4/creusot/README.md) / [Creusot results](unindent/0.2.4/creusot/verification/results.md) |

Use the linked results pages and manifests for each version’s current input freshness and selected proof scope. Historical bundles remain tied to their own frozen inputs. These are not whole-crate or unmodified-release verification claims. Native and differential tests are reported separately.

For form_urlencoded's expanded scope, run `bash form_urlencoded/1.2.2/scripts/verify.sh` for standard Why3find verification; see its results page for the current `verification/evidence/latest` bundle. The historical direct-SMT evidence remains under `latest-direct`. For percent-encoding, the independent Cargo workspace and lockfile are inside `crate/`; use `scripts/verify-why3find.sh` for fresh native checks followed by standard verification. Its results page records the standard run status and evidence.

A refresh must prove form_urlencoded first, then review and update percent-encoding's pinned dependency evidence path and SHA-256 before its native and formal runs. See the [refresh procedure](verification/refresh.md).

A draft configuration for the Codex cloud environment has been saved. Publishing and checking restoration in a new task remain separate steps. Review source changes under each version's Git control. Only log in to proofs.rs, push, or publish evidence with explicit authorization.

The maintained English translations change fingerprints recorded by historical proof bundles. See the [language change record](verification/language-change.md) for how those bundles should be interpreted.

## Reports and findings

Use the [report-writing skill](.agents/skills/proofs-report-writing/SKILL.md) for
reader-facing reports and Rust-only finding reproductions. The [finding policy](verification/findings.md)
and [record template](verification/templates/finding.md) describe crate-local
investigation records. Drafting does not authorize publication or upstream posting.
