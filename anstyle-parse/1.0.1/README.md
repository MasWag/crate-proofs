# anstyle-parse 1.0.1 — Aeneas + Lean verification

Target: the crates.io release `anstyle-parse` 1.0.1 (archive SHA-256
`a0571a23d2188b4aae7adc1df454cc81d6232cf37674fa717ac119f6c74d0dc1`, VCS commit
`88429fc3375ea2fa02eefbb4951dd3d6eb92c319` of rust-cli/anstyle, `crates/anstyle-parse`),
pinned with its full file inventory in [`source.lock.json`](source.lock.json) and restored
into ignored `.work/source`. Extraction uses default features (`utf8`) on
`aarch64-apple-darwin`.

## Layout

| Path | Content |
| --- | --- |
| `Cargo.toml`, `Cargo.lock` | Independent workspace compiling `.work/source` (lockfile = release lockfile plus the repository's `[[patch.unused]]` entry) |
| [`aeneas/release/`](aeneas/release/README.md) | Supplemental unchanged-body proofs for the transition table, unpacking, UTF-8 step helper, conversions and iterator construction |
| `aeneas/profiles/default/` | Unchanged release bodies: `Params`/`ParamsIter` accessors and iterator, derived traits, `Parser::clone` |
| `aeneas/profiles/adapted/` | Add-only verification copies (`patches/`, `adapted-source.json`, `scripts/prepare-source.py`): `state_change`, `Parser::advance`, `TryFrom`, `Default`/`PartialEq` for `Parser`, `Params::iter` |
| `*/specification.md`, `*/proofs/Specs.lean` | Contracts written by a separate specification role before the proofs |
| `*/theorems.json`, `*/proofs.toml`, `*/results.md` | Audited theorem inventory, API mappings, accepted run |
| [`api-inventory.md`](api-inventory.md) | Every public API with proved / refuted / unproved / excluded status |
| `scripts/native-tests.sh` | Release unit tests in the upstream path layout plus finding reproducers |
| `verification/native/` | Native reproducers for the findings |
| [`verification/findings/`](verification/findings/README.md) | Findings ANSTYLE-PARSE-001 … 006 with upstream issue drafts |
| `publication/` | proofs.rs report package (default profile claims only); `check.py` checks its derivation |
| [`creusot/`](creusot/README.md) | Creusot 0.14 profile on an annotated copy of the release bodies (embedded utf8parse): `Utf8Parser::add` and derives, `Parser::new`, `Default for Parser`; probes for the blocked release `state_change`/`advance`; `creusot/publication/` prepared report package |

## Commands

```sh
export PATH=/opt/homebrew/opt/rustup/bin:$PATH RUSTUP_AUTO_INSTALL=0
bash scripts/setup.sh                       # once, online
bash scripts/verify.sh --offline            # default profile
bash scripts/verify.sh --profile adapted --offline
bash aeneas/release/verify.sh              # supplemental release-body proofs
python3 publication/check.py
python3.11 creusot/scripts/verify.py      # Creusot profile (separate toolchain, see creusot/README.md)
```

Accepted runs (2026-12-15, `aarch64-apple-darwin`; run identifiers and digests in each
profile's `results.md`): default (22 theorems audited, 15 mapped claims) and adapted
(16 theorems audited, no mapped claims). Both Aeneas runs regenerated their models byte for byte and had identical input
fingerprints before and after. See each profile's `results.md`.

## Summary

* The state table (`state_change`) is proved equal, for all 16 × 256 inputs, to a
  transition function written independently from the crate's `generate_state_changes!`
  input. The [supplement](aeneas/release/README.md) checks the release body with a
  model of the two byte-to-enum casts, including a proof that each tag is valid.
  It also checks both `TryFrom<u8>` conversions and both `Params` iterator constructors.
* One `Parser::advance` step is proved for every accumulator `C` and performer `P` to make
  exactly the specified performer calls and reach the specified abstract state (adapted
  copy), under four premises: the `u8 as char` boundary (`ByteCharIsCast`), the parser
  invariant `Abs`, `osc_raw.len() < usize::MAX`, and that the accumulator does not
  complete a character on the first byte of a UTF-8 sequence; without the last premise
  the contract is refuted (ANSTYLE-PARSE-005).
* Refuted contracts and native findings: `Params::len`/`size_hint` count subparameters
  (001), derived equality compares stale storage (002), `Parser<AsciiParser>` panics on
  UTF-8 lead bytes (003), the byte ending an invalid UTF-8 sequence is swallowed (004,
  native only), first-byte completion leaves the parser in the UTF-8 state (005),
  `Parser::new` ignores its type parameter (006, native only).
* The parser's CSI and OSC sequence behaviour and the soundness of `Parser` equality are
  proved for the adapted copies. `Utf8Parser::add` (against Unicode Table 3-7, describing
  the byte loss of 004), its derives, `Parser::new` and `Default for Parser` are proved
  with Creusot on the annotated copy (partial correctness; termination checked only for
  utf8parse's `State::advance`); the Creusot run is reported in `creusot/results.md`. The supplement
  checks the release `process_utf8` helper against the UTF-8 branch of the step
  contract. The complete release `Parser::advance` remains blocked in both tools,
  including the raw-pointer dereference in `osc_dispatch`.
* Native tests are reported separately from formal proof. Adapted copies are tied to the
  release only by native differential tests.
