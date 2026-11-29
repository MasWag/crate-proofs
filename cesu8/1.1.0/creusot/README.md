# cesu8 1.1.0 — Creusot results

The verified copy now has full functional contracts for all six public conversion and compatibility functions, including owned conversion, malformed-input rejection and both encode–decode round trips. The earlier borrowed-only milestone is superseded. No Aeneas or Creusot installation or restored release source was modified.

## Established guarantees

| Functions | Checked behavior |
| --- | --- |
| `is_valid_cesu8` | For every Rust string, true exactly when all scalars are at most U+FFFF. |
| `is_valid_java_cesu8` | The same condition, additionally excluding U+0000. |
| `to_cesu8`, `to_java_cesu8` | For every Rust string, exact canonical bytes in order; borrowed exactly for compatible text, owned otherwise. |
| `from_cesu8`, `from_java_cesu8` | For arbitrary bytes, first accept whole-input ordinary UTF-8 with an exact borrowed result. Otherwise accept exactly canonical input for the selected variant with the corresponding owned text, and reject when no canonical witness exists. |

The decoder contract preserves the observed UTF-8 fast path: Java decoding accepts raw NUL alone but rejects raw NUL followed by C0 80. It establishes the implementation's behavior, not strict rejection of every noncanonical input. The [CESU8-001 finding](../verification/findings/CESU8-001.md) is unchanged.

Both checked consumers call the actual public encoder and decoder. They prove recovery of the original scalar sequence and the decoded Cow variant. Checked token and whole-input inverse lemmas connect the parser to the independent canonical encoding specification; no application grammar or algorithm is trusted. The owned decoder establishes a UTF-8 encoding witness before unchecked string construction.

The original runtime bodies of `enc_surrogate`, `dec_surrogate` and `dec_surrogates` are checked using proof annotations and bitwise lemmas. `dec_surrogate` has an all-octet exact payload contract; the others have appropriate surrogate-domain premises established at checked callers. The concrete `Variant` equality body and its generated refinement are closed.

## Accepted evidence

The final fresh run is [`run-momljkjl`](evidence/run-momljkjl/manifest.json), with manifest SHA-256 `a858d1635b3e75b235150c86001df374661b1dac47fabd45f5557754d74b3406`.

All 130 roots across 65 selected targets passed: 114 body/helper/refinement roots, three scalar-compatibility roots, and 13 consumer roots. These include external-call obligations and are not API counts. Six explicitly excluded error/formatting or marker-trait targets have eight additional roots; no claim is made for them.

The runner compiled a fresh retained workspace, disabled proof-cache reuse, inventoried all generated files, reconstructed roots independently through Why3, and checked both JSON proof trees and XML sessions. Input and tool fingerprints matched before and after verification. The primary and [independent Astra review](evidence/independent-review-expanded.md) also checked current source and evidence. Sol implemented the proofs and runner.

The separate [native run](evidence/native-expanded.log) passed all ten tests with stable inputs matching the proved source. It compares the verification copy with the pinned release and checks the copy against an independent encoding oracle. Coverage includes every Unicode scalar in both variants, all byte strings of length at most two, mixed strings, and deterministic longer inputs. These are execution observations, not formal source-equivalence proofs.

Historical runs and unsuccessful trials remain available. `run-qhk6epml` proved the expanded source before the model-ledger refresh. The earlier `run-iho882c4` covered restricted conversion domains only.

## Source and model boundaries

The [exact source diff](evidence/release-to-expanded-creusot.diff) is checked against both the maintained source and the actual compiled workspace. The width table uses const instead of static; compatibility tests use indexed scans; and the decoder extracts the original token operations into checked helpers while retaining iterator reads, bitwise continuation tests and vector writes. Its public UTF-8-first dispatch and unchecked construction remain.

The encoder still needs an adaptation because the release's `str::Chars::next` lacks the required iterator model. The verified byte loop reconstructs supplementary scalars from UTF-8 bytes. A checked arithmetic lemma relates its capacity expression to the release expression for lengths through `isize::MAX`. See [proof investigation](proof-investigation.md) and [decoder investigation](decoder-investigation.md).

The [assumptions ledger](assumptions.md) records standard-library and Unicode representation dependencies, including the existing character-constructor and UTF-8 injectivity models. Guarantees concern scalar/byte contents and Cow tags. They do not establish pointer identity, allocation behavior, unconditional termination, or whole-crate memory safety. Formal equivalence between the verification copy and the complete release remains separate and unproved. Formatting and error-text behavior have concrete model limitations recorded in the investigation; other excluded diagnostic traits are outside the six conversion/compatibility contracts.

The linked manifests are historical local-run inventories. The generated sessions and verbose solver logs stay in the local evidence workspace. See the [publication procedure](publication/README.md) for recording the audited Git snapshot.

## Reproduce locally

From this directory, with the pinned registry release restored under `../.work/source` and the documented tool and Cargo configuration active:

```sh
bash scripts/verify.sh
bash tests/run-native.sh
python3.11 scripts/check-correspondence.py --expect-diff evidence/release-to-expanded-creusot.diff
```

The formal run uses installed Creusot 0.15.0-dev, Rust `nightly-2026-08-03`, Why3 1.8.2+git, Why3find 1.3.0+dev and the configured Z3/Alt-Ergo portfolio on aarch64-apple-darwin. The selected Creusot source is `1457ef3b0a378c30b8a878a7afb87fe637448957`; exact binaries and loaded models are hashed in the manifest. Native checks use Rust 1.91.0. This is an installed-environment procedure using the recorded ancestor Cargo patch and pinned release cache, not a portable bootstrap. Why3 needs its local server socket; the direct runner handles the installed launcher's option mismatch without modifying the verifier.
