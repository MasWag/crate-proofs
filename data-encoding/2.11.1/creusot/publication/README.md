# Recording the data-encoding 2.11.1 Creusot proof

The [publication package](crate/) copies the verified profile's Rust source, manifest,
lockfile and Why3 configuration byte for byte. Its [report](crate/proofs.toml)
selects annotated APIs. The standard-library verification build retains the bodies of
`Specification::new` and `Default::default` from the release. See the
[derive substitutions](../correspondence.md) and [library models](../assumptions.md).

## Validation on 2026-12-23

The [profile receipt](../results.md) covers 45 roots in 15 modules. All 60 generated
evidence files matched the receipt digests. A fresh isolated copy of the publication
package passed the same Creusot command used by the recording wrapper. Reconstructing
the goals with Why3 confirmed the inventory. Both the proof trees and the Why3 XML
sessions passed the checks in [check.py](check.py). The native tests in the profile
receipt remain separate evidence.

A diagnostic using the pinned recorder's scanner and Creusot importer mapped four
body goals to `Specification::new` and `<Specification as Default>::default`.
Both API preconditions were `true`. The remaining goals, including the default trait
refinement and the derive proofs, provide supporting evidence. The diagnostic did
not create a record or upload a report.

## Preflight and recording

Run the commands from `data-encoding/2.11.1/creusot`. The version setup provides
the pinned release cache and selected tools. The wrapper uses the Creusot environment
and the version-local cargo-proofs 0.4.1 binary from proofs-rs revision
`2446bcad7d492be2d2036629e5dc94d186a23213` with the repository preparation patch.
It checks the executable digest before invoking the recorder.

```sh
python3.11 publication/check.py --release
bash publication/record.sh --print
```

The first command checks the publication inputs and compares both constructor bodies
with the checksum-pinned release. The print option displays the command without
recording. To inspect an existing local verification copy with generated sessions,
run `python3.11 publication/check.py --release --sessions /path/to/staged/package`.

Once the source commit is clean and reachable on the configured GitHub remote, the
following command records a fresh verification in a detached worktree.

```sh
bash publication/record.sh
```

Recording fetches the remote and creates local state keyed by the package location.
Keep that path stable and check the actual record's API mappings before publication.
