# Recording the anstyle-parse 1.0.1 Creusot profile

The [annotated package](crate/) is generated from the [verification profile](../README.md).
Only the [report prose](crate/proofs.toml) is maintained directly in the package.
The local proof check below is separate from a cargo-proofs record or a public report.

## Source and scope

The derivation renames the package and lockfile entry to `anstyle-parse`, includes the
pinned release README and adds the markers in [derive-publication.py](../scripts/derive-publication.py).
The markers hide the doctest-only declaration from the verifier's API scanner, exclude
unsupported bodies, switch the two enum equality derives to Creusot's expansion and
omit the `Params` equality derives during verification. These changes are inactive in
the normal native build.

The command selects the [profile inventory](../targets.json) explicitly. An unrestricted
run also attempts `ParamsIter::next` and `size_hint` trait refinements even when their
bodies are skipped. Both refinements remain open. Neither iterator advancement nor
size estimates are claimed. See [results.md](../results.md) for the other exclusions.

## Local validation on 2026-12-23

A fresh isolated copy of the publication package passed the selected Creusot command
with cache disabled. All 89 selected modules produced proof trees and Why3 sessions.
Reconstructing the Coma goal names with Why3 and checking both evidence formats
against the inventory confirmed 243 closed root goals. The 17 staged input files
matched the publication package byte for byte. The [profile run](../results.md)
independently checks the annotated source against the release archives.

A local diagnostic using the pinned CLI's configuration, scanner and Creusot importer
on the staged evidence mapped 18 goals to six APIs. All had precondition `true` in
the scanner. The matched methods were `Utf8Parser::add`, `State::try_from`,
`Action::try_from`, and `Params::{iter,is_empty,len}`. Constructor and `IntoIterator`
proofs contribute supporting evidence without separate API mappings. This diagnostic
did not create a record. Check the actual run's mappings before publication.

## Commands

Run from `anstyle-parse/1.0.1/creusot`. The source cache and selected tools come from
the version's setup. The recorder is cargo-proofs 0.4.1 at proofs-rs revision
`2446bcad7d492be2d2036629e5dc94d186a23213` with the repository preparation patch.
The wrapper checks the executable digest. The Creusot environment uses the toolchain
pinned by [toolchain.lock.json](../toolchain.lock.json).

```sh
python3.11 scripts/derive-publication.py --check
bash publication/record.sh --print
```

The print option only validates the derivative and displays the selected command.
The pinned recorder requires a clean commit reachable on the configured GitHub remote.
It fetches that remote and verifies a detached worktree. To create the local record once
the commit is available, run the following from the same directory.

```sh
bash publication/record.sh
```

Keep the absolute manifest path stable between recording and publication. Recording
does not upload the report.
