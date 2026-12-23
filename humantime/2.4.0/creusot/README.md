# humantime 2.4.0 with Creusot

This profile covers the humantime items that the adjacent Aeneas profiles could not handle
(see the Aeneas [API inventory](../aeneas/profiles/adapted/api-inventory.md)): the
`std::time::Duration`/`SystemTime` wrappers, the `format_rfc3339*` and `format_duration`
constructors and accessors, the derived traits that compare or copy a `String` or a std
duration, and the duration arithmetic helper `add_current`. It also records why the pinned
Creusot cannot translate the release parsers.

- [specification.md](specification.md): contracts, written by the separate specification
  agent.
- [assumptions.md](assumptions.md): the trusted standard-library contracts and their
  sources.
- [correspondence.md](correspondence.md): the annotation-only release copy and the
  generated adapted-derive variant.
- [results.md](results.md): the latest run, goal counts, per-method status and blockers.
- [probe-evidence/](probe-evidence/README.md): the early std-boundary probes and their
  minimized diagnostics.

## Reproduction

The pinned Creusot 0.14.0 tools must be installed at `~/.local/share/creusot-v0.14.0`
(the same installation as `clap_lex/1.1.2/creusot`). Rust `nightly-2026-08-03` and `1.94.1`
must be available, and the locked creusot-std 0.14.0 crates must be in the Cargo cache.
Restore the release with `bash scripts/setup.sh` in the version directory. Then, from the
repository root:

```sh
PATH=/opt/homebrew/opt/rustup/bin:$PATH RUSTUP_AUTO_INSTALL=0 \
  python3.11 humantime/2.4.0/creusot/scripts/verify.py
```

The default run selects unchanged release method bodies. It checks the
release bytes and inventories every generated module and goal in a fresh
workspace under `/private/tmp`. Only modules marked `proved` in the
`release` section of [targets.json](targets.json) go to Why3find. The
runner rejects unexpected modules or goals, solver errors, missing proof
trees, invalid sessions and changed inputs. An unselected module has no
fresh proof claim, even where a related refinement or implementation
checks separately. The native comparison of adapted derives runs as a
separate check. The Creusot toolchain does not compile those substitutions
in the release selection.

Use `--inventory` to enumerate goals without proving. To check the
separate, generated experiment use `--variant adapted-derive`. Its
hand-written implementations and additional trusted contracts are
excluded from the [release report](proofs.toml). Each invocation retains
its workspace inputs and logs in `.work/runs/`. The earlier combined
draft in `publication/` and its evidence summary are historical only.

## Release report

The recorder selection comprises the annotated format constructors and
accessors, `Duration::new`, the two `AsRef` methods and the two conversions
into humantime wrappers. The reverse conversions have foreign receivers,
and the two `Deref` methods use `check(ghost)`. The cargo-proofs 0.5.0
scanner omits those four methods, which still receive local body checks.
The private helpers and logic lemmas contribute no public API entries.

For authorized recording from a clean pushed checkout, select the pinned
cargo-proofs 0.5.0 on PATH and run `bash scripts/record.sh`. It uses the
release target list and the recorder's isolated checkout. Check the resulting
API paths and preconditions before publication. This script does not publish.
