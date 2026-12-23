# data-encoding 2.11.1 with Creusot

This fork adds annotations and substitutes derives for selected `alloc` items from the pinned release
(`Specification::new`, `Default for Specification`, `BitOrder` derives and clones of the
specification, translation, wrapping and error types). Contracts are in
[specification.md](specification.md). See also [fork differences](correspondence.md),
[standard-library models](assumptions.md) and [results and blockers](results.md).

Restore the release with `bash ../scripts/setup.sh --sources-only` (or the Aeneas setup), then,
with Creusot 0.14.0 installed in `~/.local/share/creusot-v0.14.0`:

```sh
export PATH=/opt/homebrew/opt/rustup/bin:$PATH RUSTUP_AUTO_INSTALL=0
python3.11 scripts/verify.py         # fresh workspace, no prover cache, then native comparisons
bash scripts/probe.sh                # unchanged release under Creusot (expected to fail)
```
