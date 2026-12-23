# strsim 0.11.1

Aeneas and Lean verification work for the latest non-yanked release observed
in the crates.io registry on 2026-12-01. The release archive and file inventory
are pinned in [source.lock.json](source.lock.json). The verifier itself is
unmodified.

- [Independent specification](specification.md)
- [Verification results and remaining scope](aeneas/profiles/default/results.md)
- [Release extraction boundaries](verification/release-extraction.md)
- [Findings and native comparisons](verification/findings/README.md)
- [Toolchain pins](aeneas/profiles/default/toolchain.lock.json)

Use this version's managed setup and verification scripts. Do not activate the
Creusot environment for these commands.

```sh
bash scripts/setup.sh
bash scripts/verify.sh
```

Run these commands from `strsim/0.11.1`. Once sources, tools and dependencies
are available, the scripts support `--offline`. The accepted results identify
the actual verified functions, input domains, source adaptations, and target.
A proof of an adapted algorithm does not by itself prove equivalence to the
published release or verify its Unicode string conversion.

Native tests and differential comparisons are separate from formal proofs.
Publication to proofs.rs is a separate step.
