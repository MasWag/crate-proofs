# Recording the three aggregation contracts

This is a separate Lake package for the [aggregation proofs](../../aeneas/aggregate/README.md).
The [configuration](proofs.toml) maps only the three release methods below.
All inputs must have valid prefix lengths. Each method returns normally in
the model with an ordered, canonical, disjoint cover of exactly the input
addresses, and no valid cover of those addresses has fewer networks.

| API | Module | Theorem |
| --- | --- | --- |
| `Ipv4Net::aggregate` | `Optimal` | `Aggregate.aggregate_optimal` |
| `Ipv6Net::aggregate` | `Optimal6` | `Aggregate6.aggregate_optimal` |
| `IpNet::aggregate` | `Combine` | `Tagged.aggregate_optimal` |

## Reproduce the sources

Start in `ipnet/2.12.2`. Follow the [managed setup](../../README.md) and
run the supplemental check on macOS arm64.

```sh
bash aeneas/aggregate/verify.sh
```

Use the scratch directory it prints. For the original audited run the
comparison command is

```sh
python3.12 publication/aggregate/generate.py .work/runs/aggregate-DEONrNJo
```

The default mode compares bytes. Pass `--write` to regenerate the files
in `proofs/` from the audited run. The generator checks the
[reviewed hashes](../../aeneas/aggregate/summary.json), the input snapshots
and the axiom log, then independently regenerates the IPv6 proof
instantiation. It copies the local Lean import closure of `Combine`,
including the unedited `Four.Types` and `Four.Funs` translations, the
reviewed `Four.FunsExternal` definitions and the unchanged default proof
dependencies. The external signature template is never imported. The
Lean toolchain and Lake manifest match the default profile. A separate
Lake configuration includes the actual module names of the split proof.

The standalone package has 67 Lean sources and three Lake/toolchain
files. It contains no compiled objects, raw LLBC, audit logs or native
test output. Recording checks the maintained Lean sources. Fresh Rust
extraction and the native tests remain separate evidence.

## Record from a clean pushed checkout

Use the [ipnet recorder setup](../README.md) with the shared recorder patch
and additional ipnet dependency-cache patch. Keep the shared package cache
variable unset. If using the optional ipnet cache, verify its provenance
including ignored build products. Use the checkout containing this profile
and its own report text. The older publication's editorial patch applies
only to the default profile.

From `ipnet/2.12.2`, with the patched recorder on `PATH`, run

```sh
export RUSTUP_TOOLCHAIN=1.91.1 ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
cd publication/aggregate/proofs
cargo proofs run --manifest-path ../../../Cargo.toml \
  --proofs-config publication/aggregate/proofs.toml -- lake build
```

For a separate local check after preparing and building this package,
`python3.12 publication/aggregate/check.py` from the crate directory checks
the mappings, tool settings and transitive axioms. Use `--build PATH`
to check an independently built copy with identical source files.
A successful local build or check does not itself create a recording.
