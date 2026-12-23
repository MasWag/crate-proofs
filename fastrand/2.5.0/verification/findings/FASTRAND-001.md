# FASTRAND-001 — Fork can reproduce the parent stream

## Identity and classification

This documentation mismatch affects the release implementation of `fastrand 2.5.0`, `Rng::fork`. Confidence is reproduced at pinned inputs. The finding is open, first observed and reproduced on 2026-12-14. No upstream report was filed in this investigation. An upstream fix has not been checked.

The archive SHA-256 is `da7c62ceae207dd37ea5b845da6a0696c799f85e97da1ab5b7910be3c1c80223`. The [source lock](../../source.lock.json) SHA-256 is `10ae7dfbb0e388814bc98e8c8d1977632e3e52e5882fa18d47268ba175febac1`. The packaged revision is `7a1cc2c69ebde6cb3442809213db3fe19a2cb0ba`. The affected file `src/lib.rs` has SHA-256 `858da6a3831589762ec2214df3f8e8b09a1262708fb08072f1cf13c1260d6ce1`.

## Expected and observed behavior

[The fork documentation](https://docs.rs/fastrand/2.5.0/fastrand/struct.Rng.html#method.fork) promises that the new generator will produce a different sequence. Every u64 is a valid input to with_seed. For this input the final assertion fails.

```rust
let mut parent = fastrand::Rng::with_seed(0xd2ca_7233_5593_875b);
let child = parent.fork();
assert_ne!(parent.get_seed(), child.get_seed());
```

Both states equal zero immediately after the fork. The input is the additive inverse of the WyRand increment modulo 2^64. In lines 149–158 the advanced state is therefore zero, so the mixing product and both of its halves are zero. Lines 321–323 use that mixed word as the child seed. Equal states then stay equal under identical deterministic draws. The first discrepancy with the documented expectation is the fork itself. The example does not require a long search or a failure of the arithmetic implementation.

## Native reproduction and evidence

From `fastrand/2.5.0` after source setup and dependency fetch, run `bash scripts/native.sh`. This ran on aarch64-apple-darwin with Rust 1.94.1, default std and alloc, opt-level 0 and 3 with default overflow settings. The [checked reproducer](../native/fork.rs) asserts the observed collision, so exit 0 confirms it. It printed `parent = 0, child = 0`, checked 1,024 equal pairs of full-width u64 outputs and verified that initial seed 0 instead gives different parent and child states. The separate finite test does not establish equality for infinitely many draws.

The local-only log `.work/native2.log` has SHA-256 `a34fe849fc1478bae97fe6d52a680560f96c6fcab712e8707e437662d74cc536`. The reproducer SHA-256 is `06df26fa20a3eea46da35729c515a9a9feb8d27d3f60f4bf68a6906878df228f`. See the [profile results](../../aeneas/profiles/default/results.md) for separate Lean evidence.

## Interpretation

Callers who require distinct streams cannot rely on fork alone. Document deterministic derivation and possible collisions, or explicitly handle equal seeds if distinctness is a required guarantee. [Issue 61](https://github.com/smol-rs/fastrand/issues/61) concerns an earlier example and [issue 128](https://github.com/smol-rs/fastrand/issues/128) concerns statistical output collisions. Neither issue description identifies this parent-child counterexample. The search was limited.
