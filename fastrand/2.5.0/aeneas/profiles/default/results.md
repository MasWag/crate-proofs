# fastrand 2.5.0 on aarch64-apple-darwin

The default profile extracts the unchanged registry release with std and
alloc. [Source identity](../../../source.lock.json) and the
[toolchain lock](toolchain.lock.json) pin the inputs. Aeneas
`be86ab0f1989d04944292b345b24c435be3ad10a` and Charon
`08d7c9d50144bd84848212c24701253585e90d1f` have no patches.
The separate cargo-proofs preparation patch concerns workspace setup.
The proof assumes correct Rust compilation, extraction and Aeneas library
semantics. It checks the resulting [Lean code](proofs/Generated/aarch64-apple-darwin/FastrandCore.lean)
against the [specification](specification.md).

## Public contracts and counterexample

[CoreProof](proofs/Proofs/CoreProof.lean) proves success for every seed of
`Rng::with_seed`, `seed`, `get_seed`, `Clone::clone`, `fork` and the derived
`PartialEq::eq`. The comparison is true exactly when the two seeds coincide.
[Recorder mappings](proofs.toml) cover the five explicit functions. The
derived comparison is checked separately in the [inventory](theorems.json).

Fork stores the next WyRand output as the child's seed and advances the
parent once. At seed `0xd2ca72335593875b` both poststates are zero.
`fork_equal_streams` proves identical successful traces of private 64-bit
draws for **every finite length**. This contradicts the distinct-sequence
claim in the API documentation. See [FASTRAND-001](../../../verification/findings/FASTRAND-001.md).
The public generic range wrapper was exercised separately on the release.

## Private algorithms

* The core proofs give the exact output and state of gen_u32, gen_u64 and
  gen_u128. A list of repeated gen_u64 calls agrees at every index with the
  closed-form state and output. Each gen_u128 draw consumes two increments,
  with the earlier output occupying the high half.
* [High products](proofs/Proofs/ExtraProof.lean) return the mathematical
  product divided by 2^w, rounded down, at widths 32, 64 and 128. The last
  proof accounts for the carries and checked arithmetic of the limb code.
* [Rejection sampling](proofs/Proofs/GenModProof.lean) returns the high
  product of the first acceptable draw, strictly below the positive bound,
  and leaves exactly the state after that draw, given a finite accepting
  trace. This includes retries. The private zero-bound case returns zero
  after one draw. [Divisor bounds](proofs/Proofs/DivisorProof.lean) accept
  immediately at all three widths.
* [Termination at widths 32 and 64](proofs/Proofs/Termination.lean) holds
  for every seed and every positive representable bound. The odd increment
  visits all 64-bit states. Each width has two reachable consecutive output
  values, whose low products cannot both lie below the rejection threshold.
  These witnesses are checked in Lean. The proof follows the actual first
  accepted draw, including any earlier acceptance.
* [Termination at width 128](proofs/Proofs/Small128.lean) holds for every
  seed when the positive bound is at most 30,610,519,421,262,447,233 or
  divisible by 2^64. The two-step state transition visits the seeds of
  matching parity. For other bounds one accepted draw from any such seed
  suffices. Existence of such a draw for every remaining bound is open.

## Scope and separate native checks

[Probe results](../../../verification/coverage.md) explain why the public
generic integer APIs, floats, character operations, slice and iterator
consumers, Debug, and thread-local wrappers have no verified contracts here.
The deterministic theorems give no statistical or cryptographic guarantee.
In particular, coverage of the private samplers does not extend to bound
conversion or panic behavior in their public callers.

The native run passed 32 release integration tests and nine doctests. It
also checked compilation without default features and ran the release at
opt-level 0 and 3, with 6,144 stream comparison cases per build. Expected
caught panics include the empty Unicode range and
[FASTRAND-002](../../../verification/findings/FASTRAND-002.md), a capacity
limit in choose_multiple. The latter remains a specification question.

Astra provided the functional specification. Sol implemented the extraction
and proofs. Primary review covered the release checksum, source spans,
contracts, witnesses, axiom audit, native cases and coverage exclusions.

## Creusot follow-up

[Separate results](../../../creusot/results.md) cover selected consumers
with explicit draws. The Creusot proofs do not alter this profile's claims.

## Reproduction and evidence

On 2026-12-14 the managed run `default-5iqatyhb` passed via
`bash scripts/verify.sh --offline` from the version root. Regeneration
matched the maintained model. A clean local-package build using Lean 4.35.0
and the transitive axiom audit passed for all **36 named theorems**, including
helper and counterexample lemmas. Only propext, Classical.choice and Quot.sound
were permitted. Before and after input fingerprints matched.

The [run summary](evidence/summary.json) and [archive descriptor](evidence/archive.json)
identify the local-only archive in `.work/evidence-archives`. Original records
include `payload/result.json`, `payload/audit/result.json` and
`payload/native-0.log`. See the [workspace instructions](../../../README.md)
for setup. No proofs.rs publication was made.


After simplifying the Bash setup wrapper, standard run `default-p4jotgqw`
and offline run `default-km_cei2k` also passed all 36 checks. See the
[offline receipt](evidence/wrapper-final/summary.json) and
[archive descriptor](evidence/wrapper-final/archive.json). Those runs
predate the addition of the separate Creusot workspace.

An additional offline run `default-0z42jtio` after adding the Creusot workspace
also passed all 36 checks. The [summary](evidence/with-creusot/summary.json)
and [local archive](evidence/with-creusot/archive.json) cover the Aeneas
profile with the additional files present. The Creusot proof has its own
independent receipt.
