# DIFF-001 — The LCS table size can wrap to zero in slice

## Identity and classification

- Crate `diff 0.1.13`, release implementation, default features.
- Implementation bug in size handling, reproduced at pinned inputs on 2026-12-14. Open.
- No issue filed. A search of the upstream repository's issues for
  `overflow` and `panic` found no match. Upstream fix status is unknown.

## Pinned inputs

The [source lock](../../source.lock.json) has SHA-256
`cb226eff0cb1f5e4a9d746eaad83ed3a571b1dd38f97775d93e86a311bdd769d`.
The release archive SHA-256 is
`56254986775e3233ffa9c4d7d3faaf6d36a2c09d30b20687e9f88bc8bafc16c8`.
The native probe uses Rust 1.94.1 on aarch64-apple-darwin, with default
overflow checks for optimization levels 0 and 3. It links the release only.

## Expected behavior and its basis

The backing vector should have one element per cell. If the dimensions
cannot be represented, allocation should fail explicitly before indexing.
This is a robustness expectation based on the table invariant. The crate
does not promise to handle inputs of arbitrary size without a panic.

## Observed behavior

A zero-sized type can implement a valid partial equality that never returns
true, like an unordered value. Two references to the same slice of
4,294,967,295 such elements require no large input allocation. Both end
comparisons fail immediately. The two table dimensions are each 2^32.
Their product is 2^64, one greater than the maximum 64-bit usize.

- At level 0, `src/lib.rs:150` panics with `attempt to multiply with overflow`.
- At level 3, the multiplication wraps. The vector has zero elements.
  The first mismatched pair needs a neighbor at index 1. The checked read
  at line 158 panics with `index out of bounds: the len is 0 but the index is 1`.

Both runs exit with a panic before returning a diff. No invalid memory
access or incorrect returned diff was observed. Ordinary small controls
including empty and disjoint slices succeed.

## Reproduction and evidence

Run `bash scripts/setup.sh --sources-only` and `bash scripts/native.sh` from
diff/0.1.13. The script checks for both expected panic messages and exits
successfully when the regressions reproduce and the ordinary tests pass.
The [standalone Rust reproducer](../native/size.rs) has SHA-256
`81ce21007e572e5c345624013e3ac327f3cdd7182da869c2c9005910b8745d42`.
The initial local log `.work/native.log` has SHA-256
`cf4aaefd495763a1f71c406d71c4f712688f7290472268cb6ae0037b2e0ebacc`.
The [verification results](../../aeneas/profiles/default/results.md) identify
the archived rerun. Native observations are separate from the Lean proof.

## Cause, impact and regression

The constructor multiplies its dimensions without a checked size guard.
The constructor's successful-return proof requires a representable product.
Inputs this large would already be impractical for a quadratic table.
The concrete problem is the loss of the dimension invariant and subsequent
unrelated indexing panic. Consider checked dimension increments and
`checked_mul` with a clear size diagnostic, or a fallible API for oversized
inputs. Preserve the reproducer to check rejection before table access.
No fix was applied or tested.
