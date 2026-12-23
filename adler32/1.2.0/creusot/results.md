# Creusot reader results

Fresh local run `run-1oh0yy6e` passed on 2026-12-01 with Creusot 0.14.0,
Rust nightly-2026-08-03 and target `aarch64-apple-darwin`. The runner disabled
proof-cache reads. The before and after input and tool fingerprints matched.
The [run summary](evidence/summary.json) records 51 closed root goals in
24 checked files. The local audit independently checked the retained
verification inventory, proof trees, and Why3 session results.

The proof checks the reader adaptation's checksum on success and forwarding of
the first modeled error. It includes the optimized reader-sized checksum
paths, partition invariance, a decreasing reader-loop variant, termination of
the local checksum functions, and a concrete one-byte reader and its
`Read` refinement. The external read contract assumes that modeled calls
return normally. Blocking and arbitrary external side effects are outside the
proof. See the [model assumptions](assumptions.md) and [release correspondence](correspondence.md).

Four native differential tests separately passed against the restored release.
They checked empty reads followed by unused data, errors at the first and later
reads with the original boxed payload, bounded fragments with stale or mutated
buffer suffixes, and large streams. These comparisons cover the scripted
cases. The formal proof targets the maintained adaptation under its stated
model.

The [archive descriptor](evidence/archive.json) identifies the local-only
bundle containing the staged inputs, compiler and proof logs, generated Coma,
proof sessions, and native checks. The working copy of that evidence is in
`.work/runs/run-1oh0yy6e`. The checker can audit the stored sessions without
rerunning the provers.
