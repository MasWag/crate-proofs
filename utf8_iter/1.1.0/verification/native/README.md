# Native release checks

The standalone Cargo workspace resolves the unchanged crates.io releases of
`utf8_iter` 1.1.0 and `utf_types` 1.0.0 using the checksums in [Cargo.lock](Cargo.lock).
The `utf8_iter` checksum matches the version [source lock](../../source.lock.json).
The run on 2026-12-02 (Asia/Tokyo) used Rust 1.94.1
(`e408947bfd200af42db322daf0fadfe7e26d3bd1`), host and target
`aarch64-apple-darwin`, and default features. Cargo reported an unused inherited
`creusot-std` patch. The locked graph contains only these registry dependencies.

From `utf8_iter/1.1.0/verification/native` with the pinned registry archives
cached and Rust installed, run:

```sh
cargo +1.94.1 run --offline --locked --release --target-dir ../../.work/native-target --bin decoder
cargo +1.94.1 run --offline --locked --target-dir ../../.work/native-target --bin caught-panic
cargo +1.94.1 run --offline --locked --target-dir ../../.work/native-target --bin exhausted-offset
```

All commands exited 0. The decoder used release overflow defaults (checking
disabled). The finding reproducers used dev overflow defaults (checking enabled)
and the default unwinding panic strategy. Both reproducer programs assert the
observed release behavior.

## Decoder results

[decoder.rs](src/bin/decoder.rs) passed 1,661,733 cases, each in forward,
backward and mixed order. The cases include every zero-, one- and two-byte
input, every first byte combined with 18 boundary values in each remaining
position for lengths three and four, 20,000 fixed-seed pseudorandom byte
strings of lengths zero through 64, and four additional valid strings.
Rust's `String::from_utf8_lossy` supplies the forward text oracle. Rust's
`Utf8Error::valid_up_to` and `error_len` supply byte consumption and error
segmentation. A separate RFC 3629 byte grammar classifies reverse suffixes and
checks agreement with the forward oracle's partition at every reverse step.

The run exercises the plain, reporting and tagged custom-handler byte-slice
iterators, with and without byte indices. It compares returned items, original
indices and remaining slices, verifies size hints for plain chars and generic
indices, and checks repeated front/back exhaustion for all six forms. The
four valid strings additionally exercise the string handler iterators against
`str::char_indices` and test all 51 lead bounds for
`CharsWithHandler::next_with_minimum_lead`. These finite checks supply native
evidence for the tested cases.

## Evidence

- Decoder source SHA-256 `6ab1d55d750d807d8add54db7564dbf4526105ec2744340ba5111b51da588524`.
- Native lockfile SHA-256 `eb9c8c676178998c3ae6c320fcc235092875d1e8e0ee1a3dc2804f40d91ab774`.
- Decoder output is retained locally at
  `../../.work/native-logs/decoder.log`, SHA-256
  `c93906fc01c427ae893c21b51a3d8055bc57fbd69c06b770fe12a59b252224d4`.
- [Caught handler panics](../findings/UTF8-ITER-001.md) and
  [reverse exhaustion offset docs](../findings/UTF8-ITER-002.md) have separate
  source and log digests.
