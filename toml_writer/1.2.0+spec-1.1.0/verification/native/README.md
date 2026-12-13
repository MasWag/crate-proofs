# Native controls for toml_writer 1.2.0+spec-1.1.0

Run from this version directory after setup.

```sh
bash scripts/native-comparisons.sh .work/cache/009dbb7700f11c55ef83aebbe4c0e9cf1f1ac0844bd8d6f00dc38f302026e13a.crate --compare-adapted
bash scripts/check-radix.sh
```

Both commands returned 0 on 2026-12-13. The source pin is
[the registry lock](../../source.lock.json) with SHA-256
`66cbd120b53e9b4a186118f0646e8a6243c63a215939398c5ce8e279925493be`.
The first command checks the archive digest in the command line and compiles
the unpacked source directly. The second checks the restored inventory.
Both use Rust 1.94.1 on aarch64-apple-darwin with std and alloc. Comparisons
use opt-level 0 with debug assertions and overflow checks on and opt-level 3
with both off. The type probe uses rustc's debug defaults.

[comparisons.rs](comparisons.rs) covers all inputs of length 0 through 4
over ten control, punctuation, ASCII and Unicode characters, ASCII singletons,
quote runs around 255 and extra Unicode and control cases. The 11,256 inputs
include repeated cases. [readback.py](readback.py) uses Python 3.11 tomllib to
parse the TOML 1.0-compatible standalone tokens for exact key or value
equality. It also checks rejection of the separately reproduced duplicate.
Each of the four output streams has SHA-256
`e8769830a226697f6fe7cfc63dd63a024af1d06052ff732ccb36ccae95920c12`.
The script checks explicit integer and punctuation outputs separately.

[radix.rs](radix.rs) is compiled with a type alias for each of the twelve
primitive integers. The script requires successful controls and the specific
type diagnostic for unsupported calls. These are native observations. They
do not establish formal release equivalence.

Initial local logs in the ignored .work directory are tw-native.log
(`ef21d827bf6bba373d1f7b11c1359667536f29de33c7b0ed5bd556774468b16a`)
and radix.log
(`ed3675ee5c1bd9f6200939bae2a65b3b3c844a01caca1be4916da450254fa2bb`).
The managed verification repeats the comparisons for the final adaptation.
