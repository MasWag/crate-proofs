# Binary64 feasibility probes

These isolated probes used the Creusot 0.14.0 verifier and standard-model
package selected by the [toolchain lock](../../../toolchain.lock.json). Copy
each Rust file to `src/bin` in a fresh workspace that depends on
`creusot-std = "=0.14.0"`. Run the pinned toolchain with
`CARGO_NET_OFFLINE=true cargo creusot --only=coma -- --bin NAME` from that
workspace. The saved logs and Coma files show the translation stage.

- `cast` rejects the MIR `IntToFloat` operation used in the release score
  implementations. The generated proof stage cannot verify through that
  translation failure.
- `from_bits` and `bits` translate with a contractless external call. Their
  generated bodies contain a false proof obligation at the call, so these
  probes establish no bit reinterpretation relation. The numeric
  `Float64_BV_Converter.of_ubv64` in Why3 rounds an unsigned integer to a
  binary64 value and expresses a different operation.
- `ops` translates division and subtraction to the RNE operations in the
  installed `creusot.float.Float64` model. Named Rust constants supply float
  literals in the contract. The postcondition uses logical equality of
  model values. The probe's two arithmetic targets each passed one split
  goal with `why3 prove -F coma -L PACKAGE_PATH -a split_vc -P Z3 -t 2`, where
  PACKAGE_PATH is the installed Creusot Why3find package load directory.
  The arithmetic proof starts with binary64 operands. It leaves both the
  exact integer conversion and the Rust bit observer open.

The cast blocker is common to the release paths for `generic_jaro`, `jaro`,
`generic_jaro_winkler`, `jaro_winkler`, `normalized_levenshtein`,
`normalized_damerau_levenshtein`, and `sorensen_dice`. A proof of Dice's
intended scalar-bigram coefficient would also have to address its separate
[release counterexample](../../../../verification/findings/STRSIM-001.md).
