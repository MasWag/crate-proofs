# Creusot targets for toml_writer 1.2.0+spec-1.1.0

These intended contracts complement the [Aeneas specification](../aeneas/profiles/default/specification.md) for the default features on macOS arm64. Proof coverage, correspondence to the release and native comparisons require separate evidence.

## Writer effects

Observe ordered requests from the target to its writer. Each request acts on the state left by the preceding one. Given returning callbacks, success requires the entire sequence. On the first error, propagate it with the state left by the failing call and make no further requests. The attempted prefix includes the failure. Text below describes successful appends to a faithful sink. A formatting request may cause several lower-level writes. A byte model alone cannot establish callback boundaries, failure effects or the behavior of arbitrary sinks.

## Collections in `value.rs`

For a slice of length n, request `open_array`, then `value` once per element in index order, then `close_array`. Between consecutive elements request `val_sep` followed by `space`. The empty slice requires just the two delimiters.

For `write_toml_inline_table`, take the finite sequence of pairs in supplied iterator order, assuming exhaustion is permanent. Request `open_inline_table` and `close_inline_table` around the following body.

- An empty sequence has an empty body.
- A nonempty sequence starts and ends with one `space`. Each pair contributes `key(k), space, keyval_sep, space, value(v)`. Separate adjacent pairs with `val_sep, space`.

Key and value requests carry the corresponding input references. Index traces must preserve that correspondence. No ordering across map traversals, uniqueness of decoded keys or validity of nested output follows from these sequences.

## Basic strings in `string.rs`

For valid UTF-8, surround the body with one double quote at each end in basic mode or three at each end in multiline basic mode. With the subset flag set, issue exactly three string writes for opening delimiter, unchanged input and closing delimiter. Otherwise insert one LF immediately after opening iff multiline and the newline flag is set. Basic keys use both flags clear.

Transform the original body in order, preserving all bytes except the following.

- Encode backspace, tab, form feed, CR and backslash as `\b`, `\t`, `\f`, `\r` and `\\` respectively. Keep LF in multiline mode and use `\n` otherwise.
- Use `\"` for every double quote in basic mode and every third quote in each maximal consecutive run in multiline mode. Preserve the other quotes.
- For each remaining byte in 0 through 31 or equal to 127, emit `\u` followed by exactly four uppercase hexadecimal digits, padded on the left with zeroes, whose base-16 value equals that byte. For example, DEL gives `\u007F`.

Each iteration on nonempty input writes the maximal unchanged prefix and then the short escape or an empty string, even when either write is empty. A Unicode escape requires a subsequent formatting request. Consume the prefix and one escaped byte if present. Every iteration must advance and every slice endpoint must be a UTF-8 boundary. Empty input requires no body iteration.

## Integer emission in `integer.rs`

For every `i32` accepted by the chosen format, emit the shortest nonempty digit sequence for the mathematical magnitude in the chosen base, using exactly `0` for zero. Decimal prefixes a minus sign iff negative, including for `i32::MIN`. Other bases reject negatives before emission. Prefix binary with `0b`, octal with `0o` and either hexadecimal case with `0x`. Hexadecimal digits above nine use the selected case. The release delegates this request to Rust formatting. A separate digit algorithm needs its own correspondence argument.

## Float dispatch in `value.rs`

For both `f32` and `f64`, choose the first applicable row.

| Input | Request |
| --- | --- |
| NaN | Write `-nan` if the sign bit is set, otherwise `nan` |
| Zero | Write `-0.0` if the sign bit is set, otherwise `0.0` |
| Remainder modulo 1.0 equal to zero | Format the original value with Display followed by `.0` |
| All others, including infinities | Format the original value with Display alone |

A proof over supplied classification flags establishes selection conditional on those flags. Connecting them to Rust floating-point operations and establishing Display's digits are separate obligations.
