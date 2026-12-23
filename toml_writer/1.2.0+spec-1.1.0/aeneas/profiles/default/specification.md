# Formatting choices and writer effects

This profile targets `toml_writer 1.2.0+spec-1.1.0` on `aarch64-apple-darwin` with default features (`std` and `alloc`). These are the intended contracts. The theorem inventory and results identify which contracts have checked proofs.

[WriterSpec](proofs/Specs/Writer.lean) defines the observations independently of the generated Rust types. A successful computation returns Aeneas `Result.ok` with the stated output. A rejected style or integer is a successful computation returning Rust `None`. Writer operations have a separate effect contract below.

## Byte metrics

Inputs range over all representable byte slices, including empty slices and arbitrary non-UTF-8 bytes. Interpret each byte as its natural number in 0 through 255. Slice lengths and indexes use the target's `usize`. The contracts impose no shorter length limit. The same measurements apply to the UTF-8 bytes of a Rust string.

* A key is bare exactly when it is nonempty and every byte is an ASCII letter, decimal digit, hyphen or underscore. Record whether a single quote, double quote or backslash occurs. A key control byte is in 0 through 31 or equals 127, except for tab.
* A value belongs to the common subset when every byte is a bare-key byte, period, slash, space or colon. This includes the empty value. Record occurrences of backslash, LF and value control bytes. Value controls exclude LF in addition to tab.
* For each quote character, take the maximum length of the terminal run over every prefix, including the empty prefix. Cap each maximum at 255. This definition distinguishes a run from the total count and applies to arbitrarily long runs.

The adapted `KeyMetrics::calculate_bytes` and `ValueMetrics::calculate_bytes` must return all fields of `keyInfo` and `valueInfo`. The lemmas `keyFold` and `valueFold` relate incremental updates to these whole-list properties. The release first checks for bare keys or subset values. The lemmas `bareFastPath` and `subsetFastPath` show that under each such condition the corresponding whole-list observation equals the early return, with all other fields false or zero.

## Builder choices

For every raw builder state, each successful selection preserves the decoded string. Value selections also copy the subset and LF flags. These rules use the stored metrics even if they are inconsistent with the decoded bytes.

| Selection | Condition for returning a representation |
| --- | --- |
| Key `as_unquoted` | Bare flag set |
| Key `as_basic_pretty` | No key controls, backslashes or double quotes |
| Key `as_literal` | No key controls or single quotes |
| Value `as_basic_pretty` | No value controls, backslashes, double quotes or LF |
| Value `as_literal` | No value controls, single quotes or LF |
| Value `as_ml_basic_pretty` | No value controls or backslashes and maximum double-quote run at most two |
| Value `as_ml_literal` | No value controls and maximum single-quote run at most two |
| Both `as_basic` and value `as_ml_basic` | Always |

Pretty choices select the corresponding basic encoding. For `TomlKeyBuilder::as_default`, choose the first applicable row among unquoted, pretty basic, literal and basic. For `TomlStringBuilder::as_default`, try pretty basic, literal, pretty multiline basic and multiline literal in order. If all four fail, choose multiline basic when LF is present and basic otherwise. Applying these choices to measured bytes requires the builder to hold the metrics of those same bytes.

## Escaped chunks

For a basic string, `scan_escaped_chunk` starts at the beginning of the remaining bytes with no preceding quotes. It must return a prefix length and the escape category immediately following that prefix. A quote requires escaping in single-line mode. In multiline mode it requires escaping when the run ending there reaches three. LF is plain in multiline mode and escaped otherwise. Backspace, tab, form feed, carriage return and backslash have dedicated escapes. Other bytes in 0 through 31 and DEL use a Unicode escape. All remaining bytes pass through.

`maximalChunk` checks the returned index against the length and independently recomputes the quote run from each input prefix. Every earlier byte must be plain. The category must match at the returned index, with the plain sentinel exactly at end of input. This applies to a single scan, including an empty input. The outer renderer also has to emit the escapes, advance the stream, handle delimiters and propagate writer errors.

The `short_escape` helper returns the two ASCII bytes specified by `shortEscapeBytes`. Short escapes begin with a backslash followed by double quote, `b`, `t`, `n`, `f`, `r`, or another backslash according to category. Plain and Unicode categories return `None`. The renderer converts these byte pairs to UTF-8 before forwarding an escape to the sink. The byte contract covers the input to that conversion.

## Integer selection

`TomlIntegerFormat::new` and `Default::default` choose decimal. Its five `as_*` selectors replace any old choice with decimal, upper or lower hexadecimal, octal or binary as requested. `TomlInteger::new` preserves its input value and chooses decimal.

`TomlIntegerFormat::format` preserves the value and format in `Some` for decimal. For any other radix, require the supplied `PartialOrd<i32>` comparison with zero to return a Boolean successfully. A true result gives `None` and a false result gives the value and format in `Some`. Decimal requires no such premise. This contract refers to the supplied comparison, without assuming a mathematical total order for arbitrary types. Rust callers must still meet the declared trait bounds, including `WriteTomlValue` on the wrapped type.

For the model's standard `i32` instance, the comparison must coincide with negativity of the signed mathematical value. The adapted `dispatch_integer` helper must pass the original writer state and number to the renderer selected by the stored radix and hexadecimal case. Its effect must equal that renderer's full result, including any error and resulting state. The concrete `write!` calls and their prefixes and digits remain outside this contract.

## Fixed tokens

For each selected `TomlWrite` operation, the extracted helper must have exactly the result of calling the supplied `core::fmt::Write::write_str` on the same state with the specified token.

| Operation | Token |
| --- | --- |
| Open and close table header, open and close array | `[` and `]` |
| Open and close array-of-tables header | `[[` and `]]` |
| Open and close inline table | `{` and `}` |
| Key separator, key-value separator, value separator | `.`, `=`, `,` |
| Space, open comment, newline | ASCII space, `#`, LF |

The equality covers the full result for every sink dictionary, including the state after a formatting error. If the sink succeeds and appends the token, the helper succeeds with that same state. No general success or rollback guarantee is imposed on user-defined writers.

## Correspondence and exclusions

The proofs rely on Charon and Aeneas translation and their models of Rust integers, bounded slices, indexing, options, results and trait calls. The model represents `str` as a byte slice. Fixed literals use `toStr`, which maps the literal's UTF-8 bytes into that slice. Only ASCII literals are needed here. The byte scans require no character decoding.

Extraction uses the profile's derived source. The release's iterator scans, short-circuit choices and trait methods are related to indexed scans, explicit branches and helper functions by source review and native comparisons. The model lemmas above check specific mathematical relations. They do not prove the full Rust source transformation.

The selected contracts exclude the `new` string and key builder wrappers, the outer rendering loop, UTF-8 slicing, numeric digit emission, floating-point and collection formatting, blanket conversions, general `key` and `value` dispatch, and the concrete sink implementation. Whole-document validity and parser round trips remain separate questions. In particular, building a valid table requires uniqueness of decoded keys even across different quoting styles.
