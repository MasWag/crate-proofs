# Unchanged release extraction audit

On 2026-12-14 I probed 34 individual release methods using the default tool lock on aarch64-apple-darwin. Run `bash verification/probe.sh` from the version root after setup. Each call uses a fresh directory and retains its exact configuration, Charon and Aeneas logs, and any partial model. The initial local record is `.work/boundaries-dtlmwt9s`. Opaque declarations below are observations of generated code. No partial model is imported by a proof.

All selections used the transparent Unix representations of OsString, OsStr, Buf and Slice. Each row names at least one actual obstacle for that selection. Further changes to dependency models or to the application may change the outcome.

| Release entry points | First missing operation or failed translation |
|---|---|
| RawArgs::from_args, new, From::from | Iterator map and mapped next are opaque. Environment arguments also require ArgsOs. |
| RawArgs::next_os, peek_os, is_end | Aeneas cannot end the borrow abstraction in the closures returning OsStr at lib.rs lines 199 and 211. The as_os_str conversion is opaque. |
| RawArgs::next, peek | The parsed wrapper encounters an unsupported function signature for the constructor used as a callback, in addition to the underlying closures. |
| RawArgs::remaining | The closure at lib.rs line 228 cannot end its borrow abstraction. Iterator map is opaque. |
| RawArgs::insert | Aeneas reports an unimplemented conversion signature in core/convert/mod.rs. The generated fragment lacks map and range operations. |
| ParsedArg::is_empty, is_stdio, is_escape | OsStr emptiness and equality with str are opaque. |
| ParsedArg::is_short, is_long, OsStrExt::starts_with | Opaque encoded bytes, string bytes and slice prefix tests. |
| ParsedArg::to_short, to_long, OsStrExt::strip_prefix | Aeneas cannot end the abstraction in the closure at ext.rs lines 203–208. |
| ParsedArg::is_negative_number | The str pattern translation fails at core/str/pattern.rs line 99. The private number loop also uses opaque str byte and length operations when selected separately. |
| ParsedArg::to_value, display | Missing OsStr to_str and to_string_lossy semantics, respectively. |
| ShortFlags::advance_by, is_empty, is_negative_number, next_flag, next_value_os, Iterator::next | Opaque CharIndices and its next or as_str operation. Recovering the unconsumed byte suffix also depends on UTF-8 boundaries. |
| OsStrExt::try_str | Opaque encoded bytes, from_utf8 and Utf8Error. |
| OsStrExt::contains, find, split_once, Split::next | Iterator find and Option residual handling are opaque. The general first-match property and unchecked conversion boundaries remain open. |
| OsStrExt::split | The str equality test for an empty separator is opaque. The release explicitly documents the empty-separator panic. |

The separate selection of ParsedArg::to_value_os and its private constructor reached Lean. In the generated Unix byte representation the structure named `std.sys.os_str.bytes.Slice` has a field typed `Slice Std.U8`. The name resolves to the structure under definition, so the model fails to elaborate. See the default profile for the corresponding selection. This corrects the initial extraction-only assessment of to_value_os.

The audit covers handwritten methods. Apart from RawArgs cloning and the explicitly selected ArgCursor operations, generated derives, formatting and blanket trait implementations are outside the proof inventory. For example, byte classification alone says nothing about the implementation of a platform string conversion.
