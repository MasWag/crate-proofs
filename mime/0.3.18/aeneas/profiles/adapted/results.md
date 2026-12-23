# mime 0.3.18 adapted profile: results

## Local replay on 2026-12-23

The isolated offline run `adapted-sygx4zon` passed on `aarch64-apple-darwin`.
The extraction matched, the audit checked 24 theorem roots and the input fingerprints
remained stable. The configured native checks passed separately.
This audit covers adapted code and supporting lemmas. Formal equivalence to the release is outside this result.
The local receipt is `.work/runs/adapted-sygx4zon/result.json`
(SHA-256 `6aaa5d9c2c6d840b898ddb4aaa1b4599adab23df11ca503b363fea01e63ec63f`).

## Earlier evidence

Managed run `.work/runs/adapted-1k5bb26f` passed on `aarch64-apple-darwin` (2026-12-15):
patch-identity check of `.work/adapted`, native tests of the patched tree, the
release-vs-adapted differential harness in debug and release, exact regeneration of
`proofs/Generated/aarch64-apple-darwin/MimeAdapted.lean`, standard Lake build, the audit of
24 theorems, and identical before/after input fingerprints. Command:
`AENEAS_LAKE_CACHE=<prepared packages> PATH=/opt/homebrew/opt/rustup/bin:$PATH bash scripts/verify.sh --profile adapted --offline`.
Evidence: [summary](evidence/summary.json), [archive descriptor](evidence/archive.json).

Every theorem below is about an **adapted** function, a byte-level rewrite of a release body
added by [the recorded patches](patches/). None is a theorem about the release API, and
`proofs.toml` maps no API. Release correspondence (see [specification](specification.md#release-correspondence))
rests on the patch review below and the differential harness, not on Lean.

## Adaptation (add-only)

`adapted-bodies.patch` adds `src/parse/adapted.rs`, a `pub mod adapted;` line in
`src/parse.rs` and a `pub use parse::adapted;` line in `src/lib.rs`;
`cargo-workspace.patch` adds a `[workspace]` table and the repository's unused-patch lock
entry. No release item changes. Substitutions, each named next to the rewritten body:
`&str`→`&[u8]`, `String`→`Vec<u8>`; `s.bytes().enumerate()`→explicit index; each loop of
`parse`/`params_from_str` becomes a helper with one `while` loop whose early returns are the
release's `break`/`return` exits; `Params` and `MimeIter` state are passed by value;
the atom's `&'static str` becomes an owned byte copy; `unwrap_or_else`, `Option::map`,
`Iterator::find/eq/cmp`, `vec![..]` and `?` become explicit code;
`chars().next().unwrap().len_utf8()` becomes a lead-byte width (valid for UTF-8 input).
The release helpers `is_token` and `is_restricted_quoted_char` are called unchanged.

`obsOf` is a specification-level abstraction of the stored representation. Of the rewritten
public accessors, `type_`, `subtype`, `suffix`, `essence_str` and `as_ref` are proved to return
its values (`parsed_accessors`); the parameter list is tied to `obsOf` by inspection only
(`params`/`Params::next`/`get_param` are not proved).

Differential evidence (same run): every string of at most 6 characters over
`a B / + ; = SP " * é ,`, structured media types from type/subtype/parameter fragments, all
constants and test strings; 1,976,645 parse inputs (17,621 accepted), 39,361 iterator
inputs and 186,624 ordered pairs; all observables, error `Display` text, `size_hint`,
`get_param`, `==`, `cmp`, `partial_cmp`, `Mime == &str` both ways, `Name` comparisons and
complete `MimeIter` sequences agreed. This is finite evidence, not proof. It falls short of
the specification's correspondence obligation: HTAB, `\`, `@` and 4-byte characters occur only
in hand-picked inputs, exhaustive `MimeIter` checking stops at 4 bytes, and the case flag of
letterless names and derived `Name` comparison beyond `type_`/`subtype` are not compared.

## Formally checked (adapted bodies)

| Contract | Theorem | Statement | Premise |
| --- | --- | --- | --- |
| A1-B parsing | `MimeProofs.parse_spec`, `parse_total` | for every byte slice, `parse` succeeds and its outcome equals `relParse`: the exact error (incl. `InvalidToken` position and byte), or a value whose observables under the specification-level abstraction `obsOf` of the stored representation (type, subtype, suffix, essence, source, every parameter with its case flag) equal the model's | none |
| A1-B `from_str` | `from_str_total` | same, error wrapped in `FromStrError` | none |
| A3-N1 | `name_eq_str_total` | `Name == &str` / `&str == Name` = `nameEqStr` | none |
| A3-N2 | `name_eq_total`, `name_cmp_total`, `name_partial_cmp_total` | derived `Name` `==`/`cmp`/`partial_cmp` | none |
| validity | `parse_valid` | every value returned by `parse` satisfies `ValidM` (slash < essence end ≤ source length, recorded `+` strictly between) | none |
| A2 `as_ref` | `as_ref_total` | returns `(obsOf m).source` | none |
| A2 `type_` | `type_total` | returns `Name { (obsOf m).type_, true }` | slash index ≤ source length |
| A2 `essence_str` | `essence_str_total` | returns `(obsOf m).essence` | recorded semicolon ≤ source length |
| A2 `subtype`, `suffix` | `subtype_total`, `suffix_total` | return the observable subtype / suffix | `ValidM m` |
| A2 for parsed values | `parsed_accessors` | `type_`, `subtype`, `suffix`, `essence_str`, `as_ref` of a value returned by `parse` return the `obsOf` observables | `parse s = ok (Ok m)` |

### Checked refutations of the intended parsing contract (A1-I)

Each `refute_*` theorem runs the adapted parser on one input and shows an outcome that the
RFC-intended model `specParse` contradicts: `F1_empty_subtype` (`text/`),
`F2_empty_value_at_end` (`a/b;p=`), `F3_empty_quoted_value` (`a/b;p=""`),
`F3_lone_quote_value` (`a/b;p="""`), `F4_space_before_semicolon`, `F4_space_after_token_value`,
`F5_htab_ows`, `F6_htab_in_quoted`, `F7_quoted_pair`, `F11_trailing_space_after_quote`.
The native reproductions of the corresponding findings are in
[verification/findings](../../../verification/findings/README.md).

The `type_`/`essence_str`/`subtype`/`suffix` premises are representation bounds;
`parse_valid` discharges them for every parsed value, so `parsed_accessors` has no premise
beyond the value coming from `parse` (constants are not extracted in this profile).

## Extracted but not proved

`params`, `get_param`,
`Params::next`/`size_hint`, parameter `eq`/`cmp`, `Mime` `==`/`cmp`/`partial_cmp`,
`Mime == &str`, `MimeIter::next`, `atom`. 

## Specification model

`proofs/SpecModel.lean` is the specification agent's `spec-draft/SpecModel.lean` with its five
unproved sanity obligations removed (they remain open in the draft and no proof uses them).
