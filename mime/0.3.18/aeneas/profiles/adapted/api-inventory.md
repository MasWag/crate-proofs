# mime 0.3.18 public API inventory (Aeneas and Creusot)

Status legend:
- **proved (release, Aeneas)**: theorem on the unchanged release body (Aeneas default profile; mapped in `proofs.toml`).
- **proved (release, Creusot)**: Creusot contract checked on the release body in `../../../creusot` (with the recorded verification annotations and the trusted `str` indexing model; premises stated).
- **proved (adapted, Aeneas)**: theorem on the byte-level rewrite only (not a release claim; correspondence by review and differential tests).
- **refuted**: the intended contract is contradicted by a checked theorem (adapted) and/or a native reproducer on the release.
- **unproved**: no theorem or contract; **excluded**: outside what the unmodified tools can express (reason given).

Native tests are never counted as proof.

| Public API | Tool → status | Evidence / reason |
| --- | --- | --- |
| `Mime::type_` | Creusot → proved (release, boundary premise); Aeneas → proved (adapted, no premise for parsed values) | `impl_Mime/type`; `type_total`, `parsed_accessors` + `parse_valid` |
| `Mime::subtype` | Creusot → proved (release, boundary premises); Aeneas → proved (adapted) | `impl_Mime/subtype`; `subtype_total`, `parsed_accessors` |
| `Mime::suffix` | Creusot → proved (release, boundary premises); Aeneas → proved (adapted) | `impl_Mime/suffix`; `suffix_total`, `parsed_accessors` |
| `Mime::essence_str` | Creusot → proved (release, boundary premise); Aeneas → proved (adapted) | `impl_Mime/essence_str`; `essence_str_total`, `parsed_accessors` |
| `AsRef<str> for Mime` | Creusot → proved (release); Aeneas → proved (adapted) | `impl_AsRef_for_Mime/as_ref` (+refines); `as_ref_total` |
| `Mime::params` | Aeneas → proved (release, representation level) | `MimeDefaultProofs.mime_params_eq`; the yielded sequence is unproved |
| `Mime::get_param::<&str>`, `::<Name>` | unproved | adapted body extracted, recursion over `Params::next` not proved; Creusot: no contract |
| `Clone for Mime` | unproved | not extracted by Aeneas (clones `String`/`Vec` of tuples); Creusot: no contract |
| `PartialEq`/`Eq`, `PartialOrd`/`Ord for Mime` | unproved (Aeneas); excluded (Creusot) | Aeneas adapted `mime_eq`/`mime_cmp` extracted, not proved; Creusot 0.14 specifies these traits as deep-model equality/order, which mime's parameter-aware comparison is not |
| `Hash for Mime` | excluded | hasher state not modelled |
| `PartialEq<&str> for Mime`, `PartialEq<Mime> for &str` | refuted (native, MIME-007); excluded (Creusot) | intended parse-then-compare contract fails; Creusot deep-model `PartialEq` cannot express a heterogeneous case-insensitive comparison |
| `FromStr for Mime` | Aeneas → proved (adapted, behavioural A1-B); intended A1-I refuted | `parse_spec`, `from_str_total`, `refute_*`; native MIME-001…006; Creusot: parser loops cause an ICE, body trusted/unclaimed |
| `Debug`, `Display for Mime` | excluded | Formatter models discard text |
| `MimeIter::new` | Aeneas → proved (release); Creusot → proved (release) | `mime_iter_new_eq`; `parse/impl_MimeIter/new` |
| `Iterator::next for MimeIter` | refuted (native, MIME-008); unproved | Aeneas adapted body extracted, not proved; Creusot: depends on the parser (ICE) and `Chars` (no `IteratorSpec`) |
| `Clone for MimeIter` | Aeneas → proved (release) | `mime_iter_clone_eq` |
| `Debug for MimeIter` | excluded | Formatter |
| `Name::as_str` | Aeneas → proved (release); Creusot → proved (release) | `name_as_str_eq`; `impl_Name/as_str` |
| `AsRef<str> for Name` | Aeneas → proved (release) | `name_as_ref_eq` |
| `From<Name<'a>> for &'a str` | Creusot → proved (release) | `impl_From_for_ref_str/from` (not selectable by the Aeneas extractor) |
| `PartialEq<&str> for Name`, `PartialEq<Name> for &str` | Aeneas → proved (adapted); excluded (Creusot) | `name_eq_str_total`; Creusot deep-model `PartialEq` cannot express case-insensitive equality |
| derived `PartialEq`, `PartialOrd`, `Ord for Name` | Aeneas → proved (adapted); excluded (Creusot) | `name_eq_total`, `name_partial_cmp_total`, `name_cmp_total`; with `&str` sharing the model type, Creusot's model cannot include the case flag |
| derived `Eq for Name`, `Copy for Name` | excluded | marker traits |
| derived `Clone for Name` | Aeneas → proved (release) | `name_clone_eq` |
| derived `Hash for Name`; `Debug`, `Display for Name` | excluded | hasher state; Formatter |
| `Iterator::next`, `size_hint for Params` | unproved | release uses `str` slicing and unmodelled `slice::Iter::size_hint` (Aeneas); adapted bodies extracted, not proved; Creusot: no contract |
| `Debug for Params` | excluded | Formatter |
| `Error::description for FromStrError` | Aeneas → proved (release) | `from_str_error_description_eq` |
| `Error::source`/`cause`/`provide`; `Display`, `Debug for FromStrError` | excluded | `dyn Error` defaults not modelled; Formatter |
| 38 `Name` constants, 32 `Mime` constants and `TEXT_JAVSCRIPT` | unproved | not extracted by Aeneas; `#[trusted]` in the Creusot copy (visibility restriction); native differential checks their observables |
| Iterator adaptor methods on `MimeIter`/`Params` | excluded | standard-library defaults derived from `next` |

Private helpers proved on release bodies (Aeneas): `parse::is_token` (exactly RFC 7230 `tchar`),
`parse::is_restricted_quoted_char`. Creusot additionally checks the private `Source::as_ref`
and `Mime::semicolon`. `parse::ParseError` is not public.
