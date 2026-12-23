# mime 0.3.18 default-profile contracts

The specification agent wrote these contracts on 2026-12-14, before any proof, from the
locked release source in `.work/source` (crates.io `mime` 0.3.18), RFC 7230 and RFC 7231.
The subject of every theorem in this profile is a release body extracted unchanged into
`proofs/Generated/aarch64-apple-darwin/Mime.lean`. The core algorithms (parsing,
comparison, `MimeIter::next`, `Params::next`) do not extract with the unchanged verifier.
Their contracts are in the [adapted specification](../adapted/specification.md), and no
theorem in this profile establishes them.

## Conventions

- Total success. Every contract has the form `∃ out, f input = ok out ∧ P out` for every
  input of the stated type. No premise is needed unless one is stated. A panic or failed
  machine operation is never acceptable.
- `&str` is `Str`, a `Slice U8` with no UTF-8 invariant. These contracts hold for every
  byte list, including the empty list and non-UTF-8 bytes. `u8` ranges over 0–255.
- `isTchar` and `isRestrictedQuoted` are the definitions in
  [SpecModel.lean](proofs/SpecModel.lean) (sanitized port of the draft, identical definitions). `isTchar b` is RFC 7230 §3.2.6
  `tchar`: `ALPHA / DIGIT / ! # $ % & ' * + - . ^ _ \` | ~`, which is 77 byte values.
- Trusted Aeneas standard-library models: `UScalar.cast`, `Array.index_usize`,
  `alloc.vec.Vec.deref`, `core.slice.Slice.iter` (returns `⟨s, 0⟩`), the `Clone`
  instances for `usize` and shared references, and `toStr` literals. Each is a direct
  model of a Rust operation that does not inspect string contents.

## Contracts

### D1. `parse::is_token` (`parse.rs:386`; private helper)

For every `c : U8`: `is_token c = ok (isTchar c.val)`.

The index `c as usize` is always below 256, so the array access cannot fail. The proof
must unfold the irreducible `TOKEN_MAP` constant and check all 256 entries. Because the
contract is RFC `tchar` and not "whatever the table holds", the release unit test
`test_lookup_tables` is not used as evidence.

### D2. `parse::is_restricted_quoted_char` (`parse.rs:390`; private helper)

For every `c : U8`: `is_restricted_quoted_char c = ok (decide (31 < c.val ∧ c.val ≠ 127))`.

This is the release's own definition, which accepts 223 byte values. It is not RFC 7230
`qdtext`. It admits `"` and `\` and rejects HTAB; the adapted notes discuss that
difference (F3, F6, F7). D2 states only what the helper computes.

### D3. `Name::as_str`, `<Name as AsRef<str>>::as_ref` (`lib.rs:381`, `:402`)

For every `n : Name`: `Name.as_str n = ok n.source` and the same for `as_ref`.

### D4. Derived `Clone` for `Name` and `MimeIter` (`lib.rs:62`, `:50`)

For every `n`, `Name.Insts.CoreCloneClone.clone n = ok n`. For every iterator `it`, the
`MimeIter` clone is `ok { pos := it.pos, source := it.source }`, which is `ok it`.

### D5. `MimeIter::new` (`parse.rs:51`)

For every `s : Str`, including the empty string: `MimeIter.new s = ok { pos := 0, source := s }`.
This establishes the premise that the adapted `MimeIter::next` contract requires: the
cursor is 0, which is a character boundary. UTF-8 validity of `s` comes from the Rust
`&str` type and is not established here.

### D6. `<FromStrError as Error>::description` (`lib.rs:97`)

For every error value `e`: `description e = ok (toStr "mime parse error")`. These are the
16 ASCII bytes of that literal. The result does not depend on the inner `ParseError`.

### D7. `Mime::params` (`lib.rs:208`), representation level

For every `m : Mime`, with no invariant on its fields:

- `m.params = Utf8 _` gives `ok ParamsInner.Utf8`.
- `m.params = Custom _ v` gives `ok (ParamsInner.Custom m.source ⟨v.deref, 0⟩)`. The result
  is an iterator positioned at index 0 over exactly the elements of `v`, in order, together
  with the unchanged source.
- `m.params = None` gives `ok ParamsInner.None`.

D7 is a statement about the private representation. It does not establish that iteration
yields the documented parameters. That is adapted contract A5, which composes D7 with
`Params::next` and the parser's representation invariant.

## Coverage ledger (default profile)

| API | Contract | Does not establish |
| --- | --- | --- |
| `Name::as_str`, `AsRef<str> for Name` | D3 | What the source bytes are for a given `Mime`; that is A2 and A5 |
| `Clone for Name`, `Clone for MimeIter` | D4 | Nothing further; complete |
| `MimeIter::new` | D5 | `Iterator::next`, which is A4 |
| `Error::description for FromStrError` | D6 | `Display`, `Debug` or `source`, which are excluded |
| `Mime::params` | D7 | The parameter sequence, which is A5 |
| `parse::is_token`, `parse::is_restricted_quoted_char` | D1, D2 | Private helpers that support A1. They are not public API, and closing them does not cover parsing |

All other public API is either specified for the adapted profile or excluded. The full
public-API table is in the adapted specification under "Coverage". `Name` and `Mime`
constants are not extracted in this profile. If a later extraction includes them
unchanged, A6 may be proved here instead.
