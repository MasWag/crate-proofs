# anstyle-parse 1.0.1 — Creusot profile specification

This file states contracts only. Nothing in it claims a proof, a probe result or a
prover run. The Pearlite text is a sketch of the intended statement. The proof
implementer may restate it in valid Creusot 0.14 syntax. The restatement must not weaken
it. Every change to a contract, and its reason, goes into the design log at the end.

The contracts are kept semantically aligned with the Aeneas profiles
(`../aeneas/profiles/adapted/specification.md`, `../aeneas/profiles/default/specification.md`).
The alignment table in section 7 lists each correspondence and each deliberate difference.

## 1. Scope

- Source: crates.io `anstyle-parse` 1.0.1 (`.work/source`, pinned by `source.lock.json`).
  Dependency `utf8parse` 0.2.2 from the locked registry source, included as an annotated
  copy.
- Features: default features only (`utf8`). The `core` feature is off, so `osc_raw` is an
  `alloc::vec::Vec<u8>`.
- Target: `aarch64-apple-darwin`, 64-bit `usize`.
- Verifier: Creusot 0.14.0 with the matching `creusot-std` 0.14.0 models.
- Form: unchanged release bodies with annotation-only additions. Annotations are
  `requires`/`ensures`, `#[logic]` items, type invariants, `DeepModel`/`View` impls and
  `cfg(creusot)`-gated items. Section 6 lists the places where annotation-only is not
  expected to suffice. Any source adaptation there must be disclosed. Each adapted body
  needs a native differential test against its release body and a recorded
  release-correspondence gap. That gap is tracked apart from closed goals.

### Targets

| Id | Release item | Owning crate |
|---|---|---|
| `U8P-STEP` | `utf8parse::Parser::advance<R: Receiver>` (with private `perform_action` and `types::State::advance`) | utf8parse 0.2.2 |
| `U8P-DEFAULT`, `U8P-CLONE`, `U8P-EQ` | derived `Default`, `Clone`, `PartialEq` of `utf8parse::Parser` | utf8parse 0.2.2 |
| `U8-ADD` | `<Utf8Parser as CharAccumulator>::add` | anstyle-parse |
| `U8-DEFAULT`, `U8-CLONE`, `U8-EQ` | derived `Default`, `Clone`, `PartialEq` of `Utf8Parser` | anstyle-parse |
| `NEW` | `Parser::<C>::new() -> Parser` (= `Parser<Utf8Parser>`) | anstyle-parse |
| `DEFAULT-U8`, `DEFAULT-GEN` | derived `Default for Parser<C>`, at `C = Utf8Parser` and generic | anstyle-parse |
| `SC` (+ helpers `SC-LOOKUP`, `UNPACK`) | `state::state_change` (+ `state_change_`, `definitions::unpack`) | anstyle-parse |
| `ADV-*` | `Parser::<C>::advance::<P>` (with private `process_utf8`, `perform_state_change`, `perform_action`, `osc_dispatch`) | anstyle-parse |

`DefaultCharAccumulator` is a type alias for `Utf8Parser` under the `utf8` feature. It has
no body and no contract of its own.

### Out of scope

- `PartialEq for Parser<C>`. Its soundness direction is proved in the Aeneas adapted
  profile. Its full contract is refuted there (V4). Section 6 notes a Creusot-specific
  `DeepModel` requirement. It is not specified again here.
- `AsciiParser`, `Params` public methods, `ParamsIter`, `State`/`Action` derives and
  `TryFrom<u8>`. These are covered by the Aeneas profiles. Section 5.5 records how V5
  (finding 003) appears if `AsciiParser` is instantiated here.
- `Debug` for all types. The `core` feature. `utf8parse::Parser::new` (not called by
  anstyle-parse; if included, its contract is `U8P-DEFAULT`).
- Native tests, which are reported separately from formal proof.

## 2. UTF-8 model (Unicode Standard, chapter 3, Table 3-7)

All byte predicates work on the integer view `b@` of a `u8`.

### 2.1 Well-formed sequences

Table 3-7 lists the well-formed byte sequences:

| Code points | Byte 1 | Byte 2 | Byte 3 | Byte 4 |
|---|---|---|---|---|
| U+0000..U+007F | 00..7F | | | |
| U+0080..U+07FF | C2..DF | 80..BF | | |
| U+0800..U+0FFF | E0 | **A0**..BF | 80..BF | |
| U+1000..U+CFFF | E1..EC | 80..BF | 80..BF | |
| U+D000..U+D7FF | ED | 80..**9F** | 80..BF | |
| U+E000..U+FFFF | EE..EF | 80..BF | 80..BF | |
| U+10000..U+3FFFF | F0 | **90**..BF | 80..BF | 80..BF |
| U+40000..U+FFFFF | F1..F3 | 80..BF | 80..BF | 80..BF |
| U+100000..U+10FFFF | F4 | 80..**8F** | 80..BF | 80..BF |

```rust
#[logic(open)] fn is_ascii_byte(b: Int) -> bool { 0 <= b && b <= 0x7F }
#[logic(open)] fn is_cont(b: Int) -> bool { 0x80 <= b && b <= 0xBF }
#[logic(open)] fn is_lead(b: Int) -> bool { 0xC2 <= b && b <= 0xF4 }
// Sequence length for a byte with is_ascii_byte or is_lead.
#[logic(open)] fn seq_len(b0: Int) -> Int {
    if b0 <= 0x7F { 1 } else if b0 <= 0xDF { 2 } else if b0 <= 0xEF { 3 } else { 4 }
}
#[logic(open)] fn second_lo(b0: Int) -> Int {
    if b0 == 0xE0 { 0xA0 } else if b0 == 0xF0 { 0x90 } else { 0x80 }
}
#[logic(open)] fn second_hi(b0: Int) -> Int {
    if b0 == 0xED { 0x9F } else if b0 == 0xF4 { 0x8F } else { 0xBF }
}
// Byte at position i >= 1 is acceptable given the lead s[0].
#[logic(open)] fn byte_ok(s: Seq<u8>, i: Int) -> bool {
    if i == 1 { second_lo(s[0]@) <= s[1]@ && s[1]@ <= second_hi(s[0]@) }
    else { is_cont(s[i]@) }
}
#[logic(open)] fn well_formed(s: Seq<u8>) -> bool {
    s.len() >= 1 &&
    if is_ascii_byte(s[0]@) { s.len() == 1 }
    else { is_lead(s[0]@) && s.len() == seq_len(s[0]@)
           && forall<i> 1 <= i && i < s.len() ==> byte_ok(s, i) }
}
// Proper prefix of a well-formed sequence. The empty sequence is included.
#[logic(open)] fn proper_prefix(s: Seq<u8>) -> bool {
    s.len() == 0 ||
    (is_lead(s[0]@) && s.len() < seq_len(s[0]@)
     && forall<i> 1 <= i && i < s.len() ==> byte_ok(s, i))
}
```

### 2.2 Decoding

```rust
#[logic(open)] fn decode(s: Seq<u8>) -> Int {   // meaningful when well_formed(s)
    if s.len() == 1 { s[0]@ }
    else if s.len() == 2 { (s[0]@ - 0xC0) * 64 + (s[1]@ - 0x80) }
    else if s.len() == 3 { (s[0]@ - 0xE0) * 4096 + (s[1]@ - 0x80) * 64 + (s[2]@ - 0x80) }
    else { (s[0]@ - 0xF0) * 262144 + (s[1]@ - 0x80) * 4096
           + (s[2]@ - 0x80) * 64 + (s[3]@ - 0x80) }
}
#[logic(open)] fn is_scalar(n: Int) -> bool {
    0 <= n && n <= 0x10FFFF && !(0xD800 <= n && n <= 0xDFFF)
}
```

Two lemmas must be checked, not assumed:

- `L-DECODE-SCALAR`: `well_formed(s) ==> is_scalar(decode(s))`. Also, the value is in the
  code-point row of its length (≥ 0x80 for 2 bytes, ≥ 0x800 for 3, ≥ 0x10000 for 4).
  This lemma discharges the safety precondition of `char::from_u32_unchecked`
  (section 6).
- `L-TABLE-COMPLETE` (specification sanity): for every `n` with `is_scalar(n)`, the
  standard UTF-8 encoding of `n` (by row of Table 3-7) is `well_formed` and decodes to
  `n`. This checks the transcription of Table 3-7 above. It says nothing about the
  implementation.

### 2.3 Accumulator step (intended semantics)

`p` is the pending partial sequence and `b` the new byte. Let `q = p.push_back(b)`.

```rust
pub enum AddOutcome { Done(Int), More, Bad }   // logic-only

#[logic(open)] fn u8_outcome(p: Seq<u8>, b: u8) -> AddOutcome {
    let q = p.push_back(b);
    if well_formed(q) { AddOutcome::Done(decode(q)) }
    else if proper_prefix(q) { AddOutcome::More }
    else { AddOutcome::Bad }
}
#[logic(open)] fn u8_next(p: Seq<u8>, b: u8) -> Seq<u8> {
    match u8_outcome(p, b) { AddOutcome::More => p.push_back(b), _ => Seq::empty() }
}
```

From the empty state (`p = []`):

| Byte | Outcome | Next pending |
|---|---|---|
| `00..7F` (ASCII) | `Done(b)` | `[]` |
| `C2..F4` (lead) | `More` | `[b]` |
| `80..BF` (continuation) | `Bad` | `[]` |
| `C0`, `C1`, `F5..FF` (never valid) | `Bad` | `[]` |

From a nonempty proper prefix, a byte that passes `byte_ok` at the next position gives
`More` or `Done`. Any other byte gives `Bad`, and `u8_next` is `[]`. That byte may be
ASCII, a lead, a continuation outside the narrowed second-byte range (for example `80`
after `E0`, or `A0` after `ED`), or a never-valid byte.

**Byte consumption.** In the `Bad` case with nonempty `p`, the offending byte is
*consumed*. It is not returned, and it is not kept as the start of a new pending
sequence. This is the behaviour reported in ANSTYLE-PARSE-004. A per-byte
`CharAccumulator` returns at most one `char`. So it cannot report both U+FFFD and an
ASCII interrupter, or two U+FFFD for a continuation interrupter (adapted change log
item 2). Unicode's maximal-subpart practice requires the interrupting byte to be
processed again. That is a property of the parser together with its accumulator. No
`add` contract can require it. Section 3.2 states separately the part that *is*
achievable within the API (restarting on a lead byte).

## 3. utf8parse and `Utf8Parser`

### 3.1 Model of `utf8parse::Parser`

Fields: `point: u32`, `state: types::State` (eight variants). The model is the pending
byte sequence, `self@: Seq<u8>`.

The forward encoding `enc(s) -> (State, Int)` follows the utf8parse transitions and
masks:

| Pending `s` | `state` | `point` |
|---|---|---|
| `[]` | `Ground` | 0 |
| `[b]`, `b` in C2..DF | `Tail1` | `(b-0xC0)*64` |
| `[E0]` | `U3_2_e0` | 0 |
| `[ED]` | `U3_2_ed` | `0xD000` |
| `[b]`, `b` in E1..EC, EE..EF | `Tail2` | `(b-0xE0)*4096` |
| `[F0]` | `Utf8_4_3_f0` | 0 |
| `[F4]` | `Utf8_4_3_f4` | `0x100000` |
| `[b]`, `b` in F1..F3 | `Tail3` | `(b-0xF0)*262144` |
| `[b0,b1]`, 3-byte lead | `Tail1` | `(b0-0xE0)*4096 + (b1-0x80)*64` |
| `[b0,b1]`, 4-byte lead | `Tail2` | `(b0-0xF0)*262144 + (b1-0x80)*4096` |
| `[b0,b1,b2]`, 4-byte lead | `Tail1` | `(b0-0xF0)*262144 + (b1-0x80)*4096 + (b2-0x80)*64` |

Type invariant (`U8P-INV`): `proper_prefix(self@) && enc(self@) == (self.state, self.point@)`.

`self@` is the unique proper prefix whose encoding is the field pair. Uniqueness is a
checked lemma (`L-ENC-INJ`: `enc` is injective on proper prefixes). The point ranges of
2-, 3- and 4-byte prefixes in the same state are disjoint. The implementer may define
`view` by explicit decoding of `(state, point)` or with `such_that`. In both cases the
lemma must be proved. The invariant implies `state == Ground <==> self@ == []` and
`state == Ground ==> point == 0`.

### 3.2 `U8P-STEP` — `utf8parse::Parser::advance`

```rust
pub fn advance<R: Receiver>(&mut self, receiver: &mut R, byte: u8)
```

The receiver is generic. The contract refers to each receiver method's own postcondition
(`R::codepoint.postcondition`, `R::invalid_sequence.postcondition`), as `creusot-std`
does for `Clone::clone_from`. The release `Receiver` trait is not changed. See section
5.3 for the same pattern on `Perform`, and probe P-POST.

- Precondition: `U8P-INV(*self)` (type invariant).
- Postcondition:
  - `(^self)@ == u8_next(self@, byte)`, and `U8P-INV(^self)`.
  - `Done(n)`: there is `c: char` with `c@ == n` such that
    `R::codepoint.postcondition((r, c), ())` for a borrow `r` with `*r == *receiver`,
    `^r == ^receiver`. No other receiver method is called.
  - `Bad`: `R::invalid_sequence.postcondition((r,), ())` with the same framing.
  - `More`: no receiver method is called (`^receiver == *receiver`).
- Panic: none. In particular, `char::from_u32_unchecked` is called only on a scalar value
  (`L-DECODE-SCALAR`). The `|=` and `<<` operations do not overflow `u32`.
- Termination: loop-free and non-recursive. Target `#[check(terminates)]` if the
  annotated `Receiver` methods can be declared terminating (section 6). Otherwise
  termination is argued informally and recorded as such.

Sketch:

```rust
#[ensures((^self)@ == u8_next(self@, byte))]
#[ensures(match u8_outcome(self@, byte) {
    AddOutcome::Done(n) => exists<c: char, r: &mut R> c@ == n && *r == *receiver && ^r == ^receiver
                           && R::codepoint.postcondition((r, c), ()),
    AddOutcome::Bad     => exists<r: &mut R> *r == *receiver && ^r == ^receiver
                           && R::invalid_sequence.postcondition((r,), ()),
    AddOutcome::More    => ^receiver == *receiver,
})]
```

**Natural-contract check against the implementation.** Reading `types.rs`, the
utf8parse transitions match Table 3-7 exactly. The second-byte ranges `E0: A0..BF`,
`ED: 80..9F`, `F0: 90..BF` and `F4: 80..8F` are enforced. `C0`, `C1` and `F5..FF` are
rejected, so neither surrogates nor overlong forms are accepted. The masks
`0x1F/0x0F/0x07/0x3F` and the shifts reproduce `decode`. No violation of `U8P-STEP` is
suspected. The only deviation from the Unicode conversion practice is byte consumption
in the `Bad` case (`InvalidSequence` moves to `Ground` without reprocessing). This is
covered by `U8-ADD-RESTART` and finding 004.

### 3.3 `U8-ADD` — `<Utf8Parser as CharAccumulator>::add`

```rust
fn add(&mut self, byte: u8) -> Option<char>
```

`Utf8Parser@ := self.utf8_parser@`. The type invariant is `U8P-INV` of the field.

- Precondition: the type invariant (`proper_prefix(self@)`).
- Postcondition:

```rust
#[ensures((^self)@ == u8_next(self@, byte))]
#[ensures(match u8_outcome(self@, byte) {
    AddOutcome::Done(n) => exists<c: char> result == Some(c) && c@ == n,
    AddOutcome::More    => result == None,
    AddOutcome::Bad     => exists<c: char> result == Some(c) && c@ == 0xFFFD,
})]
```

In prose:
- `None` exactly while `self@ ++ [byte]` is a nonempty proper prefix of a well-formed
  sequence. The byte is then kept.
- `Some(c)` with `c@ = decode(...)` when the byte completes a well-formed sequence.
  Pending is then empty.
- `Some(U+FFFD)` when the byte cannot extend the pending prefix. Pending is then empty
  and the byte is consumed (section 2.3).
- From the empty state, the outcomes follow the table in section 2.3.
- Panic: none.
- Termination: as `U8P-STEP`.

The proof goes through `U8P-STEP` with `R = VtUtf8Receiver`. `VtUtf8Receiver::codepoint`
and `invalid_sequence` need annotation-only postconditions. They write `Some(c)`,
respectively `Some('\u{FFFD}')`, through the inner `&mut Option<char>` and preserve its
prophecy. The literal `'�'` in the release source is U+FFFD.

**`U8-ADD-RESTART` (natural strengthening; suspected violation, part of 004/V7).** Within
the one-`char` API, Unicode's requirement *can* be met when the interrupting byte is a
lead byte. Report U+FFFD and keep the byte as the start of a new sequence.

```rust
#[ensures(self@.len() > 0 && u8_outcome(self@, byte) == AddOutcome::Bad && is_lead(byte@)
          ==> (^self)@ == seq![byte])]
```

The release violates this. With pending `[C2]`, `add(C3)` leaves `[]`. The stream
`C2 C3 A9` yields U+FFFD, U+FFFD instead of U+FFFD, `é`, which is a regression input of
finding 004. This contract is stated so that the gap is explicit. It is not a proof
target that is expected to close. It does not replace `U8-ADD`. For ASCII,
continuation and never-valid interrupters, no `add` contract can meet the Unicode
practice (section 2.3).

### 3.4 Derives

| Id | Item | Contract |
|---|---|---|
| `U8P-DEFAULT` | `utf8parse::Parser::default()` | `result.state == Ground && result.point@ == 0`, hence `result@ == Seq::empty()` and `U8P-INV(result)`. Panic-free, terminating. |
| `U8P-CLONE` | `utf8parse::Parser::clone(&self)` | `result == *self` (exact copy, both fields). |
| `U8P-EQ` | `utf8parse::Parser::eq(&self, rhs)` | `result == (self@ == rhs@)`. `DeepModelTy = Seq<u8>` (the pending view). The derived field-wise body refines this through `L-ENC-INJ`. |
| `U8-DEFAULT` | `Utf8Parser::default()` | `result@ == Seq::empty()` (field satisfies `U8P-DEFAULT`). |
| `U8-CLONE` | `Utf8Parser::clone(&self)` | `result == *self`. |
| `U8-EQ` | `Utf8Parser::eq(&self, rhs)` | `result == (self@ == rhs@)`. |

The models are injective on reachable values. So model equality equals field equality,
and `U8P-EQ` has none of the stale-storage problems of V3/V4. `Eq` is a marker.
`types::State` needs `DeepModel` and the variant-equality `PartialEq` contract. That is
an auxiliary obligation of `U8P-EQ`.

## 4. State table

### 4.1 `specTransition`

Same definition as the adapted Aeneas profile. It is written from the
`generate_state_changes!` input in `src/state/codegen.rs`, not from `table.rs`.

```rust
#[logic(open)] fn spec_transition(s: State, b: u8) -> (State, Action) {
    match row(State::Anywhere, b@) {
        Some(e) => e,
        None => match row(s, b@) { Some(e) => e, None => (State::Anywhere, Action::Nop) },
    }
}
```

`row(s, b)` returns the entry of the macro line of `s` whose byte range contains `b`. The
lines of each state are pairwise disjoint, so first-match and the macro's last-wins order
agree. Disjointness is part of the review of this transcription. `Utf8` has no row. The
function is total over all 16 states and 256 bytes. A returned `Anywhere` means "run the
action, keep the current state".

Normative transcription of the macro (`X` = Execute, `I` = Ignore, `C` = Collect,
`P` = Param; `A` = `Anywhere`):

| State | Byte ranges → (next, action) |
|---|---|
| `Anywhere` | `18`,`1a` → (Ground, Execute); `1b` → (Escape, Nop) |
| `Ground` | `00-17`,`19`,`1c-1f` → (A, X); `20-7f` → (A, Print); `80-8f`,`91-9a`,`9c` → (A, X); `c2-df`,`e0-ef`,`f0-f4` → (Utf8, BeginUtf8) |
| `Escape` | `00-17`,`19`,`1c-1f` → (A, X); `7f` → (A, I); `20-2f` → (EscapeIntermediate, C); `30-4f`,`51-57`,`59`,`5a`,`5c`,`60-7e` → (Ground, EscDispatch); `5b` → (CsiEntry, Nop); `5d` → (OscString, Nop); `50` → (DcsEntry, Nop); `58`,`5e`,`5f` → (SosPmApcString, Nop) |
| `EscapeIntermediate` | `00-17`,`19`,`1c-1f` → (A, X); `20-2f` → (A, C); `7f` → (A, I); `30-7e` → (Ground, EscDispatch) |
| `CsiEntry` | `00-17`,`19`,`1c-1f` → (A, X); `7f` → (A, I); `20-2f` → (CsiIntermediate, C); `30-39`,`3a-3b` → (CsiParam, P); `3c-3f` → (CsiParam, C); `40-7e` → (Ground, CsiDispatch) |
| `CsiIgnore` | `00-17`,`19`,`1c-1f` → (A, X); `20-3f` → (A, I); `7f` → (A, I); `40-7e` → (Ground, Nop) |
| `CsiParam` | `00-17`,`19`,`1c-1f` → (A, X); `30-39`,`3a-3b` → (A, P); `7f` → (A, I); `3c-3f` → (CsiIgnore, Nop); `20-2f` → (CsiIntermediate, C); `40-7e` → (Ground, CsiDispatch) |
| `CsiIntermediate` | `00-17`,`19`,`1c-1f` → (A, X); `20-2f` → (A, C); `7f` → (A, I); `30-3f` → (CsiIgnore, Nop); `40-7e` → (Ground, CsiDispatch) |
| `DcsEntry` | `00-17`,`19`,`1c-1f` → (A, I); `7f` → (A, I); `20-2f` → (DcsIntermediate, C); `30-39`,`3a-3b` → (DcsParam, P); `3c-3f` → (DcsParam, C); `40-7e` → (DcsPassthrough, Nop) |
| `DcsIntermediate` | `00-17`,`19`,`1c-1f` → (A, I); `20-2f` → (A, C); `7f` → (A, I); `30-3f` → (DcsIgnore, Nop); `40-7e` → (DcsPassthrough, Nop) |
| `DcsIgnore` | `00-17`,`19`,`1c-1f` → (A, I); `20-7f` → (A, I); `9c` → (Ground, Nop) |
| `DcsParam` | `00-17`,`19`,`1c-1f` → (A, I); `30-39`,`3a-3b` → (A, P); `7f` → (A, I); `3c-3f` → (DcsIgnore, Nop); `20-2f` → (DcsIntermediate, C); `40-7e` → (DcsPassthrough, Nop) |
| `DcsPassthrough` | `00-17`,`19`,`1c-1f`,`20-7e` → (A, Put); `7f` → (A, I); `9c` → (Ground, Nop) |
| `SosPmApcString` | `00-17`,`19`,`1c-1f`,`20-7f` → (A, I); `9c` → (Ground, Nop) |
| `OscString` | `00-06` → (A, I); `07` → (Ground, Nop); `08-17`,`19`,`1c-1f` → (A, I); `20-ff` → (A, OscPut) |
| `Utf8` | (none) |

`state_of_nat`/`action_of_nat` give the documented discriminants (`Anywhere = 0` …
`Utf8 = 15`; `Nop = 0` … `BeginUtf8 = 15`).

Derived table facts used by `ADV-*` (consequences of the definition, to be proved as
lemmas):
- `T1`: `spec_transition(s, b).1 == Param ==> 0x30 <= b@ <= 0x3B` (no underflow in
  `byte - b'0'`).
- `T2`: `spec_transition(s, b).1 == BeginUtf8 ==> s == Ground && is_lead(b@)` when
  `s != Anywhere`.
- `T3`: `spec_transition(s, b).0 == Utf8 <==> spec_transition(s, b).1 == BeginUtf8`.

### 4.2 `SC` — `state::state_change`

```rust
pub const fn state_change(state: State, byte: u8) -> (State, Action)
```

- Precondition: none. All 16 states, including `Anywhere` and `Utf8`, and all 256 bytes.
- Postcondition: `result == spec_transition(state, byte)`.
- Panic: none (table indices are `< 16` and `< 256`; `unpack` is total).
- Termination: `#[check(terminates)]`. The function is loop-free.

Helpers (internal, needed for the proof; no weaker public statement is implied):
- `SC-LOOKUP` `state_change_(s, b)`: `result == STATE_CHANGES[disc(s)][b@]`, where
  `disc(s)` is the discriminant.
- `UNPACK` `unpack(delta)`: no precondition.
  `result == (state_of_nat(delta@ % 16), action_of_nat(delta@ / 16))`. Both nibbles are
  always `< 16`, so the `transmute` validity precondition (section 6, M1) is discharged
  by the bit arithmetic.
- Table agreement: `forall s < 16, b < 256`, `unpack(STATE_CHANGES[s][b])` equals the
  macro row of `state_of_nat(s)` at `b`, with `(Anywhere, Nop)` for a gap. And
  `STATE_CHANGES[0][b] == 0` exactly when `row(Anywhere, b) == None`. This must be a
  checked statement over the actual constant. A trusted or asserted table agreement
  leaves `SC` open.

## 5. Parser

### 5.1 Parser invariant (Pearlite)

`Params` model. `params_groups(p)` decodes groups from index 0 by the counts in
`subparams`, stopping at `len`. `params_inv(p)` is `ParamsOpen` from the Aeneas default
profile:

```rust
#[logic] fn params_wf_from(p: Params, i: Int) -> bool   // variant: p.len@ - i
{ i == p.len@ || (i < p.len@ && 1 <= p.subparams[i]@ && i + p.subparams[i]@ <= p.len@
                  && params_wf_from(p, i + p.subparams[i]@)) }
#[logic] fn params_groups_from(p: Params, i: Int) -> Seq<Seq<u16>>
{ if i >= p.len@ || p.subparams[i]@ < 1 { Seq::empty() }
  else { seq![p.params@.subsequence(i, i + p.subparams[i]@)]
         .concat(params_groups_from(p, i + p.subparams[i]@)) } }
#[logic(open)] fn params_inv(p: Params) -> bool {
    p.len@ <= 32 && p.current_subparams@ <= p.len@ && params_wf_from(p, 0)
    && (p.current_subparams@ == 0
        || (params_groups(p).len() > 0
            && params_groups(p)[params_groups(p).len() - 1].len() == p.current_subparams@))
}
```

Slots beyond `len`, and count slots at subparameter positions, are unconstrained (stale).

Parser invariant (`PINV`), required on every reachable `Parser<C>`:

```rust
#[logic(open)] fn parser_inv<C>(p: Parser<C>) -> bool { pearlite! {
    p.state != State::Anywhere
    && p.intermediate_idx@ <= 2
    && params_inv(p.params)
    && p.osc_num_params@ <= 16
    && forall<i> 0 <= i && i < p.osc_num_params@ ==>
           p.osc_params[i].0@ <= p.osc_params[i].1@
        && p.osc_params[i].1@ <= p.osc_raw@.len()
        && (i == 0 ==> p.osc_params[i].0@ == 0)
        && (i > 0  ==> p.osc_params[i].0@ == p.osc_params[i - 1].1@)
} }
```

The OSC clause is stronger than "monotone within `osc_raw`". The ranges are contiguous
from offset 0. This is what the code maintains, and the model in 5.2 needs it (`osc_raw`
= fields followed by the current field; `;` separators are not stored).

Coupling invariant for `C = Utf8Parser` (`PINV-U8`):
`parser_inv(p) && (p.state == State::Utf8 <==> p.utf8_parser@ != Seq::empty())`.
The parser enters `Utf8` only through `BeginUtf8` on a lead byte from the empty
accumulator (T2, `U8-ADD` gives `More` and `[b]`). It leaves `Utf8` exactly when `add`
returns `Some`, which empties the accumulator.

### 5.2 Abstract model and step

The model is a function of the fields (`#[logic] fn model(self) -> PModel<C>`). It matches
the Aeneas `Model C` field for field:

| Field | Definition |
|---|---|
| `state` | `self.state` |
| `inter: Seq<u8>` | `self.intermediates@[..intermediate_idx]` |
| `ignoring` | `self.ignoring` |
| `groups: Seq<Seq<u16>>`, `open_len: Int` | `params_groups(self.params)`, `self.params.current_subparams@` |
| `param: Int` | `self.param@` |
| `osc_fields: Seq<Seq<u8>>` | `osc_raw@[osc_params[i].0 .. osc_params[i].1]` for `i < osc_num_params` |
| `osc_cur: Seq<u8>` | `osc_raw@[last_end ..]`, where `last_end` is 0 or `osc_params[n-1].1` |
| `acc: C` | `self.utf8_parser` |

`init_model(c0)`: `Ground`, everything empty, `ignoring = false`, `param = 0`,
`acc = c0`.

Performer events (logic-only enum; scalars as `Int`):
`Print(Int)`, `Execute(u8)`, `Put(u8)`, `Unhook`,
`Hook(Seq<Seq<u16>>, Seq<u8>, bool, u8)`, `CsiDispatch(Seq<Seq<u16>>, Seq<u8>, bool, u8)`,
`OscDispatch(Seq<Seq<u8>>, bool)`, `EscDispatch(Seq<u8>, bool, u8)`.

`spec_step(m, b, o) -> (Seq<Event>, PModel<C>)`, with `o: Option<char>` the accumulator
outcome and the accumulator value already replaced by the new one, is the Aeneas
`specPure`. Restated so that this file stands alone:

1. `m.state == Utf8`: `o == Some(c)` gives `[Print(c@)]` and state `Ground`. `o == None`
   gives `[]` and state `Utf8`. The `Anywhere` row is not consulted.
2. Otherwise `(next, act) = spec_transition(m.state, b)`.
   - `next == Anywhere`: only `act` runs and the state is unchanged.
   - Otherwise: exit action of `m.state`, then `act` (skipped if `Nop`), then entry action
     of `next`. The state becomes `next`. **Natural rule:** if `act == BeginUtf8` and
     `o == Some(_)`, the state becomes `Ground` (V6).
3. Exit: `DcsPassthrough` → `Unhook`. `OscString` → `OscEnd`.
   Entry: `Escape`/`CsiEntry`/`DcsEntry` → `Clear`. `DcsPassthrough` → `Hook`.
   `OscString` → `OscStart`.
4. Actions:

| Action | Events | Model change |
|---|---|---|
| `Nop`, `Ignore` | — | — |
| `Print` | `Print(b@)` | — |
| `Execute` / `Put` / `Unhook` | `Execute(b)` / `Put(b)` / `Unhook` | — |
| `Clear` | — | `inter = []`, `groups = []`, `open_len = 0`, `param = 0`, `ignoring = false` (OSC untouched) |
| `Collect` | — | `|inter| == 2` ? `ignoring = true` : `inter ++ [b]` |
| `Param` | — | `total(groups) == 32` ? `ignoring = true` : `;` → close(param), `param = 0`; `:` → extend(param), `param = 0`; digit `d` → `param = min(65535, 10·param + d)` |
| `Hook` / `CsiDispatch` | `Hook`/`CsiDispatch(groups', inter, ignoring', b)` | `total(groups) == 32` ? `ignoring = true` : close(param). `param` is not reset. |
| `EscDispatch` | `EscDispatch(inter, ignoring, b)` | — |
| `OscStart` | — | `osc_fields = []`, `osc_cur = []` |
| `OscPut` | — | `;`: `|osc_fields| < 16` ? `fields ++ [cur]`, `cur = []` : drop. Other: `cur ++ [b]` |
| `OscEnd` | `OscDispatch(fields', b == 0x07)` | `|osc_fields| < 16` ? `fields ++ [cur]`, `cur = []` : unchanged |
| `BeginUtf8` | `o == Some(c)` ? `[Print(c@)]` : `[]` | `acc` replaced |

Here `close(v)` appends `v` to the open group (or as a new group if `open_len == 0`) and
sets `open_len = 0`. `extend(v)` does the same but sets `open_len` to the new group
length. `total(gs)` is the number of stored values. `groups'`/`ignoring'`/`fields'` are
the values after the model change.

`needs_add(m, b) := m.state == Utf8 || spec_transition(m.state, b).1 == BeginUtf8`.

Accumulator relation, via the callee's own postcondition:

```rust
#[logic] fn add_post<C: CharAccumulator>(a: C, b: u8, o: Option<char>, a2: C) -> bool
{ exists<r: &mut C> *r == a && ^r == a2 && C::add.postcondition((r, b), o) }
#[logic] fn acc_step<C>(m: PModel<C>, b: u8, o: Option<char>, a2: C) -> bool
{ if needs_add(m, b) { add_post(m.acc, b, o, a2) } else { o == None && a2 == m.acc } }
```

Performer chain, via each performer method's own postcondition:

```rust
#[logic] fn call_post<P: Perform>(p0: P, e: Event, p1: P) -> bool {
  match e {
    Print(n)  => exists<c: char, r: &mut P> c@ == n && *r == p0 && ^r == p1
                 && P::print.postcondition((r, c), ()),
    Hook(gs, is, ig, a) => exists<r: &mut P, ps: &Params, s: &[u8]>
                 *r == p0 && ^r == p1 && params_inv(*ps) && params_groups(*ps) == gs
                 && s@ == is && P::hook.postcondition((r, ps, s, ig, a), ()),
    OscDispatch(fs, bt) => exists<r: &mut P, s: &[&[u8]]> *r == p0 && ^r == p1
                 && s@.len() == fs.len() && (forall<i> 0 <= i && i < fs.len() ==> s[i]@ == fs[i])
                 && P::osc_dispatch.postcondition((r, s, bt), ()),
    ... // Execute, Put, Unhook, CsiDispatch, EscDispatch analogous
  }
}
#[logic] fn perform_chain<P: Perform>(p0: P, es: Seq<Event>, pn: P) -> bool  // variant es.len()
{ if es.len() == 0 { p0 == pn }
  else { exists<p1: P> call_post(p0, es[0], p1) && perform_chain(p1, es.tail(), pn) } }
```

### 5.3 `ADV-*` — `Parser::advance`

```rust
pub fn advance<P: Perform>(&mut self, performer: &mut P, byte: u8)
```

Creusot verifies the generic body once, against the trait contracts of `Perform` and
`CharAccumulator`, neither of which has a release contract. Four contract shapes were
considered. Their strength relative to the Aeneas step theorem (`StepRealizes` with
`specPure`) is stated for each.

| Shape | Statement | Establishes | Does not establish |
|---|---|---|---|
| **A** invariant + state | `requires parser_inv(*self)`; `ensures parser_inv(^self)`; `exists o a2. acc_step(...) && (^self).model() == spec_step(model, byte, o).1` | Parser-internal no-panic (indices, `byte - b'0'`, `+= 1`, slicing), invariant preservation, exact next abstract state | Anything about callback order or arguments. Strictly weaker than Aeneas. |
| **B** callee-postcondition chain (**recommended**) | Shape A plus `perform_chain(*performer, spec_step(...).0, ^performer)` | Exact order and arguments of performer calls, relative to each implementation's own postcondition. With a recording performer (shape C) this is the exact event list, the same content as Aeneas `StepRealizes` for callbacks that return. No change to the `Perform` or `CharAccumulator` traits. | Failing or diverging callbacks (Aeneas propagates them; Creusot assumes each callee returns per its contract). Termination (6, M9). A performer with a weak contract learns nothing; that is inherent. The order of accumulator vs. performer effects (they are disjoint borrows, so it is unobservable in the model). |
| B′ trait-level ghost hooks | Add `#[logic] fn step(self, ev: Event, after: Self) -> bool` to `Perform` under `cfg(creusot)`, `ensures` on each method | Same as B | Risky. Release default bodies `{}` must satisfy `step(x, ev, x)` generically, which conflicts with a recorder. A fallback only if P-POST fails, and only after a probe of default-method checking. |
| C concrete recorder | A verification-only `Recorder { log: Snapshot<Seq<Event>> }` whose methods ensure `(^self).log == self.log.push_back(ev)`; corollary `(^r).log == r.log.concat(spec_step(...).0)` | Non-vacuity of B (the chain is satisfiable and pins the list). Basis for sequence corollaries. | Nothing on its own for other performers. It is not a substitute for B. It needs B, because the generic body is verified once. |

Recommended target: **shape B**, stated in three variants.

- **`ADV-NAT` (natural contract, generic `C`)**: shape B with the natural rule of
  5.2(2). Expected *not* provable for arbitrary `C`: suspected violation V6, finding 005.
  It is the counterpart of `Parser_advance_spec`.
- **`ADV-NLC` (generic `C`, no lead completion)**: `ADV-NAT` plus the precondition

  ```rust
  #[requires(self.state != State::Utf8
             && spec_transition(self.state, byte).1 == Action::BeginUtf8
             ==> forall<o: Option<char>, a2: C> add_post(self.utf8_parser, byte, o, a2) ==> o == None)]
  ```

  This premise is about the accumulator's contract, not its run. It is the counterpart of
  `Parser_advance_spec_no_lead_completion`. Proving it does not establish `ADV-NAT`.
  This is the generic proof target.
- **`ADV-U8` (composition, `C = Utf8Parser`)**: a verification-only wrapper
  `advance_utf8<P>(p: &mut Parser<Utf8Parser>, perf: &mut P, b)` calling `p.advance`.
  - Precondition: `PINV-U8(*p)`.
  - Postcondition: `PINV-U8(^p)`, and the natural shape B statement with the
    deterministic outcome: `o` from `u8_outcome(p.utf8_parser@, b)` (`Done(n)` gives
    `Some(c)` with `c@ == n`, `Bad` gives `Some(U+FFFD)`, `More` gives `None`), and
    `a2@ == u8_next(...)` when `needs_add`.
  - The `ADV-NLC` premise follows from `PINV-U8`, T2 and `U8-ADD` (an empty accumulator
    plus a lead byte gives `More`). So the natural contract holds for the default
    configuration, consistent with finding 005 ("`Utf8Parser` never does").
  - `ADV-U8` sends every byte in `Utf8` to the accumulator. So it is consistent with the
    byte loss of finding 004, and it does not claim the Unicode stream behaviour.

Common to all variants:
- Precondition: `parser_inv(*self)` (or as a Creusot type invariant of `Parser<C>`).
  There is no resource premise. See M7 for how the Aeneas premise
  `osc_raw.len() < usize::MAX` maps to Creusot's `Vec::push` model.
- Panic: none in parser code under the preconditions. This relies on T1
  (`byte - b'0'`), `params.is_full()` guarding `push`/`extend` (`len < 32` and
  `current_subparams <= len`), `intermediate_idx < 2` on store, `osc_num_params < 16` on
  store, and the OSC slice bounds from `parser_inv`. Callback and accumulator panics are
  outside the model (they are callee obligations).
- Termination: not checkable with Creusot 0.14 `#[check(terminates)]`. Reasons: the `for`
  loop in `osc_dispatch`, and generic `Perform`/`CharAccumulator` calls that are not
  declared terminating. The release has no recursion. The only loop is bounded by
  `osc_num_params <= 16`. Report termination as an informal argument conditional on the
  callbacks terminating, not as a proof.

Optional end-to-end corollaries over shape C (counterparts of `Csi_sequence_spec` and
`Osc_sequence_spec`): a verification-only driver feeds a byte slice through
`advance_utf8` with a recorder. The contract: from any `PINV-U8` parser in `Ground`,
`ESC [ ps f` logs exactly `[CsiDispatch(csiParams(ps), [], false, f)]`, and
`ESC ] content t` logs exactly one `OscDispatch` of the first 16 `;`-fields with
`bt = (t == 0x07)`. These are optional. They do not replace `ADV-*`.

### 5.4 `NEW`, `DEFAULT-U8`, `DEFAULT-GEN`

```rust
impl<C: CharAccumulator> Parser<C> { pub fn new() -> Parser { Parser::default() } }
// derived: impl<C: Default> Default for Parser<C>
```

`is_initial(p: Parser<Utf8Parser>)` pins every field:
- `state == Ground`, `intermediates@ == [0, 0]`, `intermediate_idx@ == 0`;
- `params` has all-zero `subparams`/`params`, `current_subparams@ == 0` and `len@ == 0`;
- `param@ == 0`, `osc_raw@ == []`, every `osc_params[i] == (0, 0)` and
  `osc_num_params@ == 0`;
- `ignoring == false` and `utf8_parser@ == []`.

| Id | Contract |
|---|---|
| `NEW` | No precondition. `ensures is_initial(result)`, hence `PINV-U8(result)` and `result.model() == init_model(Utf8Parser with empty pending)`. Panic-free; target `#[check(terminates)]`. |
| `DEFAULT-U8` | `Parser::<Utf8Parser>::default()` has the same postcondition as `NEW`. |
| `DEFAULT-GEN` | `Parser::<C>::default()`: `ensures parser_inv(result) && exists<c0> C::default.postcondition((), c0) && result.utf8_parser == c0 && result.model() == init_model(c0)`, with the non-accumulator fields as in `is_initial`. |

`is_initial` determines the value up to the `Vec` view: capacity is not modelled. So
`NEW` and `DEFAULT-U8` together state "`new()` equals the default parser". This is the
Aeneas `Parser_default_spec` at `C = Utf8Parser`, which the Aeneas profiles excluded.

V8 / finding 006: `new` is declared in `impl<C> Parser<C>` but returns `Parser<Utf8Parser>`.
The natural contract "`Parser::<C>::new() == Parser::<C>::default()`" is a type error
for `C != Utf8Parser` and cannot be stated in Pearlite. `NEW` is independent of the
unused `C`. The API observation stays in the finding.

### 5.5 Suspected violations (cross-reference)

| Finding | Where it shows up in this profile |
|---|---|
| 003 (V5, `AsciiParser` panics) | Not a target. If `ADV-*` is instantiated at `C = AsciiParser`, its `add` (`unreachable!`) can only be given `requires false`. That does not refine the trait (the trait has no `requires`), and `ADV-NLC`'s caller cannot discharge it for lead bytes in `Ground`. The open refinement must be reported, not hidden. |
| 004 (V7, interrupting byte lost) | `U8-ADD` states the consuming behaviour exactly (section 2.3). `U8-ADD-RESTART` states the achievable part of the Unicode practice and is expected to fail. The stream requirement is not a per-step contract. |
| 005 (V6, `BeginUtf8` completion stays in `Utf8`) | `ADV-NAT` for generic `C`, expected unprovable. `ADV-NLC` isolates it. `ADV-U8` shows the default configuration is unaffected. |
| 006 (V8, `new` ignores `C`) | Section 5.4. No Pearlite statement. |
| new | None. utf8parse's transitions and arithmetic match Table 3-7 (section 3.2). |

## 6. Boundary models and tool capabilities

Each item below must be ledgered with its domain, target, and the properties it does not
guarantee. None may be applied to application logic. Items marked *probe* must be
checked with a minimal Creusot 0.14 probe before the contract that depends on them is
frozen.

| # | Boundary | Needed by | Required model / status |
|---|---|---|---|
| M1 | `core::mem::transmute::<u8, State>` and `::<u8, Action>` in `unpack` | `SC`, `UNPACK` | No `creusot-std` specification exists. Ledgered model for these two instantiations only: `requires src@ < 16` (a declared discriminant; any other value is undefined behaviour); `ensures result == state_of_nat(src@)` (resp. `action_of_nat`). Basis: Rust layout of `#[repr(u8)]` fieldless enums with explicit discriminants `0..=15` (Reference, type-layout, primitive representation). It does not cover other types, other values, or `const` evaluation. *Probe* whether a generic intrinsic can carry an instantiation-specific extern spec. If it cannot, `unpack` needs a disclosed adaptation (the Aeneas profile indexes `STATES`/`ACTIONS`). |
| M2 | `char::from_u32_unchecked` in utf8parse `SetByte1` | `U8P-STEP` | Not in `creusot-std`. Ledgered model: `requires is_scalar(i@)`; `ensures result@ == i@`; terminating, ghost-safe. Basis: the `core` safety contract. |
| M3 | `u8 as char` (utf8parse `EmitByte`; parser `Print`) | `U8P-STEP`, `ADV-*` | *Probe* native support. Required semantics: `result@ == b@` (U+0000..U+00FF). |
| M4 | `State as usize` (enum discriminant cast) in `state_change_` | `SC-LOOKUP` | *Probe*. Required: `result@ == disc(state)` in `0..16`. |
| M5 | `const STATE_CHANGES: [[u8; 256]; 16]` | `SC` | Tool capability, not a model. *Probe* that Creusot translates the constant's actual bytes. No trusted statement of its contents is allowed. |
| M6 | `osc_dispatch`: `MaybeUninit::uninit().assume_init()` on `[MaybeUninit<&[u8]>; 16]`, then the raw cast `*const [MaybeUninit<&[u8]>] as *const [&[u8]]` and `&*` | `ADV-*` (every `OscEnd`) | **Not expected to verify annotation-only.** The shipped model has `uninit()` with `result@ == None` and `assume_init` with `requires self@ != None`, so the release expression's goal is false under the model, although the code is sound in Rust. The slice reinterpretation is a language-level pointer cast, which no `extern_spec` can cover. Overriding the shipped model for one instantiation would amount to trusting application code. Expected route: a disclosed adaptation of `osc_dispatch` only, for example `[const { MaybeUninit::uninit() }; 16]` with `<[MaybeUninit<_>]>::assume_init_ref` (specified in `creusot-std`), or a safe array as in the Aeneas profile. It needs a native differential test and a correspondence-gap entry. `ADV-*` on such a body is not a release-body result for that helper. |
| M7 | `Vec<u8>`: `new`/`default`, `len`, `push`, `clear`, range index | `ADV-*`, `NEW` | Shipped models. `Vec::push` has no capacity precondition. Creusot documents that it may fail on OOM, and verification assumes it returns. This replaces the Aeneas premise `osc_raw.len() < usize::MAX`. Record the difference: neither profile models real allocation failure. |
| M8 | `u16::saturating_mul`, `saturating_add` | `ADV-*` | Shipped models. `min(65535, 10·param + d)` must follow from them. |
| M9 | Iterator chain `iter_mut().enumerate().take(n)` in `osc_dispatch`; generic trait calls | `ADV-*` | Shipped iterator models (unless M6 removes the loop). `#[check(terminates)]` is unavailable for loops and for undeclared trait methods in 0.14, so termination of `advance` is not a Creusot result. |
| M10 | Derived `Default`/`Clone`/`PartialEq` | `U8P-*`, `U8-*`, `NEW`, `DEFAULT-*` | `core` derives produce impls without contracts. Attaching contracts needs the `creusot-std` derives (`cfg_attr(creusot, derive(creusot_std::...))`) or annotated explicit impls. Their field-wise bodies differ syntactically from `core`'s expansion, for example `*self` for the `Copy` enum `utf8parse::types::State`. Disclose this as a correspondence note. In 0.14 the `PartialEq` trait specification requires a `DeepModel`. For `Parser<C>`/`Params` (out of scope), a field-wise `DeepModel` makes the derived `eq` refine trivially. That is *not* the abstract-equality contract, and V3/V4 stand. |
| M11 | `<P as Perform>::m.postcondition(..)` and `<C as CharAccumulator>::add.postcondition(..)` in generic code | `ADV-*`, `U8P-STEP` | Tool capability. *Probe* (P-POST) that, after a generic call `performer.print(c)`, Creusot provides `P::print.postcondition((r, c), ())`, and that it unfolds to the impl's `ensures` at a concrete instantiation, such as `VtUtf8Receiver` or the shape C recorder. If it does not, fall back to B′ for `Perform` and `Receiver` after a separate probe. |
| M12 | `VtUtf8Receiver(&mut Option<char>)`: nested mutable borrow | `U8-ADD` | Shipped borrow model. The receiver contracts must preserve the inner prophecy. |

The utf8parse annotated copy must be compared with the checksum-pinned 0.2.2 source.
Strip the enumerated annotations and compare the remaining bytes, before and after
proof.

## 7. Alignment with the Aeneas profiles

| Creusot | Aeneas | Relation |
|---|---|---|
| `SC` | `StateChange_spec` | Same `specTransition` and macro transcription. Creusot targets the release `transmute` body (M1); Aeneas targets an adapted copy. |
| `ADV-NAT` / `ADV-NLC` | `Parser_advance_spec` / `_no_lead_completion` | Same `specPure`. Creusot shape B covers only callbacks that return (no failure propagation). Termination is informal. |
| `ADV-U8` | none (generic `C` only) | New composition with `Utf8Parser`. Requires `PINV-U8`. |
| `parser_inv` | `Abs` | Same constraints. The Creusot OSC clause is stated on concrete offsets. The model is a function, not a relation. |
| `NEW`, `DEFAULT-*` | `Parser_default_spec` (and `new` excluded) | `DEFAULT-GEN` = `Parser_default_spec`. `NEW`/`DEFAULT-U8` additionally pin exact field values. |
| `U8-ADD`, `U8P-*`, `U8-*` | `Utf8Accumulator_spec` (unsatisfiable; change log item 2); `Utf8Parser` excluded | Per-byte, satisfiable. Consistent with the Aeneas per-step semantics (every `Utf8` byte goes to `add`, no reprocessing). |
| `U8-ADD-RESTART` | V7 (native only) | A Creusot statement of the API-achievable part of V7. |
| — | `Parser_eq_*`, `Params_*`, `AsciiParser_*`, `TryFrom` | Not re-specified (section 1). |

## 8. Design log

1. **Table 3-7 as the source.** The UTF-8 predicates are written from the Unicode table,
   not from `types.rs`. The comparison with utf8parse (section 3.2) is a review result.
   It does not define the contract. `L-TABLE-COMPLETE` checks the transcription itself.
2. **Consumption in `U8-ADD`.** The primary accumulator contract resets to the empty state
   and consumes the offending byte. For ASCII, continuation and never-valid
   interrupters, any one-`char` contract must lose information, so this is the only
   deterministic total choice that does not report a character the input does not
   contain. For lead interrupters a stronger contract is achievable. It is stated
   separately as `U8-ADD-RESTART`, a suspected violation, rather than folded in,
   because it is not part of what the task framed as the per-byte semantics. It is not
   dropped. The Unicode stream requirement remains a parser-level property (adapted
   change log item 2).
3. **Pending bytes as the model.** The view of `utf8parse::Parser` is the pending byte
   sequence, and the fields are tied to it by the round-trip invariant. Equality and the
   step contract are then stated without utf8parse's internal encoding. Injectivity
   (`L-ENC-INJ`) makes the model-level `PartialEq` contract true of the derived body.
4. **Callee postconditions instead of trait changes.** `advance` and `U8P-STEP` refer to
   `Trait::method.postcondition`. This leaves the public `Perform`, `CharAccumulator` and
   `Receiver` traits unchanged. Trait-level hooks (B′) were rejected as the primary
   design because the release default bodies `{}` would have to satisfy them
   generically.
5. **Three `advance` variants.** As in Aeneas, the natural contract is kept even though
   V6 makes it unprovable for generic `C`. The premise variant is a separate, labelled
   statement. `ADV-U8` adds the coupling invariant `PINV-U8`. This invariant is specific
   to `Utf8Parser` and is not imposed on generic `C`.
6. **Exact initial fields.** `NEW`/`DEFAULT-U8` pin every field rather than only the
   model. The derived body is deterministic, and the stronger statement is what makes
   "`new()` equals the default parser" expressible.
7. **Contiguous OSC ranges.** The invariant requires contiguity from offset 0, not just
   monotonicity, because the model reconstructs fields and the current field from
   `osc_raw`.
8. **No resource premise.** Creusot's `Vec::push` model has no capacity precondition. The
   Aeneas premise is replaced by a ledgered model assumption (M7), not by a contract
   premise.
9. **Termination.** `#[check(terminates)]` is targeted only where Creusot 0.14 can check
   it: `SC`, `NEW`, and the utf8 path if M2/M3 and the receiver declarations allow it.
   For `advance` it is reported as unavailable. It is not assumed.
10. **`osc_dispatch`.** Annotation-only verification of the release body is expected to
    be impossible under the shipped `MaybeUninit` model (M6). The specification does not
    allow a trusted wrapper around application code. The decision between a disclosed
    adaptation and leaving `ADV-*` open belongs to the primary.
