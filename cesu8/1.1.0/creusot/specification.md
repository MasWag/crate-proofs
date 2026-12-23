# Creusot public conversion contracts for cesu8 1.1.0

These are proof targets for the six public conversion and compatibility functions in the pinned release. The [version specification](../specification.md) defines the corresponding Aeneas targets. A Creusot result should name its actual input domain, postcondition, external models and source correspondence.

## Independent oracle

Let U(t) be the shortest ordinary UTF-8 encoding of a sequence of Unicode scalar values t. For variant v, let E(v,t) be the concatenation of the shortest one-, two- or three-byte encodings of the UTF-16 code units of t, with Java encoding the zero unit as C0 80. A supplementary scalar always produces a high surrogate followed by a low surrogate. Let C(v,t) mean that every scalar is at most U+FFFF and, for Java, every scalar is nonzero.

| Public release functions | Required observation |
| --- | --- |
| `is_valid_cesu8`, `is_valid_java_cesu8` | Return C(v,t) for every Rust string t, including the empty string. |
| `to_cesu8`, `to_java_cesu8` | Return exactly E(v,t) in order. For C(v,t), return a borrowed view of the input's complete bytes. Otherwise return an owned vector. |
| `from_cesu8`, `from_java_cesu8` | For every input b, if b = U(t), return Ok(Borrowed(t)) over the original range. Otherwise, if b = E(v,t), return Ok(Owned(t)). Return Err(Cesu8DecodingError) precisely when neither witness exists. |

Both decoder predicates apply to the **whole** input. Both decoders borrow F0 90 80 80, the UTF-8 of U+10000. Java borrows 00, decodes C0 80 to an owned NUL, and rejects 00 C0 80. These cases distinguish the release contract from strict CESU-8 validation and from decoding each token using either grammar independently. Canonical round trips require a checked connection between the encoder and decoder relations, including injectivity and the ownership test.

## Proof milestones and dependencies

1. Prove the two compatibility tests on the released byte iteration and character search, or identify the runtime changes to those bodies. The exact byte contract is the absence of F0 through F4 inclusive and, for Java, of 00. Obtain C(v,t) by connecting these byte predicates to the scalar model for the same Rust string. For literal NUL, scalar search must correspond to membership in the original input.
2. Verify the borrowed branches. For compatible input each encoder must return Borrowed with the complete input bytes. For every ordinary UTF-8 byte slice each decoder must return Ok(Borrowed) with matching contents. Inspect each public target's generated obligations and the actual validation model. A proof restricted to these domains covers only those branches. Record original range identity separately when the available model observes only value equality.
3. Verify the owned encoder. Every four-byte read must cover one supplementary scalar at valid string boundaries. Each write extends the accumulated bytes by its specified encoding. Check conversion of Rust scalars, slicing and unchecked operations at their use sites. For an input of n bytes, the output length is n plus two per supplementary scalar and, in Java, one per NUL.
4. Verify the fallback parser on arbitrary bytes. Success consumes the entire input, supplies a canonical witness and appends U(t) to the initial vector. Failure excludes every complete witness. The caller discards partial writes on failure. On success the wrapper must establish validity of the entire new buffer before unchecked String construction and preserve its contents in Owned.
5. Compose the complete postconditions and round trips. The adapted Lean byte-core theorems concern different functions. Using these in a claim about the release or a Creusot fork requires a checked bridge for both executable semantics and logical models.

For a total-success claim, supply termination arguments, representable data-object lengths and any successful allocation premises. On the 64-bit target the input bound makes the encoder's initial capacity expression safe. Its output can still exceed the maximum allocation length for representable inputs. Decoder output from an empty vector is at most as long as its input. Ordinary postconditions alone describe terminating calls. Pointer identity, allocator behavior and exact capacity each require observations beyond extensional byte equality and Cow variant.

## Review boundary

Trace `str::bytes`, iterator progress, `str::contains`, `str::from_utf8`, `str::as_bytes`, vector writes, string construction, and Cow observations through the selected library models wherever each appears in the verified paths. State which portions of the UTF-8 relation these models supply. Keep any application-owned parser, encoder and compatibility computation subject to proof. Record the source relation for every selected function against the archive in [source.lock.json](../source.lock.json). Native comparison, mathematical encoding agreement and executable equivalence each require their own evidence. Error formatting and diagnostic traits are outside the six public conversion contracts.

### UTF-8 model obligations for the scanner

The local Creusot standard model defines a string's byte view as the concatenation of `char::to_utf8` over its scalar sequence. Its opaque per-character encoding contract specifies lengths of one through four, the ASCII length test, and the value of an ASCII byte. The following two properties suffice to lift the exact byte scan to the public scalar contract. For each Rust scalar c, the ordinary UTF-8 bytes of c contain a value from F0 through F4 exactly when c exceeds U+FFFF, and contain 00 exactly when c equals U+0000. Either derive these from an independently specified ordinary UTF-8 representation or ledger them explicitly at the standard-library model boundary.

For byte sequences x and y, compatibility of their concatenation is equivalent to compatibility of both x and y. Splitting the quantified byte index at the length of x gives both implications. Apply this lemma to the scalar prefix and last scalar using the library's `Seq::snoc_flat_map` identity. Induction from the empty string then gives equivalence for complete strings. A separately checked proof of this lifting step makes it possible to state exactly which representation facts the scanner result depends on.

## Shared scalar token and fallback inversion

For a Rust scalar c of value n, define T(v,c) by these disjoint cases. In Java, U+0000 maps to C0 80. All other BMP scalars map to their ordinary UTF-8 bytes. For n above U+FFFF, let h = (n − 65536) div 1024 and l = (n − 65536) mod 1024. The six bytes, given here in decimal, are [237, 160 + h div 64, 128 + h mod 64, 237, 176 + l div 64, 128 + l mod 64]. This follows from the two UTF-16 units D800 + h and DC00 + l. E(v,t) is the ordered concatenation of T(v,c) for each c in t.

A first-token parser P takes the remaining bytes b and returns either failure or a positive consumed width w and a legal scalar c. Its complete contract has two directions.

* For every c and arbitrary suffix s, P(v,T(v,c) ++ s) succeeds with (length(T(v,c)),c). This ensures correct boundaries in the presence of further input.
* Every success P(v,b) = (w,c) satisfies 0 < w ≤ length(b) and b[0..w] = T(v,c). Therefore a failure excludes every complete token prefix. The latter inference uses the first direction.

For a whole-input parser D, empty input succeeds with the empty scalar sequence. A successful token step followed by a successful suffix yields the first scalar followed by that suffix's decoded scalars. Token or suffix failure rejects the whole input. Induction on the source scalars and on the remaining byte length gives D(v,E(v,t)) = Some(t) and D(v,b) = Some(t) implies E(v,t) = b. These two statements also give rejection exactly when no witness t exists. The runtime fallback must implement D on the entire remaining input. Its success exhausts the cursor and appends U(t) to the original output prefix. On failure callers discard the private partial state. The public decoder first checks ordinary UTF-8 on the entire input, then uses this fallback contract on failure.

Canonical round trips also need the ownership test. On compatible text, prove E(v,t) = U(t). On incompatible text E(v,t) contains a Java C0 80 token or a surrogate pair. A proof that no ordinary UTF-8 witness exists must respect scalar boundaries; ED alone is a valid ordinary UTF-8 lead byte. Its combination with A0 through BF as its second byte signals a surrogate. This distinction matters when using whole-input UTF-8 validation in the round-trip theorem.
