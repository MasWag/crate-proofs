# Contracts for the release classifiers

On the selected 64-bit target, for every Rust `char ch`, the unchanged executable body of each classifier must terminate, access only valid memory, and return whether the corresponding Unicode 18.0.0 property holds. There are no caller preconditions. Creusot's integer view `ch@` represents the scalar value. U+007F and U+0080 are on opposite sides of the ASCII branch. Unassigned code points and noncharacters remain in scope. Rust excludes surrogate values from `char`.

| Release function | Required postcondition |
| --- | --- |
| `is_xid_start(ch)` | `result == ucd_xid_start(ch@)` |
| `is_xid_continue(ch)` | `result == ucd_xid_continue(ch@)` |

Here `ucd_xid_start` and `ucd_xid_continue` denote membership in the union of the respective closed integer intervals from the official Unicode 18.0.0 file. Its SHA-256 is `09c928886a178fcafd93c29e4bd59073a058e5a100b716d425cb563ab50f68c9`. The [pinned interval lists](../reference/xid-ranges.json) contain 702 start intervals and 821 continue intervals. The independent [reference generator](../scripts/generate-unicode-spec.py) reads the Unicode file without consulting the release tables. [Official Unicode data](https://www.unicode.org/Public/18.0.0/ucd/DerivedCoreProperties.txt)

The [Pearlite module](src/ucd.rs) implements these two predicates directly on mathematical integers. Its [generator](scripts/generate-ucd.py) clips the property intervals to 512-code-point pages and writes inclusive bounds relative to each page start. Empty or full pages evaluate to a Boolean constant. The outer dispatch compares absolute code points and rejects inputs outside the Unicode codespace. Run the following in the Creusot workspace to reproduce the source from the hash-checked data.

```sh
python3 scripts/generate-ucd.py ../.work/unicode-reference/DerivedCoreProperties.txt --check
```

## Release execution and correspondence

For `n = ch@`, define the numeric lookup for a property using that property's actual ASCII mask, trie, fallback position and leaf base from the locked release:

1. If `n < 128`, use bit `n` of the corresponding 128-bit mask.
2. Otherwise set `q = n / 512`. Use byte `trie[q]` when `q < len(trie)`, and byte `trie[17]` otherwise. Division throughout is nonnegative integer division.
3. For the selected byte `v`, read `leaf[base + 32 * v + ((n / 8) % 64)]` and return bit `n % 8` of that byte, numbering from the least significant bit.

The release data give trie lengths 511 and 1793, leaf length 8064, and bases 0 and 3072 for start and continue, respectively. A certificate over the **actual** start and continue trie bytes can establish the respective bounds 161 and 154. These imply leaf offsets at most 5215 and 8063. The eagerly evaluated `unwrap_or` argument indexes slot 17 even when the primary lookup succeeds. In both branches the selected target must preserve the scalar during every cast used for the computation. Every arithmetic operation and shift must satisfy its actual Rust semantics.

| Boundary | Required evidence |
| --- | --- |
| Original bodies → numeric lookup | Creusot obligations for the release expressions under the original function signatures. Include char casts, ASCII detection, the mask and shifts, both trie access paths, and the call to unsafe `get_unchecked`. Verify executable-body identity after annotation erasure against each locked release body. |
| Numeric lookup → UCD | An independently checked equality for each property and every scalar, instantiated with the actual masks and bytes. The mathematical definition above also applies to numeric surrogates, although the public functions cannot receive them. |
| Reusing the existing Lean certificate | Match Creusot's concrete masks, effective lengths, trie bytes and leaf bytes to the grouped arrays used by the Lean theorem in index order. Match the two lookup definitions, including the fallback byte, precedence of division and modulus, ASCII masks and least-significant-bit convention. Record the input identities, theorem statements and residual cross-tool assumptions. |
| Public theorem | Record whether each link is checked within one logic, separately proved against an explicitly matched model, or still open. An unchecked assertion of table agreement inside Creusot leaves the corresponding public postcondition unproved. |

A Creusot-only certificate can partition the non-ASCII domain into 512-code-point blocks, then 64 bytes per block. For each byte compare the actual eight result bits against interval membership, using one constant check for each wholly included or excluded interval segment. Check the ASCII masks separately, then the zero fallback and the absence of UCD members in the suffix. Each reduction and its universal lifting lemma must have verified obligations. Alternatively the existing [Lean certificate](../aeneas/profiles/default/proofs/Proofs/TableCertificate.lean) already supplies this finite-data proof for its particular numeric model. A checksum agreement establishes artifact identity. The transfer of a theorem between the two model languages requires the semantic correspondence described above.

## Library and target assumptions

Creusot 0.14's shipped integer view of `char` uses `creusot.prelude.Char.to_int`. Its slice model specifies `get_unchecked` with `ix.in_bounds(self@)` as the precondition and `ix.has_value(self@, *result)` as the postcondition. The caller must establish the bounds and relate the returned byte to the release leaf. Determine from generated Coma whether `is_ascii`, `wrapping_shr` and the other library calls translate directly or need an external library specification. Record any external specification, target-width assumption and termination assumption used. Keep unresolved goals attached to their actual generated callers.

The [MSP430 finding](../verification/findings/UNICODE-IDENT-001.md) supplies a counterexample to the same unrestricted property on a 16-bit target. The 64-bit contracts above apply to the selected target. Native all-scalar results, solver-checked Creusot obligations and the independently checked Lean certificate are distinct forms of evidence.
