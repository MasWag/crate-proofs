# bit-set 0.11.1 public API inventory and coverage ledger

Every theorem is for `B = u32`. Where the body needs them, theorems assume a `LawfulU32` instance (T5) and `Valid` inputs (T1); each theorem's premises are in `theorems.json`. Theorem names are in `theorems.json` of the owning profile.

Status values: **proved (release body)** = Aeneas theorem on the unchanged
release bodies; **proved (annotated release copy)** = Creusot proof of the release
bodies with contracts added and the disclosed type-level/executable adaptations
of `creusot/correspondence.md`; **proved (adapted rewrite)** = Aeneas theorem on
the add-only rewrite `src/adapted.rs`, tied to the release only by a native
differential test; **open/blocked/not attempted** = no claim. Creusot results
are partial correctness (no termination obligation; relevant to the loops reached by
`make_empty`/`clear` and `insert`) and are listed with their run in
`creusot/results.md`; Aeneas results (total success) are in the two profiles'
`results.md`. All results are for `B = u32`. Refuted: none.

| Public item | Aeneas | Creusot | Strongest result (tool) |
| --- | --- | --- | --- |
| `BitSet::new()` (u32), `new_general()`, `Default::default` | proved (release body) | proved (annotated release copy) | proved (release body) |
| `BitSet::with_capacity(k)` (u32) | blocked: u32 `BitBlock` instance needs core u32 op models absent from the Aeneas library | proved (annotated release copy) | proved (annotated release copy), Creusot |
| `BitSet::with_capacity_general(k)` | proved (release body) | proved (annotated release copy) | proved (release body) |
| `BitSet::from_bit_vec(bv)` (u32), `from_bit_vec_general` | proved (release body) | proved (annotated release copy) | proved (release body) |
| `BitSet::from_bytes(b)` (u32) | blocked (u32 instance, as above) | proved with adapted byte reversal (A5, S5) under `8 * len <= usize::MAX` | proved with adapted helper, Creusot |
| `BitSet::from_bytes_general(b)` | proved (adapted rewrite) | proved with the same adaptation and bound | proved with adaptations in both tools |
| `BitSet::capacity()` | excluded: no `Vec` capacity in the Aeneas model | proved (annotated release copy) (`capacity ≥ nbits`) | proved (annotated release copy), Creusot |
| `BitSet::reserve_len`, `reserve_len_exact` | excluded (capacity) | proved (annotated release copy) (contents unchanged) | proved (annotated release copy), Creusot |
| `BitSet::into_bit_vec`, `get_ref`, `get_mut` | proved (release body) | proved (annotated release copy) | proved (release body) |
| `BitSet::shrink_to_fit()` | proved (adapted rewrite) | blocked: `take_while`/`count` have no creusot-std contract | proved (adapted rewrite), Aeneas |
| `BitSet::union_with`, `intersect_with`, `difference_with`, `symmetric_difference_with` | proved (adapted rewrite) (core `other_op`) | not attempted (`match_words` contract) | proved (adapted rewrite), Aeneas |
| `BitSet::count()`, `len()` (deprecated) | proved (adapted rewrite) | blocked: `Iterator::fold` has no contract | proved (adapted rewrite), Aeneas |
| `BitSet::is_empty()` | proved (adapted rewrite) | blocked: `Iterator::all` has no contract | proved (adapted rewrite), Aeneas |
| `BitSet::make_empty()`, `clear()` (deprecated) | proved (adapted rewrite) | proved (annotated release copy) | proved (annotated release copy), Creusot |
| `BitSet::reset()` | proved (adapted rewrite) | proved (annotated release copy) | proved (annotated release copy), Creusot |
| `BitSet::contains(v)` | proved (release body) | proved (annotated release copy) | proved (release body) |
| `BitSet::is_disjoint` | proved (adapted rewrite) | blocked: Creusot 0.14 ICE on `TwoBitPositions` fn-pointer field | proved (adapted rewrite), Aeneas |
| `BitSet::is_subset`, `is_superset` | proved (adapted rewrite) | blocked: `Iterator::all` | proved (adapted rewrite), Aeneas |
| `BitSet::insert(v)` | proved (adapted rewrite) (incl. panic at `usize::MAX`) | proved (annotated copy; adapted A2 in `grow`) for `v < usize::MAX` | proved for v < usize::MAX (Creusot, annotated copy) + panic case (Aeneas, adapted) |
| `BitSet::remove(v)` | release body blocked (library `Formatter` axiom via `BitVec::set`); proved (adapted rewrite) | proved (annotated release copy) | proved (annotated release copy), Creusot |
| `BitSet::truncate(e)` | proved (adapted rewrite) | proved (annotated release copy) (`Vec::truncate` std model S4) | proved (annotated release copy), Creusot |
| `BitSet::iter()`, `IntoIterator for &BitSet`; `union`, `intersection`, `difference`, `symmetric_difference` iterators | proved (adapted rewrite) | blocked (K1 fn-pointer ICE; K2 not attempted) | proved (adapted rewrite), Aeneas |
| `Iterator::next`/`size_hint`/`count` and `Clone` of the five iterator types | proved (adapted rewrite) (`size_hint` under P-SIZE) | blocked (K1/K2) | proved (adapted rewrite), Aeneas |
| other provided `Iterator` methods | excluded: std code, follows from `next` | excluded | excluded |
| `Clone::clone` | proved (release body) | proved (annotated release copy) | proved (release body) |
| `Clone::clone_from` | proved (adapted rewrite) | body and trait refinement proved with debug assertions disabled. Debug body proved for valid sources, debug refinement open (T1) | proved (adapted rewrite), Aeneas |
| `FromIterator<usize>`, `Extend<usize>` | proved (adapted rewrite) (slice form) | not attempted | proved (adapted rewrite), Aeneas |
| `PartialEq::eq`, `Ord::cmp`, `PartialOrd::partial_cmp` | proved (adapted rewrite) (+ order laws) | blocked: `Iterator::eq`/`cmp` contracts, DeepModel | proved (adapted rewrite), Aeneas |
| `BitBlock for u32` (trust premise T5) | assumed (`LawfulU32`; satisfiability proved) | impl proved; `count_ones`/`count_zeros` values rest on std models S1/S2 | Creusot: discharged except std `count_ones` model |
| `Debug`, `Display` | excluded: Formatter output outside the model | excluded | excluded |
| `Hash` | excluded: Hasher state outside the model | excluded | excluded |
| serde / borsh / miniserde derives | excluded: serialization frameworks (native tests only) | excluded | excluded |
| `BitBlock` re-export | excluded: dependency trait | excluded | excluded |

Core algorithms named in specification.md §4 and their status:

| Core algorithm | Status |
| --- | --- |
| `other_op` + `match_words` block loop (C11–C14) | proved (adapted), including the `debug_assert!` |
| `BlockIter::next` / `count` / `size_hint`, `TwoBitPositions` (C27–C29) | proved (adapted) |
| `is_subset` (C21) | proved (adapted) |
| `count` (C15) | proved (adapted) |
| `shrink_to_fit` (C10) | proved (adapted) |
| `insert` via `BitVec::grow`/`set` (C23) | proved (adapted, with adapted `grow` and `set`) |
| `contains` via `BitVec::get`/`Index` (C19) | proved (release) |

Aeneas counts: 11 release-body API theorems, mapped in `proofs.toml`; 49 adapted
theorems, not mapped; 0 refutations. The release-body `remove` theorem has a library
`Formatter` axiom among its transitive axioms and is not counted. The 4 findings are native observations; see
`verification/findings/`.

