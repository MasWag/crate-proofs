# Creusot contracts (data-encoding 2.11.1)

These are the independent contracts of `../aeneas/profiles/default/specification.md` §5.5 for
the `alloc` items selected here, restated for the fork:

- **C-SPEC-NEW** `Specification::new()` terminates and returns empty `symbols`,
  `BitOrder::MostSignificantFirst`, `check_trailing_bits = true`, `padding = None`, empty
  `ignore`, `wrap = { width: 0, separator: "" }` and `translate = { from: "", to: "" }`
  (predicate `is_default`).
- **C-SPEC-DEFAULT** `Specification::default()` returns the same values.
- `BitOrder`'s derived `PartialEq::eq` returns `true` exactly for equal variants and `Clone`
  returns an equal value (derived traits; no specification contract, structural statements).

The fork also checks the existing Creusot-generated `Clone` contracts for `Translate`,
`Wrap`, `Specification`, `SpecificationError` and its private error enum. Each cloned field
satisfies its type's clone postcondition. This preserves string character sequences,
width, bit order, the trailing-bit flag, the error variant and any error byte. For padding,
the contract distinguishes `None` from `Some`. Creusot 0.14.0 gives `char::clone` a trivial
postcondition, leaving the character inside `Some` unspecified. The first three types also
generate trait refinement obligations. These structural checks add no guarantee about
allocation, string capacity or the release compiler's derive expansion.

Everything else in the crate is out of this workspace's scope; see
`../aeneas/profiles/default/api-inventory.md` for the per-method status and `results.md` for the
Creusot blockers of the unchanged release.
