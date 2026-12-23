# ident_case 1.0.1 default-profile contracts (unchanged release bodies)

This profile translates the crates.io release bodies of three `RenameRule` trait
implementations without any source change. The contracts were written by the
specification designer, independently of the proofs, in the frozen
[adapted-profile specification](../adapted/specification.md#default-profile-release-bodies-unchanged)
(section "Default profile"), and are restated here unchanged.

| Id | Generated function | Contract |
|----|--------------------|----------|
| D1 | `RenameRule.Insts.CoreDefaultDefault.default` | `= ok RenameRule.None` |
| D2 | `RenameRule.Insts.CoreCmpPartialEqRenameRule.eq a b` | total for all `a b`: `∃ r, eq a b = ok r ∧ (r = true ↔ a = b)` |
| D3 | `RenameRule.Insts.CoreCloneClone.clone a` | `= ok a` for all `a` |

Target `aarch64-apple-darwin`, no features (the release declares none). No premise is
used. The string-processing methods `apply_to_variant`, `apply_to_field` and
`FromStr::from_str` do not translate to a closed model with unmodified tools (see
[api-inventory.md](api-inventory.md)); their contracts are proved for the byte-level
adaptation in the `adapted` profile. Excluded APIs and their reasons are listed in the
adapted specification and the API inventory.
