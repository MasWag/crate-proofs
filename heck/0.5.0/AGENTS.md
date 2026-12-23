# heck 0.5.0

Use the repository Aeneas/Lean verification skill and the managed profile's
version-local setup and verification scripts. Do not activate Creusot here.
Keep the registry archive and restored `.work/source` unchanged. Aeneas, Charon
and the Lean backend must remain unmodified; source refactoring belongs in an
explicit profile patch with a reproducible correspondence check.

Astra owns the independent specification. Sol owns Rust adaptations and proofs
of generated bodies. The primary reviews contracts, source correspondence,
commands, evidence, and coverage. Never edit generated Lean or introduce
application axioms, `sorry`, or native-decision assumptions.

The important core is word segmentation, followed by Unicode case mapping and
formatted output. Keep all eight conversion families and their aliases explicit
in the coverage ledger. A proof over classified scalar sequences does not verify
the Unicode classifier, UTF-8 offsets, formatting, allocation, or public APIs.
Record extraction blockers separately from remaining proof work.

Keep the original positional sigma policy and observed digit/case boundaries in
the specification. Native tests of the release and the derived implementation
provide finite correspondence evidence, not formal release equivalence. Record
findings with their confidence and known upstream context. Publication and
upstream contact require separate authorization for this crate.
