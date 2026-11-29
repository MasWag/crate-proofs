# Creusot verification of heck 0.5.0

Use the repository Creusot verification and proof composition skills. This
workspace is independent of the adjacent Aeneas profile. The subject is the
release pinned by `../source.lock.json`; prepare proof inputs from checked
release bytes in a fresh neutral execution directory. Preserve the exact
release probes and identify runtime adaptations explicitly.

Use the unmodified Creusot 0.14.0 release compiler, matching nightly and released
model crates. Keep additional external standard-library contracts explicit.
Do not trust application algorithms. Astra owns independent specification, Sol
implements proofs, and the primary checks correspondence and evidence.

Keep the eight owned methods, eight formatter implementations, aliases and
core algorithms explicit in coverage. Treat rendered output, failure traces,
termination and memory behavior as distinct observations. Native differential
agreement does not establish all-input release equivalence.
