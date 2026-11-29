# Creusot verification of cesu8 1.1.0

This is a separate verification workspace for the release identified by
`../source.lock.json`. Use the repository Creusot verification and composition
skills. Do not activate the Aeneas environment or modify the adjacent Aeneas
profiles, restored release source, or verifier installations.

The specification owner defines contracts; Sol implements proofs; the primary
reviews source correspondence, assumptions, generated obligations and evidence.
The specification lists intended targets, not completed results. Keep byte-level
properties, Unicode scalar properties, restricted input domains and complete
public API contracts distinct.

Record the actual installed compiler, selected creusot-std, Why3 libraries and
provers. The repository's historical macOS bootstrap instructions do not imply
that their installation exists on this machine. Keep failed baseline probes and
all runtime adaptations explicit. Standard-library models must be documented;
do not trust application algorithms. A fresh compile alone is not a proof.

Native differential tests are separate from formal verification and do not prove
all-input equivalence with the release. Preserve the decoder's observed whole-
input UTF-8 fast path in both the specification and native checks.
