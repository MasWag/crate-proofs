# HECK-002 — Lowercase sigma follows segment position

## Identity and classification

- Crate/version and component — heck 0.5.0 release implementation
- Kind and confidence — Unicode behavior boundary, reproduced at pinned inputs
- Resolution — release behavior recorded 2026-11-29
- Upstream — [#1](https://github.com/withoutboats/heck/issues/1) was closed as completed after the positional conversion was introduced. It requested final sigma immediately before a word boundary. It did not report the two context differences below. A subsequent fix revision was not checked.

## Pinned inputs and reproduction

The archive, source lock, profile, host and Rust revision are the same as in
[HECK-001](HECK-001.md). Repeat its commands with `final_sigma` in place of
`word_boundaries` in the last two commands. The
[reproducer](final_sigma.rs) has SHA-256
`77c21e3294514227476e6d16a7f4a8c939ad1f3653b9c29bff209794a5687d67`.
Exit status 0 confirms the observations. The reproducer was run once against
the freshly unpacked archive.

## Expected and observed behavior

Unicode's default lowercasing chooses final sigma using surrounding cased and
case-ignorable characters. For the single-word input `"Σ"`, Rust string
lowercasing returns `"σ"`. For `"AΣ1"`, it returns `"aς1"`. Heck's
`to_snake_case` returns `"ς"` and `"aσ1"`, respectively. On the control
`"AΣ"`, both produce `"aς"`. Heck's `"AΣ1".to_title_case()` also retains
ordinary sigma and produces `"Aσ1"`.
[Unicode special casing](https://www.unicode.org/Public/17.0.0/ucd/SpecialCasing.txt)

Heck's shared lowercase helper selects final sigma when `Σ` is the last
scalar in the slice passed to it. Capitalization lowercases the suffix through
the same helper. The reproducer compares specific native outputs. The API
scope follows from source inspection. Heck documents Unicode awareness and
does not specify Unicode default case conversion as its contract. The
difference matters when callers expect the same contextual mapping as Rust
string lowercasing.
