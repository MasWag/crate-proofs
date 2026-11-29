# Release correspondence and proof boundaries

The source lock preserves the crates.io 0.5.0 archive and its complete file
inventory. The derived source is produced by an explicit profile patch. Neither
successful extraction nor agreement with tests proves that the complete derived
crate is equivalent to the release.

## Segmentation adaptation

The release splits text into alphanumeric runs, walks each run with a peekable
character-index iterator, and emits slices as its case-state machine discovers
boundaries. The derived implementation retains run splitting, Unicode case
predicates, UTF-8 byte offsets, case-mapping helpers and formatter callbacks. It
first records each run's byte offsets and scalar classifications, then calls
`scan_boundaries`, which repeatedly calls `next_boundary`.

The classification codes are 1 for lowercase, 2 for uppercase, and 0 for
uncased. The Lean specification defines boundaries from the preceding cased
scalar and the immediately following scalar. It separately characterizes the
complete ordered partition, including forward progress, bounds and absence of
omitted internal boundaries. The current results identify which actual generated
scanner bodies have been proved against that specification.

At an acronym boundary the release has already visited the uppercase scalar at
the beginning of the next word. The derived scanner visits it again with reset
history. That boundary is possible only when its immediate successor is
lowercase; the positional first-boundary specification accounts for resetting
history at a valid word start. This mathematical relationship is distinct from a
formal proof of the release's original iterator and formatter implementation.

## Unclosed bridges

The classified-input proof does not establish that Rust's Unicode predicates
supply the intended codes, that character indices correspond to valid UTF-8
slices, or that case expansion and formatter output implement the public
contracts. Native classification and differential checks are evidence for finite
inputs and pinned Rust Unicode tables only. They are reported separately.

The adaptation allocates vectors for classifications, byte offsets and spans.
It can classify the rest of a run before a formatter error, whereas the release
returns before doing that work. Thus any output/error-prefix correspondence
argument assumes successful allocation and treats character classification as
pure. It does not establish equality of allocation behavior, resource failures,
or timing. Tests of failing formatters check the observed write prefix and error
propagation, not every possible formatter implementation.

None of these correspondence arguments should be counted as a proof of an
unchanged public release API. The result ledger keeps generated-body theorems,
standard-library boundaries, source review and native observations separate.
