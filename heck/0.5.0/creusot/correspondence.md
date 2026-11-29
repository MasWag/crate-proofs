# Release correspondence for the Creusot adaptation

The source identity is [the version source lock](../source.lock.json). Source
preparation validates the full restored release inventory, copies it to a fresh
workspace, applies [the exact patch](source.patch), and adds the maintained
specification, standard-library adapter and scalar pipeline. The independent
Cargo workspace uses released Creusot 0.14.0 model packages. This is a runtime
adaptation, not merely annotated release code.

## What changes

Each of the eight concrete owned `str` methods replaces its original
`As…Case(self).to_string()` expression with `scalar_pipeline::convert` and the
corresponding family selector. The replacement is active in both native and
proof builds. It records every scalar, its classification and both case
expansions, determines positional word boundaries, assembles a vector of output
scalars and collects it into a string. Non-alphanumeric scalars are omitted;
only boundaries between emitted words introduce separators. Lower camel case
uses lowercase for its first word and capitalization thereafter.

The release discovers slices using split/peekable character-index iterators
and writes mapped pieces through a formatter. The adaptation instead works on
scalar coordinates throughout and never slices the original string by a byte
offset. Its backward classification lookup stops at the nearest cased scalar
or separator. The independent specification states cuts using positional
quantification, rather than assuming the runtime lookup's result. The proof
connects the algorithm's concrete output to that specification.

The original `Display` bodies, `transform`, `lowercase`, `uppercase` and
`capitalize` are preserved in the native source but excluded with
`cfg(not(creusot))` during proof. The native `Display` wrappers still use the
original formatting path. Generic aliases retain their original delegation
bodies; the separate Aeneas evidence establishes their exact delegation law.
Neither their mere presence nor trivial Creusot obligations add new full
conversion guarantees for arbitrary user trait implementations.

## What correspondence remains open

The positional specification preserves the intended digit/case boundaries and
heck's word-terminal sigma policy. Source review explains the correspondence
with the release state machine, including the acronym case that resets history
after visiting the first character of the next word. That reasoning is not a
checked all-input equivalence theorem for the original iterator implementation.
Equivalence of the complete scalar-output specification to the release's
formatter behavior also remains open.

The adaptation eagerly computes both case mappings even for discarded
separators and uses additional vectors and allocations. Allocation behavior,
resource failure and timing therefore need not agree with the release. The
owned contracts model successful allocation; they say nothing about arbitrary
formatting sinks. A failing-writer comparison exercises the unchanged native
Display path, and cannot establish a new formatter proof.

The [native comparison script](tests/compare-native.sh) builds both versions
with the proof compiler, compares all eight owned and Display families on the
retained corpus, and checks its input hashes before and after. This is finite
evidence. The [results](results.md) identify the actual checked run, corpus,
proof roots and remaining obligations separately.
