# adler32 1.2.0 verification

Use this version's managed scripts with its pinned native Rust, extraction Rust
and Lean. Do not activate the Creusot environment. The pristine crates.io
release is restored to `.work/source` and checked against `source.lock.json`.
The application source, Charon and Aeneas are unchanged.

Formal coverage targets the rolling checksum state, both buffer-update paths
and standard Default and Clone behavior, on aarch64-apple-darwin. Generic
reader I/O is a separate boundary. Record native checks and findings separately
from formal contracts. The role assignments are independent specification
design and review (Astra), proof and extraction implementation (Sol), prose
review and drafting (Terra), and primary review of contracts, evidence and
coverage. Do not publish or push without authorization.
