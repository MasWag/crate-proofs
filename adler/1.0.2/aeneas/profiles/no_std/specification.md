# Mathematical contract for adler 1.0.2

Specification design: Astra. Proof implementation and execution: Sol. The primary
agent independently reviews contracts, commands, evidence, and coverage claims.
This document states obligations; it does not certify their completion.

The source inspected is the crates.io `adler-1.0.2.crate` archive, specifically
`src/lib.rs` and `src/algo.rs`. The managed source lock supplies authoritative
hashes. Generated names below are schematic until matched to fresh extraction;
the quantifiers and postconditions are binding. Select the local `adler` crate,
not a similarly named sysroot dependency.

## Independent state and scalar model

An `Adler32` state contains two U16 halves `(a,b)`. Every pair of halves in
0 through 65535 is public because `from_checksum` accepts every U32. Encoding is
`65536*b+a`; decoding is `(c % 65536, c / 65536)`. Neither reduces modulo 65521.

```lean
def modulus : Nat := 65521
def normalize (s : Nat × Nat) : Nat × Nat :=
  (s.1 % modulus, s.2 % modulus)
def step (s : Nat × Nat) (byte : U8) : Nat × Nat :=
  let a := (s.1 + byte.val) % modulus
  (a, (s.2 + a) % modulus)
def run (s : Nat × Nat) (bytes : List U8) : Nat × Nat :=
  bytes.foldl step (normalize s)
def observe (s : Adler32) : Nat × Nat := (s.a.val, s.b.val)
def encode (s : Nat × Nat) : Nat := s.2 * 65536 + s.1
```

Pre-fold normalization is intentional: the release executes final reductions
even for empty input. Hence `run s [] = normalize s`. In particular a raw
`0xffffffff` seed has halves `(65535,65535)` and an empty update yields `(14,14)`,
checksum `0x000e000e`. An unchanged-state empty-update law requires already
normalized halves. The implementation comment about normalized state between
writes does not justify excluding arbitrary `from_checksum` seeds.

An independent closed form, for `n` bytes indexed from zero, is
`a=(a0+Σ(i<n) x[i]) % 65521` and
`b=(b0+n*a0+Σ(i<n) (n-i)*x[i]) % 65521`, including `n=0`.
The recursive model is the primary contract. Its equivalence to this closed
form is a mathematical fact, not a generated-body correctness theorem.

## Total-success API and core contracts

Use successful result equations, or total WP with a checked bridge to them.
An implication conditional on success is insufficient.

```lean
-- new_spec and default_spec, using actual generated declaration names
∃ out, Adler32.new = Result.ok out ∧ observe out = (1, 0)
∃ out, Adler32.default = Result.ok out ∧ observe out = (1, 0)

-- checksum_spec
∀ s : Adler32, ∃ out : U32,
  Adler32.checksum s = Result.ok out ∧ out.val = encode (observe s)

-- from_checksum_spec
∀ c : U32, ∃ out : Adler32,
  Adler32.from_checksum c = Result.ok out ∧
  observe out = (c.val % 65536, c.val / 65536)

-- checksum_from_checksum
∀ c : U32,
  (do let s ← Adler32.from_checksum c
      Adler32.checksum s) = Result.ok c

-- from_checksum_checksum
∀ s : Adler32,
  (do let c ← Adler32.checksum s
      Adler32.from_checksum c) = Result.ok s

-- compute_spec: mandatory optimized core obligation
∀ (s : Adler32) (bytes : Slice U8), ∃ out : Adler32,
  algo.Adler32.compute s bytes = Result.ok out ∧
  observe out = run (observe s) bytes.val

-- write_slice_spec
∀ (s : Adler32) (bytes : Slice U8), ∃ out : Adler32,
  Adler32.write_slice s bytes = Result.ok out ∧
  observe out = run (observe s) bytes.val

-- adler32_slice_spec
∀ bytes : Slice U8, ∃ out : U32,
  adler32_slice bytes = Result.ok out ∧
  out.val = encode (run (1, 0) bytes.val)
```

No normalized-seed hypothesis, successful-execution assumption, or input-length
limit beyond slice representability is permitted. `compute_spec` must prove the
actual optimized four-lane body and helper calls, including machine arithmetic,
index safety, and termination in the extracted model. Constructors, codecs,
private helper proofs, and specification-only lemmas do not close this obligation.
`write_slice_spec` must compose the checked core theorem.

The implemented scope also includes the actual `Default::default`,
`Hasher::write`, and `Hasher::finish` wrappers. Their exact contract extension is:

```lean
Adler32.Insts.CoreDefaultDefault.default =
  Result.ok { a := 1#u16, b := 0#u16 }

∀ (s : Adler32) (bytes : Slice U8), ∃ out : Adler32,
  Adler32.Insts.CoreHashHasher.write s bytes = Result.ok out ∧
  observe out = run (observe s) bytes.val

∀ s : Adler32, ∃ out : U64,
  Adler32.Insts.CoreHashHasher.finish s = Result.ok out ∧
  out.val = encode (observe s)
```

This specifies exact forwarding and zero extension for these two `Hasher`
methods. It does not establish inherited methods, arbitrary `Hash` clients,
cross-platform serialization, or general `Hasher` laws. Audit and execution
status remain recorded separately from this contract document.

The mathematical prerequisites include normalization idempotence, normalized
output, and `run s (xs ++ ys) = run (run s xs) ys` for all natural seed pairs and
lists. Actual API composition and checksum resumption must satisfy:

```lean
-- write_slice_append_spec
∀ (s : Adler32) (xs ys whole : Slice U8),
  whole.val = xs.val ++ ys.val →
  ∃ out : Adler32,
    Adler32.write_slice s whole = Result.ok out ∧
    (do let mid ← Adler32.write_slice s xs
        Adler32.write_slice mid ys) = Result.ok out

-- write_slice_resume_spec
∀ (s : Adler32) (xs ys whole : Slice U8),
  whole.val = xs.val ++ ys.val →
  ∃ out : Adler32,
    Adler32.write_slice s whole = Result.ok out ∧
    (do let mid ← Adler32.write_slice s xs
        let c ← Adler32.checksum mid
        let restored ← Adler32.from_checksum c
        Adler32.write_slice restored ys) = Result.ok out
```

`whole` explicitly records concatenation representability, which does not follow
from representability of the parts separately. Empty parts are included. Equality
of two possibly failing results is weaker and cannot replace these contracts.

## Four-lane correspondence and machine bounds

The inspected release processes groups of four bytes in chunks of 22208 bytes
(5552 groups), then a shorter group chunk, then zero to three serial bytes.
Machine scalar `a` remains the original raw `a0` until combination. For each
lane `j`, groups update `A[j] += x[t,j]` then `B[j] += A[j]`. Lane residues persist
across chunks; a model that restarts them from zero at each chunk is incorrect.

With `p=65521`, after `m` groups maintain congruences
`A[j] ≡ Σ(t<m) x[t,j]`, `B[j] ≡ Σ(t<m) (m-t)*x[t,j]`, and scalar seed
contribution `C ≡ b0+4*m*a0`, all modulo `p`.
An equivalent local invariant, using reference state `(ra,rb)`, lane sums
`AΣ,BΣ`, and `W=A[1]+2*A[2]+3*A[3]`, is
`ra ≡ a0+AΣ` and `rb+W ≡ C+4*BΣ` modulo `p`.
Initialize the reference with `normalize(a0,b0)` even if no group is processed.
Within inner loops `C` can be a ghost expression; the actual scalar accumulator
adds its seed contribution at the chunk boundary.

Four scalar steps give `ra'=ra+x0+x1+x2+x3` and
`rb'=rb+4*ra+4*x0+3*x1+2*x2+x3`, modulo `p`.
Lane reductions preserve the invariant. The implemented final lane correction
is `4*B[j]+j*(p-A[j])`, with safe subtraction since reduced `A[j]<p`.
The identity `Σ(j<4) j*(p-A[j])+W=6*p` connects the nonnegative expression to
the scalar invariant. Do not use truncated natural subtraction to model a
possibly negative weighted sum.

Within a chunk of `n≤5552` groups, previously reduced lanes satisfy:

- `A[j] ≤ 65520+255*n ≤ 1481280`;
- `B[j] ≤ 65520+65520*n+255*n*(n+1)/2 ≤ 4294690200 < 2^32`.

The first chunk starts with zero lanes, a stronger condition. The scalar seed
contribution allows arbitrary public halves:
`65535+22208*65535=1455466815 < 2^32`.
After combination, conservative bounds are `a≤327615`, `b≤1506966`; the final
serial tail gives `a≤328380`, `b≤2491341`. Final reduction puts both components
below `p`, making U16 casts exact. These numerical inequalities must become
checked proof obligations, including every intermediate machine operation.

## Release-specific iterator and source boundaries

Unlike an indexed helper, this release's `U32X4::add_assign` uses
`self.0.iter_mut().zip(other.0.iter())`. Its proof must establish exactly four
ordered paired updates and preservation of writes. Equal iterator lengths alone
are insufficient. The helper contract is exact lane addition under private
bounds `self[j]+other[j]≤U32.max`. Multiplication likewise has private bounds;
remainder requires a nonzero divisor. Public update proofs discharge all these
premises internally.

The initial split, `chunks_exact`, its remainder, and serial iterators require
ordered partition, fixed chunk lengths, shorter remainder, and exact iteration
observations. Checked lemmas over concrete Aeneas models still inherit the
Rust/library-model trust boundary. Unsupported zip or mutable-iterator extraction
is a blocker to investigate, not grounds for an axiom or weakened contract.

Any permitted Rust adaptation must preserve pinned release bytes separately,
record the exact changes, and establish release correspondence separately from
functional equivalence to this scalar specification. Do not modify Aeneas,
hand-edit generated Lean, or substitute the reference fold for the optimized
algorithm. Transparent proof fragments require checked equality to generated
bodies.

## Scope and audit

The intended initial selection is the default-feature native target recorded in
the managed profile. Constructors, codec, optimized update, slice entry point,
and split/resumption laws are separate obligations. Generic `BufRead` IO and
errors, `Hasher` laws, derived traits, no_std formal coverage, and other platforms
are excluded unless independently specified and proved. Native tests are separate
evidence, never a replacement for formal goals.

Transitively permitted axioms are only `propext`, `Classical.choice`, and
`Quot.sound`; no `sorryAx`, custom application axioms, or native-decision axioms.
Charon/Aeneas translation and selected library models remain trusted boundaries.
Results and audited theorem inventories state what is actually closed, including
any open core algorithm and release-correspondence work. Local verification does
not authorize or imply publication.

## Requested scope extension: remaining methods

This extension supersedes the earlier blanket exclusion as a work plan, not as
an assertion of completed proof. Every method below needs either a checked
actual-body theorem or a concrete, retained extraction/proof blocker. Historical
acceptance of the earlier eight mappings does not establish these obligations.
The pinned extraction library source is Rust nightly-2026-09-17; the native
compiler remains independently pinned by the profile.

### Clone and Copy

For every raw `Adler32` state, actual derived `Clone::clone` must return
`Result.ok s` exactly. For every destination `dst` and source `src`, actual
`Clone::clone_from` must successfully return updated destination `src`, leaving
the shared source unchanged. This includes non-normalized halves. The pinned
trait default is assignment from `source.clone()`; the proof must target the
actual resolved default or a transparent wrapper calling it, with an explicitly
checked connection to that method. State equality implies exact checksum and
future-update preservation, not merely equal checksums at one sample input.
`Copy` is a marker trait without a runtime method, so it is not an additional
function proof obligation or an extra covered API count.

### Inherited integer Hasher methods

The pinned stable inventory comprises twelve methods:
`write_u8`, `write_u16`, `write_u32`, `write_u64`, `write_u128`, `write_usize`,
`write_i8`, `write_i16`, `write_i32`, `write_i64`, `write_i128`, `write_isize`.
Unsigned `write_u8` writes a singleton byte; other unsigned methods write native
endian bytes. Signed methods cast to the corresponding unsigned width and call
the unsigned method. On the selected aarch64-apple-darwin target, native byte
order is little endian and pointer width is 64 bits.

Define an independent byte list for unsigned natural `v < 2^w`, with
`w ∈ {8,16,32,64,128}`, by
`LE(w,v)[j] = (v / 256^j) % 256`, for `0 ≤ j < w/8`.
For a signed value `z` use its nonnegative residue modulo `2^w` (integer modulo,
not truncated natural subtraction). For usize/isize use `w=64` on this target.
The contract of every actual inherited write method is total success for every
raw state and representable argument, with output observation
`run (observe s) (LE(w,v))`. This must connect to the actual resolved default
body, casts and byte conversions; a theorem solely about the arithmetic `LE`
model or a replacement Rust implementation is insufficient. Any to_ne_bytes
standard-library model is an explicit trust boundary, and its concrete Lean
observations must be connected to `LE`. No cross-endian claim follows.

The pinned trait also supplies nightly-only methods behind
`hasher_prefixfree_extras`: `write_length_prefix(n)` uses the usize encoding;
`write_str(t)` updates on the UTF-8 bytes of `t`, then writes byte 255. Its
postcondition is `run (observe s) (utf8Bytes(t) ++ [255])`, including empty
strings and arbitrary raw states. These are distinct nightly-only contracts,
not extra stable methods introduced by adler. Probe them when extending the
inventory, but retain the compiler-feature prerequisite in their scope.

The actual `finish` contract already specifies a nonmutating exact zero extension.
Together with the proved update composition, it supports repeated observations
and continuing writes. Do not infer arbitrary client `Hash` encoding laws,
collision freedom, prefix-free *checksum outputs*, or cryptographic properties.

### Generic BufRead processing

`adler32<R: BufRead>` must be investigated as an actual generic extracted body.
The selected traits and reader operations, their side effects, errors and borrow
returns must be identified from extraction before fixing generated theorem names.
A separately written trace interpreter is an independent specification only; it
must not replace `adler32` or acquire an unchecked correctness axiom.

An unconditional termination claim for every `BufRead` is false: readers can
produce indefinitely many nonempty buffers, diverge internally, or panic. A
meaningful total-success contract therefore has independent finite-reader
premises. Define a finite observation trace as nonempty byte buffers
`B0,...,B(k-1)` followed by either an empty buffer (EOF) or a particular IO error
`e`. Premises must establish that actual `fill_buf` and `consume` calls terminate
without model failure, realize these buffers in order, and that consuming
`length(Bi)` advances the reader to the next specified state. These premises
speak only about individual reader operations and a finite well-founded trace;
they must not assume the result or correctness of `adler32` itself.

Under those premises the actual function must terminate successfully in the
outer Aeneas `Result`, returning the Rust IO result:

- At EOF: `Ok(encode(run (1,0) (B0 ++ ... ++ B(k-1))))`.
- At the first reader error: `Err(e)` with the same error value, without a
  subsequent checksum result, buffer consumption for the failed call, or later
  reader call.

For every preceding successful nonempty buffer, consumption is exactly its
length and occurs once after processing it. The final empty buffer is not
consumed. Immediate EOF returns checksum 1; an immediate error is propagated.
The concatenated mathematical list need not fit a single Rust slice: each buffer
must be representable, but a streamed total may exceed the slice length bound.
An operational trace proof should preserve this distinction.

If the extracted trait dictionary cannot represent IO/error state, record the
concrete blocker. Concrete finite-reader instantiations may be separately proved
against actual Rust calls, but cannot be reported as a proof for all `BufRead`
implementors. Reader assumptions are logical theorem hypotheses, never custom
axioms. Native tests of readers/errors remain separate evidence.

The reader is passed by value, so actual Rust can run its destructor on return.
A Rust-level total-success claim must also account for a custom destructor that
panics or diverges. If extraction omits destructor effects, state that model
boundary explicitly; finite `fill_buf`/`consume` premises alone cannot prove
such a stronger Rust-level guarantee.

### Derived Debug formatting

Probe the actual derived `Debug::fmt` body and its formatter/sink dependencies.
A successful return alone does not establish meaningful formatting correctness:
the observable must include the output text and unchanged source state.
For a terminating nonfailing sink, default formatting must append exactly
`Adler32 { a: A, b: B }`, where `A` and `B` are ordinary decimal representations
of the raw unsigned halves, with no reduction modulo 65521. Default pretty
formatting (`{:#?}`) must append exactly
`Adler32 {\n    a: A,\n    b: B,\n}`. These examples mean literal newline characters.
They include zero and 65535. Existing sink content is preserved as a prefix.

Additional formatting configurations (debug hexadecimal, width, precision and
other flags) require contracts grounded in the actual pinned formatter behavior;
the default-format theorem does not silently cover them. For sinks that fail,
the actual formatter should propagate its formatting error according to the
pinned formatting operations. Do not promise atomic output or invent a precise
partial-output prefix: a custom sink can mutate its state before returning an
error. A full error theorem must expose and relate actual sink-operation traces.

As with readers, sink termination/nonfailure hypotheses concern the individual
sink operations, not the conclusion of the derived formatter. A concrete string
sink theorem covers that sink only. Unsupported formatter state, trait objects,
formatting internals or string operations require concrete probe evidence; no
opaque formatting axiom or hand-written replacement body closes this obligation.

### no_std selection

For each core/constructor/codec/trait method available without default features,
retain the same independent observable contract. Establish formal no_std scope
by an actual no-default-features extraction with the pinned source and target,
followed by checked equality to the accepted generated definitions or an
independent proof/audit. Native no_std tests and textual similarity of the
`extern crate core as std` alias do not alone establish formal coverage.
The `BufRead` function is absent in this configuration, rather than a failed or
unproved no_std method. Other target widths/endianness and optional compiler
features remain separate configurations requiring explicit evidence.
