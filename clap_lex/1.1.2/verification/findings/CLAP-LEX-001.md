# CLAP-LEX-001 — A read at end of input makes remaining and insert panic

## Identity and classification

clap_lex 1.1.2 release implementation, implementation bug, reproduced at pinned inputs on 2026-12-14. Open, not reported upstream. [Inputs, command, log digest and controls](README.md).

## Expected behavior and observation

The documentation for `RawArgs::remaining` promises all remaining arguments and advancement to the end. An empty argument list has no remaining arguments. There is no documented requirement to seek after a read returns `None`.

```rust
let args = clap_lex::RawArgs::new(Vec::<String>::new());
let mut c = args.cursor();
assert_eq!(args.next_os(&mut c), None);
assert!(args.is_end(&c));
assert_eq!(args.remaining(&mut c).count(), 0);
```

The last call panics with “range start index 1 out of range for slice of length 0”. Calling `insert(&c, ["x"])` on the same mutable list at that position also panics with a range end of 1. The same remaining-argument failure occurs after reading one item and then calling `next` until it returns `None`.

## Cause, impact and regression

In src/lib.rs lines 198–201, `next_os` increments even on a missing item. Saturating addition bounds the index by the machine maximum, which can exceed the vector length. The slice at line 228 and the splice at lines 250–253 require an index at most the length. The slice panics before resetting the cursor. This breaks a normal read-until-exhaustion sequence using a single list.

Seeking to `SeekFrom::End(0)` first restores both operations in the [regression test](reproduce.rs). A possible fix is to clamp the index at the slice and splice sites. That preserves the existing cursor history for relative seeks and also handles cursors from longer lists. The expected behavior of insertion beyond the end should be clarified. A proof restricted to in-range cursors would leave this sequence uncovered.
