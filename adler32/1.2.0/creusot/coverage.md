# Creusot reader coverage

The selected release entry is the standard-library feature's `adler32<R: Read>` on aarch64-apple-darwin. The proof target is its verification adaptation and the checksum operations reachable from a reader call. The [specification](specification.md) defines the entry contract and the [model assumptions](assumptions.md) define its reader domain.

| Target | Required observation |
| --- | --- |
| Adapted `adler32` | On success, return the packed checksum of the concatenation of all positive chunks preceding the first zero read. On error, return the same modeled error from its first occurrence. Internal assertions check the exact number of calls on both exits. |
| Logical stream and checksum helpers | Relate the chunk-by-chunk computation to a single left-to-right byte fold. Prefix agreement and the concatenation law account for arbitrary chunk partitions. |
| Initial state, one-byte update and packing | Start at (1,0), apply both modular additions in order, and return the exact packed 32-bit word. |
| Bounded `update_buffer` and unrolled sums | For canonical incoming state and a slice of length 0 through 5552, establish the byte-fold result and a canonical outgoing state. The paths include singleton, short, full 5552-byte block, 16-byte groups, and remaining bytes. Local contracts cover sub-slices, in-order updates, intermediate arithmetic bounds and reductions. |
| Concrete reader | The positive-byte-then-EOF observation is inhabited for each input byte. Check the constructor, read body, trait refinement and an actual call to the generic reader returning `(1 + byte) * 65537`. |

The reader loop uses the remaining event count as its variant. Each completed positive iteration shortens the transcript by one. The local checksum functions request termination checking. Their buffer loops use the number of bytes remaining in the slice or current block as variants. End-to-end progress depends on each external read returning. The input domain excludes an infinite sequence of positive reads.

Native controls compare the release and the adaptation on scripted callbacks. These checks exercise concrete call ordering, buffer reuse, returned checksums and the identity of a boxed error payload. Formal coverage for unrestricted buffer lengths, raw rolling states and the other rolling APIs belongs to the version's separate Aeneas inventory.
