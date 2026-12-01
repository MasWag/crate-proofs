# Adler32 1.2.0 functional contracts

The reference checksum uses natural numbers and modulus P = 65521. Write C(a,b) = (a mod P,b mod P). For a byte x, the transition sends (a,b) to (u,(b+u) mod P), where u = (a+x) mod P. Define F(s,xs) by folding that transition over xs starting at C(s). A sequence hashed from scratch starts at (1,0). Its second component is the sum of all first-component prefix checksums modulo P. Packing two 16-bit components gives a + 65536b.

Each pure or stateful Rust entry below has a total-success proof target over its public input domain. The generated computation must return the specified value or updated state. The public raw state domain consists of every pair of 16-bit naturals, since from_value accepts every u32. Canonical components are strictly less than P. These contracts describe targets. The proof inventory records which ones the Lean kernel has checked.

| Release entry | Required observation |
| --- | --- |
| RollingAdler32::from_value(v) | Exact components (v mod 65536, floor(v/65536)), including noncanonical components. |
| new, Default::default | Exact initial components (1,0). |
| Clone::clone and clone_from | Preserve both raw components exactly. |
| hash | Return the packed raw components. In particular, hashing a freshly imported word recovers it bit for bit. |
| update(x) | Return the single-byte transition from any public raw state. |
| update_buffer(xs) | Return F(s,xs) for every valid Rust byte slice, including the empty slice. |
| from_buffer(xs) | Return F((1,0),xs). |
| remove(n,x) | From any public raw state, return the exact arithmetic result below for every usize and byte. Separately characterize when it gives the intended rolling checksum. |
| adler32(reader), std feature | For a finite trace of reads reporting valid counts up to the 5552-byte buffer capacity, return the packed reference checksum of the concatenated successful chunks on the first zero-length success. On the first I/O error propagate that error, including Interrupted. A reader that keeps returning positive counts need never terminate. |

## Slice boundaries

At length zero the short path canonicalizes both components. From word 0xffffffff it returns components (14,14). This is why an identity law on empty input requires a canonical starting state. Lengths 1, 15, 16, 5551, 5552 and 5553 exercise distinct update or block boundaries. Processing a block of k ≤ 5552 bytes from any public raw state gives unreduced upper bounds 65535 + 255k and (k+1)65535 + 255k(k+1)/2. At the block limit the second bound is 4294773495, within u32. Proof of the slice loop must also justify index arithmetic against the actual Rust slice length bound, including the expression pos + 5552. Rust byte slices occupy at most isize::MAX bytes. The Aeneas Slice structure permits lengths up to usize::MAX, so this Rust validity bound must be explicit when proving that the lookahead fits for every Rust input.

## Rolling removal

Let W = 2^32 and n32 = n mod W. Release arithmetic returns first component (a+P−x) mod P and second component

    ((b + P − 1 + (P − n32) x) mod W) mod P

where subtraction inside the displayed expression is over the integers and each remainder is nonnegative. When removing the head x of a nonempty window of length n hashed from (1,0), the intended second component is (b−1−nx) mod P. The −1 removes one occurrence of the initial prefix seed. The release formula agrees whenever the integer b + P − 1 + (P−n)x lies in [0,W) and n fits in u32. In particular this holds for every n ≤ P. For larger windows, casting the length and wrapping the intermediate can change the result because W mod P = 225.

A concrete window contains one 255 followed by 66032 zeros. Its components are (256,30). Calling remove(66033,255) produces (1,736), while hashing the remaining zeros produces (1,511). The signed intermediate −65010 wraps to 4294902286. This example uses a genuine window, canonical input and a size that fits in u32.

## Correspondence and coverage

The specification is derived from the release archive with SHA-256 aae1277d39aeec15cb388266ecc24b11c80469deae6067e17a1a7aa9e5c1f234. A checked theorem about generated Lean has the source correspondence of its selected input. Any adaptation used for extraction needs its own account of the changed Rust and a separate equivalence argument. Tests of a release or adapted body supply native evidence separately from kernel-checked theorems.
