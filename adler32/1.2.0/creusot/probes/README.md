# Interim slice contract diagnostic

The optimized buffer update initially had two unresolved slice preconditions
after introducing a checked subsegment lemma for the unrolled helpers. These
files retain the generated Why3 input, split proof tree, session, and failure
summary from the same isolated Creusot 0.14.0 trial. The proof tree marks
unresolved leaves; the corresponding session labels them as preconditions of
`do16` and `do1`. The maintained contract describes the helper input as the
entire exact-length segment, simplifying the obligations at these call sites.
