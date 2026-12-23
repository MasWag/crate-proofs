# lru-slab 0.1.3 functional specification

These are proof targets. Each contract requires normal termination of the extracted body on the stated domain. Rust errors are ordinary return values. Only audited theorems establish coverage.

## Slab model

Let S = 2^32−1 be the absent index. For capacity C < S, partition the keys [0,C) into an ordered sequence R of occupied keys, most recent first, and a sequence F of vacant keys in allocation order. Each key occurs exactly once. Occupied slots contain values and link to their neighbors in R. Vacant slots contain no value and link forward through F. Missing neighbors use S. The stored length equals the length of R. Head, tail and free encode the first and last keys of R and the first key of F, using S for missing endpoints.

## Observations and transitions

- len and capacity return the length of R and C respectively. is_empty tests whether R is empty. lru returns the optional last key of R. vacant_key returns the first key of F or C when F is empty. At C = S−1 with F empty this prediction gives no guarantee that growth succeeds.
- As raw observations len reads the stored count and is_empty tests that count for zero. lru maps tail S to None and every other tail to Some of that index, requiring head S if tail is S. vacant_key uses the free index unless it equals S, then returns the backing slot count converted to u32.
- The internal alloc operation returns None with no change on empty F. Otherwise it returns Some of the first vacant key and advances only the free pointer to its successor. The reserved key remains uninitialized until insertion.
- For an occupied key, peek and peek_mut access its value without reordering. get_mut moves that key to the front while preserving the relative order of the others. remove returns the stored value, deletes the key from R and prepends it to F. A successful insert places its value at the predicted key and prepends that key to R.

The observation contracts alone leave construction, allocation growth, preservation of the linked sequences under mutation, and iterator order and aliasing as separate obligations.
