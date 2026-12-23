# base64ct 1.8.3 functional specification

These are proof targets. Each contract requires normal termination of the extracted body on the stated domain. Rust errors are ordinary return values. Only audited theorems establish coverage.

## Length arithmetic

Let M = usize::MAX. All formulas below use unbounded natural numbers. For every usize n, the internal decoded_len returns floor(3n/4), including n = M. This counts complete octets in n unpadded six-bit symbols. The formula does not validate the symbol sequence.

For input length n define L as 4·ceil(n/3) for padded encoding and ceil(4n/3) for unpadded encoding. The internal encoded_len_inner returns Some(L) if 4n ≤ M and None otherwise. Encoding::encoded_len on a byte slice of length n returns L in the first case and zero in the second. Empty input yields zero. The release checks the intermediate product, so even a representable L may encounter the overflow branch.

## Byte and state observations

- LineEnding::as_bytes maps CR, LF and CRLF to [13], [10] and [13,10] respectively. len returns the corresponding sequence length.
- The internal is_pad_ct result is 1 exactly for byte 61 and 0 for every other byte.
- Encoder::position returns the stored output position. Decoder::remaining_len returns the stored remaining count. is_finished requires the current line, unread line source and decoded block buffer all to be empty, and is true exactly then.

## Separate codec obligations

A codec proof must relate complete bytes to ordered six-bit groups, zero-fill an incomplete final group, apply the selected alphabet and padding convention, and characterize malformed input and output capacity errors. State observations require separate invariants to establish counts across calls. Arithmetic and equality contracts provide no timing guarantee.
