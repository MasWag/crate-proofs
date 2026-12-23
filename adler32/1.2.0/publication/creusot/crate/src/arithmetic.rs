use creusot_std::prelude::*;

#[bitwise_proof]
#[check(terminates)]
#[requires(a@ < 65521 && b@ < 65521)]
#[ensures(result@ == b@ * 65536 + a@)]
pub(crate) fn pack(a: u32, b: u32) -> u32 {
    (b << 16) | a
}

#[logic]
#[requires(0 <= x && 0 <= y)]
#[ensures((x + y) % 65521 == ((x % 65521) + (y % 65521)) % 65521)]
pub(crate) fn mod_add(x: Int, y: Int) {
    proof_assert!(x == x / 65521 * 65521 + x % 65521);
    proof_assert!(y == y / 65521 * 65521 + y % 65521);
    let remainder_sum = x % 65521 + y % 65521;
    proof_assert!(remainder_sum == remainder_sum / 65521 * 65521 + remainder_sum % 65521);
    proof_assert!(
        x + y == (x / 65521 + y / 65521 + remainder_sum / 65521) * 65521 + remainder_sum % 65521
    );
}
