use adler32::RollingAdler32;

fn main() {
    let mut bytes = vec![0u8; 66_033];
    bytes[0] = 255;
    let mut rolling = RollingAdler32::from_buffer(&bytes);

    rolling.remove(bytes.len(), bytes[0]);

    // The 66,032 remaining zeros keep A = 1 and add 1 each to B.
    assert_eq!(rolling.hash(), 0x01ff_0001);
}
