// The cursor stops at the first byte the release encoder would escape.
pub(crate) fn safe_run(data: &[u8]) -> usize {
    let mut index = 0;
    while index < data.len() {
        if !stream_byte_safe(data[index]) {
            break;
        }
        index += 1;
    }
    index
}

fn stream_byte_safe(byte: u8) -> bool {
    ((b'0' <= byte) & (byte <= b'9'))
        | ((b'A' <= byte) & (byte <= b'Z'))
        | ((b'a' <= byte) & (byte <= b'z'))
        | (byte == b'-')
        | (byte == b'.')
        | (byte == b'_')
        | (byte == b'~')
}

pub(crate) fn escape(byte: u8) -> [u8; 3] {
    [b'%', escape_digit(byte / 16), escape_digit(byte % 16)]
}

fn escape_digit(digit: u8) -> u8 {
    if digit <= 9 {
        b'0' + digit
    } else {
        b'A' - 10 + digit
    }
}
