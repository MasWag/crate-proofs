#[derive(PartialEq, Eq, Debug)]
pub enum Move {
    Right,
    Left,
    Both,
    Done,
}

// The score parameters are the current, west, and north table entries.
// A caller can supply any value for a neighbor that falls outside the table.
pub fn traceback_step(
    mut i: usize,
    mut j: usize,
    current: u32,
    west: u32,
    north: u32,
) -> (Move, usize, usize) {
    let direction = if j > 0 && (i == 0 || current == west) {
        j -= 1;
        Move::Right
    } else if i > 0 && (j == 0 || current == north) {
        i -= 1;
        Move::Left
    } else if i > 0 && j > 0 {
        i -= 1;
        j -= 1;
        Move::Both
    } else {
        Move::Done
    };
    (direction, i, j)
}

// The public lines function maps these cases to a trailing empty fragment.
fn is_lf(last: Option<u8>) -> bool {
    if let Some(byte) = last {
        byte == b'\n'
    } else {
        false
    }
}

pub fn newline_sentinel(left: Option<u8>, right: Option<u8>) -> Move {
    if is_lf(left) {
        if is_lf(right) {
            Move::Both
        } else {
            Move::Left
        }
    } else if is_lf(right) {
        Move::Right
    } else {
        Move::Done
    }
}
