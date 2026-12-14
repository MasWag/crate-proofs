// The release’s Vec2 fields and method bodies are preserved. Factoring the loop
// body takes the result of l == r and computes max on the copied u32 values.
pub fn fill_cell(table: &mut Vec2<u32>, i: usize, j: usize, matches: bool) {
    table.set(
        [i + 1, j + 1],
        if matches {
            table.get([i, j]) + 1
        } else {
            (*table.get([i, j + 1])).max(*table.get([i + 1, j]))
        },
    );
}

pub struct Vec2<T> {
    len: [usize; 2],
    data: Vec<T>,
}

impl<T> Vec2<T> {
    #[inline]
    pub fn new(value: T, len: [usize; 2]) -> Self
    where
        T: Clone,
    {
        Vec2 {
            len,
            data: vec![value; len[0] * len[1]],
        }
    }

    #[inline]
    pub fn get(&self, index: [usize; 2]) -> &T {
        debug_assert!(index[0] < self.len[0]);
        debug_assert!(index[1] < self.len[1]);
        &self.data[index[0] * self.len[1] + index[1]]
    }

    #[inline]
    pub fn set(&mut self, index: [usize; 2], value: T) {
        debug_assert!(index[0] < self.len[0]);
        debug_assert!(index[1] < self.len[1]);
        self.data[index[0] * self.len[1] + index[1]] = value;
    }
}
