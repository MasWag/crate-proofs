use creusot_std::prelude::*;

#[logic(open, inline)]
pub fn score(table: Seq<usize>, width: Int, i: Int, j: Int) -> Int {
    pearlite! { table[i * width + j]@ }
}

#[logic(open)]
pub fn cell<T: DeepModel>(
    left: Seq<T>,
    right: Seq<T>,
    prefix: Int,
    table: Seq<usize>,
    width: Int,
    i: Int,
    j: Int,
) -> bool {
    pearlite! {
        let current = score(table, width, i, j);
        if left[prefix + i - 1].deep_model() == right[prefix + j - 1].deep_model() {
            current == score(table, width, i - 1, j - 1) + 1
        } else {
            let north = score(table, width, i - 1, j);
            let west = score(table, width, i, j - 1);
            current == if north >= west { north } else { west }
        }
    }
}

#[logic(open, inline)]
pub fn table_valid<T: DeepModel>(
    left: Seq<T>,
    right: Seq<T>,
    prefix: Int,
    suffix: Int,
    table: Seq<usize>,
) -> bool {
    pearlite! {
        let rows = left.len() - prefix - suffix + 1;
        let cols = right.len() - prefix - suffix + 1;
        table.len() == rows * cols
            && (forall<j: Int> 0 <= j && j < cols ==> score(table, cols, 0, j) == 0)
            && (forall<i: Int> 0 <= i && i < rows ==> score(table, cols, i, 0) == 0)
            && (forall<i: Int, j: Int> 0 < i && i < rows && 0 < j && j < cols
                ==> cell(left, right, prefix, table, cols, i, j))
    }
}


#[logic(open, inline)]
pub fn entry<T: DeepModel>(
    left: Seq<T>, right: Seq<T>, prefix: Int,
    table: Seq<usize>, width: Int, i: Int, j: Int,
) -> bool {
    pearlite! {
        if i == 0 || j == 0 {
            score(table, width, i, j) == 0
        } else {
            score(table, width, i, j) <= i
                && score(table, width, i, j) <= j
                && cell(left, right, prefix, table, width, i, j)
        }
    }
}

#[logic(open, inline)]
pub fn entries<T: DeepModel>(
    left: Seq<T>, right: Seq<T>, prefix: Int, table: Seq<usize>, width: Int,
) -> bool {
    pearlite! {
        forall<i: Int, j: Int> 0 <= i && 0 <= j && j < width && i * width + j < table.len()
            ==> entry(left, right, prefix, table, width, i, j)
    }
}

#[logic]
#[requires(0 < width && 0 <= row && 0 <= col && col < width)]
#[requires(table.len() == row * width + col)]
#[requires(entries(left, right, prefix, table, width))]
#[requires(entry(left, right, prefix, table.push_back(value), width, row, col))]
#[ensures(entries(left, right, prefix, table.push_back(value), width))]
fn append_preserves<T: DeepModel>(
    left: Seq<T>, right: Seq<T>, prefix: Int, table: Seq<usize>, width: Int,
    row: Int, col: Int, value: usize,
) {
    proof_assert!(forall<i: Int, j: Int> 0 <= i && 0 <= j && j < width
        && i * width + j == table.len() ==> i == row && j == col);
    proof_assert!(forall<i: Int, j: Int> 0 <= i && 0 <= j && j < width
        && i * width + j < table.len()
        ==> score(table, width, i, j) == score(table.push_back(value), width, i, j));
    proof_assert!(forall<i: Int, j: Int> 0 < i && 0 < j && j < width
        && i * width + j < table.len()
        ==> cell(left, right, prefix, table, width, i, j)
            == cell(left, right, prefix, table.push_back(value), width, i, j));
}

#[requires(prefix@ + suffix@ <= left@.len() && prefix@ + suffix@ <= right@.len())]
#[requires((left@.len() - prefix@ - suffix@ + 1)
          * (right@.len() - prefix@ - suffix@ + 1) <= usize::MAX@)]
#[ensures(table_valid(left@, right@, prefix@, suffix@, result@))]
#[ensures(forall<i: Int, j: Int>
    0 <= i && i <= left@.len() - prefix@ - suffix@
    && 0 <= j && j <= right@.len() - prefix@ - suffix@
    ==> score(result@, right@.len() - prefix@ - suffix@ + 1, i, j) <= i
        && score(result@, right@.len() - prefix@ - suffix@ + 1, i, j) <= j)]
pub fn build<T: DeepModel + PartialEq>(
    left: &[T], right: &[T], prefix: usize, suffix: usize,
) -> Vec<usize> {
    let rows = left.len() - prefix - suffix + 1;
    let cols = right.len() - prefix - suffix + 1;
    let mut table = Vec::with_capacity(rows * cols);

    let mut i = 0;
    #[invariant(0 <= i@ && i@ <= rows@)]
    #[invariant(table@.len() == i@ * cols@)]
    #[invariant(entries(left@, right@, prefix@, table@, cols@))]
    #[variant(rows@ - i@)]
    while i < rows {
        let mut j = 0;
        #[invariant(0 <= j@ && j@ <= cols@)]
        #[invariant(table@.len() == i@ * cols@ + j@)]
        #[invariant(entries(left@, right@, prefix@, table@, cols@))]
        #[variant(cols@ - j@)]
        while j < cols {
            let value = if i == 0 || j == 0 {
                0
            } else {
                let north = (i - 1) * cols + j;
                let west = i * cols + (j - 1);
                let diagonal = (i - 1) * cols + (j - 1);
                proof_assert!(entry(left@, right@, prefix@, table@, cols@, i@ - 1, j@ - 1));
                proof_assert!(entry(left@, right@, prefix@, table@, cols@, i@ - 1, j@));
                proof_assert!(entry(left@, right@, prefix@, table@, cols@, i@, j@ - 1));
                if left[prefix + (i - 1)] == right[prefix + (j - 1)] {
                    table[diagonal] + 1
                } else if table[north] >= table[west] {
                    table[north]
                } else {
                    table[west]
                }
            };
            let _previous = snapshot!(table@);
            proof_assert!(entry(left@, right@, prefix@, _previous.push_back(value), cols@, i@, j@));
            snapshot!(append_preserves(left@, right@, prefix@, *_previous, cols@, i@, j@, value));
            table.push(value);
            j += 1;
        }
        i += 1;
    }
    proof_assert!(forall<r: Int, c: Int> 0 <= r && r < rows@ && 0 <= c && c < cols@
        ==> r * cols@ + c < table@.len());
    table
}
