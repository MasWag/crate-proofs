use std::cell::RefCell;
use std::rc::Rc;

type Log = Rc<RefCell<Vec<String>>>;

struct Input<T> {
    side: &'static str,
    values: Vec<Option<T>>,
    log: Log,
}

struct Steps<T> {
    side: &'static str,
    values: std::vec::IntoIter<Option<T>>,
    log: Log,
}

impl<T> IntoIterator for Input<T> {
    type Item = T;
    type IntoIter = Steps<T>;

    fn into_iter(self) -> Self::IntoIter {
        self.log.borrow_mut().push(format!("into {}", self.side));
        Steps {
            side: self.side,
            values: self.values.into_iter(),
            log: self.log,
        }
    }
}

impl<T> Iterator for Steps<T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        self.log.borrow_mut().push(format!("next {}", self.side));
        self.values
            .next()
            .expect("fixture must end with exhaustion")
    }
}

impl<T> Drop for Steps<T> {
    fn drop(&mut self) {
        self.log.borrow_mut().push(format!("drop {}", self.side));
    }
}

struct Left(u8, Log);
struct Right(u16);

impl PartialEq<Right> for Left {
    fn eq(&self, _: &Right) -> bool {
        panic!("the algorithm must dispatch to the distinct ne implementation")
    }

    fn ne(&self, rhs: &Right) -> bool {
        self.1.borrow_mut().push(format!("ne {} {}", self.0, rhs.0));
        u16::from(self.0) != rhs.0
    }
}

fn observe(
    algorithm: impl FnOnce(Input<Left>, Input<Right>) -> Result<usize, String>,
    left: &[Option<u8>],
    right: &[Option<u16>],
) -> (Result<usize, String>, Vec<String>) {
    let log = Log::default();
    let left = Input {
        side: "left",
        values: left
            .iter()
            .map(|value| value.map(|x| Left(x, log.clone())))
            .collect(),
        log: log.clone(),
    };
    let right = Input {
        side: "right",
        values: right.iter().map(|value| value.map(Right)).collect(),
        log: log.clone(),
    };
    let result = algorithm(left, right);
    (result, Rc::try_unwrap(log).unwrap().into_inner())
}

#[test]
fn cross_type_non_fused_iterators_preserve_call_and_drop_order() {
    type Case = (&'static [Option<u8>], &'static [Option<u16>], Option<usize>);
    let cases: &[Case] = &[
        (&[None], &[None], Some(0)),
        (
            &[Some(1), Some(2), None, Some(4)],
            &[Some(1), Some(300), None, Some(4)],
            Some(1),
        ),
        (&[Some(1), None, Some(4)], &[Some(2), Some(3), None], None),
        (&[Some(1), Some(3), None], &[Some(2), None, Some(4)], None),
    ];
    for &(left, right, expected) in cases {
        let release = observe(
            |a, b| strsim::generic_hamming(a, b).map_err(|error| format!("{error:?}")),
            left,
            right,
        );
        let adapted = observe(
            |a, b| strsim_registered::generic_hamming(a, b).map_err(|error| format!("{error:?}")),
            left,
            right,
        );
        assert_eq!(
            release.0,
            expected.ok_or_else(|| "DifferentLengthArgs".to_string())
        );
        assert_eq!(adapted, release);
        assert_eq!(&adapted.1[..2], &["into left", "into right"]);
        assert_eq!(
            adapted.1[adapted.1.len() - 4..],
            ["next left", "next right", "drop right", "drop left"]
        );
    }
}
