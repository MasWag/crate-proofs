#[cfg(creusot)]
mod blocks_spec {
    use super::{BitBlock, Blocks};
    use creusot_std::{prelude::*, std::iter::ExactSizeIteratorSpec};

    impl<B: BitBlock> IteratorSpec for Blocks<'_, B> {
        #[logic(open(crate), prophetic)]
        fn completed(&mut self) -> bool {
            pearlite! { self.iter@@.len() == 0 }
        }

        #[logic(open(crate))]
        fn produces(self, items: Seq<B>, tail: Self) -> bool {
            pearlite! { self.iter@@.len() == items.len() + tail.iter@@.len() }
        }

        #[logic(law)]
        #[ensures(self.produces(Seq::empty(), self))]
        fn produces_refl(self) {}

        #[logic(law)]
        #[requires(a.produces(ab, b))]
        #[requires(b.produces(bc, c))]
        #[ensures(a.produces(ab.concat(bc), c))]
        fn produces_trans(a: Self, ab: Seq<B>, b: Self, bc: Seq<B>, c: Self) {}
    }

    impl<B: BitBlock> ExactSizeIteratorSpec for Blocks<'_, B> {
        #[logic(law)]
        #[requires(Self::size_hint.postcondition((self,), r))]
        #[ensures(r.1 == Some(r.0))]
        fn size_hint_exact(&self, r: (usize, Option<usize>)) {}
    }

    impl<B: BitBlock> DoubleEndedIteratorSpec for Blocks<'_, B> {
        #[logic(open(crate), prophetic)]
        fn completed_back(&mut self) -> bool {
            self.completed()
        }

        #[logic(open(crate))]
        fn produces_back(self, items: Seq<B>, tail: Self) -> bool {
            self.produces(items, tail)
        }

        #[logic(law)]
        #[ensures(self.produces_back(Seq::empty(), self))]
        fn produces_back_refl(self) {}

        #[logic(law)]
        #[requires(a.produces_back(ab, b))]
        #[requires(b.produces_back(bc, c))]
        #[ensures(a.produces_back(ab.concat(bc), c))]
        fn produces_back_trans(a: Self, ab: Seq<B>, b: Self, bc: Seq<B>, c: Self) {}

        #[logic(law)]
        #[requires(Self::size_hint.postcondition((self,), r))]
        #[ensures(forall<s: Seq<B>, i: &mut Self>
            self.produces_back(s, *i) && i.completed_back() ==> r.0@ <= s.len())]
        #[ensures(match r.1 {
            Some(upper) => forall<s: Seq<B>, i: Self> self.produces_back(s, i) ==> s.len() <= upper@,
            None => true
        })]
        fn size_hint_back_spec(&self, r: (usize, Option<usize>)) {}
    }
}
