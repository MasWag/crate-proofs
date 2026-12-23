//! Native comparison of the release and the Creusot fork (not proof).
#[test]
fn specification_new_and_default_agree() {
    for (r, f) in [(data_encoding::Specification::new(), data_encoding_creusot::Specification::new()),
                   (Default::default(), <data_encoding_creusot::Specification as Default>::default())] {
        assert_eq!(r.symbols, f.symbols);
        assert_eq!(r.bit_order == data_encoding::BitOrder::MostSignificantFirst,
                   f.bit_order == data_encoding_creusot::BitOrder::MostSignificantFirst);
        assert_eq!(r.check_trailing_bits, f.check_trailing_bits);
        assert_eq!(r.padding, f.padding);
        assert_eq!(r.ignore, f.ignore);
        assert_eq!(r.wrap.width, f.wrap.width);
        assert_eq!(r.wrap.separator, f.wrap.separator);
        assert_eq!(r.translate.from, f.translate.from);
        assert_eq!(r.translate.to, f.translate.to);
    }
}

#[test]
fn bit_order_eq_and_clone_agree() {
    use data_encoding::BitOrder as R;
    use data_encoding_creusot::BitOrder as F;
    let pairs = [(R::MostSignificantFirst, F::MostSignificantFirst), (R::LeastSignificantFirst, F::LeastSignificantFirst)];
    for (a, fa) in pairs {
        for (b, fb) in pairs {
            assert_eq!(a == b, fa == fb);
            assert_eq!(a.clone() == b, fa.clone() == fb);
        }
    }
}

#[test]
fn specification_clone_agrees() {
    let mut r = data_encoding::Specification::new();
    r.symbols.push_str("0123456789abcdef");
    r.bit_order = data_encoding::BitOrder::LeastSignificantFirst;
    r.check_trailing_bits = false;
    r.padding = Some('=');
    r.ignore.push_str(" \n");
    r.wrap.width = 8;
    r.wrap.separator.push_str("\r\n");
    r.translate.from.push_str("ABCDEF");
    r.translate.to.push_str("abcdef");
    let mut f = data_encoding_creusot::Specification::new();
    f.symbols.push_str("0123456789abcdef");
    f.bit_order = data_encoding_creusot::BitOrder::LeastSignificantFirst;
    f.check_trailing_bits = false;
    f.padding = Some('=');
    f.ignore.push_str(" \n");
    f.wrap.width = 8;
    f.wrap.separator.push_str("\r\n");
    f.translate.from.push_str("ABCDEF");
    f.translate.to.push_str("abcdef");
    let (rc, fc) = (r.clone(), f.clone());
    assert_eq!((rc.symbols.as_str(), rc.padding, rc.check_trailing_bits, rc.ignore.as_str()),
               (fc.symbols.as_str(), fc.padding, fc.check_trailing_bits, fc.ignore.as_str()));
    assert_eq!(rc.bit_order == data_encoding::BitOrder::LeastSignificantFirst,
               fc.bit_order == data_encoding_creusot::BitOrder::LeastSignificantFirst);
    assert_eq!((rc.wrap.width, rc.wrap.separator.as_str()), (fc.wrap.width, fc.wrap.separator.as_str()));
    assert_eq!((rc.translate.from.as_str(), rc.translate.to.as_str()),
               (fc.translate.from.as_str(), fc.translate.to.as_str()));
    assert_eq!(rc.symbols, r.symbols);
    // SpecificationError values are only obtainable through `Specification::encoding`.
    let e = r.encoding().unwrap_err();
    assert_eq!(format!("{}", e.clone()), format!("{}", e));
}
