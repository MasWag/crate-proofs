use creusot_std::prelude::*;

#[derive(core::clone::Clone, Copy, Debug)]
#[cfg_attr(not(creusot), derive(Eq, core::cmp::PartialEq))]
pub enum IntegerFormat {
    Decimal,
    Binary,
    Octal,
    LowerHex,
    UpperHex,
}

#[logic(open)]
pub fn radix(format: IntegerFormat) -> Int {
    match format {
        IntegerFormat::Decimal => 10,
        IntegerFormat::Binary => 2,
        IntegerFormat::Octal => 8,
        IntegerFormat::LowerHex | IntegerFormat::UpperHex => 16,
    }
}

#[logic(open)]
fn is_decimal(format: IntegerFormat) -> bool {
    match format {
        IntegerFormat::Decimal => true,
        _ => false,
    }
}

#[logic(open)]
fn is_upper_hex(format: IntegerFormat) -> bool {
    match format {
        IntegerFormat::UpperHex => true,
        _ => false,
    }
}

#[logic(open)]
pub fn integer_prefix(value: i32, format: IntegerFormat) -> Seq<u8> {
    pearlite! {
        match format {
            IntegerFormat::Decimal => if value@ < 0 { seq![45u8] } else { Seq::empty() },
            IntegerFormat::Binary => seq![48u8, 98u8],
            IntegerFormat::Octal => seq![48u8, 111u8],
            IntegerFormat::LowerHex | IntegerFormat::UpperHex => seq![48u8, 120u8],
        }
    }
}

#[logic(open)]
pub fn digit_byte(digit: Int, upper: bool) -> Int {
    if digit < 10 {
        48 + digit
    } else if upper {
        55 + digit
    } else {
        87 + digit
    }
}

#[logic(open)]
#[variant(magnitude)]
pub fn magnitude_digits(magnitude: Int, base: Int, upper: bool) -> Seq<Int> {
    pearlite! {
        if magnitude < base || base <= 1 {
            Seq::singleton(digit_byte(magnitude, upper))
        } else {
            magnitude_digits(magnitude.div_euclid(base), base, upper)
                .push_back(digit_byte(magnitude.rem_euclid(base), upper))
        }
    }
}

#[logic(open)]
fn emitted_digits(output: Seq<u8>, prefix: Seq<u8>, digits: Seq<Int>) -> bool {
    pearlite! {
        output.len() == prefix.len() + digits.len() &&
        (forall<i: Int> 0 <= i && i < prefix.len() ==> output[i] == prefix[i]) &&
        (forall<i: Int> 0 <= i && i < digits.len() ==> output[prefix.len() + i]@ == digits[i])
    }
}

#[requires(2 <= base@ && base@ <= 16)]
#[ensures(emitted_digits((^output)@, (*output)@, magnitude_digits(magnitude@, base@, upper)))]
#[check(terminates)]
#[variant(magnitude@)]
fn push_digits(output: &mut Vec<u8>, magnitude: u32, base: u32, upper: bool) {
    let digit = (magnitude % base) as u8;
    if magnitude >= base {
        push_digits(output, magnitude / base, base, upper);
    }
    let byte = if digit < 10 {
        b'0' + digit
    } else if upper {
        b'A' + (digit - 10)
    } else {
        b'a' + (digit - 10)
    };
    output.push(byte);
}

#[ensures(match result {
    None => value@ < 0 && !is_decimal(format),
    Some(output) =>
        (value@ >= 0 || is_decimal(format)) &&
        emitted_digits(output@, integer_prefix(value, format),
            magnitude_digits(if value@ < 0 { -value@ } else { value@ },
                radix(format), is_upper_hex(format))),
})]
pub fn emit_integer(value: i32, format: IntegerFormat) -> Option<Vec<u8>> {
    let mut output = Vec::new();
    let base = match format {
        IntegerFormat::Decimal => {
            if value < 0 {
                output.push(b'-');
            }
            10
        }
        _ if value < 0 => return None,
        IntegerFormat::Binary => {
            output.push(b'0');
            output.push(b'b');
            2
        }
        IntegerFormat::Octal => {
            output.push(b'0');
            output.push(b'o');
            8
        }
        IntegerFormat::LowerHex | IntegerFormat::UpperHex => {
            output.push(b'0');
            output.push(b'x');
            16
        }
    };
    let wide = value as i64;
    let magnitude = if wide < 0 { -wide } else { wide } as u32;
    push_digits(&mut output, magnitude, base, matches!(format, IntegerFormat::UpperHex));
    Some(output)
}

#[derive(core::clone::Clone, Copy, Debug)]
#[cfg_attr(not(creusot), derive(Eq, core::cmp::PartialEq))]
pub enum FloatRequest {
    NegativeNan,
    Nan,
    NegativeZero,
    Zero,
    DisplayWithDotZero,
    Display,
}

#[logic(open)]
pub fn float_request(nan: bool, zero: bool, negative: bool, integral: bool) -> FloatRequest {
    match (nan, zero, negative, integral) {
        (true, _, true, _) => FloatRequest::NegativeNan,
        (true, _, false, _) => FloatRequest::Nan,
        (false, true, true, _) => FloatRequest::NegativeZero,
        (false, true, false, _) => FloatRequest::Zero,
        (false, false, _, true) => FloatRequest::DisplayWithDotZero,
        (false, false, _, false) => FloatRequest::Display,
    }
}

#[ensures(result == float_request(nan, zero, negative, integral))]
pub fn float_dispatch(nan: bool, zero: bool, negative: bool, integral: bool) -> FloatRequest {
    if nan {
        if negative { FloatRequest::NegativeNan } else { FloatRequest::Nan }
    } else if zero {
        if negative { FloatRequest::NegativeZero } else { FloatRequest::Zero }
    } else if integral {
        FloatRequest::DisplayWithDotZero
    } else {
        FloatRequest::Display
    }
}

#[cfg(not(creusot))]
pub fn dispatch_f32(value: f32) -> FloatRequest {
    float_dispatch(value.is_nan(), value == 0.0, value.is_sign_negative(), value % 1.0 == 0.0)
}

#[cfg(not(creusot))]
pub fn dispatch_f64(value: f64) -> FloatRequest {
    float_dispatch(value.is_nan(), value == 0.0, value.is_sign_negative(), value % 1.0 == 0.0)
}
