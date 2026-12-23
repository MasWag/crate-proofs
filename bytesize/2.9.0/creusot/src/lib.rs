use creusot_std::prelude::{check, ensures, requires};
#[cfg(creusot)]
use creusot_std::std::ops::FnOnceExt as _;
pub const KB: u64 = 1_000;
/// Number of bytes in 1 megabyte.
pub const MB: u64 = 1_000_000;
/// Number of bytes in 1 gigabyte.
pub const GB: u64 = 1_000_000_000;
/// Number of bytes in 1 terabyte.
pub const TB: u64 = 1_000_000_000_000;
/// Number of bytes in 1 petabyte.
pub const PB: u64 = 1_000_000_000_000_000;
/// Number of bytes in 1 exabyte.
pub const EB: u64 = 1_000_000_000_000_000_000;

/// Number of bytes in 1 kibibyte.
pub const KIB: u64 = 1_024;
/// Number of bytes in 1 mebibyte.
pub const MIB: u64 = 1_048_576;
/// Number of bytes in 1 gibibyte.
pub const GIB: u64 = 1_073_741_824;
/// Number of bytes in 1 tebibyte.
pub const TIB: u64 = 1_099_511_627_776;
/// Number of bytes in 1 pebibyte.
pub const PIB: u64 = 1_125_899_906_842_624;
/// Number of bytes in 1 exbibyte.
pub const EIB: u64 = 1_152_921_504_606_846_976;

mod parse {
use super::*;
#[non_exhaustive]
#[derive(Clone, Copy)]
pub enum Unit {
    /// Single byte.
    Byte,

    // power of tens
    /// Kilobyte (10^3 bytes).
    KiloByte,

    /// Megabyte (10^6 bytes)
    MegaByte,

    /// Gigabyte (10^9 bytes)
    GigaByte,

    /// Terabyte (10^12 bytes)
    TeraByte,

    /// Petabyte (10^15 bytes)
    PetaByte,

    /// Exabyte (10^18 bytes)
    ExaByte,

    // power of twos
    /// Kibibyte (2^10 bytes)
    KibiByte,

    /// Mebibyte (2^20 bytes)
    MebiByte,

    /// Gibibyte (2^30 bytes)
    GibiByte,

    /// Tebibyte (2^40 bytes)
    TebiByte,

    /// Pebibyte (2^50 bytes)
    PebiByte,

    /// Exbibyte (2^60 bytes)
    ExbiByte,
}

impl Unit {

    #[check(terminates)]
    #[ensures(result@ == match *self { Unit::Byte => 1, Unit::KiloByte => 1000, Unit::MegaByte => 1000000, Unit::GigaByte => 1000000000, Unit::TeraByte => 1000000000000, Unit::PetaByte => 1000000000000000, Unit::ExaByte => 1000000000000000000, Unit::KibiByte => 1024, Unit::MebiByte => 1048576, Unit::GibiByte => 1073741824, Unit::TebiByte => 1099511627776, Unit::PebiByte => 1125899906842624, Unit::ExbiByte => 1152921504606846976 })]
    const fn factor(&self) -> u64 {
        match self {
            Self::Byte => 1,
            // decimal units
            Self::KiloByte => crate::KB,
            Self::MegaByte => crate::MB,
            Self::GigaByte => crate::GB,
            Self::TeraByte => crate::TB,
            Self::PetaByte => crate::PB,
            Self::ExaByte => crate::EB,
            // binary units
            Self::KibiByte => crate::KIB,
            Self::MebiByte => crate::MIB,
            Self::GibiByte => crate::GIB,
            Self::TebiByte => crate::TIB,
            Self::PebiByte => crate::PIB,
            Self::ExbiByte => crate::EIB,
        }
    }

    #[check(terminates)]
    #[ensures(result@ == match self { Unit::Byte => 1, Unit::KiloByte => 1000, Unit::MegaByte => 1000000, Unit::GigaByte => 1000000000, Unit::TeraByte => 1000000000000, Unit::PetaByte => 1000000000000000, Unit::ExaByte => 1000000000000000000, Unit::KibiByte => 1024, Unit::MebiByte => 1048576, Unit::GibiByte => 1073741824, Unit::TebiByte => 1099511627776, Unit::PebiByte => 1125899906842624, Unit::ExbiByte => 1152921504606846976 })]
    pub const fn bytes(self) -> u64 {
        self.factor()
    }

#[cfg(creusot)]
const BYTE: &str = "B";
#[cfg(creusot)]
const KILOBYTE: &str = "kB";
#[cfg(creusot)]
const MEGABYTE: &str = "MB";
#[cfg(creusot)]
const GIGABYTE: &str = "GB";
#[cfg(creusot)]
const TERABYTE: &str = "TB";
#[cfg(creusot)]
const PETABYTE: &str = "PB";
#[cfg(creusot)]
const EXABYTE: &str = "EB";
#[cfg(creusot)]
const KIBIBYTE: &str = "KiB";
#[cfg(creusot)]
const MEBIBYTE: &str = "MiB";
#[cfg(creusot)]
const GIBIBYTE: &str = "GiB";
#[cfg(creusot)]
const TEBIBYTE: &str = "TiB";
#[cfg(creusot)]
const PEBIBYTE: &str = "PiB";
#[cfg(creusot)]
const EXBIBYTE: &str = "EiB";
    #[check(terminates)]
    #[ensures(result == match self { Unit::Byte => Self::BYTE, Unit::KiloByte => Self::KILOBYTE, Unit::MegaByte => Self::MEGABYTE, Unit::GigaByte => Self::GIGABYTE, Unit::TeraByte => Self::TERABYTE, Unit::PetaByte => Self::PETABYTE, Unit::ExaByte => Self::EXABYTE, Unit::KibiByte => Self::KIBIBYTE, Unit::MebiByte => Self::MEBIBYTE, Unit::GibiByte => Self::GIBIBYTE, Unit::TebiByte => Self::TEBIBYTE, Unit::PebiByte => Self::PEBIBYTE, Unit::ExbiByte => Self::EXBIBYTE })]
    pub const fn symbol(self) -> &'static str {
        match self {
            Self::Byte => "B",
            Self::KiloByte => "kB",
            Self::MegaByte => "MB",
            Self::GigaByte => "GB",
            Self::TeraByte => "TB",
            Self::PetaByte => "PB",
            Self::ExaByte => "EB",
            Self::KibiByte => "KiB",
            Self::MebiByte => "MiB",
            Self::GibiByte => "GiB",
            Self::TebiByte => "TiB",
            Self::PebiByte => "PiB",
            Self::ExbiByte => "EiB",
        }
    }

}
}
pub use parse::Unit;
#[requires(Into::<u64>::into.precondition((size,)) && (forall<n: u64> Into::<u64>::into.postcondition_once((size,), n) ==> n@ * 1000 <= u64::MAX@))]
#[ensures(exists<n: u64> Into::<u64>::into.postcondition_once((size,), n) && result@ == n@ * 1000)]
pub fn kb(size: impl Into<u64>) -> u64 {
    size.into() * KB
}

#[requires(Into::<u64>::into.precondition((size,)) && (forall<n: u64> Into::<u64>::into.postcondition_once((size,), n) ==> n@ * 1024 <= u64::MAX@))]
#[ensures(exists<n: u64> Into::<u64>::into.postcondition_once((size,), n) && result@ == n@ * 1024)]
pub fn kib<V: Into<u64>>(size: V) -> u64 {
    size.into() * KIB
}

#[requires(Into::<u64>::into.precondition((size,)) && (forall<n: u64> Into::<u64>::into.postcondition_once((size,), n) ==> n@ * 1000000 <= u64::MAX@))]
#[ensures(exists<n: u64> Into::<u64>::into.postcondition_once((size,), n) && result@ == n@ * 1000000)]
pub fn mb<V: Into<u64>>(size: V) -> u64 {
    size.into() * MB
}

#[requires(Into::<u64>::into.precondition((size,)) && (forall<n: u64> Into::<u64>::into.postcondition_once((size,), n) ==> n@ * 1048576 <= u64::MAX@))]
#[ensures(exists<n: u64> Into::<u64>::into.postcondition_once((size,), n) && result@ == n@ * 1048576)]
pub fn mib<V: Into<u64>>(size: V) -> u64 {
    size.into() * MIB
}

#[requires(Into::<u64>::into.precondition((size,)) && (forall<n: u64> Into::<u64>::into.postcondition_once((size,), n) ==> n@ * 1000000000 <= u64::MAX@))]
#[ensures(exists<n: u64> Into::<u64>::into.postcondition_once((size,), n) && result@ == n@ * 1000000000)]
pub fn gb<V: Into<u64>>(size: V) -> u64 {
    size.into() * GB
}

#[requires(Into::<u64>::into.precondition((size,)) && (forall<n: u64> Into::<u64>::into.postcondition_once((size,), n) ==> n@ * 1073741824 <= u64::MAX@))]
#[ensures(exists<n: u64> Into::<u64>::into.postcondition_once((size,), n) && result@ == n@ * 1073741824)]
pub fn gib<V: Into<u64>>(size: V) -> u64 {
    size.into() * GIB
}

#[requires(Into::<u64>::into.precondition((size,)) && (forall<n: u64> Into::<u64>::into.postcondition_once((size,), n) ==> n@ * 1000000000000 <= u64::MAX@))]
#[ensures(exists<n: u64> Into::<u64>::into.postcondition_once((size,), n) && result@ == n@ * 1000000000000)]
pub fn tb<V: Into<u64>>(size: V) -> u64 {
    size.into() * TB
}

#[requires(Into::<u64>::into.precondition((size,)) && (forall<n: u64> Into::<u64>::into.postcondition_once((size,), n) ==> n@ * 1099511627776 <= u64::MAX@))]
#[ensures(exists<n: u64> Into::<u64>::into.postcondition_once((size,), n) && result@ == n@ * 1099511627776)]
pub fn tib<V: Into<u64>>(size: V) -> u64 {
    size.into() * TIB
}

#[requires(Into::<u64>::into.precondition((size,)) && (forall<n: u64> Into::<u64>::into.postcondition_once((size,), n) ==> n@ * 1000000000000000 <= u64::MAX@))]
#[ensures(exists<n: u64> Into::<u64>::into.postcondition_once((size,), n) && result@ == n@ * 1000000000000000)]
pub fn pb<V: Into<u64>>(size: V) -> u64 {
    size.into() * PB
}

#[requires(Into::<u64>::into.precondition((size,)) && (forall<n: u64> Into::<u64>::into.postcondition_once((size,), n) ==> n@ * 1125899906842624 <= u64::MAX@))]
#[ensures(exists<n: u64> Into::<u64>::into.postcondition_once((size,), n) && result@ == n@ * 1125899906842624)]
pub fn pib<V: Into<u64>>(size: V) -> u64 {
    size.into() * PIB
}

#[requires(Into::<u64>::into.precondition((size,)) && (forall<n: u64> Into::<u64>::into.postcondition_once((size,), n) ==> n@ * 1000000000000000000 <= u64::MAX@))]
#[ensures(exists<n: u64> Into::<u64>::into.postcondition_once((size,), n) && result@ == n@ * 1000000000000000000)]
pub fn eb<V: Into<u64>>(size: V) -> u64 {
    size.into() * EB
}

#[requires(Into::<u64>::into.precondition((size,)) && (forall<n: u64> Into::<u64>::into.postcondition_once((size,), n) ==> n@ * 1152921504606846976 <= u64::MAX@))]
#[ensures(exists<n: u64> Into::<u64>::into.postcondition_once((size,), n) && result@ == n@ * 1152921504606846976)]
pub fn eib<V: Into<u64>>(size: V) -> u64 {
    size.into() * EIB
}

#[derive(Copy, Clone)]
pub struct ByteSize(pub u64);

impl ByteSize {
    /// A size of zero bytes, equal to [`ByteSize::default()`].
    pub const ZERO: Self = Self(0);

    /// The largest representable size, [`u64::MAX`] bytes.
    pub const MAX: Self = Self(u64::MAX);

    #[check(terminates)]
    #[ensures(result == (self.0@ == 0))]
    pub const fn is_zero(&self) -> bool {
        self.0 == 0
    }

    #[check(terminates)]
    #[ensures(result.0 == size)]
    pub const fn b(size: u64) -> ByteSize {
        ByteSize(size)
    }

    #[check(terminates)]
    #[requires(size@ * 1000 <= u64::MAX@)]
    #[ensures(result.0@ == size@ * 1000)]
    pub const fn kb(size: u64) -> ByteSize {
        ByteSize(size * KB)
    }

    #[check(terminates)]
    #[requires(size@ * 1024 <= u64::MAX@)]
    #[ensures(result.0@ == size@ * 1024)]
    pub const fn kib(size: u64) -> ByteSize {
        ByteSize(size * KIB)
    }

    #[check(terminates)]
    #[requires(size@ * 1000000 <= u64::MAX@)]
    #[ensures(result.0@ == size@ * 1000000)]
    pub const fn mb(size: u64) -> ByteSize {
        ByteSize(size * MB)
    }

    #[check(terminates)]
    #[requires(size@ * 1048576 <= u64::MAX@)]
    #[ensures(result.0@ == size@ * 1048576)]
    pub const fn mib(size: u64) -> ByteSize {
        ByteSize(size * MIB)
    }

    #[check(terminates)]
    #[requires(size@ * 1000000000 <= u64::MAX@)]
    #[ensures(result.0@ == size@ * 1000000000)]
    pub const fn gb(size: u64) -> ByteSize {
        ByteSize(size * GB)
    }

    #[check(terminates)]
    #[requires(size@ * 1073741824 <= u64::MAX@)]
    #[ensures(result.0@ == size@ * 1073741824)]
    pub const fn gib(size: u64) -> ByteSize {
        ByteSize(size * GIB)
    }

    #[check(terminates)]
    #[requires(size@ * 1000000000000 <= u64::MAX@)]
    #[ensures(result.0@ == size@ * 1000000000000)]
    pub const fn tb(size: u64) -> ByteSize {
        ByteSize(size * TB)
    }

    #[check(terminates)]
    #[requires(size@ * 1099511627776 <= u64::MAX@)]
    #[ensures(result.0@ == size@ * 1099511627776)]
    pub const fn tib(size: u64) -> ByteSize {
        ByteSize(size * TIB)
    }

    #[check(terminates)]
    #[requires(size@ * 1000000000000000 <= u64::MAX@)]
    #[ensures(result.0@ == size@ * 1000000000000000)]
    pub const fn pb(size: u64) -> ByteSize {
        ByteSize(size * PB)
    }

    #[check(terminates)]
    #[requires(size@ * 1125899906842624 <= u64::MAX@)]
    #[ensures(result.0@ == size@ * 1125899906842624)]
    pub const fn pib(size: u64) -> ByteSize {
        ByteSize(size * PIB)
    }

    #[check(terminates)]
    #[requires(size@ * 1000000000000000000 <= u64::MAX@)]
    #[ensures(result.0@ == size@ * 1000000000000000000)]
    pub const fn eb(size: u64) -> ByteSize {
        ByteSize(size * EB)
    }

    #[check(terminates)]
    #[requires(size@ * 1152921504606846976 <= u64::MAX@)]
    #[ensures(result.0@ == size@ * 1152921504606846976)]
    pub const fn eib(size: u64) -> ByteSize {
        ByteSize(size * EIB)
    }

    #[check(terminates)]
    #[ensures(match result { Some(v) => (count@ * (match unit { Unit::Byte => 1, Unit::KiloByte => 1000, Unit::MegaByte => 1000000, Unit::GigaByte => 1000000000, Unit::TeraByte => 1000000000000, Unit::PetaByte => 1000000000000000, Unit::ExaByte => 1000000000000000000, Unit::KibiByte => 1024, Unit::MebiByte => 1048576, Unit::GibiByte => 1073741824, Unit::TebiByte => 1099511627776, Unit::PebiByte => 1125899906842624, Unit::ExbiByte => 1152921504606846976 }) <= u64::MAX@) && v.0@ == count@ * (match unit { Unit::Byte => 1, Unit::KiloByte => 1000, Unit::MegaByte => 1000000, Unit::GigaByte => 1000000000, Unit::TeraByte => 1000000000000, Unit::PetaByte => 1000000000000000, Unit::ExaByte => 1000000000000000000, Unit::KibiByte => 1024, Unit::MebiByte => 1048576, Unit::GibiByte => 1073741824, Unit::TebiByte => 1099511627776, Unit::PebiByte => 1125899906842624, Unit::ExbiByte => 1152921504606846976 }), None => !(count@ * (match unit { Unit::Byte => 1, Unit::KiloByte => 1000, Unit::MegaByte => 1000000, Unit::GigaByte => 1000000000, Unit::TeraByte => 1000000000000, Unit::PetaByte => 1000000000000000, Unit::ExaByte => 1000000000000000000, Unit::KibiByte => 1024, Unit::MebiByte => 1048576, Unit::GibiByte => 1073741824, Unit::TebiByte => 1099511627776, Unit::PebiByte => 1125899906842624, Unit::ExbiByte => 1152921504606846976 }) <= u64::MAX@) })]
    pub const fn from_unit_checked(count: u64, unit: Unit) -> Option<Self> {
        match count.checked_mul(unit.bytes()) {
            Some(bytes) => Some(Self(bytes)),
            None => None,
        }
    }

    #[check(terminates)]
    #[ensures(result == self.0)]
    pub const fn as_u64(&self) -> u64 {
        self.0
    }

    #[check(terminates)]
    #[ensures(match result { Some(v) => (self.0@ + rhs.0@ <= u64::MAX@) && v.0@ == self.0@ + rhs.0@, None => !(self.0@ + rhs.0@ <= u64::MAX@) })]
    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        match self.0.checked_add(rhs.0) {
            Some(bytes) => Some(Self(bytes)),
            None => None,
        }
    }

    #[check(terminates)]
    #[ensures(result.0@ == if self.0@ + rhs.0@ <= u64::MAX@ { self.0@ + rhs.0@ } else { u64::MAX@ })]
    pub const fn saturating_add(self, rhs: Self) -> Self {
        Self(self.0.saturating_add(rhs.0))
    }

    #[check(terminates)]
    #[ensures(match result { Some(v) => (self.0@ >= rhs.0@) && v.0@ == self.0@ - rhs.0@, None => !(self.0@ >= rhs.0@) })]
    pub const fn checked_sub(self, rhs: Self) -> Option<Self> {
        match self.0.checked_sub(rhs.0) {
            Some(bytes) => Some(Self(bytes)),
            None => None,
        }
    }

    #[check(terminates)]
    #[ensures(result.0@ == if self.0@ >= rhs.0@ { self.0@ - rhs.0@ } else { 0 })]
    pub const fn saturating_sub(self, rhs: Self) -> Self {
        Self(self.0.saturating_sub(rhs.0))
    }

    #[check(terminates)]
    #[ensures(match result { Some(v) => (self.0@ * rhs@ <= u64::MAX@) && v.0@ == self.0@ * rhs@, None => !(self.0@ * rhs@ <= u64::MAX@) })]
    pub const fn checked_mul(self, rhs: u64) -> Option<Self> {
        match self.0.checked_mul(rhs) {
            Some(bytes) => Some(Self(bytes)),
            None => None,
        }
    }

    #[check(terminates)]
    #[ensures(result.0@ == if self.0@ * rhs@ <= u64::MAX@ { self.0@ * rhs@ } else { u64::MAX@ })]
    pub const fn saturating_mul(self, rhs: u64) -> Self {
        Self(self.0.saturating_mul(rhs))
    }

    #[check(terminates)]
    #[ensures(match result { Some(v) => (rhs@ != 0) && v.0@ == self.0@ / rhs@, None => !(rhs@ != 0) })]
    pub const fn checked_div(self, rhs: u64) -> Option<Self> {
        match self.0.checked_div(rhs) {
            Some(bytes) => Some(Self(bytes)),
            None => None,
        }
    }

}

#[cfg(creusot)]
#[allow(dead_code)]
#[creusot_std::prelude::logic]
#[ensures(<u64 as Into<u64>>::into.precondition((n,)))]
#[ensures(forall<y: u64> <u64 as Into<u64>>::into.postcondition_once((n,), y) ==> y == n)]
fn conversion_domain(n: u64) {}
