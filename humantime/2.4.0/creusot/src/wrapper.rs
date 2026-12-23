use std::fmt;
use std::ops::Deref;
use std::str::FromStr;
use std::time::{Duration as StdDuration, SystemTime};

// creusot:begin
#[cfg(creusot)]
#[allow(unused_imports)]
use creusot_std::prelude::{check, ensures, logic, pearlite, DeepModel, Int, View};
// creusot:end
use crate::date::{self, format_rfc3339, parse_rfc3339_weak};
use crate::duration::{self, format_duration, parse_duration};

/// A wrapper for duration that has `FromStr` implementation
///
/// This is useful if you want to use it somewhere where `FromStr` is
/// expected.
///
/// See `parse_duration` for the description of the format.
///
/// # Example
///
/// ```
/// use std::time::Duration;
/// let x: Duration;
/// x = "12h 5min 2ns".parse::<humantime::Duration>().unwrap().into();
/// assert_eq!(x, Duration::new(12*3600 + 5*60, 2))
/// ```
///
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Duration(StdDuration);

// creusot:begin
// Creusot-only stand-in for `Timestamp`: the same single `SystemTime` field, without the
// release derives. Creusot 0.14's `PartialEq`/`PartialOrd` models require a `DeepModel` for
// `SystemTime`, which creusot-std does not provide and the orphan rule forbids adding here.
// The release definition below is compiled only outside `cfg(creusot)`.
#[cfg(creusot)]
#[allow(missing_docs, missing_debug_implementations)]
#[derive(Clone, Copy)]
pub struct Timestamp(SystemTime);

// creusot:end
/// A wrapper for SystemTime that has `FromStr` implementation
///
/// This is useful if you want to use it somewhere where `FromStr` is
/// expected.
///
/// See `parse_rfc3339_weak` for the description of the format. The "weak"
/// format is used as it's more pemissive for human input as this is the
/// expected use of the type (e.g. command-line parsing).
///
/// # Example
///
/// ```
/// use std::time::SystemTime;
/// let x: SystemTime;
/// x = "2018-02-16T00:31:37Z".parse::<humantime::Timestamp>().unwrap().into();
/// assert_eq!(humantime::format_rfc3339(x).to_string(), "2018-02-16T00:31:37Z");
/// ```
///
#[cfg_attr(creusot, cfg(any()))]
#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Timestamp(SystemTime);

// creusot:begin
#[cfg(creusot)]
impl View for Duration {
    type ViewTy = Int;
    #[logic(open(self))]
    fn view(self) -> Int {
        pearlite! { self.0@ }
    }
}

// Required by Creusot's `PartialEq`/`PartialOrd` trait models for the derived impls.
#[cfg(creusot)]
impl DeepModel for Duration {
    type DeepModelTy = Int;
    #[logic(open(self))]
    fn deep_model(self) -> Int {
        pearlite! { self.0.deep_model() }
    }
}

// creusot:end
impl Duration {
    /// Create a new instance from a [`StdDuration`]. This can be used in a `const` context.
    ///
    /// ```rust
    /// # use humantime::Duration;
    /// const DEFAULT_TIMEOUT: Duration = Duration::new(core::time::Duration::from_secs(60));
    /// ```
    #[cfg_attr(creusot, ensures(result.0 == value && result@ == value@))]
    pub const fn new(value: StdDuration) -> Self {
        Self(value)
    }
}

impl AsRef<StdDuration> for Duration {
    #[cfg_attr(creusot, ensures(*result == self.0))]
    fn as_ref(&self) -> &StdDuration {
        &self.0
    }
}

impl Deref for Duration {
    type Target = StdDuration;
    #[cfg_attr(creusot, check(ghost))]
    #[cfg_attr(creusot, ensures(*result == self.0))]
    fn deref(&self) -> &StdDuration {
        &self.0
    }
}

impl From<Duration> for StdDuration {
    #[cfg_attr(creusot, ensures(result == val.0 && result@ == val@))]
    fn from(val: Duration) -> Self {
        val.0
    }
}

impl From<StdDuration> for Duration {
    #[cfg_attr(creusot, ensures(result.0 == dur && result@ == dur@))]
    fn from(dur: StdDuration) -> Duration {
        Duration(dur)
    }
}

impl FromStr for Duration {
    type Err = duration::Error;
    #[cfg_attr(creusot, creusot::no_translate)]
    fn from_str(s: &str) -> Result<Duration, Self::Err> {
        parse_duration(s).map(Duration)
    }
}

impl fmt::Display for Duration {
    #[cfg_attr(creusot, creusot::no_translate)]
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        format_duration(self.0).fmt(f)
    }
}

impl AsRef<SystemTime> for Timestamp {
    #[cfg_attr(creusot, ensures(*result == self.0))]
    fn as_ref(&self) -> &SystemTime {
        &self.0
    }
}

impl Deref for Timestamp {
    type Target = SystemTime;
    #[cfg_attr(creusot, check(ghost))]
    #[cfg_attr(creusot, ensures(*result == self.0))]
    fn deref(&self) -> &SystemTime {
        &self.0
    }
}

impl From<Timestamp> for SystemTime {
    #[cfg_attr(creusot, ensures(result == val.0))]
    fn from(val: Timestamp) -> Self {
        val.0
    }
}

impl From<SystemTime> for Timestamp {
    #[cfg_attr(creusot, ensures(result.0 == dur))]
    fn from(dur: SystemTime) -> Timestamp {
        Timestamp(dur)
    }
}

impl FromStr for Timestamp {
    type Err = date::Error;
    #[cfg_attr(creusot, creusot::no_translate)]
    fn from_str(s: &str) -> Result<Timestamp, Self::Err> {
        parse_rfc3339_weak(s).map(Timestamp)
    }
}

#[cfg_attr(creusot, cfg(any()))]
impl fmt::Display for Timestamp {
    #[cfg_attr(creusot, creusot::no_translate)]
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        format_rfc3339(self.0).fmt(f)
    }
}
