# humantime 2.4.0 default-profile API inventory

The complete public API ledger (all profiles) is [../adapted/api-inventory.md](../adapted/api-inventory.md). This profile proves, on unchanged release bodies: `TimestampError: PartialEq::eq` (`HumantimeDefaultProofs.timestampErrorEq`), `TimestampError: Clone::clone` (`HumantimeDefaultProofs.timestampErrorClone`) and the private helper `date::is_leap_year` (`HumantimeDefaultProofs.isLeapYear`). Every other item is proved only for its adapted rewrite, refuted, or excluded with the reason given there.
