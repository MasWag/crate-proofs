use ipnetwork::{Ipv4Network, Ipv6Network};
use std::net::{Ipv4Addr, Ipv6Addr};

#[test]
fn zero_prefix_endpoint() {
    let v4: Ipv4Network = "0.0.0.0/0".parse().unwrap();
    let v6: Ipv6Network = "::/0".parse().unwrap();
    assert!(v4.contains(Ipv4Addr::from(u32::MAX)));
    assert!(v6.contains(Ipv6Addr::from(u128::MAX)));
    assert_eq!(v4.nth(u32::MAX), None);
    assert_eq!(v6.nth(u128::MAX), None);
    assert_eq!(v4.nth(u32::MAX-1), Some(Ipv4Addr::from(u32::MAX-1)));
    assert_eq!(v6.nth(u128::MAX-1), Some(Ipv6Addr::from(u128::MAX-1)));
}
