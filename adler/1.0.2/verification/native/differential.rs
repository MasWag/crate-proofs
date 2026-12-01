extern crate adler_release;
extern crate adler_adapted;
fn scalar(seed:u32, bytes:&[u8])->u32 {
 let mut a=(seed&65535)%65521; let mut b=(seed>>16)%65521;
 for &x in bytes {a=(a+u32::from(x))%65521;b=(b+a)%65521;}
 b*65536+a
}
#[test]
fn release_adaptation_scalar_and_splits() {
 for &seed in &[0,1,0xffffffff,0xfff0fff0,0xfff1fff1,0x12345678] {
 for &n in &[0,1,2,3,4,5,221,22207,22208,22209,44416,44419,100000] {
 let data:Vec<u8>=(0..n).map(|i| ((i*137+255)%256) as u8).collect();
 let mut orig=adler_release::Adler32::from_checksum(seed);
 let mut adapted=adler_adapted::Adler32::from_checksum(seed);
 orig.write_slice(&data);adapted.write_slice(&data);
 assert_eq!(orig.checksum(),scalar(seed,&data));assert_eq!(orig.checksum(),adapted.checksum());
 for &cut in &[0,n/2,n] {let mut s=adler_release::Adler32::from_checksum(seed);s.write_slice(&data[..cut]);s.write_slice(&data[cut..]);assert_eq!(s.checksum(),orig.checksum());}
 }}
}
