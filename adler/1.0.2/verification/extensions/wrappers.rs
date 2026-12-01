
pub fn verify_clone_from(dst: &mut Adler32, src: &Adler32) { Clone::clone_from(dst,src); }
pub fn verify_write_u8(dst: &mut Adler32, value: u8) { Hasher::write_u8(dst,value); }
pub fn verify_write_u16(dst: &mut Adler32, value: u16) { Hasher::write_u16(dst,value); }
pub fn verify_write_u32(dst: &mut Adler32, value: u32) { Hasher::write_u32(dst,value); }
pub fn verify_write_u64(dst: &mut Adler32, value: u64) { Hasher::write_u64(dst,value); }
pub fn verify_write_u128(dst: &mut Adler32, value: u128) { Hasher::write_u128(dst,value); }
pub fn verify_write_usize(dst: &mut Adler32, value: usize) { Hasher::write_usize(dst,value); }
pub fn verify_write_i8(dst: &mut Adler32, value: i8) { Hasher::write_i8(dst,value); }
pub fn verify_write_i16(dst: &mut Adler32, value: i16) { Hasher::write_i16(dst,value); }
pub fn verify_write_i32(dst: &mut Adler32, value: i32) { Hasher::write_i32(dst,value); }
pub fn verify_write_i64(dst: &mut Adler32, value: i64) { Hasher::write_i64(dst,value); }
pub fn verify_write_i128(dst: &mut Adler32, value: i128) { Hasher::write_i128(dst,value); }
pub fn verify_write_isize(dst: &mut Adler32, value: isize) { Hasher::write_isize(dst,value); }
