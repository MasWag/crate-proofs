# Copying CRC state

For each word in u8, u16, u32, u64 and u128, and each lane count in
0, 1 and 16, select Crc and Digest with Table of that lane count.
Select only static CRC references for Digest. Require the actual derived
clone to return success with every field equal to the source value.
Require the default clone_from to return success with the updated
destination equal to the source, independently of its old value.
These are value equalities in the extracted model. No valid algorithm
premise is necessary for copying. Pointer identity, destructor behavior,
arbitrary lifetimes and checksum correctness are outside these claims.
Treat cloning a nested array of Copy integers as an external identity
operation. Record any recovery of erased lifetimes before extraction.
