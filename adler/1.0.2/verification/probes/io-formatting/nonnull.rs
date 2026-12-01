// Type-only minimizer for io::Error -> Repr -> NonNull dependency boundary.
pub fn passthrough(ptr: core::ptr::NonNull<()>) -> core::ptr::NonNull<()> {
    ptr
}
