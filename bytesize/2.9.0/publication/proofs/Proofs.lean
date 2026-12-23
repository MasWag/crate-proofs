import Bytesize

open Aeneas Aeneas.Std bytesize
namespace ByteSizeProofs

theorem b_spec (size : U64) : ByteSize.b size = Result.ok size := rfl

theorem as_u64_spec (size : ByteSize) : ByteSize.as_u64 size = Result.ok size := rfl

theorem is_zero_spec (size : ByteSize) :
    ByteSize.is_zero size = Result.ok (decide (size.val = 0)) := by
  simp only [ByteSize.is_zero, Result.ok.injEq, decide_eq_decide]
  constructor
  · intro h; simpa [h]
  · intro h; apply UScalar.eq_of_val_eq; simpa using h

theorem kb_spec (size : U64) (h : size.val * 1000 < 2 ^ 64) :
    ByteSize.kb size ⦃ result => result.val = size.val * 1000 ⦄ := by
  simpa [ByteSize.kb, KB] using
    (U64.mul_spec (x := size) (y := 1000#u64) (by scalar_tac))

theorem kib_spec (size : U64) (h : size.val * 1024 < 2 ^ 64) :
    ByteSize.kib size ⦃ result => result.val = size.val * 1024 ⦄ := by
  simpa [ByteSize.kib, KIB] using
    (U64.mul_spec (x := size) (y := 1024#u64) (by scalar_tac))

theorem mb_spec (size : U64) (h : size.val * 1000000 < 2 ^ 64) :
    ByteSize.mb size ⦃ result => result.val = size.val * 1000000 ⦄ := by
  simpa [ByteSize.mb, MB] using
    (U64.mul_spec (x := size) (y := 1000000#u64) (by scalar_tac))

theorem mib_spec (size : U64) (h : size.val * 1048576 < 2 ^ 64) :
    ByteSize.mib size ⦃ result => result.val = size.val * 1048576 ⦄ := by
  simpa [ByteSize.mib, MIB] using
    (U64.mul_spec (x := size) (y := 1048576#u64) (by scalar_tac))

theorem gb_spec (size : U64) (h : size.val * 1000000000 < 2 ^ 64) :
    ByteSize.gb size ⦃ result => result.val = size.val * 1000000000 ⦄ := by
  simpa [ByteSize.gb, GB] using
    (U64.mul_spec (x := size) (y := 1000000000#u64) (by scalar_tac))

theorem gib_spec (size : U64) (h : size.val * 1073741824 < 2 ^ 64) :
    ByteSize.gib size ⦃ result => result.val = size.val * 1073741824 ⦄ := by
  simpa [ByteSize.gib, GIB] using
    (U64.mul_spec (x := size) (y := 1073741824#u64) (by scalar_tac))

theorem tb_spec (size : U64) (h : size.val * 1000000000000 < 2 ^ 64) :
    ByteSize.tb size ⦃ result => result.val = size.val * 1000000000000 ⦄ := by
  simpa [ByteSize.tb, TB] using
    (U64.mul_spec (x := size) (y := 1000000000000#u64) (by scalar_tac))

theorem tib_spec (size : U64) (h : size.val * 1099511627776 < 2 ^ 64) :
    ByteSize.tib size ⦃ result => result.val = size.val * 1099511627776 ⦄ := by
  simpa [ByteSize.tib, TIB] using
    (U64.mul_spec (x := size) (y := 1099511627776#u64) (by scalar_tac))

theorem pb_spec (size : U64) (h : size.val * 1000000000000000 < 2 ^ 64) :
    ByteSize.pb size ⦃ result => result.val = size.val * 1000000000000000 ⦄ := by
  simpa [ByteSize.pb, PB] using
    (U64.mul_spec (x := size) (y := 1000000000000000#u64) (by scalar_tac))

theorem pib_spec (size : U64) (h : size.val * 1125899906842624 < 2 ^ 64) :
    ByteSize.pib size ⦃ result => result.val = size.val * 1125899906842624 ⦄ := by
  simpa [ByteSize.pib, PIB] using
    (U64.mul_spec (x := size) (y := 1125899906842624#u64) (by scalar_tac))

theorem eb_spec (size : U64) (h : size.val * 1000000000000000000 < 2 ^ 64) :
    ByteSize.eb size ⦃ result => result.val = size.val * 1000000000000000000 ⦄ := by
  simpa [ByteSize.eb, EB] using
    (U64.mul_spec (x := size) (y := 1000000000000000000#u64) (by scalar_tac))

theorem eib_spec (size : U64) (h : size.val * 1152921504606846976 < 2 ^ 64) :
    ByteSize.eib size ⦃ result => result.val = size.val * 1152921504606846976 ⦄ := by
  simpa [ByteSize.eib, EIB] using
    (U64.mul_spec (x := size) (y := 1152921504606846976#u64) (by scalar_tac))

def unitBytes : parse.Unit → Nat
  | .Byte => 1
  | .KiloByte => 1000
  | .MegaByte => 1000000
  | .GigaByte => 1000000000
  | .TeraByte => 1000000000000
  | .PetaByte => 1000000000000000
  | .ExaByte => 1000000000000000000
  | .KibiByte => 1024
  | .MebiByte => 1048576
  | .GibiByte => 1073741824
  | .TebiByte => 1099511627776
  | .PebiByte => 1125899906842624
  | .ExbiByte => 1152921504606846976

theorem unit_bytes_spec (unit : parse.Unit) :
    ∃ result, parse.Unit.bytes unit = Result.ok result ∧ result.val = unitBytes unit := by
  cases unit <;>
    simp [parse.Unit.bytes, parse.Unit.factor, unitBytes,
      KB, MB, GB, TB, PB, EB, KIB, MIB, GIB, TIB, PIB, EIB]

theorem from_unit_checked_spec (count : U64) (unit : parse.Unit) :
    ∃ result, ByteSize.from_unit_checked count unit = Result.ok result ∧
      result.map UScalar.val =
        if count.val * unitBytes unit < 2 ^ 64 then some (count.val * unitBytes unit)
        else none := by
  obtain ⟨factor, hfactor, hval⟩ := unit_bytes_spec unit
  have hc := U64.checked_mul_bv_spec count factor
  unfold ByteSize.from_unit_checked
  rw [hfactor]
  simp only [Aeneas.Std.bind_tc_ok, lift]
  cases h : U64.checked_mul count factor <;> simp_all [U64.max, U64.numBits] <;> omega

theorem checked_add_spec (self : ByteSize) (rhs : ByteSize) :
    ∃ result, ByteSize.checked_add self rhs = Result.ok result ∧
      result.map UScalar.val =
        if self.val + rhs.val < 2 ^ 64 then some (self.val + rhs.val) else none := by
  have hc := U64.checked_add_bv_spec self rhs
  unfold ByteSize.checked_add
  simp only [lift, Aeneas.Std.bind_tc_ok]
  cases h : U64.checked_add self rhs <;> simp_all [U64.max, U64.numBits] <;> omega

theorem checked_sub_spec (self : ByteSize) (rhs : ByteSize) :
    ∃ result, ByteSize.checked_sub self rhs = Result.ok result ∧
      result.map UScalar.val =
        if rhs.val ≤ self.val then some (self.val - rhs.val) else none := by
  have hc := U64.checked_sub_bv_spec self rhs
  unfold ByteSize.checked_sub
  simp only [lift, Aeneas.Std.bind_tc_ok]
  cases h : U64.checked_sub self rhs <;> simp_all [U64.max, U64.numBits] <;> omega

theorem checked_mul_spec (self : ByteSize) (rhs : U64) :
    ∃ result, ByteSize.checked_mul self rhs = Result.ok result ∧
      result.map UScalar.val =
        if self.val * rhs.val < 2 ^ 64 then some (self.val * rhs.val) else none := by
  have hc := U64.checked_mul_bv_spec self rhs
  unfold ByteSize.checked_mul
  simp only [lift, Aeneas.Std.bind_tc_ok]
  cases h : U64.checked_mul self rhs <;> simp_all [U64.max, U64.numBits] <;> omega

theorem checked_div_spec (self : ByteSize) (rhs : U64) :
    ∃ result, ByteSize.checked_div self rhs = Result.ok result ∧
      result.map UScalar.val =
        if rhs.val ≠ 0 then some (self.val / rhs.val) else none := by
  have hc := U64.checked_div_bv_spec self rhs
  unfold ByteSize.checked_div
  simp only [lift, Aeneas.Std.bind_tc_ok]
  cases h : U64.checked_div self rhs <;> simp_all [U64.max, U64.numBits] <;> omega


theorem saturating_add_spec (self rhs : ByteSize) :
    ByteSize.saturating_add self rhs ⦃ result =>
      result.val = min (2 ^ 64 - 1) (self.val + rhs.val) ⦄ := by
  simp [ByteSize.saturating_add, Aeneas.Std.lift, core.num.U64.saturating_add,
    UScalar.saturating_add, U64.max, U64.numBits]
  change _ % 18446744073709551616 = _
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (min_le_left ..) (by decide))

theorem saturating_sub_spec (self rhs : ByteSize) :
    ByteSize.saturating_sub self rhs ⦃ result => result.val = self.val - rhs.val ⦄ := by
  simp [ByteSize.saturating_sub, Aeneas.Std.lift, core.num.U64.saturating_sub,
    UScalar.saturating_sub, U64.numBits]
  change _ % 18446744073709551616 = _
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le ..) (by scalar_tac))

end ByteSizeProofs
