import CloneProofs.C8L0.Funs
import CloneProofs.D8L0.Funs
import CloneProofs.C8L1.Funs
import CloneProofs.D8L1.Funs
import CloneProofs.C8L16.Funs
import CloneProofs.D8L16.Funs
import CloneProofs.C16L0.Funs
import CloneProofs.D16L0.Funs
import CloneProofs.C16L1.Funs
import CloneProofs.D16L1.Funs
import CloneProofs.C16L16.Funs
import CloneProofs.D16L16.Funs
import CloneProofs.C32L0.Funs
import CloneProofs.D32L0.Funs
import CloneProofs.C32L1.Funs
import CloneProofs.D32L1.Funs
import CloneProofs.C32L16.Funs
import CloneProofs.D32L16.Funs
import CloneProofs.C64L0.Funs
import CloneProofs.D64L0.Funs
import CloneProofs.C64L1.Funs
import CloneProofs.D64L1.Funs
import CloneProofs.C64L16.Funs
import CloneProofs.D64L16.Funs
import CloneProofs.C128L0.Funs
import CloneProofs.D128L0.Funs
import CloneProofs.C128L1.Funs
import CloneProofs.D128L1.Funs
import CloneProofs.C128L16.Funs
import CloneProofs.D128L16.Funs

namespace CloneProofs

theorem c8l0_clone (src : C8L0.crc.CrcU8Table0) :
    C8L0.crc.CrcU8Table0.Insts.CoreCloneClone.clone src = .ok src := by
  simp [C8L0.crc.CrcU8Table0.Insts.CoreCloneClone.clone,
    C8L0.SharedStaticAlgorithmU8.Insts.CoreCloneClone.clone,
    ArrayArrayU82560.Insts.CoreCloneClone.clone]

theorem c8l0_clone_from (dst src : C8L0.crc.CrcU8Table0) :
    C8L0.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact c8l0_clone src

theorem d8l0_clone (src : D8L0.crc.DigestU8Table0) :
    D8L0.crc.DigestU8Table0.Insts.CoreCloneClone.clone src = .ok src := by
  simp [D8L0.crc.DigestU8Table0.Insts.CoreCloneClone.clone,
    D8L0.SharedStaticCrcU8Table0.Insts.CoreCloneClone.clone,
    Aeneas.Std.lift]

theorem d8l0_clone_from (dst src : D8L0.crc.DigestU8Table0) :
    D8L0.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact d8l0_clone src

theorem c8l1_clone (src : C8L1.crc.CrcU8Table1) :
    C8L1.crc.CrcU8Table1.Insts.CoreCloneClone.clone src = .ok src := by
  simp [C8L1.crc.CrcU8Table1.Insts.CoreCloneClone.clone,
    C8L1.SharedStaticAlgorithmU8.Insts.CoreCloneClone.clone,
    ArrayArrayU82561.Insts.CoreCloneClone.clone]

theorem c8l1_clone_from (dst src : C8L1.crc.CrcU8Table1) :
    C8L1.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact c8l1_clone src

theorem d8l1_clone (src : D8L1.crc.DigestU8Table1) :
    D8L1.crc.DigestU8Table1.Insts.CoreCloneClone.clone src = .ok src := by
  simp [D8L1.crc.DigestU8Table1.Insts.CoreCloneClone.clone,
    D8L1.SharedStaticCrcU8Table1.Insts.CoreCloneClone.clone,
    Aeneas.Std.lift]

theorem d8l1_clone_from (dst src : D8L1.crc.DigestU8Table1) :
    D8L1.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact d8l1_clone src

theorem c8l16_clone (src : C8L16.crc.CrcU8Table16) :
    C8L16.crc.CrcU8Table16.Insts.CoreCloneClone.clone src = .ok src := by
  simp [C8L16.crc.CrcU8Table16.Insts.CoreCloneClone.clone,
    C8L16.SharedStaticAlgorithmU8.Insts.CoreCloneClone.clone,
    ArrayArrayU825616.Insts.CoreCloneClone.clone]

theorem c8l16_clone_from (dst src : C8L16.crc.CrcU8Table16) :
    C8L16.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact c8l16_clone src

theorem d8l16_clone (src : D8L16.crc.DigestU8Table16) :
    D8L16.crc.DigestU8Table16.Insts.CoreCloneClone.clone src = .ok src := by
  simp [D8L16.crc.DigestU8Table16.Insts.CoreCloneClone.clone,
    D8L16.SharedStaticCrcU8Table16.Insts.CoreCloneClone.clone,
    Aeneas.Std.lift]

theorem d8l16_clone_from (dst src : D8L16.crc.DigestU8Table16) :
    D8L16.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact d8l16_clone src

theorem c16l0_clone (src : C16L0.crc.CrcU16Table0) :
    C16L0.crc.CrcU16Table0.Insts.CoreCloneClone.clone src = .ok src := by
  simp [C16L0.crc.CrcU16Table0.Insts.CoreCloneClone.clone,
    C16L0.SharedStaticAlgorithmU16.Insts.CoreCloneClone.clone,
    ArrayArrayU162560.Insts.CoreCloneClone.clone]

theorem c16l0_clone_from (dst src : C16L0.crc.CrcU16Table0) :
    C16L0.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact c16l0_clone src

theorem d16l0_clone (src : D16L0.crc.DigestU16Table0) :
    D16L0.crc.DigestU16Table0.Insts.CoreCloneClone.clone src = .ok src := by
  simp [D16L0.crc.DigestU16Table0.Insts.CoreCloneClone.clone,
    D16L0.SharedStaticCrcU16Table0.Insts.CoreCloneClone.clone,
    Aeneas.Std.lift]

theorem d16l0_clone_from (dst src : D16L0.crc.DigestU16Table0) :
    D16L0.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact d16l0_clone src

theorem c16l1_clone (src : C16L1.crc.CrcU16Table1) :
    C16L1.crc.CrcU16Table1.Insts.CoreCloneClone.clone src = .ok src := by
  simp [C16L1.crc.CrcU16Table1.Insts.CoreCloneClone.clone,
    C16L1.SharedStaticAlgorithmU16.Insts.CoreCloneClone.clone,
    ArrayArrayU162561.Insts.CoreCloneClone.clone]

theorem c16l1_clone_from (dst src : C16L1.crc.CrcU16Table1) :
    C16L1.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact c16l1_clone src

theorem d16l1_clone (src : D16L1.crc.DigestU16Table1) :
    D16L1.crc.DigestU16Table1.Insts.CoreCloneClone.clone src = .ok src := by
  simp [D16L1.crc.DigestU16Table1.Insts.CoreCloneClone.clone,
    D16L1.SharedStaticCrcU16Table1.Insts.CoreCloneClone.clone,
    Aeneas.Std.lift]

theorem d16l1_clone_from (dst src : D16L1.crc.DigestU16Table1) :
    D16L1.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact d16l1_clone src

theorem c16l16_clone (src : C16L16.crc.CrcU16Table16) :
    C16L16.crc.CrcU16Table16.Insts.CoreCloneClone.clone src = .ok src := by
  simp [C16L16.crc.CrcU16Table16.Insts.CoreCloneClone.clone,
    C16L16.SharedStaticAlgorithmU16.Insts.CoreCloneClone.clone,
    ArrayArrayU1625616.Insts.CoreCloneClone.clone]

theorem c16l16_clone_from (dst src : C16L16.crc.CrcU16Table16) :
    C16L16.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact c16l16_clone src

theorem d16l16_clone (src : D16L16.crc.DigestU16Table16) :
    D16L16.crc.DigestU16Table16.Insts.CoreCloneClone.clone src = .ok src := by
  simp [D16L16.crc.DigestU16Table16.Insts.CoreCloneClone.clone,
    D16L16.SharedStaticCrcU16Table16.Insts.CoreCloneClone.clone,
    Aeneas.Std.lift]

theorem d16l16_clone_from (dst src : D16L16.crc.DigestU16Table16) :
    D16L16.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact d16l16_clone src

theorem c32l0_clone (src : C32L0.crc.CrcU32Table0) :
    C32L0.crc.CrcU32Table0.Insts.CoreCloneClone.clone src = .ok src := by
  simp [C32L0.crc.CrcU32Table0.Insts.CoreCloneClone.clone,
    C32L0.SharedStaticAlgorithmU32.Insts.CoreCloneClone.clone,
    ArrayArrayU322560.Insts.CoreCloneClone.clone]

theorem c32l0_clone_from (dst src : C32L0.crc.CrcU32Table0) :
    C32L0.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact c32l0_clone src

theorem d32l0_clone (src : D32L0.crc.DigestU32Table0) :
    D32L0.crc.DigestU32Table0.Insts.CoreCloneClone.clone src = .ok src := by
  simp [D32L0.crc.DigestU32Table0.Insts.CoreCloneClone.clone,
    D32L0.SharedStaticCrcU32Table0.Insts.CoreCloneClone.clone,
    Aeneas.Std.lift]

theorem d32l0_clone_from (dst src : D32L0.crc.DigestU32Table0) :
    D32L0.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact d32l0_clone src

theorem c32l1_clone (src : C32L1.crc.CrcU32Table1) :
    C32L1.crc.CrcU32Table1.Insts.CoreCloneClone.clone src = .ok src := by
  simp [C32L1.crc.CrcU32Table1.Insts.CoreCloneClone.clone,
    C32L1.SharedStaticAlgorithmU32.Insts.CoreCloneClone.clone,
    ArrayArrayU322561.Insts.CoreCloneClone.clone]

theorem c32l1_clone_from (dst src : C32L1.crc.CrcU32Table1) :
    C32L1.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact c32l1_clone src

theorem d32l1_clone (src : D32L1.crc.DigestU32Table1) :
    D32L1.crc.DigestU32Table1.Insts.CoreCloneClone.clone src = .ok src := by
  simp [D32L1.crc.DigestU32Table1.Insts.CoreCloneClone.clone,
    D32L1.SharedStaticCrcU32Table1.Insts.CoreCloneClone.clone,
    Aeneas.Std.lift]

theorem d32l1_clone_from (dst src : D32L1.crc.DigestU32Table1) :
    D32L1.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact d32l1_clone src

theorem c32l16_clone (src : C32L16.crc.CrcU32Table16) :
    C32L16.crc.CrcU32Table16.Insts.CoreCloneClone.clone src = .ok src := by
  simp [C32L16.crc.CrcU32Table16.Insts.CoreCloneClone.clone,
    C32L16.SharedStaticAlgorithmU32.Insts.CoreCloneClone.clone,
    ArrayArrayU3225616.Insts.CoreCloneClone.clone]

theorem c32l16_clone_from (dst src : C32L16.crc.CrcU32Table16) :
    C32L16.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact c32l16_clone src

theorem d32l16_clone (src : D32L16.crc.DigestU32Table16) :
    D32L16.crc.DigestU32Table16.Insts.CoreCloneClone.clone src = .ok src := by
  simp [D32L16.crc.DigestU32Table16.Insts.CoreCloneClone.clone,
    D32L16.SharedStaticCrcU32Table16.Insts.CoreCloneClone.clone,
    Aeneas.Std.lift]

theorem d32l16_clone_from (dst src : D32L16.crc.DigestU32Table16) :
    D32L16.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact d32l16_clone src

theorem c64l0_clone (src : C64L0.crc.CrcU64Table0) :
    C64L0.crc.CrcU64Table0.Insts.CoreCloneClone.clone src = .ok src := by
  simp [C64L0.crc.CrcU64Table0.Insts.CoreCloneClone.clone,
    C64L0.SharedStaticAlgorithmU64.Insts.CoreCloneClone.clone,
    ArrayArrayU642560.Insts.CoreCloneClone.clone]

theorem c64l0_clone_from (dst src : C64L0.crc.CrcU64Table0) :
    C64L0.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact c64l0_clone src

theorem d64l0_clone (src : D64L0.crc.DigestU64Table0) :
    D64L0.crc.DigestU64Table0.Insts.CoreCloneClone.clone src = .ok src := by
  simp [D64L0.crc.DigestU64Table0.Insts.CoreCloneClone.clone,
    D64L0.SharedStaticCrcU64Table0.Insts.CoreCloneClone.clone,
    Aeneas.Std.lift]

theorem d64l0_clone_from (dst src : D64L0.crc.DigestU64Table0) :
    D64L0.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact d64l0_clone src

theorem c64l1_clone (src : C64L1.crc.CrcU64Table1) :
    C64L1.crc.CrcU64Table1.Insts.CoreCloneClone.clone src = .ok src := by
  simp [C64L1.crc.CrcU64Table1.Insts.CoreCloneClone.clone,
    C64L1.SharedStaticAlgorithmU64.Insts.CoreCloneClone.clone,
    ArrayArrayU642561.Insts.CoreCloneClone.clone]

theorem c64l1_clone_from (dst src : C64L1.crc.CrcU64Table1) :
    C64L1.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact c64l1_clone src

theorem d64l1_clone (src : D64L1.crc.DigestU64Table1) :
    D64L1.crc.DigestU64Table1.Insts.CoreCloneClone.clone src = .ok src := by
  simp [D64L1.crc.DigestU64Table1.Insts.CoreCloneClone.clone,
    D64L1.SharedStaticCrcU64Table1.Insts.CoreCloneClone.clone,
    Aeneas.Std.lift]

theorem d64l1_clone_from (dst src : D64L1.crc.DigestU64Table1) :
    D64L1.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact d64l1_clone src

theorem c64l16_clone (src : C64L16.crc.CrcU64Table16) :
    C64L16.crc.CrcU64Table16.Insts.CoreCloneClone.clone src = .ok src := by
  simp [C64L16.crc.CrcU64Table16.Insts.CoreCloneClone.clone,
    C64L16.SharedStaticAlgorithmU64.Insts.CoreCloneClone.clone,
    ArrayArrayU6425616.Insts.CoreCloneClone.clone]

theorem c64l16_clone_from (dst src : C64L16.crc.CrcU64Table16) :
    C64L16.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact c64l16_clone src

theorem d64l16_clone (src : D64L16.crc.DigestU64Table16) :
    D64L16.crc.DigestU64Table16.Insts.CoreCloneClone.clone src = .ok src := by
  simp [D64L16.crc.DigestU64Table16.Insts.CoreCloneClone.clone,
    D64L16.SharedStaticCrcU64Table16.Insts.CoreCloneClone.clone,
    Aeneas.Std.lift]

theorem d64l16_clone_from (dst src : D64L16.crc.DigestU64Table16) :
    D64L16.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact d64l16_clone src

theorem c128l0_clone (src : C128L0.crc.CrcU128Table0) :
    C128L0.crc.CrcU128Table0.Insts.CoreCloneClone.clone src = .ok src := by
  simp [C128L0.crc.CrcU128Table0.Insts.CoreCloneClone.clone,
    C128L0.SharedStaticAlgorithmU128.Insts.CoreCloneClone.clone,
    ArrayArrayU1282560.Insts.CoreCloneClone.clone]

theorem c128l0_clone_from (dst src : C128L0.crc.CrcU128Table0) :
    C128L0.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact c128l0_clone src

theorem d128l0_clone (src : D128L0.crc.DigestU128Table0) :
    D128L0.crc.DigestU128Table0.Insts.CoreCloneClone.clone src = .ok src := by
  simp [D128L0.crc.DigestU128Table0.Insts.CoreCloneClone.clone,
    D128L0.SharedStaticCrcU128Table0.Insts.CoreCloneClone.clone,
    Aeneas.Std.lift]

theorem d128l0_clone_from (dst src : D128L0.crc.DigestU128Table0) :
    D128L0.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact d128l0_clone src

theorem c128l1_clone (src : C128L1.crc.CrcU128Table1) :
    C128L1.crc.CrcU128Table1.Insts.CoreCloneClone.clone src = .ok src := by
  simp [C128L1.crc.CrcU128Table1.Insts.CoreCloneClone.clone,
    C128L1.SharedStaticAlgorithmU128.Insts.CoreCloneClone.clone,
    ArrayArrayU1282561.Insts.CoreCloneClone.clone]

theorem c128l1_clone_from (dst src : C128L1.crc.CrcU128Table1) :
    C128L1.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact c128l1_clone src

theorem d128l1_clone (src : D128L1.crc.DigestU128Table1) :
    D128L1.crc.DigestU128Table1.Insts.CoreCloneClone.clone src = .ok src := by
  simp [D128L1.crc.DigestU128Table1.Insts.CoreCloneClone.clone,
    D128L1.SharedStaticCrcU128Table1.Insts.CoreCloneClone.clone,
    Aeneas.Std.lift]

theorem d128l1_clone_from (dst src : D128L1.crc.DigestU128Table1) :
    D128L1.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact d128l1_clone src

theorem c128l16_clone (src : C128L16.crc.CrcU128Table16) :
    C128L16.crc.CrcU128Table16.Insts.CoreCloneClone.clone src = .ok src := by
  simp [C128L16.crc.CrcU128Table16.Insts.CoreCloneClone.clone,
    C128L16.SharedStaticAlgorithmU128.Insts.CoreCloneClone.clone,
    ArrayArrayU12825616.Insts.CoreCloneClone.clone]

theorem c128l16_clone_from (dst src : C128L16.crc.CrcU128Table16) :
    C128L16.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact c128l16_clone src

theorem d128l16_clone (src : D128L16.crc.DigestU128Table16) :
    D128L16.crc.DigestU128Table16.Insts.CoreCloneClone.clone src = .ok src := by
  simp [D128L16.crc.DigestU128Table16.Insts.CoreCloneClone.clone,
    D128L16.SharedStaticCrcU128Table16.Insts.CoreCloneClone.clone,
    Aeneas.Std.lift]

theorem d128l16_clone_from (dst src : D128L16.crc.DigestU128Table16) :
    D128L16.core.clone.Clone.clone_from.default dst src = .ok src := by
  exact d128l16_clone src

end CloneProofs
