import Satisfiable
import Subset
example : SubsetSpecs.is_subset_spec := SubsetProofs.is_subset
example : SubsetSpecs.is_superset_spec := SubsetProofs.is_superset
#print axioms SubsetProofs.is_subset
#print axioms SubsetProofs.is_superset
#print axioms SubsetProofs.u8_contracts
#print axioms SubsetProofs.u16_contracts
#print axioms SubsetProofs.u32_contracts
#print axioms SubsetProofs.u64_contracts
#print axioms SubsetProofs.usize_contracts
#print axioms BitSetSat.lawfulU32_satisfiable
