module

public import Descartes.Segments.Part07

public section

/-! Closed computations in disjoint residue classes, checked by kernel reduction. -/
namespace Descartes.Search

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

set_option Elab.async false

theorem piece16_62 : verify 100000000 176400 83 62 = true := by decide +kernel
theorem piece16_63 : verify 100000000 176400 83 63 = true := by decide +kernel
theorem piece16_64 : verify 100000000 176400 83 64 = true := by decide +kernel
theorem piece16_65 : verify 100000000 176400 83 65 = true := by decide +kernel
theorem piece16_67 : verify 100000000 176400 83 67 = true := by decide +kernel
theorem piece16_69 : verify 100000000 176400 83 69 = true := by decide +kernel
theorem piece16_70 : verify 100000000 176400 83 70 = true := by decide +kernel
theorem piece16_71 : verify 100000000 176400 83 71 = true := by decide +kernel

end Descartes.Search
