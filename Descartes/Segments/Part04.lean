module

public import Descartes.Segments.Part03

public section

/-! Closed computations in disjoint residue classes, checked by kernel reduction. -/
namespace Descartes.Search

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

set_option Elab.async false

theorem piece16_26 : verify 100000000 176400 83 26 = true := by decide +kernel
theorem piece16_27 : verify 100000000 176400 83 27 = true := by decide +kernel
theorem piece16_28 : verify 100000000 176400 83 28 = true := by decide +kernel
theorem piece16_29 : verify 100000000 176400 83 29 = true := by decide +kernel
theorem piece16_30 : verify 100000000 176400 83 30 = true := by decide +kernel
theorem piece16_31 : verify 100000000 176400 83 31 = true := by decide +kernel
theorem piece16_32 : verify 100000000 176400 83 32 = true := by decide +kernel
theorem piece16_33 : verify 100000000 176400 83 33 = true := by decide +kernel

end Descartes.Search
