module

public import Descartes.Segments.Part01

public section

/-! Closed computations in disjoint residue classes, checked by kernel reduction. -/
namespace Descartes.Search

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

set_option Elab.async false

theorem piece16_10 : verify 100000000 176400 83 10 = true := by decide +kernel
theorem piece16_11 : verify 100000000 176400 83 11 = true := by decide +kernel
theorem piece16_12 : verify 100000000 176400 83 12 = true := by decide +kernel
theorem piece16_13 : verify 100000000 176400 83 13 = true := by decide +kernel
theorem piece16_14 : verify 100000000 176400 83 14 = true := by decide +kernel
theorem piece16_15 : verify 100000000 176400 83 15 = true := by decide +kernel
theorem piece16_16 : verify 100000000 176400 83 16 = true := by decide +kernel
theorem piece16_17 : verify 100000000 176400 83 17 = true := by decide +kernel

end Descartes.Search
