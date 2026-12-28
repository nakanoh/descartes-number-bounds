module

public import Descartes.Segments.Part02

public section

/-! Closed computations in disjoint residue classes, checked by kernel reduction. -/
namespace Descartes.Search

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

set_option Elab.async false

theorem piece16_18 : verify 100000000 176400 83 18 = true := by decide +kernel
theorem piece16_19 : verify 100000000 176400 83 19 = true := by decide +kernel
theorem piece16_20 : verify 100000000 176400 83 20 = true := by decide +kernel
theorem piece16_21 : verify 100000000 176400 83 21 = true := by decide +kernel
theorem piece16_22 : verify 100000000 176400 83 22 = true := by decide +kernel
theorem piece16_23 : verify 100000000 176400 83 23 = true := by decide +kernel
theorem piece16_24 : verify 100000000 176400 83 24 = true := by decide +kernel
theorem piece16_25 : verify 100000000 176400 83 25 = true := by decide +kernel

end Descartes.Search
