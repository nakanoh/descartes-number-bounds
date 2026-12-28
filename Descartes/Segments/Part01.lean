module

public import Descartes.Segments.Part00

public section

/-! Closed computations in disjoint residue classes, checked by kernel reduction. -/
namespace Descartes.Search

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

set_option Elab.async false

theorem piece16_2 : verify 100000000 176400 83 2 = true := by decide +kernel
theorem piece16_3 : verify 100000000 176400 83 3 = true := by decide +kernel
theorem piece16_4 : verify 100000000 176400 83 4 = true := by decide +kernel
theorem piece16_5 : verify 100000000 176400 83 5 = true := by decide +kernel
theorem piece16_6 : verify 100000000 176400 83 6 = true := by decide +kernel
theorem piece16_7 : verify 100000000 176400 83 7 = true := by decide +kernel
theorem piece16_8 : verify 100000000 176400 83 8 = true := by decide +kernel
theorem piece16_9 : verify 100000000 176400 83 9 = true := by decide +kernel

end Descartes.Search
