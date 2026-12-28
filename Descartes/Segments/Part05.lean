module

public import Descartes.Segments.Part04

public section

/-! Closed computations in disjoint residue classes, checked by kernel reduction. -/
namespace Descartes.Search

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

set_option Elab.async false

theorem piece16_34 : verify 100000000 176400 83 34 = true := by decide +kernel
theorem piece16_35 : verify 100000000 176400 83 35 = true := by decide +kernel
theorem piece16_36 : verify 100000000 176400 83 36 = true := by decide +kernel
theorem piece16_37 : verify 100000000 176400 83 37 = true := by decide +kernel
theorem piece16_38 : verify 100000000 176400 83 38 = true := by decide +kernel
theorem piece16_39 : verify 100000000 176400 83 39 = true := by decide +kernel
theorem piece16_40 : verify 100000000 176400 83 40 = true := by decide +kernel
theorem piece16_42 : verify 100000000 176400 83 42 = true := by decide +kernel

end Descartes.Search
