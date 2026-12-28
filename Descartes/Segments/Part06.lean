module

public import Descartes.Segments.Part05

public section

/-! Closed computations in disjoint residue classes, checked by kernel reduction. -/
namespace Descartes.Search

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

set_option Elab.async false

theorem piece16_43 : verify 100000000 176400 83 43 = true := by decide +kernel
theorem piece16_45 : verify 100000000 176400 83 45 = true := by decide +kernel
theorem piece16_47 : verify 100000000 176400 83 47 = true := by decide +kernel
theorem piece16_48 : verify 100000000 176400 83 48 = true := by decide +kernel
theorem piece16_49 : verify 100000000 176400 83 49 = true := by decide +kernel
theorem piece16_50 : verify 100000000 176400 83 50 = true := by decide +kernel
theorem piece16_51 : verify 100000000 176400 83 51 = true := by decide +kernel
theorem piece16_52 : verify 100000000 176400 83 52 = true := by decide +kernel

end Descartes.Search
