module

public import Descartes.Segments.Part08

public section

/-! Closed computations in disjoint residue classes, checked by kernel reduction. -/
namespace Descartes.Search

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

set_option Elab.async false

theorem piece16_72 : verify 100000000 176400 83 72 = true := by decide +kernel
theorem piece16_73 : verify 100000000 176400 83 73 = true := by decide +kernel
theorem piece16_74 : verify 100000000 176400 83 74 = true := by decide +kernel
theorem piece16_75 : verify 100000000 176400 83 75 = true := by decide +kernel
theorem piece16_76 : verify 100000000 176400 83 76 = true := by decide +kernel
theorem piece16_77 : verify 100000000 176400 83 77 = true := by decide +kernel
theorem piece16_78 : verify 100000000 176400 83 78 = true := by decide +kernel
theorem piece16_79 : verify 100000000 176400 83 79 = true := by decide +kernel

end Descartes.Search
