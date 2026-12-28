module

public import Descartes.Algorithm

public section

/-! Closed computations in disjoint residue classes, checked by kernel reduction. -/
namespace Descartes.Search

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

set_option Elab.async false

theorem piece16_41 : verify 100000000 176400 83 41 = true := by decide +kernel
theorem piece16_44 : verify 100000000 176400 83 44 = true := by decide +kernel
theorem piece16_46 : verify 100000000 176400 83 46 = true := by decide +kernel
theorem piece16_53 : verify 100000000 176400 83 53 = true := by decide +kernel
theorem piece16_66 : verify 100000000 176400 83 66 = true := by decide +kernel
theorem piece16_68 : verify 100000000 176400 83 68 = true := by decide +kernel
theorem piece16_0 : verify 100000000 176400 83 0 = true := by decide +kernel
theorem piece16_1 : verify 100000000 176400 83 1 = true := by decide +kernel

end Descartes.Search
