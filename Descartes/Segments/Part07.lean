module

public import Descartes.Segments.Part06

public section

/-! Closed computations in disjoint residue classes, checked by kernel reduction. -/
namespace Descartes.Search

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

set_option Elab.async false

theorem piece16_54 : verify 100000000 176400 83 54 = true := by decide +kernel
theorem piece16_55 : verify 100000000 176400 83 55 = true := by decide +kernel
theorem piece16_56 : verify 100000000 176400 83 56 = true := by decide +kernel
theorem piece16_57 : verify 100000000 176400 83 57 = true := by decide +kernel
theorem piece16_58 : verify 100000000 176400 83 58 = true := by decide +kernel
theorem piece16_59 : verify 100000000 176400 83 59 = true := by decide +kernel
theorem piece16_60 : verify 100000000 176400 83 60 = true := by decide +kernel
theorem piece16_61 : verify 100000000 176400 83 61 = true := by decide +kernel

end Descartes.Search
