module

public import Descartes.Segments.Part09

public section

/-! Closed computations in disjoint residue classes, checked by kernel reduction. -/
namespace Descartes.Search

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

set_option Elab.async false

theorem piece16_80 : verify 100000000 176400 83 80 = true := by decide +kernel
theorem piece16_81 : verify 100000000 176400 83 81 = true := by decide +kernel
theorem piece16_82 : verify 100000000 176400 83 82 = true := by decide +kernel

end Descartes.Search
