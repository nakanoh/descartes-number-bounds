module

public import Descartes.Algorithm

public section

/-! Closed computations in disjoint residue classes, checked by kernel reduction. -/
namespace Descartes.Search

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

private theorem piece12_0 : verify 1000000 1 1 0 = true := by decide +kernel

theorem certificate12 : ∀ j : Nat, j < 1 → verify 1000000 1 1 j = true := by
  intro j h
  rcases j with _ | j
  · exact piece12_0
  omega

end Descartes.Search
