module

public import Descartes.Algorithm

public section

/-! Closed computations in disjoint residue classes, checked by kernel reduction. -/
namespace Descartes.Search

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

private theorem piece14_0 : verify 10000000 10000 17 0 = true := by decide +kernel
private theorem piece14_1 : verify 10000000 10000 17 1 = true := by decide +kernel
private theorem piece14_2 : verify 10000000 10000 17 2 = true := by decide +kernel
private theorem piece14_3 : verify 10000000 10000 17 3 = true := by decide +kernel
private theorem piece14_4 : verify 10000000 10000 17 4 = true := by decide +kernel
private theorem piece14_5 : verify 10000000 10000 17 5 = true := by decide +kernel
private theorem piece14_6 : verify 10000000 10000 17 6 = true := by decide +kernel
private theorem piece14_7 : verify 10000000 10000 17 7 = true := by decide +kernel
private theorem piece14_8 : verify 10000000 10000 17 8 = true := by decide +kernel
private theorem piece14_9 : verify 10000000 10000 17 9 = true := by decide +kernel
private theorem piece14_10 : verify 10000000 10000 17 10 = true := by decide +kernel
private theorem piece14_11 : verify 10000000 10000 17 11 = true := by decide +kernel
private theorem piece14_12 : verify 10000000 10000 17 12 = true := by decide +kernel
private theorem piece14_13 : verify 10000000 10000 17 13 = true := by decide +kernel
private theorem piece14_14 : verify 10000000 10000 17 14 = true := by decide +kernel
private theorem piece14_15 : verify 10000000 10000 17 15 = true := by decide +kernel
private theorem piece14_16 : verify 10000000 10000 17 16 = true := by decide +kernel

theorem certificate14 : ∀ j : Nat, j < 17 → verify 10000000 10000 17 j = true := by
  intro j h
  rcases j with _ | j
  · exact piece14_0
  rcases j with _ | j
  · exact piece14_1
  rcases j with _ | j
  · exact piece14_2
  rcases j with _ | j
  · exact piece14_3
  rcases j with _ | j
  · exact piece14_4
  rcases j with _ | j
  · exact piece14_5
  rcases j with _ | j
  · exact piece14_6
  rcases j with _ | j
  · exact piece14_7
  rcases j with _ | j
  · exact piece14_8
  rcases j with _ | j
  · exact piece14_9
  rcases j with _ | j
  · exact piece14_10
  rcases j with _ | j
  · exact piece14_11
  rcases j with _ | j
  · exact piece14_12
  rcases j with _ | j
  · exact piece14_13
  rcases j with _ | j
  · exact piece14_14
  rcases j with _ | j
  · exact piece14_15
  rcases j with _ | j
  · exact piece14_16
  omega

end Descartes.Search
