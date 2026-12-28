module

public import Descartes.Example
public import Descartes.DensityBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

public section

namespace Descartes.Palomar

theorem unique_bounded {m w : ℕ} (hm : Odd m) (hw : Odd w) (hc : w.Composite)
    (he : sig m * (w+1) = 2*m*w) (hb : m ≤ 10^16) :
    m = 9018009 ∧ w = 22021 := by
  sorry

theorem density_bound_three {X Y : ℕ} (hy : 2 ≤ Y) (hxy : Y ≤ X) :
    (R₂ X : ℝ) ≤ Ψ X Y + (X : ℝ) / Y * (1 + 3 * Real.log X / Real.log (Y + 1)) := by
  sorry

end Descartes.Palomar

namespace DescartesNumber.Palomar

theorem descartes_non_example_factor_gt_ten_pow_sixteen (m w : ℕ)
    (hf : IsDescartesFactorization m w) (hne : m * w ≠ descartesExample) :
    10 ^ 16 < m := by
  sorry

theorem descartes_number_unique_bounded (n : ℕ) (h : IsDescartesNumber n)
    (hn : n ≤ 9*10^16) : n = descartesExample := by
  sorry

end DescartesNumber.Palomar
