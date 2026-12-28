module

public import Descartes

public section

namespace Descartes.Palomar

theorem unique_bounded {m w : ℕ} (hm : Odd m) (hw : Odd w) (hc : w.Composite)
    (he : sig m * (w+1) = 2*m*w) (hb : m ≤ 10^16) :
    m = 9018009 ∧ w = 22021 := by
  exact Descartes.unique_bounded hm hw hc he hb

theorem density_bound_three {X Y : ℕ} (hy : 2 ≤ Y) (hxy : Y ≤ X) :
    (R₂ X : ℝ) ≤ Ψ X Y + (X : ℝ) / Y * (1 + 3 * Real.log X / Real.log (Y + 1)) := by
  exact Descartes.density_bound_three hy hxy

end Descartes.Palomar

namespace DescartesNumber.Palomar

theorem descartes_non_example_factor_gt_ten_pow_sixteen (m w : ℕ)
    (hf : IsDescartesFactorization m w) (hne : m * w ≠ descartesExample) :
    10 ^ 16 < m := by
  exact DescartesNumber.descartes_non_example_factor_gt_ten_pow_sixteen m w hf hne

theorem descartes_number_unique_bounded (n : ℕ) (h : IsDescartesNumber n)
    (hn : n ≤ 9*10^16) : n = descartesExample := by
  exact DescartesNumber.descartes_number_unique_bounded n h hn

end DescartesNumber.Palomar
