module

public import Descartes.DensityLog
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

public section

namespace Descartes

/-- Real-logarithmic form of the integer estimate, with coefficient three. -/
theorem density_bound_three {X Y : ℕ} (hy : 2 ≤ Y) (hxy : Y ≤ X) :
    (R₂ X : ℝ) ≤ Ψ X Y + (X : ℝ) / Y * (1 + 3 * Real.log X / Real.log (Y + 1)) := by
  simpa only [Nat.cast_ofNat] using density_log hy hxy (k := 3) (by decide)
    Real.log Real.log_pos Real.log_le_log Real.log_pow

/-- The coefficient-four estimate for 2 ≤ Y ≤ X. -/
theorem density_bound {X Y : ℕ} (hy : 2 ≤ Y) (hxy : Y ≤ X) :
    (R₂ X : ℝ) ≤ Ψ X Y + (X : ℝ) / Y * (1 + 4 * Real.log X / Real.log (Y + 1)) := by
  simpa only [Nat.cast_ofNat] using density_log hy hxy (k := 4) (by decide)
    Real.log Real.log_pos Real.log_le_log Real.log_pow

end Descartes
