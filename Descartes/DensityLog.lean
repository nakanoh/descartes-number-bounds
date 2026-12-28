module

public import Descartes.DensityBound
public import Mathlib.Algebra.Order.Field.Basic

public section

namespace Descartes

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The passage from integer logarithms to any ordered field with an
increasing logarithm that maps powers to multiples. The coefficient may
be any natural number at least three. -/
theorem density_log {X Y k : ℕ} (hy : 2 ≤ Y) (hxy : Y ≤ X) (hk₀ : 3 ≤ k)
    (log : F → F) (log_pos : ∀ {x : F}, 1 < x → 0 < log x)
    (log_le_log : ∀ {x y : F}, 0 < x → x ≤ y → log x ≤ log y)
    (log_pow : ∀ (x : F) (k : ℕ), log (x ^ k) = k * log x) :
    (R₂ X : F) ≤ Ψ X Y + (X : F) / Y * (1 + (k : F) * log X / log (Y + 1)) := by
  have hy₀ : (0 : F) < Y := Nat.cast_pos.mpr (by omega)
  have hlog : 0 < log (Y + 1) := log_pos (lt_add_of_pos_left _ hy₀)
  have hpow : ((Y : F) + 1) ^ Nat.log (Y + 1) X ≤ (X : F) := by
    exact_mod_cast Nat.pow_log_le_self (Y + 1) (show X ≠ 0 by omega)
  have hk : (Nat.log (Y + 1) X : F) ≤ log X / log (Y + 1) := by
    rw [le_div_iff₀ hlog, ← log_pow]
    exact log_le_log (pow_pos (add_pos hy₀ zero_lt_one) _) hpow
  have hd : ((X / (Y + 1) : ℕ) : F) ≤ (X : F) / Y := by
    rw [le_div_iff₀ hy₀, ← Nat.cast_mul, Nat.cast_le]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ Y)).trans (Nat.div_mul_le_self X (Y + 1))
  have hs : (1 : F) + (k : F) * Nat.log (Y + 1) X ≤ 1 + (k : F) * log X / log (Y + 1) := by
    rw [mul_div_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg k)) _
  have hc : (R₂ X : F) ≤ Ψ X Y + ((X / (Y + 1) : ℕ) : F) * (1 + (k : F) * Nat.log (Y + 1) X) := by
    have hn : R₂ X ≤ Ψ X Y + (X / (Y + 1)) * (1 + k * Nat.log (Y + 1) X) :=
      (density_nat_three hy).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left _
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk₀) _)) _)
    exact_mod_cast hn
  exact hc.trans (add_le_add_right (mul_le_mul hd hs
    (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _)))
    (div_nonneg (Nat.cast_nonneg _) hy₀.le)) _)

end Descartes
