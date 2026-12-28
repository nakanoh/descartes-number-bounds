module

public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-! Divisor sums and the equation with no coprimality restriction on the two factors. -/
namespace Descartes

def sig (m : ℕ) := ∑ d ∈ m.divisors, d

def Eqn (m w : ℕ) : Prop := sig m * (w + 1) = 2 * m * w

theorem sig_eq (m : ℕ) : sig m = ArithmeticFunction.sigma 1 m :=
  (ArithmeticFunction.sigma_one_apply m).symm

theorem sig_mul {m n : ℕ} (h : Nat.Coprime m n) : sig (m*n) = sig m * sig n :=
  h.sum_divisors_mul

theorem sig_pow {p i : ℕ} (hp : p.Prime) :
    sig (p^i) = ∑ j ∈ Finset.range (i+1), p^j := by
  rw [sig_eq, ArithmeticFunction.sigma_one_apply_prime_pow hp]

theorem le_sig (m : ℕ) : m ≤ sig m := by
  by_cases h : m = 0
  · exact h ▸ Nat.zero_le _
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl m, h⟩)

@[simp] theorem sig_one : sig 1 = 1 := by simp [sig]

end Descartes
