module

public import Descartes.LastPrimeLemma
public import Descartes.Pruning

@[expose] public section

/-!
# Interval bounds for an odd solution

The input `b` is a lower bound on the unknown primes (one more than the last
known prime, or three at the root). The upper endpoint is computed solely
from the budget and the known part.
-/

namespace Descartes

def lowerEnd (M b : ℕ) : ℕ := max b (sig M / (2*M - sig M) + 1)

theorem lowerEnd_root : lowerEnd 1 3 = 3 := by
  rw [lowerEnd, sig_one]
  decide

theorem Eqn.interval_dvd {M a w T b : ℕ} (eqn : Eqn (M*a^2) w)
    (hm : Odd (M*a^2)) (hw : Odd w) (hc : Nat.Coprime M a)
    (ht : M*a^2 ≤ T^2) (hb : ∀ q : ℕ, q.Prime → q ∣ a → b ≤ q) :
    outsidePart (requiredPart M) (lowerEnd M b) (room T M) ∣ w := by
  have hpos : 0 < M*a^2 := by have := Nat.odd_iff.mp hm; omega
  have hM := Nat.pos_of_mul_pos_right hpos
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hpos)
  have hS := (eqn.odd hm hw).1
  rw [sig_mul (hc.pow_right 2), Nat.odd_mul] at hS
  apply required_outside_dvd eqn hM (hc.pow_right 2) hS.1
  intro q hq hd
  have hqa := hq.dvd_of_dvd_pow hd
  have hn := hq.one_lt.trans_le (Nat.le_of_dvd (Nat.pow_pos ha) hd)
  obtain ⟨hD, _, hq'⟩ := eqn.prefix hM hn (hc.pow_right 2)
  refine ⟨max_le (hb q hq hqa) ?_, (Nat.le_of_dvd ha hqa).trans (le_room hM ht)⟩
  exact (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hD)).mpr
    ((hq' q hq hd).trans_eq (mul_comm _ _))

/-- A single test on the first even exponent applies to every final prime power. -/
theorem Eqn.last_quadratic {M q a w : ℕ} (eqn : Eqn (M*q^(2*a)) w) (hm : 0 < M)
    (hq : q.Prime) (ha : 0 < a) (hc : Nat.Coprime M (q^(2*a)))
    (hs : Odd (sig (M*q^(2*a)))) (hnd : ¬q ∣ sig M) :
    (2*M - sig M)*q^2 ≤ M + sig M*(q+1) :=
  quadratic_prune hq ha hc (eqn.last hm hq (by omega) hc hs hnd).2

end Descartes
