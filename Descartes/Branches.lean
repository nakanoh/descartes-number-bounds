module

public import Descartes.Pruning
public import Descartes.Algorithm

public section

/-!
# Completeness of the Bernoulli stopping rule

The trial index `i` need not be prime. Every index at or below a possible
least prime is a lower bound for every remaining prime. Consequently a failed
test at `i` rules out all later values of the least prime as well.
-/

namespace Descartes.Search

theorem viable_true {M a w R W i : ℕ} (eqn : Eqn (M*a^2) w) (hc : Nat.Coprime M a)
    (ha : 0 < a) (hR : a ≤ R) (hW : 0 < W) (hlw : W ≤ w) (hi : 0 < i)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ a → i ≤ q) (fuel k : ℕ) :
    viable M (sig M) R W i fuel k = true := by
  induction fuel generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [viable]
    split
    · next h =>
        exact decide_eq_true (bernoulli_prune_lower eqn hc ha hW hlw hi hmin (hR.trans_lt h))
    · exact ih _

theorem sieve_true {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) : sieve p = true := by
  have h {q : ℕ} (hq : q.Prime) : p = q ∨ p % q ≠ 0 := by
    by_cases hd : q ∣ p
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm
    · exact Or.inr (fun h => hd (Nat.dvd_of_mod_eq_zero h))
  have h2 : p % 2 ≠ 0 := (h Nat.prime_two).resolve_left (by omega)
  simp [sieve]
  exact ⟨⟨by omega, h Nat.prime_three⟩, h Nat.prime_five⟩

theorem branches_sound {M a w R W L p fuel : ℕ} {f : ℕ → Bool}
    (h : branches M (sig M) R W f fuel L = true) (eqn : Eqn (M*a^2) w)
    (hc : Nat.Coprime M a) (ha : 0 < a) (hR : a ≤ R) (hW : 0 < W) (hlw : W ≤ w)
    (hL : 3 ≤ L) (hlp : L ≤ p) (hp : p.Prime)
    (hmin : ∀ q : ℕ, q.Prime → q ∣ a → p ≤ q) (hpr : p*p ≤ R) : f p = true := by
  induction fuel generalizing L with
  | zero => simp [branches] at h
  | succ n ih =>
    have hle := (Nat.mul_le_mul hlp hlp).trans hpr
    have hvi := viable_true eqn hc ha hR hW hlw (show 0 < L by omega)
      (fun q hq hd => hlp.trans (hmin q hq hd)) 24 2
    rw [branches, ite_eq_right hle.not_gt, ite_eq_left hvi, Bool.and_eq_true] at h
    rcases hlp.eq_or_lt with rfl | hlt
    · simpa [sieve_true hp hL] using h.1
    · exact ih h.2 (by omega) hlt

end Descartes.Search
