module

public import Descartes.Base

public section

/-!
The defect of a solution and its parity. No condition on the common divisors
of `m` and `w` is used. The lemma on the divisor sum of a square includes even bases.
-/

namespace Descartes

variable {m w p i a : ℕ}

/-- Recurrence for the divisor sum of a prime power, with the unit term separated. -/
theorem sig_pow_succ (hp : p.Prime) (n : ℕ) :
    sig (p^(n+1)) = p * sig (p^n) + 1 := by
  rw [sig_pow hp, sig_pow hp, Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ', pow_zero]

private theorem sig_pow_mod_two (hp : p.Prime) (ho : Odd p) (n : ℕ) :
    sig (p^n) % 2 = (n+1) % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sig_pow_succ hp, Nat.add_mod, Nat.mul_mod, Nat.odd_iff.mp ho, one_mul, ih]
    omega

theorem odd_sig_sq (ha : 0 < a) : Odd (sig (a^2)) := by
  induction a using Nat.recOnPrimeCoprime with
  | zero => exact False.elim (by omega)
  | prime_pow p n hp =>
    rw [← pow_mul, Nat.odd_iff]
    by_cases ho : Odd p
    · rw [sig_pow_mod_two hp ho]
      omega
    cases n with
    | zero => simp
    | succ n =>
      rw [show (n+1)*2 = (n*2+1)+1 by omega, sig_pow_succ hp, Nat.add_mod, Nat.mul_mod,
        Nat.not_odd_iff.mp ho]
      simp
  | coprime b c hb hc hbc ihb ihc =>
    rw [mul_pow, sig_mul ((hbc.pow_left 2).pow_right 2)]
    exact (ihb (by omega)).mul (ihc (by omega))

/-- For an odd base, odd divisor sum forces every prime exponent to be even. -/
theorem square_of_odd_sig (hm : Odd m) (hs : Odd (sig m)) : ∃ a, m = a^2 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact ⟨0, rfl⟩
  | one => exact ⟨1, rfl⟩
  | prime_pow p n hp hn =>
    have ho := (Nat.odd_pow_iff hn.ne').mp hm
    rw [Nat.odd_iff, sig_pow_mod_two hp ho] at hs
    exact ⟨p ^ (n/2), by rw [← pow_mul, show n / 2 * 2 = n by omega]⟩
  | coprime b c _ _ hbc ihb ihc =>
    rw [Nat.odd_mul] at hm
    rw [sig_mul hbc, Nat.odd_mul] at hs
    obtain ⟨x, hx⟩ := ihb hm.1 hs.1
    obtain ⟨y, hy⟩ := ihc hm.2 hs.2
    exact ⟨x*y, by rw [mul_pow, hx, hy]⟩

theorem Eqn.defect (h : Eqn m w) (hm : 0 < m) :
    0 < 2*m - sig m ∧ (2*m - sig m)*w = sig m ∧ (2*m - sig m)*(w+1) = 2*m := by
  unfold Eqn at h
  rw [Nat.mul_add, Nat.mul_one] at h
  have hs : sig m < 2*m := by
    by_contra h'
    have := Nat.mul_le_mul_right w (Nat.le_of_not_lt h')
    have := le_sig m
    omega
  have hd := congrArg (fun x => x * w) (Nat.sub_add_cancel hs.le)
  rw [Nat.add_mul] at hd
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem Eqn.odd (h : Eqn m w) (hm : Odd m) (hw : Odd w) :
    Odd (sig m) ∧ w % 4 = 1 := by
  have hw' := Nat.odd_iff.mp hw
  have he : sig m * ((w+1)/2) = m*w := by
    apply Nat.mul_left_cancel (show 0 < 2 by decide)
    calc
      2 * (sig m * ((w+1)/2)) = sig m * (2 * ((w+1)/2)) := by ring
      _ = sig m * (w+1) := by rw [show 2*((w+1)/2) = w+1 by omega]
      _ = 2 * (m*w) := by rw [show sig m * (w+1) = 2*m*w from h, mul_assoc]
  have ho : Odd (sig m * ((w+1)/2)) := he.symm ▸ hm.mul hw
  rw [Nat.odd_mul, Nat.odd_iff (n := (w+1)/2)] at ho
  exact ⟨ho.1, by omega⟩

theorem Eqn.odd_defect (h : Eqn m w) (hm : 0 < m) (hs : Odd (sig m)) :
    Odd (2*m - sig m) := by
  have := (h.defect hm).1
  rw [Nat.odd_iff] at hs ⊢
  omega

theorem Eqn.dvd (h : Eqn m w) (hm : 0 < m) (hs : Odd (sig m)) :
    2*m - sig m ∣ m :=
  (Nat.coprime_two_right.mpr (h.odd_defect hm hs)).dvd_of_dvd_mul_left
    ⟨w+1, (h.defect hm).2.2.symm⟩

theorem nine_le (hw : Odd w) (hw1 : 1 < w) (hc : ¬ w.Prime) : 9 ≤ w := by
  rw [Nat.odd_iff] at hw
  by_contra h
  apply hc
  rcases show w = 3 ∨ w = 5 ∨ w = 7 by omega with rfl | rfl | rfl
  · exact Nat.prime_three
  · exact Nat.prime_five
  · exact Nat.prime_seven

theorem Eqn.one (h : Eqn 1 w) : w = 1 := by
  rw [Eqn, sig_one, one_mul, mul_one] at h
  omega

end Descartes
