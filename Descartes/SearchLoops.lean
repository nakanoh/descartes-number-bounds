module

public import Descartes.Algorithm
public import Descartes.Necessity
public import Mathlib.Algebra.Ring.GeomSum

public section

/-!
Correctness of the trial division and prime power loops. Neither loop needs
a proof that the prescribed fuel is sufficient. A successful result already
guarantees that no candidate could have been lost by exhausting the fuel.
-/

namespace Descartes.Search

variable {p q a R s fuel : ℕ} {f : ℕ → Bool}

theorem geom_eq (hp : p.Prime) : geom p (p^a) = sig ((p^a)^2) := by
  rw [geom, ← pow_mul, sig_pow hp, Nat.geomSum_eq hp.two_le, pow_succ']

private theorem powers_from {b : ℕ} (h : powers p R f fuel (p^b) = true)
    (hp : 0 < p) (ha : b ≤ a) (hr : p^a ≤ R) : f (p^a) = true := by
  induction fuel generalizing b with
  | zero => simp [powers] at h
  | succ fuel ih =>
    have hle := (Nat.pow_le_pow_right hp ha).trans hr
    rw [powers, ite_eq_right (Nat.not_lt_of_le hle), Bool.and_eq_true] at h
    rcases ha.eq_or_lt with rfl | hlt
    · exact h.1
    · exact ih (b := b+1) (by rw [pow_succ]; exact h.2) hlt

theorem powers_sound (h : powers p R f fuel p = true) (hp : 0 < p) (ha : 0 < a)
    (hr : p^a ≤ R) : f (p^a) = true :=
  powers_from (b := 1) (by rwa [pow_one]) hp ha hr

private theorem dvd_factorial {j n : ℕ} (hj : 2 ≤ j) (hjn : j ≤ n) : j ∣ factorial n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [factorial]
    rcases Nat.eq_or_lt_of_le hjn with rfl | h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

private theorem lower_spec {j : ℕ} (hj : 2 ≤ j) (hjd : j ∣ s) (ns : List ℕ) :
    lower s ns ≤ j := by
  induction ns with
  | nil => exact hj
  | cons n ns ih =>
    rw [lower]
    split
    · next hg =>
        refine max_le ?_ ih
        by_contra h
        have hone := Nat.dvd_gcd hjd (dvd_factorial hj (show j ≤ n by omega))
        rw [hg, Nat.dvd_one] at hone
        omega
    · exact hj

/-- Every potential divisor below the current trial divisor has already been removed. -/
private theorem factors_from {i : ℕ} (h : factors R f fuel s i = true) (hs : 0 < s)
    (hq : q.Prime) (hd : q ∣ s) (hr : q ≤ R)
    (hmin : ∀ j, 2 ≤ j → j ∣ s → i ≤ j) : f q = true := by
  induction fuel generalizing s i with
  | zero => simp [factors] at h
  | succ fuel ih =>
    have hiq := hmin q hq.two_le hd
    rw [factors, ite_eq_right (Nat.not_lt_of_le (hiq.trans hr))] at h
    split at h
    next hsmall =>
      obtain ⟨r, he⟩ := hd
      have hrpos := Nat.pos_of_mul_pos_left (he ▸ hs : 0 < q*r)
      have hr1 : r = 1 := by
        by_contra hne
        have hir := hmin r (by omega) ⟨q, he.trans (mul_comm q r)⟩
        exact Nat.not_lt_of_le ((Nat.mul_le_mul hiq hir).trans_eq he.symm) hsmall
      rwa [he, hr1, mul_one] at h
    next =>
      split at h
      next hdiv =>
        rw [Bool.and_eq_true] at h
        have hid := Nat.dvd_of_mod_eq_zero hdiv
        rcases hiq.eq_or_lt with rfl | hlt
        · exact h.1
        · have he := Nat.mul_div_cancel' hid
          have hi : 0 < i := Nat.pos_of_mul_pos_right (he.symm ▸ hs : 0 < i*(s/i))
          have hqdiv : q ∣ s/i :=
            (hq.dvd_mul.mp (he.symm ▸ hd : q ∣ i*(s/i))).resolve_left
              (Nat.not_dvd_of_pos_of_lt hi hlt)
          exact ih h.2 (Nat.pos_of_mul_pos_left (he.symm ▸ hs : 0 < i*(s/i))) hqdiv
            (fun j hj hjd => hmin j hj (hjd.trans ⟨i, he.symm.trans (mul_comm _ _)⟩))
      next hdiv =>
        apply ih h hs hd
        intro j hj hjd
        have hle := hmin j hj hjd
        have hne : i ≠ j := fun he => hdiv (Nat.mod_eq_zero_of_dvd (he.symm ▸ hjd))
        exact max_le (by omega) (lower_spec hj hjd _)

theorem factors_sound (h : factors R f fuel s 2 = true) (hs : 0 < s) (hq : q.Prime)
    (hd : q ∣ s) (hr : q ≤ R) : f q = true :=
  factors_from h hs hq hd hr (fun _ hj _ => hj)

/-- For a genuine solution the exact quotient computed by the test equals `w`. -/
private theorem accept_sound {m w : ℕ} (h : accept m (sig m) = true)
    (hm : 0 < m) (hw : 9 ≤ w) (he : Eqn m w) : m = 9018009 ∧ w = 22021 := by
  obtain ⟨hd, hds, _⟩ := he.defect hm
  have hdv := Nat.mod_eq_zero_of_dvd (show 2*m - sig m ∣ sig m from ⟨w, hds.symm⟩)
  have hquot : sig m / (2*m - sig m) = w :=
    Nat.div_eq_of_eq_mul_right hd hds.symm
  simpa [accept, hd.ne', hdv, hquot, Nat.not_lt_of_le hw] using h

/-- Every admissible exponent at an odd last prime must pass the exact test. -/
theorem last_sound {M L R q a w : ℕ} (h : lastTest M (sig M) L R q = true)
    (hm : 0 < M) (hp : q.Prime) (hl : 3 ≤ L) (hlq : L ≤ q) (ha : 0 < a)
    (hr : q^a ≤ R) (hc : Nat.Coprime M (q^a)) (hw : 9 ≤ w) (he : Eqn (M*(q^a)^2) w) :
    M*(q^a)^2 = 9018009 ∧ w = 22021 := by
  have hqR : q ≤ R := (pow_one q) ▸ (Nat.pow_le_pow_right hp.pos (show 1 ≤ a from ha)).trans hr
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  rw [lastTest, ite_eq_right (by omega)] at h
  have htest : accept (M*(q^a)^2) (sig M * geom q (q^a)) = true :=
    powers_sound h hp.pos ha hr
  rw [geom_eq hp, ← sig_mul (hc.pow_right 2)] at htest
  exact accept_sound htest (Nat.mul_pos hm (Nat.pow_pos (Nat.pow_pos hp.pos))) hw he

end Descartes.Search
