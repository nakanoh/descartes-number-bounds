module

public import Descartes.LastPrimeLemma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Counting squares

Remove a single large prime q, writing a = c q. Repeated primes divide c.
When q does not divide c, the last-prime lemma puts it among the divisors
of σ(c²) or at the unique odd candidate. Truncating σ(c²) at 2c²
preserves the divisor alternative in that case. This gives a uniform
bound for the product of the relevant distinct prime factors.
-/

namespace Descartes
open Finset
open scoped Classical

def Smooth (Y a : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ a → q ≤ Y

/-- Positive square roots with at least one positive integral witness. -/
noncomputable def squareRoots (X : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter fun a => ∃ w : ℕ, 0 < w ∧ Eqn (a ^ 2) w

noncomputable def R₂ (X : ℕ) : ℕ := (squareRoots X).card

/-- Number of positive Y-smooth integers at most X. -/
noncomputable def Ψ (X Y : ℕ) : ℕ := ((Ioc 0 X).filter (Smooth Y)).card

private def largeFactors (Y n : ℕ) : Finset ℕ := n.primeFactors.filter (Y < ·)

private theorem largeFactors_bound {Y n e : ℕ} (hy : 2 ≤ Y) (hn : 0 < n)
    (he : n < (Y + 1) ^ (e + 1)) : (largeFactors Y n).card ≤ e := by
  have hd : (∏ p ∈ largeFactors Y n, p) ∣ n :=
    dvd_trans (prod_dvd_prod_of_subset _ n.primeFactors (fun p => p)
      (filter_subset _ _)) (Nat.prod_primeFactors_dvd n)
  have hb : (Y + 1) ^ (largeFactors Y n).card ≤ n := by
    calc
      _ = ∏ _p ∈ largeFactors Y n, (Y + 1) := (prod_const _).symm
      _ ≤ ∏ p ∈ largeFactors Y n, p :=
        prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun _ hp => (mem_filter.mp hp).2
      _ ≤ n := Nat.le_of_dvd hn hd
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by omega : 1 < Y + 1)).mp
    (lt_of_le_of_lt hb he))

private def weight (c : ℕ) : ℕ := c * min (sig (c ^ 2)) (2 * c ^ 2)

private theorem weight_pos {c : ℕ} (hc : 0 < c) : 0 < weight c := by
  have hc2 : 0 < c ^ 2 := Nat.pow_pos hc
  exact Nat.mul_pos hc (lt_min (lt_of_lt_of_le hc2 (le_sig _)) (Nat.mul_pos (by decide) hc2))

private def choices (Y c : ℕ) : Finset ℕ :=
  let z := sig (c ^ 2) / (2 * c ^ 2 - sig (c ^ 2))
  insert (if z % 2 = 0 then z + 1 else z + 2) (largeFactors Y (weight c))

private theorem choices_bound {X Y c : ℕ} (hy : 2 ≤ Y) (hc : 0 < c) (hx : c ≤ X / (Y + 1)) :
    (choices Y c).card ≤ 1 + 3 * Nat.log (Y + 1) X := by
  let k := Nat.log (Y + 1) X
  have hy' : 1 < Y + 1 := by omega
  have hck : c < (Y + 1) ^ k := by
    have h := Nat.lt_pow_succ_log_self hy' X
    rw [pow_succ] at h
    exact lt_of_le_of_lt hx ((Nat.div_lt_iff_lt_mul (by omega : 0 < Y + 1)).mpr h)
  have hwt : weight c < (Y + 1) ^ (3 * k + 1) := by
    calc
      _ ≤ c * (2 * c ^ 2) := Nat.mul_le_mul_left _ (min_le_right _ _)
      _ = c ^ 3 * 2 := by ring
      _ ≤ ((Y + 1) ^ k) ^ 3 * 2 := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left hck.le _)
      _ < ((Y + 1) ^ k) ^ 3 * (Y + 1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (Nat.pow_pos (by omega)))
      _ = (Y + 1) ^ (3 * k + 1) := by rw [pow_succ (Y + 1) (3 * k), Nat.mul_comm 3 k, Nat.pow_mul]
  have hl := largeFactors_bound hy (weight_pos hc) hwt
  unfold choices
  exact (card_insert_le _ _).trans (show (largeFactors Y (weight c)).card + 1 ≤ 1 + 3 * k by omega)

private theorem is_choice {Y c q w : ℕ} (hy : 2 ≤ Y) (hc : 0 < c) (hq : q.Prime) (hyq : Y < q)
    (h : Eqn ((c*q)^2) w) : q ∈ choices Y c := by
  have hdvd (hd : q ∣ weight c) : q ∈ largeFactors Y (weight c) :=
    mem_filter.mpr ⟨hq.mem_primeFactors hd (weight_pos hc).ne', hyq⟩
  simp only [choices, mem_insert]
  by_cases hcq : q ∣ c
  · exact Or.inr (hdvd (dvd_mul_of_dvd_left hcq _))
  have hcop := ((hq.coprime_iff_not_dvd.mpr hcq).symm.pow_left 2).pow_right 2
  have he := odd_sig_sq (Nat.mul_pos hc hq.pos)
  rw [Nat.mul_pow] at h he
  have hm : 0 < c ^ 2 := Nat.pow_pos hc
  by_cases hs : q ∣ sig (c ^ 2)
  · have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq.one_lt (by decide)
    have hlt := (Eqn.prefix h hm hq2 hcop).1
    refine Or.inr (hdvd ?_)
    rw [weight, min_eq_left hlt.le]
    exact dvd_mul_of_dvd_right hs _
  exact Or.inl (Eqn.odd_candidate h hm hq (by decide) hcop he hs (hq.odd_of_ne_two (by omega)))

private def candidates (Y c : ℕ) := (choices Y c).image (c * ·)

private theorem cover (X Y : ℕ) (hy : 2 ≤ Y) :
    squareRoots X ⊆ ((Ioc 0 X).filter (Smooth Y)) ∪
      ((Ioc 0 (X / (Y + 1))).biUnion (candidates Y)) := by
  intro a ha
  obtain ⟨ha', w, _, hw⟩ := mem_filter.mp ha
  apply mem_union.mpr
  by_cases hs : Smooth Y a
  · exact Or.inl (mem_filter.mpr ⟨ha', hs⟩)
  unfold Smooth at hs
  push Not at hs
  obtain ⟨q, hq, hd, hyq⟩ := hs
  let c := a / q
  have he : c * q = a := Nat.div_mul_cancel hd
  obtain ⟨ha0, haX⟩ := mem_Ioc.mp ha'
  have hc : 0 < c := Nat.pos_of_ne_zero fun hzero => ha0.ne (by simpa [hzero] using he)
  have hcx : c ≤ X / (Y + 1) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < Y + 1)).mpr
      ((Nat.mul_le_mul_left c hyq).trans (he.le.trans haX))
  rw [← he] at hw
  exact Or.inr (mem_biUnion.mpr ⟨c, mem_Ioc.mpr ⟨hc, hcx⟩,
    mem_image.mpr ⟨q, is_choice hy hc hq hyq hw, he⟩⟩)

/-- An integer bound with floors on both the quotient and the base-(Y+1) logarithm. -/
theorem density_nat_three {X Y : ℕ} (hy : 2 ≤ Y) :
    R₂ X ≤ Ψ X Y + (X / (Y + 1)) * (1 + 3 * Nat.log (Y + 1) X) := by
  apply (card_le_card (cover X Y hy)).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _c ∈ Ioc 0 (X / (Y + 1)), (1 + 3 * Nat.log (Y + 1) X) :=
      sum_le_sum fun _ hc => card_image_le.trans (choices_bound hy (mem_Ioc.mp hc).1
        (mem_Ioc.mp hc).2)
    _ = _ := by rw [sum_const, Nat.card_Ioc, Nat.sub_zero, smul_eq_mul]

/-- The requested coefficient also follows with integer division. -/
theorem density_nat {X Y : ℕ} (hy : 2 ≤ Y) :
    R₂ X ≤ Ψ X Y + (X / (Y + 1)) * (1 + 4 * Nat.log (Y + 1) X) :=
  (density_nat_three hy).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end Descartes
