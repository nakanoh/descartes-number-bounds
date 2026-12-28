module

public import Descartes.Branches
public import Descartes.SearchLoops
public import Descartes.LastPrimeLemma
import Mathlib.Algebra.Order.Ring.Abs

public section

/-!
# Soundness of the finite verification

The induction invariant refers to a genuine solution with unknown part a².
At each node all residues must be certified. After the cut, the selected
residue checks the entire subtree with modulus one.
-/

namespace Descartes.Search

variable {M a R w b n k cut : ℕ}

/-- Extract the entire power of the least remaining prime. -/
private theorem take_min (ha : 1 < a) :
    ∃ p e r : ℕ, p.Prime ∧ 0 < e ∧ a = p^e*r ∧
      (∀ q : ℕ, q.Prime → q ∣ a → p ≤ q) ∧
      (∀ q : ℕ, q.Prime → q ∣ r → p+1 ≤ q) ∧ Nat.Coprime p r := by
  let p := a.minFac
  have hp := Nat.minFac_prime ha.ne'
  obtain ⟨e, r, hpr, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : a ≠ 0) p hp.ne_one
  have hmin : ∀ q : ℕ, q.Prime → q ∣ a → p ≤ q :=
    fun _ hq hd => Nat.minFac_le_of_dvd hq.two_le hd
  have hpos : 0 < e := by
    by_contra! hz
    rw [show e = 0 by omega, pow_zero, one_mul] at he
    apply hpr
    rw [← he]
    exact a.minFac_dvd
  refine ⟨p, e, r, hp, hpos, he, hmin, ?_, hp.coprime_iff_not_dvd.mpr hpr⟩
  intro q hq hd
  have hle := hmin q hq (by rw [he]; exact dvd_mul_of_dvd_right hd _)
  exact lt_of_le_of_ne hle (fun h => hpr (h.symm ▸ hd))

private def nextK (cut M k : ℕ) := if cut ≤ M then 1 else k

private def visit (cut n M R k j p : ℕ) :=
  powers p (R/p) (fun u => check cut n (M*u^2) (sig M*geom p u) (p+1) (R/u) k j) 32 p

private theorem node (hk : 0 < k)
    (hall : ∀ j < k, check cut (n+1) M (sig M) b R k j = true)
    (hs : sig M < 2*M) (hr : max b (sig M / (2*M-sig M) + 1) ≤ R) :
    let t := sig M / (2*M-sig M) + 1
    let L := max b t
    let test := lastTest M (sig M) L R
    ((test t = true ∧ test (t+1) = true) ∧ factors R test 50000 (sig M) 2 = true) ∧
    ∀ j < nextK cut M k, branches M (sig M) R (max 9 t)
      (visit cut n M R (nextK cut M k) j) 50000 L = true := by
  have select (j : ℕ) (hj : j < k) (h : cut ≤ M → (M+sig M)%k = j) :
      let t := sig M / (2*M-sig M) + 1
      let L := max b t
      let test := lastTest M (sig M) L R
      ((test t = true ∧ test (t+1) = true) ∧ factors R test 50000 (sig M) 2 = true) ∧
        branches M (sig M) R (max 9 t)
          (visit cut n M R (nextK cut M k) (if cut ≤ M then 0 else j)) 50000 L = true := by
    have htest := hall j hj
    rw [check] at htest
    dsimp only at htest
    have hn : ¬ ((cut ≤ M ∧ (M+sig M)%k ≠ j) ∨ 2*M ≤ sig M ∨
        R < max b (sig M / (2*M-sig M) + 1)) := by
      rintro (⟨hc, hne⟩ | hle | hlt)
      · exact hne (h hc)
      · exact hs.not_ge hle
      · exact hr.not_gt hlt
    rw [ite_eq_right hn, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at htest
    exact htest
  dsimp only
  have hsel := select _ (Nat.mod_lt (M+sig M) hk) (fun _ => rfl)
  refine ⟨hsel.1, ?_⟩
  intro j hj
  by_cases h : cut ≤ M
  · have hz : j = 0 := by simpa [nextK, h] using hj
    simpa only [ite_eq_left h, hz] using hsel.2
  · have h' : j < k := by simpa [nextK, h] using hj
    simpa only [ite_eq_right h] using (select j h' (fun hh => (h hh).elim)).2

private theorem finish {q e L : ℕ} (hm : 0 < M) (hq : q.Prime) (he : 0 < e)
    (hl : 3 ≤ L) (hlq : L ≤ q) (hr : q^e ≤ R) (hc : Nat.Coprime M (q^e))
    (hw : 9 ≤ w) (eqn : Eqn (M*(q^e)^2) w) (hs : Odd (sig (M*(q^e)^2)))
    (h : let t := sig M / (2*M-sig M) + 1
         let test := lastTest M (sig M) L R
         (test t = true ∧ test (t+1) = true) ∧ factors R test 50000 (sig M) 2 = true) :
    M*(q^e)^2 = 9018009 ∧ w = 22021 := by
  refine last_sound ?_ hm hq hl hlq he hr hc hw eqn
  by_cases hd : q ∣ sig M
  · exact factors_sound h.2 (hm.trans_le (le_sig _)) hq hd
      ((Nat.le_self_pow he.ne' q).trans hr)
  have hc' := hc.pow_right 2
  rw [← pow_mul] at hc' eqn hs
  rcases eqn.last_options hm hq (by omega) hc' hs hd with h₁ | h₂
  · rw [h₁]; exact h.1.1
  · rw [h₂]; exact h.1.2

/-- Every admissible solution is covered, regardless of the cut point and fuel. -/
theorem check_sound (hk : 0 < k)
    (hall : ∀ j < k, check cut n M (sig M) b R k j = true)
    (hm : 0 < M) (ha : 1 < a) (hr : a ≤ R) (hw : 9 ≤ w) (hc : Nat.Coprime M a)
    (hb : 3 ≤ b) (hmin : ∀ q : ℕ, q.Prime → q ∣ a → b ≤ q)
    (eqn : Eqn (M*a^2) w) (hs : Odd (sig (M*a^2))) :
    M*a^2 = 9018009 ∧ w = 22021 := by
  induction n generalizing k M a b R with
  | zero => have := hall 0 hk; simp [check] at this
  | succ n ih =>
    obtain ⟨p, e, r, hp, he, hpe, hfirst, htail, hpr⟩ := take_min ha
    have hpda : p ∣ a := by rw [hpe]; exact dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
    have hpa : p ≤ a := Nat.le_of_dvd (by omega) hpda
    obtain ⟨hD, hw', hbound⟩ :=
      eqn.prefix hm (Nat.one_lt_pow (by decide : 2 ≠ 0) ha) (hc.pow_right 2)
    let t := sig M / (2*M-sig M) + 1
    let L := max b t
    have ht {z : ℕ} (h : sig M < (2*M-sig M)*z) : t ≤ z :=
      (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hD)).mpr (h.trans_eq (mul_comm _ _))
    have hL : 3 ≤ L := hb.trans (le_max_left _ _)
    have hlp : L ≤ p := max_le (hmin p hp hpda)
      (ht (hbound p hp (dvd_pow hpda (by decide : 2 ≠ 0))))
    obtain ⟨last, more⟩ := node hk hall hD (hlp.trans (hpa.trans hr))
    by_cases h1 : r = 1
    · rw [h1, mul_one] at hpe
      subst a
      exact finish hm hp he hL hlp hr hc hw eqn hs last
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd h1
    have hpos : 0 < r := Nat.pos_of_mul_pos_left (hpe ▸ (show 0 < a by omega) : 0 < p^e*r)
    have hpr' : p+1 ≤ r := (htail q hq hd).trans (Nat.le_of_dvd hpos hd)
    have hu : 0 < p^e := Nat.pow_pos hp.pos
    have hbudget : p^e*r ≤ R := hpe.symm.le.trans hr
    have hur := (Nat.mul_le_mul_left (p^e) (show p ≤ r by omega)).trans hbudget
    have hpp := (Nat.mul_le_mul_right p (Nat.le_self_pow he.ne' p)).trans hur
    have child (j : ℕ) (hj : j < nextK cut M k) :
        check cut n (M*(p^e)^2) (sig (M*(p^e)^2)) (p+1) (R/(p^e)) (nextK cut M k) j = true := by
      have hbr := branches_sound (more j hj) eqn hc (by omega) hr (by omega)
        (max_le hw (ht hw')) hL hlp hp hfirst hpp
      have hpow := powers_sound hbr hp.pos he ((Nat.le_div_iff_mul_le hp.pos).mpr hur)
      have hcp : Nat.Coprime M (p^e) := (Nat.coprime_mul_iff_right.mp (hpe ▸ hc)).1
      rw [sig_mul (hcp.pow_right 2), ← geom_eq hp]
      exact hpow
    have hleft : Nat.Coprime M r := (Nat.coprime_mul_iff_right.mp (hpe ▸ hc)).2
    have hc' := Nat.coprime_mul_iff_left.mpr ⟨hleft, (hpr.pow_left e).pow_left 2⟩
    rw [hpe, mul_pow, ← mul_assoc] at hs eqn ⊢
    exact ih (by unfold nextK; split <;> omega) child (Nat.mul_pos hm (Nat.pow_pos hu))
      (by omega) ((Nat.le_div_iff_mul_le hu).mpr ((mul_comm r _).le.trans hbudget))
      hc' (by omega) htail eqn hs

theorem bounded {T m : ℕ} (hk : 0 < k)
    (h : ∀ j < k, verify T cut k j = true)
    (hm : Odd m) (hw : Odd w) (hw1 : 1 < w) (hwc : ¬ w.Prime)
    (eqn : Eqn m w) (hb : m ≤ T^2) : m = 9018009 ∧ w = 22021 := by
  have hs := (eqn.odd hm hw).1
  obtain ⟨a, rfl⟩ := square_of_odd_sig hm hs
  have ha := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp hm
  have ha1 : 1 < a := by
    have hn : a ≠ 1 := by
      rintro rfl
      rw [one_pow] at eqn
      exact hw1.ne' eqn.one
    have := Nat.odd_iff.mp ha
    omega
  have hmin (q : ℕ) (hq : q.Prime) (hd : q ∣ a) : 3 ≤ q := by
    have := Nat.odd_iff.mp (ha.of_dvd_nat hd)
    have := hq.two_le
    omega
  have hr := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hb
  have hall : ∀ j < k, check cut 16 1 (sig 1) 3 T k j = true := by
    rw [sig_one]
    exact h
  simpa only [one_mul] using check_sound hk hall (by decide) ha1 hr (nine_le hw hw1 hwc)
    (Nat.coprime_one_left _) (by decide) hmin (by rwa [one_mul]) (by rwa [one_mul])

end Descartes.Search
