module

public import Descartes.Base

@[expose] public section

/-!
# Pruning a partial factorization

Inequalities are stated with cleared positive denominators. In particular, the test
at the end of the Bernoulli argument uses natural division, including the floor.
-/

namespace Descartes

/-- The obligatory part of `sig M` after cancelling its common divisor with `M`. -/
def requiredPart (M : ℕ) : ℕ := sig M / Nat.gcd (sig M) M

theorem required_dvd {M N w : ℕ} (eqn : Eqn (M*N) w) (hm : 0 < M)
    (hc : Nat.Coprime M N) (ho : Odd (sig M)) : requiredPart M ∣ N*w := by
  unfold Eqn at eqn
  rw [sig_mul hc] at eqn
  have h : sig M ∣ 2 * (M * (N*w)) := by
    rw [← mul_assoc M, ← mul_assoc, ← eqn]
    exact dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
  have hg := Nat.gcd_pos_of_pos_right (sig M) hm
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left hg).mp
  rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact ho.coprime_two_right.dvd_of_dvd_mul_left h

/-- Strip all occurrences of primes in the inclusive interval, retaining multiplicities
outside it. -/
def outsidePart (E L R : ℕ) : ℕ :=
  (E.primeFactorsList.filter fun q => decide (q < L ∨ R < q)).prod

theorem outside_dvd {E N w L R : ℕ} (hd : E ∣ N*w)
    (hi : ∀ q : ℕ, q.Prime → q ∣ N → L ≤ q ∧ q ≤ R) : outsidePart E L R ∣ w := by
  unfold outsidePart
  apply Nat.Coprime.dvd_of_dvd_mul_left (m := N)
  · generalize hv : List.filter _ E.primeFactorsList = v
    have ht : ∀ q ∈ v, Nat.Coprime q N := by
      rw [← hv]
      intro q hq
      obtain ⟨hq',hout⟩ := List.mem_filter.mp hq
      have hp := Nat.prime_of_mem_primeFactorsList hq'
      apply hp.coprime_iff_not_dvd.mpr
      intro hdq
      have := hi q hp hdq
      have : q < L ∨ R < q := of_decide_eq_true hout
      omega
    clear hv
    induction v with
    | nil => simp
    | cons q v ih =>
      rw [List.prod_cons]
      exact (ht q (by simp)).mul_left (ih fun r hr => ht r (List.mem_cons_of_mem _ hr))
  · refine dvd_trans List.filter_sublist.prod_dvd_prod ?_
    by_cases he : E = 0
    · simp [he]
    rwa [Nat.prod_primeFactorsList he]

theorem required_outside_dvd {M N w L R : ℕ} (eqn : Eqn (M*N) w) (hm : 0 < M)
    (hc : Nat.Coprime M N) (ho : Odd (sig M))
    (hi : ∀ q : ℕ, q.Prime → q ∣ N → L ≤ q ∧ q ≤ R) :
    outsidePart (requiredPart M) L R ∣ w :=
  outside_dvd (required_dvd eqn hm hc ho) hi

/-- The integer value of the residual square-root budget. -/
def room (T M : ℕ) : ℕ := Nat.sqrt (T^2 / M)

theorem le_room {M a T : ℕ} (hm : 0 < M) (h : M * a^2 ≤ T^2) : a ≤ room T M := by
  apply Nat.le_sqrt.mpr
  rw [Nat.le_div_iff_mul_le hm, ← pow_two, mul_comm]
  exact h

theorem two_primes_budget {a p q r R : ℕ} (ha : 0 < a) (hr : a ≤ R)
    (hl : ∀ t : ℕ, t.Prime → t ∣ a → p ≤ t)
    (hq : q.Prime) (hdq : q ∣ a^2) (hr' : r.Prime) (hdr : r ∣ a^2) (hne : q ≠ r) :
    p^2 ≤ R := by
  have hq' := hq.dvd_of_dvd_pow hdq
  have hr'' := hr'.dvd_of_dvd_pow hdr
  have hd := ((Nat.coprime_primes hq hr').mpr hne).mul_dvd_of_dvd_of_dvd hq' hr''
  rw [pow_two]
  exact (Nat.mul_le_mul (hl q hq hq') (hl r hr' hr'')).trans ((Nat.le_of_dvd ha hd).trans hr)

private theorem sum_step (q n : ℕ) :
    (∑ j ∈ Finset.range (n + 1 + 1), q^j) =
      q * (∑ j ∈ Finset.range (n + 1), q^j) + 1 := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ', pow_zero]

private theorem prime_ratio {q p : ℕ} (hq : q.Prime) (hp : 0 < p) (hpq : p ≤ q) (n : ℕ) :
    (p-1) * sig (q^n) ≤ p * q^n := by
  rw [sig_pow hq]
  suffices (p-1) * (∑ j ∈ Finset.range (n+1), q^j) + 1 ≤ p * q^n by omega
  induction n with
  | zero => simp; omega
  | succ n ih =>
    rw [sum_step, pow_succ']
    have h := Nat.mul_le_mul_left q ih
    have h' : p - 1 + 1 ≤ q := by omega
    linarith only [h, h']

/-- Bernoulli's inequality at `-1/p`, in integral form. For `k ≥ p` the
left hand side is clipped to zero. -/
theorem bernoulli_integral (p k : ℕ) :
    (p-k) * p^k ≤ p * (p-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : p ≤ k+1
    · rw [Nat.sub_eq_zero_of_le hk, zero_mul]
      exact Nat.zero_le _
    have h : (p-(k+1)) * p ≤ (p-k) * (p-1) := by
      rw [Nat.mul_sub, mul_one, Nat.sub_mul, Nat.sub_mul]
      have h1 := Nat.mul_le_mul_right p (show k+1 ≤ p by omega)
      rw [add_mul, one_mul] at h1 ⊢
      omega
    rw [pow_succ, pow_succ]
    calc
      _ = (p-(k+1)) * p * p^k := by ring
      _ ≤ (p-k) * (p-1) * p^k := Nat.mul_le_mul_right _ h
      _ = ((p-k) * p^k) * (p-1) := by ring
      _ ≤ _ := by rw [← mul_assoc p]; exact Nat.mul_le_mul_right _ ih

/-- For a positive square whose prime divisors are all at least `p`, each distinct
prime uses at least one unit of the exponent budget. -/
theorem ratio_ge_power {a p k : ℕ} (ha : 0 < a) (hp : 0 < p)
    (hl : ∀ q : ℕ, q.Prime → q ∣ a → p ≤ q) (hk : a < p^(k+1)) :
    (p-1)^k * sig (a^2) ≤ p^k * a^2 := by
  induction a using Nat.recOnPrimePow generalizing k with
  | zero => omega
  | one =>
    simpa using Nat.pow_le_pow_left (Nat.sub_le p 1) k
  | prime_pow_mul a q n hq hnd hn ih =>
    have ha' := Nat.pos_of_mul_pos_left ha
    have hpq := hl q hq (dvd_mul_of_dvd_left (dvd_pow_self q hn.ne') _)
    have hqn := hpq.trans (Nat.le_self_pow hn.ne' q)
    have hsmall := (Nat.mul_le_mul_right a hqn).trans_lt hk
    rw [pow_succ'] at hsmall
    have hak := Nat.lt_of_mul_lt_mul_left hsmall
    cases k with
    | zero => rw [pow_zero] at hak; omega
    | succ k =>
      have ht := ih ha' (fun r hr hd => hl r hr (dvd_mul_of_dvd_right hd _)) hak
      have hmul := Nat.mul_le_mul (prime_ratio hq hp hpq (n*2)) ht
      rw [pow_mul] at hmul
      have hcop := ((hq.coprime_iff_not_dvd.mpr hnd).pow_left n).pow_left 2
      rw [mul_pow, sig_mul (hcop.pow_right 2), pow_succ' (p-1), pow_succ' p]
      exact (mul_mul_mul_comm _ _ _ _).le.trans (hmul.trans (mul_mul_mul_comm _ _ _ _).le)

/-- The linear form used in the search, obtained by composing the two inequalities. -/
theorem ratio_ge_linear {a p k : ℕ} (ha : 0 < a) (hp : 0 < p)
    (hl : ∀ q : ℕ, q.Prime → q ∣ a → p ≤ q) (hk : a < p^(k+1)) :
    (p-k) * sig (a^2) ≤ p * a^2 := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := k) hp)
  calc
    _ = (p-k) * p^k * sig (a^2) := by ring
    _ ≤ p * (p-1)^k * sig (a^2) :=
      Nat.mul_le_mul_right _ (bernoulli_integral p k)
    _ = p * ((p-1)^k * sig (a^2)) := mul_assoc _ _ _
    _ ≤ p * (p^k * a^2) := Nat.mul_le_mul_left _ (ratio_ge_power ha hp hl hk)
    _ = _ := by ring

/-- `N / sig N = sig M * (1 + 1 / w) / (2*M)`, after clearing denominators. -/
theorem ratio_identity {M N w : ℕ} (eqn : Eqn (M*N) w) (hc : Nat.Coprime M N) :
    N * (2*M*w) = sig N * (sig M * (w+1)) := by
  unfold Eqn at eqn
  rw [sig_mul hc] at eqn
  linarith only [eqn]

theorem bernoulli_prune {M a w p k : ℕ} (eqn : Eqn (M * a^2) w) (hc : Nat.Coprime M a)
    (ha : 0 < a) (hw : 0 < w) (hp : 0 < p)
    (hl : ∀ q : ℕ, q.Prime → q ∣ a → p ≤ q) (hk : a < p^(k+1)) :
    p * (2*M - sig M) ≤ 2*k*M + p*sig M / w := by
  have hs : 0 < sig (a^2) := (Nat.pow_pos ha).trans_le (le_sig _)
  have h : (p-k) * (2*M*w) ≤ p * (sig M * (w+1)) := by
    apply Nat.le_of_mul_le_mul_right _ hs
    calc
      _ = (p-k) * sig (a^2) * (2*M*w) := by ring
      _ ≤ p * a^2 * (2*M*w) := Nat.mul_le_mul_right _ (ratio_ge_linear ha hp hl hk)
      _ = _ := by rw [mul_assoc, ratio_identity eqn (hc.pow_right 2)]; ring
  rw [Nat.sub_mul, Nat.sub_le_iff_le_add] at h
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
  suffices p * (2*M) - (2*k*M + p*sig M) ≤ p*sig M / w by omega
  rw [Nat.le_div_iff_mul_le hw, Nat.sub_mul, Nat.sub_le_iff_le_add]
  linarith only [h]

theorem bernoulli_prune_lower {M a w p k W : ℕ} (eqn : Eqn (M * a^2) w)
    (hc : Nat.Coprime M a) (ha : 0 < a) (hW : 0 < W) (hlw : W ≤ w) (hp : 0 < p)
    (hl : ∀ q : ℕ, q.Prime → q ∣ a → p ≤ q) (hk : a < p^(k+1)) :
    p * (2*M - sig M) ≤ 2*k*M + p*sig M / W :=
  (bernoulli_prune eqn hc ha (hW.trans_le hlw) hp hl hk).trans
    (Nat.add_le_add_left (Nat.div_le_div_left hlw hW) _)

/-- Two extra copies of the prime shift the geometric sum by two terms. -/
theorem prime_sig_step {q : ℕ} (hq : q.Prime) (n : ℕ) :
    sig (q^(n+2)) = q^2 * sig (q^n) + (q+1) := by
  rw [sig_pow hq, sig_pow hq, sum_step q (n+1), sum_step q n]
  ring

/-- If the first even exponent already has defect greater than `M`, the recurrence
for the defect keeps it strictly greater than `M` at every later even exponent.
This uses `sig M ≥ M` and works even when the final natural subtraction truncates. -/
theorem quadratic_prune {M q a : ℕ} (hq : q.Prime) (ha : 0 < a)
    (hc : Nat.Coprime M (q^(2*a))) (hd : 2*(M*q^(2*a)) - sig (M*q^(2*a)) ≤ M) :
    (2*M - sig M)*q^2 ≤ M + sig M*(q+1) := by
  by_contra h
  have h0 := Nat.lt_of_not_ge h
  have h1 := h0.trans_le (Nat.mul_le_mul_right (q^2) (show 2*M - sig M ≤ M by
    have := le_sig M
    omega))
  rw [Nat.sub_mul] at h0
  have h2 : M + sig M * (q+1) + sig M * q^2 < 2*M*q^2 := by omega
  have hbad : ∀ b : ℕ, 0 < b → M + sig M * sig (q^(2*b)) < 2*(M*q^(2*b)) := by
    intro b hb
    induction b with
    | zero => omega
    | succ b ih =>
      rw [Nat.mul_succ, prime_sig_step hq, pow_add]
      by_cases hz : b = 0
      · rw [hz, mul_zero, pow_zero, sig_one]
        linarith only [h2]
      have ht := Nat.mul_lt_mul_of_pos_left (ih (Nat.pos_of_ne_zero hz))
        (Nat.pow_pos (n := 2) hq.pos)
      linarith only [h1, ht]
  rw [sig_mul hc, Nat.sub_le_iff_le_add] at hd
  exact (hbad a ha).not_ge hd

end Descartes
