module

public import Descartes.Necessity

public section

/-!
All ratios are expressed by cross multiplication with the strictly positive
denominator `2*M - sig M`. The interval is open at both ends. Its integral
consequence uses natural division, so no coercion or rounding is involved.
-/

namespace Descartes

variable {M N p q e w : ℕ}

private theorem pair_le_sig (hn : 0 < N) (hd : p ∣ N) (hlt : p < N) :
    N + p ≤ sig N := by
  have hsub : ({N,p} : Finset ℕ) ⊆ N.divisors := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact Nat.mem_divisors_self _ hn.ne'
    · rw [Finset.mem_singleton.mp hk']
      exact Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩
  simpa only [Finset.sum_pair hlt.ne', sig] using
    (Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub)

theorem Eqn.prefix (h : Eqn (M*N) w) (hm : 0 < M) (hn : 1 < N) (hc : Nat.Coprime M N) :
    sig M < 2*M ∧ sig M < (2*M-sig M)*w ∧
      ∀ p : ℕ, p.Prime → p ∣ N → sig M < (2*M-sig M)*p := by
  have hn' : 0 < N := by omega
  have hs : 0 < sig M := hm.trans_le (le_sig M)
  have hsn : N < sig N := pair_le_sig hn' (one_dvd _) hn
  have hmn : sig M * sig N < 2*M*N := by
    rw [← sig_mul hc, Nat.mul_assoc]
    have := (h.defect (Nat.mul_pos hm hn')).1
    omega
  have h₁ : sig M < 2*M := Nat.lt_of_mul_lt_mul_right
    ((Nat.mul_lt_mul_of_pos_left hsn hs).trans hmn)
  have hd : 2*M - sig M + sig M = 2*M := Nat.sub_add_cancel h₁.le
  refine ⟨h₁, ?_, ?_⟩
  · unfold Eqn at h
    rw [sig_mul hc] at h
    have hlt := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsn hs)
      (Nat.succ_pos w)
    rw [h] at hlt
    have hw : sig M * (w+1) < 2*M*w := by
      apply Nat.lt_of_mul_lt_mul_right (a := N)
      linarith only [hlt]
    linarith only [hw, congrArg (fun x => x*w) hd]
  · intro p hp hdvd
    obtain ⟨u, hu⟩ := hdvd
    have hu' : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ hn' : 0 < p * u)
    have hul : u < N := by
      rw [hu]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hu'
    have hsum := pair_le_sig hn' (show u ∣ N from ⟨p, hu.trans (mul_comm p u)⟩) hul
    have hx := (Nat.mul_le_mul_left (sig M) hsum).trans_lt hmn
    rw [hu] at hx
    have hy : sig M * (p+1) < 2*M*p := by
      apply Nat.lt_of_mul_lt_mul_right (a := u)
      linarith only [hx]
    linarith only [hy, congrArg (fun x => x*p) hd]

private theorem prime_not_dvd_sum (hq : q.Prime) (e : ℕ) : ¬ q ∣ sig (q^e) := by
  cases e with
  | zero => simpa only [pow_zero, sig_one] using hq.not_dvd_one
  | succ e =>
    rw [sig_pow_succ hq, Nat.dvd_add_right (Nat.dvd_mul_right q _)]
    exact hq.not_dvd_one

theorem Eqn.last_dvd (h : Eqn (M*q^e) w) (hm : 0 < M) (hq : q.Prime) (he : 0 < e)
    (hc : Nat.Coprime M (q^e)) (hs : Odd (sig (M*q^e))) (hnd : ¬ q ∣ sig M) :
    2*(M*q^e) - sig (M*q^e) ∣ M := by
  have hpos := Nat.mul_pos hm (Nat.pow_pos hq.pos (n := e))
  have hd : ¬ q ∣ 2*(M*q^e) - sig (M*q^e) := by
    have ht : q ∣ 2*(M*q^e) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ he.ne') _) _
    rw [Nat.dvd_sub_iff_right (by have := (h.defect hpos).1; omega) ht,
      sig_mul hc, hq.dvd_mul]
    exact fun hx => hx.elim hnd (prime_not_dvd_sum hq e)
  exact (hq.coprime_pow_of_not_dvd hd).dvd_of_dvd_mul_right (h.dvd hpos hs)

/-- Two ways to strip a term from the same geometric sum. -/
private theorem sig_pow_identity (hq : q.Prime) (e : ℕ) :
    q * sig (q^e) + 1 = sig (q^e) + q^e*q := by
  rw [← sig_pow_succ hq, sig_pow hq, sig_pow hq, Finset.sum_range_succ, pow_succ]

/-- If the last prime misses the known divisor sum, the gap above the ratio
is strictly less than three halves. The same argument bounds the final defect. -/
theorem Eqn.last (h : Eqn (M*q^e) w) (hm : 0 < M) (hq : q.Prime) (he : 2 ≤ e)
    (hc : Nat.Coprime M (q^e)) (hs : Odd (sig (M*q^e))) (hnd : ¬ q ∣ sig M) :
    2*(2*M - sig M)*q < 2*sig M + 3*(2*M - sig M) ∧ 2*(M*q^e)-sig (M*q^e) ≤ M := by
  have he' : 0 < e := by omega
  have hb := Nat.le_of_dvd hm (h.last_dvd hm hq he' hc hs hnd)
  refine ⟨?_, hb⟩
  have h₁ := (h.prefix hm (Nat.one_lt_pow he'.ne' hq.one_lt) hc).1
  have h₂ := (h.defect (Nat.mul_pos hm (Nat.pow_pos hq.pos))).1
  let D := 2*M - sig M
  let d := 2*(M*q^e) - sig (M*q^e)
  have hD : D + sig M = 2*M := Nat.sub_add_cancel h₁.le
  have hd : d + sig M*sig (q^e) = 2*(M*q^e) := by
    rw [← sig_mul hc]
    exact Nat.sub_add_cancel (by omega)
  have hi : d*q + 2*M*q^e = d + D*q*q^e + sig M := by
    linarith only [hd, congrArg (fun x => x*q) hd, congrArg (fun x => x*q*q^e) hD,
      congrArg (fun x => sig M*x) (sig_pow_identity hq e)]
  change 2*D*q < 2*sig M + 3*D
  by_contra hfail
  have hbig : 4*M + D ≤ 2*D*q := by linarith only [hfail, hD]
  have hgap : 2*M < D*q := by
    have hDpos : 0 < D := Nat.sub_pos_of_lt h₁
    linarith only [hDpos, hbig]
  have hlo : D*q^e ≤ 2*d*q := by
    linarith only [hi, Nat.mul_le_mul_right (q^e) hbig]
  have hhi : 2*d*q < D*q^e := by
    have hl : 2*d < D*q := (Nat.mul_le_mul_left 2 hb).trans_lt hgap
    have ht := Nat.mul_lt_mul_of_pos_right hl hq.pos
    rw [mul_assoc D q q, ← sq] at ht
    exact ht.trans_le (Nat.mul_le_mul_left D (Nat.pow_le_pow_right hq.pos he))
  exact Nat.not_lt_of_le hlo hhi

/-- Integral version of the open interval. -/
theorem Eqn.last_options (h : Eqn (M*q^e) w) (hm : 0 < M) (hq : q.Prime) (he : 2 ≤ e)
    (hc : Nat.Coprime M (q^e)) (hs : Odd (sig (M*q^e))) (hnd : ¬ q ∣ sig M) :
    q = sig M / (2*M - sig M) + 1 ∨ q = sig M / (2*M - sig M) + 2 := by
  obtain ⟨hpos, _, hall⟩ := h.prefix hm (Nat.one_lt_pow (by omega : e ≠ 0) hq.one_lt) hc
  have hlt := hall q hq (dvd_pow_self _ (by omega))
  have hub := (h.last hm hq he hc hs hnd).1
  let D := 2*M - sig M
  have hD : 0 < D := Nat.sub_pos_of_lt hpos
  have hmin : sig M / D < q :=
    (Nat.div_lt_iff_lt_mul hD).mpr (by rw [mul_comm]; exact hlt)
  have hmax : q < sig M / D + 3 := by
    apply (Nat.mul_lt_mul_left hD).mp
    change 2*D*q < 2*sig M + 3*D at hub
    linarith only [hub, Nat.lt_mul_div_succ (sig M) hD]
  change q = sig M / D + 1 ∨ q = sig M / D + 2
  omega

/-- The prime divisor branch and the open interval branch, in a single statement. -/
theorem Eqn.last_prime (h : Eqn (M*q^e) w) (hm : 0 < M) (hq : q.Prime) (he : 2 ≤ e)
    (hc : Nat.Coprime M (q^e)) (hs : Odd (sig (M*q^e))) :
    q ∣ sig M ∨ (sig M < (2*M - sig M)*q ∧ 2*(2*M - sig M)*q < 2*sig M + 3*(2*M - sig M)) := by
  by_cases hd : q ∣ sig M
  · exact Or.inl hd
  have h₁ := h.prefix hm (Nat.one_lt_pow (by omega : e ≠ 0) hq.one_lt) hc
  exact Or.inr ⟨h₁.2.2 q hq (dvd_pow_self _ (by omega)), (h.last hm hq he hc hs hd).1⟩

/-- If the solution has an odd last prime outside the prime divisors of the
prefix sum, its value is uniquely determined by the prefix. -/
theorem Eqn.odd_candidate (h : Eqn (M*q^e) w) (hm : 0 < M) (hq : q.Prime) (he : 2 ≤ e)
    (hc : Nat.Coprime M (q^e)) (hs : Odd (sig (M*q^e))) (hnd : ¬ q ∣ sig M) (ho : Odd q) :
    let t := sig M / (2*M - sig M)
    q = if t % 2 = 0 then t+1 else t+2 := by
  have := h.last_options hm hq he hc hs hnd
  rw [Nat.odd_iff] at ho
  dsimp only
  split <;> omega

end Descartes
