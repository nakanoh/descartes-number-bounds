module

public import Descartes.Interval
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section

/-! The exact rational forms of the bounds used after clearing denominators. -/

namespace Descartes

def z (M : ℕ) : ℚ := (sig M : ℚ) / (↑(2*M - sig M : ℕ) : ℚ)

variable {M N w p q a k : ℕ}

private theorem z_lt {i : ℕ} (hd : sig M < 2*M) (h : sig M < (2*M - sig M)*i) :
    z M < i := by
  have hpos : (0 : ℚ) < ↑(2*M - sig M : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hd)
  apply (div_lt_iff₀ hpos).mpr
  rw [mul_comm]
  exact_mod_cast h

theorem Eqn.prefix_rat (h : Eqn (M*N) w) (hm : 0 < M) (hn : 1 < N)
    (hc : Nat.Coprime M N) :
    0 < 2*M - sig M ∧ z M < w ∧ ∀ p : ℕ, p.Prime → p ∣ N → z M < p := by
  obtain ⟨hd, hw, hrest⟩ := h.prefix hm hn hc
  exact ⟨Nat.sub_pos_of_lt hd, z_lt hd hw, fun _ hp he => z_lt hd (hrest _ hp he)⟩

theorem Eqn.last_prime_rat (h : Eqn (M*q^(2*a)) w) (hm : 0 < M) (hq : q.Prime)
    (ha : 0 < a) (hc : Nat.Coprime M (q^(2*a))) (hs : Odd (sig (M*q^(2*a)))) :
    q ∣ sig M ∨ (z M < q ∧ (q : ℚ) < z M + 3/2) := by
  have hd := (h.prefix hm (Nat.one_lt_pow (by omega : 2*a ≠ 0) hq.one_lt) hc).1
  rcases h.last_prime hm hq (by omega) hc hs with hdiv | ⟨hl, hu⟩
  · exact Or.inl hdiv
  refine Or.inr ⟨z_lt hd hl, ?_⟩
  let D := 2*M - sig M
  have hpos : (0 : ℚ) < D := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hd)
  have hu' : (2 : ℚ) * D * q < 2 * sig M + 3 * D := by exact_mod_cast hu
  rw [← sub_lt_iff_lt_add, z, lt_div_iff₀ hpos]
  change ((q : ℚ) - 3/2) * D < sig M
  linarith only [hu']

theorem Eqn.ratio_rat (h : Eqn (M*N) w) (hc : Nat.Coprime M N)
    (hm : 0 < M) (hn : 0 < N) (hw : 0 < w) :
    (N : ℚ) / sig N = sig M * (1 + 1 / (w : ℚ)) / (2*M) := by
  have hS : (0 : ℚ) < sig N := Nat.cast_pos.mpr (hn.trans_le (le_sig _))
  have hM : (0 : ℚ) < M := Nat.cast_pos.mpr hm
  have hW : (0 : ℚ) < w := Nat.cast_pos.mpr hw
  have hi : (N : ℚ) * (2*M*w) = sig N * (sig M * (w+1 : ℚ)) := by
    exact_mod_cast ratio_identity h hc
  rw [div_eq_div_iff hS.ne' (mul_pos (by decide : (0:ℚ) < 2) hM).ne']
  apply mul_right_cancel₀ hW.ne'
  rw [mul_right_comm _ (sig N : ℚ), mul_assoc (sig M : ℚ), add_mul, div_mul_cancel₀ _ hW.ne',
    one_mul]
  linarith only [hi]

theorem bernoulli_rat (ha : 0 < a) (hp : 0 < p)
    (hl : ∀ q : ℕ, q.Prime → q ∣ a → p ≤ q) (hk : a < p^(k+1)) :
    (1 : ℚ) - k / (p : ℚ) ≤ (1 - 1 / (p : ℚ))^k ∧
      (1 - 1 / (p : ℚ))^k ≤ (a : ℚ)^2 / sig (a^2) := by
  have hP : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  have hS : (0 : ℚ) < sig (a^2) := Nat.cast_pos.mpr ((Nat.pow_pos ha).trans_le (le_sig _))
  have hpow := pow_pos hP k
  have id (u : ℚ) : 1 - u / (p : ℚ) = (p-u)/p := by
    rw [sub_div, div_self hP.ne']
  rw [id 1, div_pow, id k, div_le_div_iff₀ hP hpow, div_le_div_iff₀ hpow hS]
  have hnonneg : (0 : ℚ) ≤ p - 1 := sub_nonneg.mpr (by exact_mod_cast hp)
  constructor
  · by_cases hkp : k ≤ p
    · have ht := Nat.cast_le (α := ℚ) |>.mpr (bernoulli_integral p k)
      rw [Nat.cast_mul, Nat.cast_sub hkp, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub hp, Nat.cast_one] at ht
      exact ht.trans_eq (mul_comm _ _)
    · have hlt : (p : ℚ) < k := by exact_mod_cast Nat.lt_of_not_ge hkp
      exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) hpow.le).trans
        (mul_nonneg (pow_nonneg hnonneg _) hP.le)
  · rw [← Nat.cast_one (R := ℚ), ← Nat.cast_sub hp, mul_comm ((a : ℚ)^2)]
    exact_mod_cast ratio_ge_power ha hp hl hk

end Descartes
