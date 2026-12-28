module

public import Descartes.Results
public import Descartes.Ratios
public import Descartes.Interval
public import Descartes.DensityReal

public section

/-! Finite uniqueness and its consequences. The unrestricted conjecture is open. -/

namespace Descartes

/-- In the broader convention only the ordinary factor is bounded. -/
theorem unique_bounded {m w : ℕ} (hm : Odd m) (hw : Odd w) (hc : w.Composite)
    (he : sig m * (w+1) = 2*m*w) (hb : m ≤ 10^16) :
    m = 9018009 ∧ w = 22021 :=
  unique_through_16 hm hw hc he hb

theorem non_example_bound {m w : ℕ} (hm : Odd m) (hw : Odd w) (hc : w.Composite)
    (he : Eqn m w) (hne : (m,w) ≠ (9018009,22021)) : 10^16 < m := by
  by_contra! hb
  obtain ⟨rfl, rfl⟩ := unique_bounded hm hw hc he hb
  exact hne rfl

end Descartes

namespace DescartesNumber

theorem descartes_non_example_factor_gt_ten_pow_fourteen (m w : ℕ)
    (hf : IsDescartesFactorization m w) (hne : m * w ≠ descartesExample) :
    10 ^ 14 < m := by
  obtain ⟨hc, ho, _, he⟩ := hf
  obtain ⟨hm, hw⟩ := Nat.odd_mul.mp ho
  rw [← Descartes.sig_eq] at he
  by_contra! hb
  obtain ⟨rfl, rfl⟩ := Descartes.unique_through_14 hm hw hc he hb
  exact hne example_data.2.2.2

theorem descartes_non_example_factor_gt_ten_pow_sixteen (m w : ℕ)
    (hf : IsDescartesFactorization m w) (hne : m * w ≠ descartesExample) :
    10 ^ 16 < m := by
  obtain ⟨hc, ho, _, he⟩ := hf
  obtain ⟨hm, hw⟩ := Nat.odd_mul.mp ho
  rw [← Descartes.sig_eq] at he
  by_contra! hb
  obtain ⟨rfl, rfl⟩ := Descartes.unique_bounded hm hw hc he hb
  exact hne example_data.2.2.2

/-- Product version, using the minimum possible composite odd factor. -/
theorem descartes_number_unique_bounded (n : ℕ) (h : IsDescartesNumber n)
    (hn : n ≤ 9*10^16) : n = descartesExample := by
  obtain ⟨m,w,rfl,hf⟩ := h
  have hw := Descartes.nine_le (Nat.odd_mul.mp hf.2.1).2 hf.1.1 hf.1.2
  by_contra hne
  have hm := descartes_non_example_factor_gt_ten_pow_sixteen m w hf hne
  have hle := Nat.mul_le_mul_left m hw
  omega

end DescartesNumber
