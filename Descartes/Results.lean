module

public import Descartes.CertifiedSearch
public import Descartes.Certificate12
public import Descartes.Certificate14
public import Descartes.Certificate16
public import Descartes.Example

public section

/-!
# The bounded result in the two conventions

The equation alone with the two parity assumptions and compositeness gives
a statement about the ordered pair. The coprime convention follows directly.
-/
namespace Descartes

theorem unique_through_12 {m w : ℕ} (hm : Odd m) (hw : Odd w) (hc : w.Composite)
    (he : Eqn m w) (hb : m ≤ 10^12) : m = 9018009 ∧ w = 22021 :=
  Search.bounded (by decide) Search.certificate12 hm hw hc.1 hc.2 he hb

theorem unique_through_14 {m w : ℕ} (hm : Odd m) (hw : Odd w) (hc : w.Composite)
    (he : Eqn m w) (hb : m ≤ 10^14) : m = 9018009 ∧ w = 22021 :=
  Search.bounded (by decide) Search.certificate14 hm hw hc.1 hc.2 he hb

theorem unique_through_16 {m w : ℕ} (hm : Odd m) (hw : Odd w) (hc : w.Composite)
    (he : Eqn m w) (hb : m ≤ 10^16) : m = 9018009 ∧ w = 22021 :=
  Search.bounded (by decide) Search.certificate16 hm hw hc.1 hc.2 he hb

end Descartes

namespace DescartesNumber

theorem descartes_non_example_factor_gt_ten_pow_twelve (m w : ℕ)
    (hf : IsDescartesFactorization m w) (hne : m * w ≠ descartesExample) :
    10 ^ 12 < m := by
  obtain ⟨hc, ho, _, he⟩ := hf
  obtain ⟨hm, hw⟩ := Nat.odd_mul.mp ho
  rw [← Descartes.sig_eq] at he
  by_contra! hb
  obtain ⟨rfl, rfl⟩ := Descartes.unique_through_12 hm hw hc he hb
  exact hne example_data.2.2.2

end DescartesNumber
