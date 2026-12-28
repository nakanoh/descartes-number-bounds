module

/-
Copyright 2025, 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE.
Definitions adapted from FormalConjecturesForMathlib/Data/Nat/Prime/Composite.lean
and FormalConjectures/Wikipedia/DescartesNumber.lean. The proof below uses the
local divisor-sum API.
-/
public import Descartes.Base

@[expose] public section

abbrev Nat.Composite (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime

namespace DescartesNumber
open scoped ArithmeticFunction.sigma
open Descartes

def descartesExample : ℕ := 198585576189

def IsDescartesFactorization (m w : ℕ) : Prop :=
  w.Composite ∧ Odd (m * w) ∧ Nat.Coprime m w ∧ σ 1 m * (w + 1) = 2 * m * w

def IsDescartesNumber (n : ℕ) : Prop :=
  ∃ m w : ℕ, n = m * w ∧ IsDescartesFactorization m w

theorem example_data :
    9018009 = (3003 : ℕ)^2 ∧ 3003 = (3 : ℕ)*7*11*13 ∧
    22021 = (19 : ℕ)^2*61 ∧ 9018009*22021 = descartesExample := by decide

theorem example_sigma : sig 9018009 = 18035199 := by
  rw [show 9018009 = (3 : ℕ)^2 * (7^2 * (11^2 * 13^2)) by decide,
    sig_mul (by decide), sig_mul (by decide), sig_mul (by decide),
    sig_pow Nat.prime_three, sig_pow Nat.prime_seven, sig_pow (by norm_num : Nat.Prime 11),
    sig_pow (by norm_num : Nat.Prime 13)]
  norm_num [Finset.sum_range_succ]

theorem example_pair : IsDescartesFactorization 9018009 22021 := by
  refine ⟨⟨by decide, ?_⟩, ⟨99292788094, by decide⟩, by decide, ?_⟩
  · intro hp
    rcases hp.eq_one_or_self_of_dvd 361 ⟨61, by decide⟩ with h | h <;> omega
  · rw [← sig_eq, example_sigma]

theorem isDescartesNumber_descartesExample : IsDescartesNumber descartesExample :=
  ⟨9018009, 22021, example_data.2.2.2.symm, example_pair⟩

end DescartesNumber
