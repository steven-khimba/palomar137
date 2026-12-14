module

public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős Problem 137

The main result is the multiple-prime variant attributed to Erdős. For every
fixed `k`, every sufficiently long interval `(m, m+n]` has at least `k`
distinct primes whose exponent in the interval product is exactly one,
uniformly in the positive starting point `m`.

The inclusive version covers `[m, m+n]`. A consequence says that only finitely
many pairs `(length, offset)` with length at least three can have powerful
interval product. This finiteness statement does not decide whether any such
block exists.
-/

@[expose] public section

open Filter

def Target137 : Prop := ∀ k : ℕ, ∀ᶠ n in atTop,
    ∀ (m : ℕ) (_hm : 0 < m),
    let N := ∏ x ∈ Finset.Ioc m (m + n), x
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧ p ∣ N ∧ ¬ p ^ 2 ∣ N

def Inclusive137 : Prop := ∀ k : ℕ, ∀ᶠ n in atTop, ∀ m : ℕ, 0 < m →
  let N := ∏ x ∈ Finset.Icc m (m+n), x
  ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧ p ∣ N ∧ ¬ p ^ 2 ∣ N

def Nat.Full (k n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n
abbrev Nat.Powerful : ℕ → Prop := (2).Full

namespace Erdos137.erdos_137.variants

theorem multiple_powerful_factors : Target137 := by
  sorry

theorem inclusive : Inclusive137 := by
  sorry

theorem finite_powerful_blocks :
    {z : ℕ × ℕ | 3 ≤ z.1 ∧ (∏ x ∈ Finset.Ioc z.2 (z.2+z.1), x).Powerful}.Finite := by
  sorry

end Erdos137.erdos_137.variants
