import OMAReductions.R_oeis_a339817_R1
import Mathlib

/-!
# Reduction oeis-a339817.R1.H2.R1: the squarefree case of Lehmer's totient problem

This refines the reduction oeis-a339817.R1 by @loopstudioapp, whose step `H2` is the squarefree
case. A squarefree composite `n` with `k * φ(n) = n - 1` is split by parity and by the number
of distinct prime factors.

* `H1` (even `n > 2`): `φ(n)` is even, so `k * φ(n)` is even while `n - 1` is odd. Classical
  (Lehmer 1932: a solution is odd and squarefree).
* `H2` (`n = p * q` with distinct primes): `(p - 1) * (q - 1)` would divide
  `p * q - 1 - (p - 1) * (q - 1) = p + q - 2`, which is too small. The two-prime case is
  elementary.
* `H3` (odd squarefree `n` with at least three prime factors) is the open core of Lehmer's
  totient problem.

The odd case is cut by `n = ∏ p ∈ n.primeFactors, p`: no prime factor gives `n = 1` and one
prime factor makes `n` prime, so a composite has two (`H2`) or at least three (`H3`).
-/

-- Reduction oeis-a339817.R1.H2.R1 of step oeis-a339817.R1.H2
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a339817_R1_H2_R1

/-- Even numbers above 2. -/
def H1 : Prop := ∀ n k : ℕ, 2 < n → Even n → k * Nat.totient n ≠ n - 1

/-- Products of two distinct primes. -/
def H2 : Prop := ∀ p q k : ℕ, p.Prime → q.Prime → p ≠ q → k * Nat.totient (p * q) ≠ p * q - 1

/-- Odd squarefree numbers with at least three prime factors: the open core. -/
def H3 : Prop := ∀ n k : ℕ, Odd n → Squarefree n → 3 ≤ n.primeFactors.card → k * Nat.totient n ≠ n - 1

/-- A squarefree composite is a product of two distinct primes or has at least three prime
factors. -/
theorem squarefree_composite_cases {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime) (hsq : Squarefree n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q) ∨ 3 ≤ n.primeFactors.card := by
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  rcases Nat.lt_or_ge n.primeFactors.card 3 with hlt | hge
  · left
    obtain hc | hc | hc : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
        n.primeFactors.card = 2 := by omega
    · rw [Finset.card_eq_zero] at hc
      rw [hc, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hs⟩ := Finset.card_eq_one.mp hc
      have hmem : p ∈ n.primeFactors := by rw [hs]; exact Finset.mem_singleton_self p
      rw [hs, Finset.prod_singleton] at hprod
      apply absurd _ hnp
      rw [← hprod]
      exact Nat.prime_of_mem_primeFactors hmem
    · obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.mp hc
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hs]; simp)
      have hq : q.Prime := Nat.prime_of_mem_primeFactors (by rw [hs]; simp)
      rw [hs, Finset.prod_pair hpq] at hprod
      exact ⟨p, q, hp, hq, hpq, hprod.symm⟩
  · exact Or.inr hge

theorem main : H1 → H2 → H3 → OMA.R_oeis_a339817_R1.H2 := by
  intro h1 h2 h3 n y hn hnp hsq
  rcases Nat.even_or_odd n with he | ho
  · have h2n : n ≠ 2 := fun h => hnp (h ▸ Nat.prime_two)
    exact h1 n y (by omega) he
  · rcases squarefree_composite_cases hn hnp hsq with ⟨p, q, hp, hq, hpq, rfl⟩ | hc
    · exact h2 p q y hp hq hpq
    · exact h3 n y ho hsq hc

end OMA.R_oeis_a339817_R1_H2_R1
