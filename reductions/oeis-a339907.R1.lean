import OMAStatements.S_oeis_a339907
import Mathlib

/-!
# Reduction oeis-a339907.R1: Lehmer's classical reductions of the totient problem

A composite `n` with `k * φ(n) = n - 1` is split by parity, squarefreeness and the number of
distinct prime factors.

* `H1` (even `n > 2`): `φ(n)` is even, so `k * φ(n)` is even while `n - 1` is odd. Classical.
* `H2` (non-squarefree `n`): if `p ^ 2 ∣ n` then `p` divides both `φ(n)` and `n`, hence cannot
  divide `n - 1`. Classical (Lehmer 1932: a solution is odd and squarefree).
* `H3` (`n = p * q` with distinct primes): `(p - 1) * (q - 1)` would divide
  `p * q - 1 - (p - 1) * (q - 1) = p + q - 2`, which is too small. The two-prime case is
  elementary.
* `H4` (odd squarefree `n` with at least three prime factors) is the open core of Lehmer's
  totient problem.

The odd squarefree case is cut by `n = ∏ p ∈ n.primeFactors, p`: no prime factor gives `n = 1`
and one prime factor makes `n` prime, so a composite has two (`H3`) or at least three (`H4`).
-/

-- Reduction oeis-a339907.R1 of oeis-a339907
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a339907_R1

/-- Even numbers above 2. -/
def H1 : Prop := ∀ n k : ℕ, 2 < n → Even n → k * Nat.totient n ≠ n - 1

/-- Numbers that are not squarefree. -/
def H2 : Prop := ∀ n k : ℕ, 1 < n → ¬ Squarefree n → k * Nat.totient n ≠ n - 1

/-- Products of two distinct primes. -/
def H3 : Prop := ∀ p q k : ℕ, p.Prime → q.Prime → p ≠ q → k * Nat.totient (p * q) ≠ p * q - 1

/-- Odd squarefree numbers with at least three prime factors: the open core. -/
def H4 : Prop := ∀ n k : ℕ, Odd n → Squarefree n → 3 ≤ n.primeFactors.card → k * Nat.totient n ≠ n - 1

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

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a339907.main := by
  intro h1 h2 h3 h4 n k hn hnp
  rcases Nat.even_or_odd n with he | ho
  · have h2n : n ≠ 2 := fun h => hnp (h ▸ Nat.prime_two)
    exact h1 n k (by omega) he
  · by_cases hsq : Squarefree n
    · rcases squarefree_composite_cases hn hnp hsq with ⟨p, q, hp, hq, hpq, rfl⟩ | hc
      · exact h3 p q k hp hq hpq
      · exact h4 n k ho hsq hc
    · exact h2 n k hn hsq

end OMA.R_oeis_a339907_R1
