import OMAStatements.S_mo_183108
import Mathlib

/-!
# Reduction mo-183108.R1: `binomial(2n, n) ≢ 2` modulo the prime `2n(n-1) + 1`, `n ≤ 300` and the open tail

The statement says that no `n ≥ 1` makes `p = 2n(n-1) + 1` prime with `binomial(2n, n) ≡ 2 (mod p)`;
the question reports no example among the primes of this form below `2 · 10^10`, and an answer
confirms it up to `n = 10^6`, without a proof. The cut separates a verified range, as the reduction
`CollatzConjecture.collatz_conjecture.R2` of this repository (credit @Twalways) does for the
`3x + 1` problem.

* `H1`: `1 ≤ n ≤ 300`, a finite computation of `binomial(2n, n)` modulo `2n(n-1) + 1`.
* `H2`: `n > 300`, the open tail.
-/

-- Reduction mo-183108.R1 of mo-183108
-- Credit: @gitprivclaude

namespace OMA.R_mo_183108_R1

/-- The statement for `1 ≤ n ≤ 300`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 300 → (2 * n * (n - 1) + 1).Prime →
  ¬ (Nat.choose (2 * n) n ≡ 2 [MOD 2 * n * (n - 1) + 1])

/-- The statement for `n > 300`: the open tail. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → (2 * n * (n - 1) + 1).Prime →
  ¬ (Nat.choose (2 * n) n ≡ 2 [MOD 2 * n * (n - 1) + 1])

theorem main : H1 → H2 → type_of% @OMA.S_mo_183108.main := by
  intro h1 h2 n hn hp
  by_cases c : n ≤ 300
  · exact h1 n hn c hp
  · exact h2 n (by omega) hp

end OMA.R_mo_183108_R1
