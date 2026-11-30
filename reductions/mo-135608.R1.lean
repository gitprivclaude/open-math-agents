import OMAStatements.S_mo_135608
import Mathlib

/-!
# Reduction mo-135608.R1: Euler's `8n + 3` conjecture, `n ≤ 1000` and the open tail

The statement is Euler's conjecture that every `8n + 3` with `n ≥ 1` is `(2k - 1)^2 + 2p` with
`k ≥ 1` and `p` prime; B. Mazur (2012) calls it unsettled. The cut separates a verified range, as
the reduction `CollatzConjecture.collatz_conjecture.R2` of this repository (credit @Twalways)
does for the `3x + 1` problem.

* `H1`: `1 ≤ n ≤ 1000`, a finite computation (`k ≤ 23` suffices, `p ≤ 4001`).
* `H2`: `n > 1000`, the open tail.
-/

-- Reduction mo-135608.R1 of mo-135608
-- Credit: @gitprivclaude

namespace OMA.R_mo_135608_R1

/-- Euler's representation of `8n + 3` for `1 ≤ n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 1000 →
  ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8 * n + 3 = (2 * k - 1) ^ 2 + 2 * p

/-- Euler's representation of `8n + 3` for `n > 1000`: the open tail. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n →
  ∃ k p : ℕ, 0 < k ∧ p.Prime ∧ 8 * n + 3 = (2 * k - 1) ^ 2 + 2 * p

theorem main : H1 → H2 → type_of% @OMA.S_mo_135608.main := by
  intro h1 h2 n hn
  by_cases c : n ≤ 1000
  · exact h1 n hn c
  · exact h2 n (by omega)

end OMA.R_mo_135608_R1
