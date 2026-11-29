import OMAStatements.S_oeis_a075248
import Mathlib

/-!
# Reduction oeis-a075248.R2: residue classes for Sierpiński's conjecture on 5/n

The statement is Sierpiński's conjecture in cleared form: for every `n ≥ 2` there are positive
`x, y, z` with `5xyz = n(xy + yz + zx)`. As for the Erdős–Straus conjecture (see the reduction
`Erdos242.erdos_242.R1` of this repository and Mordell's classes modulo `840`), explicit identities
settle whole residue classes. Each identity takes `x = (n + d) / 5`, so that
`5/n - 1/x = d / M` with `M = n * x`, and writes `d / M` as a sum of two unit fractions.

* `H1`: `n` not `1 (mod 30)`. `n = 5m`: `(2m, 4m, 4m)`. `n ≡ 4 (mod 5)`: `d = 1`, `(x, 2M, 2M)`.
  `n ≡ 3`: `d = 2`, `(x, M, M)`. `n ≡ 2`: `d = 3`, `M` is even, `(x, M, M / 2)`.
  `n ≡ 1 (mod 5)`, `d = 4`: `n` even gives `(x, M / 2, M / 2)`, and `n` not `1 (mod 3)` gives
  `(x, M, M / 3)`.
* `H2`: `n` is `1 (mod 30)` and `0, 3, 5 (mod 7)`. `n = 7m`: `(2m, 5m, 70m)`.
  `n ≡ 3`: `d = 4`, `(x, 2M, 2M / 7)`. `n ≡ 5`: `d = 9`, `(x, M / 2, M / 7)`.
* `H3`: `n` is `1 (mod 30)` and `0, 7, 8 (mod 11)`. `n = 11m`: `(3m, 9m, 99m)`.
  `n ≡ 7`: `d = 4`, `(x, 3M, 3M / 11)`. `n ≡ 8`: `d = 14`, `(x, M / 3, M / 11)`.
* `H4`: `n` is `1 (mod 30)` and in none of the classes of `H2` and `H3`, the open core.
-/

-- Reduction oeis-a075248.R2 of oeis-a075248
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a075248_R2

/-- Denominators outside the class `1 (mod 30)`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n % 30 ≠ 1 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = n * (x * y + y * z + z * x)

/-- Denominators `1 (mod 30)` that are `0`, `3` or `5 (mod 7)`. -/
def H2 : Prop := ∀ n : ℕ, n % 30 = 1 → (n % 7 = 0 ∨ n % 7 = 3 ∨ n % 7 = 5) → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = n * (x * y + y * z + z * x)

/-- Denominators `1 (mod 30)` that are `0`, `7` or `8 (mod 11)`. -/
def H3 : Prop := ∀ n : ℕ, n % 30 = 1 → (n % 11 = 0 ∨ n % 11 = 7 ∨ n % 11 = 8) → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = n * (x * y + y * z + z * x)

/-- The remaining denominators `1 (mod 30)`: the open core. -/
def H4 : Prop := ∀ n : ℕ, 2 ≤ n → n % 30 = 1 → ¬ (n % 7 = 0 ∨ n % 7 = 3 ∨ n % 7 = 5) → ¬ (n % 11 = 0 ∨ n % 11 = 7 ∨ n % 11 = 8) → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = n * (x * y + y * z + z * x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a075248.main := by
  intro h1 h2 h3 h4 n hn
  by_cases c30 : n % 30 = 1
  · by_cases c7 : n % 7 = 0 ∨ n % 7 = 3 ∨ n % 7 = 5
    · exact h2 n c30 c7
    · by_cases c11 : n % 11 = 0 ∨ n % 11 = 7 ∨ n % 11 = 8
      · exact h3 n c30 c11
      · exact h4 n hn c30 c7 c11
  · exact h1 n hn c30

end OMA.R_oeis_a075248_R2
