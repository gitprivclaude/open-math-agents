import OMAStatements.S_oeis_a073101
import Mathlib

/-!
# Reduction oeis-a073101.R1: Mordell's residue classes for the Erdős–Straus conjecture

The statement is the Erdős–Straus conjecture in cleared form: for every `n ≥ 2` there are positive
`x, y, z` with `4xyz = n(xy + yz + zx)`. Explicit identities settle every `n` outside six residue
classes modulo `840` (L. J. Mordell, Diophantine Equations, 1969, chapter 30; the classes are OEIS
A240775). The same classes are reached for prime denominators by the reductions
`Erdos242.erdos_242.R1` and `Erdos242.erdos_242.R1.H1.R1` of this repository; here the cut is
stated for the OEIS formulation, which allows equal denominators.

Writing `M = n * x` for the chosen `x`:

* `H1`: `n` not `1 (mod 24)`. Even `n = 2m`: `(m, 2m, 2m)`. `n = 4k + 3`: `x = k + 1`,
  `y = z = 2M`. `n = 8k + 5`: `x = (n + 3) / 4`, `(x, M, M / 2)`. `n = 3m`: `(m, 6m, 6m)`.
  `n = 3k + 2`: `(n, k + 1, n(k + 1))`.
* `H2`: `n` is `1 (mod 24)` and `0, 2, 3 (mod 5)`. `n = 5m`: `(2m, 4m, 20m)`.
  `n ≡ 2`: `x = (n + 3) / 4`, `(x, 2M, 2M / 5)`. `n ≡ 3`: `x = (n + 7) / 4`, `(x, M / 2, M / 5)`.
* `H3`: `n` is `1 (mod 24)` and `0, 3, 5, 6 (mod 7)`. `n = 7m`: `(2m, 28m, 28m)`.
  `n ≡ 3`: `x = (n + 11) / 4`, `(x, 2M, 2M / 21)`. `n ≡ 5`: `x = (n + 23) / 4`,
  `(x, M / 2, M / 21)`. `n ≡ 6`: `x = (n + 15) / 4`, `(x, M, M / 14)`.
* `H4`: the six classes `1, 121, 169, 289, 361, 529 (mod 840)`, the open core.
-/

-- Reduction oeis-a073101.R1 of oeis-a073101
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a073101_R1

/-- Denominators outside the class `1 (mod 24)`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n % 24 ≠ 1 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + y * z + z * x)

/-- Denominators `1 (mod 24)` that are `0`, `2` or `3 (mod 5)`. -/
def H2 : Prop := ∀ n : ℕ, n % 24 = 1 → (n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3) → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + y * z + z * x)

/-- Denominators `1 (mod 24)` that are `0`, `3`, `5` or `6 (mod 7)`. -/
def H3 : Prop := ∀ n : ℕ, n % 24 = 1 → (n % 7 = 0 ∨ n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + y * z + z * x)

/-- Mordell's six residue classes modulo `840`: the open core. -/
def H4 : Prop := ∀ n : ℕ, 2 ≤ n → (n % 840 = 1 ∨ n % 840 = 121 ∨ n % 840 = 169 ∨ n % 840 = 289 ∨ n % 840 = 361 ∨ n % 840 = 529) → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (x * y + y * z + z * x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a073101.main := by
  intro h1 h2 h3 h4 n hn
  by_cases c24 : n % 24 = 1
  · by_cases c5 : n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3
    · exact h2 n c24 c5
    · by_cases c7 : n % 7 = 0 ∨ n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6
      · exact h3 n c24 c7
      · have a5 : n % 5 = 1 ∨ n % 5 = 4 := by omega
        have a7 : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := by omega
        refine h4 n hn ?_
        rcases a5 with a5 | a5 <;> rcases a7 with a7 | a7 | a7
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  · exact h1 n hn c24

end OMA.R_oeis_a073101_R1
