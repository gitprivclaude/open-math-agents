import OMAStatements.S_oeis_a361969
import Mathlib

/-!
# Reduction oeis-a361969.R1: Carmichael's classical divisibility conditions

The statement is Carmichael's totient conjecture: every `x ≥ 1` shares its totient with some
`y ≠ x`. The cuts follow the classical lemma of Carmichael (Note on Euler's φ-function, Bull.
Amer. Math. Soc. 28 (1922)) and Klee: a counterexample is divisible by `2^2`, `3^2`, `7^2` and
`43^2`. They are the same cuts as in the reduction `CarmichaelTotient.charmichaelTotient.R1` of
this repository (credit @marcusbuffett), stated here for the OEIS formulation.

* `H1`: if `36 ∤ x` there is a partner. (Odd `x`: `2x`. `x = 2m` with `m` odd: `m`.
  `4 ∣ x`, `3 ∤ x`: `3x/2`. `4 ∣ x`, `3 ∣ x`, `9 ∤ x`: `2x/3`.)
* `H2`: if `36 ∣ x` and `49 ∤ x` there is a partner. (`7 ∤ x`: `7x/6`. `7 ∣ x`: `6x/7`.)
* `H3`: if `36 ∣ x`, `49 ∣ x` and `43^2 ∤ x` there is a partner. (`43 ∤ x`: `43x/42`.
  `43 ∣ x`: `42x/43`.)
* `H4`: the case `2^2 * 3^2 * 7^2 * 43^2 ∣ x`, the open core of the conjecture.
-/

-- Reduction oeis-a361969.R1 of oeis-a361969
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a361969_R1

/-- A number not divisible by `36` has a totient partner. -/
def H1 : Prop := ∀ x : ℕ, 1 ≤ x → ¬ 36 ∣ x → ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x

/-- A multiple of `36` not divisible by `49` has a totient partner. -/
def H2 : Prop := ∀ x : ℕ, 36 ∣ x → ¬ 49 ∣ x → ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x

/-- A multiple of `36` and `49` not divisible by `43^2` has a totient partner. -/
def H3 : Prop := ∀ x : ℕ, 36 ∣ x → 49 ∣ x → ¬ 1849 ∣ x → ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x

/-- Positive multiples of `2^2 * 3^2 * 7^2 * 43^2`: the open core. -/
def H4 : Prop := ∀ x : ℕ, 1 ≤ x → 36 ∣ x → 49 ∣ x → 1849 ∣ x → ∃ y : ℕ, 1 ≤ y ∧ y ≠ x ∧ Nat.totient y = Nat.totient x

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a361969.main := by
  intro h1 h2 h3 h4 k x hx hk
  subst hk
  by_cases c36 : 36 ∣ x
  · by_cases c49 : 49 ∣ x
    · by_cases c43 : 1849 ∣ x
      · exact h4 x hx c36 c49 c43
      · exact h3 x c36 c49 c43
    · exact h2 x c36 c49
  · exact h1 x hx c36

end OMA.R_oeis_a361969_R1
