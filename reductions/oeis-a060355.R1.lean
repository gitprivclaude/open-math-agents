import OMAStatements.S_oeis_a060355
import Mathlib

/-!
# Reduction oeis-a060355.R1: congruence conditions for three consecutive powerful numbers

The statement is Erdős's conjecture that no three consecutive integers are powerful. A number that
is `2 (mod 4)` or `3, 6 (mod 9)` is not powerful, so a triple `n, n + 1, n + 2` of powerful numbers
needs `n ≡ 7, 27` or `35 (mod 36)` (E. Beckon, On consecutive triples of powerful numbers,
Rose-Hulman Undergrad. Math. J. 20 (2019)). These are the same cuts as in the reduction
`Erdos364.erdos_364.R1` of this repository (credit @marcusbuffett), stated here for the OEIS
formulation.

* `H1`: no triple starts at an `n` that is not `3 (mod 4)` (one of the three is `2 (mod 4)`).
* `H2`: no triple starts at an `n` whose residue modulo `9` is not `0`, `7` or `8` (the multiple
  of `3` among the three is not a multiple of `9`).
* `H3`: no triple starts at `n ≡ 7, 27, 35 (mod 36)`, the open core.
-/

-- Reduction oeis-a060355.R1 of oeis-a060355
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a060355_R1

/-- The start of a triple is `3 (mod 4)`. -/
def H1 : Prop := ∀ n : ℕ, n % 4 ≠ 3 → ¬ (OMA.S_oeis_a060355.IsPowerful n ∧ OMA.S_oeis_a060355.IsPowerful (n + 1) ∧ OMA.S_oeis_a060355.IsPowerful (n + 2))

/-- The start of a triple is `0`, `7` or `8 (mod 9)`. -/
def H2 : Prop := ∀ n : ℕ, n % 9 ≠ 0 → n % 9 ≠ 7 → n % 9 ≠ 8 → ¬ (OMA.S_oeis_a060355.IsPowerful n ∧ OMA.S_oeis_a060355.IsPowerful (n + 1) ∧ OMA.S_oeis_a060355.IsPowerful (n + 2))

/-- The three remaining classes modulo `36`: the open core. -/
def H3 : Prop := ∀ n : ℕ, (n % 36 = 7 ∨ n % 36 = 27 ∨ n % 36 = 35) → ¬ (OMA.S_oeis_a060355.IsPowerful n ∧ OMA.S_oeis_a060355.IsPowerful (n + 1) ∧ OMA.S_oeis_a060355.IsPowerful (n + 2))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a060355.main := by
  intro h1 h2 h3
  rintro ⟨n, hn⟩
  by_cases c4 : n % 4 = 3
  · by_cases c9 : n % 9 = 0 ∨ n % 9 = 7 ∨ n % 9 = 8
    · exact h3 n (by omega) hn
    · exact h2 n (fun h => c9 (Or.inl h)) (fun h => c9 (Or.inr (Or.inl h)))
        (fun h => c9 (Or.inr (Or.inr h))) hn
  · exact h1 n c4 hn

end OMA.R_oeis_a060355_R1
