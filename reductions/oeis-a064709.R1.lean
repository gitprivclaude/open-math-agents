import OMAStatements.S_oeis_a064709
import Mathlib

/-!
# Reduction oeis-a064709.R1: where the multiple of six sits in a run of nine

A run of nine consecutive integers with exactly two distinct prime factors contains a multiple
of 6, and a multiple of 6 with two distinct prime factors is `2 ^ a * 3 ^ b`. Two such multiples
six apart would be consecutive 3-smooth multiples of 6, which only happens below 54, so the
multiple of 6 is unique and sits at offset 3, 4 or 5 of the run (`H1`).

* `H2` is the centred position: the run is `A - 4, ..., A + 4` with `A = 2 ^ a * 3 ^ b`. Here the
  two multiples of 5 in the run are forced to be `2 ^ u * 5 ^ v` or `3 ^ u * 5 ^ v`, which gives
  exponential equations with only small solutions. This is the mechanism behind the theorem of
  Eggleton and MacDougall (Math. Mag. 81 (2008), 235-248) that no run of ten exists: a run of ten
  with a unique multiple of 6 contains the centred run of nine.
* `H3` is the two skew positions `A - 3, ..., A + 5` and `A - 5, ..., A + 3`. This is the open
  part of the conjecture. For `a >= 3` and `b >= 2` it forces five numbers such as `A / 2 - 1`,
  `A / 2 + 1`, `A / 3 - 1`, `A / 3 + 1`, `A / 4 + 1` to be prime powers, and no fixed set of small
  primes excludes all exponent pairs: sieving `3 <= a <= 200`, `2 <= b <= 200` with the primes
  below 2000 leaves 8 pairs for the first position (for instance `(a, b) = (18, 144)`) and 15
  for the second.
-/

-- Reduction oeis-a064709.R1 of oeis-a064709
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a064709_R1

/-- In a run of nine, a number `2 ^ a * 3 ^ b` with `a, b ≥ 1` sits at offset 3, 4 or 5. -/
def H1 : Prop :=
  ∀ m : ℕ, (∀ i : ℕ, i < 9 → (m + i).primeFactors.card = 2) →
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      (m + 3 = 2 ^ a * 3 ^ b ∨ m + 4 = 2 ^ a * 3 ^ b ∨ m + 5 = 2 ^ a * 3 ^ b)

/-- No run of nine is centred at a number `2 ^ a * 3 ^ b`. -/
def H2 : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    ¬ ∀ i : ℕ, i < 9 → (2 ^ a * 3 ^ b - 4 + i).primeFactors.card = 2

/-- No run of nine has a number `2 ^ a * 3 ^ b` at offset 3 or at offset 5. -/
def H3 : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    (¬ ∀ i : ℕ, i < 9 → (2 ^ a * 3 ^ b - 3 + i).primeFactors.card = 2) ∧
    (¬ ∀ i : ℕ, i < 9 → (2 ^ a * 3 ^ b - 5 + i).primeFactors.card = 2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a064709.main := by
  intro h1 h2 h3
  rintro ⟨m, hm⟩
  obtain ⟨a, b, ha, hb, h⟩ := h1 m hm
  rcases h with h | h | h
  · have e : 2 ^ a * 3 ^ b - 3 = m := by rw [← h]; omega
    exact (h3 a b ha hb).1 (by rw [e]; exact hm)
  · have e : 2 ^ a * 3 ^ b - 4 = m := by rw [← h]; omega
    exact h2 a b ha hb (by rw [e]; exact hm)
  · have e : 2 ^ a * 3 ^ b - 5 = m := by rw [← h]; omega
    exact (h3 a b ha hb).2 (by rw [e]; exact hm)

end OMA.R_oeis_a064709_R1
