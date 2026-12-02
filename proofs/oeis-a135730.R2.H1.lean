import OMAReductions.R_oeis_a135730_R2
import Mathlib

/-! Every starting value `1 ≤ n < 1000` of the `3x - 1` map reaches `1`, `5` or `17` within `122`
steps, which the kernel checks on a Boolean orbit search. -/

-- Adapted from proofs/CollatzConjecture.collatz_conjecture.R2.H1.lean of this repository (Pavel Pleskov).

namespace OMA.Step_oeis_a135730_R2_H1

/-- `y` is one of the three cycle minima `1`, `5`, `17`. -/
def isMin (y : ℕ) : Bool := y == 1 || y == 5 || y == 17

/-- The orbit of `y` meets `1`, `5` or `17` within `k` steps. -/
def hitsMin : ℕ → ℕ → Bool
  | 0, y => isMin y
  | k + 1, y => isMin y || hitsMin k (OMA.S_oeis_a135730.threexMinusOne y)

theorem isMin_spec (y : ℕ) (h : isMin y = true) : y = 1 ∨ y = 5 ∨ y = 17 := by
  simpa [isMin, or_assoc] using h

theorem witness (k y : ℕ) (h : hitsMin k y = true) :
    ∃ t, OMA.S_oeis_a135730.threexMinusOne^[t] y = 1 ∨
      OMA.S_oeis_a135730.threexMinusOne^[t] y = 5 ∨
      OMA.S_oeis_a135730.threexMinusOne^[t] y = 17 := by
  induction k generalizing y with
  | zero => exact ⟨0, isMin_spec y (by simpa [hitsMin] using h)⟩
  | succ k ih =>
    simp only [hitsMin, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, isMin_spec y h⟩
    · obtain ⟨t, ht⟩ := ih _ h
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

theorem verified : ∀ i : Fin 999, hitsMin 122 (i.val + 1) = true := by decide +kernel

theorem reaches (n : ℕ) (h0 : 0 < n) (hn : n < 1000) :
    ∃ k : ℕ, OMA.S_oeis_a135730.threexMinusOne^[k] n = 1 ∨
      OMA.S_oeis_a135730.threexMinusOne^[k] n = 5 ∨
      OMA.S_oeis_a135730.threexMinusOne^[k] n = 17 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact witness 122 (m + 1) (verified ⟨m, by omega⟩)

end OMA.Step_oeis_a135730_R2_H1

theorem OMA.solution : OMA.R_oeis_a135730_R2.H1 :=
  OMA.Step_oeis_a135730_R2_H1.reaches
