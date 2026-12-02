import OMAReductions.R_oeis_a401314_R1
import Mathlib

/-! The iteration of `step` from `2 * n` reaches `2` for every `n < 1000`, within `146` steps,
which the kernel checks on a Boolean orbit search. -/

-- Adapted from proofs/CollatzConjecture.collatz_conjecture.R2.H1.lean of this repository (Pavel Pleskov).

namespace OMA.Step_oeis_a401314_R1_H1

/-- The orbit of `y` meets `2` within `k` steps. -/
def hitsTwo : ℕ → ℕ → Bool
  | 0, y => y == 2
  | k + 1, y => y == 2 || hitsTwo k (OMA.S_oeis_a401314.step y)

theorem witness (k y : ℕ) (h : hitsTwo k y = true) :
    ∃ t, OMA.S_oeis_a401314.step^[t] y = 2 := by
  induction k generalizing y with
  | zero => exact ⟨0, by simpa [hitsTwo] using h⟩
  | succ k ih =>
    simp only [hitsTwo, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact ⟨0, rfl⟩
    · obtain ⟨t, ht⟩ := ih _ h
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

theorem verified : ∀ i : Fin 1000, hitsTwo 146 (2 * i.val) = true := by decide +kernel

theorem reaches_two (n : ℕ) (hn : n < 1000) : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 :=
  witness 146 (2 * n) (verified ⟨n, hn⟩)

end OMA.Step_oeis_a401314_R1_H1

theorem OMA.solution : OMA.R_oeis_a401314_R1.H1 :=
  OMA.Step_oeis_a401314_R1_H1.reaches_two
