import OMAReductions.R_mo_412276_R1
import Mathlib

/-! Collatz for the powers `3 ^ x` with `x ≤ 60`: each of them reaches `1` within `752` steps,
which the kernel checks on a Boolean orbit search. -/

-- Adapted from proofs/CollatzConjecture.collatz_conjecture.R2.H1.lean of this repository (Pavel Pleskov).

namespace OMA.Step_mo_412276_R1_H1

/-- The orbit of `n` meets `1` within `k` steps. -/
def hitsOne : ℕ → ℕ → Bool
  | 0, n => n == 1
  | k + 1, n => n == 1 || hitsOne k (OMA.S_mo_412276.T n)

theorem witness (k n : ℕ) (h : hitsOne k n = true) :
    ∃ t, OMA.S_mo_412276.T^[t] n = 1 := by
  induction k generalizing n with
  | zero => exact ⟨0, by simpa [hitsOne] using h⟩
  | succ k ih =>
    simp only [hitsOne, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact ⟨0, rfl⟩
    · obtain ⟨t, ht⟩ := ih _ h
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

theorem verified : ∀ i : Fin 61, hitsOne 752 (3 ^ i.val) = true := by decide +kernel

theorem reaches_one (x : ℕ) (hx : x ≤ 60) : ∃ j : ℕ, OMA.S_mo_412276.T^[j] (3 ^ x) = 1 :=
  witness 752 (3 ^ x) (verified ⟨x, by omega⟩)

end OMA.Step_mo_412276_R1_H1

theorem OMA.solution : OMA.R_mo_412276_R1.H1 :=
  OMA.Step_mo_412276_R1_H1.reaches_one
