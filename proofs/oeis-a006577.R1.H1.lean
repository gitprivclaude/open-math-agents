import OMAReductions.R_oeis_a006577_R1
import Mathlib

/-! Collatz for starting values `1 ≤ n < 1000`: each of them reaches `1` within `178` steps, which
the kernel checks on a Boolean orbit search. A witness of `∃ k, collatz^[k] n = 1` selects the
first branch in the definition of `a`, whose value is a natural number and hence not `-1`. -/

-- Adapted from proofs/CollatzConjecture.collatz_conjecture.R2.H1.lean of this repository (Pavel Pleskov).

namespace OMA.Step_oeis_a006577_R1_H1

/-- The orbit of `n` meets `1` within `k` steps. -/
def hitsOne : ℕ → ℕ → Bool
  | 0, n => n == 1
  | k + 1, n => n == 1 || hitsOne k (OMA.S_oeis_a006577.collatz n)

theorem witness (k n : ℕ) (h : hitsOne k n = true) :
    ∃ t, OMA.S_oeis_a006577.collatz^[t] n = 1 := by
  induction k generalizing n with
  | zero => exact ⟨0, by simpa [hitsOne] using h⟩
  | succ k ih =>
    simp only [hitsOne, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact ⟨0, rfl⟩
    · obtain ⟨t, ht⟩ := ih _ h
      exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

theorem verified : ∀ i : Fin 999, hitsOne 178 (i.val + 1) = true := by decide +kernel

theorem a_ne_neg_one (n : ℕ) (hn : 1 ≤ n) (hmax : n < 1000) : OMA.S_oeis_a006577.a n ≠ -1 := by
  have h := witness 178 _ (verified ⟨n - 1, by omega⟩)
  rw [show (n - 1) + 1 = n by omega] at h
  unfold OMA.S_oeis_a006577.a
  rw [dif_pos h]
  omega

end OMA.Step_oeis_a006577_R1_H1

theorem OMA.solution : OMA.R_oeis_a006577_R1.H1 :=
  OMA.Step_oeis_a006577_R1_H1.a_ne_neg_one
