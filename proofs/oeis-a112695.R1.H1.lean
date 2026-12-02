import OMAReductions.R_oeis_a112695_R1
import Mathlib

/-! Collatz for starting values `1 ≤ n < 1000`: each of them reaches `1` within `178` steps, which
the kernel checks on a Boolean orbit search. -/

-- Adapted from proofs/CollatzConjecture.collatz_conjecture.R2.H1.lean of this repository (Pavel Pleskov).

namespace OMA.Step_oeis_a112695_R1_H1

/-- The Collatz map with the parity test written as a remainder, which the kernel evaluates. -/
def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

theorem collatz_eq (n : ℕ) : OMA.S_oeis_a112695.collatz n = step n := by
  unfold OMA.S_oeis_a112695.collatz step
  by_cases h : Even n
  · rw [if_pos h, if_pos (Nat.even_iff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (Nat.even_iff.mpr h'))]

/-- The orbit of `n` meets `1` within `k` steps. -/
def hitsOne : ℕ → ℕ → Bool
  | 0, n => n == 1
  | k + 1, n => n == 1 || hitsOne k (step n)

theorem witness (k n : ℕ) (h : hitsOne k n = true) :
    ∃ t, OMA.S_oeis_a112695.collatz^[t] n = 1 := by
  induction k generalizing n with
  | zero => exact ⟨0, by simpa [hitsOne] using h⟩
  | succ k ih =>
    simp only [hitsOne, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact ⟨0, rfl⟩
    · obtain ⟨t, ht⟩ := ih _ h
      exact ⟨t + 1, by rw [Function.iterate_succ_apply, collatz_eq]; exact ht⟩

theorem verified : ∀ i : Fin 999, hitsOne 178 (i.val + 1) = true := by decide +kernel

theorem reaches_cycle (n : ℕ) (hn : 1 ≤ n) (hmax : n < 1000) :
    ∃ k : ℕ, OMA.S_oeis_a112695.IsInCollatzCycle (OMA.S_oeis_a112695.collatz^[k] n) := by
  have h := witness 178 _ (verified ⟨n - 1, by omega⟩)
  rw [show (n - 1) + 1 = n by omega] at h
  obtain ⟨t, ht⟩ := h
  exact ⟨t, Or.inr (Or.inr ht)⟩

end OMA.Step_oeis_a112695_R1_H1

theorem OMA.solution : OMA.R_oeis_a112695_R1.H1 :=
  OMA.Step_oeis_a112695_R1_H1.reaches_cycle
