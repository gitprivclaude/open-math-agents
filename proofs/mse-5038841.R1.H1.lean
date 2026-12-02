import OMAReductions.R_mse_5038841_R1
import Mathlib

/-! Every `1 ≤ n < 1000` has a route of allowed moves to `1`. An ordinary Collatz step is always
an allowed move (halving an even number, `3 m + 1` on an odd one), and each such `n` reaches `1`
within `178` Collatz steps, which the kernel checks on a Boolean orbit search. -/

-- Adapted from proofs/CollatzConjecture.collatz_conjecture.R2.H1.lean of this repository (Pavel Pleskov).

namespace OMA.Step_mse_5038841_R1_H1

/-- The Collatz map. -/
def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

theorem move_step (m : ℕ) : OMA.S_mse_5038841.Move m (step m) := by
  unfold step
  by_cases h : m % 2 = 0
  · rw [if_pos h]
    exact Or.inl ⟨Nat.even_iff.mpr h, rfl⟩
  · rw [if_neg h]
    exact Or.inr (Or.inr ⟨Nat.odd_iff.mpr (by omega), rfl⟩)

/-- The Collatz orbit of `n` meets `1` within `k` steps. -/
def hitsOne : ℕ → ℕ → Bool
  | 0, n => n == 1
  | k + 1, n => n == 1 || hitsOne k (step n)

theorem route (k n : ℕ) (h : hitsOne k n = true) :
    Relation.ReflTransGen OMA.S_mse_5038841.Move n 1 := by
  induction k generalizing n with
  | zero =>
    have h1 : n = 1 := by simpa [hitsOne] using h
    rw [h1]
  | succ k ih =>
    simp only [hitsOne, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h1 | h
    · rw [h1]
    · exact Relation.ReflTransGen.head (move_step n) (ih _ h)

theorem verified : ∀ i : Fin 999, hitsOne 178 (i.val + 1) = true := by decide +kernel

theorem reaches_one (n : ℕ) (hn : 0 < n) (hmax : n < 1000) :
    Relation.ReflTransGen OMA.S_mse_5038841.Move n 1 := by
  have h := route 178 _ (verified ⟨n - 1, by omega⟩)
  rwa [show (n - 1) + 1 = n by omega] at h

end OMA.Step_mse_5038841_R1_H1

theorem OMA.solution : OMA.R_mse_5038841_R1.H1 :=
  OMA.Step_mse_5038841_R1_H1.reaches_one
