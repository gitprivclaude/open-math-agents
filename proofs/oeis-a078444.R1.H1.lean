import OMAReductions.R_oeis_a078444_R1
import Mathlib

/-! The inequality `sqrt (p * q) > (p + q) / 2 - 1` for the consecutive primes
`p = Nat.nth Nat.Prime n`, `q = Nat.nth Nat.Prime (n + 1)` with `1 ≤ n ≤ 50`. On the table of the
first 52 primes the integer inequality `(p + q - 2) ^ 2 < 4 * p * q`, written without subtraction,
is checked in the kernel. -/

-- Prime table adapted from proofs/Firoozbakht.firoozbakht_conjecture.R1.H1.lean of this repository (Doğa Özden, @dogaozden).

namespace OMA.Step_oeis_a078444_R1_H1

/-- The first 52 primes. -/
def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239]

/-- Each table entry is prime and is preceded by exactly its index many primes. -/
theorem table : ∀ i < 52, Nat.Prime (L.getD i 0) ∧ Nat.count Nat.Prime (L.getD i 0) = i := by
  decide +kernel

/-- `(p + q - 2) ^ 2 < 4 * p * q` for neighbours `p, q` of the table, expanded. -/
theorem ineq : ∀ n < 51, L.getD n 0 * L.getD n 0 + L.getD (n + 1) 0 * L.getD (n + 1) 0 + 4 <
    2 * L.getD n 0 * L.getD (n + 1) 0 + 4 * L.getD n 0 + 4 * L.getD (n + 1) 0 := by
  decide +kernel

theorem nth_eq (i : ℕ) (hi : i < 52) : Nat.nth Nat.Prime i = L.getD i 0 := by
  obtain ⟨h1, h2⟩ := table i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

theorem sqrt_mul_step (p q : ℕ) (h : p * p + q * q + 4 < 2 * p * q + 4 * p + 4 * q) :
    Real.sqrt ((p : ℝ) * (q : ℝ)) > ((p : ℝ) + (q : ℝ)) / 2 - 1 := by
  have hpq : (0 : ℝ) ≤ (p : ℝ) * (q : ℝ) := mul_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg q)
  have hc : (p : ℝ) * p + q * q + 4 < 2 * p * q + 4 * p + 4 * q := by exact_mod_cast h
  have hs := Real.sqrt_nonneg ((p : ℝ) * (q : ℝ))
  have hss := Real.mul_self_sqrt hpq
  by_contra hcon
  have h1 : 2 * Real.sqrt ((p : ℝ) * (q : ℝ)) ≤ (p : ℝ) + q - 2 := by linarith [not_lt.mp hcon]
  have h2 := mul_self_le_mul_self (by linarith) h1
  nlinarith [h2, hss, hc]

theorem mean_le (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 50) :
    Real.sqrt ((Nat.nth Nat.Prime n : ℝ) * (Nat.nth Nat.Prime (n + 1) : ℝ)) >
      ((Nat.nth Nat.Prime n : ℝ) + (Nat.nth Nat.Prime (n + 1) : ℝ)) / 2 - 1 := by
  rw [nth_eq n (by omega), nth_eq (n + 1) (by omega)]
  exact sqrt_mul_step (L.getD n 0) (L.getD (n + 1) 0) (ineq n (by omega))

end OMA.Step_oeis_a078444_R1_H1

theorem OMA.solution : OMA.R_oeis_a078444_R1.H1 :=
  OMA.Step_oeis_a078444_R1_H1.mean_le
