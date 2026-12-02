import OMAReductions.R_oeis_a252477_R1
import Mathlib

/-! Andrica's inequality for `1 ≤ n ≤ 50`. For consecutive primes `p < q` of the table of the
first 51 primes the integer inequality `(q - p - 1) ^ 2 < 4 * p`, written without subtraction, is
checked in the kernel; it gives `sqrt q < sqrt p + 1`. -/

-- Prime table adapted from proofs/Firoozbakht.firoozbakht_conjecture.R1.H1.lean of this repository (Doğa Özden, @dogaozden).

namespace OMA.Step_oeis_a252477_R1_H1

/-- The first 51 primes. -/
def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

/-- Each table entry is prime and is preceded by exactly its index many primes. -/
theorem table : ∀ i < 51, Nat.Prime (L.getD i 0) ∧ Nat.count Nat.Prime (L.getD i 0) = i := by
  decide +kernel

/-- `(q - p - 1) ^ 2 < 4 * p` for neighbours `p, q` of the table, expanded. -/
theorem ineq : ∀ n < 50, L.getD (n + 1) 0 * L.getD (n + 1) 0 + L.getD n 0 * L.getD n 0 + 1 <
    2 * L.getD n 0 * L.getD (n + 1) 0 + 2 * L.getD (n + 1) 0 + 2 * L.getD n 0 := by
  decide +kernel

theorem nth_eq (i : ℕ) (hi : i < 51) : Nat.nth Nat.Prime i = L.getD i 0 := by
  obtain ⟨h1, h2⟩ := table i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

theorem sqrt_step (p q : ℕ) (h : q * q + p * p + 1 < 2 * p * q + 2 * q + 2 * p) :
    Real.sqrt (q : ℝ) - Real.sqrt (p : ℝ) < 1 := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hc : (q : ℝ) * q + p * p + 1 < 2 * p * q + 2 * q + 2 * p := by exact_mod_cast h
  have ha := Real.sqrt_nonneg (p : ℝ)
  have haa := Real.mul_self_sqrt hp
  have hbb := Real.mul_self_sqrt hq
  by_contra hcon
  have h1 : Real.sqrt (p : ℝ) + 1 ≤ Real.sqrt (q : ℝ) := by linarith [not_lt.mp hcon]
  have h2 := mul_self_le_mul_self (by linarith) h1
  have h3 : 2 * Real.sqrt (p : ℝ) ≤ (q : ℝ) - p - 1 := by nlinarith [h2, haa, hbb]
  have h4 := mul_self_le_mul_self (by linarith) h3
  nlinarith [h4, haa, hc]

theorem andrica_le (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 50) :
    Real.sqrt (OMA.S_oeis_a252477.pr (n + 1)) - Real.sqrt (OMA.S_oeis_a252477.pr n) < 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hnext : OMA.S_oeis_a252477.pr (k + 1 + 1) = L.getD (k + 1) 0 := by
    rw [OMA.S_oeis_a252477.pr, Nat.add_sub_cancel, nth_eq (k + 1) (by omega)]
  have hthis : OMA.S_oeis_a252477.pr (k + 1) = L.getD k 0 := by
    rw [OMA.S_oeis_a252477.pr, Nat.add_sub_cancel, nth_eq k (by omega)]
  rw [hnext, hthis]
  exact sqrt_step (L.getD k 0) (L.getD (k + 1) 0) (ineq k (by omega))

end OMA.Step_oeis_a252477_R1_H1

theorem OMA.solution : OMA.R_oeis_a252477_R1.H1 :=
  OMA.Step_oeis_a252477_R1_H1.andrica_le
