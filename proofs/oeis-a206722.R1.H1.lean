import OMAReductions.R_oeis_a206722_R1
import Mathlib

/-! Firoozbakht's inequality for `1 ≤ n ≤ 50`. With the table of the first 51 primes it is the
integer inequality `p_(n+1) ^ n < p_n ^ (n+1)`, checked in the kernel. -/

-- Adapted from proofs/Firoozbakht.firoozbakht_conjecture.R1.H1.lean of this repository (Doğa Özden, @dogaozden).

namespace OMA.Step_oeis_a206722_R1_H1

/-- The first 51 primes. -/
def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

/-- Each table entry is prime and is preceded by exactly its index many primes. -/
theorem table : ∀ i < 51, Nat.Prime (L.getD i 0) ∧ Nat.count Nat.Prime (L.getD i 0) = i := by
  decide +kernel

/-- The integer form of the inequality on the table. -/
theorem ineq : ∀ n < 50, (L.getD (n + 1) 0) ^ (n + 1) < (L.getD n 0) ^ (n + 2) := by
  decide +kernel

theorem nth_eq (i : ℕ) (hi : i < 51) : Nat.nth Nat.Prime i = L.getD i 0 := by
  obtain ⟨h1, h2⟩ := table i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

/-- `a^(1/(m+1)) < b^(1/m)` from `a^m < b^(m+1)`. -/
theorem key (a b m : ℕ) (hm : 0 < m) (h : a ^ m < b ^ (m + 1)) :
    (a : ℝ) ^ (1 / ((m : ℝ) + 1)) < (b : ℝ) ^ (1 / (m : ℝ)) := by
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb' : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hx : ((a : ℝ) ^ (1 / ((m : ℝ) + 1))) ^ (m * (m + 1)) = (a : ℝ) ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha', ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  have hy : ((b : ℝ) ^ (1 / (m : ℝ))) ^ (m * (m + 1)) = (b : ℝ) ^ (m + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb', ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  apply lt_of_pow_lt_pow_left₀ (m * (m + 1)) (Real.rpow_nonneg hb' _)
  rw [hx, hy]
  exact_mod_cast h

theorem firoozbakht_le (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 50) :
    ((OMA.S_oeis_a206722.p (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))) <
      (OMA.S_oeis_a206722.p n : ℝ) ^ (1 / (n : ℝ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hnext : OMA.S_oeis_a206722.p (k + 1 + 1) = L.getD (k + 1) 0 := by
    rw [OMA.S_oeis_a206722.p, Nat.add_sub_cancel, nth_eq (k + 1) (by omega)]
  have hthis : OMA.S_oeis_a206722.p (k + 1) = L.getD k 0 := by
    rw [OMA.S_oeis_a206722.p, Nat.add_sub_cancel, nth_eq k (by omega)]
  rw [hnext, hthis, Nat.cast_add_one (k + 1)]
  exact key (L.getD (k + 1) 0) (L.getD k 0) (k + 1) (by omega) (ineq k (by omega))

end OMA.Step_oeis_a206722_R1_H1

theorem OMA.solution : OMA.R_oeis_a206722_R1.H1 :=
  OMA.Step_oeis_a206722_R1_H1.firoozbakht_le
