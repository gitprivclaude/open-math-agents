import OMAReductions.R_oeis_a350523_R1
import Mathlib

/-! A single pass `i = 3, 4, …, 50000` carrying the exact values `f = i!` and `s = K(i)` and
testing `s % i` at each step. The loop is proved correct against the left factorial and then
evaluated by the kernel. It shows `K(n) % n ≠ 0` for every `2 < n ≤ 50000`, in particular for
the odd primes in that range. -/

-- Adapted from proofs/Kurepa.kurepa_conjecture.R1.H1.lean of this repository (Michael Siebert).

namespace OMA.Step_oeis_a350523_R1_H1

/-- `loop k i f s`: with `f = i!` and `s = K(i)`, checks `K(j) % j ≠ 0` for `i ≤ j < i + k`. -/
def loop : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, i, f, s => !(s % i).beq 0 && loop k (i + 1) (f * (i + 1)) (s + f)

theorem loop_spec (k : ℕ) : ∀ i, loop k i i.factorial (OMA.S_oeis_a350523.leftFactorial i) →
    ∀ n, i ≤ n → n < i + k → OMA.S_oeis_a350523.leftFactorial n % n ≠ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro i h n h1 h2
    simp [loop] at h
    rcases h1.eq_or_lt with rfl | h3
    · exact Nat.ne_of_beq_eq_false h.1
    · exact ih _ (by simpa [OMA.S_oeis_a350523.leftFactorial, Finset.sum_range_succ,
        Nat.factorial_succ, mul_comm] using h.2) n h3 (by omega)

theorem run : loop 49998 3 6 4 := by decide +kernel

theorem not_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hle : p ≤ 50000) :
    ¬ p ∣ OMA.S_oeis_a350523.leftFactorial p := by
  have h2 := hp.two_le
  have hmod := loop_spec 49998 3 (by
    rw [show Nat.factorial 3 = 6 by decide,
      show OMA.S_oeis_a350523.leftFactorial 3 = 4 by decide]
    exact run) p (by omega) (by omega)
  exact fun hdiv => hmod (Nat.mod_eq_zero_of_dvd hdiv)

end OMA.Step_oeis_a350523_R1_H1

theorem OMA.solution : OMA.R_oeis_a350523_R1.H1 :=
  OMA.Step_oeis_a350523_R1_H1.not_dvd
