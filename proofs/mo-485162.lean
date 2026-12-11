import OMAStatements.S_mo_485162
import Mathlib

open OMA.S_mo_485162

theorem OMA.solution : type_of% @OMA.S_mo_485162.main := by
  have hrec : ∀ n : ℕ, B (n+1) = B n * (2*(2*n+1))/(n+1) := by
    intro n
    unfold B
    have h := Nat.succ_mul_centralBinom_succ n
    simp only [Nat.centralBinom_eq_two_mul_choose] at h
    have hq : ((n + 1 : ℚ)) * (Nat.choose (2 * (n + 1)) (n + 1) : ℚ) = 2 * (2 * n + 1) * (Nat.choose (2 * n) n : ℚ) := by
      exact_mod_cast h
    have hn : (n+1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [eq_div_iff hn]
    linear_combination hq
  constructor
  · intro n
    rw [hrec n, hrec (2*n)]
    have hn : (n+1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have h2n : (2*n+1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2*n)
    field_simp [hn, h2n]; push_cast; ring
  · intro n k
    rw [hrec n, hrec (n+k)]
    have hn : (n+1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hnk : (n+k+1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+k)
    field_simp [hn, hnk]; push_cast; ring
