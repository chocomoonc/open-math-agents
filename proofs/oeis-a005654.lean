import OMAStatements.S_oeis_a005654
import Mathlib

open OMA.S_oeis_a005654

def C (n : ℕ) : ℚ := n.centralBinom
def B (n : ℕ) : ℚ := (n-1).choose (n/2)

theorem ratio (n : ℕ) : C (n+1) = 2*(2*(n : ℚ)+1)*C n/(n+1) := by
  rw [eq_div_iff (by positivity), mul_comm, C, C]
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

theorem half (n : ℕ) (hn : 0 < n := by omega) : (((2*n-1).choose n : ℕ) : ℚ) = C n/2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  rw [C, show 2*(k+1)-1 = 2*k+1 by omega, Nat.centralBinom, show 2*(k+1) = 2*k+1+1 by omega, Nat.choose_succ_succ' (2*k+1) k, ← Nat.choose_symm_half]
  push_cast
  ring

theorem OB (k : ℕ) : B (2*k+1) = C k ∧ B (2*k+2) = C (k+1)/2 := by
  rw [B, B, show 2*k+2-1 = 2*(k+1)-1 by omega, show (2*k+2)/2 = k+1 by omega, half (k+1)]
  simp [C, Nat.centralBinom, show (2*k+1)/2=k by omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a005654.main := by
  intro n hn
  have hc : OMA.S_oeis_a005654.residual C n = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [OMA.S_oeis_a005654.residual, Nat.reduceSubDiff, ratio]
    push_cast
    field_simp
    ring
  have hb : OMA.S_oeis_a005654.residual B n = 0 := by
    obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2*m+5 ∨ n = 2*m+6 := ⟨(n-5)/2, by omega⟩ <;>
    simp only [OMA.S_oeis_a005654.residual, Nat.reduceSubDiff] <;>
    simp only [show 2*m+3 = 2*(m+1)+1 by omega,
      show 2*m+4 = 2*(m+1)+2 by omega, show 2*m+5 = 2*(m+2)+1 by omega, show 2*m+6 = 2*(m+2)+2 by omega, OB, ratio] <;>
    push_cast <;> field_simp <;> ring
  unfold OMA.S_oeis_a005654.residual at *
  simp only [a, B, half n, half (n - 1), half (n - 2), half (n - 3), half (n - 4)] at *
  linear_combination hc/4 + hb/2
