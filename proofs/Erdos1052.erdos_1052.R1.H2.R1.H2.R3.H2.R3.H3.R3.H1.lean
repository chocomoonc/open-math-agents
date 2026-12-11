import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3_H3_R3
import Mathlib

/-!
Step `H1` of the reduction `Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R3.H3.R3.H1`

For an odd prime `p` and `Even e ∨ p % 4 = 1`, `p ^ e % 4 = 1` (in the even case
`p ^ e = (p ^ 2) ^ k` and `p ^ 2 % 4 = 1`), so `1 + p ^ e % 4 = 2`: divisible by `2`
but not by `4`, hence `(1 + p ^ e).factorization 2 = 1` by
`Nat.Prime.pow_dvd_iff_le_factorization`.
-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3_H3_R3.H1 := by
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hpe : p ^ e % 4 = 1 := by
    rcases he with ⟨k, rfl⟩ | h4
    · have hsq : p ^ 2 % 4 = 1 := by
        rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h <;> rw [Nat.pow_mod, h]
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq]
      simp
    · rw [Nat.pow_mod, h4]
      simp
  have hn : 1 + p ^ e ≠ 0 := by positivity
  have a := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp (show 2 ^ 1 ∣ 1 + p ^ e by omega)
  have b := mt (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr (show ¬ 2 ^ 2 ∣ 1 + p ^ e by omega)
  omega
