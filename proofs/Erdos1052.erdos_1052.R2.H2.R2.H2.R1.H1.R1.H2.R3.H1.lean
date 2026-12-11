import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R3

/-! Reduce modulo 3: for odd `e`, `2 ^ e ≡ 2`; otherwise `p ^ e ≡ 1`, so `1 + p ^ e ≡ 2`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R3.H1 := by
  intro p e
  refine ⟨fun ⟨h, k, hk⟩ => ?_, ?_⟩
  · simp [hk, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h, pow_succ, pow_mul, Nat.mul_mod]
  rintro (h | ⟨h, k, rfl⟩)
  · simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h]
  · simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h, ← two_mul, pow_mul]
