import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R3_H3_R2

theorem OMA.aux_main : ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1) := by
  intro a ha
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have e : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
  refine ⟨Nat.factorization_eq_zero_of_not_dvd (by omega), ?_⟩
  rw [e]
  exact ⟨2 ^ b, rfl⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R3_H3_R2.H3 := OMA.aux_main
