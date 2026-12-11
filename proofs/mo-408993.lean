import OMAStatements.S_mo_408993

open OMA.S_mo_408993

namespace OMA.P_mo_408993

lemma sub_atoms (T : ℕ) (hT1 : 1 ≤ T) :
    (Finset.Icc (T : ℤ) (2 * (T : ℤ))) ×ˢ (Finset.Icc (0 : ℤ) (T : ℤ)) ⊆ latticeAtoms T := by
  intro z hz
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hz
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have hT : (1 : ℤ) ≤ (T : ℤ) := by exact_mod_cast hT1
  have a1 : (T : ℤ) ^ 2 ≤ z.1 ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have a2 : z.1 ^ 2 ≤ (2 * (T : ℤ)) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  have a3 : z.2 ^ 2 ≤ (T : ℤ) ^ 2 := pow_le_pow_left₀ h3 h4 2
  have a4 : (0 : ℤ) ≤ z.2 ^ 2 := sq_nonneg _
  have a5 : (1 : ℤ) ≤ (T : ℤ) ^ 2 := by nlinarith
  simp only [latticeAtoms, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, ?_⟩
  nlinarith

lemma card_box (T : ℕ) :
    ((Finset.Icc (T : ℤ) (2 * (T : ℤ))) ×ˢ (Finset.Icc (0 : ℤ) (T : ℤ))).card
      = (T + 1) * (T + 1) := by
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc]
  have e1 : (2 * (T : ℤ) + 1 - (T : ℤ)).toNat = T + 1 := by omega
  have e2 : ((T : ℤ) + 1 - 0).toNat = T + 1 := by omega
  rw [e1, e2]

lemma card_lb (T : ℕ) (hT1 : 1 ≤ T) : (T + 1) * (T + 1) ≤ (latticeAtoms T).card := by
  rw [← card_box T]
  exact Finset.card_le_card (sub_atoms T hT1)

lemma mass_lb (n : ℕ) : (n : ℝ) ≤ totalMass (n + 1) := by
  unfold totalMass
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hpos]
  have h := card_lb (n + 1) (by omega)
  have h' : (((n + 1 + 1) * (n + 1 + 1) : ℕ) : ℝ) ≤ ((latticeAtoms (n + 1)).card : ℝ) := by
    exact_mod_cast h
  push_cast at h' ⊢
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end OMA.P_mo_408993

theorem OMA.solution : type_of% @OMA.S_mo_408993.main := by
  exact Filter.tendsto_atTop_mono OMA.P_mo_408993.mass_lb tendsto_natCast_atTop_atTop
