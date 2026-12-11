import OMAStatements.S_mo_471139
import Mathlib

namespace OMA.S_mo_471139

private lemma countExcedance_two_pos : 1 ≤ countExcedance 2 := by
  unfold countExcedance
  have hsz : Nat.size 2 + 1 = 3 := by decide
  rw [hsz]
  refine Finset.card_pos.2 ⟨Equiv.swap (0 : Fin 3) 1, ?_⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  decide

private lemma countExcedance_three_le_one : countExcedance 3 ≤ 1 := by
  unfold countExcedance
  have hsz : Nat.size 3 + 1 = 3 := by decide
  rw [hsz, Finset.card_le_one]
  have hrhs : ((Finset.Ico 1 3).filter fun i => (3 : ℕ).testBit (i - 1)).image (fun i => 3 - i) =
      {1, 2} := by decide
  rw [hrhs]
  intro σ hσ τ hτ
  rw [Finset.mem_filter] at hσ hτ
  have huniq : ∀ π : Equiv.Perm (Fin 3),
      (Finset.univ.filter fun z : Fin 3 => z < π z).image (fun z => z.val + 1) = {1, 2} →
      π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0 := by
    intro π hπ
    have hmem1 : (1 : ℕ) ∈ (Finset.univ.filter fun z : Fin 3 => z < π z).image (fun z => z.val + 1) := by
      rw [hπ]; simp
    have hmem2 : (2 : ℕ) ∈ (Finset.univ.filter fun z : Fin 3 => z < π z).image (fun z => z.val + 1) := by
      rw [hπ]; simp
    rw [Finset.mem_image] at hmem1 hmem2
    obtain ⟨z1, hz1, hz1v⟩ := hmem1
    obtain ⟨z2, hz2, hz2v⟩ := hmem2
    have hz1_eq : z1 = 0 := Fin.ext (by omega)
    have hz2_eq : z2 = 1 := Fin.ext (by omega)
    subst hz1_eq; subst hz2_eq
    rw [Finset.mem_filter] at hz1 hz2
    have h1 : π 1 = 2 := by
      have hlt : (1 : ℕ) < (π 1).val := hz2.2
      exact Fin.ext (by omega)
    have h0 : π 0 = 1 := by
      have hlt : (0 : ℕ) < (π 0).val := hz1.2
      have hne : π 0 ≠ π 1 := π.injective.ne (by decide)
      rw [h1] at hne
      have hne' : (π 0).val ≠ 2 := fun h => hne (Fin.ext h)
      exact Fin.ext (by omega)
    have h2 : π 2 = 0 := by
      have hne0 : π 2 ≠ π 0 := π.injective.ne (by decide)
      have hne1 : π 2 ≠ π 1 := π.injective.ne (by decide)
      rw [h0] at hne0
      rw [h1] at hne1
      have hne0' : (π 2).val ≠ 1 := fun h => hne0 (Fin.ext h)
      have hne1' : (π 2).val ≠ 2 := fun h => hne1 (Fin.ext h)
      exact Fin.ext (by omega)
    exact ⟨h0, h1, h2⟩
  obtain ⟨hσ0, hσ1, hσ2⟩ := huniq σ hσ.2
  obtain ⟨hτ0, hτ1, hτ2⟩ := huniq τ hτ.2
  refine Equiv.ext fun i => ?_
  fin_cases i
  · exact hσ0.trans hτ0.symm
  · exact hσ1.trans hτ1.symm
  · exact hσ2.trans hτ2.symm

private lemma w_disproof : ¬ (∀ (m q s g t : ℕ), 0 < s → 0 < g →
    shifted m q (block s g t) = proposal s g t m q) := by
  intro h
  have h0 := h 0 1 1 1 0 (by decide) (by decide)
  have hlhs : shifted 0 1 (block 1 1 0) = (countExcedance 3 : ℚ) := by
    simp [shifted, block]
  have hrhs : proposal 1 1 0 0 1 = 2 * (countExcedance 2 : ℚ) + (countExcedance 1 : ℚ) := by
    simp [proposal, rowSum, Finset.sum_range_succ, coefficient, weight, shifted, block]
    ring
  rw [hlhs, hrhs] at h0
  have hle : (countExcedance 3 : ℚ) ≤ 1 := by exact_mod_cast countExcedance_three_le_one
  have hge : (1 : ℚ) ≤ (countExcedance 2 : ℚ) := by exact_mod_cast countExcedance_two_pos
  have hnn : (0 : ℚ) ≤ (countExcedance 1 : ℚ) := Nat.cast_nonneg _
  linarith

end OMA.S_mo_471139

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471139.main) := OMA.S_mo_471139.w_disproof
