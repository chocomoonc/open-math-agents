import OMAStatements.S_mo_507683
import Mathlib

namespace OMA.S_mo_507683

private theorem w_main : ∃ (G : Type) (grp : Group G), letI := grp
    Countable G ∧ ∃ (S : Finset G) (H : Subgroup G),
      (∀ g ∈ S, g⁻¹ ∈ S) ∧ (∀ g, (wordSizes S g).Nonempty) ∧ Hecke H ∧
      ∃ C d : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → growth S H n ≤ C * (n + 1) ^ d := by
  refine ⟨PUnit, inferInstance, inferInstance, {PUnit.unit}, ⊤, ?_, ?_, ?_, 1, 0, Nat.one_pos, ?_⟩
  · intro g hg
    simp at hg ⊢
  · intro g
    exact ⟨0, [], by simp, rfl, rfl⟩
  · intro g
    exact Set.toFinite _
  · intro n hn
    have hempty : {g : PUnit | wordLength ({PUnit.unit} : Finset PUnit) g = n} = ∅ := by
      ext g
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hlen
      have h0 : 0 ∈ wordSizes ({PUnit.unit} : Finset PUnit) g := ⟨[], by simp, rfl, rfl⟩
      have hle : wordLength ({PUnit.unit} : Finset PUnit) g ≤ 0 := Nat.sInf_le h0
      have heq : wordLength ({PUnit.unit} : Finset PUnit) g = n := hlen
      omega
    unfold growth
    rw [hempty, Set.image_empty, csSup_empty]
    simp

end OMA.S_mo_507683

theorem OMA.solution : type_of% @OMA.S_mo_507683.main := OMA.S_mo_507683.w_main
