import OMAStatements.S_arxiv_1910_05932
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_05932.main := by
  intro Γ _ _ _ U hU
  by_cases h2 : ∃ γ : Γ, γ ∉ U ∧ γ + γ ∈ U
  · exact Or.inr (Or.inl h2)
  by_cases h3 : ∃ γ : Γ, γ + γ ∉ U ∧ γ ∈ U
  · exact Or.inr (Or.inr (Or.inl h3))
  push Not at h2 h3
  have hdbl : ∀ γ : Γ, γ ∈ U → γ + γ ∈ U := fun γ hγ => by
    by_contra h
    exact h3 γ h hγ
  by_cases hneg : ∃ a ∈ U, a < 0
  · refine Or.inl ?_
    obtain ⟨a, haU, ha0⟩ := hneg
    refine ⟨a, ha0, fun x hx => ?_⟩
    rcases le_total a x with hax | hxa
    · exact hU (add_le_add_left hax a) (hdbl a haU)
    · exact hU (add_le_add_right hxa x) (hdbl x hx)
  · push Not at hneg
    by_cases hpos : ∃ b ∉ U, 0 < b
    · refine Or.inl ?_
      obtain ⟨b, hbU, hb0⟩ := hpos
      refine ⟨-b, neg_lt_zero.mpr hb0, fun x hx => ?_⟩
      by_contra hxb
      set m := max b (x + -b)
      have hmU : m ∉ U := by
        rcases max_choice b (x + -b) with h | h
        · rw [show m = b from h]; exact hbU
        · rw [show m = x + -b from h]; exact hxb
      have hmm : m + m ∉ U := h2 m hmU
      have hxle : x ≤ m + m := by
        calc x = b + (x + -b) := by abel
          _ ≤ m + m := add_le_add (le_max_left _ _) (le_max_right _ _)
      exact hmm (hU hxle hx)
    · push Not at hpos
      by_cases h0 : (0 : Γ) ∈ U
      · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
        ext x
        simp only [Set.mem_Ici]
        constructor
        · exact hneg x
        · intro hx
          exact hU hx h0
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        ext x
        simp only [Set.mem_Ioi]
        constructor
        · intro hx
          exact lt_of_le_of_ne (hneg x hx) (fun h => h0 (h ▸ hx))
        · intro hx
          by_contra hxU
          exact (not_lt.mpr (hpos x hxU)) hx
