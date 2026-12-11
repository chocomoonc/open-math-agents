import OMAStatements.S_mo_236590
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236590.main := by
  intro K _ c₀ c₁ c₂ c₃ u v hu
  constructor
  · intro h
    field_simp [hu] at h ⊢
    grind
  · intro h
    field_simp [hu] at h ⊢
    grind
