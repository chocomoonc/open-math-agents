import OMAStatements.S_mo_460685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_460685.main := by
  intro c hc p a ⟨hp, hun, hmax⟩
  have hp0 := hp 0
  have hp1 := hp 1
  have u0 := hun 0
  have u1 := hun 1
  have A1 := hmax 0 Finset.univ
  have A2 := hmax 0 ∅
  have B1 := hmax 1 ∅
  have B2 := hmax 1 {0}
  have B3 := hmax 1 {1}
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have h01 : ({0} : Finset (Fin 2)) ≠ {0, 1} := by decide
  have h11 : ({1} : Finset (Fin 2)) ≠ {0, 1} := by decide
  have h0e : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
  have h1e : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
  have hee : (∅ : Finset (Fin 2)) ≠ {0, 1} := by decide
  have hue : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
  have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases h0 : a 0 with _ | x <;> rcases h1 : a 1 with _ | y
  all_goals first
    | (rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl)
    | (rcases h2 x with rfl | rfl)
    | (rcases h2 y with rfl | rfl)
    | skip
  all_goals
    simp [OMA.S_mo_460685.val, OMA.S_mo_460685.hired, Finset.filter_insert,
      Finset.filter_singleton, h0, h1,
      hu, h01, h11, h0e, h1e, hee, hue] at A1 A2 B1 B2 B3 u0 u1
  all_goals linarith
