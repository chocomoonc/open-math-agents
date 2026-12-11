import OMAStatements.S_mo_59807
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_59807.main := by
  intro K _
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    refine ⟨x 0 - x 1, ?_⟩
    funext i
    fin_cases i <;> simp
  · intro t
    refine ⟨![t, 0, -t], by simp, ?_⟩
    funext i
    fin_cases i <;> simp
  · intro h
    have := congrFun h 0
    simp at this

