import OMAStatements.S_mo_332122
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_332122.main := by
  intro f
  refine ⟨fun x y => ?_, fun x y h1 h2 h3 h4 => ?_, ?_⟩
  · simp only [f]
    congr 2
    ring
  · simp only [f]
    rw [max_eq_right (by linarith)]
    norm_num
  · simp only [f]
    norm_num
