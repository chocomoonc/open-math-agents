import OMAStatements.S_mo_303926
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_303926.main := by
  intro a b t
  refine ⟨?_, ?_, ?_⟩
  · have h1 := ((Real.hasDerivAt_cos t).const_mul a)
    have h2 := ((Real.hasDerivAt_sin t).const_mul b)
    exact (h1.add h2).congr_deriv (by unfold OMA.S_mo_303926.fp; ring)
  · have h1 := ((Real.hasDerivAt_sin t).const_mul (-a))
    have h2 := ((Real.hasDerivAt_cos t).const_mul b)
    exact (h1.add h2).congr_deriv (by unfold OMA.S_mo_303926.f; ring)
  · unfold OMA.S_mo_303926.f OMA.S_mo_303926.fp
    have := Real.sin_sq_add_cos_sq t
    linear_combination (-(a^2+b^2)) * this
