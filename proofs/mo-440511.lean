import OMAStatements.S_mo_440511
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_440511.main := by
  intro K f
  constructor
  · intro hf x h
    have := hf.dist_le_mul (x + h) x
    simpa [Real.dist_eq] using this
  · intro H
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have := H y (x - y)
    simpa [Real.dist_eq] using this
