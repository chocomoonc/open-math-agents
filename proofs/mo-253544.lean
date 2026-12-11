import OMAStatements.S_mo_253544
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_253544.main := by
  intro a
  have h := fourierIntegral_gaussian (b := 1) (by simp) (a : ℂ)
  simp only [neg_mul, one_mul, div_one, mul_one] at h
  exact h
