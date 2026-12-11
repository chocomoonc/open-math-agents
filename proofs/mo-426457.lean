import OMAStatements.S_mo_426457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_426457.main := by
  have h1 : ∀ y : ℝ, deriv (fun t : ℝ => t ^ 2 - y ^ 2) = fun t => 2 * t := by
    intro y
    funext t
    have h := ((hasDerivAt_pow 2 t).sub_const (y ^ 2)).deriv
    rw [h]
    norm_num
  have h2 : ∀ x : ℝ, deriv (fun t : ℝ => x ^ 2 - t ^ 2) = fun t => -(2 * t) := by
    intro x
    funext t
    have h := ((hasDerivAt_pow 2 t).const_sub (x ^ 2)).deriv
    rw [h]
    norm_num
  have h3 : ∀ x : ℝ, deriv (fun t : ℝ => 2 * t) x = 2 := by
    intro x
    have h := ((hasDerivAt_id x).const_mul (2 : ℝ)).deriv
    simpa using h
  have h4 : ∀ y : ℝ, deriv (fun t : ℝ => -(2 * t)) y = -2 := by
    intro y
    have h := (((hasDerivAt_id y).const_mul (2 : ℝ)).neg).deriv
    simpa using h
  refine ⟨fun x y => x ^ 2 - y ^ 2, ?_, ?_, (1 / 2, 0), (-1 / 2, 0), ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_fst.pow 2).sub (contDiff_snd.pow 2)
  · intro x y
    show deriv (deriv (fun t : ℝ => t ^ 2 - y ^ 2)) x
      + deriv (deriv (fun t : ℝ => x ^ 2 - t ^ 2)) y = 0
    rw [h1, h2, h3, h4]
    norm_num
  all_goals norm_num
