import OMAStatements.S_mo_460068
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_460068.main := by
  intro K H ψ φ hψ hψc hφ hφc
  have key : ∀ y : EuclideanSpace ℝ (Fin 3),
      ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 ≤ K * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 := by
    intro y
    have h1 := H (fun z => ψ (z + y)) (hψ.comp (contDiff_id.add contDiff_const))
      (hψc.comp_homeomorph (Homeomorph.addRight y))
    have h2 : ∫ z, ψ (z + y) ^ 2 / ‖z‖ ^ 2 = ∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2 := by
      have h := integral_add_right_eq_self (μ := volume)
        (fun x : EuclideanSpace ℝ (Fin 3) => ψ x ^ 2 / ‖x - y‖ ^ 2) y
      simpa using h
    have h3 : ∫ z, ‖fderiv ℝ (fun z => ψ (z + y)) z‖ ^ 2 = ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 := by
      have h := integral_add_right_eq_self (μ := volume)
        (fun x : EuclideanSpace ℝ (Fin 3) => ‖fderiv ℝ ψ x‖ ^ 2) y
      rw [← h]
      congr 1
      ext z
      rw [fderiv_comp_add_right]
    rw [h2, h3] at h1
    exact h1
  have e1 : ∀ y : EuclideanSpace ℝ (Fin 3), ∫ x, ψ x ^ 2 * φ y ^ 2 / ‖x - y‖ ^ 2
      = (∫ x, ψ x ^ 2 / ‖x - y‖ ^ 2) * φ y ^ 2 := by
    intro y
    rw [← integral_mul_const]
    congr 1
    ext x
    ring
  have e2 : ∀ y : EuclideanSpace ℝ (Fin 3), ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 * φ y ^ 2
      = (∫ x, ‖fderiv ℝ ψ x‖ ^ 2) * φ y ^ 2 := fun y => integral_mul_const _ _
  simp_rw [e1, e2]
  rw [← integral_const_mul]
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin 3) => φ y ^ 2) := by
    apply (hφ.continuous.pow 2).integrable_of_hasCompactSupport
    have h := hφc.mul_left (f := φ)
    rw [pow_two]
    exact h
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall
      (fun y => mul_nonneg (integral_nonneg (fun x => by positivity)) (sq_nonneg _))
  · exact (hint.const_mul _).const_mul _
  · refine Filter.Eventually.of_forall (fun y => ?_)
    have h := mul_le_mul_of_nonneg_right (key y) (sq_nonneg (φ y))
    simpa [mul_assoc] using h
