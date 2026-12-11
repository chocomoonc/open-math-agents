import OMAStatements.S_mo_89325
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_89325.main := by
  intro b hint
  have hnorm : ∀ x : ℝ, ‖OMA.S_mo_89325.integrand 0 b x‖ = |x|⁻¹ * Real.exp (-x ^ 2 / 2) := by
    intro x
    simp only [OMA.S_mo_89325.integrand, norm_mul, Complex.norm_exp, Complex.norm_real,
      Real.norm_eq_abs]
    congr 1
    · rw [abs_inv]; congr 1
      rw [show x ^ 2 + (0:ℝ) ^ 2 = x ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_abs]
    · congr 1
      simp [Complex.add_re, Complex.mul_re, pow_two]
  have hg : MeasureTheory.Integrable
      (fun x => Real.exp (1 / 2) * ‖OMA.S_mo_89325.integrand 0 b x‖) := hint.norm.const_mul _
  have hon : MeasureTheory.IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc 0 1) := by
    refine MeasureTheory.Integrable.mono' hg.integrableOn ?_ ?_
    · exact (measurable_inv.aestronglyMeasurable)
    · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall ?_)
      intro x hx
      obtain ⟨hx0, hx1⟩ := hx
      rw [hnorm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0), abs_of_pos hx0]
      have he : Real.exp (1 / 2) * Real.exp (-x ^ 2 / 2) ≥ 1 := by
        rw [← Real.exp_add]
        have : 0 ≤ 1 / 2 + -x ^ 2 / 2 := by nlinarith
        simpa using Real.one_le_exp this
      have hxinv : 0 < x⁻¹ := inv_pos.mpr hx0
      nlinarith
  have hii : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hon
  rw [intervalIntegrable_inv_iff] at hii
  rcases hii with h | h
  · norm_num at h
  · exact h (Set.left_mem_uIcc)
