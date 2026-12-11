import OMAStatements.S_mo_412115
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_412115.main := by
  intro X _ μ R α A B w z p q G f D hR hA hB hα hpt hsupp hW hG _ _
  have hR2 : 0 < R ^ 2 := by positivity
  have hαR : R ^ 2 ≤ α := le_trans (le_mul_of_one_le_left hR2.le (le_max_left _ _)) hα
  have hαpos : 0 < α := lt_of_lt_of_le hR2 hαR
  have hAB : A ^ 2 + B ≤ α / R ^ 2 := by
    rw [le_div_iff₀ hR2]; exact le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hR2.le) hα
  set W := ∫ x, w x ^ 2 * ‖f x‖ ^ 2 ∂μ
  set Γ := ∫ x, G x ^ 2 ∂μ
  have hWnn : 0 ≤ W := integral_nonneg fun x => by positivity
  -- first term
  have h1 : ‖∫ x, (z x * q x + p x ^ 2) * ‖f x‖ ^ 2 ∂μ‖ ≤ ∫ x, α / R ^ 2 * (w x ^ 2 * ‖f x‖ ^ 2) ∂μ := by
    refine norm_integral_le_of_norm_le (hW.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨hz, hp, hq, _⟩ := hpt x
    by_cases hf : f x = 0
    · simp [hf]
    have hw := hsupp x hf
    have hf2 : 0 ≤ ‖f x‖ ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf2]
    have hzq : |z x * q x + p x ^ 2| ≤ w x ^ 2 * (A ^ 2 + B) := by
      have hpA : p x ^ 2 ≤ A ^ 2 := by
        have := abs_le.mp hp; nlinarith
      have hzqb : |z x * q x| ≤ w x * B := by
        rw [abs_mul]; exact mul_le_mul hz hq (abs_nonneg _) (by linarith [abs_nonneg (z x)])
      calc |z x * q x + p x ^ 2| ≤ |z x * q x| + |p x ^ 2| := abs_add_le _ _
        _ ≤ w x * B + A ^ 2 := by rw [abs_of_nonneg (sq_nonneg (p x))]; linarith
        _ ≤ w x ^ 2 * (A ^ 2 + B) := by
          have hww : w x ≤ w x ^ 2 := by nlinarith
          have h1w : 1 ≤ w x ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hww hB, mul_le_mul_of_nonneg_left h1w (sq_nonneg A)]
    calc |z x * q x + p x ^ 2| * ‖f x‖ ^ 2 ≤ w x ^ 2 * (A ^ 2 + B) * ‖f x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hzq hf2
      _ ≤ w x ^ 2 * (α / R ^ 2) * ‖f x‖ ^ 2 := by gcongr
      _ = α / R ^ 2 * (w x ^ 2 * ‖f x‖ ^ 2) := by ring
  rw [integral_const_mul] at h1
  -- second term
  have h2 : ‖∫ x, (p x : ℂ) * star (f x) * D x ∂μ‖ ≤
      ∫ x, (1 / (2 * R) * G x ^ 2 + α / (2 * R) * (w x ^ 2 * ‖f x‖ ^ 2)) ∂μ := by
    refine norm_integral_le_of_norm_le ((hG.const_mul _).add (hW.const_mul _))
      (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨_, hp, _, hD⟩ := hpt x
    by_cases hf : f x = 0
    · simp only [hf, star_zero, mul_zero, zero_mul, norm_zero]; positivity
    have hw := hsupp x hf
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
    have hfn : 0 ≤ ‖f x‖ := norm_nonneg _
    have hDn : 0 ≤ ‖D x‖ := norm_nonneg _
    have hGn : 0 ≤ G x := le_trans hDn hD
    have hAA : R * A ^ 2 ≤ α / R := by
      have hA2 : A ^ 2 * R ^ 2 ≤ α := by
        have := (le_div_iff₀ hR2).mp hAB; nlinarith
      rw [le_div_iff₀ hR]; nlinarith [hA2]
    have key : |p x| * ‖f x‖ * ‖D x‖ ≤ A * ‖f x‖ * G x := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hp hfn) hD hDn (by positivity)
    have amgm : A * ‖f x‖ * G x ≤ 1 / (2 * R) * G x ^ 2 + R * A ^ 2 / 2 * ‖f x‖ ^ 2 := by
      have h := sq_nonneg (G x - R * A * ‖f x‖)
      rw [show 1 / (2 * R) * G x ^ 2 + R * A ^ 2 / 2 * ‖f x‖ ^ 2 =
          (G x ^ 2 + R ^ 2 * A ^ 2 * ‖f x‖ ^ 2) / (2 * R) by field_simp,
        le_div_iff₀ (by positivity)]
      nlinarith [h]
    have hfw : ‖f x‖ ^ 2 ≤ w x ^ 2 * ‖f x‖ ^ 2 := by
      have : 1 ≤ w x ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖f x‖]
    calc |p x| * ‖f x‖ * ‖D x‖ ≤ 1 / (2 * R) * G x ^ 2 + R * A ^ 2 / 2 * ‖f x‖ ^ 2 :=
          key.trans amgm
      _ ≤ 1 / (2 * R) * G x ^ 2 + α / (2 * R) * (w x ^ 2 * ‖f x‖ ^ 2) := by
          have hh : R * A ^ 2 / 2 * ‖f x‖ ^ 2 ≤ α / (2 * R) * (w x ^ 2 * ‖f x‖ ^ 2) := by
            calc R * A ^ 2 / 2 * ‖f x‖ ^ 2 ≤ (α / R) / 2 * ‖f x‖ ^ 2 :=
                  mul_le_mul_of_nonneg_right (by linarith [hAA]) (sq_nonneg _)
              _ = α / (2 * R) * ‖f x‖ ^ 2 := by ring
              _ ≤ α / (2 * R) * (w x ^ 2 * ‖f x‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hfw (by positivity)
          linarith
  rw [integral_add (hG.const_mul _) (hW.const_mul _), integral_const_mul, integral_const_mul] at h2
  rw [Real.norm_eq_abs] at h1
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * α), norm_smul, norm_mul, Complex.norm_I,
    one_mul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 8 * α / R)]
  have hcoef : 2 * α * (α / R ^ 2) * W ≤ 8 * α ^ 3 / R ^ 4 * W - 4 * α ^ 2 / R ^ 2 * W := by
    have : 6 * α ^ 2 / R ^ 2 ≤ 8 * α ^ 3 / R ^ 4 := by
      rw [div_le_div_iff₀ hR2 (by positivity)]
      have : R ^ 4 = R ^ 2 * R ^ 2 := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hαR (by positivity : (0 : ℝ) ≤ 6 * α ^ 2 * R ^ 2)]
    have := mul_le_mul_of_nonneg_right this hWnn
    have e1 : 2 * α * (α / R ^ 2) * W = 2 * α ^ 2 / R ^ 2 * W := by ring
    rw [e1]
    have e2 : 6 * α ^ 2 / R ^ 2 * W = 2 * α ^ 2 / R ^ 2 * W + 4 * α ^ 2 / R ^ 2 * W := by ring
    linarith
  have hA1 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * α)
  have hA2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 8 * α / R)
  have e3 : 8 * α / R * (1 / (2 * R) * Γ + α / (2 * R) * W) =
      4 * α / R ^ 2 * Γ + 4 * α ^ 2 / R ^ 2 * W := by
    field_simp; ring
  rw [e3] at hA2
  have e4 : (16 * α ^ 3 / R ^ 4 * W + 8 * α / R ^ 2 * Γ) / 2 =
      8 * α ^ 3 / R ^ 4 * W + 4 * α / R ^ 2 * Γ := by ring
  rw [e4]
  linarith
