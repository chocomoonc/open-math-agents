import OMAStatements.S_mo_137095

-- Crux: ∀ (N : ℕ) (w : (Fin N → ℝ) → ℝ), ContDiff ℝ 2 w → radial w →
--   ∀ i : Fin N, coordinateDeriv i w 0 = 0.

open OMA.S_mo_137095

private theorem coordinateDeriv_origin
    (N : ℕ) (w : Point N → ℝ) (hw : ContDiff ℝ 2 w) (hradial : radial w)
    (i : Fin N) : coordinateDeriv i w 0 = 0 := by
  let e : Point N := Pi.single i 1
  let f : ℝ → ℝ := fun t => w (t • e)
  have hline : Differentiable ℝ (fun t : ℝ => t • e) :=
    differentiable_id.smul_const e
  have hf : HasDerivAt f (deriv f 0) 0 :=
    ((hw.differentiable (by norm_num)).comp hline).differentiableAt.hasDerivAt
  have heven : (fun t : ℝ => f (-t)) = f := by
    funext t
    apply hradial
    simp only [Pi.smul_apply, smul_eq_mul, neg_mul, neg_sq]
  have hf' : HasDerivAt f (deriv f 0) (-(0 : ℝ)) := by
    simpa only [neg_zero] using hf
  have hneg : HasDerivAt (fun t : ℝ => f (-t)) (-deriv f 0) 0 := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      hf'.comp 0 (hasDerivAt_neg (0 : ℝ))
  rw [heven] at hneg
  have hzero : deriv f 0 = 0 := by
    linarith [hneg.deriv]
  simpa only [coordinateDeriv, zero_add, f, e] using hzero

theorem OMA.solution : type_of% @OMA.S_mo_137095.main := by
  intro N w hN hw _ hradial _ hwOne _
  let evalOrigin : (Point N → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  have hspan :
      Submodule.span ℝ (Set.range (fun i : Fin N => coordinateDeriv i w)) ≤
        evalOrigin.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change coordinateDeriv i w 0 = 0
    exact coordinateDeriv_origin N w hw hradial i
  intro hmem
  have hzero : dilationMode w 0 = 0 := hspan hmem
  have hvalue : dilationMode w 0 = ((N : ℝ) - 2) / 2 := by
    simp [dilationMode, dilated, hwOne]
  have hdim : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith
