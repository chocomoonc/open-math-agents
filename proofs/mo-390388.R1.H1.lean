import OMAReductions.R_mo_390388_R1

/-!
# Proof of `mo-390388.R1.H1`: Gauss AGM elliptic integral invariance (Landen transformation)

For positive reals `0 < b ≤ a`, let
`J a b = (∫ t in (0 : ℝ)..π / 2, (√(b ^ 2 + (a ^ 2 - b ^ 2) * cos t ^ 2))⁻¹) / (π / 2)`.
We prove Gauss's identity `J a b = J ((a + b) / 2) (√(a * b))` via D. J. Newman's two-step
substitution:

1. Substitute `x = b * tan t` on `(0, π / 2)` (bijecting onto `(0, ∞)`):
   `∫ t in (0 : ℝ)..π / 2, (√(b ^ 2 + (a ^ 2 - b ^ 2) * cos t ^ 2))⁻¹ = ∫ x in Ioi 0, f a b x`,
   where `f a b x = (√((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)))⁻¹`.
2. Since `f a₁ b₁` is even and integrable on `ℝ`, `∫ x in univ, f a₁ b₁ x = 2 * ∫ x in Ioi 0, f a₁ b₁ x`.
3. Substitute `u = (x - a * b / x) / 2` on `(0, ∞)` (bijecting onto `ℝ`), giving
   `∫ u in univ, f ((a + b) / 2) (√(a * b)) u = 2 * ∫ x in Ioi 0, f a b x`.
Cancelling the factor `2` yields `J a b = J ((a + b) / 2) (√(a * b))`.
-/

namespace OMA.P_mo_390388_R1_H1

open Real MeasureTheory Set

/-- The algebraic integrand `(√((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)))⁻¹` on `ℝ`. -/
private noncomputable def agmIntegrand (a b x : ℝ) : ℝ :=
  (√((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)))⁻¹

/-- `agmIntegrand a b` is integrable on `ℝ` whenever `0 < b ≤ a`. -/
private lemma integrable_agmIntegrand {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    Integrable (agmIntegrand a b) := by
  have ha : 0 < a := hb.trans_le hba
  have hdom : Integrable (fun x : ℝ => (b ^ 2)⁻¹ * (1 + (x / b) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_div hb.ne').const_mul (b ^ 2)⁻¹
  have hcont : Continuous (agmIntegrand a b) := by
    unfold agmIntegrand
    apply Continuous.inv₀
    · fun_prop
    · intro x
      have hpos : 0 < (x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2) := by positivity
      exact (Real.sqrt_pos.mpr hpos).ne'
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  have hpos : 0 < (x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2) := by positivity
  have hsq : (x ^ 2 + b ^ 2) ^ 2 ≤ (x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg x, mul_nonneg (sub_nonneg.mpr hba) (show 0 ≤ a + b by linarith)]
  have hrt : x ^ 2 + b ^ 2 ≤ √((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) := by
    calc x ^ 2 + b ^ 2 = √((x ^ 2 + b ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) := Real.sqrt_le_sqrt hsq
  have hnonneg : 0 ≤ agmIntegrand a b x := by
    unfold agmIntegrand; positivity
  rw [Real.norm_of_nonneg hnonneg]
  have hinv : (√((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)))⁻¹ ≤ (x ^ 2 + b ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) hrt
  have heq : (b ^ 2)⁻¹ * (1 + (x / b) ^ 2)⁻¹ = (x ^ 2 + b ^ 2)⁻¹ := by
    have hb0 : b ≠ 0 := hb.ne'
    have hxb : x ^ 2 + b ^ 2 ≠ 0 := by positivity
    have h1xb : 1 + (x / b) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  simpa [agmIntegrand, heq] using hinv

/-- For an even integrable function `f : ℝ → ℝ`, `∫ x in univ, f x = 2 * ∫ x in Ioi 0, f x`. -/
private lemma integral_univ_eq_two_mul_Ioi {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ x, f (-x) = f x) :
    ∫ x in (univ : Set ℝ), f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have hunion : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi (a := (0 : ℝ))).symm
  rw [hunion, setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn hf.integrableOn]
  rw [integral_Iic_eq_integral_Iio]
  have himg : (fun x : ℝ => -x) '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
    ext y
    simp only [mem_image, mem_Ioi, mem_Iio]
    constructor
    · rintro ⟨x, hx, rfl⟩; linarith
    · intro hy; exact ⟨-y, by linarith, neg_neg y⟩
  have hneg : ∫ x in Iio (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
    rw [← himg]
    have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => -t) (-1) (Ioi 0) x :=
      fun x _ => (hasDerivAt_neg x).hasDerivWithinAt
    have hinj : InjOn (fun t : ℝ => -t) (Ioi (0 : ℝ)) :=
      fun x _ y _ h => neg_inj.mp h
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj f]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    simp [heven x]
  rw [hneg]
  ring

/-- Step 1: Substituting `x = b * tan t` converts the `[0, π / 2]` elliptic integral to
`∫ x in Ioi 0, agmIntegrand a b x`. -/
private lemma intervalIntegral_eq_integral_Ioi {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    ∫ t in (0 : ℝ)..π / 2, (√(b ^ 2 + (a ^ 2 - b ^ 2) * cos t ^ 2))⁻¹ =
      ∫ x in Ioi (0 : ℝ), agmIntegrand a b x := by
  have hπ2 : 0 ≤ π / 2 := by positivity
  rw [intervalIntegral.integral_of_le hπ2, integral_Ioc_eq_integral_Ioo]
  let g : ℝ → ℝ := fun t => b * Real.tan t
  let g' : ℝ → ℝ := fun t => b / Real.cos t ^ 2
  have hcos_pos : ∀ t ∈ Ioo (0 : ℝ) (π / 2), 0 < Real.cos t :=
    fun t ht => Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) (π / 2), HasDerivWithinAt g (g' t) (Ioo 0 (π / 2)) t := by
    intro t ht
    have hc : Real.cos t ≠ 0 := (hcos_pos t ht).ne'
    have hd := (Real.hasDerivAt_tan hc).const_mul b
    have hmul : b * (1 / Real.cos t ^ 2) = g' t := by dsimp [g']; ring
    rw [hmul] at hd
    exact hd.hasDerivWithinAt
  have hinj : InjOn g (Ioo (0 : ℝ) (π / 2)) := by
    have hsub : Ioo (0 : ℝ) (π / 2) ⊆ Ioo (-(π / 2)) (π / 2) :=
      fun t ht => ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    intro t₁ ht₁ t₂ ht₂ heq
    have htan : Real.tan t₁ = Real.tan t₂ := mul_left_cancel₀ hb.ne' heq
    exact (Real.strictMonoOn_tan.mono hsub).injOn ht₁ ht₂ htan
  have himg : g '' Ioo (0 : ℝ) (π / 2) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_image, mem_Ioo, mem_Ioi, g]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact mul_pos hb (Real.tan_pos_of_pos_of_lt_pi_div_two ht0 ht1)
    · intro hx
      refine ⟨Real.arctan (x / b), ⟨Real.arctan_pos.mpr (div_pos hx hb),
        Real.arctan_lt_pi_div_two (x / b)⟩, ?_⟩
      rw [Real.tan_arctan, mul_div_cancel₀ x hb.ne']
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hc : 0 < Real.cos t := hcos_pos t ht
  have hgp : 0 < g' t := div_pos hb (sq_pos_of_pos hc)
  have hinner_pos : 0 < b ^ 2 + (a ^ 2 - b ^ 2) * Real.cos t ^ 2 := by
    have hab : 0 ≤ a ^ 2 - b ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hba) (show 0 ≤ a + b by linarith)]
    nlinarith [sq_nonneg (Real.cos t), sq_pos_of_pos hb]
  have halg : ((g t) ^ 2 + a ^ 2) * ((g t) ^ 2 + b ^ 2) =
      (g' t) ^ 2 * (b ^ 2 + (a ^ 2 - b ^ 2) * Real.cos t ^ 2) := by
    dsimp [g, g']
    rw [Real.tan_eq_sin_div_cos]
    have hc0 : Real.cos t ≠ 0 := hc.ne'
    have hsc : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq t]
    field_simp
    rw [hsc]
    ring
  have hsqrt : √(((g t) ^ 2 + a ^ 2) * ((g t) ^ 2 + b ^ 2)) =
      g' t * √(b ^ 2 + (a ^ 2 - b ^ 2) * Real.cos t ^ 2) := by
    rw [halg, Real.sqrt_mul (sq_nonneg (g' t)), Real.sqrt_sq hgp.le]
  dsimp only
  rw [smul_eq_mul, abs_of_pos hgp, agmIntegrand, hsqrt, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ hgp.ne', one_mul]

/-- Step 3: Newman's substitution `u = (x - a * b / x) / 2` on `(0, ∞)` maps onto `ℝ` and yields
`∫ u in univ, agmIntegrand ((a + b) / 2) (√(a * b)) u = 2 * ∫ x in Ioi 0, agmIntegrand a b x`. -/
private lemma integral_univ_agm_step {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    ∫ u in (univ : Set ℝ), agmIntegrand ((a + b) / 2) (√(a * b)) u =
      2 * ∫ x in Ioi (0 : ℝ), agmIntegrand a b x := by
  have ha : 0 < a := hb.trans_le hba
  have hab : 0 < a * b := mul_pos ha hb
  let h : ℝ → ℝ := fun x => (x - a * b / x) / 2
  let h' : ℝ → ℝ := fun x => (1 + a * b / x ^ 2) / 2
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt h (h' x) (Ioi 0) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have h2 : HasDerivAt (fun t : ℝ => a * b / t) (-(a * b) / x ^ 2) x := by
      have hi := (hasDerivAt_inv hx0).const_mul (a * b)
      have heq : (fun t : ℝ => a * b * t⁻¹) = (fun t : ℝ => a * b / t) := by
        ext t; exact (div_eq_mul_inv (a * b) t).symm
      rw [heq] at hi
      have hval : a * b * -(x ^ 2)⁻¹ = -(a * b) / x ^ 2 := by
        field_simp
      rwa [hval] at hi
    have h3 : HasDerivAt h ((1 - -(a * b) / x ^ 2) / 2) x := (h1.sub h2).div_const 2
    have h4 : (1 - -(a * b) / x ^ 2) / 2 = h' x := by dsimp [h']; ring
    rw [h4] at h3
    exact h3.hasDerivWithinAt
  have hinj : InjOn h (Ioi (0 : ℝ)) := by
    intro x hx y hy heq
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    dsimp [h] at heq
    have h1 : x - a * b / x = y - a * b / y := by linarith
    have h2 : (x - y) * (x * y + a * b) = 0 := by
      have hxne : x ≠ 0 := hx0.ne'
      have hyne : y ≠ 0 := hy0.ne'
      have h3 : (x - a * b / x) * (x * y) = (y - a * b / y) * (x * y) := by rw [h1]
      have h4 : (x - a * b / x) * (x * y) = x ^ 2 * y - a * b * y := by field_simp
      have h5 : (y - a * b / y) * (x * y) = x * y ^ 2 - a * b * x := by field_simp
      linarith
    have hpos : x * y + a * b ≠ 0 := by positivity
    have hxy : x - y = 0 := (mul_eq_zero.mp h2).resolve_right hpos
    linarith
  have himg : h '' Ioi (0 : ℝ) = (univ : Set ℝ) := by
    ext u
    simp only [mem_image, mem_Ioi, mem_univ, iff_true, h]
    let x := u + √(u ^ 2 + a * b)
    have hsq : u ^ 2 < u ^ 2 + a * b := by linarith
    have hlt : |u| < √(u ^ 2 + a * b) := by
      calc |u| = √(u ^ 2) := (Real.sqrt_sq_eq_abs u).symm
        _ < √(u ^ 2 + a * b) := Real.sqrt_lt_sqrt (sq_nonneg u) hsq
    have hxpos : 0 < x := by
      have hneg : -u ≤ |u| := neg_le_abs u
      dsimp [x]; linarith
    refine ⟨x, hxpos, ?_⟩
    have hprod : (√(u ^ 2 + a * b) - u) * x = a * b := by
      dsimp [x]
      have hrt : √(u ^ 2 + a * b) ^ 2 = u ^ 2 + a * b := Real.sq_sqrt (by positivity)
      nlinarith
    have hdiv : a * b / x = √(u ^ 2 + a * b) - u :=
      (div_eq_iff hxpos.ne').mpr hprod.symm
    rw [hdiv]
    dsimp [x]
    ring
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hxpos : 0 < x := hx
  have hxne : x ≠ 0 := hxpos.ne'
  have hhp : 0 < h' x := by dsimp [h']; positivity
  have hq : 0 < (1 + a * b / x ^ 2) / 4 := by positivity
  have hsqrt_ab : √(a * b) ^ 2 = a * b := Real.sq_sqrt hab.le
  have halg : ((h x) ^ 2 + ((a + b) / 2) ^ 2) * ((h x) ^ 2 + √(a * b) ^ 2) =
      ((1 + a * b / x ^ 2) / 4) ^ 2 * ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) := by
    rw [hsqrt_ab]
    dsimp [h]
    field_simp
    ring
  have hrt : √(((h x) ^ 2 + ((a + b) / 2) ^ 2) * ((h x) ^ 2 + √(a * b) ^ 2)) =
      ((1 + a * b / x ^ 2) / 4) * √((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) := by
    rw [halg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq.le]
  dsimp only
  rw [smul_eq_mul, abs_of_pos hhp, agmIntegrand, hrt, mul_inv, ← mul_assoc]
  have hcoef : h' x * ((1 + a * b / x ^ 2) / 4)⁻¹ = 2 := by
    dsimp [h']
    have h1 : (1 + a * b / x ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  rw [hcoef]
  rfl

end OMA.P_mo_390388_R1_H1

theorem OMA.solution : OMA.R_mo_390388_R1.H1 := by
  intro a b hb hba
  dsimp only
  congr 1
  have ha : 0 < a := hb.trans_le hba
  have hb₁ : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hba₁ : Real.sqrt (a * b) ≤ (a + b) / 2 := by
    have hsq : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
    nlinarith [sq_nonneg (a - b), Real.sqrt_nonneg (a * b)]
  rw [OMA.P_mo_390388_R1_H1.intervalIntegral_eq_integral_Ioi hb hba,
    OMA.P_mo_390388_R1_H1.intervalIntegral_eq_integral_Ioi hb₁ hba₁]
  have h1 := OMA.P_mo_390388_R1_H1.integral_univ_eq_two_mul_Ioi
    (OMA.P_mo_390388_R1_H1.integrable_agmIntegrand hb₁ hba₁)
    (fun x => by simp [OMA.P_mo_390388_R1_H1.agmIntegrand])
  have h2 := OMA.P_mo_390388_R1_H1.integral_univ_agm_step hb hba
  linarith
