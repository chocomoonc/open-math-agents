import OMAStatements.S_arxiv_2207_03926

-- Proof against a statement another account has sent (pull request 130212); not merged yet.

open MeasureTheory ProbabilityTheory Filter Topology Set
open OMA.S_arxiv_2207_03926

lemma OMA.arx220703926_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ => -Real.exp (-Real.exp s)) (lgumbelPDF t) t := by
  have h := ((Real.hasDerivAt_exp t).neg).exp.neg
  refine h.congr_deriv ?_
  unfold lgumbelPDF
  rw [sub_eq_add_neg, Real.exp_add]
  simp only [Pi.neg_apply]
  ring

lemma OMA.arx220703926_bot : Tendsto (fun s : ℝ => -Real.exp (-Real.exp s)) atBot (𝓝 (-1)) := by
  have h1 : Tendsto (fun s : ℝ => -Real.exp s) atBot (𝓝 0) := by
    simpa using Real.tendsto_exp_atBot.neg
  have h2 := (Real.continuous_exp.tendsto 0).comp h1
  simpa using h2.neg

lemma OMA.arx220703926_top : Tendsto (fun s : ℝ => -Real.exp (-Real.exp s)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => -Real.exp s) atTop atBot :=
    tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop
  have h2 := Real.tendsto_exp_atBot.comp h1
  simpa using h2.neg

lemma OMA.arx220703926_cont : Continuous lgumbelPDF := by
  unfold lgumbelPDF; fun_prop

lemma OMA.arx220703926_nonneg (t : ℝ) : 0 ≤ lgumbelPDF t := (Real.exp_pos _).le

lemma OMA.arx220703926_intIic (a : ℝ) : IntegrableOn lgumbelPDF (Iic a) := by
  refine Integrable.mono' (integrableOn_exp_Iic a) OMA.arx220703926_cont.aestronglyMeasurable ?_
  refine Eventually.of_forall (fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (OMA.arx220703926_nonneg t)]
  unfold lgumbelPDF
  exact Real.exp_le_exp.mpr (by linarith [Real.exp_pos t])

lemma OMA.arx220703926_intIoi (a : ℝ) : IntegrableOn lgumbelPDF (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonneg (by fun_prop) (fun t _ => OMA.arx220703926_deriv t)
    (fun t _ => OMA.arx220703926_nonneg t) OMA.arx220703926_top

lemma OMA.arx220703926_meas (s : Set ℝ) (hs : MeasurableSet s) (hi : IntegrableOn lgumbelPDF s) :
    lgumbel s = ENNReal.ofReal (∫ t in s, lgumbelPDF t) := by
  rw [lgumbel, withDensity_apply _ hs, ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun t => OMA.arx220703926_nonneg t))]

lemma OMA.arx220703926_Iic (x : ℝ) : lgumbel (Iic x) = ENNReal.ofReal (lgumbelCDF x) := by
  rw [OMA.arx220703926_meas _ measurableSet_Iic (OMA.arx220703926_intIic x),
    integral_Iic_of_hasDerivAt_of_tendsto (by fun_prop) (fun t _ => OMA.arx220703926_deriv t)
      (OMA.arx220703926_intIic x) OMA.arx220703926_bot]
  simp [lgumbelCDF]
  ring_nf

lemma OMA.arx220703926_Ioi (x : ℝ) : lgumbel (Ioi x) = ENNReal.ofReal (Real.exp (-Real.exp x)) := by
  rw [OMA.arx220703926_meas _ measurableSet_Ioi (OMA.arx220703926_intIoi x),
    integral_Ioi_of_hasDerivAt_of_tendsto (by fun_prop) (fun t _ => OMA.arx220703926_deriv t)
      (OMA.arx220703926_intIoi x) OMA.arx220703926_top]
  simp

lemma OMA.arx220703926_prob : IsProbabilityMeasure lgumbel := by
  constructor
  rw [← Iic_union_Ioi (a := (0 : ℝ)), measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
    OMA.arx220703926_Iic, OMA.arx220703926_Ioi, lgumbelCDF,
    ← ENNReal.ofReal_add]
  · simp
  · have : Real.exp (-Real.exp 0) ≤ 1 := by
      rw [Real.exp_le_one_iff]; simp
    linarith
  · exact (Real.exp_pos _).le

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03926.main := by
  have := OMA.arx220703926_prob
  refine ⟨OMA.arx220703926_prob, OMA.arx220703926_Iic, ?_, ?_, ?_⟩
  · intro x
    have hae : (Ioi x : Set ℝ) =ᵐ[volume] Ici x := Ioi_ae_eq_Ici
    have : lgumbel (Ici x) = lgumbel (Ioi x) := by
      rw [lgumbel, withDensity_apply _ measurableSet_Ici, withDensity_apply _ measurableSet_Ioi,
        setLIntegral_congr hae]
    rw [this, OMA.arx220703926_Ioi]
  · have : IsProbabilityMeasure (lgumbel.map Real.exp) :=
      Measure.isProbabilityMeasure_map Real.measurable_exp.aemeasurable
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_gammaMeasure one_pos one_pos
    apply Measure.eq_of_cdf
    ext x
    rw [cdf_expMeasure_eq one_pos, cdf_eq_real, measureReal_def,
      Measure.map_apply Real.measurable_exp measurableSet_Iic]
    by_cases hx : 0 < x
    · have hpre : Real.exp ⁻¹' Iic x = Iic (Real.log x) := by
        ext t
        simp only [mem_preimage, mem_Iic]
        rw [Real.le_log_iff_exp_le hx]
      rw [hpre, OMA.arx220703926_Iic, lgumbelCDF, Real.exp_log hx, if_pos hx.le, one_mul]
      rw [ENNReal.toReal_ofReal]
      rw [sub_nonneg, Real.exp_le_one_iff]
      linarith
    · have hpre : Real.exp ⁻¹' Iic x = ∅ := by
        ext t
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        linarith [Real.exp_pos t]
      rw [hpre, measure_empty, ENNReal.toReal_zero]
      by_cases h0 : x = 0
      · subst h0; simp
      · rw [if_neg (by push_neg; exact lt_of_le_of_ne (not_lt.mp hx) h0)]
  · intro x hx0 hx1
    have h1 : 0 < Real.log (1 / x) := by
      apply Real.log_pos
      rw [one_div]
      exact one_lt_inv_iff₀.mpr ⟨hx0, hx1⟩
    rw [lgumbelCDF, Real.exp_log h1, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
