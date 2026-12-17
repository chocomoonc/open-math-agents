import OMAReductions.R_RiemannHypothesis_robin_criterion_R1_H2_R1

/-!
# Converse of Robin's criterion given PNT with `O(x / log² x)` error

We prove `RiemannHypothesis.robin_criterion.R1.H2.R1.H2`: assuming the prime number theorem
`|θ(x) - x| ≤ C x / log² x` for `x ≥ 2` and Robin's inequality `σ(n) < e^γ n log log n`
for all `n > 5040`, the Riemann Hypothesis holds.

Credit: @chocomoonc
-/

open Real Filter Topology Set MeasureTheory ArithmeticFunction
open scoped BigOperators

namespace RobinConverse

/- ### Module 1: Exponential integral and Euler-Mascheroni constant -/

private lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ioi (0 : ℝ)) := by
  have hcont : ContinuousOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ioi (0 : ℝ)) :=
    (Real.continuousOn_log.mono fun _ ht => (mem_Ioi.mp ht).ne').mul
      (Real.continuous_exp.comp continuous_neg).continuousOn
  have h1 : IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ioo (0 : ℝ) 1) := by
    have hdom : IntegrableOn (fun t : ℝ => (2 : ℝ) * t ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).1.mono_set
        Ioo_subset_Ioc_self |>.const_mul 2
    refine hdom.mono' (hcont.mono Ioo_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hlog_neg : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1.le
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hbound : -Real.log t ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by
      have hsq : 0 < t ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht0 _
      have hlog : Real.log (t ^ (-(1 / 2 : ℝ))) = -(1 / 2) * Real.log t := by
        rw [Real.log_rpow ht0]
      have hle := Real.log_le_sub_one_of_pos hsq
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hlog_neg, abs_of_pos (Real.exp_pos _)]
    nlinarith [Real.exp_pos (-t)]
  have h2 : IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ici (1 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t)) (Ioi (0 : ℝ)) := by
      have h := integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) (0 : ℝ)
      exact h
    refine (hdom.mono_set (Ici_subset_Ioi.mpr zero_lt_one)).mono'
      (hcont.mono (Ici_subset_Ioi.mpr zero_lt_one) |>.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with t ht
    have ht1 : 1 ≤ t := ht
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hlog_le : Real.log t ≤ Real.exp ((1 / 2 : ℝ) * t) := by
      have h1' : Real.log t ≤ t / 2 := by
        have hsq : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
        rw [Real.log_sqrt (by linarith)] at hsq
        have hsq2 : Real.sqrt t ≤ t := by
          have : Real.sqrt t ≤ Real.sqrt (t * t) := Real.sqrt_le_sqrt (by nlinarith)
          rwa [Real.sqrt_mul_self (by linarith)] at this
        have h2' : Real.log t ≤ 2 * (Real.sqrt t - 1) := by linarith
        have h3' : 2 * (Real.sqrt t - 1) ≤ t / 2 := by
          have : (Real.sqrt t - 2) ^ 2 ≥ 0 := sq_nonneg _
          nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ t)]
        linarith
      have h2' : (1 / 2 : ℝ) * t + 1 ≤ Real.exp ((1 / 2 : ℝ) * t) := Real.add_one_le_exp _
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog_nn, abs_of_pos (Real.exp_pos _)]
    calc Real.log t * Real.exp (-t)
        ≤ Real.exp ((1 / 2 : ℝ) * t) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right hlog_le (Real.exp_pos _).le
      _ = Real.exp (-(1 / 2 : ℝ) * t) := by rw [← Real.exp_add]; congr 1; ring
  have hunion : Ioo (0 : ℝ) 1 ∪ Ici (1 : ℝ) = Ioi (0 : ℝ) := Ioo_union_Ici_eq_Ioi zero_lt_one
  rw [← hunion]
  exact h1.union h2

private lemma integral_log_mul_exp_neg :
    ∫ t in Ioi (0 : ℝ), Real.log t * Real.exp (-t) = -Real.eulerMascheroniConstant := by
  have hG1 : HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant : ℂ)) 1 :=
    Complex.hasDerivAt_Gamma_one
  have hGI : HasDerivAt Complex.GammaIntegral
      (∫ t : ℝ in Ioi (0 : ℝ), (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t * Real.exp (-t))) 1 :=
    Complex.hasDerivAt_GammaIntegral (by norm_num)
  have hev : Complex.Gamma =ᶠ[𝓝 (1 : ℂ)] Complex.GammaIntegral := by
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re)] with s hs
    exact Complex.Gamma_eq_integral hs
  have heq : (∫ t : ℝ in Ioi (0 : ℝ), (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t * Real.exp (-t))) =
      -(Real.eulerMascheroniConstant : ℂ) :=
    (hGI.congr_of_eventuallyEq hev).unique hG1
  have hre := congrArg Complex.re heq
  have hint_c : (∫ t : ℝ in Ioi (0 : ℝ), ((Real.log t * Real.exp (-t) : ℝ) : ℂ)) =
      (((∫ t : ℝ in Ioi (0 : ℝ), Real.log t * Real.exp (-t)) : ℝ) : ℂ) :=
    integral_ofReal
  have hcongr : (∫ t : ℝ in Ioi (0 : ℝ), (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t * Real.exp (-t))) =
      ∫ t : ℝ in Ioi (0 : ℝ), ((Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp [sub_self, Complex.cpow_zero]
  rw [hcongr, hint_c, Complex.ofReal_re] at hre
  simpa using hre

private lemma integrableOn_exp_neg_div {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi u) := by
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-t) / t) (Ioi u) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      fun t ht => (hu.trans (mem_Ioi.mp ht)).ne'
  have hdom : IntegrableOn (fun t : ℝ => u⁻¹ * Real.exp (-t)) (Ioi u) := by
    have h : IntegrableOn (fun t : ℝ => u⁻¹ * Real.exp (-1 * t)) (Ioi u) :=
      (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) u).const_mul u⁻¹
    exact h.congr_fun (fun t _ => by simp) measurableSet_Ioi
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  have ht' : u < t := mem_Ioi.mp ht
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (hu.trans ht')), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hu ht'.le) (Real.exp_pos _).le

private lemma integral_exp_neg_div_add_log_mul_exp {u : ℝ} (hu : 0 < u) :
    (∫ t in Ioi u, Real.exp (-t) / t) + Real.log u * Real.exp (-u) =
      ∫ t in Ioi u, Real.log t * Real.exp (-t) := by
  have hderiv : ∀ t ∈ Ici u,
      HasDerivAt (fun x : ℝ => Real.log x * Real.exp (-x)) (Real.exp (-t) / t - Real.log t * Real.exp (-t)) t := by
    intro t ht
    have ht0 : 0 < t := hu.trans_le ht
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hm := h1.fun_mul h2
    exact hm.congr_deriv (by rw [div_eq_inv_mul, mul_neg, sub_eq_add_neg])
  have hint_diff : IntegrableOn (fun t : ℝ => Real.exp (-t) / t - Real.log t * Real.exp (-t)) (Ioi u) :=
    (integrableOn_exp_neg_div hu).sub (integrableOn_log_mul_exp_neg.mono_set (Ioi_subset_Ioi hu.le))
  have hlim0 : Tendsto (fun x : ℝ => Real.log x * Real.exp (-x)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    refine squeeze_zero_norm' ?_ (by simpa using h1)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg hx), abs_of_pos (Real.exp_pos _)]
    have hlog : Real.log x ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    exact mul_le_mul_of_nonneg_right hlog (Real.exp_pos _).le
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_diff hlim0
  rw [MeasureTheory.integral_sub (integrableOn_exp_neg_div hu)
    (integrableOn_log_mul_exp_neg.mono_set (Ioi_subset_Ioi hu.le))] at hftc
  linarith

private lemma tendsto_integral_exp_neg_div_add_log :
    Tendsto (fun u : ℝ => (∫ t in Ioi u, Real.exp (-t) / t) + Real.log u)
      (𝓝[>] (0 : ℝ)) (𝓝 (-Real.eulerMascheroniConstant)) := by
  have hev : (fun u : ℝ => (∫ t in Ioi u, Real.exp (-t) / t) + Real.log u) =ᶠ[𝓝[>] (0 : ℝ)]
      fun u : ℝ => (∫ t in Ioi u, Real.log t * Real.exp (-t)) + Real.log u * (1 - Real.exp (-u)) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have h := integral_exp_neg_div_add_log_mul_exp (mem_Ioi.mp hu)
    linarith
  refine Tendsto.congr' hev.symm ?_
  have h1 : Tendsto (fun u : ℝ => ∫ t in Ioi u, Real.log t * Real.exp (-t))
      (𝓝[>] (0 : ℝ)) (𝓝 (-Real.eulerMascheroniConstant)) := by
    rw [← integral_log_mul_exp_neg]
    have hsub : ∀ u : ℝ, 0 < u →
        (∫ t in Ioi u, Real.log t * Real.exp (-t)) =
          (∫ t in Ioi (0 : ℝ), Real.log t * Real.exp (-t)) -
            ∫ t in Ioc (0 : ℝ) u, Real.log t * Real.exp (-t) := fun u hu => by
      have hunion : Ioc (0 : ℝ) u ∪ Ioi u = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hu.le
      have hdisj : Disjoint (Ioc (0 : ℝ) u) (Ioi u) := Ioc_disjoint_Ioi_same
      have hadd := MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        (integrableOn_log_mul_exp_neg.mono_set Ioc_subset_Ioi_self)
        (integrableOn_log_mul_exp_neg.mono_set (Ioi_subset_Ioi hu.le))
      rw [hunion] at hadd
      linarith
    have hev1 : (fun u : ℝ => ∫ t in Ioi u, Real.log t * Real.exp (-t)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun u : ℝ => (∫ t in Ioi (0 : ℝ), Real.log t * Real.exp (-t)) -
          ∫ t in Ioc (0 : ℝ) u, Real.log t * Real.exp (-t) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact hsub u (mem_Ioi.mp hu)
    refine Tendsto.congr' hev1.symm ?_
    have hzero : Tendsto (fun u : ℝ => ∫ t in Ioc (0 : ℝ) u, Real.log t * Real.exp (-t))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hlim4 : Tendsto (fun u : ℝ => 4 * Real.sqrt u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : ContinuousAt (fun u : ℝ => 4 * Real.sqrt u) 0 :=
          continuousAt_const.mul Real.continuous_sqrt.continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim4
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      have hu0 : 0 < u := hu.1
      have hdom_int : IntegrableOn (fun t : ℝ => (2 : ℝ) * t ^ (-(1 / 2 : ℝ))) (Ioc (0 : ℝ) u) :=
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).1.const_mul 2
      have hle_pt : ∀ t ∈ Ioc (0 : ℝ) u, ‖Real.log t * Real.exp (-t)‖ ≤ 2 * t ^ (-(1 / 2 : ℝ)) := fun t ht => by
        have ht0 : 0 < t := ht.1
        have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu.2
        have hlog_neg : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1.le
        have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hbound : -Real.log t ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by
          have hsq : 0 < t ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht0 _
          have hlog : Real.log (t ^ (-(1 / 2 : ℝ))) = -(1 / 2) * Real.log t := Real.log_rpow ht0 _
          have hle := Real.log_le_sub_one_of_pos hsq
          linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hlog_neg, abs_of_pos (Real.exp_pos _)]
        nlinarith [Real.exp_pos (-t)]
      have h1 : ‖∫ t in Ioc (0 : ℝ) u, Real.log t * Real.exp (-t)‖ ≤
          ∫ t in Ioc (0 : ℝ) u, 2 * t ^ (-(1 / 2 : ℝ)) := by
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
        refine MeasureTheory.setIntegral_mono_on (integrableOn_log_mul_exp_neg.mono_set Ioc_subset_Ioi_self).norm
          hdom_int measurableSet_Ioc hle_pt
      have h2 : ∫ t in Ioc (0 : ℝ) u, 2 * t ^ (-(1 / 2 : ℝ)) = 4 * Real.sqrt u := by
        rw [← intervalIntegral.integral_of_le hu0.le, intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
        norm_num [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.sqrt_eq_rpow]
        ring
      linarith
    simpa using tendsto_const_nhds.sub hzero
  have h2 : Tendsto (fun u : ℝ => Real.log u * (1 - Real.exp (-u))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmul0 : Tendsto (fun u : ℝ => u * Real.log u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
      simpa [Real.rpow_one, mul_comm] using h
    refine squeeze_zero_norm' ?_ (by simpa using hmul0.abs)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    have hu0 : 0 < u := hu.1
    have h1e : 0 ≤ 1 - Real.exp (-u) := by linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]
    have h1e_le : 1 - Real.exp (-u) ≤ u := by
      have := Real.add_one_le_exp (-u)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1e, mul_comm (|Real.log u|), abs_of_pos hu0]
    exact mul_le_mul_of_nonneg_right h1e_le (abs_nonneg _)
  simpa using h1.add h2

/- ### Module 2: Abel summation for `θ` and Mertens' third theorem from `H1` -/

private lemma abel_sum_theta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} (hf : ∀ t ∈ Ici (2 : ℝ), HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Ici (2 : ℝ))) {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log p) • f p) =
      (Chebyshev.theta x) • f x - ∫ t in (2 : ℝ)..x, (Chebyshev.theta t) • f' t := by
  set N : ℕ := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor hx
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hstep_int : ∀ k : ℕ, 2 ≤ k → ∀ y : ℝ, (k : ℝ) ≤ y → y ≤ (k : ℝ) + 1 →
      ∫ t in (k : ℝ)..y, (Chebyshev.theta t) • f' t =
        (Chebyshev.theta k) • (f y - f k) := by
    intro k hk y hky hyk1
    have hcongr : ∫ t in (k : ℝ)..y, (Chebyshev.theta t) • f' t =
        ∫ t in (k : ℝ)..y, (Chebyshev.theta k) • f' t := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ({y} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton y
      filter_upwards [hne] with t ht hmem
      rw [uIoc_of_le hky] at hmem
      have ht_lt : t < (k : ℝ) + 1 := lt_of_lt_of_le (lt_of_le_of_ne hmem.2 ht) hyk1
      have hfl : ⌊t⌋₊ = k := Nat.floor_eq_iff (by linarith [hmem.1] : (0 : ℝ) ≤ t) |>.mpr ⟨hmem.1.le, ht_lt⟩
      rw [Chebyshev.theta_eq_theta_coe_floor t, hfl]
    rw [hcongr, intervalIntegral.integral_smul]
    congr 1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) ?_
    · rw [uIcc_of_le hky] at ht
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact hf t (mem_Ici.mpr (by linarith [ht.1]))
    · exact (hf'.mono fun t ht => by
        rw [uIcc_of_le hky] at ht
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        exact mem_Ici.mpr (by linarith [ht.1])).intervalIntegrable
  have htheta_int : ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => (Chebyshev.theta t) • f' t) volume a b := by
    intro a b ha hab
    have hmeas : AEStronglyMeasurable (fun t => (Chebyshev.theta t) • f' t) (volume.restrict (uIoc a b)) := by
      refine (Chebyshev.theta_mono.measurable.aemeasurable.aestronglyMeasurable.smul ?_)
      exact (hf'.mono fun t ht => by
        rw [uIoc_of_le hab] at ht; exact mem_Ici.mpr (by linarith [ht.1])).aestronglyMeasurable measurableSet_uIoc
    have hcont_norm : ContinuousOn (fun t => ‖f' t‖) (Icc a b) :=
      (hf'.mono fun t ht => mem_Ici.mpr (by linarith [ht.1])).norm
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_norm
    refine (intervalIntegrable_const (c := Chebyshev.theta b * M)).mono_fun' hmeas ?_
    filter_upwards [self_mem_ae_restrict measurableSet_uIoc] with t ht
    rw [uIoc_of_le hab] at ht
    rw [norm_smul, Real.norm_of_nonneg (Chebyshev.theta_nonneg t)]
    have h1 : Chebyshev.theta t ≤ Chebyshev.theta b := Chebyshev.theta_mono ht.2
    have h2 : ‖f' t‖ ≤ M := by
      have := hM t ⟨ht.1.le, ht.2⟩
      rwa [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact mul_le_mul h1 h2 (norm_nonneg _) (Chebyshev.theta_nonneg b)
  have hind : ∀ n : ℕ, 2 ≤ n →
      (∑ p ∈ Nat.primesLE n, (Real.log p) • f p) =
        (Chebyshev.theta n) • f n - ∫ t in (2 : ℝ)..(n : ℝ), (Chebyshev.theta t) • f' t := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hp2 : Nat.primesLE 2 = {2} := by decide
      have ht2 : Chebyshev.theta (2 : ℝ) = Real.log 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num]
        rw [Chebyshev.theta_eq_sum_primesLE_log 2, hp2, Finset.sum_singleton]
      simp [hp2, ht2]
    | succ k hk ih =>
      have hsplit : (∫ t in (2 : ℝ)..((k + 1 : ℕ) : ℝ), (Chebyshev.theta t) • f' t) =
          (∫ t in (2 : ℝ)..(k : ℝ), (Chebyshev.theta t) • f' t) +
            ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (Chebyshev.theta t) • f' t := by
        refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
        · exact htheta_int 2 k le_rfl (by exact_mod_cast hk)
        · exact htheta_int k (k + 1 : ℕ) (by exact_mod_cast hk) (by push_cast; linarith)
      rw [hsplit, hstep_int k hk ((k + 1 : ℕ) : ℝ) (by push_cast; linarith) (by push_cast; linarith)]
      have hprimes : Nat.primesLE (k + 1) =
          if (k + 1).Prime then insert (k + 1) (Nat.primesLE k) else Nat.primesLE k := by
        ext p
        split_ifs with hp
        · simp only [Finset.mem_insert, Nat.mem_primesLE]
          constructor
          · rintro ⟨hle, hp'⟩
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨by omega, hp'⟩
          · rintro (rfl | ⟨hle, hp'⟩)
            · exact ⟨le_rfl, hp⟩
            · exact ⟨by omega, hp'⟩
        · simp only [Nat.mem_primesLE]
          constructor
          · rintro ⟨hle, hp'⟩
            refine ⟨?_, hp'⟩
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact (hp hp').elim
            · omega
          · rintro ⟨hle, hp'⟩; exact ⟨by omega, hp'⟩
      have hnotmem : k + 1 ∉ Nat.primesLE k := fun h => by
        have := (Nat.mem_primesLE.mp h).1; omega
      have htheta_succ : Chebyshev.theta ((k + 1 : ℕ) : ℝ) =
          Chebyshev.theta k + if (k + 1).Prime then Real.log (k + 1 : ℕ) else 0 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log (k + 1), Chebyshev.theta_eq_sum_primesLE_log k, hprimes]
        split_ifs with hp
        · rw [Finset.sum_insert hnotmem, add_comm]
        · simp
      rw [hprimes, htheta_succ]
      split_ifs with hp
      · rw [Finset.sum_insert hnotmem, ih, add_smul, smul_sub]
        abel
      · rw [add_zero, ih, smul_sub]
        abel
  have hsplit_x : (∫ t in (2 : ℝ)..x, (Chebyshev.theta t) • f' t) =
      (∫ t in (2 : ℝ)..(N : ℝ), (Chebyshev.theta t) • f' t) +
        ∫ t in (N : ℝ)..x, (Chebyshev.theta t) • f' t := by
    refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
    · exact htheta_int 2 N le_rfl (by exact_mod_cast hN2)
    · exact htheta_int N x (by exact_mod_cast hN2) hNx
  rw [hsplit_x, hstep_int N hN2 x hNx hxN.le, Chebyshev.theta_eq_theta_coe_floor x]
  rw [hind N hN2, smul_sub]
  abel

private noncomputable def E_theta (t : ℝ) : ℝ := Chebyshev.theta t - t

private noncomputable def u_mertens (x : ℝ) : ℝ :=
  -∫ t in Ioi x, E_theta t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))

private lemma integrableOn_inv_mul_log_pow {x : ℝ} (hx : 2 ≤ x) {k : ℕ} (hk : 2 ≤ k) :
    IntegrableOn (fun t : ℝ => 1 / (t * Real.log t ^ k)) (Ioi x) := by
  have hx1 : 1 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hderiv : ∀ t ∈ Ici x,
      HasDerivAt (fun t : ℝ => -((k - 1 : ℕ) : ℝ)⁻¹ * ((Real.log t) ^ (k - 1))⁻¹)
        (1 / (t * Real.log t ^ k)) t := by
    intro t ht
    have ht1 : 1 < t := hx1.trans_le ht
    have ht0 : 0 < t := by linarith
    have hlt : 0 < Real.log t := Real.log_pos ht1
    have hk1 : ((k - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k - 1 ≠ 0)
    have hpow : HasDerivAt (fun t : ℝ => (Real.log t) ^ (k - 1))
        (((k - 1 : ℕ) : ℝ) * (Real.log t) ^ (k - 1 - 1) * t⁻¹) t := by
      have h := (Real.hasDerivAt_log ht0.ne').pow (k - 1)
      exact h.congr_deriv (by ring)
    have h1 := hpow.fun_inv (pow_ne_zero (k - 1) hlt.ne')
    have hm := h1.const_mul (-((k - 1 : ℕ) : ℝ)⁻¹)
    refine hm.congr_deriv ?_
    have hpow_eq : ((Real.log t) ^ (k - 1)) ^ 2 = (Real.log t) ^ (k - 1 - 1) * (Real.log t) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hpow_eq]
    field_simp [hk1, ht0.ne', (pow_pos hlt (k - 1 - 1)).ne', (pow_pos hlt k).ne']
  have hlim0 : Tendsto (fun t : ℝ => -((k - 1 : ℕ) : ℝ)⁻¹ * ((Real.log t) ^ (k - 1))⁻¹) atTop (𝓝 0) := by
    have hpow : Tendsto (fun y : ℝ => y ^ (k - 1)) atTop atTop :=
      tendsto_pow_atTop (by omega : k - 1 ≠ 0)
    have h1 : Tendsto (fun t : ℝ => ((Real.log t) ^ (k - 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hpow.comp Real.tendsto_log_atTop)
    simpa using h1.const_mul (-((k - 1 : ℕ) : ℝ)⁻¹)
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun t ht => div_nonneg zero_le_one (mul_nonneg (by linarith [mem_Ioi.mp ht]) (pow_nonneg (Real.log_nonneg (by linarith [mem_Ioi.mp ht])) k)))
    hlim0

private lemma mertens_integrableOn {C : ℝ} (hC : 0 ≤ C)
    (hH1 : ∀ x ≥ (2 : ℝ), |E_theta x| ≤ C * x / Real.log x ^ 2) {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun t : ℝ => E_theta t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) (Ioi x) := by
  have hdom : IntegrableOn (fun t : ℝ => (3 * C) * (1 / (t * Real.log t ^ 3))) (Ioi x) :=
    (integrableOn_inv_mul_log_pow hx (k := 3) (by omega)).const_mul (3 * C)
  have hmeas : AEStronglyMeasurable (fun t : ℝ => E_theta t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)))
      (volume.restrict (Ioi x)) := by
    have hE : Measurable E_theta := Chebyshev.theta_mono.measurable.sub measurable_id
    have hcont : ContinuousOn (fun t : ℝ => (Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) (Ioi x) :=
      ((Real.continuousOn_log.mono fun t ht => (by linarith [mem_Ioi.mp ht] : t ≠ 0)).add continuousOn_const).div
        ((continuousOn_id.pow 2).mul ((Real.continuousOn_log.mono fun t ht => (by linarith [mem_Ioi.mp ht] : t ≠ 0)).pow 2))
        fun t ht => mul_ne_zero (pow_ne_zero 2 (by linarith [mem_Ioi.mp ht]))
          (pow_ne_zero 2 (Real.log_pos (by linarith [mem_Ioi.mp ht])).ne')
    exact hE.aemeasurable.aestronglyMeasurable.mul (hcont.aestronglyMeasurable measurableSet_Ioi)
  refine hdom.mono' hmeas ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  have ht2 : 2 ≤ t := hx.trans (mem_Ioi.mp ht).le
  have ht0 : 0 < t := by linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9; linarith
  have hlogt : (1 / 2 : ℝ) ≤ Real.log t := hlog2.trans (Real.log_le_log (by norm_num) ht2)
  have hlog_pos : 0 < Real.log t := by linarith
  have hEbd := hH1 t ht2
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (by linarith) (mul_pos (pow_pos ht0 2) (pow_pos hlog_pos 2)))]
  calc |E_theta t| * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))
      ≤ (C * t / Real.log t ^ 2) * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) :=
        mul_le_mul_of_nonneg_right hEbd (by positivity)
    _ = C * ((Real.log t + 1) / Real.log t) * (1 / (t * Real.log t ^ 3)) := by
        field_simp [ht0.ne', hlog_pos.ne']
    _ ≤ (3 * C) * (1 / (t * Real.log t ^ 3)) := by
        have hfrac : (Real.log t + 1) / Real.log t ≤ 3 := by
          rw [div_le_iff₀ hlog_pos]; linarith
        have h1 : C * ((Real.log t + 1) / Real.log t) ≤ 3 * C := by nlinarith
        exact mul_le_mul_of_nonneg_right h1 (by positivity)

private lemma neg_log_one_sub_sub_nonneg {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ -Real.log (1 - t) - t := by
  have h1 : Real.log (1 - t) ≤ (1 - t) - 1 := Real.log_le_sub_one_of_pos (by linarith)
  linarith

private lemma neg_log_one_sub_sub_le_two_sq {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -Real.log (1 - t) - t ≤ 2 * t ^ 2 := by
  have hpos : 0 < 1 - t := by linarith
  have h1 : Real.log (1 - t)⁻¹ ≤ (1 - t)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h1
  have h2 : (1 - t)⁻¹ - 1 - t ≤ 2 * t ^ 2 := by
    have heq : (1 - t)⁻¹ - 1 - t = t ^ 2 / (1 - t) := by field_simp [hpos.ne']; ring
    rw [heq, div_le_iff₀ hpos]
    nlinarith
  linarith

private lemma neg_log_one_sub_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -Real.log (1 - t) ≤ 2 * t := by
  have hpos : 0 < 1 - t := by linarith
  have h1 : Real.log (1 - t)⁻¹ ≤ (1 - t)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h1
  have h2 : (1 - t)⁻¹ - 1 ≤ 2 * t := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀' hpos]
    nlinarith
  linarith

private lemma summable_primes_rpow_inv {s : ℝ} (hs : 1 < s) :
    Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s)) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-s)) := by
    refine (Real.summable_nat_rpow_inv.mpr hs).congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  exact h.comp_injective Subtype.val_injective

private lemma summable_primes_inv_sq :
    Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-2 : ℝ)) :=
  summable_primes_rpow_inv (by norm_num)

private lemma summable_neg_log_one_sub_sub_inv {s : ℝ} (hs : 1 ≤ s) :
    Summable (fun p : Nat.Primes => -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) - ((p : ℕ) : ℝ) ^ (-s)) := by
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) (summable_primes_inv_sq.mul_left 2)
  · have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    have hle : ((p : ℕ) : ℝ) ^ (-s) ≤ 1 / 2 := by
      rw [Real.rpow_neg (by linarith)]
      have hge : (2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ s := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ ((p : ℕ) : ℝ) ^ (1 : ℝ) := by simpa using hp2
          _ ≤ ((p : ℕ) : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs
      exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hge)
    exact neg_log_one_sub_sub_nonneg (Real.rpow_nonneg (by linarith) _) (by linarith)
  · have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
    have hle : ((p : ℕ) : ℝ) ^ (-s) ≤ 1 / 2 := by
      rw [Real.rpow_neg hp0.le]
      have hge : (2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ s := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ ((p : ℕ) : ℝ) ^ (1 : ℝ) := by simpa using hp2
          _ ≤ ((p : ℕ) : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs
      exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hge)
    refine (neg_log_one_sub_sub_le_two_sq (Real.rpow_nonneg hp0.le _) hle).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)

private lemma log_riemannZeta_re_eq_tsum_primes {s : ℝ} (hs : 1 < s) :
    Real.log (riemannZeta (s : ℂ)).re = ∑' p : Nat.Primes, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) := by
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  have hsum_r : Summable (fun p : Nat.Primes => -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s))) := by
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) ((summable_primes_rpow_inv hs).mul_left 2)
    · have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
      have hle : ((p : ℕ) : ℝ) ^ (-s) ≤ 1 / 2 := by
        rw [Real.rpow_neg (by linarith)]
        have hge : (2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ s := by
          calc (2 : ℝ) ≤ (p : ℕ) := hp2
            _ = ((p : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ ((p : ℕ) : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
        exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hge)
      exact neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ (p : ℕ)) (-s)]))
    · have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
      have hle : ((p : ℕ) : ℝ) ^ (-s) ≤ 1 / 2 := by
        rw [Real.rpow_neg (by linarith)]
        have hge : (2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ s := by
          calc (2 : ℝ) ≤ (p : ℕ) := hp2
            _ = ((p : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ ((p : ℕ) : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
        exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hge)
      exact neg_log_one_sub_le_two_mul (Real.rpow_nonneg (by linarith) _) hle
  have heuler := riemannZeta_eulerProduct_exp_log hs'
  have htsum_c : (∑' p : Nat.Primes, -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-(s : ℂ)))) =
      ((∑' p : Nat.Primes, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) : ℝ) : ℂ) := by
    have hmap : (∑' p : Nat.Primes, ((-Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) : ℝ) : ℂ)) =
        ((∑' p : Nat.Primes, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) : ℝ) : ℂ) :=
      (hsum_r.hasSum.map Complex.ofRealCLM.toLinearMap.toAddMonoidHom Complex.ofRealCLM.continuous).tsum_eq
    rw [← hmap]
    refine tsum_congr fun p => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    have hle : ((p : ℕ) : ℝ) ^ (-s) ≤ 1 / 2 := by
      rw [Real.rpow_neg (by linarith)]
      have hge : (2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ s := by
        calc (2 : ℝ) ≤ (p : ℕ) := hp2
          _ = ((p : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((p : ℕ) : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
      exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hge)
    have hcpow : ((((p : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) = ((p : ℕ) : ℂ) ^ (-(s : ℂ)) := by
      rw [Complex.ofReal_cpow (by linarith), Complex.ofReal_natCast, Complex.ofReal_neg]
    rw [← hcpow, show (1 : ℂ) - ((((p : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) = ((1 - ((p : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by linarith), Complex.ofReal_neg]
  rw [htsum_c, ← Complex.ofReal_exp] at heuler
  have hre := congrArg Complex.re heuler
  rw [Complex.ofReal_re] at hre
  rw [← hre, Real.log_exp]

private lemma tsum_primes_rpow_inv_eq_integral {s : ℝ} (hs : 1 < s) :
    (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s)) =
      ∫ t in Ioi (2 : ℝ), Chebyshev.theta t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2)) := by
  have hsum := summable_primes_rpow_inv hs
  have hf_deriv : ∀ t ∈ Ici (2 : ℝ),
      HasDerivAt (fun t : ℝ => (t ^ s * Real.log t)⁻¹) (-((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2))) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [mem_Ici.mp ht]
    have hlt : 0 < Real.log t := Real.log_pos (by linarith [mem_Ici.mp ht])
    have h1 : HasDerivAt (fun t : ℝ => t ^ s) (s * t ^ (s - 1)) t :=
      by simpa using (hasDerivAt_id t).rpow_const (p := s) (Or.inl ht0.ne')
    have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have hm := h1.fun_mul h2
    have hinv := hm.fun_inv (mul_ne_zero (Real.rpow_pos_of_pos ht0 s).ne' hlt.ne')
    refine hinv.congr_deriv ?_
    have hpow1 : t ^ (s - 1) = t ^ s / t := by
      rw [Real.rpow_sub ht0, Real.rpow_one]
    have hpow2 : t ^ (s + 1) = t ^ s * t := by
      rw [Real.rpow_add ht0, Real.rpow_one]
    rw [hpow1, hpow2]
    field_simp [(Real.rpow_pos_of_pos ht0 s).ne', ht0.ne', hlt.ne']
  have hf'_cont : ContinuousOn (fun t : ℝ => -((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2))) (Ici (2 : ℝ)) := by
    refine ContinuousOn.neg ?_
    refine ((continuousOn_const.mul (Real.continuousOn_log.mono fun t ht => (by linarith [mem_Ici.mp ht] : t ≠ 0))).add continuousOn_const).div ?_ ?_
    · exact (continuousOn_id.rpow_const fun t ht => Or.inl (by dsimp; linarith [mem_Ici.mp ht])).mul
        ((Real.continuousOn_log.mono fun t ht => (by linarith [mem_Ici.mp ht] : t ≠ 0)).pow 2)
    · intro t ht
      exact mul_ne_zero (Real.rpow_pos_of_pos (by linarith [mem_Ici.mp ht]) _).ne'
        (pow_ne_zero 2 (Real.log_pos (by linarith [mem_Ici.mp ht])).ne')
  have hInt : IntegrableOn (fun t : ℝ => Chebyshev.theta t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2))) (Ioi (2 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ => (Real.log 4 * (s + 2) / (Real.log 2) ^ 2) * t ^ (-s)) (Ioi (2 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) (by norm_num : (0 : ℝ) < 2)).const_mul _
    have hmeas : AEStronglyMeasurable (fun t : ℝ => Chebyshev.theta t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2)))
        (volume.restrict (Ioi (2 : ℝ))) :=
      Chebyshev.theta_mono.measurable.aemeasurable.aestronglyMeasurable.mul
        ((hf'_cont.neg.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi |>.congr (by filter_upwards with t; simp))
    refine hdom.mono' hmeas ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht2 : 2 ≤ t := (mem_Ioi.mp ht).le
    have ht0 : 0 < t := by linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
    have hlt0 : 0 < Real.log t := by linarith
    have hth : Chebyshev.theta t ≤ Real.log 4 * t := Chebyshev.theta_le_log4_mul_x ht0.le
    have hpos_rhs : 0 ≤ (s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Chebyshev.theta_nonneg t), abs_of_nonneg hpos_rhs]
    have hpow : t / t ^ (s + 1) = t ^ (-s) := by
      rw [Real.rpow_add ht0, Real.rpow_one, Real.rpow_neg ht0.le]
      field_simp [(Real.rpow_pos_of_pos ht0 s).ne', ht0.ne']
    have hfrac : (s * Real.log t + 1) / Real.log t ^ 2 ≤ (s + 2) / (Real.log 2) ^ 2 := by
      have h1 : s * Real.log t + 1 ≤ (s + 2) * Real.log t := by nlinarith
      have h2 : (s * Real.log t + 1) / Real.log t ^ 2 ≤ (s + 2) / Real.log t := by
        rw [div_le_div_iff₀ (pow_pos hlt0 2) hlt0]; nlinarith
      have h3 : (s + 2) / Real.log t ≤ (s + 2) / Real.log 2 :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) hlt
      have h4 : (s + 2) / Real.log 2 ≤ (s + 2) / (Real.log 2) ^ 2 := by
        refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
        have hlog2_le : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
        nlinarith
      linarith
    calc Chebyshev.theta t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2))
        ≤ (Real.log 4 * t) * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2)) :=
          mul_le_mul_of_nonneg_right hth hpos_rhs
      _ = Real.log 4 * ((s * Real.log t + 1) / Real.log t ^ 2) * (t / t ^ (s + 1)) := by ring
      _ = Real.log 4 * ((s * Real.log t + 1) / Real.log t ^ 2) * t ^ (-s) := by rw [hpow]
      _ ≤ Real.log 4 * ((s + 2) / (Real.log 2) ^ 2) * t ^ (-s) := by
          have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac hlog4) (Real.rpow_nonneg ht0.le _)
      _ = (Real.log 4 * (s + 2) / (Real.log 2) ^ 2) * t ^ (-s) := by ring
  have habel : ∀ N : ℕ, 2 ≤ N →
      (∑ p ∈ Nat.primesLE N, ((p : ℕ) : ℝ) ^ (-s)) =
        Chebyshev.theta N / ((N : ℝ) ^ s * Real.log N) +
          ∫ t in (2 : ℝ)..(N : ℝ), Chebyshev.theta t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2)) := by
    intro N hN
    have h := abel_sum_theta hf_deriv hf'_cont (by exact_mod_cast hN : (2 : ℝ) ≤ (N : ℝ))
    simp only [Nat.floor_natCast, smul_eq_mul, mul_neg, intervalIntegral.integral_neg, sub_neg_eq_add] at h
    have hlhs : (∑ p ∈ Nat.primesLE N, Real.log p * ((p : ℝ) ^ s * Real.log p)⁻¹) =
        ∑ p ∈ Nat.primesLE N, ((p : ℕ) : ℝ) ^ (-s) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
      have hlp : Real.log p ≠ 0 := (Real.log_pos (by linarith)).ne'
      rw [Real.rpow_neg (by linarith), mul_inv, mul_comm ((p : ℝ) ^ s)⁻¹, ← mul_assoc, mul_inv_cancel₀ hlp, one_mul]
    rw [hlhs] at h; rw [div_eq_mul_inv]
    exact h
  have hlim_lhs : Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesLE N, ((p : ℕ) : ℝ) ^ (-s)) atTop
      (𝓝 (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s))) := by
    have hnat_sum : Summable (fun n : ℕ => if n.Prime then (n : ℝ) ^ (-s) else 0) := by
      refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
        ((Real.summable_nat_rpow_inv.mpr hs).congr fun n => (Real.rpow_neg (Nat.cast_nonneg n) s).symm)
      split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    have htsum_eq : (∑' n : ℕ, if n.Prime then (n : ℝ) ^ (-s) else 0) =
        ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s) := by
      rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime}) fun n hn => by
        by_contra h; exact hn (if_neg h)]
      refine tsum_congr fun p => if_pos p.2
    rw [← htsum_eq]
    have ht := hnat_sum.hasSum.tendsto_sum_nat
    have ht1 := ht.comp (tendsto_add_atTop_nat 1)
    refine ht1.congr fun N => ?_
    simp only [Function.comp_def, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p; simp [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_range]
  have hlim_bdry : Tendsto (fun N : ℕ => Chebyshev.theta N / ((N : ℝ) ^ s * Real.log N)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ => Real.log 4 / ((N : ℝ) ^ (s - 1) * Real.log 2)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun x : ℝ => x ^ (s - 1)) atTop atTop := tendsto_rpow_atTop (by linarith)
      have hmul : Tendsto (fun N : ℕ => (N : ℝ) ^ (s - 1) * Real.log 2) atTop atTop :=
        (hpow.comp tendsto_natCast_atTop_atTop).atTop_mul_const (Real.log_pos (by norm_num))
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hmul).const_mul (Real.log 4)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Chebyshev.theta_nonneg _) (by positivity))]
    calc Chebyshev.theta N / ((N : ℝ) ^ s * Real.log N)
        ≤ (Real.log 4 * N) / ((N : ℝ) ^ s * Real.log 2) := by
          refine div_le_div₀ (by positivity) (Chebyshev.theta_le_log4_mul_x hN0.le) (by positivity) ?_
          exact mul_le_mul_of_nonneg_left hlogN (Real.rpow_nonneg hN0.le _)
      _ = Real.log 4 / ((N : ℝ) ^ (s - 1) * Real.log 2) := by
          rw [Real.rpow_sub hN0, Real.rpow_one]
          field_simp [(Real.rpow_pos_of_pos hN0 s).ne', hN0.ne', hlog2.ne']
  have hlim_int : Tendsto (fun N : ℕ => ∫ t in (2 : ℝ)..(N : ℝ),
        Chebyshev.theta t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2))) atTop
      (𝓝 (∫ t in Ioi (2 : ℝ), Chebyshev.theta t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2)))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 2 hInt tendsto_natCast_atTop_atTop
  have hlim_rhs : Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesLE N, ((p : ℕ) : ℝ) ^ (-s)) atTop
      (𝓝 (∫ t in Ioi (2 : ℝ), Chebyshev.theta t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2)))) := by
    have hadd := hlim_bdry.add hlim_int
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact (habel N hN).symm
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma integral_main_s {s : ℝ} (hs : 1 < s) :
    (∫ t in Ioi (2 : ℝ), t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2))) =
      1 / ((2 : ℝ) ^ (s - 1) * Real.log 2) + ∫ v in Ioi ((s - 1) * Real.log 2), Real.exp (-v) / v := by
  have hpart1 : IntegrableOn (fun t : ℝ => ((s - 1) * Real.log t + 1) / (t ^ s * Real.log t ^ 2)) (Ioi (2 : ℝ)) ∧
      (∫ t in Ioi (2 : ℝ), ((s - 1) * Real.log t + 1) / (t ^ s * Real.log t ^ 2)) =
        1 / ((2 : ℝ) ^ (s - 1) * Real.log 2) := by
    have hderiv : ∀ t ∈ Ici (2 : ℝ),
        HasDerivAt (fun t : ℝ => -(t ^ (s - 1) * Real.log t)⁻¹)
          (((s - 1) * Real.log t + 1) / (t ^ s * Real.log t ^ 2)) t := by
      intro t ht
      have ht0 : 0 < t := by linarith [mem_Ici.mp ht]
      have hlt : 0 < Real.log t := Real.log_pos (by linarith [mem_Ici.mp ht])
      have h1 : HasDerivAt (fun t : ℝ => t ^ (s - 1)) ((s - 1) * t ^ (s - 1 - 1)) t :=
        by simpa using (hasDerivAt_id t).rpow_const (p := s - 1) (Or.inl ht0.ne')
      have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
      have hinv := ((h1.fun_mul h2).fun_inv (mul_ne_zero (Real.rpow_pos_of_pos ht0 _).ne' hlt.ne')).fun_neg
      refine hinv.congr_deriv ?_
      have hp1 : t ^ (s - 1 - 1) = t ^ (s - 1) / t := by rw [Real.rpow_sub ht0, Real.rpow_one]
      have hp2 : t ^ s = t ^ (s - 1) * t := by rw [Real.rpow_sub ht0, Real.rpow_one]; field_simp [ht0.ne']
      rw [hp1, hp2]
      field_simp [(Real.rpow_pos_of_pos ht0 (s - 1)).ne', ht0.ne', hlt.ne']
    have hlim0 : Tendsto (fun t : ℝ => -(t ^ (s - 1) * Real.log t)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => t ^ (s - 1) * Real.log t) atTop atTop := by
        refine Filter.tendsto_atTop_mono' atTop ?_
          ((tendsto_rpow_atTop (by linarith : 0 < s - 1)).atTop_mul_const (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) ht) (Real.rpow_nonneg (by linarith) _)
      simpa using (tendsto_inv_atTop_zero.comp h1).neg
    have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv
      (fun t ht => by
        have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
        have hlt : 0 < Real.log t := Real.log_pos (by linarith [mem_Ioi.mp ht])
        positivity)
      hlim0
    have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim0
    exact ⟨hint, by simpa [one_div] using hval⟩
  have hpart2 : IntegrableOn (fun t : ℝ => 1 / (t ^ s * Real.log t)) (Ioi (2 : ℝ)) ∧
      (∫ t in Ioi (2 : ℝ), 1 / (t ^ s * Real.log t)) =
        ∫ v in Ioi ((s - 1) * Real.log 2), Real.exp (-v) / v := by
    have hs1 : 0 < s - 1 := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hu0 : 0 < (s - 1) * Real.log 2 := mul_pos hs1 hlog2
    have hsub : ∀ R : ℝ, 2 ≤ R →
        (∫ t in (2 : ℝ)..R, 1 / (t ^ s * Real.log t)) =
          ∫ v in ((s - 1) * Real.log 2)..((s - 1) * Real.log R), Real.exp (-v) / v := by
      intro R hR
      have hcomp := intervalIntegral.integral_comp_mul_deriv'
        (f := fun t : ℝ => (s - 1) * Real.log t) (f' := fun t : ℝ => (s - 1) / t)
        (g := fun v : ℝ => Real.exp (-v) / v) (a := 2) (b := R)
        (fun t ht => by
          rw [uIcc_of_le hR] at ht
          have ht0 : 0 < t := by linarith [ht.1]
          simpa [div_eq_mul_inv] using (Real.hasDerivAt_log ht0.ne').const_mul (s - 1))
        (by
          refine continuousOn_const.div continuousOn_id fun t ht => ?_
          rw [uIcc_of_le hR] at ht; linarith [ht.1])
        (by
          have hcont : ContinuousOn (fun v : ℝ => Real.exp (-v) / v) (Ioi (0 : ℝ)) :=
            (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
              fun v hv => (mem_Ioi.mp hv).ne'
          refine hcont.mono ?_
          rintro v ⟨t, ht, rfl⟩
          rw [uIcc_of_le hR] at ht
          exact mul_pos hs1 (Real.log_pos (by linarith [ht.1])))
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hR] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have hexp : Real.exp (-((s - 1) * Real.log t)) = t ^ (-(s - 1)) := by
        rw [Real.rpow_def_of_pos ht0]; congr 1; ring
      dsimp only [Function.comp_def]
      rw [hexp, Real.rpow_neg ht0.le]
      have hts : t ^ s = t ^ (s - 1) * t := by rw [Real.rpow_sub ht0, Real.rpow_one]; field_simp [ht0.ne']
      rw [hts]; field_simp [hs1.ne', ht0.ne', hlt.ne', (Real.rpow_pos_of_pos ht0 (s - 1)).ne']
    have hint2 : IntegrableOn (fun t : ℝ => 1 / (t ^ s * Real.log t)) (Ioi (2 : ℝ)) := by
      have hdom : IntegrableOn (fun t : ℝ => (Real.log 2)⁻¹ * t ^ (-s)) (Ioi (2 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) (by norm_num : (0 : ℝ) < 2)).const_mul _
      have hcont : ContinuousOn (fun t : ℝ => 1 / (t ^ s * Real.log t)) (Ioi (2 : ℝ)) :=
        continuousOn_const.div ((continuousOn_id.rpow_const fun t ht => Or.inl (by dsimp; linarith [mem_Ioi.mp ht])).mul
          (Real.continuousOn_log.mono fun t ht => (by linarith [mem_Ioi.mp ht] : t ≠ 0)))
          fun t ht => mul_ne_zero (Real.rpow_pos_of_pos (by linarith [mem_Ioi.mp ht]) s).ne'
            (Real.log_pos (by linarith [mem_Ioi.mp ht])).ne'
      refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      have ht2 : 2 < t := mem_Ioi.mp ht
      have ht0 : 0 < t := by linarith
      have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2.le
      rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos (mul_pos (Real.rpow_pos_of_pos ht0 s) (by linarith)))]
      rw [one_div, mul_inv, mul_comm, Real.rpow_neg ht0.le]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hlog2 hlt) (inv_nonneg.mpr (Real.rpow_nonneg ht0.le s))
    refine ⟨hint2, ?_⟩
    have hL := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 2 hint2 tendsto_id
    have hR := MeasureTheory.intervalIntegral_tendsto_integral_Ioi ((s - 1) * Real.log 2)
      (integrableOn_exp_neg_div hu0) (Real.tendsto_log_atTop.const_mul_atTop hs1)
    have hR' : Tendsto (fun R : ℝ => ∫ t in (2 : ℝ)..R, 1 / (t ^ s * Real.log t)) atTop
        (𝓝 (∫ v in Ioi ((s - 1) * Real.log 2), Real.exp (-v) / v)) := by
      refine hR.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR2
      exact (hsub R hR2).symm
    exact tendsto_nhds_unique hL hR'
  have heq : EqOn (fun t : ℝ => t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2)))
      (fun t : ℝ => ((s - 1) * Real.log t + 1) / (t ^ s * Real.log t ^ 2) + 1 / (t ^ s * Real.log t)) (Ioi (2 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
    have hlt : 0 < Real.log t := Real.log_pos (by linarith [mem_Ioi.mp ht])
    dsimp only
    rw [Real.rpow_add ht0, Real.rpow_one]
    field_simp [ht0.ne', (Real.rpow_pos_of_pos ht0 s).ne', hlt.ne']
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_add hpart1.1 hpart2.1, hpart1.2, hpart2.2]

private lemma mertens_constant_eq_gamma {C : ℝ} (hC : 0 ≤ C)
    (hH1 : ∀ x ≥ (2 : ℝ), |E_theta x| ≤ C * x / Real.log x ^ 2) :
    1 / Real.log 2 - Real.log (Real.log 2) +
      (∫ t in Ioi (2 : ℝ), E_theta t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) +
      (∑' p : Nat.Primes, (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹)) =
      Real.eulerMascheroniConstant := by
  -- Let s → 1⁺ in log ((s - 1) * (riemannZeta s).re) → 0
  have hlim_zero : Tendsto (fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re)) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hres : Tendsto (fun s : ℝ => (s - 1) * (riemannZeta (s : ℂ)).re) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      have hc : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with s hs
              rw [mem_compl_singleton_iff, ← Complex.ofReal_one, Ne, Complex.ofReal_inj]; exact (mem_Ioi.mp hs).ne')
      have h1 := Complex.continuous_re.continuousAt.tendsto.comp (riemannZeta_residue_one.comp hc)
      simpa [Function.comp_def, Complex.mul_re] using h1
    simpa [Function.comp_def, Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp hres
  have hsplit : (fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re)) =ᶠ[𝓝[>] (1 : ℝ)]
      fun s : ℝ => (1 / ((2 : ℝ) ^ (s - 1) * Real.log 2)) +
        ((∫ v in Ioi ((s - 1) * Real.log 2), Real.exp (-v) / v) + Real.log ((s - 1) * Real.log 2)) -
        Real.log (Real.log 2) +
        (∫ t in Ioi (2 : ℝ), E_theta t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2))) +
        (∑' p : Nat.Primes, (-Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) - ((p : ℕ) : ℝ) ^ (-s))) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with s hs
    have hs1 : 1 < s := hs.1
    have hzpos : 0 < (riemannZeta (s : ℂ)).re := riemannZeta_re_pos_of_one_lt hs1
    rw [Real.log_mul (by linarith) hzpos.ne', log_riemannZeta_re_eq_tsum_primes hs1]
    have hsum1 := summable_primes_rpow_inv hs1
    have hsum2 := summable_neg_log_one_sub_sub_inv hs1.le
    have htsum_split : (∑' p : Nat.Primes, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s))) =
        (∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-s)) +
          ∑' p : Nat.Primes, (-Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) - ((p : ℕ) : ℝ) ^ (-s)) := by
      rw [← hsum1.tsum_add hsum2]; refine tsum_congr fun p => by ring
    rw [htsum_split, tsum_primes_rpow_inv_eq_integral hs1]
    have hE_int : IntegrableOn (fun t : ℝ => E_theta t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2))) (Ioi (2 : ℝ)) := by
      have hdom : IntegrableOn (fun t : ℝ => (5 * C) * (1 / (t * Real.log t ^ 3))) (Ioi (2 : ℝ)) :=
        (integrableOn_inv_mul_log_pow le_rfl (k := 3) (by omega)).const_mul (5 * C)
      have hmeas : AEStronglyMeasurable (fun t : ℝ => E_theta t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2)))
          (volume.restrict (Ioi (2 : ℝ))) := by
        have hE : Measurable E_theta := Chebyshev.theta_mono.measurable.sub measurable_id
        have hcont : ContinuousOn (fun t : ℝ => (s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2)) (Ioi (2 : ℝ)) :=
          ((continuousOn_const.mul (Real.continuousOn_log.mono fun t ht => (by linarith [mem_Ioi.mp ht] : t ≠ 0))).add continuousOn_const).div
            ((continuousOn_id.rpow_const fun t ht => Or.inl (by dsimp; linarith [mem_Ioi.mp ht])).mul
              ((Real.continuousOn_log.mono fun t ht => (by linarith [mem_Ioi.mp ht] : t ≠ 0)).pow 2))
            fun t ht => mul_ne_zero (Real.rpow_pos_of_pos (by linarith [mem_Ioi.mp ht]) _).ne'
              (pow_ne_zero 2 (Real.log_pos (by linarith [mem_Ioi.mp ht])).ne')
        exact hE.aemeasurable.aestronglyMeasurable.mul (hcont.aestronglyMeasurable measurableSet_Ioi)
      refine hdom.mono' hmeas ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      have ht2 : 2 ≤ t := (mem_Ioi.mp ht).le
      have ht0 : 0 < t := by linarith
      have hs0 : 0 < s := by linarith
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hlt : (1 / 2 : ℝ) ≤ Real.log t := hlog2.trans (Real.log_le_log (by norm_num) ht2)
      have hlt0 : 0 < Real.log t := by linarith
      have hpow_le : t ^ (2 : ℝ) ≤ t ^ (s + 1) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hnum_pos : 0 < s * Real.log t + 1 := by positivity
      have hden_pos : 0 < t ^ (s + 1) * Real.log t ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hnum_pos hden_pos)]
      calc |E_theta t| * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2))
          ≤ (C * t / Real.log t ^ 2) * ((2 * Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) := by
            refine mul_le_mul (hH1 t ht2) ?_ (by positivity) (by positivity)
            refine div_le_div₀ (by positivity) (by nlinarith [hs.2]) (by positivity) ?_
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            simpa [Real.rpow_two] using hpow_le
        _ = C * ((2 * Real.log t + 1) / Real.log t) * (1 / (t * Real.log t ^ 3)) := by
            field_simp [ht0.ne', hlt0.ne']
        _ ≤ (5 * C) * (1 / (t * Real.log t ^ 3)) := by
            have hfrac : (2 * Real.log t + 1) / Real.log t ≤ 5 := by rw [div_le_iff₀ hlt0]; linarith
            exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have hM_int : IntegrableOn (fun t : ℝ => t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2))) (Ioi (2 : ℝ)) := by
      have hdom : IntegrableOn (fun t : ℝ => (5 / (Real.log 2) ^ 2) * t ^ (-s)) (Ioi (2 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) (by norm_num : (0 : ℝ) < 2)).const_mul _
      have hcont : ContinuousOn (fun t : ℝ => t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2))) (Ioi (2 : ℝ)) :=
        continuousOn_id.mul (((continuousOn_const.mul (Real.continuousOn_log.mono fun t ht => (by linarith [mem_Ioi.mp ht] : t ≠ 0))).add continuousOn_const).div
          ((continuousOn_id.rpow_const fun t ht => Or.inl (by dsimp; linarith [mem_Ioi.mp ht])).mul
            ((Real.continuousOn_log.mono fun t ht => (by linarith [mem_Ioi.mp ht] : t ≠ 0)).pow 2))
          fun t ht => mul_ne_zero (Real.rpow_pos_of_pos (by linarith [mem_Ioi.mp ht]) _).ne'
            (pow_ne_zero 2 (Real.log_pos (by linarith [mem_Ioi.mp ht])).ne'))
      refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      have ht2 : 2 ≤ t := (mem_Ioi.mp ht).le
      have ht0 : 0 < t := by linarith
      have hs0 : 0 < s := by linarith
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
      have hlt0 : 0 < Real.log t := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos ht0 (div_pos (by positivity) (by positivity)))]
      have hpow : t / t ^ (s + 1) = t ^ (-s) := by
        rw [Real.rpow_add ht0, Real.rpow_one, Real.rpow_neg ht0.le]
        field_simp [(Real.rpow_pos_of_pos ht0 s).ne', ht0.ne']
      have hfrac : (s * Real.log t + 1) / Real.log t ^ 2 ≤ 5 / (Real.log 2) ^ 2 := by
        have h1 : s * Real.log t + 1 ≤ 5 * Real.log t := by nlinarith [hs.2]
        have h2 : (s * Real.log t + 1) / Real.log t ^ 2 ≤ 5 / Real.log t := by
          rw [div_le_div_iff₀ (pow_pos hlt0 2) hlt0]; nlinarith
        have h3 : 5 / Real.log t ≤ 5 / Real.log 2 := div_le_div_of_nonneg_left (by norm_num) (by linarith) hlt
        have h4 : 5 / Real.log 2 ≤ 5 / (Real.log 2) ^ 2 := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          have := Real.log_two_lt_d9; nlinarith
        linarith
      calc t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2))
          = ((s * Real.log t + 1) / Real.log t ^ 2) * (t / t ^ (s + 1)) := by ring
        _ = ((s * Real.log t + 1) / Real.log t ^ 2) * t ^ (-s) := by rw [hpow]
        _ ≤ (5 / (Real.log 2) ^ 2) * t ^ (-s) := mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg ht0.le _)
    have hth_eq : (fun t : ℝ => Chebyshev.theta t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2))) =
        fun t : ℝ => t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2)) +
          E_theta t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2)) := by
      ext t; dsimp [E_theta]; ring
    rw [hth_eq, MeasureTheory.integral_add hM_int hE_int, integral_main_s hs1]
    rw [Real.log_mul (by linarith) (Real.log_pos (by norm_num)).ne']
    ring
  have hL1 : Tendsto (fun s : ℝ => 1 / ((2 : ℝ) ^ (s - 1) * Real.log 2)) (𝓝[>] (1 : ℝ)) (𝓝 (1 / Real.log 2)) := by
    have hc : ContinuousAt (fun s : ℝ => 1 / ((2 : ℝ) ^ (s - 1) * Real.log 2)) 1 := by
      refine continuousAt_const.div ?_ (by simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'])
      exact (continuousAt_const.rpow (continuousAt_id.sub continuousAt_const) (Or.inl (by norm_num))).mul continuousAt_const
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hL2 : Tendsto (fun s : ℝ => (∫ v in Ioi ((s - 1) * Real.log 2), Real.exp (-v) / v) + Real.log ((s - 1) * Real.log 2))
      (𝓝[>] (1 : ℝ)) (𝓝 (-Real.eulerMascheroniConstant)) := by
    have harg : Tendsto (fun s : ℝ => (s - 1) * Real.log 2) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun s : ℝ => (s - 1) * Real.log 2) 1 :=
          (continuousAt_id.sub continuousAt_const).mul continuousAt_const
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact mul_pos (by linarith [mem_Ioi.mp hs]) (Real.log_pos (by norm_num))
    exact tendsto_integral_exp_neg_div_add_log.comp harg
  have hL3 : Tendsto (fun s : ℝ => ∫ t in Ioi (2 : ℝ), E_theta t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2)))
      (𝓝[>] (1 : ℝ)) (𝓝 (∫ t in Ioi (2 : ℝ), E_theta t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)))) := by
    have hdom : IntegrableOn (fun t : ℝ => (5 * C) * (1 / (t * Real.log t ^ 3))) (Ioi (2 : ℝ)) :=
      (integrableOn_inv_mul_log_pow le_rfl (k := 3) (by omega)).const_mul (5 * C)
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hdom ?_
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with s _
      have hE : Measurable E_theta := Chebyshev.theta_mono.measurable.sub measurable_id
      have hcont : ContinuousOn (fun t : ℝ => (s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2)) (Ioi (2 : ℝ)) :=
        ((continuousOn_const.mul (Real.continuousOn_log.mono fun t ht => (by linarith [mem_Ioi.mp ht] : t ≠ 0))).add continuousOn_const).div
          ((continuousOn_id.rpow_const fun t ht => Or.inl (by dsimp; linarith [mem_Ioi.mp ht])).mul
            ((Real.continuousOn_log.mono fun t ht => (by linarith [mem_Ioi.mp ht] : t ≠ 0)).pow 2))
          fun t ht => mul_ne_zero (Real.rpow_pos_of_pos (by linarith [mem_Ioi.mp ht]) _).ne'
            (pow_ne_zero 2 (Real.log_pos (by linarith [mem_Ioi.mp ht])).ne')
      exact hE.aemeasurable.aestronglyMeasurable.mul (hcont.aestronglyMeasurable measurableSet_Ioi)
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with s hs
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      have ht2 : 2 ≤ t := (mem_Ioi.mp ht).le
      have ht0 : 0 < t := by linarith
      have hs0 : 0 < s := by linarith [hs.1]
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hlt : (1 / 2 : ℝ) ≤ Real.log t := hlog2.trans (Real.log_le_log (by norm_num) ht2)
      have hlt0 : 0 < Real.log t := by linarith
      have hpow_le : t ^ (2 : ℝ) ≤ t ^ (s + 1) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hs.1])
      have hnum_pos : 0 < s * Real.log t + 1 := by positivity
      have hden_pos : 0 < t ^ (s + 1) * Real.log t ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hnum_pos hden_pos)]
      calc |E_theta t| * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2))
          ≤ (C * t / Real.log t ^ 2) * ((2 * Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) := by
            refine mul_le_mul (hH1 t ht2) ?_ (by positivity) (by positivity)
            refine div_le_div₀ (by positivity) (by nlinarith [hs.2]) (by positivity) ?_
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            simpa [Real.rpow_two] using hpow_le
        _ = C * ((2 * Real.log t + 1) / Real.log t) * (1 / (t * Real.log t ^ 3)) := by
            field_simp [ht0.ne', hlt0.ne']
        _ ≤ (5 * C) * (1 / (t * Real.log t ^ 3)) := by
            have hfrac : (2 * Real.log t + 1) / Real.log t ≤ 5 := by rw [div_le_iff₀ hlt0]; linarith
            exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
      have hlt0 : 0 < Real.log t := Real.log_pos (by linarith [mem_Ioi.mp ht])
      have hc : ContinuousAt (fun s : ℝ => E_theta t * ((s * Real.log t + 1) / (t ^ (s + 1) * Real.log t ^ 2))) 1 := by
        refine continuousAt_const.mul ?_
        refine ((continuousAt_id.mul continuousAt_const).add continuousAt_const).div ?_ ?_
        · exact (continuousAt_const.rpow (continuousAt_id.add continuousAt_const) (Or.inl ht0.ne')).mul continuousAt_const
        · exact mul_ne_zero (Real.rpow_pos_of_pos ht0 _).ne' (pow_ne_zero 2 hlt0.ne')
      simpa [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hL4 : Tendsto (fun s : ℝ => ∑' p : Nat.Primes, (-Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) - ((p : ℕ) : ℝ) ^ (-s)))
      (𝓝[>] (1 : ℝ)) (𝓝 (∑' p : Nat.Primes, (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹))) := by
    refine tendsto_tsum_of_dominated_convergence (summable_primes_inv_sq.mul_left 2) (fun p => ?_) ?_
    · have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
      have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
      have hc : ContinuousAt (fun s : ℝ => -Real.log (1 - ((p : ℕ) : ℝ) ^ (-s)) - ((p : ℕ) : ℝ) ^ (-s)) 1 := by
        have hpow : ContinuousAt (fun s : ℝ => ((p : ℕ) : ℝ) ^ (-s)) 1 :=
          continuousAt_const.rpow continuousAt_id.neg (Or.inl hp0.ne')
        have hne : 1 - ((p : ℕ) : ℝ) ^ (-(1 : ℝ)) ≠ 0 := by
          rw [Real.rpow_neg_one]
          have hinv : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
          linarith
        have hsub : ContinuousAt (fun s : ℝ => 1 - ((p : ℕ) : ℝ) ^ (-s)) 1 := continuousAt_const.sub hpow
        exact (hsub.log hne).neg.sub hpow
      simpa [Real.rpow_neg_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs p
      have hs1 : 1 ≤ s := (mem_Ioi.mp hs).le
      have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
      have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
      have hle : ((p : ℕ) : ℝ) ^ (-s) ≤ 1 / 2 := by
        rw [Real.rpow_neg hp0.le]
        have hge : (2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ s := by
          calc (2 : ℝ) ≤ (p : ℕ) := hp2
            _ = ((p : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ ((p : ℕ) : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs1
        exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hge)
      rw [Real.norm_eq_abs, abs_of_nonneg (neg_log_one_sub_sub_nonneg (Real.rpow_nonneg hp0.le _) (by linarith))]
      refine (neg_log_one_sub_sub_le_two_sq (Real.rpow_nonneg hp0.le _) hle).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp0.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have hlim_rhs := ((((hL1.add hL2).sub tendsto_const_nhds).add hL3).add hL4).congr' hsplit.symm
  have heq := tendsto_nhds_unique hlim_rhs hlim_zero
  linarith

private lemma mertens_third_exact {C : ℝ} (hC : 0 ≤ C)
    (hH1 : ∀ x ≥ (2 : ℝ), |E_theta x| ≤ C * x / Real.log x ^ 2) {x : ℝ} (hx : 2 ≤ x) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, -Real.log (1 - ((p : ℕ) : ℝ)⁻¹)) =
      Real.eulerMascheroniConstant + Real.log (Real.log x) + E_theta x / (x * Real.log x) + u_mertens x -
        ∑' p : Nat.Primes, if (p : ℕ) ≤ ⌊x⌋₊ then 0 else (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹) := by
  have hsum_rec : (∑ p ∈ Nat.primesLE ⌊x⌋₊, ((p : ℕ) : ℝ)⁻¹) =
      Chebyshev.theta x / (x * Real.log x) +
        ∫ t in (2 : ℝ)..x, Chebyshev.theta t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) := by
    have hf_deriv : ∀ t ∈ Ici (2 : ℝ),
        HasDerivAt (fun t : ℝ => (t * Real.log t)⁻¹) (-((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) t := by
      intro t ht
      have ht0 : 0 < t := by linarith [mem_Ici.mp ht]
      have hlt : 0 < Real.log t := Real.log_pos (by linarith [mem_Ici.mp ht])
      have hm := (hasDerivAt_id t).fun_mul (Real.hasDerivAt_log ht0.ne')
      have hinv := hm.fun_inv (mul_ne_zero ht0.ne' hlt.ne')
      exact hinv.congr_deriv (by simp [id_eq, mul_inv_cancel₀ ht0.ne', mul_pow]; ring)
    have hf'_cont : ContinuousOn (fun t : ℝ => -((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) (Ici (2 : ℝ)) := by
      refine ContinuousOn.neg ?_
      refine ((Real.continuousOn_log.mono fun t ht => (by linarith [mem_Ici.mp ht] : t ≠ 0)).add continuousOn_const).div ?_ ?_
      · exact (continuousOn_id.pow 2).mul ((Real.continuousOn_log.mono fun t ht => (by linarith [mem_Ici.mp ht] : t ≠ 0)).pow 2)
      · intro t ht; exact mul_ne_zero (pow_ne_zero 2 (by linarith [mem_Ici.mp ht]))
          (pow_ne_zero 2 (Real.log_pos (by linarith [mem_Ici.mp ht])).ne')
    have h := abel_sum_theta hf_deriv hf'_cont hx
    simp only [smul_eq_mul, mul_neg, intervalIntegral.integral_neg, sub_neg_eq_add] at h
    have hlhs : (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p * ((p : ℝ) * Real.log p)⁻¹) =
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, ((p : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
      have hlp : Real.log p ≠ 0 := (Real.log_pos (by linarith)).ne'
      rw [mul_inv, mul_comm ((p : ℝ))⁻¹, ← mul_assoc, mul_inv_cancel₀ hlp, one_mul]
    rw [hlhs] at h; rw [div_eq_mul_inv]
    exact h
  have hmain_int : (∫ t in (2 : ℝ)..x, t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) =
      (Real.log (Real.log x) - (Real.log x)⁻¹) - (Real.log (Real.log 2) - (Real.log 2)⁻¹) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => Real.log (Real.log t) - (Real.log t)⁻¹) (fun t ht => ?_) ?_
    · rw [uIcc_of_le hx] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have h1 : HasDerivAt (fun t : ℝ => Real.log (Real.log t)) ((Real.log t)⁻¹ * t⁻¹) t :=
        (Real.hasDerivAt_log hlt.ne').comp t (Real.hasDerivAt_log ht0.ne')
      have h2 : HasDerivAt (fun t : ℝ => (Real.log t)⁻¹) (-(t⁻¹ / Real.log t ^ 2)) t :=
        ((Real.hasDerivAt_log ht0.ne').fun_inv hlt.ne').congr_deriv (by ring)
      have hsub := h1.fun_sub h2
      exact hsub.congr_deriv (by field_simp [ht0.ne', hlt.ne']; ring)
    · refine (ContinuousOn.intervalIntegrable ?_)
      rw [uIcc_of_le hx]
      refine continuousOn_id.mul (((Real.continuousOn_log.mono fun t ht => (by linarith [ht.1] : t ≠ 0)).add continuousOn_const).div ?_ ?_)
      · exact (continuousOn_id.pow 2).mul ((Real.continuousOn_log.mono fun t ht => (by linarith [ht.1] : t ≠ 0)).pow 2)
      · intro t ht; exact mul_ne_zero (pow_ne_zero 2 (by linarith [ht.1]))
          (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
  have hE_full := mertens_integrableOn hC hH1 le_rfl
  have hE_split : (∫ t in (2 : ℝ)..x, E_theta t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) =
      (∫ t in Ioi (2 : ℝ), E_theta t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) + u_mertens x := by
    rw [u_mertens, intervalIntegral.integral_of_le hx]
    have hunion : Ioc (2 : ℝ) x ∪ Ioi x = Ioi (2 : ℝ) := Ioc_union_Ioi_eq_Ioi hx
    have hdisj : Disjoint (Ioc (2 : ℝ) x) (Ioi x) := Ioc_disjoint_Ioi_same
    have hadd := MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hE_full.mono_set Ioc_subset_Ioi_self) (hE_full.mono_set (Ioi_subset_Ioi hx))
    rw [hunion] at hadd
    linarith
  have htheta_split_int : (∫ t in (2 : ℝ)..x, Chebyshev.theta t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) =
      (∫ t in (2 : ℝ)..x, t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) +
        ∫ t in (2 : ℝ)..x, E_theta t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2)) := by
    have hM_ii : IntervalIntegrable (fun t : ℝ => t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) volume 2 x := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hx]
      refine continuousOn_id.mul (((Real.continuousOn_log.mono fun t ht => (by linarith [ht.1] : t ≠ 0)).add continuousOn_const).div ?_ ?_)
      · exact (continuousOn_id.pow 2).mul ((Real.continuousOn_log.mono fun t ht => (by linarith [ht.1] : t ≠ 0)).pow 2)
      · intro t ht; exact mul_ne_zero (pow_ne_zero 2 (by linarith [ht.1]))
          (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
    have hE_ii : IntervalIntegrable (fun t : ℝ => E_theta t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))) volume 2 x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr (hE_full.mono_set Ioc_subset_Ioi_self)
    rw [← intervalIntegral.integral_add hM_ii hE_ii]
    refine intervalIntegral.integral_congr fun t _ => ?_; dsimp [E_theta]; ring
  have htail_split : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹)) +
      (∑' p : Nat.Primes, if (p : ℕ) ≤ ⌊x⌋₊ then 0 else (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹)) =
      ∑' p : Nat.Primes, (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹) := by
    have hsum : Summable (fun p : Nat.Primes => -Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹) := by
      simpa [Real.rpow_neg_one] using summable_neg_log_one_sub_sub_inv (s := 1) le_rfl
    let S : Finset Nat.Primes := (Nat.primesLE ⌊x⌋₊).attach.map
      ⟨fun q : {a // a ∈ Nat.primesLE ⌊x⌋₊} => (⟨q.1, Nat.prime_of_mem_primesLE q.2⟩ : Nat.Primes),
        fun a b h => Subtype.ext (congrArg (fun p : Nat.Primes => (p : ℕ)) h)⟩
    have h1 : (∑ p ∈ Nat.primesLE ⌊x⌋₊, (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹)) =
        ∑ p ∈ S, (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹) := by
      rw [Finset.sum_map, ← Finset.sum_attach (Nat.primesLE ⌊x⌋₊)
        (fun p => -Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹)]
      exact Finset.sum_congr rfl fun q _ => rfl
    rw [h1]
    have hmemS : ∀ p : Nat.Primes, p ∈ S ↔ (p : ℕ) ≤ ⌊x⌋₊ := fun p => by
      simp only [S, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact (Nat.mem_primesLE.mp ha).1
      · intro hle; exact ⟨p.1, Nat.mem_primesLE.mpr ⟨hle, p.2⟩, rfl⟩
    have h2 : (∑' p : Nat.Primes, if (p : ℕ) ≤ ⌊x⌋₊ then 0 else (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹)) =
        ∑' p : Nat.Primes, if p ∈ S then 0 else (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹) :=
      tsum_congr fun p => by simp only [hmemS]
    have htsum_S : (∑ p ∈ S, (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹)) =
        ∑' p : Nat.Primes, if p ∈ S then (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹) else 0 := by
      rw [tsum_eq_sum (s := S) (fun p hp => if_neg hp)]
      exact Finset.sum_congr rfl fun p hp => (if_pos hp).symm
    rw [h2, htsum_S]
    have hs1 : Summable (fun p : Nat.Primes => if p ∈ S then (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹) else 0) :=
      summable_of_ne_finset_zero (s := S) fun p hp => by simp [hp]
    have hs2 : Summable (fun p : Nat.Primes => if p ∈ S then 0 else (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹)) := by
      refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> [exact le_rfl; exact neg_log_one_sub_sub_nonneg (by positivity) (by
        have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
        have : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
        linarith)]) (fun p => by split_ifs <;> [exact neg_log_one_sub_sub_nonneg (by positivity) (by
        have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
        have : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
        linarith); exact le_rfl]) hsum
    rw [← hs1.tsum_add hs2]
    refine tsum_congr fun p => by split_ifs <;> ring
  have hsum_log : (∑ p ∈ Nat.primesLE ⌊x⌋₊, -Real.log (1 - ((p : ℕ) : ℝ)⁻¹)) =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, ((p : ℕ) : ℝ)⁻¹) +
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ => by ring
  have hth_x : Chebyshev.theta x / (x * Real.log x) = (Real.log x)⁻¹ + E_theta x / (x * Real.log x) := by
    dsimp [E_theta]
    have hx0 : x ≠ 0 := by linarith
    have hlx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hx0, hlx]; ring
  have hconst := mertens_constant_eq_gamma hC hH1
  rw [hsum_log, hsum_rec, htheta_split_int, hmain_int, hE_split, hth_x]
  rw [one_div] at hconst
  linarith

/- ### Module 3: Witness integers `N_x = Chebyshev.lcmUpto ⌊x⌋₊` and one-sided bound on `u_mertens` -/

private lemma tsum_inv_sq_tail_le (M : ℕ) (hM : 1 ≤ M) :
    (∑' n : ℕ, if n ≤ M then (0 : ℝ) else ((n : ℝ) ^ 2)⁻¹) ≤ 1 / (M : ℝ) := by
  let T (k : ℕ) : ℝ := 1 / ((k + M : ℕ) : ℝ) - 1 / ((k + M + 1 : ℕ) : ℝ)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, T k = 1 / (M : ℝ) - 1 / ((N + M : ℕ) : ℝ) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]; dsimp [T]
      have : ((N + 1 + M : ℕ) : ℝ) = ((N + M + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [this]; ring
  have hT_nn : ∀ k : ℕ, 0 ≤ T k := fun k => by
    dsimp [T]; refine sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
  have hT : HasSum T (1 / (M : ℝ)) := by
    have htel : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, T k) atTop (𝓝 (1 / (M : ℝ))) := by
      simp_rw [hpart]
      have h0 : Tendsto (fun N : ℕ => 1 / ((N + M : ℕ) : ℝ)) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat (M - 1))
        refine this.congr fun N => ?_
        have hne : N + (M - 1) + 1 = N + M := by omega
        simp only [Function.comp_def]; rw [← hne]; push_cast; ring
      simpa using (tendsto_const_nhds (x := 1 / (M : ℝ))).sub h0
    refine (Summable.hasSum_iff_tendsto_nat ?_).mpr htel
    refine summable_of_sum_le hT_nn (c := 1 / (M : ℝ)) fun F => ?_
    obtain ⟨N, hFN⟩ := Finset.exists_nat_subset_range F
    refine (Finset.sum_le_sum_of_subset_of_nonneg hFN fun k _ _ => hT_nn k).trans ?_
    rw [hpart N]
    have : (0 : ℝ) ≤ 1 / ((N + M : ℕ) : ℝ) := by positivity
    linarith
  have hsum_all : Summable (fun n : ℕ => if n ≤ M then (0 : ℝ) else ((n : ℝ) ^ 2)⁻¹) := by
    have hsq : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).congr fun n => by rw [Real.rpow_two]
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
      hsq
    split_ifs <;> [exact inv_nonneg.mpr (sq_nonneg _); exact le_rfl]
  have hshift : (∑' n : ℕ, if n ≤ M then (0 : ℝ) else ((n : ℝ) ^ 2)⁻¹) =
      ∑' k : ℕ, (((k + M + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    rw [← hsum_all.sum_add_tsum_nat_add (M + 1)]
    have h0 : ∑ n ∈ Finset.range (M + 1), (if n ≤ M then (0 : ℝ) else ((n : ℝ) ^ 2)⁻¹) = 0 :=
      Finset.sum_eq_zero fun n hn => if_pos (by have := Finset.mem_range.mp hn; omega)
    rw [h0, zero_add]
    refine tsum_congr fun k => ?_
    rw [if_neg (by omega)]
    have : k + (M + 1) = k + M + 1 := by omega
    rw [this]
  rw [hshift, ← hT.tsum_eq]
  have hsum_k : Summable (fun k : ℕ => (((k + M + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have hsq : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).congr fun n => by rw [Real.rpow_two]
    have h := (summable_nat_add_iff (M + 1)).mpr hsq
    exact h.congr fun k => by
      have : k + (M + 1) = k + M + 1 := by omega
      rw [this]
  refine Summable.tsum_le_tsum (fun k => ?_) hsum_k hT.summable
  dsimp [T]
  set a : ℝ := ((k + M : ℕ) : ℝ)
  set b : ℝ := ((k + M + 1 : ℕ) : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : b = a + 1 := by dsimp [a, b]; push_cast; ring
  have hb0 : 0 < b := by linarith
  have hdiff : 1 / a - 1 / b = 1 / (a * b) := by rw [hb]; field_simp [ha.ne', hb0.ne']; ring
  rw [hdiff, one_div]
  exact inv_anti₀ (mul_pos ha hb0) (by nlinarith)

private lemma log_sigma_div_lcmUpto_ge {x : ℝ} (hx : 4 ≤ x) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, -Real.log (1 - ((p : ℕ) : ℝ)⁻¹)) - 6 / Real.sqrt x ≤
      Real.log ((ArithmeticFunction.sigma 1 (Nat.lcmUpto ⌊x⌋₊) : ℝ) / (Nat.lcmUpto ⌊x⌋₊ : ℝ)) := by
  set n : ℕ := ⌊x⌋₊
  set N : ℕ := Nat.lcmUpto n
  have hN0 : N ≠ 0 := Nat.lcmUpto_ne_zero n
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lcmUpto_pos n)
  have hsig_eq : (ArithmeticFunction.sigma 1 N : ℝ) / (N : ℝ) =
      ∏ p ∈ Nat.primesLE n, (1 - ((p : ℕ) : ℝ) ^ (-(p.log n + 1 : ℤ))) / (1 - ((p : ℕ) : ℝ)⁻¹) := by
    have hnum : (ArithmeticFunction.sigma 1 N : ℝ) = ∏ p ∈ Nat.primesLE n, ∑ k ∈ Finset.range (p.log n + 1), ((p : ℕ) : ℝ) ^ k := by
      have h := Nat.sum_divisors hN0
      rw [← sigma_one_apply] at h
      have hc := congrArg (Nat.cast (R := ℝ)) h
      rw [Nat.primeFactors_lcmUpto, Nat.cast_prod] at hc
      rw [hc]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.factorization_lcmUpto n (Nat.prime_of_mem_primesLE hp), Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => by push_cast; rfl
    have hden : (N : ℝ) = ∏ p ∈ Nat.primesLE n, ((p : ℕ) : ℝ) ^ (p.log n) := by
      have h := Nat.lcmUpto_eq_prod n
      have hc := congrArg (Nat.cast (R := ℝ)) h
      rw [Nat.cast_prod] at hc
      rw [hc]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.factorization_lcmUpto n (Nat.prime_of_mem_primesLE hp), Nat.cast_pow]
    rw [hnum, hden, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
    have hgeom : (∑ k ∈ Finset.range (p.log n + 1), ((p : ℕ) : ℝ) ^ k) * ((p : ℕ) - 1) =
        ((p : ℕ) : ℝ) ^ (p.log n + 1) - 1 := by
      simpa using geom_sum_mul ((p : ℕ) : ℝ) (p.log n + 1)
    have hp1 : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
    have hpa : ((p : ℕ) : ℝ) ^ (p.log n) ≠ 0 := pow_ne_zero _ hp0.ne'
    have h1p : 1 - ((p : ℕ) : ℝ)⁻¹ ≠ 0 := by
      have : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      linarith
    rw [show -((p.log n : ℤ) + 1) = -((p.log n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
    have hsum_val : (∑ k ∈ Finset.range (p.log n + 1), ((p : ℕ) : ℝ) ^ k) =
        (((p : ℕ) : ℝ) ^ (p.log n + 1) - 1) / ((p : ℕ) - 1) :=
      eq_div_iff hp1 |>.mpr hgeom
    rw [hsum_val, pow_succ]
    field_simp [hp0.ne', hp1, hpa, h1p]
  rw [hsig_eq, Real.log_prod]
  · have hterm : ∀ p ∈ Nat.primesLE n,
        Real.log ((1 - ((p : ℕ) : ℝ) ^ (-(p.log n + 1 : ℤ))) / (1 - ((p : ℕ) : ℝ)⁻¹)) =
          -Real.log (1 - ((p : ℕ) : ℝ)⁻¹) + Real.log (1 - ((p : ℕ) : ℝ) ^ (-(p.log n + 1 : ℤ))) := fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
      have h1 : 0 < 1 - ((p : ℕ) : ℝ)⁻¹ := by
        have : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
        linarith
      have h2 : 0 < 1 - ((p : ℕ) : ℝ) ^ (-(p.log n + 1 : ℤ)) := by
        rw [show -((p.log n : ℤ) + 1) = -((p.log n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
        have hge : (2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ (p.log n + 1) := by
          calc (2 : ℝ) ≤ (p : ℕ) := hp2
            _ = ((p : ℕ) : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ ((p : ℕ) : ℝ) ^ (p.log n + 1) := pow_le_pow_right₀ (by linarith) (by omega)
        have : (((p : ℕ) : ℝ) ^ (p.log n + 1))⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hge)
        linarith
      rw [Real.log_div h2.ne' h1.ne']; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    -- Bound ∑_{p ≤ n} -log (1 - p^{-(a_p + 1)}) ≤ 6 / √x
    have hloss : (∑ p ∈ Nat.primesLE n, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-(p.log n + 1 : ℤ)))) ≤ 6 / Real.sqrt x := by
      have h1 : (∑ p ∈ Nat.primesLE n, -Real.log (1 - ((p : ℕ) : ℝ) ^ (-(p.log n + 1 : ℤ)))) ≤
          ∑ p ∈ Nat.primesLE n, 2 * ((p : ℕ) : ℝ) ^ (-(p.log n + 1 : ℤ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
        have hle : ((p : ℕ) : ℝ) ^ (-(p.log n + 1 : ℤ)) ≤ 1 / 2 := by
          rw [show -((p.log n : ℤ) + 1) = -((p.log n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
          have hge : (2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ (p.log n + 1) := by
            calc (2 : ℝ) ≤ (p : ℕ) := hp2
              _ = ((p : ℕ) : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ ((p : ℕ) : ℝ) ^ (p.log n + 1) := pow_le_pow_right₀ (by linarith) (by omega)
          exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hge)
        exact neg_log_one_sub_le_two_mul (by positivity) hle
      refine h1.trans ?_
      rw [← Finset.mul_sum]
      set M : ℕ := ⌊Real.sqrt x⌋₊
      have hsqx : 2 ≤ Real.sqrt x := by
        have : (2 : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt (by linarith)]; linarith
        nlinarith [Real.sqrt_nonneg x]
      have hM2 : 2 ≤ M := Nat.le_floor hsqx
      have hM_le : (M : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
      have hM_ge : Real.sqrt x / 2 ≤ (M : ℝ) := by
        have hlt : Real.sqrt x < (M : ℝ) + 1 := Nat.lt_floor_add_one _
        have hM2r : (2 : ℝ) ≤ M := by exact_mod_cast hM2
        linarith
      have hsplit : (∑ p ∈ Nat.primesLE n, ((p : ℕ) : ℝ) ^ (-(p.log n + 1 : ℤ))) =
          (∑ p ∈ (Nat.primesLE n).filter (· ≤ M), ((p : ℕ) : ℝ) ^ (-(p.log n + 1 : ℤ))) +
            (∑ p ∈ (Nat.primesLE n).filter (fun p => ¬ p ≤ M), ((p : ℕ) : ℝ) ^ (-(p.log n + 1 : ℤ))) :=
        (Finset.sum_filter_add_sum_filter_not (Nat.primesLE n) (· ≤ M) _).symm
      rw [hsplit]
      have hsmall : (∑ p ∈ (Nat.primesLE n).filter (· ≤ M), ((p : ℕ) : ℝ) ^ (-(p.log n + 1 : ℤ))) ≤ 1 / Real.sqrt x := by
        have hterm_le : ∀ p ∈ (Nat.primesLE n).filter (· ≤ M), ((p : ℕ) : ℝ) ^ (-(p.log n + 1 : ℤ)) ≤ x⁻¹ := fun p hp => by
          have hp' := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
          have hgt : n < p ^ (p.log n + 1) := Nat.lt_pow_succ_log_self hp'.one_lt n
          have hx_lt : x < ((p ^ (p.log n + 1) : ℕ) : ℝ) := by
            have h1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
            have h2 : (n : ℝ) + 1 ≤ ((p ^ (p.log n + 1) : ℕ) : ℝ) := by exact_mod_cast hgt
            linarith
          rw [show -((p.log n : ℤ) + 1) = -((p.log n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
          exact inv_anti₀ (by linarith) (by simpa [Nat.cast_pow] using hx_lt.le)
        have hcard : ((Nat.primesLE n).filter (· ≤ M)).card ≤ M := by
          have hsub : (Nat.primesLE n).filter (· ≤ M) ⊆ Finset.Icc 1 M := fun p hp => by
            have h1 := Finset.mem_filter.mp hp
            exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE h1.1).one_le, h1.2⟩
          exact (Finset.card_le_card hsub).trans (by simp)
        calc (∑ p ∈ (Nat.primesLE n).filter (· ≤ M), ((p : ℕ) : ℝ) ^ (-(p.log n + 1 : ℤ)))
            ≤ ∑ _ ∈ (Nat.primesLE n).filter (· ≤ M), x⁻¹ := Finset.sum_le_sum hterm_le
          _ = (((Nat.primesLE n).filter (· ≤ M)).card : ℝ) * x⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (M : ℝ) * x⁻¹ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ ≤ Real.sqrt x * x⁻¹ := mul_le_mul_of_nonneg_right hM_le (by positivity)
          _ = 1 / Real.sqrt x := by
              have hne : Real.sqrt x ≠ 0 := by linarith
              field_simp [hne]; exact Real.sq_sqrt (by linarith)
      have hlarge : (∑ p ∈ (Nat.primesLE n).filter (fun p => ¬ p ≤ M), ((p : ℕ) : ℝ) ^ (-(p.log n + 1 : ℤ))) ≤
          2 / Real.sqrt x := by
        have hterm_le : ∀ p ∈ (Nat.primesLE n).filter (fun p => ¬ p ≤ M),
            ((p : ℕ) : ℝ) ^ (-(p.log n + 1 : ℤ)) ≤ if p ≤ M then (0 : ℝ) else ((p : ℝ) ^ 2)⁻¹ := fun p hp => by
          have h1 := Finset.mem_filter.mp hp
          rw [if_neg h1.2, show -((p.log n : ℤ) + 1) = -((p.log n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
          have hp_pr := Nat.prime_of_mem_primesLE h1.1
          have hpn : p ≤ n := (Nat.mem_primesLE.mp h1.1).1
          have hlog_ge : 1 ≤ p.log n := Nat.le_log_of_pow_le hp_pr.one_lt (by simpa using hpn)
          exact inv_anti₀ (pow_pos (Nat.cast_pos.mpr hp_pr.pos) 2)
            (pow_le_pow_right₀ (by exact_mod_cast hp_pr.one_le) (by omega))
        have hsum_all : Summable (fun k : ℕ => if k ≤ M then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹) := by
          have hsq : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) :=
            (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).congr fun k => by rw [Real.rpow_two]
          refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
            hsq
          split_ifs <;> [exact inv_nonneg.mpr (sq_nonneg _); exact le_rfl]
        calc (∑ p ∈ (Nat.primesLE n).filter (fun p => ¬ p ≤ M), ((p : ℕ) : ℝ) ^ (-(p.log n + 1 : ℤ)))
            ≤ ∑ p ∈ (Nat.primesLE n).filter (fun p => ¬ p ≤ M), if p ≤ M then (0 : ℝ) else ((p : ℝ) ^ 2)⁻¹ :=
              Finset.sum_le_sum hterm_le
          _ ≤ ∑' k : ℕ, if k ≤ M then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹ :=
              hsum_all.sum_le_tsum _ fun k _ => by split_ifs <;> positivity
          _ ≤ 1 / (M : ℝ) := tsum_inv_sq_tail_le M (by omega)
          _ ≤ 2 / Real.sqrt x := by
              rw [div_le_div_iff₀ (by positivity) (by linarith)]; linarith
      have h6 : 2 * (1 / Real.sqrt x + 2 / Real.sqrt x) = 6 / Real.sqrt x := by ring
      linarith
    rw [Finset.sum_neg_distrib] at hloss
    linarith
  · intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have h1 : 0 < 1 - ((p : ℕ) : ℝ)⁻¹ := by
      have : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      linarith
    have h2 : 0 < 1 - ((p : ℕ) : ℝ) ^ (-(p.log n + 1 : ℤ)) := by
      rw [show -((p.log n : ℤ) + 1) = -((p.log n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_neg, zpow_natCast]
      have hge : (2 : ℝ) ≤ ((p : ℕ) : ℝ) ^ (p.log n + 1) := by
        calc (2 : ℝ) ≤ (p : ℕ) := hp2
          _ = ((p : ℕ) : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ ((p : ℕ) : ℝ) ^ (p.log n + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      have : (((p : ℕ) : ℝ) ^ (p.log n + 1))⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hge)
      linarith
    exact (div_pos h2 h1).ne'

private lemma u_mertens_le_twelve_rpow {C : ℝ} (hC : 0 ≤ C)
    (hH1 : ∀ x ≥ (2 : ℝ), |E_theta x| ≤ C * x / Real.log x ^ 2)
    (hRobin : ∀ n > 5040, (ArithmeticFunction.sigma 1 n : ℝ) < Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n)) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧ ∀ x ≥ x₀, u_mertens x ≤ 12 * x ^ (-(1 / 2 : ℝ)) := by
  -- Choose x₀ large enough so that for all x ≥ x₀:
  -- (1) x ≥ 100 and log x ≥ 4
  -- (2) C / log x ^ 2 ≤ 1 / 4  (so |E(x)| / x ≤ 1 / 4)
  -- (3) 2 * log x / √x ≤ 1 / 4  (so (ψ(x) - θ(x)) / x ≤ 1 / 4)
  -- (4) lcmUpto ⌊x⌋₊ > 5040
  let x₀ : ℝ := max (max 20000 (Real.exp (2 * Real.sqrt C + 4))) (Real.exp 10)
  have hx0_ge : 16 ≤ x₀ := by
    have : (16 : ℝ) ≤ 20000 := by norm_num
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨x₀, hx0_ge, fun x hx => ?_⟩
  have hx10000 : 20000 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx_expC : Real.exp (2 * Real.sqrt C + 4) ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx_exp10 : Real.exp 10 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hlogx_ge10 : 10 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 10) hx_exp10
    rwa [Real.log_exp] at this
  have hlogx_geC : 2 * Real.sqrt C + 4 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hx_expC
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := by linarith
  set n : ℕ := ⌊x⌋₊
  set N : ℕ := Nat.lcmUpto n
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lcmUpto_pos n)
  have hlogN_eq : Real.log (N : ℝ) = Chebyshev.psi x := by
    rw [Chebyshev.psi_eq_psi_coe_floor x, Chebyshev.psi_eq_log_lcmUpto]
  have hE_bd : |E_theta x| ≤ x / 4 := by
    have h1 := hH1 x (by linarith)
    have hC_le : C / Real.log x ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (pow_pos hlogx_pos 2) (by norm_num)]
      have hsq : (2 * Real.sqrt C) ^ 2 = 4 * C := by
        rw [mul_pow, Real.sq_sqrt hC]; ring
      nlinarith [Real.sqrt_nonneg C]
    calc |E_theta x| ≤ C * x / Real.log x ^ 2 := h1
      _ = (C / Real.log x ^ 2) * x := by ring
      _ ≤ (1 / 4) * x := mul_le_mul_of_nonneg_right hC_le hx0.le
      _ = x / 4 := by ring
  have hpsi_diff_nn : 0 ≤ Chebyshev.psi x - Chebyshev.theta x :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi x)
  have hpsi_diff_le : Chebyshev.psi x - Chebyshev.theta x ≤ 2 * Real.sqrt x * Real.log x :=
    Chebyshev.psi_sub_theta_le (by linarith)
  have hlog_div_sqrt : Real.log x / Real.sqrt x ≤ 1 / 8 := by
    have hsqx_ge : 140 ≤ Real.sqrt x := by
      have : (140 : ℝ) ^ 2 ≤ (Real.sqrt x) ^ 2 := by rw [Real.sq_sqrt hx0.le]; linarith
      nlinarith [Real.sqrt_nonneg x]
    have h1 : Real.log (Real.sqrt x / 32) ≤ Real.sqrt x / 32 :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
      rw [Real.log_sqrt hx0.le]; ring
    have h3 : Real.log (Real.sqrt x) = Real.log (Real.sqrt x / 32) + Real.log 32 := by
      rw [← Real.log_mul (by linarith) (by norm_num)]; congr 1; ring
    have hlog32 : Real.log 32 ≤ 4 := by
      have : Real.log 32 = 5 * Real.log 2 := by
        rw [show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9; linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hpsi_diff_x : Chebyshev.psi x - Chebyshev.theta x ≤ x / 4 := by
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have h1 : 2 * Real.sqrt x * Real.log x ≤ (1 / 4) * x := by
      have := mul_le_mul_of_nonneg_left hlog_div_sqrt (by positivity : (0 : ℝ) ≤ 2 * x)
      have heq : 2 * x * (Real.log x / Real.sqrt x) = 2 * Real.sqrt x * Real.log x := by
        have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
        field_simp [hne]; rw [sq, hsq]
      linarith
    linarith
  have hN_gt : 5040 < N := by
    have hlog5040 : Real.log 5040 < 10 := by
      have hlt : (5040 : ℝ) < Real.exp 10 := by
        have he2 : (2 : ℝ) < Real.exp 1 := by
          have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
        have h10 : (2 : ℝ) ^ (10 : ℕ) < Real.exp 10 := by
          rw [show (10 : ℝ) = (10 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ he2 (by norm_num) (by norm_num)
        -- 2^10 = 1024; use 2.5 < e: 2.5^10 > 9536 > 5040
        have he25 : (5 / 2 : ℝ) < Real.exp 1 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
          norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
        have h25 : ((5 / 2 : ℝ)) ^ (10 : ℕ) < Real.exp 10 := by
          rw [show (10 : ℝ) = (10 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ he25 (by norm_num) (by norm_num)
        norm_num at h25; linarith
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt
    have hlogN_ge : 10 < Real.log (N : ℝ) := by
      rw [hlogN_eq]
      have hE_lo : -(x / 4) ≤ E_theta x := (abs_le.mp hE_bd).1
      dsimp [E_theta] at hE_lo
      linarith
    have hlt_r : (5040 : ℝ) < (N : ℝ) := (Real.log_lt_log_iff (by norm_num) hNpos).mp (hlog5040.trans hlogN_ge)
    exact_mod_cast hlt_r
  -- Apply Robin's inequality to N > 5040
  have hRob := hRobin N hN_gt
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    rw [hlogN_eq]; have hE_lo := (abs_le.mp hE_bd).1; dsimp [E_theta] at hE_lo; linarith
  have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  have hsig_pos : (0 : ℝ) < (ArithmeticFunction.sigma 1 N : ℝ) := by
    have : 1 ≤ ArithmeticFunction.sigma 1 N := by
      rw [sigma_one_apply]
      exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.one_mem_divisors.mpr (Nat.lcmUpto_ne_zero n))
    exact_mod_cast (by omega : 0 < ArithmeticFunction.sigma 1 N)
  have hRob_log : Real.log ((ArithmeticFunction.sigma 1 N : ℝ) / (N : ℝ)) <
      Real.eulerMascheroniConstant + Real.log (Real.log (Real.log (N : ℝ))) := by
    have hdiv : (ArithmeticFunction.sigma 1 N : ℝ) / (N : ℝ) < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log (N : ℝ)) := by
      rw [div_lt_iff₀ hNpos]; linarith
    have hlog := Real.log_lt_log (div_pos hsig_pos hNpos) hdiv
    rw [Real.log_mul (Real.exp_pos _).ne' hllN_pos.ne', Real.log_exp] at hlog
    exact hlog
  -- Upper bound log log log N via concavity twice
  have hlllN_le : Real.log (Real.log (Real.log (N : ℝ))) ≤
      Real.log (Real.log x) + E_theta x / (x * Real.log x) + 2 * x ^ (-(1 / 2 : ℝ)) := by
    set δ : ℝ := (E_theta x + (Chebyshev.psi x - Chebyshev.theta x)) / x
    have hδ_abs : |δ| ≤ 1 / 2 := by
      dsimp [δ]; rw [abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
      calc |E_theta x + (Chebyshev.psi x - Chebyshev.theta x)|
          ≤ |E_theta x| + |Chebyshev.psi x - Chebyshev.theta x| := abs_add_le _ _
        _ = |E_theta x| + (Chebyshev.psi x - Chebyshev.theta x) := by rw [abs_of_nonneg hpsi_diff_nn]
        _ ≤ x / 4 + x / 4 := add_le_add hE_bd hpsi_diff_x
        _ = 1 / 2 * x := by ring
    have h1δ_pos : 0 < 1 + δ := by linarith [(abs_le.mp hδ_abs).1]
    have hlogN_fac : Real.log (N : ℝ) = x * (1 + δ) := by
      rw [hlogN_eq]; dsimp [δ, E_theta]; field_simp [hx0.ne']; ring
    have hllN_le : Real.log (Real.log (N : ℝ)) ≤ Real.log x * (1 + δ / Real.log x) := by
      rw [hlogN_fac, Real.log_mul hx0.ne' h1δ_pos.ne']
      have h1 : Real.log (1 + δ) ≤ δ := by linarith [Real.log_le_sub_one_of_pos h1δ_pos]
      have h2 : Real.log x * (1 + δ / Real.log x) = Real.log x + δ := by field_simp [hlogx_pos.ne']
      linarith
    have h1δl_pos : 0 < 1 + δ / Real.log x := by
      have hlo : -(1 / 2) ≤ δ := (abs_le.mp hδ_abs).1
      have : -(1 / 2) / Real.log x ≤ δ / Real.log x := div_le_div_of_nonneg_right hlo hlogx_pos.le
      have : -(1 / 2) ≤ -(1 / 2) / Real.log x := by
        rw [le_div_iff₀ hlogx_pos]; nlinarith
      linarith
    have h3 : Real.log (Real.log (Real.log (N : ℝ))) ≤
        Real.log (Real.log x) + δ / Real.log x := by
      calc Real.log (Real.log (Real.log (N : ℝ)))
          ≤ Real.log (Real.log x * (1 + δ / Real.log x)) := Real.log_le_log hllN_pos hllN_le
        _ = Real.log (Real.log x) + Real.log (1 + δ / Real.log x) :=
            Real.log_mul hlogx_pos.ne' h1δl_pos.ne'
        _ ≤ Real.log (Real.log x) + δ / Real.log x := by
            linarith [Real.log_le_sub_one_of_pos h1δl_pos]
    have hδl : δ / Real.log x ≤ E_theta x / (x * Real.log x) + 2 * x ^ (-(1 / 2 : ℝ)) := by
      dsimp [δ]
      rw [div_div, add_div]
      gcongr
      have h1 : (Chebyshev.psi x - Chebyshev.theta x) / (x * Real.log x) ≤
          (2 * Real.sqrt x * Real.log x) / (x * Real.log x) :=
        div_le_div_of_nonneg_right hpsi_diff_le (by positivity)
      refine h1.trans_eq ?_
      rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
      field_simp [hne, hlogx_pos.ne', hx0.ne']; rw [sq, hsq]
    linarith
  -- Lower bound log (σ(N)/N) using log_sigma_div_lcmUpto_ge and mertens_third_exact
  have htail_le : (∑' p : Nat.Primes, if (p : ℕ) ≤ n then 0 else (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹)) ≤
      4 / Real.sqrt x := by
    have hsum_tail : Summable (fun p : Nat.Primes => if (p : ℕ) ≤ n then (0 : ℝ) else (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹)) := by
      have hfull : Summable (fun p : Nat.Primes => -Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹) := by
        simpa [Real.rpow_neg_one] using summable_neg_log_one_sub_sub_inv (s := 1) le_rfl
      refine Summable.of_nonneg_of_le (fun p => by
        split_ifs
        · exact le_rfl
        · have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
          have : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
          exact neg_log_one_sub_sub_nonneg (by positivity) (by linarith))
        (fun p => by
          split_ifs
          · have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
            have : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
            exact neg_log_one_sub_sub_nonneg (by positivity) (by linarith)
          · exact le_rfl) hfull
    have hsum_nat : Summable (fun k : ℕ => if k ≤ n then (0 : ℝ) else 2 * ((k : ℝ) ^ 2)⁻¹) := by
      have hsq : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) :=
        (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).congr fun k => by rw [Real.rpow_two]
      refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
        (hsq.mul_left 2)
      split_ifs <;> [positivity; exact le_rfl]
    have hcomp : Summable (fun p : Nat.Primes => if (p : ℕ) ≤ n then (0 : ℝ) else 2 * (((p : ℕ) : ℝ) ^ 2)⁻¹) :=
      hsum_nat.comp_injective Subtype.val_injective
    have hle1 : (∑' p : Nat.Primes, if (p : ℕ) ≤ n then (0 : ℝ) else (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹)) ≤
        ∑' p : Nat.Primes, if (p : ℕ) ≤ n then (0 : ℝ) else 2 * (((p : ℕ) : ℝ) ^ 2)⁻¹ := by
      refine Summable.tsum_le_tsum (fun p => ?_) hsum_tail hcomp
      split_ifs
      · exact le_rfl
      · have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
        have hinv_le : ((p : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
        simpa [inv_pow] using neg_log_one_sub_sub_le_two_sq (by positivity) hinv_le
    have hle2 : (∑' p : Nat.Primes, if (p : ℕ) ≤ n then (0 : ℝ) else 2 * (((p : ℕ) : ℝ) ^ 2)⁻¹) ≤
        ∑' k : ℕ, if k ≤ n then (0 : ℝ) else 2 * ((k : ℝ) ^ 2)⁻¹ := by
      have h1 : (∑' p : Nat.Primes, if (p : ℕ) ≤ n then (0 : ℝ) else 2 * (((p : ℕ) : ℝ) ^ 2)⁻¹) =
          ∑' k : ℕ, if k.Prime then (if k ≤ n then (0 : ℝ) else 2 * ((k : ℝ) ^ 2)⁻¹) else 0 := by
        rw [← tsum_subtype_eq_of_support_subset (s := {k : ℕ | k.Prime}) (fun k hk => by
          contrapose! hk; simp [show ¬ k.Prime from hk])]
        exact tsum_congr fun p => by simp [p.2]
      rw [h1]
      refine Summable.tsum_le_tsum (fun k => by split_ifs <;> first | exact le_rfl | positivity) ?_ hsum_nat
      refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> first | exact le_rfl | positivity) hsum_nat
    have hle3 : (∑' k : ℕ, if k ≤ n then (0 : ℝ) else 2 * ((k : ℝ) ^ 2)⁻¹) ≤ 2 / (n : ℝ) := by
      have heq : (fun k : ℕ => if k ≤ n then (0 : ℝ) else 2 * ((k : ℝ) ^ 2)⁻¹) =
          fun k : ℕ => 2 * (if k ≤ n then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹) := by
        ext k; split_ifs <;> ring
      rw [heq, tsum_mul_left]
      have hn1 : 1 ≤ n := Nat.le_floor (by norm_num; linarith)
      have h := tsum_inv_sq_tail_le n hn1
      have h2n : 2 * (1 / (n : ℝ)) = 2 / (n : ℝ) := by ring
      linarith
    have hle4 : 2 / (n : ℝ) ≤ 4 / Real.sqrt x := by
      have hn_ge : x / 2 ≤ (n : ℝ) := by
        have hlt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
        linarith
      have hsq_le : Real.sqrt x ≤ x := by
        have : Real.sqrt x ≤ Real.sqrt (x * x) := Real.sqrt_le_sqrt (by nlinarith)
        rwa [Real.sqrt_mul_self hx0.le] at this
      have hn_pos : (0 : ℝ) < n := by linarith
      rw [div_le_div_iff₀ hn_pos (Real.sqrt_pos.mpr hx0)]
      nlinarith
    exact (hle1.trans hle2).trans (hle3.trans hle4)
  have hmert := mertens_third_exact hC hH1 (by linarith : 2 ≤ x)
  have hsig_ge := log_sigma_div_lcmUpto_ge (by linarith : 4 ≤ x)
  have h12 : 12 * x ^ (-(1 / 2 : ℝ)) = 12 / Real.sqrt x := by
    rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have h2r : 2 * x ^ (-(1 / 2 : ℝ)) = 2 / Real.sqrt x := by
    rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  change (∑ p ∈ Nat.primesLE n, -Real.log (1 - ((p : ℕ) : ℝ)⁻¹)) - 6 / Real.sqrt x ≤
    Real.log ((ArithmeticFunction.sigma 1 N : ℝ) / (N : ℝ)) at hsig_ge
  change (∑ p ∈ Nat.primesLE n, -Real.log (1 - ((p : ℕ) : ℝ)⁻¹)) =
    Real.eulerMascheroniConstant + Real.log (Real.log x) + E_theta x / (x * Real.log x) + u_mertens x -
      ∑' p : Nat.Primes, if (p : ℕ) ≤ n then 0 else (-Real.log (1 - ((p : ℕ) : ℝ)⁻¹) - ((p : ℕ) : ℝ)⁻¹) at hmert
  have hsum_12 : 6 / Real.sqrt x + 4 / Real.sqrt x + 2 / Real.sqrt x = 12 / Real.sqrt x := by ring
  rw [h12]; rw [h2r] at hlllN_le
  linarith [hRob_log, hlllN_le, htail_le, hmert, hsig_ge, hsum_12]

/- ### Module 4: Euler-Maclaurin for `Z₁`, holomorphic antiderivatives on rectangles,
    Mellin identities, and continuation across `(1/2, ∞)` -/

private lemma norm_cpow_nat_neg {t : ℝ} (ht : 0 < t) (s : ℂ) :
    ‖(t : ℂ) ^ s‖ = t ^ s.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos ht s

private lemma mul_rpow_sub_one {t a : ℝ} (ht : 0 < t) : t * t ^ (a - 1) = t ^ a := by
  rw [Real.rpow_sub ht, Real.rpow_one]; field_simp [ht.ne']

private lemma cpow_mul_sub_one {t : ℝ} (ht : 0 < t) (a : ℂ) : (t : ℂ) * (t : ℂ) ^ (a - 1) = (t : ℂ) ^ a := by
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [Complex.cpow_sub _ _ ht0, Complex.cpow_one]; field_simp [ht0]

private lemma hasDerivAt_ofReal_cpow_const {t : ℝ} (ht : 0 < t) (c : ℂ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ c) (c * (t : ℂ) ^ (c - 1)) t := by
  have h : HasDerivAt (fun z : ℂ => z ^ c) (c * (t : ℂ) ^ (c - 1) * 1) (t : ℂ) :=
    (hasDerivAt_id (t : ℂ)).cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [ht])))
  simpa using h.comp_ofReal

private lemma hasDerivAt_const_cpow_of_pos {t : ℝ} (ht : 0 < t) (s : ℂ) :
    HasDerivAt (fun w : ℂ => (t : ℂ) ^ w) ((t : ℂ) ^ s * Complex.log t) s := by
  simpa using (hasDerivAt_id s).const_cpow (Or.inl (by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0))

private lemma continuousOn_complex_log_ofReal {S : Set ℝ} (hS : ∀ t ∈ S, 0 < t) :
    ContinuousOn (fun t : ℝ => Complex.log (t : ℂ)) S := by
  have heq : EqOn (fun t : ℝ => Complex.log (t : ℂ)) (fun t : ℝ => (Real.log t : ℂ)) S :=
    fun t ht => (Complex.ofReal_log (hS t ht).le).symm
  exact (Complex.continuous_ofReal.continuousOn.comp
    (Real.continuousOn_log.mono fun t ht => (hS t ht).ne') (mapsTo_univ _ _)).congr heq

private lemma uIcc_subset_Ioo_of_mem {a b x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
    uIcc x y ⊆ Ioo a b := fun _ ht =>
  ⟨lt_of_lt_of_le (lt_min hx.1 hy.1) ht.1, lt_of_le_of_lt ht.2 (max_lt hx.2 hy.2)⟩

private lemma measurable_floor_cast : Measurable (fun t : ℝ => (⌊t⌋₊ : ℝ)) :=
  measurable_from_top.comp (Nat.measurable_floor (R := ℝ))

private lemma convex_reProdIm_Ioo (a b c d : ℝ) : Convex ℝ (Ioo a b ×ℂ Ioo c d) := by
  intro x hx y hy u v hu hv huv
  refine ⟨?_, ?_⟩
  · simpa [Complex.add_re, Complex.real_smul] using convex_Ioo a b hx.1 hy.1 hu hv huv
  · simpa [Complex.add_im, Complex.real_smul] using convex_Ioo c d hx.2 hy.2 hu hv huv

private lemma integrableOn_log_pow_mul_rpow {a : ℝ} (ha : 1 ≤ a) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    IntegrableOn (fun t : ℝ => (Real.log t) ^ n * t ^ (-σ - 1)) (Ioi a) := by
  have ha0 : 0 < a := by linarith
  have hcont : ContinuousOn (fun t : ℝ => (Real.log t) ^ n * t ^ (-σ - 1)) (Ioi a) :=
    ((Real.continuousOn_log.mono fun t ht => (by linarith [mem_Ioi.mp ht] : t ≠ 0)).pow n).mul
      (continuousOn_id.rpow_const fun t ht => Or.inl (by dsimp; linarith [mem_Ioi.mp ht]))
  have hlim := isLittleO_log_rpow_rpow_atTop n (show (0 : ℝ) < σ / 2 by linarith)
  have hbd : ∀ᶠ t : ℝ in atTop, ‖(Real.log t) ^ n‖ ≤ 1 * ‖t ^ (σ / 2)‖ := by
    simpa [Real.rpow_natCast] using hlim.bound (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hbd
  let M : ℝ := max (a + 1) (max R 2)
  have haM : a < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hRM : R ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h1 : IntegrableOn (fun t : ℝ => (Real.log t) ^ n * t ^ (-σ - 1)) (Ioc a M) := by
    have hcc : ContinuousOn (fun t : ℝ => (Real.log t) ^ n * t ^ (-σ - 1)) (Icc a M) :=
      ((Real.continuousOn_log.mono fun t ht => (by linarith [ht.1] : t ≠ 0)).pow n).mul
        (continuousOn_id.rpow_const fun t ht => Or.inl (by dsimp; linarith [ht.1]))
    exact hcc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun t : ℝ => (Real.log t) ^ n * t ^ (-σ - 1)) (Ioi M) := by
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-(σ / 2) - 1)) (Ioi M) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)
    refine hdom.mono' ((hcont.mono (Ioi_subset_Ioi haM.le)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have htM : M < t := mem_Ioi.mp ht
    have ht0 : 0 < t := by linarith
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
    have hle := hR t (hRM.trans htM.le)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog_nn n),
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)] at hle
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hlog_nn n),
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    calc (Real.log t) ^ n * t ^ (-σ - 1)
        ≤ t ^ (σ / 2) * t ^ (-σ - 1) := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg ht0.le _)
      _ = t ^ (-(σ / 2) - 1) := by rw [← Real.rpow_add ht0]; congr 1; ring
  rw [← Ioc_union_Ioi_eq_Ioi haM.le]
  exact h1.union h2

private noncomputable def Z₁ (s : ℂ) : ℂ :=
  s - s * (s - 1) * ∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)

private lemma frac_part_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ t - (⌊t⌋₊ : ℝ) :=
  sub_nonneg.mpr (Nat.floor_le ht)

private lemma frac_part_lt_one (t : ℝ) : t - (⌊t⌋₊ : ℝ) < 1 := by
  linarith [Nat.lt_floor_add_one t]

private lemma Z₁_differentiableOn : DifferentiableOn ℂ Z₁ {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀_pos : 0 < s₀.re := hs₀
  let δ : ℝ := s₀.re / 2
  have hδ : 0 < δ := by positivity
  have hball : Metric.ball s₀ δ ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hδ
  have hmeas_frac : Measurable (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_id.sub measurable_floor_cast)
  have hint_fn : ∀ s ∈ Metric.ball s₀ δ,
      IntegrableOn (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
    intro s hs
    have hsre : δ < s.re := by
      have hdist : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
      have hδ_eq : δ = s₀.re / 2 := rfl
      linarith [(abs_lt.mp (hre.trans_lt hdist)).1, hδ_eq]
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-δ - 1)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hcont_pow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
      (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
        Or.inl (by simp; linarith [mem_Ioi.mp ht]))
    refine hdom.mono' (hmeas_frac.aemeasurable.aestronglyMeasurable.mul
      (hcont_pow.aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht1 : 1 < t := mem_Ioi.mp ht
    have ht0 : 0 < t := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (frac_part_nonneg t ht0.le),
      norm_cpow_nat_neg ht0]
    have hre_eq : (-s - 1 : ℂ).re = -s.re - 1 := by simp
    rw [hre_eq]
    calc (t - (⌊t⌋₊ : ℝ)) * t ^ (-s.re - 1)
        ≤ 1 * t ^ (-s.re - 1) := mul_le_mul_of_nonneg_right (frac_part_lt_one t).le (Real.rpow_nonneg ht0.le _)
      _ = t ^ (-s.re - 1) := one_mul _
      _ ≤ t ^ (-δ - 1) := Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
  have hderiv_int : HasDerivAt
      (fun s : ℂ => ∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
      (∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (-(Complex.log t) * (t : ℂ) ^ (-s₀ - 1))) s₀ := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (s : ℂ) (t : ℝ) => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
      (F' := fun (s : ℂ) (t : ℝ) => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (-(Complex.log t) * (t : ℂ) ^ (-s - 1)))
      (bound := fun t : ℝ => (Real.log t) ^ 1 * t ^ (-δ - 1))
      hball
      (by filter_upwards [hball] with s hs; exact (hint_fn s hs).aestronglyMeasurable)
      (hint_fn s₀ (Metric.mem_ball_self hδ))
      (by
        have hcont : ContinuousOn (fun t : ℝ => -(Complex.log t) * (t : ℂ) ^ (-s₀ - 1)) (Ioi (1 : ℝ)) := by
          refine (continuousOn_complex_log_ofReal fun t ht => by linarith [mem_Ioi.mp ht]).neg.mul ?_
          exact Complex.continuous_ofReal.continuousOn.cpow_const fun t ht => Or.inl (by simp; linarith [mem_Ioi.mp ht])
        exact hmeas_frac.aemeasurable.aestronglyMeasurable.mul (hcont.aestronglyMeasurable measurableSet_Ioi))
      (by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht s hs
        have ht1 : 1 < t := mem_Ioi.mp ht
        have ht0 : 0 < t := by linarith
        have hsre : δ < s.re := by
          have hdist : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
          have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
            simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
          have hδ_eq : δ = s₀.re / 2 := rfl
          linarith [(abs_lt.mp (hre.trans_lt hdist)).1, hδ_eq]
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (frac_part_nonneg t ht0.le), ← Complex.ofReal_log ht0.le,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1.le),
          norm_cpow_nat_neg ht0, pow_one]
        have hre_eq : (-s - 1 : ℂ).re = -s.re - 1 := by simp
        rw [hre_eq]
        calc (t - (⌊t⌋₊ : ℝ)) * (Real.log t * t ^ (-s.re - 1))
            ≤ 1 * (Real.log t * t ^ (-s.re - 1)) :=
              mul_le_mul_of_nonneg_right (frac_part_lt_one t).le (mul_nonneg (Real.log_nonneg ht1.le) (Real.rpow_nonneg ht0.le _))
          _ = Real.log t * t ^ (-s.re - 1) := one_mul _
          _ ≤ Real.log t * t ^ (-δ - 1) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)) (Real.log_nonneg ht1.le))
      (integrableOn_log_pow_mul_rpow le_rfl hδ 1)
      (by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht s _
        have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
        have hpow : HasDerivAt (fun s : ℂ => (t : ℂ) ^ (-s - 1)) (-(Complex.log t) * (t : ℂ) ^ (-s - 1)) s := by
          have h1 : HasDerivAt (fun s : ℂ => -s - 1) (-1 : ℂ) s := (hasDerivAt_id s).neg.sub_const 1
          have h2 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ w) ((t : ℂ) ^ (-s - 1) * Complex.log t) (-s - 1) :=
            hasDerivAt_const_cpow_of_pos ht0 _
          have hc := h2.comp s h1
          exact hc.congr_deriv (by ring)
        exact hpow.const_mul _)
    exact h.2
  have hdiff : DifferentiableAt ℂ Z₁ s₀ := by
    unfold Z₁
    exact differentiableAt_id.sub
      ((differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))).mul hderiv_int.differentiableAt)
  exact hdiff.differentiableWithinAt

private lemma Z₁_eq_mul_riemannZeta_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    Z₁ s = (s - 1) * riemannZeta s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hs1 : s - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hint_t : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-s.re)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi (1 : ℝ)) :=
      Complex.continuous_ofReal.continuousOn.cpow_const fun t ht => Or.inl (by simp; linarith [mem_Ioi.mp ht])
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [norm_cpow_nat_neg (by linarith [mem_Ioi.mp ht])]; simp
  have hint_frac : IntegrableOn (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hmeas : Measurable (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (measurable_id.sub measurable_floor_cast)
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
      Complex.continuous_ofReal.continuousOn.cpow_const fun t ht => Or.inl (by simp; linarith [mem_Ioi.mp ht])
    refine hdom.mono' (hmeas.aemeasurable.aestronglyMeasurable.mul (hcont.aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (frac_part_nonneg t ht0.le),
      norm_cpow_nat_neg ht0]
    have hre : (-s - 1 : ℂ).re = -s.re - 1 := by simp
    rw [hre]
    calc (t - (⌊t⌋₊ : ℝ)) * t ^ (-s.re - 1)
        ≤ 1 * t ^ (-s.re - 1) := mul_le_mul_of_nonneg_right (frac_part_lt_one t).le (Real.rpow_nonneg ht0.le _)
      _ = t ^ (-s.re - 1) := one_mul _
  have hstep_pow : ∀ (a b : ℝ), 1 ≤ a → a ≤ b →
      ∫ t in a..b, (t : ℂ) ^ (-s - 1) = ((a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)) / s := by
    intro a b ha hab
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -((t : ℂ) ^ (-s) / s)) (f' := fun t : ℝ => (t : ℂ) ^ (-s - 1)) (a := a) (b := b)
      (fun t ht => by
        rw [uIcc_of_le hab] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t :=
          hasDerivAt_ofReal_cpow_const ht0 (-s)
        have h2 := (h1.div_const s).fun_neg
        exact h2.congr_deriv (by field_simp [hs0]))
      (by
        have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Icc a b) :=
          Complex.continuous_ofReal.continuousOn.cpow_const fun t ht => Or.inl (by simp; linarith [ht.1])
        rw [← uIcc_of_le hab] at hc
        exact hc.intervalIntegrable)
    rw [h]; ring
  have hstep_t : ∀ (N : ℕ), 1 ≤ N →
      ∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) ^ (-s) = (1 - (N : ℂ) ^ (1 - s)) / (s - 1) := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (t : ℂ) ^ (1 - s) / (1 - s)) (f' := fun t : ℝ => (t : ℂ) ^ (-s)) (a := 1) (b := (N : ℝ))
      (fun t ht => by
        rw [uIcc_of_le hN1] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s)) ((1 - s) * (t : ℂ) ^ (1 - s - 1)) t :=
          hasDerivAt_ofReal_cpow_const ht0 (1 - s)
        have h1s : (1 : ℂ) - s ≠ 0 := by intro h; exact hs1 (by linear_combination -h)
        have h2 := h1.div_const (1 - s)
        exact h2.congr_deriv (by
          have : (1 : ℂ) - s - 1 = -s := by ring
          rw [this, mul_div_cancel_left₀ _ h1s]))
      (by
        have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Icc 1 (N : ℝ)) :=
          Complex.continuous_ofReal.continuousOn.cpow_const fun t ht => Or.inl (by simp; linarith [ht.1])
        rw [← uIcc_of_le hN1] at hc
        exact hc.intervalIntegrable)
    rw [h, Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_natCast]
    have h1s : (1 : ℂ) - s ≠ 0 := by intro h; exact hs1 (by linear_combination -h)
    field_simp [hs1, h1s]; ring
  have hfloor_int : ∀ N : ℕ, 1 ≤ N →
      ∫ t in (1 : ℝ)..(N : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) =
        ((∑ k ∈ Finset.Ico 1 N, (k : ℂ) ^ (-s)) - ((N - 1 : ℕ) : ℂ) * (N : ℂ) ^ (-s)) / s := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hint_fl : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
          IntervalIntegrable (fun t : ℝ => ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) volume a b := by
        intro a b ha hab
        have hmeas : AEStronglyMeasurable (fun t : ℝ => ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
            (volume.restrict (uIoc a b)) :=
          (Complex.continuous_ofReal.measurable.comp measurable_floor_cast).aemeasurable.aestronglyMeasurable.mul
            ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
              Or.inl (by rw [uIoc_of_le hab] at ht; simp; linarith [ht.1])).aestronglyMeasurable measurableSet_uIoc)
        refine (intervalIntegrable_const (c := (b : ℝ))).mono_fun' hmeas ?_
        filter_upwards [self_mem_ae_restrict measurableSet_uIoc] with t ht
        rw [uIoc_of_le hab] at ht
        have ht1 : 1 < t := by linarith [ht.1]
        have ht0 : 0 < t := by linarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
          norm_cpow_nat_neg ht0]
        have hre : (-s - 1 : ℂ).re = -s.re - 1 := by simp
        rw [hre]
        have hpow_le : t ^ (-s.re - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
        have hfl_le : (⌊t⌋₊ : ℝ) ≤ b := (Nat.floor_le ht0.le).trans ht.2
        calc (⌊t⌋₊ : ℝ) * t ^ (-s.re - 1) ≤ b * 1 := mul_le_mul hfl_le hpow_le (Real.rpow_nonneg ht0.le _) (by linarith)
          _ = b := mul_one _
      have hsplit : (∫ t in (1 : ℝ)..((k + 1 : ℕ) : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) =
          (∫ t in (1 : ℝ)..(k : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) +
            ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) :=
        (intervalIntegral.integral_add_adjacent_intervals (hint_fl 1 k le_rfl hk1)
          (hint_fl k (k + 1 : ℕ) hk1 (by push_cast; linarith))).symm
      have hpiece : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) =
          (k : ℂ) * (((k : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)) / s) := by
        have hcongr : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) =
            ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (k : ℂ) * (t : ℂ) ^ (-s - 1) := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne : ({((k + 1 : ℕ) : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
            rw [mem_ae_iff, compl_compl]; exact measure_singleton _
          filter_upwards [hne] with t ht hmem
          rw [uIoc_of_le (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ))] at hmem
          have ht_lt : t < (k : ℝ) + 1 := by
            have := lt_of_le_of_ne hmem.2 ht; push_cast at this; exact this
          have hfl : ⌊t⌋₊ = k := Nat.floor_eq_iff (by linarith [hmem.1]) |>.mpr ⟨hmem.1.le, ht_lt⟩
          rw [hfl, Complex.ofReal_natCast]
        rw [hcongr, intervalIntegral.integral_const_mul, hstep_pow k (k + 1 : ℕ) hk1 (by push_cast; linarith)]
        simp [Complex.ofReal_natCast]
      rw [hsplit, ih, hpiece, Finset.sum_Ico_succ_top hk]
      have hsub1 : ((k + 1 - 1 : ℕ) : ℂ) = (k : ℂ) := by simp
      have hsub2 : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by
        have : k - 1 + 1 = k := Nat.sub_add_cancel hk
        exact_mod_cast this
      rw [hsub1]
      field_simp [hs0]
      linear_combination -(k : ℂ) ^ (-s) * hsub2
  -- Combine for each N ≥ 1 and take N → ∞
  have hN_eq : ∀ N : ℕ, 1 ≤ N →
      ∫ t in (1 : ℝ)..(N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) =
        (1 - (N : ℂ) ^ (1 - s)) / (s - 1) -
          ((∑ k ∈ Finset.Ico 1 N, (k : ℂ) ^ (-s)) - ((N - 1 : ℕ) : ℂ) * (N : ℂ) ^ (-s)) / s := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-s)) volume 1 (N : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hN1).mpr (hint_t.mono_set Ioc_subset_Ioi_self)
    have h2 : IntervalIntegrable (fun t : ℝ => ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) volume 1 (N : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hN1).mpr (hint_frac.mono_set Ioc_subset_Ioi_self)
    have h3 : IntervalIntegrable (fun t : ℝ => ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) volume 1 (N : ℝ) := by
      have heq : (fun t : ℝ => ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) =
          fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1) - ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
        ext t; push_cast; ring
      rw [heq]
      refine (h1.congr ?_).sub h2
      intro t ht
      rw [uIoc_of_le hN1] at ht
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (by linarith [ht.1] : t ≠ 0)
      have hpow : (t : ℂ) * (t : ℂ) ^ (-s - 1) = (t : ℂ) ^ (-s) := cpow_mul_sub_one (by linarith [ht.1]) (-s)
      exact hpow.symm
    have hcongr : ∫ t in (1 : ℝ)..(N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) =
        (∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) ^ (-s)) -
          ∫ t in (1 : ℝ)..(N : ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
      rw [← intervalIntegral.integral_sub h1 h3]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hN1] at ht
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (by linarith [ht.1] : t ≠ 0)
      have hpow : (t : ℂ) * (t : ℂ) ^ (-s - 1) = (t : ℂ) ^ (-s) := cpow_mul_sub_one (by linarith [ht.1]) (-s)
      push_cast; rw [sub_mul, hpow]
    rw [hcongr, hstep_t N hN, hfloor_int N hN]
  have hlim_L : Tendsto (fun N : ℕ => ∫ t in (1 : ℝ)..(N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 hint_frac tendsto_natCast_atTop_atTop
  have hlim_pow : Tendsto (fun N : ℕ => (N : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - s.re)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp tendsto_natCast_atTop_atTop).congr
        fun N => by simp only [Function.comp_def, neg_sub]
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [← Complex.ofReal_natCast, norm_cpow_nat_neg hN0]; simp
  have hlim_bdry : Tendsto (fun N : ℕ => ((N - 1 : ℕ) : ℂ) * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - s.re)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp tendsto_natCast_atTop_atTop).congr
        fun N => by simp only [Function.comp_def, neg_sub]
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [norm_mul, Complex.norm_natCast, ← Complex.ofReal_natCast, norm_cpow_nat_neg hN0, Complex.neg_re]
    have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    calc ((N - 1 : ℕ) : ℝ) * (N : ℝ) ^ (-s.re)
        ≤ (N : ℝ) * (N : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hN0.le _)
      _ = (N : ℝ) ^ (1 - s.re) := by
          have := mul_rpow_sub_one (a := 1 - s.re) hN0
          simpa [show (1 - s.re) - 1 = -s.re by ring] using this
  have hlim_sum : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Ico 1 N, (k : ℂ) ^ (-s)) atTop (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) := Complex.summable_one_div_nat_cpow.mpr hs
    have ht := hsum.hasSum.tendsto_sum_nat
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hrange : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, Complex.zero_cpow hs0, div_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => by rw [Complex.cpow_neg, one_div]
  have hlim_R : Tendsto (fun N : ℕ => ∫ t in (1 : ℝ)..(N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 ((1 - 0) / (s - 1) - (riemannZeta s - 0) / s)) := by
    refine ((((tendsto_const_nhds.sub hlim_pow).div_const (s - 1)).sub
      ((hlim_sum.sub hlim_bdry).div_const s))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (hN_eq N hN).symm
  have heq := tendsto_nhds_unique hlim_L hlim_R
  simp only [sub_zero] at heq
  unfold Z₁
  rw [heq]
  field_simp [hs0, hs1]
  ring

private lemma Z₁_eq_mul_riemannZeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    Z₁ s = (s - 1) * riemannZeta s := by
  let g : ℂ → ℂ := Function.update (fun z : ℂ => (z - 1) * riemannZeta z) 1 1
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 0 < z.re} := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : {z : ℂ | 0 < z.re} ∈ 𝓝 (1 : ℂ) := hopen.mem_nhds (by norm_num)
    have hdiff_compl : DifferentiableOn ℂ (fun z : ℂ => (z - 1) * riemannZeta z) ({z : ℂ | 0 < z.re} \ {1}) := by
      intro z hz
      exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
        (differentiableAt_riemannZeta hz.2)).differentiableWithinAt
    have hlim : Tendsto (fun z : ℂ => (z - 1) * riemannZeta z) (𝓝[≠] 1) (𝓝 1) := riemannZeta_residue_one
    have hlim_eq : limUnder (𝓝[≠] (1 : ℂ)) (fun z : ℂ => (z - 1) * riemannZeta z) = 1 :=
      hlim.limUnder_eq
    have hlo : (fun z : ℂ => (z - 1) * riemannZeta z - ((1 : ℂ) - 1) * riemannZeta 1) =o[𝓝[≠] 1]
        fun z : ℂ => (z - 1)⁻¹ := by
      refine Asymptotics.isLittleO_of_tendsto' (by
        filter_upwards [self_mem_nhdsWithin] with z hz hz0
        exfalso; exact (inv_ne_zero (sub_ne_zero.mpr hz)) hz0) ?_
      have hprod : Tendsto (fun z : ℂ => ((z - 1) * riemannZeta z - ((1 : ℂ) - 1) * riemannZeta 1) * (z - 1))
          (𝓝[≠] 1) (𝓝 (1 * 0)) := by
        have h1 : Tendsto (fun z : ℂ => (z - 1) * riemannZeta z - ((1 : ℂ) - 1) * riemannZeta 1) (𝓝[≠] 1) (𝓝 1) := by
          simpa using hlim
        have h2 : Tendsto (fun z : ℂ => z - 1) (𝓝[≠] 1) (𝓝 0) := by
          simpa using ((tendsto_id (x := 𝓝 (1 : ℂ))).sub (tendsto_const_nhds (x := (1 : ℂ)))).mono_left nhdsWithin_le_nhds
        exact h1.mul h2
      simpa [div_inv_eq_mul] using hprod
    have hupd := Complex.differentiableOn_update_limUnder_of_isLittleO hmem hdiff_compl hlo
    rwa [hlim_eq] at hupd
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := convex_halfSpace_re_gt 0
  have heq : EqOn Z₁ g {z : ℂ | 0 < z.re} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (Z₁_differentiableOn.analyticOnNhd hopen)
      (hg_diff.analyticOnNhd hopen)
      hconv.isPreconnected
      (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num) ?_
    have hgt1 : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hgt1] with z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; norm_num at hz
    simp only [g, Function.update_of_ne hz1]
    exact Z₁_eq_mul_riemannZeta_of_one_lt_re hz
  have h := heq hs
  simpa [g, Function.update_of_ne hs1] using h

private lemma Z₁_one : Z₁ 1 = 1 := by simp [Z₁]

private lemma Z₁_real_ne_zero {σ : ℝ} (hσ : 0 < σ) : Z₁ (σ : ℂ) ≠ 0 := by
  rcases lt_trichotomy σ 1 with hlt | rfl | hgt
  · -- 0 < σ < 1: (Z₁ σ).re ≥ σ > 0
    have hpos : 0 < (Z₁ (σ : ℂ)).re := by
      have hcast : (∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)) =
          (((∫ t in Ioi (1 : ℝ), (t - (⌊t⌋₊ : ℝ)) * t ^ (-σ - 1)) : ℝ) : ℂ) := by
        trans ∫ t in Ioi (1 : ℝ), (((t - (⌊t⌋₊ : ℝ)) * t ^ (-σ - 1) : ℝ) : ℂ)
        · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
          rw [Complex.ofReal_mul, Complex.ofReal_cpow ht0.le]
          push_cast; rfl
        · exact integral_ofReal
      have hre : (Z₁ (σ : ℂ)).re = σ + σ * (1 - σ) * ∫ t in Ioi (1 : ℝ), (t - (⌊t⌋₊ : ℝ)) * t ^ (-σ - 1) := by
        unfold Z₁; rw [hcast]
        have : (σ : ℂ) - (σ : ℂ) * ((σ : ℂ) - 1) * (((∫ t in Ioi (1 : ℝ), (t - (⌊t⌋₊ : ℝ)) * t ^ (-σ - 1)) : ℝ) : ℂ) =
            (((σ + σ * (1 - σ) * ∫ t in Ioi (1 : ℝ), (t - (⌊t⌋₊ : ℝ)) * t ^ (-σ - 1)) : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [hre]
      have hint_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), (t - (⌊t⌋₊ : ℝ)) * t ^ (-σ - 1) := by
        refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
        exact mul_nonneg (frac_part_nonneg t ht0.le) (Real.rpow_nonneg ht0.le _)
      have hprod_nn : 0 ≤ σ * (1 - σ) * ∫ t in Ioi (1 : ℝ), (t - (⌊t⌋₊ : ℝ)) * t ^ (-σ - 1) :=
        mul_nonneg (mul_nonneg hσ.le (by linarith)) hint_nn
      linarith
    intro h; rw [h, Complex.zero_re] at hpos; linarith
  · rw [Complex.ofReal_one, Z₁_one]; exact one_ne_zero
  · rw [Z₁_eq_mul_riemannZeta_of_one_lt_re (by simpa using hgt)]
    exact mul_ne_zero (by exact_mod_cast (show σ - 1 ≠ 0 by linarith))
      (riemannZeta_ne_zero_of_one_lt_re (by simpa using hgt))

private lemma Z₁_conj (s : ℂ) : Z₁ (starRingEnd ℂ s) = starRingEnd ℂ (Z₁ s) := by
  unfold Z₁
  have hint : (∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(starRingEnd ℂ s) - 1)) =
      starRingEnd ℂ (∫ t in Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) := by
    rw [← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
    have htne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hconj_pow : starRingEnd ℂ ((t : ℂ) ^ (-s - 1)) = (t : ℂ) ^ (-(starRingEnd ℂ s) - 1) := by
      rw [Complex.cpow_def_of_ne_zero htne, Complex.cpow_def_of_ne_zero htne, ← Complex.exp_conj,
        map_mul, ← Complex.ofReal_log ht0.le, Complex.conj_ofReal, map_sub, map_neg, map_one]
    rw [map_mul, Complex.conj_ofReal, hconj_pow]
  rw [hint]; simp

private lemma exists_antideriv_on_rect {a b c d : ℝ} (_hab : a < b) (_hcd : c < d)
    (z₀ : ℂ) (hz₀ : z₀ ∈ Ioo a b ×ℂ Ioo c d)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Ioo a b ×ℂ Ioo c d)) :
    ∃ F : ℂ → ℂ, F z₀ = 0 ∧ ∀ z ∈ Ioo a b ×ℂ Ioo c d, HasDerivAt F (f z) z := by
  let R : Set ℂ := Ioo a b ×ℂ Ioo c d
  let F (z : ℂ) : ℂ :=
    (∫ x : ℝ in z₀.re..z.re, f (x + z₀.im * Complex.I)) +
      Complex.I * (∫ y : ℝ in z₀.im..z.im, f (z.re + y * Complex.I))
  refine ⟨F, by simp [F], fun z hz => ?_⟩
  have hR_open : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
  have hsub_rect : ∀ u v : ℂ, u ∈ R → v ∈ R → uIcc u.re v.re ×ℂ uIcc u.im v.im ⊆ R := by
    intro u v hu hv w hw
    refine ⟨?_, ?_⟩
    · have h1 := uIcc_subset_Ioo_of_mem hu.1 hv.1 hw.1; exact h1
    · have h2 := uIcc_subset_Ioo_of_mem hu.2 hv.2 hw.2; exact h2
  have hcont_seg_re : ∀ (x₁ x₂ y₀ : ℝ), x₁ ∈ Ioo a b → x₂ ∈ Ioo a b → y₀ ∈ Ioo c d →
      ContinuousOn (fun x : ℝ => f (x + y₀ * Complex.I)) (uIcc x₁ x₂) := by
    intro x₁ x₂ y₀ hx₁ hx₂ hy₀
    refine hf.continuousOn.comp
      ((Complex.continuous_ofReal.add continuous_const).continuousOn) fun x hx => ?_
    refine ⟨by simpa using uIcc_subset_Ioo_of_mem hx₁ hx₂ hx, ?_⟩
    simpa using hy₀
  have hcont_seg_im : ∀ (x₀ y₁ y₂ : ℝ), x₀ ∈ Ioo a b → y₁ ∈ Ioo c d → y₂ ∈ Ioo c d →
      ContinuousOn (fun y : ℝ => f (x₀ + y * Complex.I)) (uIcc y₁ y₂) := by
    intro x₀ y₁ y₂ hx₀ hy₁ hy₂
    refine hf.continuousOn.comp
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn) fun y hy => ?_
    refine ⟨by simpa using hx₀, ?_⟩
    simpa using uIcc_subset_Ioo_of_mem hy₁ hy₂ hy
  have hdiff_F : ∀ w ∈ R, F w - F z =
      (∫ x : ℝ in z.re..w.re, f (x + z.im * Complex.I)) +
        Complex.I * (∫ y : ℝ in z.im..w.im, f (w.re + y * Complex.I)) := by
    intro w hw
    let p₁ : ℂ := (z.re : ℂ) + (z₀.im : ℂ) * Complex.I
    let p₂ : ℂ := (w.re : ℂ) + (z.im : ℂ) * Complex.I
    have hp₁ : p₁ ∈ R := ⟨by simpa [p₁] using hz.1, by simpa [p₁] using hz₀.2⟩
    have hp₂ : p₂ ∈ R := ⟨by simpa [p₂] using hw.1, by simpa [p₂] using hz.2⟩
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f p₁ p₂
      (hf.mono (hsub_rect p₁ p₂ hp₁ hp₂))
    simp only [p₁, p₂, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
      zero_add, smul_eq_mul] at hrect
    have hre_add : (∫ x : ℝ in z₀.re..w.re, f (x + z₀.im * Complex.I)) -
        (∫ x : ℝ in z₀.re..z.re, f (x + z₀.im * Complex.I)) =
        ∫ x : ℝ in z.re..w.re, f (x + z₀.im * Complex.I) := by
      have h := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_seg_re z₀.re z.re z₀.im hz₀.1 hz.1 hz₀.2).intervalIntegrable (μ := volume))
        ((hcont_seg_re z.re w.re z₀.im hz.1 hw.1 hz₀.2).intervalIntegrable (μ := volume))
      linear_combination -h
    have him_add : (∫ y : ℝ in z₀.im..w.im, f (w.re + y * Complex.I)) -
        (∫ y : ℝ in z₀.im..z.im, f (w.re + y * Complex.I)) =
        ∫ y : ℝ in z.im..w.im, f (w.re + y * Complex.I) := by
      have h := intervalIntegral.integral_add_adjacent_intervals
        ((hcont_seg_im w.re z₀.im z.im hw.1 hz₀.2 hz.2).intervalIntegrable (μ := volume))
        ((hcont_seg_im w.re z.im w.im hw.1 hz.2 hw.2).intervalIntegrable (μ := volume))
      linear_combination -h
    dsimp [F]
    linear_combination hre_add + Complex.I * him_add + hrect
  rw [hasDerivAt_iff_isLittleO]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hf_cont : ContinuousAt f z := (hf z hz).continuousWithinAt.continuousAt (hR_open.mem_nhds hz)
  have hball_cont : {u : ℂ | ‖f u - f z‖ ≤ ε / 2} ∈ 𝓝 z :=
    (Metric.tendsto_nhds.mp hf_cont.tendsto (ε / 2) (by positivity)).mono fun u hu => by
      rw [dist_eq_norm] at hu; exact hu.le
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hR_open.mem_nhds hz) hball_cont)
  filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
  have hwR : w ∈ R := (hδ_sub hw).1
  have hdist : ‖w - z‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hrem : F w - F z - (w - z) • f z =
      (∫ x : ℝ in z.re..w.re, (f (x + z.im * Complex.I) - f z)) +
        Complex.I * (∫ y : ℝ in z.im..w.im, (f (w.re + y * Complex.I) - f z)) := by
    rw [hdiff_F w hwR, intervalIntegral.integral_sub (hcont_seg_re z.re w.re z.im hz.1 hwR.1 hz.2).intervalIntegrable
      intervalIntegrable_const,
      intervalIntegral.integral_sub (hcont_seg_im w.re z.im w.im hwR.1 hz.2 hwR.2).intervalIntegrable
      intervalIntegrable_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul, Complex.real_smul]
    have hwz : w - z = ((w.re - z.re : ℝ) : ℂ) + Complex.I * ((w.im - z.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hwz]; ring
  rw [hrem]
  have hbd1 : ‖∫ x : ℝ in z.re..w.re, (f (x + z.im * Complex.I) - f z)‖ ≤ (ε / 2) * |w.re - z.re| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    have hx_dist : ‖(x + z.im * Complex.I : ℂ) - z‖ < δ := by
      have hsub : (x + z.im * Complex.I : ℂ) - z = ((x - z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |x - z.re| ≤ |w.re - z.re| := by
        rw [uIoc_eq_union] at hx
        rcases hx with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have h2 : |w.re - z.re| ≤ ‖w - z‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
      linarith
    exact (hδ_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hx_dist)).2
  have hbd2 : ‖Complex.I * ∫ y : ℝ in z.im..w.im, (f (w.re + y * Complex.I) - f z)‖ ≤ (ε / 2) * |w.im - z.im| := by
    rw [norm_mul, Complex.norm_I, one_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    have hy_dist : ‖(w.re + y * Complex.I : ℂ) - z‖ < δ := by
      have h1 : |y - z.im| ≤ |w.im - z.im| := by
        rw [uIoc_eq_union] at hy
        rcases hy with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hnsq : ‖(w.re + y * Complex.I : ℂ) - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        have hre : ((w.re + y * Complex.I : ℂ) - z).re = (w - z).re := by simp
        have him1 : ((w.re + y * Complex.I : ℂ) - z).im = y - z.im := by simp
        have him2 : (w - z).im = w.im - z.im := by simp
        rw [hre, him1, him2]
        have hsq : (y - z.im) ^ 2 ≤ (w.im - z.im) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
        linarith
      have hle : ‖(w.re + y * Complex.I : ℂ) - z‖ ≤ ‖w - z‖ := by
        nlinarith [norm_nonneg ((w.re + y * Complex.I : ℂ) - z), norm_nonneg (w - z)]
      linarith
    exact (hδ_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hy_dist)).2
  have hre_le : |w.re - z.re| ≤ ‖w - z‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
  have him_le : |w.im - z.im| ≤ ‖w - z‖ := by simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
  calc ‖(∫ x : ℝ in z.re..w.re, (f (x + z.im * Complex.I) - f z)) +
          Complex.I * (∫ y : ℝ in z.im..w.im, (f (w.re + y * Complex.I) - f z))‖
      ≤ ‖∫ x : ℝ in z.re..w.re, (f (x + z.im * Complex.I) - f z)‖ +
          ‖Complex.I * ∫ y : ℝ in z.im..w.im, (f (w.re + y * Complex.I) - f z)‖ := norm_add_le _ _
    _ ≤ (ε / 2) * |w.re - z.re| + (ε / 2) * |w.im - z.im| := add_le_add hbd1 hbd2
    _ ≤ (ε / 2) * ‖w - z‖ + (ε / 2) * ‖w - z‖ := add_le_add (mul_le_mul_of_nonneg_left hre_le (by positivity))
        (mul_le_mul_of_nonneg_left him_le (by positivity))
    _ = ε * ‖w - z‖ := by ring

private noncomputable def P₂ (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, (Real.log (p : ℕ) : ℂ) / (((p : ℕ) : ℂ) ^ s * (((p : ℕ) : ℂ) ^ s - 1))

private lemma P₂_differentiableOn : DifferentiableOn ℂ P₂ {s : ℂ | (1 / 2 : ℝ) < s.re} := by
  intro s₀ hs₀
  have hs₀' : (1 / 2 : ℝ) < s₀.re := hs₀
  let δ : ℝ := (s₀.re - 1 / 2) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let σ₀ : ℝ := s₀.re - δ
  have hσ₀_gt : (1 / 2 : ℝ) < σ₀ := by dsimp [σ₀, δ]; linarith
  have h2σ₀ : 1 < 2 * σ₀ := by linarith
  -- Uniform Weierstrass M-test on B(s₀, δ)
  have hsum_bound : Summable (fun p : Nat.Primes =>
      (4 / (1 - (2 : ℝ) ^ (-σ₀)) ^ 2) * (Real.log (p : ℕ)) ^ 2 * ((p : ℕ) : ℝ) ^ (-(2 * σ₀))) := by
    have hε : 0 < (2 * σ₀ - 1) / 2 := by linarith
    have hlim := isLittleO_log_rpow_rpow_atTop 2 hε
    obtain ⟨R, hR⟩ := eventually_atTop.mp (show ∀ᶠ t : ℝ in atTop, ‖(Real.log t) ^ 2‖ ≤ 1 * ‖t ^ ((2 * σ₀ - 1) / 2)‖ by
      simpa [Real.rpow_natCast] using hlim.bound zero_lt_one)
    have hbase : Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-((2 * σ₀ + 1) / 2))) :=
      summable_primes_rpow_inv (by linarith)
    have hnat_ev : Summable (fun n : ℕ => (Real.log n) ^ 2 * (n : ℝ) ^ (-(2 * σ₀))) := by
      refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => (n : ℝ) ^ (-((2 * σ₀ + 1) / 2)))
        ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < (2 * σ₀ + 1) / 2)).congr fun n =>
          (Real.rpow_neg (Nat.cast_nonneg n) _).symm) ?_
      filter_upwards [eventually_ge_atTop (max 2 ⌈R⌉₊)] with n hn
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_left 2 ⌈R⌉₊).trans hn
      have hnR : R ≤ n := (Nat.le_ceil R).trans (by exact_mod_cast (le_max_right 2 ⌈R⌉₊).trans hn)
      have hn0 : (0 : ℝ) < n := by linarith
      have hle := hR n hnR
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (Real.rpow_pos_of_pos hn0 _)] at hle
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.rpow_pos_of_pos hn0 _)]
      calc (Real.log n) ^ 2 * (n : ℝ) ^ (-(2 * σ₀))
          ≤ (n : ℝ) ^ ((2 * σ₀ - 1) / 2) * (n : ℝ) ^ (-(2 * σ₀)) :=
            mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hn0.le _)
        _ = (n : ℝ) ^ (-((2 * σ₀ + 1) / 2)) := by rw [← Real.rpow_add hn0]; congr 1; ring
    have h1 := (hnat_ev.comp_injective (Subtype.val_injective : Function.Injective (fun p : Nat.Primes => (p : ℕ)))).mul_left (4 / (1 - (2 : ℝ) ^ (-σ₀)) ^ 2)
    exact h1.congr fun p => by simp only [Function.comp_def]; ring
  have h1m : 0 < 1 - (2 : ℝ) ^ (-σ₀) := by
    have : (2 : ℝ) ^ (-σ₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  have hterm_diff : ∀ (p : Nat.Primes) (s : ℂ), s ∈ Metric.ball s₀ δ →
      HasDerivAt (fun z : ℂ => (Real.log (p : ℕ) : ℂ) / (((p : ℕ) : ℂ) ^ z * (((p : ℕ) : ℂ) ^ z - 1)))
        (-((Real.log (p : ℕ) : ℂ) ^ 2 * (2 * ((p : ℕ) : ℂ) ^ s - 1) * ((p : ℕ) : ℂ) ^ s) /
          (((p : ℕ) : ℂ) ^ s * (((p : ℕ) : ℂ) ^ s - 1)) ^ 2) s := by
    intro p s hs
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
    have hsre : σ₀ < s.re := by
      have hdist : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
      dsimp [σ₀]; linarith [(abs_lt.mp (hre.trans_lt hdist)).1]
    have hnorm_p : 1 < ‖((p : ℕ) : ℂ) ^ s‖ := by
      rw [← Complex.ofReal_natCast, norm_cpow_nat_neg hp0]
      exact Real.one_lt_rpow (by linarith) (by linarith)
    have hp_ne : ((p : ℕ) : ℂ) ^ s ≠ 0 := by intro h; rw [h, norm_zero] at hnorm_p; linarith
    have hpm1_ne : ((p : ℕ) : ℂ) ^ s - 1 ≠ 0 := by
      intro h; have h1 : ((p : ℕ) : ℂ) ^ s = 1 := sub_eq_zero.mp h
      rw [h1, norm_one] at hnorm_p; linarith
    have hcp : HasDerivAt (fun z : ℂ => ((p : ℕ) : ℂ) ^ z) (((p : ℕ) : ℂ) ^ s * Complex.log (p : ℕ)) s :=
      hasDerivAt_const_cpow_of_pos hp0 _
    have hden := hcp.fun_mul (hcp.sub_const 1)
    have hq := (hasDerivAt_const s (Real.log (p : ℕ) : ℂ)).fun_div hden (mul_ne_zero hp_ne hpm1_ne)
    refine hq.congr_deriv ?_
    have hlogc : Complex.log (p : ℕ) = (Real.log (p : ℕ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log hp0.le]
    rw [hlogc]; ring
  have hnorm_deriv_le : ∀ (p : Nat.Primes) (s : ℂ), s ∈ Metric.ball s₀ δ →
      ‖-((Real.log (p : ℕ) : ℂ) ^ 2 * (2 * ((p : ℕ) : ℂ) ^ s - 1) * ((p : ℕ) : ℂ) ^ s) /
        (((p : ℕ) : ℂ) ^ s * (((p : ℕ) : ℂ) ^ s - 1)) ^ 2‖ ≤
        (4 / (1 - (2 : ℝ) ^ (-σ₀)) ^ 2) * (Real.log (p : ℕ)) ^ 2 * ((p : ℕ) : ℝ) ^ (-(2 * σ₀)) := by
    intro p s hs
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
    have hsre : σ₀ < s.re := by
      have hdist : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
      dsimp [σ₀]; linarith [(abs_lt.mp (hre.trans_lt hdist)).1]
    set r : ℝ := ((p : ℕ) : ℝ) ^ s.re
    have hr_eq : ‖((p : ℕ) : ℂ) ^ s‖ = r := by rw [← Complex.ofReal_natCast, norm_cpow_nat_neg hp0]
    have hr_ge : ((p : ℕ) : ℝ) ^ σ₀ ≤ r := Real.rpow_le_rpow_of_exponent_le (by linarith) hsre.le
    have hr_ge2 : (2 : ℝ) ^ σ₀ ≤ r := (Real.rpow_le_rpow (by norm_num) hp2 (by linarith)).trans hr_ge
    have hr_gt1 : 1 < r := lt_of_lt_of_le (Real.one_lt_rpow (by norm_num) (by linarith)) hr_ge2
    have hnum1 : ‖2 * ((p : ℕ) : ℂ) ^ s - 1‖ ≤ 3 * r := by
      calc ‖2 * ((p : ℕ) : ℂ) ^ s - 1‖ ≤ ‖2 * ((p : ℕ) : ℂ) ^ s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 * r + 1 := by rw [norm_mul, hr_eq]; norm_num
        _ ≤ 3 * r := by linarith
    have hden1 : (1 - (2 : ℝ) ^ (-σ₀)) * r ≤ ‖((p : ℕ) : ℂ) ^ s - 1‖ := by
      have h1 : r - 1 ≤ ‖((p : ℕ) : ℂ) ^ s - 1‖ := by
        have := norm_sub_norm_le (((p : ℕ) : ℂ) ^ s) 1
        simpa [hr_eq] using this
      have h2 : (2 : ℝ) ^ (-σ₀) * r ≥ 1 := by
        rw [Real.rpow_neg (by norm_num), inv_mul_eq_div, ge_iff_le,
          one_le_div (Real.rpow_pos_of_pos (by norm_num) _)]
        exact hr_ge2
      nlinarith
    have hden_pos : 0 < (1 - (2 : ℝ) ^ (-σ₀)) * r := mul_pos h1m (by linarith)
    rw [norm_div, norm_neg, norm_mul, norm_mul, norm_pow, norm_pow, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)), hr_eq]
    have hden_sq : ((1 - (2 : ℝ) ^ (-σ₀)) * r) ^ 2 ≤ ‖((p : ℕ) : ℂ) ^ s - 1‖ ^ 2 :=
      pow_le_pow_left₀ hden_pos.le hden1 2
    calc (Real.log (p : ℕ)) ^ 2 * ‖2 * ((p : ℕ) : ℂ) ^ s - 1‖ * r / (r * ‖((p : ℕ) : ℂ) ^ s - 1‖) ^ 2
        ≤ (Real.log (p : ℕ)) ^ 2 * (3 * r) * r / (r * ((1 - (2 : ℝ) ^ (-σ₀)) * r)) ^ 2 := by
          have hr0 : 0 < r := by linarith
          have hnum_le : (Real.log (p : ℕ)) ^ 2 * ‖2 * ((p : ℕ) : ℂ) ^ s - 1‖ * r ≤ (Real.log (p : ℕ)) ^ 2 * (3 * r) * r := by
            have h1 := mul_le_mul_of_nonneg_left hnum1 (sq_nonneg (Real.log (p : ℕ)))
            exact mul_le_mul_of_nonneg_right h1 hr0.le
          refine div_le_div₀ (by positivity) hnum_le (by positivity) ?_
          calc (r * ((1 - (2 : ℝ) ^ (-σ₀)) * r)) ^ 2
              = r ^ 2 * ((1 - (2 : ℝ) ^ (-σ₀)) * r) ^ 2 := mul_pow _ _ 2
            _ ≤ r ^ 2 * ‖((p : ℕ) : ℂ) ^ s - 1‖ ^ 2 := mul_le_mul_of_nonneg_left hden_sq (sq_nonneg r)
            _ = (r * ‖((p : ℕ) : ℂ) ^ s - 1‖) ^ 2 := (mul_pow _ _ 2).symm
      _ = (3 / (1 - (2 : ℝ) ^ (-σ₀)) ^ 2) * (Real.log (p : ℕ)) ^ 2 * (r ^ 2)⁻¹ := by
          field_simp [(by linarith : r ≠ 0), h1m.ne']
      _ ≤ (4 / (1 - (2 : ℝ) ^ (-σ₀)) ^ 2) * (Real.log (p : ℕ)) ^ 2 * ((p : ℕ) : ℝ) ^ (-(2 * σ₀)) := by
          have hr2 : ((p : ℕ) : ℝ) ^ (2 * σ₀) ≤ r ^ 2 := by
            rw [show (2 * σ₀ : ℝ) = σ₀ * (2 : ℕ) by ring, Real.rpow_mul hp0.le, Real.rpow_natCast]
            exact pow_le_pow_left₀ (Real.rpow_nonneg hp0.le _) hr_ge 2
          have hinv : (r ^ 2)⁻¹ ≤ ((p : ℕ) : ℝ) ^ (-(2 * σ₀)) := by
            rw [Real.rpow_neg hp0.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hp0 _) hr2
          have h34 : (3 / (1 - (2 : ℝ) ^ (-σ₀)) ^ 2) ≤ (4 / (1 - (2 : ℝ) ^ (-σ₀)) ^ 2) :=
            div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_right h34 (sq_nonneg _)) hinv (by positivity) (by positivity)
  have hsum_s₀ : Summable (fun p : Nat.Primes =>
      (Real.log (p : ℕ) : ℂ) / (((p : ℕ) : ℂ) ^ s₀ * (((p : ℕ) : ℂ) ^ s₀ - 1))) := by
    refine Summable.of_norm_bounded (g := fun p : Nat.Primes =>
        (4 / (1 - (2 : ℝ) ^ (-σ₀)) ^ 2) * (Real.log (p : ℕ)) ^ 2 * ((p : ℕ) : ℝ) ^ (-(2 * σ₀))) hsum_bound fun p => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
    set r : ℝ := ((p : ℕ) : ℝ) ^ s₀.re
    have hr_eq : ‖((p : ℕ) : ℂ) ^ s₀‖ = r := by rw [← Complex.ofReal_natCast, norm_cpow_nat_neg hp0]
    have hr_ge : ((p : ℕ) : ℝ) ^ σ₀ ≤ r := Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [σ₀]; linarith)
    have hr_ge2 : (2 : ℝ) ^ σ₀ ≤ r := (Real.rpow_le_rpow (by norm_num) hp2 (by linarith)).trans hr_ge
    have hden1 : (1 - (2 : ℝ) ^ (-σ₀)) * r ≤ ‖((p : ℕ) : ℂ) ^ s₀ - 1‖ := by
      have h1 : r - 1 ≤ ‖((p : ℕ) : ℂ) ^ s₀ - 1‖ := by
        simpa [hr_eq] using norm_sub_norm_le (((p : ℕ) : ℂ) ^ s₀) 1
      have h2 : (2 : ℝ) ^ (-σ₀) * r ≥ 1 := by
        rw [Real.rpow_neg (by norm_num), inv_mul_eq_div, ge_iff_le,
          one_le_div (Real.rpow_pos_of_pos (by norm_num) _)]
        exact hr_ge2
      nlinarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlogp : (1 / 2 : ℝ) ≤ Real.log (p : ℕ) := hlog2.trans (Real.log_le_log (by norm_num) hp2)
    have h1m_le : 1 - (2 : ℝ) ^ (-σ₀) ≤ 1 := by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-σ₀)]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), hr_eq]
    calc Real.log (p : ℕ) / (r * ‖((p : ℕ) : ℂ) ^ s₀ - 1‖)
        ≤ Real.log (p : ℕ) / (r * ((1 - (2 : ℝ) ^ (-σ₀)) * r)) := by
          refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
          exact mul_le_mul_of_nonneg_left hden1 (by positivity)
      _ = (1 / (1 - (2 : ℝ) ^ (-σ₀))) * Real.log (p : ℕ) * (r ^ 2)⁻¹ := by
          have hr_pos : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hr_ge2
          field_simp [hr_pos.ne', h1m.ne']
      _ ≤ (4 / (1 - (2 : ℝ) ^ (-σ₀)) ^ 2) * (Real.log (p : ℕ)) ^ 2 * ((p : ℕ) : ℝ) ^ (-(2 * σ₀)) := by
          have hr2 : ((p : ℕ) : ℝ) ^ (2 * σ₀) ≤ r ^ 2 := by
            rw [show (2 * σ₀ : ℝ) = σ₀ * (2 : ℕ) by ring, Real.rpow_mul hp0.le, Real.rpow_natCast]
            exact pow_le_pow_left₀ (Real.rpow_nonneg hp0.le _) hr_ge 2
          have hinv : (r ^ 2)⁻¹ ≤ ((p : ℕ) : ℝ) ^ (-(2 * σ₀)) := by
            rw [Real.rpow_neg hp0.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hp0 _) hr2
          have hcoeff : (1 / (1 - (2 : ℝ) ^ (-σ₀))) * Real.log (p : ℕ) ≤
              (4 / (1 - (2 : ℝ) ^ (-σ₀)) ^ 2) * (Real.log (p : ℕ)) ^ 2 := by
            have h1 : 1 / (1 - (2 : ℝ) ^ (-σ₀)) ≤ 1 / (1 - (2 : ℝ) ^ (-σ₀)) ^ 2 := by
              rw [div_le_div_iff₀ h1m (sq_pos_of_pos h1m)]; nlinarith
            have h2 : Real.log (p : ℕ) ≤ 4 * (Real.log (p : ℕ)) ^ 2 := by nlinarith
            calc (1 / (1 - (2 : ℝ) ^ (-σ₀))) * Real.log (p : ℕ)
                ≤ (1 / (1 - (2 : ℝ) ^ (-σ₀)) ^ 2) * (4 * (Real.log (p : ℕ)) ^ 2) :=
                  mul_le_mul h1 h2 (by linarith) (by positivity)
              _ = (4 / (1 - (2 : ℝ) ^ (-σ₀)) ^ 2) * (Real.log (p : ℕ)) ^ 2 := by ring
          exact mul_le_mul hcoeff hinv (by positivity) (by positivity)
  have hd := hasDerivAt_tsum_of_isPreconnected hsum_bound Metric.isOpen_ball (convex_ball s₀ δ).isPreconnected
    (fun p s hs => hterm_diff p s hs) (fun p s hs => hnorm_deriv_le p s hs) (Metric.mem_ball_self hδ) hsum_s₀
    (Metric.mem_ball_self hδ)
  exact hd.differentiableAt.differentiableWithinAt

private lemma neg_deriv_zeta_div_zeta_eq {s : ℂ} (hs : 1 < s.re) :
    -deriv riemannZeta s / riemannZeta s =
      (∑' p : Nat.Primes, (Real.log (p : ℕ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s)) + P₂ s := by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  have hsum_L := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hL_eq : LSeries (fun k => (Λ k : ℂ)) s =
      ∑' p : Nat.Primes, ∑' k : ℕ, (Real.log (p : ℕ) : ℂ) * ((p : ℕ) : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * s) := by
    have hsupp : Function.support (fun n : ℕ => LSeries.term (fun k => (Λ k : ℂ)) s n) ⊆ {n : ℕ | IsPrimePow n} := by
      intro n hn
      contrapose! hn
      rcases eq_or_ne n 0 with rfl | hne
      · simp [LSeries.term_zero]
      · simp [LSeries.term_of_ne_zero hne, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]
    calc LSeries (fun k => (Λ k : ℂ)) s
        = ∑' n : {n : ℕ // IsPrimePow n}, LSeries.term (fun k => (Λ k : ℂ)) s n := by
          rw [LSeries, ← tsum_subtype_eq_of_support_subset hsupp]; rfl
      _ = ∑' (p : Nat.Primes) (k : ℕ), LSeries.term (fun m => (Λ m : ℂ)) s ((p : ℕ) ^ (k + 1)) := by
          rw [← tsum_primes_pow_eq (hsum_L.comp_injective Subtype.val_injective)]
      _ = ∑' p : Nat.Primes, ∑' k : ℕ, (Real.log (p : ℕ) : ℂ) * ((p : ℕ) : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * s) := by
          refine tsum_congr fun p => tsum_congr fun k => ?_
          have hne : (p : ℕ) ^ (k + 1) ≠ 0 := pow_ne_zero _ p.2.ne_zero
          simp only [LSeries.term_of_ne_zero hne, ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
            ArithmeticFunction.vonMangoldt_apply_prime p.2, Nat.cast_pow, div_eq_mul_inv, ← Complex.cpow_neg]
          congr 1
          rw [← Complex.natCast_cpow_natCast_mul]
          congr 1; ring
  have hsum_k : ∀ p : Nat.Primes,
      (∑' k : ℕ, (Real.log (p : ℕ) : ℂ) * ((p : ℕ) : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * s)) =
        (Real.log (p : ℕ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s) +
          (Real.log (p : ℕ) : ℂ) / (((p : ℕ) : ℂ) ^ s * (((p : ℕ) : ℂ) ^ s - 1)) := by
    intro p
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
    set z : ℂ := ((p : ℕ) : ℂ) ^ (-s)
    have hz_norm : ‖z‖ < 1 := by
      dsimp [z]; rw [← Complex.ofReal_natCast, norm_cpow_nat_neg hp0, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    have hterm : ∀ k : ℕ, ((p : ℕ) : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * s) = z * z ^ k := fun k => by
      dsimp [z]
      rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ (by exact_mod_cast hp0.ne')]
      congr 1; push_cast; ring
    simp_rw [hterm, ← mul_assoc, tsum_mul_left, tsum_geometric_of_norm_lt_one hz_norm]
    have hps_ne : ((p : ℕ) : ℂ) ^ s ≠ 0 := by
      intro h; have := congrArg norm h; rw [← Complex.ofReal_natCast, norm_cpow_nat_neg hp0, norm_zero] at this
      exact (Real.rpow_pos_of_pos hp0 s.re).ne' this
    have h1z_ne : 1 - z ≠ 0 := by
      intro h; have h1 : z = 1 := by linear_combination -h
      rw [h1, norm_one] at hz_norm; linarith
    have hpsm1_ne : ((p : ℕ) : ℂ) ^ s - 1 ≠ 0 := by
      intro h; have h1 : ((p : ℕ) : ℂ) ^ s = 1 := sub_eq_zero.mp h
      have h2 : z = 1 := by dsimp [z]; rw [Complex.cpow_neg, h1, inv_one]
      rw [h2, norm_one] at hz_norm; linarith
    have hz_inv : z = (((p : ℕ) : ℂ) ^ s)⁻¹ := Complex.cpow_neg _ _
    rw [hz_inv]
    field_simp [hps_ne, hpsm1_ne, show (1 : ℂ) - (((p : ℕ) : ℂ) ^ s)⁻¹ ≠ 0 from by rwa [← hz_inv]]
    ring
  have hsum1 : Summable (fun p : Nat.Primes => (Real.log (p : ℕ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s)) := by
    refine Summable.of_norm_bounded (g := fun p : Nat.Primes => (Real.log (p : ℕ)) * ((p : ℕ) : ℝ) ^ (-s.re)) ?_ fun p => ?_
    · have hε : 0 < (s.re - 1) / 2 := by linarith
      have hlim := isLittleO_log_rpow_rpow_atTop 1 hε
      obtain ⟨R, hR⟩ := eventually_atTop.mp (show ∀ᶠ t : ℝ in atTop, ‖(Real.log t) ^ 1‖ ≤ 1 * ‖t ^ ((s.re - 1) / 2)‖ by
        simpa [Real.rpow_natCast] using hlim.bound zero_lt_one)
      have hnat : Summable (fun n : ℕ => Real.log n * (n : ℝ) ^ (-s.re)) := by
        refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => (n : ℝ) ^ (-((s.re + 1) / 2)))
          ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < (s.re + 1) / 2)).congr fun n =>
            (Real.rpow_neg (Nat.cast_nonneg n) _).symm) ?_
        filter_upwards [eventually_ge_atTop (max 2 ⌈R⌉₊)] with n hn
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_left 2 ⌈R⌉₊).trans hn
        have hnR : R ≤ n := (Nat.le_ceil R).trans (by exact_mod_cast (le_max_right 2 ⌈R⌉₊).trans hn)
        have hn0 : (0 : ℝ) < n := by linarith
        have hle := hR n hnR
        rw [one_mul, pow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
          abs_of_pos (Real.rpow_pos_of_pos hn0 _)] at hle
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_nonneg (by linarith)),
          abs_of_pos (Real.rpow_pos_of_pos hn0 _)]
        calc Real.log n * (n : ℝ) ^ (-s.re)
            ≤ (n : ℝ) ^ ((s.re - 1) / 2) * (n : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hn0.le _)
          _ = (n : ℝ) ^ (-((s.re + 1) / 2)) := by rw [← Real.rpow_add hn0]; congr 1; ring
      exact hnat.comp_injective Subtype.val_injective
    · have hp0 : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.2.pos
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast p.2.one_le)),
        ← Complex.ofReal_natCast, norm_cpow_nat_neg hp0, Complex.neg_re]
  have hsum2 : Summable (fun p : Nat.Primes => (Real.log (p : ℕ) : ℂ) / (((p : ℕ) : ℂ) ^ s * (((p : ℕ) : ℂ) ^ s - 1))) := by
    -- Dominated by 2 * ‖log p * p^{-s}‖ since ‖p^s - 1‖ ≥ 1/2
    refine Summable.of_norm_bounded (g := fun p : Nat.Primes => 2 * ‖(Real.log (p : ℕ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s)‖)
      (hsum1.norm.mul_left 2) fun p => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.two_le
    have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
    have hr_ge : (2 : ℝ) ≤ ‖((p : ℕ) : ℂ) ^ s‖ := by
      rw [← Complex.ofReal_natCast, norm_cpow_nat_neg hp0]
      calc (2 : ℝ) ≤ (p : ℕ) := hp2
        _ = ((p : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((p : ℕ) : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le
    have hden : 1 ≤ ‖((p : ℕ) : ℂ) ^ s - 1‖ := by
      have hsub := norm_sub_norm_le (((p : ℕ) : ℂ) ^ s) 1
      rw [norm_one] at hsub; linarith
    rw [norm_div, norm_mul, norm_mul]
    have hinv_eq : ‖((p : ℕ) : ℂ) ^ (-s)‖ = ‖((p : ℕ) : ℂ) ^ s‖⁻¹ := by
      rw [← Complex.ofReal_natCast, norm_cpow_nat_neg hp0, norm_cpow_nat_neg hp0, Complex.neg_re, Real.rpow_neg hp0.le]
    rw [hinv_eq]
    have hnn : 0 ≤ ‖(Real.log (p : ℕ) : ℂ)‖ * ‖((p : ℕ) : ℂ) ^ s‖⁻¹ := by positivity
    calc ‖(Real.log (p : ℕ) : ℂ)‖ / (‖((p : ℕ) : ℂ) ^ s‖ * ‖((p : ℕ) : ℂ) ^ s - 1‖)
        ≤ ‖(Real.log (p : ℕ) : ℂ)‖ / (‖((p : ℕ) : ℂ) ^ s‖ * 1) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left hden (norm_nonneg _))
      _ = ‖(Real.log (p : ℕ) : ℂ)‖ * ‖((p : ℕ) : ℂ) ^ s‖⁻¹ := by rw [mul_one, div_eq_mul_inv]
      _ ≤ 2 * (‖(Real.log (p : ℕ) : ℂ)‖ * ‖((p : ℕ) : ℂ) ^ s‖⁻¹) := by linarith
  rw [hL_eq]
  simp_rw [hsum_k]
  exact hsum1.tsum_add hsum2

private lemma tsum_log_prime_cpow_eq {s : ℂ} (hs : 1 < s.re) :
    (∑' p : Nat.Primes, (Real.log (p : ℕ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s)) =
      s * ∫ t in Ioi (2 : ℝ), (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s - 1) := by
  have hInt : IntegrableOn (fun t : ℝ => (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (2 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ => Real.log 4 * t ^ (-s.re)) (Ioi (2 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) (by norm_num : (0 : ℝ) < 2)).const_mul _
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s - 1))
        (volume.restrict (Ioi (2 : ℝ))) :=
      (Complex.continuous_ofReal.measurable.comp Chebyshev.theta_mono.measurable).aemeasurable.aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
          Or.inl (by simp; linarith [mem_Ioi.mp ht])).aestronglyMeasurable measurableSet_Ioi)
    refine hdom.mono' hmeas ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.theta_nonneg t),
      norm_cpow_nat_neg ht0]
    have hre : (-s - 1 : ℂ).re = -s.re - 1 := by simp
    rw [hre]
    calc Chebyshev.theta t * t ^ (-s.re - 1)
        ≤ (Real.log 4 * t) * t ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x ht0.le) (Real.rpow_nonneg ht0.le _)
      _ = Real.log 4 * (t * t ^ (-s.re - 1)) := by ring
      _ = Real.log 4 * t ^ (-s.re) := by
          congr 1; exact mul_rpow_sub_one ht0
  have habel : ∀ N : ℕ, 2 ≤ N →
      (∑ p ∈ Nat.primesLE N, (Real.log p : ℂ) * ((p : ℕ) : ℂ) ^ (-s)) =
        (Chebyshev.theta N : ℂ) * (N : ℂ) ^ (-s) +
          s * ∫ t in (2 : ℝ)..(N : ℝ), (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s - 1) := by
    intro N hN
    have hf : ∀ t ∈ Ici (2 : ℝ), HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t := by
      intro t ht
      have ht0 : 0 < t := by linarith [mem_Ici.mp ht]
      exact hasDerivAt_ofReal_cpow_const ht0 (-s)
    have hf' : ContinuousOn (fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1)) (Ici (2 : ℝ)) :=
      continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
        Or.inl (by simp; linarith [mem_Ici.mp ht]))
    have h := abel_sum_theta hf hf' (by exact_mod_cast hN : (2 : ℝ) ≤ N)
    simp only [Nat.floor_natCast, Complex.real_smul, Complex.ofReal_natCast] at h
    rw [h]
    have hint_mul : ∫ t in (2 : ℝ)..(N : ℝ), (Chebyshev.theta t : ℂ) * ((-s) * (t : ℂ) ^ (-s - 1)) =
        (-s) * ∫ t in (2 : ℝ)..(N : ℝ), (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [hint_mul]; ring
  have hlim_L : Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesLE N, (Real.log p : ℂ) * ((p : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (∑' p : Nat.Primes, (Real.log (p : ℕ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s))) := by
    have hnat : Summable (fun n : ℕ => if n.Prime then (Real.log n : ℂ) * (n : ℂ) ^ (-s) else 0) := by
      have hε : 0 < (s.re - 1) / 2 := by linarith
      have hlim := isLittleO_log_rpow_rpow_atTop 1 hε
      obtain ⟨R, hR⟩ := eventually_atTop.mp (show ∀ᶠ t : ℝ in atTop, ‖(Real.log t) ^ 1‖ ≤ 1 * ‖t ^ ((s.re - 1) / 2)‖ by
        simpa [Real.rpow_natCast] using hlim.bound zero_lt_one)
      refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => (n : ℝ) ^ (-((s.re + 1) / 2)))
        ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < (s.re + 1) / 2)).congr fun n =>
          (Real.rpow_neg (Nat.cast_nonneg n) _).symm) ?_
      filter_upwards [eventually_ge_atTop (max 2 ⌈R⌉₊)] with n hn
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (le_max_left 2 ⌈R⌉₊).trans hn
      have hnR : R ≤ n := (Nat.le_ceil R).trans (by exact_mod_cast (le_max_right 2 ⌈R⌉₊).trans hn)
      have hn0 : (0 : ℝ) < n := by linarith
      split_ifs
      · have hle := hR n hnR
        rw [one_mul, pow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
          abs_of_pos (Real.rpow_pos_of_pos hn0 _)] at hle
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
          ← Complex.ofReal_natCast, norm_cpow_nat_neg hn0, Complex.neg_re]
        calc Real.log n * (n : ℝ) ^ (-s.re)
            ≤ (n : ℝ) ^ ((s.re - 1) / 2) * (n : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hn0.le _)
          _ = (n : ℝ) ^ (-((s.re + 1) / 2)) := by rw [← Real.rpow_add hn0]; congr 1; ring
      · rw [norm_zero]; exact Real.rpow_nonneg hn0.le _
    have htsum_eq : (∑' n : ℕ, if n.Prime then (Real.log n : ℂ) * (n : ℂ) ^ (-s) else 0) =
        ∑' p : Nat.Primes, (Real.log (p : ℕ) : ℂ) * ((p : ℕ) : ℂ) ^ (-s) := by
      rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime}) fun n hn => by
        contrapose! hn; simp [show ¬ n.Prime from hn]]
      exact tsum_congr fun p => if_pos p.2
    rw [← htsum_eq]
    have ht := hnat.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine ht.congr fun N => ?_
    simp only [Function.comp_def, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext p; simp [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_range]
  have hlim_bdry : Tendsto (fun N : ℕ => (Chebyshev.theta N : ℂ) * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ => Real.log 4 * (N : ℝ) ^ (1 - s.re)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp tendsto_natCast_atTop_atTop
      simpa [show ∀ N : ℕ, (N : ℝ) ^ (-(s.re - 1)) = (N : ℝ) ^ (1 - s.re) by intro N; congr 1; ring] using
        h.const_mul (Real.log 4)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.theta_nonneg _),
      ← Complex.ofReal_natCast, norm_cpow_nat_neg hN0, Complex.neg_re]
    calc Chebyshev.theta N * (N : ℝ) ^ (-s.re)
        ≤ (Real.log 4 * N) * (N : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x hN0.le) (Real.rpow_nonneg hN0.le _)
      _ = Real.log 4 * (N : ℝ) ^ (1 - s.re) := by
          rw [mul_assoc]; congr 1
          have := mul_rpow_sub_one (a := 1 - s.re) hN0
          simpa [show (1 - s.re) - 1 = -s.re by ring] using this
  have hlim_int : Tendsto (fun N : ℕ => s * ∫ t in (2 : ℝ)..(N : ℝ), (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (s * ∫ t in Ioi (2 : ℝ), (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s - 1))) :=
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 2 hInt tendsto_natCast_atTop_atTop).const_mul s
  have hlim_R : Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesLE N, (Real.log p : ℂ) * ((p : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (s * ∫ t in Ioi (2 : ℝ), (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s - 1))) := by
    have hadd : Tendsto (fun N : ℕ => (Chebyshev.theta N : ℂ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (2 : ℝ)..(N : ℝ), (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s - 1))
        atTop (𝓝 (s * ∫ t in Ioi (2 : ℝ), (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s - 1))) := by
      simpa using hlim_bdry.add hlim_int
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact (habel N hN).symm
  exact tendsto_nhds_unique hlim_L hlim_R

private noncomputable def A_mellin (x₀ : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi x₀, ((E_theta t / Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)

private noncomputable def B_mellin (x₀ : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi x₀, ((E_theta t * ((Real.log t + 1) / Real.log t ^ 2) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)

private noncomputable def M_u_mellin (x₀ : ℝ) (s : ℂ) : ℂ :=
  ∫ x in Ioi x₀, (u_mertens x : ℂ) * (x : ℂ) ^ (-s)

private noncomputable def F_holo (x₀ : ℝ) (s : ℂ) : ℂ :=
  -(deriv Z₁ s / (s * Z₁ s)) - 1 / s + (∫ t in (1 : ℝ)..x₀, (t : ℂ) ^ (-s)) -
    P₂ s / s - ∫ t in (2 : ℝ)..x₀, (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s - 1)

private lemma F_holo_differentiableOn {x₀ : ℝ} (hx₀ : 2 ≤ x₀) :
    DifferentiableOn ℂ (F_holo x₀) {s : ℂ | (1 / 2 : ℝ) < s.re ∧ Z₁ s ≠ 0} := by
  intro s₀ hs₀
  have hs₀_re : (1 / 2 : ℝ) < s₀.re := hs₀.1
  have hs₀_ne : s₀ ≠ 0 := by intro h; rw [h] at hs₀_re; norm_num at hs₀_re
  have hopen_gt0 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hs₀_gt0 : (0 : ℝ) < s₀.re := by linarith
  have hZ₁_diff : DifferentiableAt ℂ Z₁ s₀ :=
    (Z₁_differentiableOn s₀ hs₀_gt0).differentiableAt (hopen_gt0.mem_nhds hs₀_gt0)
  have hZ₁_d_diff : DifferentiableAt ℂ (deriv Z₁) s₀ :=
    ((Z₁_differentiableOn.analyticOnNhd hopen_gt0).deriv s₀ hs₀_gt0).differentiableAt
  have hP₂_diff : DifferentiableAt ℂ P₂ s₀ :=
    (P₂_differentiableOn s₀ hs₀_re).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀_re)
  have hint1_diff : DifferentiableAt ℂ (fun s : ℂ => ∫ t in (1 : ℝ)..x₀, (t : ℂ) ^ (-s)) s₀ := by
    have h1x₀ : (1 : ℝ) ≤ x₀ := by linarith
    have hball : Metric.ball s₀ 1 ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ zero_lt_one
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioc (1 : ℝ) x₀))
      (F := fun (s : ℂ) (t : ℝ) => (t : ℂ) ^ (-s))
      (F' := fun (s : ℂ) (t : ℝ) => -(Complex.log t) * (t : ℂ) ^ (-s))
      (bound := fun _ : ℝ => Real.log x₀ * x₀ ^ (|s₀.re| + 1))
      hball
      (by
        filter_upwards [hball] with s _
        exact (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
          Or.inl (by simp; linarith [ht.1])).aestronglyMeasurable measurableSet_Ioc)
      ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
        Or.inl (by simp; linarith [ht.1])).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (by
        refine ((continuousOn_complex_log_ofReal fun t ht => by linarith [ht.1]).neg.mul
          (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
            Or.inl (by simp; linarith [ht.1]))).aestronglyMeasurable measurableSet_Ioc)
      (by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht s hs
        have ht1 : 1 < t := ht.1
        have ht0 : 0 < t := by linarith
        have htx : t ≤ x₀ := ht.2
        have hsre : -s.re ≤ |s₀.re| + 1 := by
          have hdist : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
          have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
          linarith [(abs_le.mp (hre.trans hdist.le)).1, neg_le_abs s₀.re]
        rw [norm_mul, norm_neg, ← Complex.ofReal_log ht0.le, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg ht1.le), norm_cpow_nat_neg ht0, Complex.neg_re]
        have hlog_le : Real.log t ≤ Real.log x₀ := Real.log_le_log ht0 htx
        have hpow_le : t ^ (-s.re) ≤ x₀ ^ (|s₀.re| + 1) :=
          (Real.rpow_le_rpow_of_exponent_le ht1.le hsre).trans
            (Real.rpow_le_rpow ht0.le htx (by positivity))
        exact mul_le_mul hlog_le hpow_le (Real.rpow_nonneg ht0.le _) (Real.log_nonneg h1x₀))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht s _
        have ht0 : 0 < t := by linarith [ht.1]
        have h1 : HasDerivAt (fun z : ℂ => -z) (-1 : ℂ) s := (hasDerivAt_id s).neg
        have h2 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ w) ((t : ℂ) ^ (-s) * Complex.log t) (-s) :=
          hasDerivAt_const_cpow_of_pos ht0 _
        exact (h2.comp s h1).congr_deriv (by ring))
    simpa only [intervalIntegral.integral_of_le h1x₀] using hd.2.differentiableAt
  have hint2_diff : DifferentiableAt ℂ (fun s : ℂ => ∫ t in (2 : ℝ)..x₀, (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s - 1)) s₀ := by
    have hball : Metric.ball s₀ 1 ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ zero_lt_one
    have hmeas_th : Measurable (fun t : ℝ => (Chebyshev.theta t : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp Chebyshev.theta_mono.measurable
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioc (2 : ℝ) x₀))
      (F := fun (s : ℂ) (t : ℝ) => (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s - 1))
      (F' := fun (s : ℂ) (t : ℝ) => (Chebyshev.theta t : ℂ) * (-(Complex.log t) * (t : ℂ) ^ (-s - 1)))
      (bound := fun _ : ℝ => Chebyshev.theta x₀ * Real.log x₀ * x₀ ^ (|s₀.re| + 1))
      hball
      (by
        filter_upwards [hball] with s _
        exact hmeas_th.aemeasurable.aestronglyMeasurable.mul
          ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
            Or.inl (by simp; linarith [ht.1])).aestronglyMeasurable measurableSet_Ioc))
      (by
        refine (integrableOn_const (C := Chebyshev.theta x₀ * x₀ ^ (|s₀.re| + 1)) (hs := measure_Ioc_lt_top.ne)).mono'
          (hmeas_th.aemeasurable.aestronglyMeasurable.mul
            ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
              Or.inl (by simp; linarith [ht.1])).aestronglyMeasurable measurableSet_Ioc)) ?_
        filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
        have ht1 : 1 < t := by linarith [ht.1]
        have ht0 : 0 < t := by linarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.theta_nonneg t),
          norm_cpow_nat_neg ht0]
        have hre : (-s₀ - 1 : ℂ).re = -s₀.re - 1 := by simp
        rw [hre]
        refine mul_le_mul (Chebyshev.theta_mono ht.2) ?_ (Real.rpow_nonneg ht0.le _) (Chebyshev.theta_nonneg x₀)
        exact (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith [neg_le_abs s₀.re])).trans
          (Real.rpow_le_rpow ht0.le ht.2 (by positivity)))
      (by
        exact hmeas_th.aemeasurable.aestronglyMeasurable.mul
          (((continuousOn_complex_log_ofReal fun t ht => by linarith [ht.1]).neg.mul
            (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
              Or.inl (by simp; linarith [ht.1]))).aestronglyMeasurable measurableSet_Ioc))
      (by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht s hs
        have ht1 : 1 < t := by linarith [ht.1]
        have ht0 : 0 < t := by linarith
        have hsre : -s.re - 1 ≤ |s₀.re| + 1 := by
          have hdist : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
          have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
          linarith [(abs_le.mp (hre.trans hdist.le)).1, neg_le_abs s₀.re]
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Chebyshev.theta_nonneg t), ← Complex.ofReal_log ht0.le, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1.le), norm_cpow_nat_neg ht0]
        have hre : (-s - 1 : ℂ).re = -s.re - 1 := by simp
        rw [hre, ← mul_assoc]
        have hpow_le : t ^ (-s.re - 1) ≤ x₀ ^ (|s₀.re| + 1) :=
          (Real.rpow_le_rpow_of_exponent_le ht1.le hsre).trans
            (Real.rpow_le_rpow ht0.le ht.2 (by positivity))
        have h1 : Chebyshev.theta t * Real.log t ≤ Chebyshev.theta x₀ * Real.log x₀ :=
          mul_le_mul (Chebyshev.theta_mono ht.2) (Real.log_le_log ht0 ht.2) (Real.log_nonneg ht1.le) (Chebyshev.theta_nonneg x₀)
        exact mul_le_mul h1 hpow_le (Real.rpow_nonneg ht0.le _) (mul_nonneg (Chebyshev.theta_nonneg x₀) (Real.log_nonneg (by linarith))))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht s _
        have ht0 : 0 < t := by linarith [ht.1]
        have h1 : HasDerivAt (fun z : ℂ => -z - 1) (-1 : ℂ) s := (hasDerivAt_id s).neg.sub_const 1
        have h2 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ w) ((t : ℂ) ^ (-s - 1) * Complex.log t) (-s - 1) :=
          hasDerivAt_const_cpow_of_pos ht0 _
        exact ((h2.comp s h1).congr_deriv (by ring)).const_mul _)
    simpa only [intervalIntegral.integral_of_le hx₀] using hd.2.differentiableAt
  have hdiff : DifferentiableAt ℂ (F_holo x₀) s₀ := by
    unfold F_holo
    refine ((((hZ₁_d_diff.div (differentiableAt_id.mul hZ₁_diff) (mul_ne_zero hs₀_ne hs₀.2)).neg.sub
      ((differentiableAt_const 1).div differentiableAt_id hs₀_ne)).add hint1_diff).sub
      (hP₂_diff.div differentiableAt_id hs₀_ne)).sub hint2_diff
  exact hdiff.differentiableWithinAt

private lemma hasDerivAt_A_mellin {x₀ : ℝ} (hx₀ : 2 ≤ x₀) {s₀ : ℂ} (hs₀ : 1 < s₀.re) :
    HasDerivAt (A_mellin x₀) (-F_holo x₀ s₀) s₀ := by
  let δ : ℝ := (s₀.re - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let σ₀ : ℝ := s₀.re - δ
  have hσ₀ : 1 < σ₀ := by dsimp [σ₀, δ]; linarith
  have hmeas_E : Measurable (fun t : ℝ => ((E_theta t / Real.log t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((Chebyshev.theta_mono.measurable.sub measurable_id).div Real.measurable_log)
  have hE_le : ∀ t : ℝ, 2 ≤ t → |E_theta t| ≤ (Real.log 4 + 1) * t := fun t ht => by
    dsimp [E_theta]
    have h1 := Chebyshev.theta_nonneg t
    have h2 := Chebyshev.theta_le_log4_mul_x (by linarith : 0 ≤ t)
    rw [abs_le]; constructor <;> linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hint_A : ∀ s ∈ Metric.ball s₀ δ,
      IntegrableOn (fun t : ℝ => ((E_theta t / Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi x₀) := by
    intro s hs
    have hsre : σ₀ < s.re := by
      have hdist : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
      dsimp [σ₀]; linarith [(abs_lt.mp (hre.trans_lt hdist)).1]
    have hdom : IntegrableOn (fun t : ℝ => (2 * (Real.log 4 + 1)) * t ^ (-σ₀)) (Ioi x₀) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -σ₀ < -1) (by linarith)).const_mul _
    refine hdom.mono' (hmeas_E.aemeasurable.aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
        Or.inl (by simp; linarith [mem_Ioi.mp ht])).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht2 : 2 ≤ t := hx₀.trans (mem_Ioi.mp ht).le
    have ht0 : 0 < t := by linarith
    have hlt : (1 / 2 : ℝ) ≤ Real.log t := hlog2.trans (Real.log_le_log (by norm_num) ht2)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < Real.log t by linarith),
      norm_cpow_nat_neg ht0]
    have hre : (-s - 1 : ℂ).re = -s.re - 1 := by simp
    rw [hre]
    have hpow : t * t ^ (-s.re - 1) = t ^ (-s.re) := mul_rpow_sub_one ht0
    calc |E_theta t| / Real.log t * t ^ (-s.re - 1)
        ≤ ((Real.log 4 + 1) * t / (1 / 2)) * t ^ (-s.re - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)
          exact div_le_div₀ (by positivity) (hE_le t ht2) (by norm_num) hlt
      _ = (2 * (Real.log 4 + 1)) * (t * t ^ (-s.re - 1)) := by ring
      _ = (2 * (Real.log 4 + 1)) * t ^ (-s.re) := by rw [hpow]
      _ ≤ (2 * (Real.log 4 + 1)) * t ^ (-σ₀) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
  have hderiv : HasDerivAt (A_mellin x₀)
      (-∫ t in Ioi x₀, (E_theta t : ℂ) * (t : ℂ) ^ (-s₀ - 1)) s₀ := by
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (s : ℂ) (t : ℝ) => ((E_theta t / Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
      (F' := fun (s : ℂ) (t : ℝ) => -((E_theta t : ℂ) * (t : ℂ) ^ (-s - 1)))
      (bound := fun t : ℝ => (Real.log 4 + 1) * t ^ (-σ₀))
      (Metric.ball_mem_nhds s₀ hδ)
      (by filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs; exact (hint_A s hs).aestronglyMeasurable)
      (hint_A s₀ (Metric.mem_ball_self hδ))
      (by
        have hmeas : Measurable (fun t : ℝ => (E_theta t : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp (Chebyshev.theta_mono.measurable.sub measurable_id)
        exact (hmeas.aemeasurable.aestronglyMeasurable.mul
          ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
            Or.inl (by simp; linarith [mem_Ioi.mp ht])).aestronglyMeasurable measurableSet_Ioi)).neg)
      (by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht s hs
        have ht2 : 2 ≤ t := hx₀.trans (mem_Ioi.mp ht).le
        have ht0 : 0 < t := by linarith
        have hsre : σ₀ < s.re := by
          have hdist : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
          have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
          dsimp [σ₀]; linarith [(abs_lt.mp (hre.trans_lt hdist)).1]
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_nat_neg ht0]
        have hre : (-s - 1 : ℂ).re = -s.re - 1 := by simp
        rw [hre]
        have hpow : t * t ^ (-s.re - 1) = t ^ (-s.re) := mul_rpow_sub_one ht0
        calc |E_theta t| * t ^ (-s.re - 1)
            ≤ ((Real.log 4 + 1) * t) * t ^ (-s.re - 1) := mul_le_mul_of_nonneg_right (hE_le t ht2) (Real.rpow_nonneg ht0.le _)
          _ = (Real.log 4 + 1) * t ^ (-s.re) := by rw [mul_assoc, hpow]
          _ ≤ (Real.log 4 + 1) * t ^ (-σ₀) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity))
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -σ₀ < -1) (by linarith)).const_mul _)
      (by
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht s _
        have ht2 : 2 ≤ t := hx₀.trans (mem_Ioi.mp ht).le
        have ht0 : 0 < t := by linarith
        have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
        have h1 : HasDerivAt (fun z : ℂ => -z - 1) (-1 : ℂ) s := (hasDerivAt_id s).neg.sub_const 1
        have h2 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ w) ((t : ℂ) ^ (-s - 1) * Complex.log t) (-s - 1) :=
          hasDerivAt_const_cpow_of_pos ht0 _
        have hc := ((h2.comp s h1).const_mul ((E_theta t / Real.log t : ℝ) : ℂ))
        refine hc.congr_deriv ?_
        rw [Complex.ofReal_div, ← Complex.ofReal_log ht0.le]
        have hltc : (Real.log t : ℂ) ≠ 0 := by exact_mod_cast hlt
        field_simp [hltc])
    have h2 := hd.2; rw [MeasureTheory.integral_neg] at h2; exact h2
  refine hderiv.congr_deriv ?_
  -- Prove ∫_{x₀}^∞ E_theta(t) t^{-s₀-1} dt = F_holo x₀ s₀
  suffices hval : (∫ t in Ioi x₀, (E_theta t : ℂ) * (t : ℂ) ^ (-s₀ - 1)) = F_holo x₀ s₀ by
    rw [hval]
  have hs₀_ne : s₀ ≠ 0 := by intro h; rw [h] at hs₀; norm_num at hs₀
  have hs₀_1 : s₀ - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hInt_th : IntegrableOn (fun t : ℝ => (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s₀ - 1)) (Ioi (2 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ => Real.log 4 * t ^ (-s₀.re)) (Ioi (2 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -s₀.re < -1) (by norm_num : (0 : ℝ) < 2)).const_mul _
    refine hdom.mono' ((Complex.continuous_ofReal.measurable.comp Chebyshev.theta_mono.measurable).aemeasurable.aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
        Or.inl (by simp; linarith [mem_Ioi.mp ht])).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.theta_nonneg t),
      norm_cpow_nat_neg ht0]
    have hre : (-s₀ - 1 : ℂ).re = -s₀.re - 1 := by simp
    rw [hre]
    calc Chebyshev.theta t * t ^ (-s₀.re - 1)
        ≤ (Real.log 4 * t) * t ^ (-s₀.re - 1) := mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x ht0.le) (Real.rpow_nonneg ht0.le _)
      _ = Real.log 4 * t ^ (-s₀.re) := by rw [mul_assoc]; congr 1; exact mul_rpow_sub_one ht0
  have hInt_t : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s₀)) (Ioi x₀) := by
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-s₀.re)) (Ioi x₀) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith)
    refine hdom.mono' ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
      Or.inl (by simp; linarith [mem_Ioi.mp ht])).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [norm_cpow_nat_neg (by linarith [mem_Ioi.mp ht])]; simp
  have hval_t : ∫ t in Ioi x₀, (t : ℂ) ^ (-s₀) = (x₀ : ℂ) ^ (1 - s₀) / (s₀ - 1) := by
    have h1s : (1 : ℂ) - s₀ ≠ 0 := by intro h; exact hs₀_1 (by linear_combination -h)
    have hd : ∀ t ∈ Ici x₀, HasDerivAt (fun x : ℝ => (x : ℂ) ^ (1 - s₀) / (1 - s₀)) ((t : ℂ) ^ (-s₀)) t := by
      intro t ht
      have ht0 : 0 < t := by linarith [mem_Ici.mp ht]
      have h1 := hasDerivAt_ofReal_cpow_const ht0 (1 - s₀)
      exact (h1.div_const (1 - s₀)).congr_deriv (by
        have : (1 : ℂ) - s₀ - 1 = -s₀ := by ring
        rw [this]; field_simp [h1s])
    have hlim0 : Tendsto (fun t : ℝ => (t : ℂ) ^ (1 - s₀) / (1 - s₀)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => t ^ (1 - s₀.re) / ‖(1 : ℂ) - s₀‖) atTop (𝓝 0) := by
        have h := tendsto_rpow_neg_atTop (by linarith : 0 < s₀.re - 1)
        simpa [show ∀ t : ℝ, t ^ (-(s₀.re - 1)) = t ^ (1 - s₀.re) by intro t; congr 1; ring] using h.div_const _
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [norm_div, norm_cpow_nat_neg (by linarith)]; simp
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd hInt_t hlim0
    rw [hftc, zero_sub]; field_simp [hs₀_1, h1s]; ring
  have hval_1x₀ : ∫ t in (1 : ℝ)..x₀, (t : ℂ) ^ (-s₀) = (1 - (x₀ : ℂ) ^ (1 - s₀)) / (s₀ - 1) := by
    have h1s : (1 : ℂ) - s₀ ≠ 0 := by intro h; exact hs₀_1 (by linear_combination -h)
    have h1x₀ : (1 : ℝ) ≤ x₀ := by linarith
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (t : ℂ) ^ (1 - s₀) / (1 - s₀)) (f' := fun t : ℝ => (t : ℂ) ^ (-s₀)) (a := 1) (b := x₀)
      (fun t ht => by
        rw [uIcc_of_le h1x₀] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        exact ((hasDerivAt_ofReal_cpow_const ht0 (1 - s₀)).div_const (1 - s₀)).congr_deriv (by
          have : (1 : ℂ) - s₀ - 1 = -s₀ := by ring
          rw [this, mul_div_cancel_left₀ _ h1s]))
      (by
        have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s₀)) (Icc 1 x₀) :=
          Complex.continuous_ofReal.continuousOn.cpow_const fun t ht => Or.inl (by simp; linarith [ht.1])
        rw [← uIcc_of_le h1x₀] at hc
        exact hc.intervalIntegrable)
    rw [h, Complex.ofReal_one, Complex.one_cpow]
    field_simp [hs₀_1, h1s]; ring
  have hsplit_E : ∫ t in Ioi x₀, (E_theta t : ℂ) * (t : ℂ) ^ (-s₀ - 1) =
      (∫ t in Ioi x₀, (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s₀ - 1)) - ∫ t in Ioi x₀, (t : ℂ) ^ (-s₀) := by
    rw [← MeasureTheory.integral_sub (hInt_th.mono_set (Ioi_subset_Ioi hx₀)) hInt_t]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (by linarith [mem_Ioi.mp ht] : t ≠ 0)
    have hpow : (t : ℂ) * (t : ℂ) ^ (-s₀ - 1) = (t : ℂ) ^ (-s₀) := cpow_mul_sub_one (by linarith [mem_Ioi.mp ht]) (-s₀)
    dsimp [E_theta]; push_cast; rw [sub_mul, hpow]
  have hsplit_th : (∫ t in Ioi x₀, (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s₀ - 1)) =
      (∫ t in Ioi (2 : ℝ), (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s₀ - 1)) -
        ∫ t in (2 : ℝ)..x₀, (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s₀ - 1) := by
    rw [intervalIntegral.integral_of_le hx₀]
    have hunion : Ioc (2 : ℝ) x₀ ∪ Ioi x₀ = Ioi (2 : ℝ) := Ioc_union_Ioi_eq_Ioi hx₀
    have hadd := MeasureTheory.setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hInt_th.mono_set Ioc_subset_Ioi_self) (hInt_th.mono_set (Ioi_subset_Ioi hx₀))
    rw [hunion] at hadd; linear_combination -hadd
  have hZ₁_deriv : deriv Z₁ s₀ / Z₁ s₀ = 1 / (s₀ - 1) + deriv riemannZeta s₀ / riemannZeta s₀ := by
    have hev : Z₁ =ᶠ[𝓝 s₀] fun z : ℂ => (z - 1) * riemannZeta z := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀] with z hz
      exact Z₁_eq_mul_riemannZeta_of_one_lt_re hz
    have hd1 : HasDerivAt (fun z : ℂ => (z - 1) * riemannZeta z)
        (1 * riemannZeta s₀ + (s₀ - 1) * deriv riemannZeta s₀) s₀ :=
      ((hasDerivAt_id s₀).sub_const 1).mul (differentiableAt_riemannZeta (sub_ne_zero.mp hs₀_1)).hasDerivAt
    have hdZ : deriv Z₁ s₀ = riemannZeta s₀ + (s₀ - 1) * deriv riemannZeta s₀ := by
      rw [hev.deriv_eq, hd1.deriv, one_mul]
    have hz_ne : riemannZeta s₀ ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs₀
    rw [hdZ, Z₁_eq_mul_riemannZeta_of_one_lt_re hs₀]
    field_simp [hs₀_1, hz_ne]
  have htsum := tsum_log_prime_cpow_eq hs₀
  have hzeta := neg_deriv_zeta_div_zeta_eq hs₀
  have hfull_th : (∫ t in Ioi (2 : ℝ), (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s₀ - 1)) =
      (-deriv riemannZeta s₀ / riemannZeta s₀ - P₂ s₀) / s₀ := by
    rw [hzeta, htsum]; field_simp [hs₀_ne]; ring
  rw [hsplit_E, hsplit_th, hfull_th, hval_t]
  unfold F_holo
  rw [hval_1x₀]
  have hZ₁_ne : Z₁ s₀ ≠ 0 := by
    rw [Z₁_eq_mul_riemannZeta_of_one_lt_re hs₀]
    exact mul_ne_zero hs₀_1 (riemannZeta_ne_zero_of_one_lt_re hs₀)
  have hZ_div : deriv Z₁ s₀ / (s₀ * Z₁ s₀) = (1 / (s₀ - 1) + deriv riemannZeta s₀ / riemannZeta s₀) / s₀ := by
    rw [← hZ₁_deriv]; field_simp [hs₀_ne, hZ₁_ne]
  rw [hZ_div]
  field_simp [hs₀_ne, hs₀_1, (riemannZeta_ne_zero_of_one_lt_re hs₀)]
  ring

private lemma hasDerivAt_B_mellin {x₀ : ℝ} (hx₀ : 2 ≤ x₀) {s₀ : ℂ} (hs₀ : 1 < s₀.re) :
    HasDerivAt (B_mellin x₀) (-F_holo x₀ s₀ - A_mellin x₀ s₀) s₀ := by
  let δ : ℝ := (s₀.re - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let σ₀ : ℝ := s₀.re - δ
  have hσ₀ : 1 < σ₀ := by dsimp [σ₀, δ]; linarith
  have hE_le : ∀ t : ℝ, 2 ≤ t → |E_theta t| ≤ (Real.log 4 + 1) * t := fun t ht => by
    dsimp [E_theta]
    rw [abs_le]; constructor <;>
      linarith [Chebyshev.theta_nonneg t, Chebyshev.theta_le_log4_mul_x (by linarith : 0 ≤ t),
        Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hmeas_coef : Measurable (fun t : ℝ => ((E_theta t * ((Real.log t + 1) / Real.log t ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((Chebyshev.theta_mono.measurable.sub measurable_id).mul
        ((Real.measurable_log.add measurable_const).div (Real.measurable_log.pow_const 2)))
  have hint_B : ∀ s ∈ Metric.ball s₀ δ,
      IntegrableOn (fun t : ℝ => ((E_theta t * ((Real.log t + 1) / Real.log t ^ 2) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi x₀) := by
    intro s hs
    have hsre : σ₀ < s.re := by
      have hdist : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
      dsimp [σ₀]; linarith [(abs_lt.mp (hre.trans_lt hdist)).1]
    have hdom : IntegrableOn (fun t : ℝ => (6 * (Real.log 4 + 1)) * t ^ (-σ₀)) (Ioi x₀) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -σ₀ < -1) (by linarith)).const_mul _
    refine hdom.mono' (hmeas_coef.aemeasurable.aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
        Or.inl (by simp; linarith [mem_Ioi.mp ht])).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht2 : 2 ≤ t := hx₀.trans (mem_Ioi.mp ht).le
    have ht0 : 0 < t := by linarith
    have hlt : (1 / 2 : ℝ) ≤ Real.log t := hlog2.trans (Real.log_le_log (by norm_num) ht2)
    have hlt0 : 0 < Real.log t := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (div_pos (by linarith) (pow_pos hlt0 2)), norm_cpow_nat_neg ht0]
    have hre : (-s - 1 : ℂ).re = -s.re - 1 := by simp
    rw [hre]
    have hfrac : (Real.log t + 1) / Real.log t ^ 2 ≤ 6 := by
      rw [div_le_iff₀ (pow_pos hlt0 2)]; nlinarith
    have hpow : t * t ^ (-s.re - 1) = t ^ (-s.re) := mul_rpow_sub_one ht0
    calc |E_theta t| * ((Real.log t + 1) / Real.log t ^ 2) * t ^ (-s.re - 1)
        ≤ ((Real.log 4 + 1) * t) * 6 * t ^ (-s.re - 1) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (hE_le t ht2) hfrac (by positivity) (by positivity))
            (Real.rpow_nonneg ht0.le _)
      _ = (6 * (Real.log 4 + 1)) * (t * t ^ (-s.re - 1)) := by ring
      _ = (6 * (Real.log 4 + 1)) * t ^ (-s.re) := by rw [hpow]
      _ ≤ (6 * (Real.log 4 + 1)) * t ^ (-σ₀) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
  have hInt_E : IntegrableOn (fun t : ℝ => (E_theta t : ℂ) * (t : ℂ) ^ (-s₀ - 1)) (Ioi x₀) := by
    have hdom : IntegrableOn (fun t : ℝ => (Real.log 4 + 1) * t ^ (-s₀.re)) (Ioi x₀) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -s₀.re < -1) (by linarith)).const_mul _
    refine hdom.mono' ((Complex.continuous_ofReal.measurable.comp (Chebyshev.theta_mono.measurable.sub measurable_id)).aemeasurable.aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
        Or.inl (by simp; linarith [mem_Ioi.mp ht])).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht2 : 2 ≤ t := hx₀.trans (mem_Ioi.mp ht).le
    have ht0 : 0 < t := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_nat_neg ht0]
    have hre : (-s₀ - 1 : ℂ).re = -s₀.re - 1 := by simp
    rw [hre]
    calc |E_theta t| * t ^ (-s₀.re - 1) ≤ (Real.log 4 + 1) * t * t ^ (-s₀.re - 1) :=
          mul_le_mul_of_nonneg_right (hE_le t ht2) (Real.rpow_nonneg ht0.le _)
      _ = (Real.log 4 + 1) * t ^ (-s₀.re) := by
          rw [mul_assoc]; congr 1; exact mul_rpow_sub_one ht0
  have hInt_El : IntegrableOn (fun t : ℝ => ((E_theta t / Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-s₀ - 1)) (Ioi x₀) := by
    have hdom : IntegrableOn (fun t : ℝ => (2 * (Real.log 4 + 1)) * t ^ (-s₀.re)) (Ioi x₀) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -s₀.re < -1) (by linarith)).const_mul _
    refine hdom.mono' ((Complex.continuous_ofReal.measurable.comp ((Chebyshev.theta_mono.measurable.sub measurable_id).div Real.measurable_log)).aemeasurable.aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
        Or.inl (by simp; linarith [mem_Ioi.mp ht])).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht2 : 2 ≤ t := hx₀.trans (mem_Ioi.mp ht).le
    have ht0 : 0 < t := by linarith
    have hlt : (1 / 2 : ℝ) ≤ Real.log t := hlog2.trans (Real.log_le_log (by norm_num) ht2)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < Real.log t by linarith),
      norm_cpow_nat_neg ht0]
    have hre : (-s₀ - 1 : ℂ).re = -s₀.re - 1 := by simp
    rw [hre]
    calc |E_theta t| / Real.log t * t ^ (-s₀.re - 1)
        ≤ ((Real.log 4 + 1) * t / (1 / 2)) * t ^ (-s₀.re - 1) :=
          mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) (hE_le t ht2) (by norm_num) hlt) (Real.rpow_nonneg ht0.le _)
      _ = (2 * (Real.log 4 + 1)) * t ^ (-s₀.re) := by
          have hpow : t * t ^ (-s₀.re - 1) = t ^ (-s₀.re) := mul_rpow_sub_one ht0
          calc (Real.log 4 + 1) * t / (1 / 2) * t ^ (-s₀.re - 1)
              = (2 * (Real.log 4 + 1)) * (t * t ^ (-s₀.re - 1)) := by ring
            _ = (2 * (Real.log 4 + 1)) * t ^ (-s₀.re) := by rw [hpow]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (s : ℂ) (t : ℝ) => ((E_theta t * ((Real.log t + 1) / Real.log t ^ 2) : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
    (F' := fun (s : ℂ) (t : ℝ) => -((E_theta t : ℂ) * (t : ℂ) ^ (-s - 1)) - ((E_theta t / Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
    (bound := fun t : ℝ => (3 * (Real.log 4 + 1)) * t ^ (-σ₀))
    (Metric.ball_mem_nhds s₀ hδ)
    (by filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs; exact (hint_B s hs).aestronglyMeasurable)
    (hint_B s₀ (Metric.mem_ball_self hδ))
    (hInt_E.aestronglyMeasurable.neg.sub hInt_El.aestronglyMeasurable)
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht s hs
      have ht2 : 2 ≤ t := hx₀.trans (mem_Ioi.mp ht).le
      have ht0 : 0 < t := by linarith
      have hlt : (1 / 2 : ℝ) ≤ Real.log t := hlog2.trans (Real.log_le_log (by norm_num) ht2)
      have hsre : σ₀ < s.re := by
        have hdist : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
        dsimp [σ₀]; linarith [(abs_lt.mp (hre.trans_lt hdist)).1]
      have hre : (-s - 1 : ℂ).re = -s.re - 1 := by simp
      have hpow : t * t ^ (-s.re - 1) = t ^ (-s.re) := mul_rpow_sub_one ht0
      have h1 : ‖-((E_theta t : ℂ) * (t : ℂ) ^ (-s - 1))‖ ≤ (Real.log 4 + 1) * t ^ (-σ₀) := by
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_nat_neg ht0, hre]
        calc |E_theta t| * t ^ (-s.re - 1) ≤ (Real.log 4 + 1) * t * t ^ (-s.re - 1) :=
              mul_le_mul_of_nonneg_right (hE_le t ht2) (Real.rpow_nonneg ht0.le _)
          _ = (Real.log 4 + 1) * t ^ (-s.re) := by rw [mul_assoc, hpow]
          _ ≤ (Real.log 4 + 1) * t ^ (-σ₀) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
      have h2 : ‖((E_theta t / Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ ≤ (2 * (Real.log 4 + 1)) * t ^ (-σ₀) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < Real.log t by linarith),
          norm_cpow_nat_neg ht0, hre]
        calc |E_theta t| / Real.log t * t ^ (-s.re - 1)
            ≤ ((Real.log 4 + 1) * t / (1 / 2)) * t ^ (-s.re - 1) :=
              mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) (hE_le t ht2) (by norm_num) hlt) (Real.rpow_nonneg ht0.le _)
          _ = (2 * (Real.log 4 + 1)) * t ^ (-s.re) := by
              calc (Real.log 4 + 1) * t / (1 / 2) * t ^ (-s.re - 1)
                  = (2 * (Real.log 4 + 1)) * (t * t ^ (-s.re - 1)) := by ring
                _ = (2 * (Real.log 4 + 1)) * t ^ (-s.re) := by rw [hpow]
          _ ≤ (2 * (Real.log 4 + 1)) * t ^ (-σ₀) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
      calc ‖-((E_theta t : ℂ) * (t : ℂ) ^ (-s - 1)) - ((E_theta t / Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
          ≤ ‖-((E_theta t : ℂ) * (t : ℂ) ^ (-s - 1))‖ + ‖((E_theta t / Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ := norm_sub_le _ _
        _ ≤ (Real.log 4 + 1) * t ^ (-σ₀) + (2 * (Real.log 4 + 1)) * t ^ (-σ₀) := add_le_add h1 h2
        _ = (3 * (Real.log 4 + 1)) * t ^ (-σ₀) := by ring)
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -σ₀ < -1) (by linarith)).const_mul _)
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht s _
      have ht2 : 2 ≤ t := hx₀.trans (mem_Ioi.mp ht).le
      have ht0 : 0 < t := by linarith
      have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
      have h1 : HasDerivAt (fun z : ℂ => -z - 1) (-1 : ℂ) s := (hasDerivAt_id s).neg.sub_const 1
      have h2 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ w) ((t : ℂ) ^ (-s - 1) * Complex.log t) (-s - 1) :=
        hasDerivAt_const_cpow_of_pos ht0 _
      have hc := ((h2.comp s h1).const_mul ((E_theta t * ((Real.log t + 1) / Real.log t ^ 2) : ℝ) : ℂ))
      refine hc.congr_deriv ?_
      rw [← Complex.ofReal_log ht0.le]
      push_cast
      have hltc : (Real.log t : ℂ) ≠ 0 := by exact_mod_cast hlt
      field_simp [hltc]; ring)
  have hderivA := hasDerivAt_A_mellin hx₀ hs₀
  -- Wait: we also need ∫ E_theta(t) t^{-s₀-1} dt = F_holo x₀ s₀; extract it by comparing deriv A_mellin!
  have hInt_E_eq : (∫ t in Ioi x₀, (E_theta t : ℂ) * (t : ℂ) ^ (-s₀ - 1)) = F_holo x₀ s₀ := by
    -- Re-use the same derivative argument: A_mellin' s₀ = -∫ E_theta(t) t^{-s₀-1} dt = -F_holo x₀ s₀
    have hA_d : HasDerivAt (A_mellin x₀) (-∫ t in Ioi x₀, (E_theta t : ℂ) * (t : ℂ) ^ (-s₀ - 1)) s₀ := by
      have hdA := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun (s : ℂ) (t : ℝ) => ((E_theta t / Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1))
        (F' := fun (s : ℂ) (t : ℝ) => -((E_theta t : ℂ) * (t : ℂ) ^ (-s - 1)))
        (bound := fun t : ℝ => (Real.log 4 + 1) * t ^ (-σ₀))
        (Metric.ball_mem_nhds s₀ hδ)
        (by
          filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
          exact (Complex.continuous_ofReal.measurable.comp ((Chebyshev.theta_mono.measurable.sub measurable_id).div Real.measurable_log)).aemeasurable.aestronglyMeasurable.mul
            ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
              Or.inl (by simp; linarith [mem_Ioi.mp ht])).aestronglyMeasurable measurableSet_Ioi))
        hInt_El
        hInt_E.aestronglyMeasurable.neg
        (by
          filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht s hs
          have ht2 : 2 ≤ t := hx₀.trans (mem_Ioi.mp ht).le
          have ht0 : 0 < t := by linarith
          have hsre : σ₀ < s.re := by
            have hdist : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
            have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
            dsimp [σ₀]; linarith [(abs_lt.mp (hre.trans_lt hdist)).1]
          rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_nat_neg ht0]
          have hre : (-s - 1 : ℂ).re = -s.re - 1 := by simp
          rw [hre]
          calc |E_theta t| * t ^ (-s.re - 1) ≤ (Real.log 4 + 1) * t * t ^ (-s.re - 1) :=
                mul_le_mul_of_nonneg_right (hE_le t ht2) (Real.rpow_nonneg ht0.le _)
            _ = (Real.log 4 + 1) * t ^ (-s.re) := by rw [mul_assoc]; congr 1; exact mul_rpow_sub_one ht0
            _ ≤ (Real.log 4 + 1) * t ^ (-σ₀) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity))
        ((integrableOn_Ioi_rpow_of_lt (by linarith : -σ₀ < -1) (by linarith)).const_mul _)
        (by
          filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht s _
          have ht2 : 2 ≤ t := hx₀.trans (mem_Ioi.mp ht).le
          have ht0 : 0 < t := by linarith
          have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
          have h1 : HasDerivAt (fun z : ℂ => -z - 1) (-1 : ℂ) s := (hasDerivAt_id s).neg.sub_const 1
          have h2 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ w) ((t : ℂ) ^ (-s - 1) * Complex.log t) (-s - 1) :=
            hasDerivAt_const_cpow_of_pos ht0 _
          refine ((h2.comp s h1).const_mul ((E_theta t / Real.log t : ℝ) : ℂ)).congr_deriv ?_
          rw [Complex.ofReal_div, ← Complex.ofReal_log ht0.le]
          have hltc : (Real.log t : ℂ) ≠ 0 := by exact_mod_cast hlt
          field_simp [hltc])
      have h2 := hdA.2; rw [MeasureTheory.integral_neg] at h2; exact h2
    have hu := hA_d.unique hderivA
    exact neg_inj.mp hu
  refine hd.2.congr_deriv ?_
  rw [MeasureTheory.integral_sub (f := fun t : ℝ => -((E_theta t : ℂ) * (t : ℂ) ^ (-s₀ - 1))) hInt_E.neg hInt_El,
    MeasureTheory.integral_neg, hInt_E_eq]
  rfl

private lemma M_u_mellin_eq {C : ℝ} (hC : 0 ≤ C)
    (hH1 : ∀ x ≥ (2 : ℝ), |E_theta x| ≤ C * x / Real.log x ^ 2)
    {x₀ : ℝ} (hx₀ : 2 ≤ x₀) {s : ℂ} (hs : 1 < s.re) :
    M_u_mellin x₀ s = (B_mellin x₀ s - (x₀ : ℂ) ^ (1 - s) * B_mellin x₀ 1) / (s - 1) := by
  have hs1 : s - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1s : (1 : ℂ) - s ≠ 0 := by intro h; exact hs1 (by linear_combination -h)
  let g (t : ℝ) : ℝ := E_theta t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))
  have hg_int : IntegrableOn g (Ioi x₀) := mertens_integrableOn hC hH1 hx₀
  let F (x t : ℝ) : ℂ := if x < t then -((g t : ℝ) : ℂ) * (x : ℂ) ^ (-s) else 0
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict (Ioi x₀)).prod (volume.restrict (Ioi x₀))) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := isOpen_lt continuous_fst continuous_snd |>.measurableSet
    have hmeas_g : Measurable (fun t : ℝ => -((g t : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp ((Chebyshev.theta_mono.measurable.sub measurable_id).mul
        ((Real.measurable_log.add measurable_const).div ((measurable_id.pow_const 2).mul (Real.measurable_log.pow_const 2))))).neg
    have hmeas_x : AEStronglyMeasurable (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (-s))
        ((volume.restrict (Ioi x₀)).prod (volume.restrict (Ioi x₀))) := by
      have h1 : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (-s)) (volume.restrict (Ioi x₀)) :=
        (Complex.continuous_ofReal.continuousOn.cpow_const fun x hx =>
          Or.inl (by simp; linarith [mem_Ioi.mp hx])).aestronglyMeasurable measurableSet_Ioi
      exact h1.comp_fst
    have hprod_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => -((g p.2 : ℝ) : ℂ) * (p.1 : ℂ) ^ (-s))
        ((volume.restrict (Ioi x₀)).prod (volume.restrict (Ioi x₀))) :=
      (hmeas_g.comp measurable_snd).aemeasurable.aestronglyMeasurable.mul hmeas_x
    have heq : Function.uncurry F = {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p : ℝ × ℝ => -((g p.2 : ℝ) : ℂ) * (p.1 : ℂ) ^ (-s)) := by
      ext ⟨x, t⟩; simp [F, Set.indicator]
    rw [heq]
    exact hprod_meas.indicator hset
  have hF_prod : Integrable (Function.uncurry F) ((volume.restrict (Ioi x₀)).prod (volume.restrict (Ioi x₀))) := by
    rw [integrable_prod_iff' hF_meas]
    have hIx : IntegrableOn (fun x : ℝ => x ^ (-s.re)) (Ioi x₀) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) (by linarith)
    constructor
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t _
      have hFx_meas : AEStronglyMeasurable (fun x : ℝ => F x t) (volume.restrict (Ioi x₀)) := by
        have h1 : AEStronglyMeasurable (fun x : ℝ => -((g t : ℝ) : ℂ) * (x : ℂ) ^ (-s)) (volume.restrict (Ioi x₀)) :=
          (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.cpow_const fun x hx =>
            Or.inl (by simp; linarith [mem_Ioi.mp hx]))).aestronglyMeasurable measurableSet_Ioi
        have heq : (fun x : ℝ => F x t) = (Iio t).indicator (fun x : ℝ => -((g t : ℝ) : ℂ) * (x : ℂ) ^ (-s)) := by
          ext x; simp [F, Set.indicator]
        rw [heq]; exact h1.indicator measurableSet_Iio
      refine (hIx.const_mul |g t|).mono' hFx_meas ?_
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
        have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
        dsimp [F]; split_ifs
        · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_cpow_nat_neg hx0, Complex.neg_re]
        · rw [norm_zero]; exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hx0.le _)
    · refine (hg_int.norm.const_mul (∫ x in Ioi x₀, x ^ (-s.re))).mono' ?_ ?_
      · exact hF_meas.norm.prod_swap.integral_prod_right'
      · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t _
        have hFx_meas : AEStronglyMeasurable (fun x : ℝ => F x t) (volume.restrict (Ioi x₀)) := by
          have h1 : AEStronglyMeasurable (fun x : ℝ => -((g t : ℝ) : ℂ) * (x : ℂ) ^ (-s)) (volume.restrict (Ioi x₀)) :=
            (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.cpow_const fun x hx =>
              Or.inl (by simp; linarith [mem_Ioi.mp hx]))).aestronglyMeasurable measurableSet_Ioi
          have heq : (fun x : ℝ => F x t) = (Iio t).indicator (fun x : ℝ => -((g t : ℝ) : ℂ) * (x : ℂ) ^ (-s)) := by
            ext x; simp [F, Set.indicator]
          rw [heq]; exact h1.indicator measurableSet_Iio
        have hnn : 0 ≤ ∫ x in Ioi x₀, ‖F x t‖ := integral_nonneg fun _ => norm_nonneg _
        change ‖∫ x in Ioi x₀, ‖F x t‖‖ ≤ (∫ x in Ioi x₀, x ^ (-s.re)) * ‖g t‖
        rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, mul_comm]
        calc ∫ x in Ioi x₀, ‖F x t‖
            ≤ ∫ x in Ioi x₀, |g t| * x ^ (-s.re) := by
              refine integral_mono_ae ?_ (hIx.const_mul |g t|) ?_
              · refine (hIx.const_mul |g t|).mono' hFx_meas.norm ?_
                filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
                have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
                dsimp [F]; split_ifs
                · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_cpow_nat_neg hx0, Complex.neg_re]
                · rw [norm_zero]; exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hx0.le _)
              · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
                have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
                dsimp [F]; split_ifs
                · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_cpow_nat_neg hx0, Complex.neg_re]
                · rw [norm_zero]; exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hx0.le _)
          _ = |g t| * ∫ x in Ioi x₀, x ^ (-s.re) := MeasureTheory.integral_const_mul _ _
  have hswap := MeasureTheory.integral_integral_swap hF_prod
  have hL : ∫ x in Ioi x₀, ∫ t in Ioi x₀, F x t = M_u_mellin x₀ s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx_ge : x₀ < x := mem_Ioi.mp hx
    have hinner : ∫ t in Ioi x₀, F x t = (∫ t in Ioi x, -((g t : ℝ) : ℂ)) * (x : ℂ) ^ (-s) := by
      have heq : ∫ t in Ioi x₀, F x t = ∫ t in Ioi x₀, (Ioi x).indicator (fun t => -((g t : ℝ) : ℂ) * (x : ℂ) ^ (-s)) t := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        simp [F, Set.indicator]
      rw [heq, setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hx_ge.le),
        MeasureTheory.integral_mul_const]
    rw [hinner, MeasureTheory.integral_neg]
    congr 1
    have hof : (∫ a in Ioi x, (g a : ℂ)) = ((∫ a in Ioi x, g a : ℝ) : ℂ) := integral_ofReal
    rw [hof, ← Complex.ofReal_neg]
    rfl
  have hR : ∫ t in Ioi x₀, ∫ x in Ioi x₀, F x t =
      (B_mellin x₀ s - (x₀ : ℂ) ^ (1 - s) * B_mellin x₀ 1) / (s - 1) := by
    have hinner : ∀ t ∈ Ioi x₀, ∫ x in Ioi x₀, F x t =
        ((g t : ℝ) : ℂ) * ((t : ℂ) ^ (1 - s) - (x₀ : ℂ) ^ (1 - s)) / (s - 1) := by
      intro t ht
      have hxt : x₀ < t := mem_Ioi.mp ht
      have heq : ∫ x in Ioi x₀, F x t = ∫ x in Ioi x₀, (Iio t).indicator (fun x => -((g t : ℝ) : ℂ) * (x : ℂ) ^ (-s)) x := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        simp [F, Set.indicator]
      rw [heq, setIntegral_indicator measurableSet_Iio, show Ioi x₀ ∩ Iio t = Ioo x₀ t from rfl,
        MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hxt.le,
        intervalIntegral.integral_const_mul]
      have hint_x : ∫ x in x₀..t, (x : ℂ) ^ (-s) = ((t : ℂ) ^ (1 - s) - (x₀ : ℂ) ^ (1 - s)) / (1 - s) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ => (x : ℂ) ^ (1 - s) / (1 - s)) (f' := fun x : ℝ => (x : ℂ) ^ (-s)) (a := x₀) (b := t)
          (fun x hx => by
            rw [uIcc_of_le hxt.le] at hx
            have hx0 : 0 < x := by linarith [hx.1]
            exact ((hasDerivAt_ofReal_cpow_const hx0 (1 - s)).div_const (1 - s)).congr_deriv (by
              have : (1 : ℂ) - s - 1 = -s := by ring
              rw [this, mul_div_cancel_left₀ _ h1s]))
          (by
            have hc : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Icc x₀ t) :=
              Complex.continuous_ofReal.continuousOn.cpow_const fun x hx => Or.inl (by simp; linarith [hx.1])
            rw [← uIcc_of_le hxt.le] at hc
            exact hc.intervalIntegrable)
        rw [h, sub_div]
      rw [hint_x]; field_simp [hs1, h1s]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, MeasureTheory.integral_div]
    have h1 : IntegrableOn (fun t : ℝ => ((g t : ℝ) : ℂ) * (t : ℂ) ^ (1 - s)) (Ioi x₀) := by
      refine (hg_int.norm.const_mul (x₀ ^ (1 - s.re))).mono'
        ((Complex.continuous_ofReal.measurable.comp ((Chebyshev.theta_mono.measurable.sub measurable_id).mul
          ((Real.measurable_log.add measurable_const).div ((measurable_id.pow_const 2).mul (Real.measurable_log.pow_const 2))))).aemeasurable.aestronglyMeasurable.mul
          ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
            Or.inl (by simp; linarith [mem_Ioi.mp ht])).aestronglyMeasurable measurableSet_Ioi)) ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
      rw [norm_mul, Complex.norm_real, norm_cpow_nat_neg ht0]
      have hre : (1 - s : ℂ).re = 1 - s.re := by simp
      rw [hre, mul_comm (x₀ ^ (1 - s.re))]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (mem_Ioi.mp ht).le (by linarith)
    have h2 : IntegrableOn (fun t : ℝ => ((g t : ℝ) : ℂ) * (x₀ : ℂ) ^ (1 - s)) (Ioi x₀) :=
      hg_int.ofReal.mul_const _
    have hsub_eq : (fun t : ℝ => ((g t : ℝ) : ℂ) * ((t : ℂ) ^ (1 - s) - (x₀ : ℂ) ^ (1 - s))) =
        fun t : ℝ => ((g t : ℝ) : ℂ) * (t : ℂ) ^ (1 - s) - ((g t : ℝ) : ℂ) * (x₀ : ℂ) ^ (1 - s) := by
      ext t; ring
    rw [hsub_eq, MeasureTheory.integral_sub h1 h2, MeasureTheory.integral_mul_const, mul_comm _ ((x₀ : ℂ) ^ (1 - s))]
    congr 1; congr 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have hpow : (t : ℂ) ^ (1 - s) / (t : ℂ) ^ (2 : ℕ) = (t : ℂ) ^ (-s - 1) := by
        rw [← Complex.cpow_natCast, div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.cpow_add _ _ htc]
        congr 1; push_cast; ring
      dsimp [g]; push_cast
      rw [← hpow]; field_simp [htc]
    · congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have hpow : (t : ℂ) ^ (-(1 : ℂ) - 1) = ((t : ℂ) ^ (2 : ℕ))⁻¹ := by
        rw [show (-(1 : ℂ) - 1) = -(2 : ℕ) by push_cast; ring, Complex.cpow_neg, Complex.cpow_natCast]
      dsimp [g]; push_cast
      rw [hpow]; field_simp [htc]
  rw [← hL, hswap, hR]

private lemma B_mellin_tendsto_one {C : ℝ} (hC : 0 ≤ C)
    (hH1 : ∀ x ≥ (2 : ℝ), |E_theta x| ≤ C * x / Real.log x ^ 2) {x₀ : ℝ} (hx₀ : 2 ≤ x₀) :
    Tendsto (fun σ : ℝ => B_mellin x₀ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (B_mellin x₀ 1)) := by
  have hdom : IntegrableOn (fun t : ℝ => (3 * C) * (1 / (t * Real.log t ^ 3))) (Ioi x₀) :=
    (integrableOn_inv_mul_log_pow hx₀ (k := 3) (by omega)).const_mul (3 * C)
  have hmeas_coef : Measurable (fun t : ℝ => ((E_theta t * ((Real.log t + 1) / Real.log t ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((Chebyshev.theta_mono.measurable.sub measurable_id).mul
        ((Real.measurable_log.add measurable_const).div (Real.measurable_log.pow_const 2)))
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hdom ?_
  · filter_upwards [self_mem_nhdsWithin] with σ _
    exact hmeas_coef.aemeasurable.aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
        Or.inl (by simp; linarith [mem_Ioi.mp ht])).aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht2 : 2 ≤ t := hx₀.trans (mem_Ioi.mp ht).le
    have ht0 : 0 < t := by linarith
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlt : (1 / 2 : ℝ) ≤ Real.log t := hlog2.trans (Real.log_le_log (by norm_num) ht2)
    have hlt0 : 0 < Real.log t := by linarith
    have hσ1 : 1 < σ := mem_Ioi.mp hσ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (div_pos (by linarith) (pow_pos hlt0 2)), norm_cpow_nat_neg ht0]
    have hre : (-(σ : ℂ) - 1).re = -σ - 1 := by simp
    rw [hre]
    have hpow_le : t ^ (-σ - 1) ≤ t ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have ht2_eq : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by rw [Real.rpow_neg ht0.le, Real.rpow_two]
    calc |E_theta t| * ((Real.log t + 1) / Real.log t ^ 2) * t ^ (-σ - 1)
        ≤ (C * t / Real.log t ^ 2) * ((Real.log t + 1) / Real.log t ^ 2) * (t ^ 2)⁻¹ := by
          rw [← ht2_eq]
          exact mul_le_mul (mul_le_mul_of_nonneg_right (hH1 t ht2) (by positivity)) hpow_le
            (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = C * ((Real.log t + 1) / Real.log t) * (1 / (t * Real.log t ^ 3)) := by
          field_simp [ht0.ne', hlt0.ne']
      _ ≤ (3 * C) * (1 / (t * Real.log t ^ 3)) := by
          have hfrac : (Real.log t + 1) / Real.log t ≤ 3 := by rw [div_le_iff₀ hlt0]; linarith
          exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
    have hc : ContinuousAt (fun σ : ℝ => ((E_theta t * ((Real.log t + 1) / Real.log t ^ 2) : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)) 1 := by
      refine continuousAt_const.mul ?_
      exact continuousAt_const.cpow ((Complex.continuous_ofReal.continuousAt.neg).sub continuousAt_const)
        (Or.inl (by simp [ht0]))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma M_mellin_extension_near_real {C : ℝ} (hC : 0 ≤ C)
    (hH1 : ∀ x ≥ (2 : ℝ), |E_theta x| ≤ C * x / Real.log x ^ 2)
    {x₀ : ℝ} (hx₀ : 2 ≤ x₀) {σ₁ : ℝ} (hσ₁ : 1 / 2 < σ₁) (hσ₁_lt : σ₁ < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M_ext : ℂ → ℂ,
      DifferentiableOn ℂ M_ext (Ioo σ₁ 3 ×ℂ Ioo (-δ) δ) ∧
      ∀ s ∈ Ioo σ₁ 3 ×ℂ Ioo (-δ) δ, 1 < s.re →
        M_ext s = 12 * (x₀ : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2) - M_u_mellin x₀ s := by
  -- Compactness of [σ₁, 3] × {0} inside {s | 1/2 < s.re ∧ Z₁ s ≠ 0}
  have hopen_U : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re ∧ Z₁ s ≠ 0} := by
    have h1 : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : ContinuousOn Z₁ {s : ℂ | (1 / 2 : ℝ) < s.re} :=
      (Z₁_differentiableOn.mono fun s hs => show (0 : ℝ) < s.re by linarith [show (1 / 2 : ℝ) < s.re from hs]).continuousOn
    have h3 : IsOpen ({s : ℂ | (1 / 2 : ℝ) < s.re} ∩ Z₁ ⁻¹' {0}ᶜ) :=
      h2.isOpen_inter_preimage h1 isOpen_compl_singleton
    simpa [Set.inter_def, Set.mem_preimage] using h3
  have hcomp_seg : IsCompact ((fun t : ℝ => (t : ℂ)) '' Icc σ₁ 3) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hsub_seg : (fun t : ℝ => (t : ℂ)) '' Icc σ₁ 3 ⊆ {s : ℂ | (1 / 2 : ℝ) < s.re ∧ Z₁ s ≠ 0} := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨by simp; linarith [ht.1], Z₁_real_ne_zero (by linarith [ht.1])⟩
  obtain ⟨δ₀, hδ₀, hthick⟩ := hcomp_seg.exists_thickening_subset_open hopen_U hsub_seg
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := by positivity
  let R : Set ℂ := Ioo σ₁ 3 ×ℂ Ioo (-δ) δ
  have hR_sub : R ⊆ {s : ℂ | (1 / 2 : ℝ) < s.re ∧ Z₁ s ≠ 0} := by
    intro s hs
    refine hthick ?_
    rw [Metric.mem_thickening_iff]
    refine ⟨(s.re : ℂ), ⟨s.re, ⟨hs.1.1.le, hs.1.2.le⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hdiff : s - (s.re : ℂ) = (s.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have : |s.im| < δ := abs_lt.mpr hs.2
    dsimp [δ] at this; linarith
  have h2R : (2 : ℂ) ∈ R := ⟨⟨by simp; linarith, by simp; norm_num⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  have hF_diff : DifferentiableOn ℂ (fun s => -F_holo x₀ s) R :=
    ((F_holo_differentiableOn hx₀).mono hR_sub).neg
  obtain ⟨A₀, hA₀_2, hA₀_d⟩ := exists_antideriv_on_rect (by linarith : σ₁ < 3) (by linarith : -δ < δ) 2 h2R hF_diff
  let A_ext (s : ℂ) : ℂ := A₀ s + A_mellin x₀ 2
  have hA_ext_d : ∀ s ∈ R, HasDerivAt A_ext (-F_holo x₀ s) s := fun s hs =>
    (hA₀_d s hs).add_const _
  let R_ov : Set ℂ := Ioo 1 3 ×ℂ Ioo (-δ) δ
  have hR_ov_sub : R_ov ⊆ R := fun s hs => ⟨⟨hσ₁_lt.trans hs.1.1, hs.1.2⟩, hs.2⟩
  have hR_ov_gt1 : ∀ s ∈ R_ov, 1 < s.re := fun s hs => hs.1.1
  have h2_ov : (2 : ℂ) ∈ R_ov := ⟨⟨by simp, by simp; norm_num⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  have hA_eq : ∀ s ∈ R_ov, A_ext s = A_mellin x₀ s := by
    have hopen : IsOpen R_ov := isOpen_Ioo.reProdIm isOpen_Ioo
    have hconv : Convex ℝ R_ov := convex_reProdIm_Ioo 1 3 (-δ) δ
    intro s hs
    have h : A_ext s - A_mellin x₀ s = A_ext 2 - A_mellin x₀ 2 :=
      hopen.is_const_of_deriv_eq_zero hconv.isPreconnected
      (f := fun s => A_ext s - A_mellin x₀ s)
      (fun s hs => ((hA_ext_d s (hR_ov_sub hs)).fun_sub (hasDerivAt_A_mellin hx₀ (hR_ov_gt1 s hs))).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [((hA_ext_d s (hR_ov_sub hs)).fun_sub (hasDerivAt_A_mellin hx₀ (hR_ov_gt1 s hs))).deriv, sub_self]; rfl)
      hs h2_ov
    have h0 : A_ext 2 - A_mellin x₀ 2 = 0 := by simp [A_ext, hA₀_2]
    exact sub_eq_zero.mp (h.trans h0)
  have hB_rhs_diff : DifferentiableOn ℂ (fun s => -F_holo x₀ s - A_ext s) R :=
    hF_diff.sub (fun s hs => (hA_ext_d s hs).differentiableAt.differentiableWithinAt)
  obtain ⟨B₀, hB₀_2, hB₀_d⟩ := exists_antideriv_on_rect (by linarith : σ₁ < 3) (by linarith : -δ < δ) 2 h2R hB_rhs_diff
  let B_ext (s : ℂ) : ℂ := B₀ s + B_mellin x₀ 2
  have hB_ext_d : ∀ s ∈ R, HasDerivAt B_ext (-F_holo x₀ s - A_ext s) s := fun s hs =>
    (hB₀_d s hs).add_const _
  have hB_eq : ∀ s ∈ R_ov, B_ext s = B_mellin x₀ s := by
    have hopen : IsOpen R_ov := isOpen_Ioo.reProdIm isOpen_Ioo
    have hconv : Convex ℝ R_ov := convex_reProdIm_Ioo 1 3 (-δ) δ
    intro s hs
    have h : B_ext s - B_mellin x₀ s = B_ext 2 - B_mellin x₀ 2 :=
      hopen.is_const_of_deriv_eq_zero hconv.isPreconnected
      (f := fun s => B_ext s - B_mellin x₀ s)
      (fun s hs => ((hB_ext_d s (hR_ov_sub hs)).fun_sub (hasDerivAt_B_mellin hx₀ (hR_ov_gt1 s hs))).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [((hB_ext_d s (hR_ov_sub hs)).fun_sub (hasDerivAt_B_mellin hx₀ (hR_ov_gt1 s hs))).deriv, hA_eq s hs, sub_self]; rfl)
      hs h2_ov
    have h0 : B_ext 2 - B_mellin x₀ 2 = 0 := by simp [B_ext, hB₀_2]
    exact sub_eq_zero.mp (h.trans h0)
  -- Define M_u_ext on R: if σ₁ < 1 then 1 ∈ R so use dslope; else 1 ∉ R so divide directly!
  let g (s : ℂ) : ℂ := B_ext s - (x₀ : ℂ) ^ (1 - s) * B_mellin x₀ 1
  have hg_diff : DifferentiableOn ℂ g R := by
    intro s hs
    have hcp : HasDerivAt (fun z : ℂ => (x₀ : ℂ) ^ (1 - z)) (-((x₀ : ℂ) ^ (1 - s) * Complex.log x₀)) s := by
      have h1 : HasDerivAt (fun z : ℂ => 1 - z) (-1 : ℂ) s := (hasDerivAt_id s).const_sub 1
      have h2 : HasDerivAt (fun w : ℂ => (x₀ : ℂ) ^ w) ((x₀ : ℂ) ^ (1 - s) * Complex.log x₀) (1 - s) :=
        hasDerivAt_const_cpow_of_pos (by linarith : (0 : ℝ) < x₀) _
      exact (h2.comp s h1).congr_deriv (by ring)
    exact ((hB_ext_d s hs).sub (hcp.mul_const _)).differentiableAt.differentiableWithinAt
  let M_u_ext : ℂ → ℂ := dslope g 1
  have h1R : (1 : ℂ) ∈ R := ⟨⟨by simp; exact hσ₁_lt, by simp⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  have hR_open : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
  have hMu_diff : DifferentiableOn ℂ M_u_ext R :=
    (Complex.differentiableOn_dslope (hR_open.mem_nhds h1R)).mpr hg_diff
  have hg1 : g 1 = 0 := by
    have hB_cont : ContinuousAt B_ext 1 := (hB_ext_d 1 h1R).continuousAt
    have hL : Tendsto (fun σ : ℝ => B_ext (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (B_ext 1)) := by
      have h1 : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
      exact hB_cont.tendsto.comp h1
    have hR_lim : Tendsto (fun σ : ℝ => B_ext (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (B_mellin x₀ 1)) := by
      refine (B_mellin_tendsto_one hC hH1 hx₀).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with σ hσ
      have hmem : (σ : ℂ) ∈ R_ov := ⟨⟨by simp; exact hσ.1, by simp; linarith [hσ.2]⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
      exact (hB_eq (σ : ℂ) hmem).symm
    have hB1 : B_ext 1 = B_mellin x₀ 1 := tendsto_nhds_unique hL hR_lim
    simp [g, hB1]
  refine ⟨δ, hδ, fun s => 12 * (x₀ : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2) - M_u_ext s, ?_, ?_⟩
  · intro s hs
    have hs_half : s - 1 / 2 ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; simp at hre; linarith [hs.1.1]
    have hcp : HasDerivAt (fun z : ℂ => (x₀ : ℂ) ^ ((1 / 2 : ℂ) - z))
        (-((x₀ : ℂ) ^ ((1 / 2 : ℂ) - s) * Complex.log x₀)) s := by
      have h1 : HasDerivAt (fun z : ℂ => (1 / 2 : ℂ) - z) (-1 : ℂ) s := (hasDerivAt_id s).const_sub _
      have h2 : HasDerivAt (fun w : ℂ => (x₀ : ℂ) ^ w) ((x₀ : ℂ) ^ ((1 / 2 : ℂ) - s) * Complex.log x₀) ((1 / 2 : ℂ) - s) :=
        hasDerivAt_const_cpow_of_pos (by linarith : (0 : ℝ) < x₀) _
      exact (h2.comp s h1).congr_deriv (by ring)
    exact ((((hcp.const_mul 12).differentiableAt.div (differentiableAt_id.sub (differentiableAt_const _)) hs_half).differentiableWithinAt)).sub
      (hMu_diff s hs)
  · intro s hs hs1
    have hs_ne1 : s ≠ 1 := by intro h; rw [h] at hs1; norm_num at hs1
    have hs_ov : s ∈ R_ov := ⟨⟨hs1, hs.1.2⟩, hs.2⟩
    rw [M_u_mellin_eq hC hH1 hx₀ hs1]
    dsimp [M_u_ext]
    rw [dslope_of_ne g hs_ne1, slope_def_field, hg1, sub_zero]
    dsimp [g]
    rw [hB_eq s hs_ov]

/- ### Module 5: Landau's oscillation theorem on `v(x) = 12 x^{-1/2} - u(x) ≥ 0` -/

private noncomputable def v_nonneg (x : ℝ) : ℝ := 12 * x ^ (-(1 / 2 : ℝ)) - u_mertens x

private noncomputable def M_v (x₀ : ℝ) (s : ℂ) : ℂ :=
  ∫ x in Ioi x₀, (v_nonneg x : ℂ) * (x : ℂ) ^ (-s)

private lemma u_mertens_bounded {C : ℝ} (hC : 0 ≤ C)
    (hH1 : ∀ x ≥ (2 : ℝ), |E_theta x| ≤ C * x / Real.log x ^ 2) {x₀ : ℝ} (hx₀ : 2 ≤ x₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ≥ x₀, |u_mertens x| ≤ K := by
  let g (t : ℝ) : ℝ := E_theta t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))
  have hg := mertens_integrableOn hC hH1 hx₀
  refine ⟨∫ t in Ioi x₀, |g t|, setIntegral_nonneg measurableSet_Ioi fun _ _ => abs_nonneg _, fun x hx => ?_⟩
  rw [u_mertens, abs_neg]
  calc |∫ t in Ioi x, g t|
      ≤ ∫ t in Ioi x, |g t| := by
        simpa only [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm g
    _ ≤ ∫ t in Ioi x₀, |g t| :=
        setIntegral_mono_set hg.abs (Eventually.of_forall fun _ => abs_nonneg _)
          (Eventually.of_forall (Ioi_subset_Ioi hx))

private lemma u_mertens_continuousOn {C : ℝ} (hC : 0 ≤ C)
    (hH1 : ∀ x ≥ (2 : ℝ), |E_theta x| ≤ C * x / Real.log x ^ 2) {x₀ : ℝ} (hx₀ : 2 ≤ x₀) :
    ContinuousOn u_mertens (Ici x₀) := by
  let g (t : ℝ) : ℝ := E_theta t * ((Real.log t + 1) / (t ^ 2 * Real.log t ^ 2))
  have hg := mertens_integrableOn hC hH1 hx₀
  have heq : EqOn u_mertens (fun x : ℝ => -(∫ t in Ioi x₀, g t) + ∫ t in x₀..x, g t) (Ici x₀) := by
    intro x hx
    dsimp only
    rw [u_mertens, intervalIntegral.integral_of_le hx]
    have hunion : Ioc x₀ x ∪ Ioi x = Ioi x₀ := Ioc_union_Ioi_eq_Ioi hx
    have hadd := MeasureTheory.setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set (Ioi_subset_Ioi hx))
    rw [hunion] at hadd; linarith
  have hcont : ContinuousOn (fun x : ℝ => -(∫ t in Ioi x₀, g t) + ∫ t in x₀..x, g t) (Ici x₀) := by
    refine continuousOn_const.add ?_
    intro x hx
    have h1 : IntervalIntegrable g volume x₀ (x + 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [mem_Ici.mp hx])).mpr
        (hg.mono_set Ioc_subset_Ioi_self)
    have hc : ContinuousOn (fun y : ℝ => ∫ t in x₀..y, g t) (Icc x₀ (x + 1)) := by
      have h := intervalIntegral.continuousOn_primitive_interval' h1 left_mem_uIcc
      rwa [uIcc_of_le (by linarith [mem_Ici.mp hx])] at h
    have hsub : Icc x₀ (x + 1) ∈ 𝓝[Ici x₀] x := by
      rw [mem_nhdsWithin]
      refine ⟨Iio (x + 1), isOpen_Iio, by simp, ?_⟩
      intro y ⟨hy1, hy2⟩; exact ⟨hy2, hy1.le⟩
    exact (hc x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin hsub
  exact hcont.congr heq

private lemma v_nonneg_measurable {C : ℝ} (hC : 0 ≤ C)
    (hH1 : ∀ x ≥ (2 : ℝ), |E_theta x| ≤ C * x / Real.log x ^ 2) {x₀ : ℝ} (hx₀ : 2 ≤ x₀) :
    AEStronglyMeasurable v_nonneg (volume.restrict (Ioi x₀)) := by
  have h1 : ContinuousOn (fun x : ℝ => 12 * x ^ (-(1 / 2 : ℝ))) (Ioi x₀) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun x hx => Or.inl (by dsimp; linarith [mem_Ioi.mp hx]))
  exact (h1.sub ((u_mertens_continuousOn hC hH1 hx₀).mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi

private lemma M_v_eq_of_one_lt_re {C : ℝ} (hC : 0 ≤ C)
    (hH1 : ∀ x ≥ (2 : ℝ), |E_theta x| ≤ C * x / Real.log x ^ 2)
    {x₀ : ℝ} (hx₀ : 2 ≤ x₀) {s : ℂ} (hs : 1 < s.re) :
    M_v x₀ s = 12 * (x₀ : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2) - M_u_mellin x₀ s := by
  have hs_half : s - 1 / 2 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hhalf_s : (1 / 2 : ℂ) - s ≠ 0 := by intro h; exact hs_half (by linear_combination -h)
  have hInt_1 : IntegrableOn (fun x : ℝ => (12 : ℂ) * (x : ℂ) ^ (-(1 / 2 : ℂ) - s)) (Ioi x₀) := by
    have hdom : IntegrableOn (fun x : ℝ => 12 * x ^ (-(1 / 2 : ℝ) - s.re)) (Ioi x₀) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 / 2 : ℝ) - s.re < -1) (by linarith)).const_mul 12
    refine hdom.mono' ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.cpow_const fun x hx =>
      Or.inl (by simp; linarith [mem_Ioi.mp hx]))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    rw [norm_mul, Complex.norm_ofNat, norm_cpow_nat_neg (by linarith [mem_Ioi.mp hx])]; simp
  have hInt_u : IntegrableOn (fun x : ℝ => (u_mertens x : ℂ) * (x : ℂ) ^ (-s)) (Ioi x₀) := by
    obtain ⟨K, hK, hu_bd⟩ := u_mertens_bounded hC hH1 hx₀
    have hdom : IntegrableOn (fun x : ℝ => K * x ^ (-s.re)) (Ioi x₀) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) (by linarith)).const_mul K
    refine hdom.mono' ((Complex.continuous_ofReal.continuousOn.comp
      ((u_mertens_continuousOn hC hH1 hx₀).mono Ioi_subset_Ici_self) (mapsTo_univ _ _)).mul
      (Complex.continuous_ofReal.continuousOn.cpow_const fun x hx =>
        Or.inl (by simp; linarith [mem_Ioi.mp hx])) |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_nat_neg hx0, Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (hu_bd x (mem_Ioi.mp hx).le) (Real.rpow_nonneg hx0.le _)
  have hval_1 : (∫ x in Ioi x₀, (12 : ℂ) * (x : ℂ) ^ (-(1 / 2 : ℂ) - s)) =
      12 * (x₀ : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2) := by
    have hd : ∀ x ∈ Ici x₀,
        HasDerivAt (fun t : ℝ => (12 : ℂ) * (t : ℂ) ^ ((1 / 2 : ℂ) - s) / ((1 / 2 : ℂ) - s))
          ((12 : ℂ) * (x : ℂ) ^ (-(1 / 2 : ℂ) - s)) x := by
      intro x hx
      have hx0 : 0 < x := by linarith [mem_Ici.mp hx]
      have h1 := ((hasDerivAt_ofReal_cpow_const hx0 ((1 / 2 : ℂ) - s)).const_mul (12 : ℂ)).div_const ((1 / 2 : ℂ) - s)
      refine h1.congr_deriv ?_
      have hexp : (1 / 2 : ℂ) - s - 1 = -(1 / 2 : ℂ) - s := by ring
      rw [hexp, mul_div_assoc, mul_div_cancel_left₀ _ hhalf_s]
    have hlim0 : Tendsto (fun t : ℝ => (12 : ℂ) * (t : ℂ) ^ ((1 / 2 : ℂ) - s) / ((1 / 2 : ℂ) - s)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ => 12 * t ^ ((1 / 2 : ℝ) - s.re) / ‖(1 / 2 : ℂ) - s‖) atTop (𝓝 0) := by
        have h := tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1 / 2)
        simpa [show ∀ t : ℝ, t ^ (-(s.re - 1 / 2)) = t ^ ((1 / 2 : ℝ) - s.re) by intro t; congr 1; ring] using
          (h.const_mul 12).div_const _
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [norm_div, norm_mul, Complex.norm_ofNat, norm_cpow_nat_neg (by linarith)]; simp
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd hInt_1 hlim0
    rw [hftc, zero_sub, ← div_neg, neg_sub]
  unfold M_v M_u_mellin
  rw [← hval_1, ← MeasureTheory.integral_sub hInt_1 hInt_u]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  dsimp [v_nonneg]; push_cast
  rw [sub_mul, mul_assoc]
  congr 1; congr 1
  rw [Complex.ofReal_cpow hx0.le, ← Complex.cpow_add _ _ hxc]
  congr 1; push_cast; ring

private lemma iteratedDeriv_M_v {C : ℝ} (hC : 0 ≤ C)
    (hH1 : ∀ x ≥ (2 : ℝ), |E_theta x| ≤ C * x / Real.log x ^ 2)
    {x₀ : ℝ} (hx₀ : 2 ≤ x₀) (hv_nn : ∀ x ≥ x₀, 0 ≤ v_nonneg x)
    {σ₀ : ℝ} (hσ₀_int : ∀ σ > σ₀, IntegrableOn (fun x : ℝ => v_nonneg x * x ^ (-σ)) (Ioi x₀)) :
    ∀ n : ℕ, ∀ s : ℂ, σ₀ < s.re →
      HasDerivAt (fun z : ℂ => ∫ x in Ioi x₀, (v_nonneg x : ℂ) * ((-Complex.log x) ^ n * (x : ℂ) ^ (-z)))
        (∫ x in Ioi x₀, (v_nonneg x : ℂ) * ((-Complex.log x) ^ (n + 1) * (x : ℂ) ^ (-s))) s := by
  intro n s₀ hs₀
  let δ : ℝ := (s₀.re - σ₀) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let σ₁ : ℝ := s₀.re - δ
  let σ₂ : ℝ := s₀.re - 2 * δ
  have hσ₂_gt : σ₀ < σ₂ := by dsimp [σ₂, δ]; linarith
  have hσ₁_gt : σ₂ < σ₁ := by dsimp [σ₁, σ₂, δ]; linarith
  have hv_meas : AEStronglyMeasurable (fun x : ℝ => (v_nonneg x : ℂ)) (volume.restrict (Ioi x₀)) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (v_nonneg_measurable hC hH1 hx₀)
  have hlog_pow_le : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ k * x ^ (-σ₁) ≤ M * x ^ (-σ₂) := by
    intro k
    have hlim := isLittleO_log_rpow_rpow_atTop k (show 0 < δ by exact hδ)
    obtain ⟨R, hR⟩ := eventually_atTop.mp (show ∀ᶠ x : ℝ in atTop, ‖(Real.log x) ^ k‖ ≤ 1 * ‖x ^ δ‖ by
      simpa [Real.rpow_natCast] using hlim.bound zero_lt_one)
    let M₀ : ℝ := max 1 R
    refine ⟨max 1 ((Real.log M₀) ^ k), by positivity, fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have hpow_eq : x ^ δ * x ^ (-σ₁) = x ^ (-σ₂) := by
      rw [← Real.rpow_add hx0]; congr 1; dsimp [σ₁, σ₂]; ring
    by_cases hRle : M₀ ≤ x
    · have h1 := hR x ((le_max_right 1 R).trans hRle)
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog_nn k),
        abs_of_pos (Real.rpow_pos_of_pos hx0 _)] at h1
      calc (Real.log x) ^ k * x ^ (-σ₁)
          ≤ x ^ δ * x ^ (-σ₁) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx0.le _)
        _ = 1 * x ^ (-σ₂) := by rw [hpow_eq, one_mul]
        _ ≤ max 1 ((Real.log M₀) ^ k) * x ^ (-σ₂) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx0.le _)
    · push Not at hRle
      have hlog_le : (Real.log x) ^ k ≤ (Real.log M₀) ^ k :=
        pow_le_pow_left₀ hlog_nn (Real.log_le_log hx0 hRle.le) k
      have hpow_le : x ^ (-σ₁) ≤ x ^ (-σ₂) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      have hlogM0 : 0 ≤ Real.log M₀ := Real.log_nonneg (le_max_left 1 R)
      calc (Real.log x) ^ k * x ^ (-σ₁)
          ≤ (Real.log M₀) ^ k * x ^ (-σ₂) := mul_le_mul hlog_le hpow_le (Real.rpow_nonneg hx0.le _) (pow_nonneg hlogM0 k)
        _ ≤ max 1 ((Real.log M₀) ^ k) * x ^ (-σ₂) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx0.le _)
  obtain ⟨M₁, hM₁, hbd₁⟩ := hlog_pow_le n
  obtain ⟨M₂, hM₂, hbd₂⟩ := hlog_pow_le (n + 1)
  have hInt_k : ∀ (k : ℕ) (M : ℝ), 0 ≤ M → (∀ x : ℝ, 1 ≤ x → (Real.log x) ^ k * x ^ (-σ₁) ≤ M * x ^ (-σ₂)) →
      ∀ s ∈ Metric.ball s₀ δ,
      IntegrableOn (fun x : ℝ => (v_nonneg x : ℂ) * ((-Complex.log x) ^ k * (x : ℂ) ^ (-s))) (Ioi x₀) := by
    intro k M hM hbd s hs
    have hsre : σ₁ < s.re := by
      have hdist : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
      dsimp [σ₁]; linarith [(abs_lt.mp (hre.trans_lt hdist)).1]
    have hdom : IntegrableOn (fun x : ℝ => M * (v_nonneg x * x ^ (-σ₂))) (Ioi x₀) :=
      (hσ₀_int σ₂ hσ₂_gt).const_mul M
    have hcont : ContinuousOn (fun x : ℝ => (-Complex.log x) ^ k * (x : ℂ) ^ (-s)) (Ioi x₀) :=
      (((continuousOn_complex_log_ofReal fun x hx => by linarith [mem_Ioi.mp hx]).neg).pow k).mul
        (Complex.continuous_ofReal.continuousOn.cpow_const fun x hx => Or.inl (by simp; linarith [mem_Ioi.mp hx]))
    refine hdom.mono' (hv_meas.mul (hcont.aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx1 : 1 ≤ x := by linarith [mem_Ioi.mp hx]
    have hx0 : 0 < x := by linarith
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hv_nn x (mem_Ioi.mp hx).le), ← Complex.ofReal_log hx0.le, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1), norm_cpow_nat_neg hx0, Complex.neg_re]
    calc v_nonneg x * ((Real.log x) ^ k * x ^ (-s.re))
        ≤ v_nonneg x * ((Real.log x) ^ k * x ^ (-σ₁)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.log_nonneg hx1) k))
            (hv_nn x (mem_Ioi.mp hx).le)
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ v_nonneg x * (M * x ^ (-σ₂)) := mul_le_mul_of_nonneg_left (hbd x hx1) (hv_nn x (mem_Ioi.mp hx).le)
      _ = M * (v_nonneg x * x ^ (-σ₂)) := by ring
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (s : ℂ) (x : ℝ) => (v_nonneg x : ℂ) * ((-Complex.log x) ^ n * (x : ℂ) ^ (-s)))
    (F' := fun (s : ℂ) (x : ℝ) => (v_nonneg x : ℂ) * ((-Complex.log x) ^ (n + 1) * (x : ℂ) ^ (-s)))
    (bound := fun x : ℝ => M₂ * (v_nonneg x * x ^ (-σ₂)))
    (Metric.ball_mem_nhds s₀ hδ)
    (by filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs; exact (hInt_k n M₁ hM₁ hbd₁ s hs).aestronglyMeasurable)
    (hInt_k n M₁ hM₁ hbd₁ s₀ (Metric.mem_ball_self hδ))
    (hInt_k (n + 1) M₂ hM₂ hbd₂ s₀ (Metric.mem_ball_self hδ)).aestronglyMeasurable
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx s hs
      have hx1 : 1 ≤ x := by linarith [mem_Ioi.mp hx]
      have hx0 : 0 < x := by linarith
      have hsre : σ₁ < s.re := by
        have hdist : ‖s - s₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
        have hre : |s.re - s₀.re| ≤ ‖s - s₀‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
        dsimp [σ₁]; linarith [(abs_lt.mp (hre.trans_lt hdist)).1]
      rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hv_nn x (mem_Ioi.mp hx).le), ← Complex.ofReal_log hx0.le, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1), norm_cpow_nat_neg hx0, Complex.neg_re]
      calc v_nonneg x * ((Real.log x) ^ (n + 1) * x ^ (-s.re))
          ≤ v_nonneg x * ((Real.log x) ^ (n + 1) * x ^ (-σ₁)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.log_nonneg hx1) _))
              (hv_nn x (mem_Ioi.mp hx).le)
            exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ ≤ v_nonneg x * (M₂ * x ^ (-σ₂)) := mul_le_mul_of_nonneg_left (hbd₂ x hx1) (hv_nn x (mem_Ioi.mp hx).le)
        _ = M₂ * (v_nonneg x * x ^ (-σ₂)) := by ring)
    ((hσ₀_int σ₂ hσ₂_gt).const_mul M₂)
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx s _
      have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
      have h1 : HasDerivAt (fun z : ℂ => -z) (-1 : ℂ) s := (hasDerivAt_id s).neg
      have h2 : HasDerivAt (fun w : ℂ => (x : ℂ) ^ w) ((x : ℂ) ^ (-s) * Complex.log x) (-s) :=
        hasDerivAt_const_cpow_of_pos hx0 _
      have h3 := ((h2.comp s h1).const_mul ((-Complex.log x) ^ n)).const_mul (v_nonneg x : ℂ)
      refine h3.congr_deriv ?_
      rw [pow_succ]; ring)
  exact hd.2

private lemma iteratedDeriv_M_v_eq {C : ℝ} (hC : 0 ≤ C)
    (hH1 : ∀ x ≥ (2 : ℝ), |E_theta x| ≤ C * x / Real.log x ^ 2)
    {x₀ : ℝ} (hx₀ : 2 ≤ x₀) (hv_nn : ∀ x ≥ x₀, 0 ≤ v_nonneg x)
    {σ₀ : ℝ} (hσ₀_int : ∀ σ > σ₀, IntegrableOn (fun x : ℝ => v_nonneg x * x ^ (-σ)) (Ioi x₀)) :
    ∀ n : ℕ, ∀ s : ℂ, σ₀ < s.re →
      iteratedDeriv n (M_v x₀) s =
        ∫ x in Ioi x₀, (v_nonneg x : ℂ) * ((-Complex.log x) ^ n * (x : ℂ) ^ (-s)) := by
  intro n
  induction n with
  | zero =>
    intro s _
    simp [M_v]
  | succ n ih =>
    intro s hs
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {z : ℂ | σ₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : iteratedDeriv n (M_v x₀) =ᶠ[𝓝 s]
        fun z : ℂ => ∫ x in Ioi x₀, (v_nonneg x : ℂ) * ((-Complex.log x) ^ n * (x : ℂ) ^ (-z)) := by
      filter_upwards [hopen.mem_nhds hs] with z hz
      exact ih z hz
    rw [hev.deriv_eq, (iteratedDeriv_M_v hC hH1 hx₀ hv_nn hσ₀_int n s hs).deriv]

private lemma landau_integrable_half {C : ℝ} (hC : 0 ≤ C)
    (hH1 : ∀ x ≥ (2 : ℝ), |E_theta x| ≤ C * x / Real.log x ^ 2)
    {x₀ : ℝ} (hx₀ : 2 ≤ x₀) (hv_nn : ∀ x ≥ x₀, 0 ≤ v_nonneg x) :
    ∀ σ : ℝ, 1 / 2 < σ → IntegrableOn (fun x : ℝ => v_nonneg x * x ^ (-σ)) (Ioi x₀) := by
  let S : Set ℝ := {σ : ℝ | 1 / 2 ≤ σ ∧ IntegrableOn (fun x : ℝ => v_nonneg x * x ^ (-σ)) (Ioi x₀)}
  have hS_gt1 : ∀ σ : ℝ, 1 < σ → σ ∈ S := by
    intro σ hσ
    refine ⟨by linarith, ?_⟩
    obtain ⟨K, hK, hu_bd⟩ := u_mertens_bounded hC hH1 hx₀
    have hdom : IntegrableOn (fun x : ℝ => (12 + K) * x ^ (-σ)) (Ioi x₀) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) (by linarith)).const_mul _
    refine hdom.mono' ((v_nonneg_measurable hC hH1 hx₀).mul
      ((continuousOn_id.rpow_const fun x hx => Or.inl (by dsimp; linarith [mem_Ioi.mp hx])).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx1 : 1 ≤ x := by linarith [mem_Ioi.mp hx]
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hv_nn x (mem_Ioi.mp hx).le), abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
    have h1 : x ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
    have h2 : -u_mertens x ≤ K := by linarith [(abs_le.mp (hu_bd x (mem_Ioi.mp hx).le)).1]
    dsimp [v_nonneg]; linarith
  have hS_nonempty : S.Nonempty := ⟨2, hS_gt1 2 (by norm_num)⟩
  have hS_bdd : BddBelow S := ⟨1 / 2, fun σ hσ => hσ.1⟩
  set σ_star : ℝ := sInf S
  have hσ_ge : 1 / 2 ≤ σ_star := le_csInf hS_nonempty fun σ hσ => hσ.1
  have hσ_le1 : σ_star ≤ 1 := by
    by_contra! hgt
    have hmem : (1 + σ_star) / 2 ∈ S := hS_gt1 _ (by linarith)
    have hle := csInf_le hS_bdd hmem
    linarith
  have hInt_gt : ∀ σ : ℝ, σ_star < σ → IntegrableOn (fun x : ℝ => v_nonneg x * x ^ (-σ)) (Ioi x₀) := by
    intro σ hσ
    obtain ⟨σ', hσ'S, hσ'_lt⟩ := exists_lt_of_csInf_lt hS_nonempty hσ
    refine hσ'S.2.mono' ((v_nonneg_measurable hC hH1 hx₀).mul
      ((continuousOn_id.rpow_const fun x hx => Or.inl (by dsimp; linarith [mem_Ioi.mp hx])).aestronglyMeasurable measurableSet_Ioi)) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx1 : 1 ≤ x := by linarith [mem_Ioi.mp hx]
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hv_nn x (mem_Ioi.mp hx).le), abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (hv_nn x (mem_Ioi.mp hx).le)
  suffices hstar_eq : σ_star = 1 / 2 by
    intro σ hσ; exact hInt_gt σ (hstar_eq ▸ hσ)
  by_contra hne
  have hstar_gt : 1 / 2 < σ_star := lt_of_le_of_ne hσ_ge (Ne.symm hne)
  let σ₁ : ℝ := (1 / 2 + σ_star) / 2
  have hσ₁_gt : 1 / 2 < σ₁ := by dsimp [σ₁]; linarith
  have hσ₁_lt_star : σ₁ < σ_star := by dsimp [σ₁]; linarith
  have hσ₁_lt1 : σ₁ < 1 := hσ₁_lt_star.trans_le hσ_le1
  obtain ⟨δ, hδ, M_ext, hM_ext_diff, hM_ext_eq⟩ := M_mellin_extension_near_real hC hH1 hx₀ hσ₁_gt hσ₁_lt1
  let R : Set ℂ := Ioo σ₁ 3 ×ℂ Ioo (-δ) δ
  let R_gt : Set ℂ := Ioo σ_star 3 ×ℂ Ioo (-δ) δ
  have hR_gt_sub : R_gt ⊆ R := fun s hs => ⟨⟨hσ₁_lt_star.trans hs.1.1, hs.1.2⟩, hs.2⟩
  have hM_v_diff : DifferentiableOn ℂ (M_v x₀) {s : ℂ | σ_star < s.re} := fun s hs => by
    have h := iteratedDeriv_M_v hC hH1 hx₀ hv_nn hInt_gt 0 s hs
    simp only [pow_zero, one_mul] at h
    exact h.differentiableAt.differentiableWithinAt
  have hM_agree : EqOn M_ext (M_v x₀) R_gt := by
    have hopen : IsOpen R_gt := isOpen_Ioo.reProdIm isOpen_Ioo
    have hconv : Convex ℝ R_gt := convex_reProdIm_Ioo σ_star 3 (-δ) δ
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((hM_ext_diff.mono hR_gt_sub).analyticOnNhd hopen)
      ((hM_v_diff.mono fun s hs => hs.1.1).analyticOnNhd hopen)
      hconv.isPreconnected
      (show (2 : ℂ) ∈ R_gt from ⟨⟨by simp; linarith, by simp; norm_num⟩, ⟨by simp; linarith, by simp; linarith⟩⟩) ?_
    have hopen1 : IsOpen (Ioo 1 3 ×ℂ Ioo (-δ) δ) := isOpen_Ioo.reProdIm isOpen_Ioo
    filter_upwards [hopen1.mem_nhds (show (2 : ℂ) ∈ Ioo 1 3 ×ℂ Ioo (-δ) δ from ⟨⟨by simp, by simp; norm_num⟩, ⟨by simp; linarith, by simp; linarith⟩⟩)] with s hs
    have hsR : s ∈ R := ⟨⟨hσ₁_lt1.trans hs.1.1, hs.1.2⟩, hs.2⟩
    rw [hM_ext_eq s hsR hs.1.1, M_v_eq_of_one_lt_re hC hH1 hx₀ hs.1.1]
  -- Choose ε > 0 so that closedBall c (3ε) ⊆ R where c = σ_star + ε
  let ε : ℝ := min (min ((σ_star - σ₁) / 4) (δ / 4)) (1 / 4)
  have hε : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hε_1 : ε ≤ (σ_star - σ₁) / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_2 : ε ≤ δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_3 : ε ≤ 1 / 4 := min_le_right _ _
  let c : ℝ := σ_star + ε
  let rad : NNReal := ⟨3 * ε, by positivity⟩
  have hrad_pos : (0 : NNReal) < rad := by exact_mod_cast (show (0 : ℝ) < 3 * ε by linarith)
  have hball_sub : Metric.closedBall (c : ℂ) (rad : ℝ) ⊆ R := by
    intro z hz
    have hdist : ‖z - (c : ℂ)‖ ≤ 3 * ε := by
      have h1 : dist z (c : ℂ) ≤ (rad : ℝ) := Metric.mem_closedBall.mp hz
      rw [dist_eq_norm] at h1
      exact h1
    have hre0 : |z.re - c| ≤ ‖z - (c : ℂ)‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - (c : ℂ))
    have him0 : |z.im| ≤ ‖z - (c : ℂ)‖ := by simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - (c : ℂ))
    have hre : |z.re - c| ≤ 3 * ε := hre0.trans hdist
    have him : |z.im| ≤ 3 * ε := him0.trans hdist
    have hc_eq : c = σ_star + ε := rfl
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith [(abs_le.mp hre).1, hc_eq]
    · linarith [(abs_le.mp hre).2, hc_eq]
    · linarith [(abs_le.mp him).1]
    · linarith [(abs_le.mp him).2]
  obtain ⟨p_fps, hfps⟩ : ∃ p_fps, HasFPowerSeriesOnBall M_ext p_fps (c : ℂ) rad :=
    ⟨_, (hM_ext_diff.mono hball_sub).hasFPowerSeriesOnBall hrad_pos⟩
  -- Evaluate the convergent power series at z = c - 2ε ∈ eball c rad
  have hmem_eball : ((c - 2 * ε : ℝ) : ℂ) ∈ Metric.eball (c : ℂ) (rad : ENNReal) := by
    rw [Metric.mem_eball, edist_eq_enorm_sub]
    have hsub : ((c - 2 * ε : ℝ) : ℂ) - (c : ℂ) = ((-2 * ε : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    exact (ENNReal.ofReal_lt_coe_iff (by linarith)).mpr (by change -(-2 * ε) < 3 * ε; linarith)
  have hhasSum_c := hfps.hasSum_sub hmem_eball
  -- Relate the n-th power series term to iteratedDeriv n (M_v x₀) c
  have hterm_eq : ∀ n : ℕ,
      p_fps n (fun _ => ((c - 2 * ε : ℝ) : ℂ) - (c : ℂ)) =
        (((∫ x in Ioi x₀, v_nonneg x * ((2 * ε * Real.log x) ^ n / (n.factorial : ℝ)) * x ^ (-c)) : ℝ) : ℂ) := by
    intro n
    have hfact := hfps.factorial_smul 1 n
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul] at hfact
    have hsub : ((c - 2 * ε : ℝ) : ℂ) - (c : ℂ) = (((-2 * ε : ℝ) : ℂ)) • (1 : ℂ) := by push_cast; ring
    have hmap : p_fps n (fun _ => ((c - 2 * ε : ℝ) : ℂ) - (c : ℂ)) =
        (((-2 * ε : ℝ) : ℂ) ^ n / (n.factorial : ℂ)) * iteratedDeriv n M_ext (c : ℂ) := by
      have hsmul : p_fps n (fun _ => (((-2 * ε : ℝ) : ℂ)) • (1 : ℂ)) =
          ((-2 * ε : ℝ) : ℂ) ^ n • p_fps n (fun _ => (1 : ℂ)) := by
        simp
      rw [hsub, hsmul, smul_eq_mul, ← hfact, nsmul_eq_mul]
      have hfn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp [hfn]
    have hderiv_eq : iteratedDeriv n M_ext (c : ℂ) = iteratedDeriv n (M_v x₀) (c : ℂ) := by
      have hopen : IsOpen R_gt := isOpen_Ioo.reProdIm isOpen_Ioo
      have hc_mem : (c : ℂ) ∈ R_gt := ⟨⟨by simp [c]; linarith, by simp [c]; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
      have hev : M_ext =ᶠ[𝓝 (c : ℂ)] M_v x₀ := Filter.eventuallyEq_of_mem (hopen.mem_nhds hc_mem) hM_agree
      exact hev.iteratedDeriv_eq n
    rw [hmap, hderiv_eq, iteratedDeriv_M_v_eq hC hH1 hx₀ hv_nn hInt_gt n (c : ℂ) (by dsimp [c]; simp; linarith),
      ← MeasureTheory.integral_const_mul]
    trans ∫ x in Ioi x₀, (((v_nonneg x * ((2 * ε * Real.log x) ^ n / (n.factorial : ℝ)) * x ^ (-c)) : ℝ) : ℂ)
    · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
      rw [← Complex.ofReal_log hx0.le]
      push_cast
      rw [Complex.ofReal_cpow hx0.le]
      push_cast
      have hneg : ((-2 * (ε : ℂ)) ^ n) * (-(Real.log x : ℂ)) ^ n = (2 * (ε : ℂ) * (Real.log x : ℂ)) ^ n := by
        rw [← mul_pow]; congr 1; ring
      calc (-2 * (ε : ℂ)) ^ n / (n.factorial : ℂ) * ((v_nonneg x : ℂ) * ((-(Real.log x : ℂ)) ^ n * (x : ℂ) ^ (-(c : ℂ))))
          = (v_nonneg x : ℂ) * ((((-2 * (ε : ℂ)) ^ n) * (-(Real.log x : ℂ)) ^ n) / (n.factorial : ℂ)) * (x : ℂ) ^ (-(c : ℂ)) := by ring
        _ = (v_nonneg x : ℂ) * ((2 * (ε : ℂ) * (Real.log x : ℂ)) ^ n / (n.factorial : ℂ)) * (x : ℂ) ^ (-(c : ℂ)) := by rw [hneg]
    · exact integral_ofReal
  have hsum_real : Summable (fun n : ℕ => ∫ x in Ioi x₀, v_nonneg x * ((2 * ε * Real.log x) ^ n / (n.factorial : ℝ)) * x ^ (-c)) := by
    have h1 := hhasSum_c.summable
    have h2 : Summable (fun n : ℕ => (((∫ x in Ioi x₀, v_nonneg x * ((2 * ε * Real.log x) ^ n / (n.factorial : ℝ)) * x ^ (-c)) : ℝ) : ℂ)) :=
      h1.congr fun n => hterm_eq n
    exact Complex.summable_ofReal.mp h2
  -- Apply Tonelli (lintegral_tsum) to deduce IntegrableOn (v(x) * x^{-(c - 2ε)}) (Ioi x₀)
  have hInt_n : ∀ n : ℕ, IntegrableOn (fun x : ℝ => v_nonneg x * ((2 * ε * Real.log x) ^ n / (n.factorial : ℝ)) * x ^ (-c)) (Ioi x₀) := by
    intro n
    have hcx := iteratedDeriv_M_v hC hH1 hx₀ hv_nn hInt_gt n (c : ℂ) (by dsimp [c]; simp; linarith)
    -- Actually get it directly from M_v_n integrability or simple domination by x^{-σ'}
    have hlim := isLittleO_log_rpow_rpow_atTop n (show 0 < ε / 2 by linarith)
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (show ∀ᶠ x : ℝ in atTop, ‖(Real.log x) ^ n‖ ≤ 1 * ‖x ^ (ε / 2)‖ by
      simpa [Real.rpow_natCast] using hlim.bound zero_lt_one)
    let M₀ : ℝ := max 1 R₀
    let K₀ : ℝ := ((2 * ε) ^ n / (n.factorial : ℝ)) * max 1 ((Real.log M₀) ^ n)
    have hdom : IntegrableOn (fun x : ℝ => K₀ * (v_nonneg x * x ^ (-(σ_star + ε / 2)))) (Ioi x₀) :=
      (hInt_gt (σ_star + ε / 2) (by linarith)).const_mul K₀
    have hcont : ContinuousOn (fun x : ℝ => ((2 * ε * Real.log x) ^ n / (n.factorial : ℝ)) * x ^ (-c)) (Ioi x₀) :=
      ((((continuousOn_const.mul (Real.continuousOn_log.mono fun x hx => (by linarith [mem_Ioi.mp hx] : x ≠ 0))).pow n).div_const _)).mul
        (continuousOn_id.rpow_const fun x hx => Or.inl (by dsimp; linarith [mem_Ioi.mp hx]))
    refine hdom.mono' ((v_nonneg_measurable hC hH1 hx₀).mul (hcont.aestronglyMeasurable measurableSet_Ioi) |>.congr
      (Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; ring)) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx1 : 1 ≤ x := by linarith [mem_Ioi.mp hx]
    have hx0 : 0 < x := by linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hnn_term : 0 ≤ v_nonneg x * ((2 * ε * Real.log x) ^ n / (n.factorial : ℝ)) * x ^ (-c) := by
      have := hv_nn x (mem_Ioi.mp hx).le; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn_term]
    have hpow_le : (Real.log x) ^ n * x ^ (-c) ≤ max 1 ((Real.log M₀) ^ n) * x ^ (-(σ_star + ε / 2)) := by
      by_cases hMle : M₀ ≤ x
      · have h1 := hR₀ x ((le_max_right 1 R₀).trans hMle)
        rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog_nn n),
          abs_of_pos (Real.rpow_pos_of_pos hx0 _)] at h1
        have hpow_eq : x ^ (ε / 2) * x ^ (-c) = x ^ (-(σ_star + ε / 2)) := by
          rw [← Real.rpow_add hx0]; congr 1; dsimp [c]; ring
        calc (Real.log x) ^ n * x ^ (-c) ≤ x ^ (ε / 2) * x ^ (-c) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx0.le _)
          _ = 1 * x ^ (-(σ_star + ε / 2)) := by rw [hpow_eq, one_mul]
          _ ≤ max 1 ((Real.log M₀) ^ n) * x ^ (-(σ_star + ε / 2)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx0.le _)
      · push Not at hMle
        have hlog_le : (Real.log x) ^ n ≤ (Real.log M₀) ^ n := pow_le_pow_left₀ hlog_nn (Real.log_le_log hx0 hMle.le) n
        have hpow_le' : x ^ (-c) ≤ x ^ (-(σ_star + ε / 2)) := Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [c]; linarith)
        have hlogM0 : 0 ≤ Real.log M₀ := Real.log_nonneg (le_max_left 1 R₀)
        calc (Real.log x) ^ n * x ^ (-c)
            ≤ (Real.log M₀) ^ n * x ^ (-(σ_star + ε / 2)) := mul_le_mul hlog_le hpow_le' (Real.rpow_nonneg hx0.le _) (pow_nonneg hlogM0 n)
          _ ≤ max 1 ((Real.log M₀) ^ n) * x ^ (-(σ_star + ε / 2)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx0.le _)
    have hmul_eq : v_nonneg x * ((2 * ε * Real.log x) ^ n / (n.factorial : ℝ)) * x ^ (-c) =
        v_nonneg x * ((2 * ε) ^ n / (n.factorial : ℝ)) * ((Real.log x) ^ n * x ^ (-c)) := by
      rw [mul_pow]; ring
    rw [hmul_eq]
    have h1 := mul_le_mul_of_nonneg_left hpow_le (show 0 ≤ v_nonneg x * ((2 * ε) ^ n / (n.factorial : ℝ)) by
      have := hv_nn x (mem_Ioi.mp hx).le; positivity)
    refine h1.trans_eq ?_; dsimp [K₀]; ring
  have hlint_lt_top : ∫⁻ x in Ioi x₀, ENNReal.ofReal (v_nonneg x * x ^ (-(c - 2 * ε))) < ⊤ := by
    have hpt : ∀ x ∈ Ioi x₀, ENNReal.ofReal (v_nonneg x * x ^ (-(c - 2 * ε))) =
        ∑' n : ℕ, ENNReal.ofReal (v_nonneg x * ((2 * ε * Real.log x) ^ n / (n.factorial : ℝ)) * x ^ (-c)) := by
      intro x hx
      have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
      have hx1 : 1 ≤ x := by linarith [mem_Ioi.mp hx]
      have hexp : Real.exp (2 * ε * Real.log x) = x ^ (2 * ε) := by
        rw [Real.rpow_def_of_pos hx0]; congr 1; ring
      have hhs_exp : HasSum (fun n : ℕ => (2 * ε * Real.log x) ^ n / (n.factorial : ℝ)) (x ^ (2 * ε)) := by
        rw [← hexp, Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (2 * ε * Real.log x)
      have hhs : HasSum (fun n : ℕ => v_nonneg x * ((2 * ε * Real.log x) ^ n / (n.factorial : ℝ)) * x ^ (-c))
          (v_nonneg x * x ^ (-(c - 2 * ε))) := by
        have h1 := (hhs_exp.mul_left (v_nonneg x)).mul_right (x ^ (-c))
        have heq_sum : v_nonneg x * x ^ (2 * ε) * x ^ (-c) = v_nonneg x * x ^ (-(c - 2 * ε)) := by
          rw [mul_assoc, ← Real.rpow_add hx0]; congr 2; ring
        rwa [heq_sum] at h1
      rw [← hhs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by
        have := hv_nn x (mem_Ioi.mp hx).le; have := Real.log_nonneg hx1; positivity) hhs.summable]
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt]
    rw [lintegral_tsum fun n => (hInt_n n).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    have hterm_lint : ∀ n : ℕ, (∫⁻ x in Ioi x₀, ENNReal.ofReal (v_nonneg x * ((2 * ε * Real.log x) ^ n / (n.factorial : ℝ)) * x ^ (-c))) =
        ENNReal.ofReal (∫ x in Ioi x₀, v_nonneg x * ((2 * ε * Real.log x) ^ n / (n.factorial : ℝ)) * x ^ (-c)) := fun n => by
      rw [ofReal_integral_eq_lintegral_ofReal (hInt_n n) ?_]
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
      have hx1 : 1 ≤ x := by linarith [mem_Ioi.mp hx]
      have := hv_nn x (mem_Ioi.mp hx).le; have := Real.log_nonneg hx1; positivity
    simp_rw [hterm_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => setIntegral_nonneg measurableSet_Ioi fun x hx => by
      have hx1 : 1 ≤ x := by linarith [mem_Ioi.mp hx]
      have := hv_nn x (mem_Ioi.mp hx).le; have := Real.log_nonneg hx1; positivity) hsum_real]
    exact ENNReal.ofReal_lt_top
  have hint_shift : IntegrableOn (fun x : ℝ => v_nonneg x * x ^ (-(c - 2 * ε))) (Ioi x₀) := by
    refine ⟨(v_nonneg_measurable hC hH1 hx₀).mul
      ((continuousOn_id.rpow_const fun x hx => Or.inl (by dsimp; linarith [mem_Ioi.mp hx])).aestronglyMeasurable measurableSet_Ioi), ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : (∫⁻ x in Ioi x₀, ‖v_nonneg x * x ^ (-(c - 2 * ε))‖ₑ) =
        ∫⁻ x in Ioi x₀, ENNReal.ofReal (v_nonneg x * x ^ (-(c - 2 * ε))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
      rw [Real.enorm_eq_ofReal (mul_nonneg (hv_nn x (mem_Ioi.mp hx).le) (Real.rpow_nonneg hx0.le _))]
    rw [hcongr]; exact hlint_lt_top
  have hmemS : c - 2 * ε ∈ S := ⟨by dsimp [c]; linarith, hint_shift⟩
  have hle := csInf_le hS_bdd hmemS
  dsimp [c] at hle; linarith

/- ### Module 6: Contradiction at a zero `ρ` with `1/2 < Re(ρ) < 1`, `Im(ρ) > 0` -/

private lemma exists_zero_upper_strip (hnot : ¬ RiemannHypothesis) :
    ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ (1 / 2 : ℝ) < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im := by
  unfold RiemannHypothesis at hnot
  push Not at hnot
  obtain ⟨s₀, hζs₀, hnot_triv, hs₀_ne1, hs₀_re_ne⟩ := hnot
  have hs₀_lt1 : s₀.re < 1 := by
    by_contra! hge
    exact riemannZeta_ne_zero_of_one_le_re hge hζs₀
  -- Obtain ρ₀ with 1/2 < ρ₀.re < 1 and ζ(ρ₀) = 0
  have hρ₀ : ∃ ρ₀ : ℂ, riemannZeta ρ₀ = 0 ∧ (1 / 2 : ℝ) < ρ₀.re ∧ ρ₀.re < 1 := by
    rcases lt_or_gt_of_ne hs₀_re_ne with hlt | hgt
    · let w : ℂ := 1 - s₀
      have hw_re : (1 / 2 : ℝ) < w.re := by simp [w]; linarith
      have hw_not_neg : ∀ n : ℕ, w ≠ -(n : ℂ) := by
        intro n h
        have hre := congrArg Complex.re h
        simp at hre; linarith
      have hw_ne1 : w ≠ 1 := by
        intro h
        have hs0 : s₀ = 0 := by linear_combination -h
        rw [hs0, riemannZeta_zero] at hζs₀
        norm_num at hζs₀
      have hfe := riemannZeta_one_sub hw_not_neg hw_ne1
      have h1w : 1 - w = s₀ := by dsimp [w]; ring
      rw [h1w, hζs₀] at hfe
      have h2pi_ne : ((2 : ℂ) * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        intro ⟨h0, _⟩
        have hre := congrArg Complex.re h0
        simp at hre
      have hGamma_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero hw_not_neg
      have hcos_ne : Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 := by
        intro hcos
        rw [Complex.cos_eq_zero_iff] at hcos
        obtain ⟨k, hk⟩ := hcos
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hw_eq : w = 2 * (k : ℂ) + 1 := by
          have h1 : (Real.pi : ℂ) * w = (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
            linear_combination 2 * hk
          exact mul_left_cancel₀ hpi h1
        have hk_re : (1 / 2 : ℝ) < 2 * (k : ℝ) + 1 := by
          have := congrArg Complex.re hw_eq; simp at this; linarith
        have hk_nn : (0 : ℤ) ≤ k := by
          by_contra! hlt_k
          have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
          linarith
        rcases eq_or_lt_of_le hk_nn with rfl | hk_pos
        · simp at hw_eq; exact hw_ne1 hw_eq
        · lift k to ℕ using hk_nn
          have hk1 : 1 ≤ k := by omega
          refine hnot_triv (k - 1) ?_
          have hk_eq : ((k - 1 : ℕ) : ℂ) + 1 = (k : ℂ) := by exact_mod_cast Nat.sub_add_cancel hk1
          dsimp [w] at hw_eq
          push_cast at hw_eq
          linear_combination -hw_eq + 2 * hk_eq
      have hpref_ne : (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w * Complex.cos ((Real.pi : ℂ) * w / 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h2pi_ne) hGamma_ne) hcos_ne
      have hζw : riemannZeta w = 0 := (mul_eq_zero.mp hfe.symm).resolve_left hpref_ne
      have hw_lt1 : w.re < 1 := by
        by_contra! hge
        exact riemannZeta_ne_zero_of_one_le_re hge hζw
      exact ⟨w, hζw, hw_re, hw_lt1⟩
    · exact ⟨s₀, hζs₀, hgt, hs₀_lt1⟩
  obtain ⟨ρ₀, hζρ₀, hρ₀_gt, hρ₀_lt⟩ := hρ₀
  have hρ₀_ne1 : ρ₀ ≠ 1 := by intro h; rw [h] at hρ₀_lt; norm_num at hρ₀_lt
  have hZ₁_ρ₀ : Z₁ ρ₀ = 0 := by rw [Z₁_eq_mul_riemannZeta (by linarith) hρ₀_ne1, hζρ₀, mul_zero]
  have hρ₀_im_ne : ρ₀.im ≠ 0 := by
    intro him
    have hreal : ρ₀ = (ρ₀.re : ℂ) := by apply Complex.ext <;> simp [him]
    rw [hreal] at hZ₁_ρ₀
    exact Z₁_real_ne_zero (by linarith) hZ₁_ρ₀
  rcases lt_or_gt_of_ne hρ₀_im_ne with him_neg | him_pos
  · refine ⟨starRingEnd ℂ ρ₀, ?_, by simpa using hρ₀_gt, by simpa using hρ₀_lt, by simp; linarith⟩
    have hZ₁_conj : Z₁ (starRingEnd ℂ ρ₀) = 0 := by rw [Z₁_conj, hZ₁_ρ₀, _root_.map_zero]
    have hne1 : starRingEnd ℂ ρ₀ ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [Z₁_eq_mul_riemannZeta (by simp; linarith) hne1] at hZ₁_conj
    exact (mul_eq_zero.mp hZ₁_conj).resolve_left (sub_ne_zero.mpr hne1)
  · exact ⟨ρ₀, hζρ₀, hρ₀_gt, hρ₀_lt, him_pos⟩

private lemma robin_converse_proof :
    (∃ C ≥ 0, ∀ x ≥ (2 : ℝ), |Chebyshev.theta x - x| ≤ C * x / Real.log x ^ 2) →
      (∀ n > 5040, (ArithmeticFunction.sigma 1 n : ℝ) < Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n)) →
        RiemannHypothesis := by
  rintro ⟨C, hC, hH1⟩ hRobin
  have hH1' : ∀ x ≥ (2 : ℝ), |E_theta x| ≤ C * x / Real.log x ^ 2 := hH1
  obtain ⟨x₀, hx₀_ge16, hu_le⟩ := u_mertens_le_twelve_rpow hC hH1' hRobin
  have hx₀ : 2 ≤ x₀ := by linarith
  have hv_nn : ∀ x ≥ x₀, 0 ≤ v_nonneg x := fun x hx => sub_nonneg.mpr (hu_le x hx)
  have hInt_half := landau_integrable_half hC hH1' hx₀ hv_nn
  -- By contradiction, assume ¬ RiemannHypothesis and obtain ρ with 1/2 < Re(ρ) < 1, Im(ρ) > 0
  by_contra hnotRH
  obtain ⟨ρ, hζρ, hρ_gt, hρ_lt, hρ_im⟩ := exists_zero_upper_strip hnotRH
  -- Work on the open rectangle D = (1/2, 3) × (0, ρ.im + 1)
  let D : Set ℂ := Ioo (1 / 2 : ℝ) 3 ×ℂ Ioo (0 : ℝ) (ρ.im + 1)
  have hD_open : IsOpen D := isOpen_Ioo.reProdIm isOpen_Ioo
  have hD_conv : Convex ℝ D := convex_reProdIm_Ioo (1 / 2 : ℝ) 3 0 (ρ.im + 1)
  let z₀ : ℂ := (2 : ℂ) + (ρ.im : ℂ) * Complex.I
  have hz₀D : z₀ ∈ D := ⟨by simp [z₀]; norm_num, by simp [z₀]; linarith⟩
  have hρD : ρ ∈ D := ⟨⟨hρ_gt, by linarith⟩, ⟨hρ_im, by linarith⟩⟩
  have hD_ne1 : ∀ s ∈ D, s ≠ 1 := by
    intro s hs h1; rw [h1] at hs; have := hs.2.1; simp at this
  have hD_ne0 : ∀ s ∈ D, s ≠ 0 := by
    intro s hs h0; rw [h0] at hs; have := hs.1.1; simp at this; linarith
  -- B_holo(s) = (s - 1) * (12 x₀^{1/2-s}/(s - 1/2) - M_v(s)) + x₀^{1-s} B(1) is holomorphic on Re(s) > 1/2
  let B_holo (s : ℂ) : ℂ :=
    (s - 1) * (12 * (x₀ : ℂ) ^ ((1 / 2 : ℂ) - s) / (s - 1 / 2) - M_v x₀ s) +
      (x₀ : ℂ) ^ (1 - s) * B_mellin x₀ 1
  have hM_v_diff : DifferentiableOn ℂ (M_v x₀) {s : ℂ | (1 / 2 : ℝ) < s.re} := fun s hs => by
    have h := iteratedDeriv_M_v hC hH1' hx₀ hv_nn hInt_half 0 s hs
    simp only [pow_zero, one_mul] at h
    exact h.differentiableAt.differentiableWithinAt
  have hB_holo_diff : DifferentiableOn ℂ B_holo D := by
    intro s hs
    have hs_half : s - 1 / 2 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith [hs.1.1]
    have hcp1 : DifferentiableAt ℂ (fun z : ℂ => (x₀ : ℂ) ^ ((1 / 2 : ℂ) - z)) s := by
      have h1 : HasDerivAt (fun z : ℂ => (1 / 2 : ℂ) - z) (-1 : ℂ) s := (hasDerivAt_id s).const_sub _
      have h2 : HasDerivAt (fun w : ℂ => (x₀ : ℂ) ^ w) ((x₀ : ℂ) ^ ((1 / 2 : ℂ) - s) * Complex.log x₀) ((1 / 2 : ℂ) - s) :=
        hasDerivAt_const_cpow_of_pos (by linarith : (0 : ℝ) < x₀) _
      exact (h2.comp s h1).differentiableAt
    have hcp2 : DifferentiableAt ℂ (fun z : ℂ => (x₀ : ℂ) ^ (1 - z)) s := by
      have h1 : HasDerivAt (fun z : ℂ => 1 - z) (-1 : ℂ) s := (hasDerivAt_id s).const_sub _
      have h2 : HasDerivAt (fun w : ℂ => (x₀ : ℂ) ^ w) ((x₀ : ℂ) ^ (1 - s) * Complex.log x₀) (1 - s) :=
        hasDerivAt_const_cpow_of_pos (by linarith : (0 : ℝ) < x₀) _
      exact (h2.comp s h1).differentiableAt
    have hMv_at : DifferentiableAt ℂ (M_v x₀) s :=
      (hM_v_diff s hs.1.1).differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs.1.1)
    have hd : DifferentiableAt ℂ B_holo s :=
      ((differentiableAt_id.sub (differentiableAt_const 1)).mul
        (((hcp1.const_mul 12).div (differentiableAt_id.sub (differentiableAt_const _)) hs_half).sub hMv_at)).add
        (hcp2.mul_const _)
    exact hd.differentiableWithinAt
  have hB_holo_eq : ∀ s : ℂ, 1 < s.re → B_holo s = B_mellin x₀ s := by
    intro s hs
    have hs1 : s - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    dsimp [B_holo]
    rw [M_v_eq_of_one_lt_re hC hH1' hx₀ hs, sub_sub_cancel, M_u_mellin_eq hC hH1' hx₀ hs]
    field_simp [hs1]; ring
  -- Integrate exp(-s) * B_holo'(s) on D to get holomorphic continuation A_holo of A_mellin on D
  have hB'_diff : DifferentiableOn ℂ (deriv B_holo) D :=
    (hB_holo_diff.analyticOnNhd hD_open).deriv.differentiableOn
  have hexpB'_diff : DifferentiableOn ℂ (fun s => Complex.exp (-s) * deriv B_holo s) D :=
    (Complex.differentiable_exp.comp differentiable_id.neg).differentiableOn.mul hB'_diff
  obtain ⟨H, hH_z₀, hH_d⟩ := exists_antideriv_on_rect (by norm_num : (1 / 2 : ℝ) < 3) (by linarith : (0 : ℝ) < ρ.im + 1)
    z₀ hz₀D hexpB'_diff
  let A_holo (s : ℂ) : ℂ := Complex.exp s * (H s + Complex.exp (-z₀) * A_mellin x₀ z₀)
  have hA_holo_d : ∀ s ∈ D, HasDerivAt A_holo (A_holo s + deriv B_holo s) s := by
    intro s hs
    have h1 : HasDerivAt Complex.exp (Complex.exp s) s := Complex.hasDerivAt_exp s
    have h2 : HasDerivAt (fun z => H z + Complex.exp (-z₀) * A_mellin x₀ z₀) (Complex.exp (-s) * deriv B_holo s) s :=
      (hH_d s hs).add_const _
    refine (h1.mul h2).congr_deriv ?_
    dsimp [A_holo]
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hA_holo_eq : ∀ s ∈ Ioo (1 : ℝ) 3 ×ℂ Ioo (0 : ℝ) (ρ.im + 1), A_holo s = A_mellin x₀ s := by
    let D₁ : Set ℂ := Ioo (1 : ℝ) 3 ×ℂ Ioo (0 : ℝ) (ρ.im + 1)
    have hD₁_sub : D₁ ⊆ D := fun s hs => ⟨⟨by linarith [hs.1.1], hs.1.2⟩, hs.2⟩
    have hD₁_open : IsOpen D₁ := isOpen_Ioo.reProdIm isOpen_Ioo
    have hD₁_conv : Convex ℝ D₁ := convex_reProdIm_Ioo 1 3 0 (ρ.im + 1)
    have hz₀_D₁ : z₀ ∈ D₁ := ⟨by simp [z₀]; norm_num, by simp [z₀]; linarith⟩
    intro s hs
    have h : Complex.exp (-s) * (A_holo s - A_mellin x₀ s) = Complex.exp (-z₀) * (A_holo z₀ - A_mellin x₀ z₀) :=
      hD₁_open.is_const_of_deriv_eq_zero hD₁_conv.isPreconnected
      (f := fun s => Complex.exp (-s) * (A_holo s - A_mellin x₀ s))
      (fun s hs => by
        have h1 : HasDerivAt (fun z : ℂ => Complex.exp (-z)) (-Complex.exp (-s)) s :=
          ((hasDerivAt_id s).neg.cexp).congr_deriv (by dsimp only [Pi.neg_apply, id_eq]; ring)
        have h2 : HasDerivAt (fun z => A_holo z - A_mellin x₀ z)
            ((A_holo s + deriv B_holo s) - (-F_holo x₀ s)) s :=
          (hA_holo_d s (hD₁_sub hs)).fun_sub (hasDerivAt_A_mellin hx₀ hs.1.1)
        exact (h1.fun_mul h2).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have h1 : HasDerivAt (fun z : ℂ => Complex.exp (-z)) (-Complex.exp (-s)) s :=
          ((hasDerivAt_id s).neg.cexp).congr_deriv (by dsimp only [Pi.neg_apply, id_eq]; ring)
        have h2 : HasDerivAt (fun z => A_holo z - A_mellin x₀ z)
            ((A_holo s + deriv B_holo s) - (-F_holo x₀ s)) s :=
          (hA_holo_d s (hD₁_sub hs)).fun_sub (hasDerivAt_A_mellin hx₀ hs.1.1)
        have hBd : deriv B_holo s = -F_holo x₀ s - A_mellin x₀ s := by
          have hev : B_holo =ᶠ[𝓝 s] B_mellin x₀ := by
            filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs.1.1] with z hz
            exact hB_holo_eq z hz
          rw [hev.deriv_eq, (hasDerivAt_B_mellin hx₀ hs.1.1).deriv]
        rw [(h1.fun_mul h2).deriv, hBd, Pi.zero_apply]; ring)
      hs hz₀_D₁
    have h0 : Complex.exp (-z₀) * (A_holo z₀ - A_mellin x₀ z₀) = 0 := by
      have hAz₀ : A_holo z₀ = A_mellin x₀ z₀ := by
        dsimp [A_holo]; rw [hH_z₀, zero_add, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      rw [hAz₀, sub_self, mul_zero]
    have hmul0 : Complex.exp (-s) * (A_holo s - A_mellin x₀ s) = 0 := h.trans h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (Complex.exp_ne_zero _))
  -- Define Q(s) = s * (A_holo s + deriv B_holo s) - s * x₀^{1-s} / (s - 1) - P₂(s) - s * ∫_2^{x₀} θ(t) t^{-s-1} dt
  let Q (s : ℂ) : ℂ :=
    s * (A_holo s + deriv B_holo s) - s * (x₀ : ℂ) ^ (1 - s) / (s - 1) - P₂ s -
      s * ∫ t in (2 : ℝ)..x₀, (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-s - 1)
  have hQ_diff : DifferentiableOn ℂ Q D := by
    intro s hs
    have hA_at : DifferentiableAt ℂ A_holo s := (hA_holo_d s hs).differentiableAt
    have hB'_at : DifferentiableAt ℂ (deriv B_holo) s := (hB'_diff s hs).differentiableAt (hD_open.mem_nhds hs)
    have hcp : DifferentiableAt ℂ (fun z : ℂ => (x₀ : ℂ) ^ (1 - z)) s := by
      have h1 : HasDerivAt (fun z : ℂ => 1 - z) (-1 : ℂ) s := (hasDerivAt_id s).const_sub _
      have h2 : HasDerivAt (fun w : ℂ => (x₀ : ℂ) ^ w) ((x₀ : ℂ) ^ (1 - s) * Complex.log x₀) (1 - s) :=
        hasDerivAt_const_cpow_of_pos (by linarith : (0 : ℝ) < x₀) _
      exact (h2.comp s h1).differentiableAt
    have hP₂_at : DifferentiableAt ℂ P₂ s :=
      (P₂_differentiableOn s hs.1.1).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs.1.1)
    have hint2_at : DifferentiableAt ℂ (fun z : ℂ => ∫ t in (2 : ℝ)..x₀, (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-z - 1)) s := by
      have hball : Metric.ball s 1 ∈ 𝓝 s := Metric.ball_mem_nhds s zero_lt_one
      have hmeas_th : Measurable (fun t : ℝ => (Chebyshev.theta t : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp Chebyshev.theta_mono.measurable
      have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Ioc (2 : ℝ) x₀))
        (F := fun (z : ℂ) (t : ℝ) => (Chebyshev.theta t : ℂ) * (t : ℂ) ^ (-z - 1))
        (F' := fun (z : ℂ) (t : ℝ) => (Chebyshev.theta t : ℂ) * (-(Complex.log t) * (t : ℂ) ^ (-z - 1)))
        (bound := fun _ : ℝ => Chebyshev.theta x₀ * Real.log x₀ * x₀ ^ (|s.re| + 1))
        hball
        (by
          filter_upwards [hball] with z _
          exact hmeas_th.aemeasurable.aestronglyMeasurable.mul
            ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
              Or.inl (by simp; linarith [ht.1])).aestronglyMeasurable measurableSet_Ioc))
        (by
          refine (integrableOn_const (C := Chebyshev.theta x₀ * x₀ ^ (|s.re| + 1)) (hs := measure_Ioc_lt_top.ne)).mono'
            (hmeas_th.aemeasurable.aestronglyMeasurable.mul
              ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
                Or.inl (by simp; linarith [ht.1])).aestronglyMeasurable measurableSet_Ioc)) ?_
          filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
          have ht1 : 1 < t := by linarith [ht.1]
          have ht0 : 0 < t := by linarith
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.theta_nonneg t),
            norm_cpow_nat_neg ht0]
          have hre : (-s - 1 : ℂ).re = -s.re - 1 := by simp
          rw [hre]
          refine mul_le_mul (Chebyshev.theta_mono ht.2) ?_ (Real.rpow_nonneg ht0.le _) (Chebyshev.theta_nonneg x₀)
          exact (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith [neg_le_abs s.re])).trans
            (Real.rpow_le_rpow ht0.le ht.2 (by positivity)))
        (hmeas_th.aemeasurable.aestronglyMeasurable.mul
          (((continuousOn_complex_log_ofReal fun t ht => by linarith [ht.1]).neg.mul
            (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht =>
              Or.inl (by simp; linarith [ht.1]))).aestronglyMeasurable measurableSet_Ioc))
        (by
          filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht z hz
          have ht1 : 1 < t := by linarith [ht.1]
          have ht0 : 0 < t := by linarith
          have hzre : -z.re - 1 ≤ |s.re| + 1 := by
            have hdist : ‖z - s‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
            have hre : |z.re - s.re| ≤ ‖z - s‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - s)
            linarith [(abs_le.mp (hre.trans hdist.le)).1, neg_le_abs s.re]
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Chebyshev.theta_nonneg t), ← Complex.ofReal_log ht0.le, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1.le), norm_cpow_nat_neg ht0]
          have hre : (-z - 1 : ℂ).re = -z.re - 1 := by simp
          rw [hre, ← mul_assoc]
          have hpow_le : t ^ (-z.re - 1) ≤ x₀ ^ (|s.re| + 1) :=
            (Real.rpow_le_rpow_of_exponent_le ht1.le hzre).trans
              (Real.rpow_le_rpow ht0.le ht.2 (by positivity))
          have h1 : Chebyshev.theta t * Real.log t ≤ Chebyshev.theta x₀ * Real.log x₀ :=
            mul_le_mul (Chebyshev.theta_mono ht.2) (Real.log_le_log ht0 ht.2) (Real.log_nonneg ht1.le) (Chebyshev.theta_nonneg x₀)
          exact mul_le_mul h1 hpow_le (Real.rpow_nonneg ht0.le _) (mul_nonneg (Chebyshev.theta_nonneg x₀) (Real.log_nonneg (by linarith))))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (by
          filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht z _
          have ht0 : 0 < t := by linarith [ht.1]
          have h1 : HasDerivAt (fun w : ℂ => -w - 1) (-1 : ℂ) z := (hasDerivAt_id z).neg.sub_const 1
          have h2 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ w) ((t : ℂ) ^ (-z - 1) * Complex.log t) (-z - 1) :=
            hasDerivAt_const_cpow_of_pos ht0 _
          exact ((h2.comp z h1).congr_deriv (by ring)).const_mul _)
      simpa only [intervalIntegral.integral_of_le hx₀] using hd.2.differentiableAt
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (hD_ne1 s hs)
    have hd : DifferentiableAt ℂ Q s :=
      (((differentiableAt_id.mul (hA_at.add hB'_at)).sub
        ((differentiableAt_id.mul hcp).div (differentiableAt_id.sub (differentiableAt_const 1)) hs1)).sub
        hP₂_at).sub (differentiableAt_id.mul hint2_at)
    exact hd.differentiableWithinAt
  -- On D, deriv riemannZeta s = Q s * riemannZeta s
  have hzeta_ode : ∀ s ∈ D, deriv riemannZeta s = Q s * riemannZeta s := by
    have hzeta_diff : DifferentiableOn ℂ riemannZeta D := fun s hs =>
      (differentiableAt_riemannZeta (hD_ne1 s hs)).differentiableWithinAt
    have hzeta'_diff : DifferentiableOn ℂ (deriv riemannZeta) D :=
      (hzeta_diff.analyticOnNhd hD_open).deriv.differentiableOn
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hzeta'_diff.analyticOnNhd hD_open)
      ((hQ_diff.mul hzeta_diff).analyticOnNhd hD_open)
      hD_conv.isPreconnected hz₀D ?_
    have hD₁_open : IsOpen (Ioo (1 : ℝ) 3 ×ℂ Ioo (0 : ℝ) (ρ.im + 1)) := isOpen_Ioo.reProdIm isOpen_Ioo
    filter_upwards [hD₁_open.mem_nhds (show z₀ ∈ Ioo (1 : ℝ) 3 ×ℂ Ioo (0 : ℝ) (ρ.im + 1) from
      ⟨by simp [z₀]; norm_num, by simp [z₀]; linarith⟩)] with s hs
    have hs1 : s - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith [hs.1.1]
    have hs0 : s ≠ 0 := by intro h; rw [h] at hs; have := hs.1.1; norm_num at this
    have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs.1.1
    have hAB : A_holo s + deriv B_holo s = -F_holo x₀ s := by
      have hevB : B_holo =ᶠ[𝓝 s] B_mellin x₀ := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs.1.1] with z hz
        exact hB_holo_eq z hz
      rw [hA_holo_eq s hs, hevB.deriv_eq, (hasDerivAt_B_mellin hx₀ hs.1.1).deriv]; ring
    have hZ₁_deriv : deriv Z₁ s / Z₁ s = 1 / (s - 1) + deriv riemannZeta s / riemannZeta s := by
      have hev : Z₁ =ᶠ[𝓝 s] fun z : ℂ => (z - 1) * riemannZeta z := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs.1.1] with z hz
        exact Z₁_eq_mul_riemannZeta_of_one_lt_re hz
      have hd1 : HasDerivAt (fun z : ℂ => (z - 1) * riemannZeta z)
          (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
        ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta (sub_ne_zero.mp hs1)).hasDerivAt
      rw [hev.deriv_eq, hd1.deriv, one_mul, Z₁_eq_mul_riemannZeta_of_one_lt_re hs.1.1]
      field_simp [hs1, hζ_ne]
    have hval_1x₀ : ∫ t in (1 : ℝ)..x₀, (t : ℂ) ^ (-s) = (1 - (x₀ : ℂ) ^ (1 - s)) / (s - 1) := by
      have h1s : (1 : ℂ) - s ≠ 0 := by intro h; exact hs1 (by linear_combination -h)
      have h1x₀ : (1 : ℝ) ≤ x₀ := by linarith
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => (t : ℂ) ^ (1 - s) / (1 - s)) (f' := fun t : ℝ => (t : ℂ) ^ (-s)) (a := 1) (b := x₀)
        (fun t ht => by
          rw [uIcc_of_le h1x₀] at ht
          have ht0 : 0 < t := by linarith [ht.1]
          exact ((hasDerivAt_ofReal_cpow_const ht0 (1 - s)).div_const (1 - s)).congr_deriv (by
            have : (1 : ℂ) - s - 1 = -s := by ring
            rw [this, mul_div_cancel_left₀ _ h1s]))
        (by
          have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Icc 1 x₀) :=
            Complex.continuous_ofReal.continuousOn.cpow_const fun t ht => Or.inl (by simp; linarith [ht.1])
          rw [← uIcc_of_le h1x₀] at hc
          exact hc.intervalIntegrable)
      rw [h, Complex.ofReal_one, Complex.one_cpow]; field_simp [hs1, h1s]; ring
    have hZ₁_ne : Z₁ s ≠ 0 := by
      rw [Z₁_eq_mul_riemannZeta_of_one_lt_re hs.1.1]; exact mul_ne_zero hs1 hζ_ne
    have hQ_eq : Q s = deriv riemannZeta s / riemannZeta s := by
      dsimp [Q]
      rw [hAB]; unfold F_holo; rw [hval_1x₀]
      have hZ_div : deriv Z₁ s / (s * Z₁ s) = (1 / (s - 1) + deriv riemannZeta s / riemannZeta s) / s := by
        rw [← hZ₁_deriv]; field_simp [hs0, hZ₁_ne]
      rw [hZ_div]
      field_simp [hs0, hs1, hζ_ne]; ring
    rw [hQ_eq, div_mul_cancel₀ _ hζ_ne]
  -- Antiderivative R of Q on D; then W(s) = exp(-R(s)) * ζ(s) has derivative 0 on D
  obtain ⟨R_ant, -, hR_d⟩ := exists_antideriv_on_rect (by norm_num : (1 / 2 : ℝ) < 3)
    (by linarith : (0 : ℝ) < ρ.im + 1) z₀ hz₀D hQ_diff
  let W (s : ℂ) : ℂ := Complex.exp (-R_ant s) * riemannZeta s
  have hW_eq : W z₀ = W ρ := hD_open.is_const_of_deriv_eq_zero hD_conv.isPreconnected (f := W)
    (fun s hs => by
      have h1 : HasDerivAt (fun z => Complex.exp (-R_ant z)) (Complex.exp (-R_ant s) * (-Q s)) s :=
        ((hR_d s hs).neg.cexp).congr_deriv (by dsimp only [Pi.neg_apply])
      have h2 : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
        (differentiableAt_riemannZeta (hD_ne1 s hs)).hasDerivAt
      exact (h1.fun_mul h2).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have h1 : HasDerivAt (fun z => Complex.exp (-R_ant z)) (Complex.exp (-R_ant s) * (-Q s)) s :=
        ((hR_d s hs).neg.cexp).congr_deriv (by dsimp only [Pi.neg_apply])
      have h2 : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
        (differentiableAt_riemannZeta (hD_ne1 s hs)).hasDerivAt
      rw [(h1.fun_mul h2).deriv, hzeta_ode s hs, Pi.zero_apply]; ring)
    hz₀D hρD
  have hW_ρ : W ρ = 0 := by simp [W, hζρ]
  have hW_z₀ : W z₀ = 0 := hW_eq.trans hW_ρ
  have hζz₀ : riemannZeta z₀ = 0 := (mul_eq_zero.mp hW_z₀).resolve_left (Complex.exp_ne_zero _)
  exact riemannZeta_ne_zero_of_one_lt_re (by simp [z₀]) hζz₀

end RobinConverse

theorem OMA.solution : OMA.R_RiemannHypothesis_robin_criterion_R1_H2_R1.H2 := by
  exact RobinConverse.robin_converse_proof

