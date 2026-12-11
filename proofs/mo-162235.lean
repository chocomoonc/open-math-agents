import OMAStatements.S_mo_162235

open MeasureTheory Set Filter Topology
open scoped Interval

/-!
The two iterated integrals disagree for the step kernel `1_{xy < 1}`.
The difference between that kernel and the Laplace kernel contributes an
absolutely integrable correction, so its two iterated integrals agree.
-/

namespace OMA.ParsevalCounterexample

noncomputable section

-- The primitives and their boundary term on the parameter half-line.
def p (s : ℝ) : ℝ := s⁻¹ ^ 2 + Real.sin (s ^ 2) * s⁻¹ ^ 3
def q (s : ℝ) : ℝ := s ^ 2 + 2 * s * Real.cos (s ^ 2)
def dp (s : ℝ) : ℝ :=
  -(2 * s⁻¹ ^ 3) + 2 * Real.cos (s ^ 2) * s⁻¹ ^ 2 -
    3 * Real.sin (s ^ 2) * s⁻¹ ^ 4
def dq (s : ℝ) : ℝ := 2 * s + 2 * Real.cos (s ^ 2) - 4 * s ^ 2 * Real.sin (s ^ 2)
def w (s : ℝ) : ℝ := Real.sin (s ^ 2) * s⁻¹ + Real.sin (2 * s ^ 2) * s⁻¹ ^ 2 / 2
def dw (s : ℝ) : ℝ := 2 * Real.cos (s ^ 2) - Real.sin (s ^ 2) * s⁻¹ ^ 2 +
  2 * Real.cos (2 * s ^ 2) * s⁻¹ - Real.sin (2 * s ^ 2) * s⁻¹ ^ 3

theorem p_deriv {s : ℝ} (hs : s ≠ 0) : HasDerivAt p (dp s) s := by
  have hi := (hasDerivAt_id s).inv hs
  have ht := (hasDerivAt_id s).pow 2
  convert (hi.pow 2).add (ht.sin.mul (hi.pow 3)) using 1 <;> try rfl
  simp only [dp, id_eq, Nat.cast_ofNat, Pi.pow_apply, Pi.inv_apply]
  ring_nf
  field_simp [hs]

theorem q_deriv (s : ℝ) : HasDerivAt q (dq s) s := by
  have ht := (hasDerivAt_id s).pow 2
  convert ht.add (((hasDerivAt_id s).const_mul 2).mul ht.cos) using 1 <;> try rfl
  simp only [dq, id_eq, Nat.cast_ofNat, Pi.pow_apply]
  ring

theorem w_deriv {s : ℝ} (hs : s ≠ 0) : HasDerivAt w (dw s) s := by
  have hi := (hasDerivAt_id s).inv hs
  have ht := (hasDerivAt_id s).pow 2
  convert (ht.sin.mul hi).add (((ht.const_mul 2).sin.mul (hi.pow 2)).div_const 2) using 1 <;> try rfl
  simp only [dw, id_eq, Nat.cast_ofNat, Pi.pow_apply, Pi.inv_apply]
  ring_nf
  field_simp [hs]
  ring

theorem p_limit : Tendsto p atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hsin : Tendsto (fun s : ℝ => Real.sin (s ^ 2) * s⁻¹ ^ 3) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun s : ℝ => s⁻¹ ^ 3)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s⁻¹ ^ 3)]
      exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
    · simpa using hi.pow 3
  unfold p
  simpa only [zero_add] using (show Tendsto (fun s : ℝ => s⁻¹ ^ 2) atTop (𝓝 0) by simpa using hi.pow 2).add hsin

theorem dp_bound {s : ℝ} (hs : 1 ≤ s) : |dp s| ≤ 7 * s⁻¹ ^ 2 := by
  have h0 : 0 ≤ s⁻¹ := by positivity
  have h1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have h3 : s⁻¹ ^ 3 ≤ s⁻¹ ^ 2 := pow_le_pow_of_le_one h0 h1 (by decide)
  have h4 : s⁻¹ ^ 4 ≤ s⁻¹ ^ 2 := pow_le_pow_of_le_one h0 h1 (by decide)
  have hc := Real.abs_cos_le_one (s ^ 2)
  have ha := Real.abs_sin_le_one (s ^ 2)
  calc
    |dp s| ≤ 2 * s⁻¹ ^ 3 + 2 * |Real.cos (s ^ 2)| * s⁻¹ ^ 2 +
        3 * |Real.sin (s ^ 2)| * s⁻¹ ^ 4 := by
      unfold dp
      exact (abs_sub _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_nonneg (by positivity : 0 ≤ s⁻¹ ^ 4)]
        gcongr
        exact (abs_add_le _ _).trans_eq (by
          rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * s⁻¹ ^ 3), abs_mul,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (by positivity : 0 ≤ s⁻¹ ^ 2)]))
    _ ≤ 7 * s⁻¹ ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg s⁻¹),
      mul_le_mul_of_nonneg_right ha (pow_nonneg h0 4)]

theorem dq_bound {s : ℝ} (hs : 1 ≤ s) : |dq s| ≤ 8 * s ^ 2 := by
  have hs0 : 0 ≤ s := by linarith
  have hc := Real.abs_cos_le_one (s ^ 2)
  have ha := Real.abs_sin_le_one (s ^ 2)
  calc
    |dq s| ≤ 2 * s + 2 * |Real.cos (s ^ 2)| + 4 * s ^ 2 * |Real.sin (s ^ 2)| := by
      unfold dq
      exact (abs_sub _ _).trans (by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * s ^ 2)]
        gcongr
        exact (abs_add_le _ _).trans_eq (by
          rw [abs_of_nonneg (by positivity : 0 ≤ 2 * s), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]))
    _ ≤ 8 * s ^ 2 := by nlinarith [sq_nonneg (s - 1), mul_le_mul_of_nonneg_left ha (sq_nonneg s)]

theorem remainder_identity {s : ℝ} (hs : s ≠ 0) :
    dp s * q s - dw s =
      -(4 * Real.cos (s ^ 2) + 2 * Real.sin (s ^ 2)) * s⁻¹ ^ 2 +
      (Real.sin (2 * s ^ 2) - 6 * Real.sin (s ^ 2) * Real.cos (s ^ 2)) * s⁻¹ ^ 3 := by
  have hcos := Real.cos_two_mul (s ^ 2)
  unfold dp q dw
  rw [hcos]
  ring_nf
  field_simp [hs]
  ring

theorem inv_power_integrable {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (fun s : ℝ => s⁻¹ ^ n) (Ioi 1) := by
  have hr := integrableOn_Ioi_rpow_of_lt (a := -(n : ℝ)) (c := 1) (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith) zero_lt_one
  simpa only [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast, inv_pow] using hr

theorem dp_integrable : IntegrableOn dp (Ioi 1) := by
  refine ((inv_power_integrable (n := 2) le_rfl).const_mul 7).mono'
    (by unfold dp; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  simpa [Real.norm_eq_abs] using dp_bound hs.le

theorem remainder_bound {s : ℝ} (hs : 1 ≤ s) :
    |dp s * q s - dw s| ≤ 13 * s⁻¹ ^ 2 := by
  have hs0 : 0 < s := by linarith
  have h0 : 0 ≤ s⁻¹ := by positivity
  have h1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have h3 : s⁻¹ ^ 3 ≤ s⁻¹ ^ 2 := pow_le_pow_of_le_one h0 h1 (by decide)
  rw [remainder_identity hs0.ne']
  have hfirst : |4 * Real.cos (s ^ 2) + 2 * Real.sin (s ^ 2)| ≤ 6 := by
    calc
      _ ≤ 4 * |Real.cos (s ^ 2)| + 2 * |Real.sin (s ^ 2)| := by
        simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using abs_add_le
            (4 * Real.cos (s ^ 2)) (2 * Real.sin (s ^ 2))
      _ ≤ _ := by linarith [Real.abs_cos_le_one (s ^ 2), Real.abs_sin_le_one (s ^ 2)]
  have hsecond : |Real.sin (2 * s ^ 2) - 6 * Real.sin (s ^ 2) * Real.cos (s ^ 2)| ≤ 7 := by
    calc
      _ ≤ |Real.sin (2 * s ^ 2)| + 6 * |Real.sin (s ^ 2)| * |Real.cos (s ^ 2)| := by
        simpa only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] using abs_sub
          (Real.sin (2 * s ^ 2)) (6 * Real.sin (s ^ 2) * Real.cos (s ^ 2))
      _ ≤ _ := by
        nlinarith [Real.abs_sin_le_one (2 * s ^ 2), Real.abs_sin_le_one (s ^ 2),
          Real.abs_cos_le_one (s ^ 2),
          mul_le_of_le_one_right (abs_nonneg (Real.sin (s ^ 2))) (Real.abs_cos_le_one (s ^ 2))]
  calc
    _ ≤ |-(4 * Real.cos (s ^ 2) + 2 * Real.sin (s ^ 2)) * s⁻¹ ^ 2| +
        |(Real.sin (2 * s ^ 2) - 6 * Real.sin (s ^ 2) * Real.cos (s ^ 2)) * s⁻¹ ^ 3| := abs_add_le _ _
    _ ≤ 13 * s⁻¹ ^ 2 := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ s⁻¹ ^ 2),
        abs_of_nonneg (by positivity : 0 ≤ s⁻¹ ^ 3)]
      nlinarith [mul_le_mul_of_nonneg_right hfirst (sq_nonneg s⁻¹),
        mul_le_mul_of_nonneg_right hsecond (pow_nonneg h0 3)]

theorem remainder_integrable : IntegrableOn (fun s => dp s * q s - dw s) (Ioi 1) := by
  refine ((inv_power_integrable (n := 2) le_rfl).const_mul 13).mono'
    (by unfold dp q dw; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  simpa [Real.norm_eq_abs] using remainder_bound hs.le

theorem sin_mul_inv_pow_limit {n : ℕ} (hn : n ≠ 0) (φ : ℝ → ℝ) :
    Tendsto (fun s : ℝ => Real.sin (φ s) * s⁻¹ ^ n) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun s : ℝ => s⁻¹ ^ n)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ s⁻¹ ^ n)]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
  · simpa [zero_pow hn] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow n

theorem cos_mul_inv_pow_limit {n : ℕ} (hn : n ≠ 0) (φ : ℝ → ℝ) :
    Tendsto (fun s : ℝ => Real.cos (φ s) * s⁻¹ ^ n) atTop (𝓝 0) := by
  simpa only [Real.sin_add_pi_div_two] using sin_mul_inv_pow_limit hn (fun s => φ s + Real.pi / 2)

theorem w_limit : Tendsto w atTop (𝓝 0) := by
  unfold w
  simpa only [zero_div, add_zero] using (show Tendsto (fun s : ℝ => Real.sin (s ^ 2) * s⁻¹) atTop (𝓝 0) by
    simpa only [pow_one] using sin_mul_inv_pow_limit (n := 1) (by decide) (fun s => s ^ 2)).add
    ((sin_mul_inv_pow_limit (n := 2) (by decide) (fun s => 2 * s ^ 2)).div_const 2)

theorem boundary_limit : Tendsto (fun s => p s * (q s - q 1)) atTop (𝓝 1) := by
  have hpq : Tendsto (fun s => p s * q s) atTop (𝓝 1) := by
    have hs := sin_mul_inv_pow_limit (n := 1) (by decide) (fun s => s ^ 2)
    have hc := cos_mul_inv_pow_limit (n := 1) (by decide) (fun s => s ^ 2)
    have h1 : Tendsto (fun s : ℝ => 1 + Real.sin (s ^ 2) * s⁻¹) atTop (𝓝 1) := by
      simpa only [pow_one, add_zero] using hs.const_add 1
    have h2 : Tendsto (fun s : ℝ => 1 + 2 * (Real.cos (s ^ 2) * s⁻¹)) atTop (𝓝 1) := by
      simpa only [pow_one, mul_zero, add_zero] using (hc.const_mul 2).const_add 1
    apply (by simpa only [mul_one] using h1.mul h2 : Tendsto
      (fun s : ℝ => (1 + Real.sin (s ^ 2) * s⁻¹) * (1 + 2 * (Real.cos (s ^ 2) * s⁻¹)))
      atTop (𝓝 1)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    unfold p q
    field_simp
  simpa only [mul_sub, mul_zero, zero_mul, sub_zero] using hpq.sub (p_limit.mul_const (q 1))

theorem sharp_limits : ∃ I J : ℝ,
    Tendsto (fun T => ∫ s in 1..T, -dp s * (q s - q 1)) atTop (𝓝 I) ∧
    Tendsto (fun T => ∫ s in 1..T, p s * dq s) atTop (𝓝 J) ∧
    I - J = -1 := by
  have hdi : ∀ T : ℝ, 1 ≤ T → IntervalIntegrable dp volume 1 T := by
    intro T hT
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
      (dp_integrable.mono_set Ioc_subset_Ioi_self)
  have hdq : Continuous dq := by unfold dq; fun_prop
  have hpq : ∃ L : ℝ, Tendsto (fun T => ∫ s in 1..T, dp s * q s) atTop (𝓝 L) := by
    refine ⟨(∫ s in Ioi 1, dp s * q s - dw s) - w 1, ?_⟩
    have hl := (intervalIntegral_tendsto_integral_Ioi 1 remainder_integrable tendsto_id).add
      (w_limit.sub_const (w 1))
    simp only [id_eq, zero_sub, ← sub_eq_add_neg] at hl
    apply hl.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hiw : IntervalIntegrable dw volume 1 T := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hT]
      intro s hs
      have h0 : s ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1)
      unfold dw
      fun_prop
    have hrem := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
      (remainder_integrable.mono_set Ioc_subset_Ioi_self)
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (f := w)
      (fun s hs => w_deriv (by rw [uIcc_of_le hT] at hs; exact ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1))) hiw,
      ← intervalIntegral.integral_add hrem hiw]
    exact intervalIntegral.integral_congr (fun s _ => sub_add_cancel _ _)
  obtain ⟨L, hL⟩ := hpq
  have hD := intervalIntegral_tendsto_integral_Ioi 1 dp_integrable tendsto_id
  simp only [id_eq] at hD
  let I := -L + (∫ s in Ioi 1, dp s) * q 1
  have hI : Tendsto (fun T => ∫ s in 1..T, -dp s * (q s - q 1)) atTop (𝓝 I) := by
    apply (hL.neg.add (hD.mul_const (q 1))).congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hq : Continuous q := by unfold q; fun_prop
    rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_mul_const]
    have hneg : IntervalIntegrable (fun s => -(dp s * q s)) volume 1 T :=
      ((hdi T hT).mul_continuousOn hq.continuousOn).neg
    rw [← intervalIntegral.integral_add hneg ((hdi T hT).mul_const (q 1))]
    exact intervalIntegral.integral_congr (fun s _ => by change -(dp s * q s) + dp s * q 1 = _; ring)
  refine ⟨I, I + 1, hI, ?_, by ring⟩
  apply (hI.add boundary_limit).congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hderiv : ∀ s ∈ uIcc 1 T, HasDerivAt p (dp s) s := by
    rw [uIcc_of_le hT]
    exact fun s hs => p_deriv (ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1))
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hderiv
    (fun s _ => (q_deriv s).sub_const (q 1)) (hdi T hT) (hdq.intervalIntegrable 1 T)]
  simp only [sub_self, mul_zero, sub_zero]
  have hq : Continuous q := by unfold q; fun_prop
  rw [show (fun s => -dp s * (q s - q 1)) = fun s => -(dp s * (q s - q 1)) by
    funext s; ring, intervalIntegral.integral_neg]
  ring


-- Change of variables from the parameter half-line to the two supports.
def xmap (s : ℝ) := Real.exp (-(s ^ 3))
def ymap (s : ℝ) := Real.exp (s ^ 3)
def xinv (x : ℝ) := (-Real.log x) ^ (3⁻¹ : ℝ)
def yinv (y : ℝ) := (Real.log y) ^ (3⁻¹ : ℝ)
def jac (z s : ℝ) := 3 * s ^ 2 * z

theorem xmap_deriv (s : ℝ) : HasDerivAt xmap (-jac (xmap s) s) s := by
  convert ((hasDerivAt_id s).pow 3).neg.exp using 1 <;> try rfl
  simp only [jac, xmap, id_eq, Pi.pow_apply, Pi.neg_apply, Nat.cast_ofNat]
  ring

theorem ymap_deriv (s : ℝ) : HasDerivAt ymap (jac (ymap s) s) s := by
  convert ((hasDerivAt_id s).pow 3).exp using 1 <;> try rfl
  simp only [jac, ymap, id_eq, Pi.pow_apply, Nat.cast_ofNat]
  ring

theorem xmap_anti : StrictAntiOn xmap (Ici 0) := by
  intro s hs t ht hst
  apply Real.exp_lt_exp.mpr
  have h := pow_lt_pow_left₀ hst hs (by decide : 3 ≠ 0)
  linarith

theorem ymap_mono : StrictMonoOn ymap (Ici 0) := by
  intro s hs t ht hst
  exact Real.exp_lt_exp.mpr (pow_lt_pow_left₀ hst hs (by decide : 3 ≠ 0))

theorem xinv_xmap {s : ℝ} (hs : 0 ≤ s) : xinv (xmap s) = s := by
  unfold xinv xmap
  rw [Real.log_exp, neg_neg]
  exact Real.pow_rpow_inv_natCast hs (by decide : 3 ≠ 0)

theorem yinv_ymap {s : ℝ} (hs : 0 ≤ s) : yinv (ymap s) = s := by
  unfold yinv ymap
  rw [Real.log_exp]
  exact Real.pow_rpow_inv_natCast hs (by decide : 3 ≠ 0)

theorem xmap_xinv {x : ℝ} (hx : 0 < x) (h : x ≤ 1) : xmap (xinv x) = x := by
  have hl : 0 ≤ -Real.log x := neg_nonneg.mpr (Real.log_nonpos hx.le h)
  unfold xmap xinv
  have he : ((-Real.log x) ^ (3⁻¹ : ℝ)) ^ (3 : ℕ) = -Real.log x := by
    exact Real.rpow_inv_natCast_pow hl (by decide : 3 ≠ 0)
  rw [he, neg_neg, Real.exp_log hx]

theorem ymap_yinv {y : ℝ} (h : 1 ≤ y) : ymap (yinv y) = y := by
  have hl : 0 ≤ Real.log y := Real.log_nonneg h
  unfold ymap yinv
  have he : (Real.log y ^ (3⁻¹ : ℝ)) ^ (3 : ℕ) = Real.log y := by
    exact Real.rpow_inv_natCast_pow hl (by decide : 3 ≠ 0)
  rw [he, Real.exp_log (by linarith)]

theorem xinv_limit : Tendsto xinv (𝓝[>] 0) atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (3⁻¹ : ℝ))).comp
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)

theorem yinv_limit : Tendsto yinv atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (3⁻¹ : ℝ))).comp Real.tendsto_log_atTop

theorem xmap_image_Ioi {a : ℝ} (ha : 0 ≤ a) :
    xmap '' Ioi a = Ioo 0 (xmap a) := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨Real.exp_pos _, xmap_anti ha (ha.trans hs.le) hs⟩
  · intro hx
    have hxa : xmap a ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ a ^ 3 := pow_nonneg ha _
      linarith)
    have hh := xmap_xinv hx.1 (hx.2.le.trans hxa)
    have hnon : 0 ≤ xinv x := Real.rpow_nonneg
      (neg_nonneg.mpr (Real.log_nonpos hx.1.le (hx.2.le.trans hxa))) _
    refine ⟨xinv x, ?_, hh⟩
    change a < xinv x
    by_contra! hle
    have hle2 := xmap_anti.antitoneOn (show xinv x ∈ Ici 0 from hnon)
      (show a ∈ Ici 0 from ha) hle
    rw [hh] at hle2
    exact (not_le_of_gt hx.2) hle2

theorem ymap_image_Ioi {a : ℝ} (ha : 0 ≤ a) :
    ymap '' Ioi a = Ioi (ymap a) := by
  apply ContinuousOn.image_Ioi_of_strictMonoOn (by unfold ymap; fun_prop)
    (ymap_mono.mono (Ici_subset_Ici.mpr ha))
  exact Real.tendsto_exp_atTop.comp (tendsto_pow_atTop (by decide : 3 ≠ 0))

def f (x : ℝ) := (Ioo 0 (xmap 1)).indicator (fun x => -dp (xinv x) / jac x (xinv x)) x
def g (y : ℝ) := (Ioi (ymap 1)).indicator (fun y => dq (yinv y) / jac y (yinv y)) y

theorem measurable_f : Measurable f := by
  unfold f
  apply Measurable.indicator _ measurableSet_Ioo
  unfold dp xinv jac
  fun_prop

theorem measurable_g : Measurable g := by
  unfold g
  apply Measurable.indicator _ measurableSet_Ioi
  unfold dq yinv jac
  fun_prop

theorem xjac_f {s : ℝ} (hs : 1 < s) : jac (xmap s) s * f (xmap s) = -dp s := by
  have hs0 : 0 < s := by linarith
  have hx : xmap s ∈ Ioo 0 (xmap 1) :=
    ⟨Real.exp_pos _, xmap_anti (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1)) (mem_Ici.mpr hs0.le) hs⟩
  unfold f
  rw [indicator_of_mem hx, xinv_xmap hs0.le, mul_div_cancel₀]
  unfold jac xmap
  positivity

theorem yjac_g {s : ℝ} (hs : 1 < s) : jac (ymap s) s * g (ymap s) = dq s := by
  have hs0 : 0 < s := by linarith
  have hy : ymap s ∈ Ioi (ymap 1) := ymap_mono (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1)) (mem_Ici.mpr hs0.le) hs
  unfold g
  rw [indicator_of_mem hy, yinv_ymap hs0.le, mul_div_cancel₀]
  unfold jac ymap
  positivity

theorem f_integrable : Integrable f := by
  have hrestrict : IntegrableOn f (Ioo 0 (xmap 1)) := by
    rw [← xmap_image_Ioi zero_le_one]
    apply (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun s _ => (xmap_deriv s).hasDerivWithinAt)
      (xmap_anti.injOn.mono (fun s hs => show 0 ≤ s from zero_le_one.trans hs.le)) _).2
    refine dp_integrable.neg.congr_fun (fun s hs => ?_) measurableSet_Ioi
    have hj : 0 ≤ jac (xmap s) s := by unfold jac xmap; positivity
    rw [abs_neg, abs_of_nonneg hj, smul_eq_mul]
    exact (xjac_f hs).symm
  exact hrestrict.integrable_of_forall_notMem_eq_zero (fun x hx => indicator_of_notMem hx _)

theorem g_bound {y : ℝ} (hy : 0 < y) : |g y| ≤ (8 / 3) / y := by
  by_cases hh : y ∈ Ioi (ymap 1)
  · rw [← ymap_image_Ioi zero_le_one] at hh
    obtain ⟨s, hs, rfl⟩ := hh
    have hs0 : 0 < s := by have : 1 < s := hs; linarith
    have hy0 : 0 < ymap s := Real.exp_pos _
    have hj : 0 < jac (ymap s) s := by unfold jac; positivity
    have hg : g (ymap s) = dq s / jac (ymap s) s :=
      (eq_div_iff hj.ne').2 (by rw [mul_comm]; exact yjac_g hs)
    rw [hg, abs_div, abs_of_pos hj]
    apply (div_le_iff₀ hj).2
    have he : 8 * s ^ 2 = (8 / 3 : ℝ) / ymap s * jac (ymap s) s := by
      unfold jac
      field_simp
    rw [← he]
    exact dq_bound hs.le
  · simp only [g, indicator_of_notMem hh, abs_zero]
    positivity


-- An integrable majorant for the difference of the kernels.
def step (z : ℝ) : ℝ := if z < 1 then 1 else 0
def err (z : ℝ) : ℝ := Real.exp (-z) - step z
def cap (z : ℝ) : ℝ := (Ioi 0).indicator (fun z => (1 + z)⁻¹ ^ 2) z
def correction (x y : ℝ) := f x * g y * err (x * y)

theorem step_measurable : Measurable step :=
  measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const

theorem cap_integrable : Integrable cap := by
  unfold cap
  rw [integrable_indicator_iff measurableSet_Ioi]
  have hi : (fun z : ℝ => 1 + z) '' Ioi 0 = Ioi 1 := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact mem_Ioi.mpr (lt_add_of_pos_right 1 (mem_Ioi.mp ht))
    · intro hz
      exact ⟨z - 1, mem_Ioi.mpr (sub_pos.mpr (mem_Ioi.mp hz)), by ring⟩
  have hi' : IntegrableOn (fun z : ℝ => z⁻¹ ^ 2) ((fun z : ℝ => 1 + z) '' Ioi 0) := by
    rw [hi]
    exact inv_power_integrable (n := 2) le_rfl
  exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun z _ => ((hasDerivAt_id z).const_add 1).hasDerivWithinAt)
    (fun _ _ _ _ h => add_left_cancel h) (fun z => z⁻¹ ^ 2)).1
      hi' |>.congr_fun
        (fun z _ => by simp) measurableSet_Ioi

theorem cap_nonnegative (z : ℝ) : 0 ≤ cap z := by
  unfold cap
  exact indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem err_bound {z : ℝ} (hz : 0 < z) : |err z| ≤ 4 * z * (1 + z)⁻¹ ^ 2 := by
  have hE : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hz1 : 0 < 1 + z := by positivity
  have hden : 0 < (1 + z) ^ 2 := sq_pos_of_pos hz1
  unfold err step
  split_ifs with h
  · rw [abs_of_nonpos (sub_nonpos.mpr hE), inv_pow, ← div_eq_mul_inv]
    rw [neg_sub]
    apply (le_div_iff₀ hden).2
    have h0 : 1 - Real.exp (-z) ≤ z := by linarith [Real.add_one_le_exp (-z)]
    have hb : (1 + z) ^ 2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr h.le) hz.le]
    calc
      _ ≤ z * (1 + z) ^ 2 := mul_le_mul_of_nonneg_right h0 hden.le
      _ ≤ 4 * z := by nlinarith [mul_le_mul_of_nonneg_left hb hz.le]
  · rw [sub_zero, abs_of_pos (Real.exp_pos _), inv_pow, ← div_eq_mul_inv]
    have h1 : 1 ≤ z := le_of_not_gt h
    have h0 : Real.exp (-z) ≤ z⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hz (by linarith [Real.add_one_le_exp z])
    have hb : (1 + z) ^ 2 ≤ 4 * z ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) hz.le]
    apply (le_div_iff₀ hden).2
    calc
      _ ≤ z⁻¹ * (1 + z) ^ 2 := mul_le_mul_of_nonneg_right h0 hden.le
      _ ≤ z⁻¹ * (4 * z ^ 2) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hz.le)
      _ = 4 * z := by field_simp

theorem f_zero_nonpos {x : ℝ} (hx : x ≤ 0) : f x = 0 :=
  indicator_of_notMem (fun h => (not_lt_of_ge hx) h.1) _

theorem ymap_one_gt_one : 1 < ymap 1 := Real.one_lt_exp_iff.mpr (by norm_num)

theorem g_zero_le_one {y : ℝ} (hy : y ≤ 1) : g y = 0 :=
  indicator_of_notMem (fun h => (not_lt_of_ge (hy.trans ymap_one_gt_one.le)) h) _

theorem correction_bound {x : ℝ} (hx : 0 < x) (y : ℝ) :
    |correction x y| ≤ (32 / 3) * |f x| * (x * cap (x * y)) := by
  by_cases hy : 0 < y
  · have hxy : 0 < x * y := mul_pos hx hy
    unfold correction cap
    rw [abs_mul, abs_mul, indicator_of_mem (mem_Ioi.mpr hxy)]
    calc
      _ ≤ |f x| * ((8 / 3) / y) * (4 * (x * y) * (1 + x * y)⁻¹ ^ 2) := by
        gcongr
        · exact g_bound hy
        · exact err_bound hxy
      _ = _ := by field_simp; ring
  · have hgy : g y = 0 := g_zero_le_one ((le_of_not_gt hy).trans zero_le_one)
    simp only [correction, hgy, mul_zero, zero_mul, abs_zero]
    positivity [cap_nonnegative (x * y)]

theorem correction_measurable : Measurable (Function.uncurry correction) := by
  have he : Measurable err := (Real.continuous_exp.measurable.comp measurable_neg).sub step_measurable
  unfold Function.uncurry correction
  have := measurable_f
  have := measurable_g
  fun_prop

theorem correction_row_integrable (x : ℝ) : Integrable (correction x) := by
  by_cases hx : 0 < x
  · have hm : Integrable (fun y => x * cap (x * y)) :=
      ((integrable_comp_mul_left_iff cap hx.ne').2 cap_integrable).const_mul x
    apply (hm.const_mul ((32 / 3) * |f x|)).mono'
    · exact (correction_measurable.comp (by fun_prop : Measurable (fun y : ℝ => (x, y)))).aestronglyMeasurable
    · exact ae_of_all _ (fun y => by simpa only [Real.norm_eq_abs] using correction_bound hx y)
  · change Integrable (fun y => f x * g y * err (x * y))
    simp [f_zero_nonpos (le_of_not_gt hx)]

theorem correction_integrable : Integrable (Function.uncurry correction) (volume.prod volume) := by
  refine (integrable_prod_iff correction_measurable.aestronglyMeasurable).2
    ⟨ae_of_all _ correction_row_integrable, ?_⟩
  let C := (32 / 3) * ∫ y, cap y
  have hm : AEStronglyMeasurable (fun x => ∫ y, ‖correction x y‖) volume :=
    correction_measurable.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  refine (f_integrable.norm.const_mul C).mono' hm (ae_of_all _ (fun x => ?_))
  change ‖∫ y, ‖correction x y‖‖ ≤ C * ‖f x‖
  have hnon : 0 ≤ ∫ y, ‖correction x y‖ := integral_nonneg (fun _ => norm_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnon]
  by_cases hx : 0 < x
  · have hi : Integrable (fun y => ((32 / 3) * |f x|) * (x * cap (x * y))) :=
      (((integrable_comp_mul_left_iff cap hx.ne').2 cap_integrable).const_mul x).const_mul _
    apply (integral_mono (correction_row_integrable x).norm hi
      (fun y => by simpa only [Real.norm_eq_abs] using correction_bound hx y)).trans
    rw [integral_const_mul, integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
      abs_of_pos (inv_pos.mpr hx), ← mul_assoc x x⁻¹, mul_inv_cancel₀ hx.ne', one_mul]
    unfold C
    simp only [Real.norm_eq_abs]
    ring_nf
    exact le_rfl
  · simp only [correction, f_zero_nonpos (le_of_not_gt hx), zero_mul, norm_zero,
      integral_zero, mul_zero, le_refl]


theorem g_bounded (y : ℝ) : |g y| ≤ 3 := by
  by_cases hy : y ≤ 1
  · simp [g_zero_le_one hy]
  · have hp : 0 < y := zero_lt_one.trans (lt_of_not_ge hy)
    refine (g_bound hp).trans ?_
    exact (div_le_iff₀ hp).2 (by linarith)

theorem g_intervalIntegrable (a b : ℝ) : IntervalIntegrable g volume a b := by
  apply (intervalIntegrable_iff').2
  apply (integrableOn_const (C := (3 : ℝ)) (hs := ((isCompact_uIcc : IsCompact (uIcc a b)).measure_lt_top (μ := volume)).ne)).mono'
  · exact measurable_g.aestronglyMeasurable
  · exact ae_of_all _ (fun y => by simpa only [Real.norm_eq_abs] using g_bounded y)

-- The two iterated integrals for the step kernel.
theorem xmap_image_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    xmap '' Ioo a b = Ioo (xmap b) (xmap a) := by
  apply ContinuousOn.image_Ioo_of_strictAntiOn hab (by unfold xmap; fun_prop)
  exact xmap_anti.mono (fun _ h => mem_Ici.mpr (ha.trans h.1))

theorem ymap_image_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ymap '' Ioo a b = Ioo (ymap a) (ymap b) := by
  apply ContinuousOn.image_Ioo_of_strictMonoOn hab (by unfold ymap; fun_prop)
  exact ymap_mono.mono (fun _ h => mem_Ici.mpr (ha.trans h.1))

theorem xmap_mul_ymap (s : ℝ) : xmap s * ymap s = 1 := by
  rw [xmap, ymap, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem xmap_mul_lt_one (s y : ℝ) : xmap s * y < 1 ↔ y < ymap s := by
  rw [← xmap_mul_ymap s]
  exact mul_lt_mul_iff_of_pos_left (Real.exp_pos _)

theorem mul_ymap_lt_one (s x : ℝ) : x * ymap s < 1 ↔ x < xmap s := by
  rw [← xmap_mul_ymap s]
  exact mul_lt_mul_iff_of_pos_right (Real.exp_pos _)

theorem p_tail {s : ℝ} (hs : 1 ≤ s) : ∫ t in Ioi s, -dp t = p s := by
  have hi : IntegrableOn (fun t => -dp t) (Ioi s) :=
    dp_integrable.neg.mono_set (Ioi_subset_Ioi hs)
  have h1 := intervalIntegral_tendsto_integral_Ioi s hi tendsto_id
  have h2 := (p_limit.neg.const_add (p s))
  simp only [neg_zero, add_zero] at h2
  apply tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_ge_atTop s] with T hT
  have hd : ∀ t ∈ uIcc s T, HasDerivAt (fun t => -p t) (-dp t) t := by
    rw [uIcc_of_le hT]
    intro t ht
    exact (p_deriv (ne_of_gt (zero_lt_one.trans_le (hs.trans ht.1)))).neg
  rw [id_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
      (hi.mono_set Ioc_subset_Ioi_self))]
  ring

theorem sharp_row_function {s : ℝ} :
    (fun y => g y * step (xmap s * y)) = (Ioo (ymap 1) (ymap s)).indicator g := by
  funext y
  by_cases hg : y ∈ Ioi (ymap 1)
  · have hg' : ymap 1 < y := hg
    by_cases hy : y < ymap s
    · rw [indicator_of_mem (mem_Ioo.mpr ⟨hg', hy⟩), step, if_pos ((xmap_mul_lt_one s y).2 hy), mul_one]
    · rw [indicator_of_notMem (fun hc => hy hc.2), step, if_neg (fun h => hy ((xmap_mul_lt_one s y).1 h)), mul_zero]
  · have he : g y = 0 := indicator_of_notMem hg _
    rw [indicator_of_notMem (fun hc => hg (mem_Ioi.mpr hc.1)), he, zero_mul]

theorem sharp_row {s : ℝ} (hs : 1 < s) :
    ∫ y, g y * step (xmap s * y) = q s - q 1 := by
  rw [sharp_row_function, integral_indicator measurableSet_Ioo, ← ymap_image_Ioo zero_le_one hs.le,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t _ => (ymap_deriv t).hasDerivWithinAt)
      (ymap_mono.injOn.mono (fun t ht => mem_Ici.mpr (zero_le_one.trans ht.1.le))) g]
  calc
    _ = ∫ t in Ioo 1 s, dq t := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      dsimp only
      rw [abs_of_nonneg (show 0 ≤ jac (ymap t) t by unfold jac ymap; positivity), smul_eq_mul]
      exact yjac_g ht.1
    _ = q s - q 1 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => q_deriv t)
        ((show Continuous dq by unfold dq; fun_prop).intervalIntegrable _ _)

theorem sharp_col_function {s : ℝ} (hs : 1 < s) :
    (fun x => f x * step (x * ymap s)) = (Ioo 0 (xmap s)).indicator f := by
  funext x
  have hxs : xmap s < xmap 1 :=
    xmap_anti (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
      (mem_Ici.mpr (zero_le_one.trans hs.le)) hs
  by_cases hx : x < xmap s
  · rw [step, if_pos ((mul_ymap_lt_one s x).2 hx), mul_one]
    by_cases hx0 : 0 < x
    · rw [indicator_of_mem (mem_Ioo.mpr ⟨hx0, hx⟩)]
    · rw [indicator_of_notMem (fun hc => hx0 hc.1), f_zero_nonpos (le_of_not_gt hx0)]
  · rw [step, if_neg (fun h => hx ((mul_ymap_lt_one s x).1 h)), mul_zero,
      indicator_of_notMem (fun hc => hx hc.2)]

theorem sharp_col {s : ℝ} (hs : 1 < s) :
    ∫ x, f x * step (x * ymap s) = p s := by
  rw [sharp_col_function hs, integral_indicator measurableSet_Ioo,
    ← xmap_image_Ioi (zero_le_one.trans hs.le),
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ => (xmap_deriv t).hasDerivWithinAt)
      (xmap_anti.injOn.mono (fun t ht => mem_Ici.mpr (zero_le_one.trans (hs.le.trans ht.le)))) f,
    ← p_tail hs.le]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [abs_neg, abs_of_nonneg (show 0 ≤ jac (xmap t) t by unfold jac xmap; positivity), smul_eq_mul]
  exact xjac_f (hs.trans ht)

def sharpF (x : ℝ) := f x * (q (xinv x) - q 1)
def sharpG (y : ℝ) := g y * p (max 1 (yinv y))

theorem sharpF_interval {s : ℝ} (hs : 1 ≤ s) :
    ∫ x in xmap s..xmap 1, sharpF x = ∫ t in 1..s, -dp t * (q t - q 1) := by
  have hxs := xmap_anti.antitoneOn (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (mem_Ici.mpr (zero_le_one.trans hs)) hs
  rw [intervalIntegral.integral_of_le hxs, intervalIntegral.integral_of_le hs,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← xmap_image_Ioo zero_le_one hs,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t _ => (xmap_deriv t).hasDerivWithinAt)
      (xmap_anti.injOn.mono (fun t ht => mem_Ici.mpr (zero_le_one.trans ht.1.le))) sharpF]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [abs_neg, abs_of_nonneg (show 0 ≤ jac (xmap t) t by unfold jac xmap; positivity),
    smul_eq_mul, sharpF, xinv_xmap (zero_le_one.trans ht.1.le), ← mul_assoc, xjac_f ht.1]

theorem sharpG_interval {s : ℝ} (hs : 1 ≤ s) :
    ∫ y in ymap 1..ymap s, sharpG y = ∫ t in 1..s, p t * dq t := by
  have hys := ymap_mono.monotoneOn (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (mem_Ici.mpr (zero_le_one.trans hs)) hs
  rw [intervalIntegral.integral_of_le hys, intervalIntegral.integral_of_le hs,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
    ← ymap_image_Ioo zero_le_one hs,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t _ => (ymap_deriv t).hasDerivWithinAt)
      (ymap_mono.injOn.mono (fun t ht => mem_Ici.mpr (zero_le_one.trans ht.1.le))) sharpG]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [abs_of_nonneg (show 0 ≤ jac (ymap t) t by unfold jac ymap; positivity),
    smul_eq_mul, sharpG, yinv_ymap (zero_le_one.trans ht.1.le), max_eq_right ht.1.le, ← mul_assoc, yjac_g ht.1, mul_comm]


-- Restore the original independent endpoint limits.
abbrev cuts : Filter (ℝ × ℝ) := (𝓝[>] (0 : ℝ)) ×ˢ atTop

theorem cuts_left : Tendsto Prod.fst cuts (𝓝 (0 : ℝ)) :=
  tendsto_fst.mono_right nhdsWithin_le_nhds

theorem cuts_right : Tendsto Prod.snd cuts atTop := tendsto_snd

theorem xmap_one_lt_ymap_one : xmap 1 < ymap 1 := Real.exp_lt_exp.mpr (by norm_num)

theorem endpoints : ∀ᶠ ab in cuts, 0 < ab.1 ∧ ab.1 < xmap 1 ∧ ymap 1 < ab.2 := by
  have ha : ∀ᶠ ab in cuts, 0 < ab.1 :=
    (tendsto_fst : Tendsto Prod.fst cuts (𝓝[>] (0 : ℝ))).eventually self_mem_nhdsWithin
  filter_upwards [ha, cuts_left.eventually_lt_const (Real.exp_pos _),
    cuts_right.eventually (eventually_gt_atTop (ymap 1))] with ab h0 h1 h2
  exact ⟨h0, h1, h2⟩

theorem sharp_cut_limits : ∃ I J : ℝ,
    Tendsto (fun ab : ℝ × ℝ => ∫ t in ab.1..ab.2, sharpF t) cuts (𝓝 I) ∧
    Tendsto (fun ab : ℝ × ℝ => ∫ t in ab.1..ab.2, sharpG t) cuts (𝓝 J) ∧
    I - J = -1 := by
  obtain ⟨I, J, hI, hJ, hIJ⟩ := sharp_limits
  refine ⟨I, J, ?_, ?_, hIJ⟩
  · apply (hI.comp (xinv_limit.comp (tendsto_fst : Tendsto Prod.fst cuts (𝓝[>] (0 : ℝ))))).congr'
    filter_upwards [endpoints] with ab hab
    obtain ⟨ha0, ha, hb⟩ := hab
    have hsx : ab.1 ∈ xmap '' Ioi 1 := by
      rw [xmap_image_Ioi zero_le_one]
      exact mem_Ioo.mpr ⟨ha0, ha⟩
    obtain ⟨s, hs, hx⟩ := hsx
    change 1 < s at hs
    have hx' : xinv ab.1 = s := by rw [← hx, xinv_xmap (zero_le_one.trans hs.le)]
    change (∫ t in 1..xinv ab.1, -dp t * (q t - q 1)) = _
    rw [hx', ← sharpF_interval hs.le, hx, intervalIntegral.integral_of_le ha.le,
      intervalIntegral.integral_of_le (ha.trans (xmap_one_lt_ymap_one.trans hb)).le]
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_right (xmap_one_lt_ymap_one.trans hb).le)
    intro x hx
    have hn : ¬ x < xmap 1 := fun h => hx.2 (mem_Ioc.mpr ⟨hx.1.1, h.le⟩)
    unfold sharpF f
    rw [indicator_of_notMem (fun h => hn h.2), zero_mul]
  · apply (hJ.comp (yinv_limit.comp cuts_right)).congr'
    filter_upwards [endpoints] with ab hab
    obtain ⟨ha0, ha, hb⟩ := hab
    have hsy : ab.2 ∈ ymap '' Ioi 1 := by
      rw [ymap_image_Ioi zero_le_one]
      exact mem_Ioi.mpr hb
    obtain ⟨s, hs, hy⟩ := hsy
    change 1 < s at hs
    have hy' : yinv ab.2 = s := by rw [← hy, yinv_ymap (zero_le_one.trans hs.le)]
    change (∫ t in 1..yinv ab.2, p t * dq t) = _
    rw [hy', ← sharpG_interval hs.le, hy, intervalIntegral.integral_of_le hb.le,
      intervalIntegral.integral_of_le (ha.trans (xmap_one_lt_ymap_one.trans hb)).le]
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      (Ioc_subset_Ioc_left (ha.trans xmap_one_lt_ymap_one).le)
    intro y hy
    have hn : ¬ ymap 1 < y := fun h => hy.2 (mem_Ioc.mpr ⟨h, hy.1.2⟩)
    unfold sharpG g
    rw [indicator_of_notMem (fun h => hn (mem_Ioi.mp h)), zero_mul]

theorem integrable_cut_limit {h : ℝ → ℝ} (hi : Integrable h)
    (hzero : ∀ x ≤ 0, h x = 0) :
    Tendsto (fun ab : ℝ × ℝ => ∫ t in ab.1..ab.2, h t) cuts (𝓝 (∫ t, h t)) := by
  have hwhole := intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn cuts_right
  have he : (∫ t in Ioi (0 : ℝ), h t) = ∫ t, h t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => hzero t (le_of_not_gt (fun hh => ht (mem_Ioi.mpr hh))))
  rw [he] at hwhole
  have hsmall := (intervalIntegral.continuous_primitive
    (fun a b => hi.intervalIntegrable (a := a) (b := b)) 0).continuousAt.tendsto.comp cuts_left
  simp only [intervalIntegral.integral_same] at hsmall
  have hlimit := hwhole.sub hsmall
  simp only [sub_zero] at hlimit
  apply hlimit.congr
  intro ab
  change (∫ t in 0..ab.2, h t) - (∫ t in 0..ab.1, h t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (a := 0) (b := ab.1)) (hi.intervalIntegrable (b := ab.2))]
  ring

def lap (h : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioi 0, (h t : ℂ) * Complex.exp (-z * (t : ℂ))

theorem lap_real {h : ℝ → ℝ} (hzero : ∀ x ≤ 0, h x = 0) (x : ℝ) :
    lap h (x : ℂ) = ((∫ t, h t * Real.exp (-x * t) : ℝ) : ℂ) := by
  unfold lap
  simp_rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, integral_complex_ofReal]
  congr 1
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => by rw [hzero t (le_of_not_gt ht), zero_mul])

open OMA.S_mo_162235

theorem hasLaplace_ofReal {h : ℝ → ℝ} (hloc : LocallyIntegrable h)
    (hint : ∀ z : ℂ, 0 < z.re →
      IntegrableOn (fun t : ℝ => (h t : ℂ) * Complex.exp (-z * (t : ℂ))) (Ioi 0)) :
    HasLaplace (fun t => (h t : ℂ)) (lap h) := by
  refine ⟨?_, fun z hz => ?_⟩
  · apply LocallyIntegrable.locallyIntegrableOn
    rw [locallyIntegrable_iff]
    intro k hk
    exact (hloc.integrableOn_isCompact hk).ofReal
  · simpa only [id_eq, lap] using intervalIntegral_tendsto_integral_Ioi 0 (hint z hz) tendsto_id

theorem f_lap : HasLaplace (fun t => (f t : ℂ)) (lap f) := by
  apply hasLaplace_ofReal f_integrable.locallyIntegrable
  intro z hz
  refine f_integrable.norm.integrableOn.mono' (by
    have := measurable_f
    fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_real, Complex.norm_exp]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply Real.exp_le_one_iff.mpr
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) ht.le

theorem g_lap : HasLaplace (fun t => (g t : ℂ)) (lap g) := by
  apply hasLaplace_ofReal
  · rw [locallyIntegrable_iff]
    intro k hk
    apply (integrableOn_const (C := (3 : ℝ)) (hs := (hk.measure_lt_top (μ := volume)).ne)).mono'
      measurable_g.aestronglyMeasurable
    exact ae_of_all _ (fun y => by simpa only [Real.norm_eq_abs] using g_bounded y)
  · intro z hz
    have he := (integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa) 0).norm.const_mul (3 : ℝ)
    apply he.mono' (by have := measurable_g; fun_prop)
    exact ae_of_all _ (fun t => by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using g_bounded t)
        (norm_nonneg _))


def cF (x : ℝ) := ∫ y, correction x y
def cG (y : ℝ) := ∫ x, correction x y

theorem cF_limit : Tendsto (fun ab : ℝ × ℝ => ∫ t in ab.1..ab.2, cF t) cuts
    (𝓝 (∫ t, cF t)) := by
  apply integrable_cut_limit correction_integrable.integral_prod_left
  intro x hx
  simp [correction, f_zero_nonpos hx]

theorem cG_limit : Tendsto (fun ab : ℝ × ℝ => ∫ t in ab.1..ab.2, cG t) cuts
    (𝓝 (∫ t, cF t)) := by
  rw [show (∫ t, cF t) = ∫ t, cG t from integral_integral_swap correction_integrable]
  apply integrable_cut_limit correction_integrable.integral_prod_right
  intro y hy
  simp [correction, g_zero_le_one (hy.trans zero_le_one)]

theorem correction_col_integrable {y : ℝ} (hy : 0 < y) :
    Integrable (fun x => correction x y) := by
  apply (f_integrable.norm.const_mul (2 * |g y|)).mono'
  · exact (correction_measurable.comp (by fun_prop : Measurable (fun x : ℝ => (x, y)))).aestronglyMeasurable
  · refine ae_of_all _ (fun x => ?_)
    by_cases hx : 0 < x
    · rw [correction, norm_mul, norm_mul, Real.norm_eq_abs (err _), Real.norm_eq_abs (g y)]
      have he : |err (x * y)| ≤ 2 := by
        refine (abs_sub _ _).trans ?_
        have he0 := Real.exp_pos (-(x * y))
        have he1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx.le hy.le))
        rw [abs_of_pos he0]
        have hs : |step (x * y)| ≤ 1 := by unfold step; split_ifs <;> norm_num
        linarith
      nlinarith [mul_le_mul_of_nonneg_left he (mul_nonneg (norm_nonneg (f x)) (abs_nonneg (g y)))]
    · simp [correction, f_zero_nonpos (le_of_not_gt hx)]

theorem real_row (x : ℝ) : f x * (∫ y, g y * Real.exp (-x * y)) = sharpF x + cF x := by
  by_cases hx : x ∈ Ioo 0 (xmap 1)
  · have hm : x ∈ xmap '' Ioi 1 := by rwa [xmap_image_Ioi zero_le_one]
    obtain ⟨s, hs, rfl⟩ := hm
    change 1 < s at hs
    have hi : Integrable (fun y => g y * step (xmap s * y)) := by
      rw [sharp_row_function, integrable_indicator_iff measurableSet_Ioo]
      apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ?_).1 (g_intervalIntegrable _ _)
      exact ymap_mono.monotoneOn (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
        (mem_Ici.mpr (zero_le_one.trans hs.le)) hs.le
    rw [sharpF, xinv_xmap (zero_le_one.trans hs.le), ← sharp_row hs,
      ← integral_const_mul, ← integral_const_mul, cF,
      ← integral_add (hi.const_mul _) (correction_row_integrable _)]
    apply integral_congr_ae
    exact ae_of_all _ (fun y => by simp only [correction, err, neg_mul]; ring)
  · have hf : f x = 0 := indicator_of_notMem hx _
    simp [sharpF, cF, correction, hf]

theorem real_col (y : ℝ) : g y * (∫ x, f x * Real.exp (-y * x)) = sharpG y + cG y := by
  by_cases hy : y ∈ Ioi (ymap 1)
  · have hm : y ∈ ymap '' Ioi 1 := by rwa [ymap_image_Ioi zero_le_one]
    obtain ⟨s, hs, rfl⟩ := hm
    change 1 < s at hs
    have hi : Integrable (fun x => f x * step (x * ymap s)) := by
      rw [sharp_col_function hs, integrable_indicator_iff measurableSet_Ioo]
      exact f_integrable.integrableOn
    have hc : Integrable (fun x => correction x (ymap s)) :=
      correction_col_integrable (show 0 < ymap s from Real.exp_pos _)
    rw [sharpG, yinv_ymap (zero_le_one.trans hs.le), max_eq_right hs.le, ← sharp_col hs,
      ← integral_const_mul, ← integral_const_mul, cG,
      ← integral_add (hi.const_mul _) hc]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by simp only [correction, err, neg_mul, mul_comm (ymap s) x]; ring)
  · have hg : g y = 0 := indicator_of_notMem hy _
    simp [sharpG, cG, correction, hg]

theorem sharpF_local {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable sharpF volume a b := by
  apply f_integrable.intervalIntegrable.mul_continuousOn
  rw [uIcc_of_le hab]
  intro t ht
  have h0 : t ≠ 0 := (ha.trans_le ht.1).ne'
  have hr : -Real.log t ≠ 0 ∨ 0 ≤ (3⁻¹ : ℝ) := Or.inr (by norm_num)
  unfold q xinv
  fun_prop

theorem sharpG_local {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable sharpG volume a b := by
  apply (g_intervalIntegrable a b).mul_continuousOn
  rw [uIcc_of_le hab]
  intro t ht
  have h0 : t ≠ 0 := (ha.trans_le ht.1).ne'
  have hn : max 1 (yinv t) ≠ 0 := ne_of_gt (zero_lt_one.trans_le (le_max_left _ _))
  have hr : Real.log t ≠ 0 ∨ 0 ≤ (3⁻¹ : ℝ) := Or.inr (by norm_num)
  unfold p yinv at *
  fun_prop

theorem parseval_left {I : ℝ}
    (hI : Tendsto (fun ab : ℝ × ℝ => ∫ t in ab.1..ab.2, sharpF t) cuts (𝓝 I)) :
    HasImproperIntegral (fun t => (f t : ℂ) * lap g t) ↑(I + ∫ t, cF t) := by
  have hh := (hI.add cF_limit)
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hh
  apply h.congr'
  filter_upwards [endpoints] with ab hab
  obtain ⟨ha0, ha, hb⟩ := hab
  change ((↑((∫ t in ab.1..ab.2, sharpF t) + ∫ t in ab.1..ab.2, cF t)) : ℂ) = _
  have hci : IntervalIntegrable cF volume ab.1 ab.2 :=
    correction_integrable.integral_prod_left.intervalIntegrable
  rw [← intervalIntegral.integral_add (sharpF_local ha0 (ha.trans (xmap_one_lt_ymap_one.trans hb)).le)
    hci, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [lap_real (fun y hy => g_zero_le_one (hy.trans zero_le_one)), ← Complex.ofReal_mul, real_row]

theorem parseval_right {J : ℝ}
    (hJ : Tendsto (fun ab : ℝ × ℝ => ∫ t in ab.1..ab.2, sharpG t) cuts (𝓝 J)) :
    HasImproperIntegral (fun t => (g t : ℂ) * lap f t) ↑(J + ∫ t, cF t) := by
  have hh := (hJ.add cG_limit)
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hh
  apply h.congr'
  filter_upwards [endpoints] with ab hab
  obtain ⟨ha0, ha, hb⟩ := hab
  change ((↑((∫ t in ab.1..ab.2, sharpG t) + ∫ t in ab.1..ab.2, cG t)) : ℂ) = _
  have hci : IntervalIntegrable cG volume ab.1 ab.2 :=
    correction_integrable.integral_prod_right.intervalIntegrable
  rw [← intervalIntegral.integral_add (sharpG_local ha0 (ha.trans (xmap_one_lt_ymap_one.trans hb)).le)
    hci, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [lap_real (fun x hx => f_zero_nonpos hx), ← Complex.ofReal_mul, real_col]

end

end OMA.ParsevalCounterexample

-- Credit: @UlteriorAI
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_162235.main) := by
  intro h
  open OMA.ParsevalCounterexample in
  obtain ⟨I, J, hI, hJ, hne⟩ := sharp_cut_limits
  open OMA.ParsevalCounterexample in
  have he := h (fun t => (f t : ℂ)) (fun t => (g t : ℂ)) (lap f) (lap g) f_lap g_lap
    _ _ (parseval_left hI) (parseval_right hJ)
  have hre := congrArg Complex.re he
  simp only [Complex.ofReal_re] at hre
  linarith
