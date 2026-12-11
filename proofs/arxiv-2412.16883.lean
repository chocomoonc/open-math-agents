import OMAStatements.S_arxiv_2412_16883
import Mathlib

open MeasureTheory Filter
open scoped Topology

namespace OMA.P2412_16883

theorem phi_lip (s t : ℝ) : |Real.exp (-(s ^ 2) / 4) - Real.exp (-(t ^ 2) / 4)| ≤ |s - t| := by
  have hd : ∀ x ∈ (Set.univ : Set ℝ), HasDerivWithinAt (fun x : ℝ => Real.exp (-(x ^ 2) / 4))
      (Real.exp (-(x ^ 2) / 4) * (-(2 * x) / 4)) Set.univ x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 4) (-(2 * x) / 4) x := by
      have := ((hasDerivAt_pow 2 x).neg).div_const 4
      simpa using this
    exact (h1.exp).hasDerivWithinAt
  have hb : ∀ x ∈ (Set.univ : Set ℝ), ‖Real.exp (-(x ^ 2) / 4) * (-(2 * x) / 4)‖ ≤ 1 := by
    intro x _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := Real.add_one_le_exp (x ^ 2 / 4)
    have h2 : Real.exp (-(x ^ 2) / 4) * Real.exp (x ^ 2 / 4) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    have h3 : |(-(2 * x) / 4)| = |x| / 2 := by
      rw [abs_div, abs_neg, abs_mul, abs_two, abs_of_pos (by norm_num : (0:ℝ) < 4)]; ring
    rw [h3]
    have h4 : |x| / 2 ≤ Real.exp (x ^ 2 / 4) := by
      have : |x| / 2 ≤ x ^ 2 / 4 + 1 := by nlinarith [sq_abs x, abs_nonneg x]
      linarith
    have h5 := Real.exp_pos (-(x ^ 2) / 4)
    nlinarith
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb convex_univ
    (Set.mem_univ t) (Set.mem_univ s)
  simpa [Real.norm_eq_abs] using this

theorem lik_eq {d : ℕ} (y v : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-(‖y - v‖ ^ 2) / 2) = Real.exp (-(‖y - v‖ ^ 2) / 4) ^ 2 := by
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

end OMA.P2412_16883

open MeasureTheory Filter OMA.P2412_16883 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16883.main := by
  intro X _ μ _ d y G Gε hG hGε hL2
  -- notation
  let a : (X → EuclideanSpace ℝ (Fin d)) → X → ℝ := fun H w => Real.exp (-(‖y - H w‖ ^ 2) / 4)
  have ha_pos : ∀ H w, 0 < a H w := fun H w => Real.exp_pos _
  have ha_le : ∀ H w, a H w ≤ 1 := by
    intro H w; apply Real.exp_le_one_iff.mpr
    have := sq_nonneg ‖y - H w‖; linarith
  have hlik : ∀ H w, OMA.S_arxiv_2412_16883.likelihood y H w = a H w ^ 2 := fun H w => lik_eq y (H w)
  have hmeas_a : ∀ H, Measurable H → Measurable (a H) := by
    intro H hH; fun_prop
  have hint_a : ∀ H, Measurable H → ∀ (g : ℝ → ℝ), Continuous g →
      Integrable (fun w => g (a H w)) μ := by
    intro H hH g hg
    have hK : IsCompact (g '' Set.Icc 0 1) := isCompact_Icc.image hg
    obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    refine Integrable.of_bound (C := C) ((hg.measurable.comp (hmeas_a H hH)).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun w => hC _ ⟨a H w, ⟨(ha_pos H w).le, ha_le H w⟩, rfl⟩
  -- the evidence
  let Z : (X → EuclideanSpace ℝ (Fin d)) → ℝ := fun H => OMA.S_arxiv_2412_16883.evidence μ y H
  have hZ : ∀ H, Z H = ∫ w, a H w ^ 2 ∂μ := by
    intro H; simp only [Z, OMA.S_arxiv_2412_16883.evidence, hlik]
  have hZpos : ∀ H, Measurable H → 0 < Z H := by
    intro H hH
    simp only [Z, OMA.S_arxiv_2412_16883.evidence, OMA.S_arxiv_2412_16883.likelihood]
    apply integral_exp_pos
    exact (hint_a H hH (fun t => t ^ 2) (by fun_prop)).congr
      (Eventually.of_forall fun w => (lik_eq y (H w)).symm)
  have hZle : ∀ H, Z H ≤ 1 := by
    intro H; rw [hZ]
    calc ∫ w, a H w ^ 2 ∂μ ≤ ∫ _w, (1 : ℝ) ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun w => sq_nonneg _)
            (integrable_const _) (Eventually.of_forall fun w => ?_)
          have := ha_le H w; have := ha_pos H w; nlinarith
      _ = 1 := by simp
  -- L2 bound
  have hL2' : ∀ ε > 0, Integrable (fun w => ‖Gε ε w - G w‖ ^ 2) μ ∧
      ∫ w, ‖Gε ε w - G w‖ ^ 2 ∂μ ≤ ε ^ 2 := by
    intro ε hε
    have hm : AEStronglyMeasurable (Gε ε - G) μ := ((hGε ε).sub hG).aestronglyMeasurable
    have hmem : MemLp (Gε ε - G) 2 μ := ⟨hm, lt_of_le_of_lt (hL2 ε hε) ENNReal.ofReal_lt_top⟩
    have hint : Integrable (fun w => ‖(Gε ε - G) w‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hm).mp hmem
    refine ⟨by simpa using hint, ?_⟩
    have he := hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
    have h2 := hL2 ε hε
    rw [he] at h2
    have hI : 0 ≤ ∫ w, ‖(Gε ε - G) w‖ ^ (2 : ENNReal).toReal ∂μ :=
      integral_nonneg fun w => by positivity
    rw [ENNReal.ofReal_le_ofReal_iff hε.le] at h2
    simp only [ENNReal.toReal_ofNat] at h2 hI
    have e : ∀ w, ‖(Gε ε - G) w‖ ^ (2 : ℝ) = ‖Gε ε w - G w‖ ^ 2 := by
      intro w; rw [Real.rpow_two]; rfl
    simp only [e] at h2 hI
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hI] at h3
    norm_num at h3
    exact h3
  -- pointwise lipschitz
  have hlip : ∀ ε w, |a G w - a (Gε ε) w| ≤ ‖Gε ε w - G w‖ := by
    intro ε w
    refine (phi_lip _ _).trans ?_
    have := abs_norm_sub_norm_le (y - G w) (y - Gε ε w)
    rw [show y - G w - (y - Gε ε w) = Gε ε w - G w by abel] at this
    exact this
  -- evidence convergence
  have hZconv : ∀ ε > 0, |Z (Gε ε) - Z G| ≤ 2 * ε := by
    intro ε hε
    obtain ⟨hint, hle⟩ := hL2' ε hε
    rw [hZ, hZ, ← integral_sub (hint_a _ (hGε ε) (fun t => t ^ 2) (by fun_prop))
      (hint_a _ hG (fun t => t ^ 2) (by fun_prop))]
    refine (abs_integral_le_integral_abs).trans ?_
    have hb : ∀ w, |a (Gε ε) w ^ 2 - a G w ^ 2| ≤ ‖Gε ε w - G w‖ ^ 2 / ε + ε := by
      intro w
      have h1 := hlip ε w
      have e : a (Gε ε) w ^ 2 - a G w ^ 2 = (a (Gε ε) w - a G w) * (a (Gε ε) w + a G w) := by ring
      rw [e, abs_mul, abs_of_pos (add_pos (ha_pos _ w) (ha_pos _ w))]
      have h2 := ha_le (Gε ε) w; have h3 := ha_le G w
      have h4 : |a (Gε ε) w - a G w| ≤ ‖Gε ε w - G w‖ := by rw [abs_sub_comm]; exact h1
      have h5 : ‖Gε ε w - G w‖ ≤ ‖Gε ε w - G w‖ ^ 2 / (2 * ε) + ε / 2 := by
        rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (‖Gε ε w - G w‖ * 2 - 2 * ε)]
      have h6 : |a (Gε ε) w - a G w| * (a (Gε ε) w + a G w) ≤ 2 * |a (Gε ε) w - a G w| := by
        nlinarith [abs_nonneg (a (Gε ε) w - a G w)]
      have h7 : 2 * (‖Gε ε w - G w‖ ^ 2 / (2 * ε) + ε / 2) = ‖Gε ε w - G w‖ ^ 2 / ε + ε := by
        field_simp
      linarith
    calc ∫ w, |a (Gε ε) w ^ 2 - a G w ^ 2| ∂μ ≤ ∫ w, (‖Gε ε w - G w‖ ^ 2 / ε + ε) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun w => abs_nonneg _)
            ((hint.div_const ε).add (integrable_const ε)) (Eventually.of_forall hb)
      _ = (∫ w, ‖Gε ε w - G w‖ ^ 2 ∂μ) / ε + ε := by
          rw [integral_add (hint.div_const ε) (integrable_const ε), integral_div]; simp
      _ ≤ ε ^ 2 / ε + ε := by gcongr
      _ = 2 * ε := by field_simp; ring
  -- the bound on the Hellinger integral
  set c : ℝ → ℝ := fun ε => 1 / Real.sqrt (Z G) - 1 / Real.sqrt (Z (Gε ε)) with hc
  have hbound : ∀ ε > 0, OMA.S_arxiv_2412_16883.hellinger μ y G (Gε ε) ≤
      Real.sqrt ((2 * ε ^ 2 / Z G + 2 * c ε ^ 2) / 2) := by
    intro ε hε
    obtain ⟨hint, hle⟩ := hL2' ε hε
    unfold OMA.S_arxiv_2412_16883.hellinger
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hZG := hZpos G hG
    have hZH := hZpos _ (hGε ε)
    have hpt : ∀ w, (Real.sqrt (OMA.S_arxiv_2412_16883.likelihood y G w /
        OMA.S_arxiv_2412_16883.evidence μ y G) - Real.sqrt (OMA.S_arxiv_2412_16883.likelihood y
          (Gε ε) w / OMA.S_arxiv_2412_16883.evidence μ y (Gε ε))) ^ 2 ≤
          2 / Z G * ‖Gε ε w - G w‖ ^ 2 + 2 * c ε ^ 2 := by
      intro w
      rw [hlik, hlik, Real.sqrt_div (sq_nonneg _), Real.sqrt_div (sq_nonneg _),
        Real.sqrt_sq (ha_pos _ w).le, Real.sqrt_sq (ha_pos _ w).le]
      change (a G w / Real.sqrt (Z G) - a (Gε ε) w / Real.sqrt (Z (Gε ε))) ^ 2 ≤ _
      have hsG := Real.sqrt_pos.mpr hZG
      have e : a G w / Real.sqrt (Z G) - a (Gε ε) w / Real.sqrt (Z (Gε ε)) =
          (a G w - a (Gε ε) w) / Real.sqrt (Z G) + a (Gε ε) w * c ε := by
        simp only [hc]; field_simp; ring
      rw [e]
      have h1 : ((a G w - a (Gε ε) w) / Real.sqrt (Z G)) ^ 2 ≤ ‖Gε ε w - G w‖ ^ 2 / Z G := by
        rw [div_pow, Real.sq_sqrt hZG.le]
        apply div_le_div_of_nonneg_right _ hZG.le
        have := hlip ε w
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have h2 : (a (Gε ε) w * c ε) ^ 2 ≤ c ε ^ 2 := by
        rw [mul_pow]
        have := ha_le (Gε ε) w; have := ha_pos (Gε ε) w
        have : a (Gε ε) w ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (c ε)]
      have h3 : ((a G w - a (Gε ε) w) / Real.sqrt (Z G) + a (Gε ε) w * c ε) ^ 2 ≤
          2 * ((a G w - a (Gε ε) w) / Real.sqrt (Z G)) ^ 2 + 2 * (a (Gε ε) w * c ε) ^ 2 := by
        nlinarith [sq_nonneg ((a G w - a (Gε ε) w) / Real.sqrt (Z G) - a (Gε ε) w * c ε)]
      have : 2 / Z G * ‖Gε ε w - G w‖ ^ 2 = 2 * (‖Gε ε w - G w‖ ^ 2 / Z G) := by ring
      rw [this]
      linarith
    calc ∫ w, (Real.sqrt (OMA.S_arxiv_2412_16883.likelihood y G w /
          OMA.S_arxiv_2412_16883.evidence μ y G) - Real.sqrt (OMA.S_arxiv_2412_16883.likelihood y
            (Gε ε) w / OMA.S_arxiv_2412_16883.evidence μ y (Gε ε))) ^ 2 ∂μ
        ≤ ∫ w, (2 / Z G * ‖Gε ε w - G w‖ ^ 2 + 2 * c ε ^ 2) ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun w => sq_nonneg _)
            ((hint.const_mul _).add (integrable_const _)) (Eventually.of_forall hpt)
      _ = 2 / Z G * ∫ w, ‖Gε ε w - G w‖ ^ 2 ∂μ + 2 * c ε ^ 2 := by
          rw [integral_add (hint.const_mul _) (integrable_const _), integral_const_mul]; simp
      _ ≤ 2 / Z G * ε ^ 2 + 2 * c ε ^ 2 := by gcongr
      _ = 2 * ε ^ 2 / Z G + 2 * c ε ^ 2 := by ring
  -- limits
  have hZlim : Tendsto (fun ε => Z (Gε ε)) (𝓝[>] (0 : ℝ)) (𝓝 (Z G)) := by
    have h0 : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 (0 : ℝ)) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [Real.norm_eq_abs]; exact hZconv ε hε
  have hclim : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hZG := hZpos G hG
    have hcont : ContinuousAt (fun z : ℝ => 1 / Real.sqrt z) (Z G) :=
      (continuousAt_const.div Real.continuous_sqrt.continuousAt
        (Real.sqrt_pos.mpr hZG).ne')
    have := (tendsto_const_nhds (x := 1 / Real.sqrt (Z G))).sub (hcont.tendsto.comp hZlim)
    simpa [hc] using this
  have hglim : Tendsto (fun ε => Real.sqrt ((2 * ε ^ 2 / Z G + 2 * c ε ^ 2) / 2))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.tendsto 0)
    have := ((((hε.pow 2).const_mul 2).div_const (Z G)).add ((hclim.pow 2).const_mul 2)).div_const 2
    have := this.sqrt
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hglim
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hbound ε hε
