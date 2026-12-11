import OMAStatements.S_mo_466328
import Mathlib

namespace OMA.S_mo_466328

universe u

section Aux

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def rankOne (x y : H) : H →L[ℂ] H :=
  (innerSL ℂ x).smulRight y

private lemma rankOne_apply (x y z : H) :
    rankOne x y z = (inner ℂ x z) • y := rfl

private lemma rankOne_mul_rankOne (x y u v : H) :
    rankOne x y * rankOne u v = inner ℂ x v • rankOne u y := by
  apply ContinuousLinearMap.ext
  intro z
  change rankOne x y (rankOne u v z) = inner ℂ x v • rankOne u y z
  simp only [rankOne_apply, inner_smul_right, smul_smul, mul_comm]

private lemma mul_rankOne (A : H →L[ℂ] H) (x y : H) :
    A * rankOne x y = rankOne x (A y) := by
  apply ContinuousLinearMap.ext
  intro z
  change A (rankOne x y z) = rankOne x (A y) z
  simp only [rankOne_apply, map_smul]

private lemma rankOne_add_right (x y₁ y₂ : H) :
    rankOne x (y₁ + y₂) = rankOne x y₁ + rankOne x y₂ := by
  apply ContinuousLinearMap.ext
  intro z
  simp [rankOne_apply, smul_add]

private lemma rankOne_smul_right (x : H) (c : ℂ) (y : H) :
    rankOne x (c • y) = c • rankOne x y := by
  apply ContinuousLinearMap.ext
  intro z
  change (inner ℂ x z) • (c • y) = c • ((inner ℂ x z) • y)
  exact smul_comm _ _ _

private lemma schur_comm {e₀ : H} (he₀ : ‖e₀‖ = 1) {T : H →L[ℂ] H}
    (hcomm : ∀ A : H →L[ℂ] H, T * A = A * T) :
    T = inner ℂ e₀ (T e₀) • (1 : H →L[ℂ] H) := by
  have he0_inner : inner ℂ e₀ e₀ = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, he₀]
    simp
  apply ContinuousLinearMap.ext
  intro ξ
  have h1 := congrArg (fun B : H →L[ℂ] H => B e₀) (hcomm (rankOne e₀ ξ))
  change T (rankOne e₀ ξ e₀) = rankOne e₀ ξ (T e₀) at h1
  rw [rankOne_apply, he0_inner, one_smul, rankOne_apply] at h1
  exact h1

private lemma norm_sub_sq_eq {x y : H} :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (inner ℂ x y).re := by
  have h := @norm_sub_sq ℂ H _ _ _ x y
  simp only [RCLike.re_to_complex] at h
  linarith

section Complete

variable [CompleteSpace H]

private lemma star_rankOne (x y : H) :
    star (rankOne x y) = rankOne y x := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  simp only [rankOne_apply, inner_smul_right, inner_smul_left]
  rw [inner_conj_symm u y, mul_comm]

private lemma inner_proj_self {Q : H →L[ℂ] H} (hstar : star Q = Q) (hidem : Q * Q = Q) (x : H) :
    inner ℂ (Q x) x = (‖Q x‖ : ℂ) ^ 2 := by
  have h1 : inner ℂ (Q x) x = inner ℂ (Q x) (Q x) := by
    calc inner ℂ (Q x) x = inner ℂ ((Q * Q) x) x := by rw [hidem]
      _ = inner ℂ (Q (Q x)) x := rfl
      _ = inner ℂ (Q x) (star Q x) := by
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = inner ℂ (Q x) (Q x) := by rw [hstar]
  rw [h1, inner_self_eq_norm_sq_to_K]
  simp

private lemma unitary_of_isometry_surj (U : H →L[ℂ] H)
    (hiso : ∀ x y : H, inner ℂ (U x) (U y) = inner ℂ x y)
    (hsurj : Function.Surjective U) :
    U ∈ unitary (H →L[ℂ] H) := by
  have hleft : star U * U = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    change inner ℂ ((star U) (U x)) y = inner ℂ x y
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, hiso]
  have hright : U * star U = 1 := by
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    have hx : star U (U x) = x := congrArg (fun T : H →L[ℂ] H => T x) hleft
    change U (star U (U x)) = U x
    rw [hx]
  exact ⟨hleft, hright⟩

end Complete

private lemma arg_abs_lt_pi_div_three {z : ℂ} (hnorm : ‖z‖ = 1) (hre : (1 / 2 : ℝ) < z.re) :
    |Complex.arg z| < Real.pi / 3 := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    norm_num at hnorm
  have hcos : Real.cos (Complex.arg z) = z.re := by
    rw [Complex.cos_arg hz0, hnorm, div_one]
  have hcos_abs : Real.cos |Complex.arg z| > Real.cos (Real.pi / 3) := by
    rw [Real.cos_abs, hcos, Real.cos_pi_div_three]
    exact hre
  have hle : |Complex.arg z| ≤ Real.pi := Complex.abs_arg_le_pi z
  by_contra hge
  push Not at hge
  have hanti : Real.cos |Complex.arg z| ≤ Real.cos (Real.pi / 3) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨abs_nonneg _, hle⟩
      hge
  linarith

private lemma exp_arg_I_eq {z : ℂ} (hnorm : ‖z‖ = 1) :
    Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hnorm, Complex.ofReal_one, one_mul] at h
  exact h

private lemma continuousOn_param_integral {a : ℝ} (ha : 0 < a) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc (-a) a ×ˢ Set.Icc 0 a)) :
    ContinuousOn (fun x : ℝ => ∫ u in (0 : ℝ)..a, F x u) (Set.Icc (-a) a) := by
  have hK : IsCompact (Set.Icc (-a) a ×ˢ Set.Icc 0 a) :=
    isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc (-a) a ×ˢ Set.Icc 0 a) :=
    hK.uniformContinuousOn_of_continuous hF
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_spec⟩ := huc (ε / (2 * a)) (by positivity)
  refine ⟨δ, hδ, fun y hy hxy => ?_⟩
  have hint_x : IntervalIntegrable (fun u => F x u) MeasureTheory.volume 0 a := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ha.le]
    exact hF.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨hx, hu⟩)
  have hint_y : IntervalIntegrable (fun u => F y u) MeasureTheory.volume 0 a := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ha.le]
    exact hF.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨hy, hu⟩)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint_y hint_x]
  have hbound : ∀ u ∈ Set.Icc 0 a, ‖F y u - F x u‖ ≤ ε / (2 * a) := by
    intro u hu
    have hdist : dist (y, u) (x, u) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact hxy
    have hlt := hδ_spec (y, u) ⟨hy, hu⟩ (x, u) ⟨hx, hu⟩ hdist
    rw [Real.dist_eq] at hlt
    simpa [Real.norm_eq_abs] using hlt.le
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a)
    (C := ε / (2 * a)) (f := fun u => F y u - F x u) (fun u hu => by
      rw [Set.uIoc_of_le ha.le] at hu
      exact hbound u ⟨hu.1.le, hu.2⟩)
  rw [Real.norm_eq_abs] at hle
  have habs : |a - 0| = a := by rw [sub_zero, abs_of_pos ha]
  rw [habs] at hle
  have hcalc : ε / (2 * a) * a = ε / 2 := by field_simp
  linarith

private lemma local_coboundary_exists {ε : ℝ} (hε : 0 < ε) {F : ℝ → ℝ → ℝ}
    (hF_zero : ∀ {t : ℝ}, |t| ≤ ε → F 0 t = 0)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc (-ε) ε ×ˢ Set.Icc (-ε) ε))
    (hF_cocycle : ∀ {r' s t : ℝ}, |r'| ≤ ε / 2 → |s| ≤ ε / 2 → |t| ≤ ε / 2 →
      F r' s + F (r' + s) t = F r' (s + t) + F s t) :
    ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ ContinuousAt ψ 0 ∧
      ∀ {s t : ℝ}, |s| ≤ ε / 8 → |t| ≤ ε / 8 → ψ s + ψ t - ψ (s + t) = F s t := by
  let a : ℝ := ε / 4
  have ha_eq : a = ε / 4 := rfl
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  have ha_le : a ≤ ε := by rw [ha_eq]; linarith
  let ψ : ℝ → ℝ := fun x => a⁻¹ * ((∫ u in (0 : ℝ)..a, F x u) - (∫ u in (0 : ℝ)..x, F u a))
  have hψ_zero : ψ 0 = 0 := by
    have h1 : ∫ u in (0 : ℝ)..a, F 0 u = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro u hu
        rw [Set.uIcc_of_le ha_pos.le] at hu
        exact hF_zero (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    simp [ψ, h1]
  have hψ_contOn : ContinuousOn ψ (Set.Icc (-a) a) := by
    have hF_sub1 : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc (-a) a ×ˢ Set.Icc 0 a) :=
      hF_cont.mono (Set.prod_mono
        (Set.Icc_subset_Icc (by linarith) ha_le)
        (Set.Icc_subset_Icc (by linarith) ha_le))
    have h1 : ContinuousOn (fun x => ∫ u in (0 : ℝ)..a, F x u) (Set.Icc (-a) a) :=
      continuousOn_param_integral ha_pos hF_sub1
    have h2 : ContinuousOn (fun x => ∫ u in (0 : ℝ)..x, F u a) (Set.Icc (-a) a) := by
      have hFu : ContinuousOn (fun u => F u a) (Set.Icc (-a) a) :=
        hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun u hu => by
            dsimp only [id_eq]
            exact ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ⟨by linarith, ha_le⟩⟩)
      have hprim : ContinuousOn (fun x => ∫ u in (-a)..x, F u a) (Set.Icc (-a) a) := by
        have h := intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume)
          (a := -a) (b := a) (by rw [Set.uIcc_of_le (by linarith)]; exact hFu.integrableOn_Icc)
        rwa [Set.uIcc_of_le (by linarith)] at h
      have hsub_cont : ContinuousOn (fun x => (∫ u in (-a)..x, F u a) - (∫ u in (-a)..(0 : ℝ), F u a))
          (Set.Icc (-a) a) := hprim.sub continuousOn_const
      refine hsub_cont.congr (fun x hx => ?_)
      have hint1 : IntervalIntegrable (fun u => F u a) MeasureTheory.volume (-a) 0 := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le (by linarith : -a ≤ 0)]
        exact hFu.mono (Set.Icc_subset_Icc_right ha_pos.le)
      have hint2 : IntervalIntegrable (fun u => F u a) MeasureTheory.volume 0 x := by
        apply ContinuousOn.intervalIntegrable
        exact hFu.mono (Set.uIcc_subset_Icc ⟨by linarith, ha_pos.le⟩ hx)
      have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
      linarith
    exact continuousOn_const.mul (h1.sub h2)
  have hF_int_right : ∀ {x c d : ℝ}, |x| ≤ ε → |c| ≤ ε → |d| ≤ ε →
      IntervalIntegrable (fun u => F x u) MeasureTheory.volume c d := by
    intro x c d hx hc hd
    apply ContinuousOn.intervalIntegrable
    refine hF_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ?_)
    dsimp only [id_eq]
    refine ⟨abs_le.mp hx, ?_⟩
    rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith [(abs_le.mp hc).1], by linarith [(abs_le.mp hd).2]⟩
    · exact ⟨by linarith [(abs_le.mp hd).1], by linarith [(abs_le.mp hc).2]⟩
  have hF_int_left : ∀ {y c d : ℝ}, |y| ≤ ε → |c| ≤ ε → |d| ≤ ε →
      IntervalIntegrable (fun u => F u y) MeasureTheory.volume c d := by
    intro y c d hy hc hd
    apply ContinuousOn.intervalIntegrable
    refine hF_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun u hu => ?_)
    dsimp only [id_eq]
    refine ⟨?_, abs_le.mp hy⟩
    rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith [(abs_le.mp hc).1], by linarith [(abs_le.mp hd).2]⟩
    · exact ⟨by linarith [(abs_le.mp hd).1], by linarith [(abs_le.mp hc).2]⟩
  refine ⟨ψ, hψ_zero, hψ_contOn.continuousAt (Icc_mem_nhds (by linarith) ha_pos), ?_⟩
  intro s t hs ht
  have hs_e : |s| ≤ ε := by linarith
  have ht_e : |t| ≤ ε := by linarith
  have ha_e : |a| ≤ ε := by rw [abs_of_pos ha_pos]; exact ha_le
  have hst_e : |s + t| ≤ ε := by linarith [abs_add_le s t]
  have hat_e : |a + t| ≤ ε := by linarith [abs_add_le a t, abs_of_pos ha_pos, ha_eq]
  have h0_e : |(0 : ℝ)| ≤ ε := by simpa using hε.le
  have h1 : (∫ u in (0 : ℝ)..a, F t u) - (∫ u in (0 : ℝ)..a, F (s + t) u) =
      a * F s t - (∫ u in t..(a + t), F s u) := by
    rw [← intervalIntegral.integral_sub (hF_int_right ht_e h0_e ha_e)
      (hF_int_right hst_e h0_e ha_e)]
    have hcongr : ∫ u in (0 : ℝ)..a, (F t u - F (s + t) u) =
        ∫ u in (0 : ℝ)..a, (F s t - F s (u + t)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le ha_pos.le] at hu
      have hu_le : |u| ≤ ε / 2 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2, ha_eq]⟩
      have hc := hF_cocycle (r' := s) (s := t) (t := u) (by linarith) (by linarith) hu_le
      rw [add_comm t u] at hc
      linarith
    rw [hcongr]
    have hint_shift : IntervalIntegrable (fun u => F s (u + t)) MeasureTheory.volume 0 a := by
      have := (hF_int_right hs_e ht_e hat_e).comp_add_right t
      simpa [zero_add] using this
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_shift,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_comp_add_right (fun u => F s u) t, zero_add]
  have h2 : (∫ u in (0 : ℝ)..a, F s u) - (∫ u in t..(a + t), F s u) =
      (∫ u in (0 : ℝ)..t, F s u) - (∫ u in (0 : ℝ)..t, F s (u + a)) := by
    have hsp1 : (∫ u in (0 : ℝ)..t, F s u) + (∫ u in t..a, F s u) =
        ∫ u in (0 : ℝ)..a, F s u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hF_int_right hs_e h0_e ht_e) (hF_int_right hs_e ht_e ha_e)
    have hsp2 : (∫ u in t..a, F s u) + (∫ u in a..(a + t), F s u) =
        ∫ u in t..(a + t), F s u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hF_int_right hs_e ht_e ha_e) (hF_int_right hs_e ha_e hat_e)
    have hsh : ∫ u in (0 : ℝ)..t, F s (u + a) = ∫ u in a..(t + a), F s u := by
      rw [intervalIntegral.integral_comp_add_right (fun u => F s u) a, zero_add]
    rw [hsh, add_comm t a]
    linarith
  have h3 : (∫ u in (0 : ℝ)..(s + t), F u a) - (∫ u in (0 : ℝ)..s, F u a) =
      ∫ u in (0 : ℝ)..t, F (u + s) a := by
    have hsp : (∫ u in (0 : ℝ)..s, F u a) + (∫ u in s..(s + t), F u a) =
        ∫ u in (0 : ℝ)..(s + t), F u a :=
      intervalIntegral.integral_add_adjacent_intervals
        (hF_int_left ha_e h0_e hs_e) (hF_int_left ha_e hs_e hst_e)
    have hsh : ∫ u in (0 : ℝ)..t, F (u + s) a = ∫ u in s..(t + s), F u a := by
      rw [intervalIntegral.integral_comp_add_right (fun u => F u a) s, zero_add]
    rw [hsh, add_comm t s]
    linarith
  have h4 : (∫ u in (0 : ℝ)..t, F s u) - (∫ u in (0 : ℝ)..t, F s (u + a)) +
      ((∫ u in (0 : ℝ)..t, F (u + s) a) - (∫ u in (0 : ℝ)..t, F u a)) = 0 := by
    have hint1 := hF_int_right hs_e h0_e ht_e
    have hint2 : IntervalIntegrable (fun u => F s (u + a)) MeasureTheory.volume 0 t := by
      have := (hF_int_right hs_e ha_e hat_e).comp_add_right a
      simpa [zero_add, add_comm t a] using this
    have hint3 : IntervalIntegrable (fun u => F (u + s) a) MeasureTheory.volume 0 t := by
      have := (hF_int_left ha_e hs_e hst_e).comp_add_right s
      simpa [zero_add, add_comm t s] using this
    have hint4 := hF_int_left ha_e h0_e ht_e
    rw [← intervalIntegral.integral_sub hint1 hint2,
      ← intervalIntegral.integral_sub hint3 hint4,
      ← intervalIntegral.integral_add (hint1.sub hint2) (hint3.sub hint4)]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro u hu
      have hu_le : |u| ≤ ε / 2 := by
        rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp ht).2]⟩
        · exact abs_le.mpr ⟨by linarith [(abs_le.mp ht).1], by linarith⟩
      have hc := hF_cocycle (r' := s) (s := u) (t := a)
        (by linarith) hu_le (by rw [abs_of_pos ha_pos, ha_eq]; linarith)
      dsimp only
      rw [add_comm u s]
      linarith
  have htot : a * (ψ s + ψ t - ψ (s + t)) = a * F s t := by
    have hψ_mul : ∀ x, a * ψ x = (∫ u in (0 : ℝ)..a, F x u) - (∫ u in (0 : ℝ)..x, F u a) :=
      fun x => by simp [ψ, mul_inv_cancel_left₀ ha_pos.ne']
    have hlin : a * (ψ s + ψ t - ψ (s + t)) = a * ψ s + a * ψ t - a * ψ (s + t) := by ring
    rw [hlin, hψ_mul, hψ_mul, hψ_mul]
    linarith
  exact mul_left_cancel₀ ha_pos.ne' htot

private lemma extend_local_unitary {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {b : ℝ} (hb : 0 < b) {U_loc : ℝ → H →L[ℂ] H}
    (hunit : ∀ {t : ℝ}, |t| ≤ b → U_loc t ∈ unitary (H →L[ℂ] H))
    (hadd : ∀ {s t : ℝ}, |s| ≤ b → |t| ≤ b → U_loc (s + t) = U_loc s * U_loc t)
    (hzero : U_loc 0 = 1)
    (hcont0 : ∀ ξ : H, ContinuousAt (fun t => U_loc t ξ) 0) :
    ∃ U : ℝ → H →L[ℂ] H,
      (∀ t : ℝ, U t ∈ unitary (H →L[ℂ] H)) ∧
      (∀ s t : ℝ, U (s + t) = U s * U t) ∧
      (∀ ξ : H, Continuous fun t : ℝ => U t ξ) ∧
      (∀ {t : ℝ}, |t| < b / 2 → U t = U_loc t) := by
  let h : ℝ := b / 2
  have hh_eq : h = b / 2 := rfl
  have hh_pos : 0 < h := by rw [hh_eq]; positivity
  let U_loc_u : ℝ → unitary (H →L[ℂ] H) := fun t =>
    if ht : |t| ≤ b then ⟨U_loc t, hunit ht⟩ else 1
  have hU_loc_u_val : ∀ {t : ℝ}, |t| ≤ b → (U_loc_u t : H →L[ℂ] H) = U_loc t := by
    intro t ht
    simp [U_loc_u, ht]
  let u_h : unitary (H →L[ℂ] H) := U_loc_u h
  have hh_le : |h| ≤ b := by rw [abs_of_pos hh_pos, hh_eq]; linarith
  have hU_loc_u_add : ∀ {s t : ℝ}, |s| ≤ b → |t| ≤ b → |s + t| ≤ b →
      U_loc_u (s + t) = U_loc_u s * U_loc_u t := by
    intro s t hs ht hst
    apply Subtype.ext
    change (U_loc_u (s + t) : H →L[ℂ] H) = (U_loc_u s : H →L[ℂ] H) * (U_loc_u t : H →L[ℂ] H)
    rw [hU_loc_u_val hst, hU_loc_u_val hs, hU_loc_u_val ht]
    exact hadd hs ht
  have hcomm_h : ∀ {r' : ℝ}, |r'| ≤ h → Commute u_h (U_loc_u r') := by
    intro r' hr'
    have hr'_le : |r'| ≤ b := by rw [hh_eq] at hr'; linarith
    have hhr : |h + r'| ≤ b := by linarith [abs_add_le h r', abs_of_pos hh_pos, hh_eq]
    have hrh : |r' + h| ≤ b := by rwa [add_comm]
    have h1 := hU_loc_u_add hh_le hr'_le hhr
    have h2 := hU_loc_u_add hr'_le hh_le hrh
    change U_loc_u h * U_loc_u r' = U_loc_u r' * U_loc_u h
    rw [← h1, ← h2, add_comm]
  let U_u : ℝ → unitary (H →L[ℂ] H) := fun t =>
    u_h ^ (⌊t / h⌋) * U_loc_u (t - (⌊t / h⌋ : ℤ) * h)
  have hU_u_add : ∀ s t : ℝ, U_u (s + t) = U_u s * U_u t := by
    intro s t
    set m₁ : ℤ := ⌊s / h⌋
    set m₂ : ℤ := ⌊t / h⌋
    set r₁ : ℝ := s - m₁ * h
    set r₂ : ℝ := t - m₂ * h
    have hr₁_nonneg : 0 ≤ r₁ := by
      have := Int.floor_le (s / h)
      have h2 := mul_le_mul_of_nonneg_right this hh_pos.le
      rw [div_mul_cancel₀ _ hh_pos.ne'] at h2
      linarith
    have hr₁_lt : r₁ < h := by
      have := Int.lt_floor_add_one (s / h)
      have h2 := mul_lt_mul_of_pos_right this hh_pos
      rw [div_mul_cancel₀ _ hh_pos.ne'] at h2
      linarith
    have hr₂_nonneg : 0 ≤ r₂ := by
      have := Int.floor_le (t / h)
      have h2 := mul_le_mul_of_nonneg_right this hh_pos.le
      rw [div_mul_cancel₀ _ hh_pos.ne'] at h2
      linarith
    have hr₂_lt : r₂ < h := by
      have := Int.lt_floor_add_one (t / h)
      have h2 := mul_lt_mul_of_pos_right this hh_pos
      rw [div_mul_cancel₀ _ hh_pos.ne'] at h2
      linarith
    have hr₁_abs : |r₁| ≤ h := abs_le.mpr ⟨by linarith, hr₁_lt.le⟩
    have hr₂_abs : |r₂| ≤ h := abs_le.mpr ⟨by linarith, hr₂_lt.le⟩
    have hr₁_le : |r₁| ≤ b := by rw [hh_eq] at hr₁_abs; linarith
    have hr₂_le : |r₂| ≤ b := by rw [hh_eq] at hr₂_abs; linarith
    have hcomm1 : Commute (u_h ^ m₂) (U_loc_u r₁) :=
      (hcomm_h hr₁_abs).zpow_left m₂
    have hRHS : U_u s * U_u t =
        u_h ^ (m₁ + m₂) * (U_loc_u r₁ * U_loc_u r₂) := by
      simp only [U_u, zpow_add]
      calc (u_h ^ m₁ * U_loc_u r₁) * (u_h ^ m₂ * U_loc_u r₂)
          = u_h ^ m₁ * (U_loc_u r₁ * u_h ^ m₂) * U_loc_u r₂ := by simp [mul_assoc]
        _ = u_h ^ m₁ * (u_h ^ m₂ * U_loc_u r₁) * U_loc_u r₂ := by rw [hcomm1.eq]
        _ = u_h ^ m₁ * u_h ^ m₂ * (U_loc_u r₁ * U_loc_u r₂) := by simp [mul_assoc]
    rw [hRHS]
    by_cases hlt : r₁ + r₂ < h
    · have hfl : ⌊(s + t) / h⌋ = m₁ + m₂ := by
        rw [Int.floor_eq_iff]
        constructor
        · rw [le_div_iff₀ hh_pos]; push_cast; linarith
        · rw [div_lt_iff₀ hh_pos]; push_cast; linarith
      have hrem : (s + t) - (m₁ + m₂ : ℤ) * h = r₁ + r₂ := by push_cast; linarith
      simp only [U_u, hfl, hrem]
      congr 1
      exact hU_loc_u_add hr₁_le hr₂_le (abs_le.mpr ⟨by linarith, by linarith [hh_eq]⟩)
    · push Not at hlt
      have hfl : ⌊(s + t) / h⌋ = m₁ + m₂ + 1 := by
        rw [Int.floor_eq_iff]
        constructor
        · rw [le_div_iff₀ hh_pos]; push_cast; linarith
        · rw [div_lt_iff₀ hh_pos]; push_cast; linarith
      have hrem : (s + t) - (m₁ + m₂ + 1 : ℤ) * h = r₁ + r₂ - h := by push_cast; linarith
      simp only [U_u, hfl, hrem, zpow_add_one, mul_assoc]
      congr 1
      have hrem_le : |r₁ + r₂ - h| ≤ b := abs_le.mpr ⟨by linarith, by linarith [hh_eq]⟩
      have hsum_le : |r₁ + r₂| ≤ b := abs_le.mpr ⟨by linarith, by linarith [hh_eq]⟩
      have h1 := hU_loc_u_add hh_le hrem_le (by simpa [add_sub_cancel] using hsum_le)
      have h2 := hU_loc_u_add hr₁_le hr₂_le hsum_le
      change U_loc_u h * U_loc_u (r₁ + r₂ - h) = U_loc_u r₁ * U_loc_u r₂
      rw [← h1, ← h2, add_sub_cancel]
  have hU_u_zero : U_u 0 = 1 := by
    apply Subtype.ext
    show ((u_h ^ (⌊(0 : ℝ) / h⌋) * U_loc_u (0 - (⌊(0 : ℝ) / h⌋ : ℤ) * h) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = 1
    simp only [zero_div, Int.floor_zero, zpow_zero, Int.cast_zero, zero_mul, sub_zero, one_mul]
    rw [hU_loc_u_val (by simp [hb.le]), hzero]
  have hU_u_eq_loc_nonneg : ∀ {t : ℝ}, 0 ≤ t → t < h → (U_u t : H →L[ℂ] H) = U_loc t := by
    intro t ht0 hth
    have hfl : ⌊t / h⌋ = 0 := by
      rw [Int.floor_eq_iff]
      constructor
      · simp only [Int.cast_zero]
        exact div_nonneg ht0 hh_pos.le
      · simp only [Int.cast_zero, zero_add]
        rwa [div_lt_iff₀ hh_pos, one_mul]
    show ((u_h ^ ⌊t / h⌋ * U_loc_u (t - (⌊t / h⌋ : ℤ) * h) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) = U_loc t
    rw [hfl]
    simp only [zpow_zero, Int.cast_zero, zero_mul, sub_zero, one_mul]
    exact hU_loc_u_val (abs_le.mpr ⟨by linarith, by linarith [hh_eq]⟩)
  have hU_u_eq_loc : ∀ {t : ℝ}, |t| < h → (U_u t : H →L[ℂ] H) = U_loc t := by
    intro t ht
    by_cases h0 : 0 ≤ t
    · exact hU_u_eq_loc_nonneg h0 (abs_lt.mp ht).2
    · push Not at h0
      have hnt : 0 ≤ -t := by linarith
      have hnt_lt : -t < h := by linarith [(abs_lt.mp ht).1]
      have hmul_u : U_u (-t) * U_u t = 1 := by
        rw [← hU_u_add, neg_add_cancel, hU_u_zero]
      have hmul_loc : U_loc (-t) * U_loc t = 1 := by
        rw [← hadd (by rw [abs_neg]; linarith [hh_eq]) (by linarith [hh_eq]),
          neg_add_cancel, hzero]
      have heq1 : (U_u (-t) : H →L[ℂ] H) * (U_u t : H →L[ℂ] H) = 1 :=
        congrArg Subtype.val hmul_u
      rw [hU_u_eq_loc_nonneg hnt hnt_lt] at heq1
      have hu := hunit (by rw [abs_neg]; linarith [hh_eq] : |-t| ≤ b)
      calc (U_u t : H →L[ℂ] H) = 1 * (U_u t : H →L[ℂ] H) := (one_mul _).symm
        _ = (star (U_loc (-t)) * U_loc (-t)) * (U_u t : H →L[ℂ] H) := by rw [hu.1]
        _ = star (U_loc (-t)) * ((U_loc (-t)) * (U_u t : H →L[ℂ] H)) := mul_assoc _ _ _
        _ = star (U_loc (-t)) * (U_loc (-t) * U_loc t) := by rw [heq1, hmul_loc]
        _ = (star (U_loc (-t)) * U_loc (-t)) * U_loc t := (mul_assoc _ _ _).symm
        _ = U_loc t := by rw [hu.1, one_mul]
  let U : ℝ → H →L[ℂ] H := fun t => (U_u t : H →L[ℂ] H)
  have hU_add : ∀ s t, U (s + t) = U s * U t := fun s t => congrArg Subtype.val (hU_u_add s t)
  refine ⟨U, fun t => (U_u t).2, hU_add, ?_, fun ht => hU_u_eq_loc ht⟩
  intro ξ
  have hcontU0 : ContinuousAt (fun t : ℝ => U t ξ) 0 := by
    have hev : (fun t => U t ξ) =ᶠ[nhds (0 : ℝ)] (fun t => U_loc t ξ) := by
      have hmem : {t : ℝ | |t| < h} ∈ nhds (0 : ℝ) :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hh_pos)
      filter_upwards [hmem] with t ht
      exact congrArg (fun A : H →L[ℂ] H => A ξ) (hU_u_eq_loc ht)
    rw [continuousAt_congr hev]
    exact hcont0 ξ
  rw [continuous_iff_continuousAt]
  intro t₀
  have heq : (fun t => U t ξ) = fun t => U t₀ (U (t - t₀) ξ) := by
    funext t
    have h1 := hU_add t₀ (t - t₀)
    rw [add_sub_cancel] at h1
    change U t ξ = (U t₀ * U (t - t₀)) ξ
    rw [← h1]
  rw [heq]
  have hsub : ContinuousAt (fun t => t - t₀) t₀ := (continuous_id.sub continuous_const).continuousAt
  have hcontU0' : ContinuousAt (fun t : ℝ => U t ξ) (t₀ - t₀) := by rwa [sub_self]
  have hshift : ContinuousAt (fun t => U (t - t₀) ξ) t₀ :=
    ContinuousAt.comp (g := fun t => U t ξ) (f := fun t => t - t₀) hcontU0' hsub
  exact (U t₀).continuous.continuousAt.comp hshift

private lemma solution_aux :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (σ : ℝ → (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)),
      (∀ (s t : ℝ) (A : H →L[ℂ] H), σ (s + t) A = σ s (σ t A)) →
      (∀ (A : H →L[ℂ] H) (ξ η : H), Continuous fun t : ℝ => inner ℂ (σ t A ξ) η) →
      ∃ U : ℝ → H →L[ℂ] H,
        (∀ t : ℝ, U t ∈ unitary (H →L[ℂ] H)) ∧
        (∀ s t : ℝ, U (s + t) = U s * U t) ∧
        (∀ ξ : H, Continuous fun t : ℝ => U t ξ) ∧
        ∀ (t : ℝ) (A : H →L[ℂ] H), σ t A = U t * A * star (U t) := by
  intro H _ _ _ σ hσ_add hσ_cont
  by_cases hsub : Subsingleton H
  · refine ⟨fun _ => 1, fun _ => one_mem (unitary (H →L[ℂ] H)), fun _ _ => (mul_one 1).symm,
      fun _ => continuous_const, fun t A => ?_⟩
    apply ContinuousLinearMap.ext
    intro x
    exact Subsingleton.elim _ _
  · -- Non-subsingleton Hilbert space: pick a unit vector e₀
    have hne : ∃ v : H, v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hsub ⟨fun x y => by rw [hall x, hall y]⟩
    obtain ⟨v₀, hv₀⟩ := hne
    let e₀ : H := ((‖v₀‖ : ℂ)⁻¹) • v₀
    have he₀ : ‖e₀‖ = 1 := by
      simp [e₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
    have he₀_inner : inner ℂ e₀ e₀ = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, he₀]; simp
    -- Basic properties of σ
    have hσ_star : ∀ (t : ℝ) (A : H →L[ℂ] H), σ t (star A) = star (σ t A) :=
      fun t A => (σ t).map_star' A
    have hσ_zero : ∀ A : H →L[ℂ] H, σ 0 A = A := by
      intro A
      calc σ 0 A = (σ 0).symm (σ 0 (σ 0 A)) := ((σ 0).symm_apply_apply _).symm
        _ = (σ 0).symm (σ 0 A) := by rw [← hσ_add 0 0 A, add_zero]
        _ = A := (σ 0).symm_apply_apply A
    -- Rank-one projection P₀ and its orbit Q t = σ t P₀
    let P₀ : H →L[ℂ] H := rankOne e₀ e₀
    have hP₀_star : star P₀ = P₀ := star_rankOne e₀ e₀
    have hP₀_idem : P₀ * P₀ = P₀ := by
      rw [show P₀ * P₀ = rankOne e₀ e₀ * rankOne e₀ e₀ from rfl,
        rankOne_mul_rankOne, he₀_inner, one_smul]
    let Q : ℝ → H →L[ℂ] H := fun t => σ t P₀
    have hQ_star : ∀ t, star (Q t) = Q t := fun t => by
      change star (σ t P₀) = σ t P₀
      rw [← hσ_star, hP₀_star]
    have hQ_idem : ∀ t, Q t * Q t = Q t := fun t => by
      change σ t P₀ * σ t P₀ = σ t P₀
      rw [← map_mul (σ t), hP₀_idem]
    let r : ℝ → ℝ := fun t => ‖Q t e₀‖
    have hr_sq : ∀ t, (r t) ^ 2 = (inner ℂ (Q t e₀) e₀).re := by
      intro t
      have h := inner_proj_self (hQ_star t) (hQ_idem t) e₀
      rw [h]
      simp [r, sq]
    have hr_cont : Continuous r := by
      have hre : Continuous fun t => (inner ℂ (Q t e₀) e₀).re :=
        Complex.continuous_re.comp (hσ_cont P₀ e₀ e₀)
      have heq : r = fun t => Real.sqrt (inner ℂ (Q t e₀) e₀).re := by
        funext t
        rw [← hr_sq t, Real.sqrt_sq (norm_nonneg _)]
      rw [heq]
      exact Real.continuous_sqrt.comp hre
    have hr_zero : r 0 = 1 := by
      have h1 : Q 0 e₀ = e₀ := by
        change σ 0 P₀ e₀ = e₀
        rw [hσ_zero, show P₀ e₀ = rankOne e₀ e₀ e₀ from rfl, rankOne_apply, he₀_inner, one_smul]
      change ‖Q 0 e₀‖ = 1
      rw [h1, he₀]
    -- Step 1: Choose δ > 0 so r t > 1/2 on (-δ, δ)
    have hδ_ex : ∃ δ > 0, ∀ t : ℝ, |t| < δ → (1 / 2 : ℝ) < r t := by
      have hnhds : {t : ℝ | (1 / 2 : ℝ) < r t} ∈ nhds (0 : ℝ) := by
        have hopen : IsOpen {t : ℝ | (1 / 2 : ℝ) < r t} :=
          isOpen_lt continuous_const hr_cont
        exact hopen.mem_nhds (by show (1 / 2 : ℝ) < r 0; rw [hr_zero]; norm_num)
      rw [Metric.mem_nhds_iff] at hnhds
      obtain ⟨δ, hδ, hsub⟩ := hnhds
      exact ⟨δ, hδ, fun t ht => hsub (by simpa [Real.dist_eq] using ht)⟩
    obtain ⟨δ, hδ_pos, hδ_r⟩ := hδ_ex
    have hr_pos : ∀ {t : ℝ}, |t| < δ → 0 < r t := fun ht => by linarith [hδ_r _ ht]
    -- Define W t : H →L[ℂ] H for |t| < δ (and 1 outside)
    let W_fun : ℝ → H → H := fun t ξ => ((r t : ℂ)⁻¹) • σ t (rankOne e₀ ξ) e₀
    have hW_inner : ∀ {t : ℝ}, |t| < δ → ∀ ξ η : H,
        inner ℂ (W_fun t ξ) (W_fun t η) = inner ℂ ξ η := by
      intro t ht ξ η
      have hrt : (r t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos ht).ne'
      simp only [W_fun, inner_smul_left, inner_smul_right]
      have hconj : (starRingEnd ℂ) ((r t : ℂ)⁻¹) = (r t : ℂ)⁻¹ := by
        rw [map_inv₀, Complex.conj_ofReal]
      rw [hconj]
      have hmid : inner ℂ (σ t (rankOne e₀ ξ) e₀) (σ t (rankOne e₀ η) e₀) =
          inner ℂ ξ η * (r t : ℂ) ^ 2 := by
        have hstep1 : inner ℂ (σ t (rankOne e₀ ξ) e₀) (σ t (rankOne e₀ η) e₀) =
            inner ℂ e₀ ((star (σ t (rankOne e₀ ξ)) * σ t (rankOne e₀ η)) e₀) := by
          change inner ℂ (σ t (rankOne e₀ ξ) e₀) (σ t (rankOne e₀ η) e₀) =
            inner ℂ e₀ ((star (σ t (rankOne e₀ ξ))) (σ t (rankOne e₀ η) e₀))
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        rw [hstep1, ← hσ_star, ← map_mul (σ t), star_rankOne, rankOne_mul_rankOne,
          map_smul (σ t)]
        change inner ℂ e₀ (inner ℂ ξ η • Q t e₀) = inner ℂ ξ η * (r t : ℂ) ^ 2
        rw [inner_smul_right]
        have hQ : inner ℂ e₀ (Q t e₀) = (r t : ℂ) ^ 2 := by
          rw [← inner_conj_symm, inner_proj_self (hQ_star t) (hQ_idem t) e₀]
          simp [r, sq]
        rw [hQ]
      rw [hmid]
      field_simp [hrt]
    have hW_norm : ∀ {t : ℝ}, |t| < δ → ∀ ξ : H, ‖W_fun t ξ‖ = ‖ξ‖ := by
      intro t ht ξ
      have hsq : ‖W_fun t ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
        have h1 := congrArg Complex.re (hW_inner ht ξ ξ)
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
        change ((‖W_fun t ξ‖ : ℂ) ^ 2).re = ((‖ξ‖ : ℂ) ^ 2).re at h1
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at h1
        exact h1
      nlinarith [norm_nonneg (W_fun t ξ), norm_nonneg ξ]
    let W_lin : ∀ t : ℝ, |t| < δ → H →L[ℂ] H := fun t ht =>
      LinearMap.mkContinuous
        { toFun := W_fun t
          map_add' := fun ξ η => by
            change ((r t : ℂ)⁻¹) • (σ t (rankOne e₀ (ξ + η)) e₀) =
              ((r t : ℂ)⁻¹) • (σ t (rankOne e₀ ξ) e₀) + ((r t : ℂ)⁻¹) • (σ t (rankOne e₀ η) e₀)
            rw [rankOne_add_right, map_add]
            change ((r t : ℂ)⁻¹) • (σ t (rankOne e₀ ξ) e₀ + σ t (rankOne e₀ η) e₀) = _
            exact smul_add _ _ _
          map_smul' := fun c ξ => by
            change ((r t : ℂ)⁻¹) • (σ t (rankOne e₀ (c • ξ)) e₀) =
              c • (((r t : ℂ)⁻¹) • (σ t (rankOne e₀ ξ) e₀))
            rw [rankOne_smul_right, map_smul (σ t)]
            exact smul_comm _ _ _ }
        1 (fun ξ => by rw [one_mul]; exact (hW_norm ht ξ).le)
    let W : ℝ → H →L[ℂ] H := fun t => if ht : |t| < δ then W_lin t ht else 1
    have hW_apply : ∀ {t : ℝ}, |t| < δ → ∀ ξ : H, W t ξ = W_fun t ξ := by
      intro t ht ξ
      simp only [W, dif_pos ht, W_lin, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    have hW_zero : W 0 = 1 := by
      have h0 : |(0 : ℝ)| < δ := by simpa using hδ_pos
      apply ContinuousLinearMap.ext
      intro ξ
      rw [hW_apply h0]
      change ((r 0 : ℂ)⁻¹) • σ 0 (rankOne e₀ ξ) e₀ = ξ
      rw [hr_zero, hσ_zero, rankOne_apply, he₀_inner]
      simp
    have hW_unitary : ∀ {t : ℝ}, |t| < δ → W t ∈ unitary (H →L[ℂ] H) := by
      intro t ht
      apply unitary_of_isometry_surj
      · intro x y
        rw [hW_apply ht, hW_apply ht]
        exact hW_inner ht x y
      · intro y
        have hrt : (r t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos ht).ne'
        let f : H := ((r t : ℂ)⁻¹) • Q t e₀
        let ξ : H := (σ t).symm (rankOne f y) e₀
        refine ⟨ξ, ?_⟩
        rw [hW_apply ht]
        have hr1 : rankOne e₀ ξ = (σ t).symm (rankOne f y) * P₀ := by
          rw [mul_rankOne]
        simp only [W_fun, hr1, map_mul, StarAlgEquiv.apply_symm_apply]
        change ((r t : ℂ)⁻¹) • rankOne f y (Q t e₀) = y
        rw [rankOne_apply, smul_smul]
        have hinner : inner ℂ f (Q t e₀) = (r t : ℂ) := by
          simp only [f, inner_smul_left, map_inv₀, Complex.conj_ofReal]
          rw [inner_self_eq_norm_sq_to_K]
          change (r t : ℂ)⁻¹ * (r t : ℂ) ^ 2 = (r t : ℂ)
          field_simp [hrt]
        rw [hinner, inv_mul_cancel₀ hrt, one_smul]
    have hW_intertwine : ∀ {t : ℝ}, |t| < δ → ∀ A : H →L[ℂ] H, σ t A * W t = W t * A := by
      intro t ht A
      apply ContinuousLinearMap.ext
      intro ξ
      change σ t A (W t ξ) = W t (A ξ)
      rw [hW_apply ht, hW_apply ht]
      change σ t A (((r t : ℂ)⁻¹) • σ t (rankOne e₀ ξ) e₀) =
        ((r t : ℂ)⁻¹) • σ t (rankOne e₀ (A ξ)) e₀
      rw [map_smul, ← mul_rankOne, map_mul (σ t)]
      rfl
    have hW_impl : ∀ {t : ℝ}, |t| < δ → ∀ A : H →L[ℂ] H, σ t A = W t * A * star (W t) := by
      intro t ht A
      have hu := hW_unitary ht
      calc σ t A = σ t A * 1 := (mul_one _).symm
        _ = σ t A * (W t * star (W t)) := by rw [hu.2]
        _ = (σ t A * W t) * star (W t) := (mul_assoc _ _ _).symm
        _ = W t * A * star (W t) := by rw [hW_intertwine ht A]
    -- Strong continuity of W on (-δ, δ)
    have hW_contAt : ∀ {t₀ : ℝ}, |t₀| < δ → ∀ ξ : H, ContinuousAt (fun t => W t ξ) t₀ := by
      intro t₀ ht₀ ξ
      have hweak : ContinuousAt (fun t => inner ℂ (W t ξ) (W t₀ ξ)) t₀ := by
        have hev : (fun t => inner ℂ (W t ξ) (W t₀ ξ)) =ᶠ[nhds t₀]
            (fun t => ((r t : ℂ)⁻¹) * inner ℂ (σ t (rankOne e₀ ξ) e₀) (W t₀ ξ)) := by
          have hmem : {t : ℝ | |t| < δ} ∈ nhds t₀ :=
            (isOpen_lt continuous_abs continuous_const).mem_nhds ht₀
          filter_upwards [hmem] with t ht
          rw [hW_apply ht]
          simp only [W_fun, inner_smul_left, map_inv₀, Complex.conj_ofReal]
        rw [continuousAt_congr hev]
        have hr_inv : ContinuousAt (fun t => (r t : ℂ)⁻¹) t₀ :=
          (Complex.continuous_ofReal.comp hr_cont).continuousAt.inv₀
            (Complex.ofReal_ne_zero.mpr (hr_pos ht₀).ne')
        exact hr_inv.mul (hσ_cont (rankOne e₀ ξ) e₀ (W t₀ ξ)).continuousAt
      have hsq_tend : Filter.Tendsto (fun t => ‖W t ξ - W t₀ ξ‖ ^ 2) (nhds t₀) (nhds 0) := by
        have hev : (fun t => ‖W t ξ - W t₀ ξ‖ ^ 2) =ᶠ[nhds t₀]
            (fun t => 2 * ‖ξ‖ ^ 2 - 2 * (inner ℂ (W t ξ) (W t₀ ξ)).re) := by
          have hmem : {t : ℝ | |t| < δ} ∈ nhds t₀ :=
            (isOpen_lt continuous_abs continuous_const).mem_nhds ht₀
          filter_upwards [hmem] with t ht
          rw [norm_sub_sq_eq, hW_apply ht, hW_apply ht₀, hW_norm ht, hW_norm ht₀]
          ring
        rw [Filter.tendsto_congr' hev]
        have h0 : 2 * ‖ξ‖ ^ 2 - 2 * (inner ℂ (W t₀ ξ) (W t₀ ξ)).re = 0 := by
          rw [hW_apply ht₀, hW_inner ht₀, inner_self_eq_norm_sq_to_K]
          simp [sq]
        rw [← h0]
        exact tendsto_const_nhds.sub (tendsto_const_nhds.mul
          (Complex.continuous_re.continuousAt.tendsto.comp hweak))
      have hnorm_tend : Filter.Tendsto (fun t => ‖W t ξ - W t₀ ξ‖) (nhds t₀) (nhds 0) := by
        have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
        rw [Real.sqrt_zero] at hsqrt
        exact hsqrt.congr (fun t => Real.sqrt_sq (norm_nonneg _))
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      exact hnorm_tend
    -- Step 2: Cocycle ω(s, t) on (-δ/2, δ/2)²
    let ω : ℝ → ℝ → ℂ := fun s t => inner ℂ (W (s + t) e₀) (W s (W t e₀))
    have hW_cocycle : ∀ {s t : ℝ}, |s| < δ / 2 → |t| < δ / 2 →
        W s * W t = ω s t • W (s + t) := by
      intro s t hs ht
      have hs' : |s| < δ := by linarith
      have ht' : |t| < δ := by linarith
      have hst : |s + t| < δ := by linarith [abs_add_le s t]
      let T : H →L[ℂ] H := star (W (s + t)) * (W s * W t)
      have hT_comm : ∀ A : H →L[ℂ] H, T * A = A * T := by
        intro A
        have hu := hW_unitary hst
        calc T * A = star (W (s + t)) * (W s * (W t * A)) := by simp [T, mul_assoc]
          _ = star (W (s + t)) * (W s * (σ t A * W t)) := by rw [← hW_intertwine ht' A]
          _ = star (W (s + t)) * ((W s * σ t A) * W t) := by simp [mul_assoc]
          _ = star (W (s + t)) * ((σ s (σ t A) * W s) * W t) := by rw [← hW_intertwine hs']
          _ = star (W (s + t)) * (σ (s + t) A * (W s * W t)) := by rw [← hσ_add, mul_assoc]
          _ = (star (W (s + t)) * (W (s + t) * A * star (W (s + t)))) * (W s * W t) := by
                rw [hW_impl hst A]; simp [mul_assoc]
          _ = ((star (W (s + t)) * W (s + t)) * A) * (star (W (s + t)) * (W s * W t)) := by
                simp [mul_assoc]
          _ = A * T := by rw [hu.1, one_mul]
      have hT_eq : T = ω s t • 1 := by
        have hschur := schur_comm he₀ hT_comm
        have hω : inner ℂ e₀ (T e₀) = ω s t := by
          change inner ℂ e₀ ((star (W (s + t))) (W s (W t e₀))) = ω s t
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        rwa [hω] at hschur
      have hu := hW_unitary hst
      calc W s * W t = 1 * (W s * W t) := (one_mul _).symm
        _ = (W (s + t) * star (W (s + t))) * (W s * W t) := by rw [hu.2]
        _ = W (s + t) * T := by simp [T, mul_assoc]
        _ = W (s + t) * (ω s t • 1) := by rw [hT_eq]
        _ = ω s t • W (s + t) := by simp
    have hω_norm : ∀ {s t : ℝ}, |s| < δ / 2 → |t| < δ / 2 → ‖ω s t‖ = 1 := by
      intro s t hs ht
      have hs' : |s| < δ := by linarith
      have ht' : |t| < δ := by linarith
      have hst : |s + t| < δ := by linarith [abs_add_le s t]
      have h1 := congrArg (fun A : H →L[ℂ] H => ‖A e₀‖) (hW_cocycle hs ht)
      change ‖W s (W t e₀)‖ = ‖ω s t • W (s + t) e₀‖ at h1
      rw [norm_smul, hW_apply hs', hW_norm hs', hW_apply ht', hW_norm ht',
        hW_apply hst, hW_norm hst, he₀, mul_one] at h1
      exact h1.symm
    have hω_zero_left : ∀ {t : ℝ}, |t| < δ / 2 → ω 0 t = 1 := by
      intro t ht
      have ht' : |t| < δ := by linarith
      change inner ℂ (W (0 + t) e₀) (W 0 (W t e₀)) = 1
      rw [zero_add, hW_zero]
      change inner ℂ (W t e₀) (W t e₀) = 1
      rw [hW_apply ht', hW_inner ht', he₀_inner]
    -- Joint continuity of ω on (-δ/2, δ/2)²
    have hω_contAt : ∀ {s₀ t₀ : ℝ}, |s₀| < δ / 2 → |t₀| < δ / 2 →
        ContinuousAt (fun p : ℝ × ℝ => ω p.1 p.2) (s₀, t₀) := by
      intro s₀ t₀ hs₀ ht₀
      have h1 : ContinuousAt (fun p : ℝ × ℝ => W (p.1 + p.2) e₀) (s₀, t₀) :=
        ContinuousAt.comp (g := fun x => W x e₀) (f := fun p : ℝ × ℝ => p.1 + p.2)
          (hW_contAt (t₀ := s₀ + t₀) (by linarith [abs_add_le s₀ t₀]) e₀)
          continuous_add.continuousAt
      have h2 : ContinuousAt (fun p : ℝ × ℝ => W p.1 (W p.2 e₀)) (s₀, t₀) := by
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        have hs₀' : |s₀| < δ := by linarith
        have ht₀' : |t₀| < δ := by linarith
        have hW_s : ∀ᶠ s in nhds s₀, ‖W s (W t₀ e₀) - W s₀ (W t₀ e₀)‖ < ε / 2 := by
          have h := (Metric.tendsto_nhds.mp (hW_contAt (t₀ := s₀) hs₀' (W t₀ e₀))) (ε / 2) (by positivity)
          simpa [dist_eq_norm] using h
        have hW_t : ∀ᶠ t in nhds t₀, ‖W t e₀ - W t₀ e₀‖ < ε / 2 := by
          have h := (Metric.tendsto_nhds.mp (hW_contAt (t₀ := t₀) ht₀' e₀)) (ε / 2) (by positivity)
          simpa [dist_eq_norm] using h
        have h_in : ∀ᶠ s in nhds s₀, |s| < δ :=
          (isOpen_lt continuous_abs continuous_const).mem_nhds hs₀'
        have hprod : ∀ᶠ p : ℝ × ℝ in nhds (s₀, t₀),
            (|p.1| < δ ∧ ‖W p.1 (W t₀ e₀) - W s₀ (W t₀ e₀)‖ < ε / 2) ∧
            ‖W p.2 e₀ - W t₀ e₀‖ < ε / 2 := by
          rw [nhds_prod_eq]
          exact (h_in.and hW_s).prod_mk hW_t
        filter_upwards [hprod] with p ⟨⟨hp1, hps⟩, hpt⟩
        rw [dist_eq_norm]
        have htri : ‖W p.1 (W p.2 e₀) - W s₀ (W t₀ e₀)‖ ≤
            ‖W p.1 (W p.2 e₀ - W t₀ e₀)‖ + ‖W p.1 (W t₀ e₀) - W s₀ (W t₀ e₀)‖ := by
          have heq : W p.1 (W p.2 e₀) - W s₀ (W t₀ e₀) =
              W p.1 (W p.2 e₀ - W t₀ e₀) + (W p.1 (W t₀ e₀) - W s₀ (W t₀ e₀)) := by
            rw [map_sub]; abel
          rw [heq]
          exact norm_add_le _ _
        have hnorm_sub : ‖W p.1 (W p.2 e₀ - W t₀ e₀)‖ = ‖W p.2 e₀ - W t₀ e₀‖ := by
          rw [hW_apply hp1, hW_norm hp1]
        rw [hnorm_sub] at htri
        linarith
      exact (continuous_inner.continuousAt).comp (h1.prodMk h2)
    -- Choose ε ∈ (0, δ / 4) so (ω s t).re > 1/2 on [-ε, ε]²
    have hε_ex : ∃ ε > 0, ε < δ / 4 ∧ ∀ s t : ℝ, |s| ≤ ε → |t| ≤ ε → (1 / 2 : ℝ) < (ω s t).re := by
      have h0 : (1 / 2 : ℝ) < (ω 0 0).re := by
        rw [hω_zero_left (by simp [hδ_pos])]; norm_num
      have hcont0 : ContinuousAt (fun p : ℝ × ℝ => (ω p.1 p.2).re) (0, 0) :=
        Complex.continuous_re.continuousAt.comp
          (hω_contAt (s₀ := 0) (t₀ := 0) (by simp [hδ_pos]) (by simp [hδ_pos]))
      have hnhds : {p : ℝ × ℝ | (1 / 2 : ℝ) < (ω p.1 p.2).re} ∈ nhds ((0 : ℝ), (0 : ℝ)) :=
        hcont0.preimage_mem_nhds (isOpen_lt continuous_const continuous_id |>.mem_nhds h0)
      rw [Metric.mem_nhds_iff] at hnhds
      obtain ⟨η, hη, hsub⟩ := hnhds
      refine ⟨min (η / 2) (δ / 8), by positivity, by linarith [min_le_right (η / 2) (δ / 8)], ?_⟩
      intro s t hs ht
      have hmem : (s, t) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) η := by
        rw [Metric.mem_ball, Prod.dist_eq]
        have hs' : dist s 0 < η := by
          rw [Real.dist_eq, sub_zero]
          linarith [min_le_left (η / 2) (δ / 8)]
        have ht' : dist t 0 < η := by
          rw [Real.dist_eq, sub_zero]
          linarith [min_le_left (η / 2) (δ / 8)]
        exact max_lt hs' ht'
      exact hsub hmem
    obtain ⟨ε, hε_pos, hε_lt, hε_re⟩ := hε_ex
    -- Real 2-cocycle F s t = arg (ω s t)
    let F : ℝ → ℝ → ℝ := fun s t => Complex.arg (ω s t)
    have hF_exp : ∀ {s t : ℝ}, |s| ≤ ε → |t| ≤ ε →
        Complex.exp ((F s t : ℂ) * Complex.I) = ω s t := fun hs ht =>
      exp_arg_I_eq (hω_norm (by linarith) (by linarith))
    have hF_bound : ∀ {s t : ℝ}, |s| ≤ ε → |t| ≤ ε → |F s t| < Real.pi / 3 := fun hs ht =>
      arg_abs_lt_pi_div_three (hω_norm (by linarith) (by linarith)) (hε_re _ _ hs ht)
    have hF_zero_left : ∀ {t : ℝ}, |t| ≤ ε → F 0 t = 0 := by
      intro t ht
      change Complex.arg (ω 0 t) = 0
      rw [hω_zero_left (by linarith), Complex.arg_one]
    have hF_contOn : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
        (Set.Icc (-ε) ε ×ˢ Set.Icc (-ε) ε) := by
      rintro ⟨s, t⟩ hp
      have hp1 : |s| ≤ ε := abs_le.mpr hp.1
      have hp2 : |t| ≤ ε := abs_le.mpr hp.2
      have hre : 0 < (ω s t).re := by linarith [hε_re s t hp1 hp2]
      have hslit : ω s t ∈ Complex.slitPlane := Or.inl hre
      have hc : ContinuousAt (fun q : ℝ × ℝ => Complex.arg (ω q.1 q.2)) (s, t) :=
        ContinuousAt.comp (g := Complex.arg) (f := fun q : ℝ × ℝ => ω q.1 q.2)
          (Complex.continuousAt_arg hslit)
          (hω_contAt (s₀ := s) (t₀ := t) (by linarith) (by linarith))
      exact hc.continuousWithinAt
    have hF_cocycle : ∀ {r' s t : ℝ}, |r'| ≤ ε / 2 → |s| ≤ ε / 2 → |t| ≤ ε / 2 →
        F r' s + F (r' + s) t = F r' (s + t) + F s t := by
      intro r' s t hr' hs ht
      have hrs : |r' + s| ≤ ε := by linarith [abs_add_le r' s]
      have hst : |s + t| ≤ ε := by linarith [abs_add_le s t]
      have hrst : |r' + s + t| < δ := by linarith [abs_add_le (r' + s) t]
      have hassoc : (W r' * W s) * W t = W r' * (W s * W t) := mul_assoc _ _ _
      rw [hW_cocycle (by linarith) (by linarith),
        hW_cocycle (by linarith) (by linarith),
        smul_mul_assoc, mul_smul_comm,
        hW_cocycle (by linarith) (by linarith),
        hW_cocycle (by linarith) (by linarith),
        smul_smul, smul_smul, add_assoc] at hassoc
      have hev := congrArg (fun A : H →L[ℂ] H => A e₀) hassoc
      change (ω r' s * ω (r' + s) t) • W (r' + (s + t)) e₀ =
        (ω s t * ω r' (s + t)) • W (r' + (s + t)) e₀ at hev
      rw [mul_comm (ω s t)] at hev
      have hne0 : W (r' + (s + t)) e₀ ≠ 0 := by
        intro h
        have hnorm : ‖W (r' + (s + t)) e₀‖ = 1 := by
          rw [hW_apply (by rwa [← add_assoc]), hW_norm (by rwa [← add_assoc]), he₀]
        rw [h, norm_zero] at hnorm
        norm_num at hnorm
      have hω_eq : ω r' s * ω (r' + s) t = ω r' (s + t) * ω s t :=
        smul_left_injective ℂ hne0 hev
      rw [← hF_exp (by linarith) (by linarith), ← hF_exp hrs (by linarith),
        ← hF_exp (by linarith) hst, ← hF_exp (by linarith) (by linarith),
        ← Complex.exp_add, ← Complex.exp_add] at hω_eq
      rw [Complex.exp_eq_exp_iff_exists_int] at hω_eq
      obtain ⟨k, hk⟩ := hω_eq
      have hreal : F r' s + F (r' + s) t = F r' (s + t) + F s t + k * (2 * Real.pi) := by
        have him := congrArg Complex.im hk
        simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, add_zero, sub_zero, mul_one] at him
        linarith
      have hb1 := hF_bound (by linarith) (by linarith) (s := r') (t := s)
      have hb2 := hF_bound hrs (by linarith) (s := r' + s) (t := t)
      have hb3 := hF_bound (by linarith) hst (s := r') (t := s + t)
      have hb4 := hF_bound (by linarith) (by linarith) (s := s) (t := t)
      have hdiff : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
        have h1 : (k : ℝ) * (2 * Real.pi) = (F r' s + F (r' + s) t) - (F r' (s + t) + F s t) := by
          linarith
        rw [h1]
        have h2 : |(F r' s + F (r' + s) t) - (F r' (s + t) + F s t)| ≤
            |F r' s| + |F (r' + s) t| + |F r' (s + t)| + |F s t| := by
          have := abs_sub (F r' s + F (r' + s) t) (F r' (s + t) + F s t)
          linarith [abs_add_le (F r' s) (F (r' + s) t), abs_add_le (F r' (s + t)) (F s t)]
        linarith [Real.pi_pos]
      have hk0 : k = 0 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hdiff
        have habs : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
        have hki : |k| < 1 := by exact_mod_cast habs
        rw [abs_lt] at hki
        omega
      rw [hk0] at hreal
      simpa using hreal
    -- Step 3: Obtain continuous local coboundary ψ on [-ε/8, ε/8]
    obtain ⟨ψ, hψ_zero, hψ_cont0, hψ_cobound⟩ :=
      local_coboundary_exists hε_pos hF_zero_left hF_contOn hF_cocycle
    -- Step 4: Local unitary homomorphism U_loc on [-ε/8, ε/8]
    let U_loc : ℝ → H →L[ℂ] H := fun t => Complex.exp (-(ψ t : ℂ) * Complex.I) • W t
    have hU_loc_unitary : ∀ {t : ℝ}, |t| < δ → U_loc t ∈ unitary (H →L[ℂ] H) := by
      intro t ht
      have hu := hW_unitary ht
      have hphase : star (Complex.exp (-(ψ t : ℂ) * Complex.I)) *
          Complex.exp (-(ψ t : ℂ) * Complex.I) = 1 := by
        rw [Complex.star_def, ← Complex.exp_conj]
        simp [← Complex.exp_add]
      constructor
      · simp only [U_loc, star_smul, smul_mul_smul_comm, hphase, one_smul, hu.1]
      · simp only [U_loc, star_smul, smul_mul_smul_comm]
        rw [mul_comm, hphase, one_smul, hu.2]
    have hU_loc_add : ∀ {s t : ℝ}, |s| ≤ ε / 8 → |t| ≤ ε / 8 →
        U_loc (s + t) = U_loc s * U_loc t := by
      intro s t hs ht
      simp only [U_loc, smul_mul_smul_comm]
      rw [hW_cocycle (by linarith) (by linarith), smul_smul,
        ← hF_exp (by linarith) (by linarith), ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      have hcb := hψ_cobound hs ht
      have hcbC : (ψ s : ℂ) + (ψ t : ℂ) - (ψ (s + t) : ℂ) = (F s t : ℂ) := by exact_mod_cast hcb
      linear_combination hcbC * Complex.I
    have hU_loc_zero : U_loc 0 = 1 := by
      simp [U_loc, hψ_zero, hW_zero]
    have hU_loc_impl : ∀ {t : ℝ}, |t| < δ → ∀ A : H →L[ℂ] H,
        σ t A = U_loc t * A * star (U_loc t) := by
      intro t ht A
      have hphase : star (Complex.exp (-(ψ t : ℂ) * Complex.I)) *
          Complex.exp (-(ψ t : ℂ) * Complex.I) = 1 := by
        rw [Complex.star_def, ← Complex.exp_conj]
        simp [← Complex.exp_add]
      simp only [U_loc, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hphase, one_smul]
      exact hW_impl ht A
    -- Step 5: Global extension U : ℝ → H →L[ℂ] H via extend_local_unitary
    have hU_loc_cont0 : ∀ ξ : H, ContinuousAt (fun t => U_loc t ξ) 0 := by
      intro ξ
      have hphase : ContinuousAt (fun t => Complex.exp (-(ψ t : ℂ) * Complex.I)) 0 :=
        Complex.continuous_exp.continuousAt.comp
          (((Complex.continuous_ofReal.continuousAt.comp hψ_cont0).neg).mul continuousAt_const)
      exact hphase.smul (hW_contAt (by simpa using hδ_pos) ξ)
    obtain ⟨U, hU_unitary, hU_add, hU_cont, hU_eq_loc⟩ :=
      extend_local_unitary (b := ε / 8) (U_loc := U_loc) (by positivity)
        (fun ht => hU_loc_unitary (by linarith)) hU_loc_add hU_loc_zero hU_loc_cont0
    have hU_zero : U 0 = 1 := by
      rw [hU_eq_loc (by simp; positivity), hU_loc_zero]
    have hU_impl : ∀ (t : ℝ) (A : H →L[ℂ] H), σ t A = U t * A * star (U t) := by
      let S : AddSubgroup ℝ :=
        { carrier := {t : ℝ | ∀ A : H →L[ℂ] H, σ t A = U t * A * star (U t)}
          zero_mem' := fun A => by simp [hσ_zero, hU_zero]
          add_mem' := fun {s t} hs ht A => by
            rw [hσ_add, ht, hs, hU_add, star_mul]
            simp [mul_assoc]
          neg_mem' := fun {t} ht A => by
            have hinv1 : U (-t) * U t = 1 := by rw [← hU_add, neg_add_cancel, hU_zero]
            have hinv2 : star (U t) * star (U (-t)) = 1 := by
              rw [← star_mul, hinv1, star_one]
            calc σ (-t) A = 1 * σ (-t) A * 1 := by simp
              _ = (U (-t) * U t) * σ (-t) A * (star (U t) * star (U (-t))) := by rw [hinv1, hinv2]
              _ = U (-t) * (U t * σ (-t) A * star (U t)) * star (U (-t)) := by simp [mul_assoc]
              _ = U (-t) * σ t (σ (-t) A) * star (U (-t)) := by rw [← ht]
              _ = U (-t) * A * star (U (-t)) := by rw [← hσ_add, add_neg_cancel, hσ_zero] }
      intro t
      have hh_pos : 0 < ε / 8 / 2 := by positivity
      obtain ⟨n, hn⟩ := exists_nat_gt (|t| / (ε / 8 / 2))
      have hn_pos : (0 : ℝ) < n := by
        have : 0 ≤ |t| / (ε / 8 / 2) := by positivity
        linarith
      have hdiv : |t / n| < ε / 8 / 2 := by
        rw [abs_div, abs_of_pos hn_pos, div_lt_iff₀ hn_pos]
        rwa [div_lt_iff₀ hh_pos, mul_comm] at hn
      have hmem_div : t / n ∈ S := by
        intro A
        rw [hU_eq_loc hdiv]
        exact hU_loc_impl (by linarith) A
      have hmem_t : t ∈ S := by
        have hnsmul := S.nsmul_mem hmem_div n
        have heq : n • (t / n) = t := by
          rw [nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne']
        rwa [heq] at hnsmul
      exact hmem_t
    exact ⟨U, hU_unitary, hU_add, hU_cont, hU_impl⟩

end Aux

end OMA.S_mo_466328

theorem OMA.solution : type_of% @OMA.S_mo_466328.main := OMA.S_mo_466328.solution_aux
