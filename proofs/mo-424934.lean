import OMAStatements.S_mo_424934
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_424934.main := by
  intro X H _ _ _ _ _ P _ J hJ hJinj T hT hTc
  have h1 : ∀ a b : X, RKHS.kernel H a b (1:ℝ) =
      inner ℝ (RKHS.kerFun H a (1:ℝ)) (RKHS.kerFun H b (1:ℝ)) := by
    intro a b
    rw [RKHS.kerFun_inner, RKHS.kerFun_apply]
    simp
  have ksym : ∀ x y : X, RKHS.kernel H x y (1:ℝ) = RKHS.kernel H y x 1 := by
    intro x y
    rw [h1, h1, real_inner_comm]
  have hTJ : T = ContinuousLinearMap.adjoint J := by
    refine ContinuousLinearMap.ext fun f => RKHS.ext fun x => ?_
    rw [hT f x]
    have e1 : (ContinuousLinearMap.adjoint J f) x =
        inner ℝ (RKHS.kerFun H x (1:ℝ)) (ContinuousLinearMap.adjoint J f) := by
      rw [RKHS.kerFun_inner]; simp
    rw [e1, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hJ (RKHS.kerFun H x 1)] with y hy
    rw [hy, RKHS.kerFun_apply, ksym]
    simp [mul_comm]
  constructor
  · rintro ⟨C, hC, hb⟩
    have hbound : ∀ h : H, ‖h‖ ≤ C ^ 2 * ‖(T ∘L J) h‖ := by
      intro h
      have e : ‖J h‖ ^ 2 = inner ℝ h ((T ∘L J) h) := by
        rw [ContinuousLinearMap.comp_apply, hTJ, ContinuousLinearMap.adjoint_inner_right,
          real_inner_self_eq_norm_sq]
      have hcs : inner ℝ h ((T ∘L J) h) ≤ ‖h‖ * ‖(T ∘L J) h‖ := real_inner_le_norm _ _
      rcases eq_or_lt_of_le (norm_nonneg h) with h0 | h0
      · rw [← h0]; positivity
      · have h2 : ‖h‖ * ‖h‖ ≤ ‖h‖ * (C ^ 2 * ‖(T ∘L J) h‖) := by
          calc ‖h‖ * ‖h‖ = ‖h‖ ^ 2 := by ring
            _ ≤ (C * ‖J h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb h) 2
            _ = C ^ 2 * inner ℝ h ((T ∘L J) h) := by rw [mul_pow, e]
            _ ≤ C ^ 2 * (‖h‖ * ‖(T ∘L J) h‖) := mul_le_mul_of_nonneg_left hcs (by positivity)
            _ = ‖h‖ * (C ^ 2 * ‖(T ∘L J) h‖) := by ring
        exact le_of_mul_le_mul_left h2 h0
    have hanti : AntilipschitzWith ⟨C ^ 2, by positivity⟩ (T ∘L J) :=
      ContinuousLinearMap.antilipschitz_of_bound _ (fun h => hbound h)
    have hcomp : IsCompactOperator ((T ∘L J : H →L[ℝ] H) : H →ₗ[ℝ] H) := by
      have := hTc.comp_clm J
      exact this
    have hK := hcomp.isCompact_closure_image_closedBall 1
    have hemb := hanti.isClosedEmbedding (T ∘L J).uniformContinuous
    have hpre := hemb.isInducing.isCompact_preimage hemb.isClosed_range hK
    have hball : IsCompact (Metric.closedBall (0:H) 1) :=
      hpre.of_isClosed_subset Metric.isClosed_closedBall
        (fun h hh => subset_closure ⟨h, hh, rfl⟩)
    exact FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one hball
  · intro hfin
    obtain ⟨K, hK0, hK⟩ := LinearMap.exists_antilipschitzWith (J : H →ₗ[ℝ] Lp ℝ 2 P)
      (LinearMap.ker_eq_bot.2 hJinj)
    refine ⟨K + 1, by positivity, fun f => ?_⟩
    have := ContinuousLinearMap.bound_of_antilipschitz J hK f
    nlinarith [norm_nonneg (J f)]
