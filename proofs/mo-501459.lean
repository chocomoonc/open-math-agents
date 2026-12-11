import OMAStatements.S_mo_501459
import Mathlib

namespace OMA.W253

open MeasureTheory

theorem finD {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) (hD : Bornology.IsBounded D) :
    IsFiniteMeasure (volume.restrict D) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hD.measure_lt_top⟩

theorem memLpComp {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n))) (hD : Bornology.IsBounded D)
    (u : Lp ℝ 2 (volume.restrict D)) (g : BoundedContinuousFunction ℝ ℝ) :
    MemLp (fun x => g (u x)) 2 (volume.restrict D) := by
  have := finD D hD
  exact MemLp.of_bound (g.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ‖g‖
    (Filter.Eventually.of_forall (fun x => g.norm_coe_le_norm (u x)))

theorem part1 (n : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))) (hD : Bornology.IsBounded D)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → BoundedContinuousFunction ℝ ℝ)
    (hf : AEStronglyMeasurable f μ) (u : Lp ℝ 2 (volume.restrict D)) :
    ∃ y : Ω → Lp ℝ 2 (volume.restrict D),
      (∀ ω, (y ω : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict D]
        fun x => f ω (u x)) ∧ AEStronglyMeasurable y μ := by
  have := finD D hD
  let Φ : BoundedContinuousFunction ℝ ℝ → Lp ℝ 2 (volume.restrict D) :=
    fun g => (memLpComp D hD u g).toLp _
  have hΦ : Continuous Φ := by
    apply LipschitzWith.continuous (K := measureUnivNNReal (volume.restrict D) ^ (2 : ENNReal).toReal⁻¹)
    apply LipschitzWith.of_dist_le_mul
    intro g g'
    rw [dist_eq_norm]
    have := Lp.norm_le_of_ae_bound (p := 2) (μ := volume.restrict D) (f := Φ g - Φ g')
      (C := dist g g') dist_nonneg ?_
    · simpa using this
    · filter_upwards [Lp.coeFn_sub (Φ g) (Φ g'), (memLpComp D hD u g).coeFn_toLp,
        (memLpComp D hD u g').coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, ← dist_eq_norm]
      exact BoundedContinuousFunction.dist_coe_le_dist (u x)
  exact ⟨fun ω => Φ (f ω), fun ω => (memLpComp D hD u (f ω)).coeFn_toLp,
    hΦ.comp_aestronglyMeasurable hf⟩

noncomputable def sinB : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup Real.sin Real.continuous_sin 1
    (fun x => Real.abs_sin_le_one x)

theorem part2 : ¬ (∀ (n : ℕ) (D : Set (EuclideanSpace ℝ (Fin n))), IsOpen D → Bornology.IsBounded D →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → BoundedContinuousFunction ℝ ℝ),
        AEStronglyMeasurable f μ →
        (∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ u v : Lp ℝ 2 (volume.restrict D),
          eLpNorm (fun x => f ω (u x) - f ω (v x)) 2 (volume.restrict D) ≤
            ENNReal.ofReal K * eLpNorm (fun x => u x - v x) 2 (volume.restrict D)) →
        ∀ᵐ ω ∂μ, ∃ (a : Lp ℝ 2 (volume.restrict D))
            (b : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] Lp ℝ 2 (volume.restrict D)),
          ∀ u : Lp ℝ 2 (volume.restrict D),
            (fun x => f ω (u x)) =ᵐ[volume.restrict D] fun x => a x + b u x) := by
  intro H
  have hDb : Bornology.IsBounded (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
    Metric.isBounded_ball
  have := finD _ hDb
  have H1 := H 1 (Metric.ball 0 1) Metric.isOpen_ball hDb Unit (Measure.dirac ())
    (fun _ => sinB) aestronglyMeasurable_const ?_
  · rw [ae_dirac_eq, Filter.eventually_pure] at H1
    obtain ⟨a, b, hab⟩ := H1
    let u1 : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) :=
      (memLp_const (Real.pi / 2)).toLp _
    have hu1 := (memLp_const (Real.pi / 2) : MemLp (fun _ => Real.pi / 2) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1))).coeFn_toLp
    have h0 := hab 0
    have h1 := hab u1
    have h2 := hab ((2 : ℝ) • u1)
    rw [map_zero] at h0
    rw [map_smul] at h2
    have hF : ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)), False := by
      filter_upwards [h0, h1, h2, hu1,
        Lp.coeFn_zero ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)),
        Lp.coeFn_smul (2 : ℝ) u1, Lp.coeFn_smul (2 : ℝ) (b u1)] with x e0 e1 e2 e3 e4 e5 e6
      simp only [sinB, BoundedContinuousFunction.coe_ofNormedAddCommGroup] at e0 e1 e2
      rw [e4] at e0
      rw [e3] at e1
      rw [e5, e6] at e2
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Real.sin_zero, add_zero] at e0 e2
      rw [show (u1 : EuclideanSpace ℝ (Fin 1) → ℝ) x = Real.pi / 2 from e3] at e2
      rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi] at e2
      rw [Real.sin_pi_div_two] at e1
      linarith
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at hF
    exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 1)) one_pos).ne' hF
  · refine Filter.Eventually.of_forall (fun _ => ⟨1, fun u v => ?_⟩)
    rw [ENNReal.ofReal_one, one_mul]
    apply eLpNorm_mono
    intro x
    simp only [sinB, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.norm_eq_abs]
    exact Real.abs_sin_sub_sin_le _ _

end OMA.W253

theorem OMA.solution : type_of% @OMA.S_mo_501459.main :=
  ⟨fun n D _ hD Ω _ μ f hf u => OMA.W253.part1 n D hD Ω μ f hf u, OMA.W253.part2⟩
