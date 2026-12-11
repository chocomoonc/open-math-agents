import OMAStatements.S_mo_432449

open OMA.S_mo_432449

open MeasureTheory ProbabilityTheory Set TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_432449.main := by
  intro Z X _ _ _ _ _ _ _ _ _ _ π hπ γ _
  haveI : Nonempty Z := nonempty_of_isProbabilityMeasure γ
  set g : Z → X × Z := fun z => (π z, z) with hg_def
  have hg : Measurable g := hπ.prodMk measurable_id
  have hS : MeasurableSet {p : X × Z | π p.2 = p.1} :=
    measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst
  have hrange : range g = {p : X × Z | π p.2 = p.1} := by
    ext ⟨x, z⟩
    constructor
    · rintro ⟨w, hw⟩
      simp only [hg_def, Prod.mk.injEq] at hw
      obtain ⟨h1, h2⟩ := hw
      subst h2
      simpa using h1
    · intro h
      refine ⟨z, ?_⟩
      simp only [mem_setOf_eq] at h
      simp [hg_def, h]
  have hemb : MeasurableEmbedding g :=
    MeasurableEmbedding.of_measurable_inverse hg (hrange ▸ hS) measurable_snd (fun z => rfl)
  set ρ : Measure (X × Z) := γ.map g with hρ
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hg.aemeasurable
  have hfst : ρ.fst = γ.map π := by
    rw [hρ]
    exact Measure.fst_map_prodMk (X := π) (Y := fun z => z) (μ := γ) measurable_id
  have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
  rw [hfst] at hdis
  intro μ
  have hae : ∀ᵐ x ∂μ, ρ.condKernel x (π ⁻¹' {x})ᶜ = 0 := by
    have hT : MeasurableSet {p : X × Z | π p.2 = p.1}ᶜ := hS.compl
    have h0 : ρ {p : X × Z | π p.2 = p.1}ᶜ = 0 := by
      rw [hρ, Measure.map_apply hg hT]
      have : g ⁻¹' {p : X × Z | π p.2 = p.1}ᶜ = ∅ := by
        ext z; simp [hg_def]
      rw [this, measure_empty]
    rw [← hdis, Measure.compProd_apply hT] at h0
    rw [lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hT)] at h0
    filter_upwards [h0] with x hx
    have : Prod.mk x ⁻¹' {p : X × Z | π p.2 = p.1}ᶜ = (π ⁻¹' {x})ᶜ := by
      ext z; simp
    simpa [this] using hx
  refine ⟨ρ.condKernel, inferInstance, hae, ?_, ?_⟩
  · intro C hC
    exact ((Kernel.measurable_coe _ hC).comp hπ).ennreal_toReal
  · intro f hf
    have hF : Integrable (fun p : X × Z => f p.2) ρ := by
      rw [hρ, hemb.integrable_map_iff]
      exact hf
    have h1 : ∫ z, f z ∂γ = ∫ p, f p.2 ∂ρ := by
      rw [hρ, hemb.integral_map]
    rw [h1]
    rw [← hdis] at hF
    conv_lhs => rw [← hdis]
    rw [Measure.integral_compProd hF]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    have hmem : ∀ᵐ y ∂(ρ.condKernel x), y ∈ π ⁻¹' {x} := by
      rw [ae_iff]
      exact hx
    rw [Measure.restrict_eq_self_of_ae_mem hmem]
