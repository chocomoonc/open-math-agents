import OMAStatements.S_mo_394331
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394331.main) := by
  intro h
  obtain ⟨e, hn⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 1)) (zero_le_one' ℝ)
  have hΩ : IsOpen ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) := isOpen_compl_singleton
  have hz : MeasureTheory.volume ({0} : Set (EuclideanSpace ℝ (Fin 1))) = 0 :=
    MeasureTheory.measure_singleton _
  have hsub : Metric.ball ((2:ℝ)•e) 1 ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl
    rw [Metric.mem_ball, dist_zero_left, norm_smul, hn] at hx
    norm_num at hx
  have hint : ∀ x ∈ frontier (Metric.ball ((2:ℝ)•e) 1),
      MeasureTheory.IntegrableOn (fun z => ‖x - z‖ ^ (-((1:ℕ) : ℝ) - 1))
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1)))ᶜ := by
    intro x _
    rw [compl_compl, MeasureTheory.IntegrableOn, MeasureTheory.Measure.restrict_eq_zero.mpr hz]
    exact MeasureTheory.integrable_zero_measure
  have hval : ∀ x ∈ frontier (Metric.ball ((2:ℝ)•e) 1),
      (∫ z in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1)))ᶜ, ‖x - z‖ ^ (-((1:ℕ) : ℝ) - 1)) = 0 := by
    intro x _
    rw [compl_compl]
    exact MeasureTheory.setIntegral_measure_zero _ hz
  obtain ⟨d, hd⟩ := h 1 1 one_pos ({0}ᶜ) (Metric.ball ((2:ℝ)•e) 1) 0 hΩ Metric.isOpen_ball
    ⟨(2:ℝ)•e, Metric.mem_ball_self one_pos⟩ hsub hint hval
  have hf : frontier ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) = {0} := by
    rw [frontier_compl, isClosed_singleton.frontier_eq, interior_singleton, Set.diff_empty]
  rw [hf] at hd
  have m1 : (3:ℝ)•e ∈ frontier (Metric.ball ((2:ℝ)•e) 1) := by
    rw [frontier_ball _ one_ne_zero, mem_sphere_iff_norm, ← sub_smul, norm_smul, hn]
    norm_num
  have m2 : e ∈ frontier (Metric.ball ((2:ℝ)•e) 1) := by
    rw [frontier_ball _ one_ne_zero, mem_sphere_iff_norm]
    have : e - (2:ℝ)•e = (-1:ℝ)•e := by module
    rw [this, norm_smul, hn]
    norm_num
  have h1 := hd _ m1
  have h2 := hd _ m2
  rw [Metric.infDist_singleton, dist_zero_right, norm_smul, hn] at h1
  rw [Metric.infDist_singleton, dist_zero_right, hn] at h2
  norm_num at h1
  linarith
