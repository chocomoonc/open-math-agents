import OMAStatements.S_mo_353425

open OMA.S_mo_353425

namespace OMA.P_mo_353425

theorem key (n : ℕ) (X Y : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (h : Module.finrank ℝ X < Module.finrank ℝ Y) :
    1 < Metric.hausdorffEDist
      ((X : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1)
      ((Y : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1) := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq Y Xᗮ
  have h2 := Submodule.finrank_add_finrank_orthogonal X
  have h3 := Submodule.finrank_le (Y ⊔ Xᗮ)
  have hpos : Module.finrank ℝ (Y ⊓ Xᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0 := by
    omega
  have hne : (Y ⊓ Xᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≠ ⊥ := by
    intro hb
    apply hpos
    rw [hb]
    simp
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
  set u := ‖y‖⁻¹ • y with hu
  have huY : u ∈ Y := Y.smul_mem _ (Submodule.mem_inf.mp hy).1
  have huX : u ∈ Xᗮ := Xᗮ.smul_mem _ (Submodule.mem_inf.mp hy).2
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hyn]
  have hmem : u ∈ (Y : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1 :=
    ⟨huY, by simp [hun]⟩
  rw [Metric.hausdorffEDist_comm]
  refine lt_of_lt_of_le ?_ (Metric.infEDist_le_hausdorffEDist_of_mem hmem)
  have hlow : ENNReal.ofReal (5 / 4) ≤ Metric.infEDist u
      ((X : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1) := by
    rw [Metric.le_infEDist]
    intro x hx
    have hxX : x ∈ X := hx.1
    have hxn : ‖x‖ = 1 := by simpa using hx.2
    have hin : inner ℝ u x = 0 := Submodule.inner_left_of_mem_orthogonal hxX huX
    have hsq : ‖u - x‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, hin, hun, hxn]; norm_num
    have hge : (5 / 4 : ℝ) ≤ ‖u - x‖ := by nlinarith [norm_nonneg (u - x)]
    rw [edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal hge
  refine lt_of_lt_of_le ?_ hlow
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end OMA.P_mo_353425

theorem OMA.solution : type_of% @OMA.S_mo_353425.main := by
  intro n X Y h
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · exact OMA.P_mo_353425.key n X Y h'
  · rw [Metric.hausdorffEDist_comm]
    exact OMA.P_mo_353425.key n Y X h'
