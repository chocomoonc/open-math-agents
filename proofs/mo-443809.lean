import OMAStatements.S_mo_443809
import Mathlib

private def D : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,-1]

private lemma specD (c z : ℂ) (h : z = 1-c ∨ z = 1+c) : z ∈ spectrum ℂ (1 - c • D) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  rcases h with rfl | rfl <;> simp [Matrix.det_fin_two, Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, D] <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443809.main) := by
  intro h
  have hu : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det]
    norm_num [D, Matrix.det_fin_two]
  obtain ⟨c,hc⟩ := h 2 D hu
  have a := hc _ (specD c _ (Or.inl rfl))
  have b := hc _ (specD c _ (Or.inr rfl))
  have t := norm_add_le (1-c) (1+c)
  rw [show (1-c)+(1+c) = (2:ℂ) by ring] at t
  norm_num at t
  linarith
