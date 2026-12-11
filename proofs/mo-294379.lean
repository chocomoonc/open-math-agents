import OMAStatements.S_mo_294379
import Mathlib

open OMA.S_mo_294379 Set
open scoped unitInterval

/-- Evaluation at the unique point identifies the function space with the unit interval. -/
private noncomputable def singletonEvaluation : Space Unit ≃ₜ I where
  toFun := fun f => f.1 ()
  invFun := fun t => ⟨fun _ => t, upperSemicontinuous_const⟩
  left_inv := by
    intro f
    apply Subtype.ext
    funext x
    cases x
    rfl
  right_inv := fun _ => rfl
  continuous_toFun := (continuous_apply ()).comp continuous_subtype_val
  continuous_invFun := (continuous_pi fun _ => continuous_id).subtype_mk _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294379.main) := by
  intro homogeneous
  let midpoint : I := ⟨1 / 2, by constructor <;> norm_num⟩
  have midpoint_pos : 0 < midpoint := by
    change (0 : ℝ) < 1 / 2
    norm_num
  have midpoint_lt_one : midpoint < 1 := by
    change (1 / 2 : ℝ) < 1
    norm_num
  let e := singletonEvaluation
  obtain ⟨h, hh⟩ := homogeneous Unit (e.symm 0) (e.symm midpoint)
  let k := (e.symm.trans h).trans e
  have hk : k 0 = midpoint := by
    change e (h (e.symm 0)) = midpoint
    rw [hh, e.apply_symm_apply]
  -- The complement of zero is an interval. A preconnected image must still be order-convex.
  have endpoint_compl : IsPreconnected ({(0 : I)}ᶜ : Set I) := by
    have heq : ({(0 : I)}ᶜ : Set I) = Ioi 0 := by
      ext x
      change x ≠ (⊥ : I) ↔ ⊥ < x
      exact bot_lt_iff_ne_bot.symm
    rw [heq]
    exact isPreconnected_Ioi
  have midpoint_compl : IsPreconnected ({midpoint}ᶜ : Set I) := by
    simpa only [image_compl_eq k.bijective, image_singleton, hk] using
      endpoint_compl.image k k.continuous.continuousOn
  have left_mem : (0 : I) ∈ ({midpoint}ᶜ : Set I) := midpoint_pos.ne
  have right_mem : (1 : I) ∈ ({midpoint}ᶜ : Set I) := midpoint_lt_one.ne'
  have midpoint_mem : midpoint ∈ ({midpoint}ᶜ : Set I) :=
    midpoint_compl.ordConnected.out left_mem right_mem ⟨midpoint_pos.le, midpoint_lt_one.le⟩
  exact midpoint_mem rfl
