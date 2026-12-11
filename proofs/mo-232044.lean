import OMAStatements.S_mo_232044
import Mathlib

namespace OMA232044
open CategoryTheory Limits

theorem iso_iff {R : Type} [Ring R] (C D : CochainComplex (ModuleCat R) ℤ) (f : C ⟶ D) :
    (∃ e : HomotopyEquiv C D, e.hom = f) ↔
      IsIso ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map f) := by
  constructor
  · rintro ⟨e, rfl⟩
    exact (inferInstance : IsIso (HomotopyCategory.isoOfHomotopyEquiv e).hom)
  · intro h
    refine ⟨⟨f, Quot.out (CategoryTheory.inv
      ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map f)),
      HomotopyCategory.homotopyOfEq _ _ ?_, HomotopyCategory.homotopyOfEq _ _ ?_⟩, rfl⟩
    · rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
      erw [HomotopyCategory.quotient_map_out]
      exact IsIso.hom_inv_id _
    · rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
      erw [HomotopyCategory.quotient_map_out]
      exact IsIso.inv_hom_id _

theorem zero_iff {R : Type} [Ring R] (K : CochainComplex (ModuleCat R) ℤ) :
    IsZero ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj K) ↔
      Nonempty (Homotopy (𝟙 K) 0) := by
  rw [IsZero.iff_id_eq_zero, ← HomotopyCategory.quotient_map_eq_zero_iff, CategoryTheory.Functor.map_id]

end OMA232044

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_232044.main := by
  intro R _ C D f
  rw [OMA232044.iso_iff, ← OMA232044.zero_iff]
  exact (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
    (HomotopyCategory.mappingCone_triangleh_distinguished f)).symm
