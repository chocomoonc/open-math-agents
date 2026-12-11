import OMAStatements.S_mo_419873
import Mathlib
open CategoryTheory CategoryTheory.PreGaloisCategory

theorem OMA.solution : type_of% @OMA.S_mo_419873.main := by
  constructor
  · intro C D _ _ _ _ F G _ _ e i
    let W := e.symm.congrLeft (E := FintypeCat)
    let a : Aut G ≃* Aut (e.functor ⋙ G) := { W.fullyFaithfulFunctor.isoEquiv with map_mul' := by intros; ext; rfl }
    let b : Aut (e.functor ⋙ G) ≃* Aut F := {
      toFun := fun f => i.symm ≪≫ f ≪≫ i
      invFun := fun f => i ≪≫ f ≪≫ i.symm
      left_inv := by intro f; ext : 1; simp [Iso.trans, Category.assoc]
      right_inv := by intro f; ext : 1; simp [Iso.trans, Category.assoc]
      map_mul' := by intro f g; ext : 1; change i.inv ≫ (g.hom ≫ f.hom) ≫ i.hom = (i.inv ≫ g.hom ≫ i.hom) ≫ i.inv ≫ f.hom ≫ i.hom; simp }
    let c := a.trans b
    have h : Continuous c := by
      apply continuous_induced_rng.mpr
      apply continuous_pi
      intro X
      have hX : Continuous (fun f : Aut G => autEmbedding G f (e.functor.obj X)) := (continuous_apply _).comp (show Continuous (autEmbedding G) from continuous_induced_dom)
      let q (z : Aut (G.obj (e.functor.obj X))) : Aut (F.obj X) := (i.app X).symm ≪≫ z ≪≫ i.app X
      exact (show Continuous q from continuous_of_discreteTopology).comp hX
    exact ⟨{ c with continuous_toFun := h, continuous_invFun := (Continuous.homeoOfEquivCompactToT2 h).continuous_symm }⟩
  · infer_instance
