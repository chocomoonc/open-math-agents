import OMAStatements.S_mo_282403
import Mathlib

namespace OMA.W265

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

variable {J : Type u} [Category.{v} J] (F : Jᵒᵖ ⥤ J ⥤ Type (max w u))

noncomputable def phi : (OMA.S_mo_282403.diagram F).Elements → Types.coend F
  | ⟨.left f, y⟩ => Quot.mk _ ⟨f.left, (OMA.S_mo_282403.diagram F).map (WalkingMultispan.Hom.fst f) y⟩
  | ⟨.right j, x⟩ => Quot.mk _ ⟨j, x⟩

theorem phi_map (k k' : WalkingMultispan (multispanShapeCoend J)) (g : WalkingMultispan.Hom k k')
    (y : (OMA.S_mo_282403.diagram F).obj k) :
    phi F ⟨k, y⟩ = phi F ⟨k', (OMA.S_mo_282403.diagram F).map g y⟩ := by
  cases g with
  | id => rfl
  | fst f => rfl
  | snd f => exact Quot.sound (Types.coendRel.mk f.hom y)

theorem phi_hom (a b : (OMA.S_mo_282403.diagram F).Elements) (g : a ⟶ b) : phi F a = phi F b := by
  obtain ⟨g, hg⟩ := g
  have := phi_map F a.1 b.1 g a.2
  rw [hg] at this
  exact this

theorem phi_zig (a b : (OMA.S_mo_282403.diagram F).Elements) (h : Zigzag a b) : phi F a = phi F b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    rcases hbc with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
    · exact ih.trans (phi_hom F _ _ g)
    · exact ih.trans (phi_hom F _ _ g).symm

noncomputable def fwd : ConnectedComponents (OMA.S_mo_282403.diagram F).Elements → Types.coend F :=
  Quotient.lift (phi F) (fun a b h => phi_zig F a b h)

noncomputable def bwd : Types.coend F → ConnectedComponents (OMA.S_mo_282403.diagram F).Elements :=
  Quot.lift (fun p => CategoryTheory.ConnectedComponents.mk (OMA.S_mo_282403.diagonal F p.1 p.2)) (by
    intro p q h
    cases h with
    | @mk j j' f x =>
      have h1 := Quotient.sound (s := Zigzag.setoid (OMA.S_mo_282403.diagram F).Elements)
        (Zigzag.of_hom (CategoryOfElements.homMk
          (⟨WalkingMultispan.left (Arrow.mk f), x⟩ : (OMA.S_mo_282403.diagram F).Elements)
          (OMA.S_mo_282403.diagonal F j ((F.map f.op).app j x))
          (by exact WalkingMultispan.Hom.fst (J := multispanShapeCoend J) (Arrow.mk f)) (by rfl)))
      have h2 := Quotient.sound (s := Zigzag.setoid (OMA.S_mo_282403.diagram F).Elements)
        (Zigzag.of_hom (CategoryOfElements.homMk
          (⟨WalkingMultispan.left (Arrow.mk f), x⟩ : (OMA.S_mo_282403.diagram F).Elements)
          (OMA.S_mo_282403.diagonal F j' ((F.obj (op j')).map f x))
          (by exact WalkingMultispan.Hom.snd (J := multispanShapeCoend J) (Arrow.mk f)) (by rfl)))
      exact h1.symm.trans h2)

theorem aux : ∃ e : CategoryTheory.ConnectedComponents (OMA.S_mo_282403.diagram F).Elements ≃ Types.coend F,
      ∀ (j : J) (x : (F.obj (op j)).obj j),
        e (CategoryTheory.ConnectedComponents.mk (OMA.S_mo_282403.diagonal F j x)) = Types.coend.ι F j x := by
  refine ⟨⟨fwd F, bwd F, ?_, ?_⟩, ?_⟩
  · intro c
    induction c using Quotient.inductionOn with
    | h a =>
      obtain ⟨a1, a2⟩ := a
      cases a1 with
      | right j => rfl
      | left f =>
        exact (Quotient.sound (Zigzag.of_hom (CategoryOfElements.homMk ⟨_, a2⟩ _ (WalkingMultispan.Hom.fst f) (by rfl)))).symm
  · intro c
    induction c using Quot.inductionOn with
    | h p => obtain ⟨j, x⟩ := p; rfl
  · intro j x
    rfl

end OMA.W265

theorem OMA.solution : type_of% @OMA.S_mo_282403.main := OMA.W265.aux
