import OMAStatements.S_mo_239190
import Mathlib

/-! The group coordinate of any unit arrow is the identity. Conversely, once
nonidentity group coordinates are excluded, isotropy reduces to isotropy in
the original groupoid. For the example use right translation on a two-point
discrete space with only identity arrows. -/

open OMA.S_mo_239190 OMA.S_mo_239190.GroupoidData

private theorem isotropy_criterion {X A G : Type*} [Group G]
    [MulAction Gᵐᵒᵖ X] [MulAction Gᵐᵒᵖ A] (D : GroupoidData A X) (hp : D.Principal) :
    (semidirect G D).Principal ↔
      ∀ g : G, g ≠ 1 → ∀ a : A, D.r a ≠ MulOpposite.op g • D.s a := by
  constructor
  · intro h g hg a eqn
    exact hg (congrArg Prod.snd (h (a,g) eqn))
  · intro h ⟨a,g⟩ eqn
    change D.r a = MulOpposite.op g • D.s a at eqn
    have idg : g = 1 := by
      by_contra hn
      exact h g hn a eqn
    subst g
    simp only [MulOpposite.op_one,one_smul] at eqn
    exact Prod.ext (hp a eqn) rfl

private theorem essential_of_principal {X A : Type*} [TopologicalSpace X]
    (D : GroupoidData A X) (hp : D.Principal) : D.EssentiallyPrincipal := by
  intro F _ _ x hx
  apply subset_closure
  refine ⟨hx,?_⟩
  intro a hr hs
  simpa only [hr] using hp a (hr.trans hs.symm)

private def unitsOnly (X : Type*) : GroupoidData X X :=
  ⟨id,id,id,fun a _ => a,id⟩

theorem OMA.solution : type_of% @OMA.S_mo_239190.main := by
  constructor
  · let G := Multiplicative (ZMod 2)
    let _ : TopologicalSpace G := ⊥
    let _ : DiscreteTopology G := ⟨rfl⟩
    let D := unitsOnly G
    have étale : D.IsEtaleGroupoid := by
      refine ⟨?_,continuous_id,continuous_id,continuous_id,Topology.IsEmbedding.id,
        continuous_fst.continuousOn,(Homeomorph.refl G).isLocalHomeomorph⟩
      simp [D,unitsOnly,IsGroupoid]
    have principal : D.Principal := fun _ _ => rfl
    have free : FreeAction G G := by
      intro g x h
      change x*g = x at h
      exact mul_left_cancel (h.trans (mul_one x).symm)
    have action : IsGroupoidAction G D := by
      intro g
      exact ⟨continuous_of_discreteTopology,continuous_of_discreteTopology,
        fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩
    have sem : (semidirect G D).Principal :=
      (isotropy_criterion D principal).mpr (fun g hg a h => hg (free g a h.symm))
    exact ⟨G,G,G,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,D,
      inferInstance,étale,inferInstance,inferInstance,principal,free,action,sem,
      essential_of_principal _ sem⟩
  · intro X A G _ _ _ _ _ D _ _ principal _ _
    exact isotropy_criterion D principal
