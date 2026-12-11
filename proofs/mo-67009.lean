import OMAStatements.S_mo_67009
import Mathlib

open OMA.S_mo_67009

namespace OMA.P_mo_67009

private noncomputable def aug {k G : Type} [Field k] [Group G] : MonoidAlgebra k G →ₐ[k] k :=
  MonoidAlgebra.lift k k G (1 : G →* k)

private lemma unop_endAction_id {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (h : MonoidAlgebra k G) :
    MulOpposite.unop (endActionAlgHom ρ h) LinearMap.id = (aug h) • LinearMap.id := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp [map_add, add_smul, ih₁, ih₂]
  | single g c =>
    simp only [endActionAlgHom, aug, MonoidAlgebra.lift_single, conjMonoidHom, MonoidHom.coe_mk,
      OneHom.coe_mk, MonoidHom.one_apply, MulOpposite.unop_smul, MulOpposite.unop_op,
      LinearMap.smul_apply, smul_eq_mul, mul_one]
    congr 1
    ext v
    simp [conjLinearMap]

private noncomputable def avgElem (k G : Type) [Field k] [Group G] [Fintype G] :
    MonoidAlgebra k G :=
  ((Fintype.card G : k)⁻¹) • ∑ g : G, MonoidAlgebra.single g (1 : k)

private lemma single_mul_avgElem {k G : Type} [Field k] [Group G] [Fintype G] (g₀ : G) :
    MonoidAlgebra.single g₀ (1 : k) * avgElem k G = avgElem k G := by
  simp only [avgElem, mul_smul_comm, Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ (fun _ => rfl)

private lemma avgElem_mul_single {k G : Type} [Field k] [Group G] [Fintype G] (g₀ : G) :
    avgElem k G * MonoidAlgebra.single g₀ (1 : k) = avgElem k G := by
  simp only [avgElem, smul_mul_assoc, Finset.sum_mul, MonoidAlgebra.single_mul_single, one_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight g₀) _ _ (fun _ => rfl)

private lemma single_eq_smul_one {k G : Type} [Field k] [Group G] (g : G) (c : k) :
    MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : k) := by
  classical
  ext g'
  simp

private lemma mul_avgElem {k G : Type} [Field k] [Group G] [Fintype G] (h : MonoidAlgebra k G) :
    h * avgElem k G = (aug h) • avgElem k G := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp [add_mul, map_add, add_smul, ih₁, ih₂]
  | single g c =>
    rw [single_eq_smul_one, smul_mul_assoc, single_mul_avgElem]
    simp [aug, MonoidAlgebra.lift_single]

private lemma avgElem_mul {k G : Type} [Field k] [Group G] [Fintype G] (h : MonoidAlgebra k G) :
    avgElem k G * h = (aug h) • avgElem k G := by
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp [mul_add, map_add, add_smul, ih₁, ih₂]
  | single g c =>
    rw [single_eq_smul_one, mul_smul_comm, avgElem_mul_single]
    simp [aug, MonoidAlgebra.lift_single]

private lemma aug_avgElem {k G : Type} [Field k] [Group G] [Fintype G]
    (hcard : (Fintype.card G : k) ≠ 0) :
    aug (avgElem k G) = 1 := by
  simp only [avgElem, map_smul, map_sum, aug, MonoidAlgebra.lift_single, MonoidHom.one_apply,
    mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  exact inv_mul_cancel₀ hcard

end OMA.P_mo_67009

open OMA.P_mo_67009 in
theorem OMA.solution : type_of% @OMA.S_mo_67009.main := by
  intro k G V _ _ _ _ _ _ ρ hcard
  let q : MonoidAlgebra k G →+* QuotAlg ρ := (annEnd ρ).ringCon.mk'
  have hmul_left : ∀ (x : QuotAlg ρ) (c : k),
      x * q (c • avgElem k G) =
        q ((c * aug (Classical.choose ((annEnd ρ).ringCon.mk'_surjective x))) • avgElem k G) := by
    intro x c
    have hx := Classical.choose_spec ((annEnd ρ).ringCon.mk'_surjective x)
    conv_lhs => rw [← hx]
    change q _ * q _ = _
    rw [← map_mul, mul_smul_comm, mul_avgElem, smul_smul, mul_comm]
  have hmul_right : ∀ (x : QuotAlg ρ) (c : k),
      q (c • avgElem k G) * x =
        q ((c * aug (Classical.choose ((annEnd ρ).ringCon.mk'_surjective x))) • avgElem k G) := by
    intro x c
    have hx := Classical.choose_spec ((annEnd ρ).ringCon.mk'_surjective x)
    conv_lhs => rw [← hx]
    change q _ * q _ = _
    rw [← map_mul, smul_mul_assoc, avgElem_mul, smul_smul, mul_comm]
  let L : TwoSidedIdeal (QuotAlg ρ) :=
    TwoSidedIdeal.mk' {x : QuotAlg ρ | ∃ c : k, x = q (c • avgElem k G)}
      ⟨0, by simp⟩
      (by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, by rw [add_smul, map_add]⟩)
      (by
        rintro _ ⟨c, rfl⟩
        exact ⟨-c, by rw [neg_smul, map_neg]⟩)
      (by
        rintro x _ ⟨c, rfl⟩
        exact ⟨c * aug (Classical.choose ((annEnd ρ).ringCon.mk'_surjective x)), hmul_left x c⟩)
      (by
        rintro _ x ⟨c, rfl⟩
        exact ⟨c * aug (Classical.choose ((annEnd ρ).ringCon.mk'_surjective x)), hmul_right x c⟩)
  refine ⟨L, ?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    intro x hx
    rcases hx with ⟨hxL, hxI⟩
    change x ∈ L at hxL
    change x ∈ annI ρ at hxI
    rw [TwoSidedIdeal.mem_mk'] at hxL
    obtain ⟨c, rfl⟩ := hxL
    rw [annI, TwoSidedIdeal.mem_mk'] at hxI
    have hid : MulOpposite.unop (endActionAlgHom ρ (c • avgElem k G)) LinearMap.id = 0 :=
      hxI (c • avgElem k G) rfl
    rw [unop_endAction_id, map_smul, aug_avgElem hcard, smul_eq_mul, mul_one] at hid
    change q (c • avgElem k G) = 0
    rw [← map_zero q]
    change (annEnd ρ).ringCon.mk' (c • avgElem k G) = (annEnd ρ).ringCon.mk' 0
    apply Quotient.sound
    change (annEnd ρ).ringCon (c • avgElem k G) 0
    rw [← TwoSidedIdeal.mem_iff, annEnd, TwoSidedIdeal.mem_ker]
    by_cases hc : c = 0
    · simp [hc]
    · have hid0 : (LinearMap.id : V →ₗ[k] V) = 0 := (smul_eq_zero.mp hid).resolve_left hc
      apply MulOpposite.unop_injective
      ext f v
      have hv : v = 0 := by
        have := LinearMap.congr_fun hid0 v
        simpa using this
      simp [hv]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    rw [TwoSidedIdeal.mem_sup]
    obtain ⟨h, rfl⟩ := (annEnd ρ).ringCon.mk'_surjective x
    refine ⟨q (aug h • avgElem k G), ?_, q (h - aug h • avgElem k G), ?_, ?_⟩
    · rw [TwoSidedIdeal.mem_mk']
      exact ⟨aug h, rfl⟩
    · rw [annI, TwoSidedIdeal.mem_mk']
      intro h' hh'
      have hrel : (annEnd ρ).ringCon h' (h - aug h • avgElem k G) := Quotient.exact hh'
      have hmem : h' - (h - aug h • avgElem k G) ∈ annEnd ρ :=
        ((annEnd ρ).rel_iff _ _).mp hrel
      rw [annEnd, TwoSidedIdeal.mem_ker] at hmem
      have heq : endActionAlgHom ρ h' = endActionAlgHom ρ (h - aug h • avgElem k G) :=
        sub_eq_zero.mp (by simpa [map_sub] using hmem)
      rw [heq, unop_endAction_id, map_sub, map_smul, aug_avgElem hcard, smul_eq_mul, mul_one,
        sub_self, zero_smul]
    · rw [← map_add]
      congr 1
      abel
