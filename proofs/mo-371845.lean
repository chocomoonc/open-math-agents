import OMAStatements.S_mo_371845

open OMA.S_mo_371845
open MeasureTheory

namespace OMA.P_mo_371845

lemma memLp_dirac {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] (a : α) (f : α → E) : MemLp f 2 (Measure.dirac a) :=
  (memLp_const (f a)).ae_eq (ae_eq_dirac f).symm

noncomputable def pt (w : Weights 1) : P2 1 :=
  ⟨Measure.dirac w, ⟨inferInstance, memLp_dirac w id⟩⟩

lemma resp_zero (ρ : P2 1) : response ρ ((0 : ℝ), (0 : Weights 1)) = sigmoid 0 := by
  have := ρ.2.1
  simp [response]

end OMA.P_mo_371845

open OMA.P_mo_371845 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371845.main) := by
  intro H
  have h : ∀ ρ : P2 1, MemLp (response ρ) 2
      (Measure.dirac ((0 : ℝ), (0 : Weights 1))) := fun ρ => memLp_dirac _ _
  have hinj := H 1 one_pos (Measure.dirac ((0 : ℝ), (0 : Weights 1))) inferInstance h
  let v : Weights 1 := EuclideanSpace.single 0 1
  have hv : v ≠ 0 := by
    intro hv
    have := congrArg (fun x : Weights 1 => x 0) hv
    simp [v] at this
  have heq : pt 0 = pt v := by
    apply hinj
    simp only
    rw [MemLp.toLp_eq_toLp_iff]
    refine (ae_eq_dirac _).trans ?_
    refine Filter.EventuallyEq.trans ?_ (ae_eq_dirac _).symm
    refine Filter.Eventually.of_forall (fun _ => ?_)
    simp only [Function.const_apply, resp_zero]
  have := congrArg Subtype.val heq
  simp only [pt] at this
  exact MeasureTheory.dirac_ne_dirac (Ne.symm hv) this
