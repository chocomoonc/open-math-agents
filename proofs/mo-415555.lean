import OMAStatements.S_mo_415555
import Mathlib

open MeasureTheory TopologicalSpace in
theorem OMA.solution : type_of% @OMA.S_mo_415555.main := by
  intro E _ _ _
  constructor
  · rintro ⟨m, hm⟩
    haveI : Zero E := inferInstance
    have hP : @IsProbabilityMeasure E m (@Measure.dirac E m 0) :=
      @Measure.dirac.isProbabilityMeasure E m 0
    have hid : @StronglyMeasurable E E _ m id :=
      (hm E m (@Measure.dirac E m 0) hP id).2 (@measurable_id E m)
    have hsep := hid.isSeparable_range
    rw [Set.range_id] at hsep
    exact isSeparable_univ_iff.mp hsep
  · intro hsep
    letI m : MeasurableSpace E := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    haveI : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
    refine ⟨m, fun Ω mΩ P _ X => ?_⟩
    exact stronglyMeasurable_iff_measurable
