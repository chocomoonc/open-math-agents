import OMAStatements.S_mo_439077
import Mathlib

open OMA.S_mo_439077

-- A nonzero v would make a ↦ a • v an injective ℂ-linear map from RatFunc ℂ into a
-- finite-dimensional space, so X would be algebraic over ℂ.
private theorem sub (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Module (RatFunc ℂ) V] [IsScalarTower ℂ (RatFunc ℂ) V] : Subsingleton V := by
  have hz (v : V) : v = 0 := by
    by_contra hv
    have := FiniteDimensional.of_injective ((LinearMap.id : RatFunc ℂ →ₗ[ℂ] _).smulRight v)
      (smul_left_injective _ hv)
    exact RatFunc.transcendental_X (IsIntegral.of_finite ℂ RatFunc.X).isAlgebraic
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_439077.main := by
  refine ⟨fun R S _ _ _ _ _ f h s => ?_, fun h => ?_, sub, fun V _ _ _ _ _ => ?_⟩
  · simpa using h (LinearMap.range f.toLinearMap) (fun r _ ⟨t, e⟩ => e ▸ ⟨r * t, f.map_mul r t⟩) s 1
      ⟨1, f.map_one⟩
  · obtain ⟨a, ha⟩ := h (0, 1)
    exact zero_ne_one ((congrArg Prod.fst ha).symm.trans (congrArg Prod.snd ha))
  · let : Module (RatFunc ℂ) V := .compHom V diagonal.toRingHom
    exact @sub V _ _ _ _ (.of_algebraMap_smul fun c v =>
      show diagonal (algebraMap ℂ _ c) • v = c • v by rw [AlgHom.commutes, algebraMap_smul])
