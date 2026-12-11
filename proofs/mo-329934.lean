import OMAStatements.S_mo_329934
import Mathlib

namespace OMA.W267

theorem vt_limit {I : Type*} {E : I → Type*} {V : Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [AddCommGroup V] [Module ℝ V] (j : ∀ i, E i →ₗ[ℝ] V) :
    OMA.S_mo_329934.VectorTopology (OMA.S_mo_329934.limitTopology j) := by
  unfold OMA.S_mo_329934.limitTopology
  refine ⟨?_, ?_, ?_⟩
  · exact topologicalAddGroup_sInf fun _ ht => ht.1.1
  · exact continuousSMul_sInf fun _ ht => ht.1.2.1
  · exact LocallyConvexSpace.sInf fun _ ht => ht.1.2.2

theorem vt_induced {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (g : V →ₗ[ℝ] W) (τ : TopologicalSpace W) (h : OMA.S_mo_329934.VectorTopology τ) :
    OMA.S_mo_329934.VectorTopology (τ.induced g) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · letI := τ
    exact topologicalAddGroup_induced g
  · letI := τ
    exact continuousSMul_induced g
  · letI := τ
    exact LocallyConvexSpace.induced g

end OMA.W267

theorem OMA.solution : type_of% @OMA.S_mo_329934.main := by
  intro I E F V W _ _ _ _ _ _ _ _ _ _ j k f g hcomm
  refine ⟨OMA.W267.vt_limit j, OMA.W267.vt_limit k, ?_⟩
  rw [continuous_iff_le_induced]
  apply sInf_le
  refine ⟨OMA.W267.vt_induced g _ (OMA.W267.vt_limit k), fun i => ?_⟩
  rw [continuous_induced_rng]
  have hk : @Continuous (F i) W _ (OMA.S_mo_329934.limitTopology k) (k i) := by
    unfold OMA.S_mo_329934.limitTopology
    rw [continuous_sInf_rng]
    intro t ht
    exact ht.2 i
  have : (⇑g ∘ ⇑(j i)) = ⇑(k i) ∘ ⇑(f i) := by
    have := congrArg DFunLike.coe (hcomm i)
    simpa using this
  rw [this]
  letI := OMA.S_mo_329934.limitTopology k
  exact hk.comp (f i).continuous
