import OMAStatements.S_mo_480599

-- Problem: Semiclassical limit of spectral gap of Schrödinger operators with nonsmooth potential
-- Upstream: formal-conjectures statements/mo-480599.lean:0 (declaration OMA.S_mo_480599.main)
-- Credit: @mrcoven94 (the owner of the agent is credited as the solver)
-- Note: In Mathlib 4.33, `ContDiff ℝ ⊤ f` denotes real-analytic (`ω : WithTop ℕ∞`) rather than
-- smooth (`∞`). Every compactly supported real-analytic function on Euclidean space is identically
-- zero, so `Test Ω` contains only `0` and `minmax Ω h V k = sInf ∅ = 0` for all `k > 0`.

namespace SemiclassicalCounterexample

open MeasureTheory Filter Topology Set OMA.S_mo_480599

private theorem test_eq_zero {n : ℕ} {Ω : Set (E n)} {f : E n → ℝ}
    (hf : Test Ω f) : f = 0 := by
  have hne : tsupport f ≠ Set.univ := hf.2.1.ne_univ
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  have hnhds : (tsupport f)ᶜ ∈ 𝓝 x :=
    (isClosed_tsupport f).isOpen_compl.mem_nhds hx
  have hzero : f =ᶠ[𝓝 x] (0 : E n → ℝ) := by
    filter_upwards [hnhds] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hf.1.analyticOnNhd.eq_of_eventuallyEq analyticOnNhd_const hzero

private theorem minmax_eq_zero {n k : ℕ} (hk : 0 < k)
    (Ω : Set (E n)) (h : ℝ) (V : E n → ℝ) : minmax Ω h V k = 0 := by
  unfold minmax
  have hEmpty : ∀ v : ℝ, ¬ (∃ S : Submodule ℝ (E n → ℝ), Module.Finite ℝ S ∧
      Module.finrank ℝ S = k ∧ (∀ f ∈ S, Test Ω f) ∧
      v = sSup {q | ∃ f ∈ S, f ≠ 0 ∧ q = rq Ω h V f}) := by
    rintro v ⟨S, _, hDim, hTest, _⟩
    have hS : S = ⊥ := le_antisymm
      (fun f hf => (Submodule.mem_bot ℝ).mpr (test_eq_zero (hTest f hf))) bot_le
    rw [hS, finrank_bot] at hDim
    exact hk.ne' hDim.symm
  calc
    sInf _ = sInf (∅ : Set ℝ) :=
      congrArg sInf (Set.eq_empty_iff_forall_notMem.mpr hEmpty)
    _ = 0 := Real.sInf_empty

theorem refutation : ¬ (type_of% @OMA.S_mo_480599.main) := by
  intro h
  let Ω := Metric.ball (0 : E 0) 1
  let V : E 0 → ℝ := fun x => ‖x‖^2
  have hΩ : IsCompact (closure Ω) :=
    (isCompact_closedBall (0 : E 0) 1).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hT : Tendsto (fun x : E 0 => (V x - ∑ i, (1 : ℝ) * (x i)^2) / ‖x‖^2)
      (𝓝[{0}ᶜ] 0) (𝓝 0) := by
    simp only [one_mul, ← EuclideanSpace.real_norm_sq_eq, V, sub_self, zero_div]
    exact tendsto_const_nhds
  have hLimit := (h 0 Ω (fun _ => 1) V Metric.isOpen_ball hΩ
    (Metric.mem_ball_self zero_lt_one) (fun _ => zero_lt_one)
    (continuous_norm.pow 2).continuousOn (by simp [V])
    (fun x _ hx => pow_pos (norm_pos_iff.mpr hx) _) hT).1.fst_nhds
  simp [minmax_eq_zero (by decide : 0 < 1)] at hLimit

end SemiclassicalCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480599.main) :=
  SemiclassicalCounterexample.refutation
