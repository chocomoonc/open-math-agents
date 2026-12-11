import OMAStatements.S_mo_401716

-- Credit: @ultrongr
open Filter Set
open scoped Topology

namespace OMA.HahnBanachCounterexample

open OMA.S_mo_401716

private abbrev Op := ell1 →L[ℝ] ell1

private noncomputable def basis (j : ℕ) : ell1 := lp.single 1 j 1

private lemma basis_norm (j : ℕ) : ‖basis j‖ = 1 := by
  rw [basis, lp.norm_single (by simp)]
  simp

private lemma norm_sum (x : ell1) : HasSum (fun j : ℕ => ‖x j‖) ‖x‖ := by
  simpa using (lp.hasSum_norm (p := 1) (by simp) x)

private lemma norm_two (x : ell1) (n : ℕ) : ‖x 0‖ + ‖x (n + 1)‖ ≤ ‖x‖ := by
  have h := (norm_sum x).summable.sum_le_tsum ({0, n + 1} : Finset ℕ)
    (fun i _ => norm_nonneg (x i))
  rw [(norm_sum x).tsum_eq] at h
  simpa [Finset.sum_pair (by simp : (0 : ℕ) ≠ n + 1)] using h

private noncomputable def u : Ultrafilter ℕ := Ultrafilter.of atTop

private lemma u_le : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop

private noncomputable def sample (diagonal : Bool) (T : Op) (n : ℕ) : ℝ :=
  let x := T (basis (n + 1))
  x 0 + if diagonal then x (n + 1) else 0

private lemma sample_bound (b : Bool) (T : Op) (n : ℕ) : ‖sample b T n‖ ≤ ‖T‖ := by
  let x := T (basis (n + 1))
  have hx : ‖x‖ ≤ ‖T‖ := by
    simpa [x, basis_norm] using T.le_opNorm (basis (n + 1))
  cases b
  · simpa [sample, x] using (lp.norm_apply_le_norm (by simp : (1 : ENNReal) ≠ 0) x 0).trans hx
  · exact (norm_add_le (x 0) (x (n + 1))).trans ((norm_two x n).trans hx)

private lemma limit_exists (b : Bool) (T : Op) :
    ∃ a : ℝ, Tendsto (sample b T) (u : Filter ℕ) (𝓝 a) := by
  have hmem : Icc (-‖T‖) ‖T‖ ∈ u.map (sample b T) := by
    rw [Ultrafilter.mem_map]
    apply Filter.Eventually.of_forall
    intro n
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using sample_bound b T n)
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map (sample b T)) hmem
  exact ⟨a, ha⟩

private noncomputable def sampledLimit (b : Bool) (T : Op) : ℝ :=
  Classical.choose (limit_exists b T)

private lemma tendsto_sample (b : Bool) (T : Op) :
    Tendsto (sample b T) (u : Filter ℕ) (𝓝 (sampledLimit b T)) :=
  Classical.choose_spec (limit_exists b T)

private noncomputable def extension (b : Bool) : StrongDual ℝ Op :=
  LinearMap.mkContinuous
    { toFun := sampledLimit b
      map_add' T S := by
        apply tendsto_nhds_unique (tendsto_sample b (T + S))
        convert (tendsto_sample b T).add (tendsto_sample b S) using 1
        funext n
        cases b <;> simp [sample, lp.coeFn_add, add_add_add_comm]
      map_smul' c T := by
        change sampledLimit b (c • T) = c * sampledLimit b T
        apply tendsto_nhds_unique (tendsto_sample b (c • T))
        convert (tendsto_sample b T).const_mul c using 1
        funext n
        cases b <;> simp [sample, lp.coeFn_smul, smul_eq_mul, mul_add] }
    1 (fun T => by
      simpa using le_of_tendsto' ((tendsto_sample b T).norm) (sample_bound b T))

private lemma extension_bound (b : Bool) (T : Op) : ‖extension b T‖ ≤ ‖T‖ :=
  le_of_tendsto' ((tendsto_sample b T).norm) (sample_bound b T)

private lemma diagonal_vanishes (T : compactOpsEll1) :
    Tendsto (fun n : ℕ => (T.val (basis (n + 1))) (n + 1)) (u : Filter ℕ) (𝓝 0) := by
  let f := fun n : ℕ => T.val (basis (n + 1))
  have hT : IsCompactOperator T.val := T.property
  have hc := hT.isCompact_closure_image_closedBall 1
  have hf : closure (T.val '' Metric.closedBall 0 1) ∈ u.map f := by
    rw [Ultrafilter.mem_map]
    apply Filter.Eventually.of_forall
    intro n
    apply subset_closure
    exact ⟨basis (n + 1), by simp [Metric.mem_closedBall, dist_zero_right, basis_norm], rfl⟩
  obtain ⟨x, _, hx⟩ := hc.ultrafilter_le_nhds' (u.map f) hf
  have hx' : Tendsto f (u : Filter ℕ) (𝓝 x) := hx
  have htail : Tendsto (fun n : ℕ => ‖x (n + 1)‖) (u : Filter ℕ) (𝓝 0) :=
    ((norm_sum x).summable.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).mono_left u_le
  have hdist : Tendsto (fun n => ‖f n - x‖) (u : Filter ℕ) (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => x) (u : Filter ℕ) (𝓝 x) := tendsto_const_nhds
    simpa using (hx'.sub hconst).norm
  exact squeeze_zero_norm (fun n => by
    calc
      ‖f n (n + 1)‖ = ‖(f n - x) (n + 1) + x (n + 1)‖ := by simp
      _ ≤ ‖f n - x‖ + ‖x (n + 1)‖ :=
        (norm_add_le _ _).trans
          (add_le_add (lp.norm_apply_le_norm (by simp : (1 : ENNReal) ≠ 0) _ _) le_rfl))
    (by simpa using hdist.add htail)

private lemma agree_on_compact (T : compactOpsEll1) :
    extension true T.val = extension false T.val := by
  change sampledLimit true T.val = sampledLimit false T.val
  apply tendsto_nhds_unique (tendsto_sample true T.val)
  have heq : sample true T.val =
      (fun n => sample false T.val n + (T.val (basis (n + 1))) (n + 1)) := by
    funext n
    simp [sample]
  rw [heq]
  simpa only [add_zero] using (tendsto_sample false T.val).add (diagonal_vanishes T)

private noncomputable def putFirst : ℝ →L[ℝ] ell1 :=
  lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 1 0

private noncomputable def sumOp : ell1 →L[ℝ] ℝ := lp.tsumCLM (α := ℕ) (𝕜 := ℝ) (E := ℝ)

private noncomputable def rankOne : Op := putFirst.comp sumOp

private lemma rankOne_basis (j : ℕ) : rankOne (basis j) = basis 0 := by
  have hsum : (∑' (i : ℕ), basis j i) = 1 := by
    rw [tsum_eq_single j]
    · simp [basis, lp.single_apply_self]
    · intro i hi
      exact lp.single_apply_ne 1 j 1 hi
  change putFirst (sumOp (basis j)) = basis 0
  rw [show sumOp (basis j) = 1 by exact hsum]
  rfl

private lemma rankOne_norm : ‖rankOne‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)) ?_
  · simpa [rankOne, putFirst, sumOp, lp.norm_single (show 0 < (1 : ENNReal) by simp)]
      using lp.norm_tsum_le x
  · simpa [rankOne_basis, basis_norm] using rankOne.le_opNorm (basis 0)

private noncomputable def compactRankOne : compactOpsEll1 :=
  ⟨rankOne, (isCompactOperator_of_locallyCompactSpace_dom sumOp).clm_comp putFirst⟩

private lemma extension_rankOne (b : Bool) : extension b rankOne = 1 := by
  apply tendsto_nhds_unique (tendsto_sample b rankOne)
  have h : sample b rankOne = fun _ => (1 : ℝ) := by
    funext n
    simp only [sample, rankOne_basis]
    cases b <;> simp [basis, lp.single_apply_self, lp.single_apply_ne]
  rw [h]
  exact tendsto_const_nhds

private lemma extension_norm (b : Bool) : ‖extension b‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_) ?_
  · intro T
    simpa using extension_bound b T
  · simpa [extension_rankOne, rankOne_norm] using (extension b).le_opNorm rankOne

private lemma extension_id (b : Bool) :
    extension b (ContinuousLinearMap.id ℝ ell1) = if b then 1 else 0 := by
  apply tendsto_nhds_unique (tendsto_sample b (ContinuousLinearMap.id ℝ ell1))
  have h : sample b (ContinuousLinearMap.id ℝ ell1) = fun _ => if b then 1 else 0 := by
    funext n
    cases b <;> simp [sample, basis, lp.single_apply_self, lp.single_apply_ne]
  rw [h]
  exact tendsto_const_nhds

private lemma restriction_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Submodule ℝ E) (f : StrongDual ℝ E) (hf : ‖f‖ = 1)
    (y : Y) (hy : ‖y‖ = 1) (hfy : f (y : E) = 1) :
    ‖f.comp Y.subtypeL‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => ?_)) ?_
  · simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      Submodule.coe_norm, hf] using f.le_opNorm (z : E)
  · simpa [hy, hfy] using (f.comp Y.subtypeL).le_opNorm y

private lemma nonunique {Y : Submodule ℝ Op} (y : Y) (hy : (y : Op) = rankOne)
    (hagree : ∀ T : Y, extension true T.val = extension false T.val) :
    ¬ IsWeakHahnBanachSmooth Y := by
  let common : StrongDual ℝ Y := (extension false).comp Y.subtypeL
  have hcommon : common y = 1 := by
    change extension false (y : Op) = 1
    rw [hy, extension_rankOne]
  have hpoint : ‖y‖ = 1 := by
    change ‖(y : Op)‖ = 1
    rw [hy, rankOne_norm]
  have hnorm := restriction_norm Y (extension false) (extension_norm false) y hpoint hcommon
  intro h
  obtain ⟨unique, _, hunique⟩ := h common ⟨y, hpoint, by simp [hcommon, common, hnorm]⟩
  have hfalse : extension false = unique := hunique _ ⟨fun _ => rfl, by simpa [common, extension_norm] using hnorm.symm⟩
  have htrue : extension true = unique := hunique _ ⟨hagree, by simpa [common, extension_norm] using hnorm.symm⟩
  have heq := congrArg (fun f : StrongDual ℝ Op => f (ContinuousLinearMap.id ℝ ell1))
    (htrue.trans hfalse.symm)
  simp [extension_id] at heq

theorem counterexample : ¬ IsWeakHahnBanachSmooth compactOpsEll1 :=
  nonunique compactRankOne rfl agree_on_compact

end OMA.HahnBanachCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401716.main) :=
  OMA.HahnBanachCounterexample.counterexample
