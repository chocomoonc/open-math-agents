import OMAStatements.S_mo_237504

/-
Crux (matrix_isometric). In every universe u, let H = ℓ²(ULift (Fin 2), ℂ)
and let N send the second coordinate vector to the first and annihilate the
first. Let L = ℓ²(ℕ, H), and let R act in summand j as (1 − 1/(j+1)) N.
For every n : ℕ and every a b : Matrix (Fin n) (Fin n) ℂ,
‖blockOperator L (fun i j => a i j • 1 + b i j • R)‖ =
‖blockOperator H (fun i j => a i j • 1 + b i j • N)‖.
-/

open OMA.S_mo_237504
open scoped InnerProductSpace ENNReal
open Filter Topology

universe u

noncomputable section

private abbrev TestPair (H : HilbertSpace) :=
  {p : (ℕ → H) × (ℕ → H) //
    Summable (fun k => ‖p.1 k‖ ^ 2) ∧ Summable (fun k => ‖p.2 k‖ ^ 2)}

private def observe (H : HilbertSpace) (T : Operators H) (p : TestPair H) : ℂ :=
  ∑' k, ⟪p.val.1 k, T (p.val.2 k)⟫_ℂ

private theorem norm_inner_op_le {H : HilbertSpace} (T : Operators H) (x y : H)
    (M : ℝ) (hT : ‖T‖ ≤ M) :
    ‖⟪x, T y⟫_ℂ‖ ≤ M * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hM : 0 ≤ M := (norm_nonneg T).trans hT
  calc
    ‖⟪x, T y⟫_ℂ‖ ≤ ‖x‖ * ‖T y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (M * ‖y‖) := mul_le_mul_of_nonneg_left (T.le_of_opNorm_le hT y) (norm_nonneg _)
    _ = M * (‖x‖ * ‖y‖) := by ring
    _ ≤ M * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hM
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

private theorem ultraweak_limit {H : HilbertSpace} {ι : Type*} {l : Filter ι}
    {T : ι → Operators H} {V : Operators H} {M : ℝ}
    (hT : ∀ᶠ i in l, ‖T i‖ ≤ M)
    (h : ∀ x y : H, Tendsto (fun i => ⟪x, T i y⟫_ℂ) l (𝓝 ⟪x, V y⟫_ℂ)) :
    Tendsto T l (@nhds _ (ultraweak H) V) := by
  change Tendsto T l (@nhds _ (TopologicalSpace.induced (observe H) _) V)
  rw [nhds_induced, tendsto_comap_iff]
  apply tendsto_pi_nhds.mpr
  intro p
  exact tendsto_tsum_of_dominated_convergence
    ((p.property.1.add p.property.2).mul_left M)
    (fun k => h _ _) (hT.mono fun i hi k => norm_inner_op_le _ _ _ _ hi)

private theorem norm_to_ultraweak (H : HilbertSpace) :
    @Continuous (Operators H) (Operators H) inferInstance (ultraweak H) id := by
  refine (@continuous_iff_continuousAt _ _ inferInstance (ultraweak H) id).mpr ?_
  intro V
  apply ultraweak_limit (M := ‖V‖ + 1)
  · exact (continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖V‖))).mono
      (fun _ h => le_of_lt h)
  · intro x y
    have hy : Continuous (fun T : Operators H => T y) :=
      (ContinuousLinearMap.apply ℂ H y).continuous
    exact (Continuous.inner (𝕜 := ℂ) (continuous_const (y := x)) hy).continuousAt

private def onePair (H : HilbertSpace) (x y : H) : TestPair H :=
  ⟨(fun k => if k = 0 then x else 0, fun k => if k = 0 then y else 0), by
    constructor <;> apply summable_of_ne_finset_zero (s := {0}) <;>
      intro j hj <;> have hj' : j ≠ 0 := by simpa using hj
    · change ‖(if j = 0 then x else 0)‖ ^ 2 = 0
      simp [hj']
    · change ‖(if j = 0 then y else 0)‖ ^ 2 = 0
      simp [hj']⟩

private theorem observe_onePair (H : HilbertSpace) (T : Operators H) (x y : H) :
    observe H T (onePair H x y) = ⟪x, T y⟫_ℂ := by
  rw [observe, tsum_eq_single 0]
  · simp [onePair]
  · intro b hb
    simp [onePair, hb]

private theorem uw_inner_continuous (H : HilbertSpace) (x y : H) :
    @Continuous (Operators H) ℂ (ultraweak H) inferInstance
      (fun T => ⟪x, T y⟫_ℂ) := by
  letI : TopologicalSpace (Operators H) := ultraweak H
  have hc : Continuous (observe H) := @continuous_induced_dom _ _ (observe H) _
  simpa only [Function.comp_def, observe_onePair] using
    (continuous_apply (onePair H x y)).comp hc

private theorem block_apply (H : HilbertSpace) {n : ℕ}
    (X : Matrix (Fin n) (Fin n) (Operators H)) (x : PiLp 2 (fun _ : Fin n => H))
    (i : Fin n) :
    (blockOperator H X x).ofLp i = ∑ j : Fin n, X i j (x.ofLp j) := by
  simp [blockOperator, ContinuousLinearMap.sum_apply]

private theorem embed_ne_zero {H K : HilbertSpace} {A : Subalgebra ℂ (Operators H)}
    (C : WStarCover A K) {a : A} (ha : (a : Operators H) ≠ 0) :
    C.embed a ≠ 0 := by
  intro h
  have hnorm := C.completelyIsometric 1 (fun _ _ => a)
  have hzero : blockOperator K (fun (_ _ : Fin 1) => (C.embed a).val) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply PiLp.ext
    intro i
    rw [block_apply K (fun _ _ => (C.embed a).val) x i]
    simp [h]
  rw [hzero, norm_zero, eq_comm, norm_eq_zero] at hnorm
  apply ha
  ext x
  have eqv := congrArg (fun T : PiLp 2 (fun _ : Fin 1 => H) →L[ℂ] PiLp 2 (fun _ : Fin 1 => H) =>
    (T (WithLp.toLp 2 (fun _ : Fin 1 => x))).ofLp 0) hnorm
  rw [block_apply H (fun _ _ => a.val) (WithLp.toLp 2 (fun _ : Fin 1 => x)) 0] at eqv
  simpa [Fin.sum_univ_one] using eqv


private abbrev bundle (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] : HilbertSpace.{u} :=
  ⟨V, inferInstance, inferInstance, inferInstance⟩

private theorem lp_summable_sq {ι V : Type*} [NormedAddCommGroup V]
    (x : lp (fun _ : ι => V) 2) : Summable (fun j => ‖x j‖ ^ 2) := by
  have h := (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa [Real.rpow_two] using h

private theorem lp_norm_sq {ι V : Type*} [NormedAddCommGroup V]
    (x : lp (fun _ : ι => V) 2) : ‖x‖ ^ 2 = ∑' j, ‖x j‖ ^ 2 := by
  simpa [Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

private def diagVector {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : ι → V →L[ℂ] V) (M : ℝ) (bound : ∀ j, ‖T j‖ ≤ M)
    (x : lp (fun _ : ι => V) 2) : lp (fun _ : ι => V) 2 := by
  refine ⟨fun j => T j (x j), memℓp_gen ?_⟩
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ ((lp_summable_sq x).mul_left (M ^ 2))
  intro j
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((T j).le_of_opNorm_le (bound j) (x j)) 2

private def diag {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : ι → V →L[ℂ] V) (M : ℝ) (hM : 0 ≤ M) (bound : ∀ j, ‖T j‖ ≤ M) :
    lp (fun _ : ι => V) 2 →L[ℂ] lp (fun _ : ι => V) 2 :=
  LinearMap.mkContinuous
    { toFun := diagVector T M bound
      map_add' := fun x y => by
        apply lp.ext
        funext j
        exact (T j).map_add _ _
      map_smul' := fun c x => by
        apply lp.ext
        funext j
        exact (T j).map_smul _ _ }
    M (fun x => by
      change ‖diagVector T M bound x‖ ≤ M * ‖x‖
      have hnorm : ‖(M : ℂ)‖ = M := by simp [Real.norm_eq_abs, abs_of_nonneg hM]
      calc
        _ ≤ ‖(M : ℂ) • x‖ := by
          apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          intro j
          change ‖T j (x j)‖ ≤ ‖(M : ℂ) • x j‖
          rw [norm_smul, hnorm]
          exact (T j).le_of_opNorm_le (bound j) (x j)
        _ = _ := by rw [norm_smul, hnorm])


private theorem diag_apply {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : ι → V →L[ℂ] V) (M : ℝ) (hM : 0 ≤ M) (bound : ∀ j, ‖T j‖ ≤ M)
    (x : lp (fun _ : ι => V) 2) (j : ι) :
    diag T M hM bound x j = T j (x j) := rfl

private theorem diag_norm_le {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (T : ι → V →L[ℂ] V) (M : ℝ) (hM : 0 ≤ M) (bound : ∀ j, ‖T j‖ ≤ M) :
    ‖diag T M hM bound‖ ≤ M := by
  unfold diag
  exact LinearMap.mkContinuous_norm_le _ hM _

private theorem diag_star_apply {ι V : Type*} [DecidableEq ι] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V]
    (T : ι → V →L[ℂ] V) (M : ℝ) (hM : 0 ≤ M) (bound : ∀ j, ‖T j‖ ≤ M)
    (x : lp (fun _ : ι => V) 2) (j : ι) :
    (star (diag T M hM bound)) x j = (star (T j)) (x j) := by
  apply ext_inner_left ℂ
  intro z
  rw [← lp.inner_single_left j z (star (diag T M hM bound) x),
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hsingle : diag T M hM bound (lp.single 2 j z) = lp.single 2 j (T j z) := by
    apply lp.ext
    funext k
    rw [diag_apply]
    by_cases h : j = k
    · subst k; simp
    · rw [lp.single_apply_ne _ _ _ (Ne.symm h), lp.single_apply_ne _ _ _ (Ne.symm h), map_zero]
  rw [hsingle, lp.inner_single_left, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]



private abbrev Two := ULift.{u} (Fin 2)

private abbrev baseH : HilbertSpace.{u} :=
  bundle (lp (fun _ : Two.{u} => ℂ) 2)

private abbrev sumH : HilbertSpace.{u} :=
  bundle (lp (fun _ : ℕ => baseH.{u}) 2)

private def first : Two.{u} := ⟨0⟩
private def second : Two.{u} := ⟨1⟩

private theorem first_ne_second : first.{u} ≠ second.{u} := by
  intro h
  have h' := congrArg ULift.down h
  exact (by decide : (0 : Fin 2) ≠ 1) h'

private def unitVec (i : Two.{u}) : baseH.{u} := lp.single 2 i 1

private theorem unit_norm (i : Two.{u}) : ‖unitVec i‖ = 1 := by
  change ‖lp.single (E := fun _ : Two.{u} => ℂ) 2 i 1‖ = 1
  rw [lp.norm_single (by norm_num : 0 < (2 : ℝ≥0∞)), norm_one]

private theorem unit_inner (i : Two.{u}) (x : baseH.{u}) :
    ⟪unitVec i, x⟫_ℂ = x i := by
  change ⟪lp.single 2 i (1 : ℂ), x⟫_ℂ = x i
  rw [lp.inner_single_left]
  simp [RCLike.inner_apply]

private theorem unit_inner_self (i : Two.{u}) : ⟪unitVec i, unitVec i⟫_ℂ = 1 := by
  rw [unit_inner]
  exact lp.single_apply_self _ _ _

private theorem unit_inner_off {i j : Two.{u}} (h : j ≠ i) :
    ⟪unitVec i, unitVec j⟫_ℂ = 0 := by
  rw [unit_inner]
  exact lp.single_apply_ne _ _ _ (Ne.symm h)

private def generator : Operators baseH.{u} :=
  InnerProductSpace.rankOne ℂ (unitVec first) (unitVec second)

private theorem generator_norm : ‖generator.{u}‖ = 1 := by
  rw [generator, InnerProductSpace.norm_rankOne, unit_norm, unit_norm, one_mul]

private theorem generator_sq : generator.{u} * generator.{u} = 0 := by
  rw [generator, ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
    unit_inner_off first_ne_second, zero_smul]

private theorem generator_gram :
    IsIdempotentElem (star generator.{u} * generator.{u}) := by
  rw [generator, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne,
    ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne, unit_inner_self,
    one_smul]
  exact InnerProductSpace.isIdempotentElem_rankOne_self (unit_norm second)

private def weight (j : ℕ) : ℝ := 1 - 1 / ((j : ℝ) + 1)

private theorem weight_nonneg (j : ℕ) : 0 ≤ weight j := by
  have h : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  unfold weight
  exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))

private theorem weight_lt_one (j : ℕ) : weight j < 1 := by
  unfold weight
  exact sub_lt_self _ (by positivity)

private theorem weight_limit : Tendsto weight atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at h
  unfold weight
  exact h

private def weightedBlock (j : ℕ) : Operators baseH.{u} :=
  (weight j : ℂ) • generator

private theorem weightedBlock_norm_lt (j : ℕ) : ‖weightedBlock.{u} j‖ < 1 := by
  rw [weightedBlock, norm_smul, generator_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg j)]
  exact weight_lt_one j

private def weighted : Operators sumH.{u} :=
  diag weightedBlock 1 zero_le_one (fun j => (weightedBlock_norm_lt j).le)

private theorem weighted_apply (x : sumH.{u}) (j : ℕ) :
    weighted x j = weightedBlock j (x j) := rfl

private theorem weighted_star_apply (x : sumH.{u}) (j : ℕ) :
    (star weighted) x j = (star (weightedBlock j)) (x j) :=
  diag_star_apply weightedBlock 1 zero_le_one (fun j => (weightedBlock_norm_lt j).le) x j

private theorem weighted_sq : weighted.{u} * weighted.{u} = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  change (weighted * weighted) x j = 0
  rw [ContinuousLinearMap.mul_apply, weighted_apply, weighted_apply, ← ContinuousLinearMap.mul_apply]
  have h : weightedBlock.{u} j * weightedBlock.{u} j = 0 := by
    unfold weightedBlock
    rw [smul_mul_assoc, mul_smul_comm, generator_sq, smul_zero, smul_zero]
  rw [h, ContinuousLinearMap.zero_apply]

private theorem weighted_gram_coord (k : ℕ) (x : sumH.{u}) (j : ℕ) :
    ((star weighted * weighted) ^ k) x j =
      ((star (weightedBlock j) * weightedBlock j) ^ k) (x j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', ContinuousLinearMap.mul_apply]
    rw [weighted_star_apply, weighted_apply, ih]

private theorem gram_norm_lt {H : HilbertSpace} {T : Operators H} (h : ‖T‖ < 1) :
    ‖star T * T‖ < 1 := by
  apply (norm_mul_le _ _).trans_lt
  rw [norm_star]
  nlinarith [norm_nonneg T]

private theorem op_pow_le_one {H : HilbertSpace} {T : Operators H} (h : ‖T‖ ≤ 1)
    (k : ℕ) : ‖T ^ k‖ ≤ 1 := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ]
    calc
      _ ≤ ‖T ^ k‖ * ‖T‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul ih h (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _

private theorem weighted_gram_limit :
    Tendsto (fun k : ℕ => (star weighted.{u} * weighted.{u}) ^ k) atTop
      (@nhds _ (ultraweak sumH.{u}) 0) := by
  have hnorm : ‖weighted.{u}‖ ≤ 1 :=
    diag_norm_le weightedBlock 1 zero_le_one (fun j => (weightedBlock_norm_lt j).le)
  have hgram : ‖star weighted.{u} * weighted.{u}‖ ≤ 1 := by
    apply (norm_mul_le _ _).trans
    rw [norm_star]
    nlinarith [norm_nonneg weighted.{u}]
  apply ultraweak_limit (M := 1)
  · exact Eventually.of_forall (op_pow_le_one hgram)
  · intro x y
    rw [ContinuousLinearMap.zero_apply, inner_zero_right]
    change Tendsto (fun k : ℕ => ∑' j, ⟪x j, ((star weighted * weighted) ^ k) y j⟫_ℂ)
      atTop (𝓝 0)
    have hsum := lp.summable_mul
      (show (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal by
        rw [Real.holderConjugate_iff]; norm_num) x y
    have hcoord (j : ℕ) :
        Tendsto (fun k : ℕ => ⟪x j, ((star weighted * weighted) ^ k) y j⟫_ℂ)
          atTop (𝓝 0) := by
      have hinner : Continuous (fun T : Operators baseH.{u} => ⟪x j, T (y j)⟫_ℂ) :=
        Continuous.inner (𝕜 := ℂ) continuous_const
          (ContinuousLinearMap.apply ℂ baseH (y j)).continuous
      have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (gram_norm_lt (weightedBlock_norm_lt.{u} j))
      have heq (k : ℕ) := weighted_gram_coord k y j
      have h := ((hinner.tendsto (0 : Operators baseH.{u})).comp hpow)
      rw [ContinuousLinearMap.zero_apply, inner_zero_right] at h
      exact h.congr (fun k => congrArg (fun z => ⟪x j, z⟫_ℂ) (heq k).symm)
    have hdom (k j : ℕ) :
        ‖⟪x j, ((star weighted * weighted) ^ k) y j⟫_ℂ‖ ≤ ‖x j‖ * ‖y j‖ := by
      rw [weighted_gram_coord]
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have hunit := op_pow_le_one (gram_norm_lt (weightedBlock_norm_lt.{u} j)).le k
      simpa using ContinuousLinearMap.le_of_opNorm_le _ hunit (y j)
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (g := fun _ => (0 : ℂ)) hsum hcoord (Eventually.of_forall hdom)


private def flipBlock (i : Two.{u}) : ℂ →L[ℂ] ℂ :=
  (if i = second then -1 else 1 : ℂ) • 1

private theorem flipBlock_norm_le (i : Two.{u}) : ‖flipBlock i‖ ≤ 1 := by
  by_cases h : i = second <;> simp [flipBlock, h]

private def signFlip : Operators baseH.{u} := diag flipBlock 1 zero_le_one flipBlock_norm_le

private theorem signFlip_apply (x : baseH.{u}) (i : Two.{u}) :
    signFlip x i = (if i = second then -x i else x i) := by
  change flipBlock i (x i) = _
  by_cases h : i = second <;> simp [flipBlock, h]

private theorem signFlip_norm : ‖signFlip.{u}‖ ≤ 1 :=
  diag_norm_le flipBlock 1 zero_le_one flipBlock_norm_le

private theorem signFlip_flip (x : baseH.{u}) : signFlip (signFlip x) = x := by
  apply lp.ext
  funext i
  change signFlip (signFlip x) i = x i
  rw [signFlip_apply (signFlip x) i, signFlip_apply x i]
  split <;> simp

private theorem signFlip_generator_flip (x : baseH.{u}) :
    signFlip (generator (signFlip x)) = -generator x := by
  have h : signFlip (unitVec first : baseH.{u}) = unitVec first := by
    apply lp.ext
    funext i
    change signFlip (unitVec first) i = unitVec first i
    rw [signFlip_apply]
    by_cases hi : i = second
    · subst i
      have hz : unitVec (first : Two.{u}) second = 0 :=
        lp.single_apply_ne _ _ _ (Ne.symm first_ne_second)
      rw [if_pos rfl, hz, neg_zero]
    · simp [hi]
  rw [generator, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, map_smul, h,
    unit_inner, unit_inner, signFlip_apply x second, if_pos rfl, neg_smul]

private def applyFlip {n : ℕ} (x : PiLp 2 (fun _ : Fin n => baseH.{u})) :
    PiLp 2 (fun _ : Fin n => baseH.{u}) :=
  WithLp.toLp 2 (fun i => signFlip (x.ofLp i))

private theorem applyFlip_norm {n : ℕ} (x : PiLp 2 (fun _ : Fin n => baseH.{u})) :
    ‖applyFlip x‖ ≤ ‖x‖ := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i hi
  exact pow_le_pow_left₀ (norm_nonneg _)
    (show ‖signFlip (x.ofLp i)‖ ≤ ‖x.ofLp i‖ by
      simpa only [one_mul] using ContinuousLinearMap.le_of_opNorm_le signFlip signFlip_norm (x.ofLp i)) 2

private def matrixAt {n : ℕ} (a b : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    Matrix (Fin n) (Fin n) (Operators baseH.{u}) :=
  fun i j => a i j • 1 + (t * b i j) • generator

private theorem matrixAt_affine {n : ℕ} (a b : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    blockOperator baseH.{u} (matrixAt a b t) =
      blockOperator baseH (fun i j => a i j • 1) +
        t • blockOperator baseH (fun i j => b i j • generator) := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  rw [block_apply baseH (matrixAt a b t) x i]
  change _ = (blockOperator baseH (fun i j => a i j • 1) x).ofLp i +
    t • (blockOperator baseH (fun i j => b i j • generator) x).ofLp i
  rw [block_apply baseH (fun i j => a i j • 1) x i,
    block_apply baseH (fun i j => b i j • generator) x i]
  simp [matrixAt, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

private theorem applyFlip_block {n : ℕ} (a b : Matrix (Fin n) (Fin n) ℂ)
    (x : PiLp 2 (fun _ : Fin n => baseH.{u})) :
    blockOperator baseH (matrixAt a b (-1)) x =
      applyFlip (blockOperator baseH (matrixAt a b 1) (applyFlip x)) := by
  apply PiLp.ext
  intro i
  rw [block_apply baseH (matrixAt a b (-1)) x i]
  change _ = signFlip ((blockOperator baseH (matrixAt a b 1) (applyFlip x)).ofLp i)
  rw [block_apply baseH (matrixAt a b 1) (applyFlip x) i, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change (matrixAt a b (-1) i j) (x.ofLp j) =
    signFlip ((matrixAt a b 1 i j) (signFlip (x.ofLp j)))
  simp only [matrixAt, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, one_mul, neg_one_mul]
  rw [signFlip.map_add, signFlip.map_smul, signFlip.map_smul, signFlip_flip, signFlip_generator_flip,
    neg_smul, smul_neg]

private theorem matrixAt_neg_le {n : ℕ} (a b : Matrix (Fin n) (Fin n) ℂ) :
    ‖blockOperator baseH.{u} (matrixAt a b (-1))‖ ≤
      ‖blockOperator baseH.{u} (matrixAt a b 1)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [applyFlip_block]
  exact (applyFlip_norm _).trans (((blockOperator baseH (matrixAt a b 1)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (applyFlip_norm _) (norm_nonneg _)))

private theorem smul_affine_combo {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B : V) (α β t : ℂ) (hs : α + β = 1) (hd : α - β = t) :
    A + t • B = α • (A + (1 : ℂ) • B) + β • (A + (-1 : ℂ) • B) := by
  simp only [smul_add, smul_smul, mul_one, mul_neg]
  rw [add_add_add_comm, ← add_smul α β A, ← add_smul α (-β) B, hs, one_smul,
    ← sub_eq_add_neg, hd]

private theorem matrixAt_bound {n : ℕ} (a b : Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ‖blockOperator baseH.{u} (matrixAt a b (t : ℂ))‖ ≤
      ‖blockOperator baseH.{u} (matrixAt a b 1)‖ := by
  let α : ℝ := (1 + t) / 2
  let β : ℝ := (1 - t) / 2
  have hα : 0 ≤ α := by dsimp [α]; linarith
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  have hs : α + β = 1 := by dsimp [α, β]; ring
  have heq : blockOperator baseH.{u} (matrixAt a b (t : ℂ)) =
      (α : ℂ) • blockOperator baseH.{u} (matrixAt a b 1) +
        (β : ℂ) • blockOperator baseH.{u} (matrixAt a b (-1)) := by
    simp only [matrixAt_affine]
    have hsum : (α : ℂ) + (β : ℂ) = 1 := by exact_mod_cast hs
    have hdiff : (α : ℂ) - (β : ℂ) = (t : ℂ) := by
      exact_mod_cast (show α - β = t by dsimp [α, β]; ring)
    exact smul_affine_combo _ _ _ _ _ hsum hdiff
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul]
  have hα' : ‖(α : ℂ)‖ = α := by simp [Real.norm_eq_abs, abs_of_nonneg hα]
  have hβ' : ‖(β : ℂ)‖ = β := by simp [Real.norm_eq_abs, abs_of_nonneg hβ]
  rw [hα', hβ']
  calc
    _ ≤ α * ‖blockOperator baseH.{u} (matrixAt a b 1)‖ +
        β * ‖blockOperator baseH.{u} (matrixAt a b 1)‖ :=
      add_le_add_right (mul_le_mul_of_nonneg_left (matrixAt_neg_le.{u} a b) hβ) _
    _ = _ := by rw [← add_mul, hs, one_mul]

private def coord {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    (x : PiLp 2 (fun _ : Fin n => lp (fun _ : ℕ => V) 2)) (k : ℕ) :
    PiLp 2 (fun _ : Fin n => V) :=
  WithLp.toLp 2 (fun i => x.ofLp i k)

private theorem coord_norm_sq {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    (x : PiLp 2 (fun _ : Fin n => lp (fun _ : ℕ => V) 2)) :
    ‖x‖ ^ 2 = ∑' k, ‖coord x k‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [lp_norm_sq]
  rw [← Summable.tsum_finsetSum (fun i _ => lp_summable_sq (x.ofLp i))]
  apply tsum_congr
  intro k
  exact (PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => V) (coord x k)).symm

private theorem coord_norm_le {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    (x : PiLp 2 (fun _ : Fin n => lp (fun _ : ℕ => V) 2)) (k : ℕ) :
    ‖coord x k‖ ≤ ‖x‖ := by
  apply le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_le_sum
  intro i hi
  exact pow_le_pow_left₀ (norm_nonneg _) (lp.norm_apply_le_norm (by norm_num) (x.ofLp i) k) 2

private def injectCoord {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    (x : PiLp 2 (fun _ : Fin n => V)) (k : ℕ) :
    PiLp 2 (fun _ : Fin n => lp (fun _ : ℕ => V) 2) :=
  WithLp.toLp 2 (fun i => lp.single 2 k (x.ofLp i))

private theorem coord_injectCoord {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    (x : PiLp 2 (fun _ : Fin n => V)) (k : ℕ) : coord (injectCoord x k) k = x := by
  apply PiLp.ext
  intro i
  exact lp.single_apply_self (E := fun _ : ℕ => V) 2 k (x.ofLp i)

private theorem injectCoord_norm {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    (x : PiLp 2 (fun _ : Fin n => V)) (k : ℕ) : ‖injectCoord x k‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i hi
  change ‖lp.single (E := fun _ : ℕ => V) 2 k (x.ofLp i)‖ ^ 2 = ‖x.ofLp i‖ ^ 2
  rw [lp.norm_single (by norm_num)]

private def sumMatrix {n : ℕ} (a b : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) (Operators sumH.{u}) :=
  fun i j => a i j • 1 + b i j • weighted

private theorem coord_block {n : ℕ} (a b : Matrix (Fin n) (Fin n) ℂ)
    (x : PiLp 2 (fun _ : Fin n => sumH.{u})) (k : ℕ) :
    coord (blockOperator sumH (sumMatrix a b) x) k =
      blockOperator baseH (matrixAt a b (weight k)) (coord x k) := by
  apply PiLp.ext
  intro i
  change (blockOperator sumH (sumMatrix a b) x).ofLp i k = _
  rw [block_apply sumH (sumMatrix a b) x i,
    block_apply baseH (matrixAt a b (weight k)) (coord x k) i]
  have hsum (f : Fin n → sumH.{u}) : (∑ j, f j) k = ∑ j, f j k := by
    rw [lp.coeFn_sum, Finset.sum_apply]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro j hj
  change a i j • x.ofLp j k + b i j • ((weight k : ℂ) • generator (x.ofLp j k)) =
    a i j • x.ofLp j k + ((weight k : ℂ) * b i j) • generator (x.ofLp j k)
  rw [smul_smul, mul_comm (b i j)]

private theorem coord_norm_summable {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    (x : PiLp 2 (fun _ : Fin n => lp (fun _ : ℕ => V) 2)) :
    Summable (fun k => ‖coord x k‖ ^ 2) := by
  simp_rw [PiLp.norm_sq_eq_of_L2]
  have h : ∀ i : Fin n, Summable (fun k => ‖x.ofLp i k‖ ^ 2) :=
    fun i => lp_summable_sq (x.ofLp i)
  exact summable_sum (s := Finset.univ) (fun i _ => h i)

private theorem matrix_isometric {n : ℕ} (a b : Matrix (Fin n) (Fin n) ℂ) :
    ‖blockOperator sumH.{u} (sumMatrix a b)‖ =
      ‖blockOperator baseH.{u} (matrixAt a b 1)‖ := by
  let B := blockOperator sumH.{u} (sumMatrix a b)
  let A := blockOperator baseH.{u} (matrixAt a b 1)
  change ‖B‖ = ‖A‖
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
    intro x
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [mul_pow, coord_norm_sq (B x), coord_norm_sq x, ← tsum_mul_left]
    refine (coord_norm_summable (B x)).tsum_le_tsum ?_ ((coord_norm_summable x).mul_left (‖A‖ ^ 2))
    intro k
    change ‖coord (blockOperator sumH (sumMatrix a b) x) k‖ ^ 2 ≤ _
    rw [coord_block, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_of_opNorm_le _
      (matrixAt_bound a b (weight k) (weight_nonneg k) (weight_lt_one k).le) _) 2
  · have hc : Continuous (fun t : ℂ => ‖blockOperator baseH.{u} (matrixAt a b t)‖) := by
      simp_rw [matrixAt_affine]
      exact (continuous_const.add (continuous_id.smul continuous_const)).norm
    have hl : Tendsto (fun k => ‖blockOperator baseH.{u} (matrixAt a b (weight k))‖)
        atTop (𝓝 ‖A‖) := by
      change Tendsto ((fun t : ℂ => ‖blockOperator baseH.{u} (matrixAt a b t)‖) ∘
        Complex.ofReal ∘ weight) atTop (𝓝 ‖A‖)
      have hw := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp weight_limit
      rw [Complex.ofReal_one] at hw
      exact (hc.tendsto (1 : ℂ)).comp hw
    apply le_of_tendsto hl
    refine Eventually.of_forall fun k => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) ?_
    intro x
    have h := coord_block a b (injectCoord x k) k
    rw [coord_injectCoord] at h
    rw [← h]
    exact (coord_norm_le _ k).trans (by
      simpa only [injectCoord_norm] using B.le_opNorm (injectCoord x k))


private def dualMap {H : HilbertSpace} (N : Operators H) (hN : N * N = 0) :
    TrivSqZeroExt ℂ ℂ →ₐ[ℂ] Operators H :=
  TrivSqZeroExt.liftEquivOfComm
    ⟨LinearMap.toSpanSingleton ℂ (Operators H) N, by
      intro x y
      change (x • N) * (y • N) = 0
      simp [smul_mul_assoc, mul_smul_comm, hN, smul_zero]⟩

private theorem dualMap_apply {H : HilbertSpace} (N : Operators H) (hN : N * N = 0)
    (z : TrivSqZeroExt ℂ ℂ) :
    dualMap N hN z = z.fst • 1 + z.snd • N := by
  rw [dualMap, TrivSqZeroExt.liftEquivOfComm_apply, TrivSqZeroExt.lift_def]
  rw [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  rfl

private def diagCoeff (T : Operators baseH.{u}) : ℂ :=
  ⟪unitVec second, T (unitVec second)⟫_ℂ

private def offCoeff (T : Operators baseH.{u}) : ℂ :=
  ⟪unitVec first, T (unitVec second)⟫_ℂ

private theorem diagCoeff_combo (a b : ℂ) :
    diagCoeff (a • (1 : Operators baseH.{u}) + b • generator) = a := by
  simp [diagCoeff, generator, unit_inner_off first_ne_second]
  rw [unit_norm (second : Two.{u})]
  simp

private theorem offCoeff_combo (a b : ℂ) :
    offCoeff (a • (1 : Operators baseH.{u}) + b • generator) = b := by
  simp [offCoeff, generator, unit_inner_off first_ne_second.symm]
  rw [unit_norm (second : Two.{u}), unit_norm (first : Two.{u})]
  simp

private theorem dualMap_injective : Function.Injective (dualMap generator.{u} generator_sq) := by
  intro z w h
  rw [dualMap_apply, dualMap_apply] at h
  exact TrivSqZeroExt.ext
    (by simpa only [diagCoeff_combo] using congrArg diagCoeff h)
    (by simpa only [offCoeff_combo] using congrArg offCoeff h)

private def testAlgebra : Subalgebra ℂ (Operators baseH.{u}) :=
  (dualMap generator generator_sq).range

private def testElement : testAlgebra.{u} :=
  ⟨generator, ⟨TrivSqZeroExt.inr 1, by simp [dualMap_apply]⟩⟩

private theorem testElement_ne : (testElement.{u} : Operators baseH.{u}) ≠ 0 := by
  change generator.{u} ≠ 0
  intro h
  have := generator_norm.{u}
  simp [h] at this

private theorem coef_diag_cont :
    @Continuous (Operators baseH.{u}) ℂ (ultraweak baseH.{u}) inferInstance diagCoeff :=
  uw_inner_continuous baseH (unitVec second) (unitVec second)

private theorem coef_off_cont :
    @Continuous (Operators baseH.{u}) ℂ (ultraweak baseH.{u}) inferInstance offCoeff :=
  uw_inner_continuous baseH (unitVec first) (unitVec second)

private theorem combo_continuous {H : HilbertSpace} (N : Operators H) :
    @Continuous (Operators baseH.{u}) (Operators H) (ultraweak baseH.{u}) inferInstance
      (fun T => diagCoeff T • 1 + offCoeff T • N) := by
  letI : TopologicalSpace (Operators baseH.{u}) := ultraweak baseH.{u}
  exact (coef_diag_cont.smul continuous_const).add (coef_off_cont.smul continuous_const)

private theorem norm_inner_continuous (H : HilbertSpace) (x y : H) :
    Continuous (fun T : Operators H => ⟪x, T y⟫_ℂ) :=
  Continuous.inner (𝕜 := ℂ) continuous_const (ContinuousLinearMap.apply ℂ H y).continuous

private theorem testAlgebra_closed :
    @IsClosed (Operators baseH.{u}) (ultraweak baseH.{u})
      (testAlgebra : Set (Operators baseH.{u})) := by
  let rebuild : Operators baseH.{u} → Operators baseH.{u} :=
    fun T => diagCoeff T • 1 + offCoeff T • generator
  have hset : (testAlgebra : Set (Operators baseH.{u})) =
      ⋂ x : baseH.{u}, ⋂ y : baseH.{u},
        {T | ⟪x, T y⟫_ℂ = ⟪x, rebuild T y⟫_ℂ} := by
    ext T
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨z, rfl⟩ x y
      change ⟪x, (dualMap generator generator_sq z) y⟫_ℂ =
        ⟪x, rebuild (dualMap generator generator_sq z) y⟫_ℂ
      rw [dualMap_apply]
      simp only [rebuild, diagCoeff_combo, offCoeff_combo]
    · intro h
      let z : TrivSqZeroExt ℂ ℂ := ⟨diagCoeff T, offCoeff T⟩
      refine ⟨z, ?_⟩
      change dualMap generator generator_sq z = T
      rw [dualMap_apply]
      exact ContinuousLinearMap.ext (fun y => (ext_inner_left ℂ fun x => h x y).symm)
  rw [hset]
  letI : TopologicalSpace (Operators baseH.{u}) := ultraweak baseH.{u}
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro y
  have hc : @Continuous (Operators baseH.{u}) ℂ inferInstance inferInstance
      (fun T => ⟪x, T y⟫_ℂ) := uw_inner_continuous baseH x y
  have hr : @Continuous (Operators baseH.{u}) (Operators baseH.{u})
      (ultraweak baseH.{u}) (ContinuousLinearMap.topologicalSpace) rebuild :=
    combo_continuous generator
  exact isClosed_eq hc (@Continuous.comp _ _ _ (ultraweak baseH.{u})
    ContinuousLinearMap.topologicalSpace inferInstance _ _ (norm_inner_continuous baseH x y) hr)

private def testEquiv : TrivSqZeroExt ℂ ℂ ≃ₐ[ℂ] testAlgebra.{u} :=
  AlgEquiv.ofInjective _ dualMap_injective

private def represent {K : HilbertSpace} (T : Operators K) (hT : T * T = 0) :
    testAlgebra.{u} →ₐ[ℂ] Operators K :=
  (dualMap T hT).comp testEquiv.symm.toAlgHom

private theorem represent_apply {K : HilbertSpace} (T : Operators K) (hT : T * T = 0)
    (a : testAlgebra.{u}) :
    represent T hT a = diagCoeff a.val • 1 + offCoeff a.val • T := by
  let z := testEquiv.symm a
  have h : dualMap generator generator_sq z = a.val :=
    congrArg Subtype.val (testEquiv.apply_symm_apply a)
  change dualMap T hT z = _
  rw [← h, dualMap_apply T hT, dualMap_apply generator generator_sq,
    diagCoeff_combo, offCoeff_combo]

private theorem represent_normal {K : HilbertSpace} (T : Operators K) (hT : T * T = 0) :
    @Continuous testAlgebra.{u} (Operators K)
      (TopologicalSpace.induced Subtype.val (ultraweak baseH.{u})) (ultraweak K)
      (represent T hT) := by
  have hval : @Continuous testAlgebra.{u} (Operators baseH.{u})
      (TopologicalSpace.induced Subtype.val (ultraweak baseH.{u})) (ultraweak baseH.{u})
      Subtype.val := @continuous_induced_dom _ _ _ (ultraweak baseH.{u})
  have hc := @Continuous.comp _ _ _
    (TopologicalSpace.induced Subtype.val (ultraweak baseH.{u}))
    (ultraweak baseH.{u}) ContinuousLinearMap.topologicalSpace _ _ (combo_continuous T) hval
  have hcombo := @Continuous.comp _ _ _
    (TopologicalSpace.induced Subtype.val (ultraweak baseH.{u}))
    ContinuousLinearMap.topologicalSpace (ultraweak K) _ _ (norm_to_ultraweak K) hc
  have heq : (represent T hT : testAlgebra.{u} → Operators K) =
      (fun a => diagCoeff a.val • 1 + offCoeff a.val • T) :=
    funext (represent_apply T hT)
  rw [heq]
  exact hcombo

private def adjoinCommutant {K : HilbertSpace} (s : Set (Operators K)) :
    StarSubalgebra ℂ (Operators K) :=
  StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (StarAlgebra.adjoin ℂ s : Set (Operators K)) : Set (Operators K))

private theorem adjoinCommutant_coe {K : HilbertSpace} (s : Set (Operators K)) :
    (adjoinCommutant s : Set (Operators K)) =
      Set.centralizer (Set.centralizer (StarAlgebra.adjoin ℂ s : Set (Operators K))) := by
  rw [adjoinCommutant, StarSubalgebra.coe_centralizer_centralizer,
    StarMemClass.star_coe_eq, Set.union_self]

private def generated {K : HilbertSpace} (s : Set (Operators K)) : VonNeumannAlgebra K where
  toStarSubalgebra := adjoinCommutant s
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (adjoinCommutant s : Set (Operators K))) =
      (adjoinCommutant s : Set (Operators K))
    rw [adjoinCommutant_coe, Set.centralizer_centralizer_centralizer]

private theorem mem_generated {K : HilbertSpace} (s : Set (Operators K)) :
    s ⊆ (generated s : Set (Operators K)) := by
  change s ⊆ (adjoinCommutant s : Set (Operators K))
  rw [adjoinCommutant_coe]
  exact (StarAlgebra.subset_adjoin ℂ s).trans Set.subset_centralizer_centralizer

private def mkCover {K : HilbertSpace} (f : testAlgebra.{u} →ₐ[ℂ] Operators K)
    (hf : @Continuous testAlgebra.{u} (Operators K)
      (TopologicalSpace.induced Subtype.val (ultraweak baseH.{u})) (ultraweak K) f)
    (hmat : ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) testAlgebra.{u}),
      ‖blockOperator K (fun i j => f (X i j))‖ =
        ‖blockOperator baseH.{u} (fun i j => (X i j).val)‖) :
    WStarCover testAlgebra.{u} K where
  algebra := generated (Set.range f)
  embed := f.codRestrict (generated (Set.range f)).toStarSubalgebra.toSubalgebra
    (fun a => mem_generated (Set.range f) ⟨a, rfl⟩)
  normal := by
    rw [continuous_induced_rng]
    exact hf
  completelyIsometric := hmat
  generates := (adjoinCommutant_coe (Set.range f)).symm

private def baseCover : WStarCover testAlgebra.{u} baseH.{u} :=
  mkCover testAlgebra.val continuous_induced_dom (fun _ _ => rfl)

private theorem weightedRep_matrix (n : ℕ) (X : Matrix (Fin n) (Fin n) testAlgebra.{u}) :
    ‖blockOperator sumH.{u} (fun i j => represent weighted weighted_sq (X i j))‖ =
      ‖blockOperator baseH.{u} (fun i j => (X i j).val)‖ := by
  let a : Matrix (Fin n) (Fin n) ℂ := fun i j => diagCoeff (X i j).val
  let b : Matrix (Fin n) (Fin n) ℂ := fun i j => offCoeff (X i j).val
  have h1 : ((fun i j => represent weighted weighted_sq (X i j)) :
      Matrix (Fin n) (Fin n) (Operators sumH.{u})) = sumMatrix.{u} a b := by
    funext i j
    exact represent_apply _ _ _
  have h2 : ((fun i j => (X i j).val) :
      Matrix (Fin n) (Fin n) (Operators baseH.{u})) = matrixAt.{u} a b 1 := by
    funext i j
    obtain ⟨z, hz⟩ := (X i j).property
    change dualMap generator generator_sq z = (X i j).val at hz
    change (X i j).val = diagCoeff (X i j).val • 1 + (1 * offCoeff (X i j).val) • generator
    rw [← hz, dualMap_apply, diagCoeff_combo, offCoeff_combo, one_mul]
  rw [h1, h2]
  exact matrix_isometric a b

private def weightedCover : WStarCover testAlgebra.{u} sumH.{u} :=
  mkCover (represent weighted weighted_sq) (represent_normal weighted weighted_sq) weightedRep_matrix

private theorem weightedCover_apply : (weightedCover.{u}.embed testElement).val = weighted.{u} := by
  change represent weighted weighted_sq testElement = weighted
  rw [represent_apply]
  change diagCoeff generator • 1 + offCoeff generator • weighted = weighted
  have h : (0 : ℂ) • (1 : Operators baseH.{u}) + (1 : ℂ) • generator = generator := by simp
  rw [← h, diagCoeff_combo, offCoeff_combo, zero_smul, zero_add, one_smul]


private theorem incompatible {K : HilbertSpace.{u}} (E : WStarCover testAlgebra.{u} K)
    (q₀ : baseCover.{u}.algebra.toStarSubalgebra →⋆ₐ[ℂ] E.algebra.toStarSubalgebra)
    (q₁ : weightedCover.{u}.algebra.toStarSubalgebra →⋆ₐ[ℂ] E.algebra.toStarSubalgebra)
    (hq₀ : ∀ a : testAlgebra.{u}, q₀ (baseCover.embed a) = E.embed a)
    (hq₁ : ∀ a : testAlgebra.{u}, q₁ (weightedCover.embed a) = E.embed a)
    (hn : @Continuous weightedCover.{u}.algebra.toStarSubalgebra E.algebra.toStarSubalgebra
      (TopologicalSpace.induced Subtype.val (ultraweak sumH.{u}))
      (TopologicalSpace.induced Subtype.val (ultraweak K)) q₁) :
    False := by
  let p₀ := star (baseCover.{u}.embed testElement) * baseCover.{u}.embed testElement
  let p₁ := star (weightedCover.{u}.embed testElement) * weightedCover.{u}.embed testElement
  let p := star (E.embed testElement) * E.embed testElement
  have hi₀ : p₀ * p₀ = p₀ := by
    apply Subtype.ext
    exact generator_gram.{u}.eq
  have hm₀ : q₀ p₀ = p := by simp only [p₀, p, map_mul, map_star, hq₀]
  have hm₁ : q₁ p₁ = p := by simp only [p₁, p, map_mul, map_star, hq₁]
  have hi : p * p = p := by rw [← hm₀, ← map_mul, hi₀]
  have hpow (k : ℕ) : p ^ (k + 1) = p := by
    induction k with
    | zero => simp
    | succ k ih =>
      change p ^ ((k + 1) + 1) = p
      rw [pow_succ, ih, hi]
  have hv (k : ℕ) : (p₁ ^ k).val = (star weighted.{u} * weighted.{u}) ^ k := by
    change (star (weightedCover.{u}.embed testElement).val *
      (weightedCover.{u}.embed testElement).val) ^ k = _
    rw [weightedCover_apply]
  letI : TopologicalSpace weightedCover.{u}.algebra.toStarSubalgebra :=
    TopologicalSpace.induced Subtype.val (ultraweak sumH.{u})
  letI : TopologicalSpace E.algebra.toStarSubalgebra :=
    TopologicalSpace.induced Subtype.val (ultraweak K)
  have ht : Tendsto (fun k : ℕ => p₁ ^ (k + 1)) atTop (𝓝 0) := by
    rw [nhds_induced (T := ultraweak sumH.{u}), tendsto_comap_iff]
    exact (weighted_gram_limit.{u}.comp (tendsto_add_atTop_nat 1)).congr
      (fun k => (hv (k + 1)).symm)
  have hq := (hn.tendsto (0 : weightedCover.{u}.algebra.toStarSubalgebra)).comp ht
  rw [map_zero] at hq
  have hp : Tendsto (fun _ : ℕ => p) atTop (𝓝 0) :=
    hq.congr (fun k => by
      change q₁ (p₁ ^ (k + 1)) = p
      rw [map_pow, hm₁, hpow])
  have hp₀ : p.val = (0 : Operators K) := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    have hval : @Continuous E.algebra.toStarSubalgebra (Operators K)
        inferInstance (ultraweak K) Subtype.val := @continuous_induced_dom _ _ _ (ultraweak K)
    have hc := @Continuous.comp _ _ _ inferInstance (ultraweak K) inferInstance
      _ _ (uw_inner_continuous K x y) hval
    exact tendsto_nhds_unique tendsto_const_nhds ((hc.tendsto 0).comp hp)
  have he : (E.embed testElement).val = 0 :=
    (CStarRing.star_mul_self_eq_zero_iff _).mp hp₀
  exact embed_ne_zero E testElement_ne (Subtype.ext he)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237504.main) := by
  intro h
  obtain ⟨K, E, hE⟩ := h baseH testAlgebra testAlgebra_closed
  obtain ⟨q₀, _, _, hq₀⟩ := hE baseH baseCover
  obtain ⟨q₁, _, hn, hq₁⟩ := hE sumH weightedCover
  exact incompatible E q₀ q₁ hq₀ hq₁ hn

end
