import OMAStatements.S_mo_351946

-- Problem: Baker–Campbell–Hausdorff formula for exponential of general Hermitian operators
-- Upstream: formal-conjectures statements/mo-351946.lean:0 (declaration OMA.S_mo_351946.main)
-- Credit: @elisemory

open scoped BigOperators Topology ComplexInnerProductSpace
open Filter Metric Set ContinuousLinearMap

namespace OMA_mo351946_Proof

section Setup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

/-! ### Section 1: Frobenius Inner Product and Norm on `E →L[ℂ] E` -/

lemma star_eq_adjoint (X : E →L[ℂ] E) : star X = X.adjoint := rfl

lemma adjoint_mul_eq (X Y : E →L[ℂ] E) : (X * Y).adjoint = Y.adjoint * X.adjoint := by
  simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp]

lemma adjoint_one_eq : (1 : E →L[ℂ] E).adjoint = 1 :=
  ContinuousLinearMap.adjoint_id

lemma adjoint_real_smul (c : ℝ) (X : E →L[ℂ] E) : (c • X).adjoint = c • X.adjoint := by
  have hc : ∀ T : E →L[ℂ] E, (c : ℂ) • T = c • T := fun T => by ext v; simp
  rw [← hc X, map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, hc X.adjoint]

lemma adjoint_exp_eq (X : E →L[ℂ] E) :
    (NormedSpace.exp X).adjoint = NormedSpace.exp X.adjoint := by
  simpa [star_eq_adjoint] using NormedSpace.star_exp X

lemma exp_add_of_commute' {X Y : E →L[ℂ] E} (h : Commute X Y) :
    NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y := by
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h
    (by simp [NormedSpace.expSeries_radius_eq_top])
    (by simp [NormedSpace.expSeries_radius_eq_top])

lemma exp_nsmul' (n : ℕ) (X : E →L[ℂ] E) :
    NormedSpace.exp (n • X) = NormedSpace.exp X ^ n := by
  induction n with
  | zero => simp [NormedSpace.exp_zero]
  | succ k ih =>
    rw [succ_nsmul, exp_add_of_commute' ((Commute.refl X).smul_left k), ih, pow_succ]

lemma exp_neg_mul_exp (X : E →L[ℂ] E) :
    NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  rw [← exp_add_of_commute' (Commute.neg_left (Commute.refl X)), neg_add_cancel,
      NormedSpace.exp_zero]

lemma exp_mul_exp_neg (X : E →L[ℂ] E) :
    NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← exp_add_of_commute' (Commute.neg_right (Commute.refl X)), add_neg_cancel,
      NormedSpace.exp_zero]

/-- Real linear equivalence identifying `E →L[ℂ] E` with a finite-dimensional real Euclidean space
via real and imaginary parts of matrix entries in `stdOrthonormalBasis ℂ E`. -/
noncomputable def toEuc (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] :
    (E →L[ℂ] E) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℂ E) × Fin (Module.finrank ℂ E) × Bool) where
  toFun X := WithLp.toLp 2 fun p =>
    let z := inner ℂ (stdOrthonormalBasis ℂ E p.1) (X (stdOrthonormalBasis ℂ E p.2.1))
    if p.2.2 then z.im else z.re
  map_add' X Y := by
    ext ⟨i, j, c⟩
    cases c <;> simp
  map_smul' r X := by
    ext ⟨i, j, c⟩
    have hsm : (r • X) (stdOrthonormalBasis ℂ E j) =
        (r : ℂ) • X (stdOrthonormalBasis ℂ E j) := by simp
    cases c <;> simp [hsm]
  invFun v :=
    ((stdOrthonormalBasis ℂ E).toBasis.constr ℂ fun j =>
      ∑ i : Fin (Module.finrank ℂ E),
        (⟨v.ofLp (i, j, false), v.ofLp (i, j, true)⟩ : ℂ) • stdOrthonormalBasis ℂ E i).toContinuousLinearMap
  left_inv X := by
    ext x
    set b := stdOrthonormalBasis ℂ E
    have hx := (b.sum_repr x).symm
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    change (b.toBasis.constr ℂ _) (b.toBasis j) = X (b j)
    rw [b.toBasis.constr_basis]
    have hXj := b.sum_repr (X (b j))
    conv_rhs => rw [← hXj]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [b.repr_apply_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
  right_inv v := by
    ext ⟨i, j, c⟩
    set b := stdOrthonormalBasis ℂ E
    have hval : inner ℂ (b i)
        (∑ k : Fin (Module.finrank ℂ E),
          (⟨v.ofLp (k, j, false), v.ofLp (k, j, true)⟩ : ℂ) • b k) =
        (⟨v.ofLp (i, j, false), v.ofLp (i, j, true)⟩ : ℂ) := by
      rw [inner_sum]
      rw [Finset.sum_eq_single i]
      · have hii : inner ℂ (b i) (b i) = 1 := by
          rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
        rw [inner_smul_right, hii, mul_one]
      · intro k _ hki
        rw [inner_smul_right, b.orthonormal.2 hki.symm, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hconstr : ((b.toBasis.constr ℂ fun j =>
        ∑ k : Fin (Module.finrank ℂ E),
          (⟨v.ofLp (k, j, false), v.ofLp (k, j, true)⟩ : ℂ) • b k).toContinuousLinearMap) (b j) =
        ∑ k : Fin (Module.finrank ℂ E),
          (⟨v.ofLp (k, j, false), v.ofLp (k, j, true)⟩ : ℂ) • b k :=
      b.toBasis.constr_basis ℂ _ j
    cases c <;> simp [b, hconstr, hval]

/-- Frobenius real inner product on `E →L[ℂ] E` via `stdOrthonormalBasis ℂ E`. -/
noncomputable def frobInner (X Y : E →L[ℂ] E) : ℝ :=
  @inner ℝ _ _ (toEuc E X) (toEuc E Y)

noncomputable def frobNormSq (X : E →L[ℂ] E) : ℝ := frobInner X X

noncomputable def frobNorm (X : E →L[ℂ] E) : ℝ := ‖toEuc E X‖

lemma frobInner_eq_sum (X Y : E →L[ℂ] E) :
    frobInner X Y = ∑ j : Fin (Module.finrank ℂ E),
      (inner ℂ (X (stdOrthonormalBasis ℂ E j)) (Y (stdOrthonormalBasis ℂ E j))).re := by
  set b := stdOrthonormalBasis ℂ E
  unfold frobInner
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : inner ℂ (X (b j)) (Y (b j)) =
      ∑ i : Fin (Module.finrank ℂ E),
        star (inner ℂ (b i) (X (b j))) * inner ℂ (b i) (Y (b j)) := by
    have hrep := b.repr.inner_map_map (X (b j)) (Y (b j))
    rw [← hrep, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [b.repr_apply_apply, mul_comm]
  rw [h1, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [toEuc, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    ↓reduceIte, Bool.false_eq_true, RCLike.inner_apply, conj_trivial, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma frobNormSq_eq_sum (X : E →L[ℂ] E) :
    frobNormSq X = ∑ i : Fin (Module.finrank ℂ E), ‖X (stdOrthonormalBasis ℂ E i)‖ ^ 2 := by
  rw [frobNormSq, frobInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

lemma frobNorm_sq_eq (X : E →L[ℂ] E) : frobNorm X ^ 2 = frobNormSq X := by
  unfold frobNorm frobNormSq frobInner
  exact (real_inner_self_eq_norm_sq (toEuc E X)).symm

lemma frobNorm_eq_sqrt (X : E →L[ℂ] E) : frobNorm X = Real.sqrt (frobNormSq X) := by
  have hnn : 0 ≤ frobNorm X := norm_nonneg _
  rw [← frobNorm_sq_eq, Real.sqrt_sq hnn]

lemma frobInner_comm (X Y : E →L[ℂ] E) : frobInner X Y = frobInner Y X :=
  real_inner_comm _ _

lemma frobInner_add_left (X Y Z : E →L[ℂ] E) :
    frobInner (X + Y) Z = frobInner X Z + frobInner Y Z := by
  unfold frobInner; rw [map_add, inner_add_left]

lemma frobInner_add_right (X Y Z : E →L[ℂ] E) :
    frobInner X (Y + Z) = frobInner X Y + frobInner X Z := by
  unfold frobInner; rw [map_add, inner_add_right]

lemma frobInner_smul_left (c : ℝ) (X Y : E →L[ℂ] E) :
    frobInner (c • X) Y = c * frobInner X Y := by
  unfold frobInner; rw [map_smul, real_inner_smul_left]

lemma frobInner_smul_right (c : ℝ) (X Y : E →L[ℂ] E) :
    frobInner X (c • Y) = c * frobInner X Y := by
  unfold frobInner; rw [map_smul, real_inner_smul_right]

lemma frobInner_neg_left (X Y : E →L[ℂ] E) : frobInner (-X) Y = -frobInner X Y := by
  unfold frobInner; rw [map_neg, inner_neg_left]

lemma frobInner_neg_right (X Y : E →L[ℂ] E) : frobInner X (-Y) = -frobInner X Y := by
  unfold frobInner; rw [map_neg, inner_neg_right]

lemma frobInner_sub_left (X Y Z : E →L[ℂ] E) :
    frobInner (X - Y) Z = frobInner X Z - frobInner Y Z := by
  unfold frobInner; rw [map_sub, inner_sub_left]

lemma frobInner_sub_right (X Y Z : E →L[ℂ] E) :
    frobInner X (Y - Z) = frobInner X Y - frobInner X Z := by
  unfold frobInner; rw [map_sub, inner_sub_right]

lemma frobInner_zero_left (Y : E →L[ℂ] E) : frobInner 0 Y = 0 := by
  unfold frobInner; rw [map_zero, inner_zero_left]

lemma frobInner_zero_right (X : E →L[ℂ] E) : frobInner X 0 = 0 := by
  unfold frobInner; rw [map_zero, inner_zero_right]

lemma frobNormSq_nonneg (X : E →L[ℂ] E) : 0 ≤ frobNormSq X := by
  rw [← frobNorm_sq_eq]; exact sq_nonneg _

lemma frobNorm_nonneg (X : E →L[ℂ] E) : 0 ≤ frobNorm X := norm_nonneg _

lemma frobNorm_eq_zero (X : E →L[ℂ] E) : frobNorm X = 0 ↔ X = 0 := by
  unfold frobNorm
  rw [norm_eq_zero]
  exact (toEuc E).map_eq_zero_iff

lemma frobNormSq_eq_zero_iff (X : E →L[ℂ] E) : frobNormSq X = 0 ↔ X = 0 := by
  rw [← frobNorm_sq_eq, sq_eq_zero_iff, frobNorm_eq_zero]

lemma frobNorm_add_le (X Y : E →L[ℂ] E) : frobNorm (X + Y) ≤ frobNorm X + frobNorm Y := by
  unfold frobNorm; rw [map_add]; exact norm_add_le _ _

lemma frobNorm_sub_le (X Y : E →L[ℂ] E) : frobNorm (X - Y) ≤ frobNorm X + frobNorm Y := by
  unfold frobNorm; rw [map_sub]; exact norm_sub_le _ _

lemma frobNorm_smul (c : ℝ) (X : E →L[ℂ] E) : frobNorm (c • X) = |c| * frobNorm X := by
  unfold frobNorm; rw [map_smul, norm_smul, Real.norm_eq_abs]

lemma frobNorm_neg (X : E →L[ℂ] E) : frobNorm (-X) = frobNorm X := by
  unfold frobNorm; rw [map_neg, norm_neg]

lemma abs_frobInner_le (X Y : E →L[ℂ] E) : |frobInner X Y| ≤ frobNorm X * frobNorm Y :=
  abs_real_inner_le_norm (toEuc E X) (toEuc E Y)

lemma frobInner_eq_trace (X Y : E →L[ℂ] E) :
    frobInner X Y = (LinearMap.trace ℂ E (X.adjoint * Y).toLinearMap).re := by
  set b := stdOrthonormalBasis ℂ E
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, frobInner_eq_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hdiag : (LinearMap.toMatrix b.toBasis b.toBasis (X.adjoint * Y).toLinearMap) i i =
      inner ℂ (b i) ((X.adjoint * Y) (b i)) := by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
    rfl
  rw [hdiag]
  have happ : (X.adjoint * Y) (b i) = X.adjoint (Y (b i)) := rfl
  rw [happ, ContinuousLinearMap.adjoint_inner_right]

lemma frobInner_adjoint (X Y : E →L[ℂ] E) :
    frobInner X.adjoint Y.adjoint = frobInner Y X := by
  rw [frobInner_eq_trace, frobInner_eq_trace, ContinuousLinearMap.adjoint_adjoint]
  congr 1
  simpa [ContinuousLinearMap.toLinearMap_mul] using
    LinearMap.trace_mul_comm ℂ X.toLinearMap Y.adjoint.toLinearMap

lemma frobInner_mul_left (A X Y : E →L[ℂ] E) :
    frobInner (A * X) Y = frobInner X (A.adjoint * Y) := by
  rw [frobInner_eq_trace, frobInner_eq_trace, adjoint_mul_eq, mul_assoc]

lemma frobInner_mul_right (X Y A : E →L[ℂ] E) :
    frobInner (X * A) Y = frobInner X (Y * A.adjoint) := by
  rw [frobInner_eq_trace, frobInner_eq_trace, adjoint_mul_eq]
  congr 1
  have h1 : (A.adjoint * X.adjoint * Y).toLinearMap =
      A.adjoint.toLinearMap * (X.adjoint * Y).toLinearMap := by
    simp [mul_assoc, ContinuousLinearMap.toLinearMap_mul]
  have h2 : (X.adjoint * (Y * A.adjoint)).toLinearMap =
      (X.adjoint * Y).toLinearMap * A.adjoint.toLinearMap := by
    simp [mul_assoc, ContinuousLinearMap.toLinearMap_mul]
  rw [h1, h2, LinearMap.trace_mul_comm]

lemma frobInner_lie_skew {X Y Z : E →L[ℂ] E} (hZ : Z.adjoint = -Z) :
    frobInner (Z * X - X * Z) Y = -frobInner X (Z * Y - Y * Z) := by
  rw [frobInner_sub_left, frobInner_mul_left, frobInner_mul_right, hZ]
  simp only [neg_mul, mul_neg, frobInner_neg_right, frobInner_sub_right]
  ring

lemma norm_le_frobNorm (X : E →L[ℂ] E) : ‖X‖ ≤ frobNorm X := by
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg X) fun v => ?_
  set b := stdOrthonormalBasis ℂ E
  have hv : v = ∑ i, inner ℂ (b i) v • b i := by
    simpa [b.repr_apply_apply] using (b.sum_repr v).symm
  have hXv : X v = ∑ i, inner ℂ (b i) v • X (b i) := by
    conv_lhs => rw [hv]
    simp [map_sum, map_smul]
  have htri : ‖X v‖ ≤ ∑ i, ‖inner ℂ (b i) v‖ * ‖X (b i)‖ := by
    rw [hXv]
    exact (norm_sum_le _ _).trans (by simp [norm_smul])
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i => ‖inner ℂ (b i) v‖) (fun i => ‖X (b i)‖)
  have hnorm_v : ∑ i, ‖inner ℂ (b i) v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : ‖b.repr v‖ ^ 2 = ‖v‖ ^ 2 := by rw [b.repr.norm_map]
    rw [← h1, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [b.repr_apply_apply]
  have hXsum : ∑ i, ‖X (b i)‖ ^ 2 = frobNormSq X := (frobNormSq_eq_sum X).symm
  calc ‖X v‖ ≤ ∑ i, ‖inner ℂ (b i) v‖ * ‖X (b i)‖ := htri
    _ ≤ Real.sqrt (∑ i, ‖inner ℂ (b i) v‖ ^ 2) * Real.sqrt (∑ i, ‖X (b i)‖ ^ 2) := hcs
    _ = Real.sqrt (‖v‖ ^ 2) * Real.sqrt (frobNormSq X) := by rw [hnorm_v, hXsum]
    _ = ‖v‖ * frobNorm X := by rw [Real.sqrt_sq (norm_nonneg v), ← frobNorm_eq_sqrt]
    _ = frobNorm X * ‖v‖ := mul_comm _ _

lemma frobNormSq_le_finrank_mul_norm_sq (X : E →L[ℂ] E) :
    frobNormSq X ≤ (Module.finrank ℂ E : ℝ) * ‖X‖ ^ 2 := by
  rw [frobNormSq_eq_sum]
  calc ∑ i : Fin (Module.finrank ℂ E), ‖X (stdOrthonormalBasis ℂ E i)‖ ^ 2
      ≤ ∑ _i : Fin (Module.finrank ℂ E), ‖X‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hb : ‖stdOrthonormalBasis ℂ E i‖ = 1 := (stdOrthonormalBasis ℂ E).orthonormal.1 i
        have h1 : ‖X (stdOrthonormalBasis ℂ E i)‖ ≤ ‖X‖ * 1 := by
          simpa [hb] using X.le_opNorm (stdOrthonormalBasis ℂ E i)
        rw [mul_one] at h1
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (Module.finrank ℂ E : ℝ) * ‖X‖ ^ 2 := by simp

lemma frobNormSq_mul_le (X Y : E →L[ℂ] E) :
    frobNormSq (X * Y) ≤ ‖X‖ ^ 2 * frobNormSq Y := by
  rw [frobNormSq_eq_sum, frobNormSq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(X * Y) (stdOrthonormalBasis ℂ E i)‖ ≤ ‖X‖ * ‖Y (stdOrthonormalBasis ℂ E i)‖ :=
    X.le_opNorm _
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  simpa [mul_pow] using h2

lemma frobNorm_mul_le (X Y : E →L[ℂ] E) :
    frobNorm (X * Y) ≤ ‖X‖ * frobNorm Y := by
  rw [frobNorm_eq_sqrt, frobNorm_eq_sqrt]
  calc Real.sqrt (frobNormSq (X * Y))
      ≤ Real.sqrt (‖X‖ ^ 2 * frobNormSq Y) := Real.sqrt_le_sqrt (frobNormSq_mul_le X Y)
    _ = ‖X‖ * Real.sqrt (frobNormSq Y) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma frobNorm_adjoint (X : E →L[ℂ] E) : frobNorm X.adjoint = frobNorm X := by
  rw [frobNorm_eq_sqrt, frobNorm_eq_sqrt, frobNormSq, frobNormSq, frobInner_adjoint]

lemma frobNorm_mul_right_le (X Y : E →L[ℂ] E) :
    frobNorm (X * Y) ≤ frobNorm X * ‖Y‖ := by
  calc frobNorm (X * Y) = frobNorm (X * Y).adjoint := (frobNorm_adjoint _).symm
    _ = frobNorm (Y.adjoint * X.adjoint) := by rw [adjoint_mul_eq]
    _ ≤ ‖Y.adjoint‖ * frobNorm X.adjoint := frobNorm_mul_le _ _
    _ = ‖Y‖ * frobNorm X := by rw [frobNorm_adjoint, LinearIsometryEquiv.norm_map]
    _ = frobNorm X * ‖Y‖ := mul_comm _ _

/-- Orthogonal projection onto a real submodule `W ≤ E →L[ℂ] E` with respect to `frobInner`. -/
noncomputable def frobProj (W : Submodule ℝ (E →L[ℂ] E)) (X : E →L[ℂ] E) : E →L[ℂ] E :=
  (toEuc E).symm
    ((W.map (toEuc E).toLinearMap).starProjection (toEuc E X))

lemma frobProj_mem (W : Submodule ℝ (E →L[ℂ] E)) (X : E →L[ℂ] E) :
    frobProj W X ∈ W := by
  let W' := W.map (toEuc E).toLinearMap
  have hmem : W'.starProjection (toEuc E X) ∈ W' :=
    Submodule.starProjection_apply_mem W' (toEuc E X)
  rcases hmem with ⟨Y, hY, hEq⟩
  have hproj : frobProj W X = Y := by
    unfold frobProj
    rw [← hEq]
    exact (toEuc E).symm_apply_apply Y
  rwa [hproj]

lemma frobProj_sub_orth (W : Submodule ℝ (E →L[ℂ] E)) (X : E →L[ℂ] E) :
    ∀ Y ∈ W, frobInner (X - frobProj W X) Y = 0 := by
  intro Y hY
  let W' := W.map (toEuc E).toLinearMap
  have hY' : toEuc E Y ∈ W' := ⟨Y, hY, rfl⟩
  have horth : toEuc E X - W'.starProjection (toEuc E X) ∈ W'ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal (toEuc E X)
  have h0 := horth (toEuc E Y) hY'
  rw [real_inner_comm] at h0
  unfold frobInner frobProj
  simpa [map_sub] using h0

lemma frobProj_eq_self {W : Submodule ℝ (E →L[ℂ] E)} {X : E →L[ℂ] E} (hX : X ∈ W) :
    frobProj W X = X := by
  let W' := W.map (toEuc E).toLinearMap
  have hX' : toEuc E X ∈ W' := ⟨X, hX, rfl⟩
  unfold frobProj
  rw [Submodule.starProjection_eq_self_iff.mpr hX', LinearEquiv.symm_apply_apply]

lemma frobProj_add (W : Submodule ℝ (E →L[ℂ] E)) (X Y : E →L[ℂ] E) :
    frobProj W (X + Y) = frobProj W X + frobProj W Y := by
  unfold frobProj; simp [map_add]

lemma frobProj_sub (W : Submodule ℝ (E →L[ℂ] E)) (X Y : E →L[ℂ] E) :
    frobProj W (X - Y) = frobProj W X - frobProj W Y := by
  unfold frobProj; simp [map_sub]

lemma frobProj_smul (W : Submodule ℝ (E →L[ℂ] E)) (c : ℝ) (X : E →L[ℂ] E) :
    frobProj W (c • X) = c • frobProj W X := by
  unfold frobProj; simp [map_smul]

lemma frobNorm_proj_le (W : Submodule ℝ (E →L[ℂ] E)) (X : E →L[ℂ] E) :
    frobNorm (frobProj W X) ≤ frobNorm X := by
  let W' := W.map (toEuc E).toLinearMap
  unfold frobNorm frobProj
  rw [LinearEquiv.apply_symm_apply]
  exact Submodule.norm_starProjection_apply_le W' (toEuc E X)

lemma frobProj_eq_iff (W : Submodule ℝ (E →L[ℂ] E)) (X Y : E →L[ℂ] E) :
    frobProj W X = frobProj W Y ↔ ∀ Z ∈ W, frobInner X Z = frobInner Y Z := by
  constructor
  · intro h Z hZ
    have h1 := frobProj_sub_orth W X Z hZ
    have h2 := frobProj_sub_orth W Y Z hZ
    rw [frobInner_sub_left, sub_eq_zero] at h1 h2
    rw [h1, h2, h]
  · intro h
    have hd : frobProj W (X - Y) = 0 := by
      have hmem := frobProj_mem W (X - Y)
      have horth := frobProj_sub_orth W (X - Y) (frobProj W (X - Y)) hmem
      have hXY : frobInner (X - Y) (frobProj W (X - Y)) = 0 := by
        rw [frobInner_sub_left, h _ hmem, sub_self]
      rw [frobInner_sub_left, hXY, zero_sub, neg_eq_zero] at horth
      exact (frobNormSq_eq_zero_iff _).mp horth
    rw [frobProj_sub, sub_eq_zero] at hd
    exact hd

lemma frobInner_continuous : Continuous (fun p : (E →L[ℂ] E) × (E →L[ℂ] E) => frobInner p.1 p.2) := by
  have heq : (fun p : (E →L[ℂ] E) × (E →L[ℂ] E) => frobInner p.1 p.2) =
      fun p => ∑ i : Fin (Module.finrank ℂ E),
        (inner ℂ (p.1 (stdOrthonormalBasis ℂ E i)) (p.2 (stdOrthonormalBasis ℂ E i))).re := by
    ext p; exact frobInner_eq_sum p.1 p.2
  rw [heq]
  refine continuous_finsetSum _ fun i _ => ?_
  exact Complex.continuous_re.comp <|
    ((ContinuousLinearMap.apply ℂ E (stdOrthonormalBasis ℂ E i)).continuous.comp continuous_fst).inner
    ((ContinuousLinearMap.apply ℂ E (stdOrthonormalBasis ℂ E i)).continuous.comp continuous_snd)

lemma frobNormSq_continuous : Continuous (frobNormSq (E := E)) :=
  frobInner_continuous.comp (continuous_id.prodMk continuous_id)

lemma frobNorm_continuous : Continuous (frobNorm (E := E)) := by
  have heq : (frobNorm (E := E)) = fun X => Real.sqrt (frobNormSq X) := by
    ext X; exact frobNorm_eq_sqrt X
  rw [heq]
  exact Real.continuous_sqrt.comp frobNormSq_continuous

/-! ### Section 2: Skew-Adjointness and Reductive Split `g = z ⊕ s` -/

lemma lieSpan_skew_adjoint {A B : E →L[ℂ] E} (hA : A.adjoint = -A) (hB : B.adjoint = -B) :
    letI : LieRing (E →L[ℂ] E) := LieRing.ofAssociativeRing
    letI : LieAlgebra ℝ (E →L[ℂ] E) := LieAlgebra.ofAssociativeAlgebra
    ∀ X ∈ LieSubalgebra.lieSpan ℝ (E →L[ℂ] E) ({A, B} : Set (E →L[ℂ] E)),
      X.adjoint = -X := by
  let : LieRing (E →L[ℂ] E) := LieRing.ofAssociativeRing
  let : LieAlgebra ℝ (E →L[ℂ] E) := LieAlgebra.ofAssociativeAlgebra
  intro X hX
  refine LieSubalgebra.lieSpan_induction ℝ (s := ({A, B} : Set (E →L[ℂ] E)))
    (p := fun X _ => X.adjoint = -X) ?_ ?_ ?_ ?_ ?_ hX
  · rintro Y (rfl | rfl)
    · exact hA
    · exact hB
  · simp
  · intro X Y _ _ hX' hY'
    rw [map_add, hX', hY', neg_add]
  · intro a X _ hX'
    rw [adjoint_real_smul, hX', smul_neg]
  · intro X Y _ _ hX' hY'
    change (X * Y - Y * X).adjoint = -(X * Y - Y * X)
    rw [map_sub, adjoint_mul_eq, adjoint_mul_eq, hX', hY']
    simp [sub_eq_add_neg]

/-- Derived ideal `s = [g, g]` as a real submodule of `E →L[ℂ] E`. -/
noncomputable def derivedSub (g : Submodule ℝ (E →L[ℂ] E)) : Submodule ℝ (E →L[ℂ] E) :=
  Submodule.span ℝ {W : E →L[ℂ] E | ∃ X ∈ g, ∃ Y ∈ g, W = X * Y - Y * X}

/-- Orthogonal reductive split: every real Lie subalgebra `g` of skew-adjoint operators splits
as `g = z + s`, where `s = [g, g]` satisfies `[s, s] = s` and every `Z ∈ z` commutes with `g`. -/
lemma reductive_split (g : Submodule ℝ (E →L[ℂ] E))
    (hskew : ∀ X ∈ g, X.adjoint = -X)
    (hbracket : ∀ X ∈ g, ∀ Y ∈ g, X * Y - Y * X ∈ g) :
    let s := derivedSub g
    (s ≤ g) ∧
    (∀ X ∈ s, ∀ Y ∈ s, X * Y - Y * X ∈ s) ∧
    (derivedSub s = s) ∧
    (∀ X ∈ g, ∃ Z ∈ g, ∃ S ∈ s, X = Z + S ∧ ∀ Y ∈ g, Z * Y = Y * Z) := by
  intro s
  have hs_le : s ≤ g := by
    refine Submodule.span_le.mpr ?_
    rintro W ⟨X, hX, Y, hY, rfl⟩
    exact hbracket X hX Y hY
  have hs_br : ∀ X ∈ s, ∀ Y ∈ s, X * Y - Y * X ∈ s := fun X hX Y hY =>
    Submodule.subset_span ⟨X, hs_le hX, Y, hs_le hY, rfl⟩
  have hz_comm : ∀ Z ∈ g, (∀ S ∈ s, frobInner Z S = 0) → ∀ Y ∈ g, Z * Y = Y * Z := by
    intro Z hZ horth Y hY
    have hZY_mem : Z * Y - Y * Z ∈ s := Submodule.subset_span ⟨Z, hZ, Y, hY, rfl⟩
    have hnorm0 : frobNormSq (Z * Y - Y * Z) = 0 := by
      unfold frobNormSq
      have hswap : Z * Y - Y * Z = -(Y * Z - Z * Y) := by abel
      calc frobInner (Z * Y - Y * Z) (Z * Y - Y * Z)
          = -frobInner (Y * Z - Z * Y) (Z * Y - Y * Z) := by
            conv_lhs => arg 1; rw [hswap]
            rw [frobInner_neg_left]
        _ = frobInner Z (Y * (Z * Y - Y * Z) - (Z * Y - Y * Z) * Y) := by
            rw [frobInner_lie_skew (hskew Y hY), neg_neg]
        _ = 0 := horth _ (Submodule.subset_span ⟨Y, hY, Z * Y - Y * Z, hs_le hZY_mem, rfl⟩)
    exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp hnorm0)
  have hss : derivedSub s = s := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro W ⟨X, hX, Y, hY, rfl⟩
      exact hs_br X hX Y hY
    · intro X hX
      set P := frobProj (derivedSub s) X
      set R := X - P
      have hP_ds : P ∈ derivedSub s := frobProj_mem _ _
      have hP_s : P ∈ s := by
        refine Submodule.span_le.mpr ?_ hP_ds
        rintro W ⟨U, hU, V, hV, rfl⟩
        exact hs_br U hU V hV
      have hR_s : R ∈ s := s.sub_mem hX hP_s
      have hR_orth : ∀ W ∈ derivedSub s, frobInner R W = 0 := frobProj_sub_orth _ _
      have hR_comm_s : ∀ Y ∈ s, R * Y = Y * R := by
        intro Y hY
        have hRY_s : R * Y - Y * R ∈ s := hs_br R hR_s Y hY
        have h0 : frobNormSq (R * Y - Y * R) = 0 := by
          unfold frobNormSq
          have hswap : R * Y - Y * R = -(Y * R - R * Y) := by abel
          calc frobInner (R * Y - Y * R) (R * Y - Y * R)
              = -frobInner (Y * R - R * Y) (R * Y - Y * R) := by
                conv_lhs => arg 1; rw [hswap]
                rw [frobInner_neg_left]
            _ = frobInner R (Y * (R * Y - Y * R) - (R * Y - Y * R) * Y) := by
                rw [frobInner_lie_skew (hskew Y (hs_le hY)), neg_neg]
            _ = 0 := hR_orth _ (Submodule.subset_span ⟨Y, hY, R * Y - Y * R, hRY_s, rfl⟩)
        exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp h0)
      have hR_comm_g : ∀ Y ∈ g, R * Y = Y * R := by
        intro Y hY
        set Ys := frobProj s Y
        set Yz := Y - Ys
        have hYs_s : Ys ∈ s := frobProj_mem s Y
        have hYz_g : Yz ∈ g := g.sub_mem hY (hs_le hYs_s)
        have hYz_comm : ∀ W ∈ g, Yz * W = W * Yz := hz_comm Yz hYz_g (frobProj_sub_orth s Y)
        have hYeq : Y = Yz + Ys := by simp [Yz]
        rw [hYeq, mul_add, add_mul, hR_comm_s Ys hYs_s, ← hYz_comm R (hs_le hR_s)]
      have hR_orth_s : ∀ W ∈ s, frobInner R W = 0 := by
        intro W hW
        refine Submodule.span_induction (p := fun W _ => frobInner R W = 0) ?_ ?_ ?_ ?_ hW
        · rintro _ ⟨U, hU, V, hV, rfl⟩
          rw [frobInner_comm, frobInner_lie_skew (hskew U hU)]
          have hUR : U * R - R * U = 0 := sub_eq_zero.mpr (hR_comm_g U hU).symm
          rw [hUR, frobInner_zero_right, neg_zero]
        · exact frobInner_zero_right R
        · intro U V _ _ hU hV; rw [frobInner_add_right, hU, hV, add_zero]
        · intro c U _ hU; rw [frobInner_smul_right, hU, mul_zero]
      have hR0 : R = 0 := (frobNormSq_eq_zero_iff R).mp (hR_orth_s R hR_s)
      have hXP : X = P := sub_eq_zero.mp hR0
      rwa [hXP]
  refine ⟨hs_le, hs_br, hss, ?_⟩
  intro X hX
  set S := frobProj s X
  set Z := X - S
  have hS : S ∈ s := frobProj_mem s X
  have hZ : Z ∈ g := g.sub_mem hX (hs_le hS)
  refine ⟨Z, hZ, S, hS, by simp [Z], hz_comm Z hZ (frobProj_sub_orth s X)⟩

/-! ### Section 3: Unitary Group, Compact Closure `K`, and Local Logarithm -/

/-- The unitary operators on `E`. -/
def UnitarySet (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    Set (E →L[ℂ] E) :=
  {U | U.adjoint * U = 1 ∧ U * U.adjoint = 1}

lemma one_mem_unitarySet : (1 : E →L[ℂ] E) ∈ UnitarySet E := by
  simp [UnitarySet, adjoint_one_eq]

lemma mul_mem_unitarySet {U V : E →L[ℂ] E} (hU : U ∈ UnitarySet E) (hV : V ∈ UnitarySet E) :
    U * V ∈ UnitarySet E := by
  refine ⟨?_, ?_⟩
  · rw [adjoint_mul_eq, mul_assoc, ← mul_assoc U.adjoint U V, hU.1, one_mul, hV.1]
  · rw [adjoint_mul_eq, mul_assoc, ← mul_assoc V V.adjoint U.adjoint, hV.2, one_mul, hU.2]

lemma adjoint_mem_unitarySet {U : E →L[ℂ] E} (hU : U ∈ UnitarySet E) :
    U.adjoint ∈ UnitarySet E := by
  exact ⟨by rw [ContinuousLinearMap.adjoint_adjoint]; exact hU.2,
         by rw [ContinuousLinearMap.adjoint_adjoint]; exact hU.1⟩

lemma exp_mem_unitarySet {X : E →L[ℂ] E} (hX : X.adjoint = -X) :
    NormedSpace.exp X ∈ UnitarySet E := by
  have hadj : (NormedSpace.exp X).adjoint = NormedSpace.exp (-X) := by
    rw [adjoint_exp_eq, hX]
  exact ⟨by rw [hadj]; exact exp_neg_mul_exp X, by rw [hadj]; exact exp_mul_exp_neg X⟩

lemma norm_le_one_of_mem_unitarySet {U : E →L[ℂ] E} (hU : U ∈ UnitarySet E) : ‖U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have hsq : ‖U v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : inner ℂ (U v) (U v) = inner ℂ v v := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      have hmul : U.adjoint (U v) = (U.adjoint * U) v := rfl
      rw [hmul, hU.1]
      simp
    have h2 := congrArg Complex.re h1
    simp only [inner_self_eq_norm_sq_to_K] at h2
    exact_mod_cast h2
  nlinarith [norm_nonneg (U v), norm_nonneg v]

lemma isCompact_unitarySet : IsCompact (UnitarySet E) := by
  have hclosed : IsClosed (UnitarySet E) := by
    have hcont_adj : Continuous (fun U : E →L[ℂ] E => U.adjoint) :=
      ContinuousLinearMap.adjoint.continuous
    have h1 : IsClosed {U : E →L[ℂ] E | U.adjoint * U = 1} :=
      isClosed_eq (hcont_adj.mul continuous_id) continuous_const
    have h2 : IsClosed {U : E →L[ℂ] E | U * U.adjoint = 1} :=
      isClosed_eq (continuous_id.mul hcont_adj) continuous_const
    exact h1.inter h2
  have hbdd : Bornology.IsBounded (UnitarySet E) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun U hU => ?_⟩
    simpa using norm_le_one_of_mem_unitarySet hU
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

lemma frobNormSq_unitary_mul_left {U X : E →L[ℂ] E} (hU : U ∈ UnitarySet E) :
    frobNormSq (U * X) = frobNormSq X := by
  unfold frobNormSq
  rw [frobInner_mul_left, ← mul_assoc, hU.1, one_mul]

lemma frobNormSq_unitary_mul_right {U X : E →L[ℂ] E} (hU : U ∈ UnitarySet E) :
    frobNormSq (X * U) = frobNormSq X := by
  unfold frobNormSq
  rw [frobInner_mul_right, mul_assoc, hU.2, mul_one]

/-- Closure of the subgroup generated by `exp(s)`. -/
noncomputable def KSet (s : Submodule ℝ (E →L[ℂ] E)) : Set (E →L[ℂ] E) :=
  closure (Submonoid.closure (NormedSpace.exp '' (s : Set (E →L[ℂ] E))) : Set (E →L[ℂ] E))

lemma one_mem_KSet (s : Submodule ℝ (E →L[ℂ] E)) : (1 : E →L[ℂ] E) ∈ KSet s :=
  subset_closure (Submonoid.one_mem _)

lemma exp_mem_KSet {s : Submodule ℝ (E →L[ℂ] E)} {X : E →L[ℂ] E} (hX : X ∈ s) :
    NormedSpace.exp X ∈ KSet s :=
  subset_closure (Submonoid.subset_closure ⟨X, hX, rfl⟩)

lemma KSet_subset_unitary {s : Submodule ℝ (E →L[ℂ] E)} (hskew : ∀ X ∈ s, X.adjoint = -X) :
    KSet s ⊆ UnitarySet E := by
  refine IsClosed.closure_subset_iff isCompact_unitarySet.isClosed |>.mpr ?_
  intro u hu
  refine Submonoid.closure_induction ?_ one_mem_unitarySet
    (fun _ _ _ _ ha hb => mul_mem_unitarySet ha hb) hu
  rintro _ ⟨X, hX, rfl⟩
  exact exp_mem_unitarySet (hskew X hX)

lemma isCompact_KSet {s : Submodule ℝ (E →L[ℂ] E)} (hskew : ∀ X ∈ s, X.adjoint = -X) :
    IsCompact (KSet s) :=
  isCompact_unitarySet.of_isClosed_subset isClosed_closure (KSet_subset_unitary hskew)

lemma mul_mem_KSet {s : Submodule ℝ (E →L[ℂ] E)} {u v : E →L[ℂ] E}
    (hu : u ∈ KSet s) (hv : v ∈ KSet s) : u * v ∈ KSet s := by
  let M := (Submonoid.closure (NormedSpace.exp '' (s : Set (E →L[ℂ] E))) : Set (E →L[ℂ] E))
  have hprod : (u, v) ∈ closure (M ×ˢ M) := by
    rw [closure_prod_eq]; exact ⟨hu, hv⟩
  have hmaps : MapsTo (fun p : (E →L[ℂ] E) × (E →L[ℂ] E) => p.1 * p.2) (M ×ˢ M) M := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact Submonoid.mul_mem _ ha hb
  exact (hmaps.closure continuous_mul) hprod

lemma adjoint_mem_KSet {s : Submodule ℝ (E →L[ℂ] E)} (hskew : ∀ X ∈ s, X.adjoint = -X)
    {u : E →L[ℂ] E} (hu : u ∈ KSet s) : u.adjoint ∈ KSet s := by
  let M := Submonoid.closure (NormedSpace.exp '' (s : Set (E →L[ℂ] E)))
  have hmaps : MapsTo (fun x : E →L[ℂ] E => x.adjoint) (M : Set (E →L[ℂ] E)) (M : Set (E →L[ℂ] E)) := by
    intro a ha
    refine Submonoid.closure_induction ?_ ?_ ?_ ha
    · rintro _ ⟨X, hX, rfl⟩
      dsimp only
      rw [adjoint_exp_eq, hskew X hX]
      exact Submonoid.subset_closure ⟨-X, s.neg_mem hX, rfl⟩
    · dsimp only
      rw [adjoint_one_eq]; exact M.one_mem
    · intro x y _ _ hx hy
      dsimp only
      rw [adjoint_mul_eq]; exact M.mul_mem hy hx
  exact (hmaps.closure ContinuousLinearMap.adjoint.continuous) hu

lemma exp_hasStrictFDerivAt_zero :
    HasStrictFDerivAt (NormedSpace.exp : (E →L[ℂ] E) → (E →L[ℂ] E))
      (ContinuousLinearEquiv.refl ℝ (E →L[ℂ] E) : (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E)) 0 := by
  have h := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := E →L[ℂ] E)).hasStrictFDerivAt
  have hEq : (continuousMultilinearCurryFin1 ℝ (E →L[ℂ] E) (E →L[ℂ] E))
      (NormedSpace.expSeries ℝ (E →L[ℂ] E) 1) =
      (ContinuousLinearEquiv.refl ℝ (E →L[ℂ] E) : (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E)) := by
    ext X v
    have hfun : (![X] : Fin 1 → (E →L[ℂ] E)) = fun _ => X := by
      ext i; fin_cases i; rfl
    have h1 : (NormedSpace.expSeries ℝ (E →L[ℂ] E) 1) (fun _ => X) = X := by
      rw [NormedSpace.expSeries_apply_eq]; simp
    change ((NormedSpace.expSeries ℝ (E →L[ℂ] E) 1) ![X]) v = X v
    rw [hfun, h1]
  rwa [hEq] at h

/-- Local inverse of `NormedSpace.exp` at `0` (so defined around `1` with value `0` at `1`). -/
noncomputable def localLog (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] : (E →L[ℂ] E) → (E →L[ℂ] E) :=
  exp_hasStrictFDerivAt_zero.localInverse NormedSpace.exp (ContinuousLinearEquiv.refl ℝ _) 0

lemma localLog_one : localLog E 1 = 0 := by
  have h := exp_hasStrictFDerivAt_zero (E := E).localInverse_apply_image
  simpa [localLog, NormedSpace.exp_zero] using h

lemma localLog_hasStrictFDerivAt_one :
    HasStrictFDerivAt (localLog E) (ContinuousLinearMap.id ℝ (E →L[ℂ] E)) 1 := by
  have h := exp_hasStrictFDerivAt_zero (E := E).to_localInverse
  simpa [localLog, NormedSpace.exp_zero] using h

lemma localLog_eventually_right_inv :
    ∀ᶠ U in 𝓝 (1 : E →L[ℂ] E), NormedSpace.exp (localLog E U) = U := by
  have h := exp_hasStrictFDerivAt_zero (E := E).eventually_right_inverse
  simpa [localLog, NormedSpace.exp_zero] using h

lemma localLog_eventually_left_inv :
    ∀ᶠ X in 𝓝 (0 : E →L[ℂ] E), localLog E (NormedSpace.exp X) = X :=
  exp_hasStrictFDerivAt_zero (E := E).eventually_left_inverse

lemma localLog_skew_eventually :
    ∀ᶠ U in 𝓝 (1 : E →L[ℂ] E), U ∈ UnitarySet E → (localLog E U).adjoint = -localLog E U := by
  have hR := localLog_eventually_right_inv (E := E)
  have hL := localLog_eventually_left_inv (E := E)
  have hcontL : ContinuousAt (localLog E) 1 := localLog_hasStrictFDerivAt_one.continuousAt
  have h1 : ∀ᶠ U in 𝓝 (1 : E →L[ℂ] E), localLog E (NormedSpace.exp (localLog E U).adjoint) =
      (localLog E U).adjoint := by
    have hcomp : Tendsto (fun U => (localLog E U).adjoint) (𝓝 1) (𝓝 0) := by
      have : ((0 : E →L[ℂ] E)).adjoint = 0 := map_zero _
      rw [← this]
      exact ContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp
        (by simpa [localLog_one] using hcontL.tendsto)
    exact hcomp.eventually hL
  have h2 : ∀ᶠ U in 𝓝 (1 : E →L[ℂ] E), localLog E (NormedSpace.exp (-localLog E U)) =
      -localLog E U := by
    have hcomp : Tendsto (fun U => -localLog E U) (𝓝 1) (𝓝 0) := by
      have : -(0 : E →L[ℂ] E) = 0 := neg_zero
      rw [← this]
      exact continuous_neg.continuousAt.tendsto.comp (by simpa [localLog_one] using hcontL.tendsto)
    exact hcomp.eventually hL
  filter_upwards [hR, h1, h2] with U hRU h1U h2U hUn
  have hexp_eq : NormedSpace.exp (localLog E U).adjoint = NormedSpace.exp (-localLog E U) := by
    rw [← adjoint_exp_eq, hRU]
    have hmul : NormedSpace.exp (-localLog E U) * U = 1 := by
      have h0 := exp_neg_mul_exp (localLog E U)
      rwa [hRU] at h0
    calc U.adjoint = 1 * U.adjoint := (one_mul _).symm
      _ = (NormedSpace.exp (-localLog E U) * U) * U.adjoint := by rw [hmul]
      _ = NormedSpace.exp (-localLog E U) * (U * U.adjoint) := mul_assoc _ _ _
      _ = NormedSpace.exp (-localLog E U) := by rw [hUn.2, mul_one]
  calc (localLog E U).adjoint = localLog E (NormedSpace.exp (localLog E U).adjoint) := h1U.symm
    _ = localLog E (NormedSpace.exp (-localLog E U)) := by rw [hexp_eq]
    _ = -localLog E U := h2U

/-! ### Section 4: Determinant-Trace Formula and Lie Cone `lieCone s = s` -/

lemma continuous_exp_op :
    Continuous (NormedSpace.exp : (E →L[ℂ] E) → (E →L[ℂ] E)) :=
  continuousOn_univ.mp <|
    (NormedSpace.continuousOn_exp (𝕂 := ℝ) (𝔸 := E →L[ℂ] E)).mono (by
      simp [NormedSpace.expSeries_radius_eq_top])

lemma hasDerivAt_op_comp_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → (E →L[ℂ] E)} {g' : F →L[ℝ] (E →L[ℂ] E)} {f : ℝ → F} {f' : F} {t : ℝ}
    (hg : HasFDerivAt g g' (f t)) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun r => g (f r)) (g' f') t := by
  have h := hg.comp_hasDerivAt t hf
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  exact h

lemma hasDerivAt_op_mul {f g : ℝ → (E →L[ℂ] E)} {f' g' : E →L[ℂ] E} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun r => f r * g r) (f' * g t + f t * g') t := by
  have hb : IsBoundedBilinearMap ℝ (fun p : (E →L[ℂ] E) × (E →L[ℂ] E) => p.1 * p.2) :=
    (ContinuousLinearMap.mul ℝ (E →L[ℂ] E)).isBoundedBilinearMap
  have hcomp := hasDerivAt_op_comp_fderiv (hb.hasFDerivAt (f t, g t)) (hf.prodMk hg)
  simpa [IsBoundedBilinearMap.deriv_apply, add_comm] using hcomp

lemma hasDerivAt_exp_smul (X : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp (r • X)) (NormedSpace.exp (t • X) * X) t :=
  hasDerivAt_exp_smul_const (𝕂 := ℝ) X t

lemma hasDerivAt_exp_smul_zero (X : E →L[ℂ] E) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp (r • X)) X 0 := by
  simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul X 0

/-- The Lie cone of `KSet s`: skew-adjoint operators whose one-parameter subgroups lie in `KSet s`. -/
def lieCone (s : Submodule ℝ (E →L[ℂ] E)) : Set (E →L[ℂ] E) :=
  {W | W.adjoint = -W ∧ ∀ t : ℝ, NormedSpace.exp (t • W) ∈ KSet s}

lemma zero_mem_lieCone (s : Submodule ℝ (E →L[ℂ] E)) : (0 : E →L[ℂ] E) ∈ lieCone s := by
  refine ⟨by simp, fun t => ?_⟩
  simp [NormedSpace.exp_zero, one_mem_KSet]

lemma smul_mem_lieCone {s : Submodule ℝ (E →L[ℂ] E)} {W : E →L[ℂ] E} (c : ℝ)
    (hW : W ∈ lieCone s) : c • W ∈ lieCone s := by
  refine ⟨by rw [adjoint_real_smul, hW.1, smul_neg], fun t => ?_⟩
  rw [smul_smul]
  exact hW.2 (t * c)

lemma s_subset_lieCone {s : Submodule ℝ (E →L[ℂ] E)} (hskew : ∀ X ∈ s, X.adjoint = -X) :
    (s : Set (E →L[ℂ] E)) ⊆ lieCone s := fun X hX =>
  ⟨hskew X hX, fun t => exp_mem_KSet (s.smul_mem t hX)⟩

/-- Trotter product formula via `localLog`: `lieCone s` is closed under addition. -/
lemma add_mem_lieCone {s : Submodule ℝ (E →L[ℂ] E)} {W₁ W₂ : E →L[ℂ] E}
    (h1 : W₁ ∈ lieCone s) (h2 : W₂ ∈ lieCone s) : W₁ + W₂ ∈ lieCone s := by
  refine ⟨by rw [map_add, h1.1, h2.1, neg_add], fun t => ?_⟩
  set X := t • W₁
  set Y := t • W₂
  have hX : ∀ r : ℝ, NormedSpace.exp (r • X) ∈ KSet s := fun r => by
    rw [smul_smul]; exact h1.2 (r * t)
  have hY : ∀ r : ℝ, NormedSpace.exp (r • Y) ∈ KSet s := fun r => by
    rw [smul_smul]; exact h2.2 (r * t)
  rw [smul_add]
  let u : ℝ → (E →L[ℂ] E) := fun r => NormedSpace.exp (r • X) * NormedSpace.exp (r • Y)
  let φ : ℝ → (E →L[ℂ] E) := fun r => localLog E (u r)
  have hu0 : u 0 = 1 := by simp [u, NormedSpace.exp_zero]
  have hφ0 : φ 0 = 0 := by simp [φ, hu0, localLog_one]
  have hdu : HasDerivAt u (X + Y) 0 := by
    have hd := hasDerivAt_op_mul (hasDerivAt_exp_smul_zero X) (hasDerivAt_exp_smul_zero Y)
    simpa [u, NormedSpace.exp_zero] using hd
  have hdφ : HasDerivAt φ (X + Y) 0 := by
    have hcomp := hasDerivAt_op_comp_fderiv
      (by simpa [hu0] using (localLog_hasStrictFDerivAt_one (E := E)).hasFDerivAt) hdu
    simpa [φ] using hcomp
  have hslope := hdφ.tendsto_slope_zero_right
  have hinv_pos : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)),
            Eventually.of_forall fun m => by show (0 : ℝ) < ((m + 1 : ℕ) : ℝ)⁻¹; positivity⟩
  have hlim_arg : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) • φ (((m + 1 : ℕ) : ℝ)⁻¹))
      atTop (𝓝 (X + Y)) := by
    have h1' := hslope.comp hinv_pos
    refine h1'.congr fun m => ?_
    simp [hφ0]
  have hlim_exp : Tendsto (fun m : ℕ => NormedSpace.exp (((m + 1 : ℕ) : ℝ) • φ (((m + 1 : ℕ) : ℝ)⁻¹)))
      atTop (𝓝 (NormedSpace.exp (X + Y))) :=
    (continuous_exp_op.tendsto _).comp hlim_arg
  have hu_tend : Tendsto (fun m : ℕ => u (((m + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 1) := by
    rw [← hu0]
    exact hdu.continuousAt.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin hinv_pos)
  have hev_inv : ∀ᶠ m : ℕ in atTop,
      NormedSpace.exp (φ (((m + 1 : ℕ) : ℝ)⁻¹)) = u (((m + 1 : ℕ) : ℝ)⁻¹) :=
    hu_tend.eventually (localLog_eventually_right_inv (E := E))
  have hpow_mem : ∀ (k : ℕ) (a : E →L[ℂ] E), a ∈ KSet s → a ^ k ∈ KSet s := by
    intro k a ha
    induction k with
    | zero => simpa using one_mem_KSet s
    | succ k ih => rw [pow_succ]; exact mul_mem_KSet ih ha
  have hev_mem : ∀ᶠ m : ℕ in atTop,
      NormedSpace.exp (((m + 1 : ℕ) : ℝ) • φ (((m + 1 : ℕ) : ℝ)⁻¹)) ∈ KSet s := by
    filter_upwards [hev_inv] with m hm
    have hns : ((m + 1 : ℕ) : ℝ) • φ (((m + 1 : ℕ) : ℝ)⁻¹) =
        (m + 1) • φ (((m + 1 : ℕ) : ℝ)⁻¹) := by
      rw [Nat.cast_smul_eq_nsmul]
    rw [hns, exp_nsmul', hm]
    exact hpow_mem (m + 1) _ (mul_mem_KSet (hX _) (hY _))
  exact isClosed_closure.mem_of_tendsto hlim_exp hev_mem

lemma exp_conj_mem_sub {s : Submodule ℝ (E →L[ℂ] E)}
    (hbr : ∀ X ∈ s, ∀ Y ∈ s, X * Y - Y * X ∈ s)
    {Y X : E →L[ℂ] E} (hY : Y ∈ s) (hX : X ∈ s) :
    NormedSpace.exp Y * X * NormedSpace.exp (-Y) ∈ s := by
  let adY : (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) :=
    (ContinuousLinearMap.mul ℝ (E →L[ℂ] E) Y) - (ContinuousLinearMap.mul ℝ (E →L[ℂ] E)).flip Y
  let g : ℝ → (E →L[ℂ] E) := fun t =>
    NormedSpace.exp (t • (-Y)) * ((NormedSpace.exp (t • adY)) X) * NormedSpace.exp (t • Y)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hd1 : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • (-Y)))
        (NormedSpace.exp (t • (-Y)) * (-Y)) t := hasDerivAt_exp_smul (-Y) t
    have hd2_op : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • adY))
        (NormedSpace.exp (t • adY) * adY) t := hasDerivAt_exp_smul_const (𝕂 := ℝ) adY t
    have hd2 : HasDerivAt (fun r : ℝ => (NormedSpace.exp (r • adY)) X)
        ((NormedSpace.exp (t • adY) * adY) X) t :=
      (ContinuousLinearMap.apply ℝ (E →L[ℂ] E) X).hasFDerivAt.comp_hasDerivAt t hd2_op
    have hd3 : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • Y))
        (NormedSpace.exp (t • Y) * Y) t := hasDerivAt_exp_smul Y t
    have hcomm_ad : adY * NormedSpace.exp (t • adY) = NormedSpace.exp (t • adY) * adY := by
      have hc : Commute adY (t • adY) := by
        change adY * (t • adY) = (t • adY) * adY
        ext Z; simp [ContinuousLinearMap.mul_def]
      exact hc.exp_right
    have hd2' : HasDerivAt (fun r : ℝ => (NormedSpace.exp (r • adY)) X)
        (Y * ((NormedSpace.exp (t • adY)) X) - ((NormedSpace.exp (t • adY)) X) * Y) t := by
      have hEq : (NormedSpace.exp (t • adY) * adY) X =
          Y * ((NormedSpace.exp (t • adY)) X) - ((NormedSpace.exp (t • adY)) X) * Y := by
        rw [← hcomm_ad]; rfl
      rwa [hEq] at hd2
    have hprod := hasDerivAt_op_mul (hasDerivAt_op_mul hd1 hd2') hd3
    have hcommY : NormedSpace.exp (t • Y) * Y = Y * NormedSpace.exp (t • Y) :=
      ((Commute.refl Y).smul_left t).exp_left
    have hzero :
        (NormedSpace.exp (t • (-Y)) * (-Y) * (NormedSpace.exp (t • adY)) X +
          NormedSpace.exp (t • (-Y)) *
            (Y * (NormedSpace.exp (t • adY)) X - (NormedSpace.exp (t • adY)) X * Y)) *
          NormedSpace.exp (t • Y) +
        NormedSpace.exp (t • (-Y)) * (NormedSpace.exp (t • adY)) X *
          (NormedSpace.exp (t • Y) * Y) = 0 := by
      rw [hcommY]
      noncomm_ring
    rw [hzero] at hprod
    exact hprod
  have hg_const : g 1 = g 0 :=
    is_const_of_deriv_eq_zero (fun t => (hg_deriv t).differentiableAt)
      (fun t => (hg_deriv t).deriv) 1 0
  have hconj_eq : NormedSpace.exp Y * X * NormedSpace.exp (-Y) = (NormedSpace.exp adY) X := by
    have hg0 : g 0 = X := by
      dsimp [g]
      rw [zero_smul, zero_smul, NormedSpace.exp_zero]
      have h0ad : (0 : ℝ) • adY = 0 := zero_smul ℝ adY
      rw [h0ad, NormedSpace.exp_zero]
      simp
    have hg1 : g 1 = NormedSpace.exp (-Y) * ((NormedSpace.exp adY) X) * NormedSpace.exp Y := by
      simp [g]
    rw [hg0, hg1] at hg_const
    calc NormedSpace.exp Y * X * NormedSpace.exp (-Y)
        = NormedSpace.exp Y * (NormedSpace.exp (-Y) * ((NormedSpace.exp adY) X) *
            NormedSpace.exp Y) * NormedSpace.exp (-Y) := by
          conv_lhs => arg 1; arg 2; rw [← hg_const]
      _ = (NormedSpace.exp Y * NormedSpace.exp (-Y)) * ((NormedSpace.exp adY) X) *
            (NormedSpace.exp Y * NormedSpace.exp (-Y)) := by simp [mul_assoc]
      _ = (NormedSpace.exp adY) X := by rw [exp_mul_exp_neg, one_mul, mul_one]
  rw [hconj_eq]
  have hsum_op : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • adY ^ n) (NormedSpace.exp adY) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) adY
  have hsum : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (adY ^ n) X) ((NormedSpace.exp adY) X) := by
    have h1 := hsum_op.map (ContinuousLinearMap.apply ℝ (E →L[ℂ] E) X)
      (ContinuousLinearMap.apply ℝ (E →L[ℂ] E) X).continuous
    exact h1.congr_fun fun n => by simp
  have hpow_mem : ∀ n : ℕ, (adY ^ n) X ∈ s := by
    intro n
    induction n with
    | zero => simpa using hX
    | succ k ih =>
      rw [pow_succ']
      exact hbr Y hY _ ih
  have hps_mem : ∀ F : Finset ℕ, (∑ n ∈ F, (n.factorial : ℝ)⁻¹ • (adY ^ n) X) ∈ s := fun F =>
    s.sum_mem fun n _ => s.smul_mem _ (hpow_mem n)
  exact (Submodule.closed_of_finiteDimensional s).mem_of_tendsto hsum (Eventually.of_forall hps_mem)

lemma KSet_conj_mem_s {s : Submodule ℝ (E →L[ℂ] E)}
    (hskew : ∀ X ∈ s, X.adjoint = -X)
    (hbr : ∀ X ∈ s, ∀ Y ∈ s, X * Y - Y * X ∈ s)
    {u X : E →L[ℂ] E} (hu : u ∈ KSet s) (hX : X ∈ s) :
    u * X * u.adjoint ∈ s := by
  let M := Submonoid.closure (NormedSpace.exp '' (s : Set (E →L[ℂ] E)))
  have hM_conj : ∀ v ∈ M, ∀ Z ∈ s, v * Z * v.adjoint ∈ s := by
    intro v hv
    refine Submonoid.closure_induction ?_ ?_ ?_ hv
    · rintro _ ⟨Y, hY, rfl⟩ Z hZ
      rw [adjoint_exp_eq, hskew Y hY]
      exact exp_conj_mem_sub hbr hY hZ
    · intro Z hZ; simpa [adjoint_one_eq] using hZ
    · intro a b _ _ ha hb Z hZ
      rw [adjoint_mul_eq]
      have h1 : a * (b * Z * b.adjoint) * a.adjoint ∈ s := ha _ (hb Z hZ)
      simpa [mul_assoc] using h1
  have hmaps : MapsTo (fun v : E →L[ℂ] E => v * X * v.adjoint)
      (M : Set (E →L[ℂ] E)) (s : Set (E →L[ℂ] E)) := fun v hv => hM_conj v hv X hX
  have hcont : Continuous (fun v : E →L[ℂ] E => v * X * v.adjoint) :=
    (continuous_id.mul continuous_const).mul ContinuousLinearMap.adjoint.continuous
  have hcl := hmaps.closure hcont hu
  rwa [(Submodule.closed_of_finiteDimensional s).closure_eq] at hcl

lemma lieCone_bracket_mem_s {s : Submodule ℝ (E →L[ℂ] E)}
    (hskew : ∀ X ∈ s, X.adjoint = -X)
    (hbr : ∀ X ∈ s, ∀ Y ∈ s, X * Y - Y * X ∈ s)
    {W X : E →L[ℂ] E} (hW : W ∈ lieCone s) (hX : X ∈ s) :
    W * X - X * W ∈ s := by
  let ψ : ℝ → (E →L[ℂ] E) := fun t =>
    NormedSpace.exp (t • W) * X * NormedSpace.exp (t • (-W))
  have hψ_mem : ∀ t : ℝ, ψ t ∈ s := fun t => by
    have hadj : (NormedSpace.exp (t • W)).adjoint = NormedSpace.exp (t • (-W)) := by
      rw [adjoint_exp_eq, adjoint_real_smul, hW.1]
    simpa [ψ, hadj] using KSet_conj_mem_s hskew hbr (hW.2 t) hX
  have hdψ : HasDerivAt ψ (W * X - X * W) 0 := by
    have hd1 := hasDerivAt_op_mul (hasDerivAt_exp_smul_zero W) (hasDerivAt_const (0 : ℝ) X)
    have hd2 := hasDerivAt_op_mul hd1 (hasDerivAt_exp_smul_zero (-W))
    have heq : (W * X + 1 * 0) * 1 + 1 * X * (-W) = W * X - X * W := by noncomm_ring
    rw [zero_smul, NormedSpace.exp_zero, zero_smul, NormedSpace.exp_zero, heq] at hd2
    exact hd2
  have hslope := hdψ.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ • (ψ (0 + t) - ψ 0) ∈ s := by
    filter_upwards [self_mem_nhdsWithin] with t _
    exact s.smul_mem _ (s.sub_mem (hψ_mem (0 + t)) (hψ_mem 0))
  exact (Submodule.closed_of_finiteDimensional s).mem_of_tendsto hslope hev

/-- Jacobi's formula on an invariant complex submodule `U ≤ E`:
`det ((exp (t • T))|_U) = exp (t * trace (T|_U))`. -/
lemma det_restrict_exp_smul (U : Submodule ℂ E) (T : E →L[ℂ] E)
    (hT : ∀ u ∈ U, T u ∈ U) (hexp : ∀ r : ℝ, ∀ u ∈ U, (NormedSpace.exp (r • T)) u ∈ U) (t : ℝ) :
    LinearMap.det ((NormedSpace.exp (t • T)).toLinearMap.restrict (hexp t)) =
      Complex.exp ((t : ℂ) * LinearMap.trace ℂ U (T.toLinearMap.restrict hT)) := by
  have : CompleteSpace U := (Submodule.closed_of_finiteDimensional U).completeSpace_coe
  let bU := Module.finBasis ℂ U
  let n := Module.finrank ℂ U
  let projOp : (E →L[ℂ] E) →ₗ[ℝ] (U →ₗ[ℂ] U) :=
    { toFun := fun v => (U.orthogonalProjectionOnto.comp (v.comp U.subtypeL)).toLinearMap
      map_add' := fun v₁ v₂ => by ext ⟨u, hu⟩; simp
      map_smul' := fun r v => by
        ext ⟨u, hu⟩
        simp }
  have hprojOp_eq : ∀ (v : E →L[ℂ] E) (hv : ∀ u ∈ U, v u ∈ U),
      projOp v = v.toLinearMap.restrict hv := by
    intro v hv
    apply LinearMap.ext
    intro ⟨u, hu⟩
    apply Subtype.ext
    change (U.orthogonalProjectionOnto (v u) : E) = v u
    exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v u, hv u hu⟩)
  let entryMap (i j : Fin n) : (E →L[ℂ] E) →L[ℝ] ℂ :=
    ({ toFun := fun v => (LinearMap.toMatrix bU bU (projOp v)) i j
       map_add' := fun v₁ v₂ => by simp [map_add]
       map_smul' := fun r v => by
         have hsm : projOp (r • v) = (r : ℂ) • projOp v := by
           ext ⟨u, hu⟩
           simp [projOp]
         change (LinearMap.toMatrix bU bU (projOp (r • v))) i j = _
         rw [hsm, map_smul]; simp } : (E →L[ℂ] E) →ₗ[ℝ] ℂ).toContinuousLinearMap
  let M : ℝ → Matrix (Fin n) (Fin n) ℂ := fun r =>
    LinearMap.toMatrix bU bU (projOp (NormedSpace.exp (r • T)))
  let A : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix bU bU (projOp T)
  have hM0 : M 0 = 1 := by
    dsimp [M]
    rw [zero_smul, NormedSpace.exp_zero, hprojOp_eq 1 (fun _ hu => hu)]
    have : (1 : E →L[ℂ] E).toLinearMap.restrict (fun _ hu => hu) = (LinearMap.id : U →ₗ[ℂ] U) := by
      ext ⟨u, hu⟩; rfl
    rw [this, LinearMap.toMatrix_id]
  have hd_entry : ∀ i j : Fin n, HasDerivAt (fun r : ℝ => M r i j) (A i j) 0 := fun i j =>
    (entryMap i j).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_zero T)
  let g : ℝ → ℂ := fun r => LinearMap.det ((NormedSpace.exp (r • T)).toLinearMap.restrict (hexp r))
  have hg_eq : ∀ r : ℝ, g r = (M r).det := fun r => by
    dsimp [g, M]
    rw [hprojOp_eq _ (hexp r), LinearMap.det_toMatrix bU]
  have hdg0 : HasDerivAt g (LinearMap.trace ℂ U (T.toLinearMap.restrict hT)) 0 := by
    have hfun : g = fun r => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, M r (σ i) i := by
      ext r
      rw [hg_eq r, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hfun]
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        HasDerivAt (fun r : ℝ => (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, M r (σ i) i)
          ((Equiv.Perm.sign σ : ℂ) *
            ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M 0 (σ j) j) * A (σ i) i) 0 := fun σ => by
      have hp := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin n)))
        (f := fun i r => M r (σ i) i) (f' := fun i => A (σ i) i) (x := (0 : ℝ))
        (fun i _ => hd_entry (σ i) i)
      simpa [smul_eq_mul] using hp.const_mul (Equiv.Perm.sign σ : ℂ)
    have hsum := HasDerivAt.sum fun σ (_ : σ ∈ Finset.univ) => hterm σ
    have hval : (∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℂ) *
          ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, M 0 (σ j) j) * A (σ i) i) =
        LinearMap.trace ℂ U (T.toLinearMap.restrict hT) := by
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
      · simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
        have hdiag : ∀ i : Fin n, (∏ j ∈ Finset.univ.erase i, M 0 j j) = 1 := fun i =>
          Finset.prod_eq_one fun j _ => by rw [hM0, Matrix.one_apply_eq]
        simp_rw [hdiag, one_mul]
        rw [LinearMap.trace_eq_matrix_trace ℂ bU, ← hprojOp_eq T hT]
        rfl
      · intro σ _ hσ
        have hne : ∃ k : Fin n, σ k ≠ k := by
          by_contra hall
          push Not at hall
          exact hσ (Equiv.ext hall)
        rcases hne with ⟨k, hk⟩
        have hzero : ∀ i : Fin n, (∏ j ∈ Finset.univ.erase i, M 0 (σ j) j) = 0 := by
          intro i
          by_cases hik : i = k
          · subst hik
            refine Finset.prod_eq_zero (i := σ i) (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩) ?_
            rw [hM0, Matrix.one_apply_ne (fun heq => hk (σ.injective heq))]
          · refine Finset.prod_eq_zero (i := k) (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ _⟩) ?_
            rw [hM0, Matrix.one_apply_ne hk]
        simp [hzero]
      · intro h1; exact (h1 (Finset.mem_univ 1)).elim
    rw [hval] at hsum
    have hsum_fn : (∑ σ : Equiv.Perm (Fin n), fun r : ℝ =>
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, M r (σ i) i) =
        fun r => ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, M r (σ i) i := by
      ext r; simp
    rwa [hsum_fn] at hsum
  have hg_add : ∀ r h : ℝ, g (r + h) = g r * g h := by
    intro r h
    have hexp_add : NormedSpace.exp ((r + h) • T) =
        NormedSpace.exp (r • T) * NormedSpace.exp (h • T) := by
      rw [add_smul]
      exact exp_add_of_commute' (((Commute.refl T).smul_left r).smul_right h)
    have hmul : (NormedSpace.exp ((r + h) • T)).toLinearMap.restrict (hexp (r + h)) =
        ((NormedSpace.exp (r • T)).toLinearMap.restrict (hexp r)) *
        ((NormedSpace.exp (h • T)).toLinearMap.restrict (hexp h)) := by
      apply LinearMap.ext
      intro ⟨u, hu⟩
      apply Subtype.ext
      change (NormedSpace.exp ((r + h) • T)) u =
        (NormedSpace.exp (r • T)) ((NormedSpace.exp (h • T)) u)
      rw [hexp_add]; rfl
    change LinearMap.det ((NormedSpace.exp ((r + h) • T)).toLinearMap.restrict (hexp (r + h))) = _
    rw [hmul, map_mul]
  let c := LinearMap.trace ℂ U (T.toLinearMap.restrict hT)
  have hdg : ∀ r : ℝ, HasDerivAt g (g r * c) r := by
    intro r
    let f : ℝ → ℝ := fun x => x - r
    have hf : HasDerivAt f 1 r := (hasDerivAt_id r).sub_const r
    have hshift : HasDerivAt (fun h : ℝ => g (r + h)) (g r * c) (f r) := by
      have hfr : f r = 0 := sub_self r
      rw [hfr]
      have heq : (fun h : ℝ => g (r + h)) = fun h => g r * g h := funext (hg_add r)
      rw [heq]
      exact hdg0.const_mul (g r)
    have hcomp := hshift.scomp r hf
    have hcomp_eq : ((fun h : ℝ => g (r + h)) ∘ f) = g := by
      funext x; simp [f]
    rw [hcomp_eq, one_smul] at hcomp
    exact hcomp
  let q : ℝ → ℂ := fun r => Complex.exp (-(r : ℂ) * c) * g r
  have hdq : ∀ r : ℝ, HasDerivAt q 0 r := fun r => by
    have hd1 : HasDerivAt (fun x : ℝ => -(x : ℂ) * c) (-c) r := by
      have h0 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
      simpa using (h0.neg.mul_const c)
    have hd2 : HasDerivAt (fun x : ℝ => Complex.exp (-(x : ℂ) * c))
        (Complex.exp (-(r : ℂ) * c) * (-c)) r := by
      simpa [mul_comm] using hd1.cexp
    have hprod := hd2.mul (hdg r)
    have hzero : Complex.exp (-(r : ℂ) * c) * (-c) * g r +
        Complex.exp (-(r : ℂ) * c) * (g r * c) = 0 := by ring
    rw [hzero] at hprod
    exact hprod
  have hq_eq : Complex.exp (-(t : ℂ) * c) * g t = 1 := by
    have hconst := is_const_of_deriv_eq_zero (fun r => (hdq r).differentiableAt)
      (fun r => (hdq r).deriv) t 0
    have hq0 : q 0 = 1 := by
      change Complex.exp (-(0 : ℂ) * c) * g 0 = 1
      rw [hg_eq 0, hM0, Matrix.det_one]
      simp
    rwa [hq0] at hconst
  calc g t = Complex.exp ((t : ℂ) * c) * (Complex.exp (-(t : ℂ) * c) * g t) := by
        rw [← mul_assoc, ← Complex.exp_add]
        simp [neg_mul]
    _ = Complex.exp ((t : ℂ) * c) := by rw [hq_eq, mul_one]

/-- Every element of `lieCone s` belongs to `s` (when `s = [s, s]` is a skew-adjoint Lie subalgebra). -/
lemma lieCone_subset_s {s : Submodule ℝ (E →L[ℂ] E)}
    (hskew : ∀ X ∈ s, X.adjoint = -X)
    (hbr : ∀ X ∈ s, ∀ Y ∈ s, X * Y - Y * X ∈ s)
    (hss : derivedSub s = s) :
    lieCone s ⊆ (s : Set (E →L[ℂ] E)) := by
  intro W hW
  set P := frobProj s W
  set R := W - P
  have hP_s : P ∈ s := frobProj_mem s W
  have hP_cone : P ∈ lieCone s := s_subset_lieCone hskew hP_s
  have hR_cone : R ∈ lieCone s := by
    have : R = W + (-1 : ℝ) • P := by simp [R, sub_eq_add_neg]
    rw [this]
    exact add_mem_lieCone hW (smul_mem_lieCone (-1 : ℝ) hP_cone)
  have hR_orth : ∀ X ∈ s, frobInner R X = 0 := frobProj_sub_orth s W
  have hR_comm : ∀ X ∈ s, R * X = X * R := by
    intro X hX
    have hRX_s : R * X - X * R ∈ s := lieCone_bracket_mem_s hskew hbr hR_cone hX
    have h0 : frobNormSq (R * X - X * R) = 0 := by
      unfold frobNormSq
      have hswap : R * X - X * R = -(X * R - R * X) := by abel
      calc frobInner (R * X - X * R) (R * X - X * R)
          = -frobInner (X * R - R * X) (R * X - X * R) := by
            conv_lhs => arg 1; rw [hswap]
            rw [frobInner_neg_left]
        _ = frobInner R (X * (R * X - X * R) - (R * X - X * R) * X) := by
            rw [frobInner_lie_skew (hskew X hX), neg_neg]
        _ = 0 := hR_orth _ (hbr X hX _ hRX_s)
    exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp h0)
  have hU_K_inv : ∀ (U : Submodule ℂ E), (∀ X ∈ s, ∀ u ∈ U, X u ∈ U) →
      ∀ v ∈ KSet s, ∀ u ∈ U, v u ∈ U := by
    intro U hU_s v hv
    let M := Submonoid.closure (NormedSpace.exp '' (s : Set (E →L[ℂ] E)))
    have hM_inv : ∀ w ∈ M, ∀ u ∈ U, w u ∈ U := by
      intro w hw
      refine Submonoid.closure_induction ?_ ?_ ?_ hw
      · rintro _ ⟨X, hX, rfl⟩ u hu
        have hsum_op : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • X ^ n) (NormedSpace.exp X) := by
          simpa [NormedSpace.expSeries_apply_eq] using
            NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) X
        have hsum : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (X ^ n) u) ((NormedSpace.exp X) u) := by
          have h1 := hsum_op.map ((ContinuousLinearMap.apply ℂ E u).restrictScalars ℝ)
            (ContinuousLinearMap.apply ℂ E u).continuous
          exact h1.congr_fun fun n => by simp
        have hpow : ∀ n : ℕ, (X ^ n) u ∈ U := by
          intro n
          induction n with
          | zero => simpa using hu
          | succ k ih =>
            rw [pow_succ']
            exact hU_s X hX _ ih
        have hps : ∀ F : Finset ℕ, (∑ n ∈ F, (n.factorial : ℝ)⁻¹ • (X ^ n) u) ∈ U := fun F =>
          U.sum_mem fun n _ => by
            have hc : ((n.factorial : ℝ)⁻¹ : ℝ) • (X ^ n) u =
                (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) • (X ^ n) u := by rfl
            rw [hc]
            exact U.smul_mem _ (hpow n)
        exact (Submodule.closed_of_finiteDimensional U).mem_of_tendsto hsum
          (Eventually.of_forall hps)
      · intro u hu; simpa using hu
      · intro a b _ _ ha hb u hu; exact ha _ (hb u hu)
    intro u hu
    have hmaps : MapsTo (fun w : E →L[ℂ] E => w u) (M : Set (E →L[ℂ] E)) (U : Set E) :=
      fun w hw => hM_inv w hw u hu
    have hcl := hmaps.closure (ContinuousLinearMap.apply ℂ E u).continuous hv
    rwa [(Submodule.closed_of_finiteDimensional U).closure_eq] at hcl
  have hU_R_inv : ∀ (U : Submodule ℂ E), (∀ X ∈ s, ∀ u ∈ U, X u ∈ U) →
      ∀ u ∈ U, R u ∈ U := by
    intro U hU_s u hu
    have hmem : ∀ t : ℝ, (NormedSpace.exp (t • R)) u ∈ U := fun t =>
      hU_K_inv U hU_s _ (hR_cone.2 t) u hu
    have hd : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • R)) u) (R u) 0 :=
      ((ContinuousLinearMap.apply ℂ E u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_exp_smul_zero R)
    have hslope := hd.tendsto_slope_zero_right
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        t⁻¹ • ((NormedSpace.exp ((0 + t) • R)) u - (NormedSpace.exp ((0 : ℝ) • R)) u) ∈ U := by
      filter_upwards [self_mem_nhdsWithin] with t _
      have hc : t⁻¹ • ((NormedSpace.exp ((0 + t) • R)) u - (NormedSpace.exp ((0 : ℝ) • R)) u) =
          ((t⁻¹ : ℝ) : ℂ) • ((NormedSpace.exp ((0 + t) • R)) u - (NormedSpace.exp ((0 : ℝ) • R)) u) :=
        rfl
      rw [hc]
      exact U.smul_mem _ (U.sub_mem (hmem (0 + t)) (hmem 0))
    exact (Submodule.closed_of_finiteDimensional U).mem_of_tendsto hslope hev
  have hU_trace_zero : ∀ (U : Submodule ℂ E) (hU_s : ∀ X ∈ s, ∀ u ∈ U, X u ∈ U),
      LinearMap.trace ℂ U (R.toLinearMap.restrict (fun u hu => hU_R_inv U hU_s u hu)) = 0 := by
    intro U hU_s
    have : CompleteSpace U := (Submodule.closed_of_finiteDimensional U).completeSpace_coe
    have htr_s : ∀ X, X ∈ derivedSub s → ∀ hX : X ∈ s,
        LinearMap.trace ℂ U (X.toLinearMap.restrict (hU_s X hX)) = 0 := by
      intro X hXd
      refine Submodule.span_induction
        (p := fun X _ => ∀ hX : X ∈ s, LinearMap.trace ℂ U (X.toLinearMap.restrict (hU_s X hX)) = 0)
        ?_ ?_ ?_ ?_ hXd
      · rintro _ ⟨A, hA, B, hB, rfl⟩ hABs
        have hAB : (A * B - B * A).toLinearMap.restrict (hU_s _ hABs) =
            (A.toLinearMap.restrict (hU_s A hA)) * (B.toLinearMap.restrict (hU_s B hB)) -
            (B.toLinearMap.restrict (hU_s B hB)) * (A.toLinearMap.restrict (hU_s A hA)) := by
          ext ⟨u, hu⟩; rfl
        rw [hAB, map_sub, LinearMap.trace_mul_comm, sub_self]
      · intro h0s
        have h0 : (0 : E →L[ℂ] E).toLinearMap.restrict (hU_s 0 h0s) = 0 := by ext ⟨u, hu⟩; rfl
        rw [h0, map_zero]
      · intro A B hAd hBd ihA ihB hABs
        have hAs : A ∈ s := hss ▸ hAd
        have hBs : B ∈ s := hss ▸ hBd
        have hadd : (A + B).toLinearMap.restrict (hU_s _ hABs) =
            A.toLinearMap.restrict (hU_s A hAs) + B.toLinearMap.restrict (hU_s B hBs) := by
          ext ⟨u, hu⟩; rfl
        rw [hadd, map_add, ihA hAs, ihB hBs, add_zero]
      · intro c A hAd ihA hcAs
        have hAs : A ∈ s := hss ▸ hAd
        have hsm : (c • A).toLinearMap.restrict (hU_s _ hcAs) =
            (c : ℂ) • A.toLinearMap.restrict (hU_s A hAs) := by
          ext ⟨u, hu⟩; simp
        rw [hsm, map_smul, ihA hAs, smul_zero]
    have hdet_K : ∀ v (hv : v ∈ KSet s),
        LinearMap.det (v.toLinearMap.restrict (hU_K_inv U hU_s v hv)) = 1 := by
      let projDet : (E →L[ℂ] E) → ℂ := fun v =>
        LinearMap.det ((U.orthogonalProjectionOnto.comp (v.comp U.subtypeL)).toLinearMap)
      have hprojDet_eq : ∀ (v : E →L[ℂ] E) (hv : ∀ u ∈ U, v u ∈ U),
          projDet v = LinearMap.det (v.toLinearMap.restrict hv) := by
        intro v hv
        dsimp only [projDet]
        congr 1
        apply LinearMap.ext
        intro ⟨u, hu⟩
        apply Subtype.ext
        change (U.orthogonalProjectionOnto (v u) : E) = v u
        exact congrArg Subtype.val
          (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v u, hv u hu⟩)
      have hprojDet_cont : Continuous projDet := by
        let bU := Module.finBasis ℂ U
        have heq : projDet = fun v => ∑ σ : Equiv.Perm (Fin (Module.finrank ℂ U)),
            (Equiv.Perm.sign σ : ℂ) *
              ∏ i : Fin (Module.finrank ℂ U),
                (LinearMap.toMatrix bU bU
                  (U.orthogonalProjectionOnto.comp (v.comp U.subtypeL)).toLinearMap) (σ i) i := by
          ext v
          change LinearMap.det _ = _
          rw [← LinearMap.det_toMatrix bU, Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Units.smul_def, zsmul_eq_mul]
        rw [heq]
        refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
        refine continuous_finsetProd _ fun i _ => ?_
        let f_ij : (E →L[ℂ] E) →ₗ[ℂ] ℂ :=
          { toFun := fun v =>
              (LinearMap.toMatrix bU bU
                (U.orthogonalProjectionOnto.comp (v.comp U.subtypeL)).toLinearMap) (σ i) i
            map_add' := fun v₁ v₂ => by
              simp [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
            map_smul' := fun c v => by
              simp }
        exact f_ij.continuous_of_finiteDimensional
      let M := Submonoid.closure (NormedSpace.exp '' (s : Set (E →L[ℂ] E)))
      have hM_det : ∀ w ∈ M, projDet w = 1 := by
        intro w hw
        refine Submonoid.closure_induction ?_ ?_ ?_ hw
        · rintro _ ⟨X, hX, rfl⟩
          have hexpU : ∀ r : ℝ, ∀ u ∈ U, (NormedSpace.exp (r • X)) u ∈ U := fun r =>
            hU_K_inv U hU_s (NormedSpace.exp (r • X)) (exp_mem_KSet (s.smul_mem r hX))
          have h1 : NormedSpace.exp X = NormedSpace.exp ((1 : ℝ) • X) := by simp
          rw [h1, hprojDet_eq _ (hexpU 1), det_restrict_exp_smul U X (hU_s X hX) hexpU 1]
          have htr0 : LinearMap.trace ℂ U (X.toLinearMap.restrict (hU_s X hX)) = 0 :=
            htr_s X (hss.symm ▸ hX) hX
          rw [htr0, mul_zero, Complex.exp_zero]
        · rw [hprojDet_eq 1 (fun _ hu => hu)]
          have : (1 : E →L[ℂ] E).toLinearMap.restrict (fun _ hu => hu) = (LinearMap.id : U →ₗ[ℂ] U) := by
            ext ⟨u, hu⟩; rfl
          rw [this, LinearMap.det_id]
        · intro a b ha hb iha ihb
          have haU := hU_K_inv U hU_s a (subset_closure ha)
          have hbU := hU_K_inv U hU_s b (subset_closure hb)
          have habU := hU_K_inv U hU_s (a * b) (subset_closure (M.mul_mem ha hb))
          rw [hprojDet_eq a haU] at iha
          rw [hprojDet_eq b hbU] at ihb
          rw [hprojDet_eq (a * b) habU]
          have hmul : (a * b).toLinearMap.restrict habU =
              (a.toLinearMap.restrict haU) * (b.toLinearMap.restrict hbU) := by
            ext ⟨u, hu⟩; rfl
          rw [hmul, map_mul, iha, ihb, mul_one]
      intro v hv
      have hmaps : MapsTo projDet (M : Set (E →L[ℂ] E)) ({1} : Set ℂ) := fun w hw => hM_det w hw
      have hcl := hmaps.closure hprojDet_cont hv
      rw [isClosed_singleton.closure_eq] at hcl
      rw [← hprojDet_eq v (hU_K_inv U hU_s v hv)]
      exact hcl
    have hexpR : ∀ r : ℝ, ∀ u ∈ U, (NormedSpace.exp (r • R)) u ∈ U := fun r =>
      hU_K_inv U hU_s (NormedSpace.exp (r • R)) (hR_cone.2 r)
    have hconst1 : ∀ t : ℝ,
        Complex.exp ((t : ℂ) * LinearMap.trace ℂ U (R.toLinearMap.restrict (hU_R_inv U hU_s))) = 1 :=
      fun t => by
        rw [← det_restrict_exp_smul U R (hU_R_inv U hU_s) hexpR t]
        exact hdet_K (NormedSpace.exp (t • R)) (hR_cone.2 t)
    have hd0 : HasDerivAt
        (fun t : ℝ => Complex.exp ((t : ℂ) *
          LinearMap.trace ℂ U (R.toLinearMap.restrict (hU_R_inv U hU_s))))
        (LinearMap.trace ℂ U (R.toLinearMap.restrict (hU_R_inv U hU_s))) 0 := by
      have h1 : HasDerivAt
          (fun t : ℝ => (t : ℂ) * LinearMap.trace ℂ U (R.toLinearMap.restrict (hU_R_inv U hU_s)))
          (LinearMap.trace ℂ U (R.toLinearMap.restrict (hU_R_inv U hU_s))) 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
          (LinearMap.trace ℂ U (R.toLinearMap.restrict (hU_R_inv U hU_s)))
      simpa [Complex.exp_zero] using h1.cexp
    have hd0' : HasDerivAt
        (fun t : ℝ => Complex.exp ((t : ℂ) *
          LinearMap.trace ℂ U (R.toLinearMap.restrict (hU_R_inv U hU_s))))
        0 0 := by
      have : (fun t : ℝ => Complex.exp ((t : ℂ) *
          LinearMap.trace ℂ U (R.toLinearMap.restrict (hU_R_inv U hU_s)))) =
          fun _ => (1 : ℂ) := funext hconst1
      rw [this]
      exact hasDerivAt_const 0 (1 : ℂ)
    exact hd0.unique hd0'
  have hR_vanish : ∀ (d : ℕ) (V : Submodule ℂ E), Module.finrank ℂ V = d →
      (∀ X ∈ s, ∀ v ∈ V, X v ∈ V) → ∀ v ∈ V, R v = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro V hdim hV_s
      by_cases hd0 : d = 0
      · subst hd0
        have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp hdim
        intro v hv
        rw [hbot, Submodule.mem_bot] at hv
        rw [hv, map_zero]
      · have hEx : ∃ k : ℕ, ∃ U : Submodule ℂ E, U ≤ V ∧ 0 < Module.finrank ℂ U ∧
            Module.finrank ℂ U = k ∧ ∀ X ∈ s, ∀ u ∈ U, X u ∈ U :=
          ⟨d, V, le_rfl, Nat.pos_of_ne_zero (hdim ▸ hd0), hdim, hV_s⟩
        classical
        let k₀ := Nat.find hEx
        obtain ⟨U, hUV, hUpos, hUk, hU_s⟩ := Nat.find_spec hEx
        have hU_min : ∀ U' : Submodule ℂ E, U' ≤ U → 0 < Module.finrank ℂ U' →
            (∀ X ∈ s, ∀ u ∈ U', X u ∈ U') → U' = U := by
          intro U' hU'U hU'pos hU'_s
          have hle : k₀ ≤ Module.finrank ℂ U' :=
            Nat.find_min' hEx ⟨U', hU'U.trans hUV, hU'pos, rfl, hU'_s⟩
          have hge : Module.finrank ℂ U' ≤ Module.finrank ℂ U := Submodule.finrank_mono hU'U
          exact Submodule.eq_of_le_of_finrank_eq hU'U (le_antisymm hge (hUk ▸ hle))
        have : Nontrivial U := Module.nontrivial_of_finrank_pos hUpos
        let RU_lin : Module.End ℂ U := R.toLinearMap.restrict (hU_R_inv U hU_s)
        obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue RU_lin
        obtain ⟨v₀, hv₀⟩ := hc.exists_hasEigenvector
        let E_eig : Submodule ℂ E := (LinearMap.ker (RU_lin - c • LinearMap.id)).map U.subtype
        have hEeig_le : E_eig ≤ U := by
          rintro x ⟨⟨u, hu⟩, _, rfl⟩; exact hu
        have hEeig_ne : E_eig ≠ ⊥ := by
          intro hbot
          have hv₀_ker : v₀ ∈ LinearMap.ker (RU_lin - c • LinearMap.id) := by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
                hv₀.apply_eq_smul, sub_self]
          have hmem : (v₀ : E) ∈ E_eig := ⟨v₀, hv₀_ker, rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          exact hv₀.2 (Subtype.ext hmem)
        have hEeig_pos : 0 < Module.finrank ℂ E_eig :=
          Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hEeig_ne)
        have hEeig_s : ∀ X ∈ s, ∀ u ∈ E_eig, X u ∈ E_eig := by
          rintro X hX _ ⟨⟨u, hu⟩, hker, rfl⟩
          refine ⟨⟨X u, hU_s X hX u hu⟩, ?_, rfl⟩
          change ((RU_lin - c • LinearMap.id : Module.End ℂ U) ⟨X u, _⟩) = 0
          have hker' : (RU_lin - c • LinearMap.id : Module.End ℂ U) ⟨u, hu⟩ = 0 := hker
          have hRu : R u = c • u := by
            have h1 := congrArg Subtype.val hker'
            simpa [RU_lin, sub_eq_zero] using h1
          apply Subtype.ext
          change R (X u) - c • X u = 0
          have hcomm : R (X u) = X (R u) := congrArg (fun T : E →L[ℂ] E => T u) (hR_comm X hX)
          rw [hcomm, hRu, map_smul, sub_self]
        have hEeig_eq : E_eig = U := hU_min E_eig hEeig_le hEeig_pos hEeig_s
        have hRU_scalar : RU_lin = c • LinearMap.id := by
          ext ⟨u, hu⟩
          have hmem : u ∈ E_eig := hEeig_eq ▸ hu
          rcases hmem with ⟨⟨u', hu'⟩, hker, heq⟩
          have hker' : (RU_lin - c • LinearMap.id : Module.End ℂ U) ⟨u', hu'⟩ = 0 := hker
          have h1 := congrArg Subtype.val hker'
          have h2 : R u' = c • u' := by simpa [RU_lin, sub_eq_zero] using h1
          have : u' = u := heq
          subst this
          exact h2
        have htr0 : LinearMap.trace ℂ U RU_lin = 0 := hU_trace_zero U hU_s
        rw [hRU_scalar, map_smul, LinearMap.trace_id, smul_eq_mul] at htr0
        have hfin_ne : (Module.finrank ℂ U : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hUpos.ne'
        have hc0 : c = 0 := (mul_eq_zero.mp htr0).resolve_right hfin_ne
        have hR_on_U : ∀ u ∈ U, R u = 0 := by
          intro u hu
          have := congrArg (fun f : Module.End ℂ U => (f ⟨u, hu⟩ : E)) hRU_scalar
          simpa [RU_lin, hc0] using this
        let V' : Submodule ℂ E := Uᗮ ⊓ V
        have hV'_s : ∀ X ∈ s, ∀ v ∈ V', X v ∈ V' := by
          intro X hX v ⟨hvU, hvV⟩
          refine ⟨?_, hV_s X hX v hvV⟩
          change X v ∈ Uᗮ
          have hvU' : v ∈ Uᗮ := hvU
          rw [Submodule.mem_orthogonal] at hvU' ⊢
          intro u hu
          have h1 : inner ℂ u (X v) = inner ℂ (X.adjoint u) v :=
            (ContinuousLinearMap.adjoint_inner_left X v u).symm
          rw [h1, hskew X hX, neg_apply, inner_neg_left,
              hvU' (X u) (hU_s X hX u hu), neg_zero]
        have hV'_lt : Module.finrank ℂ V' < d := by
          have hdisj : U ⊓ V' = ⊥ := by
            rw [eq_bot_iff]
            intro x ⟨hxU, hxUorth, _⟩
            rw [Submodule.mem_bot]
            have h0 := hxUorth x hxU
            exact inner_self_eq_zero.mp h0
          have hsup_le : U ⊔ V' ≤ V := sup_le hUV inf_le_right
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq U V'
          rw [hdisj, finrank_bot, add_zero] at hsum
          have hle : Module.finrank ℂ ↥(U ⊔ V') ≤ d := hdim ▸ Submodule.finrank_mono hsup_le
          omega
        have hR_on_V' : ∀ v ∈ V', R v = 0 := ih (Module.finrank ℂ V') hV'_lt V' rfl hV'_s
        intro v hv
        have : CompleteSpace U := (Submodule.closed_of_finiteDimensional U).completeSpace_coe
        let u : E := (U.starProjection v : E)
        let w : E := v - u
        have huU : u ∈ U := Submodule.starProjection_apply_mem U v
        have hwU : w ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal v
        have hwV : w ∈ V := V.sub_mem hv (hUV huU)
        have hvw : v = u + w := by simp [w]
        rw [hvw, map_add, hR_on_U u huU, hR_on_V' w ⟨hwU, hwV⟩, add_zero]
  have hR0 : R = 0 := by
    ext v
    exact hR_vanish (Module.finrank ℂ E) ⊤ (finrank_top ℂ E) (fun _ _ _ _ => trivial) v trivial
  have hWP : W = P := sub_eq_zero.mp hR0
  rwa [hWP]

/-! ### Section 5: Quantitative Exponential Bounds and Cartan's Local Log Lemma -/

lemma norm_op_pow_le (X : E →L[ℂ] E) : ∀ n : ℕ, ‖X ^ n‖ ≤ ‖X‖ ^ n
  | 0 => by
    rw [pow_zero, pow_zero]
    change ‖ContinuousLinearMap.id ℂ E‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_op_pow_le X n) (norm_nonneg X))

lemma hasSum_real_exp (x : ℝ) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * x ^ n) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa [div_eq_inv_mul, mul_comm] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x

lemma norm_exp_le (X : E →L[ℂ] E) : ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  have hsum : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • X ^ n) (NormedSpace.exp X) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) X
  have hnsum : Summable fun n : ℕ => ‖(n.factorial : ℝ)⁻¹ • X ^ n‖ := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.norm_expSeries_summable (𝕂 := ℝ) X
  have hexp_sum := hasSum_real_exp ‖X‖
  rw [← hsum.tsum_eq, ← hexp_sum.tsum_eq]
  refine (norm_tsum_le_tsum_norm hnsum).trans ?_
  refine hnsum.tsum_le_tsum (fun n => ?_) hexp_sum.summable
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_op_pow_le X n) (by positivity)

lemma norm_exp_sub_one_le (X : E →L[ℂ] E) :
    ‖NormedSpace.exp X - 1‖ ≤ ‖X‖ * Real.exp ‖X‖ := by
  have hsum : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • X ^ n) (NormedSpace.exp X) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) X
  have hnsum : Summable fun n : ℕ => ‖(n.factorial : ℝ)⁻¹ • X ^ n‖ := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.norm_expSeries_summable (𝕂 := ℝ) X
  have htsum_eq : NormedSpace.exp X - 1 =
      ∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ • X ^ (n + 1) := by
    have h0 := hsum.summable.tsum_eq_zero_add
    rw [hsum.tsum_eq] at h0
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul] at h0
    exact sub_eq_of_eq_add' h0
  have hnsum_shift : Summable fun n : ℕ => ‖((n + 1).factorial : ℝ)⁻¹ • X ^ (n + 1)‖ :=
    (summable_nat_add_iff 1).mpr hnsum
  have hexp_sum : HasSum (fun n : ℕ => ‖X‖ * ((n.factorial : ℝ)⁻¹ * ‖X‖ ^ n))
      (‖X‖ * Real.exp ‖X‖) := (hasSum_real_exp ‖X‖).mul_left ‖X‖
  rw [htsum_eq, ← hexp_sum.tsum_eq]
  refine (norm_tsum_le_tsum_norm hnsum_shift).trans ?_
  refine hnsum_shift.tsum_le_tsum (fun n => ?_) hexp_sum.summable
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : ‖X ^ (n + 1)‖ ≤ ‖X‖ ^ (n + 1) := norm_op_pow_le X (n + 1)
  have hfac : ((n + 1).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  calc ((n + 1).factorial : ℝ)⁻¹ * ‖X ^ (n + 1)‖
      ≤ ((n + 1).factorial : ℝ)⁻¹ * ‖X‖ ^ (n + 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ (n.factorial : ℝ)⁻¹ * ‖X‖ ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = ‖X‖ * ((n.factorial : ℝ)⁻¹ * ‖X‖ ^ n) := by rw [pow_succ]; ring

lemma norm_pow_sub_pow_le (X Y : E →L[ℂ] E) (r : ℝ) (hr : 0 ≤ r) (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r) :
    ∀ k : ℕ, 1 ≤ k → ‖X ^ k - Y ^ k‖ ≤ (k : ℝ) * r ^ (k - 1) * ‖X - Y‖ := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ j =>
      have hdecomp : X ^ (j + 2) - Y ^ (j + 2) =
          X ^ (j + 1) * (X - Y) + (X ^ (j + 1) - Y ^ (j + 1)) * Y := by noncomm_ring
      rw [hdecomp]
      have h1 : ‖X ^ (j + 1) * (X - Y)‖ ≤ r ^ (j + 1) * ‖X - Y‖ := by
        calc ‖X ^ (j + 1) * (X - Y)‖ ≤ ‖X ^ (j + 1)‖ * ‖X - Y‖ := norm_mul_le _ _
          _ ≤ ‖X‖ ^ (j + 1) * ‖X - Y‖ :=
            mul_le_mul_of_nonneg_right (norm_op_pow_le X (j + 1)) (norm_nonneg _)
          _ ≤ r ^ (j + 1) * ‖X - Y‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hX _) (norm_nonneg _)
      have h2 : ‖(X ^ (j + 1) - Y ^ (j + 1)) * Y‖ ≤ ((j + 1 : ℕ) : ℝ) * r ^ (j + 1) * ‖X - Y‖ := by
        have hih := ih (Nat.succ_pos j)
        simp only [Nat.add_sub_cancel] at hih
        calc ‖(X ^ (j + 1) - Y ^ (j + 1)) * Y‖ ≤ ‖X ^ (j + 1) - Y ^ (j + 1)‖ * ‖Y‖ :=
              norm_mul_le _ _
          _ ≤ (((j + 1 : ℕ) : ℝ) * r ^ j * ‖X - Y‖) * r :=
              mul_le_mul hih hY (norm_nonneg _) (by positivity)
          _ = ((j + 1 : ℕ) : ℝ) * r ^ (j + 1) * ‖X - Y‖ := by rw [pow_succ]; ring
      calc ‖X ^ (j + 1) * (X - Y) + (X ^ (j + 1) - Y ^ (j + 1)) * Y‖
          ≤ ‖X ^ (j + 1) * (X - Y)‖ + ‖(X ^ (j + 1) - Y ^ (j + 1)) * Y‖ := norm_add_le _ _
        _ ≤ r ^ (j + 1) * ‖X - Y‖ + ((j + 1 : ℕ) : ℝ) * r ^ (j + 1) * ‖X - Y‖ := add_le_add h1 h2
        _ = ((j + 2 : ℕ) : ℝ) * r ^ (j + 1) * ‖X - Y‖ := by push_cast; ring

lemma frobNorm_pow_sub_pow_le (X Y : E →L[ℂ] E) (r : ℝ) (hr : 0 ≤ r) (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r) :
    ∀ k : ℕ, 1 ≤ k → frobNorm (X ^ k - Y ^ k) ≤ (k : ℝ) * r ^ (k - 1) * frobNorm (X - Y) := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ j =>
      have hdecomp : X ^ (j + 2) - Y ^ (j + 2) =
          X ^ (j + 1) * (X - Y) + (X ^ (j + 1) - Y ^ (j + 1)) * Y := by noncomm_ring
      rw [hdecomp]
      have h1 : frobNorm (X ^ (j + 1) * (X - Y)) ≤ r ^ (j + 1) * frobNorm (X - Y) := by
        calc frobNorm (X ^ (j + 1) * (X - Y)) ≤ ‖X ^ (j + 1)‖ * frobNorm (X - Y) :=
              frobNorm_mul_le _ _
          _ ≤ ‖X‖ ^ (j + 1) * frobNorm (X - Y) :=
              mul_le_mul_of_nonneg_right (norm_op_pow_le X (j + 1)) (frobNorm_nonneg _)
          _ ≤ r ^ (j + 1) * frobNorm (X - Y) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hX _) (frobNorm_nonneg _)
      have h2 : frobNorm ((X ^ (j + 1) - Y ^ (j + 1)) * Y) ≤
          ((j + 1 : ℕ) : ℝ) * r ^ (j + 1) * frobNorm (X - Y) := by
        have hih := ih (Nat.succ_pos j)
        simp only [Nat.add_sub_cancel] at hih
        have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) * r ^ j * frobNorm (X - Y) :=
          mul_nonneg (by positivity) (frobNorm_nonneg _)
        calc frobNorm ((X ^ (j + 1) - Y ^ (j + 1)) * Y)
            ≤ frobNorm (X ^ (j + 1) - Y ^ (j + 1)) * ‖Y‖ := frobNorm_mul_right_le _ _
          _ ≤ (((j + 1 : ℕ) : ℝ) * r ^ j * frobNorm (X - Y)) * r :=
              mul_le_mul hih hY (norm_nonneg _) hnn
          _ = ((j + 1 : ℕ) : ℝ) * r ^ (j + 1) * frobNorm (X - Y) := by rw [pow_succ]; ring
      calc frobNorm (X ^ (j + 1) * (X - Y) + (X ^ (j + 1) - Y ^ (j + 1)) * Y)
          ≤ frobNorm (X ^ (j + 1) * (X - Y)) + frobNorm ((X ^ (j + 1) - Y ^ (j + 1)) * Y) :=
            frobNorm_add_le _ _
        _ ≤ r ^ (j + 1) * frobNorm (X - Y) + ((j + 1 : ℕ) : ℝ) * r ^ (j + 1) * frobNorm (X - Y) :=
            add_le_add h1 h2
        _ = ((j + 2 : ℕ) : ℝ) * r ^ (j + 1) * frobNorm (X - Y) := by push_cast; ring

lemma norm_exp_add_sub_exp_sub_le {U V : E →L[ℂ] E} (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    ‖NormedSpace.exp (U + V) - NormedSpace.exp U - V‖ ≤
      Real.exp 2 * ((‖U‖ + ‖V‖) * ‖V‖) := by
  have hsum1 : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (U + V) ^ n) (NormedSpace.exp (U + V)) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (U + V)
  have hsum2 : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • U ^ n) (NormedSpace.exp U) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) U
  have hdiff_sum : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • ((U + V) ^ n - U ^ n))
      (NormedSpace.exp (U + V) - NormedSpace.exp U) := by
    simpa [smul_sub] using hsum1.sub hsum2
  have hdiff_tail : NormedSpace.exp (U + V) - NormedSpace.exp U - V =
      ∑' n : ℕ, ((n + 2).factorial : ℝ)⁻¹ • ((U + V) ^ (n + 2) - U ^ (n + 2)) := by
    have h0 := hdiff_sum.summable.tsum_eq_zero_add
    have h1 := ((summable_nat_add_iff 1).mpr hdiff_sum.summable).tsum_eq_zero_add
    rw [hdiff_sum.tsum_eq, h1] at h0
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, sub_self, smul_zero, zero_add,
      Nat.factorial_one, pow_one, add_sub_cancel_left, one_smul] at h0
    exact sub_eq_of_eq_add' h0
  have hnsum_diff : Summable fun n : ℕ =>
      ‖((n + 2).factorial : ℝ)⁻¹ • ((U + V) ^ (n + 2) - U ^ (n + 2))‖ := by
    have hs1 : Summable fun n : ℕ => ‖(n.factorial : ℝ)⁻¹ • (U + V) ^ n‖ := by
      simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.norm_expSeries_summable (𝕂 := ℝ) (U + V)
    have hs2 : Summable fun n : ℕ => ‖(n.factorial : ℝ)⁻¹ • U ^ n‖ := by
      simpa [NormedSpace.expSeries_apply_eq] using
        NormedSpace.norm_expSeries_summable (𝕂 := ℝ) U
    have hs : Summable fun n : ℕ => ‖(n.factorial : ℝ)⁻¹ • ((U + V) ^ n - U ^ n)‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hs1.add hs2)
      rw [smul_sub]
      exact norm_sub_le _ _
    exact (summable_nat_add_iff 2).mpr hs
  have hexp2 : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * (2 : ℝ) ^ n) * ((‖U‖ + ‖V‖) * ‖V‖))
      (Real.exp 2 * ((‖U‖ + ‖V‖) * ‖V‖)) := (hasSum_real_exp 2).mul_right _
  rw [hdiff_tail, ← hexp2.tsum_eq]
  refine (norm_tsum_le_tsum_norm hnsum_diff).trans ?_
  refine hnsum_diff.tsum_le_tsum (fun n => ?_) hexp2.summable
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hr : 0 ≤ ‖U‖ + ‖V‖ := by positivity
  have hUV : ‖U + V‖ ≤ ‖U‖ + ‖V‖ := norm_add_le U V
  have hUle : ‖U‖ ≤ ‖U‖ + ‖V‖ := le_add_of_nonneg_right (norm_nonneg V)
  have hpow := norm_pow_sub_pow_le (U + V) U (‖U‖ + ‖V‖) hr hUV hUle (n + 2) (by omega)
  rw [add_sub_cancel_left] at hpow
  have hfac : ((n + 2).factorial : ℝ)⁻¹ * ((n + 2 : ℕ) : ℝ) = ((n + 1).factorial : ℝ)⁻¹ := by
    have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ (n + 1), Nat.cast_mul, mul_inv]
    field_simp
  have hfac_le : ((n + 1).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have h2pow : (‖U‖ + ‖V‖) ^ n ≤ (2 : ℝ) ^ n :=
    pow_le_pow_left₀ hr (by linarith) n
  calc ((n + 2).factorial : ℝ)⁻¹ * ‖(U + V) ^ (n + 2) - U ^ (n + 2)‖
      ≤ ((n + 2).factorial : ℝ)⁻¹ * (((n + 2 : ℕ) : ℝ) * (‖U‖ + ‖V‖) ^ (n + 1) * ‖V‖) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (((n + 2).factorial : ℝ)⁻¹ * ((n + 2 : ℕ) : ℝ)) * (‖U‖ + ‖V‖) ^ n * ((‖U‖ + ‖V‖) * ‖V‖) := by
        rw [pow_succ]; ring
    _ = ((n + 1).factorial : ℝ)⁻¹ * (‖U‖ + ‖V‖) ^ n * ((‖U‖ + ‖V‖) * ‖V‖) := by rw [hfac]
    _ ≤ (n.factorial : ℝ)⁻¹ * (2 : ℝ) ^ n * ((‖U‖ + ‖V‖) * ‖V‖) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul hfac_le h2pow (by positivity) (by positivity)

lemma norm_exp_neg_mul_exp_add_sub_le {U V : E →L[ℂ] E} (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) :
    ‖NormedSpace.exp (-U) * NormedSpace.exp (U + V) - (1 + V)‖ ≤
      Real.exp 1 * (Real.exp 2 + 1) * (‖U‖ + ‖V‖) * ‖V‖ := by
  have htail_bound := norm_exp_add_sub_exp_sub_le hU hV
  have hdecomp : NormedSpace.exp (-U) * NormedSpace.exp (U + V) - (1 + V) =
      NormedSpace.exp (-U) * (NormedSpace.exp (U + V) - NormedSpace.exp U - V) +
        (NormedSpace.exp (-U) - 1) * V := by
    have h1 := exp_neg_mul_exp U
    rw [mul_sub, mul_sub, h1, sub_mul, one_mul]
    abel
  rw [hdecomp]
  have heU : ‖NormedSpace.exp (-U)‖ ≤ Real.exp 1 := by
    calc ‖NormedSpace.exp (-U)‖ ≤ Real.exp ‖-U‖ := norm_exp_le (-U)
      _ = Real.exp ‖U‖ := by rw [norm_neg]
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hU
  have heU1 : ‖NormedSpace.exp (-U) - 1‖ ≤ Real.exp 1 * ‖U‖ := by
    calc ‖NormedSpace.exp (-U) - 1‖ ≤ ‖-U‖ * Real.exp ‖-U‖ := norm_exp_sub_one_le (-U)
      _ = ‖U‖ * Real.exp ‖U‖ := by rw [norm_neg]
      _ ≤ ‖U‖ * Real.exp 1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hU) (norm_nonneg U)
      _ = Real.exp 1 * ‖U‖ := mul_comm _ _
  have hterm1 : ‖NormedSpace.exp (-U) * (NormedSpace.exp (U + V) - NormedSpace.exp U - V)‖ ≤
      Real.exp 1 * (Real.exp 2 * ((‖U‖ + ‖V‖) * ‖V‖)) :=
    (norm_mul_le _ _).trans (mul_le_mul heU htail_bound (norm_nonneg _) (by positivity))
  have hterm2 : ‖(NormedSpace.exp (-U) - 1) * V‖ ≤ Real.exp 1 * ((‖U‖ + ‖V‖) * ‖V‖) := by
    calc ‖(NormedSpace.exp (-U) - 1) * V‖ ≤ ‖NormedSpace.exp (-U) - 1‖ * ‖V‖ := norm_mul_le _ _
      _ ≤ (Real.exp 1 * ‖U‖) * ‖V‖ := mul_le_mul_of_nonneg_right heU1 (norm_nonneg V)
      _ ≤ Real.exp 1 * ((‖U‖ + ‖V‖) * ‖V‖) := by
        have hle : ‖U‖ ≤ ‖U‖ + ‖V‖ := le_add_of_nonneg_right (norm_nonneg V)
        have h1 : ‖U‖ * ‖V‖ ≤ (‖U‖ + ‖V‖) * ‖V‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg V)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
  calc ‖NormedSpace.exp (-U) * (NormedSpace.exp (U + V) - NormedSpace.exp U - V) +
          (NormedSpace.exp (-U) - 1) * V‖
      ≤ ‖NormedSpace.exp (-U) * (NormedSpace.exp (U + V) - NormedSpace.exp U - V)‖ +
          ‖(NormedSpace.exp (-U) - 1) * V‖ := norm_add_le _ _
    _ ≤ Real.exp 1 * (Real.exp 2 * ((‖U‖ + ‖V‖) * ‖V‖)) + Real.exp 1 * ((‖U‖ + ‖V‖) * ‖V‖) :=
        add_le_add hterm1 hterm2
    _ = Real.exp 1 * (Real.exp 2 + 1) * (‖U‖ + ‖V‖) * ‖V‖ := by ring

/-- Helper for Cartan's lemma: `localLog (exp (-U m) * exp (U m + V m))` is `V m + o(‖V m‖_F)`. -/
lemma cartan_log_approx {U V u : ℕ → (E →L[ℂ] E)}
    (hU_tend : Tendsto U atTop (𝓝 0))
    (hV_tend : Tendsto V atTop (𝓝 0))
    (hV_pos : ∀ m, 0 < frobNorm (V m))
    (hev_exp : ∀ᶠ m in atTop, NormedSpace.exp (U m + V m) = u m)
    (hh_tend : Tendsto (fun m => NormedSpace.exp (-U m) * u m) atTop (𝓝 1)) :
    Tendsto (fun m => (frobNorm (V m))⁻¹ • (localLog E (NormedSpace.exp (-U m) * u m) - V m))
      atTop (𝓝 0) := by
  let h : ℕ → (E →L[ℂ] E) := fun m => NormedSpace.exp (-U m) * u m
  let Y : ℕ → (E →L[ℂ] E) := fun m => localLog E (h m)
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hfderiv := (localLog_hasStrictFDerivAt_one (E := E)).hasFDerivAt.isLittleO
  rw [Asymptotics.isLittleO_iff] at hfderiv
  have hsmall_L : ∀ᶠ z in 𝓝 (1 : E →L[ℂ] E),
      ‖localLog E z - (z - 1)‖ ≤ (ε / 4) * ‖z - 1‖ := by
    have h0 := hfderiv (c := ε / 4) (by linarith)
    filter_upwards [h0] with z hz
    simpa [localLog_one] using hz
  have hev_L : ∀ᶠ m in atTop, ‖Y m - (h m - 1)‖ ≤ (ε / 4) * ‖h m - 1‖ :=
    hh_tend.eventually hsmall_L
  have hev_U1 : ∀ᶠ m in atTop, ‖U m‖ ≤ 1 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hU_tend).eventually (Iic_mem_nhds zero_lt_one)
  have hev_V1 : ∀ᶠ m in atTop, ‖V m‖ ≤ 1 :=
    (tendsto_zero_iff_norm_tendsto_zero.mp hV_tend).eventually (Iic_mem_nhds zero_lt_one)
  let C := Real.exp 1 * (Real.exp 2 + 1)
  have hev_UV : ∀ᶠ m in atTop, C * (‖U m‖ + ‖V m‖) ≤ min (ε / 4) 1 := by
    have hsum_tend : Tendsto (fun m => C * (‖U m‖ + ‖V m‖)) atTop (𝓝 0) := by
      have h1 := (tendsto_zero_iff_norm_tendsto_zero.mp hU_tend).add
        (tendsto_zero_iff_norm_tendsto_zero.mp hV_tend)
      simpa using h1.const_mul C
    exact hsum_tend.eventually (Iic_mem_nhds (lt_min (by linarith) zero_lt_one))
  have hev_all : ∀ᶠ m in atTop, dist ‖(frobNorm (V m))⁻¹ • (Y m - V m)‖ 0 < ε := by
    filter_upwards [hev_exp, hev_L, hev_U1, hev_V1, hev_UV] with m hm_exp hm_L hm_U1 hm_V1 hm_UV
    have hh_eq : h m - (1 + V m) =
        NormedSpace.exp (-U m) * NormedSpace.exp (U m + V m) - (1 + V m) := by
      simp [h, hm_exp]
    have h1 : ‖h m - 1 - V m‖ ≤ C * (‖U m‖ + ‖V m‖) * ‖V m‖ := by
      have hsub : h m - 1 - V m = h m - (1 + V m) := by abel
      rw [hsub, hh_eq]
      exact norm_exp_neg_mul_exp_add_sub_le hm_U1 hm_V1
    have h1' : ‖h m - 1 - V m‖ ≤ (ε / 4) * frobNorm (V m) := by
      calc ‖h m - 1 - V m‖ ≤ C * (‖U m‖ + ‖V m‖) * ‖V m‖ := h1
        _ ≤ (ε / 4) * ‖V m‖ :=
            mul_le_mul_of_nonneg_right (hm_UV.trans (min_le_left _ _)) (norm_nonneg _)
        _ ≤ (ε / 4) * frobNorm (V m) :=
            mul_le_mul_of_nonneg_left (norm_le_frobNorm (V m)) (by linarith)
    have hh1 : ‖h m - 1‖ ≤ 2 * frobNorm (V m) := by
      have hle1 : ‖h m - 1 - V m‖ ≤ frobNorm (V m) := by
        calc ‖h m - 1 - V m‖ ≤ C * (‖U m‖ + ‖V m‖) * ‖V m‖ := h1
          _ ≤ 1 * ‖V m‖ :=
              mul_le_mul_of_nonneg_right (hm_UV.trans (min_le_right _ _)) (norm_nonneg _)
          _ = ‖V m‖ := one_mul _
          _ ≤ frobNorm (V m) := norm_le_frobNorm (V m)
      have hsplit : h m - 1 = (h m - 1 - V m) + V m := by abel
      rw [hsplit]
      calc ‖(h m - 1 - V m) + V m‖ ≤ ‖h m - 1 - V m‖ + ‖V m‖ := norm_add_le _ _
        _ ≤ frobNorm (V m) + frobNorm (V m) := add_le_add hle1 (norm_le_frobNorm (V m))
        _ = 2 * frobNorm (V m) := by ring
    have h2 : ‖Y m - V m‖ ≤ (3 * ε / 4) * frobNorm (V m) := by
      have hsplit : Y m - V m = (Y m - (h m - 1)) + (h m - 1 - V m) := by abel
      rw [hsplit]
      calc ‖(Y m - (h m - 1)) + (h m - 1 - V m)‖
          ≤ ‖Y m - (h m - 1)‖ + ‖h m - 1 - V m‖ := norm_add_le _ _
        _ ≤ (ε / 4) * ‖h m - 1‖ + (ε / 4) * frobNorm (V m) := add_le_add hm_L h1'
        _ ≤ (ε / 4) * (2 * frobNorm (V m)) + (ε / 4) * frobNorm (V m) := by gcongr
        _ = (3 * ε / 4) * frobNorm (V m) := by ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hV_pos m))]
    have hVp := hV_pos m
    calc (frobNorm (V m))⁻¹ * ‖Y m - V m‖
        ≤ (frobNorm (V m))⁻¹ * ((3 * ε / 4) * frobNorm (V m)) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hVp.le)
      _ = 3 * ε / 4 := by field_simp
      _ < ε := by linarith
  exact eventually_atTop.mp hev_all

/-- Helper for Cartan's lemma: integer powers of `h m = exp (Y m) ∈ KSet s` along a sequence with
`(r m)⁻¹ • Y m → W` and `r m → 0⁺` yield `exp (t • W) ∈ KSet s` for all `t : ℝ`. -/
lemma cartan_ray_in_KSet {s : Submodule ℝ (E →L[ℂ] E)}
    (hskew : ∀ X ∈ s, X.adjoint = -X)
    {h Y : ℕ → (E →L[ℂ] E)} {r : ℕ → ℝ} {W : E →L[ℂ] E}
    (hh_K : ∀ m, h m ∈ KSet s)
    (hr_pos : ∀ m, 0 < r m)
    (hr_tend : Tendsto r atTop (𝓝 0))
    (hev_expY : ∀ᶠ m in atTop, NormedSpace.exp (Y m) = h m)
    (hev_skewY : ∀ᶠ m in atTop, (Y m).adjoint = -Y m)
    (hY_dir_tend : Tendsto (fun m => (r m)⁻¹ • Y m) atTop (𝓝 W))
    (t : ℝ) :
    NormedSpace.exp (t • W) ∈ KSet s := by
  let z : ℕ → ℤ := fun m => ⌊t / r m⌋
  have hz_mul_tend : Tendsto (fun m => (z m : ℝ) * r m) atTop (𝓝 t) := by
    have hbound : ∀ m, ‖(z m : ℝ) * r m - t‖ ≤ r m := by
      intro m
      have hVp := hr_pos m
      have hle : (z m : ℝ) ≤ t / r m := Int.floor_le _
      have hlt : t / r m < (z m : ℝ) + 1 := Int.lt_floor_add_one _
      have h1 : (z m : ℝ) * r m ≤ t := (le_div_iff₀ hVp).mp hle
      have h2 : t < ((z m : ℝ) + 1) * r m := (div_lt_iff₀ hVp).mp hlt
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun m => norm_nonneg _) hbound hr_tend
  have harg_tend : Tendsto (fun m => (z m : ℝ) • Y m) atTop (𝓝 (t • W)) := by
    have h1 := hz_mul_tend.smul hY_dir_tend
    refine h1.congr fun m => ?_
    have hne : r m ≠ 0 := (hr_pos m).ne'
    rw [smul_smul]
    congr 1
    field_simp
  have hexp_tend : Tendsto (fun m => NormedSpace.exp ((z m : ℝ) • Y m))
      atTop (𝓝 (NormedSpace.exp (t • W))) :=
    (continuous_exp_op.tendsto _).comp harg_tend
  have hpow_mem : ∀ (k : ℕ) (a : E →L[ℂ] E), a ∈ KSet s → a ^ k ∈ KSet s := by
    intro k a ha
    induction k with
    | zero => simpa using one_mem_KSet s
    | succ k ih => rw [pow_succ]; exact mul_mem_KSet ih ha
  have hev_mem : ∀ᶠ m in atTop, NormedSpace.exp ((z m : ℝ) • Y m) ∈ KSet s := by
    filter_upwards [hev_expY, hev_skewY] with m hm_exp hm_skew
    by_cases hzn : 0 ≤ z m
    · have hz_eq : (z m : ℝ) = ((z m).toNat : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hzn).symm
      rw [hz_eq, Nat.cast_smul_eq_nsmul ℝ, exp_nsmul', hm_exp]
      exact hpow_mem _ _ (hh_K m)
    · have hzn' : 0 ≤ -z m := by omega
      have h1 : ((-z m).toNat : ℤ) = -z m := Int.toNat_of_nonneg hzn'
      have h2 : ((-z m).toNat : ℝ) = -(z m : ℝ) := by exact_mod_cast h1
      have hz_eq : (z m : ℝ) • Y m = (-z m).toNat • (-Y m) := by
        rw [← Nat.cast_smul_eq_nsmul ℝ, h2, neg_smul, smul_neg, neg_neg]
      rw [hz_eq, exp_nsmul']
      have hadj_h : NormedSpace.exp (-Y m) = (h m).adjoint := by
        rw [← hm_skew, ← adjoint_exp_eq, hm_exp]
      rw [hadj_h]
      exact hpow_mem _ _ (adjoint_mem_KSet hskew (hh_K m))
  exact isClosed_closure.mem_of_tendsto hexp_tend hev_mem

/-- Cartan's local logarithm lemma: elements of `KSet s` sufficiently close to `1` have their
`localLog` in `s`. -/
lemma cartan_local_log {s : Submodule ℝ (E →L[ℂ] E)}
    (hskew : ∀ X ∈ s, X.adjoint = -X)
    (hbr : ∀ X ∈ s, ∀ Y ∈ s, X * Y - Y * X ∈ s)
    (hss : derivedSub s = s) :
    ∀ᶠ u in 𝓝 (1 : E →L[ℂ] E), u ∈ KSet s → localLog E u ∈ s := by
  by_contra hnot
  rw [Metric.eventually_nhds_iff] at hnot
  push Not at hnot
  have hex : ∀ m : ℕ, ∃ u : E →L[ℂ] E,
      dist u 1 < ((m + 1 : ℕ) : ℝ)⁻¹ ∧ u ∈ KSet s ∧ localLog E u ∉ s := fun m =>
    hnot (((m + 1 : ℕ) : ℝ)⁻¹) (by positivity)
  choose u hu_dist hu_K hu_not_s using hex
  have hu_tend : Tendsto u atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => (hu_dist n).trans ?_⟩
    have hle : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact hle.trans_lt (by simpa [one_div] using hN)
  let X : ℕ → (E →L[ℂ] E) := fun m => localLog E (u m)
  let U : ℕ → (E →L[ℂ] E) := fun m => frobProj s (X m)
  let V : ℕ → (E →L[ℂ] E) := fun m => X m - U m
  have hX_tend : Tendsto X atTop (𝓝 0) := by
    rw [← localLog_one (E := E)]
    exact (localLog_hasStrictFDerivAt_one (E := E)).continuousAt.tendsto.comp hu_tend
  have hX_frob_tend : Tendsto (fun m => frobNorm (X m)) atTop (𝓝 0) := by
    have h0 : frobNorm (0 : E →L[ℂ] E) = 0 := (frobNorm_eq_zero 0).mpr rfl
    rw [← h0]
    exact (frobNorm_continuous.tendsto 0).comp hX_tend
  have hU_frob_tend : Tendsto (fun m => frobNorm (U m)) atTop (𝓝 0) :=
    squeeze_zero (fun m => frobNorm_nonneg _) (fun m => frobNorm_proj_le s (X m)) hX_frob_tend
  have hU_tend : Tendsto U atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun m => norm_nonneg _) (fun m => norm_le_frobNorm (U m)) hU_frob_tend
  have hV_tend : Tendsto V atTop (𝓝 0) := by
    simpa [V] using hX_tend.sub hU_tend
  have hV_frob_tend : Tendsto (fun m => frobNorm (V m)) atTop (𝓝 0) := by
    have h0 : frobNorm (0 : E →L[ℂ] E) = 0 := (frobNorm_eq_zero 0).mpr rfl
    rw [← h0]
    exact (frobNorm_continuous.tendsto 0).comp hV_tend
  have hV_ne : ∀ m, V m ≠ 0 := by
    intro m h0
    have hXU : X m = U m := sub_eq_zero.mp h0
    exact hu_not_s m (by change X m ∈ s; rw [hXU]; exact frobProj_mem s (X m))
  have hV_pos : ∀ m, 0 < frobNorm (V m) := fun m =>
    lt_of_le_of_ne (frobNorm_nonneg _) (Ne.symm (mt (frobNorm_eq_zero _).mp (hV_ne m)))
  let h : ℕ → (E →L[ℂ] E) := fun m => NormedSpace.exp (-U m) * u m
  let Y : ℕ → (E →L[ℂ] E) := fun m => localLog E (h m)
  have hh_K : ∀ m, h m ∈ KSet s := fun m =>
    mul_mem_KSet (exp_mem_KSet (s.neg_mem (frobProj_mem s (X m)))) (hu_K m)
  have hh_tend : Tendsto h atTop (𝓝 1) := by
    have h1 : Tendsto (fun m => NormedSpace.exp (-U m)) atTop (𝓝 1) := by
      rw [← NormedSpace.exp_zero (𝔸 := E →L[ℂ] E)]
      exact (continuous_exp_op.tendsto 0).comp (by simpa using hU_tend.neg)
    simpa [h] using h1.mul hu_tend
  have hev_expUV : ∀ᶠ m in atTop, NormedSpace.exp (U m + V m) = u m := by
    filter_upwards [hu_tend.eventually (localLog_eventually_right_inv (E := E))] with m hm
    have hUV : U m + V m = X m := by simp [V]
    rw [hUV]; exact hm
  have hev_expY : ∀ᶠ m in atTop, NormedSpace.exp (Y m) = h m :=
    hh_tend.eventually (localLog_eventually_right_inv (E := E))
  have hev_skewX : ∀ᶠ m in atTop, (X m).adjoint = -X m := by
    filter_upwards [hu_tend.eventually (localLog_skew_eventually (E := E))] with m hm
    exact hm (KSet_subset_unitary hskew (hu_K m))
  have hev_skewY : ∀ᶠ m in atTop, (Y m).adjoint = -Y m := by
    filter_upwards [hh_tend.eventually (localLog_skew_eventually (E := E))] with m hm
    exact hm (KSet_subset_unitary hskew (hh_K m))
  have hYV_tend : Tendsto (fun m => (frobNorm (V m))⁻¹ • (Y m - V m)) atTop (𝓝 0) :=
    cartan_log_approx hU_tend hV_tend hV_pos hev_expUV hh_tend
  let S_orth : Set (E →L[ℂ] E) := {W | frobNorm W = 1 ∧ ∀ Z ∈ s, frobInner W Z = 0}
  have hS_compact : IsCompact S_orth := by
    have hcl1 : IsClosed {W : E →L[ℂ] E | frobNorm W = 1} :=
      isClosed_eq frobNorm_continuous continuous_const
    have hcl2 : IsClosed {W : E →L[ℂ] E | ∀ Z ∈ s, frobInner W Z = 0} := by
      have heq : {W : E →L[ℂ] E | ∀ Z ∈ s, frobInner W Z = 0} =
          ⋂ Z : s, {W : E →L[ℂ] E | frobInner W Z.1 = 0} := by
        ext W; simp
      rw [heq]
      refine isClosed_iInter fun Z => isClosed_eq
        (frobInner_continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
    have hbdd : Bornology.IsBounded S_orth := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun W hW => ?_⟩
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_frobNorm W).trans_eq hW.1
    exact Metric.isCompact_of_isClosed_isBounded (hcl1.inter hcl2) hbdd
  let w : ℕ → (E →L[ℂ] E) := fun m => (frobNorm (V m))⁻¹ • V m
  have hw_mem : ∀ m, w m ∈ S_orth := by
    intro m
    refine ⟨?_, ?_⟩
    · rw [frobNorm_smul, abs_of_pos (inv_pos.mpr (hV_pos m)), inv_mul_cancel₀ (hV_pos m).ne']
    · intro Z hZ
      rw [frobInner_smul_left, frobProj_sub_orth s (X m) Z hZ, mul_zero]
  obtain ⟨W, hW_S, φ, hφ_mono, hw_tend⟩ := hS_compact.tendsto_subseq hw_mem
  have hW_skew : W.adjoint = -W := by
    have hev_wskew : ∀ᶠ m in atTop, (w (φ m)).adjoint = -w (φ m) := by
      filter_upwards [(hφ_mono.tendsto_atTop).eventually hev_skewX] with m hm
      have hUskew : (U (φ m)).adjoint = -U (φ m) := hskew _ (frobProj_mem s (X (φ m)))
      have hVskew : (V (φ m)).adjoint = -V (φ m) := by
        dsimp [V]
        rw [map_sub, hm, hUskew]; abel
      dsimp [w]
      rw [adjoint_real_smul, hVskew, smul_neg]
    have hL : Tendsto (fun m => (w (φ m)).adjoint) atTop (𝓝 W.adjoint) :=
      (ContinuousLinearMap.adjoint.continuous.tendsto W).comp hw_tend
    have hR : Tendsto (fun m => -w (φ m)) atTop (𝓝 (-W)) :=
      (continuous_neg.tendsto W).comp hw_tend
    exact tendsto_nhds_unique hL (hR.congr' (hev_wskew.mono fun m hm => hm.symm))
  have hY_dir_tend : Tendsto (fun m => (frobNorm (V (φ m)))⁻¹ • Y (φ m)) atTop (𝓝 W) := by
    have hdiff := hYV_tend.comp hφ_mono.tendsto_atTop
    have hsum := hw_tend.add hdiff
    rw [add_zero] at hsum
    refine hsum.congr fun m => ?_
    dsimp [w]
    rw [← smul_add, add_sub_cancel]
  have hW_cone : W ∈ lieCone s :=
    ⟨hW_skew, fun t =>
      cartan_ray_in_KSet hskew (fun m => hh_K (φ m)) (fun m => hV_pos (φ m))
        (hV_frob_tend.comp hφ_mono.tendsto_atTop)
        ((hφ_mono.tendsto_atTop).eventually hev_expY)
        ((hφ_mono.tendsto_atTop).eventually hev_skewY)
        hY_dir_tend t⟩
  have hW_s : W ∈ s := lieCone_subset_s hskew hbr hss hW_cone
  have hW0 : frobNormSq W = 0 := hW_S.2 W hW_s
  have hW1 : frobNormSq W = 1 := by rw [← frobNorm_sq_eq, hW_S.1]; norm_num
  linarith

/-! ### Section 6: Chordal Energy Minimization and Main Theorem -/

lemma frobNorm_exp_sub_exp_sub_le {X Y : E →L[ℂ] E} (hX : ‖X‖ ≤ 1 / 4) (hY : ‖Y‖ ≤ 1 / 4) :
    frobNorm (NormedSpace.exp X - NormedSpace.exp Y - (X - Y)) ≤
      (1 / 3 : ℝ) * frobNorm (X - Y) := by
  have hsumX : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • X ^ n) (NormedSpace.exp X) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) X
  have hsumY : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • Y ^ n) (NormedSpace.exp Y) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) Y
  have hdiff_sum : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (X ^ n - Y ^ n))
      (NormedSpace.exp X - NormedSpace.exp Y) := by
    simpa [smul_sub] using hsumX.sub hsumY
  have htail : NormedSpace.exp X - NormedSpace.exp Y - (X - Y) =
      ∑' n : ℕ, ((n + 2).factorial : ℝ)⁻¹ • (X ^ (n + 2) - Y ^ (n + 2)) := by
    have h0 := hdiff_sum.summable.tsum_eq_zero_add
    have h1 := ((summable_nat_add_iff 1).mpr hdiff_sum.summable).tsum_eq_zero_add
    rw [hdiff_sum.tsum_eq, h1] at h0
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, sub_self, smul_zero, zero_add,
      Nat.factorial_one, pow_one, one_smul] at h0
    exact sub_eq_of_eq_add' h0
  have hsum_tail : Summable (fun n : ℕ => ((n + 2).factorial : ℝ)⁻¹ • (X ^ (n + 2) - Y ^ (n + 2))) :=
    (summable_nat_add_iff 2).mpr hdiff_sum.summable
  have htoEuc_cont : Continuous (toEuc E) := (toEuc E).toLinearMap.continuous_of_finiteDimensional
  have htsum_euc : toEuc E (NormedSpace.exp X - NormedSpace.exp Y - (X - Y)) =
      ∑' n : ℕ, toEuc E (((n + 2).factorial : ℝ)⁻¹ • (X ^ (n + 2) - Y ^ (n + 2))) := by
    rw [htail]
    exact (hsum_tail.hasSum.map (toEuc E).toLinearMap htoEuc_cont).tsum_eq.symm
  have hgeom : HasSum (fun n : ℕ => ((1 / 4 : ℝ) ^ n) * ((1 / 4 : ℝ) * frobNorm (X - Y)))
      ((1 / 3 : ℝ) * frobNorm (X - Y)) := by
    have hg : HasSum (fun n : ℕ => (1 / 4 : ℝ) ^ n) ((1 - (1 / 4 : ℝ))⁻¹) :=
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    have hval : (1 - (1 / 4 : ℝ))⁻¹ * ((1 / 4 : ℝ) * frobNorm (X - Y)) =
        (1 / 3 : ℝ) * frobNorm (X - Y) := by ring
    rw [← hval]
    exact hg.mul_right _
  have hterm_le : ∀ n : ℕ,
      ‖toEuc E (((n + 2).factorial : ℝ)⁻¹ • (X ^ (n + 2) - Y ^ (n + 2)))‖ ≤
        ((1 / 4 : ℝ) ^ n) * ((1 / 4 : ℝ) * frobNorm (X - Y)) := by
    intro n
    change frobNorm (((n + 2).factorial : ℝ)⁻¹ • (X ^ (n + 2) - Y ^ (n + 2))) ≤ _
    rw [frobNorm_smul, abs_of_nonneg (by positivity)]
    have hpow := frobNorm_pow_sub_pow_le X Y (1 / 4) (by norm_num) hX hY (n + 2) (by omega)
    have hfac : ((n + 2).factorial : ℝ)⁻¹ * ((n + 2 : ℕ) : ℝ) = ((n + 1).factorial : ℝ)⁻¹ := by
      have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ (n + 1), Nat.cast_mul, mul_inv]
      field_simp
    have hfac_le : ((n + 1).factorial : ℝ)⁻¹ ≤ 1 := by
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (n + 1))
    have hnn : 0 ≤ (1 / 4 : ℝ) * frobNorm (X - Y) := mul_nonneg (by norm_num) (frobNorm_nonneg _)
    calc ((n + 2).factorial : ℝ)⁻¹ * frobNorm (X ^ (n + 2) - Y ^ (n + 2))
        ≤ ((n + 2).factorial : ℝ)⁻¹ * (((n + 2 : ℕ) : ℝ) * (1 / 4 : ℝ) ^ (n + 1) * frobNorm (X - Y)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (((n + 2).factorial : ℝ)⁻¹ * ((n + 2 : ℕ) : ℝ)) * (1 / 4 : ℝ) ^ n *
            ((1 / 4 : ℝ) * frobNorm (X - Y)) := by rw [pow_succ]; ring
      _ = ((n + 1).factorial : ℝ)⁻¹ * (1 / 4 : ℝ) ^ n * ((1 / 4 : ℝ) * frobNorm (X - Y)) := by
          rw [hfac]
      _ ≤ 1 * (1 / 4 : ℝ) ^ n * ((1 / 4 : ℝ) * frobNorm (X - Y)) := by
          refine mul_le_mul_of_nonneg_right ?_ hnn
          exact mul_le_mul_of_nonneg_right hfac_le (by positivity)
      _ = (1 / 4 : ℝ) ^ n * ((1 / 4 : ℝ) * frobNorm (X - Y)) := by rw [one_mul]
  have hnsum : Summable fun n : ℕ =>
      ‖toEuc E (((n + 2).factorial : ℝ)⁻¹ • (X ^ (n + 2) - Y ^ (n + 2)))‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom.summable
  change ‖toEuc E (NormedSpace.exp X - NormedSpace.exp Y - (X - Y))‖ ≤
      (1 / 3 : ℝ) * frobNorm (X - Y)
  rw [htsum_euc, ← hgeom.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnsum).trans (hnsum.tsum_le_tsum hterm_le hgeom.summable)

lemma phi_injective {s : Submodule ℝ (E →L[ℂ] E)} {X Y : E →L[ℂ] E}
    (hXs : X ∈ s) (hYs : Y ∈ s) (hX : ‖X‖ ≤ 1 / 4) (hY : ‖Y‖ ≤ 1 / 4)
    (heq : frobProj s (NormedSpace.exp X - NormedSpace.exp (-X)) =
      frobProj s (NormedSpace.exp Y - NormedSpace.exp (-Y))) :
    X = Y := by
  have h1 := frobNorm_exp_sub_exp_sub_le hX hY
  have h2 := frobNorm_exp_sub_exp_sub_le (X := -X) (Y := -Y) (by simpa using hX) (by simpa using hY)
  have hneg : frobNorm (-X - -Y) = frobNorm (X - Y) := by
    have : -X - -Y = -(X - Y) := by abel
    rw [this, frobNorm_neg]
  rw [hneg] at h2
  set R₁ := NormedSpace.exp X - NormedSpace.exp Y - (X - Y)
  set R₂ := NormedSpace.exp (-X) - NormedSpace.exp (-Y) - (-X - -Y)
  have hdecomp : (NormedSpace.exp X - NormedSpace.exp (-X)) -
      (NormedSpace.exp Y - NormedSpace.exp (-Y)) - (2 : ℝ) • (X - Y) = R₁ - R₂ := by
    dsimp [R₁, R₂]
    rw [two_smul]
    abel
  have hproj_lhs : frobProj s ((NormedSpace.exp X - NormedSpace.exp (-X)) -
      (NormedSpace.exp Y - NormedSpace.exp (-Y)) - (2 : ℝ) • (X - Y)) =
      -((2 : ℝ) • (X - Y)) := by
    rw [frobProj_sub, frobProj_sub, heq, sub_self, zero_sub,
        frobProj_eq_self (s.smul_mem 2 (s.sub_mem hXs hYs))]
  have hle : (2 : ℝ) * frobNorm (X - Y) ≤ (2 / 3 : ℝ) * frobNorm (X - Y) := by
    calc (2 : ℝ) * frobNorm (X - Y)
        = frobNorm (-((2 : ℝ) • (X - Y))) := by
          rw [frobNorm_neg, frobNorm_smul]; norm_num
      _ = frobNorm (frobProj s ((NormedSpace.exp X - NormedSpace.exp (-X)) -
            (NormedSpace.exp Y - NormedSpace.exp (-Y)) - (2 : ℝ) • (X - Y))) := by rw [hproj_lhs]
      _ ≤ frobNorm ((NormedSpace.exp X - NormedSpace.exp (-X)) -
            (NormedSpace.exp Y - NormedSpace.exp (-Y)) - (2 : ℝ) • (X - Y)) := frobNorm_proj_le _ _
      _ = frobNorm (R₁ - R₂) := by rw [hdecomp]
      _ ≤ frobNorm R₁ + frobNorm R₂ := frobNorm_sub_le _ _
      _ ≤ (1 / 3 : ℝ) * frobNorm (X - Y) + (1 / 3 : ℝ) * frobNorm (X - Y) := add_le_add h1 h2
      _ = (2 / 3 : ℝ) * frobNorm (X - Y) := by ring
  have h0 : frobNorm (X - Y) = 0 := by linarith [frobNorm_nonneg (X - Y)]
  exact sub_eq_zero.mp ((frobNorm_eq_zero _).mp h0)

lemma hasDerivAt_frobInner_left (Y : E →L[ℂ] E) {f : ℝ → (E →L[ℂ] E)} {f' : E →L[ℂ] E} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun r => frobInner (f r) Y) (frobInner f' Y) t := by
  let L : (E →L[ℂ] E) →L[ℝ] ℝ :=
    ({ toFun := fun X => frobInner X Y
       map_add' := fun X₁ X₂ => frobInner_add_left X₁ X₂ Y
       map_smul' := fun c X => by simp [frobInner_smul_left] } : (E →L[ℂ] E) →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hcomp := L.hasFDerivAt.comp_hasDerivAt t hf
  rw [hasDerivAt_iff_tendsto_slope_zero] at hcomp ⊢
  exact hcomp

lemma hasDerivAt_frobInner_right (X : E →L[ℂ] E) {f : ℝ → (E →L[ℂ] E)} {f' : E →L[ℂ] E} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun r => frobInner X (f r)) (frobInner X f') t := by
  simpa only [frobInner_comm X] using hasDerivAt_frobInner_left X hf

/-- Helper: build an initial path in `KSet s` from `1` to `exp A_s * exp B_s` with chordal energy
strictly below `ε ^ 2`. -/
lemma exists_small_energy_path {s : Submodule ℝ (E →L[ℂ] E)}
    (hskew : ∀ X ∈ s, X.adjoint = -X)
    {A_s B_s : E →L[ℂ] E} (hA : A_s ∈ s) (hB : B_s ∈ s) {ε : ℝ} (hε_pos : 0 < ε) :
    ∃ (N : ℕ) (p₀ : Fin (N + 1) → (E →L[ℂ] E)),
      0 < N ∧ (∀ i, p₀ i ∈ KSet s) ∧ p₀ 0 = 1 ∧
      p₀ (Fin.last N) = NormedSpace.exp A_s * NormedSpace.exp B_s ∧
      (∑ i : Fin N, frobNormSq (p₀ i.succ - p₀ i.castSucc)) < ε ^ 2 := by
  let C_init : ℝ := (Module.finrank ℂ E : ℝ) *
    ((‖A_s‖ * Real.exp ‖A_s‖) ^ 2 + (‖B_s‖ * Real.exp ‖B_s‖) ^ 2)
  obtain ⟨M, hM⟩ := exists_nat_gt (C_init / ε ^ 2)
  let M' : ℕ := M + 1
  have hM'_gt : C_init / ε ^ 2 < (M' : ℝ) := hM.trans (by exact_mod_cast Nat.lt_succ_self M)
  have hM'_bound : C_init / (M' : ℝ) < ε ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ (sq_pos_of_pos hε_pos)).mp hM'_gt
    linarith
  let N : ℕ := 2 * M'
  let p₀ : Fin (N + 1) → (E →L[ℂ] E) := fun i =>
    if i.val ≤ M' then
      NormedSpace.exp (((i.val : ℝ) / (M' : ℝ)) • A_s)
    else
      NormedSpace.exp A_s * NormedSpace.exp ((((i.val - M' : ℕ) : ℝ) / (M' : ℝ)) • B_s)
  refine ⟨N, p₀, by omega, fun i => ?_, ?_, ?_, ?_⟩
  · dsimp [p₀]
    split_ifs
    · exact exp_mem_KSet (s.smul_mem _ hA)
    · exact mul_mem_KSet (exp_mem_KSet hA) (exp_mem_KSet (s.smul_mem _ hB))
  · simp [p₀, NormedSpace.exp_zero]
  · dsimp [p₀]
    have hnot : ¬ (N ≤ M') := by omega
    simp only [hnot, ↓reduceIte]
    have hsub : N - M' = M' := by omega
    have hne : (M' : ℝ) ≠ 0 := by positivity
    simp [hsub, div_self hne]
  · have hstep_le : ∀ (X : E →L[ℂ] E),
        frobNormSq (NormedSpace.exp (((M' : ℝ)⁻¹) • X) - 1) ≤
          (Module.finrank ℂ E : ℝ) * (‖X‖ * Real.exp ‖X‖) ^ 2 / (M' : ℝ) ^ 2 := by
      intro X
      have hnorm : ‖NormedSpace.exp (((M' : ℝ)⁻¹) • X) - 1‖ ≤
          (‖X‖ * Real.exp ‖X‖) / (M' : ℝ) := by
        have h1 := norm_exp_sub_one_le (((M' : ℝ)⁻¹) • X)
        have h2 : ‖((M' : ℝ)⁻¹) • X‖ = ‖X‖ / (M' : ℝ) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), div_eq_inv_mul]
        have h3 : ‖X‖ / (M' : ℝ) ≤ ‖X‖ :=
          div_le_self (norm_nonneg X) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le M))
        rw [h2] at h1
        calc ‖NormedSpace.exp (((M' : ℝ)⁻¹) • X) - 1‖
            ≤ ‖X‖ / (M' : ℝ) * Real.exp (‖X‖ / (M' : ℝ)) := h1
          _ ≤ ‖X‖ / (M' : ℝ) * Real.exp ‖X‖ :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3) (by positivity)
          _ = (‖X‖ * Real.exp ‖X‖) / (M' : ℝ) := by ring
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      calc frobNormSq (NormedSpace.exp (((M' : ℝ)⁻¹) • X) - 1)
          ≤ (Module.finrank ℂ E : ℝ) * ‖NormedSpace.exp (((M' : ℝ)⁻¹) • X) - 1‖ ^ 2 :=
            frobNormSq_le_finrank_mul_norm_sq _
        _ ≤ (Module.finrank ℂ E : ℝ) * ((‖X‖ * Real.exp ‖X‖) / (M' : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (Module.finrank ℂ E : ℝ) * (‖X‖ * Real.exp ‖X‖) ^ 2 / (M' : ℝ) ^ 2 := by
            rw [div_pow]; ring
    have hstep_p₀ : ∀ i : Fin N,
        frobNormSq (p₀ i.succ - p₀ i.castSucc) =
          if i.val < M' then frobNormSq (NormedSpace.exp (((M' : ℝ)⁻¹) • A_s) - 1)
          else frobNormSq (NormedSpace.exp (((M' : ℝ)⁻¹) • B_s) - 1) := by
      intro i
      split_ifs with hi
      · have h1 : i.val ≤ M' := le_of_lt hi
        have h2 : i.val + 1 ≤ M' := hi
        have hcast : p₀ i.castSucc = NormedSpace.exp (((i.val : ℝ) / (M' : ℝ)) • A_s) := by
          simp [p₀, h1]
        have hsucc : p₀ i.succ = NormedSpace.exp ((((i.val + 1 : ℕ) : ℝ) / (M' : ℝ)) • A_s) := by
          simp [p₀, h2]
        rw [hsucc, hcast]
        have hadd : ((((i.val + 1 : ℕ) : ℝ) / (M' : ℝ)) • A_s) =
            ((i.val : ℝ) / (M' : ℝ)) • A_s + ((M' : ℝ)⁻¹) • A_s := by
          rw [← add_smul]
          congr 1; push_cast; field_simp
        rw [hadd, exp_add_of_commute' (((Commute.refl A_s).smul_left _).smul_right _)]
        have hfac : NormedSpace.exp (((i.val : ℝ) / (M' : ℝ)) • A_s) *
              NormedSpace.exp (((M' : ℝ)⁻¹) • A_s) -
              NormedSpace.exp (((i.val : ℝ) / (M' : ℝ)) • A_s) =
            NormedSpace.exp (((i.val : ℝ) / (M' : ℝ)) • A_s) *
              (NormedSpace.exp (((M' : ℝ)⁻¹) • A_s) - 1) := by noncomm_ring
        rw [hfac]
        exact frobNormSq_unitary_mul_left (exp_mem_unitarySet (hskew _ (s.smul_mem _ hA)))
      · have hnot_succ : ¬ (i.val + 1 ≤ M') := by omega
        have hsucc : p₀ i.succ = NormedSpace.exp A_s *
            NormedSpace.exp ((((i.val + 1 - M' : ℕ) : ℝ) / (M' : ℝ)) • B_s) := by
          simp [p₀, hnot_succ]
        have hcast : p₀ i.castSucc = NormedSpace.exp A_s *
            NormedSpace.exp ((((i.val - M' : ℕ) : ℝ) / (M' : ℝ)) • B_s) := by
          by_cases heq : i.val = M'
          · have hne : (M' : ℝ) ≠ 0 := by positivity
            simp [p₀, heq, div_self hne, NormedSpace.exp_zero]
          · have hnot : ¬ (i.val ≤ M') := by omega
            simp [p₀, hnot]
        rw [hsucc, hcast]
        have hsub_eq : i.val + 1 - M' = (i.val - M') + 1 := by omega
        have hadd : ((((i.val + 1 - M' : ℕ) : ℝ) / (M' : ℝ)) • B_s) =
            (((i.val - M' : ℕ) : ℝ) / (M' : ℝ)) • B_s + ((M' : ℝ)⁻¹) • B_s := by
          rw [hsub_eq, ← add_smul]
          congr 1; push_cast; field_simp
        rw [hadd, exp_add_of_commute' (((Commute.refl B_s).smul_left _).smul_right _)]
        have hfac : NormedSpace.exp A_s *
              (NormedSpace.exp ((((i.val - M' : ℕ) : ℝ) / (M' : ℝ)) • B_s) *
                NormedSpace.exp (((M' : ℝ)⁻¹) • B_s)) -
            NormedSpace.exp A_s *
              NormedSpace.exp ((((i.val - M' : ℕ) : ℝ) / (M' : ℝ)) • B_s) =
            (NormedSpace.exp A_s * NormedSpace.exp ((((i.val - M' : ℕ) : ℝ) / (M' : ℝ)) • B_s)) *
              (NormedSpace.exp (((M' : ℝ)⁻¹) • B_s) - 1) := by noncomm_ring
        rw [hfac]
        exact frobNormSq_unitary_mul_left
          (mul_mem_unitarySet (exp_mem_unitarySet (hskew _ hA))
            (exp_mem_unitarySet (hskew _ (s.smul_mem _ hB))))
    have hcard_lt : (Finset.univ.filter (fun i : Fin N => i.val < M')).card = M' := by
      let emb1 : Fin M' ↪ Fin N :=
        { toFun := fun k => ⟨k.val, by omega⟩
          inj' := fun a b h => Fin.ext (congrArg (Fin.val : Fin N → ℕ) h) }
      have hbij : Finset.univ.filter (fun i : Fin N => i.val < M') = Finset.univ.map emb1 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        · rintro ⟨k, rfl⟩; exact k.isLt
      rw [hbij, Finset.card_map, Finset.card_fin]
    have hcard_ge : (Finset.univ.filter (fun i : Fin N => ¬ i.val < M')).card = M' := by
      let emb2 : Fin M' ↪ Fin N :=
        { toFun := fun k => ⟨M' + k.val, by omega⟩
          inj' := fun a b h => Fin.ext (by have h1 : M' + a.val = M' + b.val := congrArg Fin.val h; omega) }
      have hbij : Finset.univ.filter (fun i : Fin N => ¬ i.val < M') = Finset.univ.map emb2 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hi; exact ⟨⟨i.val - M', by omega⟩, Fin.ext (by change M' + (i.val - M') = i.val; omega)⟩
        · rintro ⟨k, rfl⟩; change ¬ (M' + k.val < M'); omega
      rw [hbij, Finset.card_map, Finset.card_fin]
    simp_rw [hstep_p₀]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard_lt, hcard_ge,
        nsmul_eq_mul, nsmul_eq_mul]
    have hne : (M' : ℝ) ≠ 0 := by positivity
    calc (M' : ℝ) * frobNormSq (NormedSpace.exp (((M' : ℝ)⁻¹) • A_s) - 1) +
          (M' : ℝ) * frobNormSq (NormedSpace.exp (((M' : ℝ)⁻¹) • B_s) - 1)
        ≤ (M' : ℝ) * ((Module.finrank ℂ E : ℝ) * (‖A_s‖ * Real.exp ‖A_s‖) ^ 2 / (M' : ℝ) ^ 2) +
          (M' : ℝ) * ((Module.finrank ℂ E : ℝ) * (‖B_s‖ * Real.exp ‖B_s‖) ^ 2 / (M' : ℝ) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (hstep_le A_s) (by positivity))
            (mul_le_mul_of_nonneg_left (hstep_le B_s) (by positivity))
      _ = C_init / (M' : ℝ) := by dsimp [C_init]; field_simp
      _ < ε ^ 2 := hM'_bound

/-- First-variation Euler–Lagrange equation for a chordal-energy-minimizing discrete path in
`KSet s`: adjacent increments have equal `s`-projection of `u_i - u_i^*`. -/
lemma first_variation_eq {s : Submodule ℝ (E →L[ℂ] E)}
    (hskew : ∀ X ∈ s, X.adjoint = -X)
    {N : ℕ} {g : E →L[ℂ] E} {p : Fin (N + 1) → (E →L[ℂ] E)}
    (hp_mem : (∀ i, p i ∈ KSet s) ∧ p 0 = 1 ∧ p (Fin.last N) = g)
    (hp_min : IsMinOn (fun q : Fin (N + 1) → (E →L[ℂ] E) =>
        ∑ i : Fin N, frobNormSq (q i.succ - q i.castSucc))
      {q | (∀ i, q i ∈ KSet s) ∧ q 0 = 1 ∧ q (Fin.last N) = g} p)
    {j : ℕ} (hj : j + 1 < N) :
    let u : Fin N → (E →L[ℂ] E) := fun i => (p i.castSucc).adjoint * p i.succ
    frobProj s (u ⟨j, by omega⟩ - (u ⟨j, by omega⟩).adjoint) =
      frobProj s (u ⟨j + 1, hj⟩ - (u ⟨j + 1, hj⟩).adjoint) := by
  intro u
  rw [frobProj_eq_iff]
  intro Z hZ
  have hu_K : ∀ i : Fin N, u i ∈ KSet s := fun i =>
    mul_mem_KSet (adjoint_mem_KSet hskew (hp_mem.1 i.castSucc)) (hp_mem.1 i.succ)
  let m : Fin (N + 1) := ⟨j + 1, by omega⟩
  have hm0 : m ≠ 0 := by intro h; simp [m, Fin.ext_iff] at h
  have hmN : m ≠ Fin.last N := by intro h; simp [m, Fin.ext_iff] at h; omega
  let γ : ℝ → (Fin (N + 1) → (E →L[ℂ] E)) := fun t =>
    Function.update p m (p m * NormedSpace.exp (t • Z))
  have hγ_mem : ∀ t : ℝ, (∀ i, γ t i ∈ KSet s) ∧ γ t 0 = 1 ∧ γ t (Fin.last N) = g := by
    intro t
    refine ⟨fun i => ?_, ?_, ?_⟩
    · dsimp [γ]
      by_cases him : i = m
      · subst him; rw [Function.update_self]
        exact mul_mem_KSet (hp_mem.1 m) (exp_mem_KSet (s.smul_mem t hZ))
      · rw [Function.update_of_ne him]; exact hp_mem.1 i
    · dsimp [γ]; rw [Function.update_of_ne hm0.symm]; exact hp_mem.2.1
    · dsimp [γ]; rw [Function.update_of_ne hmN.symm]; exact hp_mem.2.2
  have hγ0 : γ 0 = p := by
    ext i
    dsimp [γ]
    by_cases him : i = m
    · subst him; simp [NormedSpace.exp_zero]
    · simp [him]
  let energy : (Fin (N + 1) → (E →L[ℂ] E)) → ℝ := fun q =>
    ∑ i : Fin N, frobNormSq (q i.succ - q i.castSucc)
  have hmin : IsLocalMin (fun t => energy (γ t)) 0 := by
    refine Eventually.of_forall fun t => ?_
    dsimp only
    rw [hγ0]
    exact hp_min (hγ_mem t)
  let i₀ : Fin N := ⟨j, by omega⟩
  let i₁ : Fin N := ⟨j + 1, hj⟩
  have hne01 : i₀ ≠ i₁ := by intro h; simp [i₀, i₁, Fin.ext_iff] at h
  have hterm_deriv : ∀ i : Fin N,
      HasDerivAt (fun t : ℝ => frobNormSq (γ t i.succ - γ t i.castSucc))
        (if i = i₀ then frobInner (u i₀ - (u i₀).adjoint) Z
         else if i = i₁ then -frobInner (u i₁ - (u i₁).adjoint) Z
         else 0) 0 := by
    intro i
    by_cases hi0 : i = i₀
    · subst hi0
      simp only [↓reduceIte]
      have hsucc : i₀.succ = m := Fin.ext rfl
      have hcast_ne : i₀.castSucc ≠ m := by intro h; simp [i₀, m, Fin.ext_iff] at h
      have hsimp : ∀ t : ℝ,
          frobNormSq (γ t i₀.succ - γ t i₀.castSucc) =
            2 * frobNormSq (1 : E →L[ℂ] E) - 2 * frobInner (u i₀ * NormedSpace.exp (t • Z)) 1 := by
        intro t
        dsimp [γ]
        rw [hsucc, Function.update_self, Function.update_of_ne hcast_ne]
        have hunit_p := KSet_subset_unitary hskew (hp_mem.1 i₀.castSucc)
        have hunit_u := KSet_subset_unitary hskew (hu_K i₀)
        have hunit_e := exp_mem_unitarySet (hskew _ (s.smul_mem t hZ))
        have hmul : (p i₀.castSucc).adjoint * (p m * NormedSpace.exp (t • Z) - p i₀.castSucc) =
            u i₀ * NormedSpace.exp (t • Z) - 1 := by
          rw [mul_sub, ← mul_assoc, hunit_p.1]; rfl
        rw [← frobNormSq_unitary_mul_left (adjoint_mem_unitarySet hunit_p), hmul]
        have hexp : frobNormSq (u i₀ * NormedSpace.exp (t • Z) - 1) =
            frobNormSq (u i₀ * NormedSpace.exp (t • Z)) + frobNormSq (1 : E →L[ℂ] E) -
              2 * frobInner (u i₀ * NormedSpace.exp (t • Z)) 1 := by
          unfold frobNormSq
          rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right, frobInner_comm 1]
          ring
        have hue_sq : frobNormSq (u i₀ * NormedSpace.exp (t • Z)) = frobNormSq (1 : E →L[ℂ] E) := by
          simpa [mul_one] using frobNormSq_unitary_mul_left (X := (1 : E →L[ℂ] E))
            (mul_mem_unitarySet hunit_u hunit_e)
        rw [hexp, hue_sq]
        ring
      have hd_e : HasDerivAt (fun t : ℝ => u i₀ * NormedSpace.exp (t • Z)) (u i₀ * Z) 0 := by
        have hd := hasDerivAt_op_mul (hasDerivAt_const (0 : ℝ) (u i₀)) (hasDerivAt_exp_smul_zero Z)
        simpa [NormedSpace.exp_zero] using hd
      have hd_in := hasDerivAt_frobInner_left (1 : E →L[ℂ] E) hd_e
      have hd_tot := (hasDerivAt_const (0 : ℝ) (2 * frobNormSq (1 : E →L[ℂ] E))).sub
        (hd_in.const_mul 2)
      have hval : 0 - 2 * frobInner (u i₀ * Z) 1 = frobInner (u i₀ - (u i₀).adjoint) Z := by
        have h1 : frobInner (u i₀ * Z) 1 = -frobInner (u i₀) Z := by
          rw [frobInner_mul_right, one_mul, hskew Z hZ, frobInner_neg_right]
        have h2 : frobInner (u i₀).adjoint Z = -frobInner (u i₀) Z := by
          rw [← frobInner_adjoint, ContinuousLinearMap.adjoint_adjoint, hskew Z hZ,
              frobInner_neg_left, frobInner_comm]
        rw [frobInner_sub_left, h1, h2]
        ring
      have hfun : (fun t : ℝ => frobNormSq (γ t i₀.succ - γ t i₀.castSucc)) =
          fun t => 2 * frobNormSq (1 : E →L[ℂ] E) - 2 * frobInner (u i₀ * NormedSpace.exp (t • Z)) 1 :=
        funext hsimp
      rw [hfun, ← hval]
      exact hd_tot
    · by_cases hi1 : i = i₁
      · subst hi1
        simp only [hne01.symm, ↓reduceIte]
        have hcast : i₁.castSucc = m := Fin.ext rfl
        have hsucc_ne : i₁.succ ≠ m := by intro h; simp [i₁, m, Fin.ext_iff] at h
        have hsimp : ∀ t : ℝ,
            frobNormSq (γ t i₁.succ - γ t i₁.castSucc) =
              2 * frobNormSq (1 : E →L[ℂ] E) - 2 * frobInner (u i₁) (NormedSpace.exp (t • Z)) := by
          intro t
          dsimp [γ]
          rw [hcast, Function.update_self, Function.update_of_ne hsucc_ne]
          have hunit_p := KSet_subset_unitary hskew (hp_mem.1 m)
          have hunit_u := KSet_subset_unitary hskew (hu_K i₁)
          have hunit_e := exp_mem_unitarySet (hskew _ (s.smul_mem t hZ))
          have hmul : (p m).adjoint * (p i₁.succ - p m * NormedSpace.exp (t • Z)) =
              u i₁ - NormedSpace.exp (t • Z) := by
            rw [mul_sub, ← mul_assoc, hunit_p.1, one_mul]; rfl
          rw [← frobNormSq_unitary_mul_left (adjoint_mem_unitarySet hunit_p), hmul]
          have hexp : frobNormSq (u i₁ - NormedSpace.exp (t • Z)) =
              frobNormSq (u i₁) + frobNormSq (NormedSpace.exp (t • Z)) -
                2 * frobInner (u i₁) (NormedSpace.exp (t • Z)) := by
            unfold frobNormSq
            rw [frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
                frobInner_comm (NormedSpace.exp (t • Z))]
            ring
          have hu_sq : frobNormSq (u i₁) = frobNormSq (1 : E →L[ℂ] E) := by
            simpa [mul_one] using frobNormSq_unitary_mul_left (X := (1 : E →L[ℂ] E)) hunit_u
          have he_sq : frobNormSq (NormedSpace.exp (t • Z)) = frobNormSq (1 : E →L[ℂ] E) := by
            simpa [mul_one] using frobNormSq_unitary_mul_left (X := (1 : E →L[ℂ] E)) hunit_e
          rw [hexp, hu_sq, he_sq]
          ring
        have hd_in := hasDerivAt_frobInner_right (u i₁) (hasDerivAt_exp_smul_zero Z)
        have hd_tot := (hasDerivAt_const (0 : ℝ) (2 * frobNormSq (1 : E →L[ℂ] E))).sub
          (hd_in.const_mul 2)
        have hval : 0 - 2 * frobInner (u i₁) Z = -frobInner (u i₁ - (u i₁).adjoint) Z := by
          have h2 : frobInner (u i₁).adjoint Z = -frobInner (u i₁) Z := by
            rw [← frobInner_adjoint, ContinuousLinearMap.adjoint_adjoint, hskew Z hZ,
                frobInner_neg_left, frobInner_comm]
          rw [frobInner_sub_left, h2]
          ring
        have hfun : (fun t : ℝ => frobNormSq (γ t i₁.succ - γ t i₁.castSucc)) =
            fun t => 2 * frobNormSq (1 : E →L[ℂ] E) - 2 * frobInner (u i₁) (NormedSpace.exp (t • Z)) :=
          funext hsimp
        rw [hfun, ← hval]
        exact hd_tot
      · simp only [hi0, hi1, ↓reduceIte]
        have hsucc_ne : i.succ ≠ m := by
          intro h
          apply hi0
          exact Fin.ext (by have hval := congrArg Fin.val h; simp [m, i₀] at hval ⊢; omega)
        have hcast_ne : i.castSucc ≠ m := by
          intro h
          apply hi1
          exact Fin.ext (by have hval := congrArg Fin.val h; simp [m, i₁] at hval ⊢; omega)
        have hconst : (fun t : ℝ => frobNormSq (γ t i.succ - γ t i.castSucc)) =
            fun _ => frobNormSq (p i.succ - p i.castSucc) := by
          ext t
          dsimp [γ]
          rw [Function.update_of_ne hsucc_ne, Function.update_of_ne hcast_ne]
        rw [hconst]
        exact hasDerivAt_const 0 _
  have hsum_deriv : HasDerivAt (fun t : ℝ => energy (γ t))
      (frobInner (u i₀ - (u i₀).adjoint) Z - frobInner (u i₁ - (u i₁).adjoint) Z) 0 := by
    have hs := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => hterm_deriv i
    have hfn : (∑ i : Fin N, fun t : ℝ => frobNormSq (γ t i.succ - γ t i.castSucc)) =
        fun t => energy (γ t) := by ext t; simp [energy]
    let a₀ : ℝ := frobInner (u i₀ - (u i₀).adjoint) Z
    let a₁ : ℝ := -frobInner (u i₁ - (u i₁).adjoint) Z
    have hval : (∑ i : Fin N, if i = i₀ then a₀ else if i = i₁ then a₁ else 0) = a₀ + a₁ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), if_pos rfl]
      congr 1
      rw [Finset.sum_eq_single i₁]
      · rw [if_neg hne01.symm, if_pos rfl]
      · intro b hb hb1
        rw [if_neg (Finset.mem_erase.mp hb).1, if_neg hb1]
      · intro hnot
        exact (hnot (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i₁⟩)).elim
    rw [hfn] at hs
    change HasDerivAt (fun t => energy (γ t)) (a₀ + a₁) 0
    rwa [← hval]
  exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero hsum_deriv)

/-- Surjectivity of `exp : s → KSet s` on products `exp A_s * exp B_s` via global chordal energy
minimization on `KSet s`. -/
lemma exp_surjective_on_product {s : Submodule ℝ (E →L[ℂ] E)}
    (hskew : ∀ X ∈ s, X.adjoint = -X)
    (hbr : ∀ X ∈ s, ∀ Y ∈ s, X * Y - Y * X ∈ s)
    (hss : derivedSub s = s)
    {A_s B_s : E →L[ℂ] E} (hA : A_s ∈ s) (hB : B_s ∈ s) :
    ∃ C_s ∈ s, NormedSpace.exp C_s = NormedSpace.exp A_s * NormedSpace.exp B_s := by
  have hev_all : ∀ᶠ u in 𝓝 (1 : E →L[ℂ] E),
      (u ∈ KSet s → localLog E u ∈ s) ∧
      NormedSpace.exp (localLog E u) = u ∧
      ‖localLog E u‖ ≤ 1 / 4 := by
    have hnorm : ∀ᶠ u in 𝓝 (1 : E →L[ℂ] E), ‖localLog E u‖ ≤ 1 / 4 := by
      have htend : Tendsto (fun u => ‖localLog E u‖) (𝓝 1) (𝓝 0) := by
        have h0 : ‖localLog E 1‖ = 0 := by rw [localLog_one, norm_zero]
        rw [← h0]
        exact (continuous_norm.tendsto _).comp
          (localLog_hasStrictFDerivAt_one (E := E)).continuousAt.tendsto
      exact htend.eventually (Iic_mem_nhds (by norm_num))
    filter_upwards [cartan_local_log hskew hbr hss, localLog_eventually_right_inv (E := E), hnorm]
      with u h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rw [Metric.eventually_nhds_iff] at hev_all
  obtain ⟨ε, hε_pos, hε⟩ := hev_all
  obtain ⟨N, p₀, hN_pos, hp₀_K, hp₀_0, hp₀_N, hp₀_energy⟩ :=
    exists_small_energy_path hskew hA hB hε_pos
  let g : E →L[ℂ] E := NormedSpace.exp A_s * NormedSpace.exp B_s
  let PathSet : Set (Fin (N + 1) → (E →L[ℂ] E)) :=
    {p | (∀ i, p i ∈ KSet s) ∧ p 0 = 1 ∧ p (Fin.last N) = g}
  let energy : (Fin (N + 1) → (E →L[ℂ] E)) → ℝ := fun p =>
    ∑ i : Fin N, frobNormSq (p i.succ - p i.castSucc)
  have henergy_cont : Continuous energy :=
    continuous_finsetSum _ fun i _ =>
      frobNormSq_continuous.comp ((continuous_apply i.succ).sub (continuous_apply i.castSucc))
  have hPath_compact : IsCompact PathSet := by
    have hpi : IsCompact (Set.univ.pi fun _ : Fin (N + 1) => KSet s) :=
      isCompact_univ_pi fun _ => isCompact_KSet hskew
    have hcl1 : IsClosed {p : Fin (N + 1) → (E →L[ℂ] E) | p 0 = 1} :=
      isClosed_eq (continuous_apply 0) continuous_const
    have hcl2 : IsClosed {p : Fin (N + 1) → (E →L[ℂ] E) | p (Fin.last N) = g} :=
      isClosed_eq (continuous_apply (Fin.last N)) continuous_const
    have heq : PathSet = (Set.univ.pi fun _ : Fin (N + 1) => KSet s) ∩
        ({p | p 0 = 1} ∩ {p | p (Fin.last N) = g}) := by
      ext p; simp [PathSet, Set.mem_pi]
    rw [heq]
    exact hpi.inter_right (hcl1.inter hcl2)
  have hp₀_mem : p₀ ∈ PathSet := ⟨hp₀_K, hp₀_0, hp₀_N⟩
  obtain ⟨p, hp_mem, hp_min⟩ := hPath_compact.exists_isMinOn ⟨p₀, hp₀_mem⟩ henergy_cont.continuousOn
  have hp_energy : energy p < ε ^ 2 := (hp_min hp₀_mem).trans_lt hp₀_energy
  let u : Fin N → (E →L[ℂ] E) := fun i => (p i.castSucc).adjoint * p i.succ
  have hu_K : ∀ i : Fin N, u i ∈ KSet s := fun i =>
    mul_mem_KSet (adjoint_mem_KSet hskew (hp_mem.1 i.castSucc)) (hp_mem.1 i.succ)
  have hu_dist : ∀ i : Fin N, dist (u i) 1 < ε := by
    intro i
    have hterm_le : frobNormSq (p i.succ - p i.castSucc) ≤ energy p := by
      change frobNormSq (p i.succ - p i.castSucc) ≤ ∑ k : Fin N, frobNormSq (p k.succ - p k.castSucc)
      exact Finset.single_le_sum (f := fun k : Fin N => frobNormSq (p k.succ - p k.castSucc))
        (fun k _ => frobNormSq_nonneg (p k.succ - p k.castSucc)) (Finset.mem_univ i)
    have hsq_lt : frobNormSq (u i - 1) < ε ^ 2 := by
      have hunit := KSet_subset_unitary hskew (hp_mem.1 i.castSucc)
      have hmul : (p i.castSucc).adjoint * (p i.succ - p i.castSucc) = u i - 1 := by
        rw [mul_sub, hunit.1]
      rw [← hmul, frobNormSq_unitary_mul_left (adjoint_mem_unitarySet hunit)]
      exact hterm_le.trans_lt hp_energy
    have hfrob_lt : frobNorm (u i - 1) < ε := by
      rw [frobNorm_eq_sqrt]
      calc Real.sqrt (frobNormSq (u i - 1)) < Real.sqrt (ε ^ 2) :=
            Real.sqrt_lt_sqrt (frobNormSq_nonneg _) hsq_lt
        _ = ε := Real.sqrt_sq hε_pos.le
    rw [dist_eq_norm]
    exact (norm_le_frobNorm (u i - 1)).trans_lt hfrob_lt
  let X : Fin N → (E →L[ℂ] E) := fun i => localLog E (u i)
  have hX_s : ∀ i : Fin N, X i ∈ s := fun i => (hε (hu_dist i)).1 (hu_K i)
  have hX_exp : ∀ i : Fin N, NormedSpace.exp (X i) = u i := fun i => (hε (hu_dist i)).2.1
  have hX_norm : ∀ i : Fin N, ‖X i‖ ≤ 1 / 4 := fun i => (hε (hu_dist i)).2.2
  have hX_step : ∀ (j : ℕ) (hj : j + 1 < N), X ⟨j, by omega⟩ = X ⟨j + 1, hj⟩ := by
    intro j hj
    refine phi_injective (hX_s _) (hX_s _) (hX_norm _) (hX_norm _) ?_
    have h1 : (u ⟨j, by omega⟩).adjoint = NormedSpace.exp (-X ⟨j, by omega⟩) := by
      rw [← hX_exp, adjoint_exp_eq, hskew _ (hX_s _)]
    have h2 : (u ⟨j + 1, hj⟩).adjoint = NormedSpace.exp (-X ⟨j + 1, hj⟩) := by
      rw [← hX_exp, adjoint_exp_eq, hskew _ (hX_s _)]
    rw [hX_exp, hX_exp, ← h1, ← h2]
    exact first_variation_eq hskew hp_mem hp_min hj
  let X₀ : E →L[ℂ] E := X ⟨0, hN_pos⟩
  have hX_const : ∀ i : Fin N, X i = X₀ := by
    intro ⟨k, hk⟩
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [← hX_step m hk, ih (by omega)]
  have hp_pow : ∀ (k : ℕ) (hk : k ≤ N), p ⟨k, by omega⟩ = (NormedSpace.exp X₀) ^ k := by
    intro k
    induction k with
    | zero =>
      intro _; simpa [pow_zero] using hp_mem.2.1
    | succ m ih =>
      intro hm
      have hm_lt : m < N := by omega
      have hprev := ih (by omega)
      have hunit := KSet_subset_unitary hskew (hp_mem.1 ⟨m, by omega⟩)
      have hstep : p ⟨m + 1, by omega⟩ = p ⟨m, by omega⟩ * u ⟨m, hm_lt⟩ := by
        dsimp [u]
        change p ⟨m + 1, by omega⟩ = p ⟨m, by omega⟩ * ((p ⟨m, by omega⟩).adjoint * p ⟨m + 1, by omega⟩)
        rw [← mul_assoc, hunit.2, one_mul]
      rw [hstep, hprev, ← hX_exp ⟨m, hm_lt⟩, hX_const ⟨m, hm_lt⟩, pow_succ]
  refine ⟨(N : ℝ) • X₀, s.smul_mem (N : ℝ) (hX_s ⟨0, hN_pos⟩), ?_⟩
  rw [Nat.cast_smul_eq_nsmul, exp_nsmul', ← hp_pow N le_rfl]
  exact hp_mem.2.2

/-- Full proof of `OMA.S_mo_351946.main`. -/
theorem main_proof :
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      [FiniteDimensional ℂ E] (A B : E →L[ℂ] E),
      letI : LieRing (E →L[ℂ] E) := LieRing.ofAssociativeRing
      letI : LieAlgebra ℝ (E →L[ℂ] E) := LieAlgebra.ofAssociativeAlgebra
      ((A.adjoint = -A ∧ B.adjoint = -B) →
        (∃ C ∈ LieSubalgebra.lieSpan ℝ (E →L[ℂ] E) ({A, B} : Set (E →L[ℂ] E)),
          NormedSpace.exp C = NormedSpace.exp A * NormedSpace.exp B)) := by
  intro E _ _ _ _ A B
  letI : LieRing (E →L[ℂ] E) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℝ (E →L[ℂ] E) := LieAlgebra.ofAssociativeAlgebra
  rintro ⟨hA, hB⟩
  let gLie := LieSubalgebra.lieSpan ℝ (E →L[ℂ] E) ({A, B} : Set (E →L[ℂ] E))
  let g : Submodule ℝ (E →L[ℂ] E) := gLie.toSubmodule
  have hA_g : A ∈ g := LieSubalgebra.subset_lieSpan (by simp)
  have hB_g : B ∈ g := LieSubalgebra.subset_lieSpan (by simp)
  have hg_skew : ∀ X ∈ g, X.adjoint = -X := fun X hX => lieSpan_skew_adjoint hA hB X hX
  have hg_br : ∀ X ∈ g, ∀ Y ∈ g, X * Y - Y * X ∈ g := fun X hX Y hY => gLie.lie_mem hX hY
  obtain ⟨hs_le, hs_br, hss, hsplit⟩ := reductive_split g hg_skew hg_br
  obtain ⟨Az, hAz_g, As, hAs_s, hA_eq, hAz_comm⟩ := hsplit A hA_g
  obtain ⟨Bz, hBz_g, Bs, hBs_s, hB_eq, hBz_comm⟩ := hsplit B hB_g
  have hs_skew : ∀ X ∈ derivedSub g, X.adjoint = -X := fun X hX => hg_skew X (hs_le hX)
  obtain ⟨Cs, hCs_s, hCs_exp⟩ := exp_surjective_on_product hs_skew hs_br hss hAs_s hBs_s
  refine ⟨(Az + Bz) + Cs, g.add_mem (g.add_mem hAz_g hBz_g) (hs_le hCs_s), ?_⟩
  have hcomm_ABz : Commute (Az + Bz) Cs := by
    show (Az + Bz) * Cs = Cs * (Az + Bz)
    rw [add_mul, mul_add, hAz_comm Cs (hs_le hCs_s), hBz_comm Cs (hs_le hCs_s)]
  have hcomm_AzBz : Commute Az Bz := hAz_comm Bz hBz_g
  have hcomm_AzAs : Commute Az As := hAz_comm As (hs_le hAs_s)
  have hcomm_BzBs : Commute Bz Bs := hBz_comm Bs (hs_le hBs_s)
  have hcomm_AsBz : Commute As Bz := (hBz_comm As (hs_le hAs_s)).symm
  rw [exp_add_of_commute' hcomm_ABz, exp_add_of_commute' hcomm_AzBz, hCs_exp,
      hA_eq, hB_eq, exp_add_of_commute' hcomm_AzAs, exp_add_of_commute' hcomm_BzBs]
  have hcomm_exp : NormedSpace.exp Bz * NormedSpace.exp As = NormedSpace.exp As * NormedSpace.exp Bz :=
    hcomm_AsBz.symm.exp
  calc NormedSpace.exp Az * NormedSpace.exp Bz * (NormedSpace.exp As * NormedSpace.exp Bs)
      = NormedSpace.exp Az * (NormedSpace.exp Bz * NormedSpace.exp As) * NormedSpace.exp Bs := by
        simp [mul_assoc]
    _ = NormedSpace.exp Az * (NormedSpace.exp As * NormedSpace.exp Bz) * NormedSpace.exp Bs := by
        rw [hcomm_exp]
    _ = NormedSpace.exp Az * NormedSpace.exp As * (NormedSpace.exp Bz * NormedSpace.exp Bs) := by
        simp [mul_assoc]

end Setup

end OMA_mo351946_Proof

theorem OMA.solution : type_of% @OMA.S_mo_351946.main :=
  OMA_mo351946_Proof.main_proof
