import OMAStatements.S_mo_116019
import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

namespace OMA.W244

theorem norm_toLp {ι : Type} [Fintype ι] (v : ι → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ = Real.sqrt (v ⬝ᵥ v) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem toolA {μ ν : Type} [Fintype μ] [Fintype ν] [DecidableEq ν] (M : Matrix μ ν ℝ)
    (v : ν → ℝ) : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ ‖M‖ ^ 2 * (v ⬝ᵥ v) := by
  have h := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 v)
  have h1 : ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℝ μ)‖ ≤ ‖M‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ν)‖ := h
  rw [norm_toLp, norm_toLp] at h1
  have hn : ∀ {ι : Type} [Fintype ι] (w : ι → ℝ), 0 ≤ w ⬝ᵥ w := fun w =>
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h2 := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
  rw [Real.mul_self_sqrt (hn _)] at h2
  calc (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ ‖M‖ * Real.sqrt (v ⬝ᵥ v) * (‖M‖ * Real.sqrt (v ⬝ᵥ v)) := h2
    _ = ‖M‖ ^ 2 * (Real.sqrt (v ⬝ᵥ v) * Real.sqrt (v ⬝ᵥ v)) := by ring
    _ = ‖M‖ ^ 2 * (v ⬝ᵥ v) := by rw [Real.mul_self_sqrt (hn _)]

theorem toolB {μ ν : Type} [Fintype μ] [Fintype ν] [DecidableEq ν] (M : Matrix μ ν ℝ)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ v : ν → ℝ, (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ c ^ 2 * (v ⬝ᵥ v)) :
    ‖M‖ ≤ c := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  have h1 : ‖(WithLp.toLp 2 (M *ᵥ x.ofLp) : EuclideanSpace ℝ μ)‖ ≤ c * ‖(WithLp.toLp 2 x.ofLp : EuclideanSpace ℝ ν)‖ := by
    rw [norm_toLp, norm_toLp]
    have := Real.sqrt_le_sqrt (h x.ofLp)
    rwa [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc] at this
  exact h1

theorem dot_nn {ι : Type} [Fintype ι] (w : ι → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem part2 (m k : ℕ) (A₀ : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ)
    (A₁ : Matrix (Fin m ⊕ Fin k) (Fin k) ℝ) (Q : Matrix (Fin m ⊕ Fin k) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (hm : 0 < m) (hS : OMA.S_mo_116019.Setup A₀ A₁ Q R) :
    IsUnit (fromCols Q A₁).det ∧
      OMA.S_mo_116019.cond (fromCols Q A₁) ≤ OMA.S_mo_116019.cond (fromCols A₀ A₁) ^ 2 := by
  obtain ⟨hcol, hQ, _, hA0, hdet⟩ := hS
  have hfac : fromCols A₀ A₁ = fromCols Q A₁ * fromBlocks R 0 0 1 := by
    rw [fromCols_mul_fromBlocks]; simp [hA0]
  have hdd : (fromCols A₀ A₁).det = (fromCols Q A₁).det * R.det := by
    rw [hfac, det_mul, det_fromBlocks_zero₂₁]; simp
  rw [hdd] at hdet
  have hA' : IsUnit (fromCols Q A₁).det := isUnit_of_mul_isUnit_left hdet
  have hR : IsUnit R.det := isUnit_of_mul_isUnit_right hdet
  have hdetA : IsUnit (fromCols A₀ A₁).det := by rw [hdd]; exact hdet
  refine ⟨hA', ?_⟩
  have hQn : ∀ x : Fin m → ℝ, (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ x := by
    intro x
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]
  have hsum : ∀ (x0 : Fin m → ℝ) (x1 : Fin k → ℝ),
      Sum.elim x0 x1 ⬝ᵥ Sum.elim x0 x1 = x0 ⬝ᵥ x0 + x1 ⬝ᵥ x1 := by
    intro x0 x1; simp [dotProduct, Fintype.sum_sum_type]
  have hAv : ∀ (x0 : Fin m → ℝ) (x1 : Fin k → ℝ),
      fromCols A₀ A₁ *ᵥ Sum.elim x0 x1 = A₀ *ᵥ x0 + A₁ *ᵥ x1 :=
    fun x0 x1 => fromCols_mulVec_sumElim _ _ _ _
  have hA'v : ∀ (x0 : Fin m → ℝ) (x1 : Fin k → ℝ),
      fromCols Q A₁ *ᵥ Sum.elim x0 x1 = Q *ᵥ x0 + A₁ *ᵥ x1 :=
    fun x0 x1 => fromCols_mulVec_sumElim _ _ _ _
  have hinv : ∀ x, (fromCols A₀ A₁)⁻¹ *ᵥ (fromCols A₀ A₁ *ᵥ x) = x := by
    intro x; rw [mulVec_mulVec, nonsing_inv_mul _ hdetA, one_mulVec]
  have hRR : ∀ y0 : Fin m → ℝ, A₀ *ᵥ (R⁻¹ *ᵥ y0) = Q *ᵥ y0 := by
    intro y0
    rw [hA0, mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv R hR, Matrix.mul_one]
  have hkey : ∀ (y0 : Fin m → ℝ) (y1 : Fin k → ℝ),
      fromCols Q A₁ *ᵥ Sum.elim y0 y1 = fromCols A₀ A₁ *ᵥ Sum.elim (R⁻¹ *ᵥ y0) y1 := by
    intro y0 y1; rw [hA'v, hAv, hRR]
  set a := ‖fromCols A₀ A₁‖ with ha
  set b := ‖(fromCols A₀ A₁)⁻¹‖ with hb
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  -- unit column
  let e : Fin m → ℝ := Pi.single ⟨0, hm⟩ 1
  have he : e ⬝ᵥ e = 1 := by simp [e]
  have hcolv : (A₀ *ᵥ e) ⬝ᵥ (A₀ *ᵥ e) = 1 := by
    have h1 : A₀ *ᵥ e = fun i => A₀ i ⟨0, hm⟩ := by
      ext i; simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h1, ← hcol ⟨0, hm⟩]
    simp [dotProduct, sq]
  have hAe : fromCols A₀ A₁ *ᵥ Sum.elim e 0 = A₀ *ᵥ e := by
    rw [hAv]; simp
  have hNe : Sum.elim e (0 : Fin k → ℝ) ⬝ᵥ Sum.elim e 0 = 1 := by
    rw [hsum, he]; simp
  have ha1 : 1 ≤ a ^ 2 := by
    have h := toolA (fromCols A₀ A₁) (Sum.elim e 0)
    rw [hAe, hcolv, hNe] at h
    linarith
  have hb1 : 1 ≤ b ^ 2 := by
    have h := toolA (fromCols A₀ A₁)⁻¹ (fromCols A₀ A₁ *ᵥ Sum.elim e 0)
    rw [hinv, hNe, hAe, hcolv] at h
    linarith
  have hRn : ∀ x0 : Fin m → ℝ, (R *ᵥ x0) ⬝ᵥ (R *ᵥ x0) ≤ a ^ 2 * (x0 ⬝ᵥ x0) := by
    intro x0
    have h := toolA (fromCols A₀ A₁) (Sum.elim x0 0)
    rw [hAv, hsum] at h
    simp only [mulVec_zero, add_zero, dotProduct_zero] at h
    have hq : A₀ *ᵥ x0 = Q *ᵥ (R *ᵥ x0) := by rw [hA0, mulVec_mulVec]
    rw [hq, hQn] at h
    exact h
  have hRin : ∀ y0 : Fin m → ℝ,
      (R⁻¹ *ᵥ y0) ⬝ᵥ (R⁻¹ *ᵥ y0) ≤ b ^ 2 * (y0 ⬝ᵥ y0) := by
    intro y0
    have h := toolA (fromCols A₀ A₁)⁻¹ (fromCols A₀ A₁ *ᵥ Sum.elim (R⁻¹ *ᵥ y0) 0)
    rw [hinv, hsum, hAv, hRR] at h
    simp only [mulVec_zero, add_zero, dotProduct_zero] at h
    rw [hQn] at h
    exact h
  have B1 : ‖fromCols Q A₁‖ ≤ a * b := by
    apply toolB _ _ (mul_nonneg ha0 hb0)
    intro v
    rw [← Sum.elim_comp_inl_inr v, hkey, hsum]
    have h := toolA (fromCols A₀ A₁) (Sum.elim (R⁻¹ *ᵥ (v ∘ Sum.inl)) (v ∘ Sum.inr))
    rw [hsum] at h
    have h2 := hRin (v ∘ Sum.inl)
    have h3 := dot_nn (v ∘ Sum.inr)
    have h4 := dot_nn (v ∘ Sum.inl)
    have h5 : (v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr) ≤ b ^ 2 * ((v ∘ Sum.inr) ⬝ᵥ (v ∘ Sum.inr)) := by
      nlinarith
    have h6 := mul_le_mul_of_nonneg_left (add_le_add h2 h5) (sq_nonneg a)
    calc _ ≤ _ := h
      _ ≤ _ := h6
      _ = _ := by ring
  have B2 : ‖(fromCols Q A₁)⁻¹‖ ≤ a * b := by
    apply toolB _ _ (mul_nonneg ha0 hb0)
    intro u
    have hu : fromCols Q A₁ *ᵥ ((fromCols Q A₁)⁻¹ *ᵥ u) = u := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hA', one_mulVec]
    generalize (fromCols Q A₁)⁻¹ *ᵥ u = y at hu
    rw [← Sum.elim_comp_inl_inr y] at hu ⊢
    rw [hkey] at hu
    have h := toolA (fromCols A₀ A₁)⁻¹ u
    rw [← hu, hinv, hsum] at h
    rw [hu] at h
    have h2 := hRn (R⁻¹ *ᵥ (y ∘ Sum.inl))
    rw [mulVec_mulVec, mul_nonsing_inv R hR, one_mulVec] at h2
    have h3 := dot_nn (y ∘ Sum.inr)
    have h5 : (y ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inr) ≤ a ^ 2 * ((y ∘ Sum.inr) ⬝ᵥ (y ∘ Sum.inr)) := by
      nlinarith
    have h6 := mul_le_mul_of_nonneg_left h (sq_nonneg a)
    rw [hsum]
    calc _ ≤ _ := add_le_add h2 h5
      _ = _ := by ring
      _ ≤ _ := h6
      _ = _ := by ring
  unfold OMA.S_mo_116019.cond
  calc ‖fromCols Q A₁‖ * ‖(fromCols Q A₁)⁻¹‖ ≤ (a * b) * (a * b) :=
        mul_le_mul B1 B2 (norm_nonneg _) (mul_nonneg ha0 hb0)
    _ = (a * b) ^ 2 := by ring

noncomputable def Rm : Matrix (Fin 2) (Fin 2) ℝ := !![1, 4/5; 0, 3/5]
noncomputable def cm : Matrix (Fin 2) (Fin 1) ℝ := !![3; 1]
noncomputable def dm : Matrix (Fin 1) (Fin 1) ℝ := !![1]
noncomputable def A0m : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ := fromRows Rm 0
noncomputable def A1m : Matrix (Fin 2 ⊕ Fin 1) (Fin 1) ℝ := fromRows cm dm
noncomputable def Qm : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℝ := fromRows 1 0

theorem evN (v : Fin 2 ⊕ Fin 1 → ℝ) :
    v ⬝ᵥ v = v (Sum.inl 0) ^ 2 + v (Sum.inl 1) ^ 2 + v (Sum.inr 0) ^ 2 := by
  simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]; ring

theorem evA (v : Fin 2 ⊕ Fin 1 → ℝ) :
    (fromCols A0m A1m *ᵥ v) ⬝ᵥ (fromCols A0m A1m *ᵥ v) =
      (v (Sum.inl 0) + 4 / 5 * v (Sum.inl 1) + 3 * v (Sum.inr 0)) ^ 2 +
      (3 / 5 * v (Sum.inl 1) + v (Sum.inr 0)) ^ 2 + v (Sum.inr 0) ^ 2 := by
  rw [evN]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, A0m, A1m, Rm, cm, dm]

theorem evA' (v : Fin 2 ⊕ Fin 1 → ℝ) :
    (fromCols Qm A1m *ᵥ v) ⬝ᵥ (fromCols Qm A1m *ᵥ v) =
      (v (Sum.inl 0) + 3 * v (Sum.inr 0)) ^ 2 +
      (v (Sum.inl 1) + v (Sum.inr 0)) ^ 2 + v (Sum.inr 0) ^ 2 := by
  rw [evN]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Qm, A1m, cm, dm,
    Matrix.one_apply]

theorem setupm : OMA.S_mo_116019.Setup A0m A1m Qm Rm := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;>
      simp [Fintype.sum_sum_type, Fin.sum_univ_two, A0m, Rm] <;> norm_num
  · unfold Qm
    rw [transpose_fromRows, fromCols_mul_fromRows]
    simp
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Rm] at hij ⊢
  · unfold A0m Qm
    rw [fromRows_mul]; simp
  · unfold A0m A1m
    rw [fromCols_fromRows_eq_fromBlocks, det_fromBlocks_zero₂₁]
    simp [Rm, dm, Matrix.det_fin_two]

theorem part1 : OMA.S_mo_116019.cond (fromCols A0m A1m) < OMA.S_mo_116019.cond (fromCols Qm A1m) := by
  have hS := setupm
  have hdA : IsUnit (fromCols A0m A1m).det := hS.2.2.2.2
  have hdA' : IsUnit (fromCols Qm A1m).det := (part2 2 1 A0m A1m Qm Rm (by norm_num) hS).1
  have u1 : ‖fromCols A0m A1m‖ ≤ Real.sqrt 13 := by
    apply toolB _ _ (Real.sqrt_nonneg _)
    intro v
    rw [Real.sq_sqrt (by norm_num), evA, evN]
    nlinarith [sq_nonneg (v (Sum.inl 0) - v (Sum.inl 1) / 15 - v (Sum.inr 0) / 4),
      sq_nonneg (v (Sum.inl 1) - 15 / 56 * v (Sum.inr 0)), sq_nonneg (v (Sum.inr 0))]
  have u2 : ‖(fromCols A0m A1m)⁻¹‖ ≤ Real.sqrt (15 / 2) := by
    apply toolB _ _ (Real.sqrt_nonneg _)
    intro u
    have hu : fromCols A0m A1m *ᵥ ((fromCols A0m A1m)⁻¹ *ᵥ u) = u := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hdA, one_mulVec]
    generalize (fromCols A0m A1m)⁻¹ *ᵥ u = x at hu
    rw [← hu, Real.sq_sqrt (by norm_num), evA, evN]
    nlinarith [sq_nonneg (x (Sum.inl 0) + 12 / 13 * x (Sum.inl 1) + 45 / 13 * x (Sum.inr 0)),
      sq_nonneg (x (Sum.inl 1) + 9 / 5 * x (Sum.inr 0)), sq_nonneg (x (Sum.inr 0))]
  have l1 : 59 / 5 ≤ ‖fromCols Qm A1m‖ ^ 2 := by
    have h := toolA (fromCols Qm A1m) (Sum.elim ![1, 0] ![3])
    rw [evA', evN] at h
    norm_num at h
    linarith
  have l2 : 11 ≤ ‖(fromCols Qm A1m)⁻¹‖ ^ 2 := by
    have h := toolA (fromCols Qm A1m)⁻¹ (fromCols Qm A1m *ᵥ Sum.elim ![-3, -1] ![1])
    rw [mulVec_mulVec, nonsing_inv_mul _ hdA', one_mulVec, evA', evN] at h
    norm_num at h
    linarith
  unfold OMA.S_mo_116019.cond
  have n1 := norm_nonneg (fromCols A0m A1m)
  have n2 := norm_nonneg (fromCols A0m A1m)⁻¹
  have n3 := norm_nonneg (fromCols Qm A1m)
  have n4 := norm_nonneg (fromCols Qm A1m)⁻¹
  have up : (‖fromCols A0m A1m‖ * ‖(fromCols A0m A1m)⁻¹‖) ^ 2 ≤ 13 * (15 / 2) := by
    have a1 := pow_le_pow_left₀ n1 u1 2
    have a2 := pow_le_pow_left₀ n2 u2 2
    rw [Real.sq_sqrt (by norm_num)] at a1 a2
    rw [mul_pow]
    exact mul_le_mul a1 a2 (sq_nonneg _) (by norm_num)
  have lo : 59 / 5 * 11 ≤ (‖fromCols Qm A1m‖ * ‖(fromCols Qm A1m)⁻¹‖) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul l1 l2 (by norm_num) (sq_nonneg _)
  by_contra hlt
  have h := pow_le_pow_left₀ (mul_nonneg n3 n4) (not_lt.1 hlt) 2
  linarith

end OMA.W244

theorem OMA.solution : type_of% @OMA.S_mo_116019.main :=
  ⟨⟨OMA.W244.A0m, OMA.W244.A1m, OMA.W244.Qm, OMA.W244.Rm, OMA.W244.setupm, OMA.W244.part1⟩,
    fun m k A₀ A₁ Q R hm hS => OMA.W244.part2 m k A₀ A₁ Q R hm hS⟩
