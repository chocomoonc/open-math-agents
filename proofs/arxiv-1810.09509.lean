import OMAStatements.S_arxiv_1810_09509

open Polynomial OMA.S_arxiv_1810_09509
open scoped BigOperators

private theorem theta_zero {k : Type*} [Field k] (lam : k) :
    theta lam (FreeAlgebra.ι k (0 : Fin 2)) = lam • FreeAlgebra.ι k (0 : Fin 2) := by
  simp [theta]

private theorem theta_one {k : Type*} [Field k] (lam : k) :
    theta lam (FreeAlgebra.ι k (1 : Fin 2)) = FreeAlgebra.ι k (1 : Fin 2) := by
  simp [theta]

private theorem theta_word {k : Type*} [Field k] (lam : k) (w : List (Fin 2)) :
    theta lam (w.map (FreeAlgebra.ι k)).prod =
      lam ^ w.count 0 • (w.map (FreeAlgebra.ι k)).prod := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih]
    have hx : x = 0 ∨ x = 1 := by omega
    rcases hx with rfl | rfl
    · simp only [theta_zero, List.count_cons_self, pow_succ', smul_mul_smul_comm]
    · simp [theta_one]

private theorem theta_P {k : Type*} [Field k] (lam : k) (j i : ℕ) :
    theta lam (P k j i) = lam ^ i • P k j i := by
  classical
  unfold P
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  have hc := (Finset.mem_filter.mp hw).2
  change theta lam (List.ofFn ((FreeAlgebra.ι k) ∘ w)).prod = _
  rw [← List.map_ofFn, theta_word, hc, List.map_ofFn]
  rfl

private theorem coeff_comp_scale {k : Type*} [Field k] (g : k[X]) (lam : k) (i : ℕ) :
    (g.comp (C lam * X)).coeff i = g.coeff i * lam ^ i := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [add_comp, coeff_add, hp, hq, add_mul]
  | monomial j a =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial]
    by_cases h : j = i
    · subst j
      simp
    · simp [coeff_monomial, h]

private theorem theta_relation {k : Type*} [Field k] (g : k[X]) (lam : k) (hlam : lam ≠ 0)
    (j : ℕ) :
    lam ^ j • theta lam (sigma g j) = sigma (g.comp (C lam * X)) j := by
  have hd : (g.comp (C lam * X)).natDegree = g.natDegree := by
    rw [natDegree_comp, natDegree_C_mul_X _ hlam, mul_one]
  simp only [sigma, hd, map_sub, map_sum, map_smul, map_pow, theta_one,
    smul_sub, Finset.smul_sum, coeff_comp_scale]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hji := (Finset.mem_Icc.mp hi).1
    rw [theta_P, smul_smul, smul_smul]
    congr 1
    rw [mul_comm (lam ^ j) (g.coeff i), mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hji]
  · rw [smul_smul, mul_comm]

private theorem theta_ideal_le {k : Type*} [Field k] (g : k[X]) (lam : k) (hlam : lam ≠ 0) :
    Ig g ≤ (Ig (g.comp (C lam * X))).comap (theta lam) := by
  have hd : (g.comp (C lam * X)).natDegree = g.natDegree := by
    rw [natDegree_comp, natDegree_C_mul_X _ hlam, mul_one]
  apply TwoSidedIdeal.span_le.mpr
  rintro _ ⟨j, hj, rfl⟩
  change sigma g j ∈ (Ig (g.comp (C lam * X))).comap (theta lam)
  rw [TwoSidedIdeal.mem_comap]
  have hs : lam ^ j • theta lam (sigma g j) ∈ Ig (g.comp (C lam * X)) := by
    rw [theta_relation g lam hlam]
    exact TwoSidedIdeal.subset_span ⟨j, by simpa only [hd] using hj, rfl⟩
  have hm := (Ig (g.comp (C lam * X))).mul_mem_left
    (algebraMap k (FreeAlgebra k (Fin 2)) ((lam ^ j)⁻¹)) _ hs
  rw [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hlam), one_smul] at hm
  exact hm

private theorem theta_inv_comp {k : Type*} [Field k] (lam : k) (hlam : lam ≠ 0) :
    (theta lam⁻¹).comp (theta lam) = AlgHom.id k (FreeAlgebra k (Fin 2)) := by
  apply FreeAlgebra.hom_ext
  ext x
  fin_cases x
  · simp [theta_zero, smul_smul, mul_inv_cancel₀ hlam]
  · simp [theta_one]

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_09509.main := by
  intro k _ g _ _ lam hlam
  let g' := g.comp (C lam * X)
  have hg : g'.comp (C lam⁻¹ * X) = g := by
    dsimp [g']
    rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ hlam, C_1, one_mul, comp_X]
  let e := AlgEquiv.ofAlgHom (theta lam) (theta lam⁻¹)
    (by simpa only [inv_inv] using theta_inv_comp lam⁻¹ (inv_ne_zero hlam))
    (theta_inv_comp lam hlam)
  have forward {x : FreeAlgebra k (Fin 2)} (hx : x ∈ Ig g) : e x ∈ Ig g' :=
    (TwoSidedIdeal.mem_comap (theta lam)).mp (theta_ideal_le g lam hlam hx)
  have backward {x : FreeAlgebra k (Fin 2)} (hx : x ∈ Ig g') : e.symm x ∈ Ig g := by
    rw [← hg]
    exact (TwoSidedIdeal.mem_comap (theta lam⁻¹)).mp (theta_ideal_le g' lam⁻¹ (inv_ne_zero hlam) hx)
  have he {x : FreeAlgebra k (Fin 2)} : e x ∈ Ig g' ↔ x ∈ Ig g := by
    refine ⟨fun hx => ?_, forward⟩
    simpa only [e.symm_apply_apply] using backward hx
  have hcon : (Ig g).ringCon = (Ig g').ringCon.comap e := by
    apply RingCon.ext
    intro x y
    change (Ig g).ringCon x y ↔ (Ig g').ringCon (e x) (e y)
    rw [TwoSidedIdeal.rel_iff, TwoSidedIdeal.rel_iff, ← map_sub, he]
  refine ⟨?_, ⟨RingCon.congrₐ k e hcon, fun _ => rfl⟩⟩
  change e '' (Ig g : Set (FreeAlgebra k (Fin 2))) = (Ig g' : Set _)
  ext x
  refine ⟨?_, fun hx => ⟨e.symm x, backward hx, e.apply_symm_apply x⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact forward hy
