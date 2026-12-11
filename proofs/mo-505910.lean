import OMAStatements.S_mo_505910
import Mathlib

namespace OMA.S_mo_505910

private lemma pderiv_x_zero : MvPowerSeries.pderiv ℂ 0 x = 1 := by
  simp [x]

private lemma pderiv_x_one : MvPowerSeries.pderiv ℂ 1 x = 0 := by
  simp [x]

private lemma pderiv_y_zero : MvPowerSeries.pderiv ℂ 0 y = 0 := by
  simp [y]

private lemma pderiv_y_one : MvPowerSeries.pderiv ℂ 1 y = 1 := by
  simp [y]

private lemma minor_x2_y2 : minor (x ^ 2) (y ^ 2) = 4 * x * y := by
  unfold minor
  simp only [pow_two, Derivation.leibniz, smul_eq_mul, pderiv_x_zero, pderiv_x_one,
    pderiv_y_zero, pderiv_y_one]
  ring

private lemma minor_x2_xy2 : minor (x ^ 2) (x * y ^ 2) = 4 * x ^ 2 * y := by
  unfold minor
  simp only [pow_two, Derivation.leibniz, smul_eq_mul, pderiv_x_zero, pderiv_x_one,
    pderiv_y_zero, pderiv_y_one]
  ring

private lemma minor_y2_xy2 : minor (y ^ 2) (x * y ^ 2) = -2 * y ^ 3 := by
  unfold minor
  simp only [pow_two, Derivation.leibniz, smul_eq_mul, pderiv_x_zero, pderiv_x_one,
    pderiv_y_zero, pderiv_y_one]
  ring

private theorem w_main :
    Ideal.span {x ^ 2, y ^ 2} = Ideal.span {x ^ 2, y ^ 2, x * y ^ 2} ∧
      Jac ![x ^ 2, y ^ 2] = Ideal.span {4 * x * y} ∧
      Jac ![x ^ 2, y ^ 2, x * y ^ 2] = Ideal.span {4 * x * y, 4 * x ^ 2 * y, -2 * y ^ 3} ∧
      Jac ![x ^ 2, y ^ 2] < Jac ![x ^ 2, y ^ 2, x * y ^ 2] := by
  have h1 : Ideal.span ({x ^ 2, y ^ 2} : Set R) = Ideal.span {x ^ 2, y ^ 2, x * y ^ 2} := by
    apply le_antisymm
    · exact Ideal.span_mono (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto)
    · rw [Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mul_mem_left _ x (Ideal.subset_span (by simp))
  have h2 : Jac ![x ^ 2, y ^ 2] = Ideal.span {4 * x * y} := by
    unfold Jac
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      fin_cases i <;> fin_cases j <;> simp_all [minor_x2_y2]
    · rintro rfl
      exact ⟨0, 1, by decide, minor_x2_y2.symm⟩
  have h3 : Jac ![x ^ 2, y ^ 2, x * y ^ 2] = Ideal.span {4 * x * y, 4 * x ^ 2 * y, -2 * y ^ 3} := by
    unfold Jac
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      fin_cases i <;> fin_cases j <;>
        simp_all [minor_x2_y2, minor_x2_xy2, minor_y2_xy2]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, 1, by decide, minor_x2_y2.symm⟩
      · exact ⟨0, 2, by decide, minor_x2_xy2.symm⟩
      · exact ⟨1, 2, by decide, minor_y2_xy2.symm⟩
  have h4 : Jac ![x ^ 2, y ^ 2] < Jac ![x ^ 2, y ^ 2, x * y ^ 2] := by
    rw [h2, h3]
    refine lt_of_le_of_ne (Ideal.span_mono (by simp)) ?_
    intro heq
    have hmem : -2 * y ^ 3 ∈ Ideal.span ({4 * x * y} : Set R) := by
      rw [heq]
      exact Ideal.subset_span (by simp)
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨g, hg⟩ := hmem
    have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 3)) hg
    have hlhs : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 3) (-2 * y ^ 3) = (-2 : ℂ) := by
      have hy3 : y ^ 3 = MvPowerSeries.monomial (Finsupp.single (1 : Fin 2) 3) (1 : ℂ) := by
        simp [y, MvPowerSeries.X_pow_eq]
      have hneg : (-2 : R) * y ^ 3 = (-2 : ℂ) • y ^ 3 := by
        rw [Algebra.smul_def, map_neg, map_ofNat]
      rw [hneg, map_smul, hy3, MvPowerSeries.coeff_monomial_same]
      simp
    have hrhs : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 3) (4 * x * y * g) = 0 := by
      have hmul : 4 * x * y * g = x * (4 * y * g) := by ring
      rw [hmul, MvPowerSeries.coeff_mul]
      refine Finset.sum_eq_zero (fun p hp => ?_)
      have hp_eq : p.1 + p.2 = Finsupp.single (1 : Fin 2) 3 :=
        Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      have hp0 : p.1 0 = 0 := by
        have hsum0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) hp_eq
        simp at hsum0
        omega
      have hcx : MvPowerSeries.coeff p.1 x = 0 := by
        rw [x, MvPowerSeries.coeff_X]
        rw [if_neg]
        intro hpeq
        have := congrArg (fun d : Fin 2 →₀ ℕ => d 0) hpeq
        simp [hp0] at this
      rw [hcx, zero_mul]
    rw [hlhs, hrhs] at hcoeff
    norm_num at hcoeff
  exact ⟨h1, h2, h3, h4⟩

end OMA.S_mo_505910

theorem OMA.solution : type_of% @OMA.S_mo_505910.main := OMA.S_mo_505910.w_main
