import OMAStatements.S_arxiv_2104_11686

/-!
# Riesz means and spectral counting
Credit: @Oceanswave

Following Buoso, Luzzini, Provenzano and Stubbe, each eigenvalue below
the cutoff contributes an integral of a translated power. Local finiteness
makes the sum finite. The integrability threshold at the upper endpoint
is exactly the assumption that the order is positive.
-/

open Set MeasureTheory OMA.S_arxiv_2104_11686

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11686.main := by
  classical
  intro σ hσ hfin p z hp hz
  let s := (hfin z).toFinset
  let W (t : ℝ) := (z-t)^(p-1)
  let F (j : ℕ) := (Ioc (σ j) z).indicator W
  have mem (j : ℕ) : j ∈ s ↔ σ j < z := (hfin z).mem_toFinset
  have hr : -1 < p-1 := by linarith
  have powInt : IntervalIntegrable W volume 0 z := by
    simpa [W] using
      (intervalIntegral.intervalIntegrable_rpow' (a := z) (b := 0) hr).comp_sub_left z
  have intF (j : ℕ) : IntervalIntegrable (F j) volume 0 z :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mp powInt).indicator measurableSet_Ioc)
  have term (j : ℕ) (hj : j ∈ s) :
      p * (∫ t in (0:ℝ)..z, F j t) = (max (z-σ j) 0)^p := by
    have hlt := (mem j).mp hj
    have sub : Ioc (σ j) z ⊆ Ioc (0:ℝ) z := Ioc_subset_Ioc_left (hσ j)
    rw [intervalIntegral.integral_of_le hz.le]
    unfold F
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr sub, ← intervalIntegral.integral_of_le hlt.le]
    dsimp only [W]
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^(p-1)) z,
      integral_rpow (Or.inl hr),sub_self,sub_add_cancel,
      Real.zero_rpow hp.ne',sub_zero,max_eq_left (sub_nonneg.mpr hlt.le)]
    field_simp
  have count (t : ℝ) (ht : t ≤ z) :
      spectralCount σ t = ∑ j ∈ s, if σ j < t then (1:ℝ) else 0 := by
    apply tsum_eq_sum
    intro j hj
    apply if_neg
    exact fun h => hj ((mem j).mpr (h.trans_le ht))
  have integrals : (∫ t in (0:ℝ)..z, W t * spectralCount σ t) =
      ∫ t in (0:ℝ)..z, ∑ j ∈ s, F j t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hz.le] at ht
    change W t * spectralCount σ t = ∑ j ∈ s, F j t
    rw [count t ht.2,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : σ j < t
    · simp [F,Set.indicator_of_mem (show t ∈ Ioc (σ j) z from ⟨h,ht.2⟩),h]
    · simp [F,h]
  rw [tsum_eq_sum (s := s) (fun j hj => show (max (z-σ j) 0)^p = 0 by
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt (fun h => hj ((mem j).mpr h)))),
      Real.zero_rpow hp.ne']),integrals,intervalIntegral.integral_finsetSum (fun j _ => intF j),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => (term j hj).symm
