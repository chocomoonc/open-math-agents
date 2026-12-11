import OMAStatements.S_arxiv_2406_18855

open OMA.S_arxiv_2406_18855

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_18855.main := by
  intro n c a
  dsimp only
  constructor
  · congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Real.exp_sum]
    congr 1
    have hcomp : ∑ i : Fin n, a (grid (σ i)) = ∑ i : Fin n, a (grid i) :=
      Equiv.sum_comp σ (fun i => a (grid i))
    have hsplit : ∑ i : Fin n, (-c (grid i) (grid (σ i)) - a (grid i) - a (grid (σ i))) =
        -(∑ i : Fin n, c (grid i) (grid (σ i))) - (∑ i : Fin n, a (grid i)) -
          (∑ i : Fin n, a (grid (σ i))) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [hsplit, hcomp]
    ring
  · unfold partition
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
