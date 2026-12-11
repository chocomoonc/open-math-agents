import OMAStatements.S_arxiv_2610_22550

open OMA.S_arxiv_2610_22550

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22550.main := by
  intro ι _ w x t hw
  have hmean : mean w (fun i => mean w x + t * (x i - mean w x)) = mean w x := by
    unfold mean
    have h1 : (∑ i : ι, w i * ((∑ j : ι, w j * x j) + t * (x i - ∑ j : ι, w j * x j))) =
        ∑ i : ι, (w i * (∑ j : ι, w j * x j) + t * (w i * x i - w i * (∑ j : ι, w j * x j))) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hw, one_mul]
    ring
  unfold variance
  rw [hmean]
  have h2 : (∑ i : ι, w i * (mean w x + t * (x i - mean w x) - mean w x) ^ 2) =
      ∑ i : ι, t ^ 2 * (w i * (x i - mean w x) ^ 2) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h2, ← Finset.mul_sum]
