import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3.H3 := by
  intro F
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have hsub : s - Finsupp.single 1 1 ≤ s := tsub_le_self
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  rw [Finsupp.sum_of_support_subset _ (Finsupp.support_mono hsub) _ (fun _ _ => rfl)]
  exact Finset.sum_le_sum (fun x _ => hsub x)
