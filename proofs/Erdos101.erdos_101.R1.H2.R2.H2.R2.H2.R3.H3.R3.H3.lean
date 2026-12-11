import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3_H3_R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3_H3_R3.H3 := by
  intro F
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
  have hF : s + Finsupp.single 0 1 ∈ F.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    apply hs
    simp [h0]
  have hle : s.sum (fun _ e => e) ≤ (s + Finsupp.single 0 1).sum (fun _ e => e) := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    omega
  exact hle.trans (MvPolynomial.le_totalDegree hF)
