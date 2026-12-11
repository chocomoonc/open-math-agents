import OMAReductions.R_oeis_a348429_R1_H2_R1_H2_R1

/-! Step `oeis-a348429.R1.H2.R1.H2.R1.H1`: no m^k with 1 < m ≤ 25, not divisible by 10,
and `11 ≤ k ≤ 20` is a decimal palindrome. -/

set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_oeis_a348429_R1_H2_R1_H2_R1.H1 := by
  intro m k hm hm25 hk11 hk20 h10
  interval_cases m <;> interval_cases k <;>
    (unfold OMA.S_oeis_a348429.IsPalindrome; decide)