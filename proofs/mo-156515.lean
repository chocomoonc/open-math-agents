import OMAStatements.S_mo_156515

namespace OMA.S_mo_156515

private lemma isLeast_pair {A B : ℝ} (hA : 0 < A) (hAB : 6 * A / 5 ≤ B) :
    IsLeast (Set.range (fun t => A * edgeCost (1 - t) + B * edgeCost t)) (11 * A / 10) := by
  refine ⟨⟨0, ?_⟩, ?_⟩
  · simp [edgeCost]
    ring
  · rintro _ ⟨t, rfl⟩
    simp only [edgeCost]
    have h1 : 1 - |t| ≤ |1 - t| := by
      have := abs_sub_abs_le_abs_sub (1 : ℝ) t
      simp only [abs_one] at this
      linarith
    have h2 : t ≤ |t| := le_abs_self t
    have h3 : 0 ≤ |t| := abs_nonneg t
    nlinarith [sq_nonneg t]

end OMA.S_mo_156515

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156515.main) := by
  intro h
  have h1 : OMA.S_mo_156515.CostData 1 1 3 (11 / 10) (11 / 10) (11 / 5) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa using OMA.S_mo_156515.isLeast_pair (A := 1) (B := 1 + 3) (by norm_num) (by norm_num)
    · simpa using OMA.S_mo_156515.isLeast_pair (A := 1) (B := 1 + 3) (by norm_num) (by norm_num)
    · convert OMA.S_mo_156515.isLeast_pair (A := 1 + 1) (B := 3) (by norm_num) (by norm_num) using 1
      norm_num
  have h2 : OMA.S_mo_156515.CostData 1 1 4 (11 / 10) (11 / 10) (11 / 5) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa using OMA.S_mo_156515.isLeast_pair (A := 1) (B := 1 + 4) (by norm_num) (by norm_num)
    · simpa using OMA.S_mo_156515.isLeast_pair (A := 1) (B := 1 + 4) (by norm_num) (by norm_num)
    · convert OMA.S_mo_156515.isLeast_pair (A := 1 + 1) (B := 4) (by norm_num) (by norm_num) using 1
      norm_num
  have heq := h 1 1 3 1 1 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ⟨11 / 10, 11 / 10, 11 / 5, h1, h2⟩
  norm_num at heq
