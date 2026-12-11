import OMAReductions.R_oeis_a081978_R1

-- Step oeis-a081978.R1.H1: hypothesis H1 of reduction oeis-a081978.R1
-- Credit: @edward

theorem OMA.solution : OMA.R_oeis_a081978_R1.H1 := by
  intro j hj1 hj10
  interval_cases j
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨7, by decide, by decide⟩
  · exact ⟨11, by decide, by decide⟩
  · exact ⟨31, by decide, by decide⟩
  · exact ⟨23, by decide, by decide⟩
  · refine ⟨127, by decide, ?_⟩
    have h127 : OMA.S_oeis_a081978.tri 127 = 64 * 127 := by decide
    have hcop : Nat.Coprime 64 127 := by decide
    have h1 : (Nat.divisors 64).card = 7 := by decide
    have h2 : (Nat.divisors 127).card = 2 := by decide
    rw [h127, hcop.card_divisors_mul, h1, h2]
  · exact ⟨15, by decide, by decide⟩
  · exact ⟨24, by decide, by decide⟩
  · exact ⟨32, by decide, by decide⟩
