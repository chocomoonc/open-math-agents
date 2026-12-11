import OMAReductions.R_oeis_a087666_R1_H3_R1

-- Credit: @eltociear
-- From x ^ 2 ≤ C * n over ℤ: |x| ≤ √(C n) = √C · √n ≤ (C + 1) · √n, since √C ≤ C + 1.

namespace OMA.A087666H3R1H1

private lemma key (x : ℤ) (C n : ℕ) (h : x ^ 2 ≤ (C : ℤ) * (n : ℤ)) :
    |(x : ℝ)| ≤ ((C : ℝ) + 1) * Real.sqrt (n : ℝ) := by
  have h' : (x : ℝ) ^ 2 ≤ (C : ℝ) * (n : ℝ) := by exact_mod_cast h
  have hs : |(x : ℝ)| ≤ Real.sqrt ((C : ℝ) * (n : ℝ)) := Real.abs_le_sqrt h'
  rw [Real.sqrt_mul (by positivity)] at hs
  have hC : Real.sqrt (C : ℝ) ≤ (C : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [(Nat.cast_nonneg C : (0 : ℝ) ≤ C)]⟩
  exact hs.trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))

end OMA.A087666H3R1H1

open OMA.S_oeis_a087666 in
theorem OMA.solution : OMA.R_oeis_a087666_R1_H3_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨(C : ℝ) + 1, by positivity, fun n hn => ?_⟩
  have h := OMA.A087666H3R1H1.key _ C n (hC n hn)
  push_cast at h
  exact h
