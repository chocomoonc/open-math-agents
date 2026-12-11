import OMAReductions.R_oeis_a237721_R1_H1_R1

-- Step oeis-a237721.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a237721.R1.H1.R1
-- Credit: @sonyafarmer54-art
-- H1 := (∀ z : ℝ, 73.2 ≤ z →     64 * Real.pi ^ 2 * (Chebyshev.psi z - z) ^ 2 < z * (Real.log z) ^ 4) →   (∀ z : ℝ, 73.2 ≤ z →     |Chebyshev.psi z - z| < Real.sqrt z * (Real.log z) ^ 2 / (8 * Real.pi))

theorem OMA.a237721_bridge (ψ : ℝ → ℝ)
    (h : ∀ z : ℝ, 73.2 ≤ z → 64 * Real.pi ^ 2 * (ψ z - z) ^ 2 < z * (Real.log z) ^ 4) :
    ∀ z : ℝ, 73.2 ≤ z → |ψ z - z| < Real.sqrt z * (Real.log z) ^ 2 / (8 * Real.pi) := by
  intro z hz
  have hz0 : 0 ≤ z := by
    have h73 : (0 : ℝ) ≤ 73.2 := by norm_num
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 := h z hz
  rw [lt_div_iff₀ (by positivity)]
  have hs : 0 ≤ Real.sqrt z * (Real.log z) ^ 2 := by positivity
  have e1 : (|ψ z - z| * (8 * Real.pi)) ^ 2 = 64 * Real.pi ^ 2 * (ψ z - z) ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  have e2 : (Real.sqrt z * (Real.log z) ^ 2) ^ 2 = z * (Real.log z) ^ 4 := by
    rw [mul_pow, Real.sq_sqrt hz0]
    ring
  have hsq : (|ψ z - z| * (8 * Real.pi)) ^ 2 < (Real.sqrt z * (Real.log z) ^ 2) ^ 2 := by
    rw [e1, e2]
    exact h1
  exact lt_of_pow_lt_pow_left₀ 2 hs hsq

theorem OMA.solution : OMA.R_oeis_a237721_R1_H1_R1.H1 := by
  intro h
  exact OMA.a237721_bridge Chebyshev.psi h
