import OMAStatements.S_arxiv_2309_07879
import Mathlib

open OMA.S_arxiv_2309_07879

private lemma nextSilver_mem {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    0 < nextSilver z ∧ nextSilver z ≤ 1 := by
  unfold nextSilver
  have hsq : 0 < Real.sqrt (1 + (1 - z) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · exact mul_pos hz0 (by linarith)
  · have h1 : (1 - z + Real.sqrt (1 + (1 - z) ^ 2)) * z ≤ 1 ↔
        z * Real.sqrt (1 + (1 - z) ^ 2) ≤ 1 - z * (1 - z) := by
      constructor <;> intro h <;> linarith
    rw [mul_comm, h1]
    have hrhs : 0 ≤ 1 - z * (1 - z) := by nlinarith
    have hsq_le : (z * Real.sqrt (1 + (1 - z) ^ 2)) ^ 2 ≤ (1 - z * (1 - z)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hdiff : (1 - z * (1 - z)) ^ 2 - z ^ 2 * (1 + (1 - z) ^ 2) = (1 - z) ^ 2 := by ring
      nlinarith [sq_nonneg (1 - z)]
    nlinarith [mul_nonneg hz0.le hsq.le]

private lemma silver_mem (κ : ℝ) (hκ : 1 ≤ κ) (i : ℕ) :
    0 < silver κ i ∧ silver κ i ≤ 1 := by
  induction i with
  | zero =>
    simp only [silver]
    exact ⟨by positivity, div_le_one_of_le₀ hκ (by linarith)⟩
  | succ i ih =>
    exact nextSilver_mem ih.1 ih.2

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_07879.main := by
  intro κ hκ i
  set z : ℝ := silver κ i
  obtain ⟨hz0, hz1⟩ := silver_mem κ hκ i
  set w : ℝ := nextSilver z
  obtain ⟨hw0, hw1⟩ := nextSilver_mem hz0 hz1
  change ((1 - w) / (1 + w)) ^ 2 ≤ (((1 - z) / (1 + z)) ^ 2) ^ 2
  have hbase : (1 - w) / (1 + w) ≤ ((1 - z) / (1 + z)) ^ 2 := by
    have h1w : 0 < 1 + w := by linarith
    have h1z : 0 < 1 + z := by linarith
    rw [div_pow, div_le_div_iff₀ h1w (sq_pos_of_pos h1z)]
    have hstep : 2 ≤ (1 - z + Real.sqrt (1 + (1 - z) ^ 2)) * (1 + z ^ 2) := by
      have hrad : 2 - (1 - z) * (1 + z ^ 2) ≤ (1 + z ^ 2) * Real.sqrt (1 + (1 - z) ^ 2) := by
        have hsq_pos : 0 ≤ (1 + z ^ 2) * Real.sqrt (1 + (1 - z) ^ 2) := by positivity
        have hsq_le : (2 - (1 - z) * (1 + z ^ 2)) ^ 2 ≤
            ((1 + z ^ 2) * Real.sqrt (1 + (1 - z) ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          have hdiff : (1 + z ^ 2) ^ 2 * (1 + (1 - z) ^ 2) - (2 - (1 - z) * (1 + z ^ 2)) ^ 2 =
              (1 - z) ^ 4 := by ring
          have h4 : 0 ≤ (1 - z) ^ 4 := by positivity
          linarith
        nlinarith
      linarith
    have hw_def : w = z * (1 - z + Real.sqrt (1 + (1 - z) ^ 2)) := rfl
    have h4z : 4 * z ≤ w * (2 * (1 + z ^ 2)) := by
      rw [hw_def]
      nlinarith
    nlinarith
  have hnn : 0 ≤ (1 - w) / (1 + w) := div_nonneg (by linarith) (by linarith)
  exact pow_le_pow_left₀ hnn hbase 2
