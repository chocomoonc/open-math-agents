import OMAReductions.R_Kakeya_kakeya_set_conjecture_R1_H2_R1
import Mathlib

/-! A summable budget for the countable exceptional set and the zero-radius indices
turns the given cover into a cover by strictly positive-radius balls. -/

open scoped ENNReal

theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1.H1
  intro h n hn F hF s hs hsn
  obtain ⟨ε, hε, lowerBound⟩ := h hn F hF s hs hsn
  refine ⟨ENNReal.ofReal (ε / 2), ENNReal.ofReal_pos.mpr (by positivity), ?_⟩
  intro x r Z hZ cover hr
  let : Countable Z := hZ.to_subtype
  let : Infinite (ℕ ⊕ Z) := Infinite.of_injective Sum.inl Sum.inl_injective
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ℕ ⊕ Z) := nonempty_equiv_of_countable
  let budget : ℝ≥0∞ := min 1 (ENNReal.ofReal (ε / 4))
  have budget_pos : 0 < budget := lt_min zero_lt_one (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨w, hwpos, hwsum⟩ := ENNReal.exists_pos_sum_of_countable budget_pos.ne' (ℕ ⊕ Z)
  let ρ (i : ℕ ⊕ Z) : ℝ := (w i : ℝ) ^ s⁻¹
  have ρ_pos (i : ℕ ⊕ Z) : 0 < ρ i := by
    exact Real.rpow_pos_of_pos (by exact_mod_cast hwpos i) _
  have ρ_le_one (i : ℕ ⊕ Z) : ρ i ≤ 1 := by
    have hwi : (w i : ℝ≥0∞) ≤ 1 :=
      ((ENNReal.le_tsum i).trans hwsum.le).trans (min_le_left _ _)
    apply Real.rpow_le_one (by positivity) _ (inv_nonneg.mpr hs.le)
    exact_mod_cast hwi
  have ρ_weight (i : ℕ ⊕ Z) : ENNReal.ofReal (ρ i) ^ s = (w i : ℝ≥0∞) := by
    rw [ENNReal.ofReal_rpow_of_pos (ρ_pos i)]
    dsimp only [ρ]
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hs.ne', Real.rpow_one]
    simp
  let centers : ℕ ⊕ Z → EuclideanSpace ℝ (Fin n) := Sum.elim x Subtype.val
  let radii : ℕ ⊕ Z → ℝ :=
    Sum.elim (fun j => if 0 < r j then r j else ρ (Sum.inl j)) (fun z => ρ (Sum.inr z))
  have radii_bounds (i : ℕ ⊕ Z) : 0 < radii i ∧ radii i ≤ 1 := by
    cases i with
    | inl j =>
      by_cases hj : 0 < r j
      · simpa [radii, hj] using And.intro hj (hr j).2
      · simpa [radii, hj] using And.intro (ρ_pos (Sum.inl j)) (ρ_le_one (Sum.inl j))
    | inr z => exact ⟨ρ_pos _, ρ_le_one _⟩
  have new_cover : F ⊆ ⋃ j, Metric.ball (centers (e j)) (radii (e j)) := by
    intro y hy
    apply Set.mem_iUnion.mpr
    rcases cover hy with hyZ | hyballs
    · let i : ℕ ⊕ Z := Sum.inr ⟨y, hyZ⟩
      refine ⟨e.symm i, ?_⟩
      rw [e.apply_symm_apply]
      exact Metric.mem_ball_self (ρ_pos i)
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyballs
      have hjpos : 0 < r j := dist_nonneg.trans_lt (Metric.mem_ball.mp hj)
      refine ⟨e.symm (Sum.inl j), ?_⟩
      rw [e.apply_symm_apply]
      simpa [centers, radii, hjpos] using hj
  have hnew := lowerBound (centers ∘ e) (radii ∘ e) new_cover
    (fun j => radii_bounds (e j))
  change ENNReal.ofReal ε ≤ ∑' j, ENNReal.ofReal (radii (e j)) ^ s at hnew
  rw [e.tsum_eq (fun i => ENNReal.ofReal (radii i) ^ s)] at hnew
  let originalWeight : ℕ ⊕ Z → ℝ≥0∞ :=
    Sum.elim (fun j => ENNReal.ofReal (r j) ^ s) (fun _ => 0)
  have weight_le (i : ℕ ⊕ Z) :
      ENNReal.ofReal (radii i) ^ s ≤ originalWeight i + (w i : ℝ≥0∞) := by
    cases i with
    | inl j =>
      by_cases hj : 0 < r j
      · simp [radii, originalWeight, hj]
      · simp [radii, originalWeight, hj, ρ_weight]
    | inr z => simp [radii, originalWeight, ρ_weight]
  have original_sum :
      (∑' i, originalWeight i) = ∑' j, ENNReal.ofReal (r j) ^ s := by
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    simp [originalWeight]
  have extra_sum : (∑' i, (w i : ℝ≥0∞)) ≤ ENNReal.ofReal (ε / 2) :=
    hwsum.le.trans ((min_le_right _ _).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  apply ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top
  calc
    ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    _ ≤ ∑' i, ENNReal.ofReal (radii i) ^ s := hnew
    _ ≤ ∑' i, (originalWeight i + (w i : ℝ≥0∞)) := ENNReal.tsum_le_tsum weight_le
    _ ≤ (∑' j, ENNReal.ofReal (r j) ^ s) + ENNReal.ofReal (ε / 2) := by
      rw [ENNReal.tsum_add, original_sum]
      exact add_le_add_right extra_sum _
