import OMAStatements.S_mo_448610

-- Reduce each exponent modulo the order before expanding the square.

private lemma sum_mod_order {n : ℕ} {z : ℂ} (h : IsPrimitiveRoot z n) :
    (∑ k ∈ Finset.range n, z ^ (2 * k ^ 2)) =
      ∑ k ∈ Finset.range n, z ^ ((2 * k ^ 2) % n) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h.eq_orderOf, pow_mod_orderOf]

theorem OMA.solution : type_of% @OMA.S_mo_448610.main := by
  refine ⟨?_, ?_, ?_⟩ <;> intro z h <;> rw [sum_mod_order h]
  all_goals
    have g := h.geom_sum_eq_zero (by norm_num)
    norm_num [Finset.sum_range_succ] at g ⊢
  · linear_combination 4 * g + 4 * z * h.pow_eq_one
  · linear_combination 4 * g + (8 + 4 * z) * h.pow_eq_one
  · linear_combination 8 * g + 4 * z * h.pow_eq_one
