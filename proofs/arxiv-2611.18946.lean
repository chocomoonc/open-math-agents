import OMAStatements.S_arxiv_2611_18946

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_18946.main := by
  intro ι charge flow start n hrec i
  have hsum : ∀ m : ℕ, m ≤ n →
      (∑ k ∈ Finset.range m, flow i (start + k + 1)) = charge i start - charge i (start + m) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega)]
      have hstep := hrec i m (by omega)
      have heq : start + (m + 1) = start + m + 1 := by omega
      rw [heq, hstep]
      ring
  have hmain := hsum n le_rfl
  refine ⟨hmain, fun h => by rw [hmain, h, sub_self]⟩
