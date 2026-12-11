import OMAStatements.S_arxiv_2510_11015

open OMA.S_arxiv_2510_11015

private lemma queueLength_le {n : ℕ} (event : ℕ → Event n) (initial : ℕ) (j : Fin n) :
    ∀ k : ℕ, queueLength event none initial k ≤ queueLength event (some j) initial k
  | 0 => le_rfl
  | k + 1 => by
    have ih := queueLength_le event initial j k
    unfold queueLength
    cases event k with
    | arrival => dsimp only; omega
    | completion i =>
      dsimp only
      have hne : (none : Option (Fin n)) ≠ some i := by simp
      simp only [hne, ↓reduceIte]
      split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_11015.main := by
  intro n event time _ _ hTime initial j t
  exact queueLength_le event initial j (eventCount time hTime t)
