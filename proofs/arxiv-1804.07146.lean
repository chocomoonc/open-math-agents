import OMAStatements.S_arxiv_1804_07146

open OMA.S_arxiv_1804_07146

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_07146.main := by
  intro G _ k ℓ g
  classical
  let α := Fin k ⊕ Fin k
  let val : α → G := Sum.elim g (fun j => (g j)⁻¹)
  let evalSym : Sym α ℓ → G := fun s => (s.1.map val).prod
  have hsub : wordProducts g ℓ ⊆ Finset.univ.image evalSym := by
    intro x hx
    unfold wordProducts at hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨w, _, rfl⟩
    let s : Sym α ℓ := ⟨Finset.univ.val.map w, by simp⟩
    rw [Finset.mem_image]
    refine ⟨s, Finset.mem_univ s, ?_⟩
    dsimp [evalSym, s]
    rw [Multiset.map_map]
    rfl
  calc (wordProducts g ℓ).card
      ≤ (Finset.univ.image evalSym).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Sym α ℓ)).card := Finset.card_image_le
    _ = Fintype.card (Sym α ℓ) := Finset.card_univ
    _ = (Fintype.card α + ℓ - 1).choose ℓ := Sym.card_sym_eq_choose ℓ
    _ = (2 * k + ℓ - 1).choose ℓ := by
        simp [α, two_mul]
