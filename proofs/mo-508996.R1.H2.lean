import OMAReductions.R_mo_508996_R1

-- Credit: @Inous2018

theorem OMA.solution : OMA.R_mo_508996_R1.H2 := by
  intro G _ _ _ C H
  classical
  simp_rw [Nat.card_eq_fintype_card]
  norm_cast
  rw [← Fintype.card_pi]
  let e₁ : (∀ i : Fin 3, {x : G // x ∈ C i ∧ x ∈ H}) ≃
      {s : Fin 3 → G // (∀ i, s i ∈ C i) ∧ Subgroup.closure (Set.range s) ≤ H} :=
    { toFun := fun f =>
        ⟨fun i => (f i).1, fun i => (f i).2.1,
          by rw [Subgroup.closure_le, Set.range_subset_iff]; exact fun i => (f i).2.2⟩
      invFun := fun s i =>
        ⟨s.1 i, s.2.1 i, by
          have h := s.2.2
          rw [Subgroup.closure_le, Set.range_subset_iff] at h
          exact h i⟩
      left_inv := fun f => by ext i; rfl
      right_inv := fun s => by ext i; rfl }
  let e₂ : {s : Fin 3 → G // (∀ i, s i ∈ C i) ∧ Subgroup.closure (Set.range s) ≤ H} ≃
      Σ K : {K : Subgroup G // K ≤ H},
        {s : Fin 3 → G // (∀ i, s i ∈ C i) ∧ Subgroup.closure (Set.range s) = K.1} :=
    { toFun := fun s =>
        ⟨⟨Subgroup.closure (Set.range s.1), s.2.2⟩, ⟨s.1, s.2.1, rfl⟩⟩
      invFun := fun ⟨K, s⟩ =>
        ⟨s.1, s.2.1, by rw [s.2.2]; exact K.2⟩
      left_inv := fun s => rfl
      right_inv := fun ⟨⟨K, hK⟩, ⟨s, hs1, hs2⟩⟩ => by
        dsimp only
        cases hs2
        rfl }
  rw [Fintype.card_congr (e₁.trans e₂), Fintype.card_sigma]
  rw [← Finset.sum_filter,
    Finset.sum_subtype (Finset.univ.filter (· ≤ H)) (p := (· ≤ H)) (fun _ => by simp)]
