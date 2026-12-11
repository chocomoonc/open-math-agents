import OMAReductions.R_erdos_132_R2_H1_R1_H2_R1

open OMA.S_erdos_132 (pairMultiplicity)

theorem OMA.solution : OMA.R_erdos_132_R2_H1_R1_H2_R1.H1 := by
  classical
  intro A d u v hu hv huv hduv hd hab
  set Su := A.filter (fun x => dist x u = d) with hSu
  set Sv := A.filter (fun x => dist x v = d) with hSv
  have hsub : A.offDiag.filter (fun p => dist p.1 p.2 = d) ⊆
      ((Su.image (fun x => (x, u))) ∪ (Su.image (fun x => (u, x)))) ∪
      ((Sv.image (fun x => (x, v))) ∪ (Sv.image (fun x => (v, x)))) := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hp, hxy⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hp
    simp only at hxy hx hy hne
    by_cases hxu : x = u
    · subst hxu
      refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, ?_, rfl⟩))
      exact Finset.mem_filter.mpr ⟨hy, by rw [dist_comm]; exact hxy⟩
    by_cases hyu : y = u
    · subst hyu
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩, rfl⟩))
    by_cases hxv : x = v
    · subst hxv
      refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, ?_, rfl⟩))
      exact Finset.mem_filter.mpr ⟨hy, by rw [dist_comm]; exact hxy⟩
    by_cases hyv : y = v
    · subst hyv
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩, rfl⟩))
    exfalso
    apply hab
    refine Finset.mem_image.mpr ⟨(x, y), ?_, hxy⟩
    refine Finset.mem_offDiag.mpr ⟨?_, ?_, hne⟩
    · simp [hx, hxu, hxv]
    · simp [hy, hyu, hyv]
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le ((Su.image (fun x => (x, u))) ∪ (Su.image (fun x => (u, x))))
    ((Sv.image (fun x => (x, v))) ∪ (Sv.image (fun x => (v, x))))
  have hc3 := Finset.card_union_le (Su.image (fun x => (x, u))) (Su.image (fun x => (u, x)))
  have hc4 := Finset.card_union_le (Sv.image (fun x => (x, v))) (Sv.image (fun x => (v, x)))
  have i1 := Finset.card_image_le (s := Su) (f := fun x => (x, u))
  have i2 := Finset.card_image_le (s := Su) (f := fun x => (u, x))
  have i3 := Finset.card_image_le (s := Sv) (f := fun x => (x, v))
  have i4 := Finset.card_image_le (s := Sv) (f := fun x => (v, x))
  have hUnion : Su ∪ Sv ⊆ A \ {u, v} := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨hxA, hxd⟩ := Finset.mem_filter.mp h
      refine Finset.mem_sdiff.mpr ⟨hxA, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro rfl; simp at hxd; linarith
      · rintro rfl; exact hduv (by rw [dist_comm]; exact hxd)
    · obtain ⟨hxA, hxd⟩ := Finset.mem_filter.mp h
      refine Finset.mem_sdiff.mpr ⟨hxA, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro rfl; exact hduv hxd
      · rintro rfl; simp at hxd; linarith
  have hInter : Su ∩ Sv ⊆ A.filter (fun x => dist x u = d ∧ dist x v = d) := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
    obtain ⟨hxA, hxu⟩ := Finset.mem_filter.mp h1
    exact Finset.mem_filter.mpr ⟨hxA, hxu, (Finset.mem_filter.mp h2).2⟩
  have hU := Finset.card_le_card hUnion
  have hI := (Finset.card_le_card hInter).trans
    (OMA.R_erdos_132_R2.card_circle_inter_le_two A u v huv d d)
  have hUI := Finset.card_union_add_card_inter Su Sv
  have hsd : (A \ {u, v}).card = A.card - 2 := by
    rw [Finset.card_sdiff_of_subset (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)]
    rw [Finset.card_pair huv]
  have hA2 : 2 ≤ A.card := by
    have : ({u, v} : Finset _) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rwa [Finset.card_pair huv] at this
  unfold pairMultiplicity
  apply Nat.div_le_of_le_mul
  omega
