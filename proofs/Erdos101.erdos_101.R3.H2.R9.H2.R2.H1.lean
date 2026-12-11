import OMAReductions.R_Erdos101_erdos_101_R3_H2_R9_H2_R2
import Mathlib

open EuclideanGeometry
open scoped BigOperators Classical

private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma pencil_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p : ℝ²} (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_through (hA L hLA) hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_through (hA M hMA) hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard (L) (hL : L ∈ pencil) : (others L).card = 3 := by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_points (hA L hLA)]
  have hsub : pencil.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  calc
    3 * pencil.card = ∑ L ∈ pencil, (others L).card := by
      simp [Finset.sum_congr rfl hcard, mul_comm]
    _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hp

private lemma mem_after_restriction {S T : Finset ℝ²} (hTS : T ⊆ S) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hkeep : ∀ p ∈ S, p ∈ L → p ∈ T) :
    L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
  obtain ⟨⟨a, ha, b, hb, hab, he⟩, hcard⟩ := hL
  have haL : a ∈ L := he ▸ left_mem_affineSpan_pair ℝ a b
  have hbL : b ∈ L := he ▸ right_mem_affineSpan_pair ℝ a b
  refine ⟨⟨a, hkeep a ha haL, b, hkeep b hb hbL, hab, he⟩, ?_⟩
  have hinter : (L : Set ℝ²) ∩ T = (L : Set ℝ²) ∩ S :=
    Set.ext fun p => ⟨fun h => ⟨h.1, hTS h.2⟩, fun h => ⟨h.1, hkeep p h.2 h.1⟩⟩
  rw [hinter]
  exact hcard

private lemma secant_nonanchor_le_two {T B : Finset ℝ²}
    (hnc : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T)
    {a b : ℝ²} (haB : a ∈ B) (hbB : b ∈ B) (hab : a ≠ b) :
    ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2 := by
  by_contra hgt
  obtain ⟨Z, hZsub, hZ3⟩ := Finset.exists_subset_card_eq
    (by omega : 3 ≤ ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])).card)
  have hZU : Z ⊆ T \ B := hZsub.trans (Finset.filter_subset _ _)
  have haZ : a ∉ Z := fun h => (Finset.mem_sdiff.mp (hZU h)).2 haB
  have hbZ : b ∉ Z := fun h => (Finset.mem_sdiff.mp (hZU h)).2 hbB
  let Z5 : Finset ℝ² := insert a (insert b Z)
  have hZ5card : Z5.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, haZ]),
      Finset.card_insert_of_notMem hbZ, hZ3]
  have hZ5sub : (Z5 : Set ℝ²) ⊆ (T : Set ℝ²) := by
    intro x hx
    have hx' : x = a ∨ x = b ∨ x ∈ Z := by simpa [Z5] using hx
    rcases hx' with rfl | rfl | hxZ
    · exact Finset.mem_coe.mpr (hBT haB)
    · exact Finset.mem_coe.mpr (hBT hbB)
    · exact Finset.mem_coe.mpr (Finset.mem_sdiff.mp (hZU hxZ)).1
  have hZ5col : Collinear ℝ (Z5 : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b -ᵥ a, ?_⟩
    intro x hx
    have hxL : x ∈ line[ℝ, a, b] := by
      have hx' : x = a ∨ x = b ∨ x ∈ Z := by simpa [Z5] using hx
      rcases hx' with hxa | hxb | hxZ
      · rw [hxa]; exact left_mem_affineSpan_pair ℝ a b
      · rw [hxb]; exact right_mem_affineSpan_pair ℝ a b
      · exact (Finset.mem_filter.mp (hZsub hxZ)).2
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxL
    exact ⟨t, by simpa [AffineMap.lineMap_apply] using ht.symm⟩
  exact hnc (Z5 : Set ℝ²) hZ5sub Z5.finite_toSet (by rw [Set.ncard_coe_finset]; exact hZ5card) hZ5col

private lemma secant_anchor_le_three {T B : Finset ℝ²}
    (hnc : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T)
    {p : ℝ²} (hpU : p ∈ T \ B)
    {M : AffineSubspace ℝ ℝ²}
    (hM : M ∈ (B.powersetCard 2).image (fun X : Finset ℝ² => affineSpan ℝ (X : Set ℝ²)))
    (hpM : p ∈ M) :
    (B.filter (fun x => x ∈ M)).card ≤ 3 := by
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hM
  obtain ⟨hXB, hX2⟩ := Finset.mem_powersetCard.mp hX
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hX2
  simp only [Finset.coe_insert, Finset.coe_singleton] at hpM ⊢
  by_contra hgt
  obtain ⟨Z, hZsub, hZ4⟩ := Finset.exists_subset_card_eq
    (by omega : 4 ≤ (B.filter (fun x => x ∈ line[ℝ, a, b])).card)
  have hZB : Z ⊆ B := hZsub.trans (Finset.filter_subset _ _)
  obtain ⟨hpT, hpB⟩ := Finset.mem_sdiff.mp hpU
  have hpZ : p ∉ Z := fun h => hpB (hZB h)
  let Z5 : Finset ℝ² := insert p Z
  have hZ5card : Z5.card = 5 := by
    rw [Finset.card_insert_of_notMem hpZ, hZ4]
  have hZ5sub : (Z5 : Set ℝ²) ⊆ (T : Set ℝ²) := by
    intro x hx
    have hx' : x = p ∨ x ∈ Z := by simpa [Z5] using hx
    rcases hx' with rfl | hxZ
    · exact Finset.mem_coe.mpr hpT
    · exact Finset.mem_coe.mpr (hBT (hZB hxZ))
  have hZ5col : Collinear ℝ (Z5 : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b -ᵥ a, ?_⟩
    intro x hx
    have hxL : x ∈ line[ℝ, a, b] := by
      have hx' : x = p ∨ x ∈ Z := by simpa [Z5] using hx
      rcases hx' with rfl | hxZ
      · exact hpM
      · exact (Finset.mem_filter.mp (hZsub hxZ)).2
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxL
    exact ⟨t, by simpa [AffineMap.lineMap_apply] using ht.symm⟩
  exact hnc (Z5 : Set ℝ²) hZ5sub Z5.finite_toSet (by rw [Set.ncard_coe_finset]; exact hZ5card) hZ5col

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R2.H1 := by
  intro D T B
  dsimp only
  intro hnc hBT hdeg
  let K := (B.powersetCard 2).image (fun X : Finset ℝ² => affineSpan ℝ (X : Set ℝ²))
  let sample := fun A : Finset ℝ² => A ∪ ((T \ B).filter fun p =>
    ((A.powersetCard 2).filter fun X : Finset ℝ² => p ∈ affineSpan ℝ (X : Set ℝ²)).card = 2)
  let U := T \ B
  let Sup : ℝ² → Finset ℝ² := fun p => B.filter (fun a => ∃ b ∈ B, a ≠ b ∧ p ∈ line[ℝ, a, b])
  let L4 : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite T).toFinset
  have hL4 : ∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
    fun _ hL => (four_lines_finite T).mem_toFinset.mp hL
  let F : Finset (AffineSubspace ℝ ℝ²) := L4.filter fun L =>
    (∀ b ∈ B, b ∉ L) ∧
    (∀ p ∈ T.filter (fun x => x ∈ L), ∀ q ∈ T.filter (fun x => x ∈ L),
      p ≠ q → Disjoint (Sup p) (Sup q))
  have hline_comm : ∀ a b : ℝ², line[ℝ, a, b] = line[ℝ, b, a] := by
    intro a b
    congr 1
    ext x
    simp [or_comm]
  have hpair_sub_Sup : ∀ {p : ℝ²} {X : Finset ℝ²},
      X ∈ B.powersetCard 2 → p ∈ affineSpan ℝ (X : Set ℝ²) → X ⊆ Sup p := by
    intro p X hX hpX x hx
    obtain ⟨hXB, hX2⟩ := Finset.mem_powersetCard.mp hX
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hX2
    simp only [Finset.coe_insert, Finset.coe_singleton] at hpX
    have haB : a ∈ B := hXB (by simp)
    have hbB : b ∈ B := hXB (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxa | hxb
    · rw [hxa]
      exact Finset.mem_filter.mpr ⟨haB, b, hbB, hab, hpX⟩
    · rw [hxb]
      exact Finset.mem_filter.mpr ⟨hbB, a, haB, hab.symm, hline_comm a b ▸ hpX⟩
  have hSup_card : ∀ p ∈ U, (Sup p).card ≤ 3 * D := by
    intro p hpU
    have hsub : Sup p ⊆ (K.filter (fun M => p ∈ M)).biUnion (fun M => B.filter (fun x => x ∈ M)) := by
      intro a ha
      obtain ⟨haB, b, hbB, hab, hpab⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_biUnion.mpr ⟨line[ℝ, a, b], ?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R2.secant_mem haB hbB hab, hpab⟩
      · exact Finset.mem_filter.mpr ⟨haB, left_mem_affineSpan_pair ℝ a b⟩
    calc
      (Sup p).card ≤ ((K.filter (fun M => p ∈ M)).biUnion (fun M => B.filter (fun x => x ∈ M))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ M ∈ K.filter (fun M => p ∈ M), (B.filter (fun x => x ∈ M)).card := Finset.card_biUnion_le
      _ ≤ ∑ _M ∈ K.filter (fun M => p ∈ M), 3 := Finset.sum_le_sum fun M hM =>
        secant_anchor_le_three hnc hBT hpU (Finset.mem_filter.mp hM).1 (Finset.mem_filter.mp hM).2
      _ = 3 * (K.filter (fun M => p ∈ M)).card := by simp [mul_comm]
      _ ≤ 3 * D := Nat.mul_le_mul_left 3 (hdeg p hpU).2
  have hex_pairs : ∀ p ∈ U, ∃ pair : Finset ℝ² × Finset ℝ²,
      pair.1 ∈ B.powersetCard 2 ∧ pair.2 ∈ B.powersetCard 2 ∧
      affineSpan ℝ (pair.1 : Set ℝ²) ≠ affineSpan ℝ (pair.2 : Set ℝ²) ∧
      p ∈ affineSpan ℝ (pair.1 : Set ℝ²) ∧ p ∈ affineSpan ℝ (pair.2 : Set ℝ²) := by
    intro p hpU
    obtain ⟨W, hWsub, hW2⟩ := Finset.exists_subset_card_eq (hdeg p hpU).1
    obtain ⟨M1, M2, hMne, rfl⟩ := Finset.card_eq_two.mp hW2
    have hM1 : M1 ∈ K.filter (fun M => p ∈ M) := hWsub (by simp)
    have hM2 : M2 ∈ K.filter (fun M => p ∈ M) := hWsub (by simp)
    obtain ⟨hM1K, hpM1⟩ := Finset.mem_filter.mp hM1
    obtain ⟨hM2K, hpM2⟩ := Finset.mem_filter.mp hM2
    obtain ⟨X1, hX1, hspan1⟩ := Finset.mem_image.mp hM1K
    obtain ⟨X2, hX2, hspan2⟩ := Finset.mem_image.mp hM2K
    exact ⟨(X1, X2), hX1, hX2, by rw [hspan1, hspan2]; exact hMne,
      by rw [hspan1]; exact hpM1, by rw [hspan2]; exact hpM2⟩
  let Pp : ℝ² → Finset ℝ² := fun p =>
    if hpU : p ∈ U then (hex_pairs p hpU).choose.1 ∪ (hex_pairs p hpU).choose.2 else ∅
  have hPp_sub : ∀ p ∈ U, Pp p ⊆ Sup p := by
    intro p hpU
    simp only [Pp, dif_pos hpU]
    have hs := (hex_pairs p hpU).choose_spec
    exact Finset.union_subset (hpair_sub_Sup hs.1 hs.2.2.2.1) (hpair_sub_Sup hs.2.1 hs.2.2.2.2)
  have hPp_two : ∀ p ∈ U,
      (((Pp p).powersetCard 2).filter (fun X : Finset ℝ² => p ∈ affineSpan ℝ (X : Set ℝ²))).card = 2 := by
    intro p hpU
    obtain ⟨hpT, hpB⟩ := Finset.mem_sdiff.mp hpU
    set pair := (hex_pairs p hpU).choose
    have hs := (hex_pairs p hpU).choose_spec
    have hX1B : pair.1 ∈ B.powersetCard 2 := hs.1
    have hX2B : pair.2 ∈ B.powersetCard 2 := hs.2.1
    have hMne : affineSpan ℝ (pair.1 : Set ℝ²) ≠ affineSpan ℝ (pair.2 : Set ℝ²) := hs.2.2.1
    have hpX1 : p ∈ affineSpan ℝ (pair.1 : Set ℝ²) := hs.2.2.2.1
    have hpX2 : p ∈ affineSpan ℝ (pair.2 : Set ℝ²) := hs.2.2.2.2
    have hXne : pair.1 ≠ pair.2 := fun he => hMne (by rw [he])
    have hPp_eq : Pp p = pair.1 ∪ pair.2 := by simp [Pp, dif_pos hpU, pair]
    obtain ⟨h1subB, h1card⟩ := Finset.mem_powersetCard.mp hX1B
    obtain ⟨h2subB, h2card⟩ := Finset.mem_powersetCard.mp hX2B
    have hM1_line : ∃ a b : ℝ², a ≠ b ∧ affineSpan ℝ (pair.1 : Set ℝ²) = line[ℝ, a, b] := by
      obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp h1card
      exact ⟨a, b, hab, by rw [heq, Finset.coe_insert, Finset.coe_singleton]⟩
    have hM2_line : ∃ a b : ℝ², a ≠ b ∧ affineSpan ℝ (pair.2 : Set ℝ²) = line[ℝ, a, b] := by
      obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp h2card
      exact ⟨a, b, hab, by rw [heq, Finset.coe_insert, Finset.coe_singleton]⟩
    have hcross : ∀ x1 ∈ pair.1, ∀ x2 ∈ pair.2, p ∉ line[ℝ, x1, x2] := by
      intro x1 hx1 x2 hx2 hp12
      have hp_ne1 : p ≠ x1 := fun he => hpB (he ▸ h1subB hx1)
      have hp_ne2 : p ≠ x2 := fun he => hpB (he ▸ h2subB hx2)
      obtain ⟨a1, b1, _, hM1eq⟩ := hM1_line
      obtain ⟨a2, b2, _, hM2eq⟩ := hM2_line
      have hx1M1 : x1 ∈ affineSpan ℝ (pair.1 : Set ℝ²) :=
        subset_affineSpan ℝ (pair.1 : Set ℝ²) hx1
      have hx2M2 : x2 ∈ affineSpan ℝ (pair.2 : Set ℝ²) :=
        subset_affineSpan ℝ (pair.2 : Set ℝ²) hx2
      have hL1 : line[ℝ, p, x1] = affineSpan ℝ (pair.1 : Set ℝ²) := by
        rw [hM1eq] at hpX1 hx1M1 ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpX1 hx1M1 hp_ne1
      have hL12 : line[ℝ, p, x1] = line[ℝ, x1, x2] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne hp12 (left_mem_affineSpan_pair ℝ x1 x2) hp_ne1
      have hx2M1 : x2 ∈ affineSpan ℝ (pair.1 : Set ℝ²) := by
        rw [← hL1, hL12]
        exact right_mem_affineSpan_pair ℝ x1 x2
      have hL2a : line[ℝ, p, x2] = affineSpan ℝ (pair.1 : Set ℝ²) := by
        rw [hM1eq] at hpX1 hx2M1 ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpX1 hx2M1 hp_ne2
      have hL2b : line[ℝ, p, x2] = affineSpan ℝ (pair.2 : Set ℝ²) := by
        rw [hM2eq] at hpX2 hx2M2 ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpX2 hx2M2 hp_ne2
      exact hMne (hL2a.symm.trans hL2b)
    have hset_eq :
        ((Pp p).powersetCard 2).filter (fun X : Finset ℝ² => p ∈ affineSpan ℝ (X : Set ℝ²)) =
          ({pair.1, pair.2} : Finset (Finset ℝ²)) := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert,
        Finset.mem_singleton, hPp_eq]
      constructor
      · rintro ⟨⟨hXsub, hX2⟩, hpX⟩
        by_cases he1 : X = pair.1
        · exact Or.inl he1
        · by_cases he2 : X = pair.2
          · exact Or.inr he2
          · exfalso
            have hnot1 : ¬ X ⊆ pair.1 := fun hs1 =>
              he1 (Finset.eq_of_subset_of_card_le hs1 (by omega))
            have hnot2 : ¬ X ⊆ pair.2 := fun hs2 =>
              he2 (Finset.eq_of_subset_of_card_le hs2 (by omega))
            obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hX2
            simp only [Finset.coe_insert, Finset.coe_singleton] at hpX
            have hu : u ∈ pair.1 ∨ u ∈ pair.2 := Finset.mem_union.mp (hXsub (by simp))
            have hv : v ∈ pair.1 ∨ v ∈ pair.2 := Finset.mem_union.mp (hXsub (by simp))
            rcases hu with hu1 | hu2
            · rcases hv with hv1 | hv2
              · exact hnot1 (Finset.insert_subset_iff.mpr ⟨hu1, Finset.singleton_subset_iff.mpr hv1⟩)
              · exact hcross u hu1 v hv2 hpX
            · rcases hv with hv1 | hv2
              · exact hcross v hv1 u hu2 (hline_comm u v ▸ hpX)
              · exact hnot2 (Finset.insert_subset_iff.mpr ⟨hu2, Finset.singleton_subset_iff.mpr hv2⟩)
      · rintro (rfl | rfl)
        · exact ⟨⟨Finset.subset_union_left, h1card⟩, hpX1⟩
        · exact ⟨⟨Finset.subset_union_right, h2card⟩, hpX2⟩
    rw [hset_eq, Finset.card_pair hXne]
  refine ⟨F, ?_, ?_⟩
  · let Bad1 : Finset (AffineSubspace ℝ ℝ²) :=
      B.biUnion (fun b => L4.filter (fun L => b ∈ L))
    let Pts : ℝ² → Finset ℝ² :=
      fun a => (B.erase a).biUnion (fun b => U.filter (fun p => p ∈ line[ℝ, a, b]))
    let Bad2 : Finset (AffineSubspace ℝ ℝ²) :=
      B.biUnion (fun a => ((Pts a) ×ˢ (Pts a)).image (fun pq => line[ℝ, pq.1, pq.2]))
    have hcover : L4 ⊆ F ∪ (Bad1 ∪ Bad2) := by
      intro L hL
      by_cases hanc : ∃ b ∈ B, b ∈ L
      · obtain ⟨b, hbB, hbL⟩ := hanc
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_filter.mpr ⟨hL, hbL⟩⟩))
      · have hanc' : ∀ b ∈ B, b ∉ L := fun b hb hbL => hanc ⟨b, hb, hbL⟩
        by_cases hdisj : ∀ p ∈ T.filter (fun x => x ∈ L), ∀ q ∈ T.filter (fun x => x ∈ L),
            p ≠ q → Disjoint (Sup p) (Sup q)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hanc', hdisj⟩)
        · push Not at hdisj
          obtain ⟨p, hpTL, q, hqTL, hpq, hnd⟩ := hdisj
          obtain ⟨a, haSup_p, haSup_q⟩ := Finset.not_disjoint_iff.mp hnd
          obtain ⟨hpT, hpL⟩ := Finset.mem_filter.mp hpTL
          obtain ⟨hqT, hqL⟩ := Finset.mem_filter.mp hqTL
          have hpU : p ∈ U := Finset.mem_sdiff.mpr ⟨hpT, fun hpB => hanc' p hpB hpL⟩
          have hqU : q ∈ U := Finset.mem_sdiff.mpr ⟨hqT, fun hqB => hanc' q hqB hqL⟩
          obtain ⟨haB, b1, hb1B, hab1, hpab1⟩ := Finset.mem_filter.mp haSup_p
          obtain ⟨_, b2, hb2B, hab2, hqab2⟩ := Finset.mem_filter.mp haSup_q
          have hpPts : p ∈ Pts a := Finset.mem_biUnion.mpr
            ⟨b1, Finset.mem_erase.mpr ⟨hab1.symm, hb1B⟩, Finset.mem_filter.mpr ⟨hpU, hpab1⟩⟩
          have hqPts : q ∈ Pts a := Finset.mem_biUnion.mpr
            ⟨b2, Finset.mem_erase.mpr ⟨hab2.symm, hb2B⟩, Finset.mem_filter.mpr ⟨hqU, hqab2⟩⟩
          have hLeq : line[ℝ, p, q] = L := line_through (hL4 L hL) hpL hqL hpq
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨a, haB, Finset.mem_image.mpr
              ⟨(p, q), Finset.mem_product.mpr ⟨hpPts, hqPts⟩, hLeq⟩⟩))
    have hBad1 : Bad1.card ≤ B.card * T.card := by
      calc
        Bad1.card ≤ ∑ b ∈ B, (L4.filter (fun L => b ∈ L)).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ B, T.card := Finset.sum_le_sum fun b hb => by
          have hpenc := pencil_bound hL4 (hBT hb)
          omega
        _ = B.card * T.card := by simp
    have hPts : ∀ a ∈ B, (Pts a).card ≤ 2 * B.card := by
      intro a haB
      calc
        (Pts a).card ≤ ∑ b ∈ B.erase a, (U.filter (fun p => p ∈ line[ℝ, a, b])).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ B.erase a, 2 := Finset.sum_le_sum fun b hb => by
          obtain ⟨hne, hbB⟩ := Finset.mem_erase.mp hb
          exact secant_nonanchor_le_two hnc hBT haB hbB hne.symm
        _ = 2 * (B.erase a).card := by simp [mul_comm]
        _ ≤ 2 * B.card := Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.erase_subset a B))
    have hBad2 : Bad2.card ≤ 4 * B.card ^ 3 := by
      calc
        Bad2.card ≤ ∑ a ∈ B, (((Pts a) ×ˢ (Pts a)).image (fun pq => line[ℝ, pq.1, pq.2])).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ a ∈ B, ((Pts a) ×ˢ (Pts a)).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = ∑ a ∈ B, (Pts a).card * (Pts a).card := by simp [Finset.card_product]
        _ ≤ ∑ _a ∈ B, (2 * B.card) * (2 * B.card) := Finset.sum_le_sum fun a ha =>
          Nat.mul_le_mul (hPts a ha) (hPts a ha)
        _ = 4 * B.card ^ 3 := by simp; ring
    rw [Set.ncard_eq_toFinset_card _ (four_lines_finite T)]
    have hc1 := Finset.card_le_card hcover
    have hc2 := Finset.card_union_le F (Bad1 ∪ Bad2)
    have hc3 := Finset.card_union_le Bad1 Bad2
    change L4.card ≤ _
    omega
  · intro L hLF
    obtain ⟨hLL4, hanc, hdisj⟩ := Finset.mem_filter.mp hLF
    have hLT : L ∈ linesWithPointsFor 4 (T : Set ℝ²) := hL4 L hLL4
    refine ⟨hLT, ?_⟩
    let TL := T.filter (fun p => p ∈ L)
    have hTL_card : TL.card = 4 := four_points hLT
    have hTL_U : TL ⊆ U := by
      intro p hp
      obtain ⟨hpT, hpL⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_sdiff.mpr ⟨hpT, fun hpB => hanc p hpB hpL⟩
    let S_all := TL.biUnion Sup
    let P := TL.biUnion Pp
    let Q := B \ (S_all \ P)
    have hS_sub_B : S_all ⊆ B := by
      intro x hx
      obtain ⟨p, _, hxSup⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hxSup).1
    have hP_sub_S : P ⊆ S_all := by
      intro x hx
      obtain ⟨p, hpTL, hxPp⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨p, hpTL, hPp_sub p (hTL_U hpTL) hxPp⟩
    have hPQ : P ⊆ Q := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hS_sub_B (hP_sub_S hx), fun h => (Finset.mem_sdiff.mp h).2 hx⟩
    have hQB : Q ⊆ B := Finset.sdiff_subset
    have hS_card : S_all.card ≤ 12 * D := by
      calc
        S_all.card ≤ ∑ p ∈ TL, (Sup p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ TL, 3 * D := Finset.sum_le_sum fun p hp => hSup_card p (hTL_U hp)
        _ = TL.card * (3 * D) := by simp
        _ = 12 * D := by rw [hTL_card]; ring
    have hbudget : P.card + (B.card - Q.card) ≤ 12 * D := by
      have hdiff_sub : S_all \ P ⊆ B := Finset.sdiff_subset.trans hS_sub_B
      have hQ_card : Q.card + (S_all \ P).card = B.card :=
        Finset.card_sdiff_add_card_eq_card hdiff_sub
      have hP_card : (S_all \ P).card + P.card = S_all.card :=
        Finset.card_sdiff_add_card_eq_card hP_sub_S
      omega
    refine ⟨P, Q, hPQ, hQB, hbudget, ?_⟩
    intro A hA
    obtain ⟨hPA, hAQ⟩ := Finset.mem_Icc.mp hA
    have hAB : A ⊆ B := hAQ.trans hQB
    have hsample_sub : sample A ⊆ T :=
      Finset.union_subset (hAB.trans hBT) ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
    refine mem_after_restriction hsample_sub hLT ?_
    intro p hpT hpL
    have hpTL : p ∈ TL := Finset.mem_filter.mpr ⟨hpT, hpL⟩
    have hpU : p ∈ U := hTL_U hpTL
    apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨hpU, ?_⟩
    have hfilt_eq :
        (A.powersetCard 2).filter (fun X : Finset ℝ² => p ∈ affineSpan ℝ (X : Set ℝ²)) =
          ((Pp p).powersetCard 2).filter (fun X : Finset ℝ² => p ∈ affineSpan ℝ (X : Set ℝ²)) := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hXA, hX2⟩, hpX⟩
        refine ⟨⟨?_, hX2⟩, hpX⟩
        have hXB : X ∈ B.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨hXA.trans hAB, hX2⟩
        have hXSup : X ⊆ Sup p := hpair_sub_Sup hXB hpX
        intro x hx
        have hxA : x ∈ A := hXA hx
        have hxSup_p : x ∈ Sup p := hXSup hx
        have hxS : x ∈ S_all := Finset.mem_biUnion.mpr ⟨p, hpTL, hxSup_p⟩
        have hxQ : x ∈ Q := hAQ hxA
        have hxnot : x ∉ S_all \ P := (Finset.mem_sdiff.mp hxQ).2
        have hxP : x ∈ P := by
          by_contra hxnP
          exact hxnot (Finset.mem_sdiff.mpr ⟨hxS, hxnP⟩)
        obtain ⟨q, hqTL, hxPq⟩ := Finset.mem_biUnion.mp hxP
        by_cases hqp : q = p
        · exact hqp ▸ hxPq
        · exfalso
          have hxSup_q : x ∈ Sup q := hPp_sub q (hTL_U hqTL) hxPq
          exact Finset.disjoint_left.mp (hdisj p hpTL q hqTL (Ne.symm hqp)) hxSup_p hxSup_q
      · rintro ⟨⟨hXPp, hX2⟩, hpX⟩
        have hPpP : Pp p ⊆ P := Finset.subset_biUnion_of_mem Pp hpTL
        exact ⟨⟨hXPp.trans (hPpP.trans hPA), hX2⟩, hpX⟩
    rw [hfilt_eq]
    exact hPp_two p hpU
