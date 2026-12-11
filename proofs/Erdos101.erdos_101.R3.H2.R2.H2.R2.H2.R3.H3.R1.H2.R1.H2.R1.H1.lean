import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Peeling: among subsets `V` of `U`, take one maximizing
(number of lines with exactly four points of `V`) minus `d * |V|`.
Deleting a point `p` from `V` removes at most the lines through `p`, and no line
avoiding `p` is lost, so each point of `V` lies on at least `d` such lines. -/

namespace PeelAux
open EuclideanGeometry
open scoped Classical

lemma fin4 (S : Finset ℝ²) : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  have : (Set.image (fun x : ℝ² × ℝ² => affineSpan ℝ {x.1, x.2})
      ((S : Set ℝ²) ×ˢ (S : Set ℝ²))).Finite :=
    (Set.Finite.prod S.finite_toSet S.finite_toSet).image _
  refine this.subset ?_
  rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, _⟩
  exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩

lemma step (V : Finset ℝ²) (p : ℝ²) :
    (linesWithPointsFor 4 (V : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 ((V.erase p : Finset ℝ²) : Set ℝ²)).ncard +
      ({L ∈ linesWithPointsFor 4 (V : Set ℝ²) | p ∈ L}).ncard := by
  have hsub : linesWithPointsFor 4 (V : Set ℝ²) ⊆
      linesWithPointsFor 4 ((V.erase p : Finset ℝ²) : Set ℝ²) ∪
        {L ∈ linesWithPointsFor 4 (V : Set ℝ²) | p ∈ L} := by
    intro L hL
    by_cases hpL : p ∈ L
    · exact Or.inr ⟨hL, hpL⟩
    · left
      obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hc⟩ := hL
      have hap : a ≠ p := fun h => hpL (h ▸ subset_affineSpan ℝ _ (by simp))
      have hbp : b ≠ p := fun h => hpL (h ▸ subset_affineSpan ℝ _ (by simp))
      refine ⟨⟨a, by simp [ha, hap], b, by simp [hb, hbp], hab, rfl⟩, ?_⟩
      convert hc using 2
      ext x
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.coe_erase, Set.mem_diff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, fun h => hpL (h ▸ h1)⟩
  have hfin : ({L ∈ linesWithPointsFor 4 (V : Set ℝ²) | p ∈ L}).Finite :=
    (fin4 V).subset (fun L hL => hL.1)
  exact (Set.ncard_le_ncard hsub ((fin4 _).union hfin)).trans
    (Set.ncard_union_le _ _)

theorem peel (U : Finset ℝ²) (d : ℕ) (h : d * U.card < (linesWithPointsFor 4 (U : Set ℝ²)).ncard) :
    ∃ V ⊆ U, V.Nonempty ∧ ∀ p ∈ V,
      d ≤ ({L ∈ linesWithPointsFor 4 (V : Set ℝ²) | p ∈ L}).ncard := by
  let f : Finset ℝ² → ℤ := fun V => ((linesWithPointsFor 4 (V : Set ℝ²)).ncard : ℤ) - d * V.card
  obtain ⟨V, hV, hmax⟩ := Finset.exists_max_image U.powerset f ⟨U, Finset.mem_powerset.2 le_rfl⟩
  have hVU : V ⊆ U := Finset.mem_powerset.1 hV
  have hfU : f U ≤ f V := hmax U (Finset.mem_powerset.2 le_rfl)
  have hpos : 0 < f U := by
    have h' : ((d * U.card : ℕ) : ℤ) < ((linesWithPointsFor 4 (U : Set ℝ²)).ncard : ℤ) :=
      Nat.cast_lt.2 h
    simp only [f]; push_cast at h' ⊢; linarith
  have hne : V.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have : (linesWithPointsFor 4 (((∅ : Finset ℝ²)) : Set ℝ²)) = ∅ := by
      ext L
      simp [linesWithPointsFor]
    simp only [f, this] at hfU hpos
    simp at hfU
    omega
  refine ⟨V, hVU, hne, fun p hp => ?_⟩
  have h1 : f (V.erase p) ≤ f V := hmax _ (Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hVU))
  have h2 := step V p
  have h3 : (V.erase p).card + 1 = V.card := Finset.card_erase_add_one hp
  simp only [f] at h1
  have h2' : ((linesWithPointsFor 4 (V : Set ℝ²)).ncard : ℤ) ≤
      ((linesWithPointsFor 4 ((V.erase p : Finset ℝ²) : Set ℝ²)).ncard : ℤ) +
      (({L ∈ linesWithPointsFor 4 (V : Set ℝ²) | p ∈ L}).ncard : ℤ) := by exact_mod_cast h2
  have h3' : ((V.erase p).card : ℤ) + 1 = V.card := by exact_mod_cast h3
  have : (d : ℤ) ≤ (({L ∈ linesWithPointsFor 4 (V : Set ℝ²) | p ∈ L}).ncard : ℤ) := by
    rw [← h3'] at h1
    linarith
  exact_mod_cast this

end PeelAux

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H2_R1.H1 :=
  PeelAux.peel
