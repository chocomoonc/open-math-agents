import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R3
import Mathlib

/-! A line with two distinct points on one level set of `y - m x` is that whole level set, so
such lines (with a fixed `m`) are pairwise disjoint; each carries four points of `S`, hence at
most `|S| / 4` of them. -/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

namespace PencilAux

abbrev P := EuclideanSpace ℝ (Fin 2)

lemma level_set (m : ℝ) (S : Set P) (L : AffineSubspace ℝ P)
    (hL : L ∈ linesWithPointsFor 4 S) (p q : P) (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q)
    (hf : p 1 - m * p 0 = q 1 - m * q 0) :
    ∀ y : P, y ∈ L ↔ y 1 - m * y 0 = p 1 - m * p 0 := by
  obtain ⟨⟨a, ha, b, hb, hab, hLab⟩, _⟩ := hL
  have hdir : ∀ v : P, v ∈ L.direction ↔ ∃ r : ℝ, r • (a -ᵥ b) = v := by
    intro v
    rw [← hLab, direction_affineSpan, mem_vectorSpan_pair]
  obtain ⟨r, hr⟩ := (hdir _).mp (AffineSubspace.vsub_mem_direction hq hp)
  have hr0 : ∀ i, r * (a i - b i) = q i - p i := by
    intro i
    have := congrArg (fun v : P => v i) hr
    simpa using this
  have hrne : r ≠ 0 := by
    rintro rfl
    apply hpq
    ext i
    have := hr0 i
    linarith
  have hd1 : a 1 - b 1 = m * (a 0 - b 0) := by
    have h1 := hr0 1
    have h0 := hr0 0
    apply mul_left_cancel₀ hrne
    linear_combination h1 - m * h0 - hf
  have hd0 : a 0 - b 0 ≠ 0 := by
    intro h
    apply hab
    ext i
    fin_cases i
    · simp; linarith
    · simp; rw [h] at hd1; linarith
  intro y
  constructor
  · intro hy
    obtain ⟨r', hr'⟩ := (hdir _).mp (AffineSubspace.vsub_mem_direction hy hp)
    have h0 := congrArg (fun v : P => v 0) hr'
    have h1 := congrArg (fun v : P => v 1) hr'
    simp at h0 h1
    rw [hd1] at h1
    linear_combination m * h0 - h1
  · intro hy
    have hmem : ((y 0 - p 0) / (a 0 - b 0)) • (a -ᵥ b) ∈ L.direction :=
      (hdir _).mpr ⟨_, rfl⟩
    have := AffineSubspace.vadd_mem_of_mem_direction hmem hp
    convert this using 1
    ext i
    fin_cases i
    · simp; field_simp; ring
    · simp; rw [hd1]; field_simp; linarith

lemma pencil_bound (m : ℝ) (S : Finset P) (A : Finset (AffineSubspace ℝ P))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set P)) :
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      p 1 - m * p 0 = q 1 - m * q 0)).card ≤ S.card := by
  set B := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      p 1 - m * p 0 = q 1 - m * q 0) with hB
  have hBmem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set P) ∧
      ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - m * p 0 = q 1 - m * q 0 := by
    intro L hL
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hL
    exact ⟨hA L h1, h2⟩
  let T : AffineSubspace ℝ P → Finset P := fun L => S.filter (· ∈ L)
  have hT4 : ∀ L ∈ B, (T L).card = 4 := by
    intro L hL
    have h := (hBmem L hL).1.2
    have : (↑L ∩ (S : Set P)).ncard = (T L).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x; simp [T, and_comm]
    omega
  have hdisj : (B : Set _).PairwiseDisjoint T := by
    intro L hL L' hL' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    apply hne
    simp only [T, Finset.mem_filter] at hx hx'
    obtain ⟨h1, ⟨p, hpS, q, hqS, hpL, hqL, hpq, hf⟩⟩ := hBmem L hL
    obtain ⟨h1', ⟨p', hpS', q', hqS', hpL', hqL', hpq', hf'⟩⟩ := hBmem L' hL'
    have e1 := level_set m S L h1 p q hpL hqL hpq hf
    have e2 := level_set m S L' h1' p' q' hpL' hqL' hpq' hf'
    have hxc := (e1 x).mp hx.2
    have hxc' := (e2 x).mp hx'.2
    ext y
    rw [e1, e2, ← hxc, ← hxc']
  calc 4 * B.card = ∑ L ∈ B, (T L).card := by
        rw [Finset.sum_congr rfl hT4]; simp [mul_comm]
    _ = (B.biUnion T).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.card := Finset.card_le_card (by
        intro x hx
        obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_filter.mp hxL).1)

end PencilAux

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R3.H1 := by
  intro S A hA
  exact ⟨PencilAux.pencil_bound 2 S A hA, PencilAux.pencil_bound (-2) S A hA⟩
