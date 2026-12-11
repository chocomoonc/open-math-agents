import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R3
import Mathlib

namespace Erdos396PiSmall

open Finset
open scoped Classical

theorem key (m X : ℕ) (hm : 1 ≤ m) (hX : 2 * m * 4 ^ (4 * m) ≤ X) :
    m * ((range X).filter Nat.Prime).card ≤ X := by
  set C := 4 ^ (4 * m) with hC
  set T := (range X).filter (fun p => p.Prime ∧ C ≤ p) with hT
  have hsub : (range X).filter Nat.Prime ⊆ range C ∪ T := by
    intro p hp
    simp only [mem_filter, mem_range] at hp
    simp only [mem_union, mem_range, hT, mem_filter]
    by_cases h : p < C
    · left; exact h
    · right; exact ⟨hp.1, hp.2, by omega⟩
  have hcard : ((range X).filter Nat.Prime).card ≤ C + T.card := by
    calc _ ≤ (range C ∪ T).card := card_le_card hsub
      _ ≤ (range C).card + T.card := card_union_le _ _
      _ = C + T.card := by rw [card_range]
  have hprod : C ^ T.card ≤ ∏ p ∈ T, p := by
    apply Finset.pow_card_le_prod
    intro p hp
    simp only [hT, mem_filter] at hp
    exact hp.2.2
  have hsub2 : T ⊆ (range (X + 1)).filter Nat.Prime := by
    intro p hp
    simp only [hT, mem_filter, mem_range] at hp ⊢
    exact ⟨by omega, hp.2.1⟩
  have hprod2 : ∏ p ∈ T, p ≤ primorial X := by
    unfold primorial
    apply Finset.prod_le_prod_of_subset_of_one_le' hsub2
    intro p hp _
    simp only [mem_filter] at hp
    exact hp.2.one_lt.le
  have h4 : 4 ^ (4 * m * T.card) ≤ 4 ^ X := by
    rw [pow_mul]
    exact le_trans hprod (le_trans hprod2 (primorial_le_4_pow X))
  have h5 : 4 * m * T.card ≤ X := (Nat.pow_le_pow_iff_right (by norm_num)).mp h4
  have h6 : m * ((range X).filter Nat.Prime).card ≤ m * C + m * T.card :=
    by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left m hcard
  have h7 : 4 * (m * T.card) ≤ X := by rw [← Nat.mul_assoc]; exact h5
  have h8 : 2 * (m * C) ≤ X := by rw [← Nat.mul_assoc]; exact hX
  omega

end Erdos396PiSmall

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R3_H3_R3.H2 := by
  intro m hm
  exact ⟨2 * m * 4 ^ (4 * m), fun X hX => Erdos396PiSmall.key m X hm hX⟩
