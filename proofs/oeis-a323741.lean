import OMAStatements.S_oeis_a323741
import Mathlib

open OMA.S_oeis_a323741

theorem OMA.solution : type_of% @OMA.S_oeis_a323741.main := by
  have k (n p L : ℕ) (hp : p.Prime) (h1 : L < p) (h2 : p < (2 * n + 1) ^ 2) :
      a n < (2 * n + 1) ^ 2 - L := by
    have := Nat.le_findGreatest (P := Nat.Prime) (Nat.le_sub_one_of_lt h2) hp
    unfold a
    omega
  refine ⟨fun h n _ => ?_, fun h n _ => ?_⟩
  · obtain ⟨p, hp, h1, h2⟩ := h (2 * n) (by omega)
    have := k n p _ hp h1 h2
    ring_nf at *
    omega
  · obtain ⟨⟨p, hp, h1, h2⟩, -⟩ := h (2 * n + 1) (by omega)
    have := k n p _ hp h1 h2
    simp only [Nat.add_sub_cancel] at this
    ring_nf at *
    omega
