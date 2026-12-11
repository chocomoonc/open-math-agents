import OMAStatements.S_oeis_a227849
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a227849.main := by
  intro n
  unfold OMA.S_oeis_a227849.a
  split_ifs with h <;> omega
