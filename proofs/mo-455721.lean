import OMAStatements.S_mo_455721
import Mathlib

open OMA.S_mo_455721


theorem OMA.solution : type_of% @OMA.S_mo_455721.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    simp only [generators, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> simp [mul, inverse] <;> norm_num
  · simp [ballOne, generators, inverse]
    first | rfl | decide | norm_num
  · simp [ballOne, generators, inverse]
    first | rfl | decide | norm_num
