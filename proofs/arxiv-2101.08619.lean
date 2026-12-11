import OMAStatements.S_arxiv_2101_08619
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08619.main := by
  intro V G negative k hside
  obtain ⟨side, hs⟩ := hside
  constructor
  · rintro ⟨f, flip, h⟩
    refine ⟨f, flip, fun u v huv => ⟨?_, (h u v huv).2⟩⟩
    have h1 := (h u v huv).1
    simp only [if_true] at h1
    intro he
    exact h1 (congrArg Prod.fst he)
  · rintro ⟨f, flip, h⟩
    refine ⟨fun v => (side v, (f v).2), flip, fun u v huv => ⟨?_, (h u v huv).2⟩⟩
    simp only [if_true]
    exact hs u v huv

