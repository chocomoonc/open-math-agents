import OMAStatements.S_mo_457497

theorem OMA.solution : type_of% @OMA.S_mo_457497.main := by
  unfold OMA.S_mo_457497.valid OMA.S_mo_457497.distance
  refine ⟨by decide, ?_⟩
  exact ⟨{fun _ => false, fun i => decide (i = 0)}, by decide, by decide⟩
