import OMAStatements.S_mo_375795
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_375795.main := by
  intro V M W
  apply exists_congr
  intro b
  unfold OMA.S_mo_375795.feasible OMA.S_mo_375795.cnf OMA.S_mo_375795.blackCount
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have h := h1 t ht
      revert h
      cases b t.1 <;> cases b t.2.1 <;> cases b t.2.2 <;> simp
    · have h := h2 t ht
      revert h
      cases b t.1 <;> cases b t.2.1 <;> cases b t.2.2 <;> simp
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have h := h1 t ht
      revert h
      cases b t.1 <;> cases b t.2.1 <;> cases b t.2.2 <;> simp
    · have h := h2 t ht
      revert h
      cases b t.1 <;> cases b t.2.1 <;> cases b t.2.2 <;> simp
