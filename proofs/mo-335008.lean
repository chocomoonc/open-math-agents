import OMAStatements.S_mo_335008

open OMA.S_mo_335008

namespace OMA.P_mo_335008

lemma fin_key : ∀ a b : Fin 2, a = 1 → a < b → b = 1 := by decide

def D : Diagram where
  stage := fun i => {b | b = false ∨ (ofLex i).1 = 1}
  pointed := fun _ => Or.inl rfl
  inclusion := by
    intro i j hij b hb
    have hb' : b = false ∨ (ofLex i).1 = 1 := hb
    show b = false ∨ (ofLex j).1 = 1
    rcases hb' with hb | hb
    · exact Or.inl hb
    · refine Or.inr ?_
      rcases Prod.Lex.le_iff.1 hij with h | ⟨h, _⟩
      · exact fin_key _ _ hb h
      · exact h.symm.trans hb
  factorsAtSuccessor := by
    intro i b hb
    exact hb

lemma mem_true : true ∈ D.stage (toLex ((1 : Fin 2), (0 : ℕ))) := by
  show true = false ∨ (ofLex (toLex ((1 : Fin 2), (0 : ℕ)))).1 = 1
  exact Or.inr rfl

def val (v : Vertex D) : Bool := v.2.val

lemma val_resp (a b : Vertex D) (h : Transition D a b) : val a = val b := h.2

end OMA.P_mo_335008

theorem OMA.solution : type_of% @OMA.S_mo_335008.main := by
  refine ⟨OMA.P_mo_335008.D, fun hs => ?_⟩
  obtain ⟨x, hx⟩ := hs (Quot.mk _ ⟨toLex ((1 : Fin 2), (0 : ℕ)), ⟨true, OMA.P_mo_335008.mem_true⟩⟩)
  have h := congrArg (Quot.lift OMA.P_mo_335008.val OMA.P_mo_335008.val_resp) hx
  have h1 : x.val = true := h
  have h2 : x.val = false ∨ (ofLex first).1 = 1 := x.2
  rcases h2 with h2 | h2
  · rw [h2] at h1
    exact Bool.noConfusion h1
  · have h3 : (0 : Fin 2) = 1 := h2
    exact absurd h3 (by decide)
