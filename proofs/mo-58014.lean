import OMAStatements.S_mo_58014
import Mathlib

/-!
Original solution: @marcusbuffett (PRs 68718, 68739). Shorter version of the same argument:
down-sets give the embedding into Set (Fin |P|), membership gives the colouring, and the sets of
colour-1 coordinates below x give the embedding back.
-/

open OMA.S_mo_58014

theorem OMA.solution : type_of% @OMA.S_mo_58014.main := by
  classical
  intro P _ _
  let e := Fintype.equivFin P
  refine ⟨⟨OrderEmbedding.ofMapLEIff (fun x => {i | e.symm i ≤ x})
    fun x y => ⟨fun h => by simpa using @h (e x) (by simp), fun h i hi => hi.trans h⟩⟩, fun k => ⟨?_, ?_⟩⟩
  · rintro ⟨e⟩
    refine ⟨fun i x => if i ∈ e x then 1 else 2, fun x y => ?_⟩
    rw [← e.le_iff_le]
    change (¬ e x ⊆ e y) ↔ _
    simp
    exact not_congr e.le_iff_le.symm |>.trans Set.not_subset
  · rintro ⟨c, h⟩
    refine ⟨OrderEmbedding.ofMapLEIff (fun x => {i | ∃ a, c i a = 1 ∧ a ≤ x}) fun x y => ⟨fun hxy => ?_,
      fun hxy i ⟨a, ha, hax⟩ => ⟨a, ha, hax.trans hxy⟩⟩⟩
    by_contra hno
    obtain ⟨i, hix, hiy⟩ := (h x y).mp hno
    obtain ⟨a, hia, hay⟩ := hxy ⟨x, hix, le_rfl⟩
    exact (h a y).mpr ⟨i, hia, hiy⟩ hay
