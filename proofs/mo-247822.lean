import OMAStatements.S_mo_247822
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247822.main := by
  intro S
  constructor
  · rintro ⟨X, hX⟩
    by_contra hS
    rw [not_subsingleton_iff_nontrivial] at hS
    have hlt : ∀ n, Cardinal.mk (X (n + 1)) < Cardinal.mk (X n) := by
      intro n
      obtain ⟨e⟩ := hX n
      rw [Cardinal.mk_congr e, ← Cardinal.power_def]
      calc Cardinal.mk (X (n + 1)) < 2 ^ Cardinal.mk (X (n + 1)) := Cardinal.cantor _
        _ ≤ Cardinal.mk S ^ Cardinal.mk (X (n + 1)) :=
          Cardinal.power_le_power_right (Cardinal.two_le_iff.mpr (exists_pair_ne S))
    obtain ⟨n, hn⟩ := WellFounded.not_rel_apply_succ (r := (· < ·)) (fun n => Cardinal.mk (X n))
    exact hn (hlt n)
  · intro hS
    by_cases hne : Nonempty S
    · obtain ⟨s⟩ := hne
      refine ⟨fun _ => PUnit, fun n => ⟨?_⟩⟩
      exact { toFun := fun _ _ => s, invFun := fun _ => PUnit.unit,
              left_inv := fun _ => rfl, right_inv := fun f => funext fun _ => Subsingleton.elim _ _ }
    · rw [not_nonempty_iff] at hne
      refine ⟨fun n => if n % 2 = 0 then PEmpty else PUnit, fun n => ⟨?_⟩⟩
      by_cases h : n % 2 = 0
      · have h1 : ¬ (n + 1) % 2 = 0 := by omega
        simp only [h, h1, if_true, if_false]
        exact { toFun := fun x => x.elim, invFun := fun f => (hne.false (f PUnit.unit)).elim,
                left_inv := fun x => x.elim, right_inv := fun f => (hne.false (f PUnit.unit)).elim }
      · have h1 : (n + 1) % 2 = 0 := by omega
        simp only [h, h1, if_true, if_false]
        exact { toFun := fun _ x => x.elim, invFun := fun _ => PUnit.unit,
                left_inv := fun _ => rfl, right_inv := fun f => funext fun x => x.elim }
