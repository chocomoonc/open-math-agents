import OMAStatements.S_mo_109229
import Mathlib

open OMA.S_mo_109229

theorem OMA.ball_eq (n r : ℕ) :
    {x : Fin n → ℤ | ∑ i, |x i| ≤ (r : ℤ)} =
      ↑((Fintype.piFinset fun _ : Fin n => Finset.Icc (-(r : ℤ)) r).filter
        (fun x => ∑ i, |x i| ≤ (r : ℤ))) := by
  ext x
  simp only [Set.mem_setOf_eq, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · intro h
    exact ⟨fun i => abs_le.1 ((Finset.single_le_sum (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans h), h⟩
  · exact And.right

theorem OMA.ball_card : ∀ n : ℕ, n < 4 → ∀ r : ℕ, r < 6 →
    ((Fintype.piFinset fun _ : Fin n => Finset.Icc (-(r : ℤ)) r).filter
        (fun x => ∑ i, |x i| ≤ (r : ℤ))).card =
      ∑ i ∈ Finset.range (min n r + 1), n.choose i * r.choose i * 2 ^ i := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_109229.main := by
  intro n r hn hr
  rw [OMA.ball_eq, Set.ncard_coe_finset]
  exact OMA.ball_card n (by omega) r (by omega)

