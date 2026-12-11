import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R3.H4.R1.H2.R1.H1
-- Credit: @dogaozden

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R1_H2_R1.H1 := by
  intro S T hT
  calc T.card ≤ (univ.image fun x : S × S => line[ℝ, (x.1 : EuclideanSpace ℝ (Fin 2)), (x.2 : EuclideanSpace ℝ (Fin 2))]).card :=
        card_le_card_of_injOn (fun t => line[ℝ, (t.1 : EuclideanSpace ℝ (Fin 2)), (t.2.1 : EuclideanSpace ℝ (Fin 2))])
          (fun t _ => mem_image.2 ⟨(t.1, t.2.1), mem_univ _, rfl⟩) hT
    _ ≤ (univ : Finset (S × S)).card := card_image_le
    _ = S.card ^ 2 := by simp [sq]
