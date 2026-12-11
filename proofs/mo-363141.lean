import OMAStatements.S_mo_363141
import Mathlib


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363141.main) := by
  intro h
  let q : Fin 4 → Fin 1 → ℝ := ![fun _ => 1, fun _ => 1, fun _ => -1, fun _ => -1]
  let p : Fin 4 → Fin 1 → ℝ := ![fun _ => 2, fun _ => 2, fun _ => -2, fun _ => -2]
  let Sp : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ => 1 / 4)
  let Sq : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ => 1 / 2)
  have hC : (∑ i, Matrix.vecMulVec (Sp.mulVec (p i)) (Sq.mulVec (q i))) = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [Fin.sum_univ_four, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, p, q, Sp, Sq,
      Matrix.sum_apply]
    norm_num
  have hspan : ∀ r : Fin 4 → Fin 1 → ℝ, r 0 0 ≠ 0 → Submodule.span ℝ (Set.range r) = ⊤ := by
    intro r hr
    rw [eq_top_iff]
    intro v _
    have hv : v = (v 0 / r 0 0) • r 0 := by
      ext i
      fin_cases i
      simp [hr]
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  obtain ⟨X, hX1, hX2, hX3⟩ := h 1 4 p q Sp Sq
    (by ext i; fin_cases i; simp [Fin.sum_univ_four, p])
    (by ext i; fin_cases i; simp [Fin.sum_univ_four, q])
    (hspan p (by simp [p])) (hspan q (by simp [q]))
    (by rw [Matrix.posDef_diagonal_iff]; intro i; norm_num)
    (by rw [Matrix.posDef_diagonal_iff]; intro i; norm_num)
    (by
      ext i j
      fin_cases i; fin_cases j
      simp [Fin.sum_univ_four, Matrix.vecMulVec_apply, Matrix.mul_apply, p, Sp, Matrix.sum_apply]
      norm_num)
    (by
      ext i j
      fin_cases i; fin_cases j
      simp [Fin.sum_univ_four, Matrix.vecMulVec_apply, Matrix.mul_apply, q, Sq, Matrix.sum_apply]
      norm_num)
    (Or.inl (by rw [hC]; simp))
  rw [hC, Matrix.det_one, Matrix.det_unique] at hX2
  have h0 := congrFun (hX3 0) 0
  simp [Matrix.mulVec, dotProduct, p, q] at h0
  have hd : (default : Fin 1) = 0 := rfl
  rw [hd] at hX2
  linarith
