import OMAStatements.S_mo_251723

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_251723.main := by
  intro K _ _ M hsq hdet
  have hplus : (M + 1).det = 0 := by
    have hmul : M * (M + 1) = M + 1 := by
      rw [mul_add, hsq, mul_one, add_comm]
    have h := congrArg Matrix.det hmul
    rw [Matrix.det_mul, hdet, neg_one_mul] at h
    exact CharZero.neg_eq_self_iff.mp h
  have htrace : M.trace = 0 := by
    have h := M.eval_charpoly (-1)
    rw [map_neg, map_one, show -(1 : Matrix (Fin 2) (Fin 2) K) - M = -(M + 1) by
      simp [sub_eq_add_neg, add_comm], Matrix.det_neg, hplus, mul_zero] at h
    simpa [Matrix.charpoly_fin_two, hdet] using h
  have hpoly : M.charpoly = X ^ 2 - 1 := by
    simp [Matrix.charpoly_fin_two, htrace, hdet, sub_eq_add_neg]
  have hminus : (M - 1).det = 0 := by
    have h := M.eval_charpoly 1
    rw [hpoly, map_one, ← neg_sub M 1, Matrix.det_neg] at h
    simpa using h.symm
  exact ⟨hpoly, hminus, hplus⟩
