import OMAStatements.S_mo_371583
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_371583.main := by
  intro n A B C hA hB hBC hCB
  have h1 : C.transpose * B = 1 := by
    have h := congrArg Matrix.transpose hBC
    rw [Matrix.transpose_mul, hB, Matrix.transpose_one] at h
    exact h
  have hCt : C.transpose = C := by
    calc C.transpose = C.transpose * (B * C) := by rw [hBC, Matrix.mul_one]
      _ = (C.transpose * B) * C := by rw [Matrix.mul_assoc]
      _ = C := by rw [h1, Matrix.one_mul]
  rw [Matrix.transpose_mul, hA, hCt, Matrix.mul_assoc, hCB, Matrix.mul_one, ← Matrix.mul_assoc,
    hBC, Matrix.one_mul]
