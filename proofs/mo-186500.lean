import OMAStatements.S_mo_186500
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_186500.main := by
  unfold OMA.S_mo_186500.A OMA.S_mo_186500.B
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  constructor
  · norm_num [Matrix.det_fin_two]
  constructor
  · norm_num [Matrix.det_fin_two]
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    norm_num at h00
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    norm_num at h01
