import OMAStatements.S_mo_91183
import Mathlib

open OMA.S_mo_91183

/-- Three distinct planar points have the observed Gram column (1,2,2).
That column itself is an exact one-dimensional fit. The SVD construction
instead predicts one third of each entry. -/
theorem OMA.solution : type_of% @OMA.S_mo_91183.main := by
  let x : Fin 3 → ℝ × ℝ := ![(1,0),(2,0),(2,1)]
  let z : Fin 3 → ℝ := ![1,2,2]
  let u : Fin 3 → ℝ := fun i => z i/3
  have hm (i : Fin 3) : column x i = z i := by
    fin_cases i <;> norm_num [column,x,z]
  have hpred (i : Fin 3) : (u i*Real.sqrt 3)*(u 0*Real.sqrt 3) = z i/3 := by
    dsimp [u]
    have h₀ : z 0=1 := rfl
    rw [h₀]
    calc
      _ = z i / 9 * (Real.sqrt 3)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num)]; ring
  refine ⟨x,u,z,3,1,?_,by norm_num,?_,by norm_num,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [x]
  · norm_num [Fin.sum_univ_succ,u,z]
  · intro i
    rw [hm]
    dsimp [u]
    ring
  · simp [loss,hm,show z 0=1 from rfl]
  · simp only [loss,hm,hpred]
    norm_num [Fin.sum_univ_succ,z]
