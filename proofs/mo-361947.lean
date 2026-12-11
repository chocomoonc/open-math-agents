import OMAStatements.S_mo_361947

open OMA.S_mo_361947

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361947.main) := by
  intro h
  let c (i : Fin 2) (_ : ℝ) : ℝ := ![0, 1] i
  let u (i : Fin 2) (_ : ℝ) : ℝ := ![1, 0] i
  have smooth (a : Fin 2 → ℝ) : SmoothPeriodic (fun i _ => a i) :=
    fun _ => ⟨contDiff_const, fun _ => rfl⟩
  obtain ⟨_, hpos, hmin, -⟩ := h 2 0 c (smooth 0) (smooth _) (by
    intro i x
    fin_cases i <;> norm_num [c]) ⟨1, 0, by norm_num [c]⟩
  apply hpos.not_ge (hmin.2 0 ?_)
  refine ⟨u, smooth _, ?_, ?_⟩
  · intro heq
    simpa [u] using congrFun (congrFun heq 0) 0
  · intro i x
    fin_cases i <;> simp [ellipticOperator, c, u]
