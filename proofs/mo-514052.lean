import OMAStatements.S_mo_514052

-- Problem: A Laplacian interpretation of the Descartes quadratic form
-- Upstream: formal-conjectures statements/mo-514052.lean:0 (declaration OMA.S_mo_514052.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof idea (inversive coordinates).  Give circle `i` the row vector
`V i = ((x_i^2 + y_i^2 - r_i^2) / r_i, 1 / r_i, x_i / r_i, y_i / r_i)` and let
`G` be the (scaled) Lorentz form `[[0,-1/2,0,0],[-1/2,0,0,0],[0,0,1,0],[0,0,0,1]]`.
Then the weight matrix factors as `W = V G Vᵀ` and the curvature vector is
`k = V e₁`.  If `W u = k` and `V` is invertible, then `G Vᵀ u = e₁`, which forces
`(Vᵀ u)₁ = 0`, i.e. `k ⬝ u = 0`.  Part 1 takes `u = W⁻¹ k` (note `D - L = W`);
part 2 notes that for pairwise tangent circles `W = completeLaplacian - 2 I = M`
with `M * M = 4 I`, and takes `u = M k / 4`.
-/

open Matrix

namespace OMA.MO514052

open OMA.S_mo_514052

/-- Inversive coordinates of the four circles, one row per circle. -/
noncomputable def V (x y r : Fin 4 → ℝ) : Mat :=
  Matrix.of fun i => ![(x i ^ 2 + y i ^ 2 - r i ^ 2) / r i, (r i)⁻¹, x i / r i, y i / r i]

/-- The (scaled) Lorentz quadratic form. -/
noncomputable def G : Mat :=
  !![0, -1/2, 0, 0; -1/2, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem weight_eq (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i) :
    weight x y r = V x y r * G * (V x y r)ᵀ := by
  ext i j
  have hi := (hr i).ne'
  have hj := (hr j).ne'
  simp [weight, V, G, Matrix.mul_apply, Fin.sum_univ_four]
  field_simp
  ring

theorem det_V_ne_zero (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i)
    (hW : (weight x y r).det ≠ 0) : (V x y r).det ≠ 0 := by
  intro h
  apply hW
  rw [weight_eq x y r hr, det_mul, det_mul, det_transpose, h]
  ring

theorem curvature_eq (x y r : Fin 4 → ℝ) :
    curvature r = V x y r *ᵥ ![0, 1, 0, 0] := by
  ext i
  simp [V, curvature, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem core (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i)
    (hV : (V x y r).det ≠ 0) (u : Fin 4 → ℝ)
    (hu : weight x y r *ᵥ u = curvature r) :
    dotProduct (curvature r) u = 0 := by
  have hassoc : V x y r *ᵥ (G *ᵥ ((V x y r)ᵀ *ᵥ u)) = (V x y r * G * (V x y r)ᵀ) *ᵥ u := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h0 : V x y r *ᵥ (G *ᵥ ((V x y r)ᵀ *ᵥ u) - ![0, 1, 0, 0]) = 0 := by
    rw [Matrix.mulVec_sub, ← curvature_eq, hassoc, ← weight_eq x y r hr, hu, sub_self]
  have h1 := Matrix.eq_zero_of_mulVec_eq_zero hV h0
  have h4 : dotProduct (curvature r) u = ((V x y r)ᵀ *ᵥ u) 1 := by
    simp [V, curvature, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [h4]
  generalize (V x y r)ᵀ *ᵥ u = w at h1 ⊢
  have h2 := congrFun h1 0
  simp [G, dotProduct, Fin.sum_univ_four] at h2
  linarith

theorem part1 (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i) (hW : (weight x y r).det ≠ 0) :
    dotProduct (curvature r)
      ((degree (weight x y r) - laplacian (weight x y r))⁻¹ *ᵥ curvature r) = 0 := by
  have hDL : degree (weight x y r) - laplacian (weight x y r) = weight x y r := by
    simp [laplacian]
  rw [hDL]
  apply core x y r hr (det_V_ne_zero x y r hr hW)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hW),
    Matrix.one_mulVec]

theorem M_mul_M :
    (completeLaplacian - (2 : ℝ) • (1 : Mat)) * (completeLaplacian - (2 : ℝ) • (1 : Mat)) =
      (4 : ℝ) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [completeLaplacian, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;> norm_num

theorem weight_eq_M (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i)
    (ht : ∀ i j, i ≠ j → (x i - x j) ^ 2 + (y i - y j) ^ 2 = (r i + r j) ^ 2) :
    weight x y r = completeLaplacian - (2 : ℝ) • (1 : Mat) := by
  ext i j
  have hi := (hr i).ne'
  by_cases hij : i = j
  · subst hij
    simp [weight, completeLaplacian]
    field_simp
    ring
  · have hj := (hr j).ne'
    simp only [weight, completeLaplacian, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      hij, if_false, ht i j hij]
    field_simp
    ring

theorem part2 (x y r : Fin 4 → ℝ) (hr : ∀ i, 0 < r i)
    (ht : ∀ i j, i ≠ j → (x i - x j) ^ 2 + (y i - y j) ^ 2 = (r i + r j) ^ 2) :
    dotProduct (curvature r) ((completeLaplacian - (2 : ℝ) • (1 : Mat)) *ᵥ curvature r) = 0 := by
  have hWM := weight_eq_M x y r hr ht
  have hdet : (weight x y r).det ≠ 0 := by
    rw [hWM]
    intro h
    have := congrArg Matrix.det M_mul_M
    rw [det_mul, h, det_smul, det_one] at this
    norm_num at this
  have key := core x y r hr (det_V_ne_zero x y r hr hdet)
    ((1 / 4 : ℝ) • ((completeLaplacian - (2 : ℝ) • (1 : Mat)) *ᵥ curvature r)) (by
      rw [hWM, Matrix.mulVec_smul, Matrix.mulVec_mulVec, M_mul_M, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul]
      norm_num)
  rw [dotProduct_smul, smul_eq_mul] at key
  linarith

theorem solution_main : ∀ (x y r : Fin 4 → ℝ), (∀ i, 0 < r i) →
    let W := weight x y r
    let k := curvature r
    (W.det ≠ 0 → dotProduct k ((degree W - laplacian W)⁻¹ *ᵥ k) = 0) ∧
    ((∀ i j, i ≠ j → (x i - x j) ^ 2 + (y i - y j) ^ 2 = (r i + r j) ^ 2) →
      dotProduct k ((completeLaplacian - (2 : ℝ) • (1 : Mat)) *ᵥ k) = 0) := by
  intro x y r hr
  exact ⟨part1 x y r hr, part2 x y r hr⟩

end OMA.MO514052

theorem OMA.solution : type_of% @OMA.S_mo_514052.main := OMA.MO514052.solution_main
