import OMAStatements.S_mo_401834
import Mathlib

open OMA.S_mo_401834

namespace OMA.P_mo_401834

/-- Ten integer vectors in `ℤ^5`, in five classes of two: the class planes are
`span(e1,e2)`, `span(e1+e2,e3)`, `span(e3,e4)`, `span(e4,e5)`, `span(e1-e2,e5)`, and each plane
is orthogonal to the planes two steps away (cyclically). -/
def U : Fin 10 → Fin 5 → ℤ :=
  ![![1, 2, 0, 0, 0], ![2, -1, 0, 0, 0], ![1, 1, 1, 0, 0], ![1, 1, -2, 0, 0],
    ![0, 0, 1, 1, 0], ![0, 0, 1, -1, 0], ![0, 0, 0, 1, 1], ![0, 0, 0, 1, -1],
    ![1, -1, 0, 0, 1], ![1, -1, 0, 0, -2]]

/-- Integer dot products. -/
def D (i j : Fin 10) : ℤ := ∑ k, U i k * U j k

noncomputable def u (i : Fin 10) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 (fun k => (U i k : ℝ))

noncomputable def v (i : Fin 10) : EuclideanSpace ℝ (Fin 5) := ‖u i‖⁻¹ • u i

theorem inner_u (i j : Fin 10) : inner ℝ (u i) (u j) = (D i j : ℝ) := by
  rw [u, u, EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct, D, mul_comm]

theorem D_self_ne (i : Fin 10) : D i i ≠ 0 := by
  revert i
  decide +kernel

theorem u_ne (i : Fin 10) : u i ≠ 0 := by
  intro h
  have := inner_u i i
  rw [h, inner_zero_left] at this
  exact D_self_ne i (by exact_mod_cast this.symm)

theorem inner_v (i j : Fin 10) :
    inner ℝ (v i) (v j) = ‖u i‖⁻¹ * ‖u j‖⁻¹ * (D i j : ℝ) := by
  rw [v, v, real_inner_smul_left, real_inner_smul_right, inner_u]
  ring

theorem inner_v_eq_zero (i j : Fin 10) : inner ℝ (v i) (v j) = 0 ↔ D i j = 0 := by
  rw [inner_v]
  have hi : ‖u i‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (u_ne i))
  have hj : ‖u j‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (u_ne j))
  simp [hi, hj]

theorem norm_v (i : Fin 10) : ‖v i‖ = 1 := norm_smul_inv_norm (u_ne i)

theorem triples : ∀ i j k : Fin 10, i ≠ j → j ≠ k → i ≠ k →
    D i j = 0 ∨ D j k = 0 ∨ D i k = 0 := by
  decide +kernel

theorem separating : ∀ i j : Fin 10, i ≠ j →
    D i j = 0 ∨ ∃ k, (D i k = 0 ∧ D j k ≠ 0) ∨ (D i k ≠ 0 ∧ D j k = 0) := by
  decide +kernel

theorem cycle : D 0 2 ≠ 0 ∧ D 2 4 ≠ 0 ∧ D 4 6 ≠ 0 ∧ D 6 8 ≠ 0 ∧ D 8 0 ≠ 0 := by
  decide +kernel

theorem v_injective : Function.Injective v := by
  intro i j hij
  by_contra hne
  rcases separating i j hne with h | ⟨k, hk⟩
  · have h1 := (inner_v_eq_zero i j).2 h
    rw [hij, real_inner_self_eq_norm_sq, norm_v] at h1
    norm_num at h1
  · have e : inner ℝ (v i) (v k) = inner ℝ (v j) (v k) := by rw [hij]
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 ((inner_v_eq_zero j k).1 (e ▸ (inner_v_eq_zero i k).2 h1))
    · exact h1 ((inner_v_eq_zero i k).1 (e.symm ▸ (inner_v_eq_zero j k).2 h2))

theorem v_triples : OrthogonalPairInTriples v := by
  intro i j k hij hjk hik
  rcases triples i j k hij hjk hik with h | h | h
  · exact Or.inl ((inner_v_eq_zero i j).2 h)
  · exact Or.inr (Or.inl ((inner_v_eq_zero j k).2 h))
  · exact Or.inr (Or.inr ((inner_v_eq_zero i k).2 h))

theorem not_two_bases : ¬ TwoOrthonormalBases v := by
  rintro ⟨S, _, hS, hSc⟩
  have alt : ∀ x y : Fin 10, x ≠ y → D x y ≠ 0 → (x ∈ S ↔ y ∉ S) := by
    intro x y hxy hD
    constructor
    · intro hx hy
      exact hD ((inner_v_eq_zero x y).1 (hS x hx y hy hxy))
    · intro hy
      by_contra hx
      exact hD ((inner_v_eq_zero x y).1 (hSc x hx y hy hxy))
  obtain ⟨c1, c2, c3, c4, c5⟩ := cycle
  have a1 := alt 0 2 (by decide) c1
  have a2 := alt 2 4 (by decide) c2
  have a3 := alt 4 6 (by decide) c3
  have a4 := alt 6 8 (by decide) c4
  have a5 := alt 8 0 (by decide) c5
  tauto

end OMA.P_mo_401834

open OMA.P_mo_401834 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401834.main) := by
  intro h
  exact not_two_bases (h 5 v v_injective norm_v v_triples)
