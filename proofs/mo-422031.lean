import OMAStatements.S_mo_422031
import Mathlib

open OMA.S_mo_422031

theorem OMA.solution : type_of% @OMA.S_mo_422031.main := by
  intro heq
  let g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
    ⟨!![(1 : ZMod 2), 1; 0, 1], by decide⟩
  have hg_rhs : g ∈ {x | ∀ s ∈ Sk, x * s = s * x} := by
    intro s hs
    rcases hs with ⟨t, ht⟩
    have ht1 : t = 1 := by
      apply Units.ext
      have hne : (t : ZMod 2) ≠ 0 := Units.ne_zero t
      have hv : (t : ZMod 2) = 1 := by
        generalize (t : ZMod 2) = v at hne ⊢
        fin_cases v
        · exact absurd rfl hne
        · rfl
      exact hv
    subst ht1
    have hs1 : s = 1 := by
      apply Subtype.ext
      rw [ht]
      ext i j
      fin_cases i <;> fin_cases j <;> decide
    rw [hs1, mul_one, one_mul]
  have hg_lhs : g ∈ ZGSk := by
    rw [heq]
    exact hg_rhs
  let p : Polynomial K := Polynomial.X ^ 2 + Polynomial.X + 1
  have hp_deg : p.degree ≠ 0 := by
    have hdeg : p.degree = (2 : WithBot ℕ) := by
      dsimp only [p]
      compute_degree!
    rw [hdeg]
    decide
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root p hp_deg
  have hω_eq : ω ^ 2 + ω + 1 = 0 := by
    simpa [p, Polynomial.IsRoot] using hω
  have htwo : (1 : K) + 1 = 0 := by
    have h2 : ((1 : ZMod 2) + 1 : ZMod 2) = 0 := by decide
    have hmap := congrArg (algebraMap (ZMod 2) K) h2
    simpa using hmap
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0] at hω_eq
    simp at hω_eq
  have hωsq : ω ^ 2 ≠ 1 := by
    intro h1
    rw [h1] at hω_eq
    have h0 : ω = 0 := by
      calc ω = ((1 : K) + 1) + ω := by rw [htwo, zero_add]
        _ = 1 + ω + 1 := by ring
        _ = 0 := hω_eq
    exact hω0 h0
  let t : Kˣ := Units.mk0 ω hω0
  have hcomm := hg_lhs t
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) hcomm
  simp only [g, diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    map_one, map_zero, one_mul, mul_zero, zero_mul, add_zero, zero_add] at h01
  have hinv : ω⁻¹ = ω := by
    simpa [t] using h01
  have hsq : ω ^ 2 = 1 := by
    calc ω ^ 2 = ω * ω := sq ω
      _ = ω * ω⁻¹ := by rw [hinv]
      _ = 1 := mul_inv_cancel₀ hω0
  exact hωsq hsq
