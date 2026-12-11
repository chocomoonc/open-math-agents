import OMAStatements.S_mo_340089

namespace OMA.Helpers

open Module OMA.S_mo_340089

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem mo340089_coord (b : Basis (Fin 3) K V) (i k : Fin 3) :
    b.coord i (b k) = if k = i then 1 else 0 := by
  rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]

theorem mo340089_conic_smul (b : Basis (Fin 3) K V) (p : V) (a : K) :
    conic b (a • p) = (a ^ 2) • conic b p := by
  unfold conic
  simp only [map_smul, smul_eq_mul]
  ext v
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem mo340089_main (b : Basis (Fin 3) K V) (p : V) (hp : ∀ i, b.coord i p ≠ 0) :
    ∃ f : V →ₗ[K] K, (∀ i, f ((b.coord i p) • b i) = 1) ∧
      (∀ g : V →ₗ[K] K, (∀ i, g ((b.coord i p) • b i) = 1) → g = f) ∧
      (∀ i j, (b.coord i p) • b i - (b.coord j p) • b j ∈ LinearMap.ker f) ∧
      conic b p = (b.coord 0 p * b.coord 1 p * b.coord 2 p) • f ∧
      (∀ a : K, a ≠ 0 → LinearMap.ker (conic b (a • p)) = LinearMap.ker f) := by
  let f : V →ₗ[K] K := b.constr K (fun i => (b.coord i p)⁻¹)
  have hf : ∀ i, f (b i) = (b.coord i p)⁻¹ := fun i => b.constr_basis K _ i
  have hf1 : ∀ i, f ((b.coord i p) • b i) = 1 := by
    intro i
    rw [map_smul, hf, smul_eq_mul, mul_inv_cancel₀ (hp i)]
  have hconic : conic b p = (b.coord 0 p * b.coord 1 p * b.coord 2 p) • f := by
    apply b.ext
    intro k
    simp only [conic, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hf,
      mo340089_coord]
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    rw [Basis.coord_apply] at h0 h1 h2
    fin_cases k <;> simp <;> field_simp
  refine ⟨f, hf1, ?_, ?_, hconic, ?_⟩
  · intro g hg
    apply b.ext
    intro i
    have := hg i
    rw [map_smul, smul_eq_mul] at this
    rw [hf]
    exact eq_inv_of_mul_eq_one_right this
  · intro i j
    rw [LinearMap.mem_ker, map_sub, hf1, hf1, sub_self]
  · intro a ha
    rw [mo340089_conic_smul, hconic, smul_smul, LinearMap.ker_smul]
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    exact mul_ne_zero (pow_ne_zero 2 ha) (mul_ne_zero (mul_ne_zero h0 h1) h2)

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_340089.main := by
  intro K V _ _ _ b p hp
  exact OMA.Helpers.mo340089_main b p hp
