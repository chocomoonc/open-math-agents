import OMAStatements.S_mo_218919
import Mathlib

namespace OMA.W260

open Matrix Filter Topology

theorem locsqrt (r : ℕ) : ∃ ψ : Matrix (Fin r) (Fin r) ℂ → Matrix (Fin r) (Fin r) ℂ,
    ContinuousAt ψ 1 ∧ ψ 1 = 1 ∧ (∀ᶠ S in 𝓝 (1 : Matrix (Fin r) (Fin r) ℂ), ψ S * ψ S = S) ∧
    (∀ᶠ X in 𝓝 (1 : Matrix (Fin r) (Fin r) ℂ), ψ (X * X) = X) := by
  let _ : NormedRing (Matrix (Fin r) (Fin r) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin r) (Fin r) ℂ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix (Fin r) (Fin r) ℂ) := FiniteDimensional.complete ℂ _
  have hf := (hasStrictFDerivAt_id (𝕜 := ℂ) (1 : Matrix (Fin r) (Fin r) ℂ)).mul'
    (hasStrictFDerivAt_id (𝕜 := ℂ) (1 : Matrix (Fin r) (Fin r) ℂ))
  set L : Matrix (Fin r) (Fin r) ℂ →L[ℂ] Matrix (Fin r) (Fin r) ℂ :=
    (id (1 : Matrix (Fin r) (Fin r) ℂ)) • ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ) +
      (ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ)).smulRight
        (id (1 : Matrix (Fin r) (Fin r) ℂ)) with hL
  have hLa : ∀ H, L H = (2 : ℂ) • H := by
    intro H
    simp [hL, two_smul]
  let e : Matrix (Fin r) (Fin r) ℂ ≃L[ℂ] Matrix (Fin r) (Fin r) ℂ :=
    ContinuousLinearEquiv.equivOfInverse L
      ((2⁻¹ : ℂ) • ContinuousLinearMap.id ℂ (Matrix (Fin r) (Fin r) ℂ))
      (fun H => by simp [hLa]) (fun H => by simp [hLa])
  have hf' : HasStrictFDerivAt (fun X : Matrix (Fin r) (Fin r) ℂ => X * X)
      (e : Matrix (Fin r) (Fin r) ℂ →L[ℂ] Matrix (Fin r) (Fin r) ℂ) 1 := hf
  have h1 := hf'.localInverse_continuousAt
  have h2 := hf'.localInverse_apply_image
  have h3 := hf'.eventually_right_inverse
  have h4 := hf'.eventually_left_inverse
  simp only [mul_one] at h1 h2 h3
  exact ⟨hf'.localInverse _ e 1, h1, h2, h3, h4⟩

theorem polz (r : ℕ) (D : Matrix (Fin r) (Fin r) ℂ) (hD : Dᵀ = D)
    (h : ∀ x : Fin r → ℂ, x ⬝ᵥ D *ᵥ x = 0) : D = 0 := by
  have hsym : ∀ x y : Fin r → ℂ, y ⬝ᵥ D *ᵥ x = x ⬝ᵥ D *ᵥ y := by
    intro x y
    rw [dotProduct_mulVec, ← mulVec_transpose, hD, dotProduct_comm]
  have hb : ∀ x y : Fin r → ℂ, x ⬝ᵥ D *ᵥ y = 0 := by
    intro x y
    have h1 := h (x + y)
    simp only [mulVec_add, add_dotProduct, dotProduct_add] at h1
    rw [h x, h y, hsym x y] at h1
    linear_combination h1 / 2
  ext i j
  have := hb (Pi.single i 1) (Pi.single j 1)
  simpa using this

theorem sepL (r : ℕ) (T : Matrix (Fin r) (Fin r) ℂ) (hT : Tᵀ = T) (hdet : T.det ≠ 0) :
    (QuadraticMap.associated (R := ℂ) (Matrix.toQuadraticForm' T)).SeparatingLeft := by
  intro x hx
  have hz : ∀ y : Fin r → ℂ, x ⬝ᵥ T *ᵥ y = 0 := by
    intro y
    have h1 : (QuadraticMap.associatedHom ℕ (Matrix.toQuadraticForm' T)) x y = 0 := hx y
    have h2 := congrArg (fun B => B x y)
      (QuadraticMap.two_nsmul_associated (S := ℕ) (Q := Matrix.toQuadraticForm' T))
    simp only [LinearMap.smul_apply] at h2
    rw [h1] at h2
    simp only [smul_zero, QuadraticMap.polarBilin_apply_apply, Matrix.toQuadraticForm',
      LinearMap.BilinMap.polar_toQuadraticMap, Matrix.toLinearMap₂'_apply'] at h2
    have hs : y ⬝ᵥ T *ᵥ x = x ⬝ᵥ T *ᵥ y := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
    rw [hs] at h2
    linear_combination -h2 / 2
  have hv : x ᵥ* T = 0 := by
    apply dotProduct_eq_zero
    intro w
    rw [← dotProduct_mulVec]; exact hz w
  exact Matrix.eq_zero_of_vecMul_eq_zero hdet hv

theorem surjM (r : ℕ) (S : Matrix (Fin r) (Fin r) ℂ) (hS : Sᵀ = S) (hdet : S.det = 1) :
    ∃ P : Matrix (Fin r) (Fin r) ℂ, Pᵀ * P = S := by
  have h1 := sepL r S hS (by rw [hdet]; exact one_ne_zero)
  have h2 := sepL r (1 : Matrix (Fin r) (Fin r) ℂ) (by simp) (by simp)
  obtain ⟨iso⟩ := QuadraticForm.equivalent_of_isAlgClosed _ _ h1 h2
  refine ⟨LinearMap.toMatrix' (iso.toLinearEquiv : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ)), ?_⟩
  set P := LinearMap.toMatrix' (iso.toLinearEquiv : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ)) with hP
  have hPx : ∀ x, P *ᵥ x = iso x := fun x => LinearMap.toMatrix'_mulVec _ x
  rw [← sub_eq_zero]
  apply polz
  · rw [transpose_sub, transpose_mul, transpose_transpose, hS]
  · intro x
    have hq : ∀ (T : Matrix (Fin r) (Fin r) ℂ) (v : Fin r → ℂ),
        Matrix.toQuadraticForm' T v = v ⬝ᵥ T *ᵥ v := by
      intro T v
      simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']
    have := iso.map_app x
    rw [hq, hq, one_mulVec] at this
    have e1 : x ⬝ᵥ (Pᵀ * P) *ᵥ x = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [sub_mulVec, dotProduct_sub, e1, hPx, ← this]
    exact sub_self _

theorem surjSL (r : ℕ) (S : Matrix (Fin r) (Fin r) ℂ) (hS : Sᵀ = S) (hdet : S.det = 1) :
    ∃ g : Matrix.SpecialLinearGroup (Fin r) ℂ,
      (g : Matrix (Fin r) (Fin r) ℂ)ᵀ * (g : Matrix (Fin r) (Fin r) ℂ) = S := by
  obtain ⟨P, hP⟩ := surjM r S hS hdet
  have hd : P.det * P.det = 1 := by
    rw [← hdet, ← hP, det_mul, det_transpose]
  rcases mul_self_eq_one_iff.1 hd with h | h
  · exact ⟨⟨P, h⟩, hP⟩
  · rcases isEmpty_or_nonempty (Fin r) with he | ⟨⟨i0⟩⟩
    · rw [det_isEmpty] at h
      norm_num at h
    · set d : Fin r → ℂ := fun i => if i = i0 then -1 else 1 with hd'
      have hdd : (diagonal d)ᵀ * diagonal d = 1 := by
        rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
        congr 1
        funext i
        simp only [hd']
        split_ifs <;> norm_num
      have hdet2 : (diagonal d * P).det = 1 := by
        rw [det_mul, det_diagonal, h]
        simp [hd', Finset.prod_ite_eq']
      refine ⟨⟨diagonal d * P, hdet2⟩, ?_⟩
      show (diagonal d * P)ᵀ * (diagonal d * P) = S
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (diagonal d) P, hdd,
        Matrix.one_mul, hP]

open OMA.S_mo_218919

abbrev MC (r : ℕ) := Matrix (Fin r) (Fin r) ℂ
abbrev SLr (r : ℕ) := Matrix.SpecialLinearGroup (Fin r) ℂ

def Tm {r : ℕ} (g : SLr r) : MC r := (g : MC r)ᵀ * (g : MC r)

theorem cm {r : ℕ} (a b : SLr r) : ((a * b : SLr r) : MC r) = (a : MC r) * (b : MC r) :=
  Matrix.SpecialLinearGroup.coe_mul a b

theorem c1 {r : ℕ} : ((1 : SLr r) : MC r) = 1 := Matrix.SpecialLinearGroup.coe_one

theorem cd {r : ℕ} (a : SLr r) : (a : MC r).det = 1 := a.2

def mkSL {r : ℕ} (X : MC r) (h : X.det = 1) : SLr r := ⟨X, h⟩

theorem mkSL_coe {r : ℕ} (X : MC r) (h : X.det = 1) : ((mkSL X h : SLr r) : MC r) = X := rfl

theorem Tm_mul {r : ℕ} (a b : SLr r) : Tm (a * b) = (b : MC r)ᵀ * Tm a * (b : MC r) := by
  rw [Tm, Tm, cm, transpose_mul]
  simp only [Matrix.mul_assoc]

theorem Tm_one {r : ℕ} : Tm (1 : SLr r) = 1 := by
  rw [Tm, c1, transpose_one, Matrix.one_mul]

def phi {r : ℕ} (g : SLr r) : SymDetOne r :=
  ⟨Tm g, by rw [Tm, transpose_mul, transpose_transpose], by rw [Tm, det_mul, det_transpose, cd, mul_one]⟩

theorem phi_cont (r : ℕ) : Continuous (phi (r := r)) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_subtype_val.matrix_transpose).matrix_mul continuous_subtype_val

theorem rel_iff {r : ℕ} (a b : SLr r) :
    (MulAction.orbitRel (SO r) (SLr r)) a b ↔ Tm a = Tm b := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have hk : ((k : SLr r) : MC r)ᵀ * ((k : SLr r) : MC r) = 1 := k.2
    show Tm ((k : SLr r) * b) = Tm b
    rw [Tm_mul]
    show (b : MC r)ᵀ * (((k : SLr r) : MC r)ᵀ * ((k : SLr r) : MC r)) * (b : MC r) = Tm b
    rw [hk, Matrix.mul_one]; rfl
  · intro h
    have hk : Tm (a * b⁻¹) = 1 := by
      rw [Tm_mul, h, ← Tm_mul, mul_inv_cancel, Tm_one]
    refine ⟨⟨a * b⁻¹, hk⟩, ?_⟩
    show (a * b⁻¹) * b = a
    rw [inv_mul_cancel_right]

theorem phi_open (r : ℕ) : IsOpenMap (phi (r := r)) := by
  obtain ⟨ψ, hψc, hψ1, hψr, hψl⟩ := locsqrt r
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  have hgV : (g : MC r) ∈ V := hg
  set S' : SymDetOne r → MC r := fun s => ((g⁻¹ : SLr r) : MC r)ᵀ * s.1 * ((g⁻¹ : SLr r) : MC r)
    with hS'
  have hS'c : Continuous S' :=
    (continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const
  have hS1 : S' (phi g) = 1 := by
    show ((g⁻¹ : SLr r) : MC r)ᵀ * Tm g * ((g⁻¹ : SLr r) : MC r) = 1
    rw [← Tm_mul, mul_inv_cancel, Tm_one]
  have ht : Tendsto S' (𝓝 (phi g)) (𝓝 1) := by
    have := hS'c.tendsto (phi g)
    rwa [hS1] at this
  have c2 : Tendsto (fun S : MC r => (ψ S)ᵀ) (𝓝 1) (𝓝 1) := by
    have := (continuous_id.matrix_transpose (R := ℂ) (m := Fin r) (n := Fin r)).continuousAt.comp
      (x := (1 : MC r)) hψc
    have h' : Tendsto (fun S : MC r => (ψ S)ᵀ) (𝓝 1) (𝓝 ((ψ 1)ᵀ)) := this
    rwa [hψ1, transpose_one] at h'
  have c3 : Tendsto (fun S : MC r => (ψ S).det) (𝓝 1) (𝓝 1) := by
    have := (continuous_id.matrix_det (R := ℂ) (n := Fin r)).continuousAt.comp
      (x := (1 : MC r)) hψc
    have h' : Tendsto (fun S : MC r => (ψ S).det) (𝓝 1) (𝓝 ((ψ 1).det)) := this
    rwa [hψ1, det_one] at h'
  have c4 : Tendsto (fun S : MC r => ψ S * (g : MC r)) (𝓝 1) (𝓝 (g : MC r)) := by
    have := ((continuous_id.matrix_mul continuous_const :
      Continuous (fun A : MC r => A * (g : MC r)))).continuousAt.comp (x := (1 : MC r)) hψc
    have h' : Tendsto (fun S : MC r => ψ S * (g : MC r)) (𝓝 1) (𝓝 (ψ 1 * (g : MC r))) := this
    rwa [hψ1, Matrix.one_mul] at h'
  have e1 := ht.eventually hψr
  have e2 := ht.eventually (c2.eventually hψl)
  have e3 := ht.eventually (c3.eventually (isOpen_ne.mem_nhds (by norm_num : (1 : ℂ) ≠ -1)))
  have e4 := ht.eventually (c4.eventually (hV.mem_nhds hgV))
  filter_upwards [e1, e2, e3, e4] with s h1 h2 h3 h4
  set X := ψ (S' s) with hX
  have hsym : (S' s)ᵀ = S' s := by
    simp only [hS', transpose_mul, transpose_transpose, s.2.1, Matrix.mul_assoc]
  have hXt : Xᵀ = X := by
    have : Xᵀ * Xᵀ = S' s := by rw [← transpose_mul, h1, hsym]
    rw [this] at h2
    exact h2.symm
  have hginv : ((g⁻¹ : SLr r) : MC r) * (g : MC r) = 1 := by
    rw [← cm, inv_mul_cancel, c1]
  have hginv' : (g : MC r)ᵀ * ((g⁻¹ : SLr r) : MC r)ᵀ = 1 := by
    rw [← transpose_mul, hginv, transpose_one]
  have hdS : (S' s).det = 1 := by
    simp only [hS', det_mul, det_transpose, s.2.2, cd, mul_one]
  have hdX : X.det = 1 := by
    have : X.det * X.det = 1 := by rw [← det_mul, h1, hdS]
    rcases mul_self_eq_one_iff.1 this with h | h
    · exact h
    · exact absurd h h3
  refine ⟨mkSL X hdX * g, h4, ?_⟩
  apply Subtype.ext
  show Tm (mkSL X hdX * g) = s.1
  rw [Tm_mul, Tm, mkSL_coe, hXt, h1]
  simp only [hS']
  calc (g : MC r)ᵀ * (((g⁻¹ : SLr r) : MC r)ᵀ * s.1 * ((g⁻¹ : SLr r) : MC r)) * (g : MC r)
      = ((g : MC r)ᵀ * ((g⁻¹ : SLr r) : MC r)ᵀ) * s.1 * (((g⁻¹ : SLr r) : MC r) * (g : MC r)) := by
        simp only [Matrix.mul_assoc]
    _ = s.1 := by rw [hginv, hginv', Matrix.one_mul, Matrix.mul_one]

theorem aux (r : ℕ) : ∃ e : Orbits r ≃ₜ SymDetOne r,
    ∀ g : Matrix.SpecialLinearGroup (Fin r) ℂ,
      (e (Quotient.mk _ g) : Matrix (Fin r) (Fin r) ℂ) = (g : Matrix (Fin r) (Fin r) ℂ)ᵀ * g := by
  have hresp : ∀ a b : SLr r, (MulAction.orbitRel (SO r) (SLr r)) a b → phi a = phi b :=
    fun a b h => Subtype.ext ((rel_iff a b).1 h)
  let f : Orbits r → SymDetOne r := Quotient.lift phi hresp
  have hfc : Continuous f := (phi_cont r).quotient_lift hresp
  have hinj : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y fun a b h => ?_
    exact Quotient.sound ((rel_iff a b).2 (congrArg Subtype.val h))
  have hsurj : Function.Surjective f := by
    intro s
    obtain ⟨g, hg⟩ := surjSL r s.1 s.2.1 s.2.2
    exact ⟨Quotient.mk _ g, Subtype.ext hg⟩
  have hopen : IsOpenMap f := by
    intro V hV
    have : f '' V = phi '' ((Quotient.mk _) ⁻¹' V) := by
      ext s
      constructor
      · rintro ⟨x, hx, rfl⟩
        induction x using Quotient.inductionOn with
        | h a => exact ⟨a, hx, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨Quotient.mk _ a, ha, rfl⟩
    rw [this]
    exact phi_open r _ (hV.preimage continuous_quotient_mk')
  exact ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hfc hopen,
    fun g => rfl⟩

end OMA.W260

theorem OMA.solution : type_of% @OMA.S_mo_218919.main := OMA.W260.aux
