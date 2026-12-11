import OMAStatements.S_mo_490031

/-!
The rational quartic parametrized by `s⁴, s³t, st³, t⁴` has one quadratic
and three cubic equations. Omitting the middle cubic leaves a nonzero socle
class annihilated by every variable. The passage from a finite-length
difference of ideals to an embedded prime follows Mohan's argument.
-/

namespace OMA.Quartic

open Finsupp IsLocalRing MvPowerSeries

noncomputable section

private abbrev A := MvPowerSeries (Fin 4) ℂ
private abbrev B := MvPowerSeries (Fin 2) ℂ
private abbrev 𝔪 : Ideal A := maximalIdeal A
private abbrev x : A := MvPowerSeries.X 0
private abbrev y : A := MvPowerSeries.X 1
private abbrev z : A := MvPowerSeries.X 2
private abbrev w : A := MvPowerSeries.X 3

private def quad : A := x * w - y * z
private def first : A := y ^ 3 - x ^ 2 * z
private def middle : A := y ^ 2 * w - x * z ^ 2
private def last : A := y * w ^ 2 - z ^ 3

private def J : Ideal A := Ideal.span {quad, first, last}
private def P : Ideal A := J ⊔ Ideal.span {middle}

private theorem quad_mem : quad ∈ J := Ideal.subset_span (by simp)
private theorem first_mem : first ∈ J := Ideal.subset_span (by simp)
private theorem last_mem : last ∈ J := Ideal.subset_span (by simp)
private theorem J_le_P : J ≤ P := le_sup_left
private theorem middle_mem : middle ∈ P :=
  (le_sup_right : Ideal.span {middle} ≤ P) (Ideal.subset_span (by simp))

private def exp4 (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b, c, d]

private theorem monomial_exp4 (a b c d : ℕ) :
    MvPowerSeries.monomial (exp4 a b c d) (1 : ℂ) = x^a * y^b * z^c * w^d := by
  rw [MvPowerSeries.monomial_one_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_four]
  simp [exp4]

/-- The constant-coefficient criterion is the multivariate form of mattdorman's
lemma in SerreMultiplicityConjectures.intersectionMultiplicity_pos_of_unramified.R1.H4.lean. -/
private theorem mem_maximal_iff (f : A) : f ∈ 𝔪 ↔ constantCoeff f = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_ne_iff]

private theorem X_mem_maximal (i : Fin 4) : (MvPowerSeries.X i : A) ∈ 𝔪 := by
  rw [mem_maximal_iff, constantCoeff_X]

private def peel (i : Fin 4) (f : A) : A := fun d ↦
  ((d i + 1 : ℕ) : ℂ) / ((d.degree + 1 : ℕ) : ℂ) * coeff (d + single i 1) f

private theorem sum_X_peel (f : A) (hf : coeff 0 f = 0) :
    (∑ i : Fin 4, MvPowerSeries.X i * peel i f) = f := by
  classical
  apply MvPowerSeries.ext
  intro d
  have hterm (i : Fin 4) : coeff d (MvPowerSeries.X i * peel i f) =
      (d i : ℂ) / (d.degree : ℂ) * coeff d f := by
    rw [MvPowerSeries.X, coeff_monomial_mul]
    split_ifs with hi
    · have hsub := tsub_add_cancel_of_le hi
      have hdeg : (d - single i 1).degree + 1 = d.degree := by
        simpa only [map_add, degree_single] using congrArg (fun a ↦ degree a) hsub
      have hval : (d - single i 1 : Fin 4 →₀ ℕ) i + 1 = d i := by
        simpa only [Finsupp.add_apply, single_eq_same] using
          congrArg (fun a : Fin 4 →₀ ℕ ↦ a i) hsub
      rw [one_mul, coeff_apply (peel i f), peel, hsub, hdeg, hval]
    · have hi0 : d i = 0 := by
        rw [single_le_iff] at hi
        omega
      simp [hi0]
  rw [map_sum]
  simp_rw [hterm, div_eq_mul_inv, mul_assoc]
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← degree_eq_sum]
  by_cases hd : d.degree = 0
  · have hzero : d = 0 := by
      rw [degree_eq_sum, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Nat.zero_le (d i))] at hd
      ext i
      exact hd i (Finset.mem_univ i)
    simp [hzero, hf]
  · have hd' : (d.degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    rw [← mul_assoc, mul_inv_cancel₀ hd', one_mul]

private theorem span_X : Ideal.span (Set.range (MvPowerSeries.X : Fin 4 → A)) = 𝔪 := by
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact X_mem_maximal i
  · intro f hf
    have hf₀ : coeff 0 f = 0 := by
      rw [coeff_zero_eq_constantCoeff_apply, (mem_maximal_iff f).mp hf]
    rw [← sum_X_peel f hf₀]
    apply Ideal.sum_mem
    intro i _
    exact (Ideal.span _).mul_mem_right _ (Ideal.subset_span (Set.mem_range_self i))

private theorem mem_maximal_pow_of_coeff_zero {n : ℕ} {f : A}
    (hf : ∀ d : Fin 4 →₀ ℕ, d.degree < n → coeff d f = 0) : f ∈ 𝔪 ^ n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hf₀ : coeff 0 f = 0 := hf 0 (by simp)
    rw [← sum_X_peel f hf₀, pow_succ']
    apply Ideal.sum_mem
    intro i _
    refine Ideal.mul_mem_mul (X_mem_maximal i) (ih (fun d hd ↦ ?_))
    have hdeg : (d + single i 1).degree < n + 1 := by simpa [map_add, degree_single] using hd
    change _ * coeff (d + single i 1) f = 0
    rw [hf _ hdeg, mul_zero]

private theorem variables_mul_middle (i : Fin 4) : MvPowerSeries.X i * middle ∈ J := by
  have hx : x * middle = y^2 * quad + z * first := by unfold middle quad first; ring
  have hy : y * middle = w * first + (x*z) * quad := by unfold middle first quad; ring
  have hz : z * middle = x * last - (y*w) * quad := by unfold middle last quad; ring
  have hw : w * middle = y * last - z^2 * quad := by unfold middle last quad; ring
  fin_cases i
  · exact hx.symm ▸ J.add_mem (J.mul_mem_left _ quad_mem) (J.mul_mem_left _ first_mem)
  · exact hy.symm ▸ J.add_mem (J.mul_mem_left _ first_mem) (J.mul_mem_left _ quad_mem)
  · exact hz.symm ▸ J.sub_mem (J.mul_mem_left _ last_mem) (J.mul_mem_left _ quad_mem)
  · exact hw.symm ▸ J.sub_mem (J.mul_mem_left _ last_mem) (J.mul_mem_left _ quad_mem)

private theorem maximal_mul_middle {r : A} (hr : r ∈ 𝔪) : r * middle ∈ J := by
  rw [← span_X] at hr
  induction hr using Submodule.span_induction with
  | mem r h =>
    obtain ⟨i, rfl⟩ := h
    exact variables_mul_middle i
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul]; exact J.add_mem hu hv
  | smul a u _ hu => rw [smul_eq_mul, mul_assoc]; exact J.mul_mem_left _ hu

private theorem maximal_mul_P : 𝔪 * P ≤ J := by
  rw [P, Ideal.mul_sup]
  refine sup_le (Ideal.mul_le.mpr fun r _ f hf ↦ J.mul_mem_left r hf) ?_
  rw [Ideal.mul_le]
  intro r hr f hf
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
  rw [mul_left_comm]
  exact J.mul_mem_left _ (maximal_mul_middle hr)

private theorem middle_not_mem : middle ∉ J := by
  classical
  let d := exp4 0 2 0 1
  let K : Ideal A := (MvPowerSeries.LinearTopology.basis (Fin 4) ℂ (⊥, d)).asIdeal
  have mem_K (f : A) : f ∈ K ↔ ∀ e ≤ d, coeff e f = 0 := by
    change f ∈ (MvPowerSeries.LinearTopology.basis (Fin 4) ℂ (⊥, d)).asIdeal ↔ _
    rw [TwoSidedIdeal.mem_asIdeal, MvPowerSeries.LinearTopology.mem_basis_iff]
    simp
  have outside {a b c e : ℕ} (i : Fin 4) (hi : d i < exp4 a b c e i) :
      x^a * y^b * z^c * w^e ∈ K := by
    rw [← monomial_exp4, mem_K]
    intro m hm
    apply coeff_monomial_ne _ _
    intro heq
    exact (not_le_of_gt hi) (heq ▸ hm i)
  have hquad : quad ∈ K := by
    apply K.sub_mem
    · simpa only [pow_zero, pow_one, one_mul, mul_one] using
        outside (a := 1) (b := 0) (c := 0) (e := 1) 0 (by simp [d, exp4])
    · simpa only [pow_zero, pow_one, one_mul, mul_one] using
        outside (a := 0) (b := 1) (c := 1) (e := 0) 2 (by simp [d, exp4])
  have hfirst : first ∈ K := by
    apply K.sub_mem
    · simpa only [pow_zero, one_mul, mul_one] using
        outside (a := 0) (b := 3) (c := 0) (e := 0) 1 (by simp [d, exp4])
    · simpa only [pow_zero, pow_one, one_mul, mul_one] using
        outside (a := 2) (b := 0) (c := 1) (e := 0) 0 (by simp [d, exp4])
  have hlast : last ∈ K := by
    apply K.sub_mem
    · simpa only [pow_zero, pow_one, one_mul, mul_one] using
        outside (a := 0) (b := 1) (c := 0) (e := 2) 3 (by simp [d, exp4])
    · simpa only [pow_zero, one_mul, mul_one] using
        outside (a := 0) (b := 0) (c := 3) (e := 0) 2 (by simp [d, exp4])
  have hJK : J ≤ K := by
    change Ideal.span ({quad, first, last} : Set A) ≤ K
    rw [Ideal.span_le]
    exact Set.insert_subset hquad (Set.insert_subset hfirst (Set.singleton_subset_iff.mpr hlast))
  intro hm
  have hxz : x*z^2 ∈ K := by
    simpa only [pow_zero, pow_one, one_mul, mul_one] using
      outside (a := 1) (b := 0) (c := 2) (e := 0) 0 (by simp [d, exp4])
  have hsum := K.add_mem (hJK hm) hxz
  have ht : y^2*w ∈ K := by simpa only [middle, sub_add_cancel] using hsum
  have ht' : MvPowerSeries.monomial d (1 : ℂ) ∈ K := by
    simpa only [d, monomial_exp4, pow_zero, pow_one, one_mul, mul_one] using ht
  exact one_ne_zero ((coeff_monomial_same d (1 : ℂ)).symm.trans ((mem_K _).mp ht' d le_rfl))

private def exp2 (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b]

private def weight (d : Fin 4 →₀ ℕ) : Fin 2 →₀ ℕ :=
  exp2 (4*d 0 + 3*d 1 + d 2) (d 1 + 3*d 2 + 4*d 3)

private theorem degree_weight (d : Fin 4 →₀ ℕ) : (weight d).degree = 4 * d.degree := by
  rw [degree_eq_sum, Fin.sum_univ_two, degree_eq_sum, Fin.sum_univ_four]
  simp only [weight, exp2, equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private def imageExponent (i : Fin 4) : Fin 2 →₀ ℕ :=
  ![exp2 4 0, exp2 3 1, exp2 1 3, exp2 0 4] i

private def images (i : Fin 4) : B := monomial (imageExponent i) 1

private theorem images_hasSubst : HasSubst images := by
  apply hasSubst_of_constantCoeff_zero
  intro i
  rw [← coeff_zero_eq_constantCoeff_apply, images]
  apply coeff_monomial_ne _ _
  intro h
  have hleft := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
  have hright := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
  fin_cases i <;> simp [imageExponent, exp2] at hleft hright

private def param : A →ₐ[ℂ] B := substAlgHom images_hasSubst

private theorem images_prod (d : Fin 4 →₀ ℕ) :
    (d.prod fun i n ↦ (images i) ^ n) = monomial (weight d) (1 : ℂ) := by
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_four]
  simp only [images, monomial_pow, one_pow, monomial_mul_monomial, one_mul]
  apply congrArg (fun e : Fin 2 →₀ ℕ ↦ monomial e (1 : ℂ))
  apply Finsupp.ext
  intro i
  fin_cases i <;>
    simp [imageExponent, weight, exp2, Finsupp.add_apply, Finsupp.smul_apply] <;>
    omega

private theorem param_monomial (d : Fin 4 →₀ ℕ) (r : ℂ) :
    param (monomial d r) = monomial (weight d) r := by
  rw [param, substAlgHom_monomial, images_prod, MvPowerSeries.algebraMap_apply,
    ← monomial_zero_eq_C, monomial_mul_monomial, zero_add, mul_one]
  rfl

private theorem coeff_param (e : Fin 2 →₀ ℕ) (f : A) :
    coeff e (param f) = ∑ᶠ d : Fin 4 →₀ ℕ, if weight d = e then coeff d f else 0 := by
  classical
  rw [param, substAlgHom_apply, coeff_subst images_hasSubst]
  apply finsum_congr
  intro d
  rw [images_prod, coeff_monomial]
  by_cases h : weight d = e
  · simp [h]
  · simp [h, Ne.symm h]

private def mon (a b c d : ℕ) : A := x^a * y^b * z^c * w^d

private theorem param_mon (a b c d : ℕ) :
    param (mon a b c d) = monomial (exp2 (4*a + 3*b + c) (b + 3*c + 4*d)) (1 : ℂ) := by
  rw [mon, ← monomial_exp4, param_monomial]
  simp [weight, exp4]

private theorem P_le_ker : P ≤ RingHom.ker param := by
  have hquad : quad ∈ RingHom.ker param := by
    have : param (mon 1 0 0 1 - mon 0 1 1 0) = 0 := by
      rw [map_sub, param_mon, param_mon]
      exact sub_self _
    exact RingHom.mem_ker.mpr (by simpa [mon, quad] using this)
  have hfirst : first ∈ RingHom.ker param := by
    have : param (mon 0 3 0 0 - mon 2 0 1 0) = 0 := by
      rw [map_sub, param_mon, param_mon]
      exact sub_self _
    exact RingHom.mem_ker.mpr (by simpa [mon, first] using this)
  have hmiddle : middle ∈ RingHom.ker param := by
    have : param (mon 0 2 0 1 - mon 1 0 2 0) = 0 := by
      rw [map_sub, param_mon, param_mon]
      exact sub_self _
    exact RingHom.mem_ker.mpr (by simpa [mon, middle] using this)
  have hlast : last ∈ RingHom.ker param := by
    have : param (mon 0 1 0 2 - mon 0 0 3 0) = 0 := by
      rw [map_sub, param_mon, param_mon]
      exact sub_self _
    exact RingHom.mem_ker.mpr (by simpa [mon, last] using this)
  refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hmiddle)
  change Ideal.span ({quad, first, last} : Set A) ≤ _
  rw [Ideal.span_le]
  exact Set.insert_subset hquad (Set.insert_subset hfirst (Set.singleton_subset_iff.mpr hlast))

private def Normal (b c d : ℕ) : Prop :=
  (b = 0 ∧ c ≤ 2) ∨ (b = 1 ∧ c = 0) ∨ (b = 2 ∧ c = 0 ∧ d = 0)

private theorem normal_unique {a b c d a' b' c' d' : ℕ} (hn : Normal b c d)
    (hn' : Normal b' c' d') (hl : 4*a + 3*b + c = 4*a' + 3*b' + c')
    (hr : b + 3*c + 4*d = b' + 3*c' + 4*d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  unfold Normal at hn hn'
  omega

private theorem pow_factor (u : A) {k n : ℕ} (h : k ≤ n) : u^n = u^(n-k)*u^k := by
  rw [← pow_add, Nat.sub_add_cancel h]

/-- Each binomial reduction preserves the bidegree and strictly decreases
twice the exponent of `y` plus the exponent of `z`. -/
private theorem exists_normal_monomial (a b c d : ℕ) :
    ∃ a' b' c' d' : ℕ, Normal b' c' d' ∧
      4*a + 3*b + c = 4*a' + 3*b' + c' ∧ b + 3*c + 4*d = b' + 3*c' + 4*d' ∧
      Ideal.Quotient.mk P (mon a b c d) = Ideal.Quotient.mk P (mon a' b' c' d') := by
  generalize hmeasure : 2*b + c = n
  induction n using Nat.strong_induction_on generalizing a b c d with
  | h n ih =>
    have step (a' b' c' d' : ℕ) (hm : 2*b' + c' < n)
        (hl : 4*a + 3*b + c = 4*a' + 3*b' + c')
        (hr : b + 3*c + 4*d = b' + 3*c' + 4*d')
        (he : Ideal.Quotient.mk P (mon a b c d) = Ideal.Quotient.mk P (mon a' b' c' d')) :
        ∃ a'' b'' c'' d'' : ℕ, Normal b'' c'' d'' ∧
          4*a + 3*b + c = 4*a'' + 3*b'' + c'' ∧ b + 3*c + 4*d = b'' + 3*c'' + 4*d'' ∧
          Ideal.Quotient.mk P (mon a b c d) = Ideal.Quotient.mk P (mon a'' b'' c'' d'') := by
      obtain ⟨a'', b'', c'', d'', hn, hl', hr', he'⟩ := ih _ hm a' b' c' d' rfl
      exact ⟨a'', b'', c'', d'', hn, hl.trans hl', hr.trans hr', he.trans he'⟩
    by_cases hyz : 1 ≤ b ∧ 1 ≤ c
    · refine step (a+1) (b-1) (c-1) (d+1) (by omega) (by omega) (by omega) ?_
      rw [Ideal.Quotient.eq]
      have hfactor : mon a b c d - mon (a+1) (b-1) (c-1) (d+1) =
          mon a (b-1) (c-1) d * (-quad) := by
        unfold mon quad
        conv_lhs =>
          arg 1
          rw [pow_factor y hyz.1, pow_factor z hyz.2]
        simp only [pow_add, pow_one]
        ring
      rw [hfactor]
      exact P.mul_mem_left _ (P.neg_mem (J_le_P quad_mem))
    by_cases hb : 3 ≤ b
    · refine step (a+2) (b-3) (c+1) d (by omega) (by omega) (by omega) ?_
      rw [Ideal.Quotient.eq]
      have hfactor : mon a b c d - mon (a+2) (b-3) (c+1) d =
          mon a (b-3) c d * first := by
        unfold mon first
        conv_lhs =>
          arg 1
          rw [pow_factor y hb]
        simp only [pow_add, pow_one]
        ring
      rw [hfactor]
      exact P.mul_mem_left _ (J_le_P first_mem)
    by_cases hc : 3 ≤ c
    · refine step a (b+1) (c-3) (d+2) (by omega) (by omega) (by omega) ?_
      rw [Ideal.Quotient.eq]
      have hfactor : mon a b c d - mon a (b+1) (c-3) (d+2) =
          mon a b (c-3) d * (-last) := by
        unfold mon last
        conv_lhs =>
          arg 1
          rw [pow_factor z hc]
        simp only [pow_add, pow_one]
        ring
      rw [hfactor]
      exact P.mul_mem_left _ (P.neg_mem (J_le_P last_mem))
    by_cases hyw : 2 ≤ b ∧ 1 ≤ d
    · refine step (a+1) (b-2) (c+2) (d-1) (by omega) (by omega) (by omega) ?_
      rw [Ideal.Quotient.eq]
      have hfactor : mon a b c d - mon (a+1) (b-2) (c+2) (d-1) =
          mon a (b-2) c (d-1) * middle := by
        unfold mon middle
        conv_lhs =>
          arg 1
          rw [pow_factor y hyw.1, pow_factor w hyw.2]
        simp only [pow_add, pow_one]
        ring
      rw [hfactor]
      exact P.mul_mem_left _ middle_mem
    exact ⟨a, b, c, d, by unfold Normal; omega, rfl, rfl, rfl⟩

private theorem exp4_eta (d : Fin 4 →₀ ℕ) : exp4 (d 0) (d 1) (d 2) (d 3) = d := by
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp [exp4]

private theorem mk_monomial_eq_of_weight {d e : Fin 4 →₀ ℕ} (h : weight d = weight e) (r : ℂ) :
    Ideal.Quotient.mk P (monomial d r) = Ideal.Quotient.mk P (monomial e r) := by
  have hl := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 0) h
  have hr := congrArg (fun v : Fin 2 →₀ ℕ ↦ v 1) h
  simp [weight, exp2] at hl hr
  obtain ⟨a, b, c, j, hn, hl', hr', he'⟩ := exists_normal_monomial (d 0) (d 1) (d 2) (d 3)
  obtain ⟨a', b', c', j', hn', hl'', hr'', he''⟩ := exists_normal_monomial (e 0) (e 1) (e 2) (e 3)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := normal_unique hn hn' (hl'.symm.trans (hl.trans hl''))
    (hr'.symm.trans (hr.trans hr''))
  have hmono := he'.trans he''.symm
  simp only [mon, ← monomial_exp4, exp4_eta] at hmono
  have hmul (v : Fin 4 →₀ ℕ) : monomial v r = (C r : A) * monomial v 1 := by
    rw [← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
  rw [hmul d, hmul e, map_mul, map_mul, hmono]

/-- In a polynomial in the kernel, the coefficients in each bidegree sum
to zero and the monomials of that bidegree agree modulo the four equations. -/
private theorem polynomial_mem_P (p : MvPolynomial (Fin 4) ℂ)
    (hp : param (p : A) = 0) : (p : A) ∈ P := by
  classical
  have hsum (e : Fin 2 →₀ ℕ) : ∑ d ∈ p.support with weight d = e, p.coeff d = 0 := by
    have h := congrArg (fun f : B ↦ coeff e f) hp
    rw [coeff_param, map_zero] at h
    calc
      _ = ∑ d ∈ p.support, if weight d = e then coeff d (p : A) else 0 := by
        rw [Finset.sum_filter]
        simp only [MvPolynomial.coeff_coe]
      _ = ∑ᶠ d : Fin 4 →₀ ℕ, if weight d = e then coeff d (p : A) else 0 := by
        symm
        apply finsum_eq_sum_of_support_subset
        intro d hd
        by_contra hd'
        exact hd (by simp [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.mp hd'])
      _ = 0 := h
  have hp_sum : (p : A) = ∑ d ∈ p.support, monomial d (p.coeff d) := by
    have h := congrArg (MvPolynomial.coeToMvPowerSeries.ringHom :
      MvPolynomial (Fin 4) ℂ →+* A) p.as_sum
    rw [map_sum] at h
    simpa only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial] using h
  rw [← Ideal.Quotient.eq_zero_iff_mem, hp_sum, map_sum]
  calc
    _ = ∑ e ∈ p.support.image weight, ∑ d ∈ p.support with weight d = e,
        Ideal.Quotient.mk P (monomial d (p.coeff d)) :=
      (Finset.sum_fiberwise_of_maps_to (fun d hd ↦ Finset.mem_image_of_mem weight hd) _).symm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      obtain ⟨d₀, _, hd₀⟩ := Finset.mem_image.mp he
      calc
        _ = ∑ d ∈ p.support with weight d = e, Ideal.Quotient.mk P (monomial d₀ (p.coeff d)) := by
          apply Finset.sum_congr rfl
          intro d hd
          exact mk_monomial_eq_of_weight ((Finset.mem_filter.mp hd).2.trans hd₀.symm) _
        _ = Ideal.Quotient.mk P (monomial d₀ (∑ d ∈ p.support with weight d = e, p.coeff d)) := by
          rw [map_sum, map_sum]
        _ = 0 := by rw [hsum, map_zero, map_zero]

private theorem param_truncTotal_zero {f : A} (hf : param f = 0) (n : ℕ) :
    param (f.truncTotal n : A) = 0 := by
  classical
  apply MvPowerSeries.ext
  intro e
  rw [coeff_param, map_zero]
  by_cases he : e.degree < 4 * n
  · calc
      _ = ∑ᶠ d : Fin 4 →₀ ℕ, if weight d = e then coeff d f else 0 := by
        apply finsum_congr
        intro d
        split_ifs with hd
        · have hdeg := degree_weight d
          rw [hd] at hdeg
          rw [MvPolynomial.coeff_coe, coeff_truncTotal _ (by omega)]
        · rfl
      _ = 0 := by rw [← coeff_param, hf, map_zero]
  · apply finsum_eq_zero_of_forall_eq_zero
    intro d
    split_ifs with hd
    · have hdeg := degree_weight d
      rw [hd] at hdeg
      rw [MvPolynomial.coeff_coe, coeff_truncTotal_eq_zero _ (by omega)]
    · rfl

/-- Truncation and Krull intersection pass from polynomials to formal series. -/
private theorem P_eq_ker : P = RingHom.ker param := by
  refine P_le_ker.antisymm ?_
  intro f hf
  have hf₀ := RingHom.mem_ker.mp hf
  have hlim : Ideal.Quotient.mk P f ∈
      (⨅ n : ℕ, 𝔪 ^ n • (⊤ : Submodule A (A ⧸ P))) := by
    rw [Submodule.mem_iInf]
    intro n
    have htrunc : (f.truncTotal n : A) ∈ P :=
      polynomial_mem_P _ (param_truncTotal_zero hf₀ n)
    have htail : f - (f.truncTotal n : A) ∈ 𝔪 ^ n := by
      apply mem_maximal_pow_of_coeff_zero
      intro d hd
      rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hd, sub_self]
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.Quotient.algebraMap_eq]
    have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk P) htail
    rwa [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr htrunc, sub_zero] at h
  rw [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal A).ne_top] at hlim
  exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [Submodule.mem_bot] using hlim)

private theorem P_prime : P.IsPrime := by
  let _ : IsDomain B := NoZeroDivisors.to_isDomain B
  rw [P_eq_ker]
  exact RingHom.ker_isPrime param

private theorem P_ne_maximal : P ≠ 𝔪 := by
  intro h
  have hx : x ∈ P := h ▸ X_mem_maximal 0
  have hx0 := RingHom.mem_ker.mp (P_le_ker hx)
  have hxp : param x = monomial (exp2 4 0) (1 : ℂ) := by
    simpa [mon] using param_mon 1 0 0 0
  have hcoeff := congrArg (fun f : B ↦ coeff (exp2 4 0) f) (hxp.symm.trans hx0)
  exact one_ne_zero (by simpa only [coeff_monomial_same, map_zero] using hcoeff)

private theorem radical_J : J.radical = P := by
  refine le_antisymm (P_prime.radical ▸ Ideal.radical_mono J_le_P) ?_
  refine sup_le Ideal.le_radical (Ideal.span_singleton_le_iff_mem _ |>.mpr ?_)
  refine Ideal.mem_radical_iff.mpr ⟨2, ?_⟩
  rw [pow_two]
  apply maximal_mul_middle
  change y^2*w - x*z^2 ∈ 𝔪
  exact Ideal.sub_mem 𝔪 (Ideal.mul_mem_left _ _ (X_mem_maximal 3))
    (Ideal.mul_mem_right _ 𝔪 (X_mem_maximal 0))

private theorem maximal_associated : 𝔪 ∈ associatedPrimes A (A ⧸ J) := by
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  refine ⟨(maximalIdeal.isMaximal A).isPrime, Ideal.Quotient.mk J middle, ?_⟩
  apply (maximalIdeal.isMaximal A).eq_of_le
  · intro hTop
    have hOne : (1 : A) ∈ (⊥ : Submodule A (A ⧸ J)).colon {Ideal.Quotient.mk J middle} := by
      rw [hTop]
      trivial
    exact middle_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp (by
      simpa [Submodule.mem_colon_singleton] using hOne))
  · intro r hr
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    change Ideal.Quotient.mk J (r * middle) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (maximal_mul_middle hr)

private theorem spanFinrank_J : J.spanFinrank ≤ 3 := by
  classical
  apply (Submodule.spanFinrank_span_le_ncard_of_finite (by simp : ({quad, first, last} : Set A).Finite)).trans
  exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
    ((Set.ncard_insert_le _ _).trans (by simp)) _)

private theorem counterexample : ¬ (type_of% @OMA.S_mo_490031.main) := by
  intro h
  have hgen : 4 ≤ J.spanFinrank := h 4 J
    (radical_J.symm ▸ P_prime) (radical_J.symm ▸ P_ne_maximal) (by
      rw [radical_J]
      intro Q hQ _ hne f hf
      have hle := IsLocalRing.le_maximalIdeal hQ.ne_top
      obtain ⟨s, hs, hsQ⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle hne)
      exact ⟨s, hsQ, maximal_mul_P (Ideal.mul_mem_mul hs hf)⟩) maximal_associated
  exact (by decide : ¬ (4 ≤ 3)) (hgen.trans spanFinrank_J)

end

end OMA.Quartic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490031.main) := OMA.Quartic.counterexample
