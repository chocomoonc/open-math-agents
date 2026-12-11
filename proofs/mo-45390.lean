import OMAStatements.S_mo_45390
import Mathlib

open Filter Asymptotics

namespace W273

noncomputable def T (k : ℕ) (x : ℝ) : ℝ := (x - k) ^ k / (k.factorial : ℝ)

lemma T_nonneg (x : ℝ) (k : ℕ) (hk : k ∈ Finset.range ⌈x⌉₊) : 0 ≤ T k x := by
  have : (k : ℝ) < x := Nat.lt_ceil.mp (Finset.mem_range.mp hk)
  exact div_nonneg (pow_nonneg (by linarith) _) (by positivity)

lemma T_isBigO (k : ℕ) : (fun x => T k x) =O[atTop] (fun x : ℝ => x ^ k) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (k : ℝ)] with x hx
  have h0 : 0 ≤ x - k := by linarith
  have hk : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg k) hx
  unfold T
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg h0 _) (by positivity)),
    abs_of_nonneg (pow_nonneg hx0 _), one_mul]
  calc (x - k) ^ k / (k.factorial : ℝ) ≤ (x - k) ^ k := div_le_self (pow_nonneg h0 _) hk
    _ ≤ x ^ k := pow_le_pow_left₀ h0 (by linarith) k

end W273

open W273 in
theorem OMA.solution : type_of% @OMA.S_mo_45390.main := by
  intro a b ha hb hD c hc hcb
  have hc1 : c < 1 := lt_of_lt_of_le hcb (min_le_right _ _)
  intro f
  have hexp : ∀ k : ℕ, iteratedDeriv k Real.exp 0 = 1 := by
    intro k; rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]; simp
  have hf : ∀ k : ℕ, iteratedDeriv k f 0 = 1 + c ^ k := by
    intro k
    have hfe : f = Real.exp + (fun x => Real.exp (c * x)) := rfl
    rw [hfe, iteratedDeriv_add Real.contDiff_exp.contDiffAt (by fun_prop), hexp,
      iteratedDeriv_exp_const_mul]
    simp
  set D : ℝ → ℝ := OMA.S_mo_45390.delayed Real.exp with hDdef
  set E : ℝ → ℝ := fun x => ∑ k ∈ Finset.range ⌈x⌉₊, c ^ k * T k x with hEdef
  have hDx : ∀ x, D x = ∑ k ∈ Finset.range ⌈x⌉₊, T k x := by
    intro x; simp only [hDdef, OMA.S_mo_45390.delayed, hexp, one_mul, T]
  have hsplit : OMA.S_mo_45390.delayed f = D + E := by
    funext x
    simp only [OMA.S_mo_45390.delayed, hf, Pi.add_apply, hDx, hEdef, T, add_mul, one_mul,
      Finset.sum_add_distrib]
  have hDn : ∀ x, 0 ≤ D x := fun x => by
    rw [hDx]; exact Finset.sum_nonneg (fun k hk => T_nonneg x k hk)
  have hED : E =o[atTop] D := by
    rw [isLittleO_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε) hc1
    have hS : (fun x => ∑ k ∈ Finset.range K, T k x) =o[atTop] D := by
      refine IsLittleO.fun_sum (fun k _ => ?_)
      refine (T_isBigO k).trans_isLittleO ?_
      refine (isLittleO_pow_exp_pos_mul_atTop k hb).trans_isBigO ?_
      have h1 : (fun x : ℝ => Real.exp (b * x)) =O[atTop] (fun x => a * Real.exp (b * x)) := by
        refine IsBigO.of_bound (1 / a) (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          abs_of_pos (mul_pos ha (Real.exp_pos _))]
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ ha, mul_comm]
      exact h1.trans hD.isBigO_symm
    filter_upwards [hS.bound (half_pos hε), eventually_ge_atTop (K : ℝ)] with x h1 h2
    have hKN : K ≤ ⌈x⌉₊ := by
      have := Nat.le_ceil x
      exact_mod_cast h2.trans this
    have hSn : 0 ≤ ∑ k ∈ Finset.range K, T k x :=
      Finset.sum_nonneg (fun k hk => T_nonneg x k
        (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hKN)))
    rw [Real.norm_eq_abs, abs_of_nonneg hSn, Real.norm_eq_abs, abs_of_nonneg (hDn x)] at h1
    have hEn : 0 ≤ E x := Finset.sum_nonneg (fun k hk => mul_nonneg (pow_nonneg hc.le _) (T_nonneg x k hk))
    rw [Real.norm_eq_abs, abs_of_nonneg hEn, Real.norm_eq_abs, abs_of_nonneg (hDn x)]
    have hsub : Finset.Ico K ⌈x⌉₊ ⊆ Finset.range ⌈x⌉₊ := by
      intro k hk; simp only [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr hk.2
    have hA : ∑ k ∈ Finset.range K, c ^ k * T k x ≤ ∑ k ∈ Finset.range K, T k x := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hT := T_nonneg x k (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hKN))
      have : c ^ k ≤ 1 := pow_le_one₀ hc.le hc1.le
      nlinarith
    have hB : ∑ k ∈ Finset.Ico K ⌈x⌉₊, c ^ k * T k x ≤ c ^ K * D x := by
      calc ∑ k ∈ Finset.Ico K ⌈x⌉₊, c ^ k * T k x ≤ ∑ k ∈ Finset.Ico K ⌈x⌉₊, c ^ K * T k x := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            have hk' := Finset.mem_Ico.mp hk
            have hT := T_nonneg x k (Finset.mem_range.mpr hk'.2)
            have : c ^ k ≤ c ^ K := pow_le_pow_of_le_one hc.le hc1.le hk'.1
            nlinarith
        _ = c ^ K * ∑ k ∈ Finset.Ico K ⌈x⌉₊, T k x := by rw [Finset.mul_sum]
        _ ≤ c ^ K * D x := by
            rw [hDx]
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc.le _)
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => T_nonneg x k hk)
    have hEx : E x = ∑ k ∈ Finset.range K, c ^ k * T k x + ∑ k ∈ Finset.Ico K ⌈x⌉₊, c ^ k * T k x := by
      simp only [hEdef]; rw [Finset.sum_range_add_sum_Ico _ hKN]
    have hKD : c ^ K * D x ≤ ε / 2 * D x := mul_le_mul_of_nonneg_right hK.le (hDn x)
    linarith
  have h1 : OMA.S_mo_45390.delayed f ~[atTop] fun x => a * Real.exp (b * x) := by
    rw [hsplit]; exact hD.add_isLittleO (hED.trans_isBigO hD.isBigO)
  have h3 : (fun x => a * Real.exp (c * (b * x))) =o[atTop] fun x => a * Real.exp (b * x) := by
    have : (fun x => Real.exp (c * (b * x))) =o[atTop] fun x => Real.exp (b * x) := by
      rw [Real.isLittleO_exp_comp_exp_comp]
      have : (fun x : ℝ => b * x - c * (b * x)) = fun x => (b * (1 - c)) * x := by
        funext x; ring
      rw [this]
      exact tendsto_id.const_mul_atTop (mul_pos hb (by linarith))
    exact (this.const_mul_left a).const_mul_right ha.ne'
  have h2 : (fun x => a * f (b * x)) ~[atTop] fun x => a * Real.exp (b * x) := by
    have : (fun x => a * f (b * x)) =
        (fun x => a * Real.exp (b * x)) + (fun x => a * Real.exp (c * (b * x))) := by
      funext x; simp only [Pi.add_apply, f]; ring
    rw [this]; exact IsEquivalent.refl.add_isLittleO h3
  exact h1.trans h2.symm
