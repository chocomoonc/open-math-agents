import OMAStatements.S_mo_300435

open OMA.S_mo_300435

namespace OMA.P_mo_300435

open IntermediateField ComplexConjugate

lemma root_exists (n : ℕ) (hn : 0 < n) (x : ℂ) (hx : x ^ n = 1) : ∃ j < n, x = rootAt n j := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, hi, H⟩ := (Complex.isPrimitiveRoot_exp n hn.ne').eq_pow_of_pow_eq_one hx
  refine ⟨i, hi, ?_⟩
  rw [← H, rootAt, ← Complex.exp_nat_mul]
  congr 1
  ring

lemma re_eq (n k j : ℕ) (a : ℕ → ℚ) :
    (∑ i ∈ Finset.Icc 1 k, (a i : ℂ) * (rootAt n j) ^ i).re = cosineSum n k j a := by
  rw [cosineSum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (rootAt n j) ^ i = Complex.exp (((2 * Real.pi * j * i / n : ℝ) : ℂ) * Complex.I) := by
    rw [rootAt, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h1, show ((a i : ℚ) : ℂ) = ((a i : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

lemma conj_root (n : ℕ) (hn : 0 < n) (w : ℂ) (hw : w ^ n = 1) : conj w = w ^ (n - 1) := by
  have hnorm : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw hn.ne'
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have h1 : w * conj w = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    simp
  have h2 : w * w ^ (n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hn, hw]
  exact mul_left_cancel₀ hw0 (h1.trans h2.symm)

end OMA.P_mo_300435

open IntermediateField ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_300435.main := by
  intro n k hn hk ζ hζ a σ α hα
  let K := ℚ⟮ζ⟯
  let P : K → K := fun x => ∑ i ∈ Finset.Icc 1 k, (a i : K) * x ^ i
  have hαP : α = P (generator ζ) := rfl
  have hcoe : ∀ x : K, ((P x : K) : ℂ) = ∑ i ∈ Finset.Icc 1 k, (a i : ℂ) * (x : ℂ) ^ i := by
    intro x
    show K.val (P x) = _
    simp [P, map_sum, map_mul, map_pow, map_ratCast]
  have hσP : ∀ x : K, σ (P x) = P (σ x) := by
    intro x
    simp [P, map_sum, map_mul, map_pow, map_ratCast]
  have hg : ((generator ζ : K) : ℂ) = ζ := rfl
  have hgn : (generator ζ) ^ n = 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow, hg, hζ]
    rfl
  have hσg : ((σ (generator ζ) : K) : ℂ) ^ n = 1 := by
    rw [← IntermediateField.coe_pow, ← map_pow, hgn, map_one]
    rfl
  have hconjsum : ∀ w : ℂ, w ^ n = 1 →
      conj (∑ i ∈ Finset.Icc 1 k, (a i : ℂ) * w ^ i)
        = ∑ i ∈ Finset.Icc 1 k, (a i : ℂ) * (w ^ (n - 1)) ^ i := by
    intro w hw
    rw [← OMA.P_mo_300435.conj_root n hn w hw]
    simp [map_sum, map_mul, map_pow, map_ratCast]
  -- reality of σ α
  have hreal : (↑(σ α) : ℂ).im = 0 := by
    have h1 : conj ((α : K) : ℂ) = ((α : K) : ℂ) := Complex.conj_eq_iff_im.mpr hα
    rw [hαP, hcoe, hg, hconjsum ζ hζ] at h1
    have h2 : P ((generator ζ) ^ (n - 1)) = P (generator ζ) := by
      apply Subtype.ext
      rw [hcoe, hcoe, IntermediateField.coe_pow, hg]
      exact h1
    have h3 := congrArg σ h2
    rw [hσP, hσP, map_pow] at h3
    have h4 : ((P ((σ (generator ζ)) ^ (n - 1)) : K) : ℂ) = ((P (σ (generator ζ)) : K) : ℂ) := by
      rw [h3]
    rw [hcoe, hcoe, IntermediateField.coe_pow] at h4
    rw [← hconjsum _ hσg] at h4
    apply Complex.conj_eq_iff_im.mp
    rw [hαP, hσP, hcoe]
    exact h4
  refine ⟨hreal, ?_⟩
  obtain ⟨j, hj, hjζ⟩ := OMA.P_mo_300435.root_exists n hn ζ hζ
  obtain ⟨j', hj', hj'σ⟩ := OMA.P_mo_300435.root_exists n hn _ hσg
  refine ⟨j, hj, j', hj', hjζ, hj'σ, ?_, ?_⟩
  · rw [hαP, hcoe, hg, hjζ, OMA.P_mo_300435.re_eq]
  · rw [hαP, hσP, hcoe, hj'σ, OMA.P_mo_300435.re_eq]
