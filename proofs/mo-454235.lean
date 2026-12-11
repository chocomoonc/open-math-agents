import OMAStatements.S_mo_454235
import Mathlib

namespace OMA.W224

open Matrix
open scoped ComplexOrder

lemma minors {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (h : P.rank ≤ 1) :
    ∀ i j k l, P i j * P k l = P i l * P k j := by
  rw [rank_eq_finrank_span_cols, finrank_le_one_iff] at h
  obtain ⟨w, hw⟩ := h
  have hc : ∀ j, ∃ c : ℂ, ∀ i, P i j = c * (w : Fin n → ℂ) i := by
    intro j
    obtain ⟨c, hc⟩ := hw ⟨P.col j, Submodule.subset_span (Set.mem_range_self j)⟩
    refine ⟨c, fun i => ?_⟩
    have := congrArg (fun x : Submodule.span ℂ (Set.range P.col) => (x : Fin n → ℂ) i) hc
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  choose c hc using hc
  intro i j k l
  rw [hc j i, hc l k, hc l i, hc j k]
  ring

lemma rankOne {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.PosSemidef) (h : P.rank ≤ 1) :
    ∃ v : Fin n → ℂ, P = vecMulVec v (star v) := by
  have hm := minors P h
  have hH : ∀ i j, star (P j i) = P i j := hP.isHermitian.apply
  by_cases hd : ∃ i0, P i0 i0 ≠ 0
  · obtain ⟨i0, hi0⟩ := hd
    have hnn : (0 : ℂ) ≤ P i0 i0 := hP.diag_nonneg
    have hre : P i0 i0 = ((P i0 i0).re : ℂ) := by
      rw [Complex.nonneg_iff] at hnn
      apply Complex.ext <;> simp [hnn.2.symm]
    have hpos : 0 < (P i0 i0).re := by
      rcases (Complex.nonneg_iff.mp hnn).1.lt_or_eq with h1 | h1
      · exact h1
      · exact absurd (by rw [hre, ← h1]; simp) hi0
    set s : ℝ := Real.sqrt (P i0 i0).re with hs
    have hss : (s : ℂ) * (s : ℂ) = P i0 i0 := by
      rw [← Complex.ofReal_mul, hs, Real.mul_self_sqrt hpos.le, ← hre]
    have hs0 : (s : ℂ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hss; exact hi0 hss.symm
    refine ⟨fun i => P i i0 / s, ?_⟩
    ext i j
    simp only [vecMulVec_apply, Pi.star_apply, star_div₀, Complex.star_def,
      Complex.conj_ofReal]
    have e1 : (starRingEnd ℂ) (P j i0) = P i0 j := hH i0 j
    rw [e1, div_mul_div_comm, hss, hm i i0 i0 j]
    field_simp
  · push Not at hd
    refine ⟨0, ?_⟩
    ext i j
    simp only [vecMulVec_apply, Pi.zero_apply, zero_mul]
    have h1 := hm j i i j
    rw [hd j, hd i, zero_mul, ← hH j i] at h1
    have h2 : (Complex.normSq (P i j) : ℂ) = 0 := by
      rw [Complex.normSq_eq_conj_mul_self]; exact h1
    exact Complex.normSq_eq_zero.mp (by exact_mod_cast h2)

end OMA.W224

open Matrix in
open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_454235.main := by
  intro n A
  constructor
  · rintro ⟨U, hU, hA⟩
    refine ⟨fun i => vecMulVec (star (U i)) (U i), fun i => ⟨posSemidef_vecMulVec_star_self _,
      rank_vecMulVec_le _ _, ?_⟩, ?_⟩
    · rw [vecMulVec_mul, hA i]
      ext a b
      simp [vecMulVec_apply]
    · rw [← hU]
      ext a b
      simp [Matrix.sum_apply, vecMulVec_apply, mul_apply]
  · rintro ⟨P, hP, hsum⟩
    choose v hv using fun i => OMA.W224.rankOne (P i) (hP i).1 (hP i).2.1
    refine ⟨Matrix.of fun i j => star (v i j), ?_, fun i => ?_⟩
    · rw [← hsum]
      ext a b
      simp [Matrix.sum_apply, hv, vecMulVec_apply, mul_apply, conjTranspose_apply]
    · have h0 := (hP i).2.2
      rw [hv i, vecMulVec_mul] at h0
      by_cases hz : v i = 0
      · show star (v i) ᵥ* A i = 0
        rw [hz, star_zero, zero_vecMul]
      · obtain ⟨j, hj⟩ : ∃ j, v i j ≠ 0 := by
          by_contra hc; push Not at hc; exact hz (funext hc)
        show star (v i) ᵥ* A i = 0
        funext k
        have := congrFun (congrFun h0 j) k
        simp only [vecMulVec_apply, Matrix.zero_apply, mul_eq_zero] at this
        simpa [hj] using this

