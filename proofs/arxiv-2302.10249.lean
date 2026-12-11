import OMAStatements.S_arxiv_2302_10249

/-!
# Weak triangle inequality for Rényi divergence
Credit: @Oceanswave

Following Altschuler and Chewi, Lemma 2.7, factor the density along the
intermediate measure and apply Hölder before taking a logarithm. Positivity
of the density moments handles singular measures and infinite divergences.
-/

namespace RenyiProof
open OMA.S_arxiv_2302_10249 MeasureTheory Filter
open scoped ENNReal

variable {α : Type} [MeasurableSpace α] {μ ν π : Measure α}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]

private lemma moment_pos {p : ℝ} (hp : 0<p) : 0 < renyiMoment p μ ν := by
  classical
  by_cases h : μ ≪ ν
  · rw [renyiMoment,if_pos h]
    by_contra! hz
    have eqn := (lintegral_eq_zero_iff' (by fun_prop : AEMeasurable (fun x => μ.rnDeriv ν x ^ p) ν)).mp (le_antisymm hz bot_le)
    have ae : μ.rnDeriv ν =ᵐ[ν] 0 := by
      filter_upwards [eqn] with x hx
      change μ.rnDeriv ν x ^ p = 0 at hx
      simpa [ENNReal.rpow_eq_zero_iff,hp,hp.not_gt] using hx
    have H := lintegral_congr_ae ae
    simpa [Measure.lintegral_rnDeriv h] using H
  · simp [renyiMoment,h]

private lemma density_bound {q l : ℝ} (hq : 1<q) (hp : 0<l) (hl : l<1) (h₁ : μ≪ν) (h₂ : ν≪π) :
    renyiMoment q μ π ≤ (renyiMoment (q/l) μ ν)^l * (renyiMoment ((q-l)/(1-l)) ν π)^(1-l) := by
  classical
  let a := μ.rnDeriv ν
  let b := ν.rnDeriv π
  let h := fun x => (b x * (a x)^(q/l))^l
  let g := fun x => (b x)^(q-l)
  have lpos : 0<1-l := by linarith
  have qm : 0<q-l := by linarith
  have A : ∀ x, (a x*b x)^q = h x*g x := by
    intro x
    dsimp only [h,g]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ← ENNReal.rpow_mul,div_mul_cancel₀ _ hp.ne']
    rw [mul_comm (b x^l),mul_assoc,← ENNReal.rpow_add_of_nonneg l (q-l) hp.le qm.le]
    ring_nf
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq π (Real.HolderConjugate.inv_one_sub_inv hp hl)
    (f:=h) (g:=g) (by dsimp [h,a,b]; fun_prop) (by dsimp [g,b]; fun_prop)
  have intA : (∫⁻ x, h x ^ l⁻¹ ∂π) = renyiMoment (q/l) μ ν := by
    rw [renyiMoment,if_pos h₁]
    calc
      _ = ∫⁻ x, b x*(a x)^(q/l) ∂π := by
        apply lintegral_congr
        intro x
        simp [h,← ENNReal.rpow_mul,hp.ne']
      _ = _ := by
        change _ = ∫⁻ x, a x^(q/l) ∂ν
        conv_rhs => rw [← Measure.withDensity_rnDeriv_eq ν π h₂]
        rw [lintegral_withDensity_eq_lintegral_mul π (Measure.measurable_rnDeriv _ _) (by dsimp [a]; fun_prop)]
        rfl
  have intB : (∫⁻ x, g x^(1-l)⁻¹ ∂π) = renyiMoment ((q-l)/(1-l)) ν π := by
    rw [renyiMoment,if_pos h₂]
    apply lintegral_congr
    intro x
    simp only [g,b,← ENNReal.rpow_mul,div_eq_mul_inv]
  rw [intA,intB] at H
  have lsum : renyiMoment q μ π = ∫⁻ x, (h*g) x ∂π := by
    rw [renyiMoment,if_pos (h₁.trans h₂)]
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ:=π) h₁] with x hx
    rw [← hx]
    exact A x
  rw [lsum]
  simpa only [one_div,inv_inv] using H

private lemma moment_bound {q l : ℝ} (hq : 1<q) (hp : 0<l) (hl : l<1) :
    renyiMoment q μ π ≤ (renyiMoment (q/l) μ ν)^l * (renyiMoment ((q-l)/(1-l)) ν π)^(1-l) := by
  have p₁ : 0<q/l := div_pos (by linarith) hp
  have p₂ : 0<(q-l)/(1-l) := div_pos (by linarith) (by linarith)
  by_cases h₁ : μ≪ν
  · by_cases h₂ : ν≪π
    · exact density_bound hq hp hl h₁ h₂
    · have H : renyiMoment ((q-l)/(1-l)) ν π = ⊤ := by simp [renyiMoment,h₂]
      have nz : (renyiMoment (q/l) μ ν)^l ≠ 0 := (ENNReal.rpow_pos_of_nonneg (moment_pos p₁) hp.le).ne'
      rw [H,ENNReal.top_rpow_of_pos (by linarith),ENNReal.mul_top nz]; exact le_top
  · have H : renyiMoment (q/l) μ ν = ⊤ := by simp [renyiMoment,h₁]
    have nz : (renyiMoment ((q-l)/(1-l)) ν π)^(1-l) ≠ 0 := (ENNReal.rpow_pos_of_nonneg (moment_pos p₂) (by linarith)).ne'
    rw [H,ENNReal.top_rpow_of_pos hp,ENNReal.top_mul nz]; exact le_top

end RenyiProof

open OMA.S_arxiv_2302_10249 RenyiProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10249.main := by
  intro α _ μ ν π _ _ _ q l hq hp hl
  have h := ENNReal.log_le_log (moment_bound (μ:=μ) (ν:=ν) (π:=π) hq hp hl)
  rw [ENNReal.log_mul_add,ENNReal.log_rpow,ENNReal.log_rpow] at h
  have hn : (0:EReal) ≤ ((q-1)⁻¹:ℝ) := by exact_mod_cast (inv_nonneg.mpr (by linarith) : 0 ≤ (q-1)⁻¹)
  have bound := mul_le_mul_of_nonneg_left h hn
  rw [EReal.left_distrib_of_nonneg_of_ne_top hn (by simp)] at bound
  unfold renyi
  apply bound.trans_eq
  have h₁ : (q-1)⁻¹*l = (q-l)/(q-1) * (q/l-1)⁻¹ := by
    field_simp [ne_of_gt hp,ne_of_gt (show 0<q-1 by linarith), show q-l≠0 by linarith] <;> ring
  have h₂ : (q-1)⁻¹*(1-l) = ((q-l)/(1-l)-1)⁻¹ := by
    field_simp [show 1-l≠0 by linarith,show q-1≠0 by linarith] <;> ring
  simp only [← mul_assoc,← EReal.coe_mul,h₁,h₂]
