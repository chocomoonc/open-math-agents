import OMAStatements.S_mo_368318

namespace OMA.S_mo_368318

open Filter MeasureTheory

open scoped ENNReal Topology

lemma test_shift_integrable (a : ℝ) : Integrable (fun x : ℝ => Real.exp (-(x - a)^2)) := by
  have h := integrable_exp_neg_mul_sq (b := (1 : ℝ)) (by norm_num)
  simpa [sub_eq_add_neg] using h.comp_add_right (-a)

end OMA.S_mo_368318

section
open Filter MeasureTheory
open scoped ENNReal Topology
lemma weighted_memlp {X : Type} [MeasurableSpace X] {μ : Measure X} {w : X → ℝ}
    (hw : AEStronglyMeasurable w μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (f : Lp ℝ 2 μ) : MemLp (fun x => w x * f x) 2 μ := by
  have hf := Lp.memLp f
  apply (hf.const_mul C).of_le (hw.mul hf.aestronglyMeasurable)
  filter_upwards [hC] with x hx
  simpa only [Pi.mul_apply, norm_mul, Real.norm_eq_abs] using mul_le_mul_of_nonneg_right (hx.trans (le_abs_self C)) (norm_nonneg (f x))
end

section
open Filter MeasureTheory
open scoped ENNReal Topology
lemma weighted_lipschitz {X : Type} [MeasurableSpace X] {μ : Measure X} {w : X → ℝ}
    (hw : AEStronglyMeasurable w μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (f g : Lp ℝ 2 μ) :
    ‖(weighted_memlp hw hC f).toLp - (weighted_memlp hw hC g).toLp‖ ≤ ‖C‖ * ‖f - g‖ := by
  let F := (weighted_memlp hw hC f).toLp
  let G := (weighted_memlp hw hC g).toLp
  change ‖F - G‖ ≤ _
  rw [← norm_smul C (f - g)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub F G, Lp.coeFn_smul C (f - g), Lp.coeFn_sub f g,
    (weighted_memlp hw hC f).coeFn_toLp,
    (weighted_memlp hw hC g).coeFn_toLp, hC] with x hsub hsmul hd hfx hgx hx
  change F x = _ at hfx
  change G x = _ at hgx
  change (F - G) x = F x - G x at hsub
  change (C • (f - g)) x = C * (f - g) x at hsmul
  rw [hsub, hsmul, hd, hfx, hgx]
  simp only [Pi.sub_apply, ← mul_sub, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hx.trans (le_abs_self C)) (abs_nonneg _)
end

namespace OMA.S_mo_368318

open Filter MeasureTheory

open scoped ENNReal Topology

lemma shifted_gaussian_integral (a b : ℝ) (hb : 0 < b) :
    ∫ x : ℝ, Real.exp (-b * (x - a)^2) = Real.sqrt (Real.pi / b) := by
  have h := integral_gaussian b
  have ht := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun y : ℝ => Real.exp (-b * y^2)) (-a)
  simpa [sub_eq_add_neg] using ht.trans h

end OMA.S_mo_368318

namespace OMA.S_mo_368318

open Filter MeasureTheory

open scoped Topology

lemma translated_energy (f : ℝ → ℝ) (hf : Integrable (fun x => f x ^ 2)) (a d : ℝ) :
  Integrable (fun x => (a * f (x + d)) ^ 2) ∧
  (∫ x, (a * f (x + d)) ^ 2) = a ^ 2 * ∫ x, f x ^ 2 := by
  constructor
  · simpa [mul_pow] using (hf.comp_add_right d).const_mul (a^2)
  · simp only [mul_pow, integral_const_mul]
    rw [integral_add_right_eq_self (μ := volume) (fun x : ℝ => f x ^ 2) d]

lemma translated_weight_point (f : ℝ → ℝ) (a x : ℝ) :
    Real.exp x * (Real.exp (-a) * f (x + -(2*a))) ^ 2 =
      (fun y => Real.exp y * f y ^ 2) (x + -(2*a)) := by
  have h : Real.exp (x + -(2*a)) = Real.exp x * (Real.exp (-a))^2 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp only [h]
  ring

end OMA.S_mo_368318

section
open Filter MeasureTheory
open scoped ENNReal Topology
lemma weighted_integral_eq_inner {X : Type} [MeasurableSpace X] {μ : Measure X} {w : X → ℝ}
    (hw : AEStronglyMeasurable w μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (f g : Lp ℝ 2 μ) :
    ∫ x, g x * w x * f x ∂μ =
      inner ℝ g ((weighted_memlp hw hC f).toLp) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(weighted_memlp hw hC f).coeFn_toLp] with x hx
  rw [hx]
  simp [real_inner_self_eq_norm_sq, mul_assoc, mul_left_comm, mul_comm]
end

section
open Filter MeasureTheory
open scoped ENNReal Topology
lemma weighted_tendsto {X : Type} [MeasurableSpace X] {μ : Measure X} {w : X → ℝ}
    (hw : AEStronglyMeasurable w μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    {f : ℕ → Lp ℝ 2 μ} {f₀ : Lp ℝ 2 μ} (hf : Tendsto f atTop (𝓝 f₀)) :
    Tendsto (fun n => (weighted_memlp hw hC (f n)).toLp)
      atTop (𝓝 ((weighted_memlp hw hC f₀).toLp)) := by
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  have hpos : 0 < ‖C‖ + 1 := by positivity
  obtain ⟨N,hN⟩ := hf (ε / (‖C‖ + 1)) (div_pos hε hpos)
  refine ⟨N, fun n hn => ?_⟩
  have hd := hN n hn
  rw [dist_eq_norm, lt_div_iff₀ hpos] at hd
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (weighted_lipschitz hw hC (f n) f₀)
  nlinarith [norm_nonneg (f n - f₀)]
end

namespace OMA.S_mo_368318

open Filter MeasureTheory

open scoped ENNReal Topology

noncomputable def base_wave (x : ℝ) := Real.exp (-(x^2)/2)

end OMA.S_mo_368318

section
open Filter MeasureTheory
open scoped ENNReal Topology
lemma first_conj : (∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ),
    AEStronglyMeasurable w μ →
    (∃ C : ℝ, ∀ᵐ x ∂μ, ‖w x‖ ≤ C) →
    ∀ (u v : ℕ → Lp ℝ 2 μ) (u₀ v₀ : Lp ℝ 2 μ),
      Tendsto u atTop (𝓝 u₀) → Tendsto v atTop (𝓝 v₀) →
      Tendsto (fun n => ∫ x, v n x * w x * u n x ∂μ) atTop
        (𝓝 (∫ x, v₀ x * w x * u₀ x ∂μ))) := by
  intro X _ μ w hw ⟨C, hC⟩ u v u₀ v₀ hu hv
  have hu' := weighted_tendsto hw hC hu
  have hv' := weighted_tendsto hw hC hv
  have heq : (fun n => ∫ x, v n x * w x * u n x ∂μ) =
      (fun n => inner ℝ (v n) ((weighted_memlp hw hC (u n)).toLp)) := by
    funext n
    exact weighted_integral_eq_inner hw hC (u n) (v n)
  rw [heq, weighted_integral_eq_inner hw hC u₀ v₀]
  exact Filter.Tendsto.inner hv hu'
end

namespace OMA.S_mo_368318

open Filter MeasureTheory

open scoped ENNReal Topology

lemma base_wave_props : ContDiff ℝ ⊤ base_wave ∧ Integrable (fun x => base_wave x ^ 2) ∧ Integrable (fun x => (deriv base_wave x)^2) ∧ Integrable (fun x => Real.exp x * base_wave x ^ 2) ∧ 0 < ∫ x, Real.exp x * base_wave x ^ 2 := by
  have hs : ∀ x, base_wave x ^ 2 = Real.exp (-x^2) := by
    intro x
    rw [base_wave, pow_two, ← Real.exp_add]; congr 1; ring
  have hd : ∀ x, deriv base_wave x = Real.exp (-(x^2)/2) * (-x) := by
    intro x
    have h := (((hasDerivAt_id x).pow 2).neg.div_const 2).exp
    change HasDerivAt base_wave (Real.exp (-(x^2)/2) * _) x at h
    rw [h.deriv]; simp; ring
  have hw : ∀ x : ℝ, Real.exp x * base_wave x ^ 2 = Real.exp (1/4) * Real.exp (-(x-1/2)^2) := by
    intro x
    rw [hs, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hwint : Integrable (fun x : ℝ => Real.exp x * base_wave x ^ 2) := by
    simp only [hw]; exact (test_shift_integrable (1/2)).const_mul _
  refine ⟨by unfold base_wave; fun_prop, ?_, ?_, hwint, ?_⟩
  · simpa only [hs, sub_zero] using test_shift_integrable 0
  · have hi := (integrable_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num)).const_mul (2 : ℝ)
    refine hi.mono' (by simp only [hd]; fun_prop) (Eventually.of_forall fun x => ?_)
    rw [hd, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb := Real.add_one_le_exp (x^2/2)
    have he := Real.exp_pos (-(1/2) * x^2)
    have heq : Real.exp (-(x^2)/2) = Real.exp (-(1/2) * x^2) := by congr 1; ring
    have hinv : Real.exp (-(1/2) * x^2) * Real.exp (x^2/2) = 1 := by rw [← Real.exp_add]; ring_nf; simp
    rw [heq]; calc
      _ = Real.exp (-(1/2) * x^2) * (Real.exp (-(1/2) * x^2) * x^2) := by ring
      _ ≤ Real.exp (-(1/2) * x^2) * 2 := by gcongr; nlinarith [mul_le_mul_of_nonneg_left hb he.le]
      _ = _ := by ring
  · simp only [hw, integral_const_mul]
    have hi := shifted_gaussian_integral (1/2) 1 (by norm_num)
    simp only [neg_one_mul, div_one] at hi
    rw [hi]; positivity

end OMA.S_mo_368318

namespace OMA.S_mo_368318

open Filter MeasureTheory

open scoped ENNReal Topology

lemma second_conj : (∃ u : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ⊤ (u n)) ∧
      (∀ n, Integrable (fun x => (u n x)^2) ∧
        Integrable (fun x => (deriv (u n) x)^2) ∧
        Integrable (fun x => Real.exp x * (u n x)^2)) ∧
      Tendsto (fun n => ∫ x, (u n x)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, (deriv (u n) x)^2) atTop (𝓝 0) ∧
      ∃ c > 0, ∀ n, (∫ _t : ℝ in Set.Icc 0 1, ∫ x, Real.exp x * (u n x)^2) = c) := by
  obtain ⟨hs,hb,hd,hw,hp⟩ := base_wave_props
  let u (n : ℕ) (x : ℝ) := Real.exp (-(n:ℝ)) * base_wave (x + -(2*(n:ℝ)))
  have hh (n : ℕ) (x : ℝ) : deriv (u n) x = Real.exp (-(n:ℝ)) * deriv base_wave (x + -(2*(n:ℝ))) := by
    have h := (hs.differentiable (by simp) (x + -(2*(n:ℝ)))).hasDerivAt
    have h' := (h.comp x ((hasDerivAt_id x).add_const (-(2*(n:ℝ))))).const_mul (Real.exp (-(n:ℝ)))
    simpa [u, Function.comp_def] using h'.deriv
  have lim : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨u, ?_, ?_, ?_, ?_, _, hp, ?_⟩
  · intro n; dsimp [u]; fun_prop
  · intro n
    refine ⟨(translated_energy _ hb _ _).1, ?_, ?_⟩
    · simp only [hh]; exact (translated_energy _ hd _ _).1
    · simp only [u, translated_weight_point]; exact hw.comp_add_right _
  · simp only [u, (translated_energy _ hb _ _).2]
    simpa using (lim.pow 2).mul_const (∫ x, base_wave x ^ 2)
  · simp only [hh, (translated_energy _ hd _ _).2]
    simpa using (lim.pow 2).mul_const (∫ x, deriv base_wave x ^ 2)
  · intro n
    simp only [u, translated_weight_point]
    rw [integral_add_right_eq_self (μ := volume) (fun y : ℝ => Real.exp y * base_wave y ^ 2) (-(2*(n:ℝ)))]
    simp [setIntegral_const, Measure.real]

end OMA.S_mo_368318

theorem OMA.solution : type_of% @OMA.S_mo_368318.main := by
  exact ⟨first_conj, OMA.S_mo_368318.second_conj⟩
