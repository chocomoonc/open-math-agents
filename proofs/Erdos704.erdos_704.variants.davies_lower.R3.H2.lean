import OMAReductions.R_Erdos704_erdos_704_variants_davies_lower_R3
import Mathlib

/-!
# Proof of `Erdos704.erdos_704.variants.davies_lower.R3.H2`

Given a compact set `K ⊆ [0, N]^d` (`d ≥ 5`) avoiding unit Euclidean distance, we convolve `1_K`
with a smooth compactly supported product bump `φ` whose support radius is smaller than half the
positive gap around distance `1`. Periodizing onto `UnitAddTorus (Fin d)` at period `L = N + 2`,
Parseval's identity yields `∑_{k ≠ 0} ‖c_k‖^2 ≤ δ - δ^2`, and pairing shifted `G_0` with the
iterated Laplacian `(-Δ)^j G_0` gives vanishing Fourier-cosine sums on a thin spherical shell
`annulus d ε`. Averaging over `annulus d ε` via Householder orthogonal invariance and Fubini,
then taking `ε → 0⁺` by dominated convergence, yields the exact monomial moment identities against
the normalized spherical transform `Ω`.
-/

namespace Erdos704R3H2

open Filter MeasureTheory Set Real Complex
open scoped Topology BigOperators ComplexConjugate ENNReal

/- ### Section 1: Periodization on `UnitAddTorus` -/

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

section TorusHelpers

variable {d : ℕ}

/-- Lift a continuous function `g : (Fin d → ℝ) → ℂ` supported inside `∏ i, Ioo (a i) (a i + 1)`
to a continuous function on `UnitAddTorus (Fin d)`. -/
noncomputable def periodizeFun (a : Fin d → ℝ) (g : (Fin d → ℝ) → ℂ)
    (t : UnitAddTorus (Fin d)) : ℂ :=
  g (fun i => (AddCircle.equivIoc (1 : ℝ) (a i) (t i)).1)

private lemma equivIoc_coe_eq_sub_int (a x : ℝ) :
    ∃ m : ℤ, (AddCircle.equivIoc (1 : ℝ) a (x : UnitAddCircle)).1 = x - (m : ℝ) := by
  have hq : (((AddCircle.equivIoc (1 : ℝ) a (x : UnitAddCircle)).1 : ℝ) : UnitAddCircle) =
      (x : UnitAddCircle) :=
    AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := a)
  rw [QuotientAddGroup.eq] at hq
  rw [AddSubgroup.mem_zmultiples_iff] at hq
  obtain ⟨m, hm⟩ := hq
  refine ⟨m, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hm
  linarith

private lemma periodizeFun_coe_eq_sum (a : Fin d → ℝ) (g : (Fin d → ℝ) → ℂ)
    (hsupp : ∀ x : Fin d → ℝ, (∃ i, x i ≤ a i ∨ a i + 1 ≤ x i) → g x = 0)
    (x : Fin d → ℝ) (M : ℤ)
    (hM : ∀ i, |x i| + |a i| + 2 ≤ (M : ℝ)) :
    periodizeFun a g (fun i => (x i : UnitAddCircle)) =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-M) M),
        g (fun i => x i - (m i : ℝ)) := by
  classical
  choose m₀ hm₀ using fun i => equivIoc_coe_eq_sub_int (a i) (x i)
  have hm₀_mem : m₀ ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-M) M) := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hy := (AddCircle.equivIoc (1 : ℝ) (a i) (x i : UnitAddCircle)).2
    rw [hm₀ i] at hy
    have h1 : a i < x i - (m₀ i : ℝ) := hy.1
    have h2 : x i - (m₀ i : ℝ) ≤ a i + 1 := hy.2
    have h3 : |(m₀ i : ℝ)| ≤ |x i| + |a i| + 1 := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (x i), le_abs_self (a i)]
      · linarith [le_abs_self (x i), neg_abs_le (a i)]
    have h4 : |(m₀ i : ℝ)| ≤ (M : ℝ) := by linarith [hM i]
    rw [abs_le] at h4
    exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
  rw [Finset.sum_eq_single m₀]
  · simp only [periodizeFun, hm₀]
  · intro m _ hne
    apply hsupp
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨i, ?_⟩
    have hy := (AddCircle.equivIoc (1 : ℝ) (a i) (x i : UnitAddCircle)).2
    rw [hm₀ i] at hy
    have hdiff : m i ≤ m₀ i - 1 ∨ m₀ i + 1 ≤ m i := by omega
    rcases hdiff with hle | hge
    · right
      have : (m i : ℝ) ≤ (m₀ i : ℝ) - 1 := by exact_mod_cast hle
      linarith [hy.1]
    · left
      have : (m₀ i : ℝ) + 1 ≤ (m i : ℝ) := by exact_mod_cast hge
      linarith [hy.2]
  · intro hnot; exact absurd hm₀_mem hnot

private lemma continuous_periodizeFun (a : Fin d → ℝ) (g : (Fin d → ℝ) → ℂ)
    (hg : Continuous g)
    (hsupp : ∀ x : Fin d → ℝ, (∃ i, x i ≤ a i ∨ a i + 1 ≤ x i) → g x = 0) :
    Continuous (periodizeFun a g) := by
  have hq : Topology.IsQuotientMap (fun x : Fin d → ℝ => (fun i => (x i : UnitAddCircle))) := by
    refine IsOpenMap.isQuotientMap ?_ ?_ ?_
    · have ho : ∀ i : Fin d, IsOpenMap (fun t : ℝ => (t : UnitAddCircle)) :=
        fun _ => QuotientAddGroup.isOpenMap_coe
      exact IsOpenMap.piMap ho (Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
    · exact continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_apply i)
    · intro t
      choose x hx using fun i => QuotientAddGroup.mk_surjective (t i)
      exact ⟨x, funext hx⟩
  rw [hq.continuous_iff]
  rw [continuous_iff_continuousAt]
  intro x₀
  let B : ℝ := (∑ i : Fin d, (|x₀ i| + |a i|)) + 4
  let M : ℤ := ⌈B⌉
  have hM_ge : B ≤ (M : ℝ) := Int.le_ceil B
  let U : Set (Fin d → ℝ) := {x | ∀ i, |x i - x₀ i| < 1}
  have hU_open : IsOpen U := by
    have : U = ⋂ i : Fin d, {x : Fin d → ℝ | |x i - x₀ i| < 1} := by ext x; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    exact isOpen_lt (continuous_abs.comp ((continuous_apply i).sub continuous_const)) continuous_const
  have hx₀_U : x₀ ∈ U := by intro i; simp
  let F : (Fin d → ℝ) → ℂ := fun x =>
    ∑ m ∈ Fintype.piFinset (fun _ : Fin d => Finset.Icc (-M) M),
      g (fun i => x i - (m i : ℝ))
  have hF_cont : Continuous F := by
    refine continuous_finsetSum _ fun m _ => hg.comp ?_
    exact continuous_pi fun i => (continuous_apply i).sub continuous_const
  have hEq : (fun x : Fin d → ℝ => periodizeFun a g (fun i => (x i : UnitAddCircle))) =ᶠ[𝓝 x₀] F := by
    filter_upwards [hU_open.mem_nhds hx₀_U] with x hx
    refine periodizeFun_coe_eq_sum a g hsupp x M fun i => ?_
    have hxi : |x i| ≤ |x₀ i| + 1 := by
      have := abs_sub_abs_le_abs_sub (x i) (x₀ i)
      linarith [hx i]
    have hle_sum : |x₀ i| + |a i| ≤ ∑ j : Fin d, (|x₀ j| + |a j|) :=
      Finset.single_le_sum (f := fun j => |x₀ j| + |a j|) (fun j _ => by positivity) (Finset.mem_univ i)
    linarith
  exact hF_cont.continuousAt.congr hEq.symm

noncomputable def periodize (a : Fin d → ℝ) (g : (Fin d → ℝ) → ℂ)
    (hg : Continuous g)
    (hsupp : ∀ x : Fin d → ℝ, (∃ i, x i ≤ a i ∨ a i + 1 ≤ x i) → g x = 0) :
    C(UnitAddTorus (Fin d), ℂ) :=
  ⟨periodizeFun a g, continuous_periodizeFun a g hg hsupp⟩

private lemma periodize_apply_of_mem_Ioc (a : Fin d → ℝ) (g : (Fin d → ℝ) → ℂ)
    (hg : Continuous g)
    (hsupp : ∀ x : Fin d → ℝ, (∃ i, x i ≤ a i ∨ a i + 1 ≤ x i) → g x = 0)
    (x : Fin d → ℝ) (hx : ∀ i, x i ∈ Ioc (a i) (a i + 1)) :
    periodize a g hg hsupp (fun i => (x i : UnitAddCircle)) = g x := by
  change g (fun i => (AddCircle.equivIoc (1 : ℝ) (a i) (x i : UnitAddCircle)).1) = g x
  congr 1
  ext i
  exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (hx i))

private lemma mFourier_coe_eq_exp (k : Fin d → ℤ) (x : Fin d → ℝ) :
    UnitAddTorus.mFourier k (fun i => (x i : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * (∑ i : Fin d, (k i : ℂ) * (x i : ℂ))) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one,
    div_one, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  ring

private lemma mFourierCoeff_periodize (a : Fin d → ℝ) (g : (Fin d → ℝ) → ℂ)
    (hg : Continuous g)
    (hsupp : ∀ x : Fin d → ℝ, (∃ i, x i ≤ a i ∨ a i + 1 ≤ x i) → g x = 0)
    (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (periodize a g hg hsupp) k =
      ∫ x : Fin d → ℝ,
        Complex.exp (-2 * Real.pi * Complex.I * (∑ i : Fin d, (k i : ℂ) * (x i : ℂ))) * g x := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ k a]
  let B : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Ioc (a i) (a i + 1)}
  have h1 : (∫ x in B, UnitAddTorus.mFourier (-k) (fun i => (x i : UnitAddCircle)) •
      periodize a g hg hsupp (fun i => (x i : UnitAddCircle))) =
      ∫ x in B, Complex.exp (-2 * Real.pi * Complex.I * (∑ i : Fin d, (k i : ℂ) * (x i : ℂ))) * g x := by
    refine setIntegral_congr_fun (MeasurableSet.univ_pi' fun i => measurableSet_Ioc) fun x hx => ?_
    rw [smul_eq_mul, periodize_apply_of_mem_Ioc a g hg hsupp x hx, mFourier_coe_eq_exp]
    congr 2
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    ring
  rw [h1]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  have hnot : ∃ i, x i ≤ a i ∨ a i + 1 ≤ x i := by
    simp only [B, mem_ofPred_eq, mem_Ioc, not_forall, not_and_or, not_lt, not_le] at hx
    obtain ⟨i, hi | hi⟩ := hx
    · exact ⟨i, Or.inl hi⟩
    · exact ⟨i, Or.inr hi.le⟩
  rw [hsupp x hnot, mul_zero]

private lemma integral_norm_sq_periodize (a : Fin d → ℝ) (g : (Fin d → ℝ) → ℂ)
    (hg : Continuous g)
    (hsupp : ∀ x : Fin d → ℝ, (∃ i, x i ≤ a i ∨ a i + 1 ≤ x i) → g x = 0) :
    ∫ t : UnitAddTorus (Fin d), ‖periodize a g hg hsupp t‖ ^ 2 =
      ∫ x : Fin d → ℝ, ‖g x‖ ^ 2 := by
  rw [UnitAddTorus.integral_preimage _ a]
  let B : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Ioc (a i) (a i + 1)}
  have h1 : (∫ x in B, ‖periodize a g hg hsupp (fun i => (x i : UnitAddCircle))‖ ^ 2) =
      ∫ x in B, ‖g x‖ ^ 2 := by
    refine setIntegral_congr_fun (MeasurableSet.univ_pi' fun i => measurableSet_Ioc) fun x hx => ?_
    rw [periodize_apply_of_mem_Ioc a g hg hsupp x hx]
  rw [h1]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  have hnot : ∃ i, x i ≤ a i ∨ a i + 1 ≤ x i := by
    simp only [B, mem_ofPred_eq, mem_Ioc, not_forall, not_and_or, not_lt, not_le] at hx
    obtain ⟨i, hi | hi⟩ := hx
    · exact ⟨i, Or.inl hi⟩
    · exact ⟨i, Or.inr hi.le⟩
  rw [hsupp x hnot, norm_zero, zero_pow (by decide : 2 ≠ 0)]

private lemma mFourier_add_right (k : Fin d → ℤ) (t u : UnitAddTorus (Fin d)) :
    UnitAddTorus.mFourier k (t + u) = UnitAddTorus.mFourier k t * UnitAddTorus.mFourier k u := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add]
  simp

private lemma mFourierCoeff_translate (G : C(UnitAddTorus (Fin d), ℂ)) (u : UnitAddTorus (Fin d))
    (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (fun t => G (t + u)) k =
      UnitAddTorus.mFourier k u * UnitAddTorus.mFourierCoeff G k := by
  unfold UnitAddTorus.mFourierCoeff
  have htrans := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus (Fin d))))
    (fun t => UnitAddTorus.mFourier (-k) t • G t) u
  rw [← htrans, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul, mFourier_add_right]
  have hinv : UnitAddTorus.mFourier k u * UnitAddTorus.mFourier (-k) u = 1 := by
    rw [← UnitAddTorus.mFourier_add, add_neg_cancel, UnitAddTorus.mFourier_zero]
    rfl
  calc
    UnitAddTorus.mFourier (-k) t * G (t + u)
        = (UnitAddTorus.mFourier k u * UnitAddTorus.mFourier (-k) u) *
            (UnitAddTorus.mFourier (-k) t * G (t + u)) := by rw [hinv, one_mul]
    _ = UnitAddTorus.mFourier k u *
          (UnitAddTorus.mFourier (-k) t * UnitAddTorus.mFourier (-k) u * G (t + u)) := by ring

end TorusHelpers

/- ### Section 2: 1D smooth bump `ψ` and 1D Fourier decay -/

section Bump1D

private lemma exists_smooth_bump (r : ℝ) (hr : 0 < r) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ t, 0 ≤ ψ t) ∧ (∫ t : ℝ, ψ t) = 1 ∧
      (∀ t, r / 2 ≤ |t| → ∀ m : ℕ, iteratedDeriv m ψ t = 0) := by
  let b : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 3, by positivity, by linarith⟩
  have hb_cont : Continuous b := b.continuous
  have hb_supp : HasCompactSupport b := b.hasCompactSupport
  have hb_int : Integrable b := hb_cont.integrable_of_hasCompactSupport hb_supp
  have hb_pos : 0 < ∫ t : ℝ, b t := by
    refine (integral_pos_iff_support_of_nonneg b.nonneg' hb_int).mpr ?_
    rw [b.support_eq]
    exact Metric.measure_ball_pos volume 0 b.rOut_pos
  let I : ℝ := ∫ t : ℝ, b t
  let ψ : ℝ → ℝ := fun t => b t / I
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · exact (b.contDiff (n := (⊤ : ℕ∞))).div_const I
  · intro t; exact div_nonneg (b.nonneg' t) hb_pos.le
  · simp only [ψ, I, integral_div, div_self hb_pos.ne']
  · intro t ht m
    have hzero : ψ =ᶠ[𝓝 t] 0 := by
      have hopen : IsOpen {s : ℝ | r / 3 < |s|} :=
        isOpen_lt continuous_const continuous_abs
      have ht_mem : t ∈ {s : ℝ | r / 3 < |s|} := by
        simp only [mem_ofPred_eq]; linarith
      filter_upwards [hopen.mem_nhds ht_mem] with s hs
      have hnot : s ∉ Function.support b := by
        rw [b.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
        exact not_lt.mpr (le_of_lt hs)
      simp only [ψ, Function.mem_support, ne_eq, not_not] at hnot ⊢
      simp [hnot]
    rw [hzero.iteratedDeriv_eq m]
    simp

private lemma fourier_iteratedDeriv_step {ψ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsupp : ∀ t, R ≤ |t| → ∀ m : ℕ, iteratedDeriv m ψ t = 0)
    (ξ : ℝ) (m : ℕ) :
    (∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) *
        ((iteratedDeriv (m + 1) ψ t : ℝ) : ℂ)) =
      (2 * Real.pi * Complex.I * (ξ : ℂ)) *
        (∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) *
          ((iteratedDeriv m ψ t : ℝ) : ℂ)) := by
  let u : ℝ → ℂ := fun t => Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))
  let v : ℝ → ℂ := fun t => ((iteratedDeriv m ψ t : ℝ) : ℂ)
  let v' : ℝ → ℂ := fun t => ((iteratedDeriv (m + 1) ψ t : ℝ) : ℂ)
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (v' t) t := fun t => by
    have hd : HasDerivAt (iteratedDeriv m ψ) (iteratedDeriv (m + 1) ψ t) t := by
      rw [iteratedDeriv_succ]
      exact (hψ.differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).differentiableAt.hasDerivAt
    exact hd.ofReal_comp
  have hu_deriv : ∀ t : ℝ, HasDerivAt u ((-2 * Real.pi * Complex.I * (ξ : ℂ)) * u t) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => (-2 * Real.pi * Complex.I * (ξ : ℂ)) * (s : ℂ))
        (-2 * Real.pi * Complex.I * (ξ : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-2 * Real.pi * Complex.I * (ξ : ℂ))
    simpa [u, mul_comm] using h1.cexp
  have hcont_v' : Continuous v' :=
    Complex.continuous_ofReal.comp (hψ.continuous_iteratedDeriv (m + 1) (WithTop.coe_le_coe.mpr le_top))
  have hcont_u : Continuous u := by fun_prop
  have hIoc_eq : ∀ (f : ℝ → ℂ), (∀ t, R ≤ |t| → f t = 0) →
      (∫ t : ℝ, f t) = ∫ t in (-R)..R, f t := fun f hf => by
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    apply hf
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with hle | hgt
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have h1 : (∫ t : ℝ, u t * v' t) = ∫ t in (-R)..R, u t * v' t :=
    hIoc_eq _ fun t ht => by simp [v', hsupp t ht (m + 1)]
  have h2 : (∫ t : ℝ, u t * v t) = ∫ t in (-R)..R, u t * v t :=
    hIoc_eq _ fun t ht => by simp [v, hsupp t ht m]
  rw [h1, h2]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := u) (v := v) (u' := fun t => (-2 * Real.pi * Complex.I * (ξ : ℂ)) * u t) (v' := v')
    (a := -R) (b := R)
    (fun t _ => hu_deriv t) (fun t _ => hv_deriv t)
    ((continuous_const.mul hcont_u).intervalIntegrable _ _)
    (hcont_v'.intervalIntegrable _ _)
  have hvR : v R = 0 := by simp [v, hsupp R (by rw [abs_of_pos hR]) m]
  have hvnR : v (-R) = 0 := by simp [v, hsupp (-R) (by rw [abs_neg, abs_of_pos hR]) m]
  rw [hvR, hvnR, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
  rw [hibp]
  have hmul : (∫ t in (-R)..R, ((-2 * Real.pi * Complex.I * (ξ : ℂ)) * u t) * v t) =
      (-2 * Real.pi * Complex.I * (ξ : ℂ)) * ∫ t in (-R)..R, u t * v t := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext t; ring
  rw [hmul]
  ring

private lemma fourier_iteratedDeriv {ψ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsupp : ∀ t, R ≤ |t| → ∀ m : ℕ, iteratedDeriv m ψ t = 0)
    (ξ : ℝ) (m : ℕ) :
    (∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) *
        ((iteratedDeriv m ψ t : ℝ) : ℂ)) =
      (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ m *
        (∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) * ((ψ t : ℝ) : ℂ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [fourier_iteratedDeriv_step hR hψ hsupp ξ m, ih, pow_succ']
    ring

private lemma fourier_1d_decay {ψ : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_nn : ∀ t, 0 ≤ ψ t) (hψ_int : ∫ t : ℝ, ψ t = 1)
    (hsupp : ∀ t, R ≤ |t| → ∀ m : ℕ, iteratedDeriv m ψ t = 0)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ,
      ‖∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) * ((ψ t : ℝ) : ℂ)‖ ≤
        C / (1 + |ξ|) ^ m := by
  have h_int_m : Integrable (fun t : ℝ => ‖iteratedDeriv m ψ t‖) := by
    have hcont : Continuous (fun t : ℝ => ‖iteratedDeriv m ψ t‖) :=
      continuous_norm.comp (hψ.continuous_iteratedDeriv m (WithTop.coe_le_coe.mpr le_top))
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
    intro t ht
    simp only [Function.mem_support, ne_eq] at ht
    by_contra hnot
    simp only [mem_Icc, not_and_or, not_le] at hnot
    have habs : R ≤ |t| := by
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact ht (by simp [hsupp t habs m])
  let M : ℝ := ∫ t : ℝ, ‖iteratedDeriv m ψ t‖
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine ⟨max ((2 : ℝ) ^ m) M, le_trans (by positivity) (le_max_left _ _), fun ξ => ?_⟩
  have hden_pos : 0 < (1 + |ξ|) ^ m := by positivity
  rw [le_div_iff₀ hden_pos]
  have hnorm_exp : ∀ t : ℝ, ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ))‖ = 1 := fun t => by
    have : -2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ) = (((-2 * Real.pi * ξ * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  by_cases hξ : |ξ| ≤ 1
  · have hbound0 : ‖∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) *
        ((ψ t : ℝ) : ℂ)‖ ≤ 1 := by
      calc
        ‖∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) * ((ψ t : ℝ) : ℂ)‖
            ≤ ∫ t : ℝ, ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) *
                ((ψ t : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
        _ = ∫ t : ℝ, ψ t := by
            refine integral_congr_ae (Eventually.of_forall fun t => ?_)
            dsimp only
            rw [norm_mul, hnorm_exp, one_mul, Complex.norm_real, Real.norm_of_nonneg (hψ_nn t)]
        _ = 1 := hψ_int
    have hpow : (1 + |ξ|) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
    calc
      ‖∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) * ((ψ t : ℝ) : ℂ)‖ *
          (1 + |ξ|) ^ m
          ≤ 1 * (2 : ℝ) ^ m := mul_le_mul hbound0 hpow (by positivity) zero_le_one
      _ = (2 : ℝ) ^ m := one_mul _
      _ ≤ max ((2 : ℝ) ^ m) M := le_max_left _ _
  · push Not at hξ
    have hpow_le : (1 + |ξ|) ^ m ≤ |2 * Real.pi * ξ| ^ m := by
      refine pow_le_pow_left₀ (by positivity) ?_ m
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    have hnorm_fac : ‖(2 * Real.pi * Complex.I * (ξ : ℂ)) ^ m‖ = |2 * Real.pi * ξ| ^ m := by
      rw [norm_pow]
      congr 1
      have : (2 * Real.pi * Complex.I * (ξ : ℂ)) = ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hboundm : |2 * Real.pi * ξ| ^ m *
        ‖∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) * ((ψ t : ℝ) : ℂ)‖ ≤ M := by
      rw [← hnorm_fac, ← norm_mul, ← fourier_iteratedDeriv hR hψ hsupp ξ m]
      calc
        ‖∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) *
            ((iteratedDeriv m ψ t : ℝ) : ℂ)‖
            ≤ ∫ t : ℝ, ‖Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) *
                ((iteratedDeriv m ψ t : ℝ) : ℂ)‖ := norm_integral_le_integral_norm _
        _ = M := by
            refine integral_congr_ae (Eventually.of_forall fun t => ?_)
            dsimp only
            rw [norm_mul, hnorm_exp, one_mul, Complex.norm_real]
    calc
      ‖∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) * ((ψ t : ℝ) : ℂ)‖ *
          (1 + |ξ|) ^ m
          ≤ ‖∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) * ((ψ t : ℝ) : ℂ)‖ *
              |2 * Real.pi * ξ| ^ m := mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
      _ = |2 * Real.pi * ξ| ^ m *
            ‖∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (t : ℂ)) * ((ψ t : ℝ) : ℂ)‖ :=
            mul_comm _ _
      _ ≤ M := hboundm
      _ ≤ max ((2 : ℝ) ^ m) M := le_max_right _ _

end Bump1D

/- ### Section 3: Summability helper on `Fin d → ℤ` -/

section SummablePi

private lemma summable_inv_one_add_sq (L : ℝ) (hL : 0 < L) :
    Summable (fun n : ℤ => (1 : ℝ) / (1 + |(n : ℝ) / L|) ^ 2) := by
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
    simp
  have hnat1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2 + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (show Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 1 / (n : ℝ) ^ 2) by
        refine hnat.congr_atTop ?_
        filter_upwards [eventually_ne_atTop 0] with n hn
        simp [hn])
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hint : Summable (fun n : ℤ => (1 : ℝ) / ((n : ℝ) ^ 2 + 1)) := by
    let e : ℕ ≃ ℤ :=
      { toFun := fun n => if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)
        invFun := fun
          | Int.ofNat k => 2 * k
          | Int.negSucc k => 2 * k + 1
        left_inv := fun n => by
          dsimp only
          split_ifs with h <;> dsimp only <;> omega
        right_inv := fun z => by
          cases z with
          | ofNat k => simp
          | negSucc k => simp; omega }
    rw [← e.summable_iff]
    refine Summable.of_nonneg_of_le (fun m => by dsimp only [Function.comp_apply]; positivity)
      (fun m => ?_) (hnat1.mul_left 4)
    simp only [Function.comp_apply]
    have hbd : (m : ℝ) ^ 2 + 1 ≤ 4 * (((e m : ℤ) : ℝ) ^ 2 + 1) := by
      dsimp only [e, Equiv.coe_fn_mk]
      split_ifs with hm
      · have hmk : m = 2 * (m / 2) := by omega
        have hmkR : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hmk
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
        nlinarith
      · have hmk : m = 2 * (m / 2) + 1 := by omega
        have hmkR : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hmk
        simp only [Int.cast_negSucc]
        push_cast
        nlinarith
    calc
      (1 : ℝ) / (((e m : ℤ) : ℝ) ^ 2 + 1)
          = 4 / (4 * (((e m : ℤ) : ℝ) ^ 2 + 1)) := by field_simp
      _ ≤ 4 / ((m : ℝ) ^ 2 + 1) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hbd
      _ = 4 * (1 / ((m : ℝ) ^ 2 + 1)) := by ring
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (hint.mul_left (max 1 (L ^ 2)))
  have h1 : (n : ℝ) ^ 2 / L ^ 2 + 1 ≤ (1 + |(n : ℝ) / L|) ^ 2 := by
    have hdiv : ((n : ℝ) / L) ^ 2 = (n : ℝ) ^ 2 / L ^ 2 := div_pow _ _ _
    have hsq : |(n : ℝ) / L| ^ 2 = (n : ℝ) ^ 2 / L ^ 2 := by rw [sq_abs, hdiv]
    nlinarith [abs_nonneg ((n : ℝ) / L)]
  have h2 : ((n : ℝ) ^ 2 + 1) / max 1 (L ^ 2) ≤ (1 + |(n : ℝ) / L|) ^ 2 := by
    have hmax_pos : 0 < max 1 (L ^ 2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [div_le_iff₀ hmax_pos]
    have hL2 : L ^ 2 ≤ max 1 (L ^ 2) := le_max_right _ _
    have h1m : 1 ≤ max 1 (L ^ 2) := le_max_left _ _
    have h3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / L ^ 2 * max 1 (L ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < L ^ 2)]
      exact mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)
    nlinarith
  have hmax_pos : 0 < max 1 (L ^ 2) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  calc
    (1 : ℝ) / (1 + |(n : ℝ) / L|) ^ 2
        ≤ 1 / (((n : ℝ) ^ 2 + 1) / max 1 (L ^ 2)) :=
          one_div_le_one_div_of_le (by positivity) h2
    _ = max 1 (L ^ 2) * (1 / ((n : ℝ) ^ 2 + 1)) := by field_simp

private lemma summable_pi_prod_nonneg (d : ℕ) (f : ℤ → ℝ) (hf_nn : ∀ n, 0 ≤ f n)
    (hf_sum : Summable f) :
    Summable (fun k : Fin d → ℤ => ∏ m : Fin d, f (k m)) := by
  induction d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact (hasSum_fintype _).summable
  | succ d ih =>
    have hprod : Summable (fun p : ℤ × (Fin d → ℤ) => f p.1 * ∏ m : Fin d, f (p.2 m)) := by
      rw [summable_prod_of_nonneg (fun p : ℤ × (Fin d → ℤ) =>
        mul_nonneg (hf_nn p.1) (Finset.prod_nonneg fun m _ => hf_nn (p.2 m)))]
      refine ⟨fun a => ih.mul_left (f a), ?_⟩
      simp_rw [tsum_mul_left]
      exact hf_sum.mul_right _
    let e : (Fin (d + 1) → ℤ) ≃ (ℤ × (Fin d → ℤ)) :=
      { toFun := fun k => (k 0, Fin.tail k)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun k => Fin.cons_self_tail k
        right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (by simp) }
    have hcomp := e.summable_iff.mpr hprod
    refine hcomp.congr fun k => ?_
    rw [Fin.prod_univ_succ]
    rfl

end SummablePi

/- ### Section 4: Householder reflection and orthogonal invariance on `annulus` -/

section Annulus

/-- The spherical shell `{u ∈ ℝ^d | 1 - ε ≤ ‖u‖₂ ≤ 1 + ε}`. -/
def annulus (d : ℕ) (ε : ℝ) : Set (Fin d → ℝ) :=
  {u | 1 - ε ≤ ‖WithLp.toLp 2 u‖ ∧ ‖WithLp.toLp 2 u‖ ≤ 1 + ε}

private lemma measurableSet_annulus (d : ℕ) (ε : ℝ) : MeasurableSet (annulus d ε) := by
  have hcont : Continuous (fun u : Fin d → ℝ => ‖WithLp.toLp 2 u‖) :=
    continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ))
  exact (isClosed_le continuous_const hcont).measurableSet.inter
    (isClosed_le hcont continuous_const).measurableSet

/-- Explicit Householder linear isometry mapping `ξ` to `‖ξ‖ • e₀` (for `d ≥ 1`). -/
private lemma exists_linearIsometry_to_e0 {d : ℕ} (hd : 0 < d) (ξ : EuclideanSpace ℝ (Fin d)) :
    ∃ T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ x, inner ℝ (T x) ξ = ‖ξ‖ * x ⟨0, hd⟩ := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_inner : ∀ x : EuclideanSpace ℝ (Fin d), inner ℝ x e₀ = x ⟨0, hd⟩ := fun x => by
    simp [e₀, EuclideanSpace.inner_single_right]
  by_cases hξ : ξ = 0
  · refine ⟨LinearIsometryEquiv.refl ℝ _, fun x => ?_⟩
    simp [hξ]
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let u : EuclideanSpace ℝ (Fin d) := ‖ξ‖⁻¹ • ξ
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ_pos.le), inv_mul_cancel₀ hξ_pos.ne']
  by_cases hue : u = e₀
  · refine ⟨LinearIsometryEquiv.refl ℝ _, fun x => ?_⟩
    have hξe : ξ = ‖ξ‖ • e₀ := by
      rw [← hue, smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
    simp only [LinearIsometryEquiv.coe_refl, id_eq]
    conv_lhs => rw [hξe]
    rw [inner_smul_right, he₀_inner]
  let v : EuclideanSpace ℝ (Fin d) := u - e₀
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hue
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  let Hlin : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x => x - ((2 * inner ℝ v x) / ‖v‖ ^ 2) • v
      map_add' := fun x y => by
        rw [inner_add_right]; module
      map_smul' := fun c x => by
        rw [inner_smul_right]; simp only [RingHom.id_apply]; module }
  have hH_norm : ∀ x, ‖Hlin x‖ = ‖x‖ := fun x => by
    have hsq : ‖Hlin x‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [Hlin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, real_inner_comm x v]
      field_simp [hv_sq_pos.ne']
      ring
    nlinarith [norm_nonneg (Hlin x), norm_nonneg x]
  have hH_inv : ∀ x, Hlin (Hlin x) = x := fun x => by
    simp only [Hlin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hcoeff : 2 * (inner ℝ v x - 2 * inner ℝ v x / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 =
        -(2 * inner ℝ v x / ‖v‖ ^ 2) := by
      field_simp [hv_sq_pos.ne']; ring
    rw [hcoeff]
    module
  let T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap Hlin Hlin (LinearMap.ext hH_inv) (LinearMap.ext hH_inv)
      norm_map' := hH_norm }
  have hTu : T u = e₀ := by
    change u - ((2 * inner ℝ v u) / ‖v‖ ^ 2) • v = e₀
    have hv_sq : ‖v‖ ^ 2 = 2 * inner ℝ v u := by
      have h1 : ‖v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u e₀ + ‖e₀‖ ^ 2 := norm_sub_sq_real u e₀
      have h2 : inner ℝ v u = ‖u‖ ^ 2 - inner ℝ e₀ u := by
        simp [v, inner_sub_left]
      rw [hu_norm, he₀_norm, one_pow, real_inner_comm e₀ u] at h1
      rw [hu_norm, one_pow] at h2
      linarith
    rw [← hv_sq, div_self hv_sq_pos.ne', one_smul]
    exact sub_sub_cancel u e₀
  refine ⟨T, fun x => ?_⟩
  have hTξ : T ξ = ‖ξ‖ • e₀ := by
    have hξu : ξ = ‖ξ‖ • u := by rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
    conv_lhs => rw [hξu]
    rw [map_smul, hTu]
  calc
    inner ℝ (T x) ξ = inner ℝ (T (T x)) (T ξ) := (T.inner_map_map (T x) ξ).symm
    _ = inner ℝ x (‖ξ‖ • e₀) := by rw [hTξ]; congr 1; exact hH_inv x
    _ = ‖ξ‖ * x ⟨0, hd⟩ := by rw [inner_smul_right, he₀_inner]

private lemma integral_annulus_cos_eq {d : ℕ} (hd : 0 < d) (ε : ℝ) (ξ : Fin d → ℝ) :
    (∫ u in annulus d ε, Real.cos (2 * Real.pi * ∑ m : Fin d, ξ m * u m)) =
      ∫ u in annulus d ε, Real.cos (2 * Real.pi * ‖WithLp.toLp 2 ξ‖ * u ⟨0, hd⟩) := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | 1 - ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1 + ε}
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hmp_toLp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hmp_from : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) := hmp_toLp.symm
  have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)) ⁻¹' S = annulus d ε := rfl
  have hLHS : (∫ u in annulus d ε, Real.cos (2 * Real.pi * ∑ m : Fin d, ξ m * u m)) =
      ∫ x in S, Real.cos (2 * Real.pi * inner ℝ x (WithLp.toLp 2 ξ)) := by
    rw [← hpre, ← hmp_from.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
    refine setIntegral_congr_fun (measurableSet_annulus d ε) fun u _ => ?_
    congr 2
  have hRHS : (∫ u in annulus d ε, Real.cos (2 * Real.pi * ‖WithLp.toLp 2 ξ‖ * u ⟨0, hd⟩)) =
      ∫ x in S, Real.cos (2 * Real.pi * ‖WithLp.toLp 2 ξ‖ * x ⟨0, hd⟩) := by
    rw [← hpre, ← hmp_from.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
    refine setIntegral_congr_fun (measurableSet_annulus d ε) fun u _ => ?_
    simp
  rw [hLHS, hRHS]
  obtain ⟨T, hT⟩ := exists_linearIsometry_to_e0 hd (WithLp.toLp 2 ξ)
  have hT_pre : T ⁻¹' S = S := by
    ext x; simp [S, T.norm_map]
  have hmpT : MeasurePreserving T := T.measurePreserving
  have hT_int : (∫ x in T ⁻¹' S, Real.cos (2 * Real.pi * inner ℝ (T x) (WithLp.toLp 2 ξ))) =
      ∫ x in S, Real.cos (2 * Real.pi * inner ℝ x (WithLp.toLp 2 ξ)) :=
    hmpT.setIntegral_preimage_emb T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun x => Real.cos (2 * Real.pi * inner ℝ x (WithLp.toLp 2 ξ))) S
  rw [← hT_int, hT_pre]
  refine setIntegral_congr_fun hS_meas fun x _ => ?_
  rw [hT x]
  congr 1; ring

/- ### Section 5: Fubini slice of `annulus` and limit `ε → 0⁺` -/

private lemma integral_annulus_coord0 {d' : ℕ} (hd' : 0 < d') {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (h : ℝ → ℝ) (hh : Continuous h) :
    (∫ u in annulus (d' + 1) ε, h (u 0)) =
      (√Real.pi ^ d' / Real.Gamma ((d' : ℝ) / 2 + 1)) *
        ∫ t : ℝ, h t *
          ((max 0 ((1 + ε) ^ 2 - t ^ 2)) ^ ((d' : ℝ) / 2) -
            (max 0 ((1 - ε) ^ 2 - t ^ 2)) ^ ((d' : ℝ) / 2)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) => ℝ) (0 : Fin (d' + 1))
  have hmpe : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d' + 1) => ℝ) 0
  let A : Set (ℝ × (Fin d' → ℝ)) :=
    {p | (1 - ε) ^ 2 ≤ p.1 ^ 2 + ‖WithLp.toLp 2 p.2‖ ^ 2 ∧
      p.1 ^ 2 + ‖WithLp.toLp 2 p.2‖ ^ 2 ≤ (1 + ε) ^ 2}
  have he_pre : e ⁻¹' A = annulus (d' + 1) ε := by
    ext u
    have hnorm_sq : ‖WithLp.toLp 2 u‖ ^ 2 = (u 0) ^ 2 + ‖WithLp.toLp 2 (Fin.tail u)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [Real.norm_eq_abs, sq_abs, Fin.tail]
    have h1 : 1 - ε ≤ ‖WithLp.toLp 2 u‖ ↔ (1 - ε) ^ 2 ≤ ‖WithLp.toLp 2 u‖ ^ 2 := by
      constructor
      · intro h; exact pow_le_pow_left₀ (by linarith) h 2
      · intro h; nlinarith [norm_nonneg (WithLp.toLp 2 u)]
    have h2 : ‖WithLp.toLp 2 u‖ ≤ 1 + ε ↔ ‖WithLp.toLp 2 u‖ ^ 2 ≤ (1 + ε) ^ 2 := by
      constructor
      · intro h; exact pow_le_pow_left₀ (norm_nonneg _) h 2
      · intro h; nlinarith [norm_nonneg (WithLp.toLp 2 u)]
    change (1 - ε) ^ 2 ≤ (u 0) ^ 2 + ‖WithLp.toLp 2 (Fin.tail u)‖ ^ 2 ∧
        (u 0) ^ 2 + ‖WithLp.toLp 2 (Fin.tail u)‖ ^ 2 ≤ (1 + ε) ^ 2 ↔
        1 - ε ≤ ‖WithLp.toLp 2 u‖ ∧ ‖WithLp.toLp 2 u‖ ≤ 1 + ε
    rw [← hnorm_sq, h1, h2]
  have hstep1 : (∫ u in annulus (d' + 1) ε, h (u 0)) =
      ∫ p : ℝ × (Fin d' → ℝ), A.indicator (fun p => h p.1) p ∂(volume.prod volume) := by
    rw [← integral_indicator (measurableSet_annulus (d' + 1) ε), ← he_pre]
    have hcomp := hmpe.integral_comp' (g := A.indicator (fun p : ℝ × (Fin d' → ℝ) => h p.1))
    rw [← hcomp]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp [Set.indicator, e]
  rw [hstep1]
  have hcont_toLp : Continuous (fun y : Fin d' → ℝ => WithLp.toLp 2 y) :=
    PiLp.continuous_toLp 2 (fun _ : Fin d' => ℝ)
  have hA_meas : MeasurableSet A := by
    have hc : Continuous (fun p : ℝ × (Fin d' → ℝ) => p.1 ^ 2 + ‖WithLp.toLp 2 p.2‖ ^ 2) :=
      (continuous_fst.pow 2).add ((continuous_norm.comp (hcont_toLp.comp continuous_snd)).pow 2)
    exact (isClosed_le continuous_const hc).measurableSet.inter
      (isClosed_le hc continuous_const).measurableSet
  have hA_comp : IsCompact A := by
    have hA_closed : IsClosed A := by
      have hc : Continuous (fun p : ℝ × (Fin d' → ℝ) => p.1 ^ 2 + ‖WithLp.toLp 2 p.2‖ ^ 2) :=
        (continuous_fst.pow 2).add ((continuous_norm.comp (hcont_toLp.comp continuous_snd)).pow 2)
      exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
    refine Metric.isCompact_of_isClosed_isBounded hA_closed ?_
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1 + ε, fun p hp => ?_⟩
    rw [Prod.norm_def, max_le_iff]
    constructor
    · rw [Real.norm_eq_abs]
      nlinarith [hp.2, sq_nonneg (‖WithLp.toLp 2 p.2‖), sq_abs p.1]
    · rw [pi_norm_le_iff_of_nonneg (by linarith)]
      intro i
      have hi : ‖p.2 i‖ ≤ ‖WithLp.toLp 2 p.2‖ := PiLp.norm_apply_le (WithLp.toLp 2 p.2) i
      nlinarith [hp.2, sq_nonneg p.1, norm_nonneg (WithLp.toLp 2 p.2)]
  have hint : Integrable (A.indicator (fun p : ℝ × (Fin d' → ℝ) => h p.1)) (volume.prod volume) := by
    refine IntegrableOn.integrable_indicator ?_ hA_meas
    exact (hh.comp continuous_fst).continuousOn.integrableOn_compact hA_comp
  rw [integral_prod _ hint]
  let C : ℝ := √Real.pi ^ d' / Real.Gamma ((d' : ℝ) / 2 + 1)
  have hC_nn : 0 ≤ C := by
    have hg : 0 < Real.Gamma ((d' : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    exact div_nonneg (by positivity) hg.le
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  let S_t : Set (Fin d' → ℝ) :=
    {y | (1 - ε) ^ 2 ≤ t ^ 2 + ‖WithLp.toLp 2 y‖ ^ 2 ∧
      t ^ 2 + ‖WithLp.toLp 2 y‖ ^ 2 ≤ (1 + ε) ^ 2}
  have hS_t_meas : MeasurableSet S_t := by
    have hc : Continuous (fun y : Fin d' → ℝ => t ^ 2 + ‖WithLp.toLp 2 y‖ ^ 2) :=
      continuous_const.add ((continuous_norm.comp hcont_toLp).pow 2)
    exact (isClosed_le continuous_const hc).measurableSet.inter
      (isClosed_le hc continuous_const).measurableSet
  have hind : (fun y : Fin d' → ℝ => A.indicator (fun p => h p.1) (t, y)) =
      S_t.indicator (fun _ => h t) := by
    ext y; simp [Set.indicator, A, S_t]
  dsimp only
  rw [hind, integral_indicator_const _ hS_t_meas, smul_eq_mul]
  have hvol_St : volume.real S_t =
      C * ((max 0 ((1 + ε) ^ 2 - t ^ 2)) ^ ((d' : ℝ) / 2) -
        (max 0 ((1 - ε) ^ 2 - t ^ 2)) ^ ((d' : ℝ) / 2)) := by
    have : Nonempty (Fin d') := Fin.pos_iff_nonempty.mp hd'
    let E_t : Set (EuclideanSpace ℝ (Fin d')) :=
      {y | (1 - ε) ^ 2 ≤ t ^ 2 + ‖y‖ ^ 2 ∧ t ^ 2 + ‖y‖ ^ 2 ≤ (1 + ε) ^ 2}
    have hE_meas : MeasurableSet E_t := by
      have hc : Continuous (fun y : EuclideanSpace ℝ (Fin d') => t ^ 2 + ‖y‖ ^ 2) :=
        continuous_const.add (continuous_norm.pow 2)
      exact (isClosed_le continuous_const hc).measurableSet.inter
        (isClosed_le hc continuous_const).measurableSet
    have hvol_eq : volume S_t = volume E_t := by
      have hmp := PiLp.volume_preserving_toLp (Fin d')
      have hpre' : (WithLp.toLp 2 : (Fin d' → ℝ) → EuclideanSpace ℝ (Fin d')) ⁻¹' E_t = S_t := rfl
      rw [← hpre', hmp.measure_preimage hE_meas.nullMeasurableSet]
    rw [measureReal_def, hvol_eq]
    have hball_vol : ∀ R : ℝ, 0 ≤ R →
        (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d')) R)).toReal = C * R ^ d' := fun R hR => by
      rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ← ENNReal.ofReal_pow hR,
        ← ENNReal.ofReal_mul (pow_nonneg hR d'), ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hR d') hC_nn)]
      ring
    have hball_open_vol : ∀ R : ℝ, 0 ≤ R →
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d')) R)).toReal = C * R ^ d' := fun R hR => by
      rw [← Measure.addHaar_closedBall_eq_addHaar_ball]
      exact hball_vol R hR
    have hrpow : ∀ x : ℝ, 0 ≤ x → (Real.sqrt x) ^ d' = x ^ ((d' : ℝ) / 2) := fun x hx => by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx]
      congr 1; ring
    by_cases hhi : (1 + ε) ^ 2 < t ^ 2
    · have hE_empty : E_t = ∅ := by
        ext y; simp only [E_t, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro _; linarith [sq_nonneg ‖y‖]
      rw [hE_empty, measure_empty, ENNReal.toReal_zero]
      rw [max_eq_left (by linarith : (1 + ε) ^ 2 - t ^ 2 ≤ 0),
        max_eq_left (by nlinarith : (1 - ε) ^ 2 - t ^ 2 ≤ 0), sub_self, mul_zero]
    · push Not at hhi
      let r₂ : ℝ := Real.sqrt ((1 + ε) ^ 2 - t ^ 2)
      have hr₂_nn : 0 ≤ r₂ := Real.sqrt_nonneg _
      have hr₂_sq : r₂ ^ 2 = (1 + ε) ^ 2 - t ^ 2 := Real.sq_sqrt (by linarith)
      by_cases hlo : (1 - ε) ^ 2 ≤ t ^ 2
      · have hE_ball : E_t = Metric.closedBall (0 : EuclideanSpace ℝ (Fin d')) r₂ := by
          ext y
          simp only [E_t, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
          constructor
          · intro ⟨_, h2⟩
            nlinarith [sq_nonneg ‖y‖, norm_nonneg y, hr₂_sq]
          · intro hle
            refine ⟨by nlinarith [sq_nonneg ‖y‖], ?_⟩
            have := pow_le_pow_left₀ (norm_nonneg y) hle 2
            linarith
        rw [hE_ball, hball_vol r₂ hr₂_nn, max_eq_right (by linarith : 0 ≤ (1 + ε) ^ 2 - t ^ 2),
          max_eq_left (by linarith : (1 - ε) ^ 2 - t ^ 2 ≤ 0),
          Real.zero_rpow (by positivity : ((d' : ℝ) / 2) ≠ 0), sub_zero,
          hrpow ((1 + ε) ^ 2 - t ^ 2) (by linarith)]
      · push Not at hlo
        let r₁ : ℝ := Real.sqrt ((1 - ε) ^ 2 - t ^ 2)
        have hr₁_nn : 0 ≤ r₁ := Real.sqrt_nonneg _
        have hr₁_sq : r₁ ^ 2 = (1 - ε) ^ 2 - t ^ 2 := Real.sq_sqrt (by linarith)
        have hr₁_lt : r₁ < r₂ := by
          apply Real.sqrt_lt_sqrt (by linarith)
          nlinarith
        have hE_diff : E_t = Metric.closedBall (0 : EuclideanSpace ℝ (Fin d')) r₂ \
            Metric.ball (0 : EuclideanSpace ℝ (Fin d')) r₁ := by
          ext y
          simp only [E_t, mem_ofPred_eq, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
            dist_zero_right, not_lt]
          constructor
          · intro ⟨h1, h2⟩
            exact ⟨by nlinarith [norm_nonneg y, hr₂_sq], by nlinarith [norm_nonneg y, hr₁_sq]⟩
          · intro ⟨h2, h1⟩
            have hp1 := pow_le_pow_left₀ hr₁_nn h1 2
            have hp2 := pow_le_pow_left₀ (norm_nonneg y) h2 2
            exact ⟨by linarith, by linarith⟩
        have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d')) r₁ ⊆
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin d')) r₂ :=
          Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr₁_lt.le)
        have hfin : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d')) r₁) ≠ ⊤ :=
          measure_ball_lt_top.ne
        have hfin2 : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d')) r₂) ≠ ⊤ :=
          measure_closedBall_lt_top.ne
        rw [hE_diff, measure_sdiff hsub Metric.isOpen_ball.nullMeasurableSet hfin,
          ENNReal.toReal_sub_of_le (measure_mono hsub) hfin2,
          hball_vol r₂ hr₂_nn, hball_open_vol r₁ hr₁_nn, ← mul_sub,
          max_eq_right (by linarith : 0 ≤ (1 + ε) ^ 2 - t ^ 2),
          max_eq_right (by linarith : 0 ≤ (1 - ε) ^ 2 - t ^ 2),
          hrpow ((1 + ε) ^ 2 - t ^ 2) (by linarith),
          hrpow ((1 - ε) ^ 2 - t ^ 2) (by linarith)]
  rw [hvol_St]
  ring

private lemma hasDerivAt_posPart_rpow {p : ℝ} (hp : 2 ≤ p) (t R : ℝ) :
    HasDerivAt (fun s : ℝ => (max 0 (s ^ 2 - t ^ 2)) ^ p)
      (2 * p * R * (max 0 (R ^ 2 - t ^ 2)) ^ (p - 1)) R := by
  have hp1 : 0 < p - 1 := by linarith
  rcases lt_trichotomy (t ^ 2) (R ^ 2) with hgt | heq | hlt
  · have hopen : IsOpen {s : ℝ | t ^ 2 < s ^ 2} := isOpen_lt continuous_const (continuous_pow 2)
    have hEq : (fun s : ℝ => (max 0 (s ^ 2 - t ^ 2)) ^ p) =ᶠ[𝓝 R]
        (fun s : ℝ => (s ^ 2 - t ^ 2) ^ p) := by
      filter_upwards [hopen.mem_nhds hgt] with s hs
      rw [max_eq_right (by linarith : 0 ≤ s ^ 2 - t ^ 2)]
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 - t ^ 2) (2 * R) R := by
      simpa using (hasDerivAt_pow 2 R).sub_const (t ^ 2)
    have hd : HasDerivAt (fun s : ℝ => (s ^ 2 - t ^ 2) ^ p)
        (2 * p * R * (R ^ 2 - t ^ 2) ^ (p - 1)) R := by
      refine (h1.rpow_const (Or.inl (by linarith : R ^ 2 - t ^ 2 ≠ 0))).congr_deriv ?_
      ring
    rw [max_eq_right (by linarith : 0 ≤ R ^ 2 - t ^ 2)]
    exact hd.congr_of_eventuallyEq hEq
  · rw [← heq, sub_self, max_self, Real.zero_rpow hp1.ne', mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h0 : (max 0 (R ^ 2 - t ^ 2)) ^ p = 0 := by
      rw [← heq, sub_self, max_self, Real.zero_rpow (by linarith)]
    simp only [h0, sub_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hball : ∀ᶠ h : ℝ in 𝓝 0, |h| < 1 ∧ (|h| * (2 * |R| + 1) ^ 2) ^ (p - 1) * (2 * |R| + 1) ^ 2 ≤ c := by
      have h1 : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), |h| < 1 := by
        have := Metric.ball_mem_nhds (0 : ℝ) zero_lt_one
        filter_upwards [this] with h hh
        simpa [Real.dist_eq] using hh
      have hcont : ContinuousAt (fun h : ℝ => (|h| * (2 * |R| + 1) ^ 2) ^ (p - 1) * (2 * |R| + 1) ^ 2) 0 := by
        refine (ContinuousAt.rpow_const ?_ (Or.inr hp1.le)).mul continuousAt_const
        exact continuous_abs.continuousAt.mul continuousAt_const
      have hval : (|(0 : ℝ)| * (2 * |R| + 1) ^ 2) ^ (p - 1) * (2 * |R| + 1) ^ 2 = 0 := by
        simp [Real.zero_rpow hp1.ne']
      have h2 : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ),
          (|h| * (2 * |R| + 1) ^ 2) ^ (p - 1) * (2 * |R| + 1) ^ 2 < c := by
        have hlt0 : ((|(0 : ℝ)| * (2 * |R| + 1) ^ 2) ^ (p - 1) * (2 * |R| + 1) ^ 2) < c := by
          rw [hval]; exact hc
        exact hcont.tendsto.eventually (gt_mem_nhds hlt0)
      filter_upwards [h1, h2] with h h1 h2
      exact ⟨h1, h2.le⟩
    filter_upwards [hball] with h ⟨hh1, hh2⟩
    simp only [smul_zero, sub_zero]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_left _ _) _), Real.norm_eq_abs]
    have hdiff : max 0 ((R + h) ^ 2 - t ^ 2) ≤ |h| * (2 * |R| + 1) ^ 2 := by
      have : (R + h) ^ 2 - t ^ 2 = h * (2 * R + h) := by rw [heq]; ring
      rw [this]
      refine max_le (by positivity) ?_
      calc
        h * (2 * R + h) ≤ |h * (2 * R + h)| := le_abs_self _
        _ = |h| * |2 * R + h| := abs_mul _ _
        _ ≤ |h| * (2 * |R| + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc |2 * R + h| ≤ |2 * R| + |h| := abs_add_le _ _
              _ = 2 * |R| + |h| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              _ ≤ 2 * |R| + 1 := by linarith
        _ ≤ |h| * (2 * |R| + 1) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            nlinarith [abs_nonneg R]
    calc
      (max 0 ((R + h) ^ 2 - t ^ 2)) ^ p
          ≤ (|h| * (2 * |R| + 1) ^ 2) ^ p :=
            Real.rpow_le_rpow (le_max_left _ _) hdiff (by linarith)
      _ = (|h| * (2 * |R| + 1) ^ 2) ^ (p - 1) * (|h| * (2 * |R| + 1) ^ 2) := by
            rw [← Real.rpow_add_one' (by positivity) (by linarith : p - 1 + 1 ≠ 0)]
            congr 1; ring
      _ = ((|h| * (2 * |R| + 1) ^ 2) ^ (p - 1) * (2 * |R| + 1) ^ 2) * |h| := by ring
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh2 (abs_nonneg h)
  · have hopen : IsOpen {s : ℝ | s ^ 2 < t ^ 2} := isOpen_lt (continuous_pow 2) continuous_const
    have hEq : (fun s : ℝ => (max 0 (s ^ 2 - t ^ 2)) ^ p) =ᶠ[𝓝 R] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hlt] with s hs
      rw [max_eq_left (by linarith : s ^ 2 - t ^ 2 ≤ 0), Real.zero_rpow (by linarith)]
    rw [max_eq_left (by linarith : R ^ 2 - t ^ 2 ≤ 0), Real.zero_rpow hp1.ne', mul_zero]
    exact (hasDerivAt_const R (0 : ℝ)).congr_of_eventuallyEq hEq

private lemma tendsto_annulus_integral_ratio {d : ℕ} (hd : 5 ≤ d)
    (ε : ℕ → ℝ) (hε_pos : ∀ n, 0 < ε n) (hε_lt : ∀ n, ε n < 1 / 2)
    (hε_lim : Tendsto ε atTop (𝓝 0)) (h : ℝ → ℝ) (hh : Continuous h) :
    Tendsto
      (fun n => (∫ u in annulus d (ε n), h (u ⟨0, by omega⟩)) /
        (2 * (ε n) * ((d : ℝ) - 1) * (√Real.pi ^ (d - 1) / Real.Gamma (((d - 1 : ℕ) : ℝ) / 2 + 1))))
      atTop
      (𝓝 (∫ u in (-1 : ℝ)..1, h u * (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hd'4 : 4 ≤ d' := by omega
  let p : ℝ := (d' : ℝ) / 2
  have hp2 : 2 ≤ p := by
    have : (4 : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hd'4
    dsimp [p]; linarith
  have hp1 : 0 < p - 1 := by linarith
  let C : ℝ := √Real.pi ^ d' / Real.Gamma ((d' : ℝ) / 2 + 1)
  have hC_pos : 0 < C := div_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))
  have hd_cast : ((d' + 1 : ℕ) : ℝ) - 1 = (d' : ℝ) := by push_cast; ring
  have hd_exp : (((d' + 1 : ℕ) : ℝ) - 3) / 2 = p - 1 := by
    dsimp [p]; push_cast; ring
  have hrew : ∀ n,
      (∫ u in annulus (d' + 1) (ε n), h (u ⟨0, by omega⟩)) /
        (2 * (ε n) * (((d' + 1 : ℕ) : ℝ) - 1) *
          (√Real.pi ^ ((d' + 1) - 1) / Real.Gamma ((((d' + 1) - 1 : ℕ) : ℝ) / 2 + 1))) =
      ∫ t in Icc (-2 : ℝ) 2, h t *
        (((max 0 ((1 + ε n) ^ 2 - t ^ 2)) ^ p - (max 0 ((1 - ε n) ^ 2 - t ^ 2)) ^ p) /
          (2 * (ε n) * (2 * p))) := fun n => by
    change (∫ u in annulus (d' + 1) (ε n), h (u 0)) /
        (2 * (ε n) * (((d' + 1 : ℕ) : ℝ) - 1) * C) = _
    rw [integral_annulus_coord0 (by omega : 0 < d') (hε_pos n) (hε_lt n) h hh]
    have h2p : 2 * p = (d' : ℝ) := by dsimp [p]; ring
    have hC_eq : √Real.pi ^ d' / Real.Gamma ((d' : ℝ) / 2 + 1) = C := rfl
    have hp_eq : (d' : ℝ) / 2 = p := rfl
    rw [hC_eq, hp_eq, hd_cast, ← h2p]
    have hden_ne : 2 * ε n * (2 * p) ≠ 0 := by
      have : 0 < ε n := hε_pos n
      positivity
    rw [show C * (∫ t : ℝ, h t * ((max 0 ((1 + ε n) ^ 2 - t ^ 2)) ^ p -
          (max 0 ((1 - ε n) ^ 2 - t ^ 2)) ^ p)) / (2 * ε n * (2 * p) * C) =
        (∫ t : ℝ, h t * ((max 0 ((1 + ε n) ^ 2 - t ^ 2)) ^ p -
          (max 0 ((1 - ε n) ^ 2 - t ^ 2)) ^ p)) / (2 * ε n * (2 * p)) by
      field_simp [hC_pos.ne', hden_ne]]
    rw [← integral_div]
    symm
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).trans ?_
    · simp only [mem_Icc, not_and_or, not_le] at ht
      have ht2 : (1 + ε n) ^ 2 ≤ t ^ 2 := by
        have := hε_lt n; have := hε_pos n
        rcases ht with h1 | h2 <;> nlinarith
      have ht1 : (1 - ε n) ^ 2 ≤ t ^ 2 := by
        have := hε_lt n; have := hε_pos n
        nlinarith
      rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_self, zero_div, mul_zero]
    · congr 1; ext t; ring
  simp_rw [hrew]
  rw [hd_exp]
  have htarget : (∫ u in (-1 : ℝ)..1, h u * (1 - u ^ 2) ^ (p - 1)) =
      ∫ t in Icc (-2 : ℝ) 2, h t * (max 0 (1 - t ^ 2)) ^ (p - 1) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have h1 : (∫ u in Ioc (-1 : ℝ) 1, h u * (1 - u ^ 2) ^ (p - 1)) =
        ∫ u in Ioc (-1 : ℝ) 1, h u * (max 0 (1 - u ^ 2)) ^ (p - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      rw [max_eq_right (by nlinarith [hu.1, hu.2] : 0 ≤ 1 - u ^ 2)]
    rw [h1]
    have h2 : (∫ u in Ioc (-1 : ℝ) 1, h u * (max 0 (1 - u ^ 2)) ^ (p - 1)) =
        ∫ u : ℝ, h u * (max 0 (1 - u ^ 2)) ^ (p - 1) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hu
      have hle : 1 - u ^ 2 ≤ 0 := by rcases hu with h1 | h2 <;> nlinarith
      rw [max_eq_left hle, Real.zero_rpow hp1.ne', mul_zero]
    rw [h2]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
    simp only [mem_Icc, not_and_or, not_le] at hu
    have hle : 1 - u ^ 2 ≤ 0 := by rcases hu with h1 | h2 <;> nlinarith
    rw [max_eq_left hle, Real.zero_rpow hp1.ne', mul_zero]
  rw [htarget]
  have hMVT : ∀ n t, ∃ ξ ∈ Ioo (1 - ε n) (1 + ε n),
      ((max 0 ((1 + ε n) ^ 2 - t ^ 2)) ^ p - (max 0 ((1 - ε n) ^ 2 - t ^ 2)) ^ p) /
        (2 * (ε n) * (2 * p)) =
      ξ * (max 0 (ξ ^ 2 - t ^ 2)) ^ (p - 1) := fun n t => by
    have hlt : 1 - ε n < 1 + ε n := by linarith [hε_pos n]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => (max 0 (s ^ 2 - t ^ 2)) ^ p)
      (fun s => 2 * p * s * (max 0 (s ^ 2 - t ^ 2)) ^ (p - 1)) hlt
      (fun s _ => (hasDerivAt_posPart_rpow hp2 t s).continuousAt.continuousWithinAt)
      (fun s _ => hasDerivAt_posPart_rpow hp2 t s)
    refine ⟨ξ, hξ, ?_⟩
    have hsub : (1 + ε n) - (1 - ε n) = 2 * ε n := by ring
    rw [hsub] at hslope
    have h2p_ne : (2 * p : ℝ) ≠ 0 := by positivity
    rw [show ((max 0 ((1 + ε n) ^ 2 - t ^ 2)) ^ p - (max 0 ((1 - ε n) ^ 2 - t ^ 2)) ^ p) /
          (2 * (ε n) * (2 * p)) =
        (((max 0 ((1 + ε n) ^ 2 - t ^ 2)) ^ p - (max 0 ((1 - ε n) ^ 2 - t ^ 2)) ^ p) /
          (2 * (ε n))) / (2 * p) by ring, ← hslope]
    field_simp [h2p_ne]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hh.continuousOn
  have : IsFiniteMeasure (volume.restrict (Icc (-2 : ℝ) 2)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  refine tendsto_integral_filter_of_norm_le_const (μ := volume.restrict (Icc (-2 : ℝ) 2)) ?_ ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    have hp0 : 0 ≤ p := by linarith
    have hc1 : Continuous (fun t : ℝ => (max 0 ((1 + ε n) ^ 2 - t ^ 2)) ^ p) :=
      (continuous_const.max (continuous_const.sub (continuous_pow 2))).rpow_const fun _ => Or.inr hp0
    have hc2 : Continuous (fun t : ℝ => (max 0 ((1 - ε n) ^ 2 - t ^ 2)) ^ p) :=
      (continuous_const.max (continuous_const.sub (continuous_pow 2))).rpow_const fun _ => Or.inr hp0
    exact (hh.mul ((hc1.sub hc2).div_const _)).aestronglyMeasurable
  · refine ⟨max 0 M * (2 * (4 : ℝ) ^ (p - 1)), Eventually.of_forall fun n => ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    obtain ⟨ξ, hξ, hξ_eq⟩ := hMVT n t
    rw [hξ_eq, norm_mul]
    have hξ_pos : 0 ≤ ξ := by linarith [hξ.1, hε_lt n]
    have hξ_le : ξ ≤ 2 := by linarith [hξ.2, hε_lt n]
    have hmax_le : max 0 (ξ ^ 2 - t ^ 2) ≤ 4 := by
      refine max_le (by norm_num) ?_
      nlinarith [sq_nonneg t]
    have hpow_le : (max 0 (ξ ^ 2 - t ^ 2)) ^ (p - 1) ≤ (4 : ℝ) ^ (p - 1) :=
      Real.rpow_le_rpow (le_max_left _ _) hmax_le hp1.le
    have h2 : ‖ξ * (max 0 (ξ ^ 2 - t ^ 2)) ^ (p - 1)‖ ≤ 2 * (4 : ℝ) ^ (p - 1) := by
      rw [Real.norm_of_nonneg (mul_nonneg hξ_pos (Real.rpow_nonneg (le_max_left _ _) _))]
      exact mul_le_mul hξ_le hpow_le (Real.rpow_nonneg (le_max_left _ _) _) (by norm_num)
    exact mul_le_mul ((hM t ht).trans (le_max_right _ _)) h2 (norm_nonneg _) (le_max_left _ _)
  · refine Eventually.of_forall fun t => ?_
    have hcont_g : Continuous (fun s : ℝ => s * (max 0 (s ^ 2 - t ^ 2)) ^ (p - 1)) := by
      refine continuous_id.mul ?_
      exact ((continuous_const.max ((continuous_pow 2).sub continuous_const)).rpow_const
        (fun _ => Or.inr hp1.le))
    have hlim_g : Tendsto (fun n =>
        ((max 0 ((1 + ε n) ^ 2 - t ^ 2)) ^ p - (max 0 ((1 - ε n) ^ 2 - t ^ 2)) ^ p) /
          (2 * (ε n) * (2 * p)))
        atTop (𝓝 (1 * (max 0 (1 ^ 2 - t ^ 2)) ^ (p - 1))) := by
      choose ξ hξ hξ_eq using fun n => hMVT n t
      simp_rw [hξ_eq]
      have hξ_lim : Tendsto ξ atTop (𝓝 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun n => 1 - ε n) (h := fun n => 1 + ε n) ?_ ?_ (fun n => (hξ n).1.le) (fun n => (hξ n).2.le)
        · simpa using tendsto_const_nhds.sub hε_lim
        · simpa using tendsto_const_nhds.add hε_lim
      exact (hcont_g.tendsto 1).comp hξ_lim
    simpa [one_pow, one_mul] using tendsto_const_nhds.mul hlim_g

private lemma integral_denom_pos {d : ℕ} (hd : 5 ≤ d) :
    0 < ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2) := by
  have hexp : 0 < ((d : ℝ) - 3) / 2 := by
    have : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hcont : Continuous (fun u : ℝ => (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) :=
    (continuous_const.sub (continuous_pow 2)).rpow_const fun _ => Or.inr hexp.le
  refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) hcont.continuousOn
    (fun u hu => Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _) ⟨0, by norm_num, ?_⟩
  simp

private lemma tendsto_annulus_avg_cos {d : ℕ} (hd : 5 ≤ d)
    (ε : ℕ → ℝ) (hε_pos : ∀ n, 0 < ε n) (hε_lt : ∀ n, ε n < 1 / 2)
    (hε_lim : Tendsto ε atTop (𝓝 0)) (ξ : Fin d → ℝ) :
    Tendsto
      (fun n => (∫ u in annulus d (ε n), Real.cos (2 * Real.pi * ∑ m : Fin d, ξ m * u m)) /
        volume.real (annulus d (ε n)))
      atTop
      (𝓝 ((∫ u in (-1 : ℝ)..1, Real.cos (2 * Real.pi * ‖WithLp.toLp 2 ξ‖ * u) *
            (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
          (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)))) := by
  let scale : ℕ → ℝ := fun n =>
    2 * (ε n) * ((d : ℝ) - 1) * (√Real.pi ^ (d - 1) / Real.Gamma (((d - 1 : ℕ) : ℝ) / 2 + 1))
  have hscale_pos : ∀ n, 0 < scale n := fun n => by
    have : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h1 : 0 < ε n := hε_pos n
    have h2 : 0 < (d : ℝ) - 1 := by linarith
    have h3 : 0 < Real.Gamma (((d - 1 : ℕ) : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    exact mul_pos (mul_pos (mul_pos (by norm_num) h1) h2) (div_pos (by positivity) h3)
  have hnum := tendsto_annulus_integral_ratio hd ε hε_pos hε_lt hε_lim
    (fun t => Real.cos (2 * Real.pi * ‖WithLp.toLp 2 ξ‖ * t)) (by fun_prop)
  have hden := tendsto_annulus_integral_ratio hd ε hε_pos hε_lt hε_lim (fun _ => (1 : ℝ)) continuous_const
  simp only [one_mul] at hden
  have hratio := hnum.div hden (integral_denom_pos hd).ne'
  refine hratio.congr fun n => ?_
  dsimp only [Pi.div_apply]
  rw [integral_annulus_cos_eq (by omega : 0 < d) (ε n) ξ]
  have hvol_eq : (∫ u in annulus d (ε n), (1 : ℝ)) = volume.real (annulus d (ε n)) := by
    simp [measureReal_def]
  rw [hvol_eq, div_div_div_cancel_right₀ (hscale_pos n).ne']

private lemma volume_real_annulus_pos {d : ℕ} (hd : 5 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    0 < volume.real (annulus d ε) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast (by omega : 0 < d')
  have h1 : volume.real (annulus (d' + 1) ε) = ∫ u in annulus (d' + 1) ε, (1 : ℝ) := by
    simp [measureReal_def]
  rw [h1, integral_annulus_coord0 (by omega : 0 < d') hε0 hε1 (fun _ => (1 : ℝ)) continuous_const]
  refine mul_pos (div_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))) ?_
  let f : ℝ → ℝ := fun t =>
    1 * ((max 0 ((1 + ε) ^ 2 - t ^ 2)) ^ ((d' : ℝ) / 2) -
      (max 0 ((1 - ε) ^ 2 - t ^ 2)) ^ ((d' : ℝ) / 2))
  have hf_nn : ∀ t, 0 ≤ f t := fun t => by
    simp only [f, one_mul, sub_nonneg]
    exact Real.rpow_le_rpow (le_max_left _ _) (max_le_max_left 0 (by nlinarith)) (by positivity)
  have hf_int : Integrable f := by
    have hc : Continuous f := by
      have hp : 0 ≤ (d' : ℝ) / 2 := by positivity
      dsimp [f]
      fun_prop
    refine hc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -2) (b := 2)) ?_
    intro t ht
    simp only [Function.mem_support, ne_eq] at ht
    by_contra hnot
    simp only [mem_Icc, not_and_or, not_le] at hnot
    have h1 : (1 + ε) ^ 2 - t ^ 2 ≤ 0 := by rcases hnot with h | h <;> nlinarith
    have h2 : (1 - ε) ^ 2 - t ^ 2 ≤ 0 := by nlinarith
    exact ht (by simp [f, max_eq_left h1, max_eq_left h2])
  refine (integral_pos_iff_support_of_nonneg hf_nn hf_int).mpr ?_
  have hsub : Ioo (-1 / 2 : ℝ) (1 / 2) ⊆ Function.support f := by
    intro t ht
    simp only [Function.mem_support, ne_eq, f, one_mul, sub_ne_zero]
    have h1 : 0 < (1 - ε) ^ 2 - t ^ 2 := by
      have : t ^ 2 < 1 / 4 := by nlinarith [ht.1, ht.2]
      nlinarith
    have h2 : (1 - ε) ^ 2 - t ^ 2 < (1 + ε) ^ 2 - t ^ 2 := by nlinarith
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    exact (Real.rpow_lt_rpow (by linarith) h2 (by positivity : 0 < (d' : ℝ) / 2)).ne'
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; norm_num) (measure_mono hsub)

end Annulus

/- ### Section 6: Convolution, Parseval, and Main Proof -/

section MainProof

private lemma fConv_properties {d : ℕ} (_hd : 5 ≤ d) (N : ℕ) (K : Set (Fin d → ℝ))
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Icc 0 (fun _ => (N : ℝ)))
    {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 2)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (_hψ_nn : ∀ t, 0 ≤ ψ t) (_hψ_int : ∫ t : ℝ, ψ t = 1)
    (hψ_supp : ∀ t, r / 2 ≤ |t| → ∀ m : ℕ, iteratedDeriv m ψ t = 0)
    (α : Fin d → ℕ) :
    let phi : (Fin d → ℝ) → ℝ := fun z => ∏ m : Fin d, iteratedDeriv (α m) ψ (z m)
    let f : (Fin d → ℝ) → ℝ := fun x => ∫ y in K, phi (x - y)
    Continuous f ∧
    (∀ x, f x ≠ 0 → ∃ y ∈ K, ∀ m : Fin d, |x m - y m| < r / 2) ∧
    (∀ x, (∃ m : Fin d, x m ≤ -1 / 4 ∨ (N : ℝ) + 1 / 4 ≤ x m) → f x = 0) ∧
    (∀ k : Fin d → ℝ,
      (∫ x : Fin d → ℝ,
        Complex.exp (-2 * Real.pi * Complex.I * (∑ m : Fin d, (k m : ℂ) * (x m : ℂ))) *
          ((f x : ℝ) : ℂ)) =
      (∫ y in K, Complex.exp (-2 * Real.pi * Complex.I * (∑ m : Fin d, (k m : ℂ) * (y m : ℂ)))) *
        ∏ m : Fin d,
          (2 * Real.pi * Complex.I * (k m : ℂ)) ^ (α m) *
          (∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (k m : ℂ) * (t : ℂ)) * ((ψ t : ℝ) : ℂ))) := by
  intro phi f
  have hphi_cont : Continuous phi := by
    refine continuous_finsetProd _ fun m _ => ?_
    exact (hψ.continuous_iteratedDeriv (α m) (WithTop.coe_le_coe.mpr le_top)).comp (continuous_apply m)
  have hphi_supp : ∀ z, phi z ≠ 0 → ∀ m : Fin d, |z m| < r / 2 := fun z hz m => by
    by_contra hge
    push Not at hge
    apply hz
    exact Finset.prod_eq_zero (Finset.mem_univ m) (hψ_supp (z m) hge (α m))
  have hphi_comp : HasCompactSupport phi := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun _ => isCompact_Icc (a := -(r / 2)) (b := r / 2)) ?_
    intro z hz
    simp only [mem_univ_pi, mem_Icc]
    intro m
    have := hphi_supp z (Function.mem_support.mp hz) m
    exact ⟨by linarith [neg_abs_le (z m)], by linarith [le_abs_self (z m)]⟩
  have hf_supp_exists : ∀ x, f x ≠ 0 → ∃ y ∈ K, ∀ m : Fin d, |x m - y m| < r / 2 := fun x hx => by
    by_contra hnone
    push Not at hnone
    apply hx
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    obtain ⟨m, hm⟩ := hnone y hy
    exact Finset.prod_eq_zero (Finset.mem_univ m) (hψ_supp (x m - y m) hm (α m))
  have hf_box : ∀ x, (∃ m : Fin d, x m ≤ -1 / 4 ∨ (N : ℝ) + 1 / 4 ≤ x m) → f x = 0 := fun x hx => by
    by_contra hne
    obtain ⟨y, hyK, hy⟩ := hf_supp_exists x hne
    obtain ⟨m, hm⟩ := hx
    have hym := hK_sub hyK
    have hy0 : 0 ≤ y m := hym.1 m
    have hyN : y m ≤ (N : ℝ) := hym.2 m
    have hxm := hy m
    rcases hm with hlo | hhi
    · linarith [neg_abs_le (x m - y m)]
    · linarith [le_abs_self (x m - y m)]
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨B, hB⟩ := hphi_comp.exists_bound_of_continuous hphi_cont
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK_comp.measure_lt_top⟩
    refine continuousAt_of_dominated (μ := volume.restrict K) (bound := fun _ => max 0 B) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun x => ?_
      exact (hphi_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · refine Eventually.of_forall fun x => Eventually.of_forall fun y => ?_
      exact (hB (x - y)).trans (le_max_right _ _)
    · exact integrable_const _
    · exact Eventually.of_forall fun y =>
        (hphi_cont.comp (continuous_id.sub continuous_const)).continuousAt
  refine ⟨hf_cont, hf_supp_exists, hf_box, fun k => ?_⟩
  let e : (Fin d → ℝ) → ℂ := fun x =>
    Complex.exp (-2 * Real.pi * Complex.I * (∑ m : Fin d, (k m : ℂ) * (x m : ℂ)))
  have he_norm : ∀ x, ‖e x‖ = 1 := fun x => by
    dsimp only [e]
    have : -2 * Real.pi * Complex.I * (∑ m : Fin d, (k m : ℂ) * (x m : ℂ)) =
        (((-2 * Real.pi * ∑ m : Fin d, k m * x m : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have he_add : ∀ y z, e (y + z) = e y * e z := fun y z => by
    simp only [e, ← Complex.exp_add]
    congr 1
    simp only [Pi.add_apply, ofReal_add, mul_add, Finset.sum_add_distrib]
  have hf_complex : ∀ x, e x * ((f x : ℝ) : ℂ) = ∫ y in K, e x * ((phi (x - y) : ℝ) : ℂ) := fun x => by
    dsimp only [f]
    have h1 : ((∫ y in K, phi (x - y) : ℝ) : ℂ) = ∫ y in K, ((phi (x - y) : ℝ) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ) (f := fun y => phi (x - y))).symm
    rw [h1, ← integral_const_mul]
  change (∫ x : Fin d → ℝ, e x * ((f x : ℝ) : ℂ)) = _
  simp_rw [hf_complex]
  have hprod_int : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => e p.1 * ((phi (p.1 - p.2) : ℝ) : ℂ))
      (volume.prod (volume.restrict K)) := by
    have hcont_p : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => e p.1 * ((phi (p.1 - p.2) : ℝ) : ℂ)) := by
      refine Continuous.mul ?_ (Complex.continuous_ofReal.comp (hphi_cont.comp (continuous_fst.sub continuous_snd)))
      dsimp [e]; fun_prop
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK_comp.measure_lt_top⟩
    rw [integrable_prod_iff hcont_p.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · obtain ⟨B, hB⟩ := hphi_comp.exists_bound_of_continuous hphi_cont
      refine Integrable.mono' (integrable_const (max 0 B))
        (hcont_p.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, he_norm, one_mul, Complex.norm_real]
      exact (hB (x - y)).trans (le_max_right _ _)
    · have hnorm_eq : (fun x => ∫ y in K, ‖e x * ((phi (x - y) : ℝ) : ℂ)‖) =
          fun x => ∫ y in K, ‖phi (x - y)‖ := by
        ext x
        refine setIntegral_congr_fun hK_comp.measurableSet fun y _ => ?_
        rw [norm_mul, he_norm, one_mul, Complex.norm_real]
      rw [hnorm_eq]
      have hcont_g : Continuous (fun x => ∫ y in K, ‖phi (x - y)‖) := by
        rw [continuous_iff_continuousAt]
        intro x₀
        obtain ⟨B, hB⟩ := hphi_comp.exists_bound_of_continuous hphi_cont
        refine continuousAt_of_dominated (μ := volume.restrict K) (bound := fun _ => max 0 B) ?_ ?_ ?_ ?_
        · exact Eventually.of_forall fun x =>
            (continuous_norm.comp (hphi_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        · refine Eventually.of_forall fun x => Eventually.of_forall fun y => ?_
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (hB (x - y)).trans (le_max_right _ _)
        · exact integrable_const _
        · exact Eventually.of_forall fun y =>
            (continuous_norm.comp (hphi_cont.comp (continuous_id.sub continuous_const))).continuousAt
      refine hcont_g.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_univ_pi fun _ => isCompact_Icc (a := (-1 / 4 : ℝ)) (b := (N : ℝ) + 1 / 4)) ?_
      intro x hx
      simp only [Function.mem_support, ne_eq] at hx
      simp only [mem_univ_pi, mem_Icc]
      intro m
      by_contra hnot
      apply hx
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      have hym := hK_sub hy
      have hy0 : 0 ≤ y m := hym.1 m
      have hyN : y m ≤ (N : ℝ) := hym.2 m
      have hge : r / 2 ≤ |x m - y m| := by
        simp only [not_and_or, not_le] at hnot
        rcases hnot with hlo | hhi
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      rw [norm_eq_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ m) (hψ_supp (x m - y m) hge (α m))
  rw [integral_integral_swap hprod_int]
  have hinner : ∀ y : Fin d → ℝ,
      (∫ x : Fin d → ℝ, e x * ((phi (x - y) : ℝ) : ℂ)) =
        e y * ∫ z : Fin d → ℝ, e z * ((phi z : ℝ) : ℂ) := fun y => by
    rw [← integral_add_right_eq_self (fun z => e z * ((phi (z - y) : ℝ) : ℂ)) y]
    simp only [add_sub_cancel_right, he_add]
    have hcomm : (fun z : Fin d → ℝ => e z * e y * ((phi z : ℝ) : ℂ)) =
        fun z => e y * (e z * ((phi z : ℝ) : ℂ)) := by ext z; ring
    rw [hcomm, integral_const_mul]
  simp_rw [hinner]
  rw [integral_mul_const]
  congr 1
  let g : Fin d → ℝ → ℂ := fun m t =>
    Complex.exp (-2 * Real.pi * Complex.I * (k m : ℂ) * (t : ℂ)) *
      ((iteratedDeriv (α m) ψ t : ℝ) : ℂ)
  have hfac : (fun z : Fin d → ℝ => e z * ((phi z : ℝ) : ℂ)) =
      fun z => ∏ m : Fin d, g m (z m) := by
    ext z
    simp only [e, phi, g, ofReal_prod, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ => ?_
    congr 2; ring
  rw [hfac, integral_fintype_prod_volume_eq_prod g]
  refine Finset.prod_congr rfl fun m _ => ?_
  exact fourier_iteratedDeriv (by positivity : 0 < r / 2) hψ hψ_supp (k m) (α m)

/-- Helper: Fourier coefficient scaling, Parseval L2 bound, and moment summability for `G α`. -/
private lemma torus_setup {d : ℕ} (hd : 5 ≤ d) (N : ℕ) (K : Set (Fin d → ℝ))
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Icc 0 (fun _ => (N : ℝ)))
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1 / 2)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_nn : ∀ t, 0 ≤ ψ t) (hψ_int : ∫ t : ℝ, ψ t = 1)
    (hψ_supp : ∀ t, r / 2 ≤ |t| → ∀ m : ℕ, iteratedDeriv m ψ t = 0) :
    let L : ℝ := (N : ℝ) + 2
    let δ : ℝ := volume.real K / L ^ d
    let a : Fin d → ℝ := fun _ => -1 / (2 * L)
    let phi : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun α z => ∏ m : Fin d, iteratedDeriv (α m) ψ (z m)
    let fConv : (Fin d → ℕ) → (Fin d → ℝ) → ℝ := fun α x => ∫ y in K, phi α (x - y)
    let sVec : (Fin d → ℤ) → ℝ := fun k =>
      (2 * Real.pi / L) * ‖WithLp.toLp 2 (fun m : Fin d => (k m : ℝ))‖
    ∃ G : (Fin d → ℕ) → C(UnitAddTorus (Fin d), ℂ),
      (∀ α x, (∀ m, x m ∈ Ioc (a m) (a m + 1)) →
        G α (fun m => (x m : UnitAddCircle)) = ((fConv α (L • x) : ℝ) : ℂ)) ∧
      (∀ α k, UnitAddTorus.mFourierCoeff (G α) k =
        (∏ m : Fin d, (2 * Real.pi * Complex.I * ((k m : ℂ) / (L : ℂ))) ^ (α m)) *
          UnitAddTorus.mFourierCoeff (G 0) k) ∧
      UnitAddTorus.mFourierCoeff (G 0) 0 = (δ : ℂ) ∧
      HasSum (fun k : Fin d → ℤ => ‖UnitAddTorus.mFourierCoeff (G 0) k‖ ^ 2)
        (∫ t : UnitAddTorus (Fin d), ‖G 0 t‖ ^ 2) ∧
      (∫ t : UnitAddTorus (Fin d), ‖G 0 t‖ ^ 2) ≤ δ ∧
      (∀ j : ℕ, Summable (fun k : Fin d → ℤ =>
        ‖UnitAddTorus.mFourierCoeff (G 0) k‖ ^ 2 * ((sVec k) ^ 2) ^ j)) := by
  intro L δ a phi fConv sVec
  have hL_pos : 0 < L := by positivity
  let gScal (α : Fin d → ℕ) (x : Fin d → ℝ) : ℂ := ((fConv α (L • x) : ℝ) : ℂ)
  have hgScal_props : ∀ α : Fin d → ℕ,
      Continuous (gScal α) ∧
      (∀ x, (∃ i, x i ≤ a i ∨ a i + 1 ≤ x i) → gScal α x = 0) := fun α => by
    have hfp := fConv_properties hd N K hK_comp hK_sub hr_pos hr_le hψ hψ_nn hψ_int hψ_supp α
    refine ⟨Complex.continuous_ofReal.comp (hfp.1.comp (continuous_const_smul L)), fun x hx => ?_⟩
    simp only [gScal, ofReal_eq_zero]
    apply hfp.2.2.1
    obtain ⟨i, hi | hi⟩ := hx
    · refine ⟨i, Or.inl ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      have : L * x i ≤ L * (-1 / (2 * L)) := mul_le_mul_of_nonneg_left hi hL_pos.le
      have hval : L * (-1 / (2 * L)) = -1 / 2 := by field_simp [hL_pos.ne']
      linarith
    · refine ⟨i, Or.inr ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      have : L * (-1 / (2 * L) + 1) ≤ L * x i := mul_le_mul_of_nonneg_left hi hL_pos.le
      have hval : L * (-1 / (2 * L) + 1) = (N : ℝ) + 3 / 2 := by
        dsimp [L]; field_simp [hL_pos.ne']; ring
      linarith
  let G (α : Fin d → ℕ) : C(UnitAddTorus (Fin d), ℂ) :=
    periodize a (gScal α) (hgScal_props α).1 (hgScal_props α).2
  have hG_coeff : ∀ (α : Fin d → ℕ) (k : Fin d → ℤ),
      UnitAddTorus.mFourierCoeff (G α) k =
        (1 / ((L : ℂ) ^ d)) *
        (∫ y in K, Complex.exp (-2 * Real.pi * Complex.I * (∑ m : Fin d, ((k m : ℂ) / (L : ℂ)) * (y m : ℂ)))) *
        ∏ m : Fin d,
          (2 * Real.pi * Complex.I * ((k m : ℂ) / (L : ℂ))) ^ (α m) *
          (∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((k m : ℂ) / (L : ℂ)) * (t : ℂ)) *
            ((ψ t : ℝ) : ℂ)) := fun α k => by
    rw [mFourierCoeff_periodize]
    have hsmul := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin d → ℝ)))
      (f := fun z : Fin d → ℝ =>
        Complex.exp (-2 * Real.pi * Complex.I * (∑ m : Fin d, ((k m : ℂ) / (L : ℂ)) * (z m : ℂ))) *
          ((fConv α z : ℝ) : ℂ)) L (hR := hL_pos.le)
    rw [Module.finrank_pi, Fintype.card_fin] at hsmul
    have hrew_int : (∫ x : Fin d → ℝ,
        Complex.exp (-2 * Real.pi * Complex.I * (∑ m : Fin d, (k m : ℂ) * (x m : ℂ))) * gScal α x) =
        ((L ^ d)⁻¹ : ℝ) • ∫ z : Fin d → ℝ,
          Complex.exp (-2 * Real.pi * Complex.I * (∑ m : Fin d, ((k m : ℂ) / (L : ℂ)) * (z m : ℂ))) *
            ((fConv α z : ℝ) : ℂ) := by
      rw [← hsmul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [gScal, Pi.smul_apply, smul_eq_mul, ofReal_mul]
      congr 3
      refine Finset.sum_congr rfl fun m _ => ?_
      field_simp [Complex.ofReal_ne_zero.mpr hL_pos.ne']
    rw [hrew_int, Complex.real_smul, ofReal_inv, ofReal_pow, one_div]
    have hfp := (fConv_properties hd N K hK_comp hK_sub hr_pos hr_le hψ hψ_nn hψ_int hψ_supp α).2.2.2
      (fun m => (k m : ℝ) / L)
    simp only [ofReal_div, ofReal_intCast] at hfp
    rw [hfp, ← mul_assoc]
  have hG_coeff_mul : ∀ (α : Fin d → ℕ) (k : Fin d → ℤ),
      UnitAddTorus.mFourierCoeff (G α) k =
        (∏ m : Fin d, (2 * Real.pi * Complex.I * ((k m : ℂ) / (L : ℂ))) ^ (α m)) *
          UnitAddTorus.mFourierCoeff (G 0) k := fun α k => by
    rw [hG_coeff α k, hG_coeff 0 k]
    simp only [Pi.zero_apply, pow_zero, one_mul, Finset.prod_mul_distrib]
    ring
  have hc0 : UnitAddTorus.mFourierCoeff (G 0) 0 = (δ : ℂ) := by
    rw [hG_coeff 0 0]
    simp only [Pi.zero_apply, Int.cast_zero, zero_div, zero_mul, Finset.sum_const_zero, mul_zero,
      Complex.exp_zero, pow_zero, one_mul, setIntegral_const, Complex.real_smul]
    have hint1 : (∫ t : ℝ, ((ψ t : ℝ) : ℂ)) = 1 :=
      (integral_ofReal (𝕜 := ℂ) (f := ψ)).trans (by rw [hψ_int]; simp)
    simp only [hint1, Finset.prod_const_one, mul_one]
    simp only [δ, measureReal_def, ofReal_div, ofReal_pow]
    ring
  have h_sum_c_sq : HasSum (fun k : Fin d → ℤ => ‖UnitAddTorus.mFourierCoeff (G 0) k‖ ^ 2)
      (∫ t : UnitAddTorus (Fin d), ‖G 0 t‖ ^ 2) := by
    have h := UnitAddTorus.hasSum_sq_mFourierCoeff ((G 0).toLp 2 volume ℂ)
    have h1 : (fun k => ‖UnitAddTorus.mFourierCoeff ((G 0).toLp 2 volume ℂ) k‖ ^ 2) =
        fun k => ‖UnitAddTorus.mFourierCoeff (G 0) k‖ ^ 2 := by
      ext k; rw [UnitAddTorus.mFourierCoeff_toLp]
    have h2 : (∫ t : UnitAddTorus (Fin d), ‖((G 0).toLp 2 volume ℂ) t‖ ^ 2) =
        ∫ t : UnitAddTorus (Fin d), ‖G 0 t‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (G 0)] with t ht
      rw [ht]
    rwa [h1, h2] at h
  have hf0_bounds : ∀ x, 0 ≤ fConv 0 x ∧ fConv 0 x ≤ 1 := fun x => by
    have hphi_nn : ∀ z, 0 ≤ phi 0 z := fun z =>
      Finset.prod_nonneg fun m _ => by simpa [phi] using hψ_nn (z m)
    have hphi_int_eq : (∫ z : Fin d → ℝ, phi 0 z) = 1 := by
      change (∫ z : Fin d → ℝ, ∏ m : Fin d, ψ (z m)) = 1
      rw [integral_fintype_prod_volume_eq_prod]
      simp [hψ_int]
    have hphi_int : Integrable (fun y : Fin d → ℝ => phi 0 (x - y)) volume := by
      have hcont : Continuous (fun y : Fin d → ℝ => phi 0 (x - y)) :=
        (continuous_finsetProd _ fun m _ => (hψ.continuous.comp (continuous_apply m))).comp
          (continuous_const.sub continuous_id)
      refine hcont.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_univ_pi fun m => isCompact_Icc (a := x m - r / 2) (b := x m + r / 2)) ?_
      intro y hy
      simp only [mem_univ_pi, mem_Icc]
      intro m
      by_contra hnot
      apply Function.mem_support.mp hy
      have hge : r / 2 ≤ |x m - y m| := by
        simp only [not_and_or, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
      exact Finset.prod_eq_zero (Finset.mem_univ m) (by simpa using hψ_supp (x m - y m) hge 0)
    refine ⟨setIntegral_nonneg hK_comp.measurableSet fun y _ => hphi_nn (x - y), ?_⟩
    calc
      fConv 0 x = ∫ y in K, phi 0 (x - y) := rfl
      _ ≤ ∫ y : Fin d → ℝ, phi 0 (x - y) :=
            setIntegral_le_integral hphi_int (Eventually.of_forall fun y => hphi_nn (x - y))
      _ = ∫ z : Fin d → ℝ, phi 0 z := by
            simpa using integral_sub_left_eq_self (fun z => phi 0 z) volume x
      _ = 1 := hphi_int_eq
  have hint_G0_le : (∫ t : UnitAddTorus (Fin d), ‖G 0 t‖ ^ 2) ≤ δ := by
    rw [integral_norm_sq_periodize]
    have hsmul := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin d → ℝ)))
      (f := fun z : Fin d → ℝ => (fConv 0 z) ^ 2) L (hR := hL_pos.le)
    rw [Module.finrank_pi, Fintype.card_fin] at hsmul
    have h1 : (∫ x : Fin d → ℝ, ‖gScal 0 x‖ ^ 2) = (L ^ d)⁻¹ * ∫ z : Fin d → ℝ, (fConv 0 z) ^ 2 := by
      rw [← smul_eq_mul, ← hsmul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [gScal, Real.norm_of_nonneg (hf0_bounds _).1]
    rw [h1]
    have hfp0 := fConv_properties hd N K hK_comp hK_sub hr_pos hr_le hψ hψ_nn hψ_int hψ_supp 0
    have hf0_int : Integrable (fConv 0) volume := by
      refine hfp0.1.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_univ_pi fun _ => isCompact_Icc (a := (-1 / 4 : ℝ)) (b := (N : ℝ) + 1 / 4)) ?_
      intro x hx
      simp only [mem_univ_pi, mem_Icc]
      intro m
      by_contra hnot
      apply Function.mem_support.mp hx
      apply hfp0.2.2.1
      simp only [not_and_or, not_le] at hnot
      exact ⟨m, hnot.imp le_of_lt le_of_lt⟩
    have hf0_sq_int : Integrable (fun z => (fConv 0 z) ^ 2) volume := by
      refine hf0_int.mono' (hfp0.1.pow 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [(hf0_bounds z).1, (hf0_bounds z).2]
    have hsq_le : (∫ z : Fin d → ℝ, (fConv 0 z) ^ 2) ≤ ∫ z : Fin d → ℝ, fConv 0 z :=
      integral_mono hf0_sq_int hf0_int fun z => by nlinarith [(hf0_bounds z).1, (hf0_bounds z).2]
    have hf0_tot : (∫ z : Fin d → ℝ, fConv 0 z) = volume.real K := by
      have h0 := hfp0.2.2.2 0
      simp only [Pi.zero_apply, ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero,
        Complex.exp_zero, pow_zero, one_mul, setIntegral_const, Complex.real_smul] at h0
      have hint1 : (∫ t : ℝ, ((ψ t : ℝ) : ℂ)) = 1 :=
        (integral_ofReal (𝕜 := ℂ) (f := ψ)).trans (by rw [hψ_int]; simp)
      simp only [hint1, Finset.prod_const_one, mul_one] at h0
      have h0' : ((∫ z : Fin d → ℝ, fConv 0 z : ℝ) : ℂ) = ((volume.real K : ℝ) : ℂ) :=
        (integral_ofReal (𝕜 := ℂ) (f := fConv 0)).symm.trans h0
      exact Complex.ofReal_injective h0'
    calc
      (L ^ d)⁻¹ * ∫ z : Fin d → ℝ, (fConv 0 z) ^ 2
          ≤ (L ^ d)⁻¹ * ∫ z : Fin d → ℝ, fConv 0 z :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = (L ^ d)⁻¹ * volume.real K := by rw [hf0_tot]
      _ = δ := by dsimp [δ]; ring
  have hsVec_sq : ∀ k : Fin d → ℤ,
      (sVec k) ^ 2 = (2 * Real.pi / L) ^ 2 * ∑ m : Fin d, ((k m : ℤ) : ℝ) ^ 2 := fun k => by
    simp only [sVec, mul_pow, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hsum_moments : ∀ j : ℕ,
      Summable (fun k : Fin d → ℤ => ‖UnitAddTorus.mFourierCoeff (G 0) k‖ ^ 2 * ((sVec k) ^ 2) ^ j) := fun j => by
    obtain ⟨C1, hC1_nn, hC1⟩ := fourier_1d_decay (by positivity : 0 < r / 2) hψ hψ_nn hψ_int hψ_supp (j + 1)
    have hc_bound : ∀ k : Fin d → ℤ,
        ‖UnitAddTorus.mFourierCoeff (G 0) k‖ ≤
          (volume.real K / L ^ d) * ∏ m : Fin d, (C1 / (1 + |(k m : ℝ) / L|) ^ (j + 1)) := fun k => by
      rw [hG_coeff 0 k]
      simp only [Pi.zero_apply, pow_zero, one_mul, norm_mul, norm_prod, one_div, norm_inv,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg hL_pos.le]
      have hK_bd : ‖∫ y in K, Complex.exp (-2 * Real.pi * Complex.I *
            (∑ m : Fin d, ((k m : ℂ) / L) * (y m : ℂ)))‖ ≤ volume.real K := by
        calc
          _ ≤ ∫ y in K, ‖Complex.exp (-2 * Real.pi * Complex.I *
                (∑ m : Fin d, ((k m : ℂ) / L) * (y m : ℂ)))‖ := norm_integral_le_integral_norm _
          _ = ∫ _ in K, (1 : ℝ) := by
                refine setIntegral_congr_fun hK_comp.measurableSet fun y _ => ?_
                have : -2 * Real.pi * Complex.I * (∑ m : Fin d, ((k m : ℂ) / L) * (y m : ℂ)) =
                    (((-2 * Real.pi * ∑ m : Fin d, ((k m : ℝ) / L) * y m : ℝ) : ℂ) * Complex.I) := by
                  push_cast; ring
                rw [this, Complex.norm_exp_ofReal_mul_I]
          _ = volume.real K := by simp [measureReal_def]
      have hprod_bd : (∏ m : Fin d, ‖∫ t : ℝ, Complex.exp (-2 * Real.pi * Complex.I *
            ((k m : ℂ) / (L : ℂ)) * (t : ℂ)) * ((ψ t : ℝ) : ℂ)‖) ≤
          ∏ m : Fin d, (C1 / (1 + |(k m : ℝ) / L|) ^ (j + 1)) := by
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun m _ => ?_
        simpa [ofReal_div, ofReal_intCast] using hC1 ((k m : ℝ) / L)
      rw [div_eq_inv_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hK_bd (by positivity)) hprod_bd
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    let M0 : ℝ := (volume.real K / L ^ d) ^ 2 * ((2 * Real.pi) ^ 2 * (d : ℝ)) ^ j * (C1 ^ 2) ^ d
    have hsum_pi := (summable_pi_prod_nonneg d (fun n : ℤ => (1 : ℝ) / (1 + |(n : ℝ) / L|) ^ 2)
      (fun _ => by positivity) (summable_inv_one_add_sq L hL_pos)).mul_left M0
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hsum_pi
    have hsum_sq_le : (sVec k) ^ 2 ≤ ((2 * Real.pi) ^ 2 * (d : ℝ)) *
        ∏ m : Fin d, (1 + |(k m : ℝ) / L|) ^ 2 := by
      rw [hsVec_sq]
      have h1 : (2 * Real.pi / L) ^ 2 * ∑ m : Fin d, ((k m : ℤ) : ℝ) ^ 2 =
          (2 * Real.pi) ^ 2 * ∑ m : Fin d, ((k m : ℝ) / L) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        field_simp [hL_pos.ne']
      rw [h1, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hterm : ∀ m : Fin d, ((k m : ℝ) / L) ^ 2 ≤ ∏ i : Fin d, (1 + |(k i : ℝ) / L|) ^ 2 := fun m => by
        have hle1 : ∀ i : Fin d, 1 ≤ (1 + |(k i : ℝ) / L|) ^ 2 := fun i => by
          nlinarith [abs_nonneg ((k i : ℝ) / L)]
        have hrest : 1 ≤ ∏ i ∈ Finset.univ.erase m, (1 + |(k i : ℝ) / L|) ^ 2 :=
          Finset.one_le_prod fun i _ => hle1 i
        calc
          ((k m : ℝ) / L) ^ 2 = |(k m : ℝ) / L| ^ 2 := (sq_abs _).symm
          _ ≤ (1 + |(k m : ℝ) / L|) ^ 2 := by nlinarith [abs_nonneg ((k m : ℝ) / L)]
          _ ≤ (1 + |(k m : ℝ) / L|) ^ 2 * ∏ i ∈ Finset.univ.erase m, (1 + |(k i : ℝ) / L|) ^ 2 :=
                le_mul_of_one_le_right (by positivity) hrest
          _ = ∏ i : Fin d, (1 + |(k i : ℝ) / L|) ^ 2 :=
                Finset.mul_prod_erase Finset.univ (fun i => (1 + |(k i : ℝ) / L|) ^ 2) (Finset.mem_univ m)
      calc
        ∑ m : Fin d, ((k m : ℝ) / L) ^ 2
            ≤ ∑ _m : Fin d, ∏ i : Fin d, (1 + |(k i : ℝ) / L|) ^ 2 :=
              Finset.sum_le_sum fun m _ => hterm m
        _ = (d : ℝ) * ∏ i : Fin d, (1 + |(k i : ℝ) / L|) ^ 2 := by simp
    have hpow_j : ((sVec k) ^ 2) ^ j ≤ ((2 * Real.pi) ^ 2 * (d : ℝ)) ^ j *
        ∏ m : Fin d, (1 + |(k m : ℝ) / L|) ^ (2 * j) := by
      calc
        ((sVec k) ^ 2) ^ j
            ≤ (((2 * Real.pi) ^ 2 * (d : ℝ)) * ∏ m : Fin d, (1 + |(k m : ℝ) / L|) ^ 2) ^ j :=
              pow_le_pow_left₀ (sq_nonneg _) hsum_sq_le j
        _ = ((2 * Real.pi) ^ 2 * (d : ℝ)) ^ j * (∏ m : Fin d, (1 + |(k m : ℝ) / L|) ^ 2) ^ j :=
              mul_pow _ _ _
        _ = ((2 * Real.pi) ^ 2 * (d : ℝ)) ^ j * ∏ m : Fin d, (1 + |(k m : ℝ) / L|) ^ (2 * j) := by
              congr 1; rw [← Finset.prod_pow]; refine Finset.prod_congr rfl fun m _ => (pow_mul _ 2 j).symm
    have hcsq : ‖UnitAddTorus.mFourierCoeff (G 0) k‖ ^ 2 ≤ (volume.real K / L ^ d) ^ 2 * (C1 ^ 2) ^ d *
        ∏ m : Fin d, ((1 : ℝ) / (1 + |(k m : ℝ) / L|) ^ (2 * j + 2)) := by
      calc
        ‖UnitAddTorus.mFourierCoeff (G 0) k‖ ^ 2
            ≤ ((volume.real K / L ^ d) * ∏ m : Fin d, (C1 / (1 + |(k m : ℝ) / L|) ^ (j + 1))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hc_bound k) 2
        _ = (volume.real K / L ^ d) ^ 2 * ∏ m : Fin d, (C1 ^ 2 / (1 + |(k m : ℝ) / L|) ^ (2 * j + 2)) := by
              rw [mul_pow, ← Finset.prod_pow]
              congr 1
              refine Finset.prod_congr rfl fun m _ => ?_
              rw [div_pow, ← pow_mul]
              congr 2; ring
        _ = (volume.real K / L ^ d) ^ 2 * (C1 ^ 2) ^ d *
              ∏ m : Fin d, ((1 : ℝ) / (1 + |(k m : ℝ) / L|) ^ (2 * j + 2)) := by
              rw [mul_assoc]; congr 1
              have hfac : ∀ m : Fin d, C1 ^ 2 / (1 + |(k m : ℝ) / L|) ^ (2 * j + 2) =
                  C1 ^ 2 * (1 / (1 + |(k m : ℝ) / L|) ^ (2 * j + 2)) := fun m => by ring
              simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      ‖UnitAddTorus.mFourierCoeff (G 0) k‖ ^ 2 * ((sVec k) ^ 2) ^ j
          ≤ ((volume.real K / L ^ d) ^ 2 * (C1 ^ 2) ^ d *
              ∏ m : Fin d, ((1 : ℝ) / (1 + |(k m : ℝ) / L|) ^ (2 * j + 2))) *
            (((2 * Real.pi) ^ 2 * (d : ℝ)) ^ j *
              ∏ m : Fin d, (1 + |(k m : ℝ) / L|) ^ (2 * j)) :=
            mul_le_mul hcsq hpow_j (by positivity) (by positivity)
      _ = M0 * ((∏ m : Fin d, ((1 : ℝ) / (1 + |(k m : ℝ) / L|) ^ (2 * j + 2))) *
            (∏ m : Fin d, (1 + |(k m : ℝ) / L|) ^ (2 * j))) := by
            dsimp [M0]; ring
      _ = M0 * ∏ m : Fin d, ((1 : ℝ) / (1 + |(k m : ℝ) / L|) ^ 2) := by
            congr 1
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun m _ => ?_
            have hp : 0 < (1 + |(k m : ℝ) / L|) := by positivity
            rw [pow_add]
            field_simp [hp.ne']
  exact ⟨G, fun α x hx => periodize_apply_of_mem_Ioc a (gScal α) (hgScal_props α).1 (hgScal_props α).2 x hx,
    hG_coeff_mul, hc0, h_sum_c_sq, hint_G0_le, hsum_moments⟩

/-- Helper: Parseval vanishing for every `u ∈ annulus d (η / 2)` and every moment `j`. -/
private lemma parseval_vanish_annulus {d : ℕ} (hd : 5 ≤ d) (N : ℕ) (K : Set (Fin d → ℝ))
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Icc 0 (fun _ => (N : ℝ)))
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4)
    (hgap : ∀ x ∈ K, ∀ y ∈ K, 4 * η ≤ |dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) - 1|)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_nn : ∀ t, 0 ≤ ψ t) (hψ_int : ∫ t : ℝ, ψ t = 1)
    (hψ_supp : ∀ t, (η / Real.sqrt (d : ℝ)) / 2 ≤ |t| → ∀ m : ℕ, iteratedDeriv m ψ t = 0)
    (G : (Fin d → ℕ) → C(UnitAddTorus (Fin d), ℂ))
    (hG_eval : ∀ α x, (∀ m, x m ∈ Ioc (-1 / (2 * ((N : ℝ) + 2))) (-1 / (2 * ((N : ℝ) + 2)) + 1)) →
      G α (fun m => (x m : UnitAddCircle)) =
        (((∫ y in K, ∏ m : Fin d, iteratedDeriv (α m) ψ ((((N : ℝ) + 2) • x - y) m)) : ℝ) : ℂ))
    (hG_mul : ∀ α k, UnitAddTorus.mFourierCoeff (G α) k =
      (∏ m : Fin d, (2 * Real.pi * Complex.I * ((k m : ℂ) / (((N : ℝ) + 2 : ℝ) : ℂ))) ^ (α m)) *
        UnitAddTorus.mFourierCoeff (G 0) k)
    (j : ℕ) (u : Fin d → ℝ) (hu : u ∈ annulus d (η / 2)) :
    let L : ℝ := (N : ℝ) + 2
    let c : (Fin d → ℤ) → ℂ := UnitAddTorus.mFourierCoeff (G 0)
    let sVec : (Fin d → ℤ) → ℝ := fun k =>
      (2 * Real.pi / L) * ‖WithLp.toLp 2 (fun m : Fin d => (k m : ℝ))‖
    HasSum (fun k : Fin d → ℤ =>
      ‖c k‖ ^ 2 * ((sVec k) ^ 2) ^ j *
        Real.cos (2 * Real.pi * ∑ m : Fin d, ((k m : ℝ) / L) * u m)) 0 := by
  intro L c sVec
  have hL_pos : 0 < L := by positivity
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let r : ℝ := η / Real.sqrt (d : ℝ)
  have hr_pos : 0 < r := div_pos hη_pos (Real.sqrt_pos.mpr hd_pos)
  have hr_le : r ≤ 1 / 2 := by
    have hsq1 : 1 ≤ Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ d))
    calc r = η / Real.sqrt (d : ℝ) := rfl
      _ ≤ η / 1 := div_le_div_of_nonneg_left hη_pos.le zero_lt_one hsq1
      _ = η := div_one _
      _ ≤ 1 / 2 := by linarith
  let a : Fin d → ℝ := fun _ => -1 / (2 * L)
  have hsVec_sq : ∀ k : Fin d → ℤ,
      (sVec k) ^ 2 = (2 * Real.pi / L) ^ 2 * ∑ m : Fin d, ((k m : ℤ) : ℝ) ^ 2 := fun k => by
    simp only [sVec, mul_pow, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  let α_of (τ : Fin j → Fin d) (m : Fin d) : ℕ :=
    2 * (Finset.univ.filter (fun i : Fin j => τ i = m)).card
  let Fj : C(UnitAddTorus (Fin d), ℂ) :=
    ((-1 : ℂ) ^ j) • ∑ τ : Fin j → Fin d, G (α_of τ)
  let uT : UnitAddTorus (Fin d) := fun m => ((u m / L : ℝ) : UnitAddCircle)
  let G0_shift : C(UnitAddTorus (Fin d), ℂ) :=
    ⟨fun t => G 0 (t + uT), (G 0).continuous.comp (continuous_id.add continuous_const)⟩
  have hcoeff_shift : ∀ k : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff G0_shift k = UnitAddTorus.mFourier k uT * c k := fun k =>
    mFourierCoeff_translate (G 0) uT k
  have hcoeff_Fj : ∀ k : Fin d → ℤ,
      UnitAddTorus.mFourierCoeff Fj k = (((sVec k) ^ 2) ^ j : ℂ) * c k := fun k => by
    have hlin : UnitAddTorus.mFourierCoeff Fj k =
        ((-1 : ℂ) ^ j) * ∑ τ : Fin j → Fin d, UnitAddTorus.mFourierCoeff (G (α_of τ)) k := by
      unfold UnitAddTorus.mFourierCoeff
      simp only [Fj, ContinuousMap.coe_smul, ContinuousMap.coe_sum, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul]
      have h1 : (fun t : UnitAddTorus (Fin d) =>
          UnitAddTorus.mFourier (-k) t * ((-1 : ℂ) ^ j * ∑ τ : Fin j → Fin d, G (α_of τ) t)) =
          fun t => (-1 : ℂ) ^ j * ∑ τ : Fin j → Fin d, (UnitAddTorus.mFourier (-k) t * G (α_of τ) t) := by
        ext t
        rw [← mul_assoc, mul_comm (UnitAddTorus.mFourier (-k) t), mul_assoc, Finset.mul_sum]
      rw [h1, integral_const_mul]
      congr 1
      refine integral_finsetSum _ fun τ _ => ?_
      exact ((UnitAddTorus.mFourier (-k)).continuous.mul (G (α_of τ)).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hlin, Finset.sum_congr rfl fun τ _ => hG_mul (α_of τ) k]
    rw [← Finset.sum_mul, ← mul_assoc]
    congr 1
    have hpow_sum : (((sVec k) ^ 2) ^ j : ℂ) =
        ∑ τ : Fin j → Fin d, ∏ i : Fin j, ((2 * Real.pi / (L : ℂ)) * (k (τ i) : ℂ)) ^ 2 := by
      have hsq : ((sVec k) ^ 2 : ℂ) = ∑ m : Fin d, ((2 * Real.pi / (L : ℂ)) * (k m : ℂ)) ^ 2 := by
        rw [← ofReal_pow, hsVec_sq]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      rw [hsq, Finset.sum_pow']
      simp [Fintype.piFinset_univ]
    rw [hpow_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hprod_fib : (∏ i : Fin j, ((2 * Real.pi / (L : ℂ)) * (k (τ i) : ℂ)) ^ 2) =
        ∏ m : Fin d, ((2 * Real.pi / (L : ℂ)) * (k m : ℂ)) ^ (α_of τ m) := by
      rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := τ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun m _ => ?_
      have hcongr : (∏ i ∈ Finset.univ.filter (fun i => τ i = m),
          ((2 * Real.pi / (L : ℂ)) * (k (τ i) : ℂ)) ^ 2) =
          ∏ _i ∈ Finset.univ.filter (fun i => τ i = m),
            ((2 * Real.pi / (L : ℂ)) * (k m : ℂ)) ^ 2 :=
        Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      rw [hcongr, Finset.prod_const, ← pow_mul, mul_comm]
    rw [hprod_fib]
    have hcard_sum : ∑ m : Fin d, (Finset.univ.filter (fun i : Fin j => τ i = m)).card = j := by
      simpa [eq_comm] using Finset.card_eq_sum_card_fiberwise (f := τ) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    have hI_sq : ∀ m : Fin d,
        (2 * Real.pi * Complex.I * ((k m : ℂ) / ((↑N + 2 : ℝ) : ℂ))) ^ (α_of τ m) =
        ((-1 : ℂ) ^ (Finset.univ.filter (fun i : Fin j => τ i = m)).card) *
          ((2 * Real.pi / (L : ℂ)) * (k m : ℂ)) ^ (α_of τ m) := fun m => by
      dsimp [α_of, L]
      rw [pow_mul, pow_mul, ← mul_pow]
      congr 1
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      linear_combination ((2 * Real.pi / ((↑N + 2 : ℝ) : ℂ)) * (k m : ℂ)) ^ 2 * hI2
    rw [Finset.prod_congr rfl fun m _ => hI_sq m]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcard_sum, ← mul_assoc, ← mul_pow]
    simp
  -- Pointwise vanishing of `conj (G0_shift t) * Fj t`
  have hvanish : ∀ t : UnitAddTorus (Fin d), conj (G0_shift t) * Fj t = 0 := fun t => by
    let x : Fin d → ℝ := fun m => (AddCircle.equivIoc (1 : ℝ) (a m) (t m)).1
    have hx_Ioc : ∀ m, x m ∈ Ioc (a m) (a m + 1) := fun m =>
      (AddCircle.equivIoc (1 : ℝ) (a m) (t m)).2
    have ht_eq : t = fun m => (x m : UnitAddCircle) := by
      ext m; exact (AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := a m) (y := t m)).symm
    by_cases hFj0 : Fj t = 0
    · rw [hFj0, mul_zero]
    have hex_tau : ∃ τ : Fin j → Fin d, G (α_of τ) t ≠ 0 := by
      by_contra hall; push Not at hall
      apply hFj0
      simp [Fj, hall]
    obtain ⟨τ, hτ⟩ := hex_tau
    rw [ht_eq, hG_eval (α_of τ) x hx_Ioc] at hτ
    have hfpτ := fConv_properties hd N K hK_comp hK_sub hr_pos hr_le hψ hψ_nn hψ_int hψ_supp (α_of τ)
    obtain ⟨y₁, hy₁K, hy₁⟩ := hfpτ.2.1 (L • x) (by simpa [ofReal_eq_zero] using hτ)
    suffices hG0 : G0_shift t = 0 by rw [hG0, map_zero, zero_mul]
    by_contra hG0_ne
    change G 0 (t + uT) ≠ 0 at hG0_ne
    let z : Fin d → ℝ := fun m => (AddCircle.equivIoc (1 : ℝ) (a m) ((t + uT) m)).1
    have hz_Ioc : ∀ m, z m ∈ Ioc (a m) (a m + 1) := fun m =>
      (AddCircle.equivIoc (1 : ℝ) (a m) ((t + uT) m)).2
    have htu_eq : t + uT = fun m => (z m : UnitAddCircle) := by
      ext m; exact (AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := a m) (y := (t + uT) m)).symm
    rw [htu_eq, hG_eval 0 z hz_Ioc] at hG0_ne
    have hfp0 := fConv_properties hd N K hK_comp hK_sub hr_pos hr_le hψ hψ_nn hψ_int hψ_supp 0
    obtain ⟨y₂, hy₂K, hy₂⟩ := hfp0.2.1 (L • z) (by simpa [ofReal_eq_zero] using hG0_ne)
    have hz_eq : z = fun m => x m + u m / L := by
      ext m
      have hq : ((z m : ℝ) : UnitAddCircle) = ((x m + u m / L : ℝ) : UnitAddCircle) := by
        have := congr_fun htu_eq m
        rw [ht_eq] at this
        simpa [uT, Pi.add_apply, QuotientAddGroup.mk_add] using this.symm
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hq
      obtain ⟨km, hkm⟩ := hq
      simp only [zsmul_eq_mul, mul_one] at hkm
      have hLxm : L * x m ∈ Ioo (-1 / 4 : ℝ) ((N : ℝ) + 1 / 4) := by
        have h1 := hy₁ m
        have h2 := hK_sub hy₁K
        have hy0 : 0 ≤ y₁ m := h2.1 m
        have hyN : y₁ m ≤ (N : ℝ) := h2.2 m
        simp only [Pi.smul_apply, smul_eq_mul] at h1
        exact ⟨by linarith [neg_abs_le (L * x m - y₁ m)],
          by linarith [le_abs_self (L * x m - y₁ m)]⟩
      have hLzm : L * z m ∈ Ioo (-1 / 4 : ℝ) ((N : ℝ) + 1 / 4) := by
        have h1 := hy₂ m
        have h2 := hK_sub hy₂K
        have hy0 : 0 ≤ y₂ m := h2.1 m
        have hyN : y₂ m ≤ (N : ℝ) := h2.2 m
        simp only [Pi.smul_apply, smul_eq_mul] at h1
        exact ⟨by linarith [neg_abs_le (L * z m - y₂ m)],
          by linarith [le_abs_self (L * z m - y₂ m)]⟩
      have hum : |u m| ≤ 1 + η / 2 := by
        calc |u m| = ‖u m‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖WithLp.toLp 2 u‖ := PiLp.norm_apply_le (WithLp.toLp 2 u) m
          _ ≤ 1 + η / 2 := hu.2
      have hkm_bound : |L * (km : ℝ)| < L := by
        have heq : L * (km : ℝ) = L * x m - L * z m + u m := by
          have : (km : ℝ) = x m + u m / L - z m := by linarith
          rw [this]; field_simp [hL_pos.ne']; ring
        rw [heq]
        have hxz : |L * x m - L * z m| < (N : ℝ) + 1 / 2 := by
          rw [abs_lt]; constructor <;> linarith [hLxm.1, hLxm.2, hLzm.1, hLzm.2]
        calc
          |L * x m - L * z m + u m|
              ≤ |L * x m - L * z m| + |u m| := abs_add_le _ _
          _ < ((N : ℝ) + 1 / 2) + (1 + η / 2) := by linarith
          _ ≤ L := by dsimp [L]; linarith
      have hkm_abs : |(km : ℝ)| < 1 := by
        rw [abs_mul, abs_of_pos hL_pos] at hkm_bound
        nlinarith
      have hkm0 : km = 0 := by
        have h1 : (-1 : ℤ) < km := by exact_mod_cast (abs_lt.mp hkm_abs).1
        have h2 : km < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hkm_abs).2
        omega
      subst hkm0; simp at hkm; linarith
    have hLz : L • z = L • x + u := by
      ext m; simp [hz_eq, mul_add, mul_div_cancel₀ _ hL_pos.ne']
    have hdist1 : dist (WithLp.toLp 2 (L • x)) (WithLp.toLp 2 y₁) ≤ η / 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsq : ∑ m : Fin d, ‖(L • x) m - y₁ m‖ ^ 2 ≤ (η / 2) ^ 2 := by
        calc
          ∑ m : Fin d, ‖(L • x) m - y₁ m‖ ^ 2
              ≤ ∑ _m : Fin d, (r / 2) ^ 2 := by
                refine Finset.sum_le_sum fun m _ => ?_
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hy₁ m).le 2
          _ = (d : ℝ) * (r / 2) ^ 2 := by simp
          _ = (η / 2) ^ 2 := by
                dsimp [r]
                rw [div_div, div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
                field_simp [hd_pos.ne']
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hdist2 : dist (WithLp.toLp 2 (L • z)) (WithLp.toLp 2 y₂) ≤ η / 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsq : ∑ m : Fin d, ‖(L • z) m - y₂ m‖ ^ 2 ≤ (η / 2) ^ 2 := by
        calc
          ∑ m : Fin d, ‖(L • z) m - y₂ m‖ ^ 2
              ≤ ∑ _m : Fin d, (r / 2) ^ 2 := by
                refine Finset.sum_le_sum fun m _ => ?_
                rw [Real.norm_eq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hy₂ m).le 2
          _ = (d : ℝ) * (r / 2) ^ 2 := by simp
          _ = (η / 2) ^ 2 := by
                dsimp [r]
                rw [div_div, div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
                field_simp [hd_pos.ne']
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hdist_u : dist (WithLp.toLp 2 (L • x)) (WithLp.toLp 2 (L • z)) = ‖WithLp.toLp 2 u‖ := by
      rw [hLz, dist_eq_norm]
      have : WithLp.toLp 2 (L • x) - WithLp.toLp 2 (L • x + u) = -(WithLp.toLp 2 u) := by
        ext m; simp
      rw [this, norm_neg]
    have htri1 : dist (WithLp.toLp 2 y₁) (WithLp.toLp 2 y₂) ≤ ‖WithLp.toLp 2 u‖ + η := by
      have := dist_triangle (WithLp.toLp 2 y₁) (WithLp.toLp 2 (L • x)) (WithLp.toLp 2 y₂)
      have := dist_triangle (WithLp.toLp 2 (L • x)) (WithLp.toLp 2 (L • z)) (WithLp.toLp 2 y₂)
      rw [dist_comm (WithLp.toLp 2 y₁) (WithLp.toLp 2 (L • x)), hdist_u] at *
      linarith
    have htri2 : ‖WithLp.toLp 2 u‖ - η ≤ dist (WithLp.toLp 2 y₁) (WithLp.toLp 2 y₂) := by
      have := dist_triangle (WithLp.toLp 2 (L • x)) (WithLp.toLp 2 y₁) (WithLp.toLp 2 (L • z))
      have := dist_triangle (WithLp.toLp 2 y₁) (WithLp.toLp 2 y₂) (WithLp.toLp 2 (L • z))
      rw [dist_comm (WithLp.toLp 2 y₂) (WithLp.toLp 2 (L • z)), hdist_u] at *
      linarith
    have hclose : |dist (WithLp.toLp 2 y₁) (WithLp.toLp 2 y₂) - 1| ≤ 3 / 2 * η := by
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2]
    linarith [hgap y₁ hy₁K y₂ hy₂K]
  have hparseval := UnitAddTorus.hasSum_prod_mFourierCoeff
    (G0_shift.toLp 2 volume ℂ) (Fj.toLp 2 volume ℂ)
  have hrhs_zero : (∫ t : UnitAddTorus (Fin d),
      conj ((G0_shift.toLp 2 volume ℂ) t) * (Fj.toLp 2 volume ℂ) t) = 0 := by
    calc
      _ = ∫ t : UnitAddTorus (Fin d), conj (G0_shift t) * Fj t := by
            refine integral_congr_ae ?_
            filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume G0_shift,
              ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume Fj] with t ht1 ht2
            rw [ht1, ht2]
      _ = 0 := by simp [hvanish]
  rw [hrhs_zero] at hparseval
  have hre := Complex.reCLM.hasSum hparseval
  simp only [map_zero] at hre
  refine hre.congr_fun fun k => ?_
  simp only [Complex.reCLM_apply, UnitAddTorus.mFourierCoeff_toLp, hcoeff_shift, hcoeff_Fj, map_mul]
  have hconj_mul : conj (c k) * c k = Complex.ofReal (‖c k‖ ^ 2) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hterm : conj (UnitAddTorus.mFourier k uT) * conj (c k) *
      ((((sVec k) ^ 2) ^ j : ℂ) * c k) =
      Complex.ofReal (‖c k‖ ^ 2 * ((sVec k) ^ 2) ^ j) * conj (UnitAddTorus.mFourier k uT) := by
    calc
      conj (UnitAddTorus.mFourier k uT) * conj (c k) * ((((sVec k) ^ 2) ^ j : ℂ) * c k)
          = (conj (c k) * c k) * (((sVec k) ^ 2) ^ j : ℂ) * conj (UnitAddTorus.mFourier k uT) := by ring
      _ = Complex.ofReal (‖c k‖ ^ 2 * ((sVec k) ^ 2) ^ j) * conj (UnitAddTorus.mFourier k uT) := by
            rw [hconj_mul]; push_cast; ring
  rw [hterm, Complex.re_ofReal_mul, ← UnitAddTorus.mFourier_neg]
  dsimp [uT]
  rw [mFourier_coe_eq_exp]
  have hexp_re : (Complex.exp (-2 * Real.pi * Complex.I *
      (∑ m : Fin d, ((k m : ℂ) * Complex.ofReal (u m / L))))).re =
      Real.cos (2 * Real.pi * ∑ m : Fin d, ((k m : ℝ) / L) * u m) := by
    have harg : -2 * Real.pi * Complex.I * (∑ m : Fin d, (k m : ℂ) * Complex.ofReal (u m / L)) =
        Complex.ofReal (-(2 * Real.pi * ∑ m : Fin d, ((k m : ℝ) / L) * u m)) * Complex.I := by
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hneg_eq : (2 * Real.pi * Complex.I * ∑ m : Fin d, (((-k) m : ℤ) : ℂ) * Complex.ofReal (u m / L)) =
      -2 * Real.pi * Complex.I * (∑ m : Fin d, ((k m : ℂ) * Complex.ofReal (u m / L))) := by
    simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]; ring
  rw [hneg_eq, hexp_re]

/-- Helper: Pass from vanishing cosine sums on `annulus d (η / 2)` to spherical transform moments. -/
private lemma moment_hasSum_zero {d : ℕ} (hd : 5 ≤ d) {L η : ℝ} (hL_pos : 0 < L)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4)
    (c : (Fin d → ℤ) → ℂ) (j : ℕ)
    (hsum_j : Summable (fun k : Fin d → ℤ =>
      ‖c k‖ ^ 2 * (((2 * Real.pi / L) * ‖WithLp.toLp 2 (fun m : Fin d => (k m : ℝ))‖) ^ 2) ^ j))
    (hParseval_u : ∀ u ∈ annulus d (η / 2),
      HasSum (fun k : Fin d → ℤ =>
        ‖c k‖ ^ 2 * (((2 * Real.pi / L) * ‖WithLp.toLp 2 (fun m : Fin d => (k m : ℝ))‖) ^ 2) ^ j *
          Real.cos (2 * Real.pi * ∑ m : Fin d, ((k m : ℝ) / L) * u m)) 0) :
    let sVec : (Fin d → ℤ) → ℝ := fun k =>
      (2 * Real.pi / L) * ‖WithLp.toLp 2 (fun m : Fin d => (k m : ℝ))‖
    let Ω : ℝ → ℝ := fun t =>
      (∫ u in (-1 : ℝ)..1, Real.cos (2 * Real.pi * t * u) *
        (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
      (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))
    HasSum (fun k : Fin d → ℤ =>
      ‖c k‖ ^ 2 * Ω (sVec k / (2 * Real.pi)) * ((sVec k) ^ 2) ^ j) 0 := by
  intro sVec Ω
  have hsVec_div : ∀ k : Fin d → ℤ,
      sVec k / (2 * Real.pi) = ‖WithLp.toLp 2 (fun m : Fin d => (k m : ℝ) / L)‖ := fun k => by
    have hL_eq : WithLp.toLp 2 (fun m : Fin d => (k m : ℝ) / L) =
        L⁻¹ • WithLp.toLp 2 (fun m : Fin d => (k m : ℝ)) := by
      ext m; simp [div_eq_inv_mul]
    rw [hL_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le)]
    dsimp [sVec]
    field_simp [Real.pi_pos.ne', hL_pos.ne']
  let ε : ℕ → ℝ := fun n => η / (2 * ((n : ℝ) + 1))
  have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
  have hε_le_halfη : ∀ n, ε n ≤ η / 2 := fun n => by
    dsimp [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  have hε_lt_half : ∀ n, ε n < 1 / 2 := fun n => by linarith [hε_le_halfη n, hη_le]
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ => (η / 2) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := η / 2)).mul h1
    refine h2.congr fun n => ?_
    dsimp [ε]; field_simp
  have hAnn_sub : ∀ n, annulus d (ε n) ⊆ annulus d (η / 2) := fun n u hu =>
    ⟨by linarith [hu.1, hε_le_halfη n], by linarith [hu.2, hε_le_halfη n]⟩
  have hΩ_le1 : ∀ t : ℝ, |Ω t| ≤ 1 := fun t => by
    dsimp [Ω]
    have hden := integral_denom_pos hd
    rw [abs_div, abs_of_pos hden, div_le_one hden]
    have hexp : 0 ≤ ((d : ℝ) - 3) / 2 := by
      have hdR : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have h1 : |∫ u in (-1 : ℝ)..1, Real.cos (2 * Real.pi * t * u) *
          (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)| ≤
        ∫ u in (-1 : ℝ)..1, |Real.cos (2 * Real.pi * t * u) *
          (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)| :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    refine h1.trans (intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun u hu => ?_)
    · have hc : Continuous (fun u : ℝ => Real.cos (2 * Real.pi * t * u) *
          (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) :=
        (by fun_prop : Continuous fun u : ℝ => Real.cos (2 * Real.pi * t * u)).mul
          ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ => Or.inr hexp)
      exact hc.abs.intervalIntegrable _ _
    · exact ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ => Or.inr hexp).intervalIntegrable _ _
    · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _) (Real.abs_cos_le_one _)
  have hsum_term : Summable (fun k : Fin d → ℤ =>
      ‖c k‖ ^ 2 * Ω (sVec k / (2 * Real.pi)) * ((sVec k) ^ 2) ^ j) := by
    refine Summable.of_norm_bounded hsum_j fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖c k‖),
      abs_of_nonneg (pow_nonneg (sq_nonneg (sVec k)) j)]
    calc
      ‖c k‖ ^ 2 * |Ω (sVec k / (2 * Real.pi))| * ((sVec k) ^ 2) ^ j
          ≤ ‖c k‖ ^ 2 * 1 * ((sVec k) ^ 2) ^ j := by gcongr; exact hΩ_le1 _
      _ = ‖c k‖ ^ 2 * ((sVec k) ^ 2) ^ j := by ring
  suffices htsum : (∑' k : Fin d → ℤ,
      ‖c k‖ ^ 2 * Ω (sVec k / (2 * Real.pi)) * ((sVec k) ^ 2) ^ j) = 0 by
    rw [← htsum]; exact hsum_term.hasSum
  let avg (n : ℕ) (k : Fin d → ℤ) : ℝ :=
    (∫ u in annulus d (ε n), Real.cos (2 * Real.pi * ∑ m : Fin d, ((k m : ℝ) / L) * u m)) /
      volume.real (annulus d (ε n))
  have hAnn_fin : ∀ n, volume (annulus d (ε n)) < ⊤ := fun n => by
    refine lt_of_le_of_lt (measure_mono ?_)
      (measure_closedBall_lt_top (x := (0 : Fin d → ℝ)) (r := 2))
    intro u hu
    simp only [Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro m
    calc ‖u m‖ ≤ ‖WithLp.toLp 2 u‖ := PiLp.norm_apply_le (WithLp.toLp 2 u) m
      _ ≤ 1 + ε n := hu.2
      _ ≤ 2 := by linarith [hε_lt_half n]
  have havg_le1 : ∀ n k, |avg n k| ≤ 1 := fun n k => by
    dsimp [avg]
    have hvp := volume_real_annulus_pos hd (hε_pos n) (hε_lt_half n)
    rw [abs_div, abs_of_pos hvp, div_le_one hvp]
    have : IsFiniteMeasure (volume.restrict (annulus d (ε n))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hAnn_fin n⟩
    calc
      |∫ u in annulus d (ε n), Real.cos (2 * Real.pi * ∑ m : Fin d, ((k m : ℝ) / L) * u m)|
          = ‖∫ u in annulus d (ε n), Real.cos (2 * Real.pi * ∑ m : Fin d, ((k m : ℝ) / L) * u m)‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in annulus d (ε n), ‖Real.cos (2 * Real.pi * ∑ m : Fin d, ((k m : ℝ) / L) * u m)‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _ in annulus d (ε n), (1 : ℝ) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const 1) (Eventually.of_forall fun u => Real.abs_cos_le_one _)
      _ = volume.real (annulus d (ε n)) := by simp [measureReal_def]
  have hsum_n_zero : ∀ n, (∑' k : Fin d → ℤ,
      ‖c k‖ ^ 2 * avg n k * ((sVec k) ^ 2) ^ j) = 0 := fun n => by
    have : IsFiniteMeasure (volume.restrict (annulus d (ε n))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hAnn_fin n⟩
    have hF_int : ∀ k : Fin d → ℤ, Integrable
        (fun u : Fin d → ℝ => ‖c k‖ ^ 2 * ((sVec k) ^ 2) ^ j *
          Real.cos (2 * Real.pi * ∑ m : Fin d, ((k m : ℝ) / L) * u m))
        (volume.restrict (annulus d (ε n))) := fun k => by
      refine Integrable.mono' (integrable_const (‖c k‖ ^ 2 * ((sVec k) ^ 2) ^ j)) ?_ ?_
      · exact (Continuous.mul continuous_const (by fun_prop)).aestronglyMeasurable
      · refine Eventually.of_forall fun u => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have hF_sum : Summable (fun k : Fin d → ℤ =>
        ∫ u in annulus d (ε n), ‖‖c k‖ ^ 2 * ((sVec k) ^ 2) ^ j *
          Real.cos (2 * Real.pi * ∑ m : Fin d, ((k m : ℝ) / L) * u m)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun k => ?_) (hsum_j.mul_right (volume.real (annulus d (ε n))))
      calc
        _ ≤ ∫ _ in annulus d (ε n), (‖c k‖ ^ 2 * ((sVec k) ^ 2) ^ j) :=
              integral_mono (hF_int k).norm (integrable_const _) fun u => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
                exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
        _ = ‖c k‖ ^ 2 * ((sVec k) ^ 2) ^ j * volume.real (annulus d (ε n)) := by
              simp [measureReal_def, mul_comm]
    have hint_tsum := integral_tsum_of_summable_integral_norm hF_int hF_sum
    have hrhs0 : (∫ u in annulus d (ε n),
        ∑' k : Fin d → ℤ, ‖c k‖ ^ 2 * ((sVec k) ^ 2) ^ j *
          Real.cos (2 * Real.pi * ∑ m : Fin d, ((k m : ℝ) / L) * u m)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      exact (hParseval_u u (hAnn_sub n hu)).tsum_eq
    rw [hrhs0] at hint_tsum
    have hrew : (∑' k : Fin d → ℤ, ‖c k‖ ^ 2 * avg n k * ((sVec k) ^ 2) ^ j) =
        (∑' k : Fin d → ℤ, ∫ u in annulus d (ε n),
          ‖c k‖ ^ 2 * ((sVec k) ^ 2) ^ j *
            Real.cos (2 * Real.pi * ∑ m : Fin d, ((k m : ℝ) / L) * u m)) /
          volume.real (annulus d (ε n)) := by
      rw [← tsum_div_const]
      congr 1; ext k
      rw [integral_const_mul]
      dsimp [avg]
      ring
    rw [hrew, hint_tsum, zero_div]
  have hlim : Tendsto (fun n => ∑' k : Fin d → ℤ,
      ‖c k‖ ^ 2 * avg n k * ((sVec k) ^ 2) ^ j)
      atTop (𝓝 (∑' k : Fin d → ℤ,
        ‖c k‖ ^ 2 * Ω (sVec k / (2 * Real.pi)) * ((sVec k) ^ 2) ^ j)) := by
    refine tendsto_tsum_of_dominated_convergence hsum_j (fun k => ?_) ?_
    · have havg_lim := tendsto_annulus_avg_cos hd ε hε_pos hε_lt_half hε_lim
        (fun m => (k m : ℝ) / L)
      rw [← hsVec_div k] at havg_lim
      exact (tendsto_const_nhds.mul havg_lim).mul tendsto_const_nhds
    · refine Eventually.of_forall fun n k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖c k‖),
        abs_of_nonneg (pow_nonneg (sq_nonneg (sVec k)) j)]
      calc
        ‖c k‖ ^ 2 * |avg n k| * ((sVec k) ^ 2) ^ j
            ≤ ‖c k‖ ^ 2 * 1 * ((sVec k) ^ 2) ^ j := by gcongr; exact havg_le1 n k
        _ = ‖c k‖ ^ 2 * ((sVec k) ^ 2) ^ j := by ring
  simp_rw [hsum_n_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

theorem erdos704_r3_h2 : OMA.R_Erdos704_erdos_704_variants_davies_lower_R3.H2 := by
  intro d hd N K hK_comp hK_sub hK_avoid δ Ω
  let L : ℝ := (N : ℝ) + 2
  have hL_pos : 0 < L := by positivity
  by_cases hK_empty : K = ∅
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl, summable_zero, ?_, ?_⟩
    · simp [δ, hK_empty]
    · intro j
      simp [δ, hK_empty, hasSum_zero]
  have hK_ne : K.Nonempty := nonempty_iff_ne_empty.mpr hK_empty
  -- Step 1: Positive gap `4 * η` around unit distance on `K ×ˢ K`
  have hcont_toLp : Continuous (fun x : Fin d → ℝ => WithLp.toLp 2 x) :=
    PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)
  have hcont_gap : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      |dist (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) - 1|) :=
    continuous_abs.comp ((continuous_dist.comp
      ((hcont_toLp.comp continuous_fst).prodMk (hcont_toLp.comp continuous_snd))).sub continuous_const)
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ :=
    (hK_comp.prod hK_comp).exists_isMinOn (hK_ne.prod hK_ne) hcont_gap.continuousOn
  have hm₀_pos : 0 < |dist (WithLp.toLp 2 x₀) (WithLp.toLp 2 y₀) - 1| :=
    abs_pos.mpr (sub_ne_zero.mpr (hK_avoid x₀ hx₀ y₀ hy₀))
  let η : ℝ := min (|dist (WithLp.toLp 2 x₀) (WithLp.toLp 2 y₀) - 1| / 4) (1 / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ 1 / 4 := min_le_right _ _
  have hgap : ∀ x ∈ K, ∀ y ∈ K, 4 * η ≤ |dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) - 1| := fun x hx y hy => by
    have hmin' : |dist (WithLp.toLp 2 x₀) (WithLp.toLp 2 y₀) - 1| ≤
        |dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) - 1| :=
      isMinOn_iff.mp hmin (x, y) ⟨hx, hy⟩
    have hη1 : η ≤ |dist (WithLp.toLp 2 x₀) (WithLp.toLp 2 y₀) - 1| / 4 := min_le_left _ _
    linarith
  -- Step 2: 1D smooth bump `ψ`
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let r : ℝ := η / Real.sqrt (d : ℝ)
  have hr_pos : 0 < r := div_pos hη_pos (Real.sqrt_pos.mpr hd_pos)
  have hr_le : r ≤ 1 / 2 := by
    have hsq1 : 1 ≤ Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ d))
    calc r = η / Real.sqrt (d : ℝ) := rfl
      _ ≤ η / 1 := div_le_div_of_nonneg_left hη_pos.le zero_lt_one hsq1
      _ = η := div_one _
      _ ≤ 1 / 2 := by linarith
  obtain ⟨ψ, hψ, hψ_nn, hψ_int, hψ_supp⟩ := exists_smooth_bump r hr_pos
  -- Step 3: Periodized smoothed functions `G`, Parseval, and moments
  obtain ⟨G, hG_eval, hG_mul, hc0, h_sum_c_sq, hint_G0_le, hsum_moments⟩ :=
    torus_setup hd N K hK_comp hK_sub hr_pos hr_le hψ hψ_nn hψ_int hψ_supp
  let c : (Fin d → ℤ) → ℂ := UnitAddTorus.mFourierCoeff (G 0)
  let sVec : (Fin d → ℤ) → ℝ := fun k =>
    (2 * Real.pi / L) * ‖WithLp.toLp 2 (fun m : Fin d => (k m : ℝ))‖
  have hMoment_all : ∀ j : ℕ,
      HasSum (fun k : Fin d → ℤ =>
        ‖c k‖ ^ 2 * Ω (sVec k / (2 * Real.pi)) * ((sVec k) ^ 2) ^ j) 0 := fun j =>
    moment_hasSum_zero hd hL_pos hη_pos hη_le c j (hsum_moments j)
      (fun u hu => parseval_vanish_annulus hd N K hK_comp hK_sub hη_pos hη_le hgap
        hψ hψ_nn hψ_int hψ_supp G hG_eval hG_mul j u hu)
  -- Step 4: Reindex `{k : Fin d → ℤ // k ≠ 0}` by `ℕ` and separate `k = 0`
  have hInf : Infinite {k : Fin d → ℤ // k ≠ 0} := by
    refine Infinite.of_injective (fun n : ℕ => ⟨fun _ => ((n + 1 : ℕ) : ℤ), by
      intro h
      have h0 : ((n + 1 : ℕ) : ℤ) = 0 := congr_fun h ⟨0, by omega⟩
      omega⟩) ?_
    intro n₁ n₂ h
    have h0 : ((n₁ + 1 : ℕ) : ℤ) = ((n₂ + 1 : ℕ) : ℤ) :=
      congr_fun (congrArg Subtype.val h) ⟨0, by omega⟩
    omega
  obtain ⟨hDen⟩ := @nonempty_denumerable {k : Fin d → ℤ // k ≠ 0} inferInstance hInf
  obtain ⟨eNat⟩ : Nonempty (ℕ ≃ {k : Fin d → ℤ // k ≠ 0}) := ⟨(@Denumerable.eqv _ hDen).symm⟩
  let w : ℕ → ℝ := fun i => ‖c (eNat i).1‖ ^ 2
  let s : ℕ → ℝ := fun i => sVec (eNat i).1
  refine ⟨w, s, fun _ => sq_nonneg _, fun i => by dsimp [s, sVec]; positivity, ?_, ?_, ?_⟩
  · have hsub : Summable (fun k : {k : Fin d → ℤ // k ≠ 0} => ‖c k.1‖ ^ 2) :=
      h_sum_c_sq.summable.subtype _
    exact (eNat.summable_iff).mpr hsub
  · have htsum_eq : (∑' i : ℕ, w i) = ∑' k : {k : Fin d → ℤ // k ≠ 0}, ‖c k.1‖ ^ 2 :=
      eNat.tsum_eq (fun k : {k : Fin d → ℤ // k ≠ 0} => ‖c k.1‖ ^ 2)
    rw [htsum_eq]
    have hsplit := h_sum_c_sq.summable.sum_add_tsum_compl (s := ({(0 : Fin d → ℤ)} : Finset (Fin d → ℤ)))
    rw [Finset.sum_singleton, h_sum_c_sq.tsum_eq] at hsplit
    have hc0_norm : ‖c 0‖ ^ 2 = δ ^ 2 := by
      change ‖UnitAddTorus.mFourierCoeff (G 0) 0‖ ^ 2 = δ ^ 2
      rw [hc0, Complex.norm_real, Real.norm_of_nonneg (div_nonneg measureReal_nonneg (by positivity))]
    let S0 : Set (Fin d → ℤ) := ↑({(0 : Fin d → ℤ)} : Finset (Fin d → ℤ))
    have hcompl : (∑' k : ↥(S0ᶜ), ‖c k.1‖ ^ 2) =
        ∑' k : {k : Fin d → ℤ // k ≠ 0}, ‖c k.1‖ ^ 2 := by
      let eqv : ↥(S0ᶜ) ≃ {k : Fin d → ℤ // k ≠ 0} :=
        Equiv.subtypeEquivRight (fun k => by simp [S0])
      exact eqv.tsum_eq (fun k => ‖c k.1‖ ^ 2)
    rw [hc0_norm, hcompl] at hsplit
    linarith
  · intro j
    have hj := hMoment_all j
    have hsplit := hj.summable.sum_add_tsum_compl (s := ({(0 : Fin d → ℤ)} : Finset (Fin d → ℤ)))
    rw [Finset.sum_singleton, hj.tsum_eq] at hsplit
    have hΩ0 : Ω 0 = 1 := by
      dsimp [Ω]
      simp only [mul_zero, zero_mul, Real.cos_zero, one_mul]
      exact div_self (integral_denom_pos hd).ne'
    have hs0 : sVec 0 = 0 := by
      dsimp [sVec]
      have hz : WithLp.toLp 2 (fun _ : Fin d => ((0 : ℤ) : ℝ)) = 0 := by
        ext m; simp
      rw [hz, norm_zero, mul_zero]
    have hc0_norm : ‖c 0‖ ^ 2 = δ ^ 2 := by
      change ‖UnitAddTorus.mFourierCoeff (G 0) 0‖ ^ 2 = δ ^ 2
      rw [hc0, Complex.norm_real, Real.norm_of_nonneg (div_nonneg measureReal_nonneg (by positivity))]
    have hterm0 : ‖c 0‖ ^ 2 * Ω (sVec 0 / (2 * Real.pi)) * ((sVec 0) ^ 2) ^ j =
        δ ^ 2 * (0 : ℝ) ^ j := by
      rw [hc0_norm, hs0, zero_div, hΩ0, mul_one, zero_pow (by decide : 2 ≠ 0)]
    rw [hterm0] at hsplit
    have hsub_sum : Summable (fun k : {k : Fin d → ℤ // k ≠ 0} =>
        ‖c k.1‖ ^ 2 * Ω (sVec k.1 / (2 * Real.pi)) * ((sVec k.1) ^ 2) ^ j) :=
      hj.summable.subtype _
    let S0 : Set (Fin d → ℤ) := ↑({(0 : Fin d → ℤ)} : Finset (Fin d → ℤ))
    have hcompl : (∑' k : ↥(S0ᶜ),
        ‖c k.1‖ ^ 2 * Ω (sVec k.1 / (2 * Real.pi)) * ((sVec k.1) ^ 2) ^ j) =
        ∑' i : ℕ, (w i * Ω (s i / (2 * Real.pi))) * (s i ^ 2) ^ j := by
      let eqv : ↥(S0ᶜ) ≃ {k : Fin d → ℤ // k ≠ 0} :=
        Equiv.subtypeEquivRight (fun k => by simp [S0])
      calc
        (∑' k : ↥(S0ᶜ), ‖c k.1‖ ^ 2 * Ω (sVec k.1 / (2 * Real.pi)) * ((sVec k.1) ^ 2) ^ j)
            = ∑' k : ↥(S0ᶜ),
                ‖c (eqv k).1‖ ^ 2 * Ω (sVec (eqv k).1 / (2 * Real.pi)) * ((sVec (eqv k).1) ^ 2) ^ j := rfl
        _ = ∑' k : {k : Fin d → ℤ // k ≠ 0},
              ‖c k.1‖ ^ 2 * Ω (sVec k.1 / (2 * Real.pi)) * ((sVec k.1) ^ 2) ^ j :=
              eqv.tsum_eq (fun k : {k : Fin d → ℤ // k ≠ 0} =>
                ‖c k.1‖ ^ 2 * Ω (sVec k.1 / (2 * Real.pi)) * ((sVec k.1) ^ 2) ^ j)
        _ = ∑' i : ℕ, (w i * Ω (s i / (2 * Real.pi))) * (s i ^ 2) ^ j :=
              (eNat.tsum_eq (fun k : {k : Fin d → ℤ // k ≠ 0} =>
                ‖c k.1‖ ^ 2 * Ω (sVec k.1 / (2 * Real.pi)) * ((sVec k.1) ^ 2) ^ j)).symm
    rw [hcompl] at hsplit
    have hsum_nat : Summable (fun i : ℕ => (w i * Ω (s i / (2 * Real.pi))) * (s i ^ 2) ^ j) := by
      refine ((eNat.summable_iff (f := fun k : {k : Fin d → ℤ // k ≠ 0} =>
        ‖c k.1‖ ^ 2 * Ω (sVec k.1 / (2 * Real.pi)) * ((sVec k.1) ^ 2) ^ j)).mpr hsub_sum).congr fun _ => rfl
    have hval : (∑' i : ℕ, (w i * Ω (s i / (2 * Real.pi))) * (s i ^ 2) ^ j) = -(δ ^ 2) * (0 : ℝ) ^ j := by
      linarith
    rw [← hval]
    exact hsum_nat.hasSum

end MainProof

end Erdos704R3H2

theorem OMA.solution : OMA.R_Erdos704_erdos_704_variants_davies_lower_R3.H2 :=
  Erdos704R3H2.erdos704_r3_h2
